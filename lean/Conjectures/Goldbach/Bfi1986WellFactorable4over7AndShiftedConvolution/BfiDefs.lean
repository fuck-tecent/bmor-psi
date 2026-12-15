import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiUncondSw
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006

/-!
Core definitions and elementary structural lemmas for Part 1 (unconditional BFI 1986,
level `4/7 - ε`) of `Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Well-factorable weights (2-fold) and basic reductions -/

/-- Standard (2-fold) well-factorable weight of level `Q`, matching the exact frozen
hypothesis of Part 1 of `Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution`. -/
def IsWf (Q : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R * S = Q →
    ∃ α β : ℕ → ℝ,
      (∀ u : ℕ, (u = 0 ∨ R < (u : ℝ) → α u = 0) ∧ |α u| ≤ 1) ∧
      (∀ v : ℕ, (v = 0 ∨ S < (v : ℝ) → β v = 0) ∧ |β v| ≤ 1) ∧
      (∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, w q = ∑ u ∈ q.divisors, α u * β (q / u))

/-- Exact weighted discrepancy sum from Part 1 of the frozen theorem (for signed `a : ℤ`). -/
def wfSum (a : ℤ) (x Q : ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
    w q *
      ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
          ArithmeticFunction.vonMangoldt n) -
       (1 / (Nat.totient q : ℝ)) *
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
          ArithmeticFunction.vonMangoldt n))

/-- Any 2-fold well-factorable weight of level `Q ≥ 1` satisfies `|w q| ≤ 1` for `q ∈ Icc 1 ⌊Q⌋₊`. -/
theorem IsWf.abs_le_one {Q : ℝ} {w : ℕ → ℝ} (hQ : 1 ≤ Q) (hw : IsWf Q w)
    {q : ℕ} (hq : q ∈ Finset.Icc 1 ⌊Q⌋₊) : |w q| ≤ 1 := by
  obtain ⟨α, β, hα, hβ, hconv⟩ := hw Q 1 hQ le_rfl (mul_one Q)
  rw [hconv q hq]
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hsingle : ∑ u ∈ q.divisors, α u * β (q / u) = α q * β 1 := by
    rw [Finset.sum_eq_single q]
    · rw [Nat.div_self (by omega)]
    · intro u hu hne
      have hu1 : 1 ≤ u := Nat.pos_of_mem_divisors hu
      have hudvd : u ∣ q := Nat.dvd_of_mem_divisors hu
      have hdiv_gt1 : 1 < q / u := by
        have hmul : u * (q / u) = q := Nat.mul_div_cancel' hudvd
        have hpos : 0 < q / u := Nat.div_pos (Nat.le_of_dvd (by omega) hudvd) (by omega)
        by_contra hle
        have heq1 : q / u = 1 := le_antisymm (not_lt.mp hle) hpos
        rw [heq1, mul_one] at hmul
        exact hne hmul
      have hβ0 : β (q / u) = 0 := (hβ (q / u)).1 (Or.inr (by exact_mod_cast hdiv_gt1))
      rw [hβ0, mul_zero]
    · intro hnot
      exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩) hnot
  rw [hsingle, abs_mul]
  have h1 := (hα q).2
  have h2 := (hβ 1).2
  nlinarith [abs_nonneg (α q), abs_nonneg (β 1)]

/-- Trivial bound for the centered progression discrepancy in `wfSum`. -/
theorem abs_centered_vonMangoldt_le_trivial (a : ℤ) {x : ℝ} (hx : 1 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
        ArithmeticFunction.vonMangoldt n) -
     (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n)| ≤ x * Real.log x := by
  have htot : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hsum_full : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n ≤ x * Real.log x := by
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
        ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log x := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnx : (n : ℝ) ≤ x :=
            (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
              (Nat.floor_le (by linarith))
          exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) hnx)
      _ = (⌊x⌋₊ : ℝ) * Real.log x := by simp [Nat.card_Icc]
      _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg hx)
  have h1_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n :=
    Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
  have h1_le : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n ≤
      x * Real.log x :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg).trans
      hsum_full
  have h2_nn : 0 ≤ (1 / (Nat.totient q : ℝ)) *
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg)
  have h2_le : (1 / (Nat.totient q : ℝ)) *
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n ≤ x * Real.log x := by
    have hsub : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n ≤ x * Real.log x :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg).trans
        hsum_full
    have hinv : 1 / (Nat.totient q : ℝ) ≤ 1 := div_le_one_of_le₀ htot (by positivity)
    calc (1 / (Nat.totient q : ℝ)) * _ ≤ 1 * (x * Real.log x) :=
          mul_le_mul hinv hsub (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg) zero_le_one
      _ = x * Real.log x := one_mul _
  rw [abs_le]
  constructor <;> linarith

/-- Reduction of Part 1 (`∀ x ≥ 3`) to an asymptotic bound (`∀ x ≥ X₀`). -/
theorem wf_of_eventually (a : ℤ) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (hEv : ∃ C₀ X₀ : ℝ, 0 < C₀ ∧ 3 ≤ X₀ ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        X₀ ≤ x → 1 ≤ Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε) → IsWf Q w →
        |wfSum a x Q w| ≤ C₀ * x / (Real.log x) ^ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε) → IsWf Q w →
        |wfSum a x Q w| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C₀, X₀, hC₀, hX₀, hAsymp⟩ := hEv
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  let B : ℝ := max C₀ (X₀ * Real.log X₀ * (Real.log X₀) ^ A)
  have hBpos : 0 < B := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨B, hBpos, ?_⟩
  intro x Q w hx hQ1 hQle hw
  have hx1 : 1 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
  by_cases hbig : X₀ ≤ x
  · refine (hAsymp x Q w hbig hQ1 hQle hw).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ _) (by linarith)) hpow_pos.le
  · have hxlt : x < X₀ := not_le.mp hbig
    have hQx : Q ≤ x := hQle.trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (show (4 : ℝ) / 7 - ε ≤ 1 by linarith)).trans (by rw [Real.rpow_one]))
    have hcard : (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) ≤ x := by
      have hc : ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card ≤ ⌊Q⌋₊ :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact (by exact_mod_cast hc : _ ≤ (⌊Q⌋₊ : ℝ)).trans ((Nat.floor_le (by linarith)).trans hQx)
    have hsum_le : |wfSum a x Q w| ≤ x * (x * Real.log x) := by
      unfold wfSum
      calc |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs), _|
          ≤ ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs), |_| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (x * Real.log x) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqI := (Finset.mem_filter.mp hq).1
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
            rw [abs_mul]
            have h1 := hw.abs_le_one hQ1 hqI
            have h2 := abs_centered_vonMangoldt_le_trivial a hx1 hq1
            calc |w q| * _ ≤ 1 * (x * Real.log x) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = x * Real.log x := one_mul _
        _ = (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).card : ℝ) *
              (x * Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ x * (x * Real.log x) := mul_le_mul_of_nonneg_right hcard (by positivity)
    have hlog_le : Real.log x ≤ Real.log X₀ := Real.log_le_log (by linarith) hxlt.le
    have hpow_le : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le hlog_le hA.le
    rw [le_div_iff₀ hpow_pos]
    calc |wfSum a x Q w| * (Real.log x) ^ A
        ≤ (x * (x * Real.log x)) * (Real.log X₀) ^ A :=
          mul_le_mul hsum_le hpow_le hpow_pos.le (by positivity)
      _ = x * (x * Real.log x * (Real.log X₀) ^ A) := by ring
      _ ≤ x * (X₀ * Real.log X₀ * (Real.log X₀) ^ A) := by
          have h1 : x * Real.log x ≤ X₀ * Real.log X₀ :=
            mul_le_mul hxlt.le hlog_le hlogx_pos.le (by linarith)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlogX₀_pos.le A)) (by linarith)
      _ ≤ x * B := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
      _ = B * x := mul_comm _ _

/-! ### 2. Signed residue classes, `centeredErrZ`, and `dirConv` -/

/-- Exact equivalence between integer divisibility `(d : ℤ) ∣ (n : ℤ) - a` and equality in `ZMod d`. -/
theorem int_dvd_sub_iff_zmod_eq {d n : ℕ} {a : ℤ} :
    ((d : ℤ) ∣ ((n : ℤ) - a)) ↔ (n : ZMod d) = (a : ZMod d) := by
  rw [← sub_eq_zero, ← Int.cast_natCast (R := ZMod d), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- `(a : ZMod d)` is a unit iff `Nat.Coprime d a.natAbs` (for `1 ≤ d`). -/
theorem isUnit_intCast_zmod_iff {d : ℕ} {a : ℤ} (hd : 1 ≤ d) :
    IsUnit (a : ZMod d) ↔ Nat.Coprime d a.natAbs := by
  have : NeZero d := ⟨by omega⟩
  rw [← intModNat_coprime_iff (a := a) hd, ← ZMod.isUnit_iff_coprime]
  have hcast : ((intModNat a d : ℕ) : ZMod d) = (a : ZMod d) := by
    have hdvd : (d : ℤ) ∣ ((intModNat a d : ℕ) : ℤ) - a := by
      rw [int_dvd_sub_iff_mod_eq (a := a) hd]
      exact Nat.mod_eq_of_lt (by
        unfold intModNat
        have hpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
        have hlt : a % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos a hpos
        have hnn : 0 ≤ a % (d : ℤ) := Int.emod_nonneg a hpos.ne'
        omega)
    exact int_dvd_sub_iff_zmod_eq.mp hdvd
  rw [hcast]

/-- Complex centered progression discrepancy for signed residue class `a : ℤ` modulo `d`. -/
def centeredErrZ (a : ℤ) (X d : ℕ) (F : ℕ → ℂ) : ℂ :=
  (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), F n) -
  (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d), F n) / (Nat.totient d : ℂ)

theorem centeredErrZ_add (a : ℤ) (X d : ℕ) (f g : ℕ → ℂ) :
    centeredErrZ a X d (fun n => f n + g n) = centeredErrZ a X d f + centeredErrZ a X d g := by
  unfold centeredErrZ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div]
  ring

theorem centeredErrZ_sub (a : ℤ) (X d : ℕ) (f g : ℕ → ℂ) :
    centeredErrZ a X d (fun n => f n - g n) = centeredErrZ a X d f - centeredErrZ a X d g := by
  unfold centeredErrZ
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_div]
  ring

theorem centeredErrZ_const_mul (a : ℤ) (X d : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    centeredErrZ a X d (fun n => c * f n) = c * centeredErrZ a X d f := by
  unfold centeredErrZ
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, ← mul_sub]

theorem centeredErrZ_sum {ι : Type*} (s : Finset ι) (a : ℤ) (X d : ℕ) (f : ι → ℕ → ℂ) :
    centeredErrZ a X d (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, centeredErrZ a X d (f i) := by
  unfold centeredErrZ
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.Icc 1 X).filter (fun n => Nat.Coprime n d)),
    Finset.sum_div, Finset.sum_sub_distrib]

theorem centeredErrZ_congr {a : ℤ} {X d : ℕ} {f g : ℕ → ℂ} (h : ∀ n ∈ Finset.Icc 1 X, f n = g n) :
    centeredErrZ a X d f = centeredErrZ a X d g := by
  unfold centeredErrZ
  congr 1
  · exact Finset.sum_congr rfl fun n hn => h n (Finset.mem_filter.mp hn).1
  · congr 1
    exact Finset.sum_congr rfl fun n hn => h n (Finset.mem_filter.mp hn).1

/-- Complex Dirichlet convolution `(f * g)(n) = ∑_{a b = n} f(a) g(b)`. -/
def dirConv (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2

theorem dirConv_comm (f g : ℕ → ℂ) (n : ℕ) : dirConv f g n = dirConv g f n := by
  unfold dirConv
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [mul_comm]; exact hmul, hne⟩
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro p hp
    obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    exact ⟨(p.2, p.1), Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [mul_comm]; exact hmul, hne⟩, rfl⟩
  · intro p _; exact mul_comm _ _

theorem dirConv_assoc (f g h : ℕ → ℂ) (n : ℕ) :
    dirConv (dirConv f g) h n = dirConv f (dirConv g h) n := by
  let af : ArithmeticFunction ℂ := ⟨fun k => if k = 0 then 0 else f k, by simp⟩
  let ag : ArithmeticFunction ℂ := ⟨fun k => if k = 0 then 0 else g k, by simp⟩
  let ah : ArithmeticFunction ℂ := ⟨fun k => if k = 0 then 0 else h k, by simp⟩
  have heval : ∀ (u v : ℕ → ℂ) (au av : ArithmeticFunction ℂ),
      (∀ k, k ≠ 0 → au k = u k) → (∀ k, k ≠ 0 → av k = v k) →
      ∀ m, (au * av) m = dirConv u v m := by
    intro u v au av hu hv m
    rw [ArithmeticFunction.mul_apply]
    unfold dirConv
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hmul, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hp1 : p.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact hm0 hmul.symm
    have hp2 : p.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hm0 hmul.symm
    rw [hu p.1 hp1, hv p.2 hp2]
  have hL : ((af * ag) * ah) n = dirConv (dirConv f g) h n := by
    apply heval (dirConv f g) h (af * ag) ah
    · intro k _; exact heval f g af ag (fun _ h0 => ite_eq_right h0) (fun _ h0 => ite_eq_right h0) k
    · intro _ h0; exact ite_eq_right h0
  have hR : (af * (ag * ah)) n = dirConv f (dirConv g h) n := by
    apply heval f (dirConv g h) af (ag * ah)
    · intro _ h0; exact ite_eq_right h0
    · intro k _; exact heval g h ag ah (fun _ h0 => ite_eq_right h0) (fun _ h0 => ite_eq_right h0) k
  rw [← hL, ← hR, mul_assoc]

theorem dirConv_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (g : ℕ → ℂ) (n : ℕ) :
    dirConv (fun k => ∑ i ∈ s, f i k) g n = ∑ i ∈ s, dirConv (f i) g n := by
  unfold dirConv
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem dirConv_sum_right {ι : Type*} (s : Finset ι) (f : ℕ → ℂ) (g : ι → ℕ → ℂ) (n : ℕ) :
    dirConv f (fun k => ∑ i ∈ s, g i k) n = ∑ i ∈ s, dirConv f (g i) n := by
  unfold dirConv
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem dirConv_supp_mul {f g : ℕ → ℂ} {A₁ B₁ A₂ B₂ : ℕ}
    (hf : ∀ m, m ∉ Finset.Icc A₁ B₁ → f m = 0)
    (hg : ∀ k, k ∉ Finset.Icc A₂ B₂ → g k = 0) :
    ∀ n, n ∉ Finset.Icc (A₁ * A₂) (B₁ * B₂) → dirConv f g n = 0 := by
  intro n hn
  unfold dirConv
  refine Finset.sum_eq_zero fun p hp => ?_
  have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h1 : p.1 ∈ Finset.Icc A₁ B₁
  · by_cases h2 : p.2 ∈ Finset.Icc A₂ B₂
    · exfalso
      apply hn
      rw [← hmul]
      exact Finset.mem_Icc.mpr ⟨Nat.mul_le_mul (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1,
        Nat.mul_le_mul (Finset.mem_Icc.mp h1).2 (Finset.mem_Icc.mp h2).2⟩
    · rw [hg p.2 h2, mul_zero]
  · rw [hf p.1 h1, zero_mul]

theorem norm_dirConv_le_mul_divisors {f g : ℕ → ℂ} {Cf Cg : ℝ} {pf pg : ℕ}
    (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf : ∀ m, ‖f m‖ ≤ Cf * (m.divisors.card : ℝ) ^ pf)
    (hg : ∀ k, ‖g k‖ ≤ Cg * (k.divisors.card : ℝ) ^ pg) (n : ℕ) :
    ‖dirConv f g n‖ ≤ (Cf * Cg) * (n.divisors.card : ℝ) ^ (pf + pg + 1) := by
  unfold dirConv
  by_cases hn0 : n = 0
  · subst hn0; simp
  calc ‖∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2‖
      ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖f p.1 * g p.2‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (Cf * Cg) * (n.divisors.card : ℝ) ^ (pf + pg) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        have hd1 : p.1 ∣ n := ⟨p.2, hmul.symm⟩
        have hd2 : p.2 ∣ n := ⟨p.1, by rw [mul_comm]; exact hmul.symm⟩
        have hc1 : (p.1.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hd1))
        have hc2 : (p.2.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hd2))
        rw [norm_mul]
        calc ‖f p.1‖ * ‖g p.2‖
            ≤ (Cf * (p.1.divisors.card : ℝ) ^ pf) * (Cg * (p.2.divisors.card : ℝ) ^ pg) :=
              mul_le_mul (hf p.1) (hg p.2) (norm_nonneg _) (by positivity)
          _ ≤ (Cf * (n.divisors.card : ℝ) ^ pf) * (Cg * (n.divisors.card : ℝ) ^ pg) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc1 pf) hCf)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc2 pg) hCg)
                (by positivity) (by positivity)
          _ = (Cf * Cg) * (n.divisors.card : ℝ) ^ (pf + pg) := by rw [pow_add]; ring
    _ = (n.divisorsAntidiagonal.card : ℝ) * ((Cf * Cg) * (n.divisors.card : ℝ) ^ (pf + pg)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Cf * Cg) * (n.divisors.card : ℝ) ^ (pf + pg + 1) := by
        have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
          let emb : ℕ ↪ ℕ × ℕ := ⟨fun d => (d, n / d), fun _ _ h => congrArg Prod.fst h⟩
          rw [← Finset.card_map emb]
          congr 1
          ext p
          simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_map, Nat.mem_divisors]
          constructor
          · rintro ⟨hmul, hne⟩
            refine ⟨p.1, ⟨⟨p.2, hmul.symm⟩, hne⟩, ?_⟩
            have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => by
              rw [h0, zero_mul] at hmul; exact hne hmul.symm
            exact Prod.ext rfl (show n / p.1 = p.2 by rw [← hmul, Nat.mul_div_cancel_left _ hp1_pos])
          · rintro ⟨d, ⟨hdvd, hne⟩, rfl⟩
            exact ⟨Nat.mul_div_cancel' hdvd, hne⟩
        rw [hcard, pow_succ]
        ring

/-! ### 3. Odd 2-fold convolution slicing of `w (2^v * d')` -/

/-- An odd 2-fold Dirichlet convolution `f(d') = ∑_{u | d'} α(u) β(d'/u)` supported on odd
`u ≤ R` and odd `s ≤ S` with `|α|, |β| ≤ 1`. Notice `R` or `S` may be `< 1`, in which case
the corresponding factor vanishes identically. -/
def IsOddDoubleConv (R S : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ α β : ℕ → ℝ,
    (∀ u : ℕ, |α u| ≤ 1 ∧ (u = 0 ∨ ¬Odd u ∨ R < (u : ℝ) → α u = 0)) ∧
    (∀ s : ℕ, |β s| ≤ 1 ∧ (s = 0 ∨ ¬Odd s ∨ S < (s : ℝ) → β s = 0)) ∧
    (∀ d' : ℕ, 1 ≤ d' → Odd d' → f d' = ∑ u ∈ d'.divisors, α u * β (d' / u))

/-- For any 2-fold well-factorable weight `w` of level `Q = R * S` and any 2-adic valuation `v`,
the odd slice `d' ↦ w (2^v * d')` decomposes as a sum of `v + 1` odd 2-fold convolutions
with capacities `(R / 2^i, S / 2^(v - i))`! -/
theorem IsWf.odd_slice_decomp {Q : ℝ} {w : ℕ → ℝ} (hw : IsWf Q w)
    {v : ℕ} {R S : ℝ} (hR : 1 ≤ R) (hS : 1 ≤ S) (hRS : R * S = Q) :
    ∃ f : Fin (v + 1) → ℕ → ℝ,
      (∀ i : Fin (v + 1),
        IsOddDoubleConv (R / ((2 ^ i.1 : ℕ) : ℝ)) (S / ((2 ^ (v - i.1) : ℕ) : ℝ)) (f i)) ∧
      (∀ d' : ℕ, 1 ≤ d' → Odd d' → 2 ^ v * d' ≤ ⌊Q⌋₊ →
        w (2 ^ v * d') = ∑ i : Fin (v + 1), f i d') := by
  obtain ⟨α, β, hα, hβ, hconv⟩ := hw R S hR hS hRS
  let αi : Fin (v + 1) → ℕ → ℝ := fun i u => if Odd u then α (2 ^ i.1 * u) else 0
  let βi : Fin (v + 1) → ℕ → ℝ := fun i s => if Odd s then β (2 ^ (v - i.1) * s) else 0
  let f : Fin (v + 1) → ℕ → ℝ := fun i d' => ∑ u ∈ d'.divisors, αi i u * βi i (d' / u)
  refine ⟨f, ?_, ?_⟩
  · intro i
    refine ⟨αi i, βi i, ?_, ?_, fun _ _ _ => rfl⟩
    · intro u
      constructor
      · dsimp only [αi]; split_ifs
        · exact (hα _).2
        · simp
      · intro hu
        dsimp only [αi]
        rcases hu with rfl | hnodd | hgt
        · simp
        · exact ite_eq_right hnodd
        · split_ifs
          · refine (hα _).1 (Or.inr ?_)
            have h2pos : (0 : ℝ) < ((2 ^ i.1 : ℕ) : ℝ) := by positivity
            have hlt : R < ((2 ^ i.1 : ℕ) : ℝ) * (u : ℝ) := (div_lt_iff₀' h2pos).mp hgt
            exact_mod_cast hlt
          · rfl
    · intro s
      constructor
      · dsimp only [βi]; split_ifs
        · exact (hβ _).2
        · simp
      · intro hs
        dsimp only [βi]
        rcases hs with rfl | hnodd | hgt
        · simp
        · exact ite_eq_right hnodd
        · split_ifs
          · refine (hβ _).1 (Or.inr ?_)
            have h2pos : (0 : ℝ) < ((2 ^ (v - i.1) : ℕ) : ℝ) := by positivity
            have hlt : S < ((2 ^ (v - i.1) : ℕ) : ℝ) * (s : ℝ) := (div_lt_iff₀' h2pos).mp hgt
            exact_mod_cast hlt
          · rfl
  · intro d' hd'1 hodd hle
    have h2v_pos : 0 < 2 ^ v := Nat.pow_pos (by decide)
    have hq_mem : 2 ^ v * d' ∈ Finset.Icc 1 ⌊Q⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.mul_pos h2v_pos hd'1, hle⟩
    rw [hconv (2 ^ v * d') hq_mem]
    have hcop : Nat.Coprime (2 ^ v) d' :=
      Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h2 => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)))
    have hbij : (2 ^ v * d').divisors =
        ((Finset.univ : Finset (Fin (v + 1))) ×ˢ d'.divisors).image (fun p => 2 ^ p.1.1 * p.2) := by
      ext m
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hdvd, _⟩
        have hm0 : m ≠ 0 := by
          intro h0; rw [h0, zero_dvd_iff] at hdvd; exact (Nat.mul_pos h2v_pos hd'1).ne' hdvd
        let i := m.factorization 2
        let u := m / 2 ^ i
        have hi_le : i ≤ v := by
          have h1 := (Nat.factorization_le_iff_dvd hm0 (Nat.mul_pos h2v_pos hd'1).ne').mpr hdvd 2
          rw [Nat.factorization_mul h2v_pos.ne' (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at h1
          have hd'2 : d'.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (fun h2 => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2))
          omega
        have h2i_dvd : 2 ^ i ∣ m := Nat.ordProj_dvd m 2
        have hmul : 2 ^ i * u = m := Nat.mul_div_cancel' h2i_dvd
        have hu_odd : Odd u := by
          rw [Nat.odd_iff]
          by_contra h2u
          have h2dvd : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
          have hpow1 : 2 ^ (i + 1) ∣ m := by
            rw [← hmul, pow_succ]
            exact mul_dvd_mul_left (2 ^ i) h2dvd
          have hle1 := (Nat.factorization_le_iff_dvd (Nat.pow_pos (by decide : 0 < 2)).ne' hm0).mpr hpow1 2
          rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hle1
          omega
        have hu_cop : Nat.Coprime (2 ^ v) u :=
          Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
            (fun h2 => (Nat.not_even_iff_odd.mpr hu_odd) (even_iff_two_dvd.mpr h2)))
        have hu_dvd : u ∣ d' := hu_cop.symm.dvd_of_dvd_mul_left (dvd_trans ⟨2 ^ i, by rw [mul_comm, hmul]⟩ hdvd)
        exact ⟨(⟨i, by omega⟩, u), ⟨hu_dvd, by omega⟩, hmul⟩
      · rintro ⟨⟨i, u⟩, ⟨hu_dvd, _⟩, rfl⟩
        exact ⟨mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hu_dvd, (Nat.mul_pos h2v_pos hd'1).ne'⟩
    have hinj : Set.InjOn (fun p : Fin (v + 1) × ℕ => 2 ^ p.1.1 * p.2)
        ↑((Finset.univ : Finset (Fin (v + 1))) ×ˢ d'.divisors) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, Nat.mem_divisors] at hp₁ hp₂
      have hu1_odd : Odd p₁.2 := hodd.of_dvd_nat hp₁.1
      have hu2_odd : Odd p₂.2 := hodd.of_dvd_nat hp₂.1
      have h1_ne : p₁.2 ≠ 0 := (Nat.pos_of_dvd_of_pos hp₁.1 hd'1).ne'
      have h2_ne : p₂.2 ≠ 0 := (Nat.pos_of_dvd_of_pos hp₂.1 hd'1).ne'
      dsimp only at heq
      have hf := congrArg (fun k => k.factorization 2) heq
      rw [Nat.factorization_mul (Nat.pow_pos (by decide : 0 < 2)).ne' h1_ne,
          Nat.factorization_mul (Nat.pow_pos (by decide : 0 < 2)).ne' h2_ne,
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr hu1_odd) (even_iff_two_dvd.mpr h)),
          Nat.factorization_eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr hu2_odd) (even_iff_two_dvd.mpr h))] at hf
      have hi_eq : p₁.1 = p₂.1 := Fin.ext (by omega)
      rw [hi_eq] at heq
      exact Prod.ext hi_eq (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) heq)
    rw [hbij, Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hudvd : u ∣ d' := Nat.dvd_of_mem_divisors hu
    have hu_odd : Odd u := hodd.of_dvd_nat hudvd
    have hq_odd : Odd (d' / u) := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hudvd)
    have hdiv_eq : 2 ^ v * d' / (2 ^ i.1 * u) = 2 ^ (v - i.1) * (d' / u) := by
      have hpos : 0 < 2 ^ i.1 * u := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pos_of_mem_divisors hu)
      refine Nat.div_eq_of_eq_mul_left hpos ?_
      calc 2 ^ v * d' = (2 ^ (v - i.1) * 2 ^ i.1) * (d' / u * u) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega), Nat.div_mul_cancel hudvd]
        _ = 2 ^ (v - i.1) * (d' / u) * (2 ^ i.1 * u) := by ring
    dsimp only [αi, βi]
    rw [hdiv_eq, ite_eq_left hu_odd, ite_eq_left hq_odd]

/-! ### 4. Divisor, totient, harmonic, and monotone-AP elementary bounds -/

private lemma prime_pow_divisor_factor {η : ℝ} (hη : 0 < η) {p a : ℕ} (hp : p.Prime) :
    ((a + 1 : ℕ) : ℝ) ≤
      (if (p : ℝ) < (2 : ℝ) ^ (1 / η) then max 1 (1 / (η * Real.log 2)) else 1) *
        (p : ℝ) ^ (η * (a : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  split_ifs with hsmall
  · have hexp : 1 + η * (a : ℝ) * Real.log 2 ≤ (p : ℝ) ^ (η * (a : ℝ)) := by
      have h1 : 1 + η * (a : ℝ) * Real.log 2 ≤ 1 + η * (a : ℝ) * Real.log p := by
        have hηa : 0 ≤ η * (a : ℝ) := by positivity
        nlinarith
      have h2 : 1 + η * (a : ℝ) * Real.log p ≤ Real.exp (η * (a : ℝ) * Real.log p) := by
        linarith [Real.add_one_le_exp (η * (a : ℝ) * Real.log p)]
      have h3 : Real.exp (η * (a : ℝ) * Real.log p) = (p : ℝ) ^ (η * (a : ℝ)) := by
        rw [Real.rpow_def_of_pos hp0]; congr 1; ring
      exact h1.trans (h2.trans_eq h3)
    let K := max 1 (1 / (η * Real.log 2))
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK2 : 1 / (η * Real.log 2) ≤ K := le_max_right _ _
    have hKmul : 1 ≤ K * (η * Real.log 2) := (div_le_iff₀ (mul_pos hη hlog2)).mp hK2
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    have hleft : ((a + 1 : ℕ) : ℝ) ≤ K * (1 + η * (a : ℝ) * Real.log 2) := by
      push_cast
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have h1 : (a : ℝ) ≤ K * (η * (a : ℝ) * Real.log 2) := by
        calc (a : ℝ) = 1 * (a : ℝ) := (one_mul _).symm
          _ ≤ (K * (η * Real.log 2)) * (a : ℝ) := mul_le_mul_of_nonneg_right hKmul ha0
          _ = K * (η * (a : ℝ) * Real.log 2) := by ring
      linarith
    exact hleft.trans (mul_le_mul_of_nonneg_left hexp hK0)
  · rw [one_mul]
    have hge : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := not_lt.mp hsmall
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ η := by
      have h := Real.rpow_le_rpow (by positivity) hge hη.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hη.ne',
        Real.rpow_one] at h
      exact h
    have h2pow : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
      exact_mod_cast (Nat.lt_two_pow_self (n := a) : a < 2 ^ a)
    have hpow_le : (2 : ℝ) ^ a ≤ ((p : ℝ) ^ η) ^ a := pow_le_pow_left₀ (by norm_num) h2le a
    rw [← Real.rpow_mul_natCast hp0.le] at hpow_le
    exact h2pow.trans hpow_le

/-- Elementary divisor power bound: `∀ η > 0, ∃ C > 0, ∀ n ≥ 1, τ(n) ≤ C * n^η`. -/
theorem exists_divisors_card_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  let K : ℝ := max 1 (1 / (η * Real.log 2))
  let M : ℕ := ⌊(2 : ℝ) ^ (1 / η)⌋₊ + 1
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨K ^ M, pow_pos hKpos M, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn0
  have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    conv_lhs => rw [← h]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast; rfl
  have hprod_rpow : ∀ (s : Finset ℕ) (g : ℕ → ℝ), (∀ i ∈ s, 0 ≤ g i) →
      (∏ i ∈ s, g i) ^ η = ∏ i ∈ s, (g i) ^ η := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hg a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
  have hn_rpow : (n : ℝ) ^ η = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (η * (n.factorization p : ℝ)) := by
    rw [hn_prod, hprod_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm]
  rw [hcard, hn_rpow]
  let f : ℕ → ℝ := fun p => if (p : ℝ) < (2 : ℝ) ^ (1 / η) then K else 1
  have hprod_le :
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (∏ p ∈ n.primeFactors, f p) * ∏ p ∈ n.primeFactors, (p : ℝ) ^ (η * (n.factorization p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    gcongr with p hp
    exact prime_pow_divisor_factor hη (Nat.prime_of_mem_primeFactors hp)
  have hf_le : ∏ p ∈ n.primeFactors, f p ≤ K ^ M := by
    let S : Finset ℕ := n.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / η))
    have heq : ∏ p ∈ n.primeFactors, f p = K ^ S.card := by
      rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors
        (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / η))]
      have h1 : ∏ p ∈ S, f p = K ^ S.card := by
        have hcongr : ∀ p ∈ S, f p = K := fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      have h2 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < (2 : ℝ) ^ (1 / η)), f p = 1 :=
        Finset.prod_eq_one fun p hp => ite_eq_right (Finset.mem_filter.mp hp).2
      rw [h1, h2, mul_one]
    rw [heq]
    have hSsub : S ⊆ Finset.range M := by
      intro p hp
      have hle : p ≤ ⌊(2 : ℝ) ^ (1 / η)⌋₊ := Nat.le_floor (Finset.mem_filter.mp hp).2.le
      exact Finset.mem_range.mpr (by omega)
    exact pow_le_pow_right₀ hK1 ((Finset.card_le_card hSsub).trans (by rw [Finset.card_range]))
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hf_le (Finset.prod_nonneg fun _ _ => by positivity))

/-- Harmonic sum bound `∑_{d=1}^Q 1/d ≤ 1 + log Q`. -/
theorem harmonic_sum_le_one_add_log {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (Q : ℝ) := by
  have h1 : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) = (harmonic Q : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [h1]
  exact harmonic_le_one_add_log Q

/-- Average reciprocal of `φ`: `∑_{d=1}^Q 1/φ(d) ≤ (1 + log Q)^2`. -/
theorem sum_inv_totient_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d : ℝ) ≤ (1 + Real.log (Q : ℝ)) ^ 2 := by
  have h1 : ∀ d ∈ Finset.Icc 1 Q,
      (1 : ℝ) / (Nat.totient d : ℝ) ≤ (d.divisors.card : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hphi : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [div_le_div_iff₀ hphi hdpos, one_mul]
    exact_mod_cast nat_le_card_divisors_mul_totient d
  have htau : ∑ d ∈ Finset.Icc 1 Q, (d.divisors.card : ℝ) / (d : ℝ) ≤ (1 + Real.log (Q : ℝ)) ^ 2 := by
    have hswap : ∑ d ∈ Finset.Icc 1 Q, (d.divisors.card : ℝ) / (d : ℝ) ≤
        (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ)) := by
      have hexp : ∑ d ∈ Finset.Icc 1 Q, (d.divisors.card : ℝ) / (d : ℝ) =
          ∑ d ∈ Finset.Icc 1 Q, ∑ p ∈ d.divisorsAntidiagonal, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hterm : ∀ p ∈ d.divisorsAntidiagonal,
            ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) = (1 : ℝ) / (d : ℝ) := by
          intro p hp
          have hmul : (p.1 : ℝ) * (p.2 : ℝ) = (d : ℝ) := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
          rw [one_div_mul_one_div, hmul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hcard : d.divisorsAntidiagonal.card = d.divisors.card := by
          let emb : ℕ ↪ ℕ × ℕ := ⟨fun u => (u, d / u), fun _ _ h => congrArg Prod.fst h⟩
          rw [← Finset.card_map emb]; congr 1; ext p
          simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_map, Nat.mem_divisors]
          constructor
          · rintro ⟨hmul, hne⟩
            have hp1 : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; exact hne hmul.symm
            exact ⟨p.1, ⟨⟨p.2, hmul.symm⟩, hne⟩,
              Prod.ext rfl (show d / p.1 = p.2 by rw [← hmul, Nat.mul_div_cancel_left _ hp1])⟩
          · rintro ⟨u, ⟨hdvd, hne⟩, rfl⟩; exact ⟨Nat.mul_div_cancel' hdvd, hne⟩
        rw [hcard, mul_one_div]
      rw [hexp, Finset.sum_mul_sum, ← Finset.sum_product']
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro p hp
        obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨hmul, hd0⟩ := Nat.mem_divisorsAntidiagonal.mp hpd
        have hdQ : d ≤ Q := (Finset.mem_Icc.mp hd).2
        have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; exact hd0 hmul.symm
        have hp2 : 1 ≤ p.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; exact hd0 hmul.symm
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp1, (Nat.le_mul_of_pos_right p.1 hp2).trans (hmul.le.trans hdQ)⟩,
           Finset.mem_Icc.mpr ⟨hp2, (Nat.le_mul_of_pos_left p.2 hp1).trans (hmul.le.trans hdQ)⟩⟩
      · intro d₁ _ d₂ _ hne
        show Disjoint d₁.divisorsAntidiagonal d₂.divisorsAntidiagonal
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Nat.mem_divisorsAntidiagonal.mp h1).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp h2).1)
    have hH := harmonic_sum_le_one_add_log hQ
    have hH0 : 0 ≤ ∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    calc _ ≤ (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ)) := hswap
      _ ≤ (1 + Real.log (Q : ℝ)) * (1 + Real.log (Q : ℝ)) :=
          mul_le_mul hH hH hH0 (by linarith [Real.log_nonneg (by exact_mod_cast hQ : (1 : ℝ) ≤ Q)])
      _ = (1 + Real.log (Q : ℝ)) ^ 2 := by ring
  exact (Finset.sum_le_sum h1).trans htau

/-- Elementary divisor-power reciprocal bound: `∑_{d=1}^Q τ(d)^2 / φ(d) ≤ (1 + log Q)^8`.
Used in unconditional `Δ₂` and `M₁ - M₃` without any `X^η` loss! -/
theorem sum_divisors_sq_div_totient_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) ^ 2) / (Nat.totient d : ℝ) ≤
      (1 + Real.log (Q : ℝ)) ^ 8 := by
  have h1 : ∀ d ∈ Finset.Icc 1 Q,
      ((d.divisors.card : ℝ) ^ 2) / (Nat.totient d : ℝ) ≤
        ((divisorMultiplicity 8 d : ℕ) : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hphi : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [div_le_div_iff₀ hphi hdpos]
    have hdt : (d : ℝ) ≤ (d.divisors.card : ℝ) * (d.totient : ℝ) := by
      exact_mod_cast nat_le_card_divisors_mul_totient d
    have hcube : (d.divisors.card : ℝ) ^ 3 ≤ ((divisorMultiplicity 8 d : ℕ) : ℝ) := by
      exact_mod_cast divisors_card_cube_le_tau8 d
    calc (d.divisors.card : ℝ) ^ 2 * (d : ℝ)
        ≤ (d.divisors.card : ℝ) ^ 2 * ((d.divisors.card : ℝ) * (d.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left hdt (by positivity)
      _ = (d.divisors.card : ℝ) ^ 3 * (d.totient : ℝ) := by ring
      _ ≤ ((divisorMultiplicity 8 d : ℕ) : ℝ) * (d.totient : ℝ) :=
          mul_le_mul_of_nonneg_right hcube hphi.le
  have htau8 : ∑ d ∈ Finset.Icc 1 Q, ((divisorMultiplicity 8 d : ℕ) : ℝ) / (d : ℝ) ≤
      (1 + Real.log (Q : ℝ)) ^ 8 := by
    exact (sum_divisorMultiplicity_reciprocal_le 8 Q).trans
      (pow_le_pow_left₀ (harmonic_real_nonneg Q) (harmonic_le_one_add_log Q) 8)
  exact (Finset.sum_le_sum h1).trans htau8

/-- Elementary `∑_{d=1}^Q τ(d) / φ(d) ≤ (1 + log Q)^4`. -/
theorem sum_divisors_div_totient_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ Finset.Icc 1 Q, (d.divisors.card : ℝ) / (Nat.totient d : ℝ) ≤
      (1 + Real.log (Q : ℝ)) ^ 4 := by
  have h1 : ∀ d ∈ Finset.Icc 1 Q,
      (d.divisors.card : ℝ) / (Nat.totient d : ℝ) ≤
        ((divisorMultiplicity 4 d : ℕ) : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hphi : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [div_le_div_iff₀ hphi hdpos]
    have hdt : (d : ℝ) ≤ (d.divisors.card : ℝ) * (d.totient : ℝ) := by
      exact_mod_cast nat_le_card_divisors_mul_totient d
    have hsq : (d.divisors.card : ℝ) ^ 2 ≤ ((divisorMultiplicity 4 d : ℕ) : ℝ) := by
      exact_mod_cast divisors_card_sq_le_tau4 d
    calc (d.divisors.card : ℝ) * (d : ℝ)
        ≤ (d.divisors.card : ℝ) * ((d.divisors.card : ℝ) * (d.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left hdt (Nat.cast_nonneg _)
      _ = (d.divisors.card : ℝ) ^ 2 * (d.totient : ℝ) := by ring
      _ ≤ ((divisorMultiplicity 4 d : ℕ) : ℝ) * (d.totient : ℝ) :=
          mul_le_mul_of_nonneg_right hsq hphi.le
  have htau4 : ∑ d ∈ Finset.Icc 1 Q, ((divisorMultiplicity 4 d : ℕ) : ℝ) / (d : ℝ) ≤
      (1 + Real.log (Q : ℝ)) ^ 4 := by
    exact (sum_divisorMultiplicity_reciprocal_le 4 Q).trans
      (pow_le_pow_left₀ (harmonic_real_nonneg Q) (harmonic_le_one_add_log Q) 4)
  exact (Finset.sum_le_sum h1).trans htau4

/-- Block comparison for a nonnegative monotone function `w : ℕ → ℝ` over an arithmetic
progression `k % q = r % q` in `[A, B]`. -/
theorem abs_mul_sum_modEq_sub_sum_le {q r A B : ℕ} (hq : 1 ≤ q)
    {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_mono : Monotone w) :
    |(q : ℝ) * (∑ k ∈ (Finset.Icc A B).filter (fun k => k % q = r % q), w k) -
      ∑ k ∈ Finset.Icc A B, w k| ≤ (q : ℝ) * w B := by
  by_cases hAB : B < A
  · have hemp : Finset.Icc A B = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hemp, Finset.filter_empty, Finset.sum_empty, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg q) (hw_nn B)
  have hAleB : A ≤ B := not_lt.mp hAB
  let S (j : ℕ) : ℝ := ∑ k ∈ (Finset.Icc A B).filter (fun k => k % q = j), w k
  have hpart : ∑ k ∈ Finset.Icc A B, w k = ∑ j ∈ Finset.range q, S j := by
    have hmaps : ∀ k ∈ Finset.Icc A B, k % q ∈ Finset.range q :=
      fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hq)
    simpa only [S] using (Finset.sum_fiberwise_of_maps_to hmaps w).symm
  have hone : ∀ j₁ < q, ∀ j₂ < q, S j₁ ≤ S j₂ + w B := by
    intro j₁ hj₁ j₂ hj₂
    let δ : ℕ := (j₂ + q - j₁) % q
    have hδlt : δ < q := Nat.mod_lt _ hq
    have hmod_shift : ∀ k : ℕ, k % q = j₁ → (k + δ) % q = j₂ := by
      intro k hk
      have h1 : (k + δ) % q = (k % q + δ % q) % q := Nat.add_mod k δ q
      rw [hk, Nat.mod_eq_of_lt hδlt] at h1
      have h2 : (j₁ + (j₂ + q - j₁) % q) % q = (j₁ + (j₂ + q - j₁)) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h3 : j₁ + (j₂ + q - j₁) = j₂ + q := by omega
      rw [h1, h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt hj₂]
    let s₁ := (Finset.Icc A B).filter (fun k => k % q = j₁)
    let s₂ := (Finset.Icc A B).filter (fun k => k % q = j₂)
    let s₁_in := s₁.filter (fun k => k + δ ≤ B)
    let s₁_out := s₁.filter (fun k => ¬ k + δ ≤ B)
    have hsplit : S j₁ = (∑ k ∈ s₁_in, w k) + (∑ k ∈ s₁_out, w k) :=
      (Finset.sum_filter_add_sum_filter_not s₁ (fun k => k + δ ≤ B) w).symm
    have hin : ∑ k ∈ s₁_in, w k ≤ S j₂ := by
      have himg : s₁_in.image (fun k => k + δ) ⊆ s₂ := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hk1, hkd⟩ := Finset.mem_filter.mp hk
        obtain ⟨hkI, hkmod⟩ := Finset.mem_filter.mp hk1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hkI).1.trans (Nat.le_add_right k δ), hkd⟩,
          hmod_shift k hkmod⟩
      calc ∑ k ∈ s₁_in, w k
          ≤ ∑ k ∈ s₁_in, w (k + δ) := Finset.sum_le_sum fun k _ => hw_mono (Nat.le_add_right k δ)
        _ = ∑ m ∈ s₁_in.image (fun k => k + δ), w m :=
            (Finset.sum_image (fun k₁ _ k₂ _ h => by omega)).symm
        _ ≤ ∑ m ∈ s₂, w m := Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => hw_nn _)
    have hout_card : s₁_out.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k₁ hk₁ k₂ hk₂
      obtain ⟨h1s, h1gt⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨h2s, h2gt⟩ := Finset.mem_filter.mp hk₂
      obtain ⟨h1I, h1m⟩ := Finset.mem_filter.mp h1s
      obtain ⟨h2I, h2m⟩ := Finset.mem_filter.mp h2s
      have h1B : k₁ ≤ B := (Finset.mem_Icc.mp h1I).2
      have h2B : k₂ ≤ B := (Finset.mem_Icc.mp h2I).2
      have hdiff1 : k₁ < B + 1 ∧ B < k₁ + δ := ⟨by omega, by omega⟩
      have hdiff2 : k₂ < B + 1 ∧ B < k₂ + δ := ⟨by omega, by omega⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd : q ∣ k₂ - k₁ := by
          have h1 := Nat.div_add_mod k₁ q
          have h2 := Nat.div_add_mod k₂ q
          refine ⟨k₂ / q - k₁ / q, ?_⟩
          rw [Nat.mul_sub]; omega
        have hle : q ≤ k₂ - k₁ := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hdvd : q ∣ k₁ - k₂ := by
          have h1 := Nat.div_add_mod k₁ q
          have h2 := Nat.div_add_mod k₂ q
          refine ⟨k₁ / q - k₂ / q, ?_⟩
          rw [Nat.mul_sub]; omega
        have hle : q ≤ k₁ - k₂ := Nat.le_of_dvd (by omega) hdvd
        omega
    have hout : ∑ k ∈ s₁_out, w k ≤ w B := by
      calc ∑ k ∈ s₁_out, w k
          ≤ ∑ _k ∈ s₁_out, w B := Finset.sum_le_sum fun k hk =>
              hw_mono (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).2
        _ = (s₁_out.card : ℝ) * w B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * w B := mul_le_mul_of_nonneg_right (by exact_mod_cast hout_card) (hw_nn B)
        _ = w B := one_mul _
    linarith
  have hdiff : ∀ j ∈ Finset.range q, |S (r % q) - S j| ≤ w B := by
    intro j hj
    have hrlt : r % q < q := Nat.mod_lt r hq
    have hjlt : j < q := Finset.mem_range.mp hj
    rw [abs_le]
    exact ⟨by linarith [hone j hjlt (r % q) hrlt], by linarith [hone (r % q) hrlt j hjlt]⟩
  have heq : (q : ℝ) * S (r % q) - ∑ k ∈ Finset.Icc A B, w k =
      ∑ j ∈ Finset.range q, (S (r % q) - S j) := by
    rw [hpart, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change |(q : ℝ) * S (r % q) - ∑ k ∈ Finset.Icc A B, w k| ≤ (q : ℝ) * w B
  rw [heq]
  calc |∑ j ∈ Finset.range q, (S (r % q) - S j)|
      ≤ ∑ j ∈ Finset.range q, |S (r % q) - S j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range q, w B := Finset.sum_le_sum hdiff
    _ = (q : ℝ) * w B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Centered progression discrepancy for a nonnegative monotone function `w` over `[A, B]`
restricted to `k % 2^v = r % 2^v` and odd modulus `d'`. -/
theorem abs_monotone_ap_sub_coprime_le {v d' r b A B : ℕ} (hd'1 : 1 ≤ d') (hodd : Odd d')
    {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_mono : Monotone w) :
    |(∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d'), w k) -
      (∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k) /
        (Nat.totient d' : ℝ)| ≤
    (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w B := by
  have h2v_pos : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
  have hcop_2_d' : Nat.Coprime (2 ^ v) d' :=
    Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h2 => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)))
  let M : ℝ := ∑ k ∈ Finset.Icc A B, w k
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop_2_d' r b
  have hcrt : ∀ k : ℕ, (k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d') ↔
      k % (2 ^ v * d') = c % (2 ^ v * d') := by
    intro k
    have h1 : k % (2 ^ v * d') = c % (2 ^ v * d') ↔ k % 2 ^ v = c % 2 ^ v ∧ k % d' = c % d' :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop_2_d').symm
    rw [h1, hc1, hc2]
  have hap_err :
      |(∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d'), w k) -
        M / ((2 ^ v * d' : ℕ) : ℝ)| ≤ w B := by
    have hq_pos : 1 ≤ 2 ^ v * d' := Nat.mul_pos h2v_pos hd'1
    have hqR : (0 : ℝ) < ((2 ^ v * d' : ℕ) : ℝ) := by exact_mod_cast hq_pos
    have hfilt : (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d') =
        (Finset.Icc A B).filter (fun k => k % (2 ^ v * d') = c % (2 ^ v * d')) := by
      ext k; simp only [Finset.mem_filter, hcrt]
    rw [hfilt]
    have hbnd := abs_mul_sum_modEq_sub_sum_le (r := c) (A := A) (B := B) hq_pos hw_nn hw_mono
    have heq : (∑ k ∈ (Finset.Icc A B).filter (fun k => k % (2 ^ v * d') = c % (2 ^ v * d')), w k) -
        M / ((2 ^ v * d' : ℕ) : ℝ) =
        (((2 ^ v * d' : ℕ) : ℝ) *
          (∑ k ∈ (Finset.Icc A B).filter (fun k => k % (2 ^ v * d') = c % (2 ^ v * d')), w k) - M) /
          ((2 ^ v * d' : ℕ) : ℝ) := by field_simp [hqR.ne']
    rw [heq, abs_div, abs_of_pos hqR, div_le_iff₀ hqR]
    simpa only [mul_comm, M] using hbnd
  have hmob : ∀ k : ℕ, (if Nat.Coprime k d' then (1 : ℝ) else 0) =
      ∑ g ∈ d'.divisors, if g ∣ k then (ArithmeticFunction.moebius g : ℝ) else 0 := by
    intro k
    have hgcd : ∑ g ∈ (Nat.gcd k d').divisors, (ArithmeticFunction.moebius g : ℤ) =
        if Nat.gcd k d' = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd k d'))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))] at h
      have hterm : ∀ g ∈ (Nat.gcd k d').divisors,
          (ArithmeticFunction.moebius g : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (Nat.gcd k d' / g)) =
          (ArithmeticFunction.moebius g : ℤ) := by
        intro g hg
        have hpos : 0 < Nat.gcd k d' / g :=
          Nat.div_pos (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right k hd'1) (Nat.dvd_of_mem_divisors hg))
            (Nat.pos_of_mem_divisors hg)
        simp [ArithmeticFunction.zeta_apply, hpos.ne']
      rw [Finset.sum_congr rfl hterm] at h
      simpa [ArithmeticFunction.one_apply] using h
    have hgcdR : ∑ g ∈ (Nat.gcd k d').divisors, (ArithmeticFunction.moebius g : ℝ) =
        if Nat.Coprime k d' then (1 : ℝ) else 0 := by
      have hcast := congrArg (Int.cast (R := ℝ)) hgcd
      simpa [Nat.Coprime] using hcast
    rw [← hgcdR, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext g
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hgk, hgd⟩, _⟩; exact ⟨⟨hgd, by omega⟩, hgk⟩
    · rintro ⟨⟨hgd, _⟩, hgk⟩
      have hgcd_ne : Nat.gcd k d' ≠ 0 := fun h0 => (by omega : d' ≠ 0) (Nat.gcd_eq_zero_iff.mp h0).2
      exact ⟨⟨hgk, hgd⟩, hgcd_ne⟩
  have hcop_expand :
      (∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k) =
      ∑ g ∈ d'.divisors, (ArithmeticFunction.moebius g : ℝ) *
        ∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % g = 0 % g), w k := by
    have h1 : (∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k) =
        ∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v),
          (if Nat.Coprime k d' then (1 : ℝ) else 0) * w k := by
      have hfilt_eq : (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d') =
          ((Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v)).filter (fun k => Nat.Coprime k d') := by
        ext k; simp only [Finset.mem_filter]; tauto
      rw [hfilt_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [h1]; simp_rw [hmob, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hfilt : ((Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v)).filter (fun k => g ∣ k) =
        (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % g = 0 % g) := by
      ext k; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Nat.zero_mod, Nat.dvd_iff_mod_eq_zero]; tauto
    symm; rw [← hfilt, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  have hphi_mob : ∑ g ∈ d'.divisors, (ArithmeticFunction.moebius g : ℝ) / (g : ℝ) =
      (Nat.totient d' : ℝ) / (d' : ℝ) := by
    have hZ : ∑ g ∈ d'.divisors, (ArithmeticFunction.moebius g : ℤ) * ((d' / g : ℕ) : ℤ) =
        (Nat.totient d' : ℤ) := by
      let φZ : ArithmeticFunction ℤ := ⟨fun n => (Nat.totient n : ℤ), by simp⟩
      have hφζ : φZ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) =
          (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
        ext n
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
          (f := fun a b => φZ a * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))]
        by_cases hn0 : n = 0
        · subst hn0; simp
        have hterm : ∀ a ∈ n.divisors,
            φZ a * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / a)) = (Nat.totient a : ℤ) := by
          intro a ha
          have hpos : 0 < n / a :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors ha))
              (Nat.pos_of_mem_divisors ha)
          simp [φZ, ArithmeticFunction.zeta_apply, hpos.ne']
        rw [Finset.sum_congr rfl hterm]
        change ∑ x ∈ n.divisors, (x.totient : ℤ) = (n : ℤ)
        exact_mod_cast Nat.sum_totient n
      have hμid : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
          (ArithmeticFunction.id : ArithmeticFunction ℤ) = φZ := by
        rw [← hφζ, mul_left_comm, ArithmeticFunction.moebius_mul_coe_zeta, mul_one]
      have hval := congrArg (fun f : ArithmeticFunction ℤ => f d') hμid
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * ((ArithmeticFunction.id : ArithmeticFunction ℤ) b))] at hval
      simpa [φZ] using hval
    have hR : ∑ g ∈ d'.divisors, (ArithmeticFunction.moebius g : ℝ) * ((d' / g : ℕ) : ℝ) =
        (Nat.totient d' : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) hZ
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h
    have hd'pos : (0 : ℝ) < d' := by exact_mod_cast hd'1
    rw [eq_div_iff hd'pos.ne', Finset.sum_mul, ← hR]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hgpos : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_mem_divisors hg
    have hmul : (g : ℝ) * ((d' / g : ℕ) : ℝ) = (d' : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
    field_simp [hgpos.ne']
    rw [mul_assoc, hmul]
  have hcop_err :
      |(∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k) -
        (Nat.totient d' : ℝ) * (M / ((2 ^ v * d' : ℕ) : ℝ))| ≤
      (d'.divisors.card : ℝ) * w B := by
    rw [hcop_expand]
    have hmain_eq : (Nat.totient d' : ℝ) * (M / ((2 ^ v * d' : ℕ) : ℝ)) =
        ∑ g ∈ d'.divisors, (ArithmeticFunction.moebius g : ℝ) * (M / ((2 ^ v * g : ℕ) : ℝ)) := by
      calc (Nat.totient d' : ℝ) * (M / ((2 ^ v * d' : ℕ) : ℝ))
          = ((Nat.totient d' : ℝ) / (d' : ℝ)) * (M / ((2 ^ v : ℕ) : ℝ)) := by push_cast; field_simp
        _ = (∑ g ∈ d'.divisors, (ArithmeticFunction.moebius g : ℝ) / (g : ℝ)) *
              (M / ((2 ^ v : ℕ) : ℝ)) := by rw [hphi_mob]
        _ = ∑ g ∈ d'.divisors, (ArithmeticFunction.moebius g : ℝ) * (M / ((2 ^ v * g : ℕ) : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun g _ => by push_cast; ring
    rw [hmain_eq, ← Finset.sum_sub_distrib]
    calc |∑ g ∈ d'.divisors, _|
        ≤ ∑ g ∈ d'.divisors, |(ArithmeticFunction.moebius g : ℝ) *
            ((∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % g = 0 % g), w k) -
              M / ((2 ^ v * g : ℕ) : ℝ))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun g _ => by rw [← mul_sub]
      _ ≤ ∑ _g ∈ d'.divisors, w B := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
          have hcop_g : Nat.Coprime (2 ^ v) g := hcop_2_d'.coprime_dvd_right (Nat.dvd_of_mem_divisors hg)
          obtain ⟨cg, hcg1, hcg2⟩ := Nat.chineseRemainder hcop_g r 0
          have hcrt_g : ∀ k : ℕ, (k % 2 ^ v = r % 2 ^ v ∧ k % g = 0 % g) ↔
              k % (2 ^ v * g) = cg % (2 ^ v * g) := by
            intro k
            have h1 : k % (2 ^ v * g) = cg % (2 ^ v * g) ↔ k % 2 ^ v = cg % 2 ^ v ∧ k % g = cg % g :=
              (Nat.modEq_and_modEq_iff_modEq_mul hcop_g).symm
            rw [h1, hcg1, hcg2]
          have hqg_pos : 1 ≤ 2 ^ v * g := Nat.mul_pos h2v_pos hg1
          have hqgR : (0 : ℝ) < ((2 ^ v * g : ℕ) : ℝ) := by exact_mod_cast hqg_pos
          have hfilt_g : (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % g = 0 % g) =
              (Finset.Icc A B).filter (fun k => k % (2 ^ v * g) = cg % (2 ^ v * g)) := by
            ext k; simp only [Finset.mem_filter, hcrt_g]
          have hg_err :
              |(∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % g = 0 % g), w k) -
                M / ((2 ^ v * g : ℕ) : ℝ)| ≤ w B := by
            rw [hfilt_g]
            have hbnd := abs_mul_sum_modEq_sub_sum_le (r := cg) (A := A) (B := B) hqg_pos hw_nn hw_mono
            have heq : (∑ k ∈ (Finset.Icc A B).filter (fun k => k % (2 ^ v * g) = cg % (2 ^ v * g)), w k) -
                M / ((2 ^ v * g : ℕ) : ℝ) =
                (((2 ^ v * g : ℕ) : ℝ) *
                  (∑ k ∈ (Finset.Icc A B).filter (fun k => k % (2 ^ v * g) = cg % (2 ^ v * g)), w k) - M) /
                  ((2 ^ v * g : ℕ) : ℝ) := by field_simp [hqgR.ne']
            rw [heq, abs_div, abs_of_pos hqgR, div_le_iff₀ hqgR]
            simpa only [mul_comm, M] using hbnd
          have hmu_le : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := g)
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius g : ℝ)| * _ ≤ 1 * w B :=
                mul_le_mul hmu_le hg_err (abs_nonneg _) zero_le_one
            _ = w B := one_mul _
      _ = (d'.divisors.card : ℝ) * w B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hphi_pos : (0 : ℝ) < Nat.totient d' := by exact_mod_cast Nat.totient_pos.mpr hd'1
  have hcop_div :
      |(∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k) /
          (Nat.totient d' : ℝ) -
        M / ((2 ^ v * d' : ℕ) : ℝ)| ≤ ((d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w B := by
    have heq : (∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k) /
          (Nat.totient d' : ℝ) - M / ((2 ^ v * d' : ℕ) : ℝ) =
        ((∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k) -
          (Nat.totient d' : ℝ) * (M / ((2 ^ v * d' : ℕ) : ℝ))) / (Nat.totient d' : ℝ) := by
      field_simp [hphi_pos.ne']
    rw [heq, abs_div, abs_of_pos hphi_pos, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcop_err hphi_pos.le
  have hcomb :
      (∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d'), w k) -
      (∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k) /
        (Nat.totient d' : ℝ) =
      ((∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d'), w k) -
        M / ((2 ^ v * d' : ℕ) : ℝ)) -
      ((∑ k ∈ (Finset.Icc A B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k) /
        (Nat.totient d' : ℝ) - M / ((2 ^ v * d' : ℕ) : ℝ)) := by ring
  rw [hcomb]
  calc _ ≤ _ + _ := abs_sub _ _
    _ ≤ w B + ((d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w B := add_le_add hap_err hcop_div
    _ = (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w B := by ring

end
end Bfi47
