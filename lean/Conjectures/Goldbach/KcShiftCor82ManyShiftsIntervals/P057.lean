import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P037
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Stmts.
Source SHA256 2118ffd1e710034cab8da23d5f3c4d57e5a6de7550f9ba7675d03ad853b1541a; Git blob 64ecba51f73d55b85d683ebe423f5a7f9aae71a0.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Type I part: the main-term block (Steps 4 and 5 of Proposition I.8.3 at the shift)

`Bp z U n` is the sum `B(v)` of Step 4, formed with all pairs `(d, ℓ)` (the pairs with
`(d, ℓ) > 1` are kept, see scratch/KST1/notes.md).  The block `B5Stmt` says
`V_a B(v) = S_a(N) + O(L^(-A))` uniformly in `v ≤ x` and in the multipliers `a` whose prime
factors lie in `(|N|, z]`.  It is the shifted form of `TIMain` of KcOmegaSatheTarget
(Lemma I.8.4 with `x` in the place of `N` in its ranges, and `E_z` in the place of `E`).
-/

namespace KcShiftP71.TypeI

open Finset

/-- `B(v)` of Step 4 (with `U₀ = V₀ = U`). -/
noncomputable def Bp (z U : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (Nat.floor U), nuz z d / (d.totient : ℝ) *
      (Real.log (n : ℝ) - Real.log (d : ℝ)) -
    ∑ d ∈ Icc 1 (Nat.floor U), ∑ ℓ ∈ Icc 1 (Nat.floor U),
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) /
        ((d * ℓ).totient : ℝ)

/-- The main-term block: `V_a B(v) = S_a(N) + O(L^(-A))`. -/
def B5Stmt : Prop :=
  ∀ ζ' : ℝ, 0 < ζ' → ζ' < 1 → ∀ A : ℝ, 0 < A → ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ a : ℕ, 1 ≤ a → Nat.Coprime a N.natAbs →
    (∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (Real.log x ^ ζ')) →
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
    |VaZ (Real.exp (Real.log x ^ ζ')) N a *
        Bp (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) n - Sa N a| ≤
      C * Real.log x ^ (-A)

end KcShiftP71.TypeI

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.GenBrun.
Source SHA256 18bce7364a0799f888460be90cc4c839e25f41c7356581b253086ee4ab038756; Git blob b168d1c6bba57b0f37f81ba1fae48362af7dadce.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-!
# Step 2 of Proposition I.8.3 at the shift, pointwise in `v`

For `v = a q + N` (with (7.1)) and a rough divisor `h` of `v`,
`R_z(v / h) = Σ_(e ∣ Π_a, e ∣ v, ω(e) ≤ R) μ(e) + O(#{e ∣ Π_a : e ∣ v, ω(e) = R + 1})`,
and for `e ∣ Π_a` the conditions `h ∣ v`, `e ∣ v` combine to `h e ∣ v`.
-/

namespace KcShiftP71.TypeI

open Finset

/-- A rough number is prime to every divisor of `Π_a`. -/
theorem coprime_of_rough_of_dvd_Pia (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (a : ℕ) {h e : ℕ}
    (hh : h ≠ 0) (hR : Rz z h = 1) (he : e ∣ Pia z N a) : Nat.Coprime h e := by
  apply Nat.coprime_of_dvd
  intro p hp hph hpe
  have h1 := (Rz_eq_one_iff z hh).mp hR p hp hph
  have h2 := ((prime_dvd_Pia_iff z hz N a p hp).mp (hpe.trans he)).1
  linarith

/-- The divisors of `gcd(v, Π)` are the divisors of `Π` dividing `v`. -/
theorem divisors_gcd_eq (v P : ℕ) (hP : P ≠ 0) :
    (Nat.gcd v P).divisors = P.divisors.filter (fun e => e ∣ v) := by
  ext e
  rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨h1, _⟩
    exact ⟨⟨h1.trans (Nat.gcd_dvd_right v P), hP⟩, h1.trans (Nat.gcd_dvd_left v P)⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨Nat.dvd_gcd h2 h1, Nat.gcd_ne_zero_right hP⟩

theorem Pia_ne_zero (z : ℝ) (N : ℤ) (a : ℕ) : Pia z N a ≠ 0 :=
  (squarefree_Pia z N a).ne_zero

/-- Brun's truncation for `1_((v, Π) = 1)`. -/
theorem brun_coprime (z : ℝ) (N : ℤ) (a v R : ℕ) :
    |(∑ e ∈ (Pia z N a).divisors.filter (fun e => e ∣ v ∧ e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ)) - (if Nat.Coprime v (Pia z N a) then 1 else 0)| ≤
      (((Pia z N a).divisors.filter (fun e => e ∣ v ∧ e.primeFactors.card = R + 1)).card : ℝ) := by
  have hP := Pia_ne_zero z N a
  have hsq : Squarefree (Nat.gcd v (Pia z N a)) :=
    (squarefree_Pia z N a).squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have hb := brun_truncation hsq R
  rw [divisors_gcd_eq v _ hP, Finset.filter_filter, Finset.filter_filter] at hb
  have hc : (Nat.gcd v (Pia z N a) = 1) = Nat.Coprime v (Pia z N a) := rfl
  simp only [hc] at hb
  exact hb

/-- Step 2 at one `v` and one rough modulus `h`. -/
theorem step2_point (z : ℝ) (hz : 0 ≤ z) {a q : ℕ} {N : ℤ} (hN : N ≠ 0)
    (hcop : Nat.Coprime a N.natAbs) (hq : q.Prime) (hqN : N.natAbs < q)
    {v h : ℕ} (hv : (v : ℤ) = (a : ℤ) * (q : ℤ) + N) (hv0 : v ≠ 0) (hh0 : h ≠ 0)
    (hR : Rz z h = 1) (R : ℕ) (ω : ℝ) :
    |(if h ∣ v then ω * Rz z (v / h) else 0) -
        ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
          (ArithmeticFunction.moebius e : ℝ) * (if h * e ∣ v then ω else 0)| ≤
      ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card = R + 1),
        (if h * e ∣ v then |ω| else 0) := by
  have hP := Pia_ne_zero z N a
  -- `h e ∣ v ↔ h ∣ v ∧ e ∣ v` for `e ∣ Π`
  have hiff : ∀ e ∈ (Pia z N a).divisors, (h * e ∣ v ↔ h ∣ v ∧ e ∣ v) := by
    intro e he
    have hc := coprime_of_rough_of_dvd_Pia z hz N a hh0 hR (Nat.dvd_of_mem_divisors he)
    constructor
    · intro hd
      exact ⟨(Dvd.intro e rfl).trans hd, (Dvd.intro_left h rfl).trans hd⟩
    · rintro ⟨h1, h2⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h1 h2
  by_cases hhv : h ∣ v
  · rw [if_pos hhv, Rz_quot_eq z hz hN hcop hq hqN hv hv0 hhv hR]
    have e1 : ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ) * (if h * e ∣ v then ω else 0) =
        ω * ∑ e ∈ (Pia z N a).divisors.filter (fun e => e ∣ v ∧ e.primeFactors.card ≤ R),
          (ArithmeticFunction.moebius e : ℝ) := by
      rw [Finset.mul_sum, ← Finset.filter_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h1 : e.primeFactors.card ≤ R <;> by_cases h2 : e ∣ v <;>
        simp [h1, h2, hhv, hiff e he] <;> ring
    have e2 : ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card = R + 1),
        (if h * e ∣ v then |ω| else 0) =
        |ω| * (((Pia z N a).divisors.filter
          (fun e => e ∣ v ∧ e.primeFactors.card = R + 1)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, ← Finset.filter_filter,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h1 : e.primeFactors.card = R + 1 <;> by_cases h2 : e ∣ v <;>
        simp [h1, h2, hhv, hiff e he]
    rw [e1, e2, ← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (brun_coprime z N a v R) (abs_nonneg ω)
  · rw [if_neg hhv]
    have hz0 : ∀ e ∈ (Pia z N a).divisors, ¬ h * e ∣ v := fun e he hd =>
      hhv ((hiff e he).mp hd).1
    rw [Finset.sum_eq_zero (fun e he => by
      rw [if_neg (hz0 e (Finset.mem_filter.mp he).1), mul_zero])]
    rw [sub_zero, abs_zero]
    exact Finset.sum_nonneg (fun e _ => by split_ifs <;> simp)

end KcShiftP71.TypeI

end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Trivial.
Source SHA256 124daa4b65a04891be09ebc9b20646dd4c14ca0ca914c1f09e9318abdc1733a4; Git blob 643c712b3e8a182de30617b098f82260ccc28ec0.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-!
# The trivial case of Proposition 7.1 (H1)

`KcShiftP71.trivialCase : TrivialCaseStmt`: both `lhs71` and `main71` are `O(x log x)`.

* For a fixed `a ∈ A` and `q`, at most one `p` satisfies `p - N = a q`, and then `log p ≤ log x`,
  `q ≥ 1`, `a q ≤ x + |N|`; so the `a`-term of `lhs71` is at most `log x · (x + |N|) / a`.
* `|S_a(N)| ≤ |𝔖(N)| 2^k` since every factor `(p-1)/(p-2)` lies in `[0, 2]`.
* `∑_(a ∈ A) 1/a ≤ V` (Struct.sum_inv_le_V) and `V ≤ c^k` with `c = log 2 + 2 C / log 2`,
  from Mertens' second theorem (BinaryShiftOrderTail, ErdosStraus.PrimeEstimates.Mertens).
-/

namespace KcShiftP71

open Finset

/-- The number of `q` with `1 ≤ q` and `a q ≤ T` is at most `T / a`. -/
theorem card_q_le (a : ℕ) (ha : 1 ≤ a) (T : ℝ) (hT : 0 ≤ T) (s : Finset ℕ) :
    ((s.filter (fun q : ℕ => 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T)).card : ℝ) ≤ T / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hsub : s.filter (fun q : ℕ => 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T) ⊆ Icc 1 (Nat.floor (T / a)) := by
    intro q hq
    rw [mem_filter] at hq
    rw [mem_Icc]
    refine ⟨hq.2.1, Nat.le_floor ?_⟩
    rw [le_div_iff₀ ha']
    linarith [hq.2.2]
  have h1 := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  calc ((s.filter (fun q : ℕ => 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T)).card : ℝ)
      ≤ (Nat.floor (T / a) : ℝ) := by exact_mod_cast h1
    _ ≤ T / a := Nat.floor_le (div_nonneg hT ha'.le)

/-- One mark interval: `V_i ≤ log 2 + 2 C / log 2`. -/
theorem markSum_le (C : ℝ) (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊x⌋₊ -
        (Real.log (Real.log x) + ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant)| ≤
        C / Real.log x)
    (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) (hlam : Real.log 2 ≤ lam ((i : ℕ) + 1)) :
    ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ) ≤ Real.log 2 + 2 * C / Real.log 2 := by
  set y := Real.exp (lam ((i : ℕ) + 1)) with hy
  have hy2 : (2 : ℝ) ≤ y := by
    rw [hy, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr hlam
  have hyy : Real.exp (2 * lam ((i : ℕ) + 1)) = y ^ 2 := by
    rw [hy, sq, ← Real.exp_add]; ring_nf
  have hy0 : 0 < y := by linarith
  have hy2le : y ≤ y ^ 2 := by nlinarith
  have hsub : markSet71 k lam i ⊆
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y ^ 2⌋₊ \
        ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y⌋₊ := by
    intro ℓ hℓ
    simp only [markSet71, mem_filter] at hℓ
    obtain ⟨_, hp, hlo, hhi⟩ := hℓ
    rw [hyy] at hhi
    rw [mem_sdiff, ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
      ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
    refine ⟨⟨hp, Nat.le_floor hhi⟩, fun h => ?_⟩
    have h1 : (ℓ : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h.2
    have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
    linarith
  have hsubP : ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y⌋₊ ⊆
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y ^ 2⌋₊ := by
    intro p hp
    rw [ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo] at hp ⊢
    exact ⟨hp.1, le_trans hp.2 (Nat.floor_le_floor hy2le)⟩
  have hle1 : ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ) ≤
      ∑ ℓ ∈ ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y ^ 2⌋₊ \
        ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y⌋₊, (1 : ℝ) / (ℓ : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [sum_sdiff_eq_sub hsubP] at hle1
  have hA := hM (y ^ 2) (by nlinarith)
  have hB := hM y hy2
  unfold ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum at hA hB
  have hlogy : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogy0 : 0 < Real.log y := by linarith
  have hlog2y : Real.log (y ^ 2) = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log (y ^ 2)) = Real.log 2 + Real.log (Real.log y) := by
    rw [hlog2y, Real.log_mul (by norm_num) hlogy0.ne']
  rw [hll, hlog2y] at hA
  have hc1 : C / (2 * Real.log y) ≤ C / Real.log 2 := by
    apply div_le_div_of_nonneg_left hC.le hl2; linarith
  have hc2 : C / Real.log y ≤ C / Real.log 2 := div_le_div_of_nonneg_left hC.le hl2 hlogy
  have hA' := (abs_le.mp hA).2
  have hB' := (abs_le.mp hB).1
  have h2C : 2 * C / Real.log 2 = C / Real.log 2 + C / Real.log 2 := by ring
  linarith

/-- `V ≤ c^k`. -/
theorem Vmass_le (C : ℝ) (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊x⌋₊ -
        (Real.log (Real.log x) + ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant)| ≤
        C / Real.log x)
    (k : ℕ) (lam : ℕ → ℝ) (hlam : ∀ i : Fin k, Real.log 2 ≤ lam ((i : ℕ) + 1)) :
    Vmass71 k lam ≤ (Real.log 2 + 2 * C / Real.log 2) ^ k := by
  unfold Vmass71
  calc ∏ i : Fin k, ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ)
      ≤ ∏ _i : Fin k, (Real.log 2 + 2 * C / Real.log 2) :=
        prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => by positivity))
          (fun i _ => markSum_le C hC hM k lam i (hlam i))
    _ = (Real.log 2 + 2 * C / Real.log 2) ^ k := by
        rw [prod_const, card_univ, Fintype.card_fin]

/-- `|S_a(N)| ≤ |𝔖(N)| 2^k` for `a` with `k` prime factors. -/
theorem abs_Sa_le (N : ℤ) (a : ℕ) :
    |Sa N a| ≤ |Ser N| * 2 ^ a.primeFactors.card := by
  unfold Sa
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hf : ∀ p ∈ a.primeFactors,
      0 ≤ (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ∧
        (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤ 2 := by
    intro p _
    split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h
      have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      refine ⟨div_nonneg (by linarith) hp2.le, ?_⟩
      rw [div_le_iff₀ hp2]; linarith
    · norm_num
  rw [abs_of_nonneg (prod_nonneg (fun p hp => (hf p hp).1))]
  calc ∏ p ∈ a.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
      ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) :=
        prod_le_prod₀ (fun p hp => (hf p hp).1) (fun p hp => (hf p hp).2)
    _ = 2 ^ a.primeFactors.card := prod_const _

/-- The `(a, q)` term of `lhs71`. -/
theorem lhs_aq_le (x : ℝ) (hx : 1 ≤ x) (N : ℤ) (a q : ℕ) (W : ℝ → ℝ)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ 1) (u v : ℕ → ℝ) (hv : v a ≤ x) (s : Finset ℕ) :
    ∑ p ∈ s, (if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧
        (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) ≤
      Real.log x * (if 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ x + (N.natAbs : ℝ) then 1 else 0) := by
  classical
  rw [← sum_filter]
  set F := s.filter (fun p => Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧
        (p : ℤ) - N = (a : ℤ) * (q : ℤ)) with hF
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  rcases F.eq_empty_or_nonempty with hE | ⟨p0, hp0⟩
  · rw [hE, sum_empty]
    split_ifs <;> simp [hlx]
  · have hp0' := (mem_filter.mp hp0).2
    obtain ⟨hp0p, hq, _, hp0v, hp0e⟩ := hp0'
    have hcond : 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ x + (N.natAbs : ℝ) := by
      refine ⟨hq.one_lt.le, ?_⟩
      have he : ((a : ℝ) * (q : ℝ)) = (p0 : ℝ) - (N : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hp0e
        push_cast at this
        linarith
      have hN : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have : |(N : ℝ)| = (N.natAbs : ℝ) := by
          rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← this]; exact neg_le_abs _
      linarith
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), mul_one]
    have hone : F.card ≤ 1 := by
      rw [card_le_one]
      intro p hp p' hp'
      have e1 := (mem_filter.mp hp).2.2.2.2.2
      have e2 := (mem_filter.mp hp').2.2.2.2.2
      have : (p : ℤ) = (p' : ℤ) := by linarith
      exact_mod_cast this
    have hterm : ∀ p ∈ F, Real.log (p : ℝ) * W (q : ℝ) ≤ Real.log x := by
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.1.one_lt.le
      have hlp : Real.log (p : ℝ) ≤ Real.log x :=
        Real.log_le_log (by linarith) (le_trans hpp.2.2.2.1 hv)
      have hl0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
      have := hW (q : ℝ)
      nlinarith
    calc ∑ p ∈ F, Real.log (p : ℝ) * W (q : ℝ) ≤ F.card • Real.log x := sum_le_card_nsmul _ _ _ hterm
      _ ≤ 1 • Real.log x := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hone) hlx
      _ = Real.log x := one_smul _ _

/-- The `(a, q)` term of `main71` (without `S_a`). -/
theorem main_aq_le (x : ℝ) (N : ℤ) (a q : ℕ) (W : ℝ → ℝ)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ 1) (u v : ℕ → ℝ) (hv : v a ≤ x) :
    0 ≤ (if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
        then W (q : ℝ) else 0) ∧
    (if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
        then W (q : ℝ) else 0) ≤
      (if 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ x + (N.natAbs : ℝ) then 1 else 0) := by
  split_ifs with h1 h2 h2
  · exact hW _
  · exfalso
    apply h2
    refine ⟨h1.1.one_lt.le, ?_⟩
    have hN : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
      have : |(N : ℝ)| = (N.natAbs : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← this]; exact neg_le_abs _
    linarith [h1.2.2]
  · norm_num
  · norm_num

theorem trivialCase : TrivialCaseStmt := by
  classical
  intro θ₂ k hθ₂ _ hk B₀ hB₀ N hN _
  obtain ⟨Cm, hCm, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  set c := Real.log 2 + 2 * Cm / Real.log 2 with hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨2 * (1 + |Ser N| * 2 ^ k) * c ^ k + 1, by positivity,
    max (Real.exp (Real.exp 1)) (max (N.natAbs : ℝ) 3), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro x hx lam hfam W u v hWJ
  obtain ⟨hWb, _, hJ⟩ := hWJ
  obtain ⟨hl1, _, hsep⟩ := hfam
  have hxe : Real.exp (Real.exp 1) ≤ x := le_trans (le_max_left _ _) hx
  have hxN : (N.natAbs : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hlx : 1 ≤ Real.log (Real.log x) := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hxe
    rw [Real.le_log_iff_exp_le (by linarith [Real.add_one_le_exp (1 : ℝ)])]; exact h1
  have hLx : 1 ≤ Real.log x := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hxe
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlam1 : 2 ≤ lam 1 := by nlinarith
  have hadm : KcShiftP71.TypeI.Adm k lam := ⟨by linarith, hsep⟩
  have hlamI : ∀ i : Fin k, Real.log 2 ≤ lam ((i : ℕ) + 1) := by
    intro i
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [h0]; linarith
    · have := KcShiftP71.TypeI.lam_mono hadm 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega)
      linarith
  have hV := Vmass_le Cm hCm hM k lam hlamI
  have hA : ∀ a ∈ Aset71 k lam, InA71 k lam a := fun a ha => (mem_filter.mp ha).2
  have hA1 : ∀ a ∈ Aset71 k lam, 1 ≤ a := fun a ha => (mem_Icc.mp (mem_filter.mp ha).1).1
  have hinv := KcShiftP71.TypeI.sum_inv_le_V hadm (Aset71 k lam) hA
  set T := x + (N.natAbs : ℝ) with hT
  have hT0 : 0 ≤ T := by positivity
  -- the count of q for a given a
  have hcnt : ∀ a ∈ Aset71 k lam,
      ∑ q ∈ rng x N, (if 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T then (1 : ℝ) else 0) ≤ T * (1 / (a : ℝ)) := by
    intro a ha
    rw [sum_boole]
    have := card_q_le a (hA1 a ha) T hT0 (rng x N)
    rw [mul_one_div]; exact this
  -- lhs
  have hlhs0 : 0 ≤ lhs71 x N k lam W u v := by
    unfold lhs71
    refine sum_nonneg fun a _ => sum_nonneg fun p _ => sum_nonneg fun q _ => ?_
    split_ifs with h
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)) (hWb _).1
    · exact le_rfl
  have hlhs : lhs71 x N k lam W u v ≤ Real.log x * (T * Vmass71 k lam) := by
    unfold lhs71
    calc ∑ a ∈ Aset71 k lam, ∑ p ∈ rng x N, ∑ q ∈ rng x N, _
        = ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N, ∑ p ∈ rng x N,
            (if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧
              (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) :=
          sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
            Real.log x * (if 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T then (1 : ℝ) else 0) :=
          sum_le_sum fun a ha => sum_le_sum fun q _ =>
            lhs_aq_le x (by linarith) N a q W hWb u v (hJ a ha).2.2 _
      _ = Real.log x * ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
            (if 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T then (1 : ℝ) else 0) := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [mul_sum]
      _ ≤ Real.log x * ∑ a ∈ Aset71 k lam, T * (1 / (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hcnt) (by linarith)
      _ ≤ Real.log x * (T * Vmass71 k lam) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hT0) (by linarith)
  -- main
  have hmain : |main71 x N k lam W u v| ≤ (|Ser N| * 2 ^ k) * (T * Vmass71 k lam) := by
    unfold main71
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc ∑ a ∈ Aset71 k lam, |Sa N a * ∑ q ∈ rng x N, _|
        ≤ ∑ a ∈ Aset71 k lam, (|Ser N| * 2 ^ k) * (T * (1 / (a : ℝ))) := by
          refine sum_le_sum fun a ha => ?_
          rw [abs_mul]
          have hcard : a.primeFactors.card = k := (hA a ha).2.1
          have hS := abs_Sa_le N a
          rw [hcard] at hS
          have hbd := fun q => main_aq_le x N a q W hWb u v (hJ a ha).2.2
          have hsum0 : 0 ≤ ∑ q ∈ rng x N,
              (if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
                (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0) :=
            sum_nonneg fun q _ => (hbd q).1
          rw [abs_of_nonneg hsum0]
          apply mul_le_mul hS _ hsum0 (by positivity)
          exact le_trans (sum_le_sum fun q _ => (hbd q).2) (hcnt a ha)
      _ = (|Ser N| * 2 ^ k) * (T * ∑ a ∈ Aset71 k lam, 1 / (a : ℝ)) := by
          rw [mul_sum, mul_sum]
      _ ≤ (|Ser N| * 2 ^ k) * (T * Vmass71 k lam) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hT0) (by positivity)
  have hVn : 0 ≤ Vmass71 k lam := prod_nonneg fun i _ => sum_nonneg fun _ _ => by positivity
  have hT2 : T ≤ 2 * x := by rw [hT]; linarith
  have hTV : T * Vmass71 k lam ≤ 2 * x * c ^ k :=
    mul_le_mul hT2 hV hVn (by positivity)
  have hS0 : 0 ≤ |Ser N| * 2 ^ k := by positivity
  calc |lhs71 x N k lam W u v - main71 x N k lam W u v|
      ≤ |lhs71 x N k lam W u v| + |main71 x N k lam W u v| := abs_sub _ _
    _ ≤ Real.log x * (T * Vmass71 k lam) + (|Ser N| * 2 ^ k) * (T * Vmass71 k lam) := by
        rw [abs_of_nonneg hlhs0]; linarith
    _ ≤ Real.log x * (2 * x * c ^ k) + (|Ser N| * 2 ^ k) * (2 * x * c ^ k) := by
        have h1 := mul_le_mul_of_nonneg_left hTV (by linarith : (0 : ℝ) ≤ Real.log x)
        have h2 := mul_le_mul_of_nonneg_left hTV hS0
        linarith
    _ ≤ (2 * (1 + |Ser N| * 2 ^ k) * c ^ k + 1) * x * Real.log x := by
        have hxc : 0 ≤ x * c ^ k := by positivity
        have h3 : (|Ser N| * 2 ^ k) * (2 * x * c ^ k) ≤
            (|Ser N| * 2 ^ k) * (2 * x * c ^ k) * Real.log x := by
          have : 0 ≤ (|Ser N| * 2 ^ k) * (2 * x * c ^ k) := by positivity
          nlinarith
        have h4 : 0 ≤ x * Real.log x := by positivity
        nlinarith

end KcShiftP71

end SourcePart003

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Reduce.
Source SHA256 643ceff5daba61771b3ad8f8a8692619cf0f3ba2a6a21f5d0f7adadd5a6a3e4a; Git blob 25d445b774e7de21a489792fd7a88bc2f5ab054a.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart004

/-!
# Type I part: reduction to one multiplier at a time

`T₁(F) - T₂(F) = Σ_n F(n) Φ(n)`, where `Φ(n)` collects the divisors `h = d` or `h = dℓ` of `n`
(the five steps of Proposition I.8.3 all work at a fixed `v = n`).  For the function `F` of the
proof of Proposition 7.1, `Σ_n F(n) Φ(n) = V⁻¹ Σ_a Σ_q G_a(q) Φ(aq + N)`, so that the claim (7.2)
reduces to an estimate for each `a ∈ A` separately.
-/

namespace KcShiftP71.TypeI

open Finset

/-- The weight of `n` in `T₁ - T₂`. -/
noncomputable def Phi (z U V : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (Nat.floor U),
      (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0) -
    ∑ d ∈ Icc 1 (Nat.floor U), ∑ ℓ ∈ Icc 1 (Nat.floor V),
      (if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0)

/-- Reindexing `g ↦ h g`. -/
theorem sum_mul_reindex (X h : ℕ) (hh : 1 ≤ h) (ψ F : ℕ → ℝ)
    (hF : ∀ m, F m ≠ 0 → 1 ≤ m ∧ m ≤ X) :
    ∑ g ∈ Icc 1 X, ψ g * F (h * g) =
      ∑ n ∈ Icc 1 X, (if h ∣ n then ψ (n / h) * F n else 0) := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 X) (fun g => h * g ≤ X)]
  have hz : ∑ g ∈ (Icc 1 X).filter (fun g => ¬ h * g ≤ X), ψ g * F (h * g) = 0 := by
    apply Finset.sum_eq_zero
    intro g hg
    rw [Finset.mem_filter] at hg
    by_cases hF0 : F (h * g) = 0
    · rw [hF0, mul_zero]
    · exact absurd (hF _ hF0).2 hg.2
  rw [hz, add_zero]
  apply Finset.sum_nbij' (fun g => h * g) (fun n => n / h)
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    refine ⟨⟨?_, hg.2⟩, Dvd.intro g rfl⟩
    nlinarith [hg.1.1]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨hn1, hnX⟩, c, rfl⟩ := hn
    have hc : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; simp at hn1
      · exact h0
    rw [Nat.mul_div_cancel_left c (by omega)]
    refine ⟨⟨hc, ?_⟩, hnX⟩
    nlinarith
  · intro g _
    exact Nat.mul_div_cancel_left g (by omega)
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro g _
    rw [Nat.mul_div_cancel_left g (by omega)]

/-- `T₁(F) - T₂(F) = Σ_n F(n) Φ(n)` for `F` supported on `[1, X]`. -/
theorem T1_sub_T2_eq (X : ℕ) (z U V : ℝ) (F : ℕ → ℝ) (hF : ∀ m, F m ≠ 0 → 1 ≤ m ∧ m ≤ X) :
    T1 X z U F - T2 X z U V F = ∑ n ∈ Icc 1 X, F n * Phi z U V n := by
  have h1 : T1 X z U F = ∑ n ∈ Icc 1 X, F n * ∑ d ∈ Icc 1 (Nat.floor U),
      (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0) := by
    unfold T1
    have e : ∀ d ∈ Icc 1 (Nat.floor U), nuz z d *
        ∑ g ∈ Icc 1 X, Rz z g * Real.log (g : ℝ) * F (d * g) =
        ∑ n ∈ Icc 1 X, F n *
          (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [sum_mul_reindex X d hd1 (fun g => Rz z g * Real.log (g : ℝ)) F hF, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
  have h2 : T2 X z U V F = ∑ n ∈ Icc 1 X, F n * ∑ d ∈ Icc 1 (Nat.floor U),
      ∑ ℓ ∈ Icc 1 (Nat.floor V),
      (if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0) := by
    unfold T2
    have e : ∀ d ∈ Icc 1 (Nat.floor U), ∀ ℓ ∈ Icc 1 (Nat.floor V),
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) *
          ∑ g ∈ Icc 1 X, Rz z g * F (d * ℓ * g) =
        ∑ n ∈ Icc 1 X, F n *
          (if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) *
            ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0) := by
      intro d hd ℓ hℓ
      have hd1 : 1 ≤ d * ℓ :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := (Finset.mem_Icc.mp hd).1; omega)
          (by have := (Finset.mem_Icc.mp hℓ).1; omega))
      rw [sum_mul_reindex X (d * ℓ) hd1 (fun g => Rz z g) F hF, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun ℓ hℓ => e d hd ℓ hℓ))]
    rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold Phi
  ring

/-- The weight of the pair `(a, q)`: `W(q)` if `q` is prime and `aq + N ∈ J_a`. -/
noncomputable def Gw (N : ℤ) (W : ℝ → ℝ) (u v : ℕ → ℝ) (a q : ℕ) : ℝ :=
  if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
  then W (q : ℝ) else 0

theorem F71_support {x : ℝ} (hx : 0 < x) {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ}
    {u v : ℕ → ℝ} (hWJ : WJ71 x k lam W u v) :
    ∀ n, F71 x N k lam W u v n ≠ 0 → 1 ≤ n ∧ n ≤ Nat.floor x := by
  intro n hn
  unfold F71 at hn
  obtain ⟨a, ha, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hc : Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a := by
    by_contra h
    exact hq (if_neg h)
  obtain ⟨hu, -, hv⟩ := (hWJ.2.2 a ha)
  have hpos : 0 < 4 * x ^ (3 / 4 : ℝ) := by positivity
  refine ⟨?_, Nat.le_floor (by linarith [hc.2.2.2])⟩
  have : (0 : ℝ) < n := by linarith [hc.2.2.1]
  exact_mod_cast this

/-- `Σ_n F(n) Φ(n) = V⁻¹ Σ_a Σ_q G_a(q) Φ(aq + N)`. -/
theorem sum_F71_mul {x : ℝ} (hx : 0 < x) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ)
    (u v : ℕ → ℝ) (hWJ : WJ71 x k lam W u v) (Φ : ℕ → ℝ) :
    ∑ n ∈ Icc 1 (Nat.floor x), F71 x N k lam W u v n * Φ n =
      (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
        Gw N W u v a q * Φ (Int.toNat ((a : ℤ) * (q : ℤ) + N)) := by
  unfold F71
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  obtain ⟨hu, -, hv⟩ := (hWJ.2.2 a ha)
  have hpos : 0 < 4 * x ^ (3 / 4 : ℝ) := by positivity
  unfold Gw
  by_cases hG : (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
      (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
  · rw [if_pos hG]
    set m : ℕ := Int.toNat ((a : ℤ) * (q : ℤ) + N) with hm
    have hzpos : (0 : ℝ) < (a : ℝ) * (q : ℝ) + (N : ℝ) := by linarith [hG.2.1]
    have hzint : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; exact hzpos
      exact_mod_cast this
    have hmZ : (m : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hzint.le
    have hmR : (m : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
      have : ((m : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hmZ]
      push_cast at this
      exact this
    have hmem : m ∈ Icc 1 (Nat.floor x) := by
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.le_floor (by rw [hmR]; linarith [hG.2.2])⟩
      have : (0 : ℝ) < m := by rw [hmR]; exact hzpos
      exact_mod_cast this
    have hiff : ∀ n : ℕ, (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧
        (n : ℝ) ≤ v a) ↔ n = m := by
      intro n
      constructor
      · rintro ⟨-, h, -⟩
        have : (n : ℤ) = (m : ℤ) := by rw [hmZ]; linarith
        exact_mod_cast this
      · rintro rfl
        refine ⟨hG.1, by rw [hmZ]; ring, by rw [hmR]; exact hG.2.1, by rw [hmR]; exact hG.2.2⟩
    have e : ∀ n ∈ Icc 1 (Nat.floor x),
        (1 / Vmass71 k lam) * (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
          u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then W (q : ℝ) else 0) * Φ n =
        if m = n then (1 / Vmass71 k lam) * (W (q : ℝ) * Φ m) else 0 := by
      intro n _
      by_cases hn : n = m
      · subst hn
        rw [if_pos ((hiff _).mpr rfl), if_pos rfl]
        ring
      · rw [if_neg (fun h => hn ((hiff n).mp h)), if_neg (fun h => hn h.symm)]
        ring
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq, if_pos hmem]
  · rw [if_neg hG, zero_mul, mul_zero]
    apply Finset.sum_eq_zero
    intro n _
    rw [if_neg]
    · ring
    · rintro ⟨hq, h, h1, h2⟩
      apply hG
      have hnR : (n : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
        have : ((n : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [h]; ring
        push_cast at this
        exact this
      exact ⟨hq, by rw [← hnR]; exact h1, by rw [← hnR]; exact h2⟩

/-- The per-multiplier form of (7.2). -/
def PerAStmt : Prop :=
  ∀ (θ₂ ζ' : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ' → ζ' < 1 → 1 ≤ k →
  ∀ B₀ : ℝ, 2 ≤ B₀ → ∀ A : ℝ, 0 < A →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
  ∀ a ∈ Aset71 k lam,
    |∑ q ∈ rng x N, Gw N W u v a q *
        (Phi (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
          (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)| ≤
      C₀ * x * Real.log x ^ (-A) / (a : ℝ)

theorem Vmass71_nonneg (k : ℕ) (lam : ℕ → ℝ) : 0 ≤ Vmass71 k lam := by
  unfold Vmass71
  exact Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun ℓ _ => by positivity))

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- (7.2) follows from its per-multiplier form. -/
theorem typeI_of_perA (h : PerAStmt) : TypeIPartStmt := by
  classical
  intro θ₂ ζ' k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA N hN hNe
  obtain ⟨C₀, hC₀, x₀, hx₀, hP⟩ := h θ₂ ζ' k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA N hN hNe
  refine ⟨C₀, hC₀, x₀, hx₀, ?_⟩
  intro x hx lam hFam W u v hWJ
  have hx0 : 0 < x := by linarith
  set z := Real.exp (Real.log x ^ ζ')
  set U := x ^ (1 / 10 : ℝ)
  rw [T1_sub_T2_eq (Nat.floor x) z U U _ (F71_support hx0 hWJ), sum_F71_mul hx0 N k lam W u v hWJ]
  have hmain : (1 / Vmass71 k lam) * main71 x N k lam W u v =
      (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N, Gw N W u v a q * Sa N a := by
    unfold main71 Gw
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> ring
  rw [hmain, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  have hV := Vmass71_nonneg k lam
  rcases hV.lt_or_eq with hVpos | hV0
  · have hlam1 : 0 < lam 1 := by
      have hll : 0 < Real.log (Real.log x) := by
        apply Real.log_pos
        have : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
        linarith [one_lt_log_three]
      have := hFam.1
      nlinarith
    have hAdm : Adm k lam := ⟨hlam1, hFam.2.2⟩
    have hinv := sum_inv_le_V hAdm (Aset71 k lam) (fun a ha => (Finset.mem_filter.mp ha).2)
    have hL : 0 ≤ C₀ * x * Real.log x ^ (-A) := by
      have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      positivity
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 1 / Vmass71 k lam * |∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
          Gw N W u v a q * (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)|
        ≤ 1 / Vmass71 k lam * ∑ a ∈ Aset71 k lam, C₀ * x * Real.log x ^ (-A) / (a : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
          intro a ha
          exact hP x hx lam hFam W u v hWJ a ha
      _ = 1 / Vmass71 k lam * (C₀ * x * Real.log x ^ (-A) *
            ∑ a ∈ Aset71 k lam, (1 : ℝ) / (a : ℝ)) := by
          rw [Finset.mul_sum (a := C₀ * x * Real.log x ^ (-A))]
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ ≤ 1 / Vmass71 k lam * (C₀ * x * Real.log x ^ (-A) * Vmass71 k lam) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hinv hL
      _ = C₀ * x * Real.log x ^ (-A) := by
          field_simp
  · rw [← hV0, div_zero, zero_mul, abs_zero]
    have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity

end KcShiftP71.TypeI

end SourcePart004

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Tail.
Source SHA256 2c346f8bb833017d5d3e394904d5ca30940f15f5ab1e7cc1434b4a3c4f480c83; Git blob 7d66fec6e01114c25139b018c2a47997b5ca79af.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart005

/-!
# Truncated sums over the divisors of a squarefree number (Step 2 of Proposition I.8.3)

For `G` multiplicative on the divisors of a squarefree `g`,
`Σ_(e ∣ g) G e = ∏_(p ∣ g) (1 + G p)`, and the part with `ω(e) > R` is at most
`Σ_(k > R) S^k / k!` with `S = Σ_(p ∣ g) |G p|`.  If `e^2 S ≤ R + 1` this is at most
`2 exp (-(R + 1))`.  This gives the truncation of `V_a` and the bound for the remainder of
Brun's inequalities.
-/

namespace KcShiftP71.TypeI

open Finset

/-- `x^n / n! ≤ exp (-n)` when `e^2 x ≤ n`. -/
theorem pow_div_factorial_le_exp_neg {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n)
    (hxn : Real.exp 2 * x ≤ n) : x ^ n / (n.factorial : ℝ) ≤ Real.exp (-(n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) hnpos.le n
  have hxle : x ≤ Real.exp (-2) * n := by
    rw [Real.exp_neg]
    have he : 0 < Real.exp 2 := Real.exp_pos 2
    rw [inv_mul_eq_div, le_div_iff₀ he]
    linarith
  have h2 : x ^ n ≤ (Real.exp (-2)) ^ n * (n : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx hxle n
  calc x ^ n / (n.factorial : ℝ) ≤ (Real.exp (-2)) ^ n * (n : ℝ) ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right h2 hfac.le
    _ = (Real.exp (-2)) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by ring
    _ ≤ (Real.exp (-2)) ^ n * Real.exp n :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.exp_pos _).le n)
    _ = Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring

/-- The tail `Σ_(R < k ≤ K) S^k / k!` is at most `2 exp (-(R + 1))` when `e^2 S ≤ R + 1`. -/
theorem tail_exp_le {S : ℝ} (hS : 0 ≤ S) (R K : ℕ) (hSR : Real.exp 2 * S ≤ (R : ℝ) + 1) :
    ∑ k ∈ Ioc R K, S ^ k / (k.factorial : ℝ) ≤ 2 * Real.exp (-((R : ℝ) + 1)) := by
  have hterm : ∀ k ∈ Ioc R K, S ^ k / (k.factorial : ℝ) ≤
      Real.exp (-((R : ℝ) + 1)) * (1 / 2 : ℝ) ^ (k - (R + 1)) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk1 : 1 ≤ k := by omega
    have hkR : ((R : ℝ) + 1) ≤ k := by exact_mod_cast hk.1
    have h1 := pow_div_factorial_le_exp_neg hS hk1 (le_trans hSR hkR)
    refine h1.trans ?_
    have hsplit : (k : ℝ) = ((R : ℝ) + 1) + ((k - (R + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsplit, neg_add, Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hm : Real.exp (-((k - (R + 1) : ℕ) : ℝ)) = Real.exp (-1) ^ (k - (R + 1)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hm]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_neg, one_div]
    rw [inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc ∑ k ∈ Ioc R K, S ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ Ioc R K, Real.exp (-((R : ℝ) + 1)) * (1 / 2 : ℝ) ^ (k - (R + 1)) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-((R : ℝ) + 1)) * ∑ k ∈ Ioc R K, (1 / 2 : ℝ) ^ (k - (R + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-((R : ℝ) + 1)) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rcases le_or_gt K R with hKR | hKR
        · rw [Finset.Ioc_eq_empty (by omega)]
          simp
        · have : ∑ k ∈ Ioc R K, (1 / 2 : ℝ) ^ (k - (R + 1)) =
              ∑ i ∈ range (K - R), (1 / 2 : ℝ) ^ i := by
            apply Finset.sum_nbij' (fun k => k - (R + 1)) (fun i => i + (R + 1))
            · intro k hk
              simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢
              omega
            · intro i hi
              simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
              omega
            · intro k hk
              simp only [Finset.mem_Ioc] at hk
              omega
            · intro i _
              simp
            · intro k _
              rfl
          rw [this]
          exact sum_geometric_two_le _
    _ = 2 * Real.exp (-((R : ℝ) + 1)) := by ring

/-- For `G` multiplicative on the divisors of a squarefree `g`, the full divisor sum is the
Euler product. -/
theorem sum_divisors_eq_prod {g : ℕ} (hg : Squarefree g) (G : ℕ → ℝ)
    (hG : ∀ s ⊆ g.primeFactors, G (∏ p ∈ s, p) = ∏ p ∈ s, G p) :
    ∑ e ∈ g.divisors, G e = ∏ p ∈ g.primeFactors, (1 + G p) := by
  rw [Finset.prod_one_add, sum_divisors_eq_sum_powerset hg]
  apply Finset.sum_congr rfl
  intro s hs
  exact hG s (Finset.mem_powerset.mp hs)

/-- The truncation error of the divisor sum. -/
theorem truncation_error_le {g : ℕ} (hg : Squarefree g) (G : ℕ → ℝ)
    (hG : ∀ s ⊆ g.primeFactors, G (∏ p ∈ s, p) = ∏ p ∈ s, G p) (R : ℕ) :
    |∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R), G e -
        ∏ p ∈ g.primeFactors, (1 + G p)| ≤
      ∑ k ∈ Ioc R g.primeFactors.card, (∑ p ∈ g.primeFactors, |G p|) ^ k / (k.factorial : ℝ) := by
  rw [← sum_divisors_eq_prod hg G hG]
  rw [← Finset.sum_filter_add_sum_filter_not g.divisors (fun e => e.primeFactors.card ≤ R) G]
  rw [sub_add_cancel_left, abs_neg]
  have hmaps : ∀ e ∈ g.divisors.filter (fun e => ¬ e.primeFactors.card ≤ R),
      e.primeFactors.card ∈ Ioc R g.primeFactors.card := by
    intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    rw [Finset.mem_Ioc]
    exact ⟨by omega, Finset.card_le_card (Nat.primeFactors_mono he.1.1 he.1.2)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hfilt : (g.divisors.filter (fun e => ¬ e.primeFactors.card ≤ R)).filter
      (fun e => e.primeFactors.card = k) =
      g.divisors.filter (fun e => e.primeFactors.card = k) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hfilt]
  apply sum_divisors_omega_le hg (fun e => |G e|)
  · intro s hs
    rw [hG s hs, Finset.abs_prod]
  · intro p _
    exact abs_nonneg _

end KcShiftP71.TypeI

end SourcePart005

