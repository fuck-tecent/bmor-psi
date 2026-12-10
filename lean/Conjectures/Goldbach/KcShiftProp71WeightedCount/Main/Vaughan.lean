import Mathlib
import Conjectures.Goldbach.VaughanCutoffIdentity
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Reindex

/-!
# Vaughan's identity on rough integers (I.8.1) (KSH)

`VaughanRoughStmt`: for `F` supported on `(V, X]`,
`Σ Λ(n) R_z(n) F(n) = T₁(F) - T₂(F) + T₃(F)`.
-/

namespace KcShiftP71

open Finset

/-! ## The rough indicator -/

theorem rz_char (z : ℝ) {v : ℕ} (hv : v ≠ 0) :
    Rz z v = if (∀ p ∈ v.primeFactors, z < (p : ℝ)) then 1 else 0 := by
  unfold Rz
  by_cases h1 : v = 1
  · subst h1; simp
  · have hmp : v.minFac.Prime := Nat.minFac_prime h1
    have hmem : v.minFac ∈ v.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmp, Nat.minFac_dvd v, hv⟩
    have hiff : z < (v.minFac : ℝ) ↔ ∀ p ∈ v.primeFactors, z < (p : ℝ) := by
      constructor
      · intro h p hp
        have hp' := Nat.mem_primeFactors.mp hp
        have hle : v.minFac ≤ p := Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
        exact lt_of_lt_of_le h (by exact_mod_cast hle)
      · intro h
        exact h _ hmem
    by_cases hz : z < (v.minFac : ℝ)
    · rw [if_pos (Or.inr hz), if_pos (hiff.mp hz)]
    · rw [if_neg (by tauto), if_neg (fun h => hz (hiff.mpr h))]

theorem rz_mul (z : ℝ) {d g : ℕ} (hd : d ≠ 0) (hg : g ≠ 0) :
    Rz z (d * g) = Rz z d * Rz z g := by
  rw [rz_char z (Nat.mul_ne_zero hd hg), rz_char z hd, rz_char z hg,
    Nat.primeFactors_mul hd hg]
  by_cases h1 : ∀ p ∈ d.primeFactors, z < (p : ℝ)
  · by_cases h2 : ∀ p ∈ g.primeFactors, z < (p : ℝ)
    · rw [if_pos h1, if_pos h2, if_pos, mul_one]
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact h1 p h
      · exact h2 p h
    · rw [if_pos h1, if_neg h2, if_neg, mul_zero]
      intro h
      exact h2 (fun p hp => h p (Finset.mem_union_right _ hp))
  · rw [if_neg h1, zero_mul, if_neg]
    intro h
    exact h1 (fun p hp => h p (Finset.mem_union_left _ hp))

theorem rz_nonneg (z : ℝ) (v : ℕ) : 0 ≤ Rz z v := by
  unfold Rz; split_ifs <;> norm_num

theorem rz_mul_self (z : ℝ) (v : ℕ) : Rz z v * Rz z v = Rz z v := by
  unfold Rz; split_ifs <;> norm_num

/-! ## The pointwise identity -/

theorem rz_split (z : ℝ) {n : ℕ} (hn : n ≠ 0) {p : ℕ × ℕ} (hp : p ∈ n.divisorsAntidiagonal) :
    Rz z n = Rz z p.1 * Rz z p.2 := by
  have h := Nat.mem_divisorsAntidiagonal.mp hp
  have h1 : p.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at h; exact hn h.1.symm
  have h2 : p.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at h; exact hn h.1.symm
  rw [← h.1, rz_mul z h1 h2]

theorem cV_eq (V : ℝ) (hV : 0 ≤ V) (r : ℕ) :
    cV V r = ∑ q ∈ r.divisorsAntidiagonal,
      (if q.1 ≤ ⌊V⌋₊ then 0 else ArithmeticFunction.vonMangoldt q.1) := by
  unfold cV
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => if a ≤ ⌊V⌋₊ then 0 else ArithmeticFunction.vonMangoldt a),
    Finset.sum_filter]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  by_cases h : ℓ ≤ ⌊V⌋₊
  · rw [if_pos h, if_neg]
    intro hlt
    have := (Nat.floor_lt hV).mpr hlt
    omega
  · rw [if_neg h, if_pos]
    exact (Nat.floor_lt hV).mp (by omega)

/-- Truncation of an arithmetic function to `[1, h]`. -/
def cutAF (h : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ h then f k else 0, by simp⟩

theorem cutAF_apply (h : ℕ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    cutAF h f k = if k ≤ h then f k else 0 := rfl

/-- Vaughan's identity, with the proof of `VaughanCutoffIdentity` (verified on main). -/
theorem vaughan_af (U V : ℕ) :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
      cutAF V ArithmeticFunction.vonMangoldt +
        cutAF U (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log -
        cutAF U (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          cutAF V ArithmeticFunction.vonMangoldt * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
        ((↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
            cutAF U (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ)) *
          ((ArithmeticFunction.vonMangoldt - cutAF V ArithmeticFunction.vonMangoldt) *
            (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
  set L : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
  set m : ArithmeticFunction ℝ := ↑ArithmeticFunction.moebius
  set z : ArithmeticFunction ℝ := ↑ArithmeticFunction.zeta
  set a := cutAF U m
  set b := cutAF V L
  have hinv : m * z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hlog : L * z = ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
  calc
    L = b + (m * z) * (L - b) := by rw [hinv, one_mul]; abel
    _ = b + a * ArithmeticFunction.log - a * b * z + (m - a) * ((L - b) * z) := by
      rw [← hlog]
      ring

/-- Vaughan's identity (the verified `VaughanCutoffIdentity`) evaluated at `n > V'`. -/
theorem vaughan_at (U' V' n : ℕ) (hn : V' < n) :
    ArithmeticFunction.vonMangoldt n =
      (∑ p ∈ n.divisorsAntidiagonal,
          (if p.1 ≤ U' then (ArithmeticFunction.moebius p.1 : ℝ) else 0) * Real.log p.2) -
      (∑ p ∈ n.divisorsAntidiagonal,
          (∑ q ∈ p.1.divisorsAntidiagonal,
            (if q.1 ≤ U' then (ArithmeticFunction.moebius q.1 : ℝ) else 0) *
              (if q.2 ≤ V' then ArithmeticFunction.vonMangoldt q.2 else 0)) *
            (if p.2 = 0 then 0 else 1)) +
      (∑ p ∈ n.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius p.1 : ℝ) -
              (if p.1 ≤ U' then (ArithmeticFunction.moebius p.1 : ℝ) else 0)) *
            (∑ q ∈ p.2.divisorsAntidiagonal,
              (ArithmeticFunction.vonMangoldt q.1 -
                  (if q.1 ≤ V' then ArithmeticFunction.vonMangoldt q.1 else 0)) *
                (if q.2 = 0 then 0 else 1))) := by
  have h := vaughan_af U' V'
  have h2 := congrArg (fun f : ArithmeticFunction ℝ => f n) h
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    ArithmeticFunction.mul_apply, cutAF_apply, ArithmeticFunction.log_apply,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
    ArithmeticFunction.intCoe_apply, if_neg (show ¬ n ≤ V' by omega)] at h2
  refine h2.trans ?_
  push_cast
  simp only [sub_eq_add_neg, Finset.sum_neg_distrib, Finset.sum_add_distrib, add_mul, mul_add,
    neg_mul, mul_neg, Finset.mul_sum, Finset.sum_mul]
  ring_nf

/-! ## The sums `T₁, T₂, T₃` as sums over `n` -/

theorem mem_ad_props {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ n.divisorsAntidiagonal) :
    p.1 * p.2 = n ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≤ n ∧ p.2 ≤ n := by
  obtain ⟨h, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have h1 : 1 ≤ p.1 := by
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · rw [h0, zero_mul] at h; exact absurd h.symm hn
    · exact h0
  have h2 : 1 ≤ p.2 := by
    rcases Nat.eq_zero_or_pos p.2 with h0 | h0
    · rw [h0, mul_zero] at h; exact absurd h.symm hn
    · exact h0
  refine ⟨h, h1, h2, ?_, ?_⟩
  · rw [← h]; exact Nat.le_mul_of_pos_right _ h2
  · rw [← h]; exact Nat.le_mul_of_pos_left _ h1

theorem T1_eq (X : ℕ) (z U : ℝ) (F : ℕ → ℝ) (hF : ∀ n, F n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    T1 X z U F = ∑ n ∈ Finset.Icc 1 X, F n * ∑ p ∈ n.divisorsAntidiagonal,
      (if p.1 ≤ ⌊U⌋₊ then nuz z p.1 * (Rz z p.2 * Real.log (p.2 : ℝ)) else 0) := by
  unfold T1
  have e : ∀ d ∈ Finset.Icc 1 ⌊U⌋₊, nuz z d * ∑ g ∈ Finset.Icc 1 X, Rz z g * Real.log (g : ℝ) * F (d * g)
      = ∑ g ∈ Finset.Icc 1 X, (nuz z d * (Rz z g * Real.log (g : ℝ))) * F (d * g) := by
    intro d _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  rw [Finset.sum_congr rfl e, sum_sum_mul_eq_sum_antidiag _ _ X _ F hF]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnX := (Finset.mem_Icc.mp hn).2
  congr 1
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp' := mem_ad_props hp
  by_cases h : p.1 ≤ ⌊U⌋₊
  · rw [if_pos ⟨h, by omega⟩, if_pos h]
  · rw [if_neg (fun hh => h hh.1), if_neg h]

theorem T3_eq (X : ℕ) (z U V : ℝ) (F : ℕ → ℝ) (hF : ∀ n, F n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    T3 X z U V F = ∑ n ∈ Finset.Icc 1 X, F n * ∑ p ∈ n.divisorsAntidiagonal,
      (if U < (p.1 : ℝ) ∧ V < (p.2 : ℝ) then nuz z p.1 * (cV V p.2 * Rz z p.2) else 0) := by
  unfold T3
  rw [Finset.sum_filter]
  have e : ∀ d ∈ Finset.Icc 1 X, (if U < (d : ℝ) then ∑ r ∈ (Finset.Icc 1 X).filter
        (fun r : ℕ => V < (r : ℝ)), nuz z d * cV V r * Rz z r * F (d * r) else 0) =
      ∑ r ∈ Finset.Icc 1 X, (if U < (d : ℝ) ∧ V < (r : ℝ) then nuz z d * (cV V r * Rz z r) else 0) *
        F (d * r) := by
    intro d _
    rw [Finset.sum_filter]
    by_cases hd : U < (d : ℝ)
    · rw [if_pos hd]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hr : V < (r : ℝ)
      · rw [if_pos hr, if_pos ⟨hd, hr⟩]; ring
      · rw [if_neg hr, if_neg (fun hh => hr hh.2), zero_mul]
    · rw [if_neg hd]
      symm
      refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [if_neg (fun hh => hd hh.1), zero_mul]
  rw [Finset.sum_congr rfl e, sum_sum_mul_eq_sum_antidiag _ _ X _ F hF]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnX := (Finset.mem_Icc.mp hn).2
  congr 1
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp' := mem_ad_props hp
  rw [if_pos ⟨by omega, by omega⟩]

theorem T2_eq (X : ℕ) (z U V : ℝ) (F : ℕ → ℝ) (hF : ∀ n, F n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    T2 X z U V F = ∑ n ∈ Finset.Icc 1 X, F n * ∑ p ∈ n.divisorsAntidiagonal,
      (∑ q ∈ p.1.divisorsAntidiagonal,
        (if q.1 ≤ ⌊U⌋₊ ∧ q.2 ≤ ⌊V⌋₊ then
          (ArithmeticFunction.moebius q.1 : ℝ) * ArithmeticFunction.vonMangoldt q.2 * Rz z (q.1 * q.2)
          else 0)) * Rz z p.2 := by
  unfold T2
  set G : ℕ → ℝ := fun m => ∑ g ∈ Finset.Icc 1 X, Rz z g * F (m * g) with hGdef
  have hG : ∀ m, G m ≠ 0 → 1 ≤ m ∧ m ≤ X := by
    intro m hm
    obtain ⟨g, hg, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hFg : F (m * g) ≠ 0 := fun h => hne (by rw [h, mul_zero])
    obtain ⟨h1, h2⟩ := hF _ hFg
    have hg1 := (Finset.mem_Icc.mp hg).1
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, zero_mul] at h1; omega
      · exact h0
    · exact le_trans (Nat.le_mul_of_pos_right _ hg1) h2
  have e1 : ∀ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊V⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) *
        ∑ g ∈ Finset.Icc 1 X, Rz z g * F (d * ℓ * g) =
      ∑ ℓ ∈ Finset.Icc 1 ⌊V⌋₊,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ)) *
          G (d * ℓ) := fun d _ => rfl
  rw [Finset.sum_congr rfl e1, sum_sum_mul_eq_sum_antidiag _ _ X _ G hG]
  set c : ℕ → ℝ := fun m => ∑ q ∈ m.divisorsAntidiagonal,
    (if q.1 ≤ ⌊U⌋₊ ∧ q.2 ≤ ⌊V⌋₊ then
      (ArithmeticFunction.moebius q.1 : ℝ) * ArithmeticFunction.vonMangoldt q.2 * Rz z (q.1 * q.2)
      else 0) with hcdef
  have e2 : ∀ m ∈ Finset.Icc 1 X, G m * c m =
      ∑ g ∈ Finset.Icc 1 X, (c m * Rz z g) * F (m * g) := by
    intro m _
    rw [hGdef, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  rw [Finset.sum_congr rfl e2, sum_sum_mul_eq_sum_antidiag _ _ X _ F hF]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnX := (Finset.mem_Icc.mp hn).2
  congr 1
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp' := mem_ad_props hp
  rw [if_pos ⟨by omega, by omega⟩]

theorem cV_zero_of_le (V : ℝ) {r : ℕ} (hr : (r : ℝ) ≤ V) : cV V r = 0 := by
  unfold cV
  refine Finset.sum_eq_zero (fun ℓ hℓ => ?_)
  exfalso
  obtain ⟨hdiv, hlt⟩ := Finset.mem_filter.mp hℓ
  have hr0 : r ≠ 0 := (Nat.mem_divisors.mp hdiv).2
  have hle : ℓ ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) (Nat.mem_divisors.mp hdiv).1
  have : (ℓ : ℝ) ≤ r := by exact_mod_cast hle
  linarith

/-! ## (I.8.1) -/

theorem vaughanRough : VaughanRoughStmt := by
  intro X z U V hU hV F hF
  have hF' : ∀ n, F n ≠ 0 → 1 ≤ n ∧ n ≤ X := fun n h => ⟨(hF n h).2.1, (hF n h).2.2⟩
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hV0 : (0 : ℝ) ≤ V := by linarith
  rw [T1_eq X z U F hF', T2_eq X z U V F hF', T3_eq X z U V F hF', ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  by_cases hFn : F n = 0
  · simp [hFn]
  obtain ⟨hVn, hn1, _⟩ := hF n hFn
  have hn0 : n ≠ 0 := by omega
  have hV'n : ⌊V⌋₊ < n := (Nat.floor_lt hV0).mpr hVn
  rw [vaughan_at ⌊U⌋₊ ⌊V⌋₊ n hV'n]
  have h1 : ∑ p ∈ n.divisorsAntidiagonal,
      (if p.1 ≤ ⌊U⌋₊ then nuz z p.1 * (Rz z p.2 * Real.log (p.2 : ℝ)) else 0) =
      Rz z n * ∑ p ∈ n.divisorsAntidiagonal,
        (if p.1 ≤ ⌊U⌋₊ then (ArithmeticFunction.moebius p.1 : ℝ) else 0) * Real.log (p.2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [rz_split z hn0 hp]
    unfold nuz
    split_ifs <;> ring
  have h2 : ∑ p ∈ n.divisorsAntidiagonal,
      (∑ q ∈ p.1.divisorsAntidiagonal,
        (if q.1 ≤ ⌊U⌋₊ ∧ q.2 ≤ ⌊V⌋₊ then
          (ArithmeticFunction.moebius q.1 : ℝ) * ArithmeticFunction.vonMangoldt q.2 * Rz z (q.1 * q.2)
          else 0)) * Rz z p.2 =
      Rz z n * ∑ p ∈ n.divisorsAntidiagonal,
        (∑ q ∈ p.1.divisorsAntidiagonal,
          (if q.1 ≤ ⌊U⌋₊ then (ArithmeticFunction.moebius q.1 : ℝ) else 0) *
            (if q.2 ≤ ⌊V⌋₊ then ArithmeticFunction.vonMangoldt q.2 else 0)) *
          (if p.2 = 0 then 0 else 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' := mem_ad_props hp
    rw [if_neg (show ¬ (p.2 = 0) by omega), mul_one, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq' := mem_ad_props hq
    rw [rz_split z hn0 hp, hq'.1]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  have h3 : ∑ p ∈ n.divisorsAntidiagonal,
      (if U < (p.1 : ℝ) ∧ V < (p.2 : ℝ) then nuz z p.1 * (cV V p.2 * Rz z p.2) else 0) =
      Rz z n * ∑ p ∈ n.divisorsAntidiagonal,
        ((ArithmeticFunction.moebius p.1 : ℝ) -
            (if p.1 ≤ ⌊U⌋₊ then (ArithmeticFunction.moebius p.1 : ℝ) else 0)) *
          (∑ q ∈ p.2.divisorsAntidiagonal,
            (ArithmeticFunction.vonMangoldt q.1 -
                (if q.1 ≤ ⌊V⌋₊ then ArithmeticFunction.vonMangoldt q.1 else 0)) *
              (if q.2 = 0 then 0 else 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hcv : ∑ q ∈ p.2.divisorsAntidiagonal,
        (ArithmeticFunction.vonMangoldt q.1 -
            (if q.1 ≤ ⌊V⌋₊ then ArithmeticFunction.vonMangoldt q.1 else 0)) *
          (if q.2 = 0 then 0 else 1) = cV V p.2 := by
      rw [cV_eq V hV0]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hq' := mem_ad_props hq
      rw [if_neg (show ¬ (q.2 = 0) by omega), mul_one]
      split_ifs <;> ring
    rw [hcv, rz_split z hn0 hp]
    unfold nuz
    have hu : U < (p.1 : ℝ) ↔ ⌊U⌋₊ < p.1 := (Nat.floor_lt hU0).symm
    by_cases hpv : V < (p.2 : ℝ)
    · by_cases hpu : U < (p.1 : ℝ)
      · rw [if_pos ⟨hpu, hpv⟩, if_neg (by have := hu.mp hpu; omega)]
        ring
      · rw [if_neg (fun hh => hpu hh.1), if_pos (by have := mt hu.mpr hpu; omega)]
        ring
    · rw [if_neg (fun hh => hpv hh.2), cV_zero_of_le V (not_lt.mp hpv)]
      ring
  rw [h1, h2, h3]
  ring

end KcShiftP71
