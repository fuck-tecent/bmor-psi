import Mathlib

open scoped BigOperators
open Finset

namespace M08a1Proof

theorem main :
    ∀ (K : ℕ) (r rH r0 : ℝ),
      4 ≤ K → 0 < r → r ≤ Real.pi / 2 → 0 < rH → rH ≤ Real.pi → 0 < r0 → r0 ≤ Real.pi →
      let Ptail : Finset ℕ := (Finset.Icc 1 K).filter (fun p : ℕ => Nat.Prime p ∧ Real.sqrt (K : ℝ) < (p : ℝ))
      let Phead : Finset ℕ := (Finset.Icc 1 K).filter (fun p : ℕ => Nat.Prime p ∧ (p : ℝ) ≤ Real.sqrt (K : ℝ))
      let Vtail : ℝ := -∑ p ∈ Ptail, Real.log ((r * Real.sqrt ((p : ℝ) / (K : ℝ))) / Real.pi)
      let Vfull : ℝ := Vtail +
        (-∑ _p ∈ Phead, Real.log (rH / Real.pi)) +
        (-Real.log (r0 / Real.pi))
      Vtail = (Ptail.card : ℝ) * Real.log (Real.pi / r) +
        (1 / 2 : ℝ) * ∑ p ∈ Ptail, Real.log ((K : ℝ) / (p : ℝ)) ∧
      Vfull = Vtail + (Phead.card : ℝ) * Real.log (Real.pi / rH) + Real.log (Real.pi / r0) := by
  classical
  intro K r rH r0 hK hr hrle hrH hrHle hr0 hr0le Ptail Phead Vtail Vfull
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hπpos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hterm : ∀ p ∈ Ptail,
      -Real.log ((r * Real.sqrt ((p : ℝ) / (K : ℝ))) / Real.pi) =
        Real.log (Real.pi / r) + (1 / 2 : ℝ) * Real.log ((K : ℝ) / (p : ℝ)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpIcc : p ∈ Finset.Icc 1 K := hp.1
    rw [Finset.mem_Icc] at hpIcc
    have hp1 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hpK : 0 < (p : ℝ) / (K : ℝ) := div_pos hp1 hKpos
    have hlog1 : Real.log ((r * Real.sqrt ((p : ℝ) / (K : ℝ))) / Real.pi)
        = Real.log r + Real.log (Real.sqrt ((p : ℝ) / (K : ℝ))) - Real.log Real.pi := by
      rw [Real.log_div (mul_pos hr (Real.sqrt_pos.mpr hpK)).ne' hπpos.ne',
        Real.log_mul hr.ne' (Real.sqrt_pos.mpr hpK).ne']
    have hlogsqrt : Real.log (Real.sqrt ((p : ℝ) / (K : ℝ))) =
        (1 / 2 : ℝ) * Real.log ((p : ℝ) / (K : ℝ)) := by
      rw [Real.log_sqrt hpK.le]
      ring
    have hlog2 : Real.log ((K : ℝ) / (p : ℝ)) = Real.log (K : ℝ) - Real.log (p : ℝ) :=
      Real.log_div hKpos.ne' hp1.ne'
    have hlogdiv : Real.log ((p : ℝ) / (K : ℝ)) = Real.log (p : ℝ) - Real.log (K : ℝ) :=
      Real.log_div hp1.ne' hKpos.ne'
    have hlogpr : Real.log (Real.pi / r) = Real.log Real.pi - Real.log r :=
      Real.log_div hπpos.ne' hr.ne'
    rw [hlog1, hlogsqrt, hlog2, hlogdiv, hlogpr]
    ring
  have hVtail : Vtail = (Ptail.card : ℝ) * Real.log (Real.pi / r) +
      (1 / 2 : ℝ) * ∑ p ∈ Ptail, Real.log ((K : ℝ) / (p : ℝ)) := by
    dsimp [Vtail]
    rw [← Finset.sum_neg_distrib]
    calc (∑ p ∈ Ptail, -Real.log ((r * Real.sqrt ((p : ℝ) / (K : ℝ))) / Real.pi))
        = ∑ p ∈ Ptail, (Real.log (Real.pi / r) +
            (1 / 2 : ℝ) * Real.log ((K : ℝ) / (p : ℝ))) := Finset.sum_congr rfl hterm
      _ = (∑ _p ∈ Ptail, Real.log (Real.pi / r)) +
            ∑ p ∈ Ptail, (1 / 2 : ℝ) * Real.log ((K : ℝ) / (p : ℝ)) := by
            rw [Finset.sum_add_distrib]
      _ = (Ptail.card : ℝ) * Real.log (Real.pi / r) +
            (1 / 2 : ℝ) * ∑ p ∈ Ptail, Real.log ((K : ℝ) / (p : ℝ)) := by
            congr 1
            · simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
            · rw [← Finset.mul_sum]
  have hlogRH : ∀ p ∈ Phead, -Real.log (rH / Real.pi) = Real.log (Real.pi / rH) := by
    intro p _
    have h1 : Real.log (rH / Real.pi) = Real.log rH - Real.log Real.pi :=
      Real.log_div hrH.ne' hπpos.ne'
    have h2 : Real.log (Real.pi / rH) = Real.log Real.pi - Real.log rH :=
      Real.log_div hπpos.ne' hrH.ne'
    rw [h1, h2]
    ring
  have hPhead : (-∑ _p ∈ Phead, Real.log (rH / Real.pi)) =
      (Phead.card : ℝ) * Real.log (Real.pi / rH) := by
    rw [← Finset.sum_neg_distrib]
    calc (∑ p ∈ Phead, -Real.log (rH / Real.pi))
        = ∑ _p ∈ Phead, Real.log (Real.pi / rH) := Finset.sum_congr rfl hlogRH
      _ = (Phead.card : ℝ) * Real.log (Real.pi / rH) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hlogR0 : -Real.log (r0 / Real.pi) = Real.log (Real.pi / r0) := by
    have h1 : Real.log (r0 / Real.pi) = Real.log r0 - Real.log Real.pi :=
      Real.log_div hr0.ne' hπpos.ne'
    have h2 : Real.log (Real.pi / r0) = Real.log Real.pi - Real.log r0 :=
      Real.log_div hπpos.ne' hr0.ne'
    rw [h1, h2]
    ring
  have hVfull : Vfull = Vtail + (Phead.card : ℝ) * Real.log (Real.pi / rH) +
      Real.log (Real.pi / r0) := by
    dsimp [Vfull]
    rw [hPhead, hlogR0]
  exact ⟨hVtail, hVfull⟩

end M08a1Proof

theorem Conjectures.TriangleLogSaving.M08a1 : (∀ (K : ℕ) (r rH r0 : ℝ),
  4 ≤ K → 0 < r → r ≤ Real.pi / 2 → 0 < rH → rH ≤ Real.pi → 0 < r0 → r0 ≤ Real.pi →
  let Ptail : Finset ℕ := (Finset.Icc 1 K).filter (fun p : ℕ => Nat.Prime p ∧ Real.sqrt (K : ℝ) < (p : ℝ))
  let Phead : Finset ℕ := (Finset.Icc 1 K).filter (fun p : ℕ => Nat.Prime p ∧ (p : ℝ) ≤ Real.sqrt (K : ℝ))
  let Vtail : ℝ := -∑ p ∈ Ptail, Real.log ((r * Real.sqrt ((p : ℝ) / (K : ℝ))) / Real.pi)
  let Vfull : ℝ := Vtail +
    (-∑ _p ∈ Phead, Real.log (rH / Real.pi)) +
    (-Real.log (r0 / Real.pi))
  Vtail = (Ptail.card : ℝ) * Real.log (Real.pi / r) +
    (1 / 2 : ℝ) * ∑ p ∈ Ptail, Real.log ((K : ℝ) / (p : ℝ)) ∧
  Vfull = Vtail + (Phead.card : ℝ) * Real.log (Real.pi / rH) + Real.log (Real.pi / r0) ) := by
  classical
  intro K r rH r0 hK hr hrle hrH hrHle hr0 hr0le
  exact M08a1Proof.main K r rH r0 hK hr hrle hrH hrHle hr0 hr0le
