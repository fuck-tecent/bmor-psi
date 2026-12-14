import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.AgfRealZsqrtElevenTpPrimeModFourLock_aux

theorem sqMod (x : ℤ) : x * x % 4 = x % 2 := by
  have h : x * x = 4 * ((x / 2) * (x / 2) + (x / 2) * (x % 2)) + (x % 2) * (x % 2) := by
    nth_rw 1 2 [← Int.emod_add_mul_ediv x 2]
    ring
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with hx | hx <;> rw [hx] at h <;> omega

theorem normMod (x : Zsqrtd 11) : x.norm % 4 = x.re % 2 + x.im % 2 := by
  rw [Zsqrtd.norm_def, mul_assoc]
  have := sqMod x.re
  have := sqMod x.im
  omega

theorem primeBound (p : Zsqrtd 11) (hp : Prime p) (hr : 0 < p.re) (hn : 0 < p.norm) :
    Odd (p.re + p.im) ∧ p.norm % 4 = 1 ∧ (3 : ℤ) ≤ p.re := by
  have ho : (p.re + p.im) % 2 = 1 := by
    apply Decidable.byContradiction
    intro h
    let d : Zsqrtd 11 := ⟨3, 1⟩
    let u : Zsqrtd 11 := ⟨(11 * p.im - 3 * p.re) / 2, (p.re - 3 * p.im) / 2⟩
    have hf : p = d * u := by
      apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, d, u] <;> omega
    have hd : d.norm = -2 := by decide
    have he := congrArg Zsqrtd.norm hf
    rw [Zsqrtd.norm_mul, hd] at he
    rcases hp.dvd_or_dvd (show p ∣ d * u from ⟨1, by rw [← hf, mul_one]⟩) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have ha : p.norm = p.norm * (k.norm * u.norm) := by
        calc
          p.norm = (d * u).norm := congrArg Zsqrtd.norm hf
          _ = _ := by rw [hk, Zsqrtd.norm_mul, Zsqrtd.norm_mul, Int.mul_assoc]
      have hb : 1 = k.norm * u.norm :=
        Int.eq_of_mul_eq_mul_left (by omega : p.norm ≠ 0) ((Int.mul_one _).trans ha)
      have hab := congrArg Int.natAbs hb
      rw [Int.natAbs_mul, Int.natAbs_one, eq_comm, mul_eq_one] at hab
      have hm := normMod u
      omega
    · have ha : p.norm = p.norm * (-2 * k.norm) := by
        calc
          p.norm = -2 * u.norm := he
          _ = _ := by rw [hk, Zsqrtd.norm_mul, Int.mul_left_comm]
      have hb : 1 = -2 * k.norm :=
        Int.eq_of_mul_eq_mul_left (by omega : p.norm ≠ 0) ((Int.mul_one _).trans ha)
      omega
  refine ⟨⟨(p.re + p.im) / 2, by omega⟩, by have := normMod p; omega, ?_⟩
  apply Decidable.byContradiction
  intro h
  rw [Zsqrtd.norm_def, mul_assoc] at hn
  have him : p.im = 0 := by
    apply Decidable.byContradiction
    intro hne
    have hle := Int.mul_le_mul_of_nonneg_left (by omega : p.re ≤ 2) (by omega : 0 ≤ p.re)
    have hpos : 0 < p.im * p.im := by
      rcases show p.im < 0 ∨ 0 < p.im by omega with hneg | hpos
      · have := Int.mul_pos (show 0 < -p.im by omega) (show 0 < -p.im by omega)
        rwa [Int.neg_mul_neg] at this
      · exact Int.mul_pos hpos hpos
    omega
  have hre : p.re = 1 := by omega
  apply hp.not_isUnit
  apply Zsqrtd.norm_eq_one_iff.mp
  rw [Zsqrtd.norm_def, hre, him]
  decide

end Conjectures.Goldbach.AgfRealZsqrtElevenTpPrimeModFourLock_aux

open Conjectures.Goldbach.AgfRealZsqrtElevenTpPrimeModFourLock_aux

theorem Conjectures.Goldbach.AgfRealZsqrtElevenTpPrimeModFourLock : (by
  classical
  exact (∀ π : Zsqrtd 11, Prime π → 0 < π.re → 0 < π.norm →
      Odd (π.re + π.im) ∧ π.norm % 4 = 1 ∧ (3 : ℤ) ≤ π.re) ∧
    (∀ z : Zsqrtd 11,
      (∃ p q : Zsqrtd 11, Prime p ∧ Prime q ∧ 0 < p.re ∧ 0 < p.norm ∧ 0 < q.re ∧ 0 < q.norm ∧ p + q = z) →
      Even (z.re + z.im) ∧ (6 : ℤ) ≤ z.re)) := by
  refine ⟨primeBound, ?_⟩
  rintro z ⟨p, q, hp, hq, hpr, hpn, hqr, hqn, rfl⟩
  obtain ⟨hpo, _, hpb⟩ := primeBound p hp hpr hpn
  obtain ⟨hqo, _, hqb⟩ := primeBound q hq hqr hqn
  obtain ⟨m, hm⟩ := hpo
  obtain ⟨n, hn⟩ := hqo
  rw [Zsqrtd.re_add, Zsqrtd.im_add]
  exact ⟨⟨m + n + 1, by omega⟩, by omega⟩
