import Conjectures.Goldbach.JsLemma51Assembly
import Conjectures.Goldbach.RhSchoenfeldPiAssembly

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching, feat/twin-chen.
The original prime-progression and prime-counting inputs are discharged
by the checked Goldbach site assemblies at the same normalization.
-/

namespace Conjectures.EmberEdisonNumberTheory.BuchstabTwinSharpRemainder

open Finset Real MeasureTheory

abbrev DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

noncomputable def c_pi (X_lo li2 : ℝ) : ℝ :=
  3 / (8 * Real.pi) +
  (6 + 1 / Real.pi) / (4 * Real.log X_lo) +
  6 / (Real.log X_lo) ^ 2 +
  li2 / (Real.sqrt X_lo * Real.log X_lo)

def oddPrimesLE (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % 2 = 1)

def shiftByTwo : ℕ ↪ ℕ where
  toFun p := p + 2
  inj' p q h := by
    change p + 2 = q + 2 at h
    omega

def twinShiftedSet (x : ℕ) : Finset ℕ :=
  (oddPrimesLE x).map shiftByTwo

noncomputable def twinRemainder (x d : ℕ) : ℝ :=
  (((twinShiftedSet x).filter (fun n => d ∣ n)).card : ℝ) -
    ((twinShiftedSet x).card : ℝ) / (Nat.totient d : ℝ)

private theorem modEq_sub_two_of_dvd {d p : ℕ}
    (hd : 3 ≤ d) (hdiv : d ∣ p + 2) :
    Nat.ModEq d p (d - 2) := by
  have hp : Nat.ModEq d (p + 2) 0 :=
    Nat.modEq_zero_iff_dvd.mpr hdiv
  have hq : Nat.ModEq d ((d - 2) + 2) 0 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  exact Nat.ModEq.add_right_cancel' 2 (hp.trans hq.symm)

private theorem dvd_add_two_of_modEq {d p : ℕ}
    (hd : 3 ≤ d) (hmod : Nat.ModEq d p (d - 2)) :
    d ∣ p + 2 := by
  have hsum : Nat.ModEq d (p + 2) ((d - 2) + 2) :=
    Nat.ModEq.add hmod (Nat.ModEq.refl 2)
  rw [Nat.sub_add_cancel (by omega)] at hsum
  have hd0 : Nat.ModEq d d 0 :=
    Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.trans hsum hd0)

private theorem not_modEq_two_sub_two {d : ℕ}
    (hd : 3 ≤ d) (hodd : Odd d) :
    ¬ Nat.ModEq d 2 (d - 2) := by
  intro hmod
  have h4 : d ∣ 4 := by
    simpa using dvd_add_two_of_modEq hd hmod
  have hd4 : d ≤ 4 := Nat.le_of_dvd (by norm_num) h4
  rcases hodd with ⟨k, hk⟩
  have heq : d = 3 := by omega
  simpa [heq] using h4

private theorem coprime_sub_two_of_odd {d : ℕ}
    (hd : 3 ≤ d) (hodd : Odd d) :
    Nat.Coprime (d - 2) d := by
  change Nat.gcd (d - 2) d = 1
  have hsub : d - (d - 2) = 2 := by omega
  have hg' : Nat.gcd (d - 2) d ∣ d - (d - 2) :=
    Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hg : Nat.gcd (d - 2) d ∣ 2 := by simpa only [hsub] using hg'
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hg with h1 | h2
  · exact h1
  · exfalso
    have h2d : 2 ∣ d := h2 ▸ Nat.gcd_dvd_right (d - 2) d
    rcases hodd with ⟨k, hk⟩
    rcases h2d with ⟨m, hm⟩
    omega

private theorem two_le_totient_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    2 ≤ Nat.totient d := by
  have hpos : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
  by_contra h
  have hone : Nat.totient d = 1 := by omega
  rcases Nat.totient_eq_one_iff.mp hone with h1 | h2 <;> omega

theorem oddPrimesLE_eq_erase_two (x : ℕ) :
    oddPrimesLE x = ((Finset.range (x + 1)).filter Nat.Prime).erase 2 := by
  ext p
  simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
  constructor
  · rintro ⟨hp, hprime, hodd⟩
    refine ⟨by omega, hp, hprime⟩
  · rintro ⟨hne, hp, hprime⟩
    refine ⟨hp, hprime, ?_⟩
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2dvd : 2 ∣ p := ⟨k, by omega⟩
      rcases hprime.eq_one_or_self_of_dvd 2 h2dvd with h | h
      · omega
      · omega
    · omega

theorem card_oddPrimesLE_succ {x : ℕ} (hx : 3 ≤ x) :
    (oddPrimesLE x).card + 1 = ((Finset.range (x + 1)).filter Nat.Prime).card := by
  rw [oddPrimesLE_eq_erase_two]
  have hmem : 2 ∈ (Finset.range (x + 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two⟩
  exact Finset.card_erase_add_one hmem

theorem twinShiftedSet_filter_div_eq_map (x d : ℕ) :
    (twinShiftedSet x).filter (fun n => d ∣ n) =
      ((oddPrimesLE x).filter (fun p => d ∣ p + 2)).map shiftByTwo := by
  ext n
  simp only [twinShiftedSet, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hdn⟩
    exact ⟨p, ⟨hp, hdn⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hdp⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, hdp⟩

theorem card_twinShiftedSet (x : ℕ) :
    (twinShiftedSet x).card = (oddPrimesLE x).card := by
  simp [twinShiftedSet]

theorem card_twinShiftedSet_div (x d : ℕ) :
    ((twinShiftedSet x).filter (fun n => d ∣ n)).card =
      ((oddPrimesLE x).filter (fun p => d ∣ p + 2)).card := by
  rw [twinShiftedSet_filter_div_eq_map, Finset.card_map]

theorem oddPrimesLE_filter_shift_eq_primeAP (x d : ℕ)
    (hd : 3 ≤ d) (hodd : Odd d) :
    (oddPrimesLE x).filter (fun p => d ∣ p + 2) =
      (Finset.range (x + 1)).filter
        (fun p => p.Prime ∧ Nat.ModEq d p (d - 2)) := by
  ext p
  simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hp, hprime, hoddmod⟩, hdiv⟩
    exact ⟨hp, hprime, modEq_sub_two_of_dvd hd hdiv⟩
  · rintro ⟨hp, hprime, hmod⟩
    refine ⟨⟨hp, hprime, ?_⟩, dvd_add_two_of_modEq hd hmod⟩
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2dvd : 2 ∣ p := ⟨k, by omega⟩
      rcases hprime.eq_one_or_self_of_dvd 2 h2dvd with h | h
      · omega
      · have hp2 : p = 2 := by omega
        rw [hp2] at hmod
        exact False.elim (not_modEq_two_sub_two hd hodd hmod)
    · omega

theorem card_twinShiftedSet_div_eq_primeAP (x d : ℕ)
    (hd : 3 ≤ d) (hodd : Odd d) :
    ((twinShiftedSet x).filter (fun n => d ∣ n)).card =
      ((Finset.range (x + 1)).filter
        (fun p => p.Prime ∧ Nat.ModEq d p (d - 2))).card := by
  rw [card_twinShiftedSet_div, oddPrimesLE_filter_shift_eq_primeAP x d hd hodd]

theorem card_twinShiftedSet_eq_prime_sub_one {x : ℕ} (hx : 3 ≤ x) :
    ((twinShiftedSet x).card : ℝ) =
      (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) - 1 := by
  rw [card_twinShiftedSet]
  have hsucc := card_oddPrimesLE_succ hx
  have hcast :
      (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) =
        ((oddPrimesLE x).card : ℝ) + 1 := by
    exact_mod_cast hsucc.symm
  linarith

/-- Sharp twin remainder bound, using the two formal-site analytic assemblies and no
additional distribution premise. -/
theorem twin_rem_bound_of_bounds
    (hGRH : DirichletLNonvanishingRightOfHalf)
    {X_lo : ℝ} {x d : ℕ}
    (hX_lo : 4 * (10 : ℝ) ^ 18 ≤ X_lo)
    (hX_x : X_lo ≤ (x : ℝ))
    (hd : 3 ≤ d)
    (hd_sqrt : (d : ℝ) ≤ Real.sqrt (x : ℝ))
    (hodd : Odd d) :
    |twinRemainder x d| ≤
      c_pi X_lo SchoenfeldPiAssembly.li2Val * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
        (1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
        (1 + |SchoenfeldPiAssembly.li2Val|) / 2 := by
  have hx_real : 4 * (10 : ℝ) ^ 18 ≤ (x : ℝ) := hX_lo.trans hX_x
  have hx3_real : (3 : ℝ) ≤ (x : ℝ) := le_trans (by norm_num) hx_real
  have hx3 : 3 ≤ x := by exact_mod_cast hx3_real
  have hx2657 : (2657 : ℝ) ≤ (x : ℝ) := le_trans (by norm_num) hx_real
  have hdiv :
      (((twinShiftedSet x).filter (fun n => d ∣ n)).card : ℝ) =
        (((Finset.range (Nat.floor (x : ℝ) + 1)).filter
          (fun p => p.Prime ∧ Nat.ModEq d p (d - 2))).card : ℝ) := by
    rw [Nat.floor_natCast]
    exact_mod_cast card_twinShiftedSet_div_eq_primeAP x d hd hodd
  have hmass :
      ((twinShiftedSet x).card : ℝ) =
        (((Finset.range (Nat.floor (x : ℝ) + 1)).filter Nat.Prime).card : ℝ) - 1 := by
    rw [Nat.floor_natCast]
    exact card_twinShiftedSet_eq_prime_sub_one hx3
  have hap :
      |(((Finset.range (Nat.floor (x : ℝ) + 1)).filter
          (fun p => p.Prime ∧ Nat.ModEq d p (d - 2))).card : ℝ) -
        (∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) / (Nat.totient d : ℝ)| ≤
      c_pi X_lo SchoenfeldPiAssembly.li2Val * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
    simpa [c_pi, SchoenfeldPiAssembly.li2Val] using
      Conjectures.Goldbach.JsLemma51Assembly hGRH X_lo hX_lo (x : ℝ) hX_x
        d (d - 2) hd hd_sqrt (coprime_sub_two_of_odd hd hodd)
  have hrh :
      |(((Finset.range (Nat.floor (x : ℝ) + 1)).filter Nat.Prime).card : ℝ) -
        ((∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) +
          SchoenfeldPiAssembly.li2Val)| ≤
      Real.sqrt (x : ℝ) * Real.log (x : ℝ) / (8 * Real.pi) := by
    simpa [SchoenfeldPiAssembly.li2Val] using
      Conjectures.Goldbach.RhSchoenfeldPiAssembly hGRH (x : ℝ) hx2657
  have hphi2 : (2 : ℝ) ≤ (Nat.totient d : ℝ) := by
    exact_mod_cast two_le_totient_of_three_le hd
  have hphi_pos : 0 < (Nat.totient d : ℝ) := by linarith
  have hsplit :
      twinRemainder x d =
        ((((Finset.range (Nat.floor (x : ℝ) + 1)).filter
            (fun p => p.Prime ∧ Nat.ModEq d p (d - 2))).card : ℝ) -
          (∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) / (Nat.totient d : ℝ)) +
        ((((∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) +
            SchoenfeldPiAssembly.li2Val) -
          (((Finset.range (Nat.floor (x : ℝ) + 1)).filter Nat.Prime).card : ℝ)) /
          (Nat.totient d : ℝ)) +
        ((1 - SchoenfeldPiAssembly.li2Val) / (Nat.totient d : ℝ)) := by
    unfold twinRemainder
    rw [hdiv, hmass]
    field_simp [hphi_pos.ne'] <;> ring
  rw [hsplit]
  have hterm2 :
      |(((∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) +
            SchoenfeldPiAssembly.li2Val) -
          (((Finset.range (Nat.floor (x : ℝ) + 1)).filter Nat.Prime).card : ℝ)) /
          (Nat.totient d : ℝ)| ≤
        (1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
    rw [abs_div, abs_of_pos hphi_pos, abs_sub_comm]
    calc
      |(((Finset.range (Nat.floor (x : ℝ) + 1)).filter Nat.Prime).card : ℝ) -
          ((∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) +
            SchoenfeldPiAssembly.li2Val)| / (Nat.totient d : ℝ)
        ≤ (Real.sqrt (x : ℝ) * Real.log (x : ℝ) / (8 * Real.pi)) /
            (Nat.totient d : ℝ) :=
          div_le_div_of_nonneg_right hrh hphi_pos.le
      _ ≤ (Real.sqrt (x : ℝ) * Real.log (x : ℝ) / (8 * Real.pi)) / 2 :=
          div_le_div_of_nonneg_left
            (by
              have hlogx : 0 ≤ Real.log (x : ℝ) :=
                Real.log_nonneg (by linarith : (1 : ℝ) ≤ (x : ℝ))
              have hpi : 0 < Real.pi := Real.pi_pos
              positivity)
            (by norm_num) hphi2
      _ = (1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by ring
  have hterm3 :
      |(1 - SchoenfeldPiAssembly.li2Val) / (Nat.totient d : ℝ)| ≤
        (1 + |SchoenfeldPiAssembly.li2Val|) / 2 := by
    rw [abs_div, abs_of_pos hphi_pos]
    have hnum : |1 - SchoenfeldPiAssembly.li2Val| ≤
        1 + |SchoenfeldPiAssembly.li2Val| :=
      abs_le.mpr
        ⟨by linarith [le_abs_self SchoenfeldPiAssembly.li2Val],
          by linarith [neg_abs_le SchoenfeldPiAssembly.li2Val]⟩
    calc
      |1 - SchoenfeldPiAssembly.li2Val| / (Nat.totient d : ℝ)
        ≤ (1 + |SchoenfeldPiAssembly.li2Val|) / (Nat.totient d : ℝ) :=
          div_le_div_of_nonneg_right hnum hphi_pos.le
      _ ≤ (1 + |SchoenfeldPiAssembly.li2Val|) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hphi2
  have htri :
      |((((Finset.range (Nat.floor (x : ℝ) + 1)).filter
            (fun p => p.Prime ∧ Nat.ModEq d p (d - 2))).card : ℝ) -
          (∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) / (Nat.totient d : ℝ)) +
        ((((∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) +
            SchoenfeldPiAssembly.li2Val) -
          (((Finset.range (Nat.floor (x : ℝ) + 1)).filter Nat.Prime).card : ℝ)) /
          (Nat.totient d : ℝ)) +
        ((1 - SchoenfeldPiAssembly.li2Val) / (Nat.totient d : ℝ))| ≤
      |((((Finset.range (Nat.floor (x : ℝ) + 1)).filter
            (fun p => p.Prime ∧ Nat.ModEq d p (d - 2))).card : ℝ) -
          (∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) / (Nat.totient d : ℝ))| +
        |(((∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) +
            SchoenfeldPiAssembly.li2Val) -
          (((Finset.range (Nat.floor (x : ℝ) + 1)).filter Nat.Prime).card : ℝ)) /
          (Nat.totient d : ℝ)| +
        |(1 - SchoenfeldPiAssembly.li2Val) / (Nat.totient d : ℝ)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

end Conjectures.EmberEdisonNumberTheory.BuchstabTwinSharpRemainder
