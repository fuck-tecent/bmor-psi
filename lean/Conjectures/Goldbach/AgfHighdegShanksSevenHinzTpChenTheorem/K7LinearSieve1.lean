import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Mertens

/-
Adapted from Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LinearSieve1
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/
/-!
# Rosser–Iwaniec Linear Sieve on `ℤ[i]`

This file formalizes the Rosser–Iwaniec combinatorial linear sieve (`β = 2`) for Gaussian
integers, completely self-contained without complex analysis or Euler's constant `γ`:
1. The Dickman function `dickmanRho`, Buchstab function `buchstabOmega`, and normalized
   linear sieve functions `sieveF`, `sievef` (with exact formulas `sieveF s = sieveConst / s`
   on `[1, 3]` and `sievef s = sieveConst * log (s - 1) / s` on `[2, 4]`, where
   `sieveConst = 2 / buchstabLimit > 0`).
2. Combinatorial Rosser–Iwaniec upper and lower sieve sums on lists of primary Gaussian primes,
   with exact sieve inequalities and squarefree remainder bounds.
3. Elementary Rankin fundamental-lemma bound and Abel/Stieltjes summation lemma.
4. Main Rosser–Iwaniec induction establishing `sieveF` / `sievef` bounds under `Ω₂(1, L)`.
5. Gaussian prime-sifting wrappers ready for Chen's theorem.
-/

open NumberField CMGold

namespace Shanks7

noncomputable section

open scoped BigOperators
open Finset Filter Topology
open Classical

/-! ### Section 1: Dickman, Buchstab, and Linear Sieve Functions -/

/-- Helper: continuity of the right-endpoint primitive of a continuous function on `[a, b]`. -/
private lemma continuousOn_integral_right {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun x => ∫ t in a..x, f t) (Set.Icc a b) := by
  have hint : IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable_of_Icc hab
  have h := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [Set.uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
  rwa [Set.uIcc_of_le hab] at h

/-- Helper: right-endpoint derivative of an interval integral of a continuous function on `[a, b]`. -/
private lemma hasDerivAt_integral_right_of_continuousOn {f : ℝ → ℝ} {a b u : ℝ}
    (hu : u ∈ Set.Ioo a b) (hf : ContinuousOn f (Set.Icc a b)) :
    HasDerivAt (fun x => ∫ t in a..x, f t) (f u) u := by
  have hint : IntervalIntegrable f MeasureTheory.volume a u :=
    (hf.mono (Set.Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc hu.1.le
  have hsm : StronglyMeasurableAtFilter f (nhds u) MeasureTheory.volume :=
    (hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
  have hcat : ContinuousAt f u := hf.continuousAt (Icc_mem_nhds hu.1 hu.2)
  exact intervalIntegral.integral_hasDerivAt_right hint hsm hcat

/-- Helper: interval integrability from `ContinuousOn` on `Set.Ici c`. -/
lemma intervalIntegrable_of_Ici {f : ℝ → ℝ} {c a b : ℝ}
    (hca : c ≤ a) (hab : a ≤ b) (hf : ContinuousOn f (Set.Ici c)) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  (hf.mono (fun _ (hx : _ ∈ Set.Icc a b) => le_trans hca hx.1)).intervalIntegrable_of_Icc hab

/-- Helper: continuity of `x ↦ ∫ t in a..x, f t` on `[a, ∞)` from `ContinuousOn f [a, ∞)`. -/
private lemma continuousOn_integral_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Set.Ici a)) :
    ContinuousOn (fun x => ∫ t in a..x, f t) (Set.Ici a) := by
  intro u hu
  have hau : a ≤ u := hu
  have hprim := continuousOn_integral_right (by linarith only [hau] : a ≤ u + 1)
    (hf.mono (fun _ (hx : _ ∈ Set.Icc a (u + 1)) => hx.1))
  have hmem : Set.Icc a (u + 1) ∈ nhdsWithin u (Set.Ici a) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (u + 1), isOpen_Iio, by simp, fun x hx => ⟨hx.2, le_of_lt hx.1⟩⟩
  exact (hprim u ⟨hau, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Helper: a continuous function on `[a, b]` with zero derivative on `(a, b)` is constant. -/
private lemma eq_of_hasDerivAt_zero_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    ∀ x ∈ Set.Icc a b, f x = f a := by
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) := by
    rw [interior_Icc]; exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun x hx => by
      rw [interior_Icc] at hx; rw [(hderiv x hx).deriv]
  have hanti : AntitoneOn f (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun x hx => by
      rw [interior_Icc] at hx; rw [(hderiv x hx).deriv]
  intro x hx
  exact le_antisymm (hanti ⟨le_rfl, hab⟩ hx hx.1) (hmono ⟨le_rfl, hab⟩ hx hx.1)

/-- Stepwise construction of the Dickman function `ρ(u)` on `[0, n + 1]`. -/
def dickmanStep : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, u =>
      if u ≤ (n + 1 : ℝ) then dickmanStep n u
      else dickmanStep n (n + 1 : ℝ) -
        ∫ t in ((n + 1 : ℝ))..u, dickmanStep n (t - 1) / t

/-- The Dickman function `ρ(u)` for `u ≥ 0`. -/
def dickmanRho (u : ℝ) : ℝ :=
  dickmanStep ⌊max u 0⌋₊ u

lemma dickmanStep_eq_of_le {n m : ℕ} (hnm : n ≤ m) {u : ℝ} (hu : u ≤ (n + 1 : ℝ)) :
    dickmanStep m u = dickmanStep n u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have huk : u ≤ (k + 1 : ℝ) := hu.trans (by exact_mod_cast (by omega : n + 1 ≤ k + 1))
    change (if u ≤ (k + 1 : ℝ) then dickmanStep k u else _) = dickmanStep n u
    rw [ite_eq_left huk, ih]

lemma dickmanRho_eq_step {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hun : u ≤ (n + 1 : ℝ)) :
    dickmanRho u = dickmanStep n u := by
  unfold dickmanRho
  rw [max_eq_left hu0]
  set k := ⌊u⌋₊
  by_cases hkn : k ≤ n
  · exact (dickmanStep_eq_of_le hkn (Nat.lt_floor_add_one u).le).symm
  · exact dickmanStep_eq_of_le (by omega) hun

lemma dickmanRho_of_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : dickmanRho u = 1 := by
  rw [dickmanRho_eq_step (n := 0) hu0 (by simpa using hu1)]; rfl

lemma dickmanStep_continuousOn (n : ℕ) : ContinuousOn (dickmanStep n) (Set.Ici (0 : ℝ)) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have hsub : ContinuousOn (fun t : ℝ => dickmanStep n (t - 1) / t) (Set.Ici (n + 1 : ℝ)) := by
      refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by
        have ht' : (n + 1 : ℝ) ≤ t := ht
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        linarith only [ht', hpos])
      exact ih.comp (continuousOn_id.sub continuousOn_const) (fun t ht => by
        have ht' : (n + 1 : ℝ) ≤ t := ht
        show 0 ≤ t - 1; linarith only [ht', (by positivity : (0 : ℝ) ≤ (n : ℝ))])
    have hcont_int : ContinuousOn (fun u => dickmanStep n (n + 1 : ℝ) -
        ∫ t in ((n + 1 : ℝ))..u, dickmanStep n (t - 1) / t) (Set.Ici (n + 1 : ℝ)) :=
      continuousOn_const.sub (continuousOn_integral_Ici hsub)
    have hEq : Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) (n + 1 : ℝ) ∪ Set.Ici (n + 1 : ℝ) := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
      constructor
      · intro hx; by_cases h : x ≤ (n + 1 : ℝ)
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (le_of_not_ge h)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact le_trans (by positivity) hx
    rw [hEq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · refine (ih.mono (fun _ (hx : _ ∈ Set.Icc (0 : ℝ) (n + 1 : ℝ)) => hx.1)).congr fun x hx => ?_
      change (if x ≤ (n + 1 : ℝ) then dickmanStep n x else _) = dickmanStep n x
      exact ite_eq_left hx.2
    · refine hcont_int.congr fun x hx => ?_
      change (if x ≤ (n + 1 : ℝ) then dickmanStep n x else _) = _
      by_cases h : x ≤ (n + 1 : ℝ)
      · have heq : x = (n + 1 : ℝ) := le_antisymm h hx
        dsimp only
        rw [ite_eq_left h, heq, intervalIntegral.integral_same, sub_zero]
      · rw [ite_eq_right h]

lemma dickmanRho_continuousOn : ContinuousOn dickmanRho (Set.Ici (0 : ℝ)) := by
  intro u hu
  set n := ⌊u⌋₊ + 1
  have hu_lt : u < (n + 1 : ℝ) := by
    have hlt := Nat.lt_floor_add_one u
    push_cast [n]; linarith only [hlt]
  have hmem : Set.Icc (0 : ℝ) (n + 1 : ℝ) ∈ nhdsWithin u (Set.Ici (0 : ℝ)) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (n + 1 : ℝ), isOpen_Iio, hu_lt, fun x hx => ⟨hx.2, le_of_lt hx.1⟩⟩
  have hcont := ((dickmanStep_continuousOn n).mono (fun _ (hx : _ ∈ Set.Icc (0 : ℝ) (n + 1 : ℝ)) => hx.1))
    u ⟨hu, hu_lt.le⟩
  have hcongr : dickmanRho =ᶠ[nhdsWithin u (Set.Ici (0 : ℝ))] dickmanStep n := by
    filter_upwards [hmem] with x hx
    exact dickmanRho_eq_step hx.1 hx.2
  exact (hcont.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hcongr
    (dickmanRho_eq_step hu hu_lt.le)

lemma dickmanRho_eq_sub_integral {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hnu : (n : ℝ) ≤ u) (hu1 : u ≤ (n + 1 : ℝ)) :
    dickmanRho u = dickmanRho (n : ℝ) - ∫ t in (n : ℝ)..u, dickmanRho (t - 1) / t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  have hu0 : 0 ≤ u := le_trans (by positivity) hnu
  have hnu' : (m : ℝ) + 1 ≤ u := by rw [← hcast]; exact hnu
  have hu1' : u ≤ ((m + 1 : ℕ) : ℝ) + 1 := hu1
  rw [dickmanRho_eq_step (n := m + 1) hu0 (by push_cast at hu1' ⊢; linarith only [hu1'])]
  rw [dickmanRho_eq_step (n := m) (by positivity) (by rw [hcast])]
  change (if u ≤ (m + 1 : ℝ) then dickmanStep m u else dickmanStep m (m + 1 : ℝ) -
      ∫ t in ((m + 1 : ℝ))..u, dickmanStep m (t - 1) / t) =
    dickmanStep m ((m + 1 : ℕ) : ℝ) - ∫ t in ((m + 1 : ℕ) : ℝ)..u, dickmanRho (t - 1) / t
  rw [hcast]
  by_cases hle : u ≤ (m + 1 : ℝ)
  · have heq : u = (m + 1 : ℝ) := le_antisymm hle hnu'
    rw [ite_eq_left hle, heq, intervalIntegral.integral_same, sub_zero]
  · rw [ite_eq_right hle]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hnu'] at ht
    congr 1
    exact (dickmanRho_eq_step (n := m) (by linarith only [ht.1, (by positivity : (0 : ℝ) ≤ (m : ℝ))])
      (by push_cast at hu1'; linarith only [ht.2, hu1'])).symm

lemma dickmanRho_hasDerivAt_Ioo {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu : u ∈ Set.Ioo (n : ℝ) (n + 1 : ℝ)) :
    HasDerivAt dickmanRho (- dickmanRho (u - 1) / u) u := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hf_cont : ContinuousOn (fun t => dickmanRho (t - 1) / t) (Set.Icc (n : ℝ) (n + 1 : ℝ)) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by linarith only [ht.1, hn1])
    exact dickmanRho_continuousOn.comp (continuousOn_id.sub continuousOn_const) (fun t ht => by
      show 0 ≤ t - 1; linarith only [ht.1, hn1])
  have hprim := hasDerivAt_integral_right_of_continuousOn hu hf_cont
  have hsub := (hasDerivAt_const u (dickmanRho (n : ℝ))).sub hprim
  have h0 : 0 - dickmanRho (u - 1) / u = - dickmanRho (u - 1) / u := by ring
  rw [h0] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
  exact dickmanRho_eq_sub_integral hn hx.1.le hx.2.le

/-- Helper: `y ↦ y * ρ(y) - ∫_{y-1}^y ρ(t) dt` is constant on `[n, n + 1]` for every `n ≥ 1`. -/
private lemma dickman_mul_sub_integral_const {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) (n + 1 : ℝ)) :
    x * dickmanRho x - ∫ t in (x - 1)..x, dickmanRho t =
      (n : ℝ) * dickmanRho (n : ℝ) - ∫ t in ((n : ℝ) - 1)..(n : ℝ), dickmanRho t := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprim_cont := continuousOn_integral_Ici dickmanRho_continuousOn
  have hrew : ∀ y ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
      (∫ t in (y - 1)..y, dickmanRho t) =
        (∫ t in (0 : ℝ)..y, dickmanRho t) - ∫ t in (0 : ℝ)..(y - 1), dickmanRho t := by
    intro y hy
    have h1 := intervalIntegrable_of_Ici (c := 0) (a := 0) (b := y - 1) le_rfl (by linarith only [hy.1, hn1]) dickmanRho_continuousOn
    have h2 := intervalIntegrable_of_Ici (c := 0) (a := y - 1) (b := y) (by linarith only [hy.1, hn1]) (by linarith) dickmanRho_continuousOn
    linarith only [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hcont_g : ContinuousOn (fun y => y * dickmanRho y - ∫ t in (y - 1)..y, dickmanRho t)
      (Set.Icc (n : ℝ) (n + 1 : ℝ)) := by
    refine (continuousOn_id.mul (dickmanRho_continuousOn.mono fun y (hy : y ∈ Set.Icc (n : ℝ) (n + 1 : ℝ)) =>
      show (0 : ℝ) ≤ y by linarith only [hy.1, hn1])).sub ?_
    refine ContinuousOn.congr ?_ hrew
    exact (hprim_cont.mono fun y (hy : y ∈ Set.Icc (n : ℝ) (n + 1 : ℝ)) => show (0 : ℝ) ≤ y by linarith only [hy.1, hn1]).sub
      (hprim_cont.comp (continuousOn_id.sub continuousOn_const) fun y (hy : y ∈ Set.Icc (n : ℝ) (n + 1 : ℝ)) =>
        by show 0 ≤ y - 1; linarith only [hy.1, hn1])
  have hderiv_g : ∀ y ∈ Set.Ioo (n : ℝ) (n + 1 : ℝ),
      HasDerivAt (fun z => z * dickmanRho z - ∫ t in (z - 1)..z, dickmanRho t) 0 y := by
    intro y hy
    have h1 : HasDerivAt (fun z => z * dickmanRho z) (1 * dickmanRho y + y * (-dickmanRho (y - 1) / y)) y :=
      (hasDerivAt_id y).mul (dickmanRho_hasDerivAt_Ioo hn hy)
    have hcont_big : ContinuousOn dickmanRho (Set.Icc (0 : ℝ) (n + 2 : ℝ)) :=
      dickmanRho_continuousOn.mono fun _ (ht : _ ∈ Set.Icc (0 : ℝ) (n + 2 : ℝ)) => ht.1
    have hp1 := hasDerivAt_integral_right_of_continuousOn
      (u := y) ⟨by linarith only [hy.1, hn1], by linarith only [hy.2]⟩ hcont_big
    have hp2_raw := (hasDerivAt_integral_right_of_continuousOn
      (u := y - 1) ⟨by linarith only [hy.1, hn1], by linarith only [hy.2]⟩ hcont_big).comp y
      ((hasDerivAt_id y).sub (hasDerivAt_const y (1 : ℝ)))
    have hp2 : HasDerivAt (fun z => ∫ t in (0 : ℝ)..(z - 1), dickmanRho t) (dickmanRho (y - 1)) y := by
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_zero, mul_one] using hp2_raw
    have h2 : HasDerivAt (fun z => ∫ t in (z - 1)..z, dickmanRho t) (dickmanRho y - dickmanRho (y - 1)) y := by
      have hsub' := hp1.sub hp2
      refine hsub'.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact hrew z ⟨hz.1.le, hz.2.le⟩
    have hval : 1 * dickmanRho y + y * (-dickmanRho (y - 1) / y) - (dickmanRho y - dickmanRho (y - 1)) = 0 := by
      have hy0 : y ≠ 0 := by linarith only [hy.1, hn1]
      field_simp [hy0]; ring
    rw [← hval]; exact h1.sub h2
  exact eq_of_hasDerivAt_zero_Ioo (by linarith) hcont_g hderiv_g x hx

/-- Fundamental Dickman integral identity: `u * ρ(u) = ∫_{u-1}^u ρ(t) dt` for all `u ≥ 1`. -/
lemma mul_dickmanRho_eq_integral {u : ℝ} (hu : 1 ≤ u) :
    u * dickmanRho u = ∫ t in (u - 1)..u, dickmanRho t := by
  suffices h : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
      x * dickmanRho x - ∫ t in (x - 1)..x, dickmanRho t = 0 by
    have hfl : 1 ≤ ⌊u⌋₊ := (Nat.one_le_floor_iff u).2 hu
    have hx : u ∈ Set.Icc (⌊u⌋₊ : ℝ) ((⌊u⌋₊ : ℝ) + 1) :=
      ⟨Nat.floor_le (by linarith), (Nat.lt_floor_add_one u).le⟩
    linarith only [h ⌊u⌋₊ hfl u hx]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx
    rw [dickman_mul_sub_integral_const le_rfl hx, Nat.cast_one, dickmanRho_of_le_one (by norm_num) le_rfl]
    have hint1 : (∫ t in (1 - 1 : ℝ)..1, dickmanRho t) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      rw [sub_self]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact dickmanRho_of_le_one ht.1 ht.2
    rw [hint1, intervalIntegral.integral_const]; norm_num
  | succ k hk ih =>
    intro x hx
    rw [dickman_mul_sub_integral_const (by omega : 1 ≤ k + 1) hx]
    have hprev := ih ((k : ℝ) + 1) ⟨by linarith, le_rfl⟩
    simpa [Nat.cast_add, Nat.cast_one] using hprev

lemma dickmanRho_pos {u : ℝ} (hu : 0 ≤ u) : 0 < dickmanRho u := by
  suffices h : ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) (n + 1 : ℝ), 0 < dickmanRho x by
    exact h ⌊u⌋₊ u ⟨hu, (Nat.lt_floor_add_one u).le⟩
  intro n
  induction n with
  | zero =>
    intro x hx; rw [dickmanRho_of_le_one hx.1 (by simpa using hx.2)]; norm_num
  | succ n ih =>
    intro x hx
    by_cases hle : x ≤ (n + 1 : ℝ)
    · exact ih x ⟨hx.1, hle⟩
    · have hgt : (n + 1 : ℝ) < x := lt_of_not_ge hle
      by_contra hnp
      push Not at hnp
      let S := {y : ℝ | y ∈ Set.Icc (n + 1 : ℝ) ((n + 1 : ℝ) + 1) ∧ dickmanRho y ≤ 0}
      have hS_ne : S.Nonempty := ⟨x, ⟨hgt.le, by push_cast at hx; linarith only [hx.2]⟩, hnp⟩
      have hS_bdd : BddBelow S := ⟨n + 1, fun y hy => hy.1.1⟩
      set s := sInf S
      have hS_closed : IsClosed S := by
        have h1 : S = Set.Icc (n + 1 : ℝ) ((n + 1 : ℝ) + 1) ∩ (dickmanRho ⁻¹' Set.Iic 0) := rfl
        rw [h1]
        exact (dickmanRho_continuousOn.mono fun _ (hy : _ ∈ Set.Icc (n + 1 : ℝ) ((n + 1 : ℝ) + 1)) =>
          le_trans (by positivity) hy.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hs_mem : s ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hn1_pos : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith only [(by positivity : (0 : ℝ) ≤ (n : ℝ))]
      have hs_gt : (n + 1 : ℝ) < s := by
        have hne : s ≠ (n + 1 : ℝ) := fun heq => by
          have := ih (n + 1 : ℝ) ⟨by positivity, le_rfl⟩
          linarith only [this, heq ▸ hs_mem.2]
        exact lt_of_le_of_ne hs_mem.1.1 hne.symm
      have hs_pos : ∀ t ∈ Set.Ico (s - 1) s, 0 < dickmanRho t := by
        intro t ht
        by_cases ht1 : t ≤ (n + 1 : ℝ)
        · exact ih t ⟨by linarith only [ht.1, hs_gt, hn1_pos], ht1⟩
        · by_contra hle0
          push Not at hle0
          have hmemS : t ∈ S := ⟨⟨le_of_not_ge ht1, le_trans ht.2.le hs_mem.1.2⟩, hle0⟩
          linarith only [csInf_le hS_bdd hmemS, ht.2]
      have hs1 : 1 ≤ s := by linarith only [hs_gt, hn1_pos]
      have hmul_s := mul_dickmanRho_eq_integral hs1
      have hcont_s : ContinuousOn dickmanRho (Set.Icc (s - 1) s) :=
        dickmanRho_continuousOn.mono fun t (ht : t ∈ Set.Icc (s - 1) s) => show (0 : ℝ) ≤ t by linarith only [ht.1, hs1]
      have hs_nn : 0 ≤ dickmanRho s := by
        have htend : Tendsto (fun k : ℕ => s - 1 / ((k : ℝ) + 2)) atTop (nhdsWithin s (Set.Icc (s - 1) s)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) := by
              have hbase : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat
              refine (hbase.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
            simpa using tendsto_const_nhds.sub h0
          · refine Eventually.of_forall fun k => ⟨?_, ?_⟩
            · have hle1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 :=
                div_le_one_of_le₀ (by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)
              linarith only [hle1]
            · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
              linarith only [hpos]
        exact ge_of_tendsto ((hcont_s s ⟨by linarith, le_rfl⟩).tendsto.comp htend) (Eventually.of_forall fun k => by
          have hle1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 :=
            div_le_one_of_le₀ (by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          exact (hs_pos _ ⟨by linarith only [hle1], by linarith only [hpos]⟩).le)
      have hint_pos : 0 < ∫ t in (s - 1)..s, dickmanRho t :=
        intervalIntegral.integral_pos (by linarith) hcont_s
          (fun t ht => by
            by_cases hts : t = s
            · rw [hts]; exact hs_nn
            · exact (hs_pos t ⟨ht.1.le, lt_of_le_of_ne ht.2 hts⟩).le)
          ⟨s - 1, ⟨le_rfl, by linarith⟩, hs_pos (s - 1) ⟨le_rfl, by linarith⟩⟩
      have hmul_le : s * dickmanRho s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hs1]) hs_mem.2
      linarith only [hmul_s, hint_pos, hmul_le]

lemma dickmanRho_antitone : AntitoneOn dickmanRho (Set.Ici (0 : ℝ)) := by
  have hpiece : ∀ n : ℕ, AntitoneOn dickmanRho (Set.Icc (n : ℝ) (n + 1 : ℝ)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      intro x hx y hy _
      rw [dickmanRho_of_le_one hx.1 (by simpa using hx.2), dickmanRho_of_le_one hy.1 (by simpa using hy.2)]
    · have hn1 : 1 ≤ n := by omega
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hcont : ContinuousOn dickmanRho (Set.Icc (n : ℝ) (n + 1 : ℝ)) :=
        dickmanRho_continuousOn.mono fun _ (hx : _ ∈ Set.Icc (n : ℝ) (n + 1 : ℝ)) => le_trans (by positivity) hx.1
      have hdiff : DifferentiableOn ℝ dickmanRho (interior (Set.Icc (n : ℝ) (n + 1 : ℝ))) := by
        rw [interior_Icc]
        exact fun x hx => (dickmanRho_hasDerivAt_Ioo hn1 hx).differentiableAt.differentiableWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiff fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(dickmanRho_hasDerivAt_Ioo hn1 hx).deriv]
      have hpos1 : 0 < dickmanRho (x - 1) := dickmanRho_pos (by linarith only [hx.1, hn1r])
      have hxpos : 0 < x := by linarith only [hx.1, hn1r]
      have : 0 ≤ dickmanRho (x - 1) / x := div_nonneg hpos1.le hxpos.le
      rw [neg_div]; linarith only [this]
  have hnat : ∀ k : ℕ, ∀ x y : ℝ, 0 ≤ x → x ≤ y → ⌊y⌋₊ ≤ ⌊x⌋₊ + k → dickmanRho y ≤ dickmanRho x := by
    intro k
    induction k with
    | zero =>
      intro x y hx hxy hfl
      have hfeq : ⌊x⌋₊ = ⌊y⌋₊ := le_antisymm (Nat.floor_mono hxy) (by omega)
      refine hpiece ⌊x⌋₊ ⟨Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
        ⟨hfeq ▸ Nat.floor_le (le_trans hx hxy), hfeq ▸ (Nat.lt_floor_add_one y).le⟩ hxy
    | succ k ih =>
      intro x y hx hxy hfl
      by_cases hle : ⌊y⌋₊ ≤ ⌊x⌋₊ + k
      · exact ih x y hx hxy hle
      · have hmid : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ y := by
          have : ⌊x⌋₊ + 1 ≤ ⌊y⌋₊ := by omega
          exact le_trans (by exact_mod_cast this) (Nat.floor_le (le_trans hx hxy))
        have h1 : dickmanRho ((⌊x⌋₊ : ℝ) + 1) ≤ dickmanRho x :=
          hpiece ⌊x⌋₊ ⟨Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
            ⟨by linarith, le_rfl⟩ (Nat.lt_floor_add_one x).le
        have h2 : dickmanRho y ≤ dickmanRho ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
          refine ih ((⌊x⌋₊ + 1 : ℕ) : ℝ) y (by positivity) hmid ?_
          rw [Nat.floor_natCast]; omega
        simpa [Nat.cast_add, Nat.cast_one] using h2.trans (by simpa [Nat.cast_add, Nat.cast_one] using h1)
  intro x hx y hy hxy
  exact hnat ⌊y⌋₊ x y hx hxy (by omega)

lemma dickmanRho_le_inv_factorial (n : ℕ) {u : ℝ} (hu : (n : ℝ) ≤ u) :
    dickmanRho u ≤ 1 / (Nat.factorial n : ℝ) := by
  induction n generalizing u with
  | zero =>
    have h1 := dickmanRho_antitone (le_refl (0 : ℝ)) (by simpa using hu) (by simpa using hu)
    rw [dickmanRho_of_le_one le_rfl (by norm_num)] at h1
    simpa using h1
  | succ n ih =>
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    have hu1 : 1 ≤ u := le_trans hn1 hu
    have hmul := mul_dickmanRho_eq_integral hu1
    have hbd : ∫ t in (u - 1)..u, dickmanRho t ≤ 1 / (Nat.factorial n : ℝ) := by
      calc ∫ t in (u - 1)..u, dickmanRho t
          ≤ ∫ _t in (u - 1)..u, (1 / (Nat.factorial n : ℝ)) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_of_Ici (c := 0) (by linarith only [hu1]) (by linarith) dickmanRho_continuousOn)
              intervalIntegrable_const fun t ht => ih (by push_cast at hu; linarith only [ht.1, hu])
        _ = 1 / (Nat.factorial n : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hu_pos : 0 < u := by linarith only [hu1]
    have h1 : dickmanRho u ≤ (1 / (Nat.factorial n : ℝ)) / u := by
      rw [le_div_iff₀ hu_pos, mul_comm, hmul]; exact hbd
    have h2 : (1 / (Nat.factorial n : ℝ)) / u ≤ (1 / (Nat.factorial n : ℝ)) / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hu
    have h3 : (1 / (Nat.factorial n : ℝ)) / ((n + 1 : ℕ) : ℝ) = 1 / (Nat.factorial (n + 1) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; ring
    linarith only [h1, h2, h3]

lemma dickmanRho_Icc_one_two {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    dickmanRho u = 1 - Real.log u := by
  rw [dickmanRho_eq_sub_integral (n := 1) le_rfl (by simpa using hu1) (by norm_num; linarith only [hu2])]
  rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, dickmanRho_of_le_one (by norm_num) le_rfl]
  have hint : (∫ t in (1 : ℝ)..u, dickmanRho (t - 1) / t) = ∫ t in (1 : ℝ)..u, t⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hu1] at ht
    rw [dickmanRho_of_le_one (by linarith only [ht.1]) (by linarith only [ht.2, hu2]), one_div]
  rw [hint, integral_inv_of_pos (by norm_num) (by linarith only [hu1]), div_one]

/-- Stepwise construction of Buchstab's function `ω(s)` on `[1, n + 2]`. -/
def buchstabStep : ℕ → ℝ → ℝ
  | 0, s => 1 / s
  | n + 1, s =>
      if s ≤ (n + 2 : ℝ) then buchstabStep n s
      else ((n + 2 : ℝ) * buchstabStep n (n + 2 : ℝ) +
        ∫ t in ((n + 2 : ℝ))..s, buchstabStep n (t - 1)) / s

/-- Buchstab's function `ω(s)` for `s ≥ 1`. -/
def buchstabOmega (s : ℝ) : ℝ :=
  buchstabStep (⌊max s 1⌋₊ - 1) s

lemma buchstabStep_eq_of_le {n m : ℕ} (hnm : n ≤ m) {s : ℝ} (hs : s ≤ (n + 2 : ℝ)) :
    buchstabStep m s = buchstabStep n s := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hsk : s ≤ (k + 2 : ℝ) := hs.trans (by exact_mod_cast (by omega : n + 2 ≤ k + 2))
    change (if s ≤ (k + 2 : ℝ) then buchstabStep k s else _) = buchstabStep n s
    rw [ite_eq_left hsk, ih]

lemma buchstabOmega_eq_step {n : ℕ} {s : ℝ} (hs1 : 1 ≤ s) (hsn : s ≤ (n + 2 : ℝ)) :
    buchstabOmega s = buchstabStep n s := by
  unfold buchstabOmega
  rw [max_eq_left hs1]
  set k := ⌊s⌋₊ - 1
  have hfl : 1 ≤ ⌊s⌋₊ := (Nat.one_le_floor_iff s).2 hs1
  have hsk : s ≤ (k + 2 : ℝ) := by
    have hlt := (Nat.lt_floor_add_one s).le
    have hk : (k + 2 : ℝ) = (⌊s⌋₊ : ℝ) + 1 := by
      have : k + 2 = ⌊s⌋₊ + 1 := by omega
      exact_mod_cast this
    linarith only [hlt, hk]
  by_cases hkn : k ≤ n
  · exact (buchstabStep_eq_of_le hkn hsk).symm
  · exact buchstabStep_eq_of_le (by omega) hsn

lemma buchstabOmega_Icc_one_two {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    buchstabOmega s = 1 / s := by
  rw [buchstabOmega_eq_step (n := 0) hs1 (by simpa using hs2)]; rfl

lemma buchstabStep_continuousOn (n : ℕ) : ContinuousOn (buchstabStep n) (Set.Ici (1 : ℝ)) := by
  induction n with
  | zero =>
    exact continuousOn_const.div continuousOn_id fun x hx => by
      have : (1 : ℝ) ≤ x := hx; linarith only [this]
  | succ n ih =>
    have hsub : ContinuousOn (fun t : ℝ => buchstabStep n (t - 1)) (Set.Ici (n + 2 : ℝ)) :=
      ih.comp (continuousOn_id.sub continuousOn_const) (fun t ht => by
        have ht' : (n + 2 : ℝ) ≤ t := ht
        show 1 ≤ t - 1; linarith only [ht', (by positivity : (0 : ℝ) ≤ (n : ℝ))])
    have hcont_int : ContinuousOn (fun s => ((n + 2 : ℝ) * buchstabStep n (n + 2 : ℝ) +
        ∫ t in ((n + 2 : ℝ))..s, buchstabStep n (t - 1)) / s) (Set.Ici (n + 2 : ℝ)) :=
      (continuousOn_const.add (continuousOn_integral_Ici hsub)).div continuousOn_id (fun s hs => by
        have hs' : (n + 2 : ℝ) ≤ s := hs
        have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
        linarith only [hs', hpos])
    have hEq : Set.Ici (1 : ℝ) = Set.Icc (1 : ℝ) (n + 2 : ℝ) ∪ Set.Ici (n + 2 : ℝ) := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
      constructor
      · intro hx; by_cases h : x ≤ (n + 2 : ℝ)
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (le_of_not_ge h)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · linarith only [hx, (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    rw [hEq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · refine (ih.mono (fun _ (hx : _ ∈ Set.Icc (1 : ℝ) (n + 2 : ℝ)) => hx.1)).congr fun x hx => ?_
      change (if x ≤ (n + 2 : ℝ) then buchstabStep n x else _) = buchstabStep n x
      exact ite_eq_left hx.2
    · refine hcont_int.congr fun x hx => ?_
      change (if x ≤ (n + 2 : ℝ) then buchstabStep n x else _) = _
      by_cases h : x ≤ (n + 2 : ℝ)
      · have heq : x = (n + 2 : ℝ) := le_antisymm h hx
        dsimp only
        rw [ite_eq_left h, heq, intervalIntegral.integral_same, add_zero, mul_div_cancel_left₀ _ (by positivity)]
      · rw [ite_eq_right h]

lemma buchstabOmega_continuousOn : ContinuousOn buchstabOmega (Set.Ici (1 : ℝ)) := by
  intro s hs
  set n := ⌊s⌋₊
  have hs_lt : s < (n + 2 : ℝ) := by
    have hlt := Nat.lt_floor_add_one s
    push_cast [n]; linarith only [hlt]
  have hmem : Set.Icc (1 : ℝ) (n + 2 : ℝ) ∈ nhdsWithin s (Set.Ici (1 : ℝ)) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (n + 2 : ℝ), isOpen_Iio, hs_lt, fun x hx => ⟨hx.2, le_of_lt hx.1⟩⟩
  have hcont := ((buchstabStep_continuousOn n).mono (fun _ (hx : _ ∈ Set.Icc (1 : ℝ) (n + 2 : ℝ)) => hx.1))
    s ⟨hs, hs_lt.le⟩
  have hcongr : buchstabOmega =ᶠ[nhdsWithin s (Set.Ici (1 : ℝ))] buchstabStep n := by
    filter_upwards [hmem] with x hx
    exact buchstabOmega_eq_step hx.1 hx.2
  exact (hcont.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hcongr
    (buchstabOmega_eq_step hs hs_lt.le)

lemma mul_buchstabOmega_eq_add_integral {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hns : (n : ℝ) ≤ s) (hs1 : s ≤ (n + 1 : ℝ)) :
    s * buchstabOmega s = (n : ℝ) * buchstabOmega (n : ℝ) + ∫ t in (n : ℝ)..s, buchstabOmega (t - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; rfl
  have hns' : (m : ℝ) + 2 ≤ s := by rw [← hcast]; exact hns
  have hs_ge1 : 1 ≤ s := by linarith only [hns', (by positivity : (0 : ℝ) ≤ (m : ℝ))]
  have hs0 : s ≠ 0 := by linarith only [hs_ge1]
  rw [buchstabOmega_eq_step (n := m + 1) hs_ge1 (by push_cast at hs1 ⊢; linarith only [hs1])]
  rw [buchstabOmega_eq_step (n := m) (by push_cast; linarith) (by rw [hcast])]
  change s * (if s ≤ (m + 2 : ℝ) then buchstabStep m s else
      ((m + 2 : ℝ) * buchstabStep m (m + 2 : ℝ) + ∫ t in ((m + 2 : ℝ))..s, buchstabStep m (t - 1)) / s) =
    ((m + 2 : ℕ) : ℝ) * buchstabStep m ((m + 2 : ℕ) : ℝ) + ∫ t in ((m + 2 : ℕ) : ℝ)..s, buchstabOmega (t - 1)
  rw [hcast]
  by_cases hle : s ≤ (m + 2 : ℝ)
  · have heq : s = (m + 2 : ℝ) := le_antisymm hle hns'
    rw [ite_eq_left hle, heq, intervalIntegral.integral_same, add_zero]
  · rw [ite_eq_right hle, mul_div_cancel₀ _ hs0]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hns'] at ht
    exact (buchstabOmega_eq_step (n := m) (by linarith only [ht.1, (by positivity : (0 : ℝ) ≤ (m : ℝ))])
      (by push_cast at hs1; linarith only [ht.2, hs1])).symm

lemma mul_buchstabOmega_sub_eq_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * buchstabOmega b - a * buchstabOmega a = ∫ t in a..b, buchstabOmega (t - 1) := by
  have hcont_all : ContinuousOn (fun t => buchstabOmega (t - 1)) (Set.Ici (2 : ℝ)) :=
    buchstabOmega_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun t ht => by
      show 1 ≤ t - 1; linarith only [show (2 : ℝ) ≤ t from ht]
  have hpiece : ∀ n : ℕ, 2 ≤ n → ∀ x y : ℝ, (n : ℝ) ≤ x → x ≤ y → y ≤ (n + 1 : ℝ) →
      y * buchstabOmega y - x * buchstabOmega x = ∫ t in x..y, buchstabOmega (t - 1) := by
    intro n hn x y hnx hxy hyn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx := mul_buchstabOmega_eq_add_integral hn hnx (le_trans hxy hyn)
    have hy := mul_buchstabOmega_eq_add_integral hn (le_trans hnx hxy) hyn
    have h1 := intervalIntegrable_of_Ici hn2 hnx hcont_all
    have h2 := intervalIntegrable_of_Ici (le_trans hn2 hnx) hxy hcont_all
    linarith only [hx, hy, intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hnat : ∀ k : ℕ, ∀ x y : ℝ, 2 ≤ x → x ≤ y → ⌊y⌋₊ ≤ ⌊x⌋₊ + k →
      y * buchstabOmega y - x * buchstabOmega x = ∫ t in x..y, buchstabOmega (t - 1) := by
    intro k
    induction k with
    | zero =>
      intro x y hx hxy hfl
      have hfeq : ⌊x⌋₊ = ⌊y⌋₊ := le_antisymm (Nat.floor_mono hxy) (by omega)
      have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
      exact hpiece ⌊x⌋₊ hn2 x y (Nat.floor_le (by linarith)) hxy
        (hfeq ▸ (Nat.lt_floor_add_one y).le)
    | succ k ih =>
      intro x y hx hxy hfl
      by_cases hle : ⌊y⌋₊ ≤ ⌊x⌋₊ + k
      · exact ih x y hx hxy hle
      · have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
        have hmid : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ y := by
          have : ⌊x⌋₊ + 1 ≤ ⌊y⌋₊ := by omega
          exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
        have h1 := hpiece ⌊x⌋₊ hn2 x ((⌊x⌋₊ : ℝ) + 1) (Nat.floor_le (by linarith))
          (Nat.lt_floor_add_one x).le le_rfl
        have h2 := ih ((⌊x⌋₊ + 1 : ℕ) : ℝ) y (by exact_mod_cast (by omega : 2 ≤ ⌊x⌋₊ + 1)) hmid
          (by rw [Nat.floor_natCast]; omega)
        have hi1 := intervalIntegrable_of_Ici (c := 2) (a := x) (b := (⌊x⌋₊ : ℝ) + 1) hx (Nat.lt_floor_add_one x).le hcont_all
        have hi2 := intervalIntegrable_of_Ici (c := 2) (a := (⌊x⌋₊ : ℝ) + 1) (b := y)
          (by have h2' : (2 : ℝ) ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ ⌊x⌋₊ + 1)
              simpa [Nat.cast_add, Nat.cast_one] using h2')
          (by simpa [Nat.cast_add, Nat.cast_one] using hmid) hcont_all
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        push_cast at h2
        linarith only [h1, h2, hadd]
  exact hnat ⌊b⌋₊ a b ha hab (by omega)

lemma buchstabOmega_Icc_two_three {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
    buchstabOmega s = (1 + Real.log (s - 1)) / s := by
  have h := mul_buchstabOmega_eq_add_integral (n := 2) le_rfl (by simpa using hs2) (by norm_num; linarith only [hs3])
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, buchstabOmega_Icc_one_two (by norm_num) le_rfl] at h
  have hint : (∫ t in (2 : ℝ)..s, buchstabOmega (t - 1)) = ∫ t in (1 : ℝ)..(s - 1), t⁻¹ := by
    have h1 : (∫ t in (2 : ℝ)..s, buchstabOmega (t - 1)) = ∫ t in (2 : ℝ)..s, (t - 1)⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs2] at ht
      rw [buchstabOmega_Icc_one_two (by linarith only [ht.1]) (by linarith only [ht.2, hs3]), one_div]
    rw [h1, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u⁻¹) (1 : ℝ)]
    norm_num
  rw [hint, integral_inv_of_pos (by norm_num) (by linarith only [hs2]), div_one] at h
  have hs0 : s ≠ 0 := by linarith only [hs2]
  rw [eq_div_iff hs0, mul_comm]; linarith only [h]

/-- Nested interval enclosures `[lo, hi]` for `buchstabOmega` on `[n + 1, n + 2]`. -/
def buchstabBounds : ℕ → ℝ × ℝ
  | 0 => (1 / 2, 1)
  | n + 1 =>
      let prev := buchstabBounds n
      let val := buchstabOmega ((n + 2 : ℕ) : ℝ)
      let step : ℝ := 1 / ((n + 3 : ℕ) : ℝ)
      (val + step * (prev.1 - val), val + step * (prev.2 - val))

lemma buchstabBounds_spec (n : ℕ) :
    (∀ s ∈ Set.Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
      (buchstabBounds n).1 ≤ buchstabOmega s ∧ buchstabOmega s ≤ (buchstabBounds n).2) ∧
    (buchstabBounds n).2 - (buchstabBounds n).1 = 1 / (Nat.factorial (n + 2) : ℝ) := by
  induction n with
  | zero =>
    refine ⟨fun s hs => ?_, by change (1 : ℝ) - 1 / 2 = _; norm_num [Nat.factorial]⟩
    have hs1 : (1 : ℝ) ≤ s := by simpa using hs.1
    have hs2 : s ≤ 2 := by simpa using hs.2
    rw [buchstabOmega_Icc_one_two hs1 hs2]
    change (1 / 2 : ℝ) ≤ 1 / s ∧ 1 / s ≤ 1
    exact ⟨one_div_le_one_div_of_le (by linarith only [hs1]) hs2,
      div_le_one_of_le₀ hs1 (by linarith only [hs1])⟩
  | succ n ih =>
    rcases ih with ⟨hmem, hgap⟩
    have hval := hmem ((n + 2 : ℕ) : ℝ) ⟨by push_cast; linarith, le_rfl⟩
    set L := (buchstabBounds n).1
    set U := (buchstabBounds n).2
    set v := buchstabOmega ((n + 2 : ℕ) : ℝ)
    set step : ℝ := 1 / ((n + 3 : ℕ) : ℝ)
    have hgap_next : (v + step * (U - v)) - (v + step * (L - v)) = 1 / (Nat.factorial (n + 3) : ℝ) := by
      have h1 : (v + step * (U - v)) - (v + step * (L - v)) = step * (U - L) := by ring
      have hfac3 : Nat.factorial (n + 3) = (n + 3) * Nat.factorial (n + 2) := Nat.factorial_succ (n + 2)
      rw [h1, hgap, hfac3, Nat.cast_mul]
      dsimp only [step]; ring
    refine ⟨fun s hs => ?_, by change (v + step * (U - v)) - (v + step * (L - v)) = _; exact hgap_next⟩
    have hn2 : 2 ≤ n + 2 := by omega
    have hn2r : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hn2
    have hns : ((n + 2 : ℕ) : ℝ) ≤ s := hs.1
    have hs3 : s ≤ ((n + 3 : ℕ) : ℝ) := hs.2
    have hmul := mul_buchstabOmega_eq_add_integral hn2 hns (by push_cast at hs3 ⊢; linarith only [hs3])
    have hs_pos : 0 < s := by linarith only [hns, hn2r]
    have hcont_o : ContinuousOn (fun t => buchstabOmega (t - 1)) (Set.Ici (2 : ℝ)) :=
      buchstabOmega_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun t ht => by
        show 1 ≤ t - 1; linarith only [show (2 : ℝ) ≤ t from ht]
    have hint_o : IntervalIntegrable (fun t => buchstabOmega (t - 1)) MeasureTheory.volume ((n + 2 : ℕ) : ℝ) s :=
      intervalIntegrable_of_Ici hn2r hns hcont_o
    have hdiff : s * (buchstabOmega s - v) = ∫ t in ((n + 2 : ℕ) : ℝ)..s, (buchstabOmega (t - 1) - v) := by
      have hint_v : (∫ _t in ((n + 2 : ℕ) : ℝ)..s, v) = (s - ((n + 2 : ℕ) : ℝ)) * v := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [intervalIntegral.integral_sub hint_o intervalIntegrable_const, hint_v]
      linarith only [hmul]
    have hratio : (s - ((n + 2 : ℕ) : ℝ)) / s ≤ step := by
      dsimp only [step]
      rw [div_le_div_iff₀ hs_pos (by positivity)]
      push_cast at hs3 ⊢
      nlinarith only [hns, hs3]
    have hint_sub : IntervalIntegrable (fun t => buchstabOmega (t - 1) - v) MeasureTheory.volume ((n + 2 : ℕ) : ℝ) s :=
      hint_o.sub intervalIntegrable_const
    have hlo_int : (s - ((n + 2 : ℕ) : ℝ)) * (L - v) ≤ ∫ t in ((n + 2 : ℕ) : ℝ)..s, (buchstabOmega (t - 1) - v) := by
      have hconst : (s - ((n + 2 : ℕ) : ℝ)) * (L - v) = ∫ _t in ((n + 2 : ℕ) : ℝ)..s, (L - v) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hns intervalIntegrable_const hint_sub fun t ht => ?_
      have ht_mem : t - 1 ∈ Set.Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
        constructor <;> (push_cast at ht hs3 ⊢; linarith only [ht.1, ht.2, hs3])
      linarith only [(hmem (t - 1) ht_mem).1]
    have hhi_int : ∫ t in ((n + 2 : ℕ) : ℝ)..s, (buchstabOmega (t - 1) - v) ≤ (s - ((n + 2 : ℕ) : ℝ)) * (U - v) := by
      have hconst : (s - ((n + 2 : ℕ) : ℝ)) * (U - v) = ∫ _t in ((n + 2 : ℕ) : ℝ)..s, (U - v) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hns hint_sub intervalIntegrable_const fun t ht => ?_
      have ht_mem : t - 1 ∈ Set.Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
        constructor <;> (push_cast at ht hs3 ⊢; linarith only [ht.1, ht.2, hs3])
      linarith only [(hmem (t - 1) ht_mem).2]
    change v + step * (L - v) ≤ buchstabOmega s ∧ buchstabOmega s ≤ v + step * (U - v)
    constructor
    · have h1 : ((s - ((n + 2 : ℕ) : ℝ)) / s) * (L - v) ≤ buchstabOmega s - v := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos, mul_comm (buchstabOmega s - v) s, hdiff]
        exact hlo_int
      have h2 : step * (L - v) ≤ ((s - ((n + 2 : ℕ) : ℝ)) / s) * (L - v) :=
        mul_le_mul_of_nonpos_right hratio (by linarith only [hval.1])
      linarith only [h1, h2]
    · have h1 : buchstabOmega s - v ≤ ((s - ((n + 2 : ℕ) : ℝ)) / s) * (U - v) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos, mul_comm (buchstabOmega s - v) s, hdiff]
        exact hhi_int
      have h2 : ((s - ((n + 2 : ℕ) : ℝ)) / s) * (U - v) ≤ step * (U - v) :=
        mul_le_mul_of_nonneg_right hratio (by linarith only [hval.2])
      linarith only [h1, h2]

lemma buchstabBounds_mono (n : ℕ) :
    (buchstabBounds n).1 ≤ (buchstabBounds (n + 1)).1 ∧
    (buchstabBounds (n + 1)).2 ≤ (buchstabBounds n).2 := by
  have hval := (buchstabBounds_spec n).1 ((n + 2 : ℕ) : ℝ) ⟨by push_cast; linarith, le_rfl⟩
  have hstep1 : (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 3)) (by positivity)
  have hstep0 : 0 ≤ (1 : ℝ) / ((n + 3 : ℕ) : ℝ) := by positivity
  change (buchstabBounds n).1 ≤ buchstabOmega ((n + 2 : ℕ) : ℝ) +
      (1 / ((n + 3 : ℕ) : ℝ)) * ((buchstabBounds n).1 - buchstabOmega ((n + 2 : ℕ) : ℝ)) ∧
    buchstabOmega ((n + 2 : ℕ) : ℝ) +
      (1 / ((n + 3 : ℕ) : ℝ)) * ((buchstabBounds n).2 - buchstabOmega ((n + 2 : ℕ) : ℝ)) ≤ (buchstabBounds n).2
  constructor <;> nlinarith only [hval.1, hval.2, hstep0, hstep1]

/-- The asymptotic limit `L_∞ = lim_{s → ∞} ω(s)` (`= e^{-γ}`), constructed without `γ`. -/
def buchstabLimit : ℝ := iSup (fun n : ℕ => (buchstabBounds n).1)

lemma buchstabBounds_le_limit_le (n : ℕ) :
    (buchstabBounds n).1 ≤ buchstabLimit ∧ buchstabLimit ≤ (buchstabBounds n).2 := by
  have hmono_lo : Monotone (fun k => (buchstabBounds k).1) :=
    monotone_nat_of_le_succ fun k => (buchstabBounds_mono k).1
  have hanti_hi : Antitone (fun k => (buchstabBounds k).2) :=
    antitone_nat_of_succ_le fun k => (buchstabBounds_mono k).2
  have hle_all : ∀ k m : ℕ, (buchstabBounds k).1 ≤ (buchstabBounds m).2 := by
    intro k m
    have h1 := hmono_lo (le_max_left k m)
    have h2 := hanti_hi (le_max_right k m)
    have h3 : (buchstabBounds (max k m)).1 ≤ (buchstabBounds (max k m)).2 := by
      have hg := (buchstabBounds_spec (max k m)).2
      have hp : (0 : ℝ) < 1 / (Nat.factorial (max k m + 2) : ℝ) := by positivity
      linarith only [hg, hp]
    linarith only [h1, h2, h3]
  have hbdd : BddAbove (Set.range (fun k => (buchstabBounds k).1)) :=
    ⟨(buchstabBounds 0).2, by rintro _ ⟨k, rfl⟩; exact hle_all k 0⟩
  exact ⟨le_ciSup hbdd n, ciSup_le fun k => hle_all k n⟩

lemma buchstabLimit_bounds : (1 / 2 : ℝ) ≤ buchstabLimit ∧ buchstabLimit ≤ 2 / 3 := by
  have h0 := buchstabBounds_le_limit_le 0
  have h1 := buchstabBounds_le_limit_le 1
  have hlo : (1 / 2 : ℝ) ≤ buchstabLimit := by simpa [buchstabBounds] using h0.1
  have hhi : buchstabLimit ≤ 2 / 3 := by
    have hU1 : (buchstabBounds 1).2 = 2 / 3 := by
      change buchstabOmega ((0 + 2 : ℕ) : ℝ) + (1 / ((0 + 3 : ℕ) : ℝ)) * ((1 : ℝ) - buchstabOmega ((0 + 2 : ℕ) : ℝ)) = 2 / 3
      rw [show ((0 + 2 : ℕ) : ℝ) = 2 by norm_num, buchstabOmega_Icc_one_two (by norm_num) le_rfl]
      norm_num
    linarith only [h1.2, hU1]
  exact ⟨hlo, hhi⟩

lemma abs_buchstabOmega_sub_limit_le {s : ℝ} (hs : 1 ≤ s) :
    |buchstabOmega s - buchstabLimit| ≤ 1 / (Nat.factorial (⌊s⌋₊ + 1) : ℝ) := by
  set n := ⌊s⌋₊ - 1
  have hfl : 1 ≤ ⌊s⌋₊ := (Nat.one_le_floor_iff s).2 hs
  have hn1 : ((n + 1 : ℕ) : ℝ) = (⌊s⌋₊ : ℝ) := by
    have : n + 1 = ⌊s⌋₊ := by omega
    exact_mod_cast this
  have hn2 : ((n + 2 : ℕ) : ℝ) = (⌊s⌋₊ : ℝ) + 1 := by
    have : n + 2 = ⌊s⌋₊ + 1 := by omega
    exact_mod_cast this
  have hmem := (buchstabBounds_spec n).1 s ⟨hn1 ▸ Nat.floor_le (by linarith), hn2 ▸ (Nat.lt_floor_add_one s).le⟩
  have hgap := (buchstabBounds_spec n).2
  have hlim := buchstabBounds_le_limit_le n
  have hfac : n + 2 = ⌊s⌋₊ + 1 := by omega
  rw [hfac] at hgap
  rw [abs_le]
  constructor <;> linarith only [hmem.1, hmem.2, hlim.1, hlim.2, hgap]

/-- Linear sieve normalization constant `C = 2 / L_∞` (`= 2 e^γ`). -/
def sieveConst : ℝ := 2 / buchstabLimit

/-- Upper linear sieve function `F(s)` for `s ≥ 1`. -/
def sieveF (s : ℝ) : ℝ := (1 / buchstabLimit) * (buchstabOmega s + dickmanRho (s - 1) / s)

/-- Lower linear sieve function `f(s)` for `s ≥ 1`. -/
def sievef (s : ℝ) : ℝ := (1 / buchstabLimit) * (buchstabOmega s - dickmanRho (s - 1) / s)

/-- Upper excess `φ(s) = F(s) - 1`. -/
def sievePhi (s : ℝ) : ℝ := sieveF s - 1

/-- Lower deficit `ψ(s) = 1 - f(s)`. -/
def sievePsi (s : ℝ) : ℝ := 1 - sievef s

lemma sieveConst_bounds : 3 ≤ sieveConst ∧ sieveConst ≤ 4 := by
  have h := buchstabLimit_bounds
  unfold sieveConst
  constructor
  · rw [le_div_iff₀ (by linarith only [h.1])]; linarith only [h.2]
  · rw [div_le_iff₀ (by linarith only [h.1])]; linarith only [h.1]

lemma sieveConst_pos : 0 < sieveConst := by linarith only [sieveConst_bounds.1]

lemma sieveF_continuousOn : ContinuousOn sieveF (Set.Ici (1 : ℝ)) := by
  unfold sieveF
  refine continuousOn_const.mul (buchstabOmega_continuousOn.add ?_)
  refine ContinuousOn.div ?_ continuousOn_id (fun s hs => by
    have : (1 : ℝ) ≤ s := hs; linarith only [this])
  exact dickmanRho_continuousOn.comp (continuousOn_id.sub continuousOn_const) (fun s hs => by
    have : (1 : ℝ) ≤ s := hs; show 0 ≤ s - 1; linarith only [this])

lemma sievef_continuousOn : ContinuousOn sievef (Set.Ici (1 : ℝ)) := by
  unfold sievef
  refine continuousOn_const.mul (buchstabOmega_continuousOn.sub ?_)
  refine ContinuousOn.div ?_ continuousOn_id (fun s hs => by
    have : (1 : ℝ) ≤ s := hs; linarith only [this])
  exact dickmanRho_continuousOn.comp (continuousOn_id.sub continuousOn_const) (fun s hs => by
    have : (1 : ℝ) ≤ s := hs; show 0 ≤ s - 1; linarith only [this])

lemma sieveF_sub_sievef {s : ℝ} :
    sieveF s - sievef s = sieveConst * dickmanRho (s - 1) / s := by
  unfold sieveF sievef sieveConst; ring

lemma sieveF_gt_sievef {s : ℝ} (hs : 1 ≤ s) : sievef s < sieveF s := by
  have hsub := sieveF_sub_sievef (s := s)
  have hpos : 0 < sieveConst * dickmanRho (s - 1) / s :=
    div_pos (mul_pos sieveConst_pos (dickmanRho_pos (by linarith only [hs]))) (by linarith only [hs])
  linarith only [hsub, hpos]

lemma sieveF_Icc_one_three {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    sieveF s = sieveConst / s := by
  unfold sieveF sieveConst
  by_cases hs2 : s ≤ 2
  · rw [buchstabOmega_Icc_one_two hs1 hs2, dickmanRho_of_le_one (by linarith only [hs1]) (by linarith only [hs2])]
    ring
  · have h2s : 2 ≤ s := le_of_not_ge hs2
    rw [buchstabOmega_Icc_two_three h2s hs3, dickmanRho_Icc_one_two (by linarith only [h2s]) (by linarith only [hs3])]
    ring

lemma sievef_Icc_one_two {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    sievef s = 0 := by
  unfold sievef
  rw [buchstabOmega_Icc_one_two hs1 hs2, dickmanRho_of_le_one (by linarith only [hs1]) (by linarith only [hs2])]
  ring

lemma mul_sieveF_sub_eq_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * sieveF b - a * sieveF a = ∫ t in a..b, sievef (t - 1) := by
  have h1 := mul_buchstabOmega_sub_eq_integral ha hab
  have hcont_r1 : ContinuousOn (fun t => dickmanRho (t - 1) / t) (Set.Ici (1 : ℝ)) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by
      have : (1 : ℝ) ≤ t := ht; linarith only [this])
    exact dickmanRho_continuousOn.comp (continuousOn_id.sub continuousOn_const) (fun t ht => by
      show 0 ≤ t - 1; linarith only [show (1 : ℝ) ≤ t from ht])
  have h2 : dickmanRho (b - 1) - dickmanRho (a - 1) =
      - ∫ t in a..b, dickmanRho (t - 2) / (t - 1) := by
    have hpiece : ∀ n : ℕ, 1 ≤ n → ∀ x y : ℝ, (n : ℝ) ≤ x → x ≤ y → y ≤ (n + 1 : ℝ) →
        dickmanRho y - dickmanRho x = - ∫ t in x..y, dickmanRho (t - 1) / t := by
      intro n hn x y hnx hxy hyn
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hx := dickmanRho_eq_sub_integral hn hnx (le_trans hxy hyn)
      have hy := dickmanRho_eq_sub_integral hn (le_trans hnx hxy) hyn
      have hi1 := intervalIntegrable_of_Ici hn1r hnx hcont_r1
      have hi2 := intervalIntegrable_of_Ici (le_trans hn1r hnx) hxy hcont_r1
      linarith only [hx, hy, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hnat : ∀ k : ℕ, ∀ x y : ℝ, 1 ≤ x → x ≤ y → ⌊y⌋₊ ≤ ⌊x⌋₊ + k →
        dickmanRho y - dickmanRho x = - ∫ t in x..y, dickmanRho (t - 1) / t := by
      intro k
      induction k with
      | zero =>
        intro x y hx hxy hfl
        have hfeq : ⌊x⌋₊ = ⌊y⌋₊ := le_antisymm (Nat.floor_mono hxy) (by omega)
        exact hpiece ⌊x⌋₊ ((Nat.one_le_floor_iff x).2 hx) x y (Nat.floor_le (by linarith)) hxy
          (hfeq ▸ (Nat.lt_floor_add_one y).le)
      | succ k ih =>
        intro x y hx hxy hfl
        by_cases hle : ⌊y⌋₊ ≤ ⌊x⌋₊ + k
        · exact ih x y hx hxy hle
        · have hn1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
          have hmid : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ y := by
            have : ⌊x⌋₊ + 1 ≤ ⌊y⌋₊ := by omega
            exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
          have h1' := hpiece ⌊x⌋₊ hn1 x ((⌊x⌋₊ : ℝ) + 1) (Nat.floor_le (by linarith))
            (Nat.lt_floor_add_one x).le le_rfl
          have h2' := ih ((⌊x⌋₊ + 1 : ℕ) : ℝ) y (by exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊ + 1)) hmid
            (by rw [Nat.floor_natCast]; omega)
          have hi1 := intervalIntegrable_of_Ici (c := 1) (a := x) (b := (⌊x⌋₊ : ℝ) + 1) hx (Nat.lt_floor_add_one x).le hcont_r1
          have hi2 := intervalIntegrable_of_Ici (c := 1) (a := (⌊x⌋₊ : ℝ) + 1) (b := y)
            (by simp)
            (by simpa [Nat.cast_add, Nat.cast_one] using hmid) hcont_r1
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          push_cast at h2'
          linarith only [h1', h2', hadd]
    have hshift := hnat ⌊b - 1⌋₊ (a - 1) (b - 1) (by linarith only [ha]) (by linarith only [hab]) (by omega)
    rw [hshift]
    congr 1
    rw [← intervalIntegral.integral_comp_sub_right (fun u => dickmanRho (u - 1) / u) (1 : ℝ)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring_nf
  have ha0 : a ≠ 0 := by linarith only [ha]
  have hb0 : b ≠ 0 := by linarith only [ha, hab]
  have hint_o : IntervalIntegrable (fun t => buchstabOmega (t - 1)) MeasureTheory.volume a b :=
    intervalIntegrable_of_Ici ha hab (buchstabOmega_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => by show 1 ≤ t - 1; linarith only [show (2 : ℝ) ≤ t from ht])
  have hint_r : IntervalIntegrable (fun t => dickmanRho (t - 2) / (t - 1)) MeasureTheory.volume a b := by
    refine intervalIntegrable_of_Ici ha hab ?_
    refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) (fun t ht => by
      have ht2 : (2 : ℝ) ≤ t := ht; show t - 1 ≠ 0; linarith only [ht2])
    exact dickmanRho_continuousOn.comp (continuousOn_id.sub continuousOn_const) (fun t ht => by
      show 0 ≤ t - 2; linarith only [show (2 : ℝ) ≤ t from ht])
  have hrew : (∫ t in a..b, sievef (t - 1)) =
      (1 / buchstabLimit) * ((∫ t in a..b, buchstabOmega (t - 1)) - ∫ t in a..b, dickmanRho (t - 2) / (t - 1)) := by
    have hpt : ∀ t, sievef (t - 1) = (1 / buchstabLimit) * (buchstabOmega (t - 1) - dickmanRho (t - 2) / (t - 1)) := by
      intro t; unfold sievef; ring_nf
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_o hint_r]
  have h2' : (∫ t in a..b, dickmanRho (t - 2) / (t - 1)) = -(dickmanRho (b - 1) - dickmanRho (a - 1)) := by
    linarith only [h2]
  rw [hrew, ← h1, h2']
  unfold sieveF
  field_simp [ha0, hb0]; ring

lemma mul_sievef_sub_eq_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * sievef b - a * sievef a = ∫ t in a..b, sieveF (t - 1) := by
  have h1 := mul_buchstabOmega_sub_eq_integral ha hab
  have hF := mul_sieveF_sub_eq_integral ha hab
  have hsum_pt : ∀ s, sieveF s + sievef s = (2 / buchstabLimit) * buchstabOmega s := by
    intro s; unfold sieveF sievef; ring
  have hintF : IntervalIntegrable (fun t => sieveF (t - 1)) MeasureTheory.volume a b :=
    intervalIntegrable_of_Ici ha hab (sieveF_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => by show 1 ≤ t - 1; linarith only [show (2 : ℝ) ≤ t from ht])
  have hintf : IntervalIntegrable (fun t => sievef (t - 1)) MeasureTheory.volume a b :=
    intervalIntegrable_of_Ici ha hab (sievef_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => by show 1 ≤ t - 1; linarith only [show (2 : ℝ) ≤ t from ht])
  have hsum_int : (∫ t in a..b, sieveF (t - 1)) + (∫ t in a..b, sievef (t - 1)) =
      (2 / buchstabLimit) * ∫ t in a..b, buchstabOmega (t - 1) := by
    rw [← intervalIntegral.integral_add hintF hintf, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => hsum_pt (t - 1)
  have htot : (b * sieveF b + b * sievef b) - (a * sieveF a + a * sievef a) =
      (2 / buchstabLimit) * (b * buchstabOmega b - a * buchstabOmega a) := by
    have hb := hsum_pt b; have ha' := hsum_pt a
    linear_combination b * hb - a * ha'
  have h1' := congrArg (fun x => (2 / buchstabLimit) * x) h1
  linarith only [h1', hF, hsum_int, htot]

lemma sievef_Icc_two_four {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    sievef s = sieveConst * Real.log (s - 1) / s := by
  have h := mul_sievef_sub_eq_integral (a := 2) (b := s) le_rfl hs2
  rw [sievef_Icc_one_two (by norm_num) le_rfl, mul_zero, sub_zero] at h
  have hint : (∫ t in (2 : ℝ)..s, sieveF (t - 1)) = sieveConst * Real.log (s - 1) := by
    have h1 : (∫ t in (2 : ℝ)..s, sieveF (t - 1)) = ∫ t in (2 : ℝ)..s, sieveConst * (t - 1)⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs2] at ht
      rw [sieveF_Icc_one_three (by linarith only [ht.1]) (by linarith only [ht.2, hs4]), div_eq_mul_inv]
    rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u⁻¹) (1 : ℝ),
      show (2 : ℝ) - 1 = 1 by norm_num,
      integral_inv_of_pos (by norm_num) (by linarith only [hs2]), div_one]
  rw [hint] at h
  have hs0 : s ≠ 0 := by linarith only [hs2]
  rw [eq_div_iff hs0, mul_comm]; exact h

lemma mul_sievePhi_sub_eq_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    a * sievePhi a - b * sievePhi b = ∫ t in a..b, sievePsi (t - 1) := by
  have hF := mul_sieveF_sub_eq_integral ha hab
  have hintf : IntervalIntegrable (fun t => sievef (t - 1)) MeasureTheory.volume a b :=
    intervalIntegrable_of_Ici ha hab (sievef_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => by show 1 ≤ t - 1; linarith only [show (2 : ℝ) ≤ t from ht])
  have hpsi : (∫ t in a..b, sievePsi (t - 1)) = (b - a) - ∫ t in a..b, sievef (t - 1) := by
    unfold sievePsi
    rw [intervalIntegral.integral_sub intervalIntegrable_const hintf, intervalIntegral.integral_const]
    simp
  unfold sievePhi; linarith only [hF, hpsi]

lemma mul_sievePsi_sub_eq_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    a * sievePsi a - b * sievePsi b = ∫ t in a..b, sievePhi (t - 1) := by
  have hf := mul_sievef_sub_eq_integral ha hab
  have hintF : IntervalIntegrable (fun t => sieveF (t - 1)) MeasureTheory.volume a b :=
    intervalIntegrable_of_Ici ha hab (sieveF_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => by show 1 ≤ t - 1; linarith only [show (2 : ℝ) ≤ t from ht])
  have hphi : (∫ t in a..b, sievePhi (t - 1)) = (∫ t in a..b, sieveF (t - 1)) - (b - a) := by
    unfold sievePhi
    rw [intervalIntegral.integral_sub hintF intervalIntegrable_const, intervalIntegral.integral_const]
    simp
  unfold sievePsi; linarith only [hf, hphi]

lemma sieveF_hasDerivAt {s : ℝ} (hs : 2 < s) :
    HasDerivAt sieveF ((sievef (s - 1) - sieveF s) / s) s := by
  have hcont : ContinuousOn (fun t => sievef (t - 1)) (Set.Icc (2 : ℝ) (s + 1)) :=
    sievef_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun t (ht : t ∈ Set.Icc (2 : ℝ) (s + 1)) =>
      by show 1 ≤ t - 1; linarith only [ht.1]
  have hprim := hasDerivAt_integral_right_of_continuousOn ⟨hs, by linarith⟩ hcont
  have hmul : HasDerivAt (fun x => x * sieveF x) (sievef (s - 1)) s := by
    have h1 := (hasDerivAt_const s (2 * sieveF 2)).add hprim
    rw [zero_add] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    dsimp only [Pi.add_apply]
    have := mul_sieveF_sub_eq_integral (a := 2) (b := x) le_rfl (le_of_lt hx)
    linarith only [this]
  have hs0 : s ≠ 0 := by linarith only [hs]
  have hdiv := hmul.div (hasDerivAt_id s) hs0
  simp only [id_eq] at hdiv
  have hrew : (sievef (s - 1) * s - s * sieveF s * 1) / s ^ 2 = (sievef (s - 1) - sieveF s) / s := by
    field_simp [hs0]
  rw [hrew] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  dsimp only [Pi.div_apply, id_eq]
  have hx2 : (2 : ℝ) < x := hx
  exact (mul_div_cancel_left₀ (sieveF x) (by linarith only [hx2])).symm

lemma sievef_hasDerivAt {s : ℝ} (hs : 2 < s) :
    HasDerivAt sievef ((sieveF (s - 1) - sievef s) / s) s := by
  have hcont : ContinuousOn (fun t => sieveF (t - 1)) (Set.Icc (2 : ℝ) (s + 1)) :=
    sieveF_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun t (ht : t ∈ Set.Icc (2 : ℝ) (s + 1)) =>
      by show 1 ≤ t - 1; linarith only [ht.1]
  have hprim := hasDerivAt_integral_right_of_continuousOn ⟨hs, by linarith⟩ hcont
  have hmul : HasDerivAt (fun x => x * sievef x) (sieveF (s - 1)) s := by
    have h1 := (hasDerivAt_const s (2 * sievef 2)).add hprim
    rw [zero_add] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    dsimp only [Pi.add_apply]
    have := mul_sievef_sub_eq_integral (a := 2) (b := x) le_rfl (le_of_lt hx)
    linarith only [this]
  have hs0 : s ≠ 0 := by linarith only [hs]
  have hdiv := hmul.div (hasDerivAt_id s) hs0
  simp only [id_eq] at hdiv
  have hrew : (sieveF (s - 1) * s - s * sievef s * 1) / s ^ 2 = (sieveF (s - 1) - sievef s) / s := by
    field_simp [hs0]
  rw [hrew] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  dsimp only [Pi.div_apply, id_eq]
  have hx2 : (2 : ℝ) < x := hx
  exact (mul_div_cancel_left₀ (sievef x) (by linarith only [hx2])).symm

/-- `sieveF` is antitone on `[1, ∞)` and `sievef` is monotone on `[1, ∞)`. -/
lemma sieveF_antitone_and_sievef_monotone :
    AntitoneOn sieveF (Set.Ici (1 : ℝ)) ∧ MonotoneOn sievef (Set.Ici (1 : ℝ)) := by
  have hstrict : ∀ s : ℝ, 2 < s → sievef (s - 1) < sieveF s ∧ sievef s < sieveF (s - 1) := by
    by_contra hbad
    push Not at hbad
    let E := {s : ℝ | 2 ≤ s ∧ (sieveF s ≤ sievef (s - 1) ∨ sieveF (s - 1) ≤ sievef s)}
    have hE_ne : E.Nonempty := by
      rcases hbad with ⟨s, hs, h⟩
      refine ⟨s, hs.le, ?_⟩
      by_cases h1 : sievef (s - 1) < sieveF s
      · exact Or.inr (h h1)
      · exact Or.inl (le_of_not_gt h1)
    have hE_bdd : BddBelow E := ⟨2, fun s hs => hs.1⟩
    set s₀ := sInf E
    have hE_closed : IsClosed E := by
      have h1 : ContinuousOn (fun s => sieveF s - sievef (s - 1)) (Set.Ici (2 : ℝ)) :=
        (sieveF_continuousOn.mono fun s hs => show (1 : ℝ) ≤ s by linarith only [show (2 : ℝ) ≤ s from hs]).sub
          (sievef_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun s hs => by
            show 1 ≤ s - 1; linarith only [show (2 : ℝ) ≤ s from hs])
      have h2 : ContinuousOn (fun s => sieveF (s - 1) - sievef s) (Set.Ici (2 : ℝ)) :=
        (sieveF_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun s hs => by
          show 1 ≤ s - 1; linarith only [show (2 : ℝ) ≤ s from hs]).sub
          (sievef_continuousOn.mono fun s hs => show (1 : ℝ) ≤ s by linarith only [show (2 : ℝ) ≤ s from hs])
      have hE_eq : E = (Set.Ici (2 : ℝ) ∩ (fun s => sieveF s - sievef (s - 1)) ⁻¹' Set.Iic 0) ∪
          (Set.Ici (2 : ℝ) ∩ (fun s => sieveF (s - 1) - sievef s) ⁻¹' Set.Iic 0) := by
        ext s; simp only [E, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_Ici,
          Set.mem_preimage, Set.mem_Iic, sub_nonpos]
        tauto
      rw [hE_eq]
      exact (h1.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).union
        (h2.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
    have hs₀_mem : s₀ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have hs₀_gt2 : 2 < s₀ := by
      have hne : s₀ ≠ 2 := fun heq => by
        rcases heq ▸ hs₀_mem.2 with h | h
        · rw [sieveF_Icc_one_three (by norm_num) (by norm_num),
            sievef_Icc_one_two (by norm_num) (by norm_num)] at h
          linarith only [h, sieveConst_pos]
        · rw [sieveF_Icc_one_three (by norm_num) (by norm_num),
            sievef_Icc_one_two (by norm_num) (by norm_num)] at h
          linarith only [h, sieveConst_pos]
      exact lt_of_le_of_ne hs₀_mem.1 hne.symm
    have hF_anti_2 : AntitoneOn sieveF (Set.Icc 2 s₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 2 s₀)
        (sieveF_continuousOn.mono fun x (hx : x ∈ Set.Icc 2 s₀) => show (1 : ℝ) ≤ x by linarith only [hx.1])
        (by rw [interior_Icc]; exact fun x hx => (sieveF_hasDerivAt hx.1).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(sieveF_hasDerivAt hx.1).deriv]
      have hnot : x ∉ E := fun hmem => not_lt_of_ge (csInf_le hE_bdd hmem) hx.2
      have hlt : sievef (x - 1) < sieveF x := by
        by_contra hge; exact hnot ⟨hx.1.le, Or.inl (le_of_not_gt hge)⟩
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hlt]) (by linarith only [hx.1])
    have hf_mono_2 : MonotoneOn sievef (Set.Icc 2 s₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 2 s₀)
        (sievef_continuousOn.mono fun x (hx : x ∈ Set.Icc 2 s₀) => show (1 : ℝ) ≤ x by linarith only [hx.1])
        (by rw [interior_Icc]; exact fun x hx => (sievef_hasDerivAt hx.1).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(sievef_hasDerivAt hx.1).deriv]
      have hnot : x ∉ E := fun hmem => not_lt_of_ge (csInf_le hE_bdd hmem) hx.2
      have hlt : sievef x < sieveF (x - 1) := by
        by_contra hge; exact hnot ⟨hx.1.le, Or.inr (le_of_not_gt hge)⟩
      exact div_nonneg (by linarith only [hlt]) (by linarith only [hx.1])
    have hF_le : sieveF s₀ ≤ sieveF (s₀ - 1) := by
      by_cases h : 2 ≤ s₀ - 1
      · exact hF_anti_2 ⟨h, by linarith⟩ ⟨hs₀_gt2.le, le_rfl⟩ (by linarith)
      · have h1 := hF_anti_2 ⟨le_rfl, hs₀_gt2.le⟩ ⟨hs₀_gt2.le, le_rfl⟩ hs₀_gt2.le
        have h2 : sieveF 2 ≤ sieveF (s₀ - 1) := by
          rw [sieveF_Icc_one_three (by norm_num) (by norm_num),
            sieveF_Icc_one_three (by linarith only [hs₀_gt2]) (by linarith only [h])]
          exact div_le_div_of_nonneg_left sieveConst_pos.le (by linarith only [hs₀_gt2]) (by linarith only [h])
        exact le_trans h1 h2
    have hf_le : sievef (s₀ - 1) ≤ sievef s₀ := by
      by_cases h : 2 ≤ s₀ - 1
      · exact hf_mono_2 ⟨h, by linarith⟩ ⟨hs₀_gt2.le, le_rfl⟩ (by linarith)
      · have h1 := hf_mono_2 ⟨le_rfl, hs₀_gt2.le⟩ ⟨hs₀_gt2.le, le_rfl⟩ hs₀_gt2.le
        rw [sievef_Icc_one_two (by linarith only [hs₀_gt2]) (by linarith only [h]),
          ← sievef_Icc_one_two (by norm_num) le_rfl]
        exact h1
    have hgap := sieveF_gt_sievef (by linarith only [hs₀_gt2])
    rcases hs₀_mem.2 with h | h
    · linarith only [hf_le, hgap, h]
    · linarith only [hF_le, hgap, h]
  have hF2 : AntitoneOn sieveF (Set.Ici (2 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2)
      (sieveF_continuousOn.mono fun x hx => show (1 : ℝ) ≤ x by linarith only [show (2 : ℝ) ≤ x from hx])
      (by rw [interior_Ici]; exact fun x hx => (sieveF_hasDerivAt hx).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Ici] at hx
    have hx2 : (2 : ℝ) < x := hx
    rw [(sieveF_hasDerivAt hx2).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [(hstrict x hx2).1]) (by linarith only [hx2])
  have hf2 : MonotoneOn sievef (Set.Ici (2 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (sievef_continuousOn.mono fun x hx => show (1 : ℝ) ≤ x by linarith only [show (2 : ℝ) ≤ x from hx])
      (by rw [interior_Ici]; exact fun x hx => (sievef_hasDerivAt hx).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Ici] at hx
    have hx2 : (2 : ℝ) < x := hx
    rw [(sievef_hasDerivAt hx2).deriv]
    exact div_nonneg (by linarith only [(hstrict x hx2).2]) (by linarith only [hx2])
  constructor
  · intro x hx y hy hxy
    by_cases hx2 : 2 ≤ x
    · exact hF2 hx2 (le_trans hx2 hxy) hxy
    · by_cases hy2 : y ≤ 2
      · rw [sieveF_Icc_one_three hx (by linarith only [hx2]), sieveF_Icc_one_three hy (by linarith only [hy2])]
        exact div_le_div_of_nonneg_left sieveConst_pos.le (by linarith only [show (1 : ℝ) ≤ x from hx]) hxy
      · have h1 := hF2 Set.self_mem_Ici (le_of_not_ge hy2) (le_of_not_ge hy2)
        have h2 : sieveF 2 ≤ sieveF x := by
          rw [sieveF_Icc_one_three (by norm_num) (by norm_num), sieveF_Icc_one_three hx (by linarith only [hx2])]
          exact div_le_div_of_nonneg_left sieveConst_pos.le (by linarith only [show (1 : ℝ) ≤ x from hx]) (le_of_not_ge hx2)
        exact le_trans h1 h2
  · intro x hx y hy hxy
    by_cases hx2 : 2 ≤ x
    · exact hf2 hx2 (le_trans hx2 hxy) hxy
    · by_cases hy2 : y ≤ 2
      · rw [sievef_Icc_one_two hx (le_of_not_ge hx2), sievef_Icc_one_two hy hy2]
      · rw [sievef_Icc_one_two hx (le_of_not_ge hx2), ← sievef_Icc_one_two (by norm_num) le_rfl]
        exact hf2 Set.self_mem_Ici (le_of_not_ge hy2) (le_of_not_ge hy2)

lemma abs_sievePhi_le {s : ℝ} (hs : 1 ≤ s) :
    |sievePhi s| ≤ 4 / (Nat.factorial ⌊s⌋₊ : ℝ) := by
  have hlim := buchstabLimit_bounds.1
  have h1 := abs_buchstabOmega_sub_limit_le hs
  have hfl : 1 ≤ ⌊s⌋₊ := (Nat.one_le_floor_iff s).2 hs
  have h2 := dickmanRho_le_inv_factorial (⌊s⌋₊ - 1) (u := s - 1) (by
    have hfls := Nat.floor_le (by linarith : 0 ≤ s)
    have hsub : ((⌊s⌋₊ - 1 : ℕ) : ℝ) = (⌊s⌋₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hfl, Nat.cast_one]
    linarith only [hfls, hsub])
  have hfac1 : (Nat.factorial ⌊s⌋₊ : ℝ) ≤ (Nat.factorial (⌊s⌋₊ + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h2' : dickmanRho (s - 1) / s ≤ 1 / (Nat.factorial ⌊s⌋₊ : ℝ) := by
    have hfl_pos : (0 : ℝ) < (⌊s⌋₊ : ℝ) := by exact_mod_cast hfl
    have hfl_le : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le (by linarith)
    have hdiv1 : dickmanRho (s - 1) / s ≤ (1 / (Nat.factorial (⌊s⌋₊ - 1) : ℝ)) / (⌊s⌋₊ : ℝ) :=
      (div_le_div_of_nonneg_right h2 (by linarith only [hs])).trans
        (div_le_div_of_nonneg_left (by positivity) hfl_pos hfl_le)
    have hfac_eq : (Nat.factorial ⌊s⌋₊ : ℝ) = (⌊s⌋₊ : ℝ) * (Nat.factorial (⌊s⌋₊ - 1) : ℝ) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hfl
      rw [hk, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_eq]; convert hdiv1 using 1; ring
  have hrew : sievePhi s = (1 / buchstabLimit) * ((buchstabOmega s - buchstabLimit) + dickmanRho (s - 1) / s) := by
    unfold sievePhi sieveF
    have hb0 : buchstabLimit ≠ 0 := by linarith only [hlim]
    field_simp [hb0]; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / buchstabLimit)]
  have hinv_le : 1 / buchstabLimit ≤ 2 := by
    rw [div_le_iff₀ (by linarith only [hlim])]; linarith only [hlim]
  have h1' : |buchstabOmega s - buchstabLimit| ≤ 1 / (Nat.factorial ⌊s⌋₊ : ℝ) :=
    h1.trans (one_div_le_one_div_of_le (by exact_mod_cast Nat.factorial_pos _) hfac1)
  have hrho_nn : 0 ≤ dickmanRho (s - 1) / s :=
    div_nonneg (dickmanRho_pos (by linarith only [hs])).le (by linarith only [hs])
  have hsum2 : 1 / (Nat.factorial ⌊s⌋₊ : ℝ) + 1 / (Nat.factorial ⌊s⌋₊ : ℝ) = 2 / (Nat.factorial ⌊s⌋₊ : ℝ) := by ring
  have htri : |(buchstabOmega s - buchstabLimit) + dickmanRho (s - 1) / s| ≤
      2 / (Nat.factorial ⌊s⌋₊ : ℝ) := by
    have := abs_add_le (buchstabOmega s - buchstabLimit) (dickmanRho (s - 1) / s)
    rw [abs_of_nonneg hrho_nn] at this
    linarith only [this, h1', h2', hsum2]
  have hmul := mul_le_mul hinv_le htri (abs_nonneg _) (by norm_num)
  have h4 : 2 * (2 / (Nat.factorial ⌊s⌋₊ : ℝ)) = 4 / (Nat.factorial ⌊s⌋₊ : ℝ) := by ring
  linarith only [hmul, h4]

lemma abs_sievePsi_le {s : ℝ} (hs : 1 ≤ s) :
    |sievePsi s| ≤ 4 / (Nat.factorial ⌊s⌋₊ : ℝ) := by
  have hlim := buchstabLimit_bounds.1
  have h1 := abs_buchstabOmega_sub_limit_le hs
  have hfl : 1 ≤ ⌊s⌋₊ := (Nat.one_le_floor_iff s).2 hs
  have h2 := dickmanRho_le_inv_factorial (⌊s⌋₊ - 1) (u := s - 1) (by
    have hfls := Nat.floor_le (by linarith : 0 ≤ s)
    have hsub : ((⌊s⌋₊ - 1 : ℕ) : ℝ) = (⌊s⌋₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hfl, Nat.cast_one]
    linarith only [hfls, hsub])
  have hfac1 : (Nat.factorial ⌊s⌋₊ : ℝ) ≤ (Nat.factorial (⌊s⌋₊ + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h2' : dickmanRho (s - 1) / s ≤ 1 / (Nat.factorial ⌊s⌋₊ : ℝ) := by
    have hfl_pos : (0 : ℝ) < (⌊s⌋₊ : ℝ) := by exact_mod_cast hfl
    have hfl_le : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le (by linarith)
    have hdiv1 : dickmanRho (s - 1) / s ≤ (1 / (Nat.factorial (⌊s⌋₊ - 1) : ℝ)) / (⌊s⌋₊ : ℝ) :=
      (div_le_div_of_nonneg_right h2 (by linarith only [hs])).trans
        (div_le_div_of_nonneg_left (by positivity) hfl_pos hfl_le)
    have hfac_eq : (Nat.factorial ⌊s⌋₊ : ℝ) = (⌊s⌋₊ : ℝ) * (Nat.factorial (⌊s⌋₊ - 1) : ℝ) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hfl
      rw [hk, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_eq]; convert hdiv1 using 1; ring
  have hrew : sievePsi s = (1 / buchstabLimit) * ((buchstabLimit - buchstabOmega s) + dickmanRho (s - 1) / s) := by
    unfold sievePsi sievef
    have hb0 : buchstabLimit ≠ 0 := by linarith only [hlim]
    field_simp [hb0]; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / buchstabLimit)]
  have hinv_le : 1 / buchstabLimit ≤ 2 := by
    rw [div_le_iff₀ (by linarith only [hlim])]; linarith only [hlim]
  have h1' : |buchstabLimit - buchstabOmega s| ≤ 1 / (Nat.factorial ⌊s⌋₊ : ℝ) := by
    rw [abs_sub_comm]
    exact h1.trans (one_div_le_one_div_of_le (by exact_mod_cast Nat.factorial_pos _) hfac1)
  have hrho_nn : 0 ≤ dickmanRho (s - 1) / s :=
    div_nonneg (dickmanRho_pos (by linarith only [hs])).le (by linarith only [hs])
  have hsum2 : 1 / (Nat.factorial ⌊s⌋₊ : ℝ) + 1 / (Nat.factorial ⌊s⌋₊ : ℝ) = 2 / (Nat.factorial ⌊s⌋₊ : ℝ) := by ring
  have htri : |(buchstabLimit - buchstabOmega s) + dickmanRho (s - 1) / s| ≤
      2 / (Nat.factorial ⌊s⌋₊ : ℝ) := by
    have := abs_add_le (buchstabLimit - buchstabOmega s) (dickmanRho (s - 1) / s)
    rw [abs_of_nonneg hrho_nn] at this
    linarith only [this, h1', h2', hsum2]
  have hmul := mul_le_mul hinv_le htri (abs_nonneg _) (by norm_num)
  have h4 : 2 * (2 / (Nat.factorial ⌊s⌋₊ : ℝ)) = 4 / (Nat.factorial ⌊s⌋₊ : ℝ) := by ring
  linarith only [hmul, h4]

lemma sievePhi_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ sievePhi s := by
  by_contra hlt
  push Not at hlt
  set ε := -sievePhi s
  have hε : 0 < ε := by linarith only [hlt]
  obtain ⟨N, hN⟩ := exists_nat_gt (max s (4 / ε + 1))
  have hNs : s ≤ (N : ℝ) := le_trans (le_max_left _ _) hN.le
  have hanti := sieveF_antitone_and_sievef_monotone.1 hs (le_trans hs hNs) hNs
  have hphiN : sievePhi (N : ℝ) ≤ sievePhi s := by unfold sievePhi; linarith only [hanti]
  have habs := abs_sievePhi_le (s := (N : ℝ)) (le_trans hs hNs)
  rw [Nat.floor_natCast] at habs
  have hfac : (N : ℝ) ≤ (Nat.factorial N : ℝ) := by exact_mod_cast Nat.self_le_factorial N
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hs, hNs]
  have h4N : 4 / (Nat.factorial N : ℝ) < ε := by
    have h1 : 4 / (Nat.factorial N : ℝ) ≤ 4 / (N : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hNpos hfac
    have h2 : 4 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]
      have hgt : 4 / ε < (N : ℝ) := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hN.le)
      have := (div_lt_iff₀ hε).1 hgt
      linarith only [this]
    exact lt_of_le_of_lt h1 h2
  linarith only [(abs_le.1 habs).1, hphiN, h4N]

lemma sievePsi_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ sievePsi s := by
  by_contra hlt
  push Not at hlt
  set ε := -sievePsi s
  have hε : 0 < ε := by linarith only [hlt]
  obtain ⟨N, hN⟩ := exists_nat_gt (max s (4 / ε + 1))
  have hNs : s ≤ (N : ℝ) := le_trans (le_max_left _ _) hN.le
  have hmono := sieveF_antitone_and_sievef_monotone.2 hs (le_trans hs hNs) hNs
  have hpsiN : sievePsi (N : ℝ) ≤ sievePsi s := by unfold sievePsi; linarith only [hmono]
  have habs := abs_sievePsi_le (s := (N : ℝ)) (le_trans hs hNs)
  rw [Nat.floor_natCast] at habs
  have hfac : (N : ℝ) ≤ (Nat.factorial N : ℝ) := by exact_mod_cast Nat.self_le_factorial N
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hs, hNs]
  have h4N : 4 / (Nat.factorial N : ℝ) < ε := by
    have h1 : 4 / (Nat.factorial N : ℝ) ≤ 4 / (N : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hNpos hfac
    have h2 : 4 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]
      have hgt : 4 / ε < (N : ℝ) := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hN.le)
      have := (div_lt_iff₀ hε).1 hgt
      linarith only [this]
    exact lt_of_le_of_lt h1 h2
  linarith only [(abs_le.1 habs).1, hpsiN, h4N]

lemma sievePhi_antitone : AntitoneOn sievePhi (Set.Ici (1 : ℝ)) := fun x hx y hy hxy => by
  unfold sievePhi; linarith only [sieveF_antitone_and_sievef_monotone.1 hx hy hxy]

lemma sievePsi_antitone : AntitoneOn sievePsi (Set.Ici (1 : ℝ)) := fun x hx y hy hxy => by
  unfold sievePsi; linarith only [sieveF_antitone_and_sievef_monotone.2 hx hy hxy]

lemma integral_sievePsi_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, sievePsi (t - 1) ≤ a * sievePhi a := by
  have h := mul_sievePhi_sub_eq_integral ha hab
  have hb_nn : 0 ≤ b * sievePhi b := mul_nonneg (by linarith only [ha, hab]) (sievePhi_nonneg (by linarith only [ha, hab]))
  linarith only [h, hb_nn]

lemma integral_sievePhi_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, sievePhi (t - 1) ≤ a * sievePsi a := by
  have h := mul_sievePsi_sub_eq_integral ha hab
  have hb_nn : 0 ≤ b * sievePsi b := mul_nonneg (by linarith only [ha, hab]) (sievePsi_nonneg (by linarith only [ha, hab]))
  linarith only [h, hb_nn]

/-- Exponential decay bound for `sievePhi` and `sievePsi`: both are `≤ 4000 * exp (-s)` for `s ≥ 1`. -/
lemma sievePhi_sievePsi_le_exp {s : ℝ} (hs : 1 ≤ s) :
    sievePhi s ≤ 4000 * Real.exp (-s) ∧ sievePsi s ≤ 4000 * Real.exp (-s) := by
  have h3pow : ∀ n : ℕ, (3 : ℝ) ^ n ≤ 5 * (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases n with _ | _ | k
      · norm_num [Nat.factorial]
      · norm_num [Nat.factorial]
      · have hfac : (Nat.factorial (k + 3) : ℝ) = ((k + 3 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
        rw [pow_succ, hfac]
        nlinarith only [ih, hk3, (by positivity : (0 : ℝ) ≤ (Nat.factorial (k + 2) : ℝ))]
  have hexp_le : Real.exp s ≤ 3 * (3 : ℝ) ^ ⌊s⌋₊ := by
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hs_le : s ≤ (⌊s⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one s).le
    calc Real.exp s ≤ Real.exp ((⌊s⌋₊ : ℝ) + 1) := Real.exp_le_exp.2 hs_le
      _ = Real.exp 1 * Real.exp (⌊s⌋₊ : ℝ) := by rw [Real.exp_add, mul_comm]
      _ = Real.exp 1 * (Real.exp 1) ^ ⌊s⌋₊ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 * (3 : ℝ) ^ ⌊s⌋₊ := mul_le_mul he3 (pow_le_pow_left₀ (Real.exp_pos 1).le he3 _) (by positivity) (by norm_num)
  have hinv_fac : 4 / (Nat.factorial ⌊s⌋₊ : ℝ) ≤ 4000 * Real.exp (-s) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial ⌊s⌋₊ : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hfac_pos (Real.exp_pos s)]
    have h1 := h3pow ⌊s⌋₊
    nlinarith only [hexp_le, h1, hfac_pos]
  exact ⟨(le_abs_self _).trans ((abs_sievePhi_le hs).trans hinv_fac),
    (le_abs_self _).trans ((abs_sievePsi_le hs).trans hinv_fac)⟩

end

end Shanks7
