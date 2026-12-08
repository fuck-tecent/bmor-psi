import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT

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

namespace GaussianChen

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
private lemma intervalIntegrable_of_Ici {f : ℝ → ℝ} {c a b : ℝ}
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
    rw [if_pos huk, ih]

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
      exact if_pos hx.2
    · refine hcont_int.congr fun x hx => ?_
      change (if x ≤ (n + 1 : ℝ) then dickmanStep n x else _) = _
      by_cases h : x ≤ (n + 1 : ℝ)
      · have heq : x = (n + 1 : ℝ) := le_antisymm h hx
        dsimp only
        rw [if_pos h, heq, intervalIntegral.integral_same, sub_zero]
      · rw [if_neg h]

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
    rw [if_pos hle, heq, intervalIntegral.integral_same, sub_zero]
  · rw [if_neg hle]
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
    rw [if_pos hsk, ih]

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
      exact if_pos hx.2
    · refine hcont_int.congr fun x hx => ?_
      change (if x ≤ (n + 2 : ℝ) then buchstabStep n x else _) = _
      by_cases h : x ≤ (n + 2 : ℝ)
      · have heq : x = (n + 2 : ℝ) := le_antisymm h hx
        dsimp only
        rw [if_pos h, heq, intervalIntegral.integral_same, add_zero, mul_div_cancel_left₀ _ (by positivity)]
      · rw [if_neg h]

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
    rw [if_pos hle, heq, intervalIntegral.integral_same, add_zero]
  · rw [if_neg hle, mul_div_cancel₀ _ hs0]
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
            (by have h1'' : (1 : ℝ) ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊ + 1)
                simpa [Nat.cast_add, Nat.cast_one] using h1'')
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
        ext s; simp only [E, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_Ici,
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

/-! ### Section 2: Combinatorial Rosser–Iwaniec Sieve (`β = 2`) -/

/-- Unified Rosser–Iwaniec combinatorial sieve sum (`true` = upper, `false` = lower). -/
def sieveSum (f : GaussianInt → ℝ) : Bool → ℝ → GaussianInt → List GaussianInt → ℝ
  | _, _, d0, [] => f d0
  | true, D, d0, p :: L =>
      if (gnorm p : ℝ) ^ 3 < D then
        sieveSum f true D d0 L - sieveSum f false (D / (gnorm p : ℝ)) (primary (d0 * p)) L
      else
        sieveSum f true D d0 L
  | false, D, d0, p :: L =>
      if (gnorm p : ℝ) ^ 2 < D then
        sieveSum f false D d0 L - sieveSum f true (D / (gnorm p : ℝ)) (primary (d0 * p)) L
      else
        0

/-- Upper Rosser–Iwaniec combinatorial sieve sum. -/
def sieveUpperSum (f : GaussianInt → ℝ) (D : ℝ) (d0 : GaussianInt) (L : List GaussianInt) : ℝ :=
  sieveSum f true D d0 L

/-- Lower Rosser–Iwaniec combinatorial sieve sum. -/
def sieveLowerSum (f : GaussianInt → ℝ) (D : ℝ) (d0 : GaussianInt) (L : List GaussianInt) : ℝ :=
  sieveSum f false D d0 L

/-- All primary products of `d0` with sublists of `L`. -/
def subProds : GaussianInt → List GaussianInt → Finset GaussianInt
  | d0, [] => {d0}
  | d0, p :: L => subProds d0 L ∪ subProds (primary (d0 * p)) L

lemma mem_subProds_iff (d0 : GaussianInt) (hd0 : IsPrimary d0) (L : List GaussianInt)
    (hLp : ∀ p ∈ L, IsPrimaryPrime p) :
    ∀ d ∈ subProds d0 L, IsPrimary d ∧ d0 ∣ d ∧ gPrimeFactors d ⊆ gPrimeFactors d0 ∪ L.toFinset := by
  induction L generalizing d0 with
  | nil =>
    intro d hd
    simp only [subProds, Finset.mem_singleton] at hd
    subst hd
    exact ⟨hd0, dvd_refl _, Finset.subset_union_left⟩
  | cons p L ih =>
    intro d hd
    have hpp : IsPrimaryPrime p := hLp p (by simp)
    have hL' : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => hLp q (by simp [hq])
    have hd0p : IsPrimary (primary (d0 * p)) :=
      isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
    simp only [subProds, Finset.mem_union] at hd
    rcases hd with h1 | h2
    · rcases ih d0 hd0 hL' d h1 with ⟨hdp, hdvd, hpf⟩
      refine ⟨hdp, hdvd, hpf.trans fun q hq => ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hq ⊢
      tauto
    · rcases ih (primary (d0 * p)) hd0p hL' d h2 with ⟨hdp, hdvd, hpf⟩
      have hd0_dvd : d0 ∣ d := dvd_trans ((primary_associated (d0 * p)).dvd_iff_dvd_right.2 (dvd_mul_right d0 p)) hdvd
      refine ⟨hdp, hd0_dvd, hpf.trans fun q hq => ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hq ⊢
      rcases hq with hq1 | hq2
      · rw [gPrimeFactors_primary, gPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
          gPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hq1
        rcases hq1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr hq2)

lemma subProds_disjoint (d0 : GaussianInt) (hd0 : IsPrimary d0) (p : GaussianInt) (L : List GaussianInt)
    (hpp : IsPrimaryPrime p) (hL : ∀ q ∈ L, IsPrimaryPrime q)
    (hp_d0 : p ∉ gPrimeFactors d0) (hp_L : p ∉ L) :
    Disjoint (subProds d0 L) (subProds (primary (d0 * p)) L) := by
  refine Finset.disjoint_left.2 fun d hd1 hd2 => ?_
  have hd0p : IsPrimary (primary (d0 * p)) :=
    isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
  have hpf1 := (mem_subProds_iff d0 hd0 L hL d hd1).2.2
  have hdvd2 := (mem_subProds_iff (primary (d0 * p)) hd0p L hL d hd2).2.1
  have hdp := (mem_subProds_iff d0 hd0 L hL d hd1).1
  have hp_dvd : p ∣ d := dvd_trans ((primary_associated (d0 * p)).dvd_iff_dvd_right.2 (dvd_mul_left p d0)) hdvd2
  have hp_in : p ∈ gPrimeFactors d := mem_gPrimeFactors.2 ⟨isPrimary_ne_zero hdp, hpp, hp_dvd⟩
  have hmem := hpf1 hp_in
  simp only [Finset.mem_union, List.mem_toFinset] at hmem
  rcases hmem with h | h
  · exact hp_d0 h
  · exact hp_L h

lemma sieveUpperLower_linear (X : ℝ) (ω r : GaussianInt → ℝ) (D : ℝ) (d0 : GaussianInt) (L : List GaussianInt) :
    sieveUpperSum (fun d => X * ω d + r d) D d0 L =
      X * sieveUpperSum ω D d0 L + sieveUpperSum r D d0 L ∧
    sieveLowerSum (fun d => X * ω d + r d) D d0 L =
      X * sieveLowerSum ω D d0 L + sieveLowerSum r D d0 L := by
  induction L generalizing D d0 with
  | nil => simp [sieveUpperSum, sieveLowerSum, sieveSum]
  | cons p L ih =>
    constructor
    · simp only [sieveUpperSum, sieveSum]
      split_ifs
      · have h1 := (ih D d0).1
        have h2 := (ih (D / (gnorm p : ℝ)) (primary (d0 * p))).2
        simp only [sieveUpperSum, sieveLowerSum] at h1 h2
        linarith only [h1, h2]
      · exact (ih D d0).1
    · simp only [sieveLowerSum, sieveSum]
      split_ifs
      · have h1 := (ih D d0).2
        have h2 := (ih (D / (gnorm p : ℝ)) (primary (d0 * p))).1
        simp only [sieveUpperSum, sieveLowerSum] at h1 h2
        linarith only [h1, h2]
      · ring

/-- Combinatorial Rosser–Iwaniec sieve inequalities for a weighted finite sequence. -/
lemma sieveUpperLower_sift_bounds {α : Type*} (I : Finset α) (a : α → ℝ) (ha : ∀ x ∈ I, 0 ≤ a x)
    (elem : α → GaussianInt) (D : ℝ) (d0 : GaussianInt) (hd0 : IsPrimary d0)
    (L : List GaussianInt) (hL : ∀ p ∈ L, IsPrimaryPrime p)
    (hnd : L.Nodup) (hdisj : ∀ p ∈ L, p ∉ gPrimeFactors d0) :
    (∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ p ∈ L, ¬ p ∣ elem x), a x) ≤
      sieveUpperSum (fun d => ∑ x ∈ I.filter (fun x => d ∣ elem x), a x) D d0 L ∧
    sieveLowerSum (fun d => ∑ x ∈ I.filter (fun x => d ∣ elem x), a x) D d0 L ≤
      (∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ p ∈ L, ¬ p ∣ elem x), a x) := by
  induction L generalizing D d0 with
  | nil =>
    simp [sieveUpperSum, sieveLowerSum, sieveSum]
  | cons p L ih =>
    have hpp : IsPrimaryPrime p := hL p (by simp)
    have hL' : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => hL q (by simp [hq])
    have hp_not_L : p ∉ L := (List.nodup_cons.1 hnd).1
    have hnd' : L.Nodup := (List.nodup_cons.1 hnd).2
    have hdisj' : ∀ q ∈ L, q ∉ gPrimeFactors d0 := fun q hq => hdisj q (by simp [hq])
    have hd0p : IsPrimary (primary (d0 * p)) :=
      isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
    have hdisj_p : ∀ q ∈ L, q ∉ gPrimeFactors (primary (d0 * p)) := by
      intro q hq hmem
      rw [gPrimeFactors_primary, gPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
        gPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hdisj' q hq h1
      · subst h2; exact hp_not_L hq
    have hcop : IsCoprime d0 p := by
      rw [← gCoprime_iff_isCoprime (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1)]
      refine ⟨isPrimary_ne_zero hd0, isPrimary_ne_zero hpp.1, Finset.disjoint_right.2 fun q hq => ?_⟩
      rw [gPrimeFactors_prime hpp, Finset.mem_singleton] at hq
      rw [hq]; exact hdisj p (by simp)
    have hbuchstab :
        (∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ p :: L, ¬ q ∣ elem x), a x) =
        (∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x), a x) -
        (∑ x ∈ I.filter (fun x => primary (d0 * p) ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x), a x) := by
      set S0 := I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x)
      set S1 := I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ p :: L, ¬ q ∣ elem x)
      set S2 := I.filter (fun x => primary (d0 * p) ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x)
      have hpart : S0 = S1 ∪ S2 := by
        ext x
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, List.mem_cons, forall_eq_or_imp]
        have hdvd_iff : primary (d0 * p) ∣ elem x ↔ d0 ∣ elem x ∧ p ∣ elem x := by
          rw [(primary_associated (d0 * p)).dvd_iff_dvd_left]
          exact ⟨fun h => ⟨dvd_trans (dvd_mul_right d0 p) h, dvd_trans (dvd_mul_left p d0) h⟩,
            fun ⟨h1, h2⟩ => hcop.mul_dvd h1 h2⟩
        rw [hdvd_iff]; tauto
      have hdisjS : Disjoint S1 S2 := by
        refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
        have hnot : ¬ p ∣ elem x := (Finset.mem_filter.1 hx1).2.2 p (by simp)
        have hdvd : p ∣ elem x := dvd_trans
          ((primary_associated (d0 * p)).dvd_iff_dvd_right.2 (dvd_mul_left p d0))
          (Finset.mem_filter.1 hx2).2.1
        exact hnot hdvd
      have hsum : ∑ x ∈ S0, a x = (∑ x ∈ S1, a x) + ∑ x ∈ S2, a x := by
        rw [hpart, Finset.sum_union hdisjS]
      linarith only [hsum]
    have hnn_p : 0 ≤ ∑ x ∈ I.filter (fun x => primary (d0 * p) ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x), a x :=
      Finset.sum_nonneg fun x hx => ha x (Finset.mem_filter.1 hx).1
    have hnn_all : 0 ≤ ∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ p :: L, ¬ q ∣ elem x), a x :=
      Finset.sum_nonneg fun x hx => ha x (Finset.mem_filter.1 hx).1
    have ih1 := ih D d0 hd0 hL' hnd' hdisj'
    have ih2 := ih (D / (gnorm p : ℝ)) (primary (d0 * p)) hd0p hL' hnd' hdisj_p
    simp only [sieveUpperSum, sieveLowerSum] at ih1 ih2 ⊢
    constructor
    · simp only [sieveSum]
      split_ifs
      · linarith only [hbuchstab, ih1.1, ih2.2]
      · linarith only [hbuchstab, ih1.1, hnn_p]
    · simp only [sieveSum]
      split_ifs
      · linarith only [hbuchstab, ih1.2, ih2.1]
      · exact hnn_all

/-- Absolute bound on Rosser–Iwaniec remainder sums over divisors of norm `< gnorm d0 * D`. -/
lemma abs_sieveUpperLower_le (r : GaussianInt → ℝ) (D : ℝ) (hD : 1 < D)
    (d0 : GaussianInt) (hd0 : IsPrimary d0)
    (L : List GaussianInt) (hL : ∀ p ∈ L, IsPrimaryPrime p)
    (hnd : L.Nodup) (hdisj : ∀ p ∈ L, p ∉ gPrimeFactors d0) :
    |sieveUpperSum r D d0 L| ≤
      ∑ d ∈ (subProds d0 L).filter (fun d => (gnorm d : ℝ) < (gnorm d0 : ℝ) * D), |r d| ∧
    |sieveLowerSum r D d0 L| ≤
      ∑ d ∈ (subProds d0 L).filter (fun d => (gnorm d : ℝ) < (gnorm d0 : ℝ) * D), |r d| := by
  induction L generalizing D d0 with
  | nil =>
    have hlt : (gnorm d0 : ℝ) < (gnorm d0 : ℝ) * D := by
      have hp : (0 : ℝ) < (gnorm d0 : ℝ) := by exact_mod_cast (gnorm_pos_iff d0).2 (isPrimary_ne_zero hd0)
      nlinarith only [hp, hD]
    have hfilt : (subProds d0 []).filter (fun d => (gnorm d : ℝ) < (gnorm d0 : ℝ) * D) = {d0} := by
      ext d; simp only [subProds, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · intro h; subst h; exact ⟨rfl, hlt⟩
    rw [hfilt, Finset.sum_singleton]
    simp only [sieveUpperSum, sieveLowerSum, sieveSum]
    exact ⟨le_rfl, le_rfl⟩
  | cons p L ih =>
    have hpp : IsPrimaryPrime p := hL p (by simp)
    have hL' : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => hL q (by simp [hq])
    have hp_not_L : p ∉ L := (List.nodup_cons.1 hnd).1
    have hnd' : L.Nodup := (List.nodup_cons.1 hnd).2
    have hdisj' : ∀ q ∈ L, q ∉ gPrimeFactors d0 := fun q hq => hdisj q (by simp [hq])
    have hd0p : IsPrimary (primary (d0 * p)) :=
      isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
    have hdisj_p : ∀ q ∈ L, q ∉ gPrimeFactors (primary (d0 * p)) := by
      intro q hq hmem
      rw [gPrimeFactors_primary, gPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
        gPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hdisj' q hq h1
      · subst h2; exact hp_not_L hq
    have hp_pos : (0 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (gnorm_pos_iff p).2 (isPrimary_ne_zero hpp.1)
    have hp_ge2 : (2 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast gnorm_prime_ge_two hpp.2
    have hgn_eq : (gnorm (primary (d0 * p)) : ℝ) * (D / (gnorm p : ℝ)) = (gnorm d0 : ℝ) * D := by
      rw [gnorm_primary, gnorm_mul, Nat.cast_mul]; field_simp [hp_pos.ne']
    have hsub_union : (subProds d0 (p :: L)).filter (fun d => (gnorm d : ℝ) < (gnorm d0 : ℝ) * D) =
        (subProds d0 L).filter (fun d => (gnorm d : ℝ) < (gnorm d0 : ℝ) * D) ∪
        (subProds (primary (d0 * p)) L).filter (fun d => (gnorm d : ℝ) < (gnorm (primary (d0 * p)) : ℝ) * (D / (gnorm p : ℝ))) := by
      rw [hgn_eq, subProds, Finset.filter_union]
    have hdisj_f : Disjoint
        ((subProds d0 L).filter (fun d => (gnorm d : ℝ) < (gnorm d0 : ℝ) * D))
        ((subProds (primary (d0 * p)) L).filter (fun d => (gnorm d : ℝ) < (gnorm (primary (d0 * p)) : ℝ) * (D / (gnorm p : ℝ)))) :=
      (subProds_disjoint d0 hd0 p L hpp hL' (hdisj p (by simp)) hp_not_L).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_split : ∑ d ∈ (subProds d0 (p :: L)).filter (fun d => (gnorm d : ℝ) < (gnorm d0 : ℝ) * D), |r d| =
        (∑ d ∈ (subProds d0 L).filter (fun d => (gnorm d : ℝ) < (gnorm d0 : ℝ) * D), |r d|) +
        (∑ d ∈ (subProds (primary (d0 * p)) L).filter (fun d => (gnorm d : ℝ) < (gnorm (primary (d0 * p)) : ℝ) * (D / (gnorm p : ℝ))), |r d|) := by
      rw [hsub_union, Finset.sum_union hdisj_f]
    have ih1 := ih D hD d0 hd0 hL' hnd' hdisj'
    simp only [sieveUpperSum, sieveLowerSum] at ih1 ⊢
    constructor
    · simp only [sieveSum]
      split_ifs with h3
      · have hDp : 1 < D / (gnorm p : ℝ) := by
          rw [one_lt_div hp_pos]
          have hp3 : (gnorm p : ℝ) ^ 3 = (gnorm p : ℝ) * (gnorm p : ℝ) ^ 2 := by ring
          have hp2 : (4 : ℝ) ≤ (gnorm p : ℝ) ^ 2 := by nlinarith only [hp_ge2]
          nlinarith only [h3, hp3, hp2, hp_pos]
        have ih2 := ih (D / (gnorm p : ℝ)) hDp (primary (d0 * p)) hd0p hL' hnd' hdisj_p
        simp only [sieveUpperSum, sieveLowerSum] at ih2
        have htri := abs_sub (sieveSum r true D d0 L) (sieveSum r false (D / (gnorm p : ℝ)) (primary (d0 * p)) L)
        linarith only [htri, ih1.1, ih2.2, hsum_split]
      · have hnn : 0 ≤ ∑ d ∈ (subProds (primary (d0 * p)) L).filter
            (fun d => (gnorm d : ℝ) < (gnorm (primary (d0 * p)) : ℝ) * (D / (gnorm p : ℝ))), |r d| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith only [ih1.1, hnn, hsum_split]
    · simp only [sieveSum]
      split_ifs with h2
      · have hDp : 1 < D / (gnorm p : ℝ) := by
          rw [one_lt_div hp_pos]; nlinarith only [h2, hp_ge2]
        have ih2 := ih (D / (gnorm p : ℝ)) hDp (primary (d0 * p)) hd0p hL' hnd' hdisj_p
        simp only [sieveUpperSum, sieveLowerSum] at ih2
        have htri := abs_sub (sieveSum r false D d0 L) (sieveSum r true (D / (gnorm p : ℝ)) (primary (d0 * p)) L)
        linarith only [htri, ih1.2, ih2.1, hsum_split]
      · rw [abs_zero]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Unified pure multiplicative Rosser–Iwaniec main factor (`true` = `G⁺`, `false` = `G⁻`). -/
def sieveG (ω : GaussianInt → ℝ) : Bool → ℝ → List GaussianInt → ℝ
  | _, _, [] => 1
  | true, D, p :: L =>
      if (gnorm p : ℝ) ^ 3 < D then
        sieveG ω true D L - ω p * sieveG ω false (D / (gnorm p : ℝ)) L
      else
        sieveG ω true D L
  | false, D, p :: L =>
      if (gnorm p : ℝ) ^ 2 < D then
        sieveG ω false D L - ω p * sieveG ω true (D / (gnorm p : ℝ)) L
      else
        0

/-- Pure multiplicative Rosser–Iwaniec upper main factor `G⁺(D, L)`. -/
def sieveGPlus (ω : GaussianInt → ℝ) (D : ℝ) (L : List GaussianInt) : ℝ := sieveG ω true D L

/-- Pure multiplicative Rosser–Iwaniec lower main factor `G⁻(D, L)`. -/
def sieveGMinus (ω : GaussianInt → ℝ) (D : ℝ) (L : List GaussianInt) : ℝ := sieveG ω false D L

/-- Sifting product `V(L) = ∏_{p ∈ L} (1 - ω p)`. -/
def sieveV (ω : GaussianInt → ℝ) : List GaussianInt → ℝ
  | [] => 1
  | p :: L => (1 - ω p) * sieveV ω L

/-- Upper sieve excess `A⁺(D, L) = G⁺(D, L) - V(L)`. -/
def sieveAPlus (ω : GaussianInt → ℝ) (D : ℝ) (L : List GaussianInt) : ℝ :=
  sieveGPlus ω D L - sieveV ω L

/-- Lower sieve deficit `A⁻(D, L) = V(L) - G⁻(D, L)`. -/
def sieveAMinus (ω : GaussianInt → ℝ) (D : ℝ) (L : List GaussianInt) : ℝ :=
  sieveV ω L - sieveGMinus ω D L

lemma sieveV_eq_prod (ω : GaussianInt → ℝ) (L : List GaussianInt) :
    sieveV ω L = (L.map (fun p => 1 - ω p)).prod := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih => simp [sieveV, ih]

lemma sieveV_append (ω : GaussianInt → ℝ) (L1 L2 : List GaussianInt) :
    sieveV ω (L1 ++ L2) = sieveV ω L1 * sieveV ω L2 := by
  induction L1 with
  | nil => simp [sieveV]
  | cons p L1 ih => simp [sieveV, ih, mul_assoc]

lemma sieveV_pos (ω : GaussianInt → ℝ) (L : List GaussianInt)
    (hω : ∀ p ∈ L, ω p < 1) : 0 < sieveV ω L := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih =>
    change 0 < (1 - ω p) * sieveV ω L
    exact mul_pos (by linarith only [hω p (by simp)]) (ih fun q hq => hω q (by simp [hq]))

lemma sieveV_nonneg (ω : GaussianInt → ℝ) (L : List GaussianInt)
    (hω1 : ∀ p ∈ L, ω p ≤ 1) : 0 ≤ sieveV ω L := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih =>
    change 0 ≤ (1 - ω p) * sieveV ω L
    exact mul_nonneg (by linarith only [hω1 p (by simp)]) (ih fun q hq => hω1 q (by simp [hq]))

lemma sieveV_le_one (ω : GaussianInt → ℝ) (L : List GaussianInt)
    (hω0 : ∀ p ∈ L, 0 ≤ ω p) (hω1 : ∀ p ∈ L, ω p ≤ 1) : sieveV ω L ≤ 1 := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih =>
    change (1 - ω p) * sieveV ω L ≤ 1
    have h1 : 1 - ω p ≤ 1 := by linarith only [hω0 p (by simp)]
    have h0 : 0 ≤ 1 - ω p := by linarith only [hω1 p (by simp)]
    have hL0 := sieveV_nonneg ω L fun q hq => hω1 q (by simp [hq])
    have hL1 := ih (fun q hq => hω0 q (by simp [hq])) (fun q hq => hω1 q (by simp [hq]))
    nlinarith only [h0, h1, hL0, hL1]

lemma sieveUpperLower_eq_mul_G (ω : GaussianInt → ℝ)
    (hω_mul : ∀ d p : GaussianInt, IsPrimary d → IsPrimaryPrime p → p ∉ gPrimeFactors d →
      ω (primary (d * p)) = ω d * ω p)
    (D : ℝ) (d0 : GaussianInt) (hd0 : IsPrimary d0)
    (L : List GaussianInt) (hL : ∀ p ∈ L, IsPrimaryPrime p)
    (hnd : L.Nodup) (hdisj : ∀ p ∈ L, p ∉ gPrimeFactors d0) :
    sieveUpperSum ω D d0 L = ω d0 * sieveGPlus ω D L ∧
    sieveLowerSum ω D d0 L = ω d0 * sieveGMinus ω D L := by
  induction L generalizing D d0 with
  | nil => simp [sieveUpperSum, sieveLowerSum, sieveSum, sieveGPlus, sieveGMinus, sieveG]
  | cons p L ih =>
    have hpp := hL p (by simp)
    have hL' : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => hL q (by simp [hq])
    have hp_not_L := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    have hdisj' : ∀ q ∈ L, q ∉ gPrimeFactors d0 := fun q hq => hdisj q (by simp [hq])
    have hd0p : IsPrimary (primary (d0 * p)) :=
      isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
    have hdisj_p : ∀ q ∈ L, q ∉ gPrimeFactors (primary (d0 * p)) := by
      intro q hq hmem
      rw [gPrimeFactors_primary, gPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
        gPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hdisj' q hq h1
      · subst h2; exact hp_not_L hq
    have ih1 := ih D d0 hd0 hL' hnd' hdisj'
    have ih2 := ih (D / (gnorm p : ℝ)) (primary (d0 * p)) hd0p hL' hnd' hdisj_p
    have hmul := hω_mul d0 p hd0 hpp (hdisj p (by simp))
    simp only [sieveUpperSum, sieveLowerSum, sieveGPlus, sieveGMinus] at ih1 ih2 ⊢
    constructor
    · simp only [sieveSum, sieveG]
      split_ifs
      · rw [ih1.1, ih2.2, hmul]; ring
      · exact ih1.1
    · simp only [sieveSum, sieveG]
      split_ifs
      · rw [ih1.2, ih2.1, hmul]; ring
      · ring

lemma sieveAPlus_AMinus_nonneg (ω : GaussianInt → ℝ) (D : ℝ) (L : List GaussianInt)
    (hω0 : ∀ p ∈ L, 0 ≤ ω p) (hω1 : ∀ p ∈ L, ω p ≤ 1) :
    0 ≤ sieveAPlus ω D L ∧ 0 ≤ sieveAMinus ω D L := by
  induction L generalizing D with
  | nil => simp [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus, sieveG, sieveV]
  | cons p L ih =>
    have hω0' : ∀ q ∈ L, 0 ≤ ω q := fun q hq => hω0 q (by simp [hq])
    have hω1' : ∀ q ∈ L, ω q ≤ 1 := fun q hq => hω1 q (by simp [hq])
    have hp0 := hω0 p (by simp)
    have hp1 := hω1 p (by simp)
    have ih1 := ih D hω0' hω1'
    have ih2 := ih (D / (gnorm p : ℝ)) hω0' hω1'
    have hVnn := sieveV_nonneg ω L hω1'
    constructor
    · simp only [sieveAPlus, sieveGPlus, sieveG, sieveV]
      split_ifs
      · simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus] at ih1 ih2
        nlinarith only [ih1.1, ih2.2, hp0]
      · simp only [sieveAPlus, sieveGPlus] at ih1
        nlinarith only [ih1.1, hp0, hVnn]
    · simp only [sieveAMinus, sieveGMinus, sieveG, sieveV]
      split_ifs
      · simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus] at ih1 ih2
        nlinarith only [ih1.2, ih2.1, hp0]
      · nlinarith only [hp1, hVnn]

lemma sieveAPlus_cons_of_lt (ω : GaussianInt → ℝ) {D : ℝ} {p : GaussianInt} {L : List GaussianInt}
    (hp : (gnorm p : ℝ) ^ 3 < D) :
    sieveAPlus ω D (p :: L) = sieveAPlus ω D L + ω p * sieveAMinus ω (D / (gnorm p : ℝ)) L := by
  simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus, sieveG, sieveV, if_pos hp]; ring

lemma sieveAMinus_cons_of_lt (ω : GaussianInt → ℝ) {D : ℝ} {p : GaussianInt} {L : List GaussianInt}
    (hp : (gnorm p : ℝ) ^ 2 < D) :
    sieveAMinus ω D (p :: L) = sieveAMinus ω D L + ω p * sieveAPlus ω (D / (gnorm p : ℝ)) L := by
  simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus, sieveG, sieveV, if_pos hp]; ring

lemma sieveGPlus_eq_filter_cube (ω : GaussianInt → ℝ) (D : ℝ) (L : List GaussianInt)
    (hsort : L.Pairwise (fun a b => gnorm b ≤ gnorm a)) :
    sieveGPlus ω D L = sieveGPlus ω D (L.filter (fun p => decide ((gnorm p : ℝ) ^ 3 < D))) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hsort' := (List.pairwise_cons.1 hsort).2
    have hhead := (List.pairwise_cons.1 hsort).1
    by_cases hp : (gnorm p : ℝ) ^ 3 < D
    · have hall : L.filter (fun q => decide ((gnorm q : ℝ) ^ 3 < D)) = L := by
        rw [List.filter_eq_self]
        intro q hq
        rw [decide_eq_true_eq]
        have hqp : (gnorm q : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hhead q hq
        have hqnn : (0 : ℝ) ≤ (gnorm q : ℝ) := Nat.cast_nonneg _
        calc (gnorm q : ℝ) ^ 3 ≤ (gnorm p : ℝ) ^ 3 := pow_le_pow_left₀ hqnn hqp 3
          _ < D := hp
      simp only [List.filter_cons, decide_eq_true hp, ↓reduceIte, hall]
    · rw [List.filter_cons_of_neg (by simpa [decide_eq_true_eq] using hp)]
      simp only [sieveGPlus, sieveG, if_neg hp]
      exact ih hsort'

lemma sieveAPlus_append_of_lt (ω : GaussianInt → ℝ) (D : ℝ) (L1 L2 : List GaussianInt)
    (h3 : ∀ p ∈ L1, (gnorm p : ℝ) ^ 3 < D) :
    sieveAPlus ω D (L1 ++ L2) = sieveAPlus ω D L2 +
      ∑ k ∈ Finset.range L1.length,
        ω (L1.getD k 1) * sieveAMinus ω (D / (gnorm (L1.getD k 1) : ℝ)) (L1.drop (k + 1) ++ L2) := by
  induction L1 with
  | nil => simp
  | cons p L1 ih =>
    rw [List.cons_append, sieveAPlus_cons_of_lt ω (h3 p (by simp)),
      ih (fun q hq => h3 q (by simp [hq]))]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    ring

lemma sieveAMinus_append_of_lt (ω : GaussianInt → ℝ) (D : ℝ) (L1 L2 : List GaussianInt)
    (h2 : ∀ p ∈ L1, (gnorm p : ℝ) ^ 2 < D) :
    sieveAMinus ω D (L1 ++ L2) = sieveAMinus ω D L2 +
      ∑ k ∈ Finset.range L1.length,
        ω (L1.getD k 1) * sieveAPlus ω (D / (gnorm (L1.getD k 1) : ℝ)) (L1.drop (k + 1) ++ L2) := by
  induction L1 with
  | nil => simp
  | cons p L1 ih =>
    rw [List.cons_append, sieveAMinus_cons_of_lt ω (h2 p (by simp)),
      ih (fun q hq => h2 q (by simp [hq]))]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    ring

/-! ### Section 3: Rankin Fundamental-Lemma Bound and Stieltjes Summation -/

/-- Elementary Rankin upper bound on `A⁺(D, L)` and `A⁻(D, L)` for any exponent `α ≥ 0`. -/
lemma sieveAPlus_AMinus_rankin (ω : GaussianInt → ℝ) (z α : ℝ)
    (hz : 1 ≤ z) (hα : 0 ≤ α) (L : List GaussianInt)
    (hω0 : ∀ p ∈ L, 0 ≤ ω p) (hω1 : ∀ p ∈ L, ω p ≤ 1)
    (hLp : ∀ p ∈ L, 1 ≤ gnorm p ∧ (gnorm p : ℝ) ≤ z) :
    ∀ D : ℝ, 0 < D →
      sieveAPlus ω D L ≤ ((z ^ 2 / D) ^ α) * (L.map (fun p => 1 + ω p * (gnorm p : ℝ) ^ α)).prod ∧
      sieveAMinus ω D L ≤ ((z ^ 2 / D) ^ α) * (L.map (fun p => 1 + ω p * (gnorm p : ℝ) ^ α)).prod := by
  induction L with
  | nil =>
    intro D hD
    simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus, sieveG, sieveV, sub_self, List.map_nil,
      List.prod_nil, mul_one]
    exact ⟨Real.rpow_nonneg (by positivity) α, Real.rpow_nonneg (by positivity) α⟩
  | cons p L ih =>
    intro D hD
    have hω0' : ∀ q ∈ L, 0 ≤ ω q := fun q hq => hω0 q (by simp [hq])
    have hω1' : ∀ q ∈ L, ω q ≤ 1 := fun q hq => hω1 q (by simp [hq])
    have hLp' : ∀ q ∈ L, 1 ≤ gnorm q ∧ (gnorm q : ℝ) ≤ z := fun q hq => hLp q (by simp [hq])
    have hp0 := hω0 p (by simp)
    have hpg := hLp p (by simp)
    have hp_pos : (0 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (by omega : 0 < gnorm p)
    have ih1 := ih hω0' hω1' hLp' D hD
    have ih2 := ih hω0' hω1' hLp' (D / (gnorm p : ℝ)) (div_pos hD hp_pos)
    set P := (L.map (fun q => 1 + ω q * (gnorm q : ℝ) ^ α)).prod
    have hP_ge1 : 1 ≤ P := by
      dsimp only [P]
      clear ih ih1 ih2 hω0 hω1 hLp
      induction L with
      | nil => simp
      | cons q L' ih' =>
        simp only [List.map_cons, List.prod_cons]
        have hq0 := hω0' q (by simp)
        have hq_nn : 0 ≤ ω q * (gnorm q : ℝ) ^ α := mul_nonneg hq0 (Real.rpow_nonneg (Nat.cast_nonneg _) α)
        have h1 : 1 ≤ 1 + ω q * (gnorm q : ℝ) ^ α := by linarith only [hq_nn]
        have h2 := ih' (fun r hr => hω0' r (by simp [hr])) (fun r hr => hω1' r (by simp [hr]))
          (fun r hr => hLp' r (by simp [hr]))
        nlinarith only [h1, h2]
    have hpow_mul : ((z ^ 2 / (D / (gnorm p : ℝ))) ^ α) =
        ((z ^ 2 / D) ^ α) * (gnorm p : ℝ) ^ α := by
      have heq : z ^ 2 / (D / (gnorm p : ℝ)) = (z ^ 2 / D) * (gnorm p : ℝ) := by field_simp [hD.ne', hp_pos.ne']
      rw [heq, Real.mul_rpow (by positivity) hp_pos.le]
    have hprod_cons : ((p :: L).map (fun q => 1 + ω q * (gnorm q : ℝ) ^ α)).prod =
        (1 + ω p * (gnorm p : ℝ) ^ α) * P := by simp [P]
    rw [hprod_cons]
    constructor
    · by_cases h3 : (gnorm p : ℝ) ^ 3 < D
      · rw [sieveAPlus_cons_of_lt ω h3]
        have hterm : ω p * sieveAMinus ω (D / (gnorm p : ℝ)) L ≤
            ω p * (((z ^ 2 / D) ^ α) * (gnorm p : ℝ) ^ α * P) := by
          rw [← hpow_mul]
          exact mul_le_mul_of_nonneg_left ih2.2 hp0
        have hrew : ((z ^ 2 / D) ^ α) * P + ω p * (((z ^ 2 / D) ^ α) * (gnorm p : ℝ) ^ α * P) =
            ((z ^ 2 / D) ^ α) * ((1 + ω p * (gnorm p : ℝ) ^ α) * P) := by ring
        linarith only [ih1.1, hterm, hrew]
      · have hge : D ≤ (gnorm p : ℝ) ^ 3 := le_of_not_gt h3
        have hge_z : 1 ≤ (z ^ 2 / D) * (gnorm p : ℝ) := by
          rw [mul_comm, ← mul_div_assoc, one_le_div hD]
          have hsq : (gnorm p : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hp_pos.le hpg.2 2
          nlinarith only [hge, hsq, hp_pos]
        have hrpow1 : 1 ≤ ((z ^ 2 / D) ^ α) * (gnorm p : ℝ) ^ α := by
          rw [← Real.mul_rpow (by positivity) hp_pos.le]
          exact Real.one_le_rpow hge_z hα
        have hV1 : sieveV ω L ≤ 1 := sieveV_le_one ω L hω0' hω1'
        have hA_eq : sieveAPlus ω D (p :: L) = sieveAPlus ω D L + ω p * sieveV ω L := by
          simp only [sieveAPlus, sieveGPlus, sieveG, sieveV, if_neg h3]; ring
        have hterm : ω p * sieveV ω L ≤ ω p * (((z ^ 2 / D) ^ α) * (gnorm p : ℝ) ^ α * P) := by
          refine mul_le_mul_of_nonneg_left ?_ hp0
          nlinarith only [hV1, hrpow1, hP_ge1]
        have hrew : ((z ^ 2 / D) ^ α) * P + ω p * (((z ^ 2 / D) ^ α) * (gnorm p : ℝ) ^ α * P) =
            ((z ^ 2 / D) ^ α) * ((1 + ω p * (gnorm p : ℝ) ^ α) * P) := by ring
        linarith only [hA_eq, ih1.1, hterm, hrew]
    · by_cases h2 : (gnorm p : ℝ) ^ 2 < D
      · rw [sieveAMinus_cons_of_lt ω h2]
        have hterm : ω p * sieveAPlus ω (D / (gnorm p : ℝ)) L ≤
            ω p * (((z ^ 2 / D) ^ α) * (gnorm p : ℝ) ^ α * P) := by
          rw [← hpow_mul]
          exact mul_le_mul_of_nonneg_left ih2.1 hp0
        have hrew : ((z ^ 2 / D) ^ α) * P + ω p * (((z ^ 2 / D) ^ α) * (gnorm p : ℝ) ^ α * P) =
            ((z ^ 2 / D) ^ α) * ((1 + ω p * (gnorm p : ℝ) ^ α) * P) := by ring
        linarith only [ih1.2, hterm, hrew]
      · have hge : D ≤ (gnorm p : ℝ) ^ 2 := le_of_not_gt h2
        have hge_z : 1 ≤ z ^ 2 / D := by
          rw [one_le_div hD]
          have hsq : (gnorm p : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hp_pos.le hpg.2 2
          linarith only [hge, hsq]
        have hrpow1 : 1 ≤ (z ^ 2 / D) ^ α := Real.one_le_rpow hge_z hα
        have hA_eq : sieveAMinus ω D (p :: L) = sieveV ω (p :: L) := by
          simp only [sieveAMinus, sieveGMinus, sieveG, if_neg h2, sub_zero]
        have hV1 : sieveV ω (p :: L) ≤ 1 := sieveV_le_one ω (p :: L) hω0 hω1
        have h1fac : 1 ≤ 1 + ω p * (gnorm p : ℝ) ^ α := by
          have : 0 ≤ ω p * (gnorm p : ℝ) ^ α := mul_nonneg hp0 (Real.rpow_nonneg hp_pos.le α)
          linarith only [this]
        have h12 : 1 ≤ (1 + ω p * (gnorm p : ℝ) ^ α) * P := by nlinarith only [h1fac, hP_ge1]
        nlinarith only [hA_eq, hV1, hrpow1, h12]

/-- Elementary Abel/Stieltjes summation bound for Rosser–Iwaniec prime sums. -/
lemma stieltjes_sieve_sum_bound {m : ℕ} (hm : 0 < m) (V t : ℕ → ℝ) (H : ℝ → ℝ)
    (s ε : ℝ) (hs : 0 < s) (hε : 0 ≤ ε) (hV0 : 0 < V 0)
    (ht0 : s ≤ t 0) (ht_mono : ∀ k, k + 1 < m → t k ≤ t (k + 1))
    (hH_nn : ∀ u, s ≤ u → 0 ≤ H u)
    (hH_anti : AntitoneOn H (Set.Ici s))
    (hH_cont : ContinuousOn H (Set.Ici s))
    (hV_bd : ∀ k, k < m → V (k + 1) ≤ V 0 * ((t k / s) * (1 + ε))) :
    ∑ k ∈ Finset.range m, (V (k + 1) - V k) * H (t k) ≤
      V 0 * (((1 + ε) / s) * (∫ u in s..(t (m - 1)), H u) + ε * H s) := by
  have ht_ge_s : ∀ k, k < m → s ≤ t k := by
    intro k hk
    induction k with
    | zero => exact ht0
    | succ k ih => exact le_trans (ih (by omega)) (ht_mono k hk)
  have habel : ∀ n : ℕ, 0 < n →
      ∑ k ∈ Finset.range n, (V (k + 1) - V k) * H (t k) =
        V n * H (t (n - 1)) - V 0 * H (t 0) +
        ∑ k ∈ Finset.range (n - 1), V (k + 1) * (H (t k) - H (t (k + 1))) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; ring
    | succ n hn ih =>
      rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
      have hn1 : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hn1, Finset.sum_range_succ, ← hn1]
      ring
  have habel_t : ∀ n : ℕ, 0 < n →
      (t (n - 1) * H (t (n - 1)) - s * H (t 0) +
        ∑ k ∈ Finset.range (n - 1), t k * (H (t k) - H (t (k + 1)))) =
        (t 0 - s) * H (t 0) +
        ∑ k ∈ Finset.range (n - 1), (t (k + 1) - t k) * H (t (k + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; ring
    | succ n hn ih =>
      rw [Nat.add_sub_cancel]
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, Finset.sum_range_succ, ← hn1]
      conv_rhs => rw [hn1, Finset.sum_range_succ, ← hn1]
      linarith only [ih]
  have hriem : (t 0 - s) * H (t 0) +
      ∑ k ∈ Finset.range (m - 1), (t (k + 1) - t k) * H (t (k + 1)) ≤
      ∫ u in s..(t (m - 1)), H u := by
    have hstep_int : ∀ a b : ℝ, s ≤ a → a ≤ b → (b - a) * H b ≤ ∫ u in a..b, H u := by
      intro a b hsa hab
      have h1 : (b - a) * H b = ∫ _u in a..b, H b := by rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [h1]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (intervalIntegrable_of_Ici hsa hab hH_cont) fun u hu => ?_
      exact hH_anti (le_trans hsa hu.1) (le_trans hsa hab) hu.2
    have htel : ∀ n : ℕ, 0 < n → n ≤ m →
        (t 0 - s) * H (t 0) + ∑ k ∈ Finset.range (n - 1), (t (k + 1) - t k) * H (t (k + 1)) ≤
          ∫ u in s..(t (n - 1)), H u := by
      intro n hn hnm
      induction n, hn using Nat.le_induction with
      | base =>
        simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
        exact hstep_int s (t 0) le_rfl ht0
      | succ n hn ih =>
        rw [Nat.add_sub_cancel]
        have hn1 : n = (n - 1) + 1 := by omega
        have hmono_n : t (n - 1) ≤ t n := by
          have := ht_mono (n - 1) (by omega); rwa [← hn1] at this
        have hih := ih (by omega)
        have hstep := hstep_int (t (n - 1)) (t n) (ht_ge_s (n - 1) (by omega)) hmono_n
        have hi1 := intervalIntegrable_of_Ici le_rfl (ht_ge_s (n - 1) (by omega)) hH_cont
        have hi2 := intervalIntegrable_of_Ici (ht_ge_s (n - 1) (by omega)) hmono_n hH_cont
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        conv_lhs => rw [hn1, Finset.sum_range_succ, ← hn1]
        linarith only [hih, hstep, hadd]
    exact htel m hm le_rfl
  rw [habel m hm]
  have hterm_last : V m * H (t (m - 1)) ≤ V 0 * ((t (m - 1) / s) * (1 + ε)) * H (t (m - 1)) := by
    have hm1 : (m - 1) + 1 = m := by omega
    have hb := hV_bd (m - 1) (by omega)
    rw [hm1] at hb
    exact mul_le_mul_of_nonneg_right hb (hH_nn _ (ht_ge_s (m - 1) (by omega)))
  have hterm_mid : ∑ k ∈ Finset.range (m - 1), V (k + 1) * (H (t k) - H (t (k + 1))) ≤
      ∑ k ∈ Finset.range (m - 1), V 0 * ((t k / s) * (1 + ε)) * (H (t k) - H (t (k + 1))) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkm : k + 1 < m := by have := Finset.mem_range.1 hk; omega
    have hdiff_nn : 0 ≤ H (t k) - H (t (k + 1)) := by
      have := hH_anti (ht_ge_s k (by omega)) (ht_ge_s (k + 1) hkm) (ht_mono k hkm)
      linarith only [this]
    exact mul_le_mul_of_nonneg_right (hV_bd k (by omega)) hdiff_nn
  have hfactor : V 0 * ((t (m - 1) / s) * (1 + ε)) * H (t (m - 1)) - V 0 * H (t 0) +
      ∑ k ∈ Finset.range (m - 1), V 0 * ((t k / s) * (1 + ε)) * (H (t k) - H (t (k + 1))) =
      V 0 * (((1 + ε) / s) * (t (m - 1) * H (t (m - 1)) - s * H (t 0) +
        ∑ k ∈ Finset.range (m - 1), t k * (H (t k) - H (t (k + 1)))) + ε * H (t 0)) := by
    have hsum_f : ∑ k ∈ Finset.range (m - 1), V 0 * ((t k / s) * (1 + ε)) * (H (t k) - H (t (k + 1))) =
        V 0 * ((1 + ε) / s) * ∑ k ∈ Finset.range (m - 1), t k * (H (t k) - H (t (k + 1))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_f]
    field_simp [hs.ne']; ring
  have hHt0 : H (t 0) ≤ H s := hH_anti Set.self_mem_Ici ht0 ht0
  have hmain : V 0 * (((1 + ε) / s) * ((t 0 - s) * H (t 0) +
      ∑ k ∈ Finset.range (m - 1), (t (k + 1) - t k) * H (t (k + 1))) + ε * H (t 0)) ≤
      V 0 * (((1 + ε) / s) * (∫ u in s..(t (m - 1)), H u) + ε * H s) := by
    refine mul_le_mul_of_nonneg_left ?_ hV0.le
    have h1 := mul_le_mul_of_nonneg_left hriem (by positivity : 0 ≤ (1 + ε) / s)
    have h2 := mul_le_mul_of_nonneg_left hHt0 hε
    linarith only [h1, h2]
  rw [habel_t m hm] at hfactor
  linarith only [hterm_last, hterm_mid, hfactor, hmain]

/-! ### Section 4: Main Rosser–Iwaniec Linear Sieve Induction -/

/-- Upper error-envelope weight `h⁺(s) = (3/s) e⁻³` on `[1, 3]` and `e⁻ˢ` on `[3, ∞)`. -/
def sieveHPlus (s : ℝ) : ℝ :=
  if s ≤ 3 then (3 / s) * Real.exp (-3) else Real.exp (-s)

/-- Lower error-envelope weight `h⁻(s) = e⁻ˢ`. -/
def sieveHMinus (s : ℝ) : ℝ := Real.exp (-s)

lemma sieveHPlus_pos {s : ℝ} (hs : 1 ≤ s) : 0 < sieveHPlus s := by
  unfold sieveHPlus; split_ifs <;> positivity

lemma sieveHMinus_pos (s : ℝ) : 0 < sieveHMinus s := Real.exp_pos (-s)

lemma sieveHPlus_continuousOn : ContinuousOn sieveHPlus (Set.Ici (1 : ℝ)) := by
  have hEq : Set.Ici (1 : ℝ) = Set.Icc (1 : ℝ) 3 ∪ Set.Ici (3 : ℝ) := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro hx; by_cases h : x ≤ 3
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (le_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith only [hx]
  rw [hEq]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
  · refine (((continuousOn_const (c := (3 : ℝ))).div continuousOn_id fun x hx => by
      have : (1 : ℝ) ≤ x := hx.1; simp only [id_eq]; linarith only [this]).mul
      (continuousOn_const (c := Real.exp (-3)))).congr fun x hx => ?_
    unfold sieveHPlus; exact if_pos hx.2
  · refine (Real.continuous_exp.comp continuous_neg).continuousOn.congr fun x hx => ?_
    unfold sieveHPlus
    by_cases h : x ≤ 3
    · have heq : x = 3 := le_antisymm h hx
      rw [if_pos h, heq]; norm_num
    · rw [if_neg h]; rfl

lemma sieveHPlus_antitone : AntitoneOn sieveHPlus (Set.Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  unfold sieveHPlus
  by_cases hy3 : y ≤ 3
  · rw [if_pos (le_trans hxy hy3), if_pos hy3]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by linarith only [show (1 : ℝ) ≤ x from hx]) hxy)
      (Real.exp_pos _).le
  · have h3y : 3 ≤ y := le_of_not_ge hy3
    rw [if_neg hy3]
    by_cases hx3 : x ≤ 3
    · rw [if_pos hx3]
      have h1 : Real.exp (-y) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith only [h3y])
      have h2 : 1 ≤ 3 / x := (one_le_div (by linarith only [show (1 : ℝ) ≤ x from hx])).2 hx3
      nlinarith only [h1, h2, Real.exp_pos (-3 : ℝ)]
    · rw [if_neg hx3]; exact Real.exp_le_exp.2 (by linarith only [hxy])

lemma sieveHMinus_continuousOn : ContinuousOn sieveHMinus (Set.Ici (1 : ℝ)) :=
  (Real.continuous_exp.comp continuous_neg).continuousOn

lemma sieveHMinus_antitone : AntitoneOn sieveHMinus (Set.Ici (1 : ℝ)) := fun _ _ _ _ hxy =>
  Real.exp_le_exp.2 (by linarith only [hxy])

/-- Numerical contraction helper 1: `(3/2)^(1/10) ≤ 1045/1000`. -/
private lemma rpow_three_halves_le : (3 / 2 : ℝ) ^ (1 / 10 : ℝ) ≤ 1045 / 1000 := by
  have h10 : (3 / 2 : ℝ) ≤ (1045 / 1000 : ℝ) ^ (10 : ℕ) := by norm_num
  have hr := Real.rpow_le_rpow (by norm_num) h10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr
  norm_num at hr
  linarith only [hr]

/-- Numerical contraction helper 2: `2^(1/10) ≤ 108/100`. -/
private lemma rpow_two_le : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 108 / 100 := by
  have h10 : (2 : ℝ) ≤ (108 / 100 : ℝ) ^ (10 : ℕ) := by norm_num
  have hr := Real.rpow_le_rpow (by norm_num) h10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr
  norm_num at hr
  linarith only [hr]

/-- Numerical contraction helper 3: `3 * log (3/2) ≤ 5/4`. -/
private lemma three_mul_log_three_halves_le : 3 * Real.log (3 / 2 : ℝ) ≤ 5 / 4 := by
  have hexp : (3 / 2 : ℝ) ≤ Real.exp (5 / 12 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (5 / 12 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith only [h]
  have hlog := Real.log_le_log (by norm_num) hexp
  rw [Real.log_exp] at hlog
  linarith only [hlog]

/-- Numerical contraction helper 4: `log 3 ≤ 11/10`. -/
private lemma log_three_le : Real.log (3 : ℝ) ≤ 11 / 10 := by
  have hexp : (3 : ℝ) ≤ Real.exp (11 / 10 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith only [h]
  have hlog := Real.log_le_log (by norm_num) hexp
  rwa [Real.log_exp] at hlog

/-- Key contraction integral for `sieveHMinus`: for `s ≥ 3` and `s ≤ M`,
`(1/s) * ∫_s^M h⁻(t - 1) dt ≤ (e / 3) * h⁺(s)`. -/
private lemma integral_sieveHMinus_le {s M : ℝ} (hs : 3 ≤ s) (hM : s ≤ M) :
    (1 / s) * (∫ t in s..M, sieveHMinus (t - 1)) ≤ (Real.exp 1 / 3) * sieveHPlus s := by
  have hint : (∫ t in s..M, sieveHMinus (t - 1)) = Real.exp (1 - s) - Real.exp (1 - M) := by
    have hderiv : ∀ t ∈ Set.uIcc s M, HasDerivAt (fun x => -Real.exp (1 - x)) (sieveHMinus (t - 1)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -Real.exp (1 - x)) (-(Real.exp (1 - t) * (0 - 1))) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).exp.neg
      convert h1 using 1
      unfold sieveHMinus; ring_nf
    have hcont : ContinuousOn (fun t => sieveHMinus (t - 1)) (Set.uIcc s M) :=
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const))).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    ring
  rw [hint]
  have hle : Real.exp (1 - s) - Real.exp (1 - M) ≤ Real.exp 1 * Real.exp (-s) := by
    have hpos : 0 < Real.exp (1 - M) := Real.exp_pos _
    have hadd : Real.exp (1 - s) = Real.exp 1 * Real.exp (-s) := by rw [← Real.exp_add]; ring_nf
    linarith only [hpos, hadd]
  have hsH : sieveHPlus s = Real.exp (-s) := by
    unfold sieveHPlus
    by_cases h : s ≤ 3
    · have heq : s = 3 := le_antisymm h hs
      rw [if_pos h, heq]; norm_num
    · rw [if_neg h]
  rw [hsH]
  calc (1 / s) * (Real.exp (1 - s) - Real.exp (1 - M))
      ≤ (1 / s) * (Real.exp 1 * Real.exp (-s)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ (1 / 3) * (Real.exp 1 * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hs) (by positivity)
    _ = (Real.exp 1 / 3) * Real.exp (-s) := by ring

/-- Key contraction integral for `sieveHPlus`: for `s ≥ 2` and `s ≤ M`,
`(1/s) * ∫_s^M h⁺(t - 1) dt ≤ (81 / 100) * h⁻(s)`. -/
private lemma integral_sieveHPlus_le {s M : ℝ} (hs : 2 ≤ s) (hM : s ≤ M) :
    (1 / s) * (∫ t in s..M, sieveHPlus (t - 1)) ≤ (81 / 100 : ℝ) * sieveHMinus s := by
  have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hint_exp : ∀ a b : ℝ, a ≤ b → ∫ t in a..b, Real.exp (-(t - 1)) ≤ Real.exp (1 - a) := by
    intro a b _
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => -Real.exp (1 - x)) (Real.exp (-(t - 1))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -Real.exp (1 - x)) (-(Real.exp (1 - t) * (0 - 1))) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).exp.neg
      convert h1 using 1; ring_nf
    have hcont : ContinuousOn (fun t => Real.exp (-(t - 1))) (Set.uIcc a b) :=
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const))).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    linarith only [Real.exp_pos (1 - b)]
  by_cases hs4 : 4 ≤ s
  · have hcongr : (∫ t in s..M, sieveHPlus (t - 1)) = ∫ t in s..M, Real.exp (-(t - 1)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hM] at ht
      unfold sieveHPlus
      by_cases h3 : t - 1 ≤ 3
      · have heq : t - 1 = 3 := le_antisymm h3 (by linarith only [ht.1, hs4])
        rw [if_pos h3, heq]; norm_num
      · rw [if_neg h3]
    rw [hcongr]
    have h1 := hint_exp s M hM
    have hadd : Real.exp (1 - s) = Real.exp 1 * Real.exp (-s) := by rw [← Real.exp_add]; ring_nf
    unfold sieveHMinus
    calc (1 / s) * (∫ t in s..M, Real.exp (-(t - 1)))
        ≤ (1 / s) * (Real.exp 1 * Real.exp (-s)) := mul_le_mul_of_nonneg_left (hadd ▸ h1) (by positivity)
      _ ≤ (1 / 4) * (Real.exp 1 * Real.exp (-s)) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hs4) (by positivity)
      _ ≤ (81 / 100 : ℝ) * Real.exp (-s) := by nlinarith only [he_lt, Real.exp_pos (-s)]
  · have hs_le4 : s ≤ 4 := le_of_not_ge hs4
    -- First bound ∫_s^M h⁺(t - 1) dt ≤ e⁻³ * (3 * log(3/(s-1)) + 1)
    have hint_bd : ∫ t in s..M, sieveHPlus (t - 1) ≤
        Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1) := by
      have hcontH : ContinuousOn (fun t => sieveHPlus (t - 1)) (Set.Ici (2 : ℝ)) :=
        sieveHPlus_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun t ht =>
          show 1 ≤ t - 1 by linarith only [show (2 : ℝ) ≤ t from ht]
      have hpart1 : ∀ b : ℝ, s ≤ b → b ≤ 4 →
          ∫ t in s..b, sieveHPlus (t - 1) ≤ Real.exp (-3) * (3 * Real.log (3 / (s - 1))) := by
        intro b hsb hb4
        have hcongr : (∫ t in s..b, sieveHPlus (t - 1)) = ∫ t in s..b, (3 * Real.exp (-3)) * (t - 1)⁻¹ := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hsb] at ht
          unfold sieveHPlus
          rw [if_pos (by linarith only [ht.2, hb4])]; ring
        rw [hcongr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ => u⁻¹) (1 : ℝ),
          integral_inv_of_pos (by linarith only [hs]) (by linarith only [hs, hsb])]
        have hlog_le : Real.log ((b - 1) / (s - 1)) ≤ Real.log (3 / (s - 1)) :=
          Real.log_le_log (div_pos (by linarith only [hs, hsb]) (by linarith only [hs]))
            (div_le_div_of_nonneg_right (by linarith only [hb4]) (by linarith only [hs]))
        have hrew : 3 * Real.exp (-3) * Real.log ((b - 1) / (s - 1)) =
            Real.exp (-3) * (3 * Real.log ((b - 1) / (s - 1))) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (by linarith only [hlog_le]) (Real.exp_pos _).le
      by_cases hM4 : M ≤ 4
      · have h1 := hpart1 M hM hM4
        linarith only [h1, Real.exp_pos (-3 : ℝ)]
      · have h4M : 4 ≤ M := le_of_not_ge hM4
        have hi1 := intervalIntegrable_of_Ici hs hs_le4 hcontH
        have hi2 := intervalIntegrable_of_Ici (le_trans hs hs_le4) h4M hcontH
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have h1 := hpart1 4 hs_le4 le_rfl
        have h2 : ∫ t in (4 : ℝ)..M, sieveHPlus (t - 1) ≤ Real.exp (-3) := by
          have hcongr : (∫ t in (4 : ℝ)..M, sieveHPlus (t - 1)) = ∫ t in (4 : ℝ)..M, Real.exp (-(t - 1)) := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le h4M] at ht
            unfold sieveHPlus
            by_cases h3 : t - 1 ≤ 3
            · have heq : t - 1 = 3 := le_antisymm h3 (by linarith only [ht.1])
              rw [if_pos h3, heq]; norm_num
            · rw [if_neg h3]
          rw [hcongr]
          have h4 := hint_exp 4 M h4M
          exact h4.trans (le_of_eq (by norm_num))
        linarith only [h1, h2]
    -- Show g(x) := e^{x - 3} * (3 * log(3/(x - 1)) + 1) / x is antitone on [2, 4], hence ≤ g(2) ≤ 81/100
    let g : ℝ → ℝ := fun x => Real.exp (x - 3) * (3 * Real.log (3 / (x - 1)) + 1) / x
    have hg_anti : AntitoneOn g (Set.Icc (2 : ℝ) 4) := by
      have hderiv : ∀ x ∈ Set.Icc (2 : ℝ) 4,
          HasDerivAt g
            (Real.exp (x - 3) * ((x - 1) * (3 * Real.log (3 / (x - 1)) + 1) - 3 * x / (x - 1)) / x ^ 2) x := by
        intro x hx
        have hx1 : 0 < x - 1 := by linarith only [hx.1]
        have hx0 : x ≠ 0 := by linarith only [hx.1]
        have hlog_d : HasDerivAt (fun t => 3 * Real.log (3 / (t - 1)) + 1) (-3 / (x - 1)) x := by
          have hdiv_d : HasDerivAt (fun t : ℝ => (3 : ℝ) / (t - 1)) (-3 / (x - 1) ^ 2) x := by
            have hd : HasDerivAt (fun t : ℝ => (3 : ℝ) / (t - 1))
                ((0 * (x - 1) - 3 * (1 - 0)) / (x - 1) ^ 2) x :=
              (hasDerivAt_const x (3 : ℝ)).div ((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))) hx1.ne'
            convert hd using 1; ring
          have hl : HasDerivAt (fun t : ℝ => 3 * Real.log (3 / (t - 1)) + 1)
              (3 * ((-3 / (x - 1) ^ 2) / (3 / (x - 1))) + 0) x :=
            ((hdiv_d.log (div_pos (by norm_num) hx1).ne').const_mul 3).add (hasDerivAt_const x (1 : ℝ))
          convert hl using 1; field_simp [hx1.ne']; ring
        have hexp_d : HasDerivAt (fun t => Real.exp (t - 3)) (Real.exp (x - 3)) x := by
          have h := ((hasDerivAt_id x).sub (hasDerivAt_const x (3 : ℝ))).exp
          simpa using h
        have hq : HasDerivAt g
            (((Real.exp (x - 3) * (3 * Real.log (3 / (x - 1)) + 1) +
                Real.exp (x - 3) * (-3 / (x - 1))) * x -
              Real.exp (x - 3) * (3 * Real.log (3 / (x - 1)) + 1) * 1) / x ^ 2) x :=
          (hexp_d.mul hlog_d).div (hasDerivAt_id x) hx0
        convert hq using 1
        field_simp [hx1.ne', hx0]; ring
      refine antitoneOn_of_deriv_nonpos (convex_Icc 2 4)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      have hx' : x ∈ Set.Icc (2 : ℝ) 4 := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx1 : 0 < x - 1 := by linarith only [hx'.1]
      set u : ℝ := 3 / (x - 1)
      have hu_pos : 0 < u := div_pos (by norm_num) hx1
      have hlog_tan : Real.log u ≤ (2 / 3) * u - 1 + Real.log (3 / 2) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos (by norm_num : (0 : ℝ) < 3 / 2))
        rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
        linarith only [h1]
      have h3log := three_mul_log_three_halves_le
      have hquad : 3 * Real.log u + 1 ≤ u + u ^ 2 / 3 := by
        have hsq : 0 ≤ (u - 3 / 2) ^ 2 := sq_nonneg _
        nlinarith only [hlog_tan, h3log, hsq]
      have hkey : (x - 1) * (3 * Real.log (3 / (x - 1)) + 1) - 3 * x / (x - 1) ≤ 0 := by
        have hrhs : (x - 1) * (u + u ^ 2 / 3) = 3 * x / (x - 1) := by
          dsimp only [u]; field_simp [hx1.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left hquad hx1.le
        linarith only [hmul, hrhs]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hkey) (sq_nonneg x)
    have hgs_le : g s ≤ 81 / 100 := by
      have h1 := hg_anti ⟨le_rfl, by norm_num⟩ ⟨hs, hs_le4⟩ hs
      have hg2 : g 2 ≤ 81 / 100 := by
        dsimp only [g]
        have h21 : (2 : ℝ) - 1 = 1 := by norm_num
        have h23 : (2 : ℝ) - 3 = -1 := by norm_num
        rw [h21, div_one, h23, Real.exp_neg]
        have hlog3 := log_three_le
        have hnum : 3 * Real.log 3 + 1 ≤ 43 / 10 := by linarith only [hlog3]
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos 1)]
        nlinarith only [hnum, he_gt]
      exact h1.trans hg2
    unfold sieveHMinus
    have hrew : (1 / s) * (Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1)) = g s * Real.exp (-s) := by
      dsimp only [g]
      have hexp : Real.exp (s - 3) * Real.exp (-s) = Real.exp (-3) := by rw [← Real.exp_add]; ring_nf
      calc (1 / s) * (Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1))
          = (1 / s) * ((Real.exp (s - 3) * Real.exp (-s)) * (3 * Real.log (3 / (s - 1)) + 1)) := by rw [hexp]
        _ = Real.exp (s - 3) * (3 * Real.log (3 / (s - 1)) + 1) / s * Real.exp (-s) := by ring
    calc (1 / s) * (∫ t in s..M, sieveHPlus (t - 1))
        ≤ (1 / s) * (Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = g s * Real.exp (-s) := hrew
      _ ≤ (81 / 100 : ℝ) * Real.exp (-s) := mul_le_mul_of_nonneg_right hgs_le (Real.exp_pos _).le

/-- Sublist product monotonicity for factors `≥ 1`. -/
private lemma list_prod_le_of_sublist {α : Type*} {f : α → ℝ} {l₁ l₂ : List α}
    (hsub : l₁.Sublist l₂) (hf : ∀ x ∈ l₂, 1 ≤ f x) :
    (l₁.map f).prod ≤ (l₂.map f).prod := by
  induction hsub with
  | slnil => simp
  | cons a hsub' ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := hf a (by simp)
    have hnn : 0 ≤ (List.map f _).prod := List.prod_nonneg fun y hy => by
      rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
      linarith only [hf x (List.mem_cons_of_mem a (hsub'.subset hx))]
    have hih := ih fun x hx => hf x (by simp [hx])
    nlinarith only [ha, hnn, hih]
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := hf a (by simp)
    exact mul_le_mul_of_nonneg_left (ih fun x hx => hf x (by simp [hx])) (by linarith only [ha])

/-- Splitting a descending list at threshold `z₁`: `L = (L.filter (z₁ ≤ ·)) ++ (L.filter (· < z₁))`. -/
private lemma list_eq_filter_append_of_pairwise (L : List GaussianInt) (z₁ : ℝ)
    (hsort : L.Pairwise (fun a b => gnorm b ≤ gnorm a)) :
    L = L.filter (fun p => decide (z₁ ≤ (gnorm p : ℝ))) ++
        L.filter (fun p => decide ((gnorm p : ℝ) < z₁)) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hhead := (List.pairwise_cons.1 hsort).1
    have htail := (List.pairwise_cons.1 hsort).2
    by_cases hp : z₁ ≤ (gnorm p : ℝ)
    · have hp_neg : ¬ (gnorm p : ℝ) < z₁ := not_lt_of_ge hp
      simp only [List.filter_cons, decide_eq_true hp, decide_eq_false hp_neg, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      congr 1; exact ih htail
    · have hp_lt : (gnorm p : ℝ) < z₁ := lt_of_not_ge hp
      have hall_hi : L.filter (fun q => decide (z₁ ≤ (gnorm q : ℝ))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        rw [decide_eq_true_eq]
        have hqp : (gnorm q : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hhead q hq
        linarith only [hqp, hp_lt]
      have hall_lo : L.filter (fun q => decide ((gnorm q : ℝ) < z₁)) = L := by
        rw [List.filter_eq_self]
        intro q hq
        rw [decide_eq_true_eq]
        have hqp : (gnorm q : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hhead q hq
        linarith only [hqp, hp_lt]
      simp only [List.filter_cons, decide_eq_false hp, decide_eq_true hp_lt, ↓reduceIte,
        Bool.false_eq_true, hall_hi, hall_lo, List.nil_append]

/-- Rankin ratio helper: `(1 + 8 x) / (1 - x) ≤ (1 - x)⁻¹ ^ 9` for `0 ≤ x < 1`. -/
private lemma one_add_eight_div_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 + 8 * x) / (1 - x) ≤ (1 - x)⁻¹ ^ 9 := by
  have h1mx : 0 < 1 - x := by linarith only [hx1]
  have h1 : 1 + 8 * x ≤ Real.exp (8 * x) := by linarith only [Real.add_one_le_exp (8 * x)]
  have h2 : (1 - x) ^ 8 ≤ Real.exp (-8 * x) := by
    have ha : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
    calc (1 - x) ^ 8 ≤ (Real.exp (-x)) ^ 8 := pow_le_pow_left₀ h1mx.le ha 8
      _ = Real.exp (-8 * x) := by rw [← Real.exp_nat_mul]; ring_nf
  have hprod : (1 + 8 * x) * (1 - x) ^ 8 ≤ 1 := by
    calc (1 + 8 * x) * (1 - x) ^ 8 ≤ Real.exp (8 * x) * Real.exp (-8 * x) :=
          mul_le_mul h1 h2 (pow_nonneg h1mx.le 8) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [inv_pow, ← one_div, div_le_div_iff₀ h1mx (pow_pos h1mx 9)]
  have h9 : (1 - x) ^ 9 = (1 - x) * (1 - x) ^ 8 := by ring
  nlinarith only [hprod, h9, h1mx]

/-- List product of `(1 + 8 * ω p)` divided by `sieveV ω L` is at most `(∏ (1 - ω p)⁻¹)^9`. -/
private lemma rankin_prod_div_sieveV_le (ω : GaussianInt → ℝ) (L : List GaussianInt)
    (hω0 : ∀ p ∈ L, 0 ≤ ω p) (hω1 : ∀ p ∈ L, ω p < 1) :
    (L.map (fun p => 1 + 8 * ω p)).prod / sieveV ω L ≤
      ((L.map (fun p => (1 - ω p)⁻¹)).prod) ^ 9 := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih =>
    have hp0 := hω0 p (by simp)
    have hp1 := hω1 p (by simp)
    have hih := ih (fun q hq => hω0 q (by simp [hq])) (fun q hq => hω1 q (by simp [hq]))
    have hV_pos : 0 < sieveV ω L := sieveV_pos ω L fun q hq => hω1 q (by simp [hq])
    have hstep := one_add_eight_div_le hp0 hp1
    simp only [List.map_cons, List.prod_cons, sieveV]
    rw [mul_div_mul_comm, mul_pow]
    exact mul_le_mul hstep hih (div_nonneg (List.prod_nonneg fun y hy => by
      rcases List.mem_map.1 hy with ⟨q, hq, rfl⟩; linarith only [hω0 q (by simp [hq])]) hV_pos.le)
      (pow_nonneg (inv_nonneg.2 (by linarith only [hp1])) 9)

/-- List product of `(1 + ω p)` divided by `sieveV ω L` is at most `(∏ (1 - ω p)⁻¹)^2`. -/
private lemma rankin_prod_zero_div_sieveV_le (ω : GaussianInt → ℝ) (L : List GaussianInt)
    (hω0 : ∀ p ∈ L, 0 ≤ ω p) (hω1 : ∀ p ∈ L, ω p < 1) :
    (L.map (fun p => 1 + ω p)).prod / sieveV ω L ≤
      ((L.map (fun p => (1 - ω p)⁻¹)).prod) ^ 2 := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih =>
    have hp0 := hω0 p (by simp)
    have hp1 := hω1 p (by simp)
    have h1mx : 0 < 1 - ω p := by linarith only [hp1]
    have hih := ih (fun q hq => hω0 q (by simp [hq])) (fun q hq => hω1 q (by simp [hq]))
    have hV_pos : 0 < sieveV ω L := sieveV_pos ω L fun q hq => hω1 q (by simp [hq])
    have hstep : (1 + ω p) / (1 - ω p) ≤ (1 - ω p)⁻¹ ^ 2 := by
      rw [inv_pow, ← one_div, div_le_div_iff₀ h1mx (sq_pos_of_pos h1mx)]
      nlinarith only [sq_nonneg (ω p), h1mx]
    simp only [List.map_cons, List.prod_cons, sieveV]
    rw [mul_div_mul_comm, mul_pow]
    exact mul_le_mul hstep hih (div_nonneg (List.prod_nonneg fun y hy => by
      rcases List.mem_map.1 hy with ⟨q, hq, rfl⟩; linarith only [hω0 q (by simp [hq])]) hV_pos.le)
      (sq_nonneg _)

/-- Common Stieltjes prime-sum step on `L_hi ++ L_tail` with `z₁ ≤ gnorm p ≤ z'` for `p ∈ L_hi`. -/
private lemma sieve_stieltjes_step (ω : GaussianInt → ℝ) (L_hi L_tail : List GaussianInt)
    (L_M D z₁ z' : ℝ) (hLM : 0 ≤ L_M) (hz₁ : 2 ≤ z₁) (hz₁z' : z₁ ≤ z') (hz'D : z' ≤ D)
    (hω0 : ∀ p ∈ L_hi ++ L_tail, 0 ≤ ω p) (hω1 : ∀ p ∈ L_hi ++ L_tail, ω p < 1)
    (hsort_hi : L_hi.Pairwise (fun a b => gnorm b ≤ gnorm a))
    (hhi_bd : ∀ p ∈ L_hi, z₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z')
    (hMert_hi : ∀ w₁ : ℝ, z₁ ≤ w₁ → w₁ ≤ z' →
      ((L_hi.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z'))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z' / Real.log w₁) * (1 + L_M / Real.log w₁))
    (H : ℝ → ℝ)
    (hH_nn : ∀ t, Real.log D / Real.log z' ≤ t → 0 ≤ H t)
    (hH_anti : AntitoneOn H (Set.Ici (Real.log D / Real.log z')))
    (hH_cont : ContinuousOn H (Set.Ici (Real.log D / Real.log z')))
    (B_int : ℝ)
    (hB_int : ∀ M : ℝ, Real.log D / Real.log z' ≤ M →
      (1 / (Real.log D / Real.log z')) * (∫ t in (Real.log D / Real.log z')..M, H t) ≤ B_int) :
    ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          H (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ)) ≤
      sieveV ω (L_hi ++ L_tail) *
        ((1 + L_M / Real.log z₁) * B_int + (L_M / Real.log z₁) * H (Real.log D / Real.log z')) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogz₁ : 0 < Real.log z₁ := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz₁)
  have hlogz' : 0 < Real.log z' := lt_of_lt_of_le hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hz₁z')
  have hlogD : 0 < Real.log D := lt_of_lt_of_le hlogz' (Real.log_le_log (by linarith only [hz₁, hz₁z']) hz'D)
  set s' : ℝ := Real.log D / Real.log z'
  have hs'_pos : 0 < s' := div_pos hlogD hlogz'
  have hV_pos : 0 < sieveV ω (L_hi ++ L_tail) := sieveV_pos ω (L_hi ++ L_tail) hω1
  by_cases hm0 : L_hi.length = 0
  · rw [hm0, Finset.range_zero, Finset.sum_empty]
    have hB_nn : 0 ≤ B_int := by
      have := hB_int s' le_rfl; rw [intervalIntegral.integral_same, mul_zero] at this; exact this
    have hε_nn : 0 ≤ L_M / Real.log z₁ := div_nonneg hLM hlogz₁.le
    exact mul_nonneg hV_pos.le (by
      have h1 : 0 ≤ (1 + L_M / Real.log z₁) * B_int := mul_nonneg (by linarith only [hε_nn]) hB_nn
      have h2 : 0 ≤ (L_M / Real.log z₁) * H s' := mul_nonneg hε_nn (hH_nn s' le_rfl)
      linarith only [h1, h2])
  have hm : 0 < L_hi.length := Nat.pos_of_ne_zero hm0
  let V : ℕ → ℝ := fun k => sieveV ω (L_hi.drop k ++ L_tail)
  let t : ℕ → ℝ := fun k => Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ)
  have hgetD_mem : ∀ k, k < L_hi.length → L_hi.getD k 1 ∈ L_hi := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have hdrop_cons : ∀ k, k < L_hi.length → L_hi.drop k = L_hi.getD k 1 :: L_hi.drop (k + 1) := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk, ← List.cons_getElem_drop_succ (h := hk)]
  have hsum_eq : ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) * H (t k) =
      ∑ k ∈ Finset.range L_hi.length, (V (k + 1) - V k) * H (t k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    dsimp only [V]
    rw [hdrop_cons k hk', List.cons_append]
    change ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) * H (t k) =
      (sieveV ω (L_hi.drop (k + 1) ++ L_tail) - (1 - ω (L_hi.getD k 1)) * sieveV ω (L_hi.drop (k + 1) ++ L_tail)) * H (t k)
    ring
  rw [hsum_eq]
  have hV0_eq : V 0 = sieveV ω (L_hi ++ L_tail) := by simp [V]
  have ht0 : s' ≤ t 0 := by
    have hbd := hhi_bd (L_hi.getD 0 1) (hgetD_mem 0 hm)
    have hlogp : 0 < Real.log (gnorm (L_hi.getD 0 1) : ℝ) :=
      lt_of_lt_of_le hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hbd.1)
    exact div_le_div_of_nonneg_left hlogD.le hlogp (Real.log_le_log (by linarith only [hz₁, hbd.1]) hbd.2)
  have ht_mono : ∀ k, k + 1 < L_hi.length → t k ≤ t (k + 1) := by
    intro k hk
    have hbd1 := hhi_bd (L_hi.getD (k + 1) 1) (hgetD_mem (k + 1) hk)
    have hge : gnorm (L_hi.getD (k + 1) 1) ≤ gnorm (L_hi.getD k 1) := by
      rw [List.getD_eq_getElem L_hi 1 hk, List.getD_eq_getElem L_hi 1 (by omega)]
      exact (List.pairwise_iff_getElem.1 hsort_hi) k (k + 1) (by omega) hk (by omega)
    have hlog1 : 0 < Real.log (gnorm (L_hi.getD (k + 1) 1) : ℝ) :=
      lt_of_lt_of_le hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hbd1.1)
    exact div_le_div_of_nonneg_left hlogD.le hlog1
      (Real.log_le_log (by linarith only [hz₁, hbd1.1]) (by exact_mod_cast hge))
  have hV_bd : ∀ k, k < L_hi.length → V (k + 1) ≤ V 0 * ((t k / s') * (1 + L_M / Real.log z₁)) := by
    intro k hk
    have htake : L_hi = L_hi.take (k + 1) ++ L_hi.drop (k + 1) := (List.take_append_drop (k + 1) L_hi).symm
    have hVsplit : V 0 = sieveV ω (L_hi.take (k + 1)) * V (k + 1) := by
      dsimp only [V]; rw [List.drop_zero]; conv_lhs => rw [htake, List.append_assoc, sieveV_append]
    have htake_sub : (L_hi.take (k + 1)).Sublist L_hi := List.take_sublist _ _
    have hVtake_pos : 0 < sieveV ω (L_hi.take (k + 1)) :=
      sieveV_pos ω _ fun p hp => hω1 p (List.mem_append_left _ (htake_sub.subset hp))
    have hinv_eq : (sieveV ω (L_hi.take (k + 1)))⁻¹ =
        ((L_hi.take (k + 1)).map (fun p => (1 - ω p)⁻¹)).prod := by
      rw [sieveV_eq_prod]
      generalize L_hi.take (k + 1) = Ltmp
      induction Ltmp with
      | nil => simp
      | cons p l ihl => rw [List.map_cons, List.prod_cons, mul_inv, ihl, List.map_cons, List.prod_cons, mul_comm]
    have hbd_k := hhi_bd (L_hi.getD k 1) (hgetD_mem k hk)
    have hlog_pk : 0 < Real.log (gnorm (L_hi.getD k 1) : ℝ) :=
      lt_of_lt_of_le hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hbd_k.1)
    have htake_filt : (L_hi.take (k + 1)).Sublist
        (L_hi.filter (fun p => decide ((gnorm (L_hi.getD k 1) : ℝ) ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z'))) := by
      have hsub_all := htake_sub.filter (fun p => decide ((gnorm (L_hi.getD k 1) : ℝ) ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z'))
      have heq_self : (L_hi.take (k + 1)).filter
          (fun p => decide ((gnorm (L_hi.getD k 1) : ℝ) ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z')) = L_hi.take (k + 1) := by
        rw [List.filter_eq_self]
        intro p hp
        rw [decide_eq_true_eq]
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        have hj_lt : j < k + 1 := by simp only [List.length_take] at hj; omega
        have hj_hi : j < L_hi.length := by omega
        have hget : (L_hi.take (k + 1))[j]'hj = L_hi[j]'hj_hi := List.getElem_take
        rw [hget]
        refine ⟨?_, (hhi_bd L_hi[j] (List.getElem_mem hj_hi)).2⟩
        rw [List.getD_eq_getElem _ _ hk]
        by_cases hjk : j = k
        · subst hjk; exact le_rfl
        · exact_mod_cast (List.pairwise_iff_getElem.1 hsort_hi) j k hj_hi hk (by omega)
      rwa [heq_self] at hsub_all
    have hge1 : ∀ p ∈ L_hi.filter (fun p => decide ((gnorm (L_hi.getD k 1) : ℝ) ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z')),
        1 ≤ (1 - ω p)⁻¹ := fun p hp => by
      have hpL := List.mem_append_left L_tail (List.mem_filter.1 hp).1
      exact (one_le_inv₀ (by linarith only [hω1 p hpL])).2 (by linarith only [hω0 p hpL])
    have hm1 := (list_prod_le_of_sublist htake_filt hge1).trans (hMert_hi (gnorm (L_hi.getD k 1) : ℝ) hbd_k.1 hbd_k.2)
    have htk_s : Real.log z' / Real.log (gnorm (L_hi.getD k 1) : ℝ) = t k / s' := by
      dsimp only [t, s']; field_simp [hlogD.ne', hlogz'.ne', hlog_pk.ne']
    have hLM_le : L_M / Real.log (gnorm (L_hi.getD k 1) : ℝ) ≤ L_M / Real.log z₁ :=
      div_le_div_of_nonneg_left hLM hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hbd_k.1)
    have hinv_bd : (sieveV ω (L_hi.take (k + 1)))⁻¹ ≤ (t k / s') * (1 + L_M / Real.log z₁) := by
      rw [hinv_eq]
      refine hm1.trans ?_
      rw [htk_s]
      exact mul_le_mul_of_nonneg_left (by linarith only [hLM_le]) (by positivity)
    have hV_eq : V (k + 1) = V 0 * (sieveV ω (L_hi.take (k + 1)))⁻¹ := by
      rw [hVsplit, mul_comm (sieveV ω _), mul_assoc, mul_inv_cancel₀ hVtake_pos.ne', mul_one]
    rw [hV_eq]
    exact mul_le_mul_of_nonneg_left hinv_bd (hV0_eq ▸ hV_pos.le)
  have hst := stieltjes_sieve_sum_bound hm V t H s' (L_M / Real.log z₁) hs'_pos (div_nonneg hLM hlogz₁.le)
    (hV0_eq ▸ hV_pos) ht0 ht_mono hH_nn hH_anti hH_cont hV_bd
  rw [hV0_eq] at hst
  refine hst.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
  have ht_last_ge : s' ≤ t (L_hi.length - 1) := by
    have hbd := hhi_bd (L_hi.getD (L_hi.length - 1) 1) (hgetD_mem (L_hi.length - 1) (by omega))
    have hlogp : 0 < Real.log (gnorm (L_hi.getD (L_hi.length - 1) 1) : ℝ) :=
      lt_of_lt_of_le hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hbd.1)
    exact div_le_div_of_nonneg_left hlogD.le hlogp (Real.log_le_log (by linarith only [hz₁, hbd.1]) hbd.2)
  have hint_bd := hB_int (t (L_hi.length - 1)) ht_last_ge
  have hrew : ((1 + L_M / Real.log z₁) / s') * (∫ u in s'..(t (L_hi.length - 1)), H u) =
      (1 + L_M / Real.log z₁) * ((1 / s') * (∫ u in s'..(t (L_hi.length - 1)), H u)) := by ring
  rw [hrew]
  have h1 := mul_le_mul_of_nonneg_left hint_bd (by positivity : 0 ≤ 1 + L_M / Real.log z₁)
  linarith only [h1]

private lemma inv_sieveV_eq_prod (ω : GaussianInt → ℝ) (L : List GaussianInt) :
    (sieveV ω L)⁻¹ = (L.map (fun p => (1 - ω p)⁻¹)).prod := by
  rw [sieveV_eq_prod]
  induction L with
  | nil => simp
  | cons p l ihl =>
    rw [List.map_cons, List.prod_cons, mul_inv, ihl, List.map_cons, List.prod_cons, mul_comm]

/-- Helper: Rankin exponential bound on any list `L'` with all primes `≤ z'` when `z' ≤ exp(√(log D))`. -/
private lemma linear_sieve_rankin_tail (L_M CM u D z' : ℝ) (ω : GaussianInt → ℝ)
    (L' : List GaussianInt)
    (hu_ge100 : 100 ≤ u) (hu_sq : u ^ 2 = Real.log D)
    (hCM_nn : 0 ≤ CM)
    (hu_exp : 2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u)
    (hz' : 2 ≤ z') (hz'1 : z' ≤ Real.exp u) (hD_pos : 0 < D)
    (hLg : ∀ p ∈ L', 2 ≤ gnorm p)
    (hω : ∀ p ∈ L', 0 ≤ ω p ∧ ω p < 1)
    (hL'z : ∀ p ∈ L', (gnorm p : ℝ) ≤ z')
    (htot : (L'.map (fun p => (1 - ω p)⁻¹)).prod ≤ CM * Real.log z') :
    sieveAPlus ω D L' ≤ sieveV ω L' * ((1 / (2000 * u ^ 3)) * Real.exp (-Real.log D / Real.log z')) ∧
    sieveAMinus ω D L' ≤ sieveV ω L' * ((1 / (2000 * u ^ 3)) * Real.exp (-Real.log D / Real.log z')) := by
  have hu_pos : 0 < u := by linarith only [hu_ge100]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogz' : 0 < Real.log z' := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz')
  have hlogz'_le : Real.log z' ≤ u := by
    rw [← Real.log_exp u]; exact Real.log_le_log (by linarith only [hz']) hz'1
  have hs'_ge : u ≤ Real.log D / Real.log z' := by
    rw [le_div_iff₀ hlogz', ← hu_sq]; nlinarith only [hlogz'_le, hu_pos]
  set αR : ℝ := 2 / Real.log z'
  have hαR_nn : 0 ≤ αR := by positivity
  have hrk := sieveAPlus_AMinus_rankin ω z' αR (by linarith only [hz']) hαR_nn L'
    (fun p hp => (hω p hp).1) (fun p hp => (hω p hp).2.le)
    (fun p hp => ⟨by have := hLg p hp; omega, hL'z p hp⟩) D hD_pos
  have hV'_pos : 0 < sieveV ω L' := sieveV_pos ω L' fun p hp => (hω p hp).2
  have hpow_p : ∀ p ∈ L', (gnorm p : ℝ) ^ αR ≤ 8 := by
    intro p hp
    have hgp_pos : (0 : ℝ) < (gnorm p : ℝ) := by
      exact_mod_cast (by have := hLg p hp; omega : 0 < gnorm p)
    have h1 : (gnorm p : ℝ) ^ αR ≤ z' ^ αR := Real.rpow_le_rpow hgp_pos.le (hL'z p hp) hαR_nn
    have h2 : z' ^ αR = Real.exp 2 := by
      rw [Real.rpow_def_of_pos (by linarith only [hz'])]
      dsimp only [αR]; field_simp [hlogz'.ne']
    have h3 : Real.exp 2 ≤ 8 := by
      have he := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]; nlinarith only [he, Real.exp_pos 1]
    linarith only [h1, h2, h3]
  have hprod_8 : (L'.map (fun p => 1 + ω p * (gnorm p : ℝ) ^ αR)).prod ≤
      (L'.map (fun p => 1 + 8 * ω p)).prod := by
    clear hrk htot
    induction L' with
    | nil => simp
    | cons p L'' ih' =>
      simp only [List.map_cons, List.prod_cons]
      have hp0 := (hω p (by simp)).1
      have h1 : 1 + ω p * (gnorm p : ℝ) ^ αR ≤ 1 + 8 * ω p := by
        have := mul_le_mul_of_nonneg_left (hpow_p p (by simp)) hp0; linarith only [this]
      have h2 := ih' (fun q hq => hLg q (by simp [hq])) (fun q hq => hω q (by simp [hq]))
        (fun q hq => hL'z q (by simp [hq]))
        (sieveV_pos ω L'' fun q hq => (hω q (by simp [hq])).2)
        (fun q hq => hpow_p q (by simp [hq]))
      have hnn : 0 ≤ (L''.map (fun q => 1 + ω q * (gnorm q : ℝ) ^ αR)).prod :=
        List.prod_nonneg fun y hy => by
          rcases List.mem_map.1 hy with ⟨q, hq, rfl⟩
          have := mul_nonneg (hω q (by simp [hq])).1 (Real.rpow_nonneg (Nat.cast_nonneg (gnorm q)) αR)
          linarith only [this]
      exact mul_le_mul h1 h2 hnn (by linarith only [hp0])
  have hrat := rankin_prod_div_sieveV_le ω L' (fun p hp => (hω p hp).1) (fun p hp => (hω p hp).2)
  have hmert9 : ((L'.map (fun p => (1 - ω p)⁻¹)).prod) ^ 9 ≤ (CM * u ^ 2) ^ 9 := by
    have h2 : CM * Real.log z' ≤ CM * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hlogz'_le, hu_ge100]) hCM_nn
    have hnn : 0 ≤ (L'.map (fun p => (1 - ω p)⁻¹)).prod := List.prod_nonneg fun y hy => by
      rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩; exact inv_nonneg.2 (by linarith only [(hω p hp).2])
    exact pow_le_pow_left₀ hnn (htot.trans h2) 9
  have hfac_z : (z' ^ 2 / D) ^ αR = Real.exp 4 * Real.exp (-2 * (Real.log D / Real.log z')) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) hD_pos.ne',
      Real.log_pow, ← Real.exp_add]
    congr 1; dsimp only [αR]; push_cast; field_simp [hlogz'.ne']; ring
  have hexp_u : Real.exp 4 * (CM * u ^ 2) ^ 9 * Real.exp (-u) ≤ 1 / (2000 * u ^ 3) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
    have hpow_eq : Real.exp 4 * (CM * u ^ 2) ^ 9 * (2000 * u ^ 3) = 2000 * Real.exp 4 * CM ^ 9 * u ^ 21 := by ring
    rw [hpow_eq]; linarith only [hu_exp]
  have htot_bd : (z' ^ 2 / D) ^ αR * (L'.map (fun p => 1 + ω p * (gnorm p : ℝ) ^ αR)).prod ≤
      sieveV ω L' * ((1 / (2000 * u ^ 3)) * Real.exp (-Real.log D / Real.log z')) := by
    have hprod_le_v : (L'.map (fun p => 1 + ω p * (gnorm p : ℝ) ^ αR)).prod ≤ sieveV ω L' * (CM * u ^ 2) ^ 9 := by
      have := (div_le_iff₀ hV'_pos).1 (hrat.trans hmert9)
      exact hprod_8.trans (by linarith only [this])
    have hexp_split : Real.exp (-2 * (Real.log D / Real.log z')) =
        Real.exp (-(Real.log D / Real.log z')) * Real.exp (-Real.log D / Real.log z') := by
      rw [← Real.exp_add]; ring_nf
    have hexp_s : Real.exp (-(Real.log D / Real.log z')) ≤ Real.exp (-u) :=
      Real.exp_le_exp.2 (by linarith only [hs'_ge])
    calc (z' ^ 2 / D) ^ αR * (L'.map (fun p => 1 + ω p * (gnorm p : ℝ) ^ αR)).prod
        ≤ (Real.exp 4 * Real.exp (-2 * (Real.log D / Real.log z'))) * (sieveV ω L' * (CM * u ^ 2) ^ 9) := by
          rw [hfac_z]; exact mul_le_mul_of_nonneg_left hprod_le_v (by positivity)
      _ = sieveV ω L' * ((Real.exp 4 * (CM * u ^ 2) ^ 9 * Real.exp (-(Real.log D / Real.log z'))) *
            Real.exp (-Real.log D / Real.log z')) := by rw [hexp_split]; ring
      _ ≤ sieveV ω L' * ((Real.exp 4 * (CM * u ^ 2) ^ 9 * Real.exp (-u)) *
            Real.exp (-Real.log D / Real.log z')) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hV'_pos.le
          exact mul_le_mul_of_nonneg_left hexp_s (by positivity)
      _ ≤ sieveV ω L' * ((1 / (2000 * u ^ 3)) * Real.exp (-Real.log D / Real.log z')) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_u (Real.exp_pos _).le) hV'_pos.le
  exact ⟨hrk.1.trans htot_bd, hrk.2.trans htot_bd⟩

/-- Helper: tail bound for `L_tail = L'.filter (gnorm < exp u)` relative to `sieveV ω L'`. -/
private lemma linear_sieve_tail_helper (L_M CM C u D z' : ℝ) (ω : GaussianInt → ℝ)
    (L' : List GaussianInt)
    (hLM : 1 ≤ L_M) (hC1 : 1 ≤ C) (hu_ge100 : 100 ≤ u) (hu_sq : u ^ 2 = Real.log D)
    (hCM_nn : 0 ≤ CM) (hε₁_le : L_M / u ≤ 1 / 20000)
    (hu_exp : 2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u)
    (hinv_u_le : 1 / u ≤ (Real.log D) ^ (-(1 / 10 : ℝ)))
    (hz₁' : Real.exp u < z') (hz'D : z' ≤ D)
    (hLg : ∀ p ∈ L', 2 ≤ gnorm p) (hω : ∀ p ∈ L', 0 ≤ ω p ∧ ω p < 1)
    (hsort' : L'.Pairwise (fun a b => gnorm b ≤ gnorm a))
    (hL'z : ∀ p ∈ L', (gnorm p : ℝ) ≤ z')
    (hMert' : ∀ L'' : List GaussianInt, L''.Sublist L' → ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L''.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁))
    (htot' : ∀ L'' : List GaussianInt, L''.Sublist L' → ∀ z₁ : ℝ, 2 ≤ z₁ → (∀ p ∈ L'', (gnorm p : ℝ) ≤ z₁) →
      (L''.map (fun p => (1 - ω p)⁻¹)).prod ≤ CM * Real.log z₁) :
    let L_tail := L'.filter (fun p => decide ((gnorm p : ℝ) < Real.exp u))
    sieveAPlus ω D L_tail ≤ sieveV ω L' * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) *
        Real.exp (-(Real.log D / Real.log z'))) ∧
    sieveAMinus ω D L_tail ≤ sieveV ω L' * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) *
        Real.exp (-(Real.log D / Real.log z'))) := by
  have hu_pos : 0 < u := by linarith only [hu_ge100]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set z₁ : ℝ := Real.exp u
  have hlogz₁ : Real.log z₁ = u := Real.log_exp u
  have hz₁_ge2 : 2 ≤ z₁ := by
    have := Real.add_one_le_exp u; dsimp only [z₁]; linarith only [this, hu_ge100]
  have hz'2 : 2 ≤ z' := le_trans hz₁_ge2 hz₁'.le
  have hD_pos : 0 < D := by linarith only [hz'2, hz'D]
  have hlogD : 0 < Real.log D := by rw [← hu_sq]; positivity
  have hlogz' : 0 < Real.log z' := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz'2)
  set s' : ℝ := Real.log D / Real.log z'
  have hs'_lt_u : s' < u := by
    dsimp only [s']; rw [div_lt_iff₀ hlogz', ← hu_sq]
    have hlt : u < Real.log z' := by rw [← hlogz₁]; exact Real.log_lt_log (by positivity) hz₁'
    nlinarith only [hlt, hu_pos]
  set L_hi := L'.filter (fun p => decide (z₁ ≤ (gnorm p : ℝ)))
  set L_tail := L'.filter (fun p => decide ((gnorm p : ℝ) < z₁))
  have hsplit : L' = L_hi ++ L_tail := list_eq_filter_append_of_pairwise L' z₁ hsort'
  have hV'_pos : 0 < sieveV ω L' := sieveV_pos ω L' fun p hp => (hω p hp).2
  have htail_sub : L_tail.Sublist L' := List.filter_sublist
  have hhi_sub : L_hi.Sublist L' := List.filter_sublist
  have htail_le : ∀ p ∈ L_tail, (gnorm p : ℝ) ≤ z₁ := fun p hp =>
    (of_decide_eq_true (List.mem_filter.1 hp).2).le
  have hrk := linear_sieve_rankin_tail L_M CM u D z₁ ω L_tail hu_ge100 hu_sq hCM_nn hu_exp
    hz₁_ge2 le_rfl hD_pos (fun p hp => hLg p (htail_sub.subset hp))
    (fun p hp => hω p (htail_sub.subset hp)) htail_le (htot' L_tail htail_sub z₁ hz₁_ge2 htail_le)
  have hVratio : sieveV ω L_tail / sieveV ω L' ≤ 2 * u := by
    have hVeq : sieveV ω L' = sieveV ω L_hi * sieveV ω L_tail := by rw [hsplit, sieveV_append]
    have hVtail_pos : 0 < sieveV ω L_tail := sieveV_pos ω L_tail fun p hp => (hω p (htail_sub.subset hp)).2
    rw [hVeq, mul_comm (sieveV ω L_hi), div_mul_eq_div_div, div_self hVtail_pos.ne', one_div,
      inv_sieveV_eq_prod]
    have hfilt : L_hi.filter (fun p => decide (z₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z')) = L_hi := by
      rw [List.filter_eq_self]
      intro p hp; rw [decide_eq_true_eq]
      exact ⟨of_decide_eq_true (List.mem_filter.1 hp).2, hL'z p (List.mem_filter.1 hp).1⟩
    have hm := hMert' L_hi hhi_sub z₁ z' hz₁_ge2 hz₁'.le
    rw [hfilt, hlogz₁] at hm
    have hlogz'_le : Real.log z' ≤ u ^ 2 := by rw [hu_sq]; exact Real.log_le_log (by linarith only [hz'2]) hz'D
    have hdiv_le : Real.log z' / u ≤ u := by rw [div_le_iff₀ hu_pos]; nlinarith only [hlogz'_le]
    calc (L_hi.map (fun p => (1 - ω p)⁻¹)).prod
        ≤ (Real.log z' / u) * (1 + L_M / u) := hm
      _ ≤ u * 2 := mul_le_mul hdiv_le (by linarith only [hε₁_le]) (by positivity) hu_pos.le
      _ = 2 * u := by ring
  have hVtail_le : sieveV ω L_tail ≤ sieveV ω L' * (2 * u) := by linarith only [(div_le_iff₀ hV'_pos).1 hVratio]
  have hneg_u : -Real.log D / Real.log z₁ = -u := by rw [hlogz₁, ← hu_sq]; field_simp [hu_pos.ne']
  rw [hneg_u] at hrk
  have hbd_step : sieveV ω L_tail * ((1 / (2000 * u ^ 3)) * Real.exp (-u)) ≤
      sieveV ω L' * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-s')) := by
    have hexp_le : Real.exp (-u) ≤ Real.exp (-s') := Real.exp_le_exp.2 (by linarith only [hs'_lt_u])
    have hfac : (2 * u) * (1 / (2000 * u ^ 3)) ≤ (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) := by
      have heq : (2 * u) * (1 / (2000 * u ^ 3)) = (1 / 1000 : ℝ) * (1 / u ^ 2) := by
        field_simp [hu_pos.ne']; ring
      rw [heq]
      have h1 : 1 / u ^ 2 ≤ 1 / u := one_div_le_one_div_of_le hu_pos (by nlinarith only [hu_ge100])
      have h2 : 1 / u ^ 2 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) :=
        (h1.trans hinv_u_le).trans (by
          have := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hlogD.le (-(1 / 10 : ℝ)))
          linarith only [this])
      nlinarith only [h2]
    calc sieveV ω L_tail * ((1 / (2000 * u ^ 3)) * Real.exp (-u))
        ≤ (sieveV ω L' * (2 * u)) * ((1 / (2000 * u ^ 3)) * Real.exp (-s')) :=
          mul_le_mul hVtail_le (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity) (by positivity)
      _ = sieveV ω L' * (((2 * u) * (1 / (2000 * u ^ 3))) * Real.exp (-s')) := by ring
      _ ≤ sieveV ω L' * (((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ))) * Real.exp (-s')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le) hV'_pos.le
  exact ⟨hrk.1.trans hbd_step, hrk.2.trans hbd_step⟩

/-- Core induction step for `A⁺`: gives stronger `0.96` error coefficient whenever `s' ≥ 3` and `p^3 < D`. -/
private lemma linear_sieve_core_plus (L_M CM C u D z' : ℝ) (ω : GaussianInt → ℝ)
    (n : ℕ) (L' : List GaussianInt)
    (hLM : 1 ≤ L_M) (hC1 : 1 ≤ C) (hC_step : 10 ^ 8 * L_M * Real.exp 3 + 1 ≤ C)
    (hu_ge100 : 100 ≤ u) (hu_sq : u ^ 2 = Real.log D) (hCM_nn : 0 ≤ CM)
    (hε₁_le : L_M / u ≤ 1 / 20000)
    (hu_exp : 2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u)
    (hinv_u_le : 1 / u ≤ (Real.log D) ^ (-(1 / 10 : ℝ)))
    (hlen' : L'.length ≤ n + 1) (hz₁' : Real.exp u < z') (hz'D : z' ≤ D)
    (hs'3 : 3 ≤ Real.log D / Real.log z')
    (hLg : ∀ p ∈ L', 2 ≤ gnorm p) (hω : ∀ p ∈ L', 0 ≤ ω p ∧ ω p < 1)
    (hsort' : L'.Pairwise (fun a b => gnorm b ≤ gnorm a))
    (hL'z : ∀ p ∈ L', (gnorm p : ℝ) ≤ z') (hL'3 : ∀ p ∈ L', (gnorm p : ℝ) ^ 3 < D)
    (hMert' : ∀ L'' : List GaussianInt, L''.Sublist L' → ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L''.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁))
    (htot' : ∀ L'' : List GaussianInt, L''.Sublist L' → ∀ z₁ : ℝ, 2 ≤ z₁ → (∀ p ∈ L'', (gnorm p : ℝ) ≤ z₁) →
      (L''.map (fun p => (1 - ω p)⁻¹)).prod ≤ CM * Real.log z₁)
    (ih : ∀ L_k : List GaussianInt, L_k.length ≤ n →
      (∀ p ∈ L_k, 2 ≤ gnorm p) → (∀ p ∈ L_k, 0 ≤ ω p ∧ ω p < 1) →
      L_k.Pairwise (fun a b => gnorm b ≤ gnorm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L_k.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁)) →
      ∀ (D₁ z₁ : ℝ), 2 ≤ z₁ → z₁ ≤ D₁ → (∀ p ∈ L_k, (gnorm p : ℝ) ≤ z₁) →
        sieveAPlus ω D₁ L_k ≤ sieveV ω L_k * (sievePhi (Real.log D₁ / Real.log z₁) +
          C * (Real.log D₁) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D₁ / Real.log z₁)) ∧
        sieveAMinus ω D₁ L_k ≤ sieveV ω L_k * (sievePsi (Real.log D₁ / Real.log z₁) +
          C * (Real.log D₁) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D₁ / Real.log z₁))) :
    sieveAPlus ω D L' ≤ sieveV ω L' * (sievePhi (Real.log D / Real.log z') +
      (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z')) := by
  have hu_pos : 0 < u := by linarith only [hu_ge100]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set z₁ : ℝ := Real.exp u
  have hlogz₁ : Real.log z₁ = u := Real.log_exp u
  have hz₁_ge2 : 2 ≤ z₁ := by
    have := Real.add_one_le_exp u; dsimp only [z₁]; linarith only [this, hu_ge100]
  have hz'2 : 2 ≤ z' := le_trans hz₁_ge2 hz₁'.le
  have hD_pos : 0 < D := by linarith only [hz'2, hz'D]
  have hlogD : 0 < Real.log D := by rw [← hu_sq]; positivity
  have hlogz' : 0 < Real.log z' := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz'2)
  set s' : ℝ := Real.log D / Real.log z'
  have hH'_eq : sieveHPlus s' = Real.exp (-s') := by
    unfold sieveHPlus
    by_cases h : s' ≤ 3
    · rw [if_pos h, le_antisymm h hs'3]; norm_num
    · rw [if_neg h]
  set L_hi := L'.filter (fun p => decide (z₁ ≤ (gnorm p : ℝ)))
  set L_tail := L'.filter (fun p => decide ((gnorm p : ℝ) < z₁))
  have hsplit : L' = L_hi ++ L_tail := list_eq_filter_append_of_pairwise L' z₁ hsort'
  have hV'_pos : 0 < sieveV ω L' := sieveV_pos ω L' fun p hp => (hω p hp).2
  have hhi_sub : L_hi.Sublist L' := List.filter_sublist
  have htail_bd := (linear_sieve_tail_helper L_M CM C u D z' ω L' hLM hC1 hu_ge100 hu_sq hCM_nn
    hε₁_le hu_exp hinv_u_le hz₁' hz'D hLg hω hsort' hL'z hMert' htot').1
  rw [hsplit, sieveAPlus_append_of_lt ω D L_hi L_tail (fun p hp => hL'3 p (List.mem_filter.1 hp).1)]
  have hper_k : ∀ k ∈ Finset.range L_hi.length,
      ω (L_hi.getD k 1) * sieveAMinus ω (D / (gnorm (L_hi.getD k 1) : ℝ)) (L_hi.drop (k + 1) ++ L_tail) ≤
      ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
        sievePsi (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1) +
      (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ)) *
        (ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sieveHMinus (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    set pk := L_hi.getD k 1
    have hpk_hi : pk ∈ L_hi := by dsimp only [pk]; rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
    have hpk_L' : pk ∈ L' := (List.mem_filter.1 hpk_hi).1
    have hpk_ge : z₁ ≤ (gnorm pk : ℝ) := of_decide_eq_true (List.mem_filter.1 hpk_hi).2
    have hpk_le : (gnorm pk : ℝ) ≤ z' := hL'z pk hpk_L'
    have hpk_pos : (0 : ℝ) < (gnorm pk : ℝ) := by linarith only [hz₁_ge2, hpk_ge]
    have hlog_pk : 0 < Real.log (gnorm pk : ℝ) := lt_of_lt_of_le (by rw [hlogz₁]; exact hu_pos)
      (Real.log_le_log (by linarith only [hz₁_ge2]) hpk_ge)
    set L_k := L_hi.drop (k + 1) ++ L_tail
    have hLk_sub : L_k.Sublist L' := by
      rw [hsplit]; exact (List.drop_sublist (k + 1) L_hi).append (List.Sublist.refl L_tail)
    have hLk_len : L_k.length ≤ n := by
      have h1 : L'.length = L_hi.length + L_tail.length := by rw [hsplit, List.length_append]
      have h2 : L_k.length = (L_hi.length - (k + 1)) + L_tail.length := by simp [L_k]
      omega
    have hpk_D : (gnorm pk : ℝ) ≤ D / (gnorm pk : ℝ) := by
      rw [le_div_iff₀ hpk_pos]
      have h3 := hL'3 pk hpk_L'
      have h2 : (2 : ℝ) ≤ (gnorm pk : ℝ) := le_trans hz₁_ge2 hpk_ge
      have hcube : (gnorm pk : ℝ) ^ 3 = (gnorm pk : ℝ) * (gnorm pk : ℝ) ^ 2 := by ring
      nlinarith only [h3, h2, hcube, sq_nonneg (gnorm pk : ℝ)]
    have hLk_le : ∀ q ∈ L_k, (gnorm q : ℝ) ≤ (gnorm pk : ℝ) := by
      intro q hq
      rcases List.mem_append.1 hq with hq_hi | hq_tail
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_hi
        have hj_hi : k + 1 + j < L_hi.length := by simp only [List.length_drop] at hj; omega
        have hget : (L_hi.drop (k + 1))[j]'hj = L_hi[k + 1 + j]'hj_hi := List.getElem_drop
        rw [hget]
        have hpw := (List.pairwise_iff_getElem.1 (hsort'.filter _)) k (k + 1 + j) hk' hj_hi (by omega)
        change (gnorm (L_hi[k + 1 + j]'hj_hi) : ℝ) ≤ (gnorm (L_hi.getD k 1) : ℝ)
        rw [List.getD_eq_getElem _ _ hk']; exact_mod_cast hpw
      · have hlt : (gnorm q : ℝ) < z₁ := of_decide_eq_true (List.mem_filter.1 hq_tail).2
        linarith only [hlt, hpk_ge]
    have hih_k := (ih L_k hLk_len (fun q hq => hLg q (hLk_sub.subset hq))
      (fun q hq => hω q (hLk_sub.subset hq)) (hsort'.sublist hLk_sub)
      (hMert' L_k hLk_sub) (D / (gnorm pk : ℝ)) (gnorm pk : ℝ)
      (le_trans hz₁_ge2 hpk_ge) hpk_D hLk_le).2
    set tk : ℝ := Real.log D / Real.log (gnorm pk : ℝ)
    have htk_ge : 3 ≤ tk := le_trans hs'3 (div_le_div_of_nonneg_left hlogD.le hlog_pk
      (Real.log_le_log (by linarith only [hz₁_ge2, hpk_ge]) hpk_le))
    have hsk_eq : Real.log (D / (gnorm pk : ℝ)) / Real.log (gnorm pk : ℝ) = tk - 1 := by
      rw [Real.log_div hD_pos.ne' hpk_pos.ne', sub_div, div_self hlog_pk.ne']
    have hlogDk_eq : Real.log (D / (gnorm pk : ℝ)) = Real.log D * ((tk - 1) / tk) := by
      rw [Real.log_div hD_pos.ne' hpk_pos.ne']
      dsimp only [tk]; field_simp [hlogD.ne', hlog_pk.ne']
    have hrpow_k : (Real.log (D / (gnorm pk : ℝ))) ^ (-(1 / 10 : ℝ)) ≤
        (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ) := by
      rw [hlogDk_eq, Real.mul_rpow hlogD.le (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])),
        Real.rpow_neg (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])),
        ← Real.inv_rpow (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])), inv_div]
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])) ?_ (by norm_num))
        (Real.rpow_nonneg hlogD.le _)
      rw [div_le_iff₀ (by linarith only [htk_ge])]; linarith only [htk_ge]
    rw [hsk_eq] at hih_k
    have hV_k_nn : 0 ≤ sieveV ω L_k := (sieveV_pos ω L_k fun q hq => (hω q (hLk_sub.subset hq)).2).le
    have hωpk_nn : 0 ≤ ω pk := (hω pk hpk_L').1
    have hstep1 := mul_le_mul_of_nonneg_left hih_k hωpk_nn
    have hstep2 : ω pk * (sieveV ω L_k * (sievePsi (tk - 1) + C * (Real.log (D / (gnorm pk : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHMinus (tk - 1))) ≤
        ω pk * sieveV ω L_k * sievePsi (tk - 1) +
        (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ)) * (ω pk * sieveV ω L_k * sieveHMinus (tk - 1)) := by
      have hm1 : C * (Real.log (D / (gnorm pk : ℝ))) ^ (-(1 / 10 : ℝ)) ≤
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrpow_k (by linarith only [hC1] : 0 ≤ C)
        linarith only [this]
      have hm2 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (mul_nonneg hωpk_nn hV_k_nn) (sieveHMinus_pos (tk - 1)).le)
      rw [show ω pk * (sieveV ω L_k * (sievePsi (tk - 1) + C * (Real.log (D / (gnorm pk : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHMinus (tk - 1))) =
          ω pk * sieveV ω L_k * sievePsi (tk - 1) +
          (C * (Real.log (D / (gnorm pk : ℝ))) ^ (-(1 / 10 : ℝ))) * (ω pk * sieveV ω L_k * sieveHMinus (tk - 1)) by ring]
      linarith only [hm2]
    exact hstep1.trans hstep2
  have hsum_le : ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveAMinus ω (D / (gnorm (L_hi.getD k 1) : ℝ)) (L_hi.drop (k + 1) ++ L_tail) ≤
      (∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sievePsi (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1)) +
      (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ)) *
        ∑ k ∈ Finset.range L_hi.length,
          ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
            sieveHMinus (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hper_k
  have hMert_hi : ∀ w₁ : ℝ, z₁ ≤ w₁ → w₁ ≤ z' →
      ((L_hi.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z'))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z' / Real.log w₁) * (1 + L_M / Real.log w₁) :=
    fun w₁ hw₁ hz₁w => hMert' L_hi hhi_sub w₁ z' (le_trans hz₁_ge2 hw₁) hz₁w
  have hst1 := sieve_stieltjes_step ω L_hi L_tail L_M D z₁ z' (by linarith only [hLM]) hz₁_ge2 hz₁'.le hz'D
    (fun p hp => (hω p (hsplit ▸ hp)).1) (fun p hp => (hω p (hsplit ▸ hp)).2)
    (hsort'.filter _) (fun p hp => ⟨of_decide_eq_true (List.mem_filter.1 hp).2, hL'z p (List.mem_filter.1 hp).1⟩)
    hMert_hi (fun t => sievePsi (t - 1))
    (fun t ht => sievePsi_nonneg (by linarith only [ht, hs'3]))
    (fun x hx y hy hxy => sievePsi_antitone
      (Set.mem_Ici.2 (by linarith only [show s' ≤ x from hx, hs'3]))
      (Set.mem_Ici.2 (by linarith only [show s' ≤ y from hy, hs'3])) (by linarith only [hxy]))
    (continuousOn_const.sub (sievef_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => show 1 ≤ t - 1 by linarith only [show s' ≤ t from ht, hs'3]))
    (sievePhi s') (fun M hM => by
      have := integral_sievePsi_le (by linarith only [hs'3]) hM
      rw [one_div, inv_mul_le_iff₀ (by linarith only [hs'3])]; linarith only [this])
  have hst2 := sieve_stieltjes_step ω L_hi L_tail L_M D z₁ z' (by linarith only [hLM]) hz₁_ge2 hz₁'.le hz'D
    (fun p hp => (hω p (hsplit ▸ hp)).1) (fun p hp => (hω p (hsplit ▸ hp)).2)
    (hsort'.filter _) (fun p hp => ⟨of_decide_eq_true (List.mem_filter.1 hp).2, hL'z p (List.mem_filter.1 hp).1⟩)
    hMert_hi (fun t => sieveHMinus (t - 1))
    (fun _ _ => (sieveHMinus_pos _).le)
    (fun x hx y hy hxy => sieveHMinus_antitone
      (Set.mem_Ici.2 (by linarith only [show s' ≤ x from hx, hs'3]))
      (Set.mem_Ici.2 (by linarith only [show s' ≤ y from hy, hs'3])) (by linarith only [hxy]))
    (sieveHMinus_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => show 1 ≤ t - 1 by linarith only [show s' ≤ t from ht, hs'3])
    ((Real.exp 1 / 3) * sieveHPlus s') (fun M hM => integral_sieveHMinus_le hs'3 hM)
  rw [← hsplit, hlogz₁] at hst1 hst2
  have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have herr_psi : (L_M / u) * (sievePhi s' + sievePsi (s' - 1)) ≤
      (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-s') := by
    have h1 := (sievePhi_sievePsi_le_exp (by linarith only [hs'3] : 1 ≤ s')).1
    have h2 := (sievePhi_sievePsi_le_exp (by linarith only [hs'3] : 1 ≤ s' - 1)).2
    have hexp1 : Real.exp (-(s' - 1)) = Real.exp 1 * Real.exp (-s') := by rw [← Real.exp_add]; ring_nf
    have hsum_ps : sievePhi s' + sievePsi (s' - 1) ≤ 20000 * Real.exp (-s') := by
      rw [hexp1] at h2; nlinarith only [h1, h2, he_lt, Real.exp_pos (-s')]
    have hLM_C : 20000 * L_M ≤ (1 / 1000 : ℝ) * C := by
      have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
      nlinarith only [hC_step, he3, hLM]
    calc (L_M / u) * (sievePhi s' + sievePsi (s' - 1))
        ≤ (L_M / u) * (20000 * Real.exp (-s')) := mul_le_mul_of_nonneg_left hsum_ps (by positivity)
      _ = (20000 * L_M) * (1 / u) * Real.exp (-s') := by ring
      _ ≤ ((1 / 1000 : ℝ) * C) * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-s') :=
          mul_le_mul_of_nonneg_right (mul_le_mul hLM_C hinv_u_le (by positivity) (by positivity)) (Real.exp_pos _).le
  have herr_H : (3 / 2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * ((Real.exp 1 / 3) * sieveHPlus s') +
      (L_M / u) * sieveHMinus (s' - 1)) ≤ (955 / 1000 : ℝ) * sieveHPlus s' := by
    have hr3 := rpow_three_halves_le
    have hr3_nn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 / 10 : ℝ) := by positivity
    have hHm : sieveHMinus (s' - 1) = Real.exp 1 * sieveHPlus s' := by
      rw [hH'_eq]; unfold sieveHMinus; rw [← Real.exp_add]; ring_nf
    rw [hHm]
    have hbr : (1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1 ≤ 91 / 100 := by
      nlinarith only [hε₁_le, he_lt, Real.exp_pos (1 : ℝ)]
    have hmul_H : (1 + L_M / u) * ((Real.exp 1 / 3) * sieveHPlus s') + (L_M / u) * (Real.exp 1 * sieveHPlus s') =
        ((1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1) * sieveHPlus s' := by ring
    rw [hmul_H]
    have hprod : (3 / 2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1) ≤ 955 / 1000 := by
      nlinarith only [hr3, hr3_nn, hbr, (by positivity : 0 ≤ (1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1)]
    calc (3 / 2 : ℝ) ^ (1 / 10 : ℝ) * (((1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1) * sieveHPlus s')
        = ((3 / 2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * (Real.exp 1 / 3) + (L_M / u) * Real.exp 1)) * sieveHPlus s' := by ring
      _ ≤ (955 / 1000 : ℝ) * sieveHPlus s' := mul_le_mul_of_nonneg_right hprod (sieveHPlus_pos (by linarith only [hs'3])).le
  have hst1' : ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sievePsi (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1) ≤
      sieveV ω L' * (sievePhi s' + (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') := by
    refine hst1.trans (mul_le_mul_of_nonneg_left ?_ hV'_pos.le)
    rw [hH'_eq]; linarith only [herr_psi]
  have hst2' : (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ)) *
      ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sieveHMinus (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1) ≤
      sieveV ω L' * ((955 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') := by
    have h1 := mul_le_mul_of_nonneg_left hst2 (by positivity : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ))
    have h2 : (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 10 : ℝ)) *
        (sieveV ω L' * ((1 + L_M / u) * ((Real.exp 1 / 3) * sieveHPlus s') + (L_M / u) * sieveHMinus (s' - 1))) =
        sieveV ω L' * (C * (Real.log D) ^ (-(1 / 10 : ℝ)) *
          ((3 / 2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * ((Real.exp 1 / 3) * sieveHPlus s') +
            (L_M / u) * sieveHMinus (s' - 1)))) := by ring
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hV'_pos.le)
    have h3 := mul_le_mul_of_nonneg_left herr_H (by positivity : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)))
    linarith only [h3]
  have htail_bd' : sieveAPlus ω D L_tail ≤
      sieveV ω L' * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') := by
    rwa [hH'_eq]
  have hcomb : sieveV ω L' * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') +
      (sieveV ω L' * (sievePhi s' + (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') +
        sieveV ω L' * ((955 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s')) ≤
      sieveV ω L' * (sievePhi s' + (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') := by
    have hnn : 0 ≤ sieveV ω L' * (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s') :=
      mul_nonneg hV'_pos.le (mul_nonneg (by positivity) (sieveHPlus_pos (by linarith only [hs'3])).le)
    linarith only [hnn]
  rw [← hsplit]
  change _ ≤ sieveV ω L' * (sievePhi s' + (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s')
  linarith only [htail_bd', hsum_le, hst1', hst2', hcomb]

/-- Core induction step for `A⁻`: whenever `s' ≥ 2` and `p^2 < D`. -/
private lemma linear_sieve_core_minus (L_M CM C u D z' : ℝ) (ω : GaussianInt → ℝ)
    (n : ℕ) (L : List GaussianInt)
    (hLM : 1 ≤ L_M) (hC1 : 1 ≤ C) (hC_step : 10 ^ 8 * L_M * Real.exp 3 + 1 ≤ C)
    (hu_ge100 : 100 ≤ u) (hu_sq : u ^ 2 = Real.log D) (hCM_nn : 0 ≤ CM)
    (hε₁_le : L_M / u ≤ 1 / 20000)
    (hu_exp : 2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u)
    (hinv_u_le : 1 / u ≤ (Real.log D) ^ (-(1 / 10 : ℝ)))
    (hlen : L.length ≤ n + 1) (hz₁' : Real.exp u < z') (hz'D : z' ≤ D)
    (hs'2 : 2 ≤ Real.log D / Real.log z')
    (hLg : ∀ p ∈ L, 2 ≤ gnorm p) (hω : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1)
    (hsort : L.Pairwise (fun a b => gnorm b ≤ gnorm a))
    (hLz' : ∀ p ∈ L, (gnorm p : ℝ) ≤ z') (hL2 : ∀ p ∈ L, (gnorm p : ℝ) ^ 2 < D)
    (hMert_sub : ∀ L'' : List GaussianInt, L''.Sublist L → ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L''.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁))
    (htot_mert : ∀ L'' : List GaussianInt, L''.Sublist L → ∀ z₁ : ℝ, 2 ≤ z₁ → (∀ p ∈ L'', (gnorm p : ℝ) ≤ z₁) →
      (L''.map (fun p => (1 - ω p)⁻¹)).prod ≤ CM * Real.log z₁)
    (ih : ∀ L_k : List GaussianInt, L_k.length ≤ n →
      (∀ p ∈ L_k, 2 ≤ gnorm p) → (∀ p ∈ L_k, 0 ≤ ω p ∧ ω p < 1) →
      L_k.Pairwise (fun a b => gnorm b ≤ gnorm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L_k.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁)) →
      ∀ (D₁ z₁ : ℝ), 2 ≤ z₁ → z₁ ≤ D₁ → (∀ p ∈ L_k, (gnorm p : ℝ) ≤ z₁) →
        sieveAPlus ω D₁ L_k ≤ sieveV ω L_k * (sievePhi (Real.log D₁ / Real.log z₁) +
          C * (Real.log D₁) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D₁ / Real.log z₁)) ∧
        sieveAMinus ω D₁ L_k ≤ sieveV ω L_k * (sievePsi (Real.log D₁ / Real.log z₁) +
          C * (Real.log D₁) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D₁ / Real.log z₁))) :
    sieveAMinus ω D L ≤ sieveV ω L * (sievePsi (Real.log D / Real.log z') +
      C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z')) := by
  have hu_pos : 0 < u := by linarith only [hu_ge100]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set z₁ : ℝ := Real.exp u
  have hlogz₁ : Real.log z₁ = u := Real.log_exp u
  have hz₁_ge2 : 2 ≤ z₁ := by
    have := Real.add_one_le_exp u; dsimp only [z₁]; linarith only [this, hu_ge100]
  have hz'2 : 2 ≤ z' := le_trans hz₁_ge2 hz₁'.le
  have hD_pos : 0 < D := by linarith only [hz'2, hz'D]
  have hlogD : 0 < Real.log D := by rw [← hu_sq]; positivity
  have hlogz' : 0 < Real.log z' := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz'2)
  have hV_pos : 0 < sieveV ω L := sieveV_pos ω L fun p hp => (hω p hp).2
  set s' : ℝ := Real.log D / Real.log z'
  set L_hi := L.filter (fun p => decide (z₁ ≤ (gnorm p : ℝ)))
  set L_tail := L.filter (fun p => decide ((gnorm p : ℝ) < z₁))
  have hsplit : L = L_hi ++ L_tail := list_eq_filter_append_of_pairwise L z₁ hsort
  have hhi_sub : L_hi.Sublist L := List.filter_sublist
  have htail_bd := (linear_sieve_tail_helper L_M CM C u D z' ω L hLM hC1 hu_ge100 hu_sq hCM_nn
    hε₁_le hu_exp hinv_u_le hz₁' hz'D hLg hω hsort hLz' hMert_sub htot_mert).2
  rw [hsplit, sieveAMinus_append_of_lt ω D L_hi L_tail (fun p hp => hL2 p (List.mem_filter.1 hp).1)]
  have hper_k : ∀ k ∈ Finset.range L_hi.length,
      ω (L_hi.getD k 1) * sieveAPlus ω (D / (gnorm (L_hi.getD k 1) : ℝ)) (L_hi.drop (k + 1) ++ L_tail) ≤
      ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
        sievePhi (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1) +
      (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ)) *
        (ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sieveHPlus (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    set pk := L_hi.getD k 1
    have hpk_hi : pk ∈ L_hi := by dsimp only [pk]; rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
    have hpk_L : pk ∈ L := (List.mem_filter.1 hpk_hi).1
    have hpk_ge : z₁ ≤ (gnorm pk : ℝ) := of_decide_eq_true (List.mem_filter.1 hpk_hi).2
    have hpk_le : (gnorm pk : ℝ) ≤ z' := hLz' pk hpk_L
    have hpk_pos : (0 : ℝ) < (gnorm pk : ℝ) := by linarith only [hz₁_ge2, hpk_ge]
    have hlog_pk : 0 < Real.log (gnorm pk : ℝ) := lt_of_lt_of_le (by rw [hlogz₁]; exact hu_pos)
      (Real.log_le_log (by linarith only [hz₁_ge2]) hpk_ge)
    set L_k := L_hi.drop (k + 1) ++ L_tail
    have hLk_sub : L_k.Sublist L := by
      rw [hsplit]; exact (List.drop_sublist (k + 1) L_hi).append (List.Sublist.refl L_tail)
    have hLk_len : L_k.length ≤ n := by
      have h1 : L.length = L_hi.length + L_tail.length := by rw [hsplit, List.length_append]
      have h2 : L_k.length = (L_hi.length - (k + 1)) + L_tail.length := by simp [L_k]
      omega
    have hpk_D : (gnorm pk : ℝ) ≤ D / (gnorm pk : ℝ) := by
      rw [le_div_iff₀ hpk_pos]; have h2 := hL2 pk hpk_L; nlinarith only [h2]
    have hLk_le : ∀ q ∈ L_k, (gnorm q : ℝ) ≤ (gnorm pk : ℝ) := by
      intro q hq
      rcases List.mem_append.1 hq with hq_hi | hq_tail
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_hi
        have hj_hi : k + 1 + j < L_hi.length := by simp only [List.length_drop] at hj; omega
        have hget : (L_hi.drop (k + 1))[j]'hj = L_hi[k + 1 + j]'hj_hi := List.getElem_drop
        rw [hget]
        have hpw := (List.pairwise_iff_getElem.1 (hsort.filter _)) k (k + 1 + j) hk' hj_hi (by omega)
        change (gnorm (L_hi[k + 1 + j]'hj_hi) : ℝ) ≤ (gnorm (L_hi.getD k 1) : ℝ)
        rw [List.getD_eq_getElem _ _ hk']; exact_mod_cast hpw
      · have hlt : (gnorm q : ℝ) < z₁ := of_decide_eq_true (List.mem_filter.1 hq_tail).2
        linarith only [hlt, hpk_ge]
    have hih_k := (ih L_k hLk_len (fun q hq => hLg q (hLk_sub.subset hq))
      (fun q hq => hω q (hLk_sub.subset hq)) (hsort.sublist hLk_sub)
      (hMert_sub L_k hLk_sub) (D / (gnorm pk : ℝ)) (gnorm pk : ℝ)
      (le_trans hz₁_ge2 hpk_ge) hpk_D hLk_le).1
    set tk : ℝ := Real.log D / Real.log (gnorm pk : ℝ)
    have htk_ge : 2 ≤ tk := le_trans hs'2 (div_le_div_of_nonneg_left hlogD.le hlog_pk
      (Real.log_le_log (by linarith only [hz₁_ge2, hpk_ge]) hpk_le))
    have hsk_eq : Real.log (D / (gnorm pk : ℝ)) / Real.log (gnorm pk : ℝ) = tk - 1 := by
      rw [Real.log_div hD_pos.ne' hpk_pos.ne', sub_div, div_self hlog_pk.ne']
    have hlogDk_eq : Real.log (D / (gnorm pk : ℝ)) = Real.log D * ((tk - 1) / tk) := by
      rw [Real.log_div hD_pos.ne' hpk_pos.ne']
      dsimp only [tk]; field_simp [hlogD.ne', hlog_pk.ne']
    have hrpow_k : (Real.log (D / (gnorm pk : ℝ))) ^ (-(1 / 10 : ℝ)) ≤
        (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ) := by
      rw [hlogDk_eq, Real.mul_rpow hlogD.le (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])),
        Real.rpow_neg (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])),
        ← Real.inv_rpow (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])), inv_div]
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (by linarith only [htk_ge]) (by linarith only [htk_ge])) ?_ (by norm_num))
        (Real.rpow_nonneg hlogD.le _)
      rw [div_le_iff₀ (by linarith only [htk_ge])]; linarith only [htk_ge]
    rw [hsk_eq] at hih_k
    have hV_k_nn : 0 ≤ sieveV ω L_k := (sieveV_pos ω L_k fun q hq => (hω q (hLk_sub.subset hq)).2).le
    have hωpk_nn : 0 ≤ ω pk := (hω pk hpk_L).1
    have hstep1 := mul_le_mul_of_nonneg_left hih_k hωpk_nn
    have hstep2 : ω pk * (sieveV ω L_k * (sievePhi (tk - 1) + C * (Real.log (D / (gnorm pk : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHPlus (tk - 1))) ≤
        ω pk * sieveV ω L_k * sievePhi (tk - 1) +
        (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ)) * (ω pk * sieveV ω L_k * sieveHPlus (tk - 1)) := by
      have hm1 : C * (Real.log (D / (gnorm pk : ℝ))) ^ (-(1 / 10 : ℝ)) ≤
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrpow_k (by linarith only [hC1] : 0 ≤ C)
        linarith only [this]
      have hm2 := mul_le_mul_of_nonneg_right hm1
        (mul_nonneg (mul_nonneg hωpk_nn hV_k_nn) (sieveHPlus_pos (show (1 : ℝ) ≤ tk - 1 by linarith only [htk_ge])).le)
      rw [show ω pk * (sieveV ω L_k * (sievePhi (tk - 1) + C * (Real.log (D / (gnorm pk : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHPlus (tk - 1))) =
          ω pk * sieveV ω L_k * sievePhi (tk - 1) +
          (C * (Real.log (D / (gnorm pk : ℝ))) ^ (-(1 / 10 : ℝ))) * (ω pk * sieveV ω L_k * sieveHPlus (tk - 1)) by ring]
      linarith only [hm2]
    exact hstep1.trans hstep2
  have hsum_le : ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveAPlus ω (D / (gnorm (L_hi.getD k 1) : ℝ)) (L_hi.drop (k + 1) ++ L_tail) ≤
      (∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sievePhi (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1)) +
      (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ)) *
        ∑ k ∈ Finset.range L_hi.length,
          ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
            sieveHPlus (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hper_k
  have hMert_hi : ∀ w₁ : ℝ, z₁ ≤ w₁ → w₁ ≤ z' →
      ((L_hi.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z'))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z' / Real.log w₁) * (1 + L_M / Real.log w₁) :=
    fun w₁ hw₁ hz₁w => hMert_sub L_hi hhi_sub w₁ z' (le_trans hz₁_ge2 hw₁) hz₁w
  have hst1 := sieve_stieltjes_step ω L_hi L_tail L_M D z₁ z' (by linarith only [hLM]) hz₁_ge2 hz₁'.le hz'D
    (fun p hp => (hω p (hsplit ▸ hp)).1) (fun p hp => (hω p (hsplit ▸ hp)).2)
    (hsort.filter _) (fun p hp => ⟨of_decide_eq_true (List.mem_filter.1 hp).2, hLz' p (List.mem_filter.1 hp).1⟩)
    hMert_hi (fun t => sievePhi (t - 1))
    (fun t ht => sievePhi_nonneg (by linarith only [ht, hs'2]))
    (fun x hx y hy hxy => sievePhi_antitone
      (Set.mem_Ici.2 (by linarith only [show s' ≤ x from hx, hs'2]))
      (Set.mem_Ici.2 (by linarith only [show s' ≤ y from hy, hs'2])) (by linarith only [hxy]))
    ((sieveF_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => show 1 ≤ t - 1 by linarith only [show s' ≤ t from ht, hs'2]).sub continuousOn_const)
    (sievePsi s') (fun M hM => by
      have := integral_sievePhi_le hs'2 hM
      rw [one_div, inv_mul_le_iff₀ (by linarith only [hs'2])]; linarith only [this])
  have hst2 := sieve_stieltjes_step ω L_hi L_tail L_M D z₁ z' (by linarith only [hLM]) hz₁_ge2 hz₁'.le hz'D
    (fun p hp => (hω p (hsplit ▸ hp)).1) (fun p hp => (hω p (hsplit ▸ hp)).2)
    (hsort.filter _) (fun p hp => ⟨of_decide_eq_true (List.mem_filter.1 hp).2, hLz' p (List.mem_filter.1 hp).1⟩)
    hMert_hi (fun t => sieveHPlus (t - 1))
    (fun t ht => (sieveHPlus_pos (by linarith only [ht, hs'2])).le)
    (fun x hx y hy hxy => sieveHPlus_antitone
      (Set.mem_Ici.2 (by linarith only [show s' ≤ x from hx, hs'2]))
      (Set.mem_Ici.2 (by linarith only [show s' ≤ y from hy, hs'2])) (by linarith only [hxy]))
    (sieveHPlus_continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => show 1 ≤ t - 1 by linarith only [show s' ≤ t from ht, hs'2])
    ((81 / 100 : ℝ) * sieveHMinus s') (fun M hM => integral_sieveHPlus_le hs'2 hM)
  rw [← hsplit, hlogz₁] at hst1 hst2
  have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have herr_phi : (L_M / u) * (sievePsi s' + sievePhi (s' - 1)) ≤
      (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-s') := by
    have h1 := (sievePhi_sievePsi_le_exp (by linarith only [hs'2] : 1 ≤ s')).2
    have h2 := (sievePhi_sievePsi_le_exp (by linarith only [hs'2] : 1 ≤ s' - 1)).1
    have hexp1 : Real.exp (-(s' - 1)) = Real.exp 1 * Real.exp (-s') := by rw [← Real.exp_add]; ring_nf
    have hsum_ps : sievePsi s' + sievePhi (s' - 1) ≤ 20000 * Real.exp (-s') := by
      rw [hexp1] at h2; nlinarith only [h1, h2, he_lt, Real.exp_pos (-s')]
    have hLM_C : 20000 * L_M ≤ (1 / 1000 : ℝ) * C := by
      have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
      nlinarith only [hC_step, he3, hLM]
    calc (L_M / u) * (sievePsi s' + sievePhi (s' - 1))
        ≤ (L_M / u) * (20000 * Real.exp (-s')) := mul_le_mul_of_nonneg_left hsum_ps (by positivity)
      _ = (20000 * L_M) * (1 / u) * Real.exp (-s') := by ring
      _ ≤ ((1 / 1000 : ℝ) * C) * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-s') :=
          mul_le_mul_of_nonneg_right (mul_le_mul hLM_C hinv_u_le (by positivity) (by positivity)) (Real.exp_pos _).le
  have hHp_le : sieveHPlus (s' - 1) ≤ 9 * sieveHMinus s' := by
    unfold sieveHPlus sieveHMinus
    by_cases hs4 : s' - 1 ≤ 3
    · rw [if_pos hs4]
      have hdiv : 3 / (s' - 1) ≤ 3 := div_le_self (by norm_num) (by linarith only [hs'2])
      have hexp3 : Real.exp (-3) ≤ 3 * Real.exp (-s') := by
        have h1 : Real.exp (-3) = Real.exp (s' - 3) * Real.exp (-s') := by rw [← Real.exp_add]; ring_nf
        have h2 : Real.exp (s' - 3) ≤ 3 :=
          (show Real.exp (s' - 3) ≤ Real.exp 1 from Real.exp_le_exp.2 (by linarith only [hs4])).trans
            (by linarith only [he_lt])
        rw [h1]; nlinarith only [h2, Real.exp_pos (-s')]
      nlinarith only [hdiv, hexp3, Real.exp_pos (-3 : ℝ)]
    · rw [if_neg hs4]
      have h1 : Real.exp (-(s' - 1)) = Real.exp 1 * Real.exp (-s') := by rw [← Real.exp_add]; ring_nf
      rw [h1]; nlinarith only [he_lt, Real.exp_pos (-s')]
  have herr_H : (2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * ((81 / 100 : ℝ) * sieveHMinus s') +
      (L_M / u) * sieveHPlus (s' - 1)) ≤ (9 / 10 : ℝ) * sieveHMinus s' := by
    have hr2 := rpow_two_le
    have hstep1 : (1 + L_M / u) * ((81 / 100 : ℝ) * sieveHMinus s') + (L_M / u) * sieveHPlus (s' - 1) ≤
        (82 / 100 : ℝ) * sieveHMinus s' := by
      have h1 := mul_le_mul_of_nonneg_left hHp_le (by positivity : 0 ≤ L_M / u)
      nlinarith only [h1, hε₁_le, sieveHMinus_pos s']
    have hnn1 : 0 ≤ (1 + L_M / u) * ((81 / 100 : ℝ) * sieveHMinus s') :=
      mul_nonneg (by positivity) (mul_nonneg (by norm_num) (sieveHMinus_pos s').le)
    have hnn2 : 0 ≤ (L_M / u) * sieveHPlus (s' - 1) :=
      mul_nonneg (by positivity) (sieveHPlus_pos (by linarith only [hs'2])).le
    have hmul := mul_le_mul hr2 hstep1 (by linarith only [hnn1, hnn2]) (by norm_num)
    nlinarith only [hmul, sieveHMinus_pos s']
  have hst1' : ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sievePhi (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1) ≤
      sieveV ω L * (sievePsi s' + (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') := by
    refine hst1.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
    unfold sieveHMinus; linarith only [herr_phi]
  have hst2' : (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ)) *
      ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          sieveHPlus (Real.log D / Real.log (gnorm (L_hi.getD k 1) : ℝ) - 1) ≤
      sieveV ω L * ((9 / 10 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') := by
    have h1 := mul_le_mul_of_nonneg_left hst2 (by positivity : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ))
    have h2 : (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ)) *
        (sieveV ω L * ((1 + L_M / u) * ((81 / 100 : ℝ) * sieveHMinus s') + (L_M / u) * sieveHPlus (s' - 1))) =
        sieveV ω L * (C * (Real.log D) ^ (-(1 / 10 : ℝ)) *
          ((2 : ℝ) ^ (1 / 10 : ℝ) * ((1 + L_M / u) * ((81 / 100 : ℝ) * sieveHMinus s') +
            (L_M / u) * sieveHPlus (s' - 1)))) := by ring
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
    have h3 := mul_le_mul_of_nonneg_left herr_H (by positivity : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)))
    linarith only [h3]
  have hcomb : sieveV ω L * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') +
      (sieveV ω L * (sievePsi s' + (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') +
        sieveV ω L * ((9 / 10 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s')) ≤
      sieveV ω L * (sievePsi s' + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') := by
    have hnn : 0 ≤ sieveV ω L * (C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s') :=
      mul_nonneg hV_pos.le (mul_nonneg (by positivity) (sieveHMinus_pos _).le)
    linarith only [hnn]
  rw [← hsplit]
  change _ ≤ sieveV ω L * (sievePsi s' + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s')
  unfold sieveHMinus at hst1' hst2' hcomb ⊢
  linarith only [htail_bd, hsum_le, hst1', hst2', hcomb]

/-- Main Rosser–Iwaniec linear sieve induction under one-sided Mertens bound `Ω₂(1, L_M)`. -/
theorem linear_sieve_main_bounds (L_M : ℝ) (hLM : 1 ≤ L_M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ω : GaussianInt → ℝ) (L : List GaussianInt),
      (∀ p ∈ L, 2 ≤ gnorm p) →
      (∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1) →
      L.Pairwise (fun a b => gnorm b ≤ gnorm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁)) →
      ∀ (D z : ℝ), 2 ≤ z → z ≤ D → (∀ p ∈ L, (gnorm p : ℝ) ≤ z) →
        sieveAPlus ω D L ≤ sieveV ω L * (sievePhi (Real.log D / Real.log z) +
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z)) ∧
        sieveAMinus ω D L ≤ sieveV ω L * (sievePsi (Real.log D / Real.log z) +
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z)) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let CM : ℝ := (1 + L_M / Real.log 2) / Real.log 2
  have hCM : 1 ≤ CM := by
    dsimp only [CM]
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    rw [one_le_div hlog2]; linarith only [hlog2_le1, (by positivity : 0 ≤ L_M / Real.log 2)]
  have hev_exp : ∀ᶠ u : ℝ in atTop,
      2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 21
    have hpos : (0 : ℝ) < (2000 * Real.exp 4 * CM ^ 9)⁻¹ := by positivity
    have h2 := h1.eventually (gt_mem_nhds hpos)
    filter_upwards [h2, eventually_ge_atTop (1 : ℝ)] with u hu _
    have hu_lt : u ^ 21 * Real.exp (-u) < (2000 * Real.exp 4 * CM ^ 9)⁻¹ := hu
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos u)] at hu_lt
    have hmul := mul_le_mul_of_nonneg_left hu_lt.le (by positivity : 0 ≤ 2000 * Real.exp 4 * CM ^ 9)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
    linarith only [hmul]
  rw [Filter.eventually_atTop] at hev_exp
  obtain ⟨u1, hu1⟩ := hev_exp
  let u0 : ℝ := max (max u1 100) (20000 * L_M)
  have hu0_ge100 : 100 ≤ u0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hu0_LM : 20000 * L_M ≤ u0 := le_max_right _ _
  let D0 : ℝ := Real.exp (u0 ^ 2)
  have hlogD0 : Real.log D0 = u0 ^ 2 := Real.log_exp _
  have hlogD0_pos : 0 < Real.log D0 := by rw [hlogD0]; positivity
  have hD0_ge2 : 2 ≤ D0 := by
    have h2 : (2 : ℝ) ≤ u0 ^ 2 := by nlinarith only [hu0_ge100]
    have h1 := Real.add_one_le_exp (u0 ^ 2)
    dsimp only [D0]; linarith only [h1, h2]
  let S0 : ℝ := Real.log D0 / Real.log 2
  have hS0_pos : 0 < S0 := div_pos hlogD0_pos hlog2
  let M0 : ℝ := (CM * Real.log D0) ^ 2
  let C_base : ℝ := M0 * (Real.log D0) ^ (1 / 10 : ℝ) * Real.exp (max S0 3) + 1
  let C_step : ℝ := 10 ^ 8 * L_M * Real.exp 3 + 1
  let C : ℝ := max C_base C_step
  have hC1 : 1 ≤ C := le_trans (by dsimp only [C_step]; linarith only [(by positivity : 0 ≤ 10 ^ 8 * L_M * Real.exp 3)]) (le_max_right _ _)
  have hC_step : 10 ^ 8 * L_M * Real.exp 3 + 1 ≤ C := le_max_right _ _
  refine ⟨C, hC1, ?_⟩
  intro ω L
  suffices hstrong : ∀ n : ℕ, ∀ L : List GaussianInt, L.length ≤ n →
      (∀ p ∈ L, 2 ≤ gnorm p) →
      (∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1) →
      L.Pairwise (fun a b => gnorm b ≤ gnorm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁)) →
      ∀ (D z : ℝ), 2 ≤ z → z ≤ D → (∀ p ∈ L, (gnorm p : ℝ) ≤ z) →
        sieveAPlus ω D L ≤ sieveV ω L * (sievePhi (Real.log D / Real.log z) +
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z)) ∧
        sieveAMinus ω D L ≤ sieveV ω L * (sievePsi (Real.log D / Real.log z) +
          C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z)) by
    exact hstrong L.length L le_rfl
  intro n
  induction n with
  | zero =>
    intro L hlen _ _ _ _ D z hz hzD _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    have hlogz : 0 < Real.log z := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz)
    have hlogD : 0 < Real.log D := lt_of_lt_of_le hlogz (Real.log_le_log (by linarith only [hz]) hzD)
    have hs1 : 1 ≤ Real.log D / Real.log z := (one_le_div hlogz).2 (Real.log_le_log (by linarith only [hz]) hzD)
    simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus, sieveG, sieveV, sub_self, one_mul]
    have hphi := sievePhi_nonneg hs1
    have hpsi := sievePsi_nonneg hs1
    have hp1 : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z) :=
      mul_nonneg (mul_nonneg (by linarith only [hC1]) (Real.rpow_nonneg hlogD.le _)) (sieveHPlus_pos hs1).le
    have hp2 : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z) :=
      mul_nonneg (mul_nonneg (by linarith only [hC1]) (Real.rpow_nonneg hlogD.le _)) (sieveHMinus_pos _).le
    exact ⟨by linarith only [hphi, hp1], by linarith only [hpsi, hp2]⟩
  | succ n ih =>
    intro L hlen hLg hω hsort hMert D z hz hzD hLz
    have hD_pos : 0 < D := by linarith only [hz, hzD]
    have hlogz : 0 < Real.log z := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz)
    have hlogD : 0 < Real.log D := lt_of_lt_of_le hlogz (Real.log_le_log (by linarith only [hz]) hzD)
    set s : ℝ := Real.log D / Real.log z
    have hs1 : 1 ≤ s := (one_le_div hlogz).2 (Real.log_le_log (by linarith only [hz]) hzD)
    have hV_pos : 0 < sieveV ω L := sieveV_pos ω L fun p hp => (hω p hp).2
    have hω0 : ∀ p ∈ L, 0 ≤ ω p := fun p hp => (hω p hp).1
    have hω1 : ∀ p ∈ L, ω p ≤ 1 := fun p hp => (hω p hp).2.le
    have hLp1 : ∀ p ∈ L, 1 ≤ gnorm p ∧ (gnorm p : ℝ) ≤ z := fun p hp => ⟨by have := hLg p hp; omega, hLz p hp⟩
    have hMert_sub : ∀ L' : List GaussianInt, L'.Sublist L → ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L'.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) := by
      intro L' hsub w₁ z₁ hw₁ hz₁
      have hsub_f : (L'.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).Sublist
          (L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))) := hsub.filter _
      have hge1 : ∀ p ∈ L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁)),
          1 ≤ (1 - ω p)⁻¹ := fun p hp => by
        have hpL := (List.mem_filter.1 hp).1
        exact one_le_inv₀ (by linarith only [(hω p hpL).2]) |>.2 (by linarith only [(hω p hpL).1])
      exact (list_prod_le_of_sublist hsub_f hge1).trans (hMert w₁ z₁ hw₁ hz₁)
    have htot_mert : ∀ L' : List GaussianInt, L'.Sublist L → ∀ z' : ℝ, 2 ≤ z' → (∀ p ∈ L', (gnorm p : ℝ) ≤ z') →
        (L'.map (fun p => (1 - ω p)⁻¹)).prod ≤ CM * Real.log z' := by
      intro L' hsub z' hz' hL'z
      have hfilt : L'.filter (fun p => decide (2 ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z')) = L' := by
        rw [List.filter_eq_self]
        intro p hp
        rw [decide_eq_true_eq]
        exact ⟨by exact_mod_cast hLg p (hsub.subset hp), hL'z p hp⟩
      have hm := hMert_sub L' hsub 2 z' le_rfl hz'
      rw [hfilt] at hm
      dsimp only [CM]
      have hrew : (Real.log z' / Real.log 2) * (1 + L_M / Real.log 2) =
          (1 + L_M / Real.log 2) / Real.log 2 * Real.log z' := by ring
      linarith only [hm, hrew]
    -- Case 0: D < D0 (handled uniformly by C_base via α = 0 Rankin bound)
    by_cases hDsmall : D < D0
    · have hlogD_le : Real.log D ≤ Real.log D0 := Real.log_le_log hD_pos hDsmall.le
      have hrk := sieveAPlus_AMinus_rankin ω z 0 (by linarith only [hz]) le_rfl L hω0 hω1 hLp1 D hD_pos
      simp only [Real.rpow_zero, mul_one] at hrk
      have hprod_le : (L.map (fun p => 1 + ω p)).prod / sieveV ω L ≤ M0 := by
        have h1 := rankin_prod_zero_div_sieveV_le ω L hω0 (fun p hp => (hω p hp).2)
        have h2 := htot_mert L (List.Sublist.refl L) z hz hLz
        have h3 : CM * Real.log z ≤ CM * Real.log D0 :=
          mul_le_mul_of_nonneg_left (le_trans (Real.log_le_log (by linarith only [hz]) hzD) hlogD_le) (by positivity)
        have hprod_nn : 0 ≤ (L.map (fun p => (1 - ω p)⁻¹)).prod := List.prod_nonneg fun y hy => by
          rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩; exact inv_nonneg.2 (by linarith only [(hω p hp).2])
        exact h1.trans (pow_le_pow_left₀ hprod_nn (h2.trans h3) 2)
      have hM0_le_err : M0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s ∧
          M0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s := by
        have hs_le : s ≤ S0 := by
          dsimp only [s, S0]
          exact div_le_div₀ hlogD0_pos.le hlogD_le hlog2 (Real.log_le_log (by norm_num) hz)
        have hexp_ge : Real.exp (-max S0 3) ≤ sieveHPlus s ∧ Real.exp (-max S0 3) ≤ sieveHMinus s := by
          constructor
          · unfold sieveHPlus
            by_cases hs3 : s ≤ 3
            · rw [if_pos hs3]
              have h1 : 1 ≤ 3 / s := (one_le_div (by linarith only [hs1])).2 hs3
              have h2 : Real.exp (-max S0 3) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith only [le_max_right S0 3])
              nlinarith only [h1, h2, Real.exp_pos (-3 : ℝ)]
            · rw [if_neg hs3]
              exact Real.exp_le_exp.2 (by linarith only [hs_le, le_max_left S0 3])
          · exact Real.exp_le_exp.2 (by linarith only [hs_le, le_max_left S0 3])
        have hrpow_ge : (Real.log D0) ^ (-(1 / 10 : ℝ)) ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) := by
          rw [Real.rpow_neg hlogD.le, Real.rpow_neg hlogD0_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hlogD _) (Real.rpow_le_rpow hlogD.le hlogD_le (by norm_num))
        have hCb : C_base ≤ C := le_max_left _ _
        have hM0_eq : M0 = (C_base - 1) * (Real.log D0) ^ (-(1 / 10 : ℝ)) * Real.exp (-max S0 3) := by
          dsimp only [C_base]
          have h1 : (Real.log D0) ^ (1 / 10 : ℝ) * (Real.log D0) ^ (-(1 / 10 : ℝ)) = 1 := by
            rw [← Real.rpow_add hlogD0_pos]; norm_num
          have h2 : Real.exp (max S0 3) * Real.exp (-max S0 3) = 1 := by
            rw [← Real.exp_add]; simp
          calc M0 = M0 * ((Real.log D0) ^ (1 / 10 : ℝ) * (Real.log D0) ^ (-(1 / 10 : ℝ))) *
                (Real.exp (max S0 3) * Real.exp (-max S0 3)) := by rw [h1, h2]; ring
            _ = (M0 * (Real.log D0) ^ (1 / 10 : ℝ) * Real.exp (max S0 3) + 1 - 1) *
                (Real.log D0) ^ (-(1 / 10 : ℝ)) * Real.exp (-max S0 3) := by ring
        have hC_ge : C_base - 1 ≤ C := by linarith only [hCb]
        have hC_nn : 0 ≤ C_base - 1 := by
          dsimp only [C_base, M0]; rw [add_sub_cancel_right]; positivity
        constructor
        · rw [hM0_eq]
          exact mul_le_mul (mul_le_mul hC_ge hrpow_ge (by positivity) (by positivity)) hexp_ge.1 (Real.exp_pos _).le (by positivity)
        · rw [hM0_eq]
          exact mul_le_mul (mul_le_mul hC_ge hrpow_ge (by positivity) (by positivity)) hexp_ge.2 (Real.exp_pos _).le (by positivity)
      have hA_le_M0 : sieveAPlus ω D L ≤ sieveV ω L * M0 ∧ sieveAMinus ω D L ≤ sieveV ω L * M0 := by
        have hdiv := (div_le_iff₀ hV_pos).1 hprod_le
        exact ⟨hrk.1.trans (by linarith only [hdiv]), hrk.2.trans (by linarith only [hdiv])⟩
      constructor
      · exact hA_le_M0.1.trans (mul_le_mul_of_nonneg_left
          (by linarith only [hM0_le_err.1, sievePhi_nonneg hs1]) hV_pos.le)
      · exact hA_le_M0.2.trans (mul_le_mul_of_nonneg_left
          (by linarith only [hM0_le_err.2, sievePsi_nonneg hs1]) hV_pos.le)
    -- Main large-D regime: D ≥ D0
    have hD_ge : D0 ≤ D := le_of_not_gt hDsmall
    set u : ℝ := Real.sqrt (Real.log D)
    have hu_ge : u0 ≤ u := by
      have hlog_ge : u0 ^ 2 ≤ Real.log D := by rw [← hlogD0]; exact Real.log_le_log (by positivity) hD_ge
      have := Real.sqrt_le_sqrt hlog_ge
      rwa [Real.sqrt_sq (by linarith only [hu0_ge100])] at this
    have hu_ge100 : 100 ≤ u := le_trans hu0_ge100 hu_ge
    have hu_pos : 0 < u := by linarith only [hu_ge100]
    have hu_sq : u ^ 2 = Real.log D := Real.sq_sqrt hlogD.le
    have hu_exp : 2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u :=
      hu1 u (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_ge)
    set z₁ : ℝ := Real.exp u
    have hlogz₁ : Real.log z₁ = u := Real.log_exp u
    have hz₁_ge2 : 2 ≤ z₁ := by
      have := Real.add_one_le_exp u
      dsimp only [z₁]; linarith only [this, hu_ge100]
    have hε₁_le : L_M / u ≤ 1 / 20000 := by
      rw [div_le_iff₀ hu_pos]; linarith only [hu_ge, hu0_LM]
    have hrpow_u_le : (Real.log D) ^ (1 / 10 : ℝ) ≤ u := by
      rw [← hu_sq, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
      calc u ^ ((2 : ℝ) * (1 / 10)) ≤ u ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hu_ge100]) (by norm_num)
        _ = u := Real.rpow_one u
    have hinv_u_le : 1 / u ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg hlogD.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlogD _) hrpow_u_le
    -- Case 1: z ≤ z₁ (so s ≥ u ≥ 100 > 3, directly closed by linear_sieve_rankin_tail!)
    by_cases hz_le : z ≤ z₁
    · have htail := linear_sieve_rankin_tail L_M CM u D z ω L hu_ge100 hu_sq (by linarith only [hCM])
        hu_exp hz hz_le hD_pos hLg hω hLz (htot_mert L (List.Sublist.refl L) z hz hLz)
      have hlogz_le : Real.log z ≤ u := by rw [← hlogz₁]; exact Real.log_le_log (by linarith only [hz]) hz_le
      have hs_ge_u : u ≤ s := by
        dsimp only [s]; rw [le_div_iff₀ hlogz, ← hu_sq]; nlinarith only [hlogz_le, hu_pos]
      have hs_gt3 : ¬ s ≤ 3 := by linarith only [hs_ge_u, hu_ge100]
      have hH_eq : sieveHPlus s = Real.exp (-s) := by unfold sieveHPlus; rw [if_neg hs_gt3]
      have hcoeff : 1 / (2000 * u ^ 3) ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) := by
        have h1 : 1 / (2000 * u ^ 3) ≤ 1 / u :=
          one_div_le_one_div_of_le hu_pos (by nlinarith only [hu_ge100, sq_nonneg u])
        exact (h1.trans hinv_u_le).trans (by
          have := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hlogD.le (-(1 / 10 : ℝ)))
          linarith only [this])
      have hneg_eq : -Real.log D / Real.log z = -s := by dsimp only [s]; ring
      rw [hneg_eq] at htail
      constructor
      · refine htail.1.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
        rw [hH_eq]
        have := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (-s)).le
        linarith only [this, sievePhi_nonneg hs1]
      · refine htail.2.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
        have := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (-s)).le
        unfold sieveHMinus; linarith only [this, sievePsi_nonneg hs1]
    -- Case 2 & 3: z₁ < z (so s < u)
    have hz₁_lt : z₁ < z := lt_of_not_ge hz_le
    constructor
    · by_cases hs3 : 3 ≤ s
      · by_cases hall3 : ∀ p ∈ L, (gnorm p : ℝ) ^ 3 < D
        · have hcore := linear_sieve_core_plus L_M CM C u D z ω n L hLM hC1 hC_step hu_ge100 hu_sq
            (by linarith only [hCM]) hε₁_le hu_exp hinv_u_le hlen hz₁_lt hzD hs3 hLg hω hsort hLz
            hall3 hMert_sub htot_mert ih
          refine hcore.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
          have hnn : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
            mul_nonneg (by positivity) (sieveHPlus_pos hs1).le
          linarith only [hnn]
        · -- Equality boundary: s = 3 and some p ∈ L has (gnorm p)^3 = D
          push Not at hall3
          obtain ⟨p0, hp0L, hp0_ge⟩ := hall3
          have hD_le_z3 : D ≤ z ^ 3 := hp0_ge.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hLz p0 hp0L) 3)
          have hs_le3 : s ≤ 3 := by
            dsimp only [s]; rw [div_le_iff₀ hlogz]
            have := Real.log_le_log hD_pos hD_le_z3
            rw [Real.log_pow] at this; push_cast at this; linarith only [this]
          have hs_eq3 : s = 3 := le_antisymm hs_le3 hs3
          set L' := L.filter (fun p => decide ((gnorm p : ℝ) ^ 3 < D))
          set L_top := L.filter (fun p => decide (D ≤ (gnorm p : ℝ) ^ 3))
          have hG_eq : sieveGPlus ω D L = sieveGPlus ω D L' := sieveGPlus_eq_filter_cube ω D L hsort
          have hL'_sub : L'.Sublist L := List.filter_sublist
          have hcore := linear_sieve_core_plus L_M CM C u D z ω n L' hLM hC1 hC_step hu_ge100 hu_sq
            (by linarith only [hCM]) hε₁_le hu_exp hinv_u_le
            (le_trans (List.Sublist.length_le hL'_sub) hlen) hz₁_lt hzD hs3
            (fun p hp => hLg p (hL'_sub.subset hp)) (fun p hp => hω p (hL'_sub.subset hp))
            (hsort.sublist hL'_sub) (fun p hp => hLz p (hL'_sub.subset hp))
            (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2)
            (fun L'' hsub'' => hMert_sub L'' (hsub''.trans hL'_sub))
            (fun L'' hsub'' => htot_mert L'' (hsub''.trans hL'_sub)) ih
          have hG'_le : sieveGPlus ω D L' ≤ sieveV ω L' * (sieveF s +
              (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
            unfold sieveAPlus sievePhi at hcore; linarith only [hcore]
          have hD_eq : D = z ^ 3 := by
            have hl : Real.log D = Real.log (z ^ 3) := by
              rw [Real.log_pow]; push_cast; dsimp only [s] at hs_eq3
              have := (div_eq_iff hlogz.ne').1 hs_eq3; linarith only [this]
            exact Real.log_injOn_pos hD_pos (show (0 : ℝ) < z ^ 3 by positivity) hl
          have hLsplit : L = L_top ++ L' := by
            have h1 := list_eq_filter_append_of_pairwise L z hsort
            have hfeq1 : L_top = L.filter (fun p => decide (z ≤ (gnorm p : ℝ))) := by
              dsimp only [L_top]; congr 1; ext p; simp only [decide_eq_decide]
              constructor
              · intro h; by_contra hlt; push Not at hlt
                have : (gnorm p : ℝ) ^ 3 < z ^ 3 := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num)
                linarith only [h, hD_eq, this]
              · intro h; rw [hD_eq]; exact pow_le_pow_left₀ (by linarith only [hz]) h 3
            have hfeq2 : L' = L.filter (fun p => decide ((gnorm p : ℝ) < z)) := by
              dsimp only [L']; congr 1; ext p; simp only [decide_eq_decide]
              constructor
              · intro h; by_contra hge; push Not at hge
                have : z ^ 3 ≤ (gnorm p : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith only [hz]) hge 3
                linarith only [h, hD_eq, this]
              · intro h; rw [hD_eq]; exact pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by norm_num)
            rw [hfeq1, hfeq2]; exact h1
          have hVratio : sieveV ω L' / sieveV ω L ≤ 1 + 3 * L_M / Real.log D := by
            have hVeq : sieveV ω L = sieveV ω L_top * sieveV ω L' := by rw [hLsplit, sieveV_append]
            have hV'_pos : 0 < sieveV ω L' := sieveV_pos ω L' fun p hp => (hω p (hL'_sub.subset hp)).2
            rw [hVeq, mul_comm (sieveV ω L_top), div_mul_eq_div_div, div_self hV'_pos.ne', one_div,
              inv_sieveV_eq_prod]
            have htop_sub : L_top.Sublist L := List.filter_sublist
            have hfilt : L_top.filter (fun p => decide (z ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z)) = L_top := by
              rw [List.filter_eq_self]; intro p hp; rw [decide_eq_true_eq]
              have hp3 : D ≤ (gnorm p : ℝ) ^ 3 := of_decide_eq_true (List.mem_filter.1 hp).2
              have hz_le_p : z ≤ (gnorm p : ℝ) := by
                by_contra hlt; push Not at hlt
                have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
                linarith only [hp3, hD_eq, this]
              exact ⟨hz_le_p, hLz p (htop_sub.subset hp)⟩
            have hm := hMert_sub L_top htop_sub z z hz le_rfl
            rw [hfilt, div_self hlogz.ne', one_mul] at hm
            have hlogz_eq : Real.log z = Real.log D / 3 := by
              dsimp only [s] at hs_eq3; rw [div_eq_iff hlogz.ne'] at hs_eq3; linarith only [hs_eq3]
            rw [hlogz_eq] at hm
            have hrew : 1 + L_M / (Real.log D / 3) = 1 + 3 * L_M / Real.log D := by field_simp [hlogD.ne']
            linarith only [hm, hrew]
          have hV'_le : sieveV ω L' ≤ sieveV ω L * (1 + 3 * L_M / Real.log D) := by
            linarith only [(div_le_iff₀ hV_pos).1 hVratio]
          have h3LM_small : 3 * L_M / Real.log D ≤ 1 / 1000 := by
            rw [div_le_iff₀ hlogD, ← hu_sq]
            nlinarith only [hu_ge, hu0_ge100, hu0_LM, hLM]
          have hF3_le : sieveF s ≤ 4 / 3 := by
            rw [hs_eq3, sieveF_Icc_one_three (by norm_num) le_rfl]
            have := sieveConst_bounds.2; linarith only [this]
          have h3LM_F : (3 * L_M / Real.log D) * sieveF s ≤ (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s := by
            have hH3 : sieveHPlus s = Real.exp (-3) := by rw [hs_eq3]; unfold sieveHPlus; norm_num
            rw [hH3]
            have hlog_inv : 1 / Real.log D ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) :=
              (one_div_le_one_div_of_le hu_pos (by rw [← hu_sq]; nlinarith only [hu_ge100])).trans hinv_u_le
            have hC_ge : 4 * L_M * Real.exp 3 ≤ (1 / 1000 : ℝ) * C := by
              nlinarith only [hC_step, hLM, Real.exp_pos (3 : ℝ)]
            have hexp3 : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; simp
            calc (3 * L_M / Real.log D) * sieveF s
                ≤ (3 * L_M / Real.log D) * (4 / 3) := mul_le_mul_of_nonneg_left hF3_le (by positivity)
              _ = (4 * L_M) * (1 / Real.log D) * (Real.exp 3 * Real.exp (-3)) := by rw [hexp3]; ring
              _ = (4 * L_M * Real.exp 3) * (1 / Real.log D) * Real.exp (-3) := by ring
              _ ≤ ((1 / 1000 : ℝ) * C) * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-3) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hC_ge hlog_inv (by positivity) (by positivity)) (Real.exp_pos _).le
          have hG_final : sieveGPlus ω D L ≤ sieveV ω L * (sieveF s + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
            rw [hG_eq]
            refine hG'_le.trans ((mul_le_mul_of_nonneg_right hV'_le (by
              have hFnn : 0 ≤ sieveF s := by have := sievePhi_nonneg hs1; unfold sievePhi at this; linarith only [this]
              have hHnn : 0 ≤ (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
                mul_nonneg (by positivity) (sieveHPlus_pos hs1).le
              linarith only [hFnn, hHnn])).trans ?_)
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hV_pos.le
            have hHnn : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
              mul_nonneg (by positivity) (sieveHPlus_pos hs1).le
            nlinarith only [h3LM_small, h3LM_F, hHnn]
          unfold sieveAPlus sievePhi; linarith only [hG_final]
      · -- Case 2: 1 ≤ s < 3 (scale from z' = D^(1/3)!)
        have hs_lt3 : s < 3 := lt_of_not_ge hs3
        set z' : ℝ := D ^ (1 / 3 : ℝ)
        have hz'_pos : 0 < z' := Real.rpow_pos_of_pos hD_pos _
        have hlogz' : Real.log z' = Real.log D / 3 := by
          dsimp only [z']; rw [Real.log_rpow hD_pos]; ring
        have hz₁_lt_z' : z₁ < z' := by
          rw [← Real.log_lt_log_iff (by positivity) hz'_pos, hlogz₁, hlogz', ← hu_sq]
          nlinarith only [hu_ge100]
        have hz'_lt_z : z' < z := by
          rw [← Real.log_lt_log_iff hz'_pos (by linarith only [hz]), hlogz']
          dsimp only [s] at hs_lt3; rw [div_lt_iff₀ hlogz] at hs_lt3; linarith only [hs_lt3]
        have hs'_eq3 : Real.log D / Real.log z' = 3 := by rw [hlogz']; field_simp [hlogD.ne']
        have hz'3 : z' ^ 3 = D := by
          dsimp only [z']
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le,
            show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        set L' := L.filter (fun p => decide ((gnorm p : ℝ) ^ 3 < D))
        set L_top := L.filter (fun p => decide (D ≤ (gnorm p : ℝ) ^ 3))
        have hG_eq : sieveGPlus ω D L = sieveGPlus ω D L' := sieveGPlus_eq_filter_cube ω D L hsort
        have hL'_sub : L'.Sublist L := List.filter_sublist
        have hL'_le : ∀ p ∈ L', (gnorm p : ℝ) ≤ z' := fun p hp => by
          have hp3 : (gnorm p : ℝ) ^ 3 < D := of_decide_eq_true (List.mem_filter.1 hp).2
          have hr := Real.rpow_le_rpow (by positivity) hp3.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
          exact hr
        have hcore := linear_sieve_core_plus L_M CM C u D z' ω n L' hLM hC1 hC_step hu_ge100 hu_sq
          (by linarith only [hCM]) hε₁_le hu_exp hinv_u_le
          (le_trans (List.Sublist.length_le hL'_sub) hlen) hz₁_lt_z' (le_trans hz'_lt_z.le hzD)
          (le_of_eq hs'_eq3.symm)
          (fun p hp => hLg p (hL'_sub.subset hp)) (fun p hp => hω p (hL'_sub.subset hp))
          (hsort.sublist hL'_sub) hL'_le
          (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2)
          (fun L'' hsub'' => hMert_sub L'' (hsub''.trans hL'_sub))
          (fun L'' hsub'' => htot_mert L'' (hsub''.trans hL'_sub)) ih
        rw [hs'_eq3] at hcore
        have hG'_le : sieveGPlus ω D L' ≤ sieveV ω L' * (sieveF 3 +
            (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus 3) := by
          unfold sieveAPlus sievePhi at hcore; linarith only [hcore]
        have hLsplit : L = L_top ++ L' := by
          have hfeq1 : L_top = L.filter (fun p => decide (z' ≤ (gnorm p : ℝ))) := by
            dsimp only [L_top]; congr 1; ext p; simp only [decide_eq_decide]
            constructor
            · intro h; by_contra hlt; push Not at hlt
              have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
              linarith only [h, hz'3, this]
            · intro h; rw [← hz'3]; exact pow_le_pow_left₀ hz'_pos.le h 3
          have hfeq2 : L' = L.filter (fun p => decide ((gnorm p : ℝ) < z')) := by
            dsimp only [L']; congr 1; ext p; simp only [decide_eq_decide]
            constructor
            · intro h; by_contra hge; push Not at hge
              have := pow_le_pow_left₀ hz'_pos.le hge 3
              linarith only [h, hz'3, this]
            · intro h; rw [← hz'3]; exact pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
          rw [hfeq1, hfeq2]; exact list_eq_filter_append_of_pairwise L z' hsort
        have hVratio : sieveV ω L' / sieveV ω L ≤ (3 / s) * (1 + 3 * L_M / Real.log D) := by
          have hVeq : sieveV ω L = sieveV ω L_top * sieveV ω L' := by rw [hLsplit, sieveV_append]
          have hV'_pos : 0 < sieveV ω L' := sieveV_pos ω L' fun p hp => (hω p (hL'_sub.subset hp)).2
          rw [hVeq, mul_comm (sieveV ω L_top), div_mul_eq_div_div, div_self hV'_pos.ne', one_div,
            inv_sieveV_eq_prod]
          have htop_sub : L_top.Sublist L := List.filter_sublist
          have hfilt : L_top.filter (fun p => decide (z' ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z)) = L_top := by
            rw [List.filter_eq_self]; intro p hp; rw [decide_eq_true_eq]
            have hp3 : D ≤ (gnorm p : ℝ) ^ 3 := of_decide_eq_true (List.mem_filter.1 hp).2
            have hz'_le_p : z' ≤ (gnorm p : ℝ) := by
              by_contra hlt; push Not at hlt
              have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
              linarith only [hp3, hz'3, this]
            exact ⟨hz'_le_p, hLz p (htop_sub.subset hp)⟩
          have hm := hMert_sub L_top htop_sub z' z (le_trans hz₁_ge2 hz₁_lt_z'.le) hz'_lt_z.le
          rw [hfilt, hlogz'] at hm
          have hrew : (Real.log z / (Real.log D / 3)) * (1 + L_M / (Real.log D / 3)) =
              (3 / s) * (1 + 3 * L_M / Real.log D) := by dsimp only [s]; field_simp [hlogD.ne', hlogz.ne']
          linarith only [hm, hrew]
        have hV'_le : sieveV ω L' ≤ sieveV ω L * ((3 / s) * (1 + 3 * L_M / Real.log D)) := by
          linarith only [(div_le_iff₀ hV_pos).1 hVratio]
        have hF_scale : (3 / s) * sieveF 3 = sieveF s := by
          rw [sieveF_Icc_one_three (by norm_num) le_rfl, sieveF_Icc_one_three hs1 hs_lt3.le]; ring
        have hH_scale : (3 / s) * sieveHPlus 3 = sieveHPlus s := by
          unfold sieveHPlus; rw [if_pos le_rfl, if_pos hs_lt3.le]; ring
        have h3LM_small : 3 * L_M / Real.log D ≤ 1 / 1000 := by
          rw [div_le_iff₀ hlogD, ← hu_sq]; nlinarith only [hu_ge, hu0_ge100, hu0_LM, hLM]
        have h3LM_F : (3 * L_M / Real.log D) * sieveF s ≤ (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s := by
          rw [sieveF_Icc_one_three hs1 hs_lt3.le]
          have hHs : sieveHPlus s = (3 / s) * Real.exp (-3) := by unfold sieveHPlus; rw [if_pos hs_lt3.le]
          rw [hHs]
          have hlog_inv : 1 / Real.log D ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) :=
            (one_div_le_one_div_of_le hu_pos (by rw [← hu_sq]; nlinarith only [hu_ge100])).trans hinv_u_le
          have hC_ge : 4 * L_M * Real.exp 3 ≤ (1 / 1000 : ℝ) * C := by
            nlinarith only [hC_step, hLM, Real.exp_pos (3 : ℝ)]
          have hs_pos : 0 < s := by linarith only [hs1]
          have hexp3 : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; simp
          calc (3 * L_M / Real.log D) * (sieveConst / s)
              ≤ (3 * L_M / Real.log D) * (4 / s) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sieveConst_bounds.2 hs_pos.le) (by positivity)
            _ = (4 * L_M) * (1 / Real.log D) * (3 / s) * (Real.exp 3 * Real.exp (-3)) := by rw [hexp3]; ring
            _ = (4 * L_M * Real.exp 3) * (1 / Real.log D) * ((3 / s) * Real.exp (-3)) := by ring
            _ ≤ ((1 / 1000 : ℝ) * C) * (Real.log D) ^ (-(1 / 10 : ℝ)) * ((3 / s) * Real.exp (-3)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hC_ge hlog_inv (by positivity) (by positivity)) (by positivity)
        have hG_final : sieveGPlus ω D L ≤ sieveV ω L * (sieveF s + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
          rw [hG_eq]
          refine hG'_le.trans ((mul_le_mul_of_nonneg_right hV'_le (by
            have hFnn : 0 ≤ sieveF 3 := by have := sievePhi_nonneg (by norm_num : (1 : ℝ) ≤ 3); unfold sievePhi at this; linarith only [this]
            have hHnn : 0 ≤ (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus 3 :=
              mul_nonneg (by positivity) (sieveHPlus_pos (by norm_num)).le
            linarith only [hFnn, hHnn])).trans ?_)
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hV_pos.le
          have hdist : ((3 / s) * (1 + 3 * L_M / Real.log D)) *
              (sieveF 3 + (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus 3) =
              (1 + 3 * L_M / Real.log D) * (((3 / s) * sieveF 3) +
                (96 / 100 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * ((3 / s) * sieveHPlus 3)) := by ring
          rw [hdist, hF_scale, hH_scale]
          have hHnn : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
            mul_nonneg (by positivity) (sieveHPlus_pos hs1).le
          nlinarith only [h3LM_small, h3LM_F, hHnn]
        unfold sieveAPlus sievePhi; linarith only [hG_final]
    · -- Lower bound A⁻
      by_cases hall2 : ∀ p ∈ L, (gnorm p : ℝ) ^ 2 < D
      · by_cases hs2 : 2 ≤ s
        · exact linear_sieve_core_minus L_M CM C u D z ω n L hLM hC1 hC_step hu_ge100 hu_sq
            (by linarith only [hCM]) hε₁_le hu_exp hinv_u_le hlen hz₁_lt hzD hs2 hLg hω hsort hLz
            hall2 hMert_sub htot_mert ih
        · -- 1 ≤ s < 2: every p ∈ L has gnorm p ≤ D^(1/2), so reduce to z' = D^(1/2) (s' = 2)
          have hs_lt2 : s < 2 := lt_of_not_ge hs2
          set z' : ℝ := Real.sqrt D
          have hlogz' : Real.log z' = Real.log D / 2 := by
            dsimp only [z']; rw [Real.log_sqrt hD_pos.le]
          have hz₁_lt_z' : z₁ < z' := by
            rw [← Real.log_lt_log_iff (by positivity) (Real.sqrt_pos.2 hD_pos), hlogz₁, hlogz', ← hu_sq]
            nlinarith only [hu_ge100]
          have hz'_le_D : z' ≤ D := by
            dsimp only [z']; rw [Real.sqrt_le_iff]
            exact ⟨hD_pos.le, by nlinarith only [hz, hzD]⟩
          have hs'_eq2 : Real.log D / Real.log z' = 2 := by rw [hlogz']; field_simp [hlogD.ne']
          have hLz' : ∀ p ∈ L, (gnorm p : ℝ) ≤ z' := fun p hp => by
            dsimp only [z']; rw [Real.le_sqrt (Nat.cast_nonneg _) hD_pos.le]
            exact (hall2 p hp).le
          have hcm := linear_sieve_core_minus L_M CM C u D z' ω n L hLM hC1 hC_step hu_ge100 hu_sq
            (by linarith only [hCM]) hε₁_le hu_exp hinv_u_le hlen hz₁_lt_z' hz'_le_D
            (le_of_eq hs'_eq2.symm) hLg hω hsort hLz' hall2 hMert_sub htot_mert ih
          rw [hs'_eq2] at hcm
          refine hcm.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
          have hpsi_eq : sievePsi 2 = sievePsi s := by
            unfold sievePsi
            rw [sievef_Icc_one_two (by norm_num) le_rfl, sievef_Icc_one_two hs1 hs_lt2.le]
          have hHm_le : sieveHMinus 2 ≤ sieveHMinus s :=
            sieveHMinus_antitone hs1 (by norm_num) hs_lt2.le
          rw [hpsi_eq]
          have := mul_le_mul_of_nonneg_left hHm_le (by positivity : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)))
          linarith only [this]
      · -- Some p ∈ L has D ≤ (gnorm p)^2, so head of L has D ≤ (gnorm p_hd)^2, hence G⁻ = 0 and s ≤ 2!
        push Not at hall2
        obtain ⟨p0, hp0L, hp0_ge⟩ := hall2
        have hD_le_z2 : D ≤ z ^ 2 := hp0_ge.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hLz p0 hp0L) 2)
        have hs_le2 : s ≤ 2 := by
          dsimp only [s]; rw [div_le_iff₀ hlogz]
          have := Real.log_le_log hD_pos hD_le_z2
          rw [Real.log_pow] at this; push_cast at this; linarith only [this]
        cases L with
        | nil => simp at hp0L
        | cons p_hd L_tl =>
          have hhd_ge : D ≤ (gnorm p_hd : ℝ) ^ 2 := by
            rcases List.mem_cons.1 hp0L with rfl | htl
            · exact hp0_ge
            · have hge : gnorm p0 ≤ gnorm p_hd := (List.pairwise_cons.1 hsort).1 p0 htl
              exact hp0_ge.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hge) 2)
          have hG0 : sieveGMinus ω D (p_hd :: L_tl) = 0 := by
            simp only [sieveGMinus, sieveG, if_neg (not_lt_of_ge hhd_ge)]
          have hA_eq : sieveAMinus ω D (p_hd :: L_tl) = sieveV ω (p_hd :: L_tl) := by
            unfold sieveAMinus; rw [hG0, sub_zero]
          have hpsi1 : sievePsi s = 1 := by
            unfold sievePsi; rw [sievef_Icc_one_two hs1 hs_le2, sub_zero]
          rw [hA_eq, hpsi1]
          have herr_nn : 0 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s :=
            mul_nonneg (by positivity) (sieveHMinus_pos _).le
          nlinarith only [hV_pos, herr_nn]

/-! ### Section 5: Ready-to-Use Gaussian Linear Sieve API -/

/-- Sort a finite set of Gaussian integers in norm-descending order. -/
def sortPrimaryPrimes (P : Finset GaussianInt) : List GaussianInt :=
  P.toList.mergeSort (fun a b => decide (gnorm b ≤ gnorm a))

lemma sortPrimaryPrimes_perm (P : Finset GaussianInt) : (sortPrimaryPrimes P).Perm P.toList :=
  List.mergeSort_perm P.toList _

lemma sortPrimaryPrimes_mem (P : Finset GaussianInt) {p : GaussianInt} :
    p ∈ sortPrimaryPrimes P ↔ p ∈ P := by
  rw [(sortPrimaryPrimes_perm P).mem_iff, Finset.mem_toList]

lemma sortPrimaryPrimes_nodup (P : Finset GaussianInt) : (sortPrimaryPrimes P).Nodup :=
  (sortPrimaryPrimes_perm P).nodup_iff.2 P.nodup_toList

lemma sortPrimaryPrimes_pairwise (P : Finset GaussianInt) :
    (sortPrimaryPrimes P).Pairwise (fun a b => gnorm b ≤ gnorm a) := by
  have h := List.pairwise_mergeSort (le := fun a b : GaussianInt => decide (gnorm b ≤ gnorm a))
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b => by
      by_cases h : gnorm b ≤ gnorm a
      · simp [h]
      · have h' : gnorm a ≤ gnorm b := by omega
        simp [h'])
    P.toList
  exact h.imp fun hab => of_decide_eq_true hab

lemma sieveV_sortPrimaryPrimes (ω : GaussianInt → ℝ) (P : Finset GaussianInt) :
    sieveV ω (sortPrimaryPrimes P) = ∏ p ∈ P, (1 - ω p) := by
  rw [sieveV_eq_prod, ((sortPrimaryPrimes_perm P).map _).prod_eq]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Helper: Finset product monotonicity over subsets when all factors are `≥ 1`. -/
private lemma finset_prod_le_of_subset_one_le {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x := by
    have hge : ∀ x ∈ t \ s, 1 ≤ f x := fun x hx => hf x (Finset.mem_sdiff.1 hx).1
    generalize t \ s = u at hge ⊢
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u' ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := hge a (Finset.mem_insert_self a u')
      have hu1 := ih fun x hx => hge x (Finset.mem_insert_of_mem hx)
      nlinarith only [ha1, hu1]
  have hnn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => by linarith only [hf x (hst hx)]
  nlinarith only [h1, hnn]

/-- Real-interval Mertens product upper bound (`Ω₂(1, L_M)`) for any subset of odd-norm primary primes. -/
private lemma gaussian_mertens_list_bound :
    ∃ L_M : ℝ, 1 ≤ L_M ∧ ∀ (P : Finset GaussianInt),
      (∀ p ∈ P, IsPrimaryPrime p ∧ 5 ≤ gnorm p) →
      ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        (((sortPrimaryPrimes P).filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map
            (fun p => (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) := by
  obtain ⟨L₀, hL₀, hmert⟩ := gMertens_prod_upper
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let L_M : ℝ := 40 * (L₀ + 10) / Real.log 2
  have hLM1 : 1 ≤ L_M := by
    dsimp only [L_M]
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    rw [one_le_div hlog2]; linarith only [hL₀, hlog2_le1]
  refine ⟨L_M, hLM1, fun P hP w₁ z₁ hw₁ hz₁ => ?_⟩
  set w : ℕ := ⌊w₁⌋₊
  set z : ℕ := ⌊z₁⌋₊ + 1
  have hw2 : 2 ≤ w := Nat.le_floor (by simpa using hw₁)
  have hwz : w ≤ z := by have := Nat.floor_mono hz₁; omega
  have hlogw₁ : 0 < Real.log w₁ := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hw₁)
  have hlogz₁ : 0 < Real.log z₁ := lt_of_lt_of_le hlogw₁ (Real.log_le_log (by linarith only [hw₁]) hz₁)
  have hlogw : 0 < Real.log (w : ℝ) := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hw2))
  -- Compare filtered list product to Finset product over (gPrimeAnnulus w z).filter (5 ≤ gnorm ·)
  set Lf := (sortPrimaryPrimes P).filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))
  have hLf_nd : Lf.Nodup := (sortPrimaryPrimes_nodup P).filter _
  have hLf_prod : (Lf.map (fun p => (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹)).prod =
      ∏ p ∈ Lf.toFinset, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ := by
    rw [← List.prod_toFinset _ hLf_nd]
  have hsub_ann : Lf.toFinset ⊆ (gPrimeAnnulus w z).filter (fun p => 5 ≤ gnorm p) := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter, sortPrimaryPrimes_mem, decide_eq_true_eq] at hp
    rcases hp with ⟨hpP, hlo, hhi⟩
    have hpp := hP p hpP
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hpp.1, ?_⟩, ?_⟩, hpp.2⟩
    · have : gnorm p ≤ ⌊z₁⌋₊ := Nat.le_floor hhi; omega
    · exact Nat.floor_le_of_le hlo
  have hprod_le_ann : ∏ p ∈ Lf.toFinset, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ ≤
      ∏ p ∈ (gPrimeAnnulus w z).filter (fun p => 5 ≤ gnorm p), (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ := by
    refine finset_prod_le_of_subset_one_le hsub_ann _ fun p hp => ?_
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2
    have hinv : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h5])
    have hinv_nn : 0 ≤ 1 / ((gnorm p : ℝ) - 1) := div_nonneg zero_le_one (by linarith only [h5])
    exact (one_le_inv₀ (by linarith only [hinv])).2 (by linarith only [hinv_nn])
  have hm := hmert w z hw2 hwz
  -- Compare (log z / log w) * (1 + L₀ / log w) to (log z₁ / log w₁) * (1 + L_M / log w₁)
  have hlogw_ge : Real.log w₁ / 2 ≤ Real.log (w : ℝ) := by
    have hw_sq : w₁ ≤ (w : ℝ) ^ 2 := by
      have h1 : w₁ < (w : ℝ) + 1 := Nat.lt_floor_add_one w₁
      have h2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
      nlinarith only [h1, h2]
    have h := Real.log_le_log (by linarith only [hw₁]) hw_sq
    rw [Real.log_pow] at h; push_cast at h; linarith only [h]
  have hlogw_ratio : Real.log w₁ / Real.log (w : ℝ) ≤ 1 + 2 / Real.log w₁ := by
    have h1 : Real.log w₁ - Real.log (w : ℝ) ≤ 1 / (w : ℝ) := by
      rw [← Real.log_div (by linarith only [hw₁]) (by positivity)]
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hw₁]) (by positivity : (0 : ℝ) < (w : ℝ)))
      have hlt : w₁ ≤ (w : ℝ) + 1 := (Nat.lt_floor_add_one w₁).le
      have hb : w₁ / (w : ℝ) - 1 ≤ 1 / (w : ℝ) := by
        rw [sub_le_iff_le_add, div_add_one (by positivity : (w : ℝ) ≠ 0),
          div_le_div_iff_of_pos_right (by positivity)]
        linarith only [hlt]
      linarith only [ha, hb]
    have h2 : 1 / (w : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ w)) (by positivity)
    rw [div_le_iff₀ hlogw]
    have hmul : 1 ≤ (2 / Real.log w₁) * Real.log (w : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogw_ge (by positivity : 0 ≤ 2 / Real.log w₁)
      have heq : 2 / Real.log w₁ * (Real.log w₁ / 2) = 1 := by field_simp [hlogw₁.ne']
      linarith only [this, heq]
    linarith only [h1, h2, hmul]
  have hlogz_ratio : Real.log (z : ℝ) / Real.log z₁ ≤ 1 + 1 / Real.log w₁ := by
    have h1 : Real.log (z : ℝ) - Real.log z₁ ≤ 1 / z₁ := by
      rw [← Real.log_div (by positivity) (by linarith only [hw₁, hz₁])]
      have ha := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (z : ℝ)) (by linarith only [hw₁, hz₁] : (0 : ℝ) < z₁))
      have hz_le : (z : ℝ) ≤ z₁ + 1 := by
        have := Nat.floor_le (by linarith only [hw₁, hz₁] : 0 ≤ z₁)
        dsimp only [z]; push_cast; linarith only [this]
      have hb : (z : ℝ) / z₁ - 1 ≤ 1 / z₁ := by
        rw [sub_le_iff_le_add, div_add_one (by linarith only [hw₁, hz₁] : z₁ ≠ 0),
          div_le_div_iff_of_pos_right (by linarith only [hw₁, hz₁])]
        linarith only [hz_le]
      linarith only [ha, hb]
    have h2 : 1 / z₁ ≤ 1 := div_le_one_of_le₀ (by linarith only [hw₁, hz₁]) (by linarith only [hw₁, hz₁])
    rw [div_le_iff₀ hlogz₁]
    have h3 : 1 ≤ (1 / Real.log w₁) * Real.log z₁ := by
      rw [one_div, inv_mul_eq_div, one_le_div hlogw₁]; exact Real.log_le_log (by linarith only [hw₁]) hz₁
    linarith only [h1, h2, h3]
  have hL₀_le : L₀ / Real.log (w : ℝ) ≤ 2 * L₀ / Real.log w₁ := by
    calc L₀ / Real.log (w : ℝ) ≤ L₀ / (Real.log w₁ / 2) :=
          div_le_div_of_nonneg_left (by linarith only [hL₀]) (by positivity) hlogw_ge
      _ = 2 * L₀ / Real.log w₁ := by ring
  have hcomb : (1 + 1 / Real.log w₁) * (1 + 2 / Real.log w₁) * (1 + 2 * L₀ / Real.log w₁) ≤ 1 + L_M / Real.log w₁ := by
    have hinv_le : 1 / Real.log w₁ ≤ 1 / Real.log 2 :=
      one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num) hw₁)
    set t : ℝ := 1 / Real.log w₁
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / Real.log 2 := hinv_le
    have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith only [Real.exp_one_lt_d9, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have hl := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at hl
    have ht_le2 : t ≤ 2 := ht_le.trans (by rw [div_le_iff₀ hlog2]; linarith only [hlog2_ge])
    have hexp : (1 + t) * (1 + 2 * t) * (1 + 2 * L₀ * t) =
        1 + (3 + 2 * L₀ + (2 + 6 * L₀) * t + 4 * L₀ * t ^ 2) * t := by ring
    have hcoef : 3 + 2 * L₀ + (2 + 6 * L₀) * t + 4 * L₀ * t ^ 2 ≤ L_M := by
      dsimp only [L_M]
      have h40 : 40 * (L₀ + 10) ≤ 40 * (L₀ + 10) / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        have hle1 : Real.log (2 : ℝ) ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
        nlinarith only [hle1, hL₀]
      have htsq : t ^ 2 ≤ 4 := by nlinarith only [ht_pos, ht_le2]
      have hlt_bound : 3 + 2 * L₀ + (2 + 6 * L₀) * t + 4 * L₀ * t ^ 2 ≤ 3 + 2 * L₀ + (2 + 6 * L₀) * 2 + 4 * L₀ * 4 := by
        nlinarith only [ht_le2, htsq, hL₀, ht_pos]
      linarith only [h40, hlt_bound, hL₀]
    have hrew1 : 1 + 2 * L₀ / Real.log w₁ = 1 + 2 * L₀ * t := by dsimp only [t]; ring
    have hrew2 : 1 + 2 / Real.log w₁ = 1 + 2 * t := by dsimp only [t]; ring
    have hrew3 : 1 + L_M / Real.log w₁ = 1 + L_M * t := by dsimp only [t]; ring
    rw [hrew1, hrew2, hrew3, hexp]
    nlinarith only [hcoef, ht_pos]
  rw [hLf_prod]
  refine (hprod_le_ann.trans hm).trans ?_
  have hfac_eq : Real.log (z : ℝ) / Real.log (w : ℝ) =
      (Real.log z₁ / Real.log w₁) * ((Real.log (z : ℝ) / Real.log z₁) * (Real.log w₁ / Real.log (w : ℝ))) := by
    field_simp [hlogw₁.ne', hlogz₁.ne', hlogw.ne']
  rw [hfac_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hlogz₁.le hlogw₁.le)
  calc (Real.log (z : ℝ) / Real.log z₁) * (Real.log w₁ / Real.log (w : ℝ)) * (1 + L₀ / Real.log (w : ℝ))
      ≤ (1 + 1 / Real.log w₁) * (1 + 2 / Real.log w₁) * (1 + 2 * L₀ / Real.log w₁) :=
        mul_le_mul (mul_le_mul hlogz_ratio hlogw_ratio (by positivity) (by positivity))
          (by linarith only [hL₀_le]) (by positivity) (by positivity)
    _ ≤ 1 + L_M / Real.log w₁ := hcomb

/-- Helper: `d ∈ subProds 1 (sortPrimaryPrimes P)` is primary, squarefree, and all its prime factors lie in `P`. -/
private lemma mem_subProds_one_spec (P : Finset GaussianInt)
    (hP : ∀ p ∈ P, IsPrimaryPrime p) {d : GaussianInt}
    (hd : d ∈ subProds 1 (sortPrimaryPrimes P)) :
    IsPrimary d ∧ gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ P := by
  have hL : ∀ p ∈ sortPrimaryPrimes P, IsPrimaryPrime p := fun p hp => hP p ((sortPrimaryPrimes_mem P).1 hp)
  have hnd : (sortPrimaryPrimes P).Nodup := sortPrimaryPrimes_nodup P
  have hsf : ∀ (d0 : GaussianInt) (hd0 : IsPrimary d0) (hsf0 : gSquarefree d0)
      (L : List GaussianInt), (∀ p ∈ L, IsPrimaryPrime p) → L.Nodup →
      (∀ p ∈ L, p ∉ gPrimeFactors d0) →
      ∀ d ∈ subProds d0 L, gSquarefree d := by
    intro d0 hd0 hsf0 L hLp hndL hdisj
    induction L generalizing d0 with
    | nil =>
      intro d hd; simp only [subProds, Finset.mem_singleton] at hd; subst hd; exact hsf0
    | cons p L ih =>
      intro d hd
      have hpp := hLp p (by simp)
      have hL' : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => hLp q (by simp [hq])
      have hp_not_L := (List.nodup_cons.1 hndL).1
      have hnd' := (List.nodup_cons.1 hndL).2
      have hdisj' : ∀ q ∈ L, q ∉ gPrimeFactors d0 := fun q hq => hdisj q (by simp [hq])
      simp only [subProds, Finset.mem_union] at hd
      rcases hd with h1 | h2
      · exact ih d0 hd0 hsf0 hL' hnd' hdisj' d h1
      · have hd0p : IsPrimary (primary (d0 * p)) :=
          isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
        have hsf_p : gSquarefree (primary (d0 * p)) := by
          refine ⟨isPrimary_ne_zero hd0p, fun q hq => ?_⟩
          have hqp := (mem_gPrimeFactors.1 hq).2.1
          rw [gPrimeFactors_primary, gPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
            gPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hq
          rw [gVal_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1)) hqp.2,
            gVal_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1) hqp.2]
          rcases hq with hq1 | hq2
          · have hneq : q ≠ p := fun heq => hdisj p (by simp) (heq ▸ hq1)
            have hv1 := hsf0.2 q hq1
            have hv2 : gVal p q = 0 := gVal_eq_zero_of_not_mem (isPrimary_ne_zero hpp.1) hqp
              (by rw [gPrimeFactors_prime hpp, Finset.mem_singleton]; exact hneq)
            omega
          · subst hq2
            have hv1 : gVal d0 q = 0 := gVal_eq_zero_of_not_mem (isPrimary_ne_zero hd0) hqp (hdisj q (by simp))
            have hv2 : gVal q q = 1 := gVal_self_of_prime hqp.2
            omega
        have hdisj_p : ∀ q ∈ L, q ∉ gPrimeFactors (primary (d0 * p)) := by
          intro q hq hmem
          rw [gPrimeFactors_primary, gPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
            gPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hmem
          rcases hmem with h1' | h2'
          · exact hdisj' q hq h1'
          · subst h2'; exact hp_not_L hq
        exact ih (primary (d0 * p)) hd0p hsf_p hL' hnd' hdisj_p d h2
  have h1 := mem_subProds_iff 1 isPrimary_one (sortPrimaryPrimes P) hL d hd
  refine ⟨h1.1, hsf 1 isPrimary_one ⟨one_ne_zero, fun p hp => by simp [gPrimeFactors_one] at hp⟩
    (sortPrimaryPrimes P) hL hnd (fun _ _ => by simp [gPrimeFactors_one]) d hd, fun p hp => ?_⟩
  have hmem := h1.2.2 hp
  rw [gPrimeFactors_one, Finset.empty_union, List.mem_toFinset, sortPrimaryPrimes_mem] at hmem
  exact hmem

/-- Gaussian Rosser–Iwaniec linear sieve upper bound for odd-norm primary primes with density `1 / gPhi d`. -/
theorem gaussian_linear_sieve_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α : Type*} (I : Finset α) (elem : α → GaussianInt)
      (P : Finset GaussianInt) (X D z : ℝ),
      0 ≤ X → 2 ≤ z → z ≤ D →
      (∀ p ∈ P, IsPrimaryPrime p ∧ 5 ≤ gnorm p ∧ (gnorm p : ℝ) ≤ z) →
      ((I.filter (fun x => ∀ p ∈ P, ¬ p ∣ elem x)).card : ℝ) ≤
        X * (∏ p ∈ P, (1 - 1 / ((gnorm p : ℝ) - 1))) *
          (sieveF (Real.log D / Real.log z) +
            C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z)) +
        ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ P),
          |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (gPhi d : ℝ)| := by
  obtain ⟨L_M, hLM, hmert⟩ := gaussian_mertens_list_bound
  obtain ⟨C, hC, hmain⟩ := linear_sieve_main_bounds L_M hLM
  refine ⟨C, hC, fun {α} I elem P X D z hX hz hzD hP => ?_⟩
  let L := sortPrimaryPrimes P
  let ω : GaussianInt → ℝ := fun d => if d = 0 then 0 else 1 / (gPhi d : ℝ)
  have hL_pp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).1
  have hL_g5 : ∀ p ∈ L, 5 ≤ gnorm p := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).2.1
  have hL_z : ∀ p ∈ L, (gnorm p : ℝ) ≤ z := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).2.2
  have hω_p : ∀ p ∈ L, ω p = 1 / ((gnorm p : ℝ) - 1) := by
    intro p hp
    have hpp := hL_pp p hp
    have h5 := hL_g5 p hp
    dsimp only [ω]
    rw [if_neg (isPrimary_ne_zero hpp.1), gPhi_prime hpp.2, Nat.cast_sub (by omega), Nat.cast_one]
  have hω_bd : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := by
    intro p hp
    rw [hω_p p hp]
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hL_g5 p hp
    exact ⟨div_nonneg zero_le_one (by linarith only [h5]), (div_lt_one (by linarith only [h5])).2 (by linarith only [h5])⟩
  have hω_mul : ∀ d p : GaussianInt, IsPrimary d → IsPrimaryPrime p → p ∉ gPrimeFactors d →
      ω (primary (d * p)) = ω d * ω p := by
    intro d p hd hpp hnot
    have hd0 := isPrimary_ne_zero hd
    have hp0 := isPrimary_ne_zero hpp.1
    have hdp0 : primary (d * p) ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hd0 hp0))
    have hcop : gCoprime d p := ⟨hd0, hp0, Finset.disjoint_right.2 fun q hq => by
      rw [gPrimeFactors_prime hpp, Finset.mem_singleton] at hq; rwa [hq]⟩
    dsimp only [ω]
    rw [if_neg hdp0, if_neg hd0, if_neg hp0, gPhi_primary, gPhi_mul_of_gCoprime hcop, Nat.cast_mul]
    ring
  have hMert_L : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) := by
    intro w₁ z₁ hw₁ hz₁
    have hcongr : (L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹) =
        (L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹) :=
      List.map_congr_left fun p hp => by rw [hω_p p (List.mem_filter.1 hp).1]
    rw [hcongr]
    exact hmert P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) w₁ z₁ hw₁ hz₁
  -- Connect Finset sift count to sieveUpperSum
  have hsift := (sieveUpperLower_sift_bounds I (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) elem D 1
    isPrimary_one L hL_pp (sortPrimaryPrimes_nodup P) (fun _ _ => by simp [gPrimeFactors_one])).1
  have hLHS : ∑ x ∈ I.filter (fun x => (1 : GaussianInt) ∣ elem x ∧ ∀ p ∈ L, ¬ p ∣ elem x), (1 : ℝ) =
      ((I.filter (fun x => ∀ p ∈ P, ¬ p ∣ elem x)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast congrArg Finset.card (by
      ext x; simp only [Finset.mem_filter, one_dvd, true_and, L, sortPrimaryPrimes_mem])
  rw [hLHS] at hsift
  let r : GaussianInt → ℝ := fun d => ((I.filter (fun x => d ∣ elem x)).card : ℝ) - X * ω d
  have hA_eq : (fun d => ∑ x ∈ I.filter (fun x => d ∣ elem x), (1 : ℝ)) = fun d => X * ω d + r d := by
    ext d; simp [r]
  rw [hA_eq, (sieveUpperLower_linear X ω r D 1 L).1,
    (sieveUpperLower_eq_mul_G ω hω_mul D 1 isPrimary_one L hL_pp (sortPrimaryPrimes_nodup P)
      (fun _ _ => by simp [gPrimeFactors_one])).1] at hsift
  have hω1 : ω 1 = 1 := by simp [ω, gPhi_one]
  rw [hω1, one_mul] at hsift
  have hrem := (abs_sieveUpperLower_le r D (by linarith only [hz, hzD]) 1 isPrimary_one L hL_pp
    (sortPrimaryPrimes_nodup P) (fun _ _ => by simp [gPrimeFactors_one])).1
  have hrem_sub : (subProds 1 L).filter (fun d => (gnorm d : ℝ) < (gnorm (1 : GaussianInt) : ℝ) * D) ⊆
      (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ P) := by
    intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hsp, hlt⟩
    rw [gnorm_one, Nat.cast_one, one_mul] at hlt
    rcases mem_subProds_one_spec P (fun p hp => (hP p hp).1) hsp with ⟨hdp, hsf, hpf⟩
    exact Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hdp, Nat.le_floor hlt.le⟩, hsf, hpf⟩
  have hrem_le : sieveUpperSum r D 1 L ≤
      ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ P),
        |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (gPhi d : ℝ)| := by
    refine (le_abs_self _).trans (hrem.trans ?_)
    have hcongr : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < (gnorm (1 : GaussianInt) : ℝ) * D), |r d| =
        ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < (gnorm (1 : GaussianInt) : ℝ) * D),
          |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (gPhi d : ℝ)| := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 := isPrimary_ne_zero (mem_subProds_one_spec P (fun p hp => (hP p hp).1) (Finset.mem_filter.1 hd).1).1
      dsimp only [r, ω]; rw [if_neg hd0]; ring_nf
    rw [hcongr]
    exact Finset.sum_le_sum_of_subset_of_nonneg hrem_sub fun _ _ _ => abs_nonneg _
  have hG_bd := (hmain ω L (fun p hp => by have := hL_g5 p hp; omega) hω_bd
    (sortPrimaryPrimes_pairwise P) hMert_L D z hz hzD hL_z).1
  have hG_le : sieveGPlus ω D L ≤ sieveV ω L * (sieveF (Real.log D / Real.log z) +
      C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus (Real.log D / Real.log z)) := by
    unfold sieveAPlus sievePhi at hG_bd; linarith only [hG_bd]
  have hV_eq : sieveV ω L = ∏ p ∈ P, (1 - 1 / ((gnorm p : ℝ) - 1)) := by
    rw [sieveV_sortPrimaryPrimes]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hω_p p ((sortPrimaryPrimes_mem P).2 hp)]
  rw [hV_eq] at hG_le
  have hX_G := mul_le_mul_of_nonneg_left hG_le hX
  linarith only [hsift, hX_G, hrem_le]

/-- Gaussian Rosser–Iwaniec linear sieve lower bound for odd-norm primary primes with density `1 / gPhi d`. -/
theorem gaussian_linear_sieve_lower :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α : Type*} (I : Finset α) (elem : α → GaussianInt)
      (P : Finset GaussianInt) (X D z : ℝ),
      0 ≤ X → 2 ≤ z → z ≤ D →
      (∀ p ∈ P, IsPrimaryPrime p ∧ 5 ≤ gnorm p ∧ (gnorm p : ℝ) ≤ z) →
      X * (∏ p ∈ P, (1 - 1 / ((gnorm p : ℝ) - 1))) *
          (sievef (Real.log D / Real.log z) -
            C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z)) -
        ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ P),
          |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (gPhi d : ℝ)| ≤
      ((I.filter (fun x => ∀ p ∈ P, ¬ p ∣ elem x)).card : ℝ) := by
  obtain ⟨L_M, hLM, hmert⟩ := gaussian_mertens_list_bound
  obtain ⟨C, hC, hmain⟩ := linear_sieve_main_bounds L_M hLM
  refine ⟨C, hC, fun {α} I elem P X D z hX hz hzD hP => ?_⟩
  let L := sortPrimaryPrimes P
  let ω : GaussianInt → ℝ := fun d => if d = 0 then 0 else 1 / (gPhi d : ℝ)
  have hL_pp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).1
  have hL_g5 : ∀ p ∈ L, 5 ≤ gnorm p := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).2.1
  have hL_z : ∀ p ∈ L, (gnorm p : ℝ) ≤ z := fun p hp => (hP p ((sortPrimaryPrimes_mem P).1 hp)).2.2
  have hω_p : ∀ p ∈ L, ω p = 1 / ((gnorm p : ℝ) - 1) := by
    intro p hp
    have hpp := hL_pp p hp
    have h5 := hL_g5 p hp
    dsimp only [ω]
    rw [if_neg (isPrimary_ne_zero hpp.1), gPhi_prime hpp.2, Nat.cast_sub (by omega), Nat.cast_one]
  have hω_bd : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := by
    intro p hp
    rw [hω_p p hp]
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hL_g5 p hp
    exact ⟨div_nonneg zero_le_one (by linarith only [h5]), (div_lt_one (by linarith only [h5])).2 (by linarith only [h5])⟩
  have hω_mul : ∀ d p : GaussianInt, IsPrimary d → IsPrimaryPrime p → p ∉ gPrimeFactors d →
      ω (primary (d * p)) = ω d * ω p := by
    intro d p hd hpp hnot
    have hd0 := isPrimary_ne_zero hd
    have hp0 := isPrimary_ne_zero hpp.1
    have hdp0 : primary (d * p) ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hd0 hp0))
    have hcop : gCoprime d p := ⟨hd0, hp0, Finset.disjoint_right.2 fun q hq => by
      rw [gPrimeFactors_prime hpp, Finset.mem_singleton] at hq; rwa [hq]⟩
    dsimp only [ω]
    rw [if_neg hdp0, if_neg hd0, if_neg hp0, gPhi_primary, gPhi_mul_of_gCoprime hcop, Nat.cast_mul]
    ring
  have hMert_L : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) := by
    intro w₁ z₁ hw₁ hz₁
    have hcongr : (L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹) =
        (L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹) :=
      List.map_congr_left fun p hp => by rw [hω_p p (List.mem_filter.1 hp).1]
    rw [hcongr]
    exact hmert P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) w₁ z₁ hw₁ hz₁
  have hsift := (sieveUpperLower_sift_bounds I (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) elem D 1
    isPrimary_one L hL_pp (sortPrimaryPrimes_nodup P) (fun _ _ => by simp [gPrimeFactors_one])).2
  have hRHS : ∑ x ∈ I.filter (fun x => (1 : GaussianInt) ∣ elem x ∧ ∀ p ∈ L, ¬ p ∣ elem x), (1 : ℝ) =
      ((I.filter (fun x => ∀ p ∈ P, ¬ p ∣ elem x)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast congrArg Finset.card (by
      ext x; simp only [Finset.mem_filter, one_dvd, true_and, L, sortPrimaryPrimes_mem])
  rw [hRHS] at hsift
  let r : GaussianInt → ℝ := fun d => ((I.filter (fun x => d ∣ elem x)).card : ℝ) - X * ω d
  have hA_eq : (fun d => ∑ x ∈ I.filter (fun x => d ∣ elem x), (1 : ℝ)) = fun d => X * ω d + r d := by
    ext d; simp [r]
  rw [hA_eq, (sieveUpperLower_linear X ω r D 1 L).2,
    (sieveUpperLower_eq_mul_G ω hω_mul D 1 isPrimary_one L hL_pp (sortPrimaryPrimes_nodup P)
      (fun _ _ => by simp [gPrimeFactors_one])).2] at hsift
  have hω1 : ω 1 = 1 := by simp [ω, gPhi_one]
  rw [hω1, one_mul] at hsift
  have hrem := (abs_sieveUpperLower_le r D (by linarith only [hz, hzD]) 1 isPrimary_one L hL_pp
    (sortPrimaryPrimes_nodup P) (fun _ _ => by simp [gPrimeFactors_one])).2
  have hrem_sub : (subProds 1 L).filter (fun d => (gnorm d : ℝ) < (gnorm (1 : GaussianInt) : ℝ) * D) ⊆
      (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ P) := by
    intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hsp, hlt⟩
    rw [gnorm_one, Nat.cast_one, one_mul] at hlt
    rcases mem_subProds_one_spec P (fun p hp => (hP p hp).1) hsp with ⟨hdp, hsf, hpf⟩
    exact Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hdp, Nat.le_floor hlt.le⟩, hsf, hpf⟩
  have hrem_ge : -(∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ P),
        |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (gPhi d : ℝ)|) ≤ sieveLowerSum r D 1 L := by
    have h1 : |sieveLowerSum r D 1 L| ≤
        ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ P),
          |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (gPhi d : ℝ)| := by
      refine hrem.trans ?_
      have hcongr : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < (gnorm (1 : GaussianInt) : ℝ) * D), |r d| =
          ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < (gnorm (1 : GaussianInt) : ℝ) * D),
            |((I.filter (fun x => d ∣ elem x)).card : ℝ) - X / (gPhi d : ℝ)| := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 := isPrimary_ne_zero (mem_subProds_one_spec P (fun p hp => (hP p hp).1) (Finset.mem_filter.1 hd).1).1
        dsimp only [r, ω]; rw [if_neg hd0]; ring_nf
      rw [hcongr]
      exact Finset.sum_le_sum_of_subset_of_nonneg hrem_sub fun _ _ _ => abs_nonneg _
    exact (abs_le.1 h1).1
  have hG_bd := (hmain ω L (fun p hp => by have := hL_g5 p hp; omega) hω_bd
    (sortPrimaryPrimes_pairwise P) hMert_L D z hz hzD hL_z).2
  have hG_ge : sieveV ω L * (sievef (Real.log D / Real.log z) -
      C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus (Real.log D / Real.log z)) ≤ sieveGMinus ω D L := by
    unfold sieveAMinus sievePsi at hG_bd; linarith only [hG_bd]
  have hV_eq : sieveV ω L = ∏ p ∈ P, (1 - 1 / ((gnorm p : ℝ) - 1)) := by
    rw [sieveV_sortPrimaryPrimes]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hω_p p ((sortPrimaryPrimes_mem P).2 hp)]
  rw [hV_eq] at hG_ge
  have hX_G := mul_le_mul_of_nonneg_left hG_ge hX
  linarith only [hsift, hX_G, hrem_ge]

end

end GaussianChen

