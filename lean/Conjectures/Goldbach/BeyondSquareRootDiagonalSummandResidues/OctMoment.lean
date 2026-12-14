import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctStart

/-!
The first and second moments of the majorant after one edge is averaged out.
The four-slot labeling separates the two copies of every remaining edge.
-/

namespace GBDiag.Oct
open Finset
open scoped BigOperators

variable {G : Type} [AddCommGroup G]

noncomputable def envelope (ρ : G → ℝ) (S : Finset Edge) (e : Edge) (v : Trip G) : ℝ :=
  if e ∈ S then ρ (∑ i, v i) else 1

theorem envelope_admissible {ρ : G → ℝ} {S : Finset Edge}
    {h : Edge → Trip G → ℝ} (hh : ∀ e v, |h e v| ≤ envelope ρ S e v) :
    Admissible ρ h := by
  intro e
  by_cases he : e ∈ S
  · left
    intro v
    simpa [envelope, he] using hh e v
  · right
    intro v
    simpa [envelope, he] using hh e v

variable [Fintype G]

theorem dens_envelope {ρ : G → ℝ} {S : Finset Edge} {h : Edge → Trip G → ℝ}
    (hh : ∀ e v, |h e v| ≤ envelope ρ S e v) (y : Trip G) :
    |dens h y| ≤ dens (envelope ρ S) y := by
  refine (abs_expect_le _ _).trans (expect_le_expect fun z _ => ?_)
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun e _ => hh e _)

variable {ρ : G → ℝ} {η : ℝ}

private theorem subgrid_envelope (hlf : Grid ρ η) (S : Finset Edge)
    {ι : Type} (s : Finset ι) (e : ι → Edge) (a : ι → Label)
    (ha : Set.InjOn a (↑s : Set ι)) :
    |(𝔼 X : Table G, ∏ i ∈ s, envelope ρ S (e i) (takeRow X (a i))) - 1| ≤ η := by
  let t := s.filter (fun i => e i ∈ S)
  have ht : Set.InjOn a (↑t : Set ι) := by
    exact ha.mono (fun _ h => (mem_filter.mp h).1)
  have heq (X : Table G) :
      (∏ i ∈ s, envelope ρ S (e i) (takeRow X (a i))) =
        ∏ l ∈ t.image a, ρ (∑ i, X (i, l i)) := by
    rw [prod_image ht]
    unfold t
    rw [prod_filter]
    rfl
  simp_rw [heq]
  exact hlf.2 _

theorem Grid.trip_mean (hlf : Grid ρ η) : (𝔼 y : Trip G, ρ (∑ i, y i)) ≤ 1 + η := by
  let a : Label := fun _ => (false, false)
  have hm := (abs_le.mp (hlf.2 {a})).2
  have h := two_averages (fun y : Trip G => ρ (∑ i, y i)) (fun _ _ => 1)
  simp only [dens, prod_const_one, expect_const univ_nonempty, one_pow, mul_one] at h
  rw [h]
  simp only [prod_singleton, a] at hm
  linarith

private theorem Grid.first_envelope (hlf : Grid ρ η) (S : Finset Edge) :
    |(𝔼 y, dens (envelope ρ S) y) - 1| ≤ η := by
  rw [one_average]
  refine subgrid_envelope hlf S (univ.erase origin) id (fun e => seedLabel (e,false)) ?_
  intro e _ e' _ he
  exact funext fun i => congrArg Prod.fst (congrFun he i)

private theorem Grid.second_envelope (hlf : Grid ρ η) (S : Finset Edge) :
    |(𝔼 y, (dens (envelope ρ S) y)^2) - 1| ≤ η := by
  have h := two_averages (fun _ => (1 : ℝ)) (envelope ρ S)
  simp only [one_mul] at h
  rw [h]
  exact subgrid_envelope hlf S _ Prod.fst seedLabel seedLabel_inj

theorem Grid.envelope_variance (hlf : Grid ρ η) (S : Finset Edge) :
    (𝔼 y, (dens (envelope ρ S) y - 1)^2) ≤ 3 * η := by
  have hu := (abs_le.mp (hlf.first_envelope S)).1
  have hv := (abs_le.mp (hlf.second_envelope S)).2
  have hid (t : ℝ) : (t - 1)^2 = t^2 - 2 * t + 1 := by ring
  simp_rw [hid]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const univ_nonempty]
  linarith

end GBDiag.Oct
