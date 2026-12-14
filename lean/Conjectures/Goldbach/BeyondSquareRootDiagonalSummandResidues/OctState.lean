import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctStart

/- Four-slot states from smooth's strong linear forms argument. Each coordinate
has two y slots and two z slots. The y copies become available one at a time.
All z slots in an active label belong to a single copy of the initial product. -/

namespace GBDiag.Oct.Clone
open Finset Function
open scoped BigOperators Classical

def shape (a : Label) : Edge := fun i => (a i).1

def Active (S : Finset (Fin 3)) (a : Label) : Prop :=
  ∃ b : Bool, ∀ i, if (a i).1 then (a i).2 = b else i ∈ S ∨ (a i).2 = false

def Hit (S : Finset (Fin 3)) (e : Edge) : Prop := ∃ i ∈ S, e i = true

variable {G : Type} [AddCommGroup G]

noncomputable def major (ρ : G → ℝ) (W : Finset Edge) (e : Edge) (v : Trip G) : ℝ :=
  if e ∈ W then ρ (∑ i, v i) else 1

noncomputable def factor (ρ : G → ℝ) (h : Edge → Trip G → ℝ)
    (W : Finset Edge) (S : Finset (Fin 3)) (a : Label) (v : Trip G) : ℝ :=
  if Active S a then
    if shape a = origin then ρ (∑ i, v i) - 1
    else if Hit S (shape a) then major ρ W (shape a) v else h (shape a) v
  else 1

noncomputable def value [Fintype G] (ρ : G → ℝ) (h : Edge → Trip G → ℝ)
    (W : Finset Edge) (S : Finset (Fin 3)) : ℝ :=
  𝔼 X : Table G, ∏ a : Label, factor ρ h W S a (takeRow X a)

variable {ρ : G → ℝ} {h : Edge → Trip G → ℝ} {W : Finset Edge}
    {S : Finset (Fin 3)} {a b : Label} {i : Fin 3}

theorem major_of_admissible (hh : Admissible ρ h) :
    ∃ W : Finset Edge, ∀ e v, |h e v| ≤ major ρ W e v := by
  refine ⟨univ.filter (fun e => ∀ v, |h e v| ≤ ρ (∑ i, v i)), fun e v => ?_⟩
  simp only [major, mem_filter, mem_univ, true_and]
  split
  · exact ‹∀ v : Trip G, |h e v| ≤ ρ (∑ i, v i)› v
  · rename_i hn
    exact (hh e).resolve_left hn v

theorem major_nonneg (hρ : ∀ x, 0 ≤ ρ x) (W : Finset Edge) (e : Edge) (v : Trip G) :
    0 ≤ major ρ W e v := by
  unfold major
  split
  · exact hρ _
  · exact zero_le_one

theorem shape_seed (t : Edge × Bool) : shape (seedLabel t) = t.1 := rfl

theorem active_seed (t : Edge × Bool) : Active ∅ (seedLabel t) := by
  refine ⟨t.2, fun i => ?_⟩
  simp only [seedLabel]
  by_cases hi : t.1 i = true <;> simp [hi]

theorem seed_of_active (ha : Active ∅ a) :
    ∃ b : Bool, seedLabel (shape a,b) = a := by
  obtain ⟨b,hb⟩ := ha
  refine ⟨b, funext fun j => Prod.ext rfl ?_⟩
  have hj := hb j
  simp only [seedLabel, shape]
  by_cases ht : (a j).1 = true
  · simp only [ht, ite_true] at hj ⊢
    exact hj.symm
  · simp only [ht, notMem_empty, false_or] at hj ⊢
    exact hj.symm

private theorem insert_hit (e : Edge) :
    Hit (insert i S) e ↔ e i = true ∨ Hit S e := by
  simp [Hit]

/-- Changing one y slot and activating its copy has no effect on the
function of the three selected inputs. -/
theorem factor_copy (ha : a i = (false,false)) (hb : (b i).1 = false)
    (he : ∀ j, j ≠ i → b j = a j)
    (ρ : G → ℝ) (h : Edge → Trip G → ℝ) (W : Finset Edge)
    (S : Finset (Fin 3)) (v : Trip G) :
    factor ρ h W (insert i S) b v = factor ρ h W S a v := by
  have hs : shape b = shape a := by
    ext j
    by_cases hij : j = i
    · subst j
      simp only [shape,ha,hb]
    · simp only [shape,he j hij]
  have ht : Active (insert i S) b ↔ Active S a := by
    unfold Active
    refine exists_congr fun c => forall_congr' fun j => ?_
    by_cases hij : j = i
    · subst j
      simp [ha,hb]
    · simp only [he j hij, mem_insert, hij, false_or]
  have hf : shape a i = false := by simp only [shape,ha]
  simp only [factor, ht, hs, insert_hit, hf, Bool.false_eq_true, false_or]

theorem factor_unused (hi : i ∉ S) (ha : a i = (false,true))
    (ρ : G → ℝ) (h : Edge → Trip G → ℝ) (W : Finset Edge) (v : Trip G) :
    factor ρ h W S a v = 1 := by
  have hn : ¬ Active S a := by
    rintro ⟨b,hb⟩
    simpa [ha,hi] using hb i
  exact ite_eq_right hn

private theorem active_z (ha : (a i).1 = true) :
    Active (insert i S) a ↔ Active S a := by
  unfold Active
  refine exists_congr fun b => forall_congr' fun j => ?_
  by_cases hij : j = i
  · subst j
    simp [ha]
  · simp only [mem_insert,hij,false_or]

private theorem nonorigin (ha : (a i).1 = true) : shape a ≠ origin := by
  intro he
  have h : shape a i = origin i := congrFun he i
  simp [origin, shape, ha] at h

theorem factor_z (ha : (a i).1 = true)
    (ρ : G → ℝ) (h : Edge → Trip G → ℝ) (W : Finset Edge)
    (S : Finset (Fin 3)) (v : Trip G) :
    factor ρ h W (insert i S) a v =
      if Active S a ∧ shape a ∈ W then ρ (∑ j, v j) else 1 := by
  have ht : Hit (insert i S) (shape a) := ⟨i,mem_insert_self ..,ha⟩
  simp only [factor,active_z ha,nonorigin ha,ite_false,ht,ite_true,major,ite_and]

theorem factor_le (ha : (a i).1 = true)
    (hh : ∀ e v, |h e v| ≤ major ρ W e v) (S : Finset (Fin 3)) (v : Trip G) :
    |factor ρ h W S a v| ≤ factor ρ h W (insert i S) a v := by
  have ht : Hit (insert i S) (shape a) := ⟨i,mem_insert_self ..,ha⟩
  simp only [factor,active_z ha,nonorigin ha,ite_false,ht,ite_true]
  by_cases hu : Active S a
  · rw [ite_eq_left hu,ite_eq_left hu]
    split
    · exact (abs_of_nonneg ((abs_nonneg _).trans (hh _ _))).le
    · exact hh _ _
  · simp [hu]

end GBDiag.Oct.Clone
