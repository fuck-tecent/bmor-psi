import Conjectures.Erdos.P838.PosetBand

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α : Type*} {s : Finset α}

def reversal (u v : α → ℝ) (i j : α) : Prop := u i < u j ∧ v j < v i

def cellOrder (i j : ℕ × ℕ) : Prop := i.1 < j.1 ∧ j.2 < i.2

def cell (u v : α → ℝ) (bu bv : ℝ → ℕ) (i : α) : ℕ × ℕ := (bu (u i), bv (v i))

def crossReversal (u v : α → ℝ) (f : α → ℕ × ℕ) (i j : α) : Prop :=
  reversal u v i j ∧ f i ≠ f j

theorem reversal_strict (u v : α → ℝ) : StrictOn s (reversal u v) := by
  refine ⟨fun _ _ h => lt_irrefl _ h.1, fun _ _ _ _ _ _ h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

theorem cellOrder_strict (t : Finset (ℕ × ℕ)) : StrictOn t cellOrder := by
  refine ⟨fun _ _ h => lt_irrefl _ h.1, fun _ _ _ _ _ _ h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

theorem cellOrder_lifts_reversal {u v : α → ℝ} {bu bv : ℝ → ℕ}
    (hu : Monotone bu) (hv : Monotone bv) {i j : α}
    (h : cellOrder (cell u v bu bv i) (cell u v bu bv j)) : reversal u v i j :=
  ⟨lt_of_not_ge fun hn => (not_lt_of_ge (hu hn)) h.1,
    lt_of_not_ge fun hn => (not_lt_of_ge (hv hn)) h.2⟩

theorem cellOrder_lifts_crossReversal {u v : α → ℝ} {bu bv : ℝ → ℕ}
    (hu : Monotone bu) (hv : Monotone bv) {i j : α}
    (h : cellOrder (cell u v bu bv i) (cell u v bu bv j)) :
    crossReversal u v (cell u v bu bv) i j :=
  ⟨cellOrder_lifts_reversal hu hv h, fun he => lt_irrefl _ (he ▸ h.1)⟩

theorem crossReversal_strict {u v : α → ℝ} {bu bv : ℝ → ℕ}
    (hu : Monotone bu) (hv : Monotone bv) : StrictOn s (crossReversal u v (cell u v bu bv)) := by
  refine ⟨fun _ _ h => h.2 rfl, ?_⟩
  intro i hi j hj k hk hij hjk
  refine ⟨(reversal_strict u v).2 i hi j hj k hk hij.1 hjk.1, ?_⟩
  intro h
  have e₁ := congrArg Prod.fst h
  have e₂ := congrArg Prod.snd h
  exact hij.2 (Prod.ext
    (le_antisymm (hu hij.1.1.le) ((hu hjk.1.1.le).trans_eq e₁.symm))
    (le_antisymm (e₂.trans_le (hv hjk.1.2.le)) (hv hij.1.2.le)))

theorem crossReversal_height {u v : α → ℝ} {f : α → ℕ × ℕ} {H : ℕ}
    (hh : ∀ C ∈ chains s (reversal u v), C.card ≤ H)
    (C : Finset α) (hC : C ∈ chains s (crossReversal u v f)) : C.card ≤ H := by
  obtain ⟨hsub, hp⟩ := mem_chains.mp hC
  exact hh C (mem_chains.mpr ⟨hsub, fun i hi j hj hne => (hp hi hj hne).imp And.left And.left⟩)

theorem same_track_increasing {u v : α → ℝ} (hv : Set.InjOn v (s : Set α))
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hu : u i < u j)
    (h : endingRank s (reversal u v) i = endingRank s (reversal u v) j) : v i < v j := by
  rcases lt_trichotomy (v i) (v j) with hlt | heq | hgt
  · exact hlt
  · exact (hu.ne (congrArg u (hv hi hj heq))).elim
  · have hlt := endingRank_lt_of_rel (reversal_strict u v) hi hj ⟨hu, hgt⟩
    exact (hlt.ne h).elim

def correctionSymbol {R : α → α → Prop} (s : Finset α)
    (l a : α → ℝ) (t : ℝ) (i : α) : ℕ :=
  if t ∈ Set.Ico (l i) (l i + a i) then 0 else endingRank s R i

theorem correctionSymbol_le_height {R : α → α → Prop} {H : ℕ}
    (hR : StrictOn s R) (hh : ∀ C ∈ chains s R, C.card ≤ H)
    (l a : α → ℝ) (t : ℝ) {i : α} (hi : i ∈ s) : correctionSymbol (R := R) s l a t i ≤ H := by
  unfold correctionSymbol
  split_ifs
  · exact Nat.zero_le _
  · exact endingRank_le_height hR hh hi

theorem correctionSymbol_separates {R : α → α → Prop} {l a : α → ℝ} (t : ℝ)
    (hR : StrictOn s R)
    (hl : ∀ i ∈ s, ∀ j ∈ s, R i j → l i + a i ≤ l j)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : R i j) :
    correctionSymbol (R := R) s l a t i ≠ correctionSymbol (R := R) s l a t j := by
  unfold correctionSymbol
  split_ifs with hit hjt hjt
  · linarith [hit.2, hjt.1, hl i hi j hj hij]
  · exact (endingRank_pos j).ne
  · exact (endingRank_pos i).ne'
  · exact (endingRank_lt_of_rel hR hi hj hij).ne

end Erdos838.Poset
