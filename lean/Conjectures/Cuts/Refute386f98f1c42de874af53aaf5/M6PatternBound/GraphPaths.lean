import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound.Blueprint

/-!
# M6 Submodule 2a: Girth Lemmas, 2-Core Pruning, and General Degree-2 Trails

Provides:
- `revPath`, `isImmersedPath_rev`, `girthGe_three_no_loops`, `girthGe_three_no_parallel`
- `cyclicallyImmersed_of_two_immersed`, `immersed_repeat_dist`
- `subVerts`, `subOut`, `subDeg`, `sum_subDeg`, `core_exists`
- General maximal degree-2 trails `trailTo E Vcut e` for any cut set `Vcut` outside
  which every vertex of `E` has degree 2 (reused by both `Moore` and `ThinGraph`)
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section GirthAndPaths

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

lemma getElem_congr_idx {α : Type} {l : List α} {i j : ℕ} (h : i = j) (hi : i < l.length) :
    l[i]'hi = l[j]'(h ▸ hi) := by
  subst h; rfl

/-- Reverse a path of oriented edges in `Γ`. -/
def revPath {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ)) : List (OrientedEdge Γ) :=
  (p.map OrientedEdge.rev).reverse

lemma revPath_length {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ)) :
    (revPath p).length = p.length := by
  simp [revPath]

lemma revPath_revPath {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ)) :
    revPath (revPath p) = p := by
  simp [revPath, List.map_reverse, List.map_map, Function.comp_def]

lemma revPath_getElem {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ))
    (i : ℕ) (hi : i < (revPath p).length) :
    (revPath p)[i]'hi =
      (p[p.length - 1 - i]'(by rw [revPath_length] at hi; omega)).rev := by
  simp only [revPath, List.getElem_reverse, List.length_map, List.getElem_map]

lemma isImmersedPath_rev {Γ : LabeledGraph S V} {p : List (OrientedEdge Γ)}
    (hp : IsImmersedPath Γ p) :
    IsImmersedPath Γ (revPath p) := by
  have hne : revPath p ≠ [] := by
    intro h
    have hlen : (revPath p).length = 0 := by rw [h]; rfl
    rw [revPath_length, List.length_eq_zero_iff] at hlen
    exact hp.1.1 hlen
  refine ⟨⟨hne, ?_⟩, ?_⟩
  · intro i hi
    rw [revPath_getElem p (i + 1) hi, revPath_getElem p i (Nat.lt_of_succ_lt hi)]
    rw [revPath_length] at hi
    have hstep := hp.1.2 (p.length - 1 - (i + 1)) (by omega)
    have hidx : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
    simp only [OrientedEdge.rev]
    rw [← getElem_congr_idx hidx (by omega)]
    exact hstep.symm
  · intro i hi
    rw [revPath_getElem p (i + 1) hi, revPath_getElem p i (Nat.lt_of_succ_lt hi)]
    rw [revPath_length] at hi
    have himm := hp.2 (p.length - 1 - (i + 1)) (by omega)
    have hidx : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
    simp only [OrientedEdge.rev, invLetter_invLetter]
    intro heq
    apply himm
    rw [getElem_congr_idx hidx (by omega)]
    exact heq.symm

lemma girthGe_three_no_loops {Γ : LabeledGraph S V} {L : ℕ}
    (hL : 3 ≤ L) (hG : GirthGe Γ L) (e : OrientedEdge Γ) :
    e.src ≠ e.dst := by
  intro heq
  exact girthGe_two_no_loops (girthGe_mono (by omega) hG) e.src e.letter (heq ▸ e.hstep)

lemma girthGe_three_no_parallel {Γ : LabeledGraph S V} {L : ℕ}
    (hL : 3 ≤ L) (hG : GirthGe Γ L) (e₁ e₂ : OrientedEdge Γ)
    (hs : e₁.src = e₂.src) (hd : e₁.dst = e₂.dst) :
    e₁ = e₂ := by
  by_contra hne
  have hlne : e₁.letter ≠ e₂.letter := fun hl => hne (OrientedEdge.ext hs hl)
  have hcyc : IsCyclicallyImmersed Γ [e₁, e₂.rev] := by
    refine ⟨⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa [OrientedEdge.rev] using hd.symm
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, OrientedEdge.rev]
      intro hinv
      have h2 := congrArg invLetter hinv
      simp at h2
      exact hlne h2.symm
    · intro _
      refine ⟨by simpa [OrientedEdge.rev] using hs, ?_⟩
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one,
        List.getElem_cons_zero, List.getElem_cons_succ, OrientedEdge.rev, invLetter_invLetter]
      exact hlne
  have hlen := hG [e₁, e₂.rev] hcyc
  simp at hlen
  omega

lemma girthGe_three_no_antiparallel {Γ : LabeledGraph S V} {L : ℕ}
    (hL : 3 ≤ L) (hG : GirthGe Γ L) (e₁ e₂ : OrientedEdge Γ)
    (h1 : e₁.src = e₂.dst) (h2 : e₁.dst = e₂.src) :
    e₁ = e₂.rev :=
  girthGe_three_no_parallel hL hG e₁ e₂.rev h1 h2

/-- Any nonempty immersed closed path contains a cyclically immersed closed path
    of no greater length (by iteratively stripping matching inverse endpoints). -/
lemma cyclicallyImmersed_of_immersed_closed {Γ : LabeledGraph S V} :
    ∀ (n : ℕ) (p : List (OrientedEdge Γ)),
      p.length ≤ n →
      IsImmersedPath Γ p →
      (∀ h : 0 < p.length, (p[0]'h).src = (p[p.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).dst) →
      ∃ γ : List (OrientedEdge Γ), IsCyclicallyImmersed Γ γ ∧ γ.length ≤ p.length
  | 0, p, hlen, hp, _ => by
      have : p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      exact absurd this hp.1.1
  | n + 1, p, hlen, hp, hcl => by
      have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1.1
      by_cases hwrap :
          (p[0]'hpos).letter ≠
            invLetter (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).letter
      · exact ⟨p, ⟨hp, fun _ => ⟨hcl hpos, hwrap⟩⟩, le_rfl⟩
      · have hweq : (p[0]'hpos).letter =
            invLetter (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).letter :=
          Classical.not_not.mp hwrap
        have hrev : p[0]'hpos = (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).rev :=
          OrientedEdge.ext (hcl hpos) hweq
        have hlen_ge3 : 3 ≤ p.length := by
          by_contra hlt
          have h12 : p.length = 1 ∨ p.length = 2 := by omega
          rcases h12 with h1 | h2
          · have h0 : p[0]'hpos = p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) :=
              getElem_congr_idx (by omega) hpos
            rw [h0] at hrev
            exact OrientedEdge.rev_ne_self _ hrev.symm
          · have hstep := hp.2 0 (by omega)
            have h1eq : p[1]'(by omega) = p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) :=
              getElem_congr_idx (by omega) (by omega)
            rw [h1eq] at hstep
            have hinv : (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).letter =
                invLetter (p[0]'hpos).letter := by
              have := congrArg invLetter hweq
              simpa using this.symm
            exact hstep hinv
        let q : List (OrientedEdge Γ) := (p.drop 1).take (p.length - 2)
        have hq_len : q.length = p.length - 2 := by
          simp only [q, List.length_take, List.length_drop]
          omega
        have hq_get : ∀ (i : ℕ) (hi : i < q.length),
            q[i]'hi = p[i + 1]'(by omega) := by
          intro i hi
          simp only [q, List.getElem_take, List.getElem_drop]
          exact getElem_congr_idx (by omega) (by omega)
        have hq_imm : IsImmersedPath Γ q := by
          refine ⟨⟨List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩
          · intro i hi
            rw [hq_get (i + 1) hi, hq_get i (Nat.lt_of_succ_lt hi)]
            exact hp.1.2 (i + 1) (by omega)
          · intro i hi
            rw [hq_get (i + 1) hi, hq_get i (Nat.lt_of_succ_lt hi)]
            exact hp.2 (i + 1) (by omega)
        have hq_cl : ∀ hq0 : 0 < q.length,
            (q[0]'hq0).src = (q[q.length - 1]'(Nat.sub_lt hq0 Nat.zero_lt_one)).dst := by
          intro hq0
          rw [hq_get 0 hq0, hq_get (q.length - 1) (Nat.sub_lt hq0 Nat.zero_lt_one)]
          have h1 := hp.1.2 0 (by omega)
          have h2 := hp.1.2 (p.length - 2) (by omega)
          have hdst0 : (p[0]'hpos).dst = (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).src := by
            have := congrArg OrientedEdge.dst hrev
            simpa [OrientedEdge.rev] using this
          have hlast_eq : (p[q.length - 1 + 1]'(by omega)).dst =
              (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).src := by
            rw [getElem_congr_idx (show q.length - 1 + 1 = p.length - 2 by omega) (by omega)]
            rw [← h2]
            exact congrArg OrientedEdge.src
              (getElem_congr_idx (show p.length - 2 + 1 = p.length - 1 by omega) (by omega))
          exact h1.trans (hdst0.trans hlast_eq.symm)
        obtain ⟨γ, hγ, hγlen⟩ := cyclicallyImmersed_of_immersed_closed n q (by omega) hq_imm hq_cl
        exact ⟨γ, hγ, by omega⟩

/-- Two distinct immersed paths with the same endpoints yield a cyclically immersed closed
    path of length at most `p₁.length + p₂.length`. -/
lemma cyclicallyImmersed_of_two_immersed {Γ : LabeledGraph S V} :
    ∀ (n : ℕ) (p₁ p₂ : List (OrientedEdge Γ)),
      p₁.length + p₂.length ≤ n →
      IsImmersedPath Γ p₁ → IsImmersedPath Γ p₂ →
      p₁ ≠ p₂ →
      (∀ (h1 : 0 < p₁.length) (h2 : 0 < p₂.length), (p₁[0]'h1).src = (p₂[0]'h2).src) →
      (∀ (h1 : 0 < p₁.length) (h2 : 0 < p₂.length),
        (p₁[p₁.length - 1]'(Nat.sub_lt h1 Nat.zero_lt_one)).dst =
        (p₂[p₂.length - 1]'(Nat.sub_lt h2 Nat.zero_lt_one)).dst) →
      ∃ γ : List (OrientedEdge Γ), IsCyclicallyImmersed Γ γ ∧ γ.length ≤ p₁.length + p₂.length
  | 0, p₁, _, hsum, hp₁, _, _, _, _ => by
      have hpos : 0 < p₁.length := List.length_pos_iff.mpr hp₁.1.1
      omega
  | n + 1, p₁, p₂, hsum, hp₁, hp₂, hne, hsrc, hdst => by
      have hpos1 : 0 < p₁.length := List.length_pos_iff.mpr hp₁.1.1
      have hpos2 : 0 < p₂.length := List.length_pos_iff.mpr hp₂.1.1
      by_cases hhead : p₁[0]'hpos1 = p₂[0]'hpos2
      · by_cases hl1 : p₁.length = 1
        · have hl2 : 2 ≤ p₂.length := by
            by_contra hlt
            have hl2eq : p₂.length = 1 := by omega
            apply hne
            cases p₁ with
            | nil => simp at hl1
            | cons a t1 =>
              cases t1 with
              | cons _ _ => simp at hl1
              | nil =>
                cases p₂ with
                | nil => simp at hl2eq
                | cons b t2 =>
                  cases t2 with
                  | cons _ _ => simp at hl2eq
                  | nil => simpa using hhead
          let q := p₂.drop 1
          have hq_len : q.length = p₂.length - 1 := by simp [q]
          have hq_get : ∀ i hi, q[i]'hi = p₂[i + 1]'(by omega) := by
            intro i hi; simp only [q, List.getElem_drop]
            exact getElem_congr_idx (by omega) (by omega)
          have hq_imm : IsImmersedPath Γ q := by
            refine ⟨⟨List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩
            · intro i hi; rw [hq_get (i + 1) hi, hq_get i (Nat.lt_of_succ_lt hi)]; exact hp₂.1.2 (i + 1) (by omega)
            · intro i hi; rw [hq_get (i + 1) hi, hq_get i (Nat.lt_of_succ_lt hi)]; exact hp₂.2 (i + 1) (by omega)
          have hq_cl : ∀ hq0 : 0 < q.length,
              (q[0]'hq0).src = (q[q.length - 1]'(Nat.sub_lt hq0 Nat.zero_lt_one)).dst := by
            intro hq0
            rw [hq_get 0 hq0, hq_get (q.length - 1) (Nat.sub_lt hq0 Nat.zero_lt_one)]
            have h1 := hp₂.1.2 0 (by omega)
            have h2 := hdst hpos1 hpos2
            have h0eq : (p₁[p₁.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)).dst = (p₂[0]'hpos2).dst := by
              rw [getElem_congr_idx (show p₁.length - 1 = 0 by omega) (Nat.sub_lt hpos1 Nat.zero_lt_one), hhead]
            rw [getElem_congr_idx (show q.length - 1 + 1 = p₂.length - 1 by omega) (by omega)]
            exact h1.trans (h0eq.symm.trans h2)
          obtain ⟨γ, hγ, hγlen⟩ := cyclicallyImmersed_of_immersed_closed q.length q le_rfl hq_imm hq_cl
          exact ⟨γ, hγ, by omega⟩
        · by_cases hl2 : p₂.length = 1
          · let q := p₁.drop 1
            have hq_len : q.length = p₁.length - 1 := by simp [q]
            have hq_get : ∀ i hi, q[i]'hi = p₁[i + 1]'(by omega) := by
              intro i hi; simp only [q, List.getElem_drop]
              exact getElem_congr_idx (by omega) (by omega)
            have hq_imm : IsImmersedPath Γ q := by
              refine ⟨⟨List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩
              · intro i hi; rw [hq_get (i + 1) hi, hq_get i (Nat.lt_of_succ_lt hi)]; exact hp₁.1.2 (i + 1) (by omega)
              · intro i hi; rw [hq_get (i + 1) hi, hq_get i (Nat.lt_of_succ_lt hi)]; exact hp₁.2 (i + 1) (by omega)
            have hq_cl : ∀ hq0 : 0 < q.length,
                (q[0]'hq0).src = (q[q.length - 1]'(Nat.sub_lt hq0 Nat.zero_lt_one)).dst := by
              intro hq0
              rw [hq_get 0 hq0, hq_get (q.length - 1) (Nat.sub_lt hq0 Nat.zero_lt_one)]
              have h1 := hp₁.1.2 0 (by omega)
              have h2 := hdst hpos1 hpos2
              have h0eq : (p₂[p₂.length - 1]'(Nat.sub_lt hpos2 Nat.zero_lt_one)).dst = (p₁[0]'hpos1).dst := by
                rw [getElem_congr_idx (show p₂.length - 1 = 0 by omega) (Nat.sub_lt hpos2 Nat.zero_lt_one), ← hhead]
              rw [getElem_congr_idx (show q.length - 1 + 1 = p₁.length - 1 by omega) (by omega)]
              exact h1.trans (h0eq.symm.trans h2.symm)
            obtain ⟨γ, hγ, hγlen⟩ := cyclicallyImmersed_of_immersed_closed q.length q le_rfl hq_imm hq_cl
            exact ⟨γ, hγ, by omega⟩
          · let q₁ := p₁.drop 1
            let q₂ := p₂.drop 1
            have hq1_len : q₁.length = p₁.length - 1 := by simp [q₁]
            have hq2_len : q₂.length = p₂.length - 1 := by simp [q₂]
            have hq1_get : ∀ i hi, q₁[i]'hi = p₁[i + 1]'(by omega) := by
              intro i hi; simp only [q₁, List.getElem_drop]
              exact getElem_congr_idx (by omega) (by omega)
            have hq2_get : ∀ i hi, q₂[i]'hi = p₂[i + 1]'(by omega) := by
              intro i hi; simp only [q₂, List.getElem_drop]
              exact getElem_congr_idx (by omega) (by omega)
            have hq1_imm : IsImmersedPath Γ q₁ := by
              refine ⟨⟨List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩
              · intro i hi; rw [hq1_get (i + 1) hi, hq1_get i (Nat.lt_of_succ_lt hi)]; exact hp₁.1.2 (i + 1) (by omega)
              · intro i hi; rw [hq1_get (i + 1) hi, hq1_get i (Nat.lt_of_succ_lt hi)]; exact hp₁.2 (i + 1) (by omega)
            have hq2_imm : IsImmersedPath Γ q₂ := by
              refine ⟨⟨List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩
              · intro i hi; rw [hq2_get (i + 1) hi, hq2_get i (Nat.lt_of_succ_lt hi)]; exact hp₂.1.2 (i + 1) (by omega)
              · intro i hi; rw [hq2_get (i + 1) hi, hq2_get i (Nat.lt_of_succ_lt hi)]; exact hp₂.2 (i + 1) (by omega)
            have hq_ne : q₁ ≠ q₂ := by
              intro heq
              apply hne
              cases p₁ with
              | nil => exact absurd rfl hp₁.1.1
              | cons a t1 =>
                cases p₂ with
                | nil => exact absurd rfl hp₂.1.1
                | cons b t2 =>
                  simp only [List.getElem_cons_zero] at hhead
                  simp only [q₁, q₂, List.drop_succ_cons, List.drop_zero] at heq
                  rw [hhead, heq]
            have hq_src : ∀ (h1 : 0 < q₁.length) (h2 : 0 < q₂.length), (q₁[0]'h1).src = (q₂[0]'h2).src := by
              intro h1 h2
              rw [hq1_get 0 h1, hq2_get 0 h2, hp₁.1.2 0 (by omega), hp₂.1.2 0 (by omega), hhead]
            have hq_dst : ∀ (h1 : 0 < q₁.length) (h2 : 0 < q₂.length),
                (q₁[q₁.length - 1]'(Nat.sub_lt h1 Nat.zero_lt_one)).dst =
                (q₂[q₂.length - 1]'(Nat.sub_lt h2 Nat.zero_lt_one)).dst := by
              intro h1 h2
              rw [hq1_get (q₁.length - 1) (Nat.sub_lt h1 Nat.zero_lt_one),
                hq2_get (q₂.length - 1) (Nat.sub_lt h2 Nat.zero_lt_one),
                getElem_congr_idx (show q₁.length - 1 + 1 = p₁.length - 1 by omega) (by omega),
                getElem_congr_idx (show q₂.length - 1 + 1 = p₂.length - 1 by omega) (by omega)]
              exact hdst hpos1 hpos2
            obtain ⟨γ, hγ, hγlen⟩ := cyclicallyImmersed_of_two_immersed n q₁ q₂ (by omega)
              hq1_imm hq2_imm hq_ne hq_src hq_dst
            exact ⟨γ, hγ, by omega⟩
      · by_cases hlast :
            p₁[p₁.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one) =
            p₂[p₂.length - 1]'(Nat.sub_lt hpos2 Nat.zero_lt_one)
        · by_cases hl1 : p₁.length = 1
          · have hl2 : 2 ≤ p₂.length := by
              by_contra hlt
              have hl2eq : p₂.length = 1 := by omega
              have h01 := getElem_congr_idx (show 0 = p₁.length - 1 by omega) hpos1
              have h02 := getElem_congr_idx (show 0 = p₂.length - 1 by omega) hpos2
              exact hhead (h01.trans (hlast.trans h02.symm))
            let q := p₂.take (p₂.length - 1)
            have hq_len : q.length = p₂.length - 1 := by simp [q]
            have hq_get : ∀ (i : ℕ) (hi : i < q.length), q[i]'hi = p₂[i]'(by rw [hq_len] at hi; omega) := by
              intro i hi; simp [q]
            have hq_imm : IsImmersedPath Γ q := by
              refine ⟨⟨List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩
              · intro i hi; rw [hq_get (i + 1) hi, hq_get i (Nat.lt_of_succ_lt hi)]; exact hp₂.1.2 i (by omega)
              · intro i hi; rw [hq_get (i + 1) hi, hq_get i (Nat.lt_of_succ_lt hi)]; exact hp₂.2 i (by omega)
            have hq_cl : ∀ hq0 : 0 < q.length,
                (q[0]'hq0).src = (q[q.length - 1]'(Nat.sub_lt hq0 Nat.zero_lt_one)).dst := by
              intro hq0
              rw [hq_get 0 hq0, hq_get (q.length - 1) (Nat.sub_lt hq0 Nat.zero_lt_one)]
              have h1 := hp₂.1.2 (p₂.length - 2) (by omega)
              have h01 := getElem_congr_idx (show 0 = p₁.length - 1 by omega) hpos1
              rw [getElem_congr_idx (show q.length - 1 = p₂.length - 2 by omega) (by omega)]
              calc (p₂[0]'hpos2).src
                  = (p₁[0]'hpos1).src := (hsrc hpos1 hpos2).symm
                _ = (p₁[p₁.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)).src := congrArg OrientedEdge.src h01
                _ = (p₂[p₂.length - 1]'(Nat.sub_lt hpos2 Nat.zero_lt_one)).src := congrArg OrientedEdge.src hlast
                _ = (p₂[p₂.length - 2 + 1]'(by omega)).src :=
                    congrArg OrientedEdge.src (getElem_congr_idx (show p₂.length - 1 = p₂.length - 2 + 1 by omega) (by omega))
                _ = (p₂[p₂.length - 2]'(by omega)).dst := h1
            obtain ⟨γ, hγ, hγlen⟩ := cyclicallyImmersed_of_immersed_closed q.length q le_rfl hq_imm hq_cl
            exact ⟨γ, hγ, by omega⟩
          · by_cases hl2 : p₂.length = 1
            · let q := p₁.take (p₁.length - 1)
              have hq_len : q.length = p₁.length - 1 := by simp [q]
              have hq_get : ∀ (i : ℕ) (hi : i < q.length), q[i]'hi = p₁[i]'(by rw [hq_len] at hi; omega) := by
                intro i hi; simp [q]
              have hq_imm : IsImmersedPath Γ q := by
                refine ⟨⟨List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩
                · intro i hi; rw [hq_get (i + 1) hi, hq_get i (Nat.lt_of_succ_lt hi)]; exact hp₁.1.2 i (by omega)
                · intro i hi; rw [hq_get (i + 1) hi, hq_get i (Nat.lt_of_succ_lt hi)]; exact hp₁.2 i (by omega)
              have hq_cl : ∀ hq0 : 0 < q.length,
                  (q[0]'hq0).src = (q[q.length - 1]'(Nat.sub_lt hq0 Nat.zero_lt_one)).dst := by
                intro hq0
                rw [hq_get 0 hq0, hq_get (q.length - 1) (Nat.sub_lt hq0 Nat.zero_lt_one)]
                have h1 := hp₁.1.2 (p₁.length - 2) (by omega)
                have h02 := getElem_congr_idx (show 0 = p₂.length - 1 by omega) hpos2
                rw [getElem_congr_idx (show q.length - 1 = p₁.length - 2 by omega) (by omega)]
                calc (p₁[0]'hpos1).src
                    = (p₂[0]'hpos2).src := hsrc hpos1 hpos2
                  _ = (p₂[p₂.length - 1]'(Nat.sub_lt hpos2 Nat.zero_lt_one)).src := congrArg OrientedEdge.src h02
                  _ = (p₁[p₁.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)).src := congrArg OrientedEdge.src hlast.symm
                  _ = (p₁[p₁.length - 2 + 1]'(by omega)).src :=
                      congrArg OrientedEdge.src (getElem_congr_idx (show p₁.length - 1 = p₁.length - 2 + 1 by omega) (by omega))
                  _ = (p₁[p₁.length - 2]'(by omega)).dst := h1
              obtain ⟨γ, hγ, hγlen⟩ := cyclicallyImmersed_of_immersed_closed q.length q le_rfl hq_imm hq_cl
              exact ⟨γ, hγ, by omega⟩
            · let q₁ := p₁.take (p₁.length - 1)
              let q₂ := p₂.take (p₂.length - 1)
              have hq1_len : q₁.length = p₁.length - 1 := by simp [q₁]
              have hq2_len : q₂.length = p₂.length - 1 := by simp [q₂]
              have hq1_get : ∀ (i : ℕ) (hi : i < q₁.length), q₁[i]'hi = p₁[i]'(by rw [hq1_len] at hi; omega) := by
                intro i hi; simp [q₁]
              have hq2_get : ∀ (i : ℕ) (hi : i < q₂.length), q₂[i]'hi = p₂[i]'(by rw [hq2_len] at hi; omega) := by
                intro i hi; simp [q₂]
              have hq1_imm : IsImmersedPath Γ q₁ := by
                refine ⟨⟨List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩
                · intro i hi; rw [hq1_get (i + 1) hi, hq1_get i (Nat.lt_of_succ_lt hi)]; exact hp₁.1.2 i (by omega)
                · intro i hi; rw [hq1_get (i + 1) hi, hq1_get i (Nat.lt_of_succ_lt hi)]; exact hp₁.2 i (by omega)
              have hq2_imm : IsImmersedPath Γ q₂ := by
                refine ⟨⟨List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩
                · intro i hi; rw [hq2_get (i + 1) hi, hq2_get i (Nat.lt_of_succ_lt hi)]; exact hp₂.1.2 i (by omega)
                · intro i hi; rw [hq2_get (i + 1) hi, hq2_get i (Nat.lt_of_succ_lt hi)]; exact hp₂.2 i (by omega)
              have hq_ne : q₁ ≠ q₂ := by
                intro heq
                apply hhead
                have h01 : q₁[0]'(by omega) = p₁[0]'hpos1 := hq1_get 0 (by omega)
                have h02 : q₂[0]'(by omega) = p₂[0]'hpos2 := hq2_get 0 (by omega)
                rw [← h01, ← h02]
                simp [heq]
              have hq_src : ∀ (h1 : 0 < q₁.length) (h2 : 0 < q₂.length), (q₁[0]'h1).src = (q₂[0]'h2).src := by
                intro h1 h2; rw [hq1_get 0 h1, hq2_get 0 h2]; exact hsrc hpos1 hpos2
              have hq_dst : ∀ (h1 : 0 < q₁.length) (h2 : 0 < q₂.length),
                  (q₁[q₁.length - 1]'(Nat.sub_lt h1 Nat.zero_lt_one)).dst =
                  (q₂[q₂.length - 1]'(Nat.sub_lt h2 Nat.zero_lt_one)).dst := by
                intro h1 h2
                rw [hq1_get (q₁.length - 1) (Nat.sub_lt h1 Nat.zero_lt_one),
                  hq2_get (q₂.length - 1) (Nat.sub_lt h2 Nat.zero_lt_one),
                  getElem_congr_idx (show q₁.length - 1 = p₁.length - 2 by omega) (by omega),
                  getElem_congr_idx (show q₂.length - 1 = p₂.length - 2 by omega) (by omega)]
                have ha := hp₁.1.2 (p₁.length - 2) (by omega)
                have hb := hp₂.1.2 (p₂.length - 2) (by omega)
                calc (p₁[p₁.length - 2]'(by omega)).dst
                    = (p₁[p₁.length - 2 + 1]'(by omega)).src := ha.symm
                  _ = (p₁[p₁.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)).src :=
                      congrArg OrientedEdge.src (getElem_congr_idx (show p₁.length - 2 + 1 = p₁.length - 1 by omega) (by omega))
                  _ = (p₂[p₂.length - 1]'(Nat.sub_lt hpos2 Nat.zero_lt_one)).src := congrArg OrientedEdge.src hlast
                  _ = (p₂[p₂.length - 2 + 1]'(by omega)).src :=
                      congrArg OrientedEdge.src (getElem_congr_idx (show p₂.length - 1 = p₂.length - 2 + 1 by omega) (by omega))
                  _ = (p₂[p₂.length - 2]'(by omega)).dst := hb
              obtain ⟨γ, hγ, hγlen⟩ := cyclicallyImmersed_of_two_immersed n q₁ q₂ (by omega)
                hq1_imm hq2_imm hq_ne hq_src hq_dst
              exact ⟨γ, hγ, by omega⟩
        · let γ := p₁ ++ revPath p₂
          have hγlen : γ.length = p₁.length + p₂.length := by simp [γ, revPath_length]
          have hr2 := isImmersedPath_rev hp₂
          have hcyc : IsCyclicallyImmersed Γ γ := by
            refine ⟨⟨⟨List.append_ne_nil_of_left_ne_nil hp₁.1.1 _, ?_⟩, ?_⟩, ?_⟩
            · intro i hi
              by_cases h1 : i + 1 < p₁.length
              · rw [List.getElem_append_left h1, List.getElem_append_left (Nat.lt_of_succ_lt h1)]
                exact hp₁.1.2 i h1
              · by_cases h2 : i < p₁.length
                · rw [List.getElem_append_right (by omega), List.getElem_append_left h2]
                  rw [getElem_congr_idx (show i + 1 - p₁.length = 0 by omega) (by rw [revPath_length]; omega)]
                  rw [revPath_getElem p₂ 0 (by rw [revPath_length]; omega)]
                  rw [getElem_congr_idx (show i = p₁.length - 1 by omega) h2]
                  simp only [OrientedEdge.rev]
                  exact (hdst hpos1 hpos2).symm
                · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                  rw [getElem_congr_idx (show i + 1 - p₁.length = (i - p₁.length) + 1 by omega)
                    (by rw [revPath_length]; omega)]
                  exact hr2.1.2 (i - p₁.length) (by rw [revPath_length]; omega)
            · intro i hi
              by_cases h1 : i + 1 < p₁.length
              · rw [List.getElem_append_left h1, List.getElem_append_left (Nat.lt_of_succ_lt h1)]
                exact hp₁.2 i h1
              · by_cases h2 : i < p₁.length
                · rw [List.getElem_append_right (by omega), List.getElem_append_left h2]
                  rw [getElem_congr_idx (show i + 1 - p₁.length = 0 by omega) (by rw [revPath_length]; omega)]
                  rw [revPath_getElem p₂ 0 (by rw [revPath_length]; omega)]
                  rw [getElem_congr_idx (show i = p₁.length - 1 by omega) h2]
                  simp only [OrientedEdge.rev]
                  intro hinv
                  have hl := congrArg invLetter hinv
                  simp only [invLetter_invLetter] at hl
                  apply hlast
                  have hrev_eq : (p₁[p₁.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)).rev =
                      (p₂[p₂.length - 1]'(Nat.sub_lt hpos2 Nat.zero_lt_one)).rev :=
                    OrientedEdge.ext (hdst hpos1 hpos2) (by
                      simp only [OrientedEdge.rev]
                      simp only [Nat.sub_zero] at hinv
                      exact hinv.symm)
                  simpa using congrArg OrientedEdge.rev hrev_eq
                · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                  rw [getElem_congr_idx (show i + 1 - p₁.length = (i - p₁.length) + 1 by omega)
                    (by rw [revPath_length]; omega)]
                  exact hr2.2 (i - p₁.length) (by rw [revPath_length]; omega)
            · intro hγpos
              rw [List.getElem_append_left hpos1, List.getElem_append_right (by omega)]
              have hlt : γ.length - 1 - p₁.length < (revPath p₂).length := by
                rw [hγlen, revPath_length]; omega
              rw [revPath_getElem p₂ (γ.length - 1 - p₁.length) hlt]
              rw [getElem_congr_idx (show p₂.length - 1 - (γ.length - 1 - p₁.length) = 0 by rw [hγlen]; omega)
                (by rw [hγlen]; omega)]
              simp only [OrientedEdge.rev, invLetter_invLetter]
              refine ⟨hsrc hpos1 hpos2, ?_⟩
              intro hl
              exact hhead (OrientedEdge.ext (hsrc hpos1 hpos2) hl)
          exact ⟨γ, hcyc, le_of_eq hγlen⟩

/-- Repeated occurrences of the same oriented edge in an immersed path are `≥ L` apart. -/
lemma immersed_repeat_dist {Γ : LabeledGraph S V} {L : ℕ}
    (hG : GirthGe Γ L) {p : List (OrientedEdge Γ)} (hp : IsImmersedPath Γ p)
    {i j : ℕ} (hij : i < j) (hj : j < p.length)
    (heq : p[i]'(lt_trans hij hj) = p[j]'hj) :
    L ≤ j - i := by
  let q := (p.drop i).take (j - i)
  have hq_len : q.length = j - i := by simp [q]; omega
  have hq_get : ∀ t ht, q[t]'ht = p[i + t]'(by omega) := by
    intro t ht; simp [q]
  have hcyc : IsCyclicallyImmersed Γ q := by
    refine ⟨⟨⟨List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩, ?_⟩
    · intro t ht
      rw [hq_get (t + 1) ht, hq_get t (Nat.lt_of_succ_lt ht)]
      rw [getElem_congr_idx (show i + (t + 1) = (i + t) + 1 by omega) (by omega)]
      exact hp.1.2 (i + t) (by omega)
    · intro t ht
      rw [hq_get (t + 1) ht, hq_get t (Nat.lt_of_succ_lt ht)]
      rw [getElem_congr_idx (show i + (t + 1) = (i + t) + 1 by omega) (by omega)]
      exact hp.2 (i + t) (by omega)
    · intro hqpos
      rw [hq_get 0 hqpos, hq_get (q.length - 1) (Nat.sub_lt hqpos Nat.zero_lt_one)]
      have hst := hp.1.2 (j - 1) (by omega)
      have himm := hp.2 (j - 1) (by omega)
      rw [getElem_congr_idx (show i + 0 = i by omega) (by omega), heq,
        getElem_congr_idx (show i + (q.length - 1) = j - 1 by omega) (by omega)]
      rw [getElem_congr_idx (show j - 1 + 1 = j by omega) (by omega)] at hst himm
      exact ⟨hst, himm⟩
  have hlen := hG q hcyc
  omega

end GirthAndPaths

section SubgraphsAndTrails

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Vertices of a rev-closed finite set of oriented edges. -/
def subVerts {Γ : LabeledGraph S V} (E : Finset (OrientedEdge Γ)) : Finset V :=
  E.image OrientedEdge.src

/-- Outgoing edges in `E` at vertex `u`. -/
def subOut {Γ : LabeledGraph S V} (E : Finset (OrientedEdge Γ)) (u : V) :
    Finset (OrientedEdge Γ) :=
  E.filter (fun e => e.src = u)

/-- Degree in `E` at `u`. -/
def subDeg {Γ : LabeledGraph S V} (E : Finset (OrientedEdge Γ)) (u : V) : ℕ :=
  (subOut E u).card

lemma sum_subDeg {Γ : LabeledGraph S V} (E : Finset (OrientedEdge Γ)) :
    ∑ u ∈ subVerts E, subDeg E u = E.card := by
  unfold subDeg subOut
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter, subVerts, Finset.mem_image]
    constructor
    · rintro ⟨_, _, he, _⟩; exact he
    · intro he; exact ⟨e.src, ⟨e, he, rfl⟩, he, rfl⟩
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

lemma subDeg_pos_of_mem_subVerts {Γ : LabeledGraph S V} (E : Finset (OrientedEdge Γ))
    {u : V} (hu : u ∈ subVerts E) : 1 ≤ subDeg E u := by
  simp only [subVerts, Finset.mem_image] at hu
  rcases hu with ⟨e, he, rfl⟩
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩

/-- 2-core pruning: every rev-closed `E` contains a rev-closed `E₀` of min degree `≥ 2`
    with at least as large excess `|E| - 2|V|`. -/
lemma core_exists {Γ : LabeledGraph S V} :
    ∀ (n : ℕ) (E : Finset (OrientedEdge Γ)),
      E.card ≤ n →
      (∀ e ∈ E, e.rev ∈ E) →
      (∀ e ∈ E, e.src ≠ e.dst) →
      ∃ E₀ : Finset (OrientedEdge Γ),
        E₀ ⊆ E ∧
        (∀ e ∈ E₀, e.rev ∈ E₀) ∧
        (∀ u ∈ subVerts E₀, 2 ≤ subDeg E₀ u) ∧
        (E.card : ℤ) - 2 * ((subVerts E).card : ℤ) ≤
          (E₀.card : ℤ) - 2 * ((subVerts E₀).card : ℤ)
  | 0, E, hcard, hrev, _ => by
      have hempty : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      exact ⟨E, Finset.Subset.refl _, hrev, by simp [hempty, subVerts], le_rfl⟩
  | n + 1, E, hcard, hrev, hnoloop => by
      by_cases hall : ∀ u ∈ subVerts E, 2 ≤ subDeg E u
      · exact ⟨E, Finset.Subset.refl _, hrev, hall, le_rfl⟩
      · have hex : ∃ u ∈ subVerts E, subDeg E u < 2 := by
          by_contra hnone
          apply hall
          intro u hu
          by_contra hlt
          exact hnone ⟨u, hu, Nat.lt_of_not_ge hlt⟩
        rcases hex with ⟨u, hu, hdeg_lt⟩
        have hdeg_pos : 1 ≤ subDeg E u := subDeg_pos_of_mem_subVerts E hu
        have hdeg1 : (subOut E u).card = 1 := by unfold subDeg at hdeg_lt hdeg_pos; omega
        obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdeg1
        have he_mem : e ∈ subOut E u := he_eq ▸ Finset.mem_singleton_self e
        have heE : e ∈ E := (Finset.mem_filter.mp he_mem).1
        have herevE : e.rev ∈ E := hrev e heE
        have hne_rev : e.rev ≠ e := OrientedEdge.rev_ne_self e
        let E' := (E.erase e).erase e.rev
        have hE'_sub : E' ⊆ E := Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        have hE'_rev : ∀ f ∈ E', f.rev ∈ E' := by
          intro f hf
          simp only [E', Finset.mem_erase] at hf ⊢
          refine ⟨fun h => hf.2.1 (by simpa using congrArg OrientedEdge.rev h),
                  fun h => hf.1 (by simpa using congrArg OrientedEdge.rev h),
                  hrev f hf.2.2⟩
        have hE'_card : E'.card + 2 = E.card := by
          have h1 : e.rev ∈ E.erase e := Finset.mem_erase.mpr ⟨hne_rev, herevE⟩
          have hc1 : E'.card + 1 = (E.erase e).card := Finset.card_erase_add_one h1
          have hc2 := Finset.card_erase_add_one heE
          omega
        have hu_not : u ∉ subVerts E' := by
          intro hmem
          simp only [subVerts, Finset.mem_image] at hmem
          rcases hmem with ⟨f, hfE', hfsrc⟩
          have hf_out : f ∈ subOut E u := Finset.mem_filter.mpr ⟨hE'_sub hfE', hfsrc⟩
          rw [he_eq, Finset.mem_singleton] at hf_out
          subst hf_out
          simp only [E', Finset.mem_erase] at hfE'
          exact hfE'.2.1 rfl
        have hV_sub : subVerts E' ⊆ (subVerts E).erase u := by
          intro v hv
          refine Finset.mem_erase.mpr ⟨fun h => hu_not (h ▸ hv), ?_⟩
          simp only [subVerts, Finset.mem_image] at hv ⊢
          rcases hv with ⟨f, hf, rfl⟩
          exact ⟨f, hE'_sub hf, rfl⟩
        have hV_card : (subVerts E').card + 1 ≤ (subVerts E).card := by
          have h1 := Finset.card_le_card hV_sub
          have h2 := Finset.card_erase_add_one hu
          omega
        obtain ⟨E₀, hsub, hrev0, hdeg0, hex0⟩ :=
          core_exists n E' (by omega) hE'_rev (fun f hf => hnoloop f (hE'_sub hf))
        refine ⟨E₀, Finset.Subset.trans hsub hE'_sub, hrev0, hdeg0, ?_⟩
        omega

/-- Unique non-backtracking next edge at a degree-2 vertex. -/
noncomputable def nextDeg2Edge {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (e : OrientedEdge Γ) : Option (OrientedEdge Γ) :=
  ((subOut E e.dst).erase e.rev).toList.head?

lemma nextDeg2Edge_spec {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ))
    (hrev : ∀ f ∈ E, f.rev ∈ E)
    {e : OrientedEdge Γ} (he : e ∈ E)
    (hdeg2 : subDeg E e.dst = 2) :
    ∃ f : OrientedEdge Γ,
      nextDeg2Edge E e = some f ∧
      f ∈ E ∧ f.src = e.dst ∧ f ≠ e.rev ∧
      ∀ g ∈ E, g.src = e.dst → g ≠ e.rev → g = f := by
  have hrev_mem : e.rev ∈ subOut E e.dst :=
    Finset.mem_filter.mpr ⟨hrev e he, rfl⟩
  have hcard : ((subOut E e.dst).erase e.rev).card = 1 := by
    have h1 := Finset.card_erase_add_one hrev_mem
    unfold subDeg at hdeg2
    omega
  obtain ⟨f, hfeq⟩ := Finset.card_eq_one.mp hcard
  have htoList : ((subOut E e.dst).erase e.rev).toList = [f] := by
    rw [hfeq, Finset.toList_singleton]
  have hf_in : f ∈ (subOut E e.dst).erase e.rev := hfeq ▸ Finset.mem_singleton_self f
  have hf_ne : f ≠ e.rev := (Finset.mem_erase.mp hf_in).1
  have hf_out := Finset.mem_filter.mp (Finset.mem_erase.mp hf_in).2
  refine ⟨f, by simp [nextDeg2Edge, htoList], hf_out.1, hf_out.2, hf_ne, ?_⟩
  intro g hgE hgsrc hgne
  have hg_in : g ∈ (subOut E e.dst).erase e.rev :=
    Finset.mem_erase.mpr ⟨hgne, Finset.mem_filter.mpr ⟨hgE, hgsrc⟩⟩
  rw [hfeq, Finset.mem_singleton] at hg_in
  exact hg_in

/-- Follow degree-2 vertices in `E` from `e` until reaching `Vcut` (fuel-bounded). -/
noncomputable def followToCut {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V) :
    ℕ → OrientedEdge Γ → List (OrientedEdge Γ)
  | 0, e => [e]
  | fuel + 1, e =>
    if e.dst ∈ Vcut then [e]
    else match nextDeg2Edge E e with
      | none => [e]
      | some f => e :: followToCut E Vcut fuel f

lemma followToCut_head {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V) (fuel : ℕ) (e : OrientedEdge Γ) :
    ∃ tl, followToCut E Vcut fuel e = e :: tl := by
  cases fuel with
  | zero => exact ⟨[], rfl⟩
  | succ m =>
    unfold followToCut
    split_ifs
    · exact ⟨[], rfl⟩
    · cases nextDeg2Edge E e with
      | none => exact ⟨[], rfl⟩
      | some f => exact ⟨_, rfl⟩

lemma followToCut_length_pos {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V) (fuel : ℕ) (e : OrientedEdge Γ) :
    0 < (followToCut E Vcut fuel e).length := by
  obtain ⟨tl, htl⟩ := followToCut_head E Vcut fuel e
  rw [htl]
  exact Nat.zero_lt_succ _

lemma followToCut_get0 {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V) (fuel : ℕ) (e : OrientedEdge Γ)
    (h : 0 < (followToCut E Vcut fuel e).length) :
    (followToCut E Vcut fuel e)[0]'h = e := by
  obtain ⟨tl, htl⟩ := followToCut_head E Vcut fuel e
  simp [htl]

lemma followToCut_props {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V)
    (hrev : ∀ f ∈ E, f.rev ∈ E)
    (hdeg2 : ∀ u ∈ subVerts E, u ∉ Vcut → subDeg E u = 2) :
    ∀ (fuel : ℕ) (e : OrientedEdge Γ), e ∈ E →
      let p := followToCut E Vcut fuel e
      IsImmersedPath Γ p ∧
      (∀ f ∈ p, f ∈ E) ∧
      (∀ (i : ℕ) (hi : i + 1 < p.length), (p[i]'(Nat.lt_of_succ_lt hi)).dst ∉ Vcut) ∧
      ((p[p.length - 1]'(Nat.sub_lt (followToCut_length_pos E Vcut fuel e) Nat.zero_lt_one)).dst ∈ Vcut ∨
        p.length = fuel + 1)
  | 0, e, he => by
      refine ⟨⟨⟨List.cons_ne_nil _ _, fun i hi => by simp [followToCut] at hi⟩,
               fun i hi => by simp [followToCut] at hi⟩,
        fun f hf => by simp [followToCut] at hf; exact hf ▸ he,
        fun i hi => by simp [followToCut] at hi,
        Or.inr rfl⟩
  | fuel + 1, e, he => by
      by_cases hdst : e.dst ∈ Vcut
      · have hp : followToCut E Vcut (fuel + 1) e = [e] := by unfold followToCut; simp [hdst]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hp]; exact ⟨⟨List.cons_ne_nil _ _, fun i hi => by simp at hi⟩, fun i hi => by simp at hi⟩
        · intro f hf; rw [hp] at hf; simp at hf; exact hf ▸ he
        · intro i hi; rw [hp] at hi; simp at hi
        · left
          have hget : (followToCut E Vcut (fuel + 1) e)[(followToCut E Vcut (fuel + 1) e).length - 1]'
              (Nat.sub_lt (followToCut_length_pos E Vcut (fuel + 1) e) Nat.zero_lt_one) = e := by
            simp [hp]
          rw [hget]; exact hdst
      · have hdst_mem : e.dst ∈ subVerts E := Finset.mem_image.mpr ⟨e.rev, hrev e he, rfl⟩
        obtain ⟨f, hnf, hfE, hfsrc, hfne, _⟩ := nextDeg2Edge_spec E hrev he (hdeg2 e.dst hdst_mem hdst)
        have hp : followToCut E Vcut (fuel + 1) e = e :: followToCut E Vcut fuel f := by
          rw [followToCut]
          simp [hdst, hnf]
        obtain ⟨ih_imm, ih_mem, ih_int, ih_end⟩ := followToCut_props E Vcut hrev hdeg2 fuel f hfE
        have hflne : f.letter ≠ invLetter e.letter := fun hl => hfne (OrientedEdge.ext hfsrc hl)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hp]
          refine ⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩
          · intro i hi
            cases i with
            | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero]
              rw [followToCut_get0 E Vcut fuel f (followToCut_length_pos E Vcut fuel f)]
              exact hfsrc
            | succ j =>
              exact ih_imm.1.2 j (by simp only [List.length_cons] at hi; omega)
          · intro i hi
            cases i with
            | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero]
              rw [followToCut_get0 E Vcut fuel f (followToCut_length_pos E Vcut fuel f)]
              exact hflne
            | succ j =>
              exact ih_imm.2 j (by simp only [List.length_cons] at hi; omega)
        · intro g hg
          rw [hp] at hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hgtl
          · exact he
          · exact ih_mem g hgtl
        · intro i hi
          have hi' : i + 1 < (e :: followToCut E Vcut fuel f).length := hp ▸ hi
          have hget : (followToCut E Vcut (fuel + 1) e)[i]'(Nat.lt_of_succ_lt hi) =
              (e :: followToCut E Vcut fuel f)[i]'(Nat.lt_of_succ_lt hi') := by simp [hp]
          rw [hget]
          cases i with
          | zero => simpa using hdst
          | succ j =>
            simp only [List.getElem_cons_succ]
            exact ih_int j (by simp only [List.length_cons] at hi'; omega)
        · have hlen_p : (followToCut E Vcut (fuel + 1) e).length = (followToCut E Vcut fuel f).length + 1 := by
            rw [hp, List.length_cons]
          have hpos_f := followToCut_length_pos E Vcut fuel f
          have hlast_eq :
              (followToCut E Vcut (fuel + 1) e)[(followToCut E Vcut (fuel + 1) e).length - 1]'
                (Nat.sub_lt (followToCut_length_pos E Vcut (fuel + 1) e) Nat.zero_lt_one) =
              (followToCut E Vcut fuel f)[(followToCut E Vcut fuel f).length - 1]'
                (Nat.sub_lt hpos_f Nat.zero_lt_one) := by
            have h1 : ∀ (l : List (OrientedEdge Γ)) (hl : l = e :: followToCut E Vcut fuel f)
                (hpos : 0 < l.length),
                l[l.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) =
                (followToCut E Vcut fuel f)[(followToCut E Vcut fuel f).length - 1]'
                  (Nat.sub_lt hpos_f Nat.zero_lt_one) := by
              intro l hl hpos
              subst hl
              rw [getElem_congr_idx (show (e :: followToCut E Vcut fuel f).length - 1 =
                  ((followToCut E Vcut fuel f).length - 1) + 1 by simp only [List.length_cons]; omega)
                (Nat.sub_lt hpos Nat.zero_lt_one)]
              rfl
            exact h1 _ hp (followToCut_length_pos E Vcut (fuel + 1) e)
          rcases ih_end with hV | hfull
          · left; rw [hlast_eq]; exact hV
          · right; omega

/-- Any immersed path in `E` starting in `Vcut` with interior vertices outside `Vcut` has `Nodup`. -/
lemma trail_nodup_of_int_not_cut {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V)
    (hrev : ∀ f ∈ E, f.rev ∈ E)
    (hdeg2 : ∀ u ∈ subVerts E, u ∉ Vcut → subDeg E u = 2)
    {p : List (OrientedEdge Γ)} (hp : IsImmersedPath Γ p)
    (hmem : ∀ f ∈ p, f ∈ E)
    (hstart : ∀ h : 0 < p.length, (p[0]'h).src ∈ Vcut)
    (hint : ∀ (i : ℕ) (hi : i + 1 < p.length), (p[i]'(Nat.lt_of_succ_lt hi)).dst ∉ Vcut) :
    p.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  suffices h : ∀ (d : ℕ) (a b : ℕ) (ha : a < p.length) (hb : b < p.length),
      a ≤ d → p[a]'ha = p[b]'hb → a = b by
    exact Fin.ext (h i i j hi hj le_rfl heq)
  intro d
  induction d with
  | zero =>
    intro a b ha hb ha0 hab
    have haeq : a = 0 := Nat.le_zero.mp ha0
    subst haeq
    by_contra hbne
    have hprev := hint (b - 1) (by omega)
    have hst := hp.1.2 (b - 1) (by omega)
    rw [getElem_congr_idx (show b - 1 + 1 = b by omega) (by omega), ← hab] at hst
    exact hprev (hst.symm ▸ hstart ha)
  | succ d ih =>
    intro a b ha hb ha_le hab
    by_cases ha0 : a = 0
    · subst ha0
      by_contra hbne
      have hprev := hint (b - 1) (by omega)
      have hst := hp.1.2 (b - 1) (by omega)
      rw [getElem_congr_idx (show b - 1 + 1 = b by omega) (by omega), ← hab] at hst
      exact hprev (hst.symm ▸ hstart ha)
    · by_cases hb0 : b = 0
      · subst hb0
        have hprev := hint (a - 1) (by omega)
        have hst := hp.1.2 (a - 1) (by omega)
        rw [getElem_congr_idx (show a - 1 + 1 = a by omega) (by omega), hab] at hst
        exact absurd (hst.symm ▸ hstart hb) hprev
      · have hstA := hp.1.2 (a - 1) (by omega)
        have hstB := hp.1.2 (b - 1) (by omega)
        have himmA := hp.2 (a - 1) (by omega)
        have himmB := hp.2 (b - 1) (by omega)
        rw [getElem_congr_idx (show a - 1 + 1 = a by omega) (by omega)] at hstA himmA
        rw [getElem_congr_idx (show b - 1 + 1 = b by omega) (by omega)] at hstB himmB
        have hdA : (p[a - 1]'(by omega)).dst = (p[a]'ha).src := hstA.symm
        have hdB : (p[b - 1]'(by omega)).dst = (p[a]'ha).src := by rw [hab]; exact hstB.symm
        have hv_not : (p[a]'ha).src ∉ Vcut := hdA ▸ hint (a - 1) (by omega)
        have hv_mem : (p[a]'ha).src ∈ subVerts E :=
          Finset.mem_image.mpr ⟨p[a]'ha, hmem _ (List.getElem_mem ha), rfl⟩
        obtain ⟨_, _, _, _, _, huniq⟩ := nextDeg2Edge_spec E hrev
          (hrev _ (hmem _ (List.getElem_mem ha))) (by simpa [OrientedEdge.rev] using hdeg2 _ hv_mem hv_not)
        have hrevA_ne : (p[a - 1]'(by omega)).rev ≠ (p[a]'ha).rev.rev := by
          simp only [OrientedEdge.rev_rev]
          intro h
          have hl := congrArg OrientedEdge.letter h
          simp only [OrientedEdge.rev] at hl
          exact himmA hl.symm
        have hrevB_ne : (p[b - 1]'(by omega)).rev ≠ (p[a]'ha).rev.rev := by
          simp only [OrientedEdge.rev_rev]
          intro h
          have hl := congrArg OrientedEdge.letter h
          simp only [OrientedEdge.rev] at hl
          rw [hab] at hl
          exact himmB hl.symm
        have hA_eq := huniq (p[a - 1]'(by omega)).rev (hrev _ (hmem _ (List.getElem_mem (by omega))))
          (by simpa [OrientedEdge.rev] using hdA) hrevA_ne
        have hB_eq := huniq (p[b - 1]'(by omega)).rev (hrev _ (hmem _ (List.getElem_mem (by omega))))
          (by simpa [OrientedEdge.rev] using hdB) hrevB_ne
        have hprev_eq : p[a - 1]'(by omega) = p[b - 1]'(by omega) := by
          have := congrArg OrientedEdge.rev (hA_eq.trans hB_eq.symm)
          simpa using this
        have hab1 := ih (a - 1) (b - 1) (by omega) (by omega) (by omega) hprev_eq
        omega

/-- Maximal degree-2 trail in `E` starting from `e` and ending in `Vcut`. -/
noncomputable def trailTo {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V) (e : OrientedEdge Γ) :
    List (OrientedEdge Γ) :=
  followToCut E Vcut E.card e

lemma trailTo_length_pos {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V) (e : OrientedEdge Γ) :
    0 < (trailTo E Vcut e).length :=
  followToCut_length_pos E Vcut E.card e

lemma trailTo_spec {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V)
    (hrev : ∀ f ∈ E, f.rev ∈ E)
    (hdeg2 : ∀ u ∈ subVerts E, u ∉ Vcut → subDeg E u = 2)
    {e : OrientedEdge Γ} (he : e ∈ E) (hsrc : e.src ∈ Vcut) :
    let p := trailTo E Vcut e
    IsImmersedPath Γ p ∧
    (∀ f ∈ p, f ∈ E) ∧
    (∀ h : 0 < p.length, p[0]'h = e) ∧
    (∀ (i : ℕ) (hi : i + 1 < p.length), (p[i]'(Nat.lt_of_succ_lt hi)).dst ∉ Vcut) ∧
    (∀ h : 0 < p.length, (p[p.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).dst ∈ Vcut) := by
  obtain ⟨himm, hmem, hint, hend⟩ := followToCut_props E Vcut hrev hdeg2 E.card e he
  have hhead : ∀ h : 0 < (trailTo E Vcut e).length, (trailTo E Vcut e)[0]'h = e :=
    fun h => followToCut_get0 E Vcut E.card e h
  have hnd : (trailTo E Vcut e).Nodup :=
    trail_nodup_of_int_not_cut E Vcut hrev hdeg2 himm hmem
      (fun h => by rw [hhead h]; exact hsrc) hint
  have hlen_le : (trailTo E Vcut e).length ≤ E.card := by
    have hsub : (trailTo E Vcut e).toFinset ⊆ E := fun f hf => hmem f (List.mem_toFinset.mp hf)
    calc (trailTo E Vcut e).length
        = (trailTo E Vcut e).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ E.card := Finset.card_le_card hsub
  refine ⟨himm, hmem, hhead, hint, ?_⟩
  intro hpos
  rcases hend with hV | hfull
  · exact hV
  · change (trailTo E Vcut e).length = E.card + 1 at hfull
    omega

/-- Two trails from `Vcut` sharing an oriented edge must start with the same edge. -/
lemma trailTo_eq_of_mem_inter {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V)
    (hrev : ∀ f ∈ E, f.rev ∈ E)
    (hdeg2 : ∀ u ∈ subVerts E, u ∉ Vcut → subDeg E u = 2)
    {d₁ d₂ : OrientedEdge Γ}
    (hd1 : d₁ ∈ E) (hd2 : d₂ ∈ E) (hs1 : d₁.src ∈ Vcut) (hs2 : d₂.src ∈ Vcut)
    {f : OrientedEdge Γ} (hf1 : f ∈ trailTo E Vcut d₁) (hf2 : f ∈ trailTo E Vcut d₂) :
    d₁ = d₂ := by
  obtain ⟨himm1, hmem1, hhead1, hint1, _⟩ := trailTo_spec E Vcut hrev hdeg2 hd1 hs1
  obtain ⟨himm2, hmem2, hhead2, hint2, _⟩ := trailTo_spec E Vcut hrev hdeg2 hd2 hs2
  obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem hf1
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf2
  suffices h : ∀ (m : ℕ) (a b : ℕ) (ha : a < (trailTo E Vcut d₁).length)
      (hb : b < (trailTo E Vcut d₂).length),
      a ≤ m → (trailTo E Vcut d₁)[a]'ha = (trailTo E Vcut d₂)[b]'hb → d₁ = d₂ by
    exact h i i j hi hj le_rfl (hfi.trans hfj.symm)
  intro m
  induction m with
  | zero =>
    intro a b ha hb ha0 hab
    have haeq : a = 0 := Nat.le_zero.mp ha0
    subst haeq
    by_cases hb0 : b = 0
    · subst hb0; rw [hhead1 ha, hhead2 hb] at hab; exact hab
    · have hprev := hint2 (b - 1) (by omega)
      have hst := himm2.1.2 (b - 1) (by omega)
      rw [getElem_congr_idx (show b - 1 + 1 = b by omega) (by omega), ← hab, hhead1 ha] at hst
      exact absurd (hst.symm ▸ hs1) hprev
  | succ m ih =>
    intro a b ha hb ha_le hab
    by_cases ha0 : a = 0
    · exact ih 0 b (ha0 ▸ ha) hb (Nat.zero_le _) (by simpa [ha0] using hab)
    · by_cases hb0 : b = 0
      · subst hb0
        have hprev := hint1 (a - 1) (by omega)
        have hst := himm1.1.2 (a - 1) (by omega)
        rw [getElem_congr_idx (show a - 1 + 1 = a by omega) (by omega), hab, hhead2 hb] at hst
        exact absurd (hst.symm ▸ hs2) hprev
      · have hstA := himm1.1.2 (a - 1) (by omega)
        have hstB := himm2.1.2 (b - 1) (by omega)
        have himmA := himm1.2 (a - 1) (by omega)
        have himmB := himm2.2 (b - 1) (by omega)
        rw [getElem_congr_idx (show a - 1 + 1 = a by omega) (by omega)] at hstA himmA
        rw [getElem_congr_idx (show b - 1 + 1 = b by omega) (by omega)] at hstB himmB
        have hdA : ((trailTo E Vcut d₁)[a - 1]'(by omega)).dst = ((trailTo E Vcut d₁)[a]'ha).src := hstA.symm
        have hdB : ((trailTo E Vcut d₂)[b - 1]'(by omega)).dst = ((trailTo E Vcut d₁)[a]'ha).src := by
          rw [hab]; exact hstB.symm
        have hv_not : ((trailTo E Vcut d₁)[a]'ha).src ∉ Vcut := hdA ▸ hint1 (a - 1) (by omega)
        have hv_mem : ((trailTo E Vcut d₁)[a]'ha).src ∈ subVerts E :=
          Finset.mem_image.mpr ⟨_, hmem1 _ (List.getElem_mem ha), rfl⟩
        obtain ⟨_, _, _, _, _, huniq⟩ := nextDeg2Edge_spec E hrev
          (hrev _ (hmem1 _ (List.getElem_mem ha))) (by simpa [OrientedEdge.rev] using hdeg2 _ hv_mem hv_not)
        have hrevA_ne : ((trailTo E Vcut d₁)[a - 1]'(by omega)).rev ≠ ((trailTo E Vcut d₁)[a]'ha).rev.rev := by
          simp only [OrientedEdge.rev_rev]
          intro h; exact himmA (by simpa [OrientedEdge.rev] using (congrArg OrientedEdge.letter h).symm)
        have hrevB_ne : ((trailTo E Vcut d₂)[b - 1]'(by omega)).rev ≠ ((trailTo E Vcut d₁)[a]'ha).rev.rev := by
          simp only [OrientedEdge.rev_rev]
          intro h
          have hl := congrArg OrientedEdge.letter h
          rw [hab] at hl
          exact himmB (by simpa [OrientedEdge.rev] using hl.symm)
        have hA_eq := huniq ((trailTo E Vcut d₁)[a - 1]'(by omega)).rev
          (hrev _ (hmem1 _ (List.getElem_mem (by omega))))
          (by simpa [OrientedEdge.rev] using hdA) hrevA_ne
        have hB_eq := huniq ((trailTo E Vcut d₂)[b - 1]'(by omega)).rev
          (hrev _ (hmem2 _ (List.getElem_mem (by omega))))
          (by simpa [OrientedEdge.rev] using hdB) hrevB_ne
        have hprev_eq : (trailTo E Vcut d₁)[a - 1]'(by omega) = (trailTo E Vcut d₂)[b - 1]'(by omega) := by
          have := congrArg OrientedEdge.rev (hA_eq.trans hB_eq.symm)
          simpa using this
        exact ih (a - 1) (b - 1) (by omega) (by omega) (by omega) hprev_eq

/-- Last edge reversed of `trailTo E Vcut d`. -/
noncomputable def trailEndRev {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V) (d : OrientedEdge Γ) : OrientedEdge Γ :=
  ((trailTo E Vcut d)[(trailTo E Vcut d).length - 1]'
    (Nat.sub_lt (trailTo_length_pos E Vcut d) Nat.zero_lt_one)).rev

/-- Reversing `trailTo E Vcut d` gives `trailTo E Vcut (trailEndRev E Vcut d)` and `trailEndRev ≠ d`. -/
lemma trailTo_rev_last {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V)
    (hrev : ∀ f ∈ E, f.rev ∈ E)
    (hdeg2 : ∀ u ∈ subVerts E, u ∉ Vcut → subDeg E u = 2)
    {d : OrientedEdge Γ} (hd : d ∈ E) (hs : d.src ∈ Vcut) :
    let d' := trailEndRev E Vcut d
    d' ∈ E ∧ d'.src ∈ Vcut ∧ d' ≠ d ∧ trailTo E Vcut d' = revPath (trailTo E Vcut d) := by
  obtain ⟨himm, hmem, hhead, hint, hend⟩ := trailTo_spec E Vcut hrev hdeg2 hd hs
  have hp_pos : 0 < (trailTo E Vcut d).length := trailTo_length_pos E Vcut d
  let lastE := (trailTo E Vcut d)[(trailTo E Vcut d).length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one)
  have hd'_eq : trailEndRev E Vcut d = lastE.rev := rfl
  have hlast_mem : lastE ∈ E := hmem lastE (List.getElem_mem _)
  have hd'_mem : lastE.rev ∈ E := hrev lastE hlast_mem
  have hd'_src : lastE.rev.src ∈ Vcut := hend hp_pos
  have hd'_ne : lastE.rev ≠ d := by
    intro heq
    have h1 : lastE = d.rev := by simpa using congrArg OrientedEdge.rev heq
    by_cases hlen1 : (trailTo E Vcut d).length = 1
    · have h0 : lastE = d := (getElem_congr_idx (show (trailTo E Vcut d).length - 1 = 0 by omega)
        (Nat.sub_lt hp_pos Nat.zero_lt_one)).trans (hhead hp_pos)
      exact OrientedEdge.rev_ne_self d (h1.symm.trans h0)
    · have hrev_eq : revPath (trailTo E Vcut d) = trailTo E Vcut d := by
        apply List.ext_getElem (revPath_length _)
        intro k hk1 hk2
        induction k with
        | zero =>
          rw [revPath_getElem _ 0 hk1]
          rw [getElem_congr_idx (show (trailTo E Vcut d).length - 1 - 0 = (trailTo E Vcut d).length - 1 by omega)
            (by rw [revPath_length] at hk1; omega)]
          exact heq.trans (hhead hp_pos).symm
        | succ k ih =>
          have hprev := ih (Nat.lt_of_succ_lt hk1) (Nat.lt_of_succ_lt hk2)
          have hr_imm := isImmersedPath_rev himm
          have hst1 := hr_imm.1.2 k hk1
          have hst2 := himm.1.2 k hk2
          have himm1 := hr_imm.2 k hk1
          have himm2 := himm.2 k hk2
          have hv_not : ((trailTo E Vcut d)[k]'(Nat.lt_of_succ_lt hk2)).dst ∉ Vcut := hint k hk2
          have hv_mem : ((trailTo E Vcut d)[k]'(Nat.lt_of_succ_lt hk2)).dst ∈ subVerts E :=
            Finset.mem_image.mpr ⟨_, hrev _ (hmem _ (List.getElem_mem (Nat.lt_of_succ_lt hk2))), rfl⟩
          obtain ⟨_, _, _, _, _, huniq⟩ := nextDeg2Edge_spec E hrev
            (hmem _ (List.getElem_mem (Nat.lt_of_succ_lt hk2))) (hdeg2 _ hv_mem hv_not)
          have hf1_mem : (revPath (trailTo E Vcut d))[k + 1]'hk1 ∈ E := by
            rw [revPath_getElem]; exact hrev _ (hmem _ (List.getElem_mem _))
          have hf1_ne : (revPath (trailTo E Vcut d))[k + 1]'hk1 ≠
              ((trailTo E Vcut d)[k]'(Nat.lt_of_succ_lt hk2)).rev := by
            intro h; apply himm1; rw [hprev]; simpa [OrientedEdge.rev] using congrArg OrientedEdge.letter h
          have hf2_ne : (trailTo E Vcut d)[k + 1]'hk2 ≠
              ((trailTo E Vcut d)[k]'(Nat.lt_of_succ_lt hk2)).rev := by
            intro h; apply himm2; simpa [OrientedEdge.rev] using congrArg OrientedEdge.letter h
          have h1eq := huniq _ hf1_mem (by rw [← hprev]; exact hst1) hf1_ne
          have h2eq := huniq _ (hmem _ (List.getElem_mem hk2)) hst2 hf2_ne
          exact h1eq.trans h2eq.symm
      set m := (trailTo E Vcut d).length / 2
      have hm : m < (trailTo E Vcut d).length := by omega
      have hmid := congrArg (fun l => l[m]?) hrev_eq
      rw [List.getElem?_eq_getElem (by rw [revPath_length]; exact hm),
        List.getElem?_eq_getElem hm, Option.some.injEq, revPath_getElem] at hmid
      by_cases hodd : (trailTo E Vcut d).length % 2 = 1
      · rw [getElem_congr_idx (show (trailTo E Vcut d).length - 1 - m = m by omega) (by omega)] at hmid
        exact OrientedEdge.rev_ne_self _ hmid
      · rw [getElem_congr_idx (show (trailTo E Vcut d).length - 1 - m = m - 1 by omega) (by omega)] at hmid
        have himm_m := himm.2 (m - 1) (by omega)
        rw [getElem_congr_idx (show m - 1 + 1 = m by omega) (by omega)] at himm_m
        exact himm_m (by simpa [OrientedEdge.rev] using congrArg OrientedEdge.letter hmid.symm)
  rw [hd'_eq]
  refine ⟨hd'_mem, hd'_src, hd'_ne, ?_⟩
  obtain ⟨himm', hmem', hhead', hint', hend'⟩ := trailTo_spec E Vcut hrev hdeg2 hd'_mem hd'_src
  have hr_imm := isImmersedPath_rev himm
  have hr_len : (revPath (trailTo E Vcut d)).length = (trailTo E Vcut d).length := revPath_length _
  have hlead : ∀ (k : ℕ) (hk1 : k < (trailTo E Vcut lastE.rev).length)
      (hk2 : k < (revPath (trailTo E Vcut d)).length),
      (trailTo E Vcut lastE.rev)[k]'hk1 = (revPath (trailTo E Vcut d))[k]'hk2 := by
    intro k
    induction k with
    | zero =>
      intro hk1 hk2
      rw [hhead' hk1, revPath_getElem _ 0 hk2]
      rw [getElem_congr_idx (show (trailTo E Vcut d).length - 1 - 0 = (trailTo E Vcut d).length - 1 by omega)
        (by rw [revPath_length] at hk2; omega)]
    | succ k ih =>
      intro hk1 hk2
      have hprev := ih (Nat.lt_of_succ_lt hk1) (Nat.lt_of_succ_lt hk2)
      have hv_not : ((trailTo E Vcut lastE.rev)[k]'(Nat.lt_of_succ_lt hk1)).dst ∉ Vcut := hint' k hk1
      have hv_mem : ((trailTo E Vcut lastE.rev)[k]'(Nat.lt_of_succ_lt hk1)).dst ∈ subVerts E :=
        Finset.mem_image.mpr ⟨_, hrev _ (hmem' _ (List.getElem_mem (Nat.lt_of_succ_lt hk1))), rfl⟩
      obtain ⟨_, _, _, _, _, huniq⟩ := nextDeg2Edge_spec E hrev
        (hmem' _ (List.getElem_mem (Nat.lt_of_succ_lt hk1))) (hdeg2 _ hv_mem hv_not)
      have hf1_ne : (trailTo E Vcut lastE.rev)[k + 1]'hk1 ≠
          ((trailTo E Vcut lastE.rev)[k]'(Nat.lt_of_succ_lt hk1)).rev := by
        intro h; apply himm'.2 k hk1; simpa [OrientedEdge.rev] using congrArg OrientedEdge.letter h
      have hf2_mem : (revPath (trailTo E Vcut d))[k + 1]'hk2 ∈ E := by
        rw [revPath_getElem]; exact hrev _ (hmem _ (List.getElem_mem _))
      have hf2_ne : (revPath (trailTo E Vcut d))[k + 1]'hk2 ≠
          ((trailTo E Vcut lastE.rev)[k]'(Nat.lt_of_succ_lt hk1)).rev := by
        intro h; apply hr_imm.2 k hk2; rw [← hprev]; simpa [OrientedEdge.rev] using congrArg OrientedEdge.letter h
      have h1eq := huniq _ (hmem' _ (List.getElem_mem hk1)) (himm'.1.2 k hk1) hf1_ne
      have h2eq := huniq _ hf2_mem (by rw [hprev]; exact hr_imm.1.2 k hk2) hf2_ne
      exact h1eq.trans h2eq.symm
  have hlen_eq : (trailTo E Vcut lastE.rev).length = (revPath (trailTo E Vcut d)).length := by
    by_contra hne_len
    rcases Nat.lt_or_gt_of_ne hne_len with hlt | hgt
    · have hpos' : 0 < (trailTo E Vcut lastE.rev).length := trailTo_length_pos E Vcut lastE.rev
      have hlast' : ((trailTo E Vcut lastE.rev)[(trailTo E Vcut lastE.rev).length - 1]'
          (Nat.sub_lt hpos' Nat.zero_lt_one)).dst ∈ Vcut := hend' hpos'
      have heq := hlead ((trailTo E Vcut lastE.rev).length - 1) (Nat.sub_lt hpos' Nat.zero_lt_one) (by omega)
      rw [heq, revPath_getElem] at hlast'
      set j := (trailTo E Vcut d).length - 1 - ((trailTo E Vcut lastE.rev).length - 1)
      have hj_pos : 0 < j := by omega
      have hprev_int := hint (j - 1) (by omega)
      have hst := himm.1.2 (j - 1) (by omega)
      rw [getElem_congr_idx (show j - 1 + 1 = j by omega) (by omega)] at hst
      exact hprev_int (hst.symm ▸ hlast')
    · have hpos_r : 0 < (revPath (trailTo E Vcut d)).length := by omega
      have hlast_r : ((revPath (trailTo E Vcut d))[(revPath (trailTo E Vcut d)).length - 1]'
          (Nat.sub_lt hpos_r Nat.zero_lt_one)).dst ∈ Vcut := by
        rw [revPath_getElem]
        rw [getElem_congr_idx (show (trailTo E Vcut d).length - 1 - ((revPath (trailTo E Vcut d)).length - 1) = 0
          by rw [hr_len]; omega) (by rw [hr_len]; omega)]
        rw [hhead hp_pos]; exact hs
      have heq := hlead ((revPath (trailTo E Vcut d)).length - 1) (by omega) (Nat.sub_lt hpos_r Nat.zero_lt_one)
      exact hint' ((revPath (trailTo E Vcut d)).length - 1) (by omega) (heq ▸ hlast_r)
  exact List.ext_getElem hlen_eq (fun k hk1 hk2 => hlead k hk1 hk2)

lemma trailEndRev_invol {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V)
    (hrev : ∀ f ∈ E, f.rev ∈ E)
    (hdeg2 : ∀ u ∈ subVerts E, u ∉ Vcut → subDeg E u = 2)
    {d : OrientedEdge Γ} (hd : d ∈ E) (hs : d.src ∈ Vcut) :
    trailEndRev E Vcut (trailEndRev E Vcut d) = d := by
  have hspec := trailTo_spec E Vcut hrev hdeg2 hd hs
  have hrl := trailTo_rev_last E Vcut hrev hdeg2 hd hs
  unfold trailEndRev
  have hget : ∀ (l : List (OrientedEdge Γ)) (hl : l = revPath (trailTo E Vcut d))
      (hpos : 0 < l.length),
      (l[l.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).rev = d := by
    intro l hl hpos
    subst hl
    rw [revPath_getElem]
    rw [getElem_congr_idx (show (trailTo E Vcut d).length - 1 - ((revPath (trailTo E Vcut d)).length - 1) = 0
      by rw [revPath_length]; omega) (by have := trailTo_length_pos E Vcut d; rw [revPath_length]; omega)]
    rw [hspec.2.2.1 (trailTo_length_pos E Vcut d), OrientedEdge.rev_rev]
  exact hget _ hrl.2.2.2 (trailTo_length_pos E Vcut _)

/-- Sum of trail lengths over all darts leaving `Vcut` is at most `E.card`. -/
lemma sum_trailTo_length_le {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V)
    (hrev : ∀ f ∈ E, f.rev ∈ E)
    (hdeg2 : ∀ u ∈ subVerts E, u ∉ Vcut → subDeg E u = 2) :
    ∑ d ∈ E.filter (fun e => e.src ∈ Vcut), (trailTo E Vcut d).length ≤ E.card := by
  set Dcut := E.filter (fun e => e.src ∈ Vcut)
  have hcard_eq : ∑ d ∈ Dcut, (trailTo E Vcut d).length =
      ∑ d ∈ Dcut, (trailTo E Vcut d).toFinset.card := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdE := (Finset.mem_filter.mp hd).1
    have hds := (Finset.mem_filter.mp hd).2
    obtain ⟨himm, hmem, hhead, hint, _⟩ := trailTo_spec E Vcut hrev hdeg2 hdE hds
    have hnd := trail_nodup_of_int_not_cut E Vcut hrev hdeg2 himm hmem
      (fun h => by rw [hhead h]; exact hds) hint
    exact (List.toFinset_card_of_nodup hnd).symm
  rw [hcard_eq, ← Finset.card_biUnion]
  · refine Finset.card_le_card ?_
    intro f hf
    simp only [Finset.mem_biUnion, List.mem_toFinset] at hf
    rcases hf with ⟨d, hd, hfd⟩
    exact (trailTo_spec E Vcut hrev hdeg2 (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2).2.1 f hfd
  · intro d₁ hd₁ d₂ hd₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rw [List.mem_toFinset] at hf1 hf2
    exact hne (trailTo_eq_of_mem_inter E Vcut hrev hdeg2
      (Finset.mem_filter.mp hd₁).1 (Finset.mem_filter.mp hd₂).1
      (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2 hf1 hf2)

/-- Moreover, if every `e ∈ E` can reach `Vcut` along `E` (e.g., every component meets `Vcut`),
    the trails from `Vcut` cover all of `E`. Specifically, for any immersed path `p` in `E`
    starting at `Vcut` and ending in `Vcut`, `p` decomposes into `trailTo` pieces! -/
lemma trailTo_split_path {Γ : LabeledGraph S V}
    (E : Finset (OrientedEdge Γ)) (Vcut : Finset V)
    (hrev : ∀ f ∈ E, f.rev ∈ E)
    (hdeg2 : ∀ u ∈ subVerts E, u ∉ Vcut → subDeg E u = 2)
    {p : List (OrientedEdge Γ)} (hp : IsImmersedPath Γ p)
    (hmem : ∀ f ∈ p, f ∈ E)
    (hstart : ∀ h : 0 < p.length, (p[0]'h).src ∈ Vcut)
    (hend : ∀ h : 0 < p.length, (p[p.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).dst ∈ Vcut) :
    let d := p[0]'(List.length_pos_iff.mpr hp.1.1)
    let tr := trailTo E Vcut d
    tr.length ≤ p.length ∧ p.take tr.length = tr := by
  have hp_pos : 0 < p.length := List.length_pos_iff.mpr hp.1.1
  set d := p[0]'hp_pos
  have hdE : d ∈ E := hmem d (List.getElem_mem hp_pos)
  have hds : d.src ∈ Vcut := hstart hp_pos
  obtain ⟨ht_imm, ht_mem, ht_head, ht_int, _⟩ := trailTo_spec E Vcut hrev hdeg2 hdE hds
  have hlead : ∀ (k : ℕ) (hk1 : k < (trailTo E Vcut d).length) (hk2 : k < p.length),
      (trailTo E Vcut d)[k]'hk1 = p[k]'hk2 := by
    intro k
    induction k with
    | zero =>
      intro hk1 hk2
      exact ht_head hk1
    | succ k ih =>
      intro hk1 hk2
      have hprev := ih (Nat.lt_of_succ_lt hk1) (Nat.lt_of_succ_lt hk2)
      have hv_not : ((trailTo E Vcut d)[k]'(Nat.lt_of_succ_lt hk1)).dst ∉ Vcut := ht_int k hk1
      have hv_mem : ((trailTo E Vcut d)[k]'(Nat.lt_of_succ_lt hk1)).dst ∈ subVerts E :=
        Finset.mem_image.mpr ⟨_, hrev _ (ht_mem _ (List.getElem_mem (Nat.lt_of_succ_lt hk1))), rfl⟩
      obtain ⟨_, _, _, _, _, huniq⟩ := nextDeg2Edge_spec E hrev
        (ht_mem _ (List.getElem_mem (Nat.lt_of_succ_lt hk1))) (hdeg2 _ hv_mem hv_not)
      have hf1_ne : (trailTo E Vcut d)[k + 1]'hk1 ≠
          ((trailTo E Vcut d)[k]'(Nat.lt_of_succ_lt hk1)).rev := by
        intro h; apply ht_imm.2 k hk1; simpa [OrientedEdge.rev] using congrArg OrientedEdge.letter h
      have hf2_ne : p[k + 1]'hk2 ≠
          ((trailTo E Vcut d)[k]'(Nat.lt_of_succ_lt hk1)).rev := by
        intro h; apply hp.2 k hk2; rw [← hprev]; simpa [OrientedEdge.rev] using congrArg OrientedEdge.letter h
      have h1eq := huniq _ (ht_mem _ (List.getElem_mem hk1)) (ht_imm.1.2 k hk1) hf1_ne
      have h2eq := huniq _ (hmem _ (List.getElem_mem hk2)) (by rw [hprev]; exact hp.1.2 k hk2) hf2_ne
      exact h1eq.trans h2eq.symm
  have hle : (trailTo E Vcut d).length ≤ p.length := by
    by_contra hgt
    have hlast_eq := hlead (p.length - 1) (by omega) (Nat.sub_lt hp_pos Nat.zero_lt_one)
    exact ht_int (p.length - 1) (by omega) (hlast_eq ▸ hend hp_pos)
  refine ⟨hle, ?_⟩
  apply List.ext_getElem (by simp [hle])
  intro k hk1 hk2
  rw [List.getElem_take]
  exact (hlead k hk2 (by omega)).symm

end SubgraphsAndTrails

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound
