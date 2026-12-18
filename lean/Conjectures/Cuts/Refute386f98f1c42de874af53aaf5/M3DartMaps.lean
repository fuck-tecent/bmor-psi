import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps.GenusReduce

/-!
# Module M3: Combinatorial Dart Maps, Genus Reduction & Cone-Picture Surgeries

Owner: Builder B.
Imports: `Core` and private submodules under `M3DartMaps.*`.
Provides:
1. `ker_d2_eq_zero_of_no_reduced_spherical`: lifts any nonzero 2-cycle in `ker d2`
   to an oriented cone dart map, drops genus to 0 by cutting non-separating dual cycles
   and gluing oppositely oriented algebraic van Kampen disks `± D_β`, and applies
   the 4 cone-picture surgeries to obtain a reduced spherical cone picture.
2. `root_protected_of_no_reduced_rooted`: turns a trivial-label path from `r` to `y ≠ r`
   into a planar rooted cone picture via the algebraic van Kampen disk and reduces it
   via the 4 surgeries to obtain a reduced rooted cone picture.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section SharedSurgeryHelpers

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

private lemma edge_eq_rev_of_follow_inv {Γ : LabeledGraph S V} {e₁ e₂ : OrientedEdge Γ}
    (hsrc : e₂.src = e₁.dst) (hlet : e₂.letter = invLetter e₁.letter) :
    e₂ = e₁.rev :=
  OrientedEdge.ext hsrc hlet

private lemma edge_eq_rev_of_sameUndirected_inv {Γ : LabeledGraph S V} {e₁ e₂ : OrientedEdge Γ}
    (hsame : e₁.sameUndirected e₂) (hlet : e₂.letter = invLetter e₁.letter) :
    e₂ = e₁.rev := by
  rcases hsame with h | h
  · subst h
    exact (invLetter_ne_self e₁.letter hlet.symm).elim
  · rw [h, OrientedEdge.rev_rev]

private lemma sameUndirected_symm {Γ : LabeledGraph S V} {e₁ e₂ : OrientedEdge Γ}
    (h : e₁.sameUndirected e₂) : e₂.sameUndirected e₁ := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (OrientedEdge.rev_rev e₂).symm

private lemma no_sigma_fix_of_follow {Γ : LabeledGraph S V} (hGirth : GirthGe Γ 3)
    {M : DartMap} {edge : M.D → OrientedEdge Γ} {d : M.D}
    (hfol : (edge (M.σ d)).src = (edge d).dst) :
    M.σ d ≠ d := by
  intro hfix
  rw [hfix] at hfol
  exact girthGe_two_no_loops (girthGe_mono (by omega) hGirth) (edge d).src (edge d).letter
    (by rw [(edge d).hstep, ← hfol])

private lemma sigma_ne_self_of_same_src_ne (M : DartMap) {d₁ d₂ : M.D}
    (hsrc : M.src d₁ = M.src d₂) (hne : d₁ ≠ d₂) : M.σ d₁ ≠ d₁ := by
  intro hfix
  rcases M.σ_trans d₁ d₂ hsrc with ⟨k, hk⟩
  have hpow : ∀ n : ℕ, (M.σ ^ n) d₁ = d₁ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  exact hne ((hpow k).symm.trans hk)

private lemma sum_subtype_compl_pair {α β : Type*} [Fintype α] [DecidableEq α] [AddCommGroup β]
    (f : α → β) {d₁ d₂ : α} (hne : d₁ ≠ d₂) (hcancel : f d₁ + f d₂ = 0) :
    ∑ x : { x : α // x ≠ d₁ ∧ x ≠ d₂ }, f x.1 = ∑ x : α, f x := by
  have hsub : ∑ x : { x : α // x ≠ d₁ ∧ x ≠ d₂ }, f x.1 =
      ∑ x ∈ (Finset.univ.erase d₁).erase d₂, f x := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩
    · intro x _ y _ h; exact Subtype.ext h
    · intro a ha
      have h2 := Finset.mem_erase.mp ha
      have h1 := Finset.mem_erase.mp h2.2
      exact ⟨⟨a, h1.1, h2.1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsub]
  have hmem2 : d₂ ∈ (Finset.univ : Finset α).erase d₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have h1 := Finset.add_sum_erase ((Finset.univ : Finset α).erase d₁) f hmem2
  have h2 := Finset.add_sum_erase (Finset.univ : Finset α) f (Finset.mem_univ d₁)
  calc ∑ x ∈ (Finset.univ.erase d₁).erase d₂, f x
      = (f d₁ + f d₂) + ∑ x ∈ (Finset.univ.erase d₁).erase d₂, f x := by rw [hcancel, zero_add]
    _ = f d₁ + (f d₂ + ∑ x ∈ (Finset.univ.erase d₁).erase d₂, f x) := by rw [add_assoc]
    _ = f d₁ + ∑ x ∈ Finset.univ.erase d₁, f x := by rw [h1]
    _ = ∑ x : α, f x := h2

private lemma tightenMap_σ_val (M : DartMap) {d₁ d₂ : M.D}
    (hσ : M.σ d₁ = d₂) (hne : d₁ ≠ d₂) (x : (tightenMap M d₁ d₂ hne).D) :
    ((tightenMap M d₁ d₂ hne).σ x).1 = if M.σ x.1 = d₁ then M.σ d₂ else M.σ x.1 := by
  change (firstReturn M.σ (fun z => z ≠ d₁ ∧ z ≠ d₂) x).1 = _
  by_cases hx1 : M.σ x.1 = d₁
  · simp only [hx1, ↓reduceIte]
    have hσd2_1 : M.σ d₂ ≠ d₁ := fun heq => x.2.2 (M.σ.injective (hx1.trans heq.symm))
    have hσd2_2 : M.σ d₂ ≠ d₂ := fun heq => hne.symm (M.σ.injective (heq.trans hσ.symm))
    have hpow1 : (M.σ ^ 1) x.1 = d₁ := by simpa using hx1
    have hpow2 : (M.σ ^ 2) x.1 = d₂ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, Equiv.Perm.mul_apply, hpow1]
      simpa using hσ
    have hpow3 : (M.σ ^ 3) x.1 = M.σ d₂ := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, Equiv.Perm.mul_apply, hpow2]
      rfl
    have hstep := firstReturn_eq_of_step (π := M.σ) (P := fun z => z ≠ d₁ ∧ z ≠ d₂) (x := x)
      (k := 3) (by omega) (by rw [hpow3]; exact ⟨hσd2_1, hσd2_2⟩) (fun j hj0 hj3 => by
        have hj : j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl
        · rw [hpow1]; intro h; exact h.1 rfl
        · rw [hpow2]; intro h; exact h.2 rfl)
    exact hstep.trans hpow3
  · simp only [hx1, ↓reduceIte]
    have hx2 : M.σ x.1 ≠ d₂ := fun heq => x.2.1 (M.σ.injective (heq.trans hσ.symm))
    have hpow1 : (M.σ ^ 1) x.1 = M.σ x.1 := by simp
    have hstep := firstReturn_eq_of_step (π := M.σ) (P := fun z => z ≠ d₁ ∧ z ≠ d₂) (x := x)
      (k := 1) (by omega) (by rw [hpow1]; exact ⟨hx1, hx2⟩) (fun j hj0 hj1 => by omega)
    exact hstep.trans hpow1

private lemma swap_delete_firstReturn_val {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {d₁ d₂ : α}
    (hσ2_1 : σ d₂ ≠ d₁) (hσ2_2 : σ d₂ ≠ d₂)
    (P : α → Prop) [DecidablePred P] (hP : ∀ z, P z ↔ z ≠ d₁ ∧ z ≠ d₂)
    (x : { z : α // P z }) :
    (firstReturn (σ * Equiv.swap d₁ d₂) P x).1 =
      if σ x.1 = d₁ then σ d₂
      else if σ x.1 = d₂ then (if σ d₁ = d₁ then σ d₂ else σ d₁)
      else σ x.1 := by
  let σ' : Equiv.Perm α := σ * Equiv.swap d₁ d₂
  have hx12 := (hP x.1).mp x.2
  have hσ'x : σ' x.1 = σ x.1 := by
    change σ (Equiv.swap d₁ d₂ x.1) = σ x.1
    rw [Equiv.swap_apply_of_ne_of_ne hx12.1 hx12.2]
  have hσ'1 : σ' d₁ = σ d₂ := by
    change σ (Equiv.swap d₁ d₂ d₁) = σ d₂
    rw [Equiv.swap_apply_left]
  have hσ'2 : σ' d₂ = σ d₁ := by
    change σ (Equiv.swap d₁ d₂ d₂) = σ d₁
    rw [Equiv.swap_apply_right]
  by_cases h1 : σ x.1 = d₁
  · simp only [h1, ↓reduceIte]
    have hp1 : (σ' ^ 1) x.1 = d₁ := by simpa [hσ'x] using h1
    have hp2 : (σ' ^ 2) x.1 = σ d₂ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, Equiv.Perm.mul_apply, hp1]
      simpa using hσ'1
    have hstep := firstReturn_eq_of_step (π := σ') (P := P) (x := x) (k := 2) (by omega)
      (by rw [hp2]; exact (hP _).mpr ⟨hσ2_1, hσ2_2⟩)
      (fun j hj0 hj2 => by
        have hj : j = 1 := by omega
        subst hj; rw [hp1]; intro h; exact ((hP _).mp h).1 rfl)
    exact hstep.trans hp2
  · simp only [h1, ↓reduceIte]
    by_cases h2 : σ x.1 = d₂
    · simp only [h2, ↓reduceIte]
      have hσ1_2 : σ d₁ ≠ d₂ := fun heq => hx12.1 (σ.injective (h2.trans heq.symm))
      have hp1 : (σ' ^ 1) x.1 = d₂ := by simpa [hσ'x] using h2
      have hp2 : (σ' ^ 2) x.1 = σ d₁ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, Equiv.Perm.mul_apply, hp1]
        simpa using hσ'2
      by_cases hfix1 : σ d₁ = d₁
      · simp only [hfix1, ↓reduceIte]
        have hp2' : (σ' ^ 2) x.1 = d₁ := hp2.trans hfix1
        have hp3 : (σ' ^ 3) x.1 = σ d₂ := by
          rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, Equiv.Perm.mul_apply, hp2']
          simpa using hσ'1
        have hstep := firstReturn_eq_of_step (π := σ') (P := P) (x := x) (k := 3) (by omega)
          (by rw [hp3]; exact (hP _).mpr ⟨hσ2_1, hσ2_2⟩)
          (fun j hj0 hj3 => by
            have hj : j = 1 ∨ j = 2 := by omega
            rcases hj with rfl | rfl
            · rw [hp1]; intro h; exact ((hP _).mp h).2 rfl
            · rw [hp2']; intro h; exact ((hP _).mp h).1 rfl)
        exact hstep.trans hp3
      · simp only [hfix1, ↓reduceIte]
        have hstep := firstReturn_eq_of_step (π := σ') (P := P) (x := x) (k := 2) (by omega)
          (by rw [hp2]; exact (hP _).mpr ⟨hfix1, hσ1_2⟩)
          (fun j hj0 hj2 => by
            have hj : j = 1 := by omega
            subst hj; rw [hp1]; intro h; exact ((hP _).mp h).2 rfl)
        exact hstep.trans hp2
    · simp only [h2, ↓reduceIte]
      have hp1 : (σ' ^ 1) x.1 = σ x.1 := by simpa using hσ'x
      have hstep := firstReturn_eq_of_step (π := σ') (P := P) (x := x) (k := 1) (by omega)
        (by rw [hp1]; exact (hP _).mpr ⟨h1, h2⟩)
        (fun j hj0 hj1 => by omega)
      exact hstep.trans hp1

private lemma mergeMap_σ_val (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ ≠ M.src (M.α d₁))
    (hσ2_1 : M.σ (M.α d₁) ≠ d₁) (hσ2_2 : M.σ (M.α d₁) ≠ M.α d₁)
    (x : (mergeMap M d₁ hsrc).D) :
    (((mergeMap M d₁ hsrc).σ x).1 : M.D) =
      if M.σ x.1 = d₁ then M.σ (M.α d₁)
      else if M.σ x.1 = M.α d₁ then (if M.σ d₁ = d₁ then M.σ (M.α d₁) else M.σ d₁)
      else M.σ x.1 :=
  @swap_delete_firstReturn_val M.D M.finD M.decD M.σ d₁ (M.α d₁) hσ2_1 hσ2_2
    (keepAfterEdge (mergeMid M d₁ hsrc) d₁)
    (instDecidablePredKeepAfterEdge (mergeMid M d₁ hsrc) d₁)
    (fun _ => Iff.rfl) x

private lemma splitMap_σ_val (M : DartMap) (d₁ : M.D) (hsrc : M.src d₁ = M.src (M.α d₁))
    (hσ1_1 : M.σ d₁ ≠ d₁) (hσ2_1 : M.σ (M.α d₁) ≠ d₁) (hσ2_2 : M.σ (M.α d₁) ≠ M.α d₁)
    (x : (splitMap M d₁ hsrc).D) :
    (((splitMap M d₁ hsrc).σ x).1 : M.D) =
      if M.σ x.1 = d₁ then M.σ (M.α d₁)
      else if M.σ x.1 = M.α d₁ then M.σ d₁
      else M.σ x.1 := by
  have h := @swap_delete_firstReturn_val M.D M.finD M.decD M.σ d₁ (M.α d₁) hσ2_1 hσ2_2
    (keepAfterEdge (splitMid M d₁ hsrc) d₁)
    (instDecidablePredKeepAfterEdge (splitMid M d₁ hsrc) d₁)
    (fun _ => Iff.rfl) x
  refine Eq.trans h ?_
  simp only [hσ1_1, ↓reduceIte]
  rfl

end SharedSurgeryHelpers

section SphericalSurgeries

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

private lemma cone_swap_delete_follow_g {Γ : LabeledGraph S V} (P : ConeDartMap Γ)
    (d₁ : P.map.D) (hsame : (P.edge d₁).sameUndirected (P.edge (P.map.α d₁)))
    {y : P.map.D} {x : P.map.D}
    (hy : y = if P.map.σ x = d₁ then P.map.σ (P.map.α d₁)
      else if P.map.σ x = P.map.α d₁ then P.map.σ d₁
      else P.map.σ x) :
    (P.edge y).src = (P.edge x).dst ∧ P.g y = P.g x * evalLetter Γ (P.edge x).letter := by
  have hedge2 : P.edge (P.map.α d₁) = (P.edge d₁).rev :=
    edge_eq_rev_of_sameUndirected_inv hsame (P.match_α d₁)
  rw [hy]
  by_cases hx1 : P.map.σ x = d₁
  · simp only [hx1, ↓reduceIte]
    constructor
    · rw [P.follow_σ (P.map.α d₁), hedge2]
      have hfol := P.follow_σ x
      rw [hx1] at hfol
      exact hfol
    · rw [P.g_σ (P.map.α d₁), P.g_α d₁, P.match_α d₁, evalLetter_invLetter, mul_inv_cancel_right]
      have hg := P.g_σ x
      rw [hx1] at hg
      exact hg
  · simp only [hx1, ↓reduceIte]
    by_cases hx2 : P.map.σ x = P.map.α d₁
    · simp only [hx2, ↓reduceIte]
      constructor
      · rw [P.follow_σ d₁]
        have hdst : (P.edge d₁).dst = (P.edge (P.map.α d₁)).src := by rw [hedge2]; rfl
        have hfol := P.follow_σ x
        rw [hx2] at hfol
        exact hdst.trans hfol
      · rw [P.g_σ d₁, ← P.g_α d₁]
        have hg := P.g_σ x
        rw [hx2] at hg
        exact hg
    · simp only [hx2, ↓reduceIte]
      exact ⟨P.follow_σ x, P.g_σ x⟩

private lemma exists_reduced_spherical_of_planar_nonzero {Γ : LabeledGraph S V}
    (hGirth : GirthGe Γ 3) (P : ConeDartMap Γ) (hP : P.map.IsPlanar) (hz : P.chain ≠ 0) :
    Nonempty (ReducedSphericalPicture Γ) := by
  suffices h : ∀ n : ℕ, ∀ Q : ConeDartMap Γ,
      Fintype.card Q.map.D + Fintype.card Q.map.V = n →
      Q.map.IsPlanar → Q.chain ≠ 0 → Nonempty (ReducedSphericalPicture Γ) by
    exact h _ P rfl hP hz
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hmeas hQP hQz
    -- Surgery 1: Empty disk
    by_cases hEmpty : ∃ v₀ : Q.map.V, ∀ d : Q.map.D, Q.map.src d ≠ v₀
    · rcases hEmpty with ⟨v₀, hv₀⟩
      let M' := deleteIsolated Q.map v₀ hv₀
      let Q' : ConeDartMap Γ :=
        { map := M'
          edge := Q.edge
          g := Q.g
          follow_σ := Q.follow_σ
          g_σ := Q.g_σ
          match_α := Q.match_α
          g_α := Q.g_α }
      have hV : Fintype.card M'.V + 1 = Fintype.card Q.map.V := deleteIsolated_card_V Q.map v₀ hv₀
      have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
        change Fintype.card Q.map.D + Fintype.card M'.V < n
        omega
      exact ih _ hlt Q' rfl (deleteIsolated_isPlanar Q.map v₀ hv₀ hQP) hQz
    -- Surgery 2: Tightening
    · by_cases hTighten : ∃ d₁ : Q.map.D, (Q.edge (Q.map.σ d₁)).letter = invLetter (Q.edge d₁).letter
      · rcases hTighten with ⟨d₁, hlet⟩
        let d₂ := Q.map.σ d₁
        have hne : d₁ ≠ d₂ := fun heq => by
          have h1 : (Q.edge d₁).letter = invLetter (Q.edge d₁).letter := by
            have := hlet; change (Q.edge d₂).letter = invLetter (Q.edge d₁).letter at this
            rwa [← heq] at this
          exact invLetter_ne_self (Q.edge d₁).letter h1.symm
        have hedge2 : Q.edge d₂ = (Q.edge d₁).rev :=
          edge_eq_rev_of_follow_inv (Q.follow_σ d₁) hlet
        let M' := tightenMap Q.map d₁ d₂ hne
        have hgd2 : Q.g d₂ = Q.g d₁ * evalLetter Γ (Q.edge d₁).letter := Q.g_σ d₁
        let Q' : ConeDartMap Γ :=
          { map := M'
            edge := fun x => Q.edge x.1
            g := fun x => Q.g x.1
            follow_σ := fun x => by
              have hval := tightenMap_σ_val Q.map (d₁ := d₁) (d₂ := d₂) rfl hne x
              change (Q.edge ((tightenMap Q.map d₁ d₂ hne).σ x).1).src = (Q.edge x.1).dst
              rw [hval]
              split_ifs with hx1
              · rw [Q.follow_σ d₂, hedge2]
                have hfol := Q.follow_σ x.1
                rw [hx1] at hfol
                exact hfol
              · exact Q.follow_σ x.1
            g_σ := fun x => by
              have hval := tightenMap_σ_val Q.map (d₁ := d₁) (d₂ := d₂) rfl hne x
              change Q.g ((tightenMap Q.map d₁ d₂ hne).σ x).1 =
                Q.g x.1 * evalLetter Γ (Q.edge x.1).letter
              rw [hval]
              split_ifs with hx1
              · rw [Q.g_σ d₂, hgd2, hlet, evalLetter_invLetter, mul_inv_cancel_right]
                have hg := Q.g_σ x.1
                rw [hx1] at hg
                exact hg
              · exact Q.g_σ x.1
            match_α := fun x => by
              change (Q.edge (tightenαExt Q.map d₁ d₂ x.1)).letter = invLetter (Q.edge x.1).letter
              by_cases hα : Q.map.α d₁ = d₂
              · simp only [tightenαExt, hα, ↓reduceIte]
                exact Q.match_α x.1
              · rw [tightenαExt_eval_other Q.map hne hα x.2.1 x.2.2]
                split_ifs with hu hv
                · rw [hu, Q.match_α d₂, Q.match_α d₁, hlet]
                · rw [hv, Q.match_α d₁, Q.match_α d₂, hlet, invLetter_invLetter]
                · exact Q.match_α x.1
            g_α := fun x => by
              change Q.g (tightenαExt Q.map d₁ d₂ x.1) =
                Q.g x.1 * evalLetter Γ (Q.edge x.1).letter
              by_cases hα : Q.map.α d₁ = d₂
              · simp only [tightenαExt, hα, ↓reduceIte]
                exact Q.g_α x.1
              · rw [tightenαExt_eval_other Q.map hne hα x.2.1 x.2.2]
                split_ifs with hu hv
                · rw [hu, Q.g_α d₂, Q.g_α d₁, Q.match_α d₁, hgd2, hlet]
                · rw [hv, Q.g_α d₁, Q.g_α d₂, Q.match_α d₂, hgd2, hlet,
                    evalLetter_invLetter, invLetter_invLetter, mul_inv_cancel_right]
                · exact Q.g_α x.1 }
        have hch : Q'.chain = Q.chain := by
          change ∑ x : { z : Q.map.D // z ≠ d₁ ∧ z ≠ d₂ }, triChain Γ (Q.g x.1) (Q.edge x.1) =
            ∑ x : Q.map.D, triChain Γ (Q.g x) (Q.edge x)
          refine sum_subtype_compl_pair (fun x => triChain Γ (Q.g x) (Q.edge x)) hne ?_
          rw [hgd2, hedge2]
          exact triChain_add_rev Γ (Q.g d₁) (Q.edge d₁)
        have hD : Fintype.card M'.D + 2 = Fintype.card Q.map.D := tightenMap_card_D Q.map hne
        have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
          change Fintype.card M'.D + Fintype.card Q.map.V < n
          omega
        exact ih _ hlt Q' rfl (tightenMap_isPlanar Q.map rfl hne hQP) (hch.symm ▸ hQz)
      -- Surgery 3: Merging
      · by_cases hMerge : ∃ d₁ : Q.map.D,
            (Q.edge d₁).sameUndirected (Q.edge (Q.map.α d₁)) ∧ Q.map.src d₁ ≠ Q.map.src (Q.map.α d₁)
        · rcases hMerge with ⟨d₁, hsame, hsrc⟩
          have hne : d₁ ≠ Q.map.α d₁ := (Q.map.α_ne_self d₁).symm
          have hedge2 : Q.edge (Q.map.α d₁) = (Q.edge d₁).rev :=
            edge_eq_rev_of_sameUndirected_inv hsame (Q.match_α d₁)
          have hσ1_1 : Q.map.σ d₁ ≠ d₁ := no_sigma_fix_of_follow hGirth (Q.follow_σ d₁)
          have hσ2_2 : Q.map.σ (Q.map.α d₁) ≠ Q.map.α d₁ :=
            no_sigma_fix_of_follow hGirth (Q.follow_σ (Q.map.α d₁))
          have hσ2_1 : Q.map.σ (Q.map.α d₁) ≠ d₁ := fun heq =>
            hsrc.symm (by rw [← Q.map.src_σ (Q.map.α d₁), heq])
          let M' := mergeMap Q.map d₁ hsrc
          let Q' : ConeDartMap Γ :=
            { map := M'
              edge := fun x => Q.edge x.1
              g := fun x => Q.g x.1
              follow_σ := fun x =>
                (cone_swap_delete_follow_g Q d₁ hsame (by
                  have h := mergeMap_σ_val Q.map d₁ hsrc hσ2_1 hσ2_2 x
                  simp only [hσ1_1, ↓reduceIte] at h
                  exact h)).1
              g_σ := fun x =>
                (cone_swap_delete_follow_g Q d₁ hsame (by
                  have h := mergeMap_σ_val Q.map d₁ hsrc hσ2_1 hσ2_2 x
                  simp only [hσ1_1, ↓reduceIte] at h
                  exact h)).2
              match_α := fun x => Q.match_α x.1
              g_α := fun x => Q.g_α x.1 }
          have hch : Q'.chain = Q.chain := by
            change ∑ x : { z : Q.map.D // z ≠ d₁ ∧ z ≠ Q.map.α d₁ },
                triChain Γ (Q.g x.1) (Q.edge x.1) =
              ∑ x : Q.map.D, triChain Γ (Q.g x) (Q.edge x)
            refine sum_subtype_compl_pair (fun x => triChain Γ (Q.g x) (Q.edge x)) hne ?_
            rw [Q.g_α d₁, hedge2]
            exact triChain_add_rev Γ (Q.g d₁) (Q.edge d₁)
          have hD : Fintype.card M'.D + 2 = Fintype.card Q.map.D := mergeMap_card_D Q.map d₁ hsrc
          have hV : Fintype.card M'.V ≤ Fintype.card Q.map.V :=
            Fintype.card_subtype_le (fun v : Q.map.V => v ≠ Q.map.src (Q.map.α d₁))
          have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
            change Fintype.card M'.D + Fintype.card M'.V < n
            omega
          exact ih _ hlt Q' rfl (mergeMap_isPlanar Q.map d₁ hsrc hQP) (hch.symm ▸ hQz)
        -- Surgery 4: Splitting
        · by_cases hSplit : ∃ d₁ : Q.map.D,
              (Q.edge d₁).sameUndirected (Q.edge (Q.map.α d₁)) ∧
                Q.map.src d₁ = Q.map.src (Q.map.α d₁)
          · rcases hSplit with ⟨d₁, hsame, hsrc⟩
            push Not at hTighten
            have hne : d₁ ≠ Q.map.α d₁ := (Q.map.α_ne_self d₁).symm
            have hedge2 : Q.edge (Q.map.α d₁) = (Q.edge d₁).rev :=
              edge_eq_rev_of_sameUndirected_inv hsame (Q.match_α d₁)
            have hσ1_1 : Q.map.σ d₁ ≠ d₁ := no_sigma_fix_of_follow hGirth (Q.follow_σ d₁)
            have hσ2_2 : Q.map.σ (Q.map.α d₁) ≠ Q.map.α d₁ :=
              no_sigma_fix_of_follow hGirth (Q.follow_σ (Q.map.α d₁))
            have hσ2_1 : Q.map.σ (Q.map.α d₁) ≠ d₁ := fun heq =>
              hTighten (Q.map.α d₁) (by rw [heq, Q.match_α d₁, invLetter_invLetter])
            let M' := splitMap Q.map d₁ hsrc
            let Q' : ConeDartMap Γ :=
              { map := M'
                edge := fun x => Q.edge x.1
                g := fun x => Q.g x.1
                follow_σ := fun x =>
                  (cone_swap_delete_follow_g Q d₁ hsame
                    (splitMap_σ_val Q.map d₁ hsrc hσ1_1 hσ2_1 hσ2_2 x)).1
                g_σ := fun x =>
                  (cone_swap_delete_follow_g Q d₁ hsame
                    (splitMap_σ_val Q.map d₁ hsrc hσ1_1 hσ2_1 hσ2_2 x)).2
                match_α := fun x => Q.match_α x.1
                g_α := fun x => Q.g_α x.1 }
            have hch : Q'.chain = Q.chain := by
              change ∑ x : { z : Q.map.D // z ≠ d₁ ∧ z ≠ Q.map.α d₁ },
                  triChain Γ (Q.g x.1) (Q.edge x.1) =
                ∑ x : Q.map.D, triChain Γ (Q.g x) (Q.edge x)
              refine sum_subtype_compl_pair (fun x => triChain Γ (Q.g x) (Q.edge x)) hne ?_
              rw [Q.g_α d₁, hedge2]
              exact triChain_add_rev Γ (Q.g d₁) (Q.edge d₁)
            have hD : Fintype.card M'.D + 2 = Fintype.card Q.map.D := splitMap_card_D Q.map d₁ hsrc
            have hV : Fintype.card M'.V = Fintype.card Q.map.V + 1 := by
              change Fintype.card ({ v : Q.map.V // v ≠ Q.map.src d₁ } ⊕ Bool) =
                Fintype.card Q.map.V + 1
              rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_subtype]
              have hset : Finset.univ.filter (fun v : Q.map.V => v ≠ Q.map.src d₁) =
                  Finset.univ.erase (Q.map.src d₁) := by ext v; simp
              rw [hset]
              have hc := Finset.card_erase_add_one (Finset.mem_univ (Q.map.src d₁))
              rw [Finset.card_univ] at hc
              omega
            have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
              change Fintype.card M'.D + Fintype.card M'.V < n
              omega
            exact ih _ hlt Q' rfl (splitMap_isPlanar Q.map d₁ hsrc hQP) (hch.symm ▸ hQz)
          -- Irreducible: assemble ReducedSphericalPicture
          · push Not at hEmpty hTighten hMerge hSplit
            have hNonemptyV : Nonempty Q.map.V := by
              by_contra hEmpV
              have hIsEmpV : IsEmpty Q.map.V := not_nonempty_iff.mp hEmpV
              have hIsEmpD : IsEmpty Q.map.D := ⟨fun d => hIsEmpV.false (Q.map.src d)⟩
              apply hQz
              change ∑ d : Q.map.D, triChain Γ (Q.g d) (Q.edge d) = 0
              exact Fintype.sum_empty _
            refine ⟨{
              map := Q.map
              planar := hQP
              nonempty_disks := hNonemptyV
              disk_nonempty := hEmpty
              edge := Q.edge
              follow_σ := Q.follow_σ
              immersed_σ := hTighten
              match_α := Q.match_α
              reduced_α := fun d hsame => hSplit d hsame (hMerge d hsame) }⟩

end SphericalSurgeries

section RootedSurgeries

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- A planar rooted cone picture whose outer boundary reads a path from `r` to `y`. -/
private structure RootedPicture (Γ : LabeledGraph S V) (r y : V) where
  map : DartMap
  planar : map.IsPlanar
  outer : map.V
  breakDart : map.D
  breakDart_src : map.src breakDart = outer
  edge : map.D → OrientedEdge Γ
  starts_at_root : (edge breakDart).src = r
  ends_at_y : (edge (map.σ⁻¹ breakDart)).dst = y
  follow_σ : ∀ d : map.D, map.σ d ≠ breakDart → (edge (map.σ d)).src = (edge d).dst
  match_α : ∀ d : map.D, (edge (map.α d)).letter = invLetter (edge d).letter

private noncomputable def rootedPictureOfPath {Γ : LabeledGraph S V} {r y : V}
    {w : List (SignedLetter S)} (hfollow : Γ.follow r w = some y) (hy : y ≠ r)
    (C : CappedPicture Γ w) : RootedPicture Γ r y := by
  have hw_pos : 0 < w.length := by
    cases w with
    | nil =>
      simp only [LabeledGraph.follow_nil, Option.some.injEq] at hfollow
      exact (hy hfollow.symm).elim
    | cons _ _ => exact Nat.succ_pos _
  let edges := followToEdges Γ r w y hfollow
  have hlen : edges.length = w.length := followToEdges_length Γ r w y hfollow
  let edgeFun : C.map.D → OrientedEdge Γ := fun d =>
    if hd : C.map.src d = C.outer then
      edges[(C.findOuter d hd).1]'(by rw [hlen]; exact (C.findOuter d hd).2)
    else
      C.edge d hd
  have hedge_outer : ∀ i : Fin w.length,
      edgeFun (C.outerDarts i) = edges[i.1]'(by rw [hlen]; exact i.2) := by
    intro i
    dsimp only [edgeFun]
    have hd : C.map.src (C.outerDarts i) = C.outer := C.outerDarts_src i
    simp only [hd, ↓reduceDIte]
    have hf : (C.findOuter (C.outerDarts i) hd).1 = i.1 :=
      congrArg Fin.val (C.findOuter_outerDarts i)
    simp only [hf]
  have hedge_let : ∀ d : C.map.D, (edgeFun d).letter = C.letter d := by
    intro d
    by_cases hd : C.map.src d = C.outer
    · let i := C.findOuter d hd
      have hdi : C.outerDarts i = d := C.outerDarts_findOuter d hd
      rw [← hdi, hedge_outer i, C.outer_letter i]
      exact followToEdges_letter Γ r w y hfollow i.1 i.2
    · dsimp only [edgeFun]
      simp only [hd, ↓reduceDIte]
      exact C.edge_letter d hd
  have hσ_last : C.map.σ (C.outerDarts ⟨w.length - 1, by omega⟩) = C.outerDarts ⟨0, hw_pos⟩ := by
    have h := C.outerDarts_σ ⟨w.length - 1, by omega⟩
    have hmod : (w.length - 1 + 1) % w.length = 0 := by
      rw [Nat.sub_add_cancel hw_pos, Nat.mod_self]
    have hidx : (⟨(w.length - 1 + 1) % w.length, Nat.mod_lt _ hw_pos⟩ : Fin w.length) =
        ⟨0, hw_pos⟩ := Fin.ext hmod
    rw [hidx] at h
    exact h
  have hσ_inv_break : C.map.σ⁻¹ (C.outerDarts ⟨0, hw_pos⟩) =
      C.outerDarts ⟨w.length - 1, by omega⟩ :=
    (Equiv.symm_apply_eq C.map.σ).mpr hσ_last.symm
  refine
    { map := C.map
      planar := C.planar
      outer := C.outer
      breakDart := C.outerDarts ⟨0, hw_pos⟩
      breakDart_src := C.outerDarts_src ⟨0, hw_pos⟩
      edge := edgeFun
      starts_at_root := by
        rw [hedge_outer ⟨0, hw_pos⟩]
        exact followToEdges_head_src Γ r w y hfollow hw_pos
      ends_at_y := by
        rw [hσ_inv_break, hedge_outer ⟨w.length - 1, by omega⟩]
        exact followToEdges_last_dst Γ r w y hfollow hw_pos
      follow_σ := fun d hnb => by
        by_cases hd : C.map.src d = C.outer
        · let i := C.findOuter d hd
          have hdi : C.outerDarts i = d := C.outerDarts_findOuter d hd
          have hlt : i.1 + 1 < w.length := by
            by_contra hge
            have heq : i.1 = w.length - 1 := by omega
            have hi_eq : i = ⟨w.length - 1, by omega⟩ := Fin.ext heq
            apply hnb
            rw [← hdi, hi_eq, hσ_last]
          have hσi : C.map.σ d = C.outerDarts ⟨i.1 + 1, hlt⟩ := by
            rw [← hdi, C.outerDarts_σ i]
            congr 1
            apply Fin.ext
            dsimp only
            exact Nat.mod_eq_of_lt hlt
          rw [hσi, ← hdi, hedge_outer ⟨i.1 + 1, hlt⟩, hedge_outer i]
          exact followToEdges_chain Γ r w y hfollow i.1 hlt
        · have hdσ : C.map.src (C.map.σ d) ≠ C.outer := by rw [C.map.src_σ]; exact hd
          dsimp only [edgeFun]
          simp only [hd, hdσ, ↓reduceDIte]
          exact C.follow_σ_inner d hd
      match_α := fun d => by
        rw [hedge_let, hedge_let]
        exact C.match_α_letter d }

private lemma rooted_sigma_inv_eq {M : DartMap} {a b : M.D} (h : M.σ a = b) :
    M.σ⁻¹ b = a :=
  (Equiv.symm_apply_eq M.σ).mpr h.symm

private lemma exists_reduced_rooted_of_rootedPicture {Γ : LabeledGraph S V} {r y : V}
    (hGirth : GirthGe Γ 3) (hy : y ≠ r) (P : RootedPicture Γ r y) :
    Nonempty (ReducedRootedPicture Γ r) := by
  suffices h : ∀ n : ℕ, ∀ Q : RootedPicture Γ r y,
      Fintype.card Q.map.D + Fintype.card Q.map.V = n →
      Nonempty (ReducedRootedPicture Γ r) by
    exact h _ P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hmeas
    -- Surgery 1: Empty disk
    by_cases hEmpty : ∃ v₀ : Q.map.V, ∀ d : Q.map.D, Q.map.src d ≠ v₀
    · rcases hEmpty with ⟨v₀, hv₀⟩
      have hv₀_ne : Q.outer ≠ v₀ := by
        rw [← Q.breakDart_src]; exact hv₀ Q.breakDart
      let M' := deleteIsolated Q.map v₀ hv₀
      let Q' : RootedPicture Γ r y :=
        { map := M'
          planar := deleteIsolated_isPlanar Q.map v₀ hv₀ Q.planar
          outer := ⟨Q.outer, hv₀_ne⟩
          breakDart := Q.breakDart
          breakDart_src := Subtype.ext Q.breakDart_src
          edge := Q.edge
          starts_at_root := Q.starts_at_root
          ends_at_y := Q.ends_at_y
          follow_σ := Q.follow_σ
          match_α := Q.match_α }
      have hV : Fintype.card M'.V + 1 = Fintype.card Q.map.V := deleteIsolated_card_V Q.map v₀ hv₀
      have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
        change Fintype.card Q.map.D + Fintype.card M'.V < n
        omega
      exact ih _ hlt Q' rfl
    -- Surgery 2: Tightening
    · by_cases hTighten : ∃ d₁ : Q.map.D,
          Q.map.σ d₁ ≠ Q.breakDart ∧ (Q.edge (Q.map.σ d₁)).letter = invLetter (Q.edge d₁).letter
      · rcases hTighten with ⟨d₁, hd2_nb, hlet⟩
        let d₂ := Q.map.σ d₁
        have hne : d₁ ≠ d₂ := fun heq => by
          have h1 : (Q.edge d₁).letter = invLetter (Q.edge d₁).letter := by
            have := hlet; change (Q.edge d₂).letter = invLetter (Q.edge d₁).letter at this
            rwa [← heq] at this
          exact invLetter_ne_self (Q.edge d₁).letter h1.symm
        have hedge2 : Q.edge d₂ = (Q.edge d₁).rev :=
          edge_eq_rev_of_follow_inv (Q.follow_σ d₁ hd2_nb) hlet
        let M' := tightenMap Q.map d₁ d₂ hne
        have hmatch' : ∀ x : M'.D, (Q.edge (M'.α x).1).letter = invLetter (Q.edge x.1).letter := by
          intro x
          change (Q.edge (tightenαExt Q.map d₁ d₂ x.1)).letter = invLetter (Q.edge x.1).letter
          by_cases hα : Q.map.α d₁ = d₂
          · simp only [tightenαExt, hα, ↓reduceIte]
            exact Q.match_α x.1
          · rw [tightenαExt_eval_other Q.map hne hα x.2.1 x.2.2]
            split_ifs with hu hv
            · rw [hu, Q.match_α d₂, Q.match_α d₁, hlet]
            · rw [hv, Q.match_α d₁, Q.match_α d₂, hlet, invLetter_invLetter]
            · exact Q.match_α x.1
        have hD : Fintype.card M'.D + 2 = Fintype.card Q.map.D := tightenMap_card_D Q.map hne
        by_cases hd1_b : d₁ = Q.breakDart
        · have hσd2_1 : Q.map.σ d₂ ≠ d₁ := by
            intro h
            have hinv : Q.map.σ⁻¹ Q.breakDart = d₂ :=
              rooted_sigma_inv_eq (h.trans hd1_b)
            have hyr : y = r := by
              rw [← Q.ends_at_y, hinv, hedge2]
              change (Q.edge d₁).src = r
              rw [hd1_b, Q.starts_at_root]
            exact hy hyr
          have hσd2_2 : Q.map.σ d₂ ≠ d₂ := fun heq => hne.symm (Q.map.σ.injective heq)
          have hσd2_nb : Q.map.σ d₂ ≠ Q.breakDart := hd1_b ▸ hσd2_1
          let b' : M'.D := ⟨Q.map.σ d₂, hσd2_1, hσd2_2⟩
          let Q' : RootedPicture Γ r y :=
            { map := M'
              planar := tightenMap_isPlanar Q.map rfl hne Q.planar
              outer := Q.outer
              breakDart := b'
              breakDart_src := by
                change Q.map.src (Q.map.σ d₂) = Q.outer
                rw [Q.map.src_σ, Q.map.src_σ, hd1_b, Q.breakDart_src]
              edge := fun x => Q.edge x.1
              starts_at_root := by
                change (Q.edge (Q.map.σ d₂)).src = r
                rw [Q.follow_σ d₂ hσd2_nb, hedge2]
                change (Q.edge d₁).src = r
                rw [hd1_b, Q.starts_at_root]
              ends_at_y := by
                let z := Q.map.σ⁻¹ Q.breakDart
                have hσz : Q.map.σ z = d₁ := by rw [hd1_b]; simp [z]
                have hz1 : z ≠ d₁ := fun heq => by rw [heq] at hσz; exact hne hσz.symm
                have hz2 : z ≠ d₂ := fun heq => by rw [heq] at hσz; exact hσd2_1 hσz
                let z' : M'.D := ⟨z, hz1, hz2⟩
                have hM'z : M'.σ z' = b' := by
                  apply Subtype.ext
                  change (M'.σ z').1 = Q.map.σ d₂
                  rw [tightenMap_σ_val Q.map rfl hne z']
                  change (if Q.map.σ z = d₁ then Q.map.σ d₂ else Q.map.σ z) = Q.map.σ d₂
                  rw [hσz]
                  simp only [↓reduceIte]
                rw [rooted_sigma_inv_eq hM'z]
                exact Q.ends_at_y
              follow_σ := fun x hxnb => by
                have hval := tightenMap_σ_val Q.map (d₁ := d₁) (d₂ := d₂) rfl hne x
                have hx1 : Q.map.σ x.1 ≠ d₁ := fun heq => by
                  apply hxnb
                  apply Subtype.ext
                  change (M'.σ x).1 = Q.map.σ d₂
                  rw [hval]
                  simp only [heq, ↓reduceIte]
                change (Q.edge (M'.σ x).1).src = (Q.edge x.1).dst
                rw [hval]
                simp only [hx1, ↓reduceIte]
                exact Q.follow_σ x.1 (hd1_b ▸ hx1)
              match_α := hmatch' }
          have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
            change Fintype.card M'.D + Fintype.card Q.map.V < n
            omega
          exact ih _ hlt Q' rfl
        · let b' : M'.D := ⟨Q.breakDart, Ne.symm hd1_b, Ne.symm hd2_nb⟩
          let Q' : RootedPicture Γ r y :=
            { map := M'
              planar := tightenMap_isPlanar Q.map rfl hne Q.planar
              outer := Q.outer
              breakDart := b'
              breakDart_src := Q.breakDart_src
              edge := fun x => Q.edge x.1
              starts_at_root := Q.starts_at_root
              ends_at_y := by
                let z := Q.map.σ⁻¹ Q.breakDart
                have hσz : Q.map.σ z = Q.breakDart := by simp [z]
                have hz1 : z ≠ d₁ := fun heq => by rw [heq] at hσz; exact hd2_nb hσz
                by_cases hz2 : z = d₂
                · have hσd2 : Q.map.σ d₂ = Q.breakDart := by rw [← hz2, hσz]
                  let w := Q.map.σ⁻¹ d₁
                  have hσw : Q.map.σ w = d₁ := by simp [w]
                  have hw1 : w ≠ d₁ := fun heq => by rw [heq] at hσw; exact hne hσw.symm
                  have hw2 : w ≠ d₂ := fun heq => by
                    rw [heq, hσd2] at hσw; exact hd1_b hσw.symm
                  let w' : M'.D := ⟨w, hw1, hw2⟩
                  have hM'w : M'.σ w' = b' := by
                    apply Subtype.ext
                    change (M'.σ w').1 = Q.breakDart
                    rw [tightenMap_σ_val Q.map rfl hne w']
                    change (if Q.map.σ w = d₁ then Q.map.σ d₂ else Q.map.σ w) = Q.breakDart
                    rw [hσw]
                    simp only [↓reduceIte, hσd2]
                  rw [rooted_sigma_inv_eq hM'w]
                  change (Q.edge w).dst = y
                  rw [← Q.follow_σ w (by rw [hσw]; exact hd1_b), hσw]
                  have hrev : (Q.edge d₁).src = (Q.edge d₂).dst := by rw [hedge2]; rfl
                  rw [hrev, ← hz2]
                  exact Q.ends_at_y
                · let z' : M'.D := ⟨z, hz1, hz2⟩
                  have hM'z : M'.σ z' = b' := by
                    apply Subtype.ext
                    change (M'.σ z').1 = Q.breakDart
                    rw [tightenMap_σ_val Q.map rfl hne z']
                    change (if Q.map.σ z = d₁ then Q.map.σ d₂ else Q.map.σ z) = Q.breakDart
                    rw [hσz]
                    simp only [Ne.symm hd1_b, ↓reduceIte]
                  rw [rooted_sigma_inv_eq hM'z]
                  exact Q.ends_at_y
              follow_σ := fun x hxnb => by
                have hval := tightenMap_σ_val Q.map (d₁ := d₁) (d₂ := d₂) rfl hne x
                change (Q.edge (M'.σ x).1).src = (Q.edge x.1).dst
                rw [hval]
                by_cases hx1 : Q.map.σ x.1 = d₁
                · simp only [hx1, ↓reduceIte]
                  have hσd2_nb : Q.map.σ d₂ ≠ Q.breakDart := fun heq => by
                    apply hxnb
                    apply Subtype.ext
                    change (M'.σ x).1 = Q.breakDart
                    rw [hval]
                    simp only [hx1, ↓reduceIte, heq]
                  rw [Q.follow_σ d₂ hσd2_nb, hedge2]
                  have hfol := Q.follow_σ x.1 (by rw [hx1]; exact hd1_b)
                  rw [hx1] at hfol
                  exact hfol
                · simp only [hx1, ↓reduceIte]
                  have hσx_nb : Q.map.σ x.1 ≠ Q.breakDart := fun heq => by
                    apply hxnb
                    apply Subtype.ext
                    change (M'.σ x).1 = Q.breakDart
                    rw [hval]
                    simp only [hx1, ↓reduceIte]
                    exact heq
                  exact Q.follow_σ x.1 hσx_nb
              match_α := hmatch' }
          have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
            change Fintype.card M'.D + Fintype.card Q.map.V < n
            omega
          exact ih _ hlt Q' rfl
      -- Surgery 3: Merging
      · by_cases hMerge : ∃ d₁ : Q.map.D,
            (Q.edge d₁).sameUndirected (Q.edge (Q.map.α d₁)) ∧ Q.map.src d₁ ≠ Q.map.src (Q.map.α d₁)
        · have hMerge' : ∃ d₁ : Q.map.D,
              (Q.edge d₁).sameUndirected (Q.edge (Q.map.α d₁)) ∧
                Q.map.src d₁ ≠ Q.map.src (Q.map.α d₁) ∧ Q.map.src (Q.map.α d₁) ≠ Q.outer := by
            rcases hMerge with ⟨d, hsame, hsrc⟩
            by_cases ho : Q.map.src (Q.map.α d) = Q.outer
            · refine ⟨Q.map.α d, ?_, ?_, ?_⟩
              · rw [Q.map.α_invol]; exact sameUndirected_symm hsame
              · rw [Q.map.α_invol]; exact hsrc.symm
              · rw [Q.map.α_invol]; rw [← ho]; exact hsrc
            · exact ⟨d, hsame, hsrc, ho⟩
          rcases hMerge' with ⟨d₁, hsame, hsrc, hd2_no⟩
          let d₂ := Q.map.α d₁
          have hne : d₁ ≠ d₂ := (Q.map.α_ne_self d₁).symm
          have hedge2 : Q.edge d₂ = (Q.edge d₁).rev :=
            edge_eq_rev_of_sameUndirected_inv hsame (Q.match_α d₁)
          have hd2_nb : d₂ ≠ Q.breakDart := fun heq => by
            apply hd2_no
            change Q.map.src d₂ = Q.outer
            rw [heq, Q.breakDart_src]
          have hσd2_nb : Q.map.σ d₂ ≠ Q.breakDart := fun heq => by
            apply hd2_no
            change Q.map.src d₂ = Q.outer
            rw [← Q.map.src_σ d₂, heq, Q.breakDart_src]
          have hσd2_1 : Q.map.σ d₂ ≠ d₁ := fun heq =>
            hsrc.symm (by rw [← Q.map.src_σ d₂, heq])
          have hσd2_2 : Q.map.σ d₂ ≠ d₂ :=
            no_sigma_fix_of_follow hGirth (Q.follow_σ d₂ hσd2_nb)
          have hσd1_2 : Q.map.σ d₁ ≠ d₂ := fun heq =>
            hsrc (by rw [← Q.map.src_σ d₁, heq])
          let M' := mergeMap Q.map d₁ hsrc
          have hM'σ : ∀ x : M'.D, (M'.σ x).1 =
              if Q.map.σ x.1 = d₁ then Q.map.σ d₂
              else if Q.map.σ x.1 = d₂ then (if Q.map.σ d₁ = d₁ then Q.map.σ d₂ else Q.map.σ d₁)
              else Q.map.σ x.1 := fun x =>
            mergeMap_σ_val Q.map d₁ hsrc hσd2_1 hσd2_2 x
          have hD : Fintype.card M'.D + 2 = Fintype.card Q.map.D := mergeMap_card_D Q.map d₁ hsrc
          have hV : Fintype.card M'.V ≤ Fintype.card Q.map.V :=
            Fintype.card_subtype_le (fun v : Q.map.V => v ≠ Q.map.src d₂)
          by_cases hd1_b : d₁ = Q.breakDart
          · let b' : M'.D := ⟨Q.map.σ d₂, hσd2_1, hσd2_2⟩
            let Q' : RootedPicture Γ r y :=
              { map := M'
                planar := mergeMap_isPlanar Q.map d₁ hsrc Q.planar
                outer := ⟨Q.outer, hd2_no.symm⟩
                breakDart := b'
                breakDart_src := by
                  apply Subtype.ext
                  change (if h : Q.map.src (Q.map.σ d₂) = Q.map.src d₂ then
                    (⟨Q.map.src d₁, hsrc⟩ : M'.V) else ⟨Q.map.src (Q.map.σ d₂), h⟩).1 = Q.outer
                  have h1 : Q.map.src (Q.map.σ d₂) = Q.map.src d₂ := Q.map.src_σ d₂
                  simp only [h1, ↓reduceDIte, hd1_b, Q.breakDart_src]
                edge := fun x => Q.edge x.1
                starts_at_root := by
                  change (Q.edge (Q.map.σ d₂)).src = r
                  rw [Q.follow_σ d₂ hσd2_nb, hedge2]
                  change (Q.edge d₁).src = r
                  rw [hd1_b, Q.starts_at_root]
                ends_at_y := by
                  by_cases hfix1 : Q.map.σ d₁ = d₁
                  · let z := Q.map.σ⁻¹ d₂
                    have hσz : Q.map.σ z = d₂ := by simp [z]
                    have hz1 : z ≠ d₁ := fun heq => by rw [heq] at hσz; exact hσd1_2 hσz
                    have hz2 : z ≠ d₂ := fun heq => by rw [heq] at hσz; exact hσd2_2 hσz
                    let z' : M'.D := ⟨z, hz1, hz2⟩
                    have hM'z : M'.σ z' = b' := by
                      apply Subtype.ext
                      change (M'.σ z').1 = Q.map.σ d₂
                      rw [hM'σ z']
                      change (if Q.map.σ z = d₁ then Q.map.σ d₂
                        else if Q.map.σ z = d₂ then (if Q.map.σ d₁ = d₁ then Q.map.σ d₂ else Q.map.σ d₁)
                        else Q.map.σ z) = Q.map.σ d₂
                      rw [hσz]
                      simp only [hne.symm, hfix1, ↓reduceIte]
                    rw [rooted_sigma_inv_eq hM'z]
                    change (Q.edge z).dst = y
                    rw [← Q.follow_σ z (by rw [hσz]; exact hd2_nb), hσz]
                    have hrev : (Q.edge d₂).src = (Q.edge d₁).dst := by rw [hedge2]; rfl
                    have hinv : Q.map.σ⁻¹ Q.breakDart = d₁ :=
                      rooted_sigma_inv_eq (hfix1.trans hd1_b)
                    rw [hrev, ← hinv, Q.ends_at_y]
                  · let z := Q.map.σ⁻¹ d₁
                    have hσz : Q.map.σ z = d₁ := by simp [z]
                    have hz1 : z ≠ d₁ := fun heq => by rw [heq] at hσz; exact hfix1 hσz
                    have hz2 : z ≠ d₂ := fun heq => by rw [heq] at hσz; exact hσd2_1 hσz
                    let z' : M'.D := ⟨z, hz1, hz2⟩
                    have hM'z : M'.σ z' = b' := by
                      apply Subtype.ext
                      change (M'.σ z').1 = Q.map.σ d₂
                      rw [hM'σ z']
                      change (if Q.map.σ z = d₁ then Q.map.σ d₂
                        else if Q.map.σ z = d₂ then (if Q.map.σ d₁ = d₁ then Q.map.σ d₂ else Q.map.σ d₁)
                        else Q.map.σ z) = Q.map.σ d₂
                      rw [hσz]
                      simp only [↓reduceIte]
                    rw [rooted_sigma_inv_eq hM'z]
                    change (Q.edge (Q.map.σ⁻¹ d₁)).dst = y
                    rw [hd1_b, Q.ends_at_y]
                follow_σ := fun x hxnb => by
                  rw [hM'σ x]
                  by_cases hx1 : Q.map.σ x.1 = d₁
                  · exfalso
                    apply hxnb
                    apply Subtype.ext
                    change (M'.σ x).1 = Q.map.σ d₂
                    rw [hM'σ x]
                    simp only [hx1, ↓reduceIte]
                    rfl
                  · simp only [hx1, ↓reduceIte]
                    by_cases hx2 : Q.map.σ x.1 = d₂
                    · simp only [hx2, ↓reduceIte]
                      by_cases hfix1 : Q.map.σ d₁ = d₁
                      · exfalso
                        apply hxnb
                        apply Subtype.ext
                        change (M'.σ x).1 = Q.map.σ d₂
                        rw [hM'σ x]
                        simp only [hx1, ↓reduceIte]
                        simp only [hx2, hfix1, ↓reduceIte]
                        rfl
                      · simp only [hfix1, ↓reduceIte]
                        rw [Q.follow_σ d₁ (hd1_b ▸ hfix1)]
                        have hrev : (Q.edge d₁).dst = (Q.edge d₂).src := by rw [hedge2]; rfl
                        have hfol := Q.follow_σ x.1 (by rw [hx2]; exact hd2_nb)
                        rw [hx2] at hfol
                        exact hrev.trans hfol
                    · simp only [hx2, ↓reduceIte]
                      exact Q.follow_σ x.1 (hd1_b ▸ hx1)
                match_α := fun x => Q.match_α x.1 }
            have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
              change Fintype.card M'.D + Fintype.card M'.V < n
              omega
            exact ih _ hlt Q' rfl
          · have hσd1_1 : Q.map.σ d₁ ≠ d₁ := fun hfix =>
              no_sigma_fix_of_follow hGirth (Q.follow_σ d₁ (by rw [hfix]; exact hd1_b)) hfix
            let b' : M'.D := ⟨Q.breakDart, Ne.symm hd1_b, Ne.symm hd2_nb⟩
            let Q' : RootedPicture Γ r y :=
              { map := M'
                planar := mergeMap_isPlanar Q.map d₁ hsrc Q.planar
                outer := ⟨Q.outer, hd2_no.symm⟩
                breakDart := b'
                breakDart_src := by
                  apply Subtype.ext
                  change (if h : Q.map.src Q.breakDart = Q.map.src d₂ then
                    (⟨Q.map.src d₁, hsrc⟩ : M'.V) else ⟨Q.map.src Q.breakDart, h⟩).1 = Q.outer
                  have hne' : Q.map.src Q.breakDart ≠ Q.map.src d₂ := by
                    rw [Q.breakDart_src]; exact hd2_no.symm
                  simp only [hne', ↓reduceDIte]
                  exact Q.breakDart_src
                edge := fun x => Q.edge x.1
                starts_at_root := Q.starts_at_root
                ends_at_y := by
                  let z := Q.map.σ⁻¹ Q.breakDart
                  have hσz : Q.map.σ z = Q.breakDart := by simp [z]
                  have hz2 : z ≠ d₂ := fun heq => by rw [heq] at hσz; exact hσd2_nb hσz
                  by_cases hz1 : z = d₁
                  · have hσd1 : Q.map.σ d₁ = Q.breakDart := by rw [← hz1, hσz]
                    let w := Q.map.σ⁻¹ d₂
                    have hσw : Q.map.σ w = d₂ := by simp [w]
                    have hw1 : w ≠ d₁ := fun heq => by rw [heq] at hσw; exact hσd1_2 hσw
                    have hw2 : w ≠ d₂ := fun heq => by rw [heq] at hσw; exact hσd2_2 hσw
                    let w' : M'.D := ⟨w, hw1, hw2⟩
                    have hM'w : M'.σ w' = b' := by
                      apply Subtype.ext
                      change (M'.σ w').1 = Q.breakDart
                      rw [hM'σ w']
                      change (if Q.map.σ w = d₁ then Q.map.σ d₂
                        else if Q.map.σ w = d₂ then (if Q.map.σ d₁ = d₁ then Q.map.σ d₂ else Q.map.σ d₁)
                        else Q.map.σ w) = Q.breakDart
                      rw [hσw]
                      simp only [hne.symm, ↓reduceIte]
                      simp only [hσd1_1, ↓reduceIte]
                      exact hσd1
                    rw [rooted_sigma_inv_eq hM'w]
                    change (Q.edge w).dst = y
                    rw [← Q.follow_σ w (by rw [hσw]; exact hd2_nb), hσw]
                    have hrev : (Q.edge d₂).src = (Q.edge d₁).dst := by rw [hedge2]; rfl
                    rw [hrev, ← hz1]
                    exact Q.ends_at_y
                  · let z' : M'.D := ⟨z, hz1, hz2⟩
                    have hM'z : M'.σ z' = b' := by
                      apply Subtype.ext
                      change (M'.σ z').1 = Q.breakDart
                      rw [hM'σ z']
                      change (if Q.map.σ z = d₁ then Q.map.σ d₂
                        else if Q.map.σ z = d₂ then (if Q.map.σ d₁ = d₁ then Q.map.σ d₂ else Q.map.σ d₁)
                        else Q.map.σ z) = Q.breakDart
                      rw [hσz]
                      simp only [Ne.symm hd1_b, Ne.symm hd2_nb, ↓reduceIte]
                    rw [rooted_sigma_inv_eq hM'z]
                    exact Q.ends_at_y
                follow_σ := fun x hxnb => by
                  rw [hM'σ x]
                  by_cases hx1 : Q.map.σ x.1 = d₁
                  · simp only [hx1, ↓reduceIte]
                    rw [Q.follow_σ d₂ hσd2_nb, hedge2]
                    have hfol := Q.follow_σ x.1 (by rw [hx1]; exact hd1_b)
                    rw [hx1] at hfol
                    exact hfol
                  · simp only [hx1, ↓reduceIte]
                    by_cases hx2 : Q.map.σ x.1 = d₂
                    · simp only [hx2, hσd1_1, ↓reduceIte]
                      have hσd1_nb : Q.map.σ d₁ ≠ Q.breakDart := fun heq => by
                        apply hxnb
                        apply Subtype.ext
                        change (M'.σ x).1 = Q.breakDart
                        rw [hM'σ x]
                        simp only [hx1, ↓reduceIte]
                        simp only [hx2, hσd1_1, ↓reduceIte]
                        exact heq
                      rw [Q.follow_σ d₁ hσd1_nb]
                      have hrev : (Q.edge d₁).dst = (Q.edge d₂).src := by rw [hedge2]; rfl
                      have hfol := Q.follow_σ x.1 (by rw [hx2]; exact hd2_nb)
                      rw [hx2] at hfol
                      exact hrev.trans hfol
                    · simp only [hx2, ↓reduceIte]
                      have hσx_nb : Q.map.σ x.1 ≠ Q.breakDart := fun heq => by
                        apply hxnb
                        apply Subtype.ext
                        change (M'.σ x).1 = Q.breakDart
                        rw [hM'σ x]
                        simp only [hx1, hx2, ↓reduceIte]
                        exact heq
                      exact Q.follow_σ x.1 hσx_nb
                match_α := fun x => Q.match_α x.1 }
            have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
              change Fintype.card M'.D + Fintype.card M'.V < n
              omega
            exact ih _ hlt Q' rfl
        -- Surgery 4: Splitting
        · by_cases hSplit : ∃ d₁ : Q.map.D,
              (Q.edge d₁).sameUndirected (Q.edge (Q.map.α d₁)) ∧
                Q.map.src d₁ = Q.map.src (Q.map.α d₁)
          · push Not at hTighten
            have hSplit' : ∃ d₁ : Q.map.D,
                (Q.edge d₁).sameUndirected (Q.edge (Q.map.α d₁)) ∧
                  Q.map.src d₁ = Q.map.src (Q.map.α d₁) ∧ Q.map.α d₁ ≠ Q.breakDart := by
              rcases hSplit with ⟨d, hsame, hsrc⟩
              by_cases hb : Q.map.α d = Q.breakDart
              · refine ⟨Q.map.α d, ?_, ?_, ?_⟩
                · rw [Q.map.α_invol]; exact sameUndirected_symm hsame
                · rw [Q.map.α_invol]; exact hsrc.symm
                · rw [Q.map.α_invol]; rw [← hb]; exact (Q.map.α_ne_self d).symm
              · exact ⟨d, hsame, hsrc, hb⟩
            rcases hSplit' with ⟨d₁, hsame, hsrc, hd2_nb⟩
            let d₂ := Q.map.α d₁
            have hne : d₁ ≠ d₂ := (Q.map.α_ne_self d₁).symm
            have hedge2 : Q.edge d₂ = (Q.edge d₁).rev :=
              edge_eq_rev_of_sameUndirected_inv hsame (Q.match_α d₁)
            have hσd1_1 : Q.map.σ d₁ ≠ d₁ := sigma_ne_self_of_same_src_ne Q.map hsrc hne
            have hσd2_2 : Q.map.σ d₂ ≠ d₂ :=
              sigma_ne_self_of_same_src_ne Q.map hsrc.symm hne.symm
            have hσd1_2 : Q.map.σ d₁ ≠ d₂ := fun heq =>
              hTighten d₁ (by rw [heq]; exact hd2_nb) (by rw [heq, Q.match_α d₁])
            have hσd2_1 : Q.map.σ d₂ ≠ d₁ := by
              intro heq
              by_cases hd1_b : d₁ = Q.breakDart
              · have hinv : Q.map.σ⁻¹ Q.breakDart = d₂ :=
                  rooted_sigma_inv_eq (heq.trans hd1_b)
                have hyr : y = r := by
                  rw [← Q.ends_at_y, hinv, hedge2]
                  change (Q.edge d₁).src = r
                  rw [hd1_b, Q.starts_at_root]
                exact hy hyr
              · exact hTighten d₂ (by rw [heq]; exact hd1_b)
                  (by rw [heq, Q.match_α d₁, invLetter_invLetter])
            let M' := splitMap Q.map d₁ hsrc
            have hM'σ : ∀ x : M'.D, (M'.σ x).1 =
                if Q.map.σ x.1 = d₁ then Q.map.σ d₂
                else if Q.map.σ x.1 = d₂ then Q.map.σ d₁
                else Q.map.σ x.1 := fun x =>
              splitMap_σ_val Q.map d₁ hsrc hσd1_1 hσd2_1 hσd2_2 x
            have hD : Fintype.card M'.D + 2 = Fintype.card Q.map.D := splitMap_card_D Q.map d₁ hsrc
            have hV : Fintype.card M'.V = Fintype.card Q.map.V + 1 := by
              change Fintype.card ({ v : Q.map.V // v ≠ Q.map.src d₁ } ⊕ Bool) =
                Fintype.card Q.map.V + 1
              rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_subtype]
              have hset : Finset.univ.filter (fun v : Q.map.V => v ≠ Q.map.src d₁) =
                  Finset.univ.erase (Q.map.src d₁) := by ext v; simp
              rw [hset]
              have hc := Finset.card_erase_add_one (Finset.mem_univ (Q.map.src d₁))
              rw [Finset.card_univ] at hc
              omega
            by_cases hd1_b : d₁ = Q.breakDart
            · let b' : M'.D := ⟨Q.map.σ d₂, hσd2_1, hσd2_2⟩
              let Q' : RootedPicture Γ r y :=
                { map := M'
                  planar := splitMap_isPlanar Q.map d₁ hsrc Q.planar
                  outer := M'.src b'
                  breakDart := b'
                  breakDart_src := rfl
                  edge := fun x => Q.edge x.1
                  starts_at_root := by
                    change (Q.edge (Q.map.σ d₂)).src = r
                    rw [Q.follow_σ d₂ (hd1_b ▸ hσd2_1), hedge2]
                    change (Q.edge d₁).src = r
                    rw [hd1_b, Q.starts_at_root]
                  ends_at_y := by
                    let z := Q.map.σ⁻¹ d₁
                    have hσz : Q.map.σ z = d₁ := by simp [z]
                    have hz1 : z ≠ d₁ := fun heq => by rw [heq] at hσz; exact hσd1_1 hσz
                    have hz2 : z ≠ d₂ := fun heq => by rw [heq] at hσz; exact hσd2_1 hσz
                    let z' : M'.D := ⟨z, hz1, hz2⟩
                    have hM'z : M'.σ z' = b' := by
                      apply Subtype.ext
                      change (M'.σ z').1 = Q.map.σ d₂
                      rw [hM'σ z']
                      change (if Q.map.σ z = d₁ then Q.map.σ d₂
                        else if Q.map.σ z = d₂ then Q.map.σ d₁
                        else Q.map.σ z) = Q.map.σ d₂
                      rw [hσz]
                      simp only [↓reduceIte]
                    rw [rooted_sigma_inv_eq hM'z]
                    change (Q.edge (Q.map.σ⁻¹ d₁)).dst = y
                    rw [hd1_b, Q.ends_at_y]
                  follow_σ := fun x hxnb => by
                    rw [hM'σ x]
                    by_cases hx1 : Q.map.σ x.1 = d₁
                    · exfalso
                      apply hxnb
                      apply Subtype.ext
                      change (M'.σ x).1 = Q.map.σ d₂
                      rw [hM'σ x]
                      simp only [hx1, ↓reduceIte]
                      rfl
                    · simp only [hx1, ↓reduceIte]
                      by_cases hx2 : Q.map.σ x.1 = d₂
                      · simp only [hx2, ↓reduceIte]
                        rw [Q.follow_σ d₁ (hd1_b ▸ hσd1_1)]
                        have hrev : (Q.edge d₁).dst = (Q.edge d₂).src := by rw [hedge2]; rfl
                        have hfol := Q.follow_σ x.1 (by rw [hx2]; exact hd2_nb)
                        rw [hx2] at hfol
                        exact hrev.trans hfol
                      · simp only [hx2, ↓reduceIte]
                        exact Q.follow_σ x.1 (hd1_b ▸ hx1)
                  match_α := fun x => Q.match_α x.1 }
              have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
                change Fintype.card M'.D + Fintype.card M'.V < n
                omega
              exact ih _ hlt Q' rfl
            · let b' : M'.D := ⟨Q.breakDart, Ne.symm hd1_b, Ne.symm hd2_nb⟩
              let Q' : RootedPicture Γ r y :=
                { map := M'
                  planar := splitMap_isPlanar Q.map d₁ hsrc Q.planar
                  outer := M'.src b'
                  breakDart := b'
                  breakDart_src := rfl
                  edge := fun x => Q.edge x.1
                  starts_at_root := Q.starts_at_root
                  ends_at_y := by
                    let z := Q.map.σ⁻¹ Q.breakDart
                    have hσz : Q.map.σ z = Q.breakDart := by simp [z]
                    by_cases hz1 : z = d₁
                    · have hσd1 : Q.map.σ d₁ = Q.breakDart := by rw [← hz1, hσz]
                      let w := Q.map.σ⁻¹ d₂
                      have hσw : Q.map.σ w = d₂ := by simp [w]
                      have hw1 : w ≠ d₁ := fun heq => by rw [heq] at hσw; exact hσd1_2 hσw
                      have hw2 : w ≠ d₂ := fun heq => by rw [heq] at hσw; exact hσd2_2 hσw
                      let w' : M'.D := ⟨w, hw1, hw2⟩
                      have hM'w : M'.σ w' = b' := by
                        apply Subtype.ext
                        change (M'.σ w').1 = Q.breakDart
                        rw [hM'σ w']
                        change (if Q.map.σ w = d₁ then Q.map.σ d₂
                          else if Q.map.σ w = d₂ then Q.map.σ d₁
                          else Q.map.σ w) = Q.breakDart
                        rw [hσw]
                        simp only [hne.symm, ↓reduceIte, hσd1]
                      rw [rooted_sigma_inv_eq hM'w]
                      change (Q.edge w).dst = y
                      rw [← Q.follow_σ w (by rw [hσw]; exact hd2_nb), hσw]
                      have hrev : (Q.edge d₂).src = (Q.edge d₁).dst := by rw [hedge2]; rfl
                      rw [hrev, ← hz1]
                      exact Q.ends_at_y
                    · by_cases hz2 : z = d₂
                      · have hσd2 : Q.map.σ d₂ = Q.breakDart := by rw [← hz2, hσz]
                        let w := Q.map.σ⁻¹ d₁
                        have hσw : Q.map.σ w = d₁ := by simp [w]
                        have hw1 : w ≠ d₁ := fun heq => by rw [heq] at hσw; exact hσd1_1 hσw
                        have hw2 : w ≠ d₂ := fun heq => by rw [heq] at hσw; exact hσd2_1 hσw
                        let w' : M'.D := ⟨w, hw1, hw2⟩
                        have hM'w : M'.σ w' = b' := by
                          apply Subtype.ext
                          change (M'.σ w').1 = Q.breakDart
                          rw [hM'σ w']
                          change (if Q.map.σ w = d₁ then Q.map.σ d₂
                            else if Q.map.σ w = d₂ then Q.map.σ d₁
                            else Q.map.σ w) = Q.breakDart
                          rw [hσw]
                          simp only [↓reduceIte, hσd2]
                        rw [rooted_sigma_inv_eq hM'w]
                        change (Q.edge w).dst = y
                        rw [← Q.follow_σ w (by rw [hσw]; exact hd1_b), hσw]
                        have hrev : (Q.edge d₁).src = (Q.edge d₂).dst := by rw [hedge2]; rfl
                        rw [hrev, ← hz2]
                        exact Q.ends_at_y
                      · let z' : M'.D := ⟨z, hz1, hz2⟩
                        have hM'z : M'.σ z' = b' := by
                          apply Subtype.ext
                          change (M'.σ z').1 = Q.breakDart
                          rw [hM'σ z']
                          change (if Q.map.σ z = d₁ then Q.map.σ d₂
                            else if Q.map.σ z = d₂ then Q.map.σ d₁
                            else Q.map.σ z) = Q.breakDart
                          rw [hσz]
                          have hnb2 : Q.breakDart ≠ d₂ := Ne.symm hd2_nb
                          simp only [Ne.symm hd1_b, hnb2, ↓reduceIte]
                        rw [rooted_sigma_inv_eq hM'z]
                        exact Q.ends_at_y
                  follow_σ := fun x hxnb => by
                    rw [hM'σ x]
                    by_cases hx1 : Q.map.σ x.1 = d₁
                    · simp only [hx1, ↓reduceIte]
                      have hσd2_nb : Q.map.σ d₂ ≠ Q.breakDart := fun heq => by
                        apply hxnb
                        apply Subtype.ext
                        change (M'.σ x).1 = Q.breakDart
                        rw [hM'σ x]
                        simp only [hx1, ↓reduceIte]
                        exact heq
                      rw [Q.follow_σ d₂ hσd2_nb, hedge2]
                      have hfol := Q.follow_σ x.1 (by rw [hx1]; exact hd1_b)
                      rw [hx1] at hfol
                      exact hfol
                    · simp only [hx1, ↓reduceIte]
                      by_cases hx2 : Q.map.σ x.1 = d₂
                      · simp only [hx2, ↓reduceIte]
                        have hσd1_nb : Q.map.σ d₁ ≠ Q.breakDart := fun heq => by
                          apply hxnb
                          apply Subtype.ext
                          change (M'.σ x).1 = Q.breakDart
                          rw [hM'σ x]
                          simp only [hx1, ↓reduceIte]
                          simp only [hx2, ↓reduceIte]
                          exact heq
                        rw [Q.follow_σ d₁ hσd1_nb]
                        have hrev : (Q.edge d₁).dst = (Q.edge d₂).src := by rw [hedge2]; rfl
                        have hfol := Q.follow_σ x.1 (by rw [hx2]; exact hd2_nb)
                        rw [hx2] at hfol
                        exact hrev.trans hfol
                      · simp only [hx2, ↓reduceIte]
                        have hσx_nb : Q.map.σ x.1 ≠ Q.breakDart := fun heq => by
                          apply hxnb
                          apply Subtype.ext
                          change (M'.σ x).1 = Q.breakDart
                          rw [hM'σ x]
                          simp only [hx1, hx2, ↓reduceIte]
                          exact heq
                        exact Q.follow_σ x.1 hσx_nb
                  match_α := fun x => Q.match_α x.1 }
              have hlt : Fintype.card Q'.map.D + Fintype.card Q'.map.V < n := by
                change Fintype.card M'.D + Fintype.card M'.V < n
                omega
              exact ih _ hlt Q' rfl
          -- Irreducible: prove has_cone_disk via Euler + fixed-point bound
          · push Not at hEmpty hTighten hMerge hSplit
            have hCone : ∃ v : Q.map.V, v ≠ Q.outer := by
              by_contra hno
              push Not at hno
              have hV1 : Fintype.card Q.map.V = 1 := by
                have : Unique Q.map.V := ⟨⟨Q.outer⟩, hno⟩
                exact Fintype.card_unique
              have hC1 : Q.map.numComponents = 1 := by
                unfold DartMap.numComponents
                have : Unique (Quot Q.map.SameComp) :=
                  ⟨⟨Quot.mk _ Q.outer⟩, fun q => by
                    induction q using Quot.ind with
                    | _ v => rw [hno v]; rfl⟩
                exact Nat.card_unique
              have hIso0 : Q.map.numIsolated = 0 := by
                unfold DartMap.numIsolated
                have hfilt : Finset.univ.filter (fun v : Q.map.V => ∀ d : Q.map.D, Q.map.src d ≠ v) =
                    ∅ := by
                  apply Finset.eq_empty_iff_forall_notMem.mpr
                  intro v hv
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                  exact hv Q.breakDart (Q.breakDart_src.trans (hno v).symm)
                rw [hfilt, Finset.card_empty]
              have hPlanar := Q.planar
              unfold DartMap.IsPlanar DartMap.numFaces at hPlanar
              rw [hV1, hIso0, hC1] at hPlanar
              have hE2 := dmTwoMulNumEdges Q.map
              have hFix := two_mul_numOrbits_le_card_add_fix Q.map.φ
              change 2 * Q.map.numDartFaces ≤
                Fintype.card Q.map.D +
                  (Finset.univ.filter (fun x : Q.map.D => Q.map.φ x = x)).card at hFix
              have hFix2 : 1 < (Finset.univ.filter (fun x : Q.map.D => Q.map.φ x = x)).card := by
                omega
              rcases Finset.one_lt_card.mp hFix2 with ⟨x₁, hx₁, x₂, hx₂, hx12⟩
              have hexFix : ∃ x : Q.map.D, x ≠ Q.breakDart ∧ Q.map.φ x = x := by
                by_cases h1 : x₁ = Q.breakDart
                · refine ⟨x₂, fun h2 => hx12 (h1.trans h2.symm),
                    (Finset.mem_filter.mp hx₂).2⟩
                · exact ⟨x₁, h1, (Finset.mem_filter.mp hx₁).2⟩
              rcases hexFix with ⟨x, hx_nb, hx_fix⟩
              let d := Q.map.σ⁻¹ x
              have hσd : Q.map.σ d = x := by simp [d]
              have hαd : Q.map.α d = x := hx_fix
              have hlet : (Q.edge (Q.map.σ d)).letter = invLetter (Q.edge d).letter := by
                rw [hσd, ← hαd, Q.match_α d]
              exact hTighten d (by rw [hσd]; exact hx_nb) hlet
            refine ⟨{
              map := Q.map
              planar := Q.planar
              outer := Q.outer
              has_cone_disk := hCone
              disk_nonempty := hEmpty
              breakDart := Q.breakDart
              breakDart_src := Q.breakDart_src
              edge := Q.edge
              starts_at_root := Q.starts_at_root
              follow_σ := Q.follow_σ
              immersed_σ := hTighten
              match_α := Q.match_α
              reduced_α := fun d hsame => hSplit d hsame (hMerge d hsame) }⟩

end RootedSurgeries

/-- Absence of reduced spherical cone pictures implies `ker ∂₂ = 0`. -/
theorem ker_d2_eq_zero_of_no_reduced_spherical {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V)
    (hGirth : GirthGe Γ 3)
    (hNoSph : ¬ Nonempty (ReducedSphericalPicture Γ)) :
    ∀ z : Chain2 Γ, d2 Γ z = 0 → z = 0 := by
  intro z hd2
  by_contra hz
  rcases lift_ker_d2_to_connected_coneDartMap Γ z hd2 hz with ⟨P, hconn, hPz⟩
  rcases genus_reduce P hconn with ⟨P', hPlanar, _, hCh⟩
  exact hNoSph (exists_reduced_spherical_of_planar_nonzero hGirth P' hPlanar (hCh.symm ▸ hPz))

/-- Absence of reduced rooted cone pictures at `r` implies root protection at `r`. -/
theorem root_protected_of_no_reduced_rooted {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V) (r : V)
    (hGirth : GirthGe Γ 3)
    (hNoRoot : ¬ Nonempty (ReducedRootedPicture Γ r)) :
    RootProtected Γ r := by
  intro y w hfollow hy hw
  rcases van_kampen_capped Γ w hw with ⟨C⟩
  exact hNoRoot (exists_reduced_rooted_of_rootedPicture hGirth hy
    (rootedPictureOfPath hfollow hy C))

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps
