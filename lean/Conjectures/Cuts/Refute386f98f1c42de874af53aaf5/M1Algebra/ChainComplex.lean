import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core

/-!
# Cellular Chain Complex Exactness and Schanuel Torsion-Free Reduction

Helper submodule for `M1Algebra`:
Proves `torsion_free_of_ker_d2_eq_zero_aux`: if `ker (d2 Γ) = 0`, then `ConeGroup Γ`
is torsion-free, via:
1. Exactness of `0 -> C₂ -> C₁ -> C₀ -> ℤ -> 0` (Fox derivative and semidirect product cocycle).
2. Restriction to a finite cyclic subgroup `Multiplicative (ZMod m)` and Schanuel's Lemma twice.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M1Algebra

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section GraphComponentsAndEval

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

lemma evalLetter_invLetter (Γ : LabeledGraph S V) (l : SignedLetter S) :
    evalLetter Γ (invLetter l) = (evalLetter Γ l)⁻¹ := by
  cases l with
  | mk s b =>
    cases b <;> simp [evalLetter, invLetter]

lemma evalWord_invWord (Γ : LabeledGraph S V) (w : List (SignedLetter S)) :
    evalWord Γ (invWord w) = (evalWord Γ w)⁻¹ := by
  induction w with
  | nil => simp [invWord]
  | cons l w ih =>
    have hw : invWord (l :: w) = invWord w ++ [invLetter l] := by
      simp [invWord]
    have hcons : l :: w = [l] ++ w := rfl
    rw [hw, evalWord_append, evalWord_singleton, evalLetter_invLetter, ih]
    rw [hcons, evalWord_append, evalWord_singleton, mul_inv_rev]

lemma evalWord_cons (Γ : LabeledGraph S V) (l : SignedLetter S) (w : List (SignedLetter S)) :
    evalWord Γ (l :: w) = evalLetter Γ l * evalWord Γ w := by
  have hcons : l :: w = [l] ++ w := rfl
  rw [hcons, evalWord_append, evalWord_singleton]

lemma sameComponent_refl (Γ : LabeledGraph S V) (x : V) : SameComponent Γ x x :=
  ⟨0, [], le_rfl, rfl⟩

lemma sameComponent_symm (Γ : LabeledGraph S V) {x y : V} (h : SameComponent Γ x y) :
    SameComponent Γ y x := by
  rcases h with ⟨k, w, hlen, hfol⟩
  refine ⟨k, invWord w, ?_, Γ.follow_invWord x y w hfol⟩
  simpa [invWord] using hlen

lemma sameComponent_trans (Γ : LabeledGraph S V) {x y z : V}
    (h1 : SameComponent Γ x y) (h2 : SameComponent Γ y z) :
    SameComponent Γ x z := by
  rcases h1 with ⟨k1, w1, hl1, hf1⟩
  rcases h2 with ⟨k2, w2, hl2, hf2⟩
  refine ⟨k1 + k2, w1 ++ w2, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [Γ.follow_append, hf1]
    exact hf2

lemma sameComponent_of_step (Γ : LabeledGraph S V) {x y : V} {l : SignedLetter S}
    (h : Γ.step x l = some y) : SameComponent Γ x y := by
  refine ⟨1, [l], le_rfl, ?_⟩
  simp [h]

def compSetoid (Γ : LabeledGraph S V) : Setoid V where
  r := SameComponent Γ
  iseqv := ⟨sameComponent_refl Γ, sameComponent_symm Γ, sameComponent_trans Γ⟩

abbrev Comp (Γ : LabeledGraph S V) : Type := Quotient (compSetoid Γ)

noncomputable def compRep (Γ : LabeledGraph S V) (q : Comp Γ) : V :=
  Quotient.out q

lemma compMk_rep (Γ : LabeledGraph S V) (q : Comp Γ) :
    Quotient.mk (compSetoid Γ) (compRep Γ q) = q :=
  Quotient.out_eq q

lemma sameComponent_rep (Γ : LabeledGraph S V) (x : V) :
    SameComponent Γ (compRep Γ (Quotient.mk (compSetoid Γ) x)) x := by
  have h : Quotient.mk (compSetoid Γ) (compRep Γ (Quotient.mk (compSetoid Γ) x)) =
      Quotient.mk (compSetoid Γ) x := compMk_rep Γ _
  exact Quotient.exact h

noncomputable def pathFromRep (Γ : LabeledGraph S V) (x : V) : List (SignedLetter S) :=
  if x = compRep Γ (Quotient.mk (compSetoid Γ) x) then
    []
  else
    Classical.choose (show ∃ w, Γ.follow (compRep Γ (Quotient.mk (compSetoid Γ) x)) w = some x by
      rcases sameComponent_rep Γ x with ⟨_, w, _, hw⟩
      exact ⟨w, hw⟩)

lemma follow_pathFromRep (Γ : LabeledGraph S V) (x : V) :
    Γ.follow (compRep Γ (Quotient.mk (compSetoid Γ) x)) (pathFromRep Γ x) = some x := by
  unfold pathFromRep
  split_ifs with h
  · rw [← h]
    rfl
  · exact Classical.choose_spec
      (show ∃ w, Γ.follow (compRep Γ (Quotient.mk (compSetoid Γ) x)) w = some x by
        rcases sameComponent_rep Γ x with ⟨_, w, _, hw⟩
        exact ⟨w, hw⟩)

lemma pathFromRep_rep (Γ : LabeledGraph S V) (q : Comp Γ) :
    pathFromRep Γ (compRep Γ q) = [] := by
  simp [pathFromRep, compMk_rep]

noncomputable def gammaV (Γ : LabeledGraph S V) (x : V) : ConeGroup Γ :=
  evalWord Γ (pathFromRep Γ x)

lemma gammaV_rep (Γ : LabeledGraph S V) (q : Comp Γ) :
    gammaV Γ (compRep Γ q) = 1 := by
  simp [gammaV, pathFromRep_rep]

lemma gammaV_step (Γ : LabeledGraph S V) {x y : V} {l : SignedLetter S}
    (hstep : Γ.step x l = some y) :
    gammaV Γ x * evalLetter Γ l = gammaV Γ y := by
  have hq : Quotient.mk (compSetoid Γ) x = Quotient.mk (compSetoid Γ) y :=
    Quotient.sound (sameComponent_of_step Γ hstep)
  let r := compRep Γ (Quotient.mk (compSetoid Γ) x)
  have hx : Γ.follow r (pathFromRep Γ x) = some x := follow_pathFromRep Γ x
  have hy : Γ.follow r (pathFromRep Γ y) = some y := by
    dsimp only [r]
    rw [hq]
    exact follow_pathFromRep Γ y
  have hy_inv : Γ.follow y (invWord (pathFromRep Γ y)) = some r :=
    Γ.follow_invWord r y (pathFromRep Γ y) hy
  have hclosed : Γ.follow r (pathFromRep Γ x ++ [l] ++ invWord (pathFromRep Γ y)) = some r := by
    rw [Γ.follow_append, Γ.follow_append, hx]
    simp [hstep, hy_inv]
  have hev : evalWord Γ (pathFromRep Γ x ++ [l] ++ invWord (pathFromRep Γ y)) = 1 :=
    evalWord_closed_eq_one Γ r _ hclosed
  rw [evalWord_append, evalWord_append, evalWord_singleton, evalWord_invWord] at hev
  exact mul_inv_eq_one.mp hev

lemma exists_evalWord (Γ : LabeledGraph S V) (g : ConeGroup Γ) :
    ∃ w : List (SignedLetter S), evalWord Γ w = g := by
  refine QuotientGroup.induction_on g (fun f => ?_)
  refine FreeGroup.induction_on f ?_ ?_ ?_ ?_
  · exact ⟨[], rfl⟩
  · intro s
    refine ⟨[(s, true)], ?_⟩
    rw [evalWord_singleton]
    rfl
  · intro s _
    refine ⟨[(s, false)], ?_⟩
    rw [evalWord_singleton]
    change (PresentedGroup.of s)⁻¹ = (QuotientGroup.mk (FreeGroup.of s))⁻¹
    rfl
  · intro x y ⟨wx, hwx⟩ ⟨wy, hwy⟩
    refine ⟨wx ++ wy, ?_⟩
    rw [evalWord_append, hwx, hwy]
    rfl

end GraphComponentsAndEval

section ChainComplexExactness

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Cellular 0-chains of the universal cover of the cone complex of `Γ`. -/
abbrev Chain0 (Γ : LabeledGraph S V) : Type :=
  (ConeGroup Γ × Option (Comp Γ)) →₀ ℤ

/-- Left `G`-translation action on `(G × I) →₀ ℤ`. -/
noncomputable def gAct {G I : Type} [Group G] (h : G) :
    ((G × I) →₀ ℤ) →ₗ[ℤ] ((G × I) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun p : G × I => (h * p.1, p.2))

lemma gAct_single {G I : Type} [Group G] (h g : G) (i : I) (n : ℤ) :
    gAct h (Finsupp.single (g, i) n) = Finsupp.single (h * g, i) n := by
  simp [gAct]

lemma gAct_one {G I : Type} [Group G] (f : (G × I) →₀ ℤ) :
    gAct (1 : G) f = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single p n =>
    rcases p with ⟨g, i⟩
    rw [gAct_single, one_mul]

lemma gAct_mul {G I : Type} [Group G] (h₁ h₂ : G) (f : (G × I) →₀ ℤ) :
    gAct (h₁ * h₂) f = gAct h₁ (gAct h₂ f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single p n =>
    rcases p with ⟨g, i⟩
    rw [gAct_single, gAct_single, gAct_single, mul_assoc]

/-- Boundary of a basis 1-cell `(g, u)` in the universal cover. -/
noncomputable def d1Basis (Γ : LabeledGraph S V) : ConeGroup Γ × (S ⊕ V) → Chain0 Γ
  | (g, Sum.inl s) =>
    Finsupp.single (g * PresentedGroup.of s, none) 1 - Finsupp.single (g, none) 1
  | (g, Sum.inr x) =>
    Finsupp.single (g * (gammaV Γ x)⁻¹, some (Quotient.mk (compSetoid Γ) x)) 1
      - Finsupp.single (g, none) 1

/-- Cellular boundary map `∂₁ : C₁ → C₀`. -/
noncomputable def d1 (Γ : LabeledGraph S V) : Chain1 Γ →ₗ[ℤ] Chain0 Γ :=
  Finsupp.linearCombination ℤ (d1Basis Γ)

/-- Augmentation map `ε : C₀ → ℤ`. -/
noncomputable def aug (Γ : LabeledGraph S V) : Chain0 Γ →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun _ => LinearMap.id)

lemma d2_gAct (Γ : LabeledGraph S V) (h : ConeGroup Γ) (z : Chain2 Γ) :
    d2 Γ (gAct h z) = gAct h (d2 Γ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p n =>
    rcases p with ⟨g, e⟩
    rw [gAct_single]
    simp only [d2, Finsupp.linearCombination_single, map_smul]
    congr 1
    simp only [d2Basis, map_sub, map_add, gAct_single, mul_assoc]

lemma d1_gAct (Γ : LabeledGraph S V) (h : ConeGroup Γ) (c : Chain1 Γ) :
    d1 Γ (gAct h c) = gAct h (d1 Γ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p n =>
    rcases p with ⟨g, u⟩
    rw [gAct_single]
    simp only [d1, Finsupp.linearCombination_single, map_smul]
    congr 1
    cases u with
    | inl s => simp [d1Basis, gAct_single, mul_assoc]
    | inr x => simp [d1Basis, gAct_single, mul_assoc]

lemma aug_single (Γ : LabeledGraph S V) (p : ConeGroup Γ × Option (Comp Γ)) (n : ℤ) :
    aug Γ (Finsupp.single p n) = n := by
  simp [aug]

lemma aug_gAct (Γ : LabeledGraph S V) (h : ConeGroup Γ) (c : Chain0 Γ) :
    aug Γ (gAct h c) = aug Γ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p n =>
    rcases p with ⟨g, t⟩
    rw [gAct_single, aug_single, aug_single]

lemma aug_surjective (Γ : LabeledGraph S V) : Function.Surjective (aug Γ) := by
  intro n
  exact ⟨Finsupp.single (1, none) n, aug_single Γ (1, none) n⟩

lemma aug_comp_d1 (Γ : LabeledGraph S V) (c : Chain1 Γ) : aug Γ (d1 Γ c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p n =>
    rcases p with ⟨g, u⟩
    simp only [d1, Finsupp.linearCombination_single, map_smul]
    cases u with
    | inl s => simp [d1Basis, aug_single]
    | inr x => simp [d1Basis, aug_single]

lemma d1_comp_d2 (Γ : LabeledGraph S V) (z : Chain2 Γ) : d1 Γ (d2 Γ z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p n =>
    rcases p with ⟨g, e⟩
    simp only [d2, Finsupp.linearCombination_single, map_smul]
    suffices h0 : d1 Γ (d2Basis Γ (g, e)) = 0 by rw [h0, smul_zero]
    simp only [d2Basis, map_sub, map_add, d1, Finsupp.linearCombination_single, one_smul, d1Basis]
    have hstep : Γ.step e.src (e.gen, true) = some e.dst := e.hstep
    have hq : Quotient.mk (compSetoid Γ) e.src = Quotient.mk (compSetoid Γ) e.dst :=
      Quotient.sound (sameComponent_of_step Γ hstep)
    have hgam : gammaV Γ e.src * PresentedGroup.of e.gen = gammaV Γ e.dst := by
      simpa [evalLetter] using gammaV_step Γ hstep
    have hinv : g * PresentedGroup.of e.gen * (gammaV Γ e.dst)⁻¹ = g * (gammaV Γ e.src)⁻¹ := by
      rw [← hgam, mul_inv_rev, ← mul_assoc, mul_assoc g, mul_inv_cancel, mul_one]
    rw [hinv, hq]
    abel

lemma sub_none_mem_range_d1 (Γ : LabeledGraph S V) (g : ConeGroup Γ) :
    Finsupp.single (g, (none : Option (Comp Γ))) (1 : ℤ) - Finsupp.single (1, none) 1 ∈
      LinearMap.range (d1 Γ) := by
  rcases exists_evalWord Γ g with ⟨w, rfl⟩
  induction w using List.reverseRecOn with
  | nil =>
    simp
  | append_singleton w l ih =>
    rw [evalWord_append, evalWord_singleton]
    have hstep :
        Finsupp.single (evalWord Γ w * evalLetter Γ l, (none : Option (Comp Γ))) (1 : ℤ) -
          Finsupp.single (evalWord Γ w, none) 1 ∈ LinearMap.range (d1 Γ) := by
      cases l with
      | mk s b =>
        cases b
        · refine ⟨- Finsupp.single (evalWord Γ w * (PresentedGroup.of s)⁻¹, Sum.inl s) 1, ?_⟩
          simp only [map_neg, d1, Finsupp.linearCombination_single, one_smul, d1Basis, evalLetter,
            Bool.false_eq_true, ↓reduceIte, mul_assoc, inv_mul_cancel, mul_one]
          abel
        · refine ⟨Finsupp.single (evalWord Γ w, Sum.inl s) 1, ?_⟩
          simp [d1, d1Basis, evalLetter]
    have hsum := Submodule.add_mem _ hstep ih
    simpa [sub_add_sub_cancel] using hsum

lemma ker_aug_le_range_d1 (Γ : LabeledGraph S V) (c : Chain0 Γ) (hc : aug Γ c = 0) :
    c ∈ LinearMap.range (d1 Γ) := by
  have hbasis : ∀ p : ConeGroup Γ × Option (Comp Γ),
      Finsupp.single p (1 : ℤ) - Finsupp.single (1, none) 1 ∈ LinearMap.range (d1 Γ) := by
    rintro ⟨g, t⟩
    cases t with
    | none => exact sub_none_mem_range_d1 Γ g
    | some q =>
      have h1 : Finsupp.single (g, some q) (1 : ℤ) - Finsupp.single (g, none) 1 ∈
          LinearMap.range (d1 Γ) := by
        refine ⟨Finsupp.single (g, Sum.inr (compRep Γ q)) 1, ?_⟩
        simp [d1, d1Basis, gammaV_rep, compMk_rep]
      have h2 := sub_none_mem_range_d1 Γ g
      have hsum := Submodule.add_mem _ h1 h2
      simpa [sub_add_sub_cancel] using hsum
  have hgen : ∀ x : Chain0 Γ,
      x - Finsupp.single (1, none) (aug Γ x) ∈ LinearMap.range (d1 Γ) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, Finsupp.single_add]
      have hsum := Submodule.add_mem _ ha hb
      convert hsum using 1
      abel
    | single p n =>
      rw [aug_single]
      have hsmul := Submodule.smul_mem _ n (hbasis p)
      simpa [smul_sub, Finsupp.smul_single] using hsmul
  have h := hgen c
  rw [hc, Finsupp.single_zero, sub_zero] at h
  exact h

/-- Petal sub-chains `(G × S) →₀ ℤ`. -/
abbrev PetalChain (Γ : LabeledGraph S V) : Type :=
  (ConeGroup Γ × S) →₀ ℤ

/-- Embedding of petal chains into `Chain1 Γ`. -/
noncomputable def embPetal (Γ : LabeledGraph S V) : PetalChain Γ →ₗ[ℤ] Chain1 Γ :=
  Finsupp.lmapDomain ℤ ℤ (fun p : ConeGroup Γ × S => (p.1, Sum.inl p.2))

lemma embPetal_single (Γ : LabeledGraph S V) (g : ConeGroup Γ) (s : S) (n : ℤ) :
    embPetal Γ (Finsupp.single (g, s) n) = Finsupp.single (g, Sum.inl s) n := by
  simp [embPetal]

lemma embPetal_gAct (Γ : LabeledGraph S V) (h : ConeGroup Γ) (p : PetalChain Γ) :
    embPetal Γ (gAct h p) = gAct h (embPetal Γ p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single q n =>
    rcases q with ⟨g, s⟩
    rw [gAct_single, embPetal_single, embPetal_single, gAct_single]

/-- Fox derivative valued in `PetalChain Γ`. -/
noncomputable def foxP (Γ : LabeledGraph S V) : List (SignedLetter S) → PetalChain Γ
  | [] => 0
  | (s, true) :: w =>
    Finsupp.single (1, s) 1 + gAct (PresentedGroup.of s) (foxP Γ w)
  | (s, false) :: w =>
    - Finsupp.single ((PresentedGroup.of s)⁻¹, s) 1 +
      gAct (PresentedGroup.of s)⁻¹ (foxP Γ w)

lemma fox_path_sub_mem_range_d2 (Γ : LabeledGraph S V) (x y : V) (w : List (SignedLetter S))
    (hfol : Γ.follow x w = some y) :
    embPetal Γ (foxP Γ w) + Finsupp.single (evalWord Γ w, Sum.inr y) 1 -
      Finsupp.single (1, Sum.inr x) 1 ∈ LinearMap.range (d2 Γ) := by
  induction w generalizing x with
  | nil =>
    simp only [LabeledGraph.follow_nil, Option.some.injEq] at hfol
    subst hfol
    simp [foxP]
  | cons l w ih =>
    simp only [LabeledGraph.follow_cons] at hfol
    cases hs : Γ.step x l with
    | none => simp [hs] at hfol
    | some z =>
      simp only [hs, Option.bind_some] at hfol
      have hih := ih z hfol
      cases l with
      | mk s b =>
        cases b
        · have hs' : Γ.step z (s, true) = some x := Γ.step_symm x (s, false) z hs
          let e : Γ.PosEdge := ⟨(z, s), by rw [hs']; rfl⟩
          have hsrc : e.src = z := rfl
          have hgen : e.gen = s := rfl
          have hdst : e.dst = x := by
            have := e.hstep
            rw [hsrc, hgen, hs'] at this
            exact Option.some.inj this.symm
          have hcell : - d2Basis Γ ((PresentedGroup.of s)⁻¹, e) ∈ LinearMap.range (d2 Γ) :=
            ⟨- Finsupp.single ((PresentedGroup.of s)⁻¹, e) 1, by simp [d2]⟩
          have hcell' :
              - Finsupp.single ((PresentedGroup.of s)⁻¹, Sum.inl s) (1 : ℤ)
              + Finsupp.single ((PresentedGroup.of s)⁻¹, Sum.inr z) 1
              - Finsupp.single (1, Sum.inr x) 1 ∈ LinearMap.range (d2 Γ) := by
            convert hcell using 1
            simp only [d2Basis, hsrc, hgen, hdst, inv_mul_cancel]
            abel
          have hshift :
              gAct (PresentedGroup.of s)⁻¹
                (embPetal Γ (foxP Γ w) + Finsupp.single (evalWord Γ w, Sum.inr y) 1 -
                  Finsupp.single (1, Sum.inr z) 1) ∈ LinearMap.range (d2 Γ) := by
            rcases hih with ⟨c, hc⟩
            refine ⟨gAct (PresentedGroup.of s)⁻¹ c, ?_⟩
            rw [d2_gAct, hc]
          have hsum := Submodule.add_mem _ hcell' hshift
          convert hsum using 1
          rw [evalWord_cons]
          simp only [foxP, evalLetter, Bool.false_eq_true, ↓reduceIte,
            map_add, map_neg, map_sub, embPetal_single, embPetal_gAct, gAct_single, mul_one]
          abel
        · let e : Γ.PosEdge := ⟨(x, s), by rw [hs]; rfl⟩
          have hsrc : e.src = x := rfl
          have hgen : e.gen = s := rfl
          have hdst : e.dst = z := by
            have := e.hstep
            rw [hsrc, hgen, hs] at this
            exact Option.some.inj this.symm
          have hcell : d2Basis Γ (1, e) ∈ LinearMap.range (d2 Γ) :=
            ⟨Finsupp.single (1, e) 1, by simp [d2]⟩
          have hcell' :
              Finsupp.single (1, Sum.inl s) (1 : ℤ)
              + Finsupp.single (PresentedGroup.of s, Sum.inr z) 1
              - Finsupp.single (1, Sum.inr x) 1 ∈ LinearMap.range (d2 Γ) := by
            convert hcell using 1
            simp [d2Basis, hsrc, hgen, hdst]
          have hshift :
              gAct (PresentedGroup.of s)
                (embPetal Γ (foxP Γ w) + Finsupp.single (evalWord Γ w, Sum.inr y) 1 -
                  Finsupp.single (1, Sum.inr z) 1) ∈ LinearMap.range (d2 Γ) := by
            rcases hih with ⟨c, hc⟩
            refine ⟨gAct (PresentedGroup.of s) c, ?_⟩
            rw [d2_gAct, hc]
          have hsum := Submodule.add_mem _ hcell' hshift
          convert hsum using 1
          rw [evalWord_cons]
          simp only [foxP, evalLetter, ↓reduceIte,
            map_add, map_sub, embPetal_single, embPetal_gAct, gAct_single, mul_one]
          abel

lemma foxP_closed_mem (Γ : LabeledGraph S V) (x : V) (w : List (SignedLetter S))
    (hfol : Γ.follow x w = some x) :
    embPetal Γ (foxP Γ w) ∈ LinearMap.range (d2 Γ) := by
  have h := fox_path_sub_mem_range_d2 Γ x x w hfol
  rw [evalWord_closed_eq_one Γ x w hfol] at h
  simpa using h

/-- Semidirect product `Q × G` for an abelian group `Q` with a left `G`-action. -/
structure SDP (Q G : Type) where
  q : Q
  g : G

instance instGroupSDP {Q G : Type} [AddCommGroup Q] [Group G] [DistribMulAction G Q] :
    Group (SDP Q G) where
  one := ⟨0, 1⟩
  mul a b := ⟨a.q + a.g • b.q, a.g * b.g⟩
  inv a := ⟨-(a.g⁻¹ • a.q), a.g⁻¹⟩
  mul_assoc a b c := by
    change SDP.mk (a.q + a.g • b.q + (a.g * b.g) • c.q) (a.g * b.g * c.g) =
      SDP.mk (a.q + a.g • (b.q + b.g • c.q)) (a.g * (b.g * c.g))
    rw [smul_add, mul_smul, add_assoc, mul_assoc]
  one_mul a := by
    change SDP.mk (0 + (1 : G) • a.q) (1 * a.g) = a
    rw [one_smul, zero_add, one_mul]
  mul_one a := by
    change SDP.mk (a.q + a.g • (0 : Q)) (a.g * 1) = a
    rw [smul_zero, add_zero, mul_one]
  inv_mul_cancel a := by
    change SDP.mk (-(a.g⁻¹ • a.q) + a.g⁻¹ • a.q) (a.g⁻¹ * a.g) = ⟨0, 1⟩
    rw [neg_add_cancel, inv_mul_cancel]

lemma petal_ker_d1_mem_range_d2 (Γ : LabeledGraph S V) (p : PetalChain Γ)
    (hp : d1 Γ (embPetal Γ p) = 0) :
    embPetal Γ p ∈ LinearMap.range (d2 Γ) := by
  let M : Submodule ℤ (PetalChain Γ) := Submodule.comap (embPetal Γ) (LinearMap.range (d2 Γ))
  let Q := PetalChain Γ ⧸ M
  have hM_act : ∀ h : ConeGroup Γ, ∀ x ∈ M, gAct h x ∈ M := by
    intro h x hx
    change embPetal Γ (gAct h x) ∈ LinearMap.range (d2 Γ)
    rw [embPetal_gAct]
    rcases hx with ⟨z, hz⟩
    exact ⟨gAct h z, by rw [d2_gAct, hz]⟩
  let qAct (h : ConeGroup Γ) : Q →ₗ[ℤ] Q :=
    Submodule.mapQ M M (gAct h) (fun x hx => hM_act h x hx)
  have hqAct_mk : ∀ h x, qAct h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (gAct h x) :=
    fun _ _ => rfl
  have hqAct_one : ∀ y : Q, qAct 1 y = y := by
    intro y
    refine Submodule.Quotient.induction_on M y (fun x => ?_)
    rw [hqAct_mk, gAct_one]
  have hqAct_mul : ∀ g₁ g₂ (y : Q), qAct (g₁ * g₂) y = qAct g₁ (qAct g₂ y) := by
    intro g₁ g₂ y
    refine Submodule.Quotient.induction_on M y (fun x => ?_)
    rw [hqAct_mk, hqAct_mk, hqAct_mk, gAct_mul]
  let _instDMA : DistribMulAction (ConeGroup Γ) Q :=
    { smul := fun h y => qAct h y
      one_smul := hqAct_one
      mul_smul := hqAct_mul
      smul_zero := fun h => map_zero (qAct h)
      smul_add := fun h x y => map_add (qAct h) x y }
  let genMap : S → SDP Q (ConeGroup Γ) :=
    fun s => ⟨Submodule.Quotient.mk (Finsupp.single (1, s) 1), PresentedGroup.of s⟩
  have hlift_word : ∀ w : List (SignedLetter S),
      FreeGroup.lift genMap (FreeGroup.mk w) =
        ⟨Submodule.Quotient.mk (foxP Γ w), evalWord Γ w⟩ := by
    intro w
    induction w with
    | nil =>
      change FreeGroup.lift genMap 1 = ⟨Submodule.Quotient.mk 0, 1⟩
      rw [map_one]
      rfl
    | cons l w ih =>
      have hmk : FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := rfl
      rw [hmk, map_mul, ih]
      cases l with
      | mk s b =>
        cases b
        · have hinv : FreeGroup.mk [(s, false)] = (FreeGroup.of s)⁻¹ := rfl
          have hof_lift : FreeGroup.lift genMap (FreeGroup.of s) = genMap s := by simp
          rw [hinv, map_inv, hof_lift]
          have hmul :
              (genMap s)⁻¹ * ⟨Submodule.Quotient.mk (foxP Γ w), evalWord Γ w⟩ =
                ⟨- qAct (PresentedGroup.of s)⁻¹ (Submodule.Quotient.mk (Finsupp.single (1, s) 1)) +
                  qAct (PresentedGroup.of s)⁻¹ (Submodule.Quotient.mk (foxP Γ w)),
                  (PresentedGroup.of s)⁻¹ * evalWord Γ w⟩ := rfl
          rw [hmul, hqAct_mk, hqAct_mk, gAct_single, mul_one, evalWord_cons]
          simp only [evalLetter, Bool.false_eq_true, ↓reduceIte]
          congr 1
        · have hof : FreeGroup.mk [(s, true)] = FreeGroup.of s := rfl
          have hof_lift : FreeGroup.lift genMap (FreeGroup.of s) = genMap s := by simp
          rw [hof, hof_lift]
          have hmul :
              genMap s * ⟨Submodule.Quotient.mk (foxP Γ w), evalWord Γ w⟩ =
                ⟨Submodule.Quotient.mk (Finsupp.single (1, s) 1) +
                  qAct (PresentedGroup.of s) (Submodule.Quotient.mk (foxP Γ w)),
                  PresentedGroup.of s * evalWord Γ w⟩ := rfl
          rw [hmul, hqAct_mk, evalWord_cons]
          simp only [evalLetter, ↓reduceIte]
          congr 1
  have hrels : ∀ r ∈ ConeRels Γ, FreeGroup.lift genMap r = 1 := by
    rintro r ⟨x, w, hfol, rfl⟩
    rw [hlift_word]
    have hq0 : Submodule.Quotient.mk (p := M) (foxP Γ w) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr (foxP_closed_mem Γ x w hfol)
    have hg1 : evalWord Γ w = 1 := evalWord_closed_eq_one Γ x w hfol
    rw [hq0, hg1]
    rfl
  let Φ : ConeGroup Γ →* SDP Q (ConeGroup Γ) := PresentedGroup.toGroup hrels
  have hΦ_of : ∀ s : S, Φ (PresentedGroup.of s) = genMap s := fun s =>
    PresentedGroup.toGroup.of (x := s) hrels
  have hΦ_snd : ∀ g : ConeGroup Γ, (Φ g).g = g := by
    intro g
    rcases exists_evalWord Γ g with ⟨w, rfl⟩
    have h1 : Φ (evalWord Γ w) = FreeGroup.lift genMap (FreeGroup.mk w) := rfl
    rw [h1, hlift_word]
  let cocycle : ConeGroup Γ → Q := fun g => (Φ g).q
  have hcocycle_mul : ∀ g₁ g₂ : ConeGroup Γ,
      cocycle (g₁ * g₂) = cocycle g₁ + qAct g₁ (cocycle g₂) := by
    intro g₁ g₂
    dsimp only [cocycle]
    rw [map_mul Φ g₁ g₂]
    change (Φ g₁).q + qAct (Φ g₁).g (Φ g₂).q = (Φ g₁).q + qAct g₁ (Φ g₂).q
    rw [hΦ_snd]
  have hcocycle_of : ∀ s : S,
      cocycle (PresentedGroup.of s) = Submodule.Quotient.mk (Finsupp.single (1, s) 1) := by
    intro s
    change (Φ (PresentedGroup.of s)).q = _
    rw [hΦ_of]
  let ψ : Chain0 Γ →ₗ[ℤ] Q :=
    Finsupp.linearCombination ℤ (fun t : ConeGroup Γ × Option (Comp Γ) =>
      match t.2 with
      | none => cocycle t.1
      | some _ => 0)
  have hψ_comp : ∀ x : PetalChain Γ,
      ψ (d1 Γ (embPetal Γ x)) = Submodule.Quotient.mk x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single t n =>
      rcases t with ⟨g, s⟩
      have hsingle : Finsupp.single (g, s) n = n • Finsupp.single (g, s) (1 : ℤ) := by
        simp [Finsupp.smul_single]
      rw [hsingle, map_smul, map_smul, map_smul, Submodule.Quotient.mk_smul]
      congr 1
      simp only [embPetal_single, d1, Finsupp.linearCombination_single, one_smul, d1Basis, map_sub]
      simp only [ψ, Finsupp.linearCombination_single, one_smul]
      rw [hcocycle_mul, hcocycle_of, add_sub_cancel_left, hqAct_mk, gAct_single, mul_one]
  have hmk0 : Submodule.Quotient.mk (p := M) p = 0 := by
    rw [← hψ_comp p, hp, map_zero]
  exact (Submodule.Quotient.mk_eq_zero M).mp hmk0

lemma ker_d1_le_range_d2 (Γ : LabeledGraph S V) (c : Chain1 Γ) (hc : d1 Γ c = 0) :
    c ∈ LinearMap.range (d2 Γ) := by
  classical
  let repMap : ((ConeGroup Γ × Comp Γ) →₀ ℤ) →ₗ[ℤ] Chain1 Γ :=
    Finsupp.lmapDomain ℤ ℤ (fun t : ConeGroup Γ × Comp Γ => (t.1, Sum.inr (compRep Γ t.2)))
  have hrep_single : ∀ (g : ConeGroup Γ) (q : Comp Γ) (n : ℤ),
      repMap (Finsupp.single (g, q) n) = Finsupp.single (g, Sum.inr (compRep Γ q)) n := by
    intro g q n
    simp [repMap]
  have hred : ∀ x : Chain1 Γ, ∃ (p : PetalChain Γ) (r : (ConeGroup Γ × Comp Γ) →₀ ℤ),
      x - (embPetal Γ p + repMap r) ∈ LinearMap.range (d2 Γ) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero =>
      exact ⟨0, 0, by simp⟩
    | add a b ha hb =>
      rcases ha with ⟨pa, ra, hma⟩
      rcases hb with ⟨pb, rb, hmb⟩
      refine ⟨pa + pb, ra + rb, ?_⟩
      have hsum := Submodule.add_mem _ hma hmb
      convert hsum using 1
      simp only [map_add]
      abel
    | single t n =>
      rcases t with ⟨g, u⟩
      cases u with
      | inl s =>
        refine ⟨Finsupp.single (g, s) n, 0, ?_⟩
        simp [embPetal_single]
      | inr v =>
        let q := Quotient.mk (compSetoid Γ) v
        let h := g * (gammaV Γ v)⁻¹
        have hpath := fox_path_sub_mem_range_d2 Γ (compRep Γ q) v (pathFromRep Γ v)
          (follow_pathFromRep Γ v)
        have hshift : gAct h
            (embPetal Γ (foxP Γ (pathFromRep Γ v)) +
              Finsupp.single (evalWord Γ (pathFromRep Γ v), Sum.inr v) 1 -
              Finsupp.single (1, Sum.inr (compRep Γ q)) 1) ∈ LinearMap.range (d2 Γ) := by
          rcases hpath with ⟨z, hz⟩
          exact ⟨gAct h z, by rw [d2_gAct, hz]⟩
        have hsmul := Submodule.smul_mem _ n hshift
        refine ⟨n • (- gAct h (foxP Γ (pathFromRep Γ v))), Finsupp.single (h, q) n, ?_⟩
        convert hsmul using 1
        simp only [map_sub, map_add, embPetal_gAct, gAct_single, mul_one, map_smul, map_neg,
          hrep_single]
        have hmul : h * evalWord Γ (pathFromRep Γ v) = g := by
          change g * (gammaV Γ v)⁻¹ * gammaV Γ v = g
          rw [mul_assoc, inv_mul_cancel, mul_one]
        rw [hmul, smul_sub, smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
          mul_one, smul_neg]
        abel
  rcases hred c with ⟨p, r, hmem⟩
  have hd1_zero : d1 Γ (embPetal Γ p + repMap r) = 0 := by
    have hdiff : d1 Γ (c - (embPetal Γ p + repMap r)) = 0 := by
      rcases hmem with ⟨z, hz⟩
      rw [← hz]
      exact d1_comp_d2 Γ z
    rw [map_sub, hc, zero_sub, neg_eq_zero] at hdiff
    exact hdiff
  have hpetal_some : ∀ (x : PetalChain Γ) (g : ConeGroup Γ) (q : Comp Γ),
      d1 Γ (embPetal Γ x) (g, some q) = 0 := by
    intro x g q
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single t n =>
      rcases t with ⟨g', s⟩
      simp [embPetal_single, d1, d1Basis]
  have hrep_some : ∀ (x : (ConeGroup Γ × Comp Γ) →₀ ℤ) (g : ConeGroup Γ) (q : Comp Γ),
      d1 Γ (repMap x) (g, some q) = x (g, q) := by
    intro x g q
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single t n =>
      rcases t with ⟨g', q'⟩
      rw [hrep_single]
      simp only [d1, Finsupp.linearCombination_single, d1Basis, gammaV_rep, inv_one, mul_one,
        compMk_rep, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.sub_apply]
      have hnone : (Finsupp.single (g', (none : Option (Comp Γ))) (1 : ℤ)) (g, some q) = 0 := by
        simp
      rw [hnone, sub_zero, Finsupp.single_apply, Finsupp.single_apply]
      by_cases heq : (g', q') = (g, q)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        simp
      · have hne : (g', some q') ≠ (g, some q) := by
          intro h
          apply heq
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext h1 (Option.some.inj h2)
        simp [heq, hne]
  have hr0 : r = 0 := by
    ext ⟨g, q⟩
    have h0 : (d1 Γ (embPetal Γ p + repMap r)) (g, some q) = 0 := by
      rw [hd1_zero]
      rfl
    rw [map_add, Finsupp.add_apply, hpetal_some, zero_add, hrep_some] at h0
    exact h0
  rw [hr0, map_zero, add_zero] at hd1_zero hmem
  have hp_mem : embPetal Γ p ∈ LinearMap.range (d2 Γ) :=
    petal_ker_d1_mem_range_d2 Γ p hd1_zero
  have hsum := Submodule.add_mem _ hmem hp_mem
  simpa using hsum

end ChainComplexExactness

section SchanuelAndTorsionFree

/-- Projectivity predicate over a commutative ring `R` (lifting along surjections). -/
def IsProj (R : Type) [CommRing R] (P : Type) [AddCommGroup P] [Module R P] : Prop :=
  ∀ {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B), Function.Surjective f → ∀ g : P →ₗ[R] B, ∃ h : P →ₗ[R] A, f.comp h = g

lemma isProj_self (R : Type) [CommRing R] : IsProj R R := by
  intro A B _ _ _ _ f hf g
  rcases hf (g 1) with ⟨a, ha⟩
  refine ⟨LinearMap.toSpanSingleton R A a, ?_⟩
  ext
  simp [ha]

lemma isProj_finsupp (R I : Type) [CommRing R] : IsProj R (I →₀ R) := by
  intro A B _ _ _ _ f hf g
  choose lift hlift using fun i : I => hf (g (Finsupp.single i 1))
  refine ⟨Finsupp.lsum R (fun i => LinearMap.toSpanSingleton R A (lift i)), ?_⟩
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  simp [hlift]

lemma isProj_prod {R P₁ P₂ : Type} [CommRing R] [AddCommGroup P₁] [Module R P₁]
    [AddCommGroup P₂] [Module R P₂] (h1 : IsProj R P₁) (h2 : IsProj R P₂) :
    IsProj R (P₁ × P₂) := by
  intro A B _ _ _ _ f hf g
  rcases h1 f hf (g.comp (LinearMap.inl R P₁ P₂)) with ⟨h₁, hh₁⟩
  rcases h2 f hf (g.comp (LinearMap.inr R P₁ P₂)) with ⟨h₂, hh₂⟩
  refine ⟨h₁.coprod h₂, ?_⟩
  ext x
  · have := congrArg (fun φ : P₁ →ₗ[R] B => φ x) hh₁
    simpa using this
  · have := congrArg (fun φ : P₂ →ₗ[R] B => φ x) hh₂
    simpa using this

/-- Splitting of a short exact sequence onto a projective module. -/
lemma split_of_proj {R K X P : Type} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup X] [Module R X] [AddCommGroup P] [Module R P]
    (hP : IsProj R P)
    (i : K →ₗ[R] X) (p : X →ₗ[R] P)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ x, p x = 0 ↔ x ∈ LinearMap.range i) :
    Nonempty (X ≃ₗ[R] (K × P)) := by
  rcases hP p hp LinearMap.id with ⟨s, hs⟩
  have hps : ∀ y : P, p (s y) = y := fun y => congrArg (fun φ : P →ₗ[R] P => φ y) hs
  have hker : ∀ x : X, x - s (p x) ∈ LinearMap.range i := by
    intro x
    rw [← hex]
    simp [hps]
  let kFun : X → K := fun x => Classical.choose (hker x)
  have hkSpec : ∀ x : X, i (kFun x) = x - s (p x) := fun x => Classical.choose_spec (hker x)
  let toFun : X →ₗ[R] K × P :=
    { toFun := fun x => (kFun x, p x)
      map_add' := fun x y => by
        ext
        · apply hi
          change i (kFun (x + y)) = i (kFun x + kFun y)
          rw [map_add, hkSpec, hkSpec, hkSpec, map_add, map_add]
          abel
        · exact map_add p x y
      map_smul' := fun r x => by
        ext
        · apply hi
          change i (kFun (r • x)) = i (r • kFun x)
          rw [map_smul, hkSpec, hkSpec, map_smul, map_smul, smul_sub]
        · exact map_smul p r x }
  let invFun : K × P →ₗ[R] X :=
    { toFun := fun kp => i kp.1 + s kp.2
      map_add' := fun a b => by simp [add_add_add_comm]
      map_smul' := fun r a => by simp [smul_add] }
  refine ⟨LinearEquiv.ofLinearMap toFun invFun ?_ ?_⟩
  · apply LinearMap.ext
    rintro ⟨k, q⟩
    ext
    · apply hi
      change i (kFun (i k + s q)) = i k
      rw [hkSpec, map_add, (hex (i k)).mpr ⟨k, rfl⟩, zero_add, hps]
      abel
    · change p (i k + s q) = q
      rw [map_add, (hex (i k)).mpr ⟨k, rfl⟩, zero_add, hps]
  · apply LinearMap.ext
    intro x
    change i (kFun x) + s (p x) = x
    rw [hkSpec, sub_add_cancel]

/-- Schanuel's Lemma for projective presentations over a commutative ring `R`. -/
lemma schanuel {R K₁ K₂ P₁ P₂ M : Type} [CommRing R]
    [AddCommGroup K₁] [Module R K₁] [AddCommGroup K₂] [Module R K₂]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
    [AddCommGroup M] [Module R M]
    (hP1 : IsProj R P₁) (hP2 : IsProj R P₂)
    (i₁ : K₁ →ₗ[R] P₁) (p₁ : P₁ →ₗ[R] M)
    (hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁)
    (hex₁ : ∀ x, p₁ x = 0 ↔ x ∈ LinearMap.range i₁)
    (i₂ : K₂ →ₗ[R] P₂) (p₂ : P₂ →ₗ[R] M)
    (hi₂ : Function.Injective i₂) (hp₂ : Function.Surjective p₂)
    (hex₂ : ∀ x, p₂ x = 0 ↔ x ∈ LinearMap.range i₂) :
    Nonempty ((K₁ × P₂) ≃ₗ[R] (K₂ × P₁)) := by
  let X : Submodule R (P₁ × P₂) :=
    LinearMap.ker (p₁.comp (LinearMap.fst R P₁ P₂) - p₂.comp (LinearMap.snd R P₁ P₂))
  have hX_mem : ∀ z : P₁ × P₂, z ∈ X ↔ p₁ z.1 = p₂ z.2 := by
    intro z
    simp [X, sub_eq_zero]
  let π₁ : X →ₗ[R] P₁ := (LinearMap.fst R P₁ P₂).comp X.subtype
  let π₂ : X →ₗ[R] P₂ := (LinearMap.snd R P₁ P₂).comp X.subtype
  let j₂ : K₂ →ₗ[R] X :=
    { toFun := fun k => ⟨(0, i₂ k), (hX_mem _).mpr (by
        simp [(hex₂ (i₂ k)).mpr ⟨k, rfl⟩])⟩
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun r a => by ext <;> simp }
  let j₁ : K₁ →ₗ[R] X :=
    { toFun := fun k => ⟨(i₁ k, 0), (hX_mem _).mpr (by
        simp [(hex₁ (i₁ k)).mpr ⟨k, rfl⟩])⟩
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun r a => by ext <;> simp }
  have hπ₁_surj : Function.Surjective π₁ := by
    intro x₁
    rcases hp₂ (p₁ x₁) with ⟨x₂, hx₂⟩
    exact ⟨⟨(x₁, x₂), (hX_mem _).mpr hx₂.symm⟩, rfl⟩
  have hπ₂_surj : Function.Surjective π₂ := by
    intro x₂
    rcases hp₁ (p₂ x₂) with ⟨x₁, hx₁⟩
    exact ⟨⟨(x₁, x₂), (hX_mem _).mpr hx₁⟩, rfl⟩
  have hj₂_inj : Function.Injective j₂ := by
    intro a b h
    exact hi₂ (congrArg (fun z : X => z.1.2) h)
  have hj₁_inj : Function.Injective j₁ := by
    intro a b h
    exact hi₁ (congrArg (fun z : X => z.1.1) h)
  have hex_j₂ : ∀ x : X, π₁ x = 0 ↔ x ∈ LinearMap.range j₂ := by
    intro x
    constructor
    · intro h0
      have hx1 : x.1.1 = 0 := h0
      have hp20 : p₂ x.1.2 = 0 := by
        have h := (hX_mem x.1).mp x.2
        rw [hx1, map_zero] at h
        exact h.symm
      rcases (hex₂ x.1.2).mp hp20 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      ext
      · exact hx1.symm
      · exact hk
    · rintro ⟨k, rfl⟩
      rfl
  have hex_j₁ : ∀ x : X, π₂ x = 0 ↔ x ∈ LinearMap.range j₁ := by
    intro x
    constructor
    · intro h0
      have hx2 : x.1.2 = 0 := h0
      have hp10 : p₁ x.1.1 = 0 := by
        have h := (hX_mem x.1).mp x.2
        rw [hx2, map_zero] at h
        exact h
      rcases (hex₁ x.1.1).mp hp10 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      ext
      · exact hk
      · exact hx2.symm
    · rintro ⟨k, rfl⟩
      rfl
  obtain ⟨e1⟩ := split_of_proj hP1 j₂ π₁ hj₂_inj hπ₁_surj hex_j₂
  obtain ⟨e2⟩ := split_of_proj hP2 j₁ π₂ hj₁_inj hπ₂_surj hex_j₁
  exact ⟨e2.symm.trans e1⟩

/-- Cyclic group `H_m = Multiplicative (ZMod m)` and its group ring `ℤ[H_m]`. -/
abbrev CycGroup (m : ℕ) : Type := Multiplicative (ZMod m)
abbrev CycRing (m : ℕ) : Type := MonoidAlgebra ℤ (CycGroup m)

/-- Trivial `ℤ[H_m]`-module on `ℤ`. -/
structure TrivZ (m : ℕ) where
  val : ℤ

instance instAddCommGroupTrivZ (m : ℕ) : AddCommGroup (TrivZ m) :=
  Equiv.addCommGroup
    { toFun := TrivZ.val
      invFun := TrivZ.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Augmentation ring hom `ℤ[H_m] →+* ℤ`. -/
noncomputable def cycAugRing (m : ℕ) : CycRing m →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ (CycGroup m) (1 : CycGroup m →* ℤ)).toRingHom

lemma cycAugRing_single (m : ℕ) (x : CycGroup m) (n : ℤ) :
    cycAugRing m (MonoidAlgebra.single x n) = n := by
  simp [cycAugRing]

noncomputable instance instModuleTrivZ (m : ℕ) : Module (CycRing m) (TrivZ m) :=
  { smul := fun r a => ⟨cycAugRing m r * a.val⟩
    one_smul := fun a => by
      cases a
      change TrivZ.mk (cycAugRing m 1 * _) = _
      rw [map_one, one_mul]
    mul_smul := fun r s a => by
      cases a
      change TrivZ.mk (cycAugRing m (r * s) * _) = TrivZ.mk (cycAugRing m r * (cycAugRing m s * _))
      rw [map_mul, mul_assoc]
    smul_zero := fun _ => congrArg TrivZ.mk (mul_zero _)
    smul_add := fun _ a b => by
      cases a; cases b
      exact congrArg TrivZ.mk (mul_add _ _ _)
    zero_smul := fun a => by
      cases a
      change TrivZ.mk (cycAugRing m 0 * _) = ⟨0⟩
      rw [map_zero, zero_mul], add_smul := fun r s a => by
      cases a
      change TrivZ.mk (cycAugRing m (r + s) * _) =
        TrivZ.mk (cycAugRing m r * _ + cycAugRing m s * _)
      rw [map_add, add_mul] }

/-- Canonical generator of `CycGroup m` and norm element `N ∈ CycRing m`. -/
def cycGen (m : ℕ) : CycGroup m := Multiplicative.ofAdd (1 : ZMod m)

noncomputable def cycGenElem (m : ℕ) : CycRing m :=
  MonoidAlgebra.single (cycGen m) (1 : ℤ)

noncomputable def cycNorm (m : ℕ) [NeZero m] : CycRing m :=
  ∑ x : CycGroup m, MonoidAlgebra.single x (1 : ℤ)

lemma finsupp_finset_sum_apply {ι α M : Type} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

lemma cycNorm_coeff (m : ℕ) [NeZero m] (x : CycGroup m) :
    (cycNorm m).coeff x = 1 := by
  have hsum : (∑ y : CycGroup m, MonoidAlgebra.single y (1 : ℤ)).coeff =
      ∑ y : CycGroup m, (MonoidAlgebra.single y (1 : ℤ)).coeff := by
    simp
  rw [cycNorm, hsum, finsupp_finset_sum_apply]
  simp [MonoidAlgebra.coeff_single]

lemma cycAugRing_norm (m : ℕ) [NeZero m] :
    cycAugRing m (cycNorm m) = (m : ℤ) := by
  simp [cycNorm, map_sum, cycAugRing_single, ZMod.card]

lemma cycGenElem_mul_coeff (m : ℕ) (r : CycRing m) (x : CycGroup m) :
    (cycGenElem m * r).coeff x = r.coeff ((cycGen m)⁻¹ * x) := by
  rw [cycGenElem, MonoidAlgebra.coeff_single_mul_eq_mul_coeff ((cycGen m)⁻¹ * x)]
  · rw [one_mul]
  · intro y _
    constructor <;> intro h
    · rw [← h, inv_mul_cancel_left]
    · rw [h, mul_inv_cancel_left]

lemma cycGen_fixed_eq_smul_norm (m : ℕ) [NeZero m] (r : CycRing m)
    (hfix : cycGenElem m * r = r) :
    r = (r.coeff 1) • cycNorm m := by
  have hstep : ∀ k : ℕ, r.coeff (Multiplicative.ofAdd (k : ZMod m)) = r.coeff 1 := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have h1 : (cycGenElem m * r).coeff (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod m)) =
          r.coeff (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod m)) := by
        rw [hfix]
      rw [cycGenElem_mul_coeff] at h1
      have harg : (cycGen m)⁻¹ * Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod m) =
          Multiplicative.ofAdd (k : ZMod m) := by
        change Multiplicative.ofAdd (-(1 : ZMod m) + ((k + 1 : ℕ) : ZMod m)) =
          Multiplicative.ofAdd (k : ZMod m)
        congr 1
        push_cast
        ring
      rw [harg, ih] at h1
      exact h1.symm
  apply MonoidAlgebra.coeff_injective
  ext x
  rw [MonoidAlgebra.coeff_smul_apply, cycNorm_coeff, smul_eq_mul, mul_one]
  have hx : x = Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod m) := by
    simp
  rw [hx]
  exact hstep (Multiplicative.toAdd x).val

/-- A `CycRing m`-module has norm-divisibility if every `cycGen`-fixed element lies in `N • M`. -/
def HasNormDiv (m : ℕ) [NeZero m] (M : Type) [AddCommGroup M] [Module (CycRing m) M] : Prop :=
  ∀ x : M, cycGenElem m • x = x → ∃ y : M, x = cycNorm m • y

lemma hasNormDiv_self (m : ℕ) [NeZero m] : HasNormDiv m (CycRing m) := by
  intro r hr
  have h := cycGen_fixed_eq_smul_norm m r hr
  refine ⟨(r.coeff 1) • (1 : CycRing m), ?_⟩
  change r = cycNorm m * ((r.coeff 1) • (1 : CycRing m))
  rw [mul_smul_comm, mul_one]
  exact h

lemma hasNormDiv_finsupp (m : ℕ) [NeZero m] (I : Type) : HasNormDiv m (I →₀ CycRing m) := by
  intro f hf
  refine ⟨f.mapRange (fun r => (r.coeff 1) • (1 : CycRing m)) (by simp), ?_⟩
  ext i x
  have hfi : cycGenElem m * f i = f i := by
    have := congrArg (fun g : I →₀ CycRing m => g i) hf
    simpa [Finsupp.smul_apply] using this
  have hnorm := cycGen_fixed_eq_smul_norm m (f i) hfi
  simp only [Finsupp.smul_apply, Finsupp.mapRange_apply]
  change (f i).coeff x = (cycNorm m * ((f i).coeff 1 • (1 : CycRing m))).coeff x
  rw [mul_smul_comm, mul_one, ← hnorm]

lemma hasNormDiv_prod (m : ℕ) [NeZero m] {M₁ M₂ : Type}
    [AddCommGroup M₁] [Module (CycRing m) M₁]
    [AddCommGroup M₂] [Module (CycRing m) M₂]
    (h1 : HasNormDiv m M₁) (h2 : HasNormDiv m M₂) :
    HasNormDiv m (M₁ × M₂) := by
  rintro ⟨x₁, x₂⟩ hx
  rcases h1 x₁ (congrArg Prod.fst hx) with ⟨y₁, hy₁⟩
  rcases h2 x₂ (congrArg Prod.snd hx) with ⟨y₂, hy₂⟩
  exact ⟨(y₁, y₂), Prod.ext hy₁ hy₂⟩

/-- Periodic length-2 free `CycRing m`-resolution of `TrivZ m`. -/
noncomputable def cycAugMap (m : ℕ) : CycRing m →ₗ[CycRing m] TrivZ m where
  toFun r := ⟨cycAugRing m r⟩
  map_add' r s := congrArg TrivZ.mk (map_add _ r s)
  map_smul' r s := congrArg TrivZ.mk (map_mul _ r s)

noncomputable def cycDiff1 (m : ℕ) : CycRing m →ₗ[CycRing m] CycRing m where
  toFun r := (cycGenElem m - 1) * r
  map_add' r s := mul_add _ r s
  map_smul' r s := by
    change (cycGenElem m - 1) * (r * s) = r * ((cycGenElem m - 1) * s)
    ring

noncomputable def cycDiff2 (m : ℕ) [NeZero m] : TrivZ m →ₗ[CycRing m] CycRing m where
  toFun a := a.val • cycNorm m
  map_add' a b := by
    change (a.val + b.val) • cycNorm m = a.val • cycNorm m + b.val • cycNorm m
    exact add_zsmul _ _ _
  map_smul' r a := by
    change (cycAugRing m r * a.val) • cycNorm m = r * (a.val • cycNorm m)
    rw [mul_smul_comm, mul_comm (cycAugRing m r), mul_zsmul]
    congr 1
    have hmul : ∀ x : CycGroup m, MonoidAlgebra.single x (1 : ℤ) * cycNorm m = cycNorm m := by
      intro x
      apply MonoidAlgebra.coeff_injective
      ext y
      rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (x⁻¹ * y)]
      · rw [one_mul, cycNorm_coeff, cycNorm_coeff]
      · intro z _
        constructor <;> intro h
        · rw [← h, inv_mul_cancel_left]
        · rw [h, mul_inv_cancel_left]
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [map_add, add_zsmul, add_mul, hu, hv]
    | single x n =>
      rw [cycAugRing_single]
      have hs : MonoidAlgebra.single x n = n • MonoidAlgebra.single x (1 : ℤ) := by
        apply MonoidAlgebra.coeff_injective
        ext y
        simp [MonoidAlgebra.coeff_single]
      rw [hs, smul_mul_assoc, hmul]

lemma cycAugMap_surj (m : ℕ) : Function.Surjective (cycAugMap m) := by
  rintro ⟨n⟩
  refine ⟨MonoidAlgebra.single 1 n, ?_⟩
  exact congrArg TrivZ.mk (cycAugRing_single m 1 n)

lemma cycDiff2_inj (m : ℕ) [NeZero m] : Function.Injective (cycDiff2 m) := by
  rintro ⟨a⟩ ⟨b⟩ h
  have h1 := congrArg (fun r : CycRing m => r.coeff 1) h
  simp only [cycDiff2, LinearMap.coe_mk, AddHom.coe_mk, MonoidAlgebra.coeff_smul_apply,
    cycNorm_coeff, smul_eq_mul, mul_one] at h1
  exact congrArg TrivZ.mk h1

lemma cycAugRing_eq_sum (m : ℕ) [NeZero m] (r : CycRing m) :
    cycAugRing m r = ∑ k : Fin m, r.coeff (Multiplicative.ofAdd (k.1 : ZMod m)) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    rfl
  | single x n =>
    rw [cycAugRing_single]
    let k0 : Fin m := ⟨(Multiplicative.toAdd x).val, ZMod.val_lt _⟩
    rw [Finset.sum_eq_single k0]
    · have hk0 : Multiplicative.ofAdd (k0.1 : ZMod m) = x := by simp [k0]
      rw [hk0, MonoidAlgebra.coeff_single]
      simp
    · intro k _ hne
      have hneq : Multiplicative.ofAdd (k.1 : ZMod m) ≠ x := by
        intro heq
        apply hne
        ext
        have h1 : (k.1 : ZMod m) = Multiplicative.toAdd x := by
          have := congrArg Multiplicative.toAdd heq
          simpa using this
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt k.2] at h2
        exact h2
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp [hneq.symm]
    · intro h
      exact False.elim (h (Finset.mem_univ k0))

lemma cyc_exact_at_1 (m : ℕ) [NeZero m] (r : CycRing m) :
    cycAugMap m r = 0 ↔ r ∈ LinearMap.range (cycDiff1 m) := by
  constructor
  · intro h0
    have hsum : ∑ k : Fin m, r.coeff (Multiplicative.ofAdd (k.1 : ZMod m)) = 0 := by
      rw [← cycAugRing_eq_sum]
      exact congrArg TrivZ.val h0
    let qFun : CycGroup m → ℤ := fun x =>
      - ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 ≤ (Multiplicative.toAdd x).val),
          r.coeff (Multiplicative.ofAdd (j.1 : ZMod m))
    let q : CycRing m := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm qFun)
    have hq_coeff : ∀ x, q.coeff x = qFun x := fun _ => rfl
    refine ⟨q, ?_⟩
    apply MonoidAlgebra.coeff_injective
    ext x
    change ((cycGenElem m - 1) * q).coeff x = r.coeff x
    rw [sub_mul, one_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, cycGenElem_mul_coeff,
      hq_coeff, hq_coeff]
    set k := (Multiplicative.toAdd x).val with hk_def
    have hk_lt : k < m := ZMod.val_lt _
    have hx_eq : x = Multiplicative.ofAdd (k : ZMod m) := by simp [hk_def]
    by_cases hk0 : k = 0
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have hprev : (Multiplicative.toAdd ((cycGen m)⁻¹ * x)).val = m - 1 := by
        have h1 : Multiplicative.toAdd ((cycGen m)⁻¹ * x) = - (1 : ZMod m) := by
          have hx0 : Multiplicative.toAdd x = 0 := by
            rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), ← hk_def, hk0]
            simp
          change -(1 : ZMod m) + Multiplicative.toAdd x = -(1 : ZMod m)
          rw [hx0, add_zero]
        rw [h1]
        have hcast : (- (1 : ZMod m)) = ((m - 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_sub hm_pos, Nat.cast_one, ZMod.natCast_self, zero_sub]
        rw [hcast, ZMod.val_natCast_of_lt (Nat.sub_lt hm_pos Nat.zero_lt_one)]
      dsimp only [qFun]
      rw [hprev]
      have hall : Finset.univ.filter (fun j : Fin m => j.1 ≤ m - 1) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      have hzero_set : Finset.univ.filter (fun j : Fin m => j.1 ≤ (Multiplicative.toAdd x).val) =
          {⟨0, hm_pos⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [← hk_def, hk0, Fin.ext_iff]
        change j.1 ≤ 0 ↔ j.1 = 0
        omega
      rw [hall, hsum, neg_zero, zero_sub, neg_neg, hzero_set, Finset.sum_singleton]
      rw [hx_eq, hk0]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hprev : (Multiplicative.toAdd ((cycGen m)⁻¹ * x)).val = k - 1 := by
        have h1 : Multiplicative.toAdd ((cycGen m)⁻¹ * x) = ((k - 1 : ℕ) : ZMod m) := by
          change -(1 : ZMod m) + Multiplicative.toAdd x = _
          rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x)]
          change -(1 : ZMod m) + (k : ZMod m) = ((k - 1 : ℕ) : ZMod m)
          rw [Nat.cast_sub hk_pos, Nat.cast_one]
          ring
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      dsimp only [qFun]
      rw [hprev]
      let kFin : Fin m := ⟨k, hk_lt⟩
      have hsplit : Finset.univ.filter (fun j : Fin m => j.1 ≤ k) =
          insert kFin (Finset.univ.filter (fun j : Fin m => j.1 ≤ k - 1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        change j.1 ≤ k ↔ j.1 = k ∨ j.1 ≤ k - 1
        omega
      have hnotmem : kFin ∉ Finset.univ.filter (fun j : Fin m => j.1 ≤ k - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change ¬ (k ≤ k - 1)
        omega
      change - ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 ≤ k - 1),
          r.coeff (Multiplicative.ofAdd (j.1 : ZMod m)) -
        (- ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 ≤ k),
          r.coeff (Multiplicative.ofAdd (j.1 : ZMod m))) = r.coeff x
      rw [hsplit, Finset.sum_insert hnotmem]
      have hkFin : Multiplicative.ofAdd (kFin.1 : ZMod m) = x := hx_eq.symm
      rw [hkFin]
      ring
  · rintro ⟨q, rfl⟩
    change TrivZ.mk (cycAugRing m ((cycGenElem m - 1) * q)) = ⟨0⟩
    rw [map_mul, map_sub, map_one, cycGenElem, cycAugRing_single, sub_self, zero_mul]

lemma cyc_exact_at_2 (m : ℕ) [NeZero m] (r : CycRing m) :
    cycDiff1 m r = 0 ↔ r ∈ LinearMap.range (cycDiff2 m) := by
  constructor
  · intro h0
    have hfix : cycGenElem m * r = r := by
      have h : (cycGenElem m - 1) * r = 0 := h0
      rw [sub_mul, one_mul, sub_eq_zero] at h
      exact h
    exact ⟨⟨r.coeff 1⟩, (cycGen_fixed_eq_smul_norm m r hfix).symm⟩
  · rintro ⟨⟨a⟩, rfl⟩
    change (cycGenElem m - 1) * (a • cycNorm m) = 0
    rw [sub_mul, one_mul, mul_smul_comm, sub_eq_zero]
    congr 1
    apply MonoidAlgebra.coeff_injective
    ext x
    rw [cycGenElem_mul_coeff, cycNorm_coeff, cycNorm_coeff]

/-- Restriction of `(G × I) →₀ ℤ` to a free `CycRing m`-module along an injective hom
    `ι : CycGroup m →* G`. -/
def cycOrbSetoid {G : Type} [Group G] {m : ℕ} (ι : CycGroup m →* G) : Setoid G where
  r x y := ∃ h : CycGroup m, ι h * x = y
  iseqv :=
    ⟨fun x => ⟨1, by simp⟩,
     fun ⟨h, hh⟩ => ⟨h⁻¹, by rw [← hh, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩,
     fun ⟨h1, hh1⟩ ⟨h2, hh2⟩ => ⟨h2 * h1, by rw [map_mul, mul_assoc, hh1, hh2]⟩⟩

noncomputable def cycSplitEquiv {G : Type} [Group G] {m : ℕ}
    (ι : CycGroup m →* G) (hι : Function.Injective ι) :
    G ≃ CycGroup m × Quotient (cycOrbSetoid ι) := by
  let Q := Quotient (cycOrbSetoid ι)
  let rep : Q → G := fun q => Quotient.out q
  have hrep : ∀ g : G, ∃ h : CycGroup m, ι h * rep (Quotient.mk (cycOrbSetoid ι) g) = g := by
    intro g
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (cycOrbSetoid ι) g))
  let toH : G → CycGroup m := fun g => Classical.choose (hrep g)
  have htoH : ∀ g : G, ι (toH g) * rep (Quotient.mk (cycOrbSetoid ι) g) = g :=
    fun g => Classical.choose_spec (hrep g)
  refine
    { toFun := fun g => (toH g, Quotient.mk (cycOrbSetoid ι) g)
      invFun := fun p => ι p.1 * rep p.2
      left_inv := fun g => htoH g
      right_inv := fun ⟨h, q⟩ => ?_ }
  have hq : Quotient.mk (cycOrbSetoid ι) (ι h * rep q) = q := by
    have h1 : Quotient.mk (cycOrbSetoid ι) (rep q) = q := Quotient.out_eq q
    conv_rhs => rw [← h1]
    exact Quotient.sound ⟨h⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
  ext
  · apply hι
    have hspec := htoH (ι h * rep q)
    rw [hq] at hspec
    exact mul_right_cancel hspec
  · exact hq

lemma cycSplitEquiv_symm_mul {G : Type} [Group G] {m : ℕ}
    (ι : CycGroup m →* G) (hι : Function.Injective ι) (h₁ h₂ : CycGroup m)
    (q : Quotient (cycOrbSetoid ι)) :
    (cycSplitEquiv ι hι).symm (h₁ * h₂, q) = ι h₁ * (cycSplitEquiv ι hι).symm (h₂, q) := by
  change ι (h₁ * h₂) * Quotient.out q = ι h₁ * (ι h₂ * Quotient.out q)
  rw [map_mul, mul_assoc]

/-- Additive equivalence `(G × I) →₀ ℤ ≃+ ((Q × I) →₀ CycRing m)` intertwining `gAct (ι h)` with
    scalar multiplication by `single h 1`. -/
noncomputable def freeEquiv {G I : Type} [Group G] {m : ℕ}
    (ι : CycGroup m →* G) (hι : Function.Injective ι) :
    ((G × I) →₀ ℤ) ≃+ ((Quotient (cycOrbSetoid ι) × I) →₀ CycRing m) := by
  let e := cycSplitEquiv ι hι
  let toFun : ((G × I) →₀ ℤ) →+ ((Quotient (cycOrbSetoid ι) × I) →₀ CycRing m) :=
    Finsupp.liftAddHom (fun p : G × I =>
      { toFun := fun n =>
          Finsupp.single ((e p.1).2, p.2) (MonoidAlgebra.single (e p.1).1 n)
        map_zero' := by simp
        map_add' := fun a b => by simp [MonoidAlgebra.single_add, Finsupp.single_add] })
  let coeffAddHom : CycRing m →+ (CycGroup m →₀ ℤ) :=
    { toFun := MonoidAlgebra.coeff
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let invFun : ((Quotient (cycOrbSetoid ι) × I) →₀ CycRing m) →+ ((G × I) →₀ ℤ) :=
    Finsupp.liftAddHom (fun qi : Quotient (cycOrbSetoid ι) × I =>
      (Finsupp.liftAddHom (fun h : CycGroup m =>
        Finsupp.singleAddHom (e.symm (h, qi.1), qi.2))).comp coeffAddHom)
  have hto_single : ∀ (g : G) (i : I) (n : ℤ),
      toFun (Finsupp.single (g, i) n) =
        Finsupp.single ((e g).2, i) (MonoidAlgebra.single (e g).1 n) := fun g i n => by
    simp [toFun]
  have hinv_single : ∀ (qi : Quotient (cycOrbSetoid ι) × I) (h : CycGroup m) (n : ℤ),
      invFun (Finsupp.single qi (MonoidAlgebra.single h n)) =
        Finsupp.single (e.symm (h, qi.1), qi.2) n := fun qi h n => by
    simp only [invFun, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply]
    change (Finsupp.liftAddHom (fun h' : CycGroup m =>
      Finsupp.singleAddHom (e.symm (h', qi.1), qi.2))) (MonoidAlgebra.single h n).coeff = _
    rw [MonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single]
    rfl
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := toFun.map_add
      left_inv := fun x => ?_
      right_inv := fun y => ?_ }
  · induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single p n =>
      rcases p with ⟨g, i⟩
      rw [hto_single, hinv_single]
      simp [e]
  · induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single qi r =>
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [Finsupp.single_add, map_add, map_add, ha, hb]
      | single h n =>
        rw [hinv_single, hto_single]
        simp [e]

lemma freeEquiv_single {G I : Type} [Group G] {m : ℕ}
    (ι : CycGroup m →* G) (hι : Function.Injective ι)
    (g : G) (i : I) (n : ℤ) :
    freeEquiv ι hι (Finsupp.single (g, i) n) =
      Finsupp.single (((cycSplitEquiv ι hι) g).2, i)
        (MonoidAlgebra.single ((cycSplitEquiv ι hι) g).1 n) := by
  simp [freeEquiv]

lemma freeEquiv_gAct {G I : Type} [Group G] {m : ℕ}
    (ι : CycGroup m →* G) (hι : Function.Injective ι)
    (h : CycGroup m) (x : (G × I) →₀ ℤ) :
    freeEquiv ι hι (gAct (ι h) x) =
      MonoidAlgebra.single h (1 : ℤ) • freeEquiv ι hι x := by
  let e := cycSplitEquiv ι hι
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, smul_add, ha, hb]
  | single p n =>
    rcases p with ⟨g, i⟩
    rw [gAct_single, freeEquiv_single, freeEquiv_single]
    have hmul : e (ι h * g) = (h * (e g).1, (e g).2) := by
      apply e.symm.injective
      rw [e.symm_apply_apply, cycSplitEquiv_symm_mul, e.symm_apply_apply]
    change Finsupp.single ((e (ι h * g)).2, i) (MonoidAlgebra.single (e (ι h * g)).1 n) =
      MonoidAlgebra.single h (1 : ℤ) •
        Finsupp.single ((e g).2, i) (MonoidAlgebra.single (e g).1 n)
    rw [hmul, Finsupp.smul_single]
    congr 1
    change MonoidAlgebra.single (h * (e g).1) n =
      MonoidAlgebra.single h (1 : ℤ) * MonoidAlgebra.single (e g).1 n
    rw [MonoidAlgebra.single_mul_single, one_mul]

/-- Upgrade an `H`-equivariant `AddMonoidHom` between `CycRing m`-modules to a `CycRing m`-linear map. -/
def linOfEquiv {m : ℕ} {A B : Type}
    [AddCommGroup A] [Module (CycRing m) A] [AddCommGroup B] [Module (CycRing m) B]
    (f : A →+ B)
    (heq : ∀ (h : CycGroup m) (a : A),
      f (MonoidAlgebra.single h (1 : ℤ) • a) = MonoidAlgebra.single h (1 : ℤ) • f a) :
    A →ₗ[CycRing m] B where
  toFun := f
  map_add' := f.map_add
  map_smul' r a := by
    dsimp only [RingHom.id_apply]
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [add_smul, map_add, hu, hv, add_smul]
    | single h n =>
      have hs : MonoidAlgebra.single h n = n • MonoidAlgebra.single h (1 : ℤ) := by
        apply MonoidAlgebra.coeff_injective
        ext y
        simp [MonoidAlgebra.coeff_single]
      rw [hs, smul_assoc, smul_assoc, map_zsmul, heq]

/-- Schanuel twice rules out any length-2 projective resolution of `TrivZ m` with `HasNormDiv`
    for `m ≥ 2`. -/
lemma no_length_two_resolution {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {F2 F1 F0 : Type}
    [AddCommGroup F2] [Module (CycRing m) F2]
    [AddCommGroup F1] [Module (CycRing m) F1]
    [AddCommGroup F0] [Module (CycRing m) F0]
    (hP1 : IsProj (CycRing m) F1) (hP0 : IsProj (CycRing m) F0)
    (hN2 : HasNormDiv m F2) (hN0 : HasNormDiv m F0)
    (d2F : F2 →ₗ[CycRing m] F1) (d1F : F1 →ₗ[CycRing m] F0) (augF : F0 →ₗ[CycRing m] TrivZ m)
    (hd2F_inj : Function.Injective d2F)
    (haugF_surj : Function.Surjective augF)
    (hex_0 : ∀ x : F0, augF x = 0 ↔ x ∈ LinearMap.range d1F)
    (hex_1 : ∀ x : F1, d1F x = 0 ↔ x ∈ LinearMap.range d2F) :
    False := by
  let R := CycRing m
  let K1 := LinearMap.ker augF
  let K2 := LinearMap.ker (cycAugMap m)
  obtain ⟨iso1⟩ := schanuel hP0 (isProj_self R)
    K1.subtype augF Subtype.val_injective haugF_surj
    (fun x => ⟨fun h => ⟨(⟨x, h⟩ : K1), rfl⟩, fun ⟨(k : K1), hk⟩ => hk ▸ k.2⟩)
    K2.subtype (cycAugMap m) Subtype.val_injective (cycAugMap_surj m)
    (fun x => ⟨fun h => ⟨(⟨x, h⟩ : K2), rfl⟩, fun ⟨(k : K2), hk⟩ => hk ▸ k.2⟩)
  let q1 : F1 →ₗ[R] K1 :=
    { toFun := fun x => ⟨d1F x, (hex_0 (d1F x)).mpr ⟨x, rfl⟩⟩
      map_add' := fun a b => by ext; exact map_add d1F a b
      map_smul' := fun r a => by ext; exact map_smul d1F r a }
  have hq1_surj : Function.Surjective q1 := by
    rintro ⟨x, hx⟩
    rcases (hex_0 x).mp hx with ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩
  let q2 : R →ₗ[R] K2 :=
    { toFun := fun r => ⟨cycDiff1 m r, (cyc_exact_at_1 m (cycDiff1 m r)).mpr ⟨r, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (map_add (cycDiff1 m) a b)
      map_smul' := fun s a => Subtype.ext (map_smul (cycDiff1 m) s a) }
  have hq2_surj : Function.Surjective q2 := by
    rintro ⟨r, hr⟩
    rcases (cyc_exact_at_1 m r).mp hr with ⟨s, hs⟩
    exact ⟨s, Subtype.ext hs⟩
  let iA : F2 →ₗ[R] F1 × R := (LinearMap.inl R F1 R).comp d2F
  let pA : F1 × R →ₗ[R] K1 × R := q1.prodMap LinearMap.id
  let iB : TrivZ m →ₗ[R] R × F0 := (LinearMap.inl R R F0).comp (cycDiff2 m)
  let pB : R × F0 →ₗ[R] K1 × R := iso1.symm.toLinearMap.comp (q2.prodMap LinearMap.id)
  have hiA : Function.Injective iA := fun a b h => hd2F_inj (congrArg Prod.fst h)
  have hpA : Function.Surjective pA := fun ⟨k, r⟩ => by
    rcases hq1_surj k with ⟨x, hx⟩
    exact ⟨(x, r), Prod.ext hx rfl⟩
  have hexA : ∀ x : F1 × R, pA x = 0 ↔ x ∈ LinearMap.range iA := by
    rintro ⟨x, r⟩
    constructor
    · intro h
      have hx : d1F x = 0 := congrArg Subtype.val (congrArg Prod.fst h)
      have hr : r = 0 := congrArg Prod.snd h
      rcases (hex_1 x).mp hx with ⟨z, hz⟩
      exact ⟨z, Prod.ext hz hr.symm⟩
    · rintro ⟨z, hz⟩
      have h1 : x = d2F z := (congrArg Prod.fst hz).symm
      have h2 : r = 0 := (congrArg Prod.snd hz).symm
      apply Prod.ext
      · apply Subtype.ext
        change d1F x = 0
        rw [h1]
        exact (hex_1 (d2F z)).mpr ⟨z, rfl⟩
      · exact h2
  have hiB : Function.Injective iB := fun a b h => cycDiff2_inj m (congrArg Prod.fst h)
  have hpB : Function.Surjective pB := by
    intro y
    rcases iso1.symm.surjective y with ⟨⟨k, f⟩, hkf⟩
    rcases hq2_surj k with ⟨r, hr⟩
    refine ⟨(r, f), ?_⟩
    change iso1.symm (q2 r, f) = y
    rw [hr, hkf]
  have hexB : ∀ x : R × F0, pB x = 0 ↔ x ∈ LinearMap.range iB := by
    rintro ⟨r, f⟩
    constructor
    · intro h
      have h0 : (q2 r, f) = 0 := iso1.symm.injective (by simpa [pB] using h)
      have hr : cycDiff1 m r = 0 := congrArg Subtype.val (congrArg Prod.fst h0)
      have hf : f = 0 := congrArg Prod.snd h0
      rcases (cyc_exact_at_2 m r).mp hr with ⟨a, ha⟩
      exact ⟨a, Prod.ext ha hf.symm⟩
    · rintro ⟨a, ha⟩
      have h1 : r = cycDiff2 m a := (congrArg Prod.fst ha).symm
      have h2 : f = 0 := (congrArg Prod.snd ha).symm
      have hq0 : (q2 r, f) = 0 := by
        apply Prod.ext
        · apply Subtype.ext
          change cycDiff1 m r = 0
          rw [h1]
          exact (cyc_exact_at_2 m (cycDiff2 m a)).mpr ⟨a, rfl⟩
        · exact h2
      change iso1.symm (q2 r, f) = 0
      rw [hq0, map_zero]
  obtain ⟨iso2⟩ := schanuel
    (isProj_prod hP1 (isProj_self R))
    (isProj_prod (isProj_self R) hP0)
    iA pA hiA hpA hexA
    iB pB hiB hpB hexB
  let F := F2 × (R × F0)
  have hNormF : HasNormDiv m F :=
    hasNormDiv_prod m hN2 (hasNormDiv_prod m (hasNormDiv_self m) hN0)
  let iTriv : TrivZ m →ₗ[R] F := iso2.symm.toLinearMap.comp (LinearMap.inl R (TrivZ m) (F1 × R))
  let pTriv : F →ₗ[R] TrivZ m := (LinearMap.fst R (TrivZ m) (F1 × R)).comp iso2.toLinearMap
  have hpi : pTriv (iTriv ⟨1⟩) = ⟨1⟩ := by
    change (iso2 (iso2.symm (⟨1⟩, 0))).1 = ⟨1⟩
    rw [iso2.apply_symm_apply]
  have hfix : cycGenElem m • iTriv ⟨1⟩ = iTriv ⟨1⟩ := by
    rw [← map_smul]
    congr 1
    change TrivZ.mk (cycAugRing m (cycGenElem m) * 1) = ⟨1⟩
    rw [cycGenElem, cycAugRing_single, one_mul]
  rcases hNormF (iTriv ⟨1⟩) hfix with ⟨y, hy⟩
  have hmul : (1 : ℤ) = (m : ℤ) * (pTriv y).val := by
    have h1 := congrArg (fun a : TrivZ m => a.val) hpi
    rw [hy, map_smul] at h1
    change cycAugRing m (cycNorm m) * (pTriv y).val = 1 at h1
    rw [cycAugRing_norm] at h1
    exact h1.symm
  have hdvd : (m : ℤ) ∣ 1 := ⟨(pTriv y).val, hmul⟩
  have hm_abs : (m : ℤ) = 1 ∨ (m : ℤ) = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
  omega

/-- Main theorem of this submodule: `ker (d2 Γ) = 0` implies `ConeGroup Γ` is torsion-free. -/
theorem torsion_free_of_ker_d2_eq_zero_aux {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V)
    (hker : ∀ z : Chain2 Γ, d2 Γ z = 0 → z = 0) :
    ∀ g : ConeGroup Γ, IsOfFinOrder g → g = 1 := by
  intro g hfin
  by_contra hne
  let m : ℕ := orderOf g
  have hm_pos : 0 < m := hfin.orderOf_pos
  have _instNeZero : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    exact hne (orderOf_eq_one_iff.mp hm1)
  let ι : CycGroup m →* ConeGroup Γ :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
        rw [← pow_add, ZMod.val_add]
        exact pow_mod_orderOf g _ }
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    have hdiv : (Multiplicative.toAdd x).val % m = (Multiplicative.toAdd y).val % m := by
      have h1 : g ^ (Multiplicative.toAdd x).val = g ^ (Multiplicative.toAdd y).val := hxy
      rw [pow_eq_pow_iff_modEq] at h1
      exact h1
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hdiv
    have hadd : Multiplicative.toAdd x = Multiplicative.toAdd y := ZMod.val_injective m hdiv
    exact Multiplicative.toAdd.injective hadd
  let R := CycRing m
  let Q := Quotient (cycOrbSetoid ι)
  let e2 := freeEquiv (I := Γ.PosEdge) ι hι_inj
  let e1 := freeEquiv (I := S ⊕ V) ι hι_inj
  let e0 := freeEquiv (I := Option (Comp Γ)) ι hι_inj
  let F2 := (Q × Γ.PosEdge) →₀ R
  let F1 := (Q × (S ⊕ V)) →₀ R
  let F0 := (Q × Option (Comp Γ)) →₀ R
  let d2F : F2 →ₗ[R] F1 :=
    linOfEquiv ((e1.toAddMonoidHom.comp (d2 Γ).toAddMonoidHom).comp e2.symm.toAddMonoidHom)
      (fun h x => by
        have hx : e2.symm (MonoidAlgebra.single h (1 : ℤ) • x) = gAct (ι h) (e2.symm x) := by
          apply e2.injective
          rw [e2.apply_symm_apply, freeEquiv_gAct, e2.apply_symm_apply]
        change e1 (d2 Γ (e2.symm (MonoidAlgebra.single h (1 : ℤ) • x))) =
          MonoidAlgebra.single h (1 : ℤ) • e1 (d2 Γ (e2.symm x))
        rw [hx, d2_gAct, freeEquiv_gAct])
  let d1F : F1 →ₗ[R] F0 :=
    linOfEquiv ((e0.toAddMonoidHom.comp (d1 Γ).toAddMonoidHom).comp e1.symm.toAddMonoidHom)
      (fun h x => by
        have hx : e1.symm (MonoidAlgebra.single h (1 : ℤ) • x) = gAct (ι h) (e1.symm x) := by
          apply e1.injective
          rw [e1.apply_symm_apply, freeEquiv_gAct, e1.apply_symm_apply]
        change e0 (d1 Γ (e1.symm (MonoidAlgebra.single h (1 : ℤ) • x))) =
          MonoidAlgebra.single h (1 : ℤ) • e0 (d1 Γ (e1.symm x))
        rw [hx, d1_gAct, freeEquiv_gAct])
  let augAdd : Chain0 Γ →+ TrivZ m :=
    { toFun := fun c => ⟨aug Γ c⟩
      map_zero' := by simp; rfl
      map_add' := fun a b => congrArg TrivZ.mk (map_add _ a b) }
  let augF : F0 →ₗ[R] TrivZ m :=
    linOfEquiv (augAdd.comp e0.symm.toAddMonoidHom)
      (fun h x => by
        have hx : e0.symm (MonoidAlgebra.single h (1 : ℤ) • x) = gAct (ι h) (e0.symm x) := by
          apply e0.injective
          rw [e0.apply_symm_apply, freeEquiv_gAct, e0.apply_symm_apply]
        change TrivZ.mk (aug Γ (e0.symm (MonoidAlgebra.single h (1 : ℤ) • x))) =
          ⟨cycAugRing m (MonoidAlgebra.single h (1 : ℤ)) * aug Γ (e0.symm x)⟩
        rw [hx, aug_gAct, cycAugRing_single, one_mul])
  have hd2F_inj : Function.Injective d2F := by
    intro a b hab
    have h0 : d2 Γ (e2.symm a - e2.symm b) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact e1.injective hab
    have heq := hker _ h0
    rw [sub_eq_zero] at heq
    exact e2.symm.injective heq
  have haugF_surj : Function.Surjective augF := by
    rintro ⟨n⟩
    rcases aug_surjective Γ n with ⟨c, hc⟩
    exact ⟨e0 c, congrArg TrivZ.mk (by simpa using hc)⟩
  have hex_0 : ∀ x : F0, augF x = 0 ↔ x ∈ LinearMap.range d1F := by
    intro x
    constructor
    · intro h0
      have haug0 : aug Γ (e0.symm x) = 0 := congrArg TrivZ.val h0
      rcases ker_aug_le_range_d1 Γ (e0.symm x) haug0 with ⟨c, hc⟩
      refine ⟨e1 c, ?_⟩
      change e0 (d1 Γ (e1.symm (e1 c))) = x
      rw [e1.symm_apply_apply, hc, e0.apply_symm_apply]
    · rintro ⟨y, rfl⟩
      change TrivZ.mk (aug Γ (e0.symm (e0 (d1 Γ (e1.symm y))))) = ⟨0⟩
      rw [e0.symm_apply_apply, aug_comp_d1]
  have hex_1 : ∀ x : F1, d1F x = 0 ↔ x ∈ LinearMap.range d2F := by
    intro x
    constructor
    · intro h0
      have hd0 : d1 Γ (e1.symm x) = 0 := by
        apply e0.injective
        rw [map_zero]
        exact h0
      rcases ker_d1_le_range_d2 Γ (e1.symm x) hd0 with ⟨z, hz⟩
      refine ⟨e2 z, ?_⟩
      change e1 (d2 Γ (e2.symm (e2 z))) = x
      rw [e2.symm_apply_apply, hz, e1.apply_symm_apply]
    · rintro ⟨z, rfl⟩
      change e0 (d1 Γ (e1.symm (e1 (d2 Γ (e2.symm z))))) = 0
      rw [e1.symm_apply_apply, d1_comp_d2, map_zero]
  exact no_length_two_resolution hm_ge2
    (isProj_finsupp R (Q × (S ⊕ V))) (isProj_finsupp R (Q × Option (Comp Γ)))
    (hasNormDiv_finsupp m (Q × Γ.PosEdge)) (hasNormDiv_finsupp m (Q × Option (Comp Γ)))
    d2F d1F augF hd2F_inj haugF_surj hex_0 hex_1

end SchanuelAndTorsionFree

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M1Algebra
