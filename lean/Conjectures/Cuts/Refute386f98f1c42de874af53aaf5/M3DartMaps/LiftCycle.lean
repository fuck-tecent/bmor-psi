import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps.DartSurgeries

/-!
# Cone Dart Maps, Triangle 2-Chains, and Lifting Cycles in `ker d2`

Provides:
- Signed-letter evaluation lemmas (`evalLetter_invLetter`, `evalWord_invWord`)
- Oriented triangle 2-chain `triChain`, exact boundary `d2_triChain`, and cancellation `triChain_add_rev`
- `ConeDartMap Γ`, its total 2-chain `ConeDartMap.chain`, `g`-invariance on faces, and component restriction
- `lift_ker_d2_to_connected_coneDartMap`: lifts any nonzero `z ∈ ker (d2 Γ)` to a connected `ConeDartMap Γ`
  whose 2-chain is nonzero.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section EvalLemmas

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

lemma evalLetter_invLetter (Γ : LabeledGraph S V) (l : SignedLetter S) :
    evalLetter Γ (invLetter l) = (evalLetter Γ l)⁻¹ := by
  rcases l with ⟨s, b⟩
  cases b <;> simp [evalLetter, invLetter]

lemma evalLetter_mul_inv (Γ : LabeledGraph S V) (l : SignedLetter S) :
    evalLetter Γ l * evalLetter Γ (invLetter l) = 1 := by
  rw [evalLetter_invLetter, mul_inv_cancel]

lemma evalLetter_inv_mul (Γ : LabeledGraph S V) (l : SignedLetter S) :
    evalLetter Γ (invLetter l) * evalLetter Γ l = 1 := by
  rw [evalLetter_invLetter, inv_mul_cancel]

lemma evalWord_cons (Γ : LabeledGraph S V) (l : SignedLetter S) (w : List (SignedLetter S)) :
    evalWord Γ (l :: w) = evalLetter Γ l * evalWord Γ w := by
  have h : l :: w = [l] ++ w := rfl
  rw [h, evalWord_append, evalWord_singleton]

lemma evalWord_invWord (Γ : LabeledGraph S V) (w : List (SignedLetter S)) :
    evalWord Γ (invWord w) = (evalWord Γ w)⁻¹ := by
  induction w with
  | nil => simp
  | cons l w ih =>
    have hinv : invWord (l :: w) = invWord w ++ [invLetter l] := by
      simp [invWord]
    rw [hinv, evalWord_append, evalWord_singleton, ih, evalWord_cons, mul_inv_rev,
      evalLetter_invLetter]

end EvalLemmas

section TriChainAndConeMaps

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Convert a positive edge of `Γ` to its corresponding oriented edge. -/
def posEdgeToOriented {Γ : LabeledGraph S V} (pe : Γ.PosEdge) : OrientedEdge Γ where
  src := pe.src
  letter := (pe.gen, true)
  dst := pe.dst
  hstep := pe.hstep

/-- Convert a positive-letter oriented edge to a `Γ.PosEdge`. -/
def orientedToPosEdge {Γ : LabeledGraph S V} (e : OrientedEdge Γ) (h : e.letter.2 = true) :
    Γ.PosEdge :=
  ⟨(e.src, e.letter.1), by
    have hl : e.letter = (e.letter.1, true) := by
      rcases e with ⟨src, ⟨s, b⟩, dst, hs⟩
      simp only at h
      subst h
      rfl
    have hs := e.hstep
    rw [hl] at hs
    rw [hs]
    rfl⟩

/-- Convert a negative-letter oriented edge (via its reversal) to a `Γ.PosEdge`. -/
def orientedNegToPosEdge {Γ : LabeledGraph S V} (e : OrientedEdge Γ) (h : e.letter.2 = false) :
    Γ.PosEdge :=
  ⟨(e.dst, e.letter.1), by
    have hl : invLetter e.letter = (e.letter.1, true) := by
      rcases e with ⟨src, ⟨s, b⟩, dst, hs⟩
      simp only at h
      subst h
      rfl
    have hs := e.rev.hstep
    change Γ.step e.dst (invLetter e.letter) = some e.src at hs
    rw [hl] at hs
    rw [hs]
    rfl⟩

/-- Oriented triangle 2-chain contributed by a dart at group element `g` traversing `e`. -/
noncomputable def triChain (Γ : LabeledGraph S V) (g : ConeGroup Γ) (e : OrientedEdge Γ) :
    Chain2 Γ :=
  if h : e.letter.2 = true then
    Finsupp.single (g, orientedToPosEdge e h) 1
  else
    Finsupp.single
      (g * (PresentedGroup.of e.letter.1)⁻¹,
        orientedNegToPosEdge e (Bool.eq_false_iff.mpr h)) (-1)

lemma triChain_pos (Γ : LabeledGraph S V) (g : ConeGroup Γ) (pe : Γ.PosEdge) :
    triChain Γ g (posEdgeToOriented pe) = Finsupp.single (g, pe) 1 := by
  unfold triChain
  have htrue : (posEdgeToOriented pe).letter.2 = true := rfl
  simp only [htrue, ↓reduceDIte]
  congr 1

lemma triChain_neg (Γ : LabeledGraph S V) (g : ConeGroup Γ) (pe : Γ.PosEdge) :
    triChain Γ (g * PresentedGroup.of pe.gen) (posEdgeToOriented pe).rev =
      Finsupp.single (g, pe) (-1) := by
  unfold triChain
  have hfalse : (posEdgeToOriented pe).rev.letter.2 = false := by
    simp [posEdgeToOriented, OrientedEdge.rev, invLetter]
  simp only [hfalse, Bool.false_eq_true, ↓reduceDIte]
  have hmul : g * PresentedGroup.of pe.gen * (PresentedGroup.of (posEdgeToOriented pe).rev.letter.1)⁻¹ = g := by
    change g * PresentedGroup.of pe.gen * (PresentedGroup.of pe.gen)⁻¹ = g
    simp
  have hpe : orientedNegToPosEdge (posEdgeToOriented pe).rev hfalse = pe := by
    ext <;> rfl
  rw [hmul, hpe]

lemma triChain_add_rev (Γ : LabeledGraph S V) (g : ConeGroup Γ) (e : OrientedEdge Γ) :
    triChain Γ g e + triChain Γ (g * evalLetter Γ e.letter) e.rev = 0 := by
  rcases e with ⟨src, ⟨s, b⟩, dst, hs⟩
  cases b
  · have hrev_true : ((⟨src, (s, false), dst, hs⟩ : OrientedEdge Γ).rev.letter.2 = true) := by
      simp [OrientedEdge.rev, invLetter]
    unfold triChain
    simp only [Bool.false_eq_true, ↓reduceDIte, hrev_true]
    have hpair :
        (g * (PresentedGroup.of s)⁻¹,
          orientedNegToPosEdge ⟨src, (s, false), dst, hs⟩ rfl) =
        (g * evalLetter Γ (s, false),
          orientedToPosEdge (⟨src, (s, false), dst, hs⟩ : OrientedEdge Γ).rev hrev_true) := by
      ext
      · simp [evalLetter]
      · rfl
      · rfl
    rw [hpair, ← Finsupp.single_add]
    simp
  · have hrev_false : (⟨src, (s, true), dst, hs⟩ : OrientedEdge Γ).rev.letter.2 = false := by
      simp [OrientedEdge.rev, invLetter]
    unfold triChain
    simp only [↓reduceDIte, hrev_false, Bool.false_eq_true]
    have hpair :
        (g * evalLetter Γ (s, true) *
            (PresentedGroup.of (⟨src, (s, true), dst, hs⟩ : OrientedEdge Γ).rev.letter.1)⁻¹,
          orientedNegToPosEdge (⟨src, (s, true), dst, hs⟩ : OrientedEdge Γ).rev hrev_false) =
        (g, orientedToPosEdge ⟨src, (s, true), dst, hs⟩ rfl) := by
      ext
      · simp [evalLetter, OrientedEdge.rev, invLetter]
      · rfl
      · rfl
    rw [hpair, ← Finsupp.single_add]
    simp

/-- Left translation of `Chain2 Γ` by a group element `h : ConeGroup Γ`. -/
noncomputable def shiftChain2 (Γ : LabeledGraph S V) (h : ConeGroup Γ) :
    Chain2 Γ →ₗ[ℤ] Chain2 Γ :=
  Finsupp.lmapDomain ℤ ℤ (fun p : ConeGroup Γ × Γ.PosEdge => (h * p.1, p.2))

lemma shiftChain2_triChain (Γ : LabeledGraph S V) (h g : ConeGroup Γ) (e : OrientedEdge Γ) :
    shiftChain2 Γ h (triChain Γ g e) = triChain Γ (h * g) e := by
  unfold triChain shiftChain2
  split_ifs with hb
  · rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  · rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, mul_assoc]

lemma d2_triChain (Γ : LabeledGraph S V) (g : ConeGroup Γ) (e : OrientedEdge Γ) :
    d2 Γ (triChain Γ g e) =
      (if e.letter.2 then Finsupp.single (g, Sum.inl e.letter.1) (1 : ℤ)
       else Finsupp.single (g * evalLetter Γ e.letter, Sum.inl e.letter.1) (-1))
      + Finsupp.single (g * evalLetter Γ e.letter, Sum.inr e.dst) 1
      - Finsupp.single (g, Sum.inr e.src) 1 := by
  rcases e with ⟨src, ⟨s, b⟩, dst, hs⟩
  cases b
  · unfold triChain d2
    simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
      Finsupp.linearCombination_single, neg_smul, one_smul]
    unfold d2Basis
    have hpe_src : (orientedNegToPosEdge ⟨src, (s, false), dst, hs⟩ rfl).src = dst := rfl
    have hpe_gen : (orientedNegToPosEdge ⟨src, (s, false), dst, hs⟩ rfl).gen = s := rfl
    have hpe_dst : (orientedNegToPosEdge ⟨src, (s, false), dst, hs⟩ rfl).dst = src := by
      have h1 := (orientedNegToPosEdge ⟨src, (s, false), dst, hs⟩ rfl).hstep
      rw [hpe_src, hpe_gen] at h1
      have h2 := Γ.step_symm src (s, false) dst hs
      change Γ.step dst (s, true) = some src at h2
      exact Option.some.inj (h1.symm.trans h2)
    rw [hpe_src, hpe_gen, hpe_dst]
    have heval : evalLetter Γ (s, false) = (PresentedGroup.of s)⁻¹ := by simp [evalLetter]
    rw [heval]
    simp only [inv_mul_cancel_right, Finsupp.single_neg]
    abel
  · unfold triChain d2
    simp only [↓reduceDIte, ↓reduceIte, Finsupp.linearCombination_single, one_smul]
    unfold d2Basis
    have hpe_src : (orientedToPosEdge ⟨src, (s, true), dst, hs⟩ rfl).src = src := rfl
    have hpe_gen : (orientedToPosEdge ⟨src, (s, true), dst, hs⟩ rfl).gen = s := rfl
    have hpe_dst : (orientedToPosEdge ⟨src, (s, true), dst, hs⟩ rfl).dst = dst := by
      have h1 := (orientedToPosEdge ⟨src, (s, true), dst, hs⟩ rfl).hstep
      rw [hpe_src, hpe_gen] at h1
      exact Option.some.inj (h1.symm.trans hs)
    rw [hpe_src, hpe_gen, hpe_dst]
    have heval : evalLetter Γ (s, true) = PresentedGroup.of s := by simp [evalLetter]
    rw [heval]

/-- General oriented cone dart map over `Γ` (not necessarily planar or reduced). -/
structure ConeDartMap {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V) where
  map : DartMap
  edge : map.D → OrientedEdge Γ
  g : map.D → ConeGroup Γ
  follow_σ : ∀ d : map.D, (edge (map.σ d)).src = (edge d).dst
  g_σ : ∀ d : map.D, g (map.σ d) = g d * evalLetter Γ (edge d).letter
  match_α : ∀ d : map.D, (edge (map.α d)).letter = invLetter (edge d).letter
  g_α : ∀ d : map.D, g (map.α d) = g d * evalLetter Γ (edge d).letter

/-- Total 2-chain represented by a cone dart map. -/
noncomputable def ConeDartMap.chain {Γ : LabeledGraph S V} (P : ConeDartMap Γ) : Chain2 Γ :=
  ∑ d : P.map.D, triChain Γ (P.g d) (P.edge d)

lemma ConeDartMap.g_φ {Γ : LabeledGraph S V} (P : ConeDartMap Γ) (d : P.map.D) :
    P.g (P.map.φ d) = P.g d := by
  change P.g (P.map.α (P.map.σ⁻¹ d)) = P.g d
  rw [P.g_α (P.map.σ⁻¹ d), ← P.g_σ (P.map.σ⁻¹ d)]
  simp

lemma ConeDartMap.g_sameFace {Γ : LabeledGraph S V} (P : ConeDartMap Γ)
    {d₁ d₂ : P.map.D} (h : P.map.SameFace d₁ d₂) : P.g d₁ = P.g d₂ := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, P.g_φ, ih]

/-- Restrict a `ConeDartMap` to a single connected component `K`. -/
noncomputable def ConeDartMap.restrictComp {Γ : LabeledGraph S V}
    (P : ConeDartMap Γ) (K : Quot P.map.SameComp) : ConeDartMap Γ where
  map := M3DartMaps.restrictComp P.map K
  edge d := P.edge d.1
  g d := P.g d.1
  follow_σ d := P.follow_σ d.1
  g_σ d := P.g_σ d.1
  match_α d := P.match_α d.1
  g_α d := P.g_α d.1

lemma ConeDartMap.sum_restrictComp_chain {Γ : LabeledGraph S V}
    (P : ConeDartMap Γ) [Fintype (Quot P.map.SameComp)] :
    ∑ K : Quot P.map.SameComp, (P.restrictComp K).chain = P.chain := by
  change ∑ K : Quot P.map.SameComp,
      ∑ d : (M3DartMaps.restrictComp P.map K).D, triChain Γ (P.g d.1) (P.edge d.1) =
    ∑ d : P.map.D, triChain Γ (P.g d) (P.edge d)
  let heq : (Σ K : Quot P.map.SameComp, (M3DartMaps.restrictComp P.map K).D) ≃ P.map.D :=
    { toFun := fun p => p.2.1
      invFun := fun d => ⟨Quot.mk P.map.SameComp (P.map.src d), ⟨d, rfl⟩⟩
      left_inv := fun ⟨K, ⟨d, hd⟩⟩ => by subst hd; rfl
      right_inv := fun _ => rfl }
  have hsig : ∑ p : (Σ K : Quot P.map.SameComp, (M3DartMaps.restrictComp P.map K).D),
      triChain Γ (P.g p.2.1) (P.edge p.2.1) =
      ∑ K : Quot P.map.SameComp,
        ∑ d : (M3DartMaps.restrictComp P.map K).D, triChain Γ (P.g d.1) (P.edge d.1) :=
    Fintype.sum_sigma _
  rw [← hsig]
  exact Fintype.sum_equiv heq _ _ (fun _ => rfl)

lemma exists_connected_coneDartMap_nonzero {Γ : LabeledGraph S V}
    (P : ConeDartMap Γ) (hz : P.chain ≠ 0) :
    ∃ P' : ConeDartMap Γ, P'.map.numComponents = 1 ∧ P'.chain ≠ 0 := by
  classical
  have : Finite (Quot P.map.SameComp) := Finite.of_surjective _ Quot.mk_surjective
  have := Fintype.ofFinite (Quot P.map.SameComp)
  have hsum := P.sum_restrictComp_chain
  have hex : ∃ K : Quot P.map.SameComp, (P.restrictComp K).chain ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    rw [← hsum]
    exact Finset.sum_eq_zero (fun K _ => hall K)
  rcases hex with ⟨K, hK⟩
  exact ⟨P.restrictComp K, restrictComp_numComponents P.map K, hK⟩

end TriChainAndConeMaps

section FiberBijection

/-- Construct a permutation `π` sending `f₁`-fibers to `f₂`-fibers when all fiber sizes match. -/
noncomputable def permOfFiberCardEq {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f₁ f₂ : α → β)
    (hcard : ∀ b : β,
      (Finset.univ.filter (fun a : α => f₁ a = b)).card =
        (Finset.univ.filter (fun a : α => f₂ a = b)).card) :
    { π : Equiv.Perm α // ∀ a : α, f₂ (π a) = f₁ a } := by
  let e : ∀ b : β, { a : α // f₁ a = b } ≃ { a : α // f₂ a = b } := fun b =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hcard b)
  refine ⟨{
    toFun := fun a => (e (f₁ a) ⟨a, rfl⟩).1
    invFun := fun a => ((e (f₂ a)).symm ⟨a, rfl⟩).1
    left_inv := fun a => by
      have h2 : f₂ (e (f₁ a) ⟨a, rfl⟩).1 = f₁ a := (e (f₁ a) ⟨a, rfl⟩).2
      have haux : ∀ (b : β) (hb : f₂ (e (f₁ a) ⟨a, rfl⟩).1 = b),
          ((e b).symm ⟨(e (f₁ a) ⟨a, rfl⟩).1, hb⟩).1 = a := by
        intro b hb
        have hbf : b = f₁ a := hb.symm.trans h2
        subst hbf
        have hsub : (⟨(e (f₁ a) ⟨a, rfl⟩).1, hb⟩ : { x : α // f₂ x = f₁ a }) = e (f₁ a) ⟨a, rfl⟩ := rfl
        rw [hsub, Equiv.symm_apply_apply]
      exact haux _ rfl
    right_inv := fun a => by
      have h1 : f₁ ((e (f₂ a)).symm ⟨a, rfl⟩).1 = f₂ a := ((e (f₂ a)).symm ⟨a, rfl⟩).2
      have haux : ∀ (b : β) (hb : f₁ ((e (f₂ a)).symm ⟨a, rfl⟩).1 = b),
          (e b ⟨((e (f₂ a)).symm ⟨a, rfl⟩).1, hb⟩).1 = a := by
        intro b hb
        have hbf : b = f₂ a := hb.symm.trans h1
        subst hbf
        have hsub : (⟨((e (f₂ a)).symm ⟨a, rfl⟩).1, hb⟩ : { x : α // f₁ x = f₂ a }) =
            (e (f₂ a)).symm ⟨a, rfl⟩ := rfl
        rw [hsub, Equiv.apply_symm_apply]
      exact haux _ rfl }, ?_⟩
  intro a
  exact (e (f₁ a) ⟨a, rfl⟩).2

/-- Construct a bijection between two finite types preserving fiber labels when all fiber sizes match. -/
noncomputable def equivOfFiberCardEq {α₁ α₂ β : Type*}
    [Fintype α₁] [Fintype α₂] [DecidableEq β]
    (f₁ : α₁ → β) (f₂ : α₂ → β)
    (hcard : ∀ b : β,
      (Finset.univ.filter (fun a : α₁ => f₁ a = b)).card =
        (Finset.univ.filter (fun a : α₂ => f₂ a = b)).card) :
    { e : α₁ ≃ α₂ // ∀ a : α₁, f₂ (e a) = f₁ a } := by
  let eb : ∀ b : β, { a : α₁ // f₁ a = b } ≃ { a : α₂ // f₂ a = b } := fun b =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hcard b)
  refine ⟨{
    toFun := fun a => (eb (f₁ a) ⟨a, rfl⟩).1
    invFun := fun a => ((eb (f₂ a)).symm ⟨a, rfl⟩).1
    left_inv := fun a => by
      have h2 : f₂ (eb (f₁ a) ⟨a, rfl⟩).1 = f₁ a := (eb (f₁ a) ⟨a, rfl⟩).2
      have haux : ∀ (b : β) (hb : f₂ (eb (f₁ a) ⟨a, rfl⟩).1 = b),
          ((eb b).symm ⟨(eb (f₁ a) ⟨a, rfl⟩).1, hb⟩).1 = a := by
        intro b hb
        have hbf : b = f₁ a := hb.symm.trans h2
        subst hbf
        have hsub : (⟨(eb (f₁ a) ⟨a, rfl⟩).1, hb⟩ : { x : α₂ // f₂ x = f₁ a }) =
            eb (f₁ a) ⟨a, rfl⟩ := rfl
        rw [hsub, Equiv.symm_apply_apply]
      exact haux _ rfl
    right_inv := fun a => by
      have h1 : f₁ ((eb (f₂ a)).symm ⟨a, rfl⟩).1 = f₂ a := ((eb (f₂ a)).symm ⟨a, rfl⟩).2
      have haux : ∀ (b : β) (hb : f₁ ((eb (f₂ a)).symm ⟨a, rfl⟩).1 = b),
          (eb b ⟨((eb (f₂ a)).symm ⟨a, rfl⟩).1, hb⟩).1 = a := by
        intro b hb
        have hbf : b = f₂ a := hb.symm.trans h1
        subst hbf
        have hsub : (⟨((eb (f₂ a)).symm ⟨a, rfl⟩).1, hb⟩ : { x : α₁ // f₁ x = f₂ a }) =
            (eb (f₂ a)).symm ⟨a, rfl⟩ := rfl
        rw [hsub, Equiv.apply_symm_apply]
      exact haux _ rfl }, ?_⟩
  intro a
  exact (eb (f₁ a) ⟨a, rfl⟩).2

end FiberBijection

section LiftKerD2

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Lift any 2-cycle `z ∈ ker (d2 Γ)` to a `ConeDartMap Γ` whose total 2-chain equals `z`. -/
theorem lift_ker_d2_to_coneDartMap (Γ : LabeledGraph S V) (z : Chain2 Γ) (hd2 : d2 Γ z = 0) :
    ∃ P : ConeDartMap Γ, P.chain = z := by
  classical
  let D : Type := Σ p : z.support, Fin (z p.1).natAbs
  let edge0 : D → OrientedEdge Γ := fun d =>
    if 0 < z d.1.1 then posEdgeToOriented d.1.1.2
    else (posEdgeToOriented d.1.1.2).rev
  let g0 : D → ConeGroup Γ := fun d =>
    if 0 < z d.1.1 then d.1.1.1
    else d.1.1.1 * PresentedGroup.of d.1.1.2.gen
  have hsum_tri : ∑ d : D, triChain Γ (g0 d) (edge0 d) = z := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ p : z.support,
        ∑ _i : Fin (z p.1).natAbs, triChain Γ (g0 ⟨p, _i⟩) (edge0 ⟨p, _i⟩) =
          Finsupp.single p.1 (z p.1) := by
      intro p
      have hne : z p.1 ≠ 0 := Finsupp.mem_support_iff.mp p.2
      by_cases hpos : 0 < z p.1
      · have hconst : ∀ i : Fin (z p.1).natAbs,
            triChain Γ (g0 ⟨p, i⟩) (edge0 ⟨p, i⟩) = Finsupp.single p.1 1 := fun i => by
          simp only [g0, edge0, hpos, ↓reduceIte]
          exact triChain_pos Γ p.1.1 p.1.2
        rw [Finset.sum_congr rfl (fun i _ => hconst i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Finsupp.smul_single]
        congr 1
        simp only [nsmul_eq_mul, mul_one]
        omega
      · have hneg : z p.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
        have hconst : ∀ i : Fin (z p.1).natAbs,
            triChain Γ (g0 ⟨p, i⟩) (edge0 ⟨p, i⟩) = Finsupp.single p.1 (-1) := fun i => by
          simp only [g0, edge0, hpos, ↓reduceIte]
          exact triChain_neg Γ p.1.1 p.1.2
        rw [Finset.sum_congr rfl (fun i _ => hconst i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Finsupp.smul_single]
        congr 1
        simp only [nsmul_eq_mul, mul_neg, mul_one]
        omega
    rw [Finset.sum_congr rfl (fun p _ => hinner p)]
    have hfin : ∑ p : z.support, Finsupp.single p.1 (z p.1) =
        ∑ p ∈ z.support, Finsupp.single p (z p) :=
      Finset.sum_coe_sort z.support (fun p => Finsupp.single p (z p))
    rw [hfin]
    exact Finsupp.sum_single z
  have hd2_sum : ∑ d : D, d2 Γ (triChain Γ (g0 d) (edge0 d)) = 0 := by
    rw [← map_sum, hsum_tri, hd2]
  let startNode : D → ConeGroup Γ × V := fun d => (g0 d, (edge0 d).src)
  let endNode : D → ConeGroup Γ × V := fun d => (g0 d * evalLetter Γ (edge0 d).letter, (edge0 d).dst)
  have hσ_card : ∀ node : ConeGroup Γ × V,
      (Finset.univ.filter (fun d : D => endNode d = node)).card =
        (Finset.univ.filter (fun d : D => startNode d = node)).card := by
    intro node
    have heval0 : (∑ d : D, d2 Γ (triChain Γ (g0 d) (edge0 d))) (node.1, Sum.inr node.2) = 0 := by
      rw [hd2_sum]; rfl
    have hsum_app : (∑ d : D, d2 Γ (triChain Γ (g0 d) (edge0 d))) (node.1, Sum.inr node.2) =
        ∑ d : D, (d2 Γ (triChain Γ (g0 d) (edge0 d))) (node.1, Sum.inr node.2) :=
      map_sum (Finsupp.applyAddHom (node.1, Sum.inr node.2)) _ _
    rw [hsum_app] at heval0
    have hterm : ∀ d : D,
        (d2 Γ (triChain Γ (g0 d) (edge0 d))) (node.1, Sum.inr node.2) =
          (if endNode d = node then (1 : ℤ) else 0) -
            (if startNode d = node then (1 : ℤ) else 0) := by
      intro d
      rw [d2_triChain]
      simp only [Finsupp.sub_apply, Finsupp.add_apply]
      have hpet : (if (edge0 d).letter.2 then Finsupp.single (g0 d, Sum.inl (edge0 d).letter.1) (1 : ℤ)
          else Finsupp.single (g0 d * evalLetter Γ (edge0 d).letter, Sum.inl (edge0 d).letter.1) (-1))
          (node.1, (Sum.inr node.2 : S ⊕ V)) = 0 := by
        split_ifs <;> simp
      rw [hpet, zero_add]
      have h1 : Finsupp.single (g0 d * evalLetter Γ (edge0 d).letter, (Sum.inr (edge0 d).dst : S ⊕ V)) (1 : ℤ)
          (node.1, (Sum.inr node.2 : S ⊕ V)) = if endNode d = node then 1 else 0 := by
        rw [Finsupp.single_apply]
        have hiff : (g0 d * evalLetter Γ (edge0 d).letter, (Sum.inr (edge0 d).dst : S ⊕ V)) =
            (node.1, Sum.inr node.2) ↔ endNode d = node := by
          simp [endNode, Prod.ext_iff]
        by_cases hc : endNode d = node
        · simp [hiff.mpr hc, hc]
        · simp [mt hiff.mp hc, hc]
      have h2 : Finsupp.single (g0 d, (Sum.inr (edge0 d).src : S ⊕ V)) (1 : ℤ)
          (node.1, (Sum.inr node.2 : S ⊕ V)) = if startNode d = node then 1 else 0 := by
        rw [Finsupp.single_apply]
        have hiff : (g0 d, (Sum.inr (edge0 d).src : S ⊕ V)) =
            (node.1, Sum.inr node.2) ↔ startNode d = node := by
          simp [startNode, Prod.ext_iff]
        by_cases hc : startNode d = node
        · simp [hiff.mpr hc, hc]
        · simp [mt hiff.mp hc, hc]
      rw [h1, h2]
    rw [Finset.sum_congr rfl (fun d _ => hterm d), Finset.sum_sub_distrib] at heval0
    have hs1 : ∑ d : D, (if endNode d = node then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun d : D => endNode d = node)).card : ℤ) := by
      simp [Finset.sum_boole]
    have hs2 : ∑ d : D, (if startNode d = node then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun d : D => startNode d = node)).card : ℤ) := by
      simp [Finset.sum_boole]
    rw [hs1, hs2] at heval0
    omega
  rcases permOfFiberCardEq endNode startNode hσ_card with ⟨σ, hσ⟩
  let Dpos := { d : D // (edge0 d).letter.2 = true }
  let Dneg := { d : D // (edge0 d).letter.2 = false }
  let petalPos : Dpos → ConeGroup Γ × S := fun d => (g0 d.1, (edge0 d.1).letter.1)
  let petalNeg : Dneg → ConeGroup Γ × S := fun d =>
    (g0 d.1 * evalLetter Γ (edge0 d.1).letter, (edge0 d.1).letter.1)
  have hα_card : ∀ pnode : ConeGroup Γ × S,
      (Finset.univ.filter (fun d : Dpos => petalPos d = pnode)).card =
        (Finset.univ.filter (fun d : Dneg => petalNeg d = pnode)).card := by
    intro pnode
    have heval0 : (∑ d : D, d2 Γ (triChain Γ (g0 d) (edge0 d))) (pnode.1, Sum.inl pnode.2) = 0 := by
      rw [hd2_sum]; rfl
    have hsum_app : (∑ d : D, d2 Γ (triChain Γ (g0 d) (edge0 d))) (pnode.1, Sum.inl pnode.2) =
        ∑ d : D, (d2 Γ (triChain Γ (g0 d) (edge0 d))) (pnode.1, Sum.inl pnode.2) :=
      map_sum (Finsupp.applyAddHom (pnode.1, Sum.inl pnode.2)) _ _
    rw [hsum_app] at heval0
    have hterm : ∀ d : D,
        (d2 Γ (triChain Γ (g0 d) (edge0 d))) (pnode.1, Sum.inl pnode.2) =
          (if (edge0 d).letter.2 = true ∧ (g0 d, (edge0 d).letter.1) = pnode then (1 : ℤ) else 0) -
          (if (edge0 d).letter.2 = false ∧
            (g0 d * evalLetter Γ (edge0 d).letter, (edge0 d).letter.1) = pnode then (1 : ℤ) else 0) := by
      intro d
      rw [d2_triChain]
      simp only [Finsupp.sub_apply, Finsupp.add_apply]
      have hc1 : Finsupp.single (g0 d * evalLetter Γ (edge0 d).letter, (Sum.inr (edge0 d).dst : S ⊕ V)) (1 : ℤ)
          (pnode.1, (Sum.inl pnode.2 : S ⊕ V)) = 0 := by simp
      have hc2 : Finsupp.single (g0 d, (Sum.inr (edge0 d).src : S ⊕ V)) (1 : ℤ)
          (pnode.1, (Sum.inl pnode.2 : S ⊕ V)) = 0 := by simp
      rw [hc1, hc2, add_zero, sub_zero]
      cases hb : (edge0 d).letter.2
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, zero_sub,
          Finsupp.single_apply]
        have hiff : (g0 d * evalLetter Γ (edge0 d).letter, (Sum.inl (edge0 d).letter.1 : S ⊕ V)) =
            (pnode.1, Sum.inl pnode.2) ↔
            (g0 d * evalLetter Γ (edge0 d).letter, (edge0 d).letter.1) = pnode := by
          simp [Prod.ext_iff]
        by_cases hc : (g0 d * evalLetter Γ (edge0 d).letter, (edge0 d).letter.1) = pnode
        · simp [hiff.mpr hc, hc]
        · simp [mt hiff.mp hc, hc]
      · simp only [↓reduceIte, true_and, Bool.true_eq_false, false_and, sub_zero,
          Finsupp.single_apply]
        have hiff : (g0 d, (Sum.inl (edge0 d).letter.1 : S ⊕ V)) =
            (pnode.1, Sum.inl pnode.2) ↔
            (g0 d, (edge0 d).letter.1) = pnode := by
          simp [Prod.ext_iff]
        by_cases hc : (g0 d, (edge0 d).letter.1) = pnode
        · simp [hiff.mpr hc, hc]
        · simp [mt hiff.mp hc, hc]
    rw [Finset.sum_congr rfl (fun d _ => hterm d), Finset.sum_sub_distrib] at heval0
    have hs1 : ∑ d : D,
        (if (edge0 d).letter.2 = true ∧ (g0 d, (edge0 d).letter.1) = pnode then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun d : Dpos => petalPos d = pnode)).card : ℤ) := by
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun d hd => ⟨d, (Finset.mem_filter.mp hd).2.1⟩) ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact hd.2
      · intro d1 _ d2 _ h; exact congrArg Subtype.val h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x.2, hx⟩⟩, Subtype.eta x _⟩
    have hs2 : ∑ d : D,
        (if (edge0 d).letter.2 = false ∧
          (g0 d * evalLetter Γ (edge0 d).letter, (edge0 d).letter.1) = pnode then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun d : Dneg => petalNeg d = pnode)).card : ℤ) := by
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun d hd => ⟨d, (Finset.mem_filter.mp hd).2.1⟩) ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact hd.2
      · intro d1 _ d2 _ h; exact congrArg Subtype.val h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x.2, hx⟩⟩, Subtype.eta x _⟩
    rw [hs1, hs2] at heval0
    omega
  rcases equivOfFiberCardEq petalPos petalNeg hα_card with ⟨epn, hepn⟩
  let αFun : D → D := fun d =>
    if h : (edge0 d).letter.2 = true then (epn ⟨d, h⟩).1
    else (epn.symm ⟨d, Bool.eq_false_iff.mpr h⟩).1
  have hα_invol : ∀ d : D, αFun (αFun d) = d := by
    intro d
    by_cases h : (edge0 d).letter.2 = true
    · have h1 : αFun d = (epn ⟨d, h⟩).1 := by simp [αFun, h]
      have h2 : (edge0 (epn ⟨d, h⟩).1).letter.2 = false := (epn ⟨d, h⟩).2
      rw [h1]
      simp only [αFun, h2, Bool.false_eq_true, ↓reduceDIte]
      have hsub : (⟨(epn ⟨d, h⟩).1, h2⟩ : Dneg) = epn ⟨d, h⟩ := rfl
      rw [hsub, Equiv.symm_apply_apply]
    · have hfalse : (edge0 d).letter.2 = false := Bool.eq_false_iff.mpr h
      have h1 : αFun d = (epn.symm ⟨d, hfalse⟩).1 := by
        simp only [αFun, hfalse, Bool.false_eq_true, ↓reduceDIte]
      have h2 : (edge0 (epn.symm ⟨d, hfalse⟩).1).letter.2 = true :=
        (epn.symm ⟨d, hfalse⟩).2
      rw [h1]
      simp only [αFun, h2, ↓reduceDIte]
      have hsub : (⟨(epn.symm ⟨d, hfalse⟩).1, h2⟩ : Dpos) =
          epn.symm ⟨d, hfalse⟩ := rfl
      rw [hsub, Equiv.apply_symm_apply]
  let α : Equiv.Perm D :=
    { toFun := αFun
      invFun := αFun
      left_inv := hα_invol
      right_inv := hα_invol }
  have hα_ne_self : ∀ d : D, α d ≠ d := by
    intro d hEq
    change αFun d = d at hEq
    by_cases h : (edge0 d).letter.2 = true
    · simp only [αFun, h, ↓reduceDIte] at hEq
      have h2 : (edge0 (epn ⟨d, h⟩).1).letter.2 = false := (epn ⟨d, h⟩).2
      rw [hEq, h] at h2
      cases h2
    · have hfalse : (edge0 d).letter.2 = false := Bool.eq_false_iff.mpr h
      simp only [αFun, hfalse, Bool.false_eq_true, ↓reduceDIte] at hEq
      have h2 : (edge0 (epn.symm ⟨d, hfalse⟩).1).letter.2 = true :=
        (epn.symm ⟨d, hfalse⟩).2
      rw [hEq] at h2
      exact h h2
  have hmatch_α : ∀ d : D, (edge0 (α d)).letter = invLetter (edge0 d).letter := by
    intro d
    change (edge0 (αFun d)).letter = invLetter (edge0 d).letter
    by_cases h : (edge0 d).letter.2 = true
    · simp only [αFun, h, ↓reduceDIte]
      have hp := hepn ⟨d, h⟩
      have h1 : (edge0 (epn ⟨d, h⟩).1).letter.1 = (edge0 d).letter.1 := congrArg Prod.snd hp
      have h2 : (edge0 (epn ⟨d, h⟩).1).letter.2 = false := (epn ⟨d, h⟩).2
      ext
      · exact h1
      · simp [invLetter, h, h2]
    · have hfalse : (edge0 d).letter.2 = false := Bool.eq_false_iff.mpr h
      simp only [αFun, hfalse, Bool.false_eq_true, ↓reduceDIte]
      let x := epn.symm ⟨d, hfalse⟩
      have hp := hepn x
      have hfx : epn x = ⟨d, hfalse⟩ := Equiv.apply_symm_apply epn _
      rw [hfx] at hp
      have h1 : (edge0 x.1).letter.1 = (edge0 d).letter.1 := (congrArg Prod.snd hp).symm
      have h2 : (edge0 x.1).letter.2 = true := x.2
      ext
      · exact h1
      · simp only [invLetter, hfalse, Bool.not_false]
        exact h2
  have hg_α : ∀ d : D, g0 (α d) = g0 d * evalLetter Γ (edge0 d).letter := by
    intro d
    change g0 (αFun d) = g0 d * evalLetter Γ (edge0 d).letter
    by_cases h : (edge0 d).letter.2 = true
    · simp only [αFun, h, ↓reduceDIte]
      have hp := congrArg Prod.fst (hepn ⟨d, h⟩)
      change g0 (epn ⟨d, h⟩).1 * evalLetter Γ (edge0 (epn ⟨d, h⟩).1).letter = g0 d at hp
      have hlet : (edge0 (epn ⟨d, h⟩).1).letter = invLetter (edge0 d).letter := by
        have h1 := hmatch_α d
        simpa [α, αFun, h] using h1
      rw [hlet, evalLetter_invLetter] at hp
      exact eq_mul_of_mul_inv_eq hp
    · have hfalse : (edge0 d).letter.2 = false := Bool.eq_false_iff.mpr h
      simp only [αFun, hfalse, Bool.false_eq_true, ↓reduceDIte]
      let x := epn.symm ⟨d, hfalse⟩
      have hp := congrArg Prod.fst (hepn x)
      have hfx : epn x = ⟨d, hfalse⟩ := Equiv.apply_symm_apply epn _
      rw [hfx] at hp
      exact hp.symm
  have : Finite (Quot (SameOrbit σ)) := Finite.of_surjective _ Quot.mk_surjective
  let M : DartMap :=
    { V := Quot (SameOrbit σ)
      finV := Fintype.ofFinite _
      decV := Classical.decEq _
      D := D
      finD := inferInstance
      decD := inferInstance
      src := Quot.mk (SameOrbit σ)
      α := α
      σ := σ
      α_invol := hα_invol
      α_ne_self := hα_ne_self
      src_σ := fun d => Quot.sound (sameOrbit_symm ⟨1, by simp⟩)
      σ_trans := fun d₁ d₂ h => quot_mk_eq_iff_sameOrbit.mp h }
  refine ⟨{
    map := M
    edge := edge0
    g := g0
    follow_σ := fun d => congrArg Prod.snd (hσ d)
    g_σ := fun d => congrArg Prod.fst (hσ d)
    match_α := hmatch_α
    g_α := hg_α }, hsum_tri⟩

/-- Lift any nonzero 2-cycle `z ∈ ker (d2 Γ)` to a connected `ConeDartMap Γ` with nonzero 2-chain. -/
theorem lift_ker_d2_to_connected_coneDartMap (Γ : LabeledGraph S V)
    (z : Chain2 Γ) (hd2 : d2 Γ z = 0) (hz : z ≠ 0) :
    ∃ P : ConeDartMap Γ, P.map.numComponents = 1 ∧ P.chain ≠ 0 := by
  rcases lift_ker_d2_to_coneDartMap Γ z hd2 with ⟨P, hPz⟩
  exact exists_connected_coneDartMap_nonzero P (hPz.symm ▸ hz)

end LiftKerD2

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps
