import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Shifts
import Conjectures.Goldbach.Ogp00ElliottAll.Trace19

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MWalksClosedWalkNormalization

open scoped Classical

noncomputable def scalarWalkProduct (h : G) (weight : SignedStep → G → ℝ)
    (n : G) : List SignedStep → ℝ
  | [] => 1
  | a :: w => weight a n * scalarWalkProduct h weight (n + a.displacement h) w

lemma scalarWalkProduct_mul (h : G) (a b : SignedStep → G → ℝ)
    (n : G) (w : List SignedStep) :
    scalarWalkProduct h (fun t x => a t x * b t x) n w =
      scalarWalkProduct h a n w * scalarWalkProduct h b n w := by
  induction w generalizing n with
  | nil => simp [scalarWalkProduct]
  | cons t w ih => simp only [scalarWalkProduct, ih]; ring

lemma scalarWalkProduct_congr (h : G) {a b : SignedStep → G → ℝ}
    (hab : ∀ t x, a t x = b t x) (n : G) (w : List SignedStep) :
    scalarWalkProduct h a n w = scalarWalkProduct h b n w := by
  have he : a = b := funext (fun t => funext (hab t))
  rw [he]

theorem scalarWalkProduct_normalize (h : G) (a : SignedStep → G → ℝ)
    (g : G → ℝ) (hg : ∀ n, g n ≠ 0) (n : G) (w : List SignedStep) :
    scalarWalkProduct h (fun t x => a t x / (g x * g (x + t.displacement h))) n w =
      scalarWalkProduct h (fun t x => a t x / (g x) ^ 2) n w *
        g n / g (n + wordDisplacement h w) := by
  induction w generalizing n with
  | nil => simp [scalarWalkProduct, hg]
  | cons t w ih =>
      rw [scalarWalkProduct, ih, scalarWalkProduct, wordDisplacement_cons]
      rw [← add_assoc]
      field_simp [hg n, hg (n + t.displacement h),
        hg (n + t.displacement h + wordDisplacement h w)]

theorem scalarWalkProduct_closed_normalize (h : G) (a : SignedStep → G → ℝ)
    (g : G → ℝ) (hg : ∀ n, g n ≠ 0) (n : G) (w : List SignedStep)
    (hclosed : wordDisplacement h w = 0) :
    scalarWalkProduct h (fun t x => a t x / (g x * g (x + t.displacement h))) n w =
      scalarWalkProduct h (fun t x => a t x / (g x) ^ 2) n w := by
  rw [scalarWalkProduct_normalize h a g hg, hclosed, add_zero, mul_div_cancel_right₀ _ (hg n)]

theorem signedIntegerWeight_closed_normalize (Q : Finset G) (u : G → ℝ)
    (eligible : SignedStep → G → Prop) (g : G → ℝ) (center : SignedStep → G → ℝ) (L K : ℝ)
    (extra : SignedStep → G → Prop) (h : G) (n : G) (w : List SignedStep)
    (hg : ∀ n, g n ≠ 0)
    (hperiod : ∀ t, ∀ q ∈ Q, ∀ z, center t (z + (h * q * t.tuple : G)) = center t z)
    (hclosed : wordDisplacement h w = 0) :
    scalarWalkProduct h (fun t x =>
      signedIntegerWeight Q u (eligible t) g (center t) L K (extra t) h t x) n w =
      scalarWalkProduct h (fun t x =>
        if t.padding ∈ Q ∧ eligible t t.padding ∧ (t.padding : G) ∣ x ∧
          integerEdgeKeep Q u (eligible t) g L K (extra t) x ∧
          integerEdgeKeep Q u (eligible t) g L K (extra t) (x + t.displacement h)
        then L * u t.padding * center t x / (g x) ^ 2 else 0) n w := by
  let a : SignedStep → G → ℝ := fun t x =>
    if t.padding ∈ Q ∧ eligible t t.padding ∧ (t.padding : G) ∣ x ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) x ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) (x + t.displacement h)
    then L * u t.padding * center t x else 0
  calc
    _ = scalarWalkProduct h (fun t x => a t x / (g x * g (x + t.displacement h))) n w := by
      apply scalarWalkProduct_congr
      intro t x
      rw [signedIntegerWeight_departure Q u (eligible t) g (center t) L K (extra t) h t x
        (hperiod t)]
      dsimp only [a]
      split_ifs <;> simp
    _ = scalarWalkProduct h (fun t x => a t x / (g x) ^ 2) n w :=
      scalarWalkProduct_closed_normalize h a g hg n w hclosed
    _ = _ := by
      apply scalarWalkProduct_congr
      intro t x
      dsimp only [a]
      split_ifs <;> simp

end MWalksClosedWalkNormalization

section MWalksClosedPathProduct

lemma scalarWalkProduct_append (h : G) (weight : SignedStep → G → ℝ)
    (n : G) (u v : List SignedStep) :
    scalarWalkProduct h weight n (u ++ v) =
      scalarWalkProduct h weight n u *
        scalarWalkProduct h weight (n + wordDisplacement h u) v := by
  induction u generalizing n with
  | nil => simp [scalarWalkProduct]
  | cons t u ih =>
      simp only [List.cons_append, scalarWalkProduct, ih, wordDisplacement_cons]
      rw [← add_assoc]
      ring

lemma scalarWalkProduct_reverse (h : G) (weight : SignedStep → G → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (n : G) (w : List SignedStep) :
    scalarWalkProduct h weight (n + wordDisplacement h w) (reverseWord w) =
      scalarWalkProduct h weight n w := by
  induction w generalizing n with
  | nil => simp [scalarWalkProduct]
  | cons t w ih =>
      rw [wordDisplacement_cons, reverseWord_cons, scalarWalkProduct_append]
      rw [show n + (t.displacement h + wordDisplacement h w) =
        (n + t.displacement h) + wordDisplacement h w by ring, ih]
      rw [wordDisplacement_reverseWord]
      have he : n + t.displacement h + wordDisplacement h w + -wordDisplacement h w =
          n + t.displacement h := by ring
      rw [he]
      simp only [scalarWalkProduct, hflip, mul_one]
      ring

theorem scalarWalkProduct_closed_pair (h : G) (weight : SignedStep → G → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (n : G) (u v : List SignedStep)
    (hend : wordDisplacement h u = wordDisplacement h v) :
    scalarWalkProduct h weight n u * scalarWalkProduct h weight n v =
      scalarWalkProduct h weight n (u ++ reverseWord v) := by
  rw [scalarWalkProduct_append, hend, scalarWalkProduct_reverse h weight hflip]

theorem signedIntegerWeight_closed_pair (Q : Finset G) (u : G → ℝ)
    (eligible : G → G → Prop) (g : G → ℝ) (center : G → G → ℝ) (L K : ℝ)
    (extra : G → G → Prop) (h : G) (n : G) (v w : List SignedStep)
    (hend : wordDisplacement h v = wordDisplacement h w) :
    scalarWalkProduct h (fun t => signedIntegerWeight Q u (eligible t.tuple) g
        (center t.tuple) L K (extra t.tuple) h t) n v *
      scalarWalkProduct h (fun t => signedIntegerWeight Q u (eligible t.tuple) g
        (center t.tuple) L K (extra t.tuple) h t) n w =
      scalarWalkProduct h (fun t => signedIntegerWeight Q u (eligible t.tuple) g
        (center t.tuple) L K (extra t.tuple) h t)
        n (v ++ reverseWord w) :=
  scalarWalkProduct_closed_pair h _
    (fun t x => signedIntegerWeight_flip Q u (eligible t.tuple) g (center t.tuple)
      L K (extra t.tuple) h t x) n v w hend

end MWalksClosedPathProduct

section MBoundsIntegerPathProduct

open scoped Classical

variable {D V : Type*}

noncomputable def integerStepMask (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (h : G) (gate : D → G → G → Prop)
    (e : D × (Q × Bool)) (x : D × G) : ℝ :=
  if x.1 ≠ e.1 ∧ gate e.1 x.2 (integerShiftNext Q tuple h e x).2 ∧
    integerShiftNext Q tuple h e x ∈ Set.range embed then 1 else 0

noncomputable def integerPathMask (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (h : G) (gate : D → G → G → Prop) :
    {k : ℕ} → D × G → (Fin k → D × (Q × Bool)) → ℝ
  | 0, _, _ => 1
  | _k + 1, x, w =>
      integerStepMask embed Q tuple h gate (w 0) x *
        integerPathMask embed Q tuple h gate (integerShiftNext Q tuple h (w 0) x) (Fin.tail w)

lemma integerPathMask_zero_or_one (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (h : G) (gate : D → G → G → Prop)
    {k : ℕ} (x : D × G) (w : Fin k → D × (Q × Bool)) :
    integerPathMask embed Q tuple h gate x w = 0 ∨
      integerPathMask embed Q tuple h gate x w = 1 := by
  induction k generalizing x with
  | zero => exact Or.inr rfl
  | succ k ih =>
      simp only [integerPathMask, integerStepMask]
      split_ifs
      · simpa only [one_mul] using ih (integerShiftNext Q tuple h (w 0) x) (Fin.tail w)
      · exact Or.inl (zero_mul _)

variable [Fintype V] [DecidableEq D]

lemma retained_integerShiftWeight_eq_mask (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (u : G → ℝ) (eligible : D → G → Prop)
    (g : G → ℝ) (center : D → G → ℝ) (L K : ℝ) (extra : D → G → Prop)
    (h : G) (gate : D → G → G → Prop) (e : D × (Q × Bool)) (x : D × G) :
    retainedShiftWeight embed (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u eligible g center L K extra h gate) e x =
    integerStepMask embed Q tuple h gate e x *
      signedIntegerWeight Q u (eligible e.1) g (center e.1) L K (extra e.1) h
        ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 := by
  unfold integerStepMask
  by_cases hc : x.1 ≠ e.1
  · by_cases hg : gate e.1 x.2 (integerShiftNext Q tuple h e x).2
    · by_cases hr : integerShiftNext Q tuple h e x ∈ Set.range embed
      · simp [retainedShiftWeight, integerShiftWeight, hc, hg, hr]
      · simp [retainedShiftWeight, hc, hg, hr]
    · simp [retainedShiftWeight, integerShiftWeight, hc, hg]
  · simp [retainedShiftWeight, integerShiftWeight, hc]

theorem integerShiftWord_eq_mask_product (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (center : G → G → ℝ) (L K : ℝ) (extra : G → G → Prop)
    (h : G) (gate : D → G → G → Prop) {k : ℕ}
    (x : D × G) (w : Fin k → D × (Q × Bool)) :
    shiftWordWeight embed (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u (fun d => eligible (tuple d)) g
        (fun d => center (tuple d)) L K (fun d => extra (tuple d)) h gate) x w =
      integerPathMask embed Q tuple h gate x w *
        scalarWalkProduct h (fun t => signedIntegerWeight Q u (eligible t.tuple) g
          (center t.tuple) L K (extra t.tuple) h t) x.2 (integerStepWord Q tuple w) := by
  induction k generalizing x with
  | zero => simp [shiftWordWeight, integerPathMask, integerStepWord, scalarWalkProduct]
  | succ k ih =>
      rw [shiftWordWeight, retained_integerShiftWeight_eq_mask, ih]
      simp only [integerPathMask, integerStepWord, List.ofFn_succ, List.map_cons, scalarWalkProduct]
      dsimp only [integerShiftNext, Fin.tail_def]
      ring

theorem integerShiftWord_pair_product (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (center : G → G → ℝ) (L K : ℝ) (extra : G → G → Prop)
    (h : G) (gate : D → G → G → Prop) {k : ℕ}
    (x : D × G) (a b : Fin k → D × (Q × Bool))
    (hend : shiftWordEnd (integerShiftNext Q tuple h) x a =
      shiftWordEnd (integerShiftNext Q tuple h) x b) :
    shiftWordWeight embed (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u (fun d => eligible (tuple d)) g
        (fun d => center (tuple d)) L K (fun d => extra (tuple d)) h gate) x a *
      shiftWordWeight embed (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u (fun d => eligible (tuple d)) g
        (fun d => center (tuple d)) L K (fun d => extra (tuple d)) h gate) x b =
      (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
        scalarWalkProduct h (fun t => signedIntegerWeight Q u (eligible t.tuple) g
          (center t.tuple) L K (extra t.tuple) h t) x.2
          (integerStepWord Q tuple a ++ reverseWord (integerStepWord Q tuple b)) := by
  have he := congrArg (fun y : D × G => y.2) hend
  rw [integerShiftEnd_site, integerShiftEnd_site] at he
  have hd : wordDisplacement h (integerStepWord Q tuple a) =
      wordDisplacement h (integerStepWord Q tuple b) := add_left_cancel he
  rw [integerShiftWord_eq_mask_product, integerShiftWord_eq_mask_product]
  rw [← signedIntegerWeight_closed_pair Q u eligible g center L K extra h x.2 _ _ hd]
  ring

end MBoundsIntegerPathProduct

section MBoundsIntegerVertexMask

open scoped Classical

variable {D V : Type*}

def integerVertexGate (gate : D → G → G → Prop) (keep : G → Prop)
    (d : D) (n m : G) : Prop := gate d n m ∧ keep n ∧ keep m

noncomputable def vertexIndicator (keep : G → Prop) (n : G) : ℝ :=
  if keep n then 1 else 0

lemma integerStepMask_vertex (embed : V → D × G) (Q : Finset G) (tuple : D → G)
    (h : G) (gate : D → G → G → Prop) (keep : G → Prop)
    (e : D × (Q × Bool)) (x : D × G) :
    integerStepMask embed Q tuple h (integerVertexGate gate keep) e x =
      integerStepMask embed Q tuple h gate e x *
        (vertexIndicator keep x.2 * vertexIndicator keep (integerShiftNext Q tuple h e x).2) := by
  by_cases hc : x.1 ≠ e.1 ∧ gate e.1 x.2 (integerShiftNext Q tuple h e x).2 ∧
      integerShiftNext Q tuple h e x ∈ Set.range embed
  · by_cases hx : keep x.2 <;> by_cases hy : keep (integerShiftNext Q tuple h e x).2 <;>
      simp [integerStepMask, integerVertexGate, vertexIndicator, hc.1, hc.2.1, hc.2.2, hx, hy]
  · have hbad : ¬(x.1 ≠ e.1 ∧
        integerVertexGate gate keep e.1 x.2 (integerShiftNext Q tuple h e x).2 ∧
        integerShiftNext Q tuple h e x ∈ Set.range embed) := by
      rintro ⟨hcopy, hgate, hrange⟩
      exact hc ⟨hcopy, hgate.1, hrange⟩
    simp only [integerStepMask, ite_eq_right hc, ite_eq_right hbad, zero_mul]

theorem integerPathMask_vertex (embed : V → D × G) (Q : Finset G) (tuple : D → G)
    (h : G) (gate : D → G → G → Prop) (keep : G → Prop)
    {k : ℕ} (x : D × G) (w : Fin k → D × (Q × Bool)) :
    integerPathMask embed Q tuple h (integerVertexGate gate keep) x w =
      integerPathMask embed Q tuple h gate x w *
        scalarWalkProduct h (fun t n => vertexIndicator keep n *
          vertexIndicator keep (n + t.displacement h)) x.2 (integerStepWord Q tuple w) := by
  induction k generalizing x with
  | zero => simp [integerPathMask, integerStepWord, scalarWalkProduct]
  | succ k ih =>
      rw [integerPathMask, integerStepMask_vertex, ih]
      simp only [integerPathMask, integerStepWord, List.ofFn_succ, List.map_cons, scalarWalkProduct]
      dsimp only [integerShiftNext, Fin.tail_def]
      ring

lemma vertex_edge_flip (h : G) (keep : G → Prop) (t : SignedStep) (n : G) :
    (vertexIndicator keep (n + t.displacement h) *
      vertexIndicator keep (n + t.displacement h + t.flip.displacement h)) =
      vertexIndicator keep n * vertexIndicator keep (n + t.displacement h) := by
  rw [SignedStep.displacement_flip]
  have he : n + t.displacement h + -t.displacement h = n := by ring
  rw [he, mul_comm]

theorem integerPathMask_closed_vertex_pair (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (h : G) (gate : D → G → G → Prop) (keep : G → Prop)
    {k : ℕ} (x : D × G) (a b : Fin k → D × (Q × Bool))
    (hend : shiftWordEnd (integerShiftNext Q tuple h) x a =
      shiftWordEnd (integerShiftNext Q tuple h) x b) :
    integerPathMask embed Q tuple h (integerVertexGate gate keep) x a *
      integerPathMask embed Q tuple h (integerVertexGate gate keep) x b =
      (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
        scalarWalkProduct h (fun t n => vertexIndicator keep n *
          vertexIndicator keep (n + t.displacement h)) x.2
          (integerClosedWordCode Q tuple (a, b)) := by
  have he := congrArg (fun y : D × G => y.2) hend
  rw [integerShiftEnd_site, integerShiftEnd_site] at he
  have hd : wordDisplacement h (integerStepWord Q tuple a) =
      wordDisplacement h (integerStepWord Q tuple b) := add_left_cancel he
  rw [integerPathMask_vertex, integerPathMask_vertex]
  unfold integerClosedWordCode
  rw [← scalarWalkProduct_closed_pair h _ (vertex_edge_flip h keep) x.2 _ _ hd]
  ring

end MBoundsIntegerVertexMask

section MBoundsShiftedIntegerPaths

open scoped Classical

variable {D V : Type*}

lemma scalarWalkProduct_translate (h : G) (weight : SignedStep → G → ℝ)
    (c n : G) (w : List SignedStep) :
    scalarWalkProduct h (fun t z => weight t (z + c)) n w =
      scalarWalkProduct h weight (n + c) w := by
  induction w generalizing n with
  | nil => rfl
  | cons t w ih =>
      simp only [scalarWalkProduct, ih]
      rw [show n + t.displacement h + c = n + c + t.displacement h by ring]

noncomputable def physicalShiftWeight (Q : Finset G) (tuple : D → G) (h : G)
    (gate : D → G → G → Prop) (weight : SignedStep → G → ℝ)
    (e : D × (Q × Bool)) (x : D × G) : ℝ :=
  if x.1 ≠ e.1 ∧ gate e.1 x.2 (integerShiftNext Q tuple h e x).2 then
    weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 else 0

variable [Fintype V] [DecidableEq D]

lemma retained_physicalShiftWeight (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (h : G) (gate : D → G → G → Prop)
    (weight : SignedStep → G → ℝ) (e : D × (Q × Bool)) (x : D × G) :
    retainedShiftWeight embed (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate weight) e x =
      integerStepMask embed Q tuple h gate e x *
        weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 := by
  by_cases hc : x.1 ≠ e.1
  · by_cases hg : gate e.1 x.2 (integerShiftNext Q tuple h e x).2
    · by_cases hr : integerShiftNext Q tuple h e x ∈ Set.range embed
      · simp [retainedShiftWeight, physicalShiftWeight, integerStepMask, hc, hg, hr]
      · simp [retainedShiftWeight, integerStepMask, hr]
    · simp [retainedShiftWeight, physicalShiftWeight, integerStepMask, hc, hg]
  · simp [retainedShiftWeight, physicalShiftWeight, integerStepMask, hc]

theorem physicalShiftWord_product (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (h : G) (gate : D → G → G → Prop)
    (weight : SignedStep → G → ℝ) {k : ℕ}
    (x : D × G) (w : Fin k → D × (Q × Bool)) :
    shiftWordWeight embed (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate weight) x w =
      integerPathMask embed Q tuple h gate x w *
        scalarWalkProduct h weight x.2 (integerStepWord Q tuple w) := by
  induction k generalizing x with
  | zero => simp [shiftWordWeight, integerPathMask, integerStepWord, scalarWalkProduct]
  | succ k ih =>
      rw [shiftWordWeight, retained_physicalShiftWeight, ih]
      simp only [integerPathMask, integerStepWord, List.ofFn_succ, List.map_cons, scalarWalkProduct]
      dsimp only [integerShiftNext, Fin.tail_def]
      ring

theorem physicalShiftWord_closed_pair (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (h : G) (gate : D → G → G → Prop)
    (weight : SignedStep → G → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (c : G) {k : ℕ} (x : D × G) (a b : Fin k → D × (Q × Bool))
    (hend : shiftWordEnd (integerShiftNext Q tuple h) x a =
      shiftWordEnd (integerShiftNext Q tuple h) x b) :
    shiftWordWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + c))) x a *
      shiftWordWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + c))) x b =
      (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
        scalarWalkProduct h weight (x.2 + c) (integerClosedWordCode Q tuple (a, b)) := by
  have he := congrArg (fun y : D × G => y.2) hend
  rw [integerShiftEnd_site, integerShiftEnd_site] at he
  have hd : wordDisplacement h (integerStepWord Q tuple a) =
      wordDisplacement h (integerStepWord Q tuple b) := add_left_cancel he
  rw [physicalShiftWord_product, physicalShiftWord_product,
    scalarWalkProduct_translate, scalarWalkProduct_translate]
  unfold integerClosedWordCode
  rw [← scalarWalkProduct_closed_pair h weight hflip (x.2 + c) _ _ hd]
  ring

noncomputable def maskedSignedIntegerWeight (Q : Finset G) (u : G → ℝ)
    (eligible : G → G → Prop) (g : G → ℝ) (center : G → G → ℝ)
    (L K : ℝ) (extra : G → G → Prop) (h : G) (keep : G → Prop)
    (t : SignedStep) (n : G) : ℝ :=
  vertexIndicator keep n *
    signedIntegerWeight Q u (eligible t.tuple) g (center t.tuple) L K
      (extra t.tuple) h t n * vertexIndicator keep (n + t.displacement h)

lemma maskedSignedIntegerWeight_flip (Q : Finset G) (u : G → ℝ)
    (eligible : G → G → Prop) (g : G → ℝ) (center : G → G → ℝ)
    (L K : ℝ) (extra : G → G → Prop) (h : G) (keep : G → Prop)
    (t : SignedStep) (n : G) :
    maskedSignedIntegerWeight Q u eligible g center L K extra h keep
      t.flip (n + t.displacement h) =
      maskedSignedIntegerWeight Q u eligible g center L K extra h keep t n := by
  unfold maskedSignedIntegerWeight
  rw [signedIntegerWeight_flip, SignedStep.displacement_flip]
  rw [show n + t.displacement h + -t.displacement h = n by ring]
  dsimp only [SignedStep.flip]
  ring

theorem physicalShiftWeight_masked_eq_integer (Q : Finset G) (tuple : D → G)
    (u : G → ℝ) (eligible : G → G → Prop) (g : G → ℝ)
    (center : G → G → ℝ) (L K : ℝ) (extra : G → G → Prop)
    (h : G) (gate : D → G → G → Prop) (keep : G → Prop) :
    physicalShiftWeight Q tuple h gate
      (maskedSignedIntegerWeight Q u eligible g center L K extra h keep) =
      integerShiftWeight Q tuple u (fun d => eligible (tuple d)) g
        (fun d => center (tuple d)) L K (fun d => extra (tuple d)) h
        (integerVertexGate gate keep) := by
  funext e x
  by_cases hc : x.1 ≠ e.1 <;>
    by_cases hg : gate e.1 x.2 (integerShiftNext Q tuple h e x).2 <;>
    by_cases hn : keep x.2 <;>
    by_cases hm : keep (integerShiftNext Q tuple h e x).2 <;>
    simp_all [physicalShiftWeight, maskedSignedIntegerWeight, integerShiftWeight,
      integerVertexGate, vertexIndicator, integerShiftNext]

end MBoundsShiftedIntegerPaths

section MBoundsShiftMatrixTranslation

open Finset
open scoped Classical

theorem physicalShiftMatrix_translate {D V : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    (embed : V → D × G) (Q : Finset G) (tuple : D → G) (h : G)
    (gate : D → G → G → Prop) (weight : SignedStep → G → ℝ) (c : G) :
    shiftMatrix embed (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + c))) =
    shiftMatrix (fun i => ((embed i).1, (embed i).2 + c)) (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h (fun d n m => gate d (n - c) (m - c)) weight) := by
  ext i j
  apply sum_congr rfl
  intro e _
  have he : integerShiftNext Q tuple h e ((embed i).1, (embed i).2 + c) =
      ((embed j).1, (embed j).2 + c) ↔
      integerShiftNext Q tuple h e (embed i) = embed j := by
    rw [Prod.ext_iff, Prod.ext_iff]
    change (e.1 = (embed j).1 ∧ (embed i).2 + c +
      (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h = (embed j).2 + c) ↔
      (e.1 = (embed j).1 ∧ (embed i).2 +
      (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h = (embed j).2)
    constructor <;> rintro ⟨hd, hz⟩ <;> refine ⟨hd, ?_⟩ <;> linear_combination hz
  have hw : physicalShiftWeight Q tuple h (fun d n m => gate d (n - c) (m - c)) weight
      e ((embed i).1, (embed i).2 + c) =
      physicalShiftWeight Q tuple h gate (fun t n => weight t (n + c)) e (embed i) := by
    have hs : (embed i).2 + c +
        (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h - c =
        (embed i).2 + (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h := by abel
    have hc : ((embed i).1 ≠ e.1 ∧
        gate e.1 (((embed i).2 + c) - c)
          ((integerShiftNext Q tuple h e ((embed i).1, (embed i).2 + c)).2 - c)) ↔
        ((embed i).1 ≠ e.1 ∧
        gate e.1 (embed i).2 (integerShiftNext Q tuple h e (embed i)).2) := by
      simp only [integerShiftNext, add_sub_cancel_right, hs]
    by_cases hg : (embed i).1 ≠ e.1 ∧
        gate e.1 (embed i).2 (integerShiftNext Q tuple h e (embed i)).2
    · simp only [physicalShiftWeight, ite_eq_left hg, ite_eq_left (hc.mpr hg)]
    · simp only [physicalShiftWeight, ite_eq_right hg, ite_eq_right (mt hc.mp hg)]
  simp only [he, hw]
  by_cases hc : integerShiftNext Q tuple h e (embed i) = embed j
  · simp only [ite_eq_left hc]
  · simp only [ite_eq_right hc]

theorem physicalBlockMatrix_eq_integer {D V : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    (site : V → G) (Q : Finset G) (tuple : D → G) (h : G)
    (gate : D → G → G → Prop) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (center : G → G → ℝ) (L K : ℝ)
    (extra : G → G → Prop) (keep : G → Prop) (c : G) :
    shiftMatrix (fun x : D × V => (x.1, site x.2)) (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate (fun t n =>
        maskedSignedIntegerWeight Q u eligible g center L K extra h keep t (n + c))) =
      blockNonbacktrackingMatrix (fun d i j =>
        if gate d (site i) (site j) ∧ keep (site i + c) ∧ keep (site j + c) then
          integerEdgeMatrix (fun i => site i + c) Q u (eligible (tuple d)) g (center (tuple d))
            L K (extra (tuple d)) h (tuple d) i j else 0) := by
  rw [physicalShiftMatrix_translate, physicalShiftWeight_masked_eq_integer]
  have hb := block_integer_matrix_eq_shift (fun i => site i + c) Q tuple u
    (fun d => eligible (tuple d)) g (fun d => center (tuple d)) L K
    (fun d => extra (tuple d)) h (integerVertexGate (fun d n m => gate d (n - c) (m - c)) keep)
  apply hb.symm.trans
  congr 1
  funext d i j
  simp only [integerVertexGate, add_sub_cancel_right]

end MBoundsShiftMatrixTranslation
section MBoundsPhysicalPathSupport

open scoped Classical

variable {D V : Type*} [DecidableEq D] [Fintype V]

lemma physicalShiftWeight_nonzero (Q : Finset G) (tuple : D → G) (h : G)
    (gate : D → G → G → Prop) (weight : SignedStep → G → ℝ)
    (e : D × (Q × Bool)) (x : D × G)
    (he : physicalShiftWeight Q tuple h gate weight e x ≠ 0) :
    x.1 ≠ e.1 ∧ weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 ≠ 0 := by
  unfold physicalShiftWeight at he
  split_ifs at he with hc
  · exact ⟨hc.1, he⟩
  · contradiction

lemma physicalShiftWord_copy_chain (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (h : G) (gate : D → G → G → Prop)
    (weight : SignedStep → G → ℝ) {k : ℕ}
    (x : D × G) (w : Fin k → D × (Q × Bool))
    (hw : shiftWordWeight embed (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate weight) x w ≠ 0) :
    (x.1 :: (List.ofFn w).map Prod.fst).IsChain (fun a b => a ≠ b) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      have hp := mul_ne_zero_iff.mp hw
      have he := (retainedShiftWeight_nonzero _ _ _ _ _ hp.1).2
      have hc := (physicalShiftWeight_nonzero Q tuple h gate weight (w 0) x he).1
      have ht := ih (integerShiftNext Q tuple h (w 0) x) (Fin.tail w) hp.2
      simp only [List.ofFn_succ, List.map_cons]
      exact ht.cons_cons hc

theorem physicalShiftWord_tuple_chain (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (hinj : Function.Injective tuple) (h : G)
    (gate : D → G → G → Prop) (weight : SignedStep → G → ℝ) {k : ℕ}
    (x : D × G) (w : Fin k → D × (Q × Bool))
    (hw : shiftWordWeight embed (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate weight) x w ≠ 0) :
    (integerStepWord Q tuple w).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have hc := (physicalShiftWord_copy_chain embed Q tuple h gate weight x w hw).tail
  have hs := (List.isChain_map Prod.fst).mp hc
  apply (List.isChain_map (fun e : D × (Q × Bool) =>
    SignedStep.mk e.2.2 (tuple e.1) e.2.1.val)).mpr
  exact hs.imp (fun _ _ hne he => hne (hinj he))

lemma scalarWalkProduct_one (h : G) (n : G) (w : List SignedStep) :
    scalarWalkProduct h (fun _ _ => 1) n w = 1 := by
  induction w generalizing n with
  | nil => rfl
  | cons t w ih => simp only [scalarWalkProduct, ih, one_mul]

theorem integerPathMask_tuple_chain (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (hinj : Function.Injective tuple) (h : G)
    (gate : D → G → G → Prop) {k : ℕ}
    (x : D × G) (w : Fin k → D × (Q × Bool))
    (hw : integerPathMask embed Q tuple h gate x w ≠ 0) :
    (integerStepWord Q tuple w).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  apply physicalShiftWord_tuple_chain embed Q tuple hinj h gate (fun _ _ => 1) x w
  rw [physicalShiftWord_product, scalarWalkProduct_one, mul_one]
  exact hw

end MBoundsPhysicalPathSupport
