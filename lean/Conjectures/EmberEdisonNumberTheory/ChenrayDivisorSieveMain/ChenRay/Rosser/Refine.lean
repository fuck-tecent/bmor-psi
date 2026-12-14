import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.Expand

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.Refine (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser

open ChenRay.Support

def two (c : ℕ) (a b : ℝ) : Item := ⟨[(c, a), (c + 1, b)]⟩

lemma straddle_eq_two (c : ℕ) (g₁ g₂ : ℝ) : straddle c g₁ g₂ = two c g₁ (g₂ * (1 - g₁)) := rfl

inductive Refines : List Item → List Item → Prop
  | nil : Refines [] []
  | keep (x : Item) {L L' : List Item} : x.Valid → x.g < 1 → Refines L L' →
      Refines (x :: L) (x :: L')
  | split (c : ℕ) (g₁ g₂ : ℝ) {L L' : List Item} : 0 ≤ g₁ → g₁ < 1 → 0 ≤ g₂ → g₂ < 1 →
      Refines L L' → Refines (straddle c g₁ g₂ :: L) (det (c + 1) g₂ :: det c g₁ :: L')

lemma det_g_lt {c : ℕ} {g : ℝ} (h : g < 1) : (det c g).g < 1 := by simpa using h

theorem foldr_nonneg_of_refines {T : Tab} (hT : ∀ ε k, 0 ≤ T ε k) :
    ∀ {L L' : List Item}, Refines L L' → (∀ ε k, 0 ≤ L.foldr Step T ε k) ∧
      (∀ ε k, 0 ≤ L'.foldr Step T ε k)
  | [], [], .nil => ⟨hT, hT⟩
  | _, _, .keep x hx hg h => by
    obtain ⟨h1, h2⟩ := foldr_nonneg_of_refines hT h
    exact ⟨step_nonneg hx hg h1, step_nonneg hx hg h2⟩
  | _, _, .split c g₁ g₂ h1 h1' h2 h2' h => by
    obtain ⟨a, b⟩ := foldr_nonneg_of_refines hT h
    refine ⟨step_nonneg (straddle_valid h1 h1' h2 h2') ?_ a, ?_⟩
    · rw [straddle_g]; nlinarith
    · simp only [List.foldr_cons]
      exact step_nonneg (det_valid h2 h2'.le) (det_g_lt h2')
        (step_nonneg (det_valid h1 h1'.le) (det_g_lt h1') b)

theorem foldr_le_of_refines {T : Tab} (hT : ∀ ε k, 0 ≤ T ε k) :
    ∀ {L L' : List Item}, Refines L L' → TLe (L.foldr Step T) (L'.foldr Step T)
  | [], [], .nil => fun _ _ => le_rfl
  | _, _, .keep x hx hg h => by
    simp only [List.foldr_cons]
    exact step_mono hx hg (foldr_le_of_refines hT h)
  | _, _, .split c g₁ g₂ h1 h1' h2 h2' h => by
    simp only [List.foldr_cons]
    have hn := (foldr_nonneg_of_refines hT h).2
    have hv := straddle_valid (c := c) h1 h1' h2 h2'
    have hg : (straddle c g₁ g₂).g < 1 := by rw [straddle_g]; nlinarith
    intro ε k
    exact (step_mono hv hg (foldr_le_of_refines hT h) ε k).trans
      (straddle_le h1 h1' h2 h2' hn ε k)

theorem foldr_det_append (j : ℕ) (gs : List ℝ) (L : List Item) (T : Tab) :
    (gs.map (det j) ++ L).foldr Step T = stepsDet j gs (L.foldr Step T) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.cons_append, List.foldr_cons, ih, stepsDet]

lemma mstep_ge_self {x : Item} {T : Tab} (hx : NN x) (h : ∀ ε k, 0 ≤ T ε k) :
    TLe T (MStep x T) := by
  intro ε k
  cases ε
  · simp only [MStep]
    exact le_add_of_nonneg_right (psum_nonneg fun p hp => mul_nonneg (hx p hp) (h _ _))
  · simp only [MStep]
    refine le_add_of_nonneg_right (psum_nonneg fun p hp => mul_nonneg (hx p hp) ?_)
    split_ifs
    · exact h _ _
    · exact le_rfl

lemma NN_det {c : ℕ} {a : ℝ} (h : 0 ≤ a) : NN (det c a) := by
  intro p hp; simp [det] at hp; rw [hp]; exact h

lemma NN_two {c : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : NN (two c a b) := by
  intro p hp; simp [two] at hp; rcases hp with rfl | rfl <;> assumption

theorem two_mle {c : ℕ} {a b : ℝ} {T : Tab} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : ∀ ε k, 0 ≤ T ε k) :
    TLe (MStep (two c a b) T) (MStep (det (c + 1) b) (MStep (det c a) T)) := by
  have hle := mstep_ge_self (NN_det (c := c) ha) hT
  intro ε k
  cases ε
  · have e : ∀ S : Tab, MStep (det (c + 1) b) S false k = S false k + b * S true (k - (c + 1)) := by
      intro S; simp [MStep, det]
    have e2 : MStep (two c a b) T false k =
        T false k + a * T true (k - c) + b * T true (k - (c + 1)) := by
      simp [MStep, two]; ring
    have e3 : MStep (det c a) T false k = T false k + a * T true (k - c) := by simp [MStep, det]
    rw [e, e2, e3]
    have := mul_le_mul_of_nonneg_left (hle true (k - (c + 1))) hb
    linarith
  · have e : ∀ S : Tab, MStep (det (c + 1) b) S true k =
        S true k + b * (if 3 * (c + 1) < k then S false (k - (c + 1)) else 0) := by
      intro S; simp [MStep, det]
    have e2 : MStep (two c a b) T true k = T true k + a * (if 3 * c < k then T false (k - c) else 0)
        + b * (if 3 * (c + 1) < k then T false (k - (c + 1)) else 0) := by
      simp [MStep, two]; ring
    have e3 : MStep (det c a) T true k =
        T true k + a * (if 3 * c < k then T false (k - c) else 0) := by simp [MStep, det]
    rw [e, e2, e3]
    have h1 : (if 3 * (c + 1) < k then T false (k - (c + 1)) else 0) ≤
        (if 3 * (c + 1) < k then MStep (det c a) T false (k - (c + 1)) else 0) := by
      split_ifs
      · exact hle false _
      · exact le_rfl
    have := mul_le_mul_of_nonneg_left h1 hb
    linarith

inductive MRefines : List Item → List Item → Prop
  | nil : MRefines [] []
  | keep (x : Item) {L L' : List Item} : NN x → MRefines L L' → MRefines (x :: L) (x :: L')
  | split (c : ℕ) (a b : ℝ) {L L' : List Item} : 0 ≤ a → 0 ≤ b → MRefines L L' →
      MRefines (two c a b :: L) (det (c + 1) b :: det c a :: L')

theorem mfoldr_nonneg_of_refines {T : Tab} (hT : ∀ ε k, 0 ≤ T ε k) :
    ∀ {L L' : List Item}, MRefines L L' → (∀ ε k, 0 ≤ L.foldr MStep T ε k) ∧
      (∀ ε k, 0 ≤ L'.foldr MStep T ε k)
  | [], [], .nil => ⟨hT, hT⟩
  | _, _, .keep x hx h => by
    obtain ⟨h1, h2⟩ := mfoldr_nonneg_of_refines hT h
    exact ⟨mstep_nonneg hx h1, mstep_nonneg hx h2⟩
  | _, _, .split c a b ha hb h => by
    obtain ⟨h1, h2⟩ := mfoldr_nonneg_of_refines hT h
    refine ⟨mstep_nonneg (NN_two ha hb) h1, ?_⟩
    simp only [List.foldr_cons]
    exact mstep_nonneg (NN_det hb) (mstep_nonneg (NN_det ha) h2)

theorem mfoldr_le_of_refines {T : Tab} (hT : ∀ ε k, 0 ≤ T ε k) :
    ∀ {L L' : List Item}, MRefines L L' → TLe (L.foldr MStep T) (L'.foldr MStep T)
  | [], [], .nil => fun _ _ => le_rfl
  | _, _, .keep x hx h => by
    simp only [List.foldr_cons]
    exact mstep_mono hx (mfoldr_le_of_refines hT h)
  | _, _, .split c a b ha hb h => by
    simp only [List.foldr_cons]
    have hn := (mfoldr_nonneg_of_refines hT h).2
    intro ε k
    exact (mstep_mono (NN_two ha hb) (mfoldr_le_of_refines hT h) ε k).trans
      (two_mle ha hb hn ε k)

theorem mfoldr_det_append (j : ℕ) (us : List ℝ) (L : List Item) (T : Tab) :
    (us.map (det j) ++ L).foldr MStep T = MstepsDet j us (L.foldr MStep T) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [List.map_cons, List.cons_append, List.foldr_cons, ih, MstepsDet]

theorem mbnd_foldr (L : List Item) (hL : ∀ x ∈ L, NN x) {T : Tab} (h1 : ∀ ε k, 1 ≤ T ε k) :
    MBnd L (L.foldr MStep T) := by
  induction L with
  | nil => exact mbnd_nil T h1
  | cons x L ih =>
    exact mbnd_cons (hL x (by simp)) (ih fun y hy => hL y (by simp [hy]))

theorem bnd_foldr (L : List Item) (hL : ∀ x ∈ L, x.Valid ∧ x.g < 1) {T : Tab}
    (h0 : ∀ ε k, 0 ≤ T ε k) : Bnd L (L.foldr Step T) := by
  induction L with
  | nil => exact bnd_nil T h0
  | cons x L ih =>
    have hx := hL x (by simp)
    exact bnd_cons hx.1 hx.2 (fun y hy => (hL y (by simp [hy])).1)
      (ih fun y hy => hL y (by simp [hy]))

end ChenRay.Rosser
