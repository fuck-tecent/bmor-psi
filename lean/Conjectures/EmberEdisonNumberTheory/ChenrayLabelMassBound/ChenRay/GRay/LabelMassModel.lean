import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.GRay.LabelMass
import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.Rosser.Weights
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapter module for Visio-Vanitas/buchstab-switching (feat/chenray-gray, commit
ac3ddfb89ad29579bfb398e213a45e9999dfe493). It restates the upstream
ChenRay.GRay.LabelMass.mass_bound with a statement that uses Mathlib declarations only
(parts as lists, the weight and volume recursion as equations, the Good predicate as its
induction principle) and proves it from the ported upstream module.
Adapted for Goldbach Proofs.
-/

namespace ChenrayLabelMassBound.ChenRay.GRay.Model

open ChenrayClassicalMassPair.ChenRay.GRay ChenrayClassicalMassPair.ChenRay.Rosser

def toItem (x : List (ℕ × ℝ)) : Item := ⟨x⟩

def toSeg (s : ℕ × ℝ × ℝ) : Seg := ⟨s.1, s.2.1, s.2.2⟩

lemma psum_eq_sum (f : ℕ × ℝ → ℝ) : ∀ l : List (ℕ × ℝ), psum f l = (l.map f).sum
  | [] => by simp
  | p :: ps => by simp [psum_eq_sum f ps]

lemma Vv_eq (Vv : List (List (ℕ × ℝ)) → ℝ) (h1 : Vv [] = 1)
    (h2 : ∀ (x : List (ℕ × ℝ)) (L : List (List (ℕ × ℝ))),
      Vv (x :: L) = (1 - (x.map Prod.snd).sum) * Vv L) :
    ∀ L : List (List (ℕ × ℝ)), Vv L = V (L.map toItem)
  | [] => by simp [h1, V]
  | x :: L => by
    have ih := Vv_eq Vv h1 h2 L
    have hg : Item.g (toItem x) = (x.map Prod.snd).sum := by
      simp [toItem, Item.g, psum_eq_sum]
    calc Vv (x :: L) = (1 - (x.map Prod.snd).sum) * Vv L := h2 x L
      _ = (1 - Item.g (toItem x)) * V (L.map toItem) := by rw [← hg, ih]
      _ = V (toItem x :: L.map toItem) := rfl

lemma Wt_eq (Wt Wf : ℤ → List (List (ℕ × ℝ)) → ℝ)
    (h1 : ∀ k, Wt k [] = 1) (h2 : ∀ k, Wf k [] = 1)
    (h3 : ∀ (k : ℤ) (x : List (ℕ × ℝ)) (L : List (List (ℕ × ℝ))),
      Wt k (x :: L) = Wt k L -
        (x.map (fun p => if 3 * (p.1 : ℤ) < k then p.2 * Wf (k - p.1) L else 0)).sum)
    (h4 : ∀ (k : ℤ) (x : List (ℕ × ℝ)) (L : List (List (ℕ × ℝ))),
      Wf k (x :: L) = Wf k L - (x.map (fun p => p.2 * Wt (k - p.1) L)).sum) :
    ∀ (L : List (List (ℕ × ℝ))) (k : ℤ),
      Wt k L = W true k (L.map toItem) ∧ Wf k L = W false k (L.map toItem) := by
  intro L
  induction L with
  | nil =>
    intro k
    refine ⟨?_, ?_⟩
    · rw [h1 k]
      simp [W_nil]
    · rw [h2 k]
      simp [W_nil]
  | cons x L ih =>
    intro k
    have ih1 : ∀ k', Wt k' L = W true k' (L.map toItem) := fun k' => (ih k').1
    have ih2 : ∀ k', Wf k' L = W false k' (L.map toItem) := fun k' => (ih k').2
    have key1 : (x.map (fun p => if 3 * (p.1 : ℤ) < k then p.2 * Wf (k - p.1) L else 0)).sum =
        psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * W false (k - p.1) (L.map toItem) else 0)
          (toItem x).parts := by
      have hfun : (fun p : ℕ × ℝ => if 3 * (p.1 : ℤ) < k then p.2 * Wf (k - p.1) L else 0) =
          (fun p : ℕ × ℝ => if 3 * (p.1 : ℤ) < k then
            p.2 * W false (k - p.1) (L.map toItem) else 0) := by
        funext p
        split_ifs
        · rw [ih2 (k - p.1)]
        · rfl
      rw [psum_eq_sum]
      change (x.map (fun p => if 3 * (p.1 : ℤ) < k then p.2 * Wf (k - p.1) L else 0)).sum =
        (x.map (fun p => if 3 * (p.1 : ℤ) < k then
          p.2 * W false (k - p.1) (L.map toItem) else 0)).sum
      rw [hfun]
    have key2 : (x.map (fun p => p.2 * Wt (k - p.1) L)).sum =
        psum (fun p => p.2 * W true (k - p.1) (L.map toItem)) (toItem x).parts := by
      have hfun : (fun p : ℕ × ℝ => p.2 * Wt (k - p.1) L) =
          (fun p : ℕ × ℝ => p.2 * W true (k - p.1) (L.map toItem)) := by
        funext p
        rw [ih1 (k - p.1)]
      rw [psum_eq_sum]
      change (x.map (fun p => p.2 * Wt (k - p.1) L)).sum =
        (x.map (fun p => p.2 * W true (k - p.1) (L.map toItem))).sum
      rw [hfun]
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons]
      rw [h3 k x L, W_true_cons, key1, ih1 k]
    · simp only [List.map_cons]
      rw [h4 k x L, W_false_cons, key2, ih2 k]

theorem mass_bound_model :
    (∀ (δ ε η Z : ℝ) (Fu fl : ℝ → ℝ),
  0 ≤ ε → δ < 1 →
  (∀ a b, 0 < a → a ≤ b → b ≤ 3 → b * Fu b ≤ a * Fu a) →
  (∀ a b, 0 < a → a ≤ b → 3 < b → b * Fu b - a * Fu a ≤ (b - a) * fl (b - 1)) →
  (∀ a b, 2 - δ < a → a ≤ b → (b - a) * Fu (b - 1) ≤ b * fl b - a * fl a) →
  (∀ v, 0 < v → 1 ≤ Fu v) →
  (∀ v, 2 - δ < v → fl v ≤ 1) →
  (∀ u v, 0 < u → u ≤ v → Fu v ≤ Fu u) →
  (∀ u v, 2 - δ < u → u ≤ v → fl u ≤ fl v) →
  (∀ v, 2 - δ < v → -ε ≤ fl v) →
  0 < Z → ε ≤ η →
  ∀ (et E : ℝ) (L : List (List (ℕ × ℝ))),
    (∀ (P : ℝ → ℝ → List (List (ℕ × ℝ)) → Prop),
      (∀ (et' E' : ℝ), 0 < et' → 0 ≤ E' → P et' E' []) →
      (∀ (et' E' e' E'' : ℝ) (ss : List (ℕ × ℝ × ℝ)) (L' : List (List (ℕ × ℝ))),
        P e' E'' L' → 0 < e' → e' < et' → 1 ≤ Z * e' * δ →
        (∀ (Q : ℝ → ℝ → List (ℕ × ℝ × ℝ) → Prop),
          (∀ l, Q l l []) →
          (∀ (l e'' : ℝ) (s : ℕ × ℝ × ℝ) (ss' : List (ℕ × ℝ × ℝ)),
            Q s.2.2 e'' ss' → s.2.1 = l → s.2.1 ≤ s.2.2 → Q l e'' (s :: ss')) →
          Q e' et' ss) →
        (∀ s ∈ ss, ((s.1 : ℕ) : ℝ) ≤ Z * s.2.1 ∧ Z * e' - 1 < ((s.1 : ℕ) : ℝ)) →
        (2 - e' / et') * E'' + (1 - e' / et') * η ≤ e' / et' * E' →
        P et' E' (ss.map (fun s => (s.1, e' * (1 / s.2.1 - 1 / s.2.2))) :: L')) →
      (∀ (et' E' e' E'' : ℝ) (L' : List (List (ℕ × ℝ))),
        P e' E'' L' → e' ≤ et' → E'' ≤ E' → P et' E' L') →
      P et E L) →
    ∀ (Wt Wf : ℤ → List (List (ℕ × ℝ)) → ℝ) (Vv : List (List (ℕ × ℝ)) → ℝ),
      (∀ k, Wt k [] = 1) → (∀ k, Wf k [] = 1) →
      (∀ (k : ℤ) (x : List (ℕ × ℝ)) (L' : List (List (ℕ × ℝ))),
        Wt k (x :: L') = Wt k L' -
          (x.map (fun p => if 3 * (p.1 : ℤ) < k then p.2 * Wf (k - p.1) L' else 0)).sum) →
      (∀ (k : ℤ) (x : List (ℕ × ℝ)) (L' : List (List (ℕ × ℝ))),
        Wf k (x :: L') = Wf k L' - (x.map (fun p => p.2 * Wt (k - p.1) L')).sum) →
      Vv [] = 1 →
      (∀ (x : List (ℕ × ℝ)) (L' : List (List (ℕ × ℝ))),
        Vv (x :: L') = (1 - (x.map Prod.snd).sum) * Vv L') →
      0 ≤ Vv L ∧ 0 ≤ E ∧ ∀ k : ℤ,
        (0 < k → Wt k L ≤ Vv L * (Fu ((k : ℝ) / (Z * et)) + E)) ∧
        (2 - δ < (k : ℝ) / (Z * et) → Vv L * (fl ((k : ℝ) / (Z * et)) - E) ≤ Wf k L)) := by
  intro δ ε η Z Fu fl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hZ hη et E L hG Wt Wf Vv hW1 hW2 hW3 hW4
    hV1 hV2
  have hP : MassPair δ ε Fu fl := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hGood : Good Z δ η et E (L.map toItem) := by
    refine hG (fun et' E' L' => Good Z δ η et' E' (L'.map toItem)) ?_ ?_ ?_
    · intro et' E' het' hE'
      exact .nil het' hE'
    · intro et' E' e' E'' ss L' hL' he' hlt hd hCh hSeg hErr
      have hCh' : Chain e' et' (ss.map toSeg) := by
        refine hCh (fun l e ss => Chain l e (ss.map toSeg)) ?_ ?_
        · intro l
          exact rfl
        · intro l e'' s ss' h ih1 ih2
          exact ⟨ih1, ih2, h⟩
      have hSeg' : ∀ t ∈ ss.map toSeg, SegOK Z e' t := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
        exact hSeg s hs
      have hparts : chainParts e' (ss.map toSeg) =
          ss.map (fun s => (s.1, e' * (1 / s.2.1 - 1 / s.2.2))) := by
        simp [chainParts, List.map_map, toSeg]
      simp only [List.map_cons]
      rw [← hparts]
      exact .cons hL' he' hlt hd hCh' hSeg' hErr
    · intro et' E' e' E'' L' hL' hle hEE
      exact .skip hL' hle hEE
  obtain ⟨hV, hE, hW⟩ := mass_bound hP hZ hη hGood
  have hVv : Vv L = V (L.map toItem) := Vv_eq Vv hV1 hV2 L
  refine ⟨?_, hE, fun k => ⟨fun hk => ?_, fun ha => ?_⟩⟩
  · rw [hVv]
    exact hV
  · have hk1 : Wt k L = W true k (L.map toItem) := (Wt_eq Wt Wf hW1 hW2 hW3 hW4 L k).1
    rw [hk1, hVv]
    exact (hW k).1 hk
  · have hk2 : Wf k L = W false k (L.map toItem) := (Wt_eq Wt Wf hW1 hW2 hW3 hW4 L k).2
    rw [hk2, hVv]
    exact (hW k).2 ha

end ChenrayLabelMassBound.ChenRay.GRay.Model
