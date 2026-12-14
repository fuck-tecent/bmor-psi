import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Switched.DivSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Rosser.Weights
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseHeadSoundness_P01
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapter module for Visio-Vanitas/buchstab-switching (feat/chenray-l3-support, commit
e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2). It restates the upstream ChenRay.Switched.toSieve_mainNotDvd and
ChenRay.Switched.toSieve_main with a statement that uses the archived definitions
ChenRay.Rosser.Item, ChenRay.Rosser.psum, ChenRay.Rosser.W and
BuchstabSwitchingK2.FiniteSlabs.FinDivSieve only, and proves it from the ported upstream
module ChenRay.Switched.DivSieve. Adapted for Goldbach Proofs.
-/

namespace ChenrayDivisorSieveMain.DivSieveModel

/-- An entry `(p, x)` of the statement as a `ChenRay.Rosser.PItem`. -/
def toP (y : ℕ × ChenRay.Rosser.Item) : ChenRay.Rosser.PItem := ⟨y.1, y.2⟩

private theorem psum_congr (f g : ℕ × ℝ → ℝ) :
    ∀ {l : List (ℕ × ℝ)}, (∀ c ∈ l, f c = g c) →
      ChenRay.Rosser.psum f l = ChenRay.Rosser.psum g l
  | [], _ => rfl
  | c :: cs, h => by
    rw [ChenRay.Rosser.psum_cons, ChenRay.Rosser.psum_cons, h c (by simp),
      psum_congr f g (fun d hd => h d (by simp [hd]))]

/-- The expansion `E` of the statement is the upstream `Ex` on the translated item list. -/
private theorem E_eq
    (E : (List ℕ → ℝ) → Bool → ℤ → List (ℕ × ChenRay.Rosser.Item) → List ℕ → ℝ)
    (hE_nil : ∀ (F : List ℕ → ℝ) (ε : Bool) (k : ℤ) (acc : List ℕ), E F ε k [] acc = F acc)
    (hE_true : ∀ (F : List ℕ → ℝ) (k : ℤ) (y : ℕ × ChenRay.Rosser.Item)
        (L' : List (ℕ × ChenRay.Rosser.Item)) (acc : List ℕ),
      E F true k (y :: L') acc = E F true k L' acc -
        ChenRay.Rosser.psum
          (fun c => if 3 * (c.1 : ℤ) < k then c.2 * E F false (k - c.1) L' (y.1 :: acc) else 0)
          y.2.parts)
    (hE_false : ∀ (F : List ℕ → ℝ) (k : ℤ) (y : ℕ × ChenRay.Rosser.Item)
        (L' : List (ℕ × ChenRay.Rosser.Item)) (acc : List ℕ),
      E F false k (y :: L') acc = E F false k L' acc -
        ChenRay.Rosser.psum (fun c => c.2 * E F true (k - c.1) L' (y.1 :: acc)) y.2.parts) :
    ∀ (F : List ℕ → ℝ) (ε : Bool) (k : ℤ) (L' : List (ℕ × ChenRay.Rosser.Item)) (acc : List ℕ),
      E F ε k L' acc = ChenRay.Rosser.Ex F ε k (L'.map toP) acc
  | F, ε, k, [], acc => by rw [hE_nil]; cases ε <;> rfl
  | F, true, k, y :: L', acc => by
    have hR : ChenRay.Rosser.Ex F true k ((y :: L').map toP) acc =
        ChenRay.Rosser.Ex F true k (L'.map toP) acc -
          ChenRay.Rosser.psum
            (fun c => if 3 * (c.1 : ℤ) < k then
              c.2 * ChenRay.Rosser.Ex F false (k - c.1) (L'.map toP) (y.1 :: acc) else 0)
            y.2.parts := rfl
    rw [hE_true, hR, E_eq E hE_nil hE_true hE_false F true k L' acc]
    refine congrArg (fun x => ChenRay.Rosser.Ex F true k (L'.map toP) acc - x)
      (psum_congr _ _ ?_)
    intro c _
    by_cases hc : 3 * (c.1 : ℤ) < k
    · rw [if_pos hc, if_pos hc, E_eq E hE_nil hE_true hE_false F false (k - c.1) L' (y.1 :: acc)]
    · rw [if_neg hc, if_neg hc]
  | F, false, k, y :: L', acc => by
    have hR : ChenRay.Rosser.Ex F false k ((y :: L').map toP) acc =
        ChenRay.Rosser.Ex F false k (L'.map toP) acc -
          ChenRay.Rosser.psum
            (fun c => c.2 * ChenRay.Rosser.Ex F true (k - c.1) (L'.map toP) (y.1 :: acc))
            y.2.parts := rfl
    rw [hE_false, hR, E_eq E hE_nil hE_true hE_false F false k L' acc]
    refine congrArg (fun x => ChenRay.Rosser.Ex F false k (L'.map toP) acc - x)
      (psum_congr _ _ ?_)
    intro c _
    rw [E_eq E hE_nil hE_true hE_false F true (k - c.1) L' (y.1 :: acc)]

theorem divSieve_main_model :
    (∀ {N : ℕ} {L : List (ℕ × ChenRay.Rosser.Item)}
  (hnodup : (L.map Prod.fst).Nodup)
  (hprime : ∀ y ∈ L, y.1.Prime)
  (hthree : ∀ y ∈ L, 3 ≤ y.1)
  (hndvd : ∀ y ∈ L, ¬ y.1 ∣ N)
  (kk : ℤ) {q : ℕ} (hq : q.Prime)
  (E : (List ℕ → ℝ) → Bool → ℤ → List (ℕ × ChenRay.Rosser.Item) → List ℕ → ℝ)
  (hE_nil : ∀ (F : List ℕ → ℝ) (ε : Bool) (k : ℤ) (acc : List ℕ), E F ε k [] acc = F acc)
  (hE_true : ∀ (F : List ℕ → ℝ) (k : ℤ) (y : ℕ × ChenRay.Rosser.Item)
      (L' : List (ℕ × ChenRay.Rosser.Item)) (acc : List ℕ),
    E F true k (y :: L') acc = E F true k L' acc -
      ChenRay.Rosser.psum
        (fun c => if 3 * (c.1 : ℤ) < k then c.2 * E F false (k - c.1) L' (y.1 :: acc) else 0)
        y.2.parts)
  (hE_false : ∀ (F : List ℕ → ℝ) (k : ℤ) (y : ℕ × ChenRay.Rosser.Item)
      (L' : List (ℕ × ChenRay.Rosser.Item)) (acc : List ℕ),
    E F false k (y :: L') acc = E F false k L' acc -
      ChenRay.Rosser.psum (fun c => c.2 * E F true (k - c.1) L' (y.1 :: acc)) y.2.parts),
  ∃ S : BuchstabSwitchingK2.FiniteSlabs.FinDivSieve N,
    S.supp = (L.map Prod.fst).prod.divisors ∧
    (∀ d : ℕ, S.wt d = E (fun T => if T.prod = d then 1 else 0) true kk L []) ∧
    S.sqfreeSupp ∧
    S.mainNotDvd q = ChenRay.Rosser.W true kk
      (L.map (fun y => ⟨y.2.parts.map (fun c => (c.1,
        (if y.1 = q then 0 else 1 / ((y.1 : ℝ) - 1)) * c.2))⟩)) ∧
    S.main = ChenRay.Rosser.W true kk
      (L.map (fun y => ⟨y.2.parts.map (fun c => (c.1, (1 / ((y.1 : ℝ) - 1)) * c.2))⟩))) := by
  intro N L hnodup hprime hthree hndvd kk q hq E hE_nil hE_true hE_false
  have hmap : (L.map toP).map ChenRay.Rosser.PItem.p = L.map Prod.fst := by
    rw [List.map_map]; rfl
  have h : ChenRay.Switched.PrimeList N (L.map toP) :=
    ⟨by rw [hmap]; exact hnodup,
     fun z hz => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact hprime y hy,
     fun z hz => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact hthree y hy,
     fun z hz => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact hndvd y hy⟩
  refine ⟨ChenRay.Switched.toSieve h kk, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun l : List ℕ => l.prod.divisors) hmap
  · intro d
    exact (E_eq E hE_nil hE_true hE_false
      (fun T => if T.prod = d then (1 : ℝ) else 0) true kk L []).symm
  · exact ChenRay.Switched.toSieve_sqfree h kk
  · have hL : (L.map toP).map (ChenRay.Rosser.scale (ChenRay.Switched.gq q)) =
        L.map (fun y => ⟨y.2.parts.map (fun c => (c.1,
          (if y.1 = q then 0 else 1 / ((y.1 : ℝ) - 1)) * c.2))⟩) := by
      rw [List.map_map]; rfl
    rw [ChenRay.Switched.toSieve_mainNotDvd h kk hq, hL]
  · have hL : (L.map toP).map (ChenRay.Rosser.scale ChenRay.Switched.g1) =
        L.map (fun y => ⟨y.2.parts.map (fun c => (c.1, (1 / ((y.1 : ℝ) - 1)) * c.2))⟩) := by
      rw [List.map_map]; rfl
    rw [ChenRay.Switched.toSieve_main h kk, hL]

end ChenrayDivisorSieveMain.DivSieveModel
