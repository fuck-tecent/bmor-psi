import Mathlib
import Conjectures.Vizing.ThirteenVertexFourAllPartners

-- The bound for every thirteen-vertex graph of domination number four
-- is proved in the cited community module. Only the first residual condition
-- is needed to apply it.

theorem Conjectures.Vizing.ThirteenCriticalDisjointCentresRemainder : (by
  classical
  exact
    let dom {A : Type} (K : SimpleGraph A) (X : Finset A) (z : A) :=
      ∃ u ∈ X, u = z ∨ K.Adj u z
    let minD {A : Type} (K : SimpleGraph A) (T : Finset A) (n : ℕ) :=
      IsLeast {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ T, dom K X z} n
    let critical {A : Type} [Fintype A] (K : SimpleGraph A) (n : ℕ) :=
      ∀ u v : A, u ≠ v → ¬ K.Adj u v → minD (K ⊔ SimpleGraph.edge u v) Finset.univ (n-1)
    let prodBound {A : Type} (K : SimpleGraph A) (n : ℕ) :=
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (A × W)),
        minD H Finset.univ h → (∀ z, dom (K.boxProd H) D z) → n * h ≤ D.card
    let link {A : Type} (G : SimpleGraph A) (x y : A) :=
      ∃ w, (x = w ∨ G.Adj x w) ∧ (y = w ∨ G.Adj y w)
    let small {A : Type} (G : SimpleGraph A) :=
      ∀ x y z : A, link G x y ∨ link G y z ∨ link G x z
    let projects {A B : Type} (K : SimpleGraph A) (F : SimpleGraph B) (f : A → B) (n : ℕ) :=
      Function.Surjective f ∧ ∀ X : Finset A, X.card < n → ∀ v : B,
        (∀ x, f x = v → dom K X x) → dom F (X.image f) v
    let V := Fin 13
    let residual (G : SimpleGraph V) :=
      minD G Finset.univ 4 ∧ critical G 4 ∧ small G ∧
      ¬ ∃ (F : SimpleGraph (Fin 12)) (f : V → Fin 12),
        minD F Finset.univ 4 ∧ projects G F f 4
    ∀ G : SimpleGraph V, residual G →
      ¬ link G 0 1 → prodBound G 4) := by
  intro dom minD critical prodBound link small projects V residual G hG _ H iH K k D hk hD
  have on_univ {A : Type} [Fintype A] (F : SimpleGraph A) (j : ℕ)
      (hj : minD F Finset.univ j) :
      IsLeast {m : ℕ | ∃ X : Finset A, X.card = m ∧
        ∀ x : A, ∃ y ∈ X, y = x ∨ F.Adj y x} j := by
    simpa [minD, dom] using hj
  exact Conjectures.Vizing.ThirteenVertexFourAllPartners (Fin 13) G
    (on_univ G 4 hG.1) (Fintype.card_fin 13) H K k (on_univ K k hk) D hD
