import Mathlib
import Conjectures.FiveFlow.IntegerModularEquivalence
import Conjectures.FiveFlow.CubicSplittingReduction
import Conjectures.FiveFlow.MazzuoccoloSteffenOddnessFour
import Conjectures.FiveFlow.OddnessSixFourProfileScreen
import Conjectures.FiveFlow.GirthTenReduction

theorem Conjectures.FiveFlow.GirthTenOddnessSixEndpoint : (by
  classical
  let K : Type := ZMod 5
  let ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
  let IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
    (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ f : E → K, (∀ v : V, BI V E t h f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, (Cut V E t h S).card ≠ 1
  let Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
  let Cubic (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, Deg V E t h v = 3
  let Circ2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let HasCycle (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Prop :=
    ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 V E t h g
  let CycConn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, HasCycle V E t h S →
      HasCycle V E t h ((Finset.univ : Finset V) \ S) → r ≤ (Cut V E t h S).card
  let GirthGe (V E : Type) [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      r ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
  let DegC (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (col : Fin 4) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
  let AdjF2 (V E : Type) (t h : E → V) (c : E → Fin 4) (x y : V) : Prop :=
    ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
  let CanonColor (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (Z : Finset V) : Prop :=
    (∀ v : V, DegC V E t h c (1 : Fin 4) v = 1) ∧
    (∀ v : V, v ∉ Z → DegC V E t h c (2 : Fin 4) v = 1 ∧
      DegC V E t h c (0 : Fin 4) v + DegC V E t h c (3 : Fin 4) v = 1) ∧
    (∀ z ∈ Z, DegC V E t h c (2 : Fin 4) z = 0 ∧
      DegC V E t h c (0 : Fin 4) z = 1 ∧ DegC V E t h c (3 : Fin 4) z = 1) ∧
    (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (AdjF2 V E t h c) z₁ z₂ → z₁ = z₂)
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  exact (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Closed V E t h → Cubic V E t h → CycConn V E 6 t h → GirthGe V E 10 t h →
      (¬ ∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 4) →
      (¬ CycConn V E 12 t h ∨ ¬ ∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6) →
      Full V E t h) →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r)) := by
  classical
  dsimp only
  intro hHyp V E _ _ _ _ t h hAlt
  by_contra hNoInt
  have hNoFull : ¬ (∃ f : E → ZMod 5,
      (∀ v : V, (∑ e : E, ((if t e = v then f e else (0 : ZMod 5)) -
        (if h e = v then f e else (0 : ZMod 5)))) = (0 : ZMod 5)) ∧
      ∀ e : E, f e ≠ (0 : ZMod 5)) := by
    intro hF
    exact hNoInt ((Conjectures.FiveFlow.IntegerModularEquivalence V E t h).mpr hF)
  have hEx := Conjectures.FiveFlow.CubicSplittingReduction V E t h hAlt hNoFull
  let P : ℕ → Prop := fun n =>
    ∃ (m : ℕ) (t' h' : Fin m → Fin n),
      (∀ S : Finset (Fin n),
        ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => ¬ (t' e ∈ S ↔ h' e ∈ S))).card ≠ 1) ∧
      (∀ v : Fin n,
        ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => t' e = v)).card +
        ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => h' e = v)).card = 3) ∧
      ¬ (∃ f : Fin m → ZMod 5,
        (∀ v : Fin n, (∑ e : Fin m, ((if t' e = v then f e else (0 : ZMod 5)) -
          (if h' e = v then f e else (0 : ZMod 5)))) = (0 : ZMod 5)) ∧
        ∀ e : Fin m, f e ≠ (0 : ZMod 5))
  have hP : ∃ n, P n := hEx
  let n₀ := Nat.find hP
  obtain ⟨m₀, t₀, h₀, hCl, hCu, hNF⟩ := Nat.find_spec hP
  have hMin : ∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'), n' < n₀ →
      (∀ S : Finset (Fin n'),
        ((Finset.univ : Finset (Fin m')).filter (fun e : Fin m' => ¬ (t' e ∈ S ↔ h' e ∈ S))).card ≠ 1) →
      (∀ v : Fin n',
        ((Finset.univ : Finset (Fin m')).filter (fun e : Fin m' => t' e = v)).card +
        ((Finset.univ : Finset (Fin m')).filter (fun e : Fin m' => h' e = v)).card = 3) →
      (∃ f : Fin m' → ZMod 5,
        (∀ v : Fin n', (∑ e : Fin m', ((if t' e = v then f e else (0 : ZMod 5)) -
          (if h' e = v then f e else (0 : ZMod 5)))) = (0 : ZMod 5)) ∧
        ∀ e : Fin m', f e ≠ (0 : ZMod 5)) := by
    intro n' m' t' h' hlt hCl' hCu'
    by_contra hNF'
    exact Nat.find_min hP hlt ⟨m', t', h', hCl', hCu', hNF'⟩
  obtain ⟨hCyc6, hG10⟩ := Conjectures.FiveFlow.GirthTenReduction n₀ m₀ t₀ h₀ hCl hCu hNF hMin
  have hG6 : ∀ g : Fin m₀ → ZMod 2,
      (∀ v : Fin n₀, (∑ e : Fin m₀, ((if t₀ e = v then g e else (0 : ZMod 2)) +
        (if h₀ e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)) →
      (∃ e : Fin m₀, g e ≠ (0 : ZMod 2)) →
      6 ≤ ((Finset.univ : Finset (Fin m₀)).filter (fun e : Fin m₀ => g e ≠ (0 : ZMod 2))).card :=
    fun g hg hne => le_trans (by decide : 6 ≤ 10) (hG10 g hg hne)
  have hNoOdd4 : ¬ ∃ (c : Fin m₀ → Fin 4) (Z : Finset (Fin n₀)),
      ((∀ v : Fin n₀,
          ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (1 : Fin 4) ∧ t₀ e = v)).card +
          ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (1 : Fin 4) ∧ h₀ e = v)).card = 1) ∧
        (∀ v : Fin n₀, v ∉ Z →
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (2 : Fin 4) ∧ t₀ e = v)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (2 : Fin 4) ∧ h₀ e = v)).card = 1) ∧
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (0 : Fin 4) ∧ t₀ e = v)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (0 : Fin 4) ∧ h₀ e = v)).card) +
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (3 : Fin 4) ∧ t₀ e = v)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (3 : Fin 4) ∧ h₀ e = v)).card) = 1) ∧
        (∀ z ∈ Z,
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (2 : Fin 4) ∧ t₀ e = z)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (2 : Fin 4) ∧ h₀ e = z)).card = 0) ∧
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (0 : Fin 4) ∧ t₀ e = z)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (0 : Fin 4) ∧ h₀ e = z)).card = 1) ∧
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (3 : Fin 4) ∧ t₀ e = z)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (3 : Fin 4) ∧ h₀ e = z)).card = 1)) ∧
        (∀ e : Fin m₀, c e = (0 : Fin 4) → ¬ (t₀ e ∈ Z ↔ h₀ e ∈ Z)) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (fun x y => ∃ e : Fin m₀, c e ≠ (1 : Fin 4) ∧
          ((t₀ e = x ∧ h₀ e = y) ∨ (h₀ e = x ∧ t₀ e = y))) z₁ z₂ → z₁ = z₂)) ∧
      Z.card ≤ 4 := by
    rintro ⟨c, Z, hC, hZ⟩
    exact hNF (Conjectures.FiveFlow.MazzuoccoloSteffenOddnessFour (Fin n₀) (Fin m₀) t₀ h₀ hCl hCu hCyc6 hG6 ⟨c, Z, hC, hZ⟩)
  have hNoOdd6 : ¬ (∀ S : Finset (Fin n₀),
      (∃ g : Fin m₀ → ZMod 2, (∃ e : Fin m₀, g e ≠ (0 : ZMod 2)) ∧
        (∀ e : Fin m₀, g e ≠ (0 : ZMod 2) → t₀ e ∈ S ∧ h₀ e ∈ S) ∧
        (∀ v : Fin n₀, (∑ e : Fin m₀, ((if t₀ e = v then g e else (0 : ZMod 2)) +
          (if h₀ e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2))) →
      (∃ g : Fin m₀ → ZMod 2, (∃ e : Fin m₀, g e ≠ (0 : ZMod 2)) ∧
        (∀ e : Fin m₀, g e ≠ (0 : ZMod 2) → t₀ e ∈ Finset.univ \ S ∧ h₀ e ∈ Finset.univ \ S) ∧
        (∀ v : Fin n₀, (∑ e : Fin m₀, ((if t₀ e = v then g e else (0 : ZMod 2)) +
          (if h₀ e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2))) →
      12 ≤ ((Finset.univ : Finset (Fin m₀)).filter (fun e : Fin m₀ => ¬ (t₀ e ∈ S ↔ h₀ e ∈ S))).card) ∨
    ¬ ∃ (c : Fin m₀ → Fin 4) (Z : Finset (Fin n₀)),
      ((∀ v : Fin n₀,
          ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (1 : Fin 4) ∧ t₀ e = v)).card +
          ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (1 : Fin 4) ∧ h₀ e = v)).card = 1) ∧
        (∀ v : Fin n₀, v ∉ Z →
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (2 : Fin 4) ∧ t₀ e = v)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (2 : Fin 4) ∧ h₀ e = v)).card = 1) ∧
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (0 : Fin 4) ∧ t₀ e = v)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (0 : Fin 4) ∧ h₀ e = v)).card) +
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (3 : Fin 4) ∧ t₀ e = v)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (3 : Fin 4) ∧ h₀ e = v)).card) = 1) ∧
        (∀ z ∈ Z,
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (2 : Fin 4) ∧ t₀ e = z)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (2 : Fin 4) ∧ h₀ e = z)).card = 0) ∧
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (0 : Fin 4) ∧ t₀ e = z)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (0 : Fin 4) ∧ h₀ e = z)).card = 1) ∧
          (((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (3 : Fin 4) ∧ t₀ e = z)).card +
           ((Finset.univ : Finset (Fin m₀)).filter (fun e => c e = (3 : Fin 4) ∧ h₀ e = z)).card = 1)) ∧
        (∀ e : Fin m₀, c e = (0 : Fin 4) → ¬ (t₀ e ∈ Z ↔ h₀ e ∈ Z)) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (fun x y => ∃ e : Fin m₀, c e ≠ (1 : Fin 4) ∧
          ((t₀ e = x ∧ h₀ e = y) ∨ (h₀ e = x ∧ t₀ e = y))) z₁ z₂ → z₁ = z₂)) ∧
      Z.card ≤ 6 := by
    by_cases h12 : ∀ S : Finset (Fin n₀),
        (∃ g : Fin m₀ → ZMod 2, (∃ e : Fin m₀, g e ≠ (0 : ZMod 2)) ∧
          (∀ e : Fin m₀, g e ≠ (0 : ZMod 2) → t₀ e ∈ S ∧ h₀ e ∈ S) ∧
          (∀ v : Fin n₀, (∑ e : Fin m₀, ((if t₀ e = v then g e else (0 : ZMod 2)) +
            (if h₀ e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2))) →
        (∃ g : Fin m₀ → ZMod 2, (∃ e : Fin m₀, g e ≠ (0 : ZMod 2)) ∧
          (∀ e : Fin m₀, g e ≠ (0 : ZMod 2) → t₀ e ∈ Finset.univ \ S ∧ h₀ e ∈ Finset.univ \ S) ∧
          (∀ v : Fin n₀, (∑ e : Fin m₀, ((if t₀ e = v then g e else (0 : ZMod 2)) +
            (if h₀ e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2))) →
        12 ≤ ((Finset.univ : Finset (Fin m₀)).filter (fun e : Fin m₀ => ¬ (t₀ e ∈ S ↔ h₀ e ∈ S))).card
    · right
      rintro ⟨c, Z, hC, hZ⟩
      exact hNF ((Conjectures.FiveFlow.OddnessSixFourProfileScreen (Fin n₀) (Fin m₀) t₀ h₀ c Z hCu hCyc6 hC hZ).2 h12)
    · exact Or.inl h12
  exact hNF (hHyp (Fin n₀) (Fin m₀) t₀ h₀ hCl hCu hCyc6 hG10 hNoOdd4 hNoOdd6)
