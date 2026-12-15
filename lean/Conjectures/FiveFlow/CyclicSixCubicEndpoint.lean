import Mathlib
import Conjectures.FiveFlow.IntegerModularEquivalence
import Conjectures.FiveFlow.CubicSplittingReduction
import Conjectures.FiveFlow.KocholFiveCutReduction

theorem Conjectures.FiveFlow.CyclicSixCubicEndpoint : (by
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
  let CycConn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, HasCycle V E t h S →
      HasCycle V E t h ((Finset.univ : Finset V) \ S) → k ≤ (Cut V E t h S).card
  let GirthGe (V E : Type) [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      k ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  exact (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Closed V E t h → Cubic V E t h → CycConn V E 6 t h → GirthGe V E 6 t h → Full V E t h) →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r)) := by
  classical
  dsimp only
  intro hHyp V E _ _ _ _ t h hAlt
  have hIM := Conjectures.FiveFlow.IntegerModularEquivalence V E t h
  dsimp only at hIM
  rw [hIM]
  by_contra hNotFull
  have hCS := Conjectures.FiveFlow.CubicSplittingReduction V E t h
  dsimp only at hCS
  have hExCounter : ∃ n : ℕ, ∃ (m : ℕ) (t' h' : Fin m → Fin n),
      (∀ S : Finset (Fin n), ((Finset.univ : Finset (Fin m)).filter (fun e => ¬ (t' e ∈ S ↔ h' e ∈ S))).card ≠ 1) ∧
      (∀ v : Fin n, ((Finset.univ : Finset (Fin m)).filter (fun e => t' e = v)).card +
        ((Finset.univ : Finset (Fin m)).filter (fun e => h' e = v)).card = 3) ∧
      ¬ ∃ f : Fin m → ZMod 5,
        (∀ v : Fin n, ∑ e : Fin m, ((if t' e = v then f e else 0) - (if h' e = v then f e else 0)) = 0) ∧
        ∀ e : Fin m, f e ≠ 0 := by
    obtain ⟨n₀, m₀, t₀, h₀, hC0, hCub0, hNF0⟩ := hCS hAlt hNotFull
    exact ⟨n₀, m₀, t₀, h₀, hC0, hCub0, hNF0⟩
  let n := Nat.find hExCounter
  obtain ⟨m, t', h', hClosed, hCubic, hNF⟩ := Nat.find_spec hExCounter
  have hMin : ∀ (n' m' : ℕ) (t'' h'' : Fin m' → Fin n'),
      n' < n →
      (∀ S : Finset (Fin n'), ((Finset.univ : Finset (Fin m')).filter (fun e => ¬ (t'' e ∈ S ↔ h'' e ∈ S))).card ≠ 1) →
      (∀ v : Fin n', ((Finset.univ : Finset (Fin m')).filter (fun e => t'' e = v)).card +
        ((Finset.univ : Finset (Fin m')).filter (fun e => h'' e = v)).card = 3) →
      ∃ f : Fin m' → ZMod 5,
        (∀ v : Fin n', ∑ e : Fin m', ((if t'' e = v then f e else 0) - (if h'' e = v then f e else 0)) = 0) ∧
        ∀ e : Fin m', f e ≠ 0 := by
    intro n' m' t'' h'' hlt hCl' hCub'
    by_contra hNF'
    exact Nat.find_min hExCounter hlt ⟨m', t'', h'', hCl', hCub', hNF'⟩
  have hK := Conjectures.FiveFlow.KocholFiveCutReduction n m t' h'
  dsimp only at hK
  obtain ⟨hCyc6, hGirth6⟩ := hK hClosed hCubic hNF hMin
  exact hNF (hHyp (Fin n) (Fin m) t' h' hClosed hCubic hCyc6 hGirth6)
