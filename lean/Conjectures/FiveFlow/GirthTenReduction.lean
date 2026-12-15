import Conjectures.FiveFlow.KocholFiveCutReduction
import Conjectures.FiveFlow.FarkasCycleEliminationBridge
import Conjectures.FiveFlow.SixCycleFarkasCertificate
import Conjectures.FiveFlow.SevenCycleFarkasCertificate
import Conjectures.FiveFlow.EightCycleFarkasCertificate
import Conjectures.FiveFlow.NineCycleFarkasCertificate

theorem Conjectures.FiveFlow.GirthTenReduction : (by
  classical
  let K : Type := ZMod 5
  let BI (n m : ℕ) (t h : Fin m → Fin n) (f : Fin m → K) (x : Fin n) : K :=
    ∑ e : Fin m, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∃ f : Fin m → K, (∀ v : Fin n, BI n m t h f v = (0 : K)) ∧ ∀ e : Fin m, f e ≠ (0 : K)
  let Cut (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun e : Fin m => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 1
  let Deg (n m : ℕ) (t h : Fin m → Fin n) (v : Fin n) : ℕ :=
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => t e = v)).card +
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => h e = v)).card
  let Cubic (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ v : Fin n, Deg n m t h v = 3
  let Circ2 (n m : ℕ) (t h : Fin m → Fin n) (g : Fin m → ZMod 2) : Prop :=
    ∀ v : Fin n, (∑ e : Fin m, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let HasCycle (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Prop :=
    ∃ g : Fin m → ZMod 2, (∃ e : Fin m, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : Fin m, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 n m t h g
  let CycConn (n m : ℕ) (r : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ S : Finset (Fin n), HasCycle n m t h S →
      HasCycle n m t h ((Finset.univ : Finset (Fin n)) \ S) → r ≤ (Cut n m t h S).card
  let GirthGe (n m : ℕ) (r : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ g : Fin m → ZMod 2, Circ2 n m t h g → (∃ e : Fin m, g e ≠ (0 : ZMod 2)) →
      r ≤ ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => g e ≠ (0 : ZMod 2))).card
  exact ∀ (n m : ℕ) (t h : Fin m → Fin n),
    Closed n m t h → Cubic n m t h → ¬ Full n m t h →
    (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
      n' < n → Closed n' m' t' h' → Cubic n' m' t' h' → Full n' m' t' h') →
    CycConn n m 6 t h ∧ GirthGe n m 10 t h) := by
  classical
  dsimp only
  intro n m t h hcl hcu hnf hmin
  have h6 := Conjectures.FiveFlow.KocholFiveCutReduction n m t h hcl hcu hnf hmin
  have hbr := Conjectures.FiveFlow.FarkasCycleEliminationBridge
  have h7 := hbr n m 6 t h (by decide) (by decide) hcl hcu h6.1 h6.2 hnf hmin
    Conjectures.FiveFlow.SixCycleFarkasCertificate
  have h8 := hbr n m 7 t h (by decide) (by decide) hcl hcu h6.1 h7 hnf hmin
    Conjectures.FiveFlow.SevenCycleFarkasCertificate
  have h9 := hbr n m 8 t h (by decide) (by decide) hcl hcu h6.1 h8 hnf hmin
    Conjectures.FiveFlow.EightCycleFarkasCertificate
  have h10 := hbr n m 9 t h (by decide) (by decide) hcl hcu h6.1 h9 hnf hmin
    Conjectures.FiveFlow.NineCycleFarkasCertificate
  exact ⟨h6.1, h10⟩
