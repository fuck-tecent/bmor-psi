import Conjectures.TwinPrimes.SharpPartnerCountsForConditionalSquareMeansOnProducts.Decomposition
import Conjectures.TwinPrimes.SharpPartnerCountsForConditionalSquareMeansOnProducts.Cliques
import Conjectures.TwinPrimes.SharpPartnerCountsForConditionalSquareMeansOnProducts.Bounds


theorem Conjectures.TwinPrimes.SharpPartnerCountsForConditionalSquareMeansOnProducts : (by
  classical
  exact
    ∀ m K : ℕ, 3 ≤ K → K ≤ m →
    let U := (Finset.univ : Finset (Fin m))
    let X := fun (q : Fin m → ℕ) (p : (i : Fin m) → Fin (q i) → ℝ)
     (f : ((i : Fin m) → Fin (q i)) → ℝ) (S : Finset (Fin m)) =>
     let E := fun g : ((i : Fin m) → Fin (q i)) → ℝ => ∑ x, g x * ∏ i, p i (x i)
     E (fun x => (E (fun y => f (fun i => if i ∈ S then y i else x i)))^2)
    let val := fun (a : Finset (Fin m) → ℝ) (S : Finset (Fin m)) => ∑ T ∈ U.powerset, if S ⊆ T then a T else 0
    let feasible := fun (ε : ℝ) (a : Finset (Fin m) → ℝ) => (∀ T, 0 ≤ a T) ∧ (∀ i, val a {i} ≤ 1) ∧ ∀ S, S.card=K → val a S ≤ ε
    (∀ (q : Fin m → ℕ) (p : (i : Fin m) → Fin (q i) → ℝ) f, (∀ i, (∀ x, 0 ≤ p i x) ∧ (∑ x, p i x)=1) → ∃ a, (∀ T, 0 ≤ a T) ∧ X q p f=val a) ∧
    (∀ a : Finset (Fin m) → ℝ, (∀ T, 0 ≤ a T) → ∃ f, X (fun _ => 2) (fun _ _ => 1/2) f=val a) ∧
    (∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ i : Fin m, ∀ D : Finset (Fin m), i ∉ D → D.Nonempty →
     let r := K-1
     let d := D.card
     let V := ε*Nat.choose d r
     let low := d < r ∨ ε=1
     ∃ t : ℕ, (¬low → r-1 ≤ t ∧ t < d ∧ (Nat.choose t r:ℝ) ≤ V ∧ V < Nat.choose (t+1) r) ∧
     let B := if low then (1:ℝ) else ((t:ℝ)+(V-Nat.choose t r)/Nat.choose t (r-1))/d
     IsGreatest {x : ℝ | ∃ a, feasible ε a ∧ ∀ j ∈ D, x ≤ val a {i,j}} B ∧
     ∀ a, feasible ε a →
     ((∀ j ∈ D, B ≤ val a {i,j}) ↔ (val a {i}=1 ∧
     (∀ T, i ∈ T → 0 < a T → (if low then D ⊆ T else (T ∩ D).card=t ∨ (T ∩ D).card=t+1)) ∧
     (¬low → (∀ S ∈ D.powersetCard r, val a (insert i S)=ε) ∧ (∀ j ∈ D, ∀ k ∈ D, val a {i,j}=val a {i,k})))) ) ∧
    ∀ G : Fin m → Fin m → Prop, (∀ i, ¬G i i) → (∀ i j, G i j → G j i) → (∃ i j, G i j) →
    let aut := fun f : Equiv.Perm (Fin m) => ∀ i j, (G i j ↔ G (f i) (f j))
    (∀ i j, ∃ f, aut f ∧ f i=j) →
    (∀ i j u v, G i j → G u v → ∃ f, aut f ∧ ((f i=u ∧ f j=v) ∨ (f i=v ∧ f j=u))) →
    let C := U.powerset.filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G i j)
    let s := min (K-1) (C.sup Finset.card)
    let Δ := U.sup (fun i => (U.filter (G i)).card)
    let B := ((s:ℝ)-1)/Δ
    let ok := fun a => feasible 0 a ∧ ∀ i j, i ≠ j → ¬G i j → val a {i,j}=0
    IsGreatest {x : ℝ | ∃ a, ok a ∧ ∀ i j, G i j → x ≤ val a {i,j}} B ∧
    ∀ a, ok a → ((∀ i j, G i j → B ≤ val a {i,j}) ↔
     ((∀ T : Finset (Fin m), T.Nonempty → 0 < a T → T.card=s) ∧ (∀ i, val a {i}=1) ∧ ∀ i j, G i j → val a {i,j}=B))) := by
  classical
  intro m K hK hKm
  exact ⟨PartnerCounts.forward,PartnerCounts.backward,
    PartnerCounts.local_bound hK,PartnerCounts.graph hK hKm⟩
