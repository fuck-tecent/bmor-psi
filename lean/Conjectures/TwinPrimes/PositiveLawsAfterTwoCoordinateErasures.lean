import Conjectures.TwinPrimes.PositiveLawsAfterTwoCoordinateErasures.Projection
import Conjectures.TwinPrimes.PositiveLawsAfterTwoCoordinateErasures.Pivot
import Conjectures.TwinPrimes.PositiveLawsAfterTwoCoordinateErasures.Majority
import Conjectures.TwinPrimes.PositiveLawsAfterTwoCoordinateErasures.Labels


theorem Conjectures.TwinPrimes.PositiveLawsAfterTwoCoordinateErasures : (by
  classical
  exact
    let study := fun (m : ℕ) (q : Fin m → ℕ) (A : Finset ((i : Fin m) → Fin (q i))) =>
     let N := ∏ i, q i
     let E := fun g : ((i : Fin m) → Fin (q i)) → ℝ => (∑ x, g x)/(N:ℝ)
     let P := fun (S : Finset (Fin m)) (x : (i : Fin m) → Fin (q i)) =>
      E (fun y => if (fun i => if i ∈ S then y i else x i) ∈ A then (N:ℝ)/A.card else 0) - 1
     let good := A.Nonempty ∧ (∀ S : Finset (Fin m), S.card=3 → ∀ x, P S x=0) ∧ (∀ i, E (fun x => P {i} x^2) ≤ 1)
     let d := fun i j => E (fun x => |P {i,j} x|)/2
     let r := Real.sqrt ((m:ℝ)-1)
     let J := fun i => (Finset.univ : Finset (Fin m)).erase i
     let val := fun i => (∑ j ∈ J i, d i j)/((m:ℝ)-1)
     let eq := fun i => (∀ x, P {i} x=∑ j ∈ J i, P {i,j} x) ∧ (∀ j ∈ J i, ∀ x, |P {i,j} x|=1/r)
     (good, (∀ i, val i ≤ 1/(2*r) ∧ (val i=1/(2*r) ↔ eq i)), (2*A.card=N ∧ ∃ i, val i=1/(2*r)), d)
    (∀ m q A, 3 ≤ m → (study m q A).1 → (study m q A).2.1) ∧
    (∀ r : ℕ, 1 ≤ r → ∃ q A, (study (4^r+1) q A).1 ∧ (study (4^r+1) q A).2.2.1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ (m : ℕ) (q : Fin m → ℕ) (A : Finset ((i : Fin m) → Fin (q i))),
     M ≤ m ∧ 3 ≤ m ∧ (study m q A).1 ∧ ∀ i j, i ≠ j → 1-ε ≤ Real.sqrt (2*Real.pi*m)*(study m q A).2.2.2 i j) := by
  classical
  refine ⟨fun m q A hm hg => Erased.upper A hm hg,?_,?_⟩
  · intro r hr
    obtain ⟨q,A,hg,hcard,i,ht⟩ := Erased.pivot r hr
    have hp : 4^1 ≤ (4:ℕ)^r := Nat.pow_le_pow_right (by norm_num) hr
    exact ⟨q,A,hg,hcard,i,((Erased.upper A (by omega) hg) i).2.mpr ht⟩
  · intro ε he M
    obtain ⟨k,hM,hm,hh⟩ := Erased.asymptotic ε he M
    obtain ⟨W,hc,hb⟩ := Erased.majority k
    have hw : 0 < (W.card:ℝ) := by
      have h0 : 0 < 2*W.card := hc.symm ▸ (by positivity : 0 < (2:ℕ)^(2*k+1))
      exact_mod_cast (show 0 < W.card by omega)
    refine ⟨2*k+1,Erased.sizes _,Erased.accepted W,hM,hm,Erased.all_good hm hw hc,?_⟩
    intro i j hij
    change 1-ε ≤ Real.sqrt (2*Real.pi*((2*k+1:ℕ):ℝ)) * Erased.dist (Erased.accepted W) i j
    rw [Erased.pair_score hm hw hb hij]
    exact hh
