import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdPower

namespace Od13
open Finset Primrec AP.Q

theorem iterate_exists {X : Type} [Primcodable X]
    (D k : X → ℕ) (a : X → ℕ → ℕ → ℤ) (b : X → ℕ → ℤ)
    (hD : Primrec D) (hk : Primrec k)
    (ha : Primrec (fun t : X × ℕ × ℕ => a t.1 t.2.1 t.2.2)) (hb : Primrec₂ b) :
    ∃ z : X → ℕ → ℕ → ℤ, (∀ x i, i < D x → z x 0 i = b x i) ∧
      (∀ x n i, i < D x → z x (n+1) i =
        ∑ j ∈ range (D x), a x i j * z x n j) ∧
      Primrec₂ (fun x n => ∑ i ∈ range (k x), z x n i * z x n i) := by
  let row (x : X) (l : List ℤ) (i : ℕ) := ∑ j ∈ range (D x), a x i j * l.getD j 0
  have hr : Primrec₂ (fun p : X × List ℤ => row p.1 p.2) := by
    have hm : Primrec₂ (fun t : (X × List ℤ) × ℕ => fun j : ℕ =>
        a t.1.1 t.2 j * t.1.2.getD j 0) :=
      (pr_zmul.comp
        (ha.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp fst) snd)))
        ((list_getD 0).comp (snd.comp (fst.comp fst)) snd)).to₂
    exact (pr_sum (hD.comp (fst.comp fst)) hm).to₂
  have hs : Primrec₂ (fun x : X => fun l : List ℤ => tab (D x) (row x l)) :=
    (pr_tab (hD.comp fst) hr).to₂
  let v (x : X) (n : ℕ) := n.rec (motive := fun _ => List ℤ) (tab (D x) (b x))
    (fun _ l => tab (D x) (row x l))
  have hv : Primrec₂ v :=
    nat_rec (pr_tab hD hb) (g := fun x p => tab (D x) (row x p.2))
      (hs.comp fst (snd.comp snd)).to₂
  let z (x : X) (n i : ℕ) := (v x n).getD i 0
  have hz : Primrec₂ (fun t : X × ℕ => z t.1 t.2) :=
    ((list_getD 0).comp (hv.comp (fst.comp fst) (snd.comp fst)) snd).to₂
  refine ⟨z, fun x i hi => tab_at hi (b x), fun x n i hi => tab_at hi (row x (v x n)), ?_⟩
  have hsq : Primrec₂ (fun t : X × ℕ => fun i => z t.1 t.2 i * z t.1 t.2 i) :=
    (pr_zmul.comp (hz.comp fst snd) (hz.comp fst snd)).to₂
  exact (pr_sum (hk.comp fst) hsq).to₂

end Od13
