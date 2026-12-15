import Conjectures.Erdos.Oai14Nagell.Squares.Conclusion
import Conjectures.Erdos.Oai14Repunit
import Conjectures.Erdos.Oai14Nagell.Assembly
import Conjectures.Erdos.Oai14Nagell.Squares.Conclusion
import Conjectures.Erdos.Oai14Nagell.Cubes.Classification
import Conjectures.Erdos.Oai14Nagell.Gaussian.Conclusion
import Conjectures.Erdos.Oai14Nagell.Five

theorem Conjectures.Erdos.Oai14Nagell : (by
  classical
  exact
    let N := fun x n : ℕ => ∑ j ∈ Finset.range n, x^j
    ∀ x y n q : ℕ, 1 < x → 1 < y → 2 < n → 2 ≤ q →
    (N x n = y^q ↔ (x,y,n,q) = (3,11,5,2) ∨ (x,y,n,q) = (7,20,4,2) ∨ (x,y,n,q) = (18,7,3,3))) := by
  classical
  change ∀ x y n q : ℕ, 1< x → 1< y → 2< n → 2≤ q →
    (NagellAssembly.repunit x n=y^q ↔ NagellAssembly.Listed x y n q)
  apply NagellAssembly.all_from_branches
  · exact Conjectures.Erdos.Oai14Repunit
  · exact NagellSquares.classify
  · exact NagellCubes.three_final
  · intro x y p hx hy hp h3 he
    exact NagellProof.no_four_eight (n:=4) hx hy hp h3 (Or.inl rfl) he
  · intro x y p hx hy hp h3 he
    exact NagellProof.no_five hx hy hp h3 he
  · intro x y p hx hy hp h3 he
    exact NagellProof.no_seven hx hy hp h3 he
  · intro x y p hx hy hp h3 he
    exact NagellProof.no_four_eight (n:=8) hx hy hp h3 (Or.inr rfl) he
  · intro x y p hx hy hp h3 he
    exact NagellProof.no_eleven hx hy hp h3 he
