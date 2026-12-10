import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeUnramAssembly
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeUnramCore

/-!
N3: the Jacobian quotient of any `(n+1, n)` presentation of `B[1/g]` is formally unramified
when every prime is a rank-one smooth point or a geometric node.
-/

namespace ParshinFibre.NodeUnram

theorem unramStmt : ParshinFibre.NodeSpec.UnramStmt := by
  apply unramStmt_of_nodeCore
  intro A B _ _ _ g m Pr Q _ hg hnode
  exact node_core g Pr Q hg hnode

end ParshinFibre.NodeUnram
