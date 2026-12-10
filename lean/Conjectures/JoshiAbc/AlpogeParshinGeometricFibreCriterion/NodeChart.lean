import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartAssembly
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartLci
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeGeomToAlg
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeFibreGens
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeUnram

/-!
# The node chart (PG3)

Assembled from N1, N2f and N3.
-/

namespace ParshinFibre

theorem nodeChart_of_fibreGen_unram (h2 : NodeSpec.FibreGenStmt) (h3 : NodeSpec.UnramStmt) :
    NodeChartStmt :=
  NodeSpec.nodeChart_of_blocks NodeGeomToAlg.geomToAlg (NodeSpec.lci_of_fibreGen h2) h3

theorem nodeChart : NodeChartStmt :=
  nodeChart_of_fibreGen_unram NodeFibre.fibreGen NodeUnram.unramStmt

end ParshinFibre
