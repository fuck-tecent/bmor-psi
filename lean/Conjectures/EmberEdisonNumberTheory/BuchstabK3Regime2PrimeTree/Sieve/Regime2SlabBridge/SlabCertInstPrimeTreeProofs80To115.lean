import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData80To115
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs80To115Leaves80To85
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs80To115Leaves90To95
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs80To115Leaves100To105
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs80To115Leaves110To115

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

lemma oddPrimeNode80To95_ok : checkOddPrimeTree oddPrimeNode80To95 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode80To95Summary oddPrimeNode80To85 oddPrimeNode90To95
    (by decide) rfl oddPrimeNode80To85_ok oddPrimeNode90To95_ok

def oddPrimeNode80To95PrimeParts : List (List ℕ) :=
  oddPrimeNode80To85PrimeParts ++ oddPrimeNode90To95PrimeParts

lemma oddPrimeNode80To95_primes :
    (treeFlatten oddPrimeNode80To95).map (·.p) = oddPrimeNode80To95PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode80To95Summary oddPrimeNode80To85 oddPrimeNode90To95
    oddPrimeNode80To85PrimeParts oddPrimeNode90To95PrimeParts
    oddPrimeNode80To85_primes oddPrimeNode90To95_primes

lemma oddPrimeNode100To115_ok : checkOddPrimeTree oddPrimeNode100To115 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode100To115Summary oddPrimeNode100To105 oddPrimeNode110To115
    (by decide) rfl oddPrimeNode100To105_ok oddPrimeNode110To115_ok

def oddPrimeNode100To115PrimeParts : List (List ℕ) :=
  oddPrimeNode100To105PrimeParts ++ oddPrimeNode110To115PrimeParts

lemma oddPrimeNode100To115_primes :
    (treeFlatten oddPrimeNode100To115).map (·.p) = oddPrimeNode100To115PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode100To115Summary oddPrimeNode100To105 oddPrimeNode110To115
    oddPrimeNode100To105PrimeParts oddPrimeNode110To115PrimeParts
    oddPrimeNode100To105_primes oddPrimeNode110To115_primes

lemma oddPrimeNode80To115_ok : checkOddPrimeTree oddPrimeNode80To115 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode80To115Summary oddPrimeNode80To95 oddPrimeNode100To115
    (by decide) rfl oddPrimeNode80To95_ok oddPrimeNode100To115_ok

def oddPrimeNode80To115PrimeParts : List (List ℕ) :=
  oddPrimeNode80To95PrimeParts ++ oddPrimeNode100To115PrimeParts

lemma oddPrimeNode80To115_primes :
    (treeFlatten oddPrimeNode80To115).map (·.p) = oddPrimeNode80To115PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode80To115Summary oddPrimeNode80To95 oddPrimeNode100To115
    oddPrimeNode80To95PrimeParts oddPrimeNode100To115PrimeParts
    oddPrimeNode80To95_primes oddPrimeNode100To115_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
