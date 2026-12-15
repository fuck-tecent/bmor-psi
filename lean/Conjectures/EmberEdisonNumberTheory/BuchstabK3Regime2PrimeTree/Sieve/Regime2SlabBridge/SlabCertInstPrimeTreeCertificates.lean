import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs00To35
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs40To75
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs80To115
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs120To155
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs160To195
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs200To235
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs240To275
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeProofs280To315

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

lemma oddPrimeNode00To75_ok : checkOddPrimeTree oddPrimeNode00To75 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode00To75Summary oddPrimeNode00To35 oddPrimeNode40To75
    (by decide) rfl oddPrimeNode00To35_ok oddPrimeNode40To75_ok

def oddPrimeNode00To75PrimeParts : List (List ℕ) :=
  oddPrimeNode00To35PrimeParts ++ oddPrimeNode40To75PrimeParts

lemma oddPrimeNode00To75_primes :
    (treeFlatten oddPrimeNode00To75).map (·.p) = oddPrimeNode00To75PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode00To75Summary oddPrimeNode00To35 oddPrimeNode40To75
    oddPrimeNode00To35PrimeParts oddPrimeNode40To75PrimeParts
    oddPrimeNode00To35_primes oddPrimeNode40To75_primes

lemma oddPrimeNode80To155_ok : checkOddPrimeTree oddPrimeNode80To155 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode80To155Summary oddPrimeNode80To115 oddPrimeNode120To155
    (by decide) rfl oddPrimeNode80To115_ok oddPrimeNode120To155_ok

def oddPrimeNode80To155PrimeParts : List (List ℕ) :=
  oddPrimeNode80To115PrimeParts ++ oddPrimeNode120To155PrimeParts

lemma oddPrimeNode80To155_primes :
    (treeFlatten oddPrimeNode80To155).map (·.p) = oddPrimeNode80To155PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode80To155Summary oddPrimeNode80To115 oddPrimeNode120To155
    oddPrimeNode80To115PrimeParts oddPrimeNode120To155PrimeParts
    oddPrimeNode80To115_primes oddPrimeNode120To155_primes

lemma oddPrimeNode00To155_ok : checkOddPrimeTree oddPrimeNode00To155 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode00To155Summary oddPrimeNode00To75 oddPrimeNode80To155
    (by decide) rfl oddPrimeNode00To75_ok oddPrimeNode80To155_ok

def oddPrimeNode00To155PrimeParts : List (List ℕ) :=
  oddPrimeNode00To75PrimeParts ++ oddPrimeNode80To155PrimeParts

lemma oddPrimeNode00To155_primes :
    (treeFlatten oddPrimeNode00To155).map (·.p) = oddPrimeNode00To155PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode00To155Summary oddPrimeNode00To75 oddPrimeNode80To155
    oddPrimeNode00To75PrimeParts oddPrimeNode80To155PrimeParts
    oddPrimeNode00To75_primes oddPrimeNode80To155_primes

lemma oddPrimeNode160To235_ok : checkOddPrimeTree oddPrimeNode160To235 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode160To235Summary oddPrimeNode160To195 oddPrimeNode200To235
    (by decide) rfl oddPrimeNode160To195_ok oddPrimeNode200To235_ok

def oddPrimeNode160To235PrimeParts : List (List ℕ) :=
  oddPrimeNode160To195PrimeParts ++ oddPrimeNode200To235PrimeParts

lemma oddPrimeNode160To235_primes :
    (treeFlatten oddPrimeNode160To235).map (·.p) = oddPrimeNode160To235PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode160To235Summary oddPrimeNode160To195 oddPrimeNode200To235
    oddPrimeNode160To195PrimeParts oddPrimeNode200To235PrimeParts
    oddPrimeNode160To195_primes oddPrimeNode200To235_primes

lemma oddPrimeNode240To315_ok : checkOddPrimeTree oddPrimeNode240To315 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode240To315Summary oddPrimeNode240To275 oddPrimeNode280To315
    (by decide) rfl oddPrimeNode240To275_ok oddPrimeNode280To315_ok

def oddPrimeNode240To315PrimeParts : List (List ℕ) :=
  oddPrimeNode240To275PrimeParts ++ oddPrimeNode280To315PrimeParts

lemma oddPrimeNode240To315_primes :
    (treeFlatten oddPrimeNode240To315).map (·.p) = oddPrimeNode240To315PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode240To315Summary oddPrimeNode240To275 oddPrimeNode280To315
    oddPrimeNode240To275PrimeParts oddPrimeNode280To315PrimeParts
    oddPrimeNode240To275_primes oddPrimeNode280To315_primes

lemma oddPrimeNode160To315_ok : checkOddPrimeTree oddPrimeNode160To315 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode160To315Summary oddPrimeNode160To235 oddPrimeNode240To315
    (by decide) rfl oddPrimeNode160To235_ok oddPrimeNode240To315_ok

def oddPrimeNode160To315PrimeParts : List (List ℕ) :=
  oddPrimeNode160To235PrimeParts ++ oddPrimeNode240To315PrimeParts

lemma oddPrimeNode160To315_primes :
    (treeFlatten oddPrimeNode160To315).map (·.p) = oddPrimeNode160To315PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode160To315Summary oddPrimeNode160To235 oddPrimeNode240To315
    oddPrimeNode160To235PrimeParts oddPrimeNode240To315PrimeParts
    oddPrimeNode160To235_primes oddPrimeNode240To315_primes

lemma oddPrimeTree_ok : checkOddPrimeTree oddPrimeTree = true :=
  checkOddPrimeTree_node_ok oddPrimeTreeSummary oddPrimeNode00To155 oddPrimeNode160To315
    (by decide) rfl oddPrimeNode00To155_ok oddPrimeNode160To315_ok

def oddPrimeTreePrimeParts : List (List ℕ) :=
  oddPrimeNode00To155PrimeParts ++ oddPrimeNode160To315PrimeParts

lemma oddPrimeTree_primes :
    (treeFlatten oddPrimeTree).map (·.p) = oddPrimeTreePrimeParts.flatten :=
  treeFlatten_map_node oddPrimeTreeSummary oddPrimeNode00To155 oddPrimeNode160To315
    oddPrimeNode00To155PrimeParts oddPrimeNode160To315PrimeParts
    oddPrimeNode00To155_primes oddPrimeNode160To315_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
