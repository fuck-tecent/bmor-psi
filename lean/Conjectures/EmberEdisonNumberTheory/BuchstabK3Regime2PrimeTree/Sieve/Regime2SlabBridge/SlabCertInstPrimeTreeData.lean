import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData00To35
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData40To75
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData80To115
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData120To155
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData160To195
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData200To235
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData240To275
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData280To315

namespace BuchstabSwitching.SieveInst

namespace PrimeTreeData

def oddPrimeNode00To75Summary : TreeSummary :=
  ⟨3, 5717, 752, ⟨40472038904602411197, 8128⟩, ⟨5038516154537483702, 8128⟩, ⟨6918392927056600075, 8128⟩, ⟨827376283138375460005641, 8109⟩, ⟨827376283138375493620360, 8109⟩⟩

def oddPrimeNode00To75 : OddPrimeTree :=
  .node oddPrimeNode00To75Summary oddPrimeNode00To35 oddPrimeNode40To75

def oddPrimeNode80To155Summary : TreeSummary :=
  ⟨5737, 12479, 736, ⟨1576150311434414629, 8128⟩, ⟨192379152322091, 8128⟩, ⟨192403802518740, 8128⟩, ⟨1109915312963777326194317, 8112⟩, ⟨1109915312963777370484260, 8112⟩⟩

def oddPrimeNode80To155 : OddPrimeTree :=
  .node oddPrimeNode80To155Summary oddPrimeNode80To115 oddPrimeNode120To155

def oddPrimeNode00To155Summary : TreeSummary :=
  ⟨3, 12479, 1488, ⟨42048189216036825826, 8128⟩, ⟨5038708533689805793, 8128⟩, ⟨6918585330859118815, 8128⟩, ⟨759614520046457535566967, 8109⟩, ⟨759614520046457596740233, 8109⟩⟩

def oddPrimeNode00To155 : OddPrimeTree :=
  .node oddPrimeNode00To155Summary oddPrimeNode00To75 oddPrimeNode80To155

def oddPrimeNode160To235Summary : TreeSummary :=
  ⟨12487, 19609, 736, ⟨863009577916121870, 8128⟩, ⟨55802854677629, 8128⟩, ⟨55806524796018, 8128⟩, ⟨1153668490944590982012998, 8112⟩, ⟨1153668490944591028046419, 8112⟩⟩

def oddPrimeNode160To235 : OddPrimeTree :=
  .node oddPrimeNode160To235Summary oddPrimeNode160To195 oddPrimeNode200To235

def oddPrimeNode240To315Summary : TreeSummary :=
  ⟨19661, 26993, 736, ⟨587748730690817581, 8128⟩, ⟨25659129541149, 8128⟩, ⟨25660259226317, 8128⟩, ⟨1171013478574798174514708, 8112⟩, ⟨1171013478574798221239280, 8112⟩⟩

def oddPrimeNode240To315 : OddPrimeTree :=
  .node oddPrimeNode240To315Summary oddPrimeNode240To275 oddPrimeNode280To315

def oddPrimeNode160To315Summary : TreeSummary :=
  ⟨12487, 26993, 1472, ⟨1450758308606939451, 8128⟩, ⟨81461984218778, 8128⟩, ⟨81466784022335, 8128⟩, ⟨1117489039264469681888931, 8112⟩, ⟨1117489039264469771067624, 8112⟩⟩

def oddPrimeNode160To315 : OddPrimeTree :=
  .node oddPrimeNode160To315Summary oddPrimeNode160To235 oddPrimeNode240To315

def oddPrimeTreeSummary : TreeSummary :=
  ⟨3, 26993, 2960, ⟨43498947524643765277, 8128⟩, ⟨5038789995674024571, 8128⟩, ⟨6918666797643141150, 8128⟩, ⟨702161279414686956547377, 8109⟩, ⟨702161279414687069128218, 8109⟩⟩

end PrimeTreeData

open PrimeTreeData in
def oddPrimeTree : OddPrimeTree :=
  .node oddPrimeTreeSummary oddPrimeNode00To155 oddPrimeNode160To315

end BuchstabSwitching.SieveInst
