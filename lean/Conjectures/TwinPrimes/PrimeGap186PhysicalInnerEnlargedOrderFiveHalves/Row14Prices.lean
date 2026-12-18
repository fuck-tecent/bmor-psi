import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row14Inputs
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186EnlargedOrderFiveHalves.Row14
noncomputable section
def slimList (s0 s1 s2 s3 : Row) : List Stored :=
  let a0 := Swift.shortPowers 0 36570 12 s0
  let a1 := Swift.shortPowers 30560 67130 12 s1
  let a2 := Swift.shortPowers 22785 59355 12 s2
  let a3 := Swift.shortPowers 54317 89915 12 s3
  inputs.map fun a =>
    let value := if a.channel=0 then a0 else if a.channel=1 then a1 else if a.channel=2 then a2 else a3
    restrict a.offset a.length (value.getD a.power zero)

def frozenAtoms (i : ℕ) := (slimList d0.val d1.val d2.val d3.val).getD i Stored.empty

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem storage_eq : pData.packedAtoms inputs = frozenAtoms := by
  rw [packed_eq]
  funext i
  unfold frozenAtoms
  rw [d0.property,d1.property,d2.property,d3.property]
  rfl

def readCosts (r : RankData) (pack : Pack) (p : Piece) (xs : List Use) :=
  let a := p.1
  let m := rowWidth a
  let bank := directBank m (frozenAtoms) a
  xs.map (outputQuote m bank pack a)

def slicedCost (r : RankData) (pack : Pack) (p : Piece) (xs : List Use) (u : ℤ) :=
  let rows := readCosts r pack p xs
  rows.all Prod.fst && decide ((rows.map Prod.snd).sum ≤ u)

theorem joinCosts {r : RankData} {pack : Pack} {p : Piece} {xs : List Use} {u v : ℤ} {n : ℕ}
    (h : slicedCost r pack p (xs.take n) u = true)
    (k : slicedCost r pack p (xs.drop n) v = true) :
    slicedCost r pack p xs (u+v) = true := by
  have he : readCosts r pack p xs =
      readCosts r pack p (xs.take n) ++ readCosts r pack p (xs.drop n) := by
    unfold readCosts
    simp only [← List.map_append, List.take_append_drop]
  simp only [slicedCost, Bool.and_eq_true, decide_eq_true_eq] at h k ⊢
  rw [he,List.all_append,List.map_append,List.sum_append]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h.1,k.1⟩, add_le_add h.2 k.2⟩

theorem finishCosts {pack : Pack} {u : ℤ}
    (h : slicedCost pData pack x x.1.outs u = true)
    (hu : u ≤ x.2)
    (ha : (pData.atomLayoutCheck x.1.atoms && RankData.sameStarts x.1.atoms &&
      x.1.atoms.all pData.supportOK) = true) : checkPalmQuote pData pack x = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨ha, ?_⟩
  change ledgerQuote (rowWidth x.1) (pData.packedAtoms inputs) pack x = true
  rw [storage_eq]
  change slicedCost pData pack x x.1.outs x.2 = true
  simp only [slicedCost, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1,h.2.trans hu⟩

