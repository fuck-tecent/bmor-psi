import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Costs1

namespace Compressed.Price

def slabs : List (List Row) :=
  [slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8, slab9, slab10, slab11, slab12, slab13, slab14, slab15, slab16, slab17, slab18, slab19, slab20, slab21, slab22, slab23, slab24, slab25, slab26, slab27, slab28, slab29, slab30, slab31, slab32, slab33, slab34, slab35, slab36, slab37, slab38, slab39, slab40, slab41, slab42, slab43, slab44, slab45, slab46, slab47, slab48, slab49, slab50, slab51, slab52, slab53, slab54, slab55, slab56, slab57, slab58, slab59, slab60, slab61, slab62, slab63]

def schedule (j : ℕ) : Row :=
  ((slabs.getD (j/32) []).getD (Nat.mod j 32) ⟨0,0,0,0,0,0,0⟩)

end Compressed.Price
