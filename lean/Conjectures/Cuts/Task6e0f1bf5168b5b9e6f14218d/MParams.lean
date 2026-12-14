import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
-- MParams (agent L2, gen_bundle3.py): the per-modulus parameter sections Pilot.Q<q> (seed, unit rows, literal
-- part entry lists or class rows, batch runs, segment function sg); first the ChainB scheme tables
-- (agent L3, Pilot/ChainBS.lean body).

-- ChainB scheme tables (agent L3, round 13, gen_chainb.py from schemes.py): one Sch per U coefficient ring in
-- the power basis of Z[z]/Phi_n (A2 / designs.py coordinates).  Forms: (coordinate, coefficient, negative);
-- outputs: (product, coefficient, negative).  schemes.py checks the identity
--   sum_j g_cj f_j(i) f_j(i2) = coordinate c of z^(i + i2) mod Phi_n   (all i, i2, c)
-- exactly on the structure tensor and on random products.  Semantics: ENGINE_SEMANTICS 17.1.
namespace Pilot

namespace ChainB

/-- Gauss: Z[z]/Phi_4, rank 2, 3 products (Karatsuba forms, outputs reduced mod Phi_4) -/
def sGauss : Sch :=
  ⟨[[(0, 1, false)], [(1, 1, false)], [(0, 1, false), (1, 1, false)]],
   [[(0, 1, false), (1, 1, true)], [(0, 1, true), (1, 1, true), (2, 1, false)]]⟩

/-- Cyc5: Z[z]/Phi_5, rank 4, 9 products (Karatsuba forms, outputs reduced mod Phi_5) -/
def sCyc5 : Sch :=
  ⟨[[(0, 1, false)], [(1, 1, false)], [(0, 1, false), (1, 1, false)], [(2, 1, false)], [(3, 1, false)],
    [(2, 1, false), (3, 1, false)], [(0, 1, false), (2, 1, false)], [(1, 1, false), (3, 1, false)],
    [(0, 1, false), (1, 1, false), (2, 1, false), (3, 1, false)]],
   [[(0, 1, false), (1, 1, false), (3, 2, true), (5, 1, false), (7, 1, true)],
    [(0, 1, true), (2, 1, false), (3, 1, true), (4, 2, false), (7, 1, true)],
    [(0, 1, true), (1, 2, false), (3, 2, true), (4, 1, false), (6, 1, false), (7, 1, true)],
    [(0, 1, false), (1, 2, false), (2, 1, true), (4, 2, false), (5, 1, true), (6, 1, true), (7, 2, true), (8, 1, false)]]⟩

/-- Cyc10: Z[z]/Phi_10, rank 4, 9 products (Karatsuba forms, outputs reduced mod Phi_10) -/
def sCyc10 : Sch :=
  ⟨[[(0, 1, false)], [(1, 1, false)], [(0, 1, false), (1, 1, false)], [(2, 1, false)], [(3, 1, false)],
    [(2, 1, false), (3, 1, false)], [(0, 1, false), (2, 1, false)], [(1, 1, false), (3, 1, false)],
    [(0, 1, false), (1, 1, false), (2, 1, false), (3, 1, false)]],
   [[(0, 1, false), (1, 1, false), (4, 2, false), (5, 1, true), (7, 1, true)],
    [(0, 1, true), (1, 2, true), (2, 1, false), (3, 1, false), (4, 2, true), (7, 1, false)],
    [(0, 1, true), (1, 2, false), (3, 2, true), (4, 1, false), (6, 1, false), (7, 1, true)],
    [(0, 1, false), (2, 1, true), (3, 2, false), (5, 1, true), (6, 1, true), (8, 1, false)]]⟩

/-- Cyc12: Z[z]/Phi_12, rank 4, 9 products (Karatsuba forms, outputs reduced mod Phi_12) -/
def sCyc12 : Sch :=
  ⟨[[(0, 1, false)], [(1, 1, false)], [(0, 1, false), (1, 1, false)], [(2, 1, false)], [(3, 1, false)],
    [(2, 1, false), (3, 1, false)], [(0, 1, false), (2, 1, false)], [(1, 1, false), (3, 1, false)],
    [(0, 1, false), (1, 1, false), (2, 1, false), (3, 1, false)]],
   [[(0, 1, false), (1, 1, false), (3, 1, true), (7, 1, true)],
    [(0, 1, true), (1, 1, true), (2, 1, false), (3, 1, false), (4, 1, false), (5, 1, true)],
    [(0, 1, true), (4, 1, true), (6, 1, false), (7, 1, false)],
    [(0, 1, false), (1, 1, false), (2, 1, true), (6, 1, true), (7, 1, true), (8, 1, false)]]⟩

/-- Cyc20: Z[z]/Phi_20, rank 8, 27 products (Karatsuba forms, outputs reduced mod Phi_20) -/
def sCyc20 : Sch :=
  ⟨[[(0, 1, false)], [(1, 1, false)], [(0, 1, false), (1, 1, false)], [(2, 1, false)], [(3, 1, false)],
    [(2, 1, false), (3, 1, false)], [(0, 1, false), (2, 1, false)], [(1, 1, false), (3, 1, false)],
    [(0, 1, false), (1, 1, false), (2, 1, false), (3, 1, false)], [(4, 1, false)], [(5, 1, false)],
    [(4, 1, false), (5, 1, false)], [(6, 1, false)], [(7, 1, false)], [(6, 1, false), (7, 1, false)],
    [(4, 1, false), (6, 1, false)], [(5, 1, false), (7, 1, false)],
    [(4, 1, false), (5, 1, false), (6, 1, false), (7, 1, false)], [(0, 1, false), (4, 1, false)],
    [(1, 1, false), (5, 1, false)], [(0, 1, false), (1, 1, false), (4, 1, false), (5, 1, false)],
    [(2, 1, false), (6, 1, false)], [(3, 1, false), (7, 1, false)],
    [(2, 1, false), (3, 1, false), (6, 1, false), (7, 1, false)],
    [(0, 1, false), (2, 1, false), (4, 1, false), (6, 1, false)],
    [(1, 1, false), (3, 1, false), (5, 1, false), (7, 1, false)],
    [(0, 1, false), (1, 1, false), (2, 1, false), (3, 1, false), (4, 1, false), (5, 1, false), (6, 1, false), (7, 1, false)]],
   [[(0, 1, false), (1, 1, true), (3, 1, false), (7, 1, false), (10, 2, true), (12, 2, false), (15, 1, true), (16, 1, false), (19, 1, false), (21, 1, true), (25, 1, true)],
    [(0, 1, true), (1, 1, true), (2, 1, false), (3, 1, true), (4, 1, true), (5, 1, false), (12, 2, true), (13, 2, true), (14, 2, false), (15, 1, false), (16, 1, false), (17, 1, true), (21, 1, false), (22, 1, false), (23, 1, true)],
    [(0, 1, true), (1, 2, false), (3, 2, true), (4, 1, false), (6, 1, false), (7, 1, true), (9, 1, false), (10, 2, false), (12, 2, true), (13, 2, false), (16, 2, true), (19, 1, true), (21, 1, false), (22, 1, true), (25, 1, false)],
    [(0, 1, false), (1, 1, false), (2, 1, true), (3, 2, false), (4, 2, false), (5, 2, true), (6, 1, true), (7, 1, true), (8, 1, false), (9, 1, true), (10, 1, true), (11, 1, false), (12, 2, false), (13, 2, false), (14, 2, true), (21, 1, true), (22, 1, true), (23, 1, false)],
    [(0, 1, true), (1, 2, true), (3, 2, false), (4, 2, true), (7, 2, false), (9, 2, true), (10, 1, true), (12, 1, false), (13, 2, true), (16, 1, false), (18, 1, false), (19, 1, false), (21, 1, true), (22, 1, false), (25, 1, true)],
    [(0, 1, false), (1, 1, false), (2, 1, true), (3, 2, true), (4, 2, true), (5, 2, false), (9, 2, false), (10, 2, false), (11, 2, true), (12, 1, true), (13, 1, true), (14, 1, false), (18, 1, true), (19, 1, true), (20, 1, false), (21, 1, false), (22, 1, false), (23, 1, true)],
    [(0, 1, false), (4, 2, false), (6, 1, true), (7, 1, true), (9, 2, false), (13, 1, false), (15, 1, true), (16, 1, true), (18, 1, true), (22, 1, true), (24, 1, false), (25, 1, false)],
    [(0, 1, true), (1, 1, true), (2, 1, false), (6, 1, false), (7, 1, false), (8, 1, true), (9, 2, true), (10, 2, true), (11, 2, false), (15, 1, false), (16, 1, false), (17, 1, true), (18, 1, false), (19, 1, false), (20, 1, true), (24, 1, true), (25, 1, true), (26, 1, false)]]⟩

/-- Cyc9: Z[z]/Phi_9, rank 6, 18 products (Karatsuba forms, outputs reduced mod Phi_9) -/
def sCyc9 : Sch :=
  ⟨[[(0, 1, false)], [(1, 1, false)], [(2, 1, false)], [(0, 1, false), (1, 1, false)],
    [(0, 1, false), (2, 1, false)], [(1, 1, false), (2, 1, false)], [(3, 1, false)], [(4, 1, false)],
    [(5, 1, false)], [(3, 1, false), (4, 1, false)], [(3, 1, false), (5, 1, false)],
    [(4, 1, false), (5, 1, false)], [(0, 1, false), (3, 1, false)], [(1, 1, false), (4, 1, false)],
    [(2, 1, false), (5, 1, false)], [(0, 1, false), (1, 1, false), (3, 1, false), (4, 1, false)],
    [(0, 1, false), (2, 1, false), (3, 1, false), (5, 1, false)],
    [(1, 1, false), (2, 1, false), (4, 1, false), (5, 1, false)]],
   [[(0, 1, false), (1, 1, true), (2, 1, true), (5, 1, false), (6, 1, true), (7, 2, true), (8, 2, true), (11, 2, false), (13, 1, false), (14, 1, false), (17, 1, true)],
    [(0, 1, true), (1, 1, true), (2, 1, false), (3, 1, false), (6, 1, false), (7, 1, false), (8, 2, false), (9, 1, true), (14, 1, true)],
    [(0, 1, true), (1, 1, false), (2, 1, true), (4, 1, false), (6, 1, false), (7, 1, true), (8, 1, false), (10, 1, true)],
    [(0, 1, true), (1, 2, true), (2, 2, true), (5, 2, false), (6, 2, true), (7, 1, true), (8, 1, true), (11, 1, false), (12, 1, false), (13, 1, false), (14, 1, false), (17, 1, true)],
    [(0, 1, false), (1, 1, false), (2, 2, false), (3, 1, true), (6, 2, false), (7, 2, false), (8, 1, false), (9, 2, true), (12, 1, true), (13, 1, true), (14, 1, true), (15, 1, false)],
    [(0, 1, false), (1, 1, true), (2, 1, false), (4, 1, true), (6, 2, false), (7, 2, true), (8, 2, false), (10, 2, true), (12, 1, true), (13, 1, false), (14, 1, true), (16, 1, false)]]⟩

/-- Cyc18: Z[z]/Phi_18, rank 6, 18 products (Karatsuba forms, outputs reduced mod Phi_18) -/
def sCyc18 : Sch :=
  ⟨[[(0, 1, false)], [(1, 1, false)], [(2, 1, false)], [(0, 1, false), (1, 1, false)],
    [(0, 1, false), (2, 1, false)], [(1, 1, false), (2, 1, false)], [(3, 1, false)], [(4, 1, false)],
    [(5, 1, false)], [(3, 1, false), (4, 1, false)], [(3, 1, false), (5, 1, false)],
    [(4, 1, false), (5, 1, false)], [(0, 1, false), (3, 1, false)], [(1, 1, false), (4, 1, false)],
    [(2, 1, false), (5, 1, false)], [(0, 1, false), (1, 1, false), (3, 1, false), (4, 1, false)],
    [(0, 1, false), (2, 1, false), (3, 1, false), (5, 1, false)],
    [(1, 1, false), (2, 1, false), (4, 1, false), (5, 1, false)]],
   [[(0, 1, false), (1, 1, true), (2, 1, true), (5, 1, false), (6, 1, true), (13, 1, false), (14, 1, false), (17, 1, true)],
    [(0, 1, true), (1, 1, true), (2, 1, false), (3, 1, false), (6, 1, false), (7, 1, false), (9, 1, true), (14, 1, true)],
    [(0, 1, true), (1, 1, false), (2, 1, true), (4, 1, false), (6, 1, false), (7, 1, true), (8, 1, false), (10, 1, true)],
    [(0, 1, true), (7, 1, false), (8, 1, false), (11, 1, true), (12, 1, false), (13, 1, true), (14, 1, true), (17, 1, false)],
    [(0, 1, false), (1, 1, false), (3, 1, true), (8, 1, true), (12, 1, true), (13, 1, true), (14, 1, false), (15, 1, false)],
    [(0, 1, false), (1, 1, true), (2, 1, false), (4, 1, true), (12, 1, true), (13, 1, false), (14, 1, true), (16, 1, false)]]⟩

end ChainB

end Pilot

namespace Pilot.Q9
open Pilot.Seg9

noncomputable section

-- q = 9 (frozen Seg9 records): seed of the fine grid 3R = 850800, batch runs (count, h), last batch j0
def seed : Nat := 1461503355128853352747505081643361321476154397482

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(1761, 13), (1, 12), (1, 11), (1, 9), (1, 8), (1, 6), (1, 3)]

def jl : Nat := 17631348

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRec seed h hu cmin j0 1000000001

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := Seg9.okSeg h v

end

end Pilot.Q9

-- q = 15 (U design): a0 = 744341, J43f = 2233024, JBf = 12303402, S = 3356794, lm = 2056336, TW = 78
namespace Pilot.Q15
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461504099016717594748619337552927365733295340393

set_option maxRecDepth 65536 in
def us : List Nat := [0, 8, 9, 3, 11, 5, 6, 14]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(544, 14), (141, 13), (1, 11), (1, 9), (2, 8), (4, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 15 seed 1000000001 744341 26 27 9 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 26 216 h v

end

end Pilot.Q15

-- q = 21 (U design): a0 = 503624, J43f = 1510874, JBf = 8324535, S = 2271222, lm = 1391326, TW = 78
namespace Pilot.Q21
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461505275626786607748102162968945394182651055971

set_option maxRecDepth 65536 in
def us : List Nat := [0, 11, 12, 2, 14, 15, 5, 6, 18, 8, 9, 20]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(366, 14), (99, 13), (1, 12), (1, 11), (1, 8), (1, 7), (2, 4), (3, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 21 seed 1000000001 503624 26 28 9 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 26 336 h v

end

end Pilot.Q21

-- q = 25 (U design): a0 = 331737, J43f = 995213, JBf = 5483376, S = 1496056, lm = 916467, TW = 78
namespace Pilot.Q25
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461507160779123074187951815294597552020170443149

set_option maxRecDepth 65536 in
def us : List Nat := [0, 13, 1, 14, 15, 3, 16, 4, 5, 18, 6, 19, 20, 8, 21, 9, 10, 23, 11, 24]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(237, 14), (73, 13), (1, 12), (1, 11), (1, 10), (1, 8), (1, 4), (3, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 25 seed 1000000001 331737 26 28 9 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 26 560 h v

end

end Pilot.Q25

-- q = 27 (U design): a0 = 368973, J43f = 1106921, JBf = 6098857, S = 1663980, lm = 1019336, TW = 78
namespace Pilot.Q27
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461506603365970356295651556656309829017837323048

set_option maxRecDepth 65536 in
def us : List Nat := [0, 14, 15, 2, 3, 17, 18, 5, 6, 20, 21, 8, 9, 23, 24, 11, 12, 26]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(267, 14), (75, 13), (1, 11), (1, 10), (1, 7), (2, 6), (4, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 27 seed 1000000001 368973 26 27 9 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 26 486 h v

end

end Pilot.Q27

-- q = 33 (U design): a0 = 307290, J43f = 921870, JBf = 5079272, S = 1385801, lm = 848926, TW = 78
namespace Pilot.Q33
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461507600222044388812769855409276754210199773851

set_option maxRecDepth 65536 in
def us : List Nat := [0, 17, 18, 2, 3, 20, 21, 6, 23, 24, 8, 9, 26, 11, 12, 29, 30, 14, 15, 32]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(223, 14), (61, 13), (1, 12), (1, 7), (1, 6), (2, 4), (4, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 33 seed 1000000001 307290 26 28 9 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 26 560 h v

end

end Pilot.Q33

-- q = 35 (U design): a0 = 248239, J43f = 744717, JBf = 4103206, S = 1119497, lm = 685791, TW = 78
namespace Pilot.Q35
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461509018670943311216261165288578062009054094292

set_option maxRecDepth 65536 in
def us : List Nat := [0, 18, 1, 19, 20, 21, 4, 5, 23, 6, 25, 8, 26, 9, 28, 11, 29, 30, 13, 14, 15, 33, 16, 34]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(178, 14), (53, 13), (1, 12), (1, 11), (1, 10), (1, 9), (2, 8), (1, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 35 seed 1000000001 248239 26 28 9 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 26 672 h v

end

end Pilot.Q35

-- q = 39 (U design): a0 = 255385, J43f = 766156, JBf = 4221329, S = 1151725, lm = 705534, TW = 78
namespace Pilot.Q39
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461508812123365972691901373459897395978361263507

set_option maxRecDepth 65536 in
def us : List Nat := [0, 20, 21, 2, 3, 23, 24, 5, 26, 27, 8, 9, 29, 30, 11, 12, 33, 14, 15, 35, 36, 17, 18, 38]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(185, 14), (51, 13), (1, 12), (1, 11), (1, 8), (1, 6), (2, 5), (8, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 39 seed 1000000001 255385 26 28 9 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 26 672 h v

end

end Pilot.Q39

-- q = 45 (U design): a0 = 265540, J43f = 796622, JBf = 4389187, S = 1197523, lm = 733589, TW = 78
namespace Pilot.Q45
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461508537732638182866419319201596573840361210921

set_option maxRecDepth 65536 in
def us : List Nat := [0, 23, 24, 3, 26, 5, 6, 29, 30, 8, 9, 33, 11, 35, 36, 14, 15, 38, 39, 18, 41, 20, 21, 44]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(194, 14), (50, 13), (1, 12), (1, 9), (1, 6), (1, 5), (2, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 45 seed 1000000001 265540 26 28 9 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 26 672 h v

end

end Pilot.Q45

-- q = 49 (P design): a0 = 158722, J43f = 476167, JBf = 2623565, S = 715800, lm = 438491, TW = 81
namespace Pilot.Q49
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461513181623236800280546120147430579102686360227

set_option maxRecDepth 65536 in
def us : List Nat := [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 48]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(113, 14), (36, 13), (1, 10), (1, 7), (1, 6), (1, 5)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (7, 29, 9, 1, 0,
   [(0, 0, false), (33, 0, false), (9, 0, false), (39, 0, false), (15, 0, false), (48, 0, false), (1, 1, false), (2, 1, false), (28, 1, false), (20, 1, false), (46, 1, false), (47, 1, false), (4, 2, false), (7, 2, false), (36, 2, false), (12, 2, false), (41, 2, false), (44, 2, false), (26, 3, false), (35, 3, false), (11, 3, false), (37, 3, false), (13, 3, false), (22, 3, false), (30, 4, false), (8, 4, false), (34, 4, false), (14, 4, false), (40, 4, false), (18, 4, false), (25, 5, false), (5, 5, false), (6, 5, false), (42, 5, false), (43, 5, false), (23, 5, false), (27, 6, false), (29, 6, false), (32, 6, false), (16, 6, false), (19, 6, false), (21, 6, false)]),
  (7, 27, 9, 0, 1,
   [(0, 0, false), (33, 0, false), (39, 0, false), (9, 0, true), (15, 0, true), (48, 0, true), (28, 1, false), (46, 1, false), (47, 1, false), (1, 1, true), (2, 1, true), (20, 1, true), (4, 2, false), (7, 2, false), (12, 2, false), (36, 2, true), (41, 2, true), (44, 2, true), (26, 3, false), (35, 3, false), (11, 3, false), (37, 3, true), (13, 3, true), (22, 3, true), (14, 4, false), (40, 4, false), (18, 4, false), (30, 4, true), (8, 4, true), (34, 4, true), (25, 5, false), (5, 5, false), (42, 5, false), (6, 5, true), (43, 5, true), (23, 5, true), (32, 6, false), (19, 6, false), (21, 6, false), (27, 6, true), (29, 6, true), (16, 6, true)]),
  (7, 27, 9, 0, 1,
   [(0, 0, false), (48, 0, false), (9, 0, true), (39, 0, true), (28, 1, false), (20, 1, false), (2, 1, true), (46, 1, true), (7, 2, false), (41, 2, false), (4, 2, true), (44, 2, true), (35, 3, false), (13, 3, false), (11, 3, true), (37, 3, true), (34, 4, false), (14, 4, false), (30, 4, true), (18, 4, true), (6, 5, false), (42, 5, false), (25, 5, true), (23, 5, true), (27, 6, false), (21, 6, false), (32, 6, true), (16, 6, true)]),
  (7, 27, 9, 0, 1,
   [(33, 0, false), (15, 0, false), (9, 0, true), (39, 0, true), (1, 1, false), (47, 1, false), (2, 1, true), (46, 1, true), (36, 2, false), (12, 2, false), (4, 2, true), (44, 2, true), (26, 3, false), (22, 3, false), (11, 3, true), (37, 3, true), (8, 4, false), (40, 4, false), (30, 4, true), (18, 4, true), (5, 5, false), (43, 5, false), (25, 5, true), (23, 5, true), (29, 6, false), (19, 6, false), (32, 6, true), (16, 6, true)]),
  (7, 27, 9, 0, 1,
   [(0, 0, false), (9, 0, false), (39, 0, true), (48, 0, true), (2, 1, false), (28, 1, false), (20, 1, true), (46, 1, true), (7, 2, false), (44, 2, false), (4, 2, true), (41, 2, true), (35, 3, false), (37, 3, false), (11, 3, true), (13, 3, true), (30, 4, false), (14, 4, false), (34, 4, true), (18, 4, true), (42, 5, false), (23, 5, false), (25, 5, true), (6, 5, true), (16, 6, false), (21, 6, false), (27, 6, true), (32, 6, true)]),
  (7, 27, 9, 0, 1,
   [(33, 0, false), (9, 0, false), (39, 0, true), (15, 0, true), (2, 1, false), (47, 1, false), (1, 1, true), (46, 1, true), (12, 2, false), (44, 2, false), (4, 2, true), (36, 2, true), (26, 3, false), (37, 3, false), (11, 3, true), (22, 3, true), (30, 4, false), (40, 4, false), (8, 4, true), (18, 4, true), (5, 5, false), (23, 5, false), (25, 5, true), (43, 5, true), (16, 6, false), (19, 6, false), (29, 6, true), (32, 6, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 49 seed 1000000001 158722 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 1148 h v

end

end Pilot.Q49

-- q = 51 (P design): a0 = 196710, J43f = 590132, JBf = 3251480, S = 887117, lm = 543438, TW = 81
namespace Pilot.Q51
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461510952221245627744235995987324824280196025429

set_option maxRecDepth 65536 in
def us : List Nat := [0, 2, 3, 5, 6, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39, 41, 44, 45, 47, 48, 50]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(142, 14), (40, 13), (1, 12), (1, 11), (1, 10), (1, 7), (1, 5)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (4, 28, 9, 1, 0,
   [(0, 0, false), (27, 0, false), (6, 0, false), (33, 0, false), (17, 0, false), (44, 0, false), (23, 0, false), (50, 0, false), (2, 1, false), (32, 1, false), (35, 1, false), (36, 1, false), (14, 1, false), (15, 1, false), (18, 1, false), (48, 1, false), (26, 2, false), (29, 2, false), (9, 2, false), (12, 2, false), (38, 2, false), (41, 2, false), (21, 2, false), (24, 2, false), (3, 3, false), (30, 3, false), (5, 3, false), (11, 3, false), (39, 3, false), (45, 3, false), (20, 3, false), (47, 3, false)]),
  (4, 27, 9, 0, 1,
   [(0, 0, false), (33, 0, false), (17, 0, false), (50, 0, false), (27, 0, true), (6, 0, true), (44, 0, true), (23, 0, true), (2, 1, false), (36, 1, false), (14, 1, false), (48, 1, false), (32, 1, true), (35, 1, true), (15, 1, true), (18, 1, true), (29, 2, false), (12, 2, false), (38, 2, false), (21, 2, false), (26, 2, true), (9, 2, true), (41, 2, true), (24, 2, true), (5, 3, false), (11, 3, false), (39, 3, false), (45, 3, false), (3, 3, true), (30, 3, true), (20, 3, true), (47, 3, true)]),
  (4, 27, 9, 0, 1,
   [(0, 0, false), (27, 0, false), (6, 0, false), (33, 0, false), (17, 0, true), (44, 0, true), (23, 0, true), (50, 0, true), (2, 1, false), (32, 1, false), (35, 1, false), (14, 1, false), (36, 1, true), (15, 1, true), (18, 1, true), (48, 1, true), (9, 2, false), (12, 2, false), (21, 2, false), (24, 2, false), (26, 2, true), (29, 2, true), (38, 2, true), (41, 2, true), (5, 3, false), (11, 3, false), (20, 3, false), (47, 3, false), (3, 3, true), (30, 3, true), (39, 3, true), (45, 3, true)]),
  (4, 27, 9, 0, 1,
   [(0, 0, false), (33, 0, false), (44, 0, false), (23, 0, false), (27, 0, true), (6, 0, true), (17, 0, true), (50, 0, true), (2, 1, false), (14, 1, false), (15, 1, false), (18, 1, false), (32, 1, true), (35, 1, true), (36, 1, true), (48, 1, true), (26, 2, false), (12, 2, false), (41, 2, false), (21, 2, false), (29, 2, true), (9, 2, true), (38, 2, true), (24, 2, true), (3, 3, false), (30, 3, false), (5, 3, false), (11, 3, false), (39, 3, true), (45, 3, true), (20, 3, true), (47, 3, true)]),
  (4, 27, 9, 0, 1,
   [(0, 0, false), (17, 0, false), (33, 0, true), (50, 0, true), (2, 1, false), (36, 1, false), (14, 1, true), (48, 1, true), (29, 2, false), (12, 2, false), (38, 2, true), (21, 2, true), (11, 3, false), (45, 3, false), (5, 3, true), (39, 3, true)]),
  (4, 27, 9, 0, 1,
   [(6, 0, false), (23, 0, false), (27, 0, true), (44, 0, true), (32, 1, false), (15, 1, false), (35, 1, true), (18, 1, true), (26, 2, false), (9, 2, false), (41, 2, true), (24, 2, true), (30, 3, false), (47, 3, false), (3, 3, true), (20, 3, true)]),
  (4, 27, 9, 0, 1,
   [(0, 0, false), (50, 0, false), (33, 0, true), (17, 0, true), (2, 1, false), (48, 1, false), (36, 1, true), (14, 1, true), (12, 2, false), (38, 2, false), (29, 2, true), (21, 2, true), (11, 3, false), (39, 3, false), (5, 3, true), (45, 3, true)]),
  (4, 27, 9, 0, 1,
   [(6, 0, false), (44, 0, false), (27, 0, true), (23, 0, true), (32, 1, false), (18, 1, false), (35, 1, true), (15, 1, true), (9, 2, false), (41, 2, false), (26, 2, true), (24, 2, true), (3, 3, false), (47, 3, false), (30, 3, true), (20, 3, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 51 seed 1000000001 196710 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 868 h v

end

end Pilot.Q51

-- q = 55 (P design): a0 = 157594, J43f = 472782, JBf = 2604914, S = 710711, lm = 435374, TW = 81
namespace Pilot.Q55
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461513264279596613841174421907697765229388569452

set_option maxRecDepth 65536 in
def us : List Nat := [0, 1, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 36, 39, 40, 41, 43, 44, 45, 46, 48, 50, 51, 53, 54]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(113, 14), (34, 13), (1, 11), (1, 8), (2, 4), (4, 3)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (5, 29, 9, 1, 0,
   [(0, 0, false), (33, 0, false), (10, 0, false), (11, 0, false), (43, 0, false), (44, 0, false), (21, 0, false), (54, 0, false), (30, 1, false), (35, 1, false), (8, 1, false), (13, 1, false), (41, 1, false), (46, 1, false), (19, 1, false), (24, 1, false), (1, 2, false), (31, 2, false), (34, 2, false), (9, 2, false), (45, 2, false), (20, 2, false), (23, 2, false), (53, 2, false), (29, 3, false), (3, 3, false), (36, 3, false), (40, 3, false), (14, 3, false), (18, 3, false), (51, 3, false), (25, 3, false), (28, 4, false), (4, 4, false), (6, 4, false), (39, 4, false), (15, 4, false), (48, 4, false), (50, 4, false), (26, 4, false)]),
  (5, 27, 9, 0, 1,
   [(0, 0, false), (10, 0, false), (44, 0, false), (54, 0, false), (33, 0, true), (11, 0, true), (43, 0, true), (21, 0, true), (30, 1, false), (35, 1, false), (19, 1, false), (24, 1, false), (8, 1, true), (13, 1, true), (41, 1, true), (46, 1, true), (34, 2, false), (9, 2, false), (45, 2, false), (20, 2, false), (1, 2, true), (31, 2, true), (23, 2, true), (53, 2, true), (29, 3, false), (40, 3, false), (14, 3, false), (25, 3, false), (3, 3, true), (36, 3, true), (18, 3, true), (51, 3, true), (4, 4, false), (39, 4, false), (15, 4, false), (50, 4, false), (28, 4, true), (6, 4, true), (48, 4, true), (26, 4, true)]),
  (5, 27, 9, 0, 1,
   [(0, 0, false), (33, 0, false), (11, 0, false), (44, 0, false), (10, 0, true), (43, 0, true), (21, 0, true), (54, 0, true), (35, 1, false), (13, 1, false), (46, 1, false), (24, 1, false), (30, 1, true), (8, 1, true), (41, 1, true), (19, 1, true), (1, 2, false), (34, 2, false), (45, 2, false), (23, 2, false), (31, 2, true), (9, 2, true), (20, 2, true), (53, 2, true), (29, 3, false), (40, 3, false), (18, 3, false), (51, 3, false), (3, 3, true), (36, 3, true), (14, 3, true), (25, 3, true), (4, 4, false), (15, 4, false), (48, 4, false), (26, 4, false), (28, 4, true), (6, 4, true), (39, 4, true), (50, 4, true)]),
  (5, 27, 9, 0, 1,
   [(0, 0, false), (43, 0, false), (44, 0, false), (21, 0, false), (33, 0, true), (10, 0, true), (11, 0, true), (54, 0, true), (35, 1, false), (8, 1, false), (41, 1, false), (24, 1, false), (30, 1, true), (13, 1, true), (46, 1, true), (19, 1, true), (31, 2, false), (34, 2, false), (45, 2, false), (53, 2, false), (1, 2, true), (9, 2, true), (20, 2, true), (23, 2, true), (29, 3, false), (3, 3, false), (36, 3, false), (40, 3, false), (14, 3, true), (18, 3, true), (51, 3, true), (25, 3, true), (28, 4, false), (4, 4, false), (6, 4, false), (15, 4, false), (39, 4, true), (48, 4, true), (50, 4, true), (26, 4, true)]),
  (5, 27, 9, 0, 1,
   [(0, 0, false), (10, 0, false), (44, 0, true), (54, 0, true), (30, 1, false), (35, 1, false), (19, 1, true), (24, 1, true), (45, 2, false), (20, 2, false), (34, 2, true), (9, 2, true), (40, 3, false), (25, 3, false), (29, 3, true), (14, 3, true), (15, 4, false), (50, 4, false), (4, 4, true), (39, 4, true)]),
  (5, 27, 9, 0, 1,
   [(33, 0, false), (43, 0, false), (11, 0, true), (21, 0, true), (8, 1, false), (13, 1, false), (41, 1, true), (46, 1, true), (23, 2, false), (53, 2, false), (1, 2, true), (31, 2, true), (3, 3, false), (18, 3, false), (36, 3, true), (51, 3, true), (28, 4, false), (48, 4, false), (6, 4, true), (26, 4, true)]),
  (5, 27, 9, 0, 1,
   [(0, 0, false), (54, 0, false), (10, 0, true), (44, 0, true), (35, 1, false), (19, 1, false), (30, 1, true), (24, 1, true), (9, 2, false), (45, 2, false), (34, 2, true), (20, 2, true), (40, 3, false), (14, 3, false), (29, 3, true), (25, 3, true), (39, 4, false), (15, 4, false), (4, 4, true), (50, 4, true)]),
  (5, 27, 9, 0, 1,
   [(33, 0, false), (21, 0, false), (11, 0, true), (43, 0, true), (13, 1, false), (41, 1, false), (8, 1, true), (46, 1, true), (31, 2, false), (23, 2, false), (1, 2, true), (53, 2, true), (36, 3, false), (18, 3, false), (3, 3, true), (51, 3, true), (6, 4, false), (48, 4, false), (28, 4, true), (26, 4, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 55 seed 1000000001 157594 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 1090 h v

end

end Pilot.Q55

-- q = 57 (P design): a0 = 174143, J43f = 522430, JBf = 2878461, S = 785345, lm = 481093, TW = 81
namespace Pilot.Q57
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461512159338810251133022053288006695146587825779

set_option maxRecDepth 65536 in
def us : List Nat := [0, 2, 3, 5, 6, 8, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39, 41, 42, 44, 45, 48, 50, 51, 53, 54, 56]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(126, 14), (35, 13), (1, 12), (1, 9), (1, 8), (1, 7), (1, 6), (1, 5), (1, 3)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (6, 29, 9, 1, 0,
   [(0, 0, false), (3, 0, false), (5, 0, false), (38, 0, false), (41, 0, false), (24, 0, false), (33, 1, false), (6, 1, false), (14, 1, false), (44, 1, false), (45, 1, false), (26, 1, false), (2, 2, false), (36, 2, false), (8, 2, false), (17, 2, false), (21, 2, false), (27, 2, false), (32, 3, false), (15, 3, false), (18, 3, false), (51, 3, false), (53, 3, false), (56, 3, false), (30, 4, false), (11, 4, false), (12, 4, false), (42, 4, false), (50, 4, false), (23, 4, false), (29, 5, false), (35, 5, false), (39, 5, false), (48, 5, false), (20, 5, false), (54, 5, false)]),
  (6, 27, 9, 0, 1,
   [(0, 0, false), (3, 0, false), (24, 0, false), (5, 0, true), (38, 0, true), (41, 0, true), (33, 1, false), (6, 1, false), (45, 1, false), (14, 1, true), (44, 1, true), (26, 1, true), (36, 2, false), (21, 2, false), (27, 2, false), (2, 2, true), (8, 2, true), (17, 2, true), (15, 3, false), (18, 3, false), (51, 3, false), (32, 3, true), (53, 3, true), (56, 3, true), (30, 4, false), (12, 4, false), (42, 4, false), (11, 4, true), (50, 4, true), (23, 4, true), (39, 5, false), (48, 5, false), (54, 5, false), (29, 5, true), (35, 5, true), (20, 5, true)]),
  (6, 27, 9, 0, 1,
   [(0, 0, false), (38, 0, false), (5, 0, true), (24, 0, true), (45, 1, false), (26, 1, false), (6, 1, true), (44, 1, true), (36, 2, false), (17, 2, false), (2, 2, true), (21, 2, true), (15, 3, false), (53, 3, false), (18, 3, true), (56, 3, true), (42, 4, false), (23, 4, false), (30, 4, true), (11, 4, true), (29, 5, false), (48, 5, false), (39, 5, true), (20, 5, true)]),
  (6, 27, 9, 0, 1,
   [(3, 0, false), (41, 0, false), (5, 0, true), (24, 0, true), (33, 1, false), (14, 1, false), (6, 1, true), (44, 1, true), (8, 2, false), (27, 2, false), (2, 2, true), (21, 2, true), (32, 3, false), (51, 3, false), (18, 3, true), (56, 3, true), (12, 4, false), (50, 4, false), (30, 4, true), (11, 4, true), (35, 5, false), (54, 5, false), (39, 5, true), (20, 5, true)]),
  (6, 27, 9, 0, 1,
   [(0, 0, false), (5, 0, false), (38, 0, true), (24, 0, true), (44, 1, false), (45, 1, false), (6, 1, true), (26, 1, true), (2, 2, false), (36, 2, false), (17, 2, true), (21, 2, true), (15, 3, false), (56, 3, false), (18, 3, true), (53, 3, true), (11, 4, false), (42, 4, false), (30, 4, true), (23, 4, true), (48, 5, false), (20, 5, false), (29, 5, true), (39, 5, true)]),
  (6, 27, 9, 0, 1,
   [(3, 0, false), (5, 0, false), (41, 0, true), (24, 0, true), (33, 1, false), (44, 1, false), (6, 1, true), (14, 1, true), (2, 2, false), (27, 2, false), (8, 2, true), (21, 2, true), (51, 3, false), (56, 3, false), (32, 3, true), (18, 3, true), (11, 4, false), (12, 4, false), (30, 4, true), (50, 4, true), (20, 5, false), (54, 5, false), (35, 5, true), (39, 5, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 57 seed 1000000001 174143 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 984 h v

end

end Pilot.Q57

-- q = 63 (U design): a0 = 175459, J43f = 526379, JBf = 2900221, S = 791282, lm = 484730, TW = 78
namespace Pilot.Q63
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461512080395274885839064924264750094673736088343

set_option maxRecDepth 65536 in
def us : List Nat := [0, 32, 33, 2, 35, 36, 5, 6, 39, 8, 9, 41, 42, 11, 12, 44, 14, 15, 47, 48, 18, 50, 51, 20, 21, 53, 54, 23, 56, 57, 26, 27, 60, 29, 30, 62]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(128, 14), (33, 13), (1, 12), (1, 11), (1, 8), (1, 6), (8, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 63 seed 1000000001 175459 26 29 9 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 26 1044 h v

end

end Pilot.Q63

-- q = 65 (U design): a0 = 127880, J43f = 383642, JBf = 2113773, S = 576712, lm = 353287, TW = 78
namespace Pilot.Q65
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461515965848565447888760973864736268462516179717

set_option maxRecDepth 65536 in
def us : List Nat := [0, 33, 1, 34, 35, 3, 36, 4, 5, 38, 39, 40, 8, 41, 9, 10, 43, 11, 44, 13, 46, 14, 15, 48, 16, 49, 50, 18, 51, 20, 53, 21, 54, 55, 23, 56, 24, 25, 26, 59, 60, 28, 61, 29, 30, 63, 31, 64]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(91, 14), (29, 13), (1, 10), (1, 9), (1, 7), (1, 6), (1, 4), (1, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 65 seed 1000000001 127880 26 29 9 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 26 1392 h v

end

end Pilot.Q65

-- q = 69 (P design): a0 = 138412, J43f = 415236, JBf = 2287848, S = 624205, lm = 382380, TW = 81
namespace Pilot.Q69
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461514875630327470943873855014954032837480813914

set_option maxRecDepth 65536 in
def us : List Nat := [0, 2, 3, 5, 6, 8, 9, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39, 41, 42, 44, 45, 47, 48, 50, 51, 53, 54, 56, 59, 60, 62, 63, 65, 66, 68]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(100, 14), (28, 13), (1, 12), (1, 9), (1, 8), (2, 5), (6, 3)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (11, 29, 9, 1, 0,
   [(0, 0, false), (45, 0, false), (23, 0, false), (68, 0, false), (36, 1, false), (9, 1, false), (59, 1, false), (32, 1, false), (3, 2, false), (42, 2, false), (26, 2, false), (65, 2, false), (2, 3, false), (48, 3, false), (20, 3, false), (66, 3, false), (44, 4, false), (47, 4, false), (21, 4, false), (24, 4, false), (5, 5, false), (51, 5, false), (17, 5, false), (63, 5, false), (35, 6, false), (12, 6, false), (56, 6, false), (33, 6, false), (38, 7, false), (15, 7, false), (53, 7, false), (30, 7, false), (41, 8, false), (50, 8, false), (18, 8, false), (27, 8, false), (39, 9, false), (6, 9, false), (62, 9, false), (29, 9, false), (8, 10, false), (14, 10, false), (54, 10, false), (60, 10, false)]),
  (11, 26, 8, 0, 1,
   [(0, 0, false), (45, 0, false), (23, 0, true), (68, 0, true), (36, 1, false), (9, 1, false), (59, 1, true), (32, 1, true), (3, 2, false), (42, 2, false), (26, 2, true), (65, 2, true), (48, 3, false), (66, 3, false), (2, 3, true), (20, 3, true), (21, 4, false), (24, 4, false), (44, 4, true), (47, 4, true), (51, 5, false), (63, 5, false), (5, 5, true), (17, 5, true), (12, 6, false), (33, 6, false), (35, 6, true), (56, 6, true), (15, 7, false), (30, 7, false), (38, 7, true), (53, 7, true), (18, 8, false), (27, 8, false), (41, 8, true), (50, 8, true), (39, 9, false), (6, 9, false), (62, 9, true), (29, 9, true), (54, 10, false), (60, 10, false), (8, 10, true), (14, 10, true)]),
  (11, 26, 8, 0, 1,
   [(0, 0, false), (23, 0, false), (45, 0, true), (68, 0, true), (36, 1, false), (59, 1, false), (9, 1, true), (32, 1, true), (42, 2, false), (65, 2, false), (3, 2, true), (26, 2, true), (20, 3, false), (66, 3, false), (2, 3, true), (48, 3, true), (47, 4, false), (24, 4, false), (44, 4, true), (21, 4, true), (17, 5, false), (63, 5, false), (5, 5, true), (51, 5, true), (35, 6, false), (12, 6, false), (56, 6, true), (33, 6, true), (38, 7, false), (15, 7, false), (53, 7, true), (30, 7, true), (50, 8, false), (27, 8, false), (41, 8, true), (18, 8, true), (6, 9, false), (29, 9, false), (39, 9, true), (62, 9, true), (14, 10, false), (60, 10, false), (8, 10, true), (54, 10, true)]),
  (11, 26, 8, 0, 1,
   [(0, 0, false), (68, 0, false), (45, 0, true), (23, 0, true), (36, 1, false), (32, 1, false), (9, 1, true), (59, 1, true), (42, 2, false), (26, 2, false), (3, 2, true), (65, 2, true), (2, 3, false), (66, 3, false), (48, 3, true), (20, 3, true), (44, 4, false), (24, 4, false), (47, 4, true), (21, 4, true), (5, 5, false), (63, 5, false), (51, 5, true), (17, 5, true), (12, 6, false), (56, 6, false), (35, 6, true), (33, 6, true), (15, 7, false), (53, 7, false), (38, 7, true), (30, 7, true), (41, 8, false), (27, 8, false), (50, 8, true), (18, 8, true), (6, 9, false), (62, 9, false), (39, 9, true), (29, 9, true), (8, 10, false), (60, 10, false), (14, 10, true), (54, 10, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 69 seed 1000000001 138412 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 1177 h v

end

end Pilot.Q69

-- q = 75 (P design): a0 = 158346, J43f = 475039, JBf = 2617348, S = 714104, lm = 437452, TW = 81
namespace Pilot.Q75
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461513209044467289146144875832409753064029063915

set_option maxRecDepth 65536 in
def us : List Nat := [0, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 23, 24, 26, 29, 30, 33, 35, 36, 38, 39, 41, 44, 45, 48, 50, 51, 53, 54, 56, 59, 60, 63, 65, 66, 68, 69, 71, 74]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(116, 14), (29, 13), (1, 12), (1, 7), (1, 6), (2, 4), (4, 3)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (5, 29, 9, 1, 0,
   [(0, 0, false), (3, 0, false), (50, 0, false), (53, 0, false), (21, 0, false), (24, 0, false), (71, 0, false), (74, 0, false), (6, 1, false), (45, 1, false), (54, 1, false), (18, 1, false), (56, 1, false), (20, 1, false), (29, 1, false), (68, 1, false), (41, 2, false), (8, 2, false), (9, 2, false), (15, 2, false), (59, 2, false), (65, 2, false), (66, 2, false), (33, 2, false), (39, 3, false), (48, 3, false), (51, 3, false), (14, 3, false), (60, 3, false), (23, 3, false), (26, 3, false), (35, 3, false), (38, 4, false), (5, 4, false), (44, 4, false), (11, 4, false), (63, 4, false), (30, 4, false), (69, 4, false), (36, 4, false)]),
  (5, 27, 9, 0, 1,
   [(0, 0, false), (50, 0, false), (24, 0, false), (74, 0, false), (3, 0, true), (53, 0, true), (21, 0, true), (71, 0, true), (45, 1, false), (54, 1, false), (20, 1, false), (29, 1, false), (6, 1, true), (18, 1, true), (56, 1, true), (68, 1, true), (9, 2, false), (15, 2, false), (59, 2, false), (65, 2, false), (41, 2, true), (8, 2, true), (66, 2, true), (33, 2, true), (39, 3, false), (14, 3, false), (60, 3, false), (35, 3, false), (48, 3, true), (51, 3, true), (23, 3, true), (26, 3, true), (5, 4, false), (44, 4, false), (30, 4, false), (69, 4, false), (38, 4, true), (11, 4, true), (63, 4, true), (36, 4, true)]),
  (5, 27, 9, 0, 1,
   [(0, 0, false), (3, 0, false), (21, 0, false), (24, 0, false), (50, 0, true), (53, 0, true), (71, 0, true), (74, 0, true), (6, 1, false), (45, 1, false), (54, 1, false), (18, 1, false), (56, 1, true), (20, 1, true), (29, 1, true), (68, 1, true), (9, 2, false), (15, 2, false), (66, 2, false), (33, 2, false), (41, 2, true), (8, 2, true), (59, 2, true), (65, 2, true), (39, 3, false), (48, 3, false), (51, 3, false), (60, 3, false), (14, 3, true), (23, 3, true), (26, 3, true), (35, 3, true), (63, 4, false), (30, 4, false), (69, 4, false), (36, 4, false), (38, 4, true), (5, 4, true), (44, 4, true), (11, 4, true)]),
  (5, 27, 9, 0, 1,
   [(0, 0, false), (53, 0, false), (24, 0, false), (71, 0, false), (3, 0, true), (50, 0, true), (21, 0, true), (74, 0, true), (45, 1, false), (54, 1, false), (56, 1, false), (68, 1, false), (6, 1, true), (18, 1, true), (20, 1, true), (29, 1, true), (41, 2, false), (8, 2, false), (9, 2, false), (15, 2, false), (59, 2, true), (65, 2, true), (66, 2, true), (33, 2, true), (39, 3, false), (60, 3, false), (23, 3, false), (26, 3, false), (48, 3, true), (51, 3, true), (14, 3, true), (35, 3, true), (38, 4, false), (11, 4, false), (30, 4, false), (69, 4, false), (5, 4, true), (44, 4, true), (63, 4, true), (36, 4, true)]),
  (5, 27, 9, 0, 1,
   [(0, 0, false), (50, 0, false), (24, 0, true), (74, 0, true), (45, 1, false), (20, 1, false), (54, 1, true), (29, 1, true), (15, 2, false), (65, 2, false), (9, 2, true), (59, 2, true), (60, 3, false), (35, 3, false), (39, 3, true), (14, 3, true), (5, 4, false), (30, 4, false), (44, 4, true), (69, 4, true)]),
  (5, 27, 9, 0, 1,
   [(3, 0, false), (53, 0, false), (21, 0, true), (71, 0, true), (18, 1, false), (68, 1, false), (6, 1, true), (56, 1, true), (8, 2, false), (33, 2, false), (41, 2, true), (66, 2, true), (48, 3, false), (23, 3, false), (51, 3, true), (26, 3, true), (38, 4, false), (63, 4, false), (11, 4, true), (36, 4, true)]),
  (5, 27, 9, 0, 1,
   [(0, 0, false), (74, 0, false), (50, 0, true), (24, 0, true), (45, 1, false), (29, 1, false), (54, 1, true), (20, 1, true), (15, 2, false), (59, 2, false), (9, 2, true), (65, 2, true), (14, 3, false), (60, 3, false), (39, 3, true), (35, 3, true), (44, 4, false), (30, 4, false), (5, 4, true), (69, 4, true)]),
  (5, 27, 9, 0, 1,
   [(3, 0, false), (71, 0, false), (53, 0, true), (21, 0, true), (18, 1, false), (56, 1, false), (6, 1, true), (68, 1, true), (41, 2, false), (33, 2, false), (8, 2, true), (66, 2, true), (48, 3, false), (26, 3, false), (51, 3, true), (23, 3, true), (11, 4, false), (63, 4, false), (38, 4, true), (36, 4, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 75 seed 1000000001 158346 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 1090 h v

end

end Pilot.Q75

-- q = 77 (P design): a0 = 100047, J43f = 300143, JBf = 1653716, S = 451192, lm = 276395, TW = 81
namespace Pilot.Q77
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461519952002515043308745417480623912684191128527

set_option maxRecDepth 65536 in
def us : List Nat := [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 74, 75, 76]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(71, 14), (23, 13), (1, 10), (1, 9), (1, 8), (1, 7), (2, 4), (6, 3)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (5, 29, 9, 0, 0,
   [(0, 0, false), (44, 0, false), (54, 0, false), (21, 0, false), (65, 0, false), (33, 0, false), (40, 1, false), (47, 1, false), (14, 1, false), (58, 1, false), (25, 1, false), (69, 1, false), (2, 2, false), (46, 2, false), (13, 2, false), (19, 2, false), (68, 2, false), (35, 2, false), (39, 3, false), (6, 3, false), (50, 3, false), (61, 3, false), (28, 3, false), (72, 3, false), (1, 4, false), (9, 4, false), (53, 4, false), (20, 4, false), (64, 4, false), (34, 4, false)]),
  (5, 29, 9, 0, 0,
   [(43, 0, false), (11, 0, false), (55, 0, false), (22, 0, false), (32, 0, false), (76, 0, false), (7, 1, false), (51, 1, false), (18, 1, false), (62, 1, false), (29, 1, false), (36, 1, false), (41, 2, false), (8, 2, false), (57, 2, false), (63, 2, false), (30, 2, false), (74, 2, false), (4, 3, false), (48, 3, false), (15, 3, false), (26, 3, false), (70, 3, false), (37, 3, false), (42, 4, false), (12, 4, false), (56, 4, false), (23, 4, false), (67, 4, false), (75, 4, false)]),
  (5, 28, 9, 0, 1,
   [(0, 0, false), (11, 0, false), (22, 0, false), (43, 0, true), (21, 0, true), (32, 0, true), (40, 1, false), (51, 1, false), (62, 1, false), (47, 1, true), (58, 1, true), (69, 1, true), (2, 2, false), (13, 2, false), (68, 2, false), (41, 2, true), (19, 2, true), (30, 2, true), (4, 3, false), (15, 3, false), (70, 3, false), (39, 3, true), (50, 3, true), (28, 3, true), (1, 4, false), (56, 4, false), (67, 4, false), (42, 4, true), (53, 4, true), (64, 4, true)]),
  (5, 28, 9, 0, 1,
   [(44, 0, false), (55, 0, false), (33, 0, false), (54, 0, true), (65, 0, true), (76, 0, true), (7, 1, false), (18, 1, false), (29, 1, false), (14, 1, true), (25, 1, true), (36, 1, true), (46, 2, false), (57, 2, false), (35, 2, false), (8, 2, true), (63, 2, true), (74, 2, true), (48, 3, false), (26, 3, false), (37, 3, false), (6, 3, true), (61, 3, true), (72, 3, true), (12, 4, false), (23, 4, false), (34, 4, false), (9, 4, true), (20, 4, true), (75, 4, true)]),
  (5, 28, 9, 0, 1,
   [(0, 0, false), (54, 0, false), (32, 0, false), (43, 0, true), (55, 0, true), (65, 0, true), (40, 1, false), (47, 1, false), (18, 1, false), (51, 1, true), (62, 1, true), (69, 1, true), (46, 2, false), (63, 2, false), (35, 2, false), (2, 2, true), (8, 2, true), (57, 2, true), (39, 3, false), (61, 3, false), (28, 3, false), (6, 3, true), (50, 3, true), (72, 3, true), (42, 4, false), (53, 4, false), (67, 4, false), (1, 4, true), (20, 4, true), (64, 4, true)]),
  (5, 28, 9, 0, 1,
   [(11, 0, false), (21, 0, false), (33, 0, false), (44, 0, true), (22, 0, true), (76, 0, true), (7, 1, false), (14, 1, false), (25, 1, false), (58, 1, true), (29, 1, true), (36, 1, true), (19, 2, false), (68, 2, false), (74, 2, false), (41, 2, true), (13, 2, true), (30, 2, true), (4, 3, false), (26, 3, false), (70, 3, false), (48, 3, true), (15, 3, true), (37, 3, true), (12, 4, false), (56, 4, false), (75, 4, false), (9, 4, true), (23, 4, true), (34, 4, true)]),
  (5, 28, 9, 0, 1,
   [(0, 0, false), (11, 0, false), (33, 0, false), (44, 0, true), (55, 0, true), (22, 0, true), (40, 1, false), (18, 1, false), (69, 1, false), (47, 1, true), (14, 1, true), (25, 1, true), (41, 2, false), (8, 2, false), (30, 2, false), (2, 2, true), (57, 2, true), (63, 2, true), (4, 3, false), (50, 3, false), (70, 3, false), (39, 3, true), (15, 3, true), (28, 3, true), (9, 4, false), (56, 4, false), (64, 4, false), (1, 4, true), (53, 4, true), (34, 4, true)]),
  (5, 28, 9, 0, 1,
   [(43, 0, false), (65, 0, false), (76, 0, false), (54, 0, true), (21, 0, true), (32, 0, true), (7, 1, false), (58, 1, false), (36, 1, false), (51, 1, true), (62, 1, true), (29, 1, true), (46, 2, false), (68, 2, false), (35, 2, false), (13, 2, true), (19, 2, true), (74, 2, true), (6, 3, false), (26, 3, false), (72, 3, false), (48, 3, true), (61, 3, true), (37, 3, true), (12, 4, false), (20, 4, false), (67, 4, false), (42, 4, true), (23, 4, true), (75, 4, true)]),
  (5, 28, 9, 0, 1,
   [(0, 0, false), (55, 0, false), (21, 0, false), (76, 0, false), (43, 0, true), (54, 0, true), (22, 0, true), (33, 0, true), (7, 1, false), (14, 1, false), (62, 1, false), (69, 1, false), (40, 1, true), (47, 1, true), (29, 1, true), (36, 1, true), (41, 2, false), (13, 2, false), (63, 2, false), (35, 2, false), (8, 2, true), (57, 2, true), (19, 2, true), (68, 2, true), (6, 3, false), (48, 3, false), (28, 3, false), (70, 3, false), (50, 3, true), (15, 3, true), (61, 3, true), (26, 3, true), (42, 4, false), (56, 4, false), (20, 4, false), (34, 4, false), (1, 4, true), (12, 4, true), (64, 4, true), (75, 4, true)]),
  (5, 28, 9, 0, 1,
   [(44, 0, false), (11, 0, false), (65, 0, false), (32, 0, false), (43, 0, true), (54, 0, true), (22, 0, true), (33, 0, true), (51, 1, false), (18, 1, false), (58, 1, false), (25, 1, false), (40, 1, true), (47, 1, true), (29, 1, true), (36, 1, true), (2, 2, false), (46, 2, false), (30, 2, false), (74, 2, false), (8, 2, true), (57, 2, true), (19, 2, true), (68, 2, true), (39, 3, false), (4, 3, false), (72, 3, false), (37, 3, false), (50, 3, true), (15, 3, true), (61, 3, true), (26, 3, true), (9, 4, false), (53, 4, false), (23, 4, false), (67, 4, false), (1, 4, true), (12, 4, true), (64, 4, true), (75, 4, true)]),
  (5, 28, 9, 0, 1,
   [(0, 0, false), (43, 0, false), (54, 0, false), (55, 0, false), (21, 0, true), (22, 0, true), (33, 0, true), (76, 0, true), (7, 1, false), (47, 1, false), (62, 1, false), (36, 1, false), (40, 1, true), (14, 1, true), (29, 1, true), (69, 1, true), (8, 2, false), (13, 2, false), (19, 2, false), (35, 2, false), (41, 2, true), (57, 2, true), (63, 2, true), (68, 2, true), (48, 3, false), (50, 3, false), (61, 3, false), (70, 3, false), (6, 3, true), (15, 3, true), (26, 3, true), (28, 3, true), (56, 4, false), (64, 4, false), (34, 4, false), (75, 4, false), (1, 4, true), (42, 4, true), (12, 4, true), (20, 4, true)]),
  (5, 28, 9, 0, 1,
   [(43, 0, false), (44, 0, false), (11, 0, false), (54, 0, false), (22, 0, true), (65, 0, true), (32, 0, true), (33, 0, true), (47, 1, false), (51, 1, false), (18, 1, false), (36, 1, false), (40, 1, true), (58, 1, true), (25, 1, true), (29, 1, true), (2, 2, false), (46, 2, false), (8, 2, false), (19, 2, false), (57, 2, true), (68, 2, true), (30, 2, true), (74, 2, true), (4, 3, false), (50, 3, false), (61, 3, false), (37, 3, false), (39, 3, true), (15, 3, true), (26, 3, true), (72, 3, true), (23, 4, false), (64, 4, false), (67, 4, false), (75, 4, false), (1, 4, true), (9, 4, true), (12, 4, true), (53, 4, true)]),
  (5, 28, 9, 0, 1,
   [(0, 0, false), (43, 0, false), (21, 0, false), (22, 0, false), (54, 0, true), (55, 0, true), (33, 0, true), (76, 0, true), (7, 1, false), (14, 1, false), (29, 1, false), (36, 1, false), (40, 1, true), (47, 1, true), (62, 1, true), (69, 1, true), (8, 2, false), (57, 2, false), (63, 2, false), (35, 2, false), (41, 2, true), (13, 2, true), (19, 2, true), (68, 2, true), (50, 3, false), (15, 3, false), (28, 3, false), (70, 3, false), (6, 3, true), (48, 3, true), (61, 3, true), (26, 3, true), (1, 4, false), (42, 4, false), (56, 4, false), (64, 4, false), (12, 4, true), (20, 4, true), (34, 4, true), (75, 4, true)]),
  (5, 28, 9, 0, 1,
   [(43, 0, false), (11, 0, false), (22, 0, false), (32, 0, false), (44, 0, true), (54, 0, true), (65, 0, true), (33, 0, true), (18, 1, false), (25, 1, false), (29, 1, false), (36, 1, false), (40, 1, true), (47, 1, true), (51, 1, true), (58, 1, true), (46, 2, false), (8, 2, false), (57, 2, false), (74, 2, false), (2, 2, true), (19, 2, true), (68, 2, true), (30, 2, true), (39, 3, false), (4, 3, false), (50, 3, false), (15, 3, false), (61, 3, true), (26, 3, true), (72, 3, true), (37, 3, true), (1, 4, false), (53, 4, false), (64, 4, false), (67, 4, false), (9, 4, true), (12, 4, true), (23, 4, true), (75, 4, true)]),
  (5, 28, 9, 0, 1,
   [(0, 0, false), (54, 0, false), (22, 0, false), (76, 0, false), (43, 0, true), (55, 0, true), (21, 0, true), (33, 0, true), (7, 1, false), (47, 1, false), (29, 1, false), (69, 1, false), (40, 1, true), (14, 1, true), (62, 1, true), (36, 1, true), (41, 2, false), (57, 2, false), (19, 2, false), (35, 2, false), (8, 2, true), (13, 2, true), (63, 2, true), (68, 2, true), (6, 3, false), (15, 3, false), (61, 3, false), (70, 3, false), (48, 3, true), (50, 3, true), (26, 3, true), (28, 3, true), (1, 4, false), (56, 4, false), (20, 4, false), (75, 4, false), (42, 4, true), (12, 4, true), (64, 4, true), (34, 4, true)]),
  (5, 28, 9, 0, 1,
   [(11, 0, false), (54, 0, false), (22, 0, false), (65, 0, false), (43, 0, true), (44, 0, true), (32, 0, true), (33, 0, true), (47, 1, false), (18, 1, false), (58, 1, false), (29, 1, false), (40, 1, true), (51, 1, true), (25, 1, true), (36, 1, true), (46, 2, false), (57, 2, false), (19, 2, false), (30, 2, false), (2, 2, true), (8, 2, true), (68, 2, true), (74, 2, true), (4, 3, false), (15, 3, false), (61, 3, false), (72, 3, false), (39, 3, true), (50, 3, true), (26, 3, true), (37, 3, true), (1, 4, false), (9, 4, false), (67, 4, false), (75, 4, false), (12, 4, true), (53, 4, true), (23, 4, true), (64, 4, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 77 seed 1000000001 100047 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 2250 h v

end

end Pilot.Q77

-- q = 81 (P design): a0 = 125624, J43f = 376872, JBf = 2076471, S = 566534, lm = 347052, TW = 81
namespace Pilot.Q81
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461516223248370757586599121433785096931554593476

set_option maxRecDepth 65536 in
def us : List Nat := [0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39, 41, 42, 44, 45, 47, 48, 50, 51, 53, 54, 56, 57, 59, 60, 62, 63, 65, 66, 68, 69, 71, 72, 74, 75, 77, 78, 80]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(91, 14), (25, 13), (1, 11), (1, 10), (1, 9), (1, 8), (1, 6), (1, 5), (6, 3)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (9, 29, 9, 1, 0,
   [(0, 0, false), (53, 0, false), (54, 0, false), (26, 0, false), (27, 0, false), (80, 0, false), (42, 1, false), (11, 1, false), (15, 1, false), (65, 1, false), (69, 1, false), (38, 1, false), (5, 2, false), (48, 2, false), (59, 2, false), (21, 2, false), (32, 2, false), (75, 2, false), (45, 3, false), (8, 3, false), (18, 3, false), (62, 3, false), (72, 3, false), (35, 3, false), (6, 4, false), (47, 4, false), (60, 4, false), (20, 4, false), (33, 4, false), (74, 4, false), (41, 5, false), (12, 5, false), (14, 5, false), (66, 5, false), (68, 5, false), (39, 5, false), (44, 6, false), (9, 6, false), (17, 6, false), (63, 6, false), (71, 6, false), (36, 6, false), (2, 7, false), (51, 7, false), (56, 7, false), (24, 7, false), (29, 7, false), (78, 7, false), (3, 8, false), (50, 8, false), (57, 8, false), (23, 8, false), (30, 8, false), (77, 8, false)]),
  (9, 27, 9, 0, 1,
   [(0, 0, false), (54, 0, false), (27, 0, false), (53, 0, true), (26, 0, true), (80, 0, true), (42, 1, false), (15, 1, false), (69, 1, false), (11, 1, true), (65, 1, true), (38, 1, true), (48, 2, false), (21, 2, false), (75, 2, false), (5, 2, true), (59, 2, true), (32, 2, true), (45, 3, false), (18, 3, false), (72, 3, false), (8, 3, true), (62, 3, true), (35, 3, true), (6, 4, false), (60, 4, false), (33, 4, false), (47, 4, true), (20, 4, true), (74, 4, true), (12, 5, false), (66, 5, false), (39, 5, false), (41, 5, true), (14, 5, true), (68, 5, true), (9, 6, false), (63, 6, false), (36, 6, false), (44, 6, true), (17, 6, true), (71, 6, true), (51, 7, false), (24, 7, false), (78, 7, false), (2, 7, true), (56, 7, true), (29, 7, true), (3, 8, false), (57, 8, false), (30, 8, false), (50, 8, true), (23, 8, true), (77, 8, true)]),
  (9, 27, 9, 0, 1,
   [(0, 0, false), (80, 0, false), (53, 0, true), (27, 0, true), (42, 1, false), (38, 1, false), (11, 1, true), (69, 1, true), (48, 2, false), (32, 2, false), (5, 2, true), (75, 2, true), (8, 3, false), (72, 3, false), (18, 3, true), (62, 3, true), (6, 4, false), (74, 4, false), (47, 4, true), (33, 4, true), (14, 5, false), (66, 5, false), (12, 5, true), (68, 5, true), (17, 6, false), (63, 6, false), (9, 6, true), (71, 6, true), (51, 7, false), (29, 7, false), (2, 7, true), (78, 7, true), (3, 8, false), (77, 8, false), (50, 8, true), (30, 8, true)]),
  (9, 27, 9, 0, 1,
   [(54, 0, false), (26, 0, false), (53, 0, true), (27, 0, true), (15, 1, false), (65, 1, false), (11, 1, true), (69, 1, true), (59, 2, false), (21, 2, false), (5, 2, true), (75, 2, true), (45, 3, false), (35, 3, false), (18, 3, true), (62, 3, true), (60, 4, false), (20, 4, false), (47, 4, true), (33, 4, true), (41, 5, false), (39, 5, false), (12, 5, true), (68, 5, true), (44, 6, false), (36, 6, false), (9, 6, true), (71, 6, true), (56, 7, false), (24, 7, false), (2, 7, true), (78, 7, true), (57, 8, false), (23, 8, false), (50, 8, true), (30, 8, true)]),
  (9, 27, 9, 0, 1,
   [(0, 0, false), (53, 0, false), (27, 0, true), (80, 0, true), (42, 1, false), (11, 1, false), (69, 1, true), (38, 1, true), (5, 2, false), (48, 2, false), (32, 2, true), (75, 2, true), (62, 3, false), (72, 3, false), (8, 3, true), (18, 3, true), (6, 4, false), (47, 4, false), (33, 4, true), (74, 4, true), (66, 5, false), (68, 5, false), (12, 5, true), (14, 5, true), (63, 6, false), (71, 6, false), (9, 6, true), (17, 6, true), (2, 7, false), (51, 7, false), (29, 7, true), (78, 7, true), (3, 8, false), (50, 8, false), (30, 8, true), (77, 8, true)]),
  (9, 27, 9, 0, 1,
   [(53, 0, false), (54, 0, false), (26, 0, true), (27, 0, true), (11, 1, false), (15, 1, false), (65, 1, true), (69, 1, true), (5, 2, false), (21, 2, false), (59, 2, true), (75, 2, true), (45, 3, false), (62, 3, false), (18, 3, true), (35, 3, true), (47, 4, false), (60, 4, false), (20, 4, true), (33, 4, true), (68, 5, false), (39, 5, false), (41, 5, true), (12, 5, true), (71, 6, false), (36, 6, false), (44, 6, true), (9, 6, true), (2, 7, false), (24, 7, false), (56, 7, true), (78, 7, true), (50, 8, false), (57, 8, false), (23, 8, true), (30, 8, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 81 seed 1000000001 125624 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 1476 h v

end

end Pilot.Q81

-- q = 85 (P design): a0 = 95158, J43f = 285475, JBf = 1572895, S = 429141, lm = 262887, TW = 81
namespace Pilot.Q85
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461520893078797301715324353156704824866598861274

set_option maxRecDepth 65536 in
def us : List Nat := [0, 1, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 28, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 53, 54, 55, 56, 58, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 78, 79, 80, 81, 83, 84]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(68, 14), (21, 13), (1, 10), (1, 8), (1, 5), (1, 4), (6, 3)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (8, 29, 9, 1, 0,
   [(0, 0, false), (6, 0, false), (50, 0, false), (61, 0, false), (23, 0, false), (34, 0, false), (78, 0, false), (84, 0, false), (1, 1, false), (14, 1, false), (18, 1, false), (19, 1, false), (65, 1, false), (66, 1, false), (70, 1, false), (83, 1, false), (43, 2, false), (4, 2, false), (55, 2, false), (58, 2, false), (26, 2, false), (29, 2, false), (80, 2, false), (41, 2, false), (45, 3, false), (3, 3, false), (5, 3, false), (13, 3, false), (71, 3, false), (79, 3, false), (81, 3, false), (39, 3, false), (44, 4, false), (51, 4, false), (10, 4, false), (16, 4, false), (68, 4, false), (74, 4, false), (33, 4, false), (40, 4, false), (48, 5, false), (49, 5, false), (53, 5, false), (15, 5, false), (69, 5, false), (31, 5, false), (35, 5, false), (36, 5, false), (46, 6, false), (9, 6, false), (60, 6, false), (63, 6, false), (21, 6, false), (24, 6, false), (75, 6, false), (38, 6, false), (11, 7, false), (54, 7, false), (56, 7, false), (20, 7, false), (64, 7, false), (28, 7, false), (30, 7, false), (73, 7, false)]),
  (8, 27, 9, 0, 1,
   [(0, 0, false), (6, 0, false), (78, 0, false), (84, 0, false), (50, 0, true), (61, 0, true), (23, 0, true), (34, 0, true), (1, 1, false), (19, 1, false), (65, 1, false), (83, 1, false), (14, 1, true), (18, 1, true), (66, 1, true), (70, 1, true), (4, 2, false), (58, 2, false), (26, 2, false), (80, 2, false), (43, 2, true), (55, 2, true), (29, 2, true), (41, 2, true), (5, 3, false), (13, 3, false), (71, 3, false), (79, 3, false), (45, 3, true), (3, 3, true), (81, 3, true), (39, 3, true), (44, 4, false), (16, 4, false), (68, 4, false), (40, 4, false), (51, 4, true), (10, 4, true), (74, 4, true), (33, 4, true), (48, 5, false), (49, 5, false), (35, 5, false), (36, 5, false), (53, 5, true), (15, 5, true), (69, 5, true), (31, 5, true), (60, 6, false), (63, 6, false), (21, 6, false), (24, 6, false), (46, 6, true), (9, 6, true), (75, 6, true), (38, 6, true), (11, 7, false), (20, 7, false), (64, 7, false), (73, 7, false), (54, 7, true), (56, 7, true), (28, 7, true), (30, 7, true)]),
  (8, 27, 9, 0, 1,
   [(0, 0, false), (50, 0, false), (34, 0, false), (84, 0, false), (6, 0, true), (61, 0, true), (23, 0, true), (78, 0, true), (1, 1, false), (18, 1, false), (66, 1, false), (83, 1, false), (14, 1, true), (19, 1, true), (65, 1, true), (70, 1, true), (4, 2, false), (55, 2, false), (29, 2, false), (80, 2, false), (43, 2, true), (58, 2, true), (26, 2, true), (41, 2, true), (3, 3, false), (13, 3, false), (71, 3, false), (81, 3, false), (45, 3, true), (5, 3, true), (79, 3, true), (39, 3, true), (44, 4, false), (10, 4, false), (74, 4, false), (40, 4, false), (51, 4, true), (16, 4, true), (68, 4, true), (33, 4, true), (48, 5, false), (53, 5, false), (31, 5, false), (36, 5, false), (49, 5, true), (15, 5, true), (69, 5, true), (35, 5, true), (9, 6, false), (60, 6, false), (24, 6, false), (75, 6, false), (46, 6, true), (63, 6, true), (21, 6, true), (38, 6, true), (11, 7, false), (56, 7, false), (28, 7, false), (73, 7, false), (54, 7, true), (20, 7, true), (64, 7, true), (30, 7, true)]),
  (8, 27, 9, 0, 1,
   [(0, 0, false), (61, 0, false), (23, 0, false), (84, 0, false), (6, 0, true), (50, 0, true), (34, 0, true), (78, 0, true), (1, 1, false), (14, 1, false), (70, 1, false), (83, 1, false), (18, 1, true), (19, 1, true), (65, 1, true), (66, 1, true), (43, 2, false), (4, 2, false), (80, 2, false), (41, 2, false), (55, 2, true), (58, 2, true), (26, 2, true), (29, 2, true), (45, 3, false), (13, 3, false), (71, 3, false), (39, 3, false), (3, 3, true), (5, 3, true), (79, 3, true), (81, 3, true), (44, 4, false), (51, 4, false), (33, 4, false), (40, 4, false), (10, 4, true), (16, 4, true), (68, 4, true), (74, 4, true), (48, 5, false), (15, 5, false), (69, 5, false), (36, 5, false), (49, 5, true), (53, 5, true), (31, 5, true), (35, 5, true), (46, 6, false), (60, 6, false), (24, 6, false), (38, 6, false), (9, 6, true), (63, 6, true), (21, 6, true), (75, 6, true), (11, 7, false), (54, 7, false), (30, 7, false), (73, 7, false), (56, 7, true), (20, 7, true), (64, 7, true), (28, 7, true)]),
  (8, 27, 9, 0, 1,
   [(0, 0, false), (50, 0, false), (34, 0, true), (84, 0, true), (1, 1, false), (66, 1, false), (18, 1, true), (83, 1, true), (4, 2, false), (29, 2, false), (55, 2, true), (80, 2, true), (3, 3, false), (13, 3, false), (71, 3, true), (81, 3, true), (10, 4, false), (40, 4, false), (44, 4, true), (74, 4, true), (31, 5, false), (36, 5, false), (48, 5, true), (53, 5, true), (9, 6, false), (24, 6, false), (60, 6, true), (75, 6, true), (28, 7, false), (73, 7, false), (11, 7, true), (56, 7, true)]),
  (8, 27, 9, 0, 1,
   [(6, 0, false), (61, 0, false), (23, 0, true), (78, 0, true), (14, 1, false), (19, 1, false), (65, 1, true), (70, 1, true), (43, 2, false), (58, 2, false), (26, 2, true), (41, 2, true), (45, 3, false), (5, 3, false), (79, 3, true), (39, 3, true), (51, 4, false), (16, 4, false), (68, 4, true), (33, 4, true), (49, 5, false), (69, 5, false), (15, 5, true), (35, 5, true), (63, 6, false), (38, 6, false), (46, 6, true), (21, 6, true), (20, 7, false), (30, 7, false), (54, 7, true), (64, 7, true)]),
  (8, 27, 9, 0, 1,
   [(0, 0, false), (34, 0, false), (50, 0, true), (84, 0, true), (1, 1, false), (18, 1, false), (66, 1, true), (83, 1, true), (4, 2, false), (55, 2, false), (29, 2, true), (80, 2, true), (13, 3, false), (81, 3, false), (3, 3, true), (71, 3, true), (74, 4, false), (40, 4, false), (44, 4, true), (10, 4, true), (53, 5, false), (36, 5, false), (48, 5, true), (31, 5, true), (24, 6, false), (75, 6, false), (9, 6, true), (60, 6, true), (56, 7, false), (73, 7, false), (11, 7, true), (28, 7, true)]),
  (8, 27, 9, 0, 1,
   [(6, 0, false), (23, 0, false), (61, 0, true), (78, 0, true), (19, 1, false), (70, 1, false), (14, 1, true), (65, 1, true), (58, 2, false), (41, 2, false), (43, 2, true), (26, 2, true), (5, 3, false), (39, 3, false), (45, 3, true), (79, 3, true), (16, 4, false), (33, 4, false), (51, 4, true), (68, 4, true), (49, 5, false), (15, 5, false), (69, 5, true), (35, 5, true), (46, 6, false), (63, 6, false), (21, 6, true), (38, 6, true), (54, 7, false), (20, 7, false), (64, 7, true), (30, 7, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 85 seed 1000000001 95158 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 1744 h v

end

end Pilot.Q85

-- q = 87 (P design): a0 = 109074, J43f = 327224, JBf = 1802924, S = 491901, lm = 301333, TW = 81
namespace Pilot.Q87
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461518436296843122595142938374183357757292642191

set_option maxRecDepth 65536 in
def us : List Nat := [0, 2, 3, 5, 6, 8, 9, 11, 12, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39, 41, 42, 44, 45, 47, 48, 50, 51, 53, 54, 56, 57, 59, 60, 62, 63, 65, 66, 68, 69, 71, 74, 75, 77, 78, 80, 81, 83, 84, 86]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(78, 14), (24, 13), (1, 10), (1, 7), (1, 6), (2, 4)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (7, 29, 9, 1, 0,
   [(0, 0, false), (8, 0, false), (57, 0, false), (20, 0, false), (66, 0, false), (29, 0, false), (78, 0, false), (86, 0, false), (3, 1, false), (54, 1, false), (56, 1, false), (59, 1, false), (27, 1, false), (30, 1, false), (32, 1, false), (83, 1, false), (47, 2, false), (53, 2, false), (18, 2, false), (62, 2, false), (24, 2, false), (68, 2, false), (33, 2, false), (39, 2, false), (44, 3, false), (2, 3, false), (15, 3, false), (60, 3, false), (26, 3, false), (71, 3, false), (84, 3, false), (42, 3, false), (50, 4, false), (11, 4, false), (17, 4, false), (21, 4, false), (65, 4, false), (69, 4, false), (75, 4, false), (36, 4, false), (5, 5, false), (6, 5, false), (51, 5, false), (63, 5, false), (23, 5, false), (35, 5, false), (80, 5, false), (81, 5, false), (45, 6, false), (48, 6, false), (9, 6, false), (12, 6, false), (74, 6, false), (77, 6, false), (38, 6, false), (41, 6, false)]),
  (7, 27, 9, 0, 1,
   [(0, 0, false), (57, 0, false), (29, 0, false), (86, 0, false), (8, 0, true), (20, 0, true), (66, 0, true), (78, 0, true), (3, 1, false), (54, 1, false), (32, 1, false), (83, 1, false), (56, 1, true), (59, 1, true), (27, 1, true), (30, 1, true), (53, 2, false), (62, 2, false), (24, 2, false), (33, 2, false), (47, 2, true), (18, 2, true), (68, 2, true), (39, 2, true), (2, 3, false), (60, 3, false), (26, 3, false), (84, 3, false), (44, 3, true), (15, 3, true), (71, 3, true), (42, 3, true), (11, 4, false), (17, 4, false), (69, 4, false), (75, 4, false), (50, 4, true), (21, 4, true), (65, 4, true), (36, 4, true), (6, 5, false), (51, 5, false), (35, 5, false), (80, 5, false), (5, 5, true), (63, 5, true), (23, 5, true), (81, 5, true), (45, 6, false), (12, 6, false), (74, 6, false), (41, 6, false), (48, 6, true), (9, 6, true), (77, 6, true), (38, 6, true)]),
  (7, 27, 9, 0, 1,
   [(0, 0, false), (8, 0, false), (57, 0, false), (20, 0, false), (66, 0, true), (29, 0, true), (78, 0, true), (86, 0, true), (3, 1, false), (54, 1, false), (56, 1, false), (59, 1, false), (27, 1, true), (30, 1, true), (32, 1, true), (83, 1, true), (47, 2, false), (24, 2, false), (68, 2, false), (33, 2, false), (53, 2, true), (18, 2, true), (62, 2, true), (39, 2, true), (44, 3, false), (60, 3, false), (71, 3, false), (84, 3, false), (2, 3, true), (15, 3, true), (26, 3, true), (42, 3, true), (50, 4, false), (65, 4, false), (69, 4, false), (75, 4, false), (11, 4, true), (17, 4, true), (21, 4, true), (36, 4, true), (5, 5, false), (6, 5, false), (51, 5, false), (23, 5, false), (63, 5, true), (35, 5, true), (80, 5, true), (81, 5, true), (45, 6, false), (12, 6, false), (77, 6, false), (38, 6, false), (48, 6, true), (9, 6, true), (74, 6, true), (41, 6, true)]),
  (7, 27, 9, 0, 1,
   [(0, 0, false), (57, 0, false), (66, 0, false), (78, 0, false), (8, 0, true), (20, 0, true), (29, 0, true), (86, 0, true), (3, 1, false), (54, 1, false), (27, 1, false), (30, 1, false), (56, 1, true), (59, 1, true), (32, 1, true), (83, 1, true), (18, 2, false), (24, 2, false), (33, 2, false), (39, 2, false), (47, 2, true), (53, 2, true), (62, 2, true), (68, 2, true), (15, 3, false), (60, 3, false), (84, 3, false), (42, 3, false), (44, 3, true), (2, 3, true), (26, 3, true), (71, 3, true), (21, 4, false), (69, 4, false), (75, 4, false), (36, 4, false), (50, 4, true), (11, 4, true), (17, 4, true), (65, 4, true), (6, 5, false), (51, 5, false), (63, 5, false), (81, 5, false), (5, 5, true), (23, 5, true), (35, 5, true), (80, 5, true), (45, 6, false), (48, 6, false), (9, 6, false), (12, 6, false), (74, 6, true), (77, 6, true), (38, 6, true), (41, 6, true)]),
  (7, 27, 9, 0, 1,
   [(0, 0, false), (29, 0, false), (57, 0, true), (86, 0, true), (3, 1, false), (32, 1, false), (54, 1, true), (83, 1, true), (53, 2, false), (24, 2, false), (62, 2, true), (33, 2, true), (26, 3, false), (84, 3, false), (2, 3, true), (60, 3, true), (11, 4, false), (69, 4, false), (17, 4, true), (75, 4, true), (51, 5, false), (80, 5, false), (6, 5, true), (35, 5, true), (12, 6, false), (41, 6, false), (45, 6, true), (74, 6, true)]),
  (7, 27, 9, 0, 1,
   [(8, 0, false), (66, 0, false), (20, 0, true), (78, 0, true), (59, 1, false), (30, 1, false), (56, 1, true), (27, 1, true), (68, 2, false), (39, 2, false), (47, 2, true), (18, 2, true), (44, 3, false), (15, 3, false), (71, 3, true), (42, 3, true), (50, 4, false), (21, 4, false), (65, 4, true), (36, 4, true), (5, 5, false), (63, 5, false), (23, 5, true), (81, 5, true), (9, 6, false), (38, 6, false), (48, 6, true), (77, 6, true)]),
  (7, 27, 9, 0, 1,
   [(0, 0, false), (86, 0, false), (57, 0, true), (29, 0, true), (3, 1, false), (83, 1, false), (54, 1, true), (32, 1, true), (62, 2, false), (24, 2, false), (53, 2, true), (33, 2, true), (2, 3, false), (84, 3, false), (60, 3, true), (26, 3, true), (17, 4, false), (69, 4, false), (11, 4, true), (75, 4, true), (51, 5, false), (35, 5, false), (6, 5, true), (80, 5, true), (12, 6, false), (74, 6, false), (45, 6, true), (41, 6, true)]),
  (7, 27, 9, 0, 1,
   [(8, 0, false), (78, 0, false), (20, 0, true), (66, 0, true), (59, 1, false), (27, 1, false), (56, 1, true), (30, 1, true), (18, 2, false), (68, 2, false), (47, 2, true), (39, 2, true), (44, 3, false), (42, 3, false), (15, 3, true), (71, 3, true), (50, 4, false), (36, 4, false), (21, 4, true), (65, 4, true), (5, 5, false), (81, 5, false), (63, 5, true), (23, 5, true), (48, 6, false), (38, 6, false), (9, 6, true), (77, 6, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 87 seed 1000000001 109074 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 1526 h v

end

end Pilot.Q87

-- q = 91 (U design): a0 = 82182, J43f = 246546, JBf = 1358410, S = 370622, lm = 227038, TW = 81
namespace Pilot.Q91
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461523933483235164184959499446525441935239243993

set_option maxRecDepth 65536 in
def us : List Nat := [0, 46, 1, 47, 2, 48, 49, 4, 50, 5, 51, 7, 53, 8, 54, 9, 55, 56, 11, 57, 12, 13, 14, 60, 15, 61, 16, 62, 63, 18, 64, 65, 20, 21, 67, 22, 68, 23, 69, 70, 25, 26, 72, 27, 28, 74, 29, 75, 30, 76, 77, 78, 33, 79, 34, 35, 81, 36, 82, 37, 83, 39, 85, 40, 86, 41, 42, 88, 43, 89, 44, 90]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(58, 14), (19, 13), (1, 12), (1, 10), (1, 9), (1, 8), (1, 6), (1, 5), (1, 4), (5, 3)]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecUB 91 seed 1000000001 82182 27 30 10 us h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 2160 h v

end

end Pilot.Q91

-- q = 93 (P design): a0 = 103809, J43f = 311427, JBf = 1715886, S = 468154, lm = 286785, TW = 81
namespace Pilot.Q93
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461519288423449529452919660648542023043870515220

set_option maxRecDepth 65536 in
def us : List Nat := [0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 17, 18, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39, 41, 42, 44, 45, 47, 48, 50, 51, 53, 54, 56, 57, 59, 60, 62, 63, 65, 66, 68, 69, 71, 72, 74, 75, 78, 80, 81, 83, 84, 86, 87, 89, 90, 92]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(75, 14), (21, 13), (1, 11), (1, 10), (1, 9), (1, 6), (1, 5), (7, 3)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (10, 29, 9, 1, 0,
   [(0, 0, false), (2, 0, false), (12, 0, false), (62, 0, false), (74, 0, false), (33, 0, false), (5, 1, false), (27, 1, false), (75, 1, false), (36, 1, false), (89, 1, false), (44, 1, false), (54, 2, false), (60, 2, false), (23, 2, false), (24, 2, false), (29, 2, false), (86, 2, false), (14, 3, false), (21, 3, false), (72, 3, false), (83, 3, false), (41, 3, false), (45, 3, false), (50, 4, false), (53, 4, false), (66, 4, false), (81, 4, false), (35, 4, false), (84, 4, false), (59, 5, false), (18, 5, false), (30, 5, false), (80, 5, false), (90, 5, false), (92, 5, false), (48, 6, false), (3, 6, false), (56, 6, false), (17, 6, false), (65, 6, false), (87, 6, false), (6, 7, false), (63, 7, false), (68, 7, false), (69, 7, false), (32, 7, false), (38, 7, false), (47, 8, false), (51, 8, false), (9, 8, false), (20, 8, false), (71, 8, false), (78, 8, false), (8, 9, false), (57, 9, false), (11, 9, false), (26, 9, false), (39, 9, false), (42, 9, false)]),
  (10, 27, 9, 0, 1,
   [(0, 0, false), (12, 0, false), (33, 0, false), (2, 0, true), (62, 0, true), (74, 0, true), (27, 1, false), (75, 1, false), (36, 1, false), (5, 1, true), (89, 1, true), (44, 1, true), (54, 2, false), (60, 2, false), (24, 2, false), (23, 2, true), (29, 2, true), (86, 2, true), (21, 3, false), (72, 3, false), (45, 3, false), (14, 3, true), (83, 3, true), (41, 3, true), (66, 4, false), (81, 4, false), (84, 4, false), (50, 4, true), (53, 4, true), (35, 4, true), (18, 5, false), (30, 5, false), (90, 5, false), (59, 5, true), (80, 5, true), (92, 5, true), (48, 6, false), (3, 6, false), (87, 6, false), (56, 6, true), (17, 6, true), (65, 6, true), (6, 7, false), (63, 7, false), (69, 7, false), (68, 7, true), (32, 7, true), (38, 7, true), (51, 8, false), (9, 8, false), (78, 8, false), (47, 8, true), (20, 8, true), (71, 8, true), (57, 9, false), (39, 9, false), (42, 9, false), (8, 9, true), (11, 9, true), (26, 9, true)]),
  (10, 27, 9, 0, 1,
   [(0, 0, false), (62, 0, false), (2, 0, true), (33, 0, true), (75, 1, false), (44, 1, false), (5, 1, true), (36, 1, true), (54, 2, false), (23, 2, false), (24, 2, true), (86, 2, true), (14, 3, false), (45, 3, false), (72, 3, true), (41, 3, true), (50, 4, false), (81, 4, false), (66, 4, true), (35, 4, true), (30, 5, false), (92, 5, false), (59, 5, true), (90, 5, true), (48, 6, false), (17, 6, false), (56, 6, true), (87, 6, true), (69, 7, false), (38, 7, false), (6, 7, true), (68, 7, true), (47, 8, false), (78, 8, false), (51, 8, true), (20, 8, true), (11, 9, false), (42, 9, false), (57, 9, true), (26, 9, true)]),
  (10, 27, 9, 0, 1,
   [(12, 0, false), (74, 0, false), (2, 0, true), (33, 0, true), (27, 1, false), (89, 1, false), (5, 1, true), (36, 1, true), (60, 2, false), (29, 2, false), (24, 2, true), (86, 2, true), (21, 3, false), (83, 3, false), (72, 3, true), (41, 3, true), (53, 4, false), (84, 4, false), (66, 4, true), (35, 4, true), (18, 5, false), (80, 5, false), (59, 5, true), (90, 5, true), (3, 6, false), (65, 6, false), (56, 6, true), (87, 6, true), (63, 7, false), (32, 7, false), (6, 7, true), (68, 7, true), (9, 8, false), (71, 8, false), (51, 8, true), (20, 8, true), (8, 9, false), (39, 9, false), (57, 9, true), (26, 9, true)]),
  (10, 27, 9, 0, 1,
   [(0, 0, false), (2, 0, false), (62, 0, true), (33, 0, true), (5, 1, false), (75, 1, false), (36, 1, true), (44, 1, true), (54, 2, false), (86, 2, false), (23, 2, true), (24, 2, true), (41, 3, false), (45, 3, false), (14, 3, true), (72, 3, true), (81, 4, false), (35, 4, false), (50, 4, true), (66, 4, true), (59, 5, false), (30, 5, false), (90, 5, true), (92, 5, true), (48, 6, false), (56, 6, false), (17, 6, true), (87, 6, true), (68, 7, false), (69, 7, false), (6, 7, true), (38, 7, true), (20, 8, false), (78, 8, false), (47, 8, true), (51, 8, true), (26, 9, false), (42, 9, false), (57, 9, true), (11, 9, true)]),
  (10, 27, 9, 0, 1,
   [(2, 0, false), (12, 0, false), (74, 0, true), (33, 0, true), (5, 1, false), (27, 1, false), (36, 1, true), (89, 1, true), (60, 2, false), (86, 2, false), (24, 2, true), (29, 2, true), (21, 3, false), (41, 3, false), (72, 3, true), (83, 3, true), (35, 4, false), (84, 4, false), (53, 4, true), (66, 4, true), (59, 5, false), (18, 5, false), (80, 5, true), (90, 5, true), (3, 6, false), (56, 6, false), (65, 6, true), (87, 6, true), (63, 7, false), (68, 7, false), (6, 7, true), (32, 7, true), (9, 8, false), (20, 8, false), (51, 8, true), (71, 8, true), (26, 9, false), (39, 9, false), (8, 9, true), (57, 9, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 93 seed 1000000001 103809 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 1640 h v

end

end Pilot.Q93

-- q = 95 (P design): a0 = 84250, J43f = 252752, JBf = 1392603, S = 379952, lm = 232754, TW = 81
namespace Pilot.Q95
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461523386028992992278737250405591689456392150670

set_option maxRecDepth 65536 in
def us : List Nat := [0, 1, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 86, 88, 89, 90, 91, 93, 94]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(60, 14), (19, 13), (1, 10), (1, 7), (1, 6), (2, 4)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (9, 30, 10, 1, 0,
   [(0, 0, false), (18, 0, false), (19, 0, false), (56, 0, false), (75, 0, false), (38, 0, false), (94, 0, false), (76, 0, false), (48, 1, false), (84, 1, false), (86, 1, false), (65, 1, false), (8, 1, false), (29, 1, false), (46, 1, false), (10, 1, false), (49, 2, false), (26, 2, false), (30, 2, false), (83, 2, false), (64, 2, false), (11, 2, false), (45, 2, false), (68, 2, false), (51, 3, false), (5, 3, false), (13, 3, false), (24, 3, false), (81, 3, false), (70, 3, false), (43, 3, false), (89, 3, false), (55, 4, false), (58, 4, false), (74, 4, false), (1, 4, false), (20, 4, false), (93, 4, false), (39, 4, false), (36, 4, false), (63, 5, false), (69, 5, false), (6, 5, false), (50, 5, false), (88, 5, false), (44, 5, false), (31, 5, false), (25, 5, false), (79, 6, false), (91, 6, false), (60, 6, false), (53, 6, false), (34, 6, false), (41, 6, false), (15, 6, false), (3, 6, false), (16, 7, false), (40, 7, false), (73, 7, false), (59, 7, false), (21, 7, false), (35, 7, false), (78, 7, false), (54, 7, false), (80, 8, false), (33, 8, false), (4, 8, false), (71, 8, false), (90, 8, false), (23, 8, false), (14, 8, false), (61, 8, false)]),
  (9, 27, 9, 0, 1,
   [(0, 0, false), (19, 0, false), (75, 0, false), (94, 0, false), (18, 0, true), (56, 0, true), (38, 0, true), (76, 0, true), (84, 1, false), (65, 1, false), (29, 1, false), (10, 1, false), (48, 1, true), (86, 1, true), (8, 1, true), (46, 1, true), (49, 2, false), (30, 2, false), (64, 2, false), (45, 2, false), (26, 2, true), (83, 2, true), (11, 2, true), (68, 2, true), (5, 3, false), (24, 3, false), (70, 3, false), (89, 3, false), (51, 3, true), (13, 3, true), (81, 3, true), (43, 3, true), (55, 4, false), (74, 4, false), (20, 4, false), (39, 4, false), (58, 4, true), (1, 4, true), (93, 4, true), (36, 4, true), (69, 5, false), (50, 5, false), (44, 5, false), (25, 5, false), (63, 5, true), (6, 5, true), (88, 5, true), (31, 5, true), (79, 6, false), (60, 6, false), (34, 6, false), (15, 6, false), (91, 6, true), (53, 6, true), (41, 6, true), (3, 6, true), (40, 7, false), (59, 7, false), (35, 7, false), (54, 7, false), (16, 7, true), (73, 7, true), (21, 7, true), (78, 7, true), (80, 8, false), (4, 8, false), (90, 8, false), (14, 8, false), (33, 8, true), (71, 8, true), (23, 8, true), (61, 8, true)]),
  (9, 27, 9, 0, 1,
   [(0, 0, false), (18, 0, false), (19, 0, false), (56, 0, false), (75, 0, true), (38, 0, true), (94, 0, true), (76, 0, true), (48, 1, false), (84, 1, false), (86, 1, false), (65, 1, false), (8, 1, true), (29, 1, true), (46, 1, true), (10, 1, true), (49, 2, false), (26, 2, false), (30, 2, false), (83, 2, false), (64, 2, true), (11, 2, true), (45, 2, true), (68, 2, true), (51, 3, false), (5, 3, false), (13, 3, false), (24, 3, false), (81, 3, true), (70, 3, true), (43, 3, true), (89, 3, true), (55, 4, false), (58, 4, false), (74, 4, false), (1, 4, false), (20, 4, true), (93, 4, true), (39, 4, true), (36, 4, true), (63, 5, false), (69, 5, false), (6, 5, false), (50, 5, false), (88, 5, true), (44, 5, true), (31, 5, true), (25, 5, true), (79, 6, false), (91, 6, false), (60, 6, false), (53, 6, false), (34, 6, true), (41, 6, true), (15, 6, true), (3, 6, true), (16, 7, false), (40, 7, false), (73, 7, false), (59, 7, false), (21, 7, true), (35, 7, true), (78, 7, true), (54, 7, true), (80, 8, false), (33, 8, false), (4, 8, false), (71, 8, false), (90, 8, true), (23, 8, true), (14, 8, true), (61, 8, true)]),
  (9, 27, 9, 0, 1,
   [(0, 0, false), (19, 0, false), (38, 0, false), (76, 0, false), (18, 0, true), (56, 0, true), (75, 0, true), (94, 0, true), (84, 1, false), (65, 1, false), (8, 1, false), (46, 1, false), (48, 1, true), (86, 1, true), (29, 1, true), (10, 1, true), (49, 2, false), (30, 2, false), (11, 2, false), (68, 2, false), (26, 2, true), (83, 2, true), (64, 2, true), (45, 2, true), (5, 3, false), (24, 3, false), (81, 3, false), (43, 3, false), (51, 3, true), (13, 3, true), (70, 3, true), (89, 3, true), (55, 4, false), (74, 4, false), (93, 4, false), (36, 4, false), (58, 4, true), (1, 4, true), (20, 4, true), (39, 4, true), (69, 5, false), (50, 5, false), (88, 5, false), (31, 5, false), (63, 5, true), (6, 5, true), (44, 5, true), (25, 5, true), (79, 6, false), (60, 6, false), (41, 6, false), (3, 6, false), (91, 6, true), (53, 6, true), (34, 6, true), (15, 6, true), (40, 7, false), (59, 7, false), (21, 7, false), (78, 7, false), (16, 7, true), (73, 7, true), (35, 7, true), (54, 7, true), (80, 8, false), (4, 8, false), (23, 8, false), (61, 8, false), (33, 8, true), (71, 8, true), (90, 8, true), (14, 8, true)]),
  (9, 27, 9, 0, 1,
   [(0, 0, false), (75, 0, false), (19, 0, true), (94, 0, true), (65, 1, false), (10, 1, false), (84, 1, true), (29, 1, true), (30, 2, false), (45, 2, false), (49, 2, true), (64, 2, true), (5, 3, false), (70, 3, false), (24, 3, true), (89, 3, true), (55, 4, false), (20, 4, false), (74, 4, true), (39, 4, true), (50, 5, false), (25, 5, false), (69, 5, true), (44, 5, true), (60, 6, false), (15, 6, false), (79, 6, true), (34, 6, true), (40, 7, false), (35, 7, false), (59, 7, true), (54, 7, true), (80, 8, false), (90, 8, false), (4, 8, true), (14, 8, true)]),
  (9, 27, 9, 0, 1,
   [(18, 0, false), (38, 0, false), (56, 0, true), (76, 0, true), (48, 1, false), (8, 1, false), (86, 1, true), (46, 1, true), (83, 2, false), (68, 2, false), (26, 2, true), (11, 2, true), (13, 3, false), (43, 3, false), (51, 3, true), (81, 3, true), (58, 4, false), (93, 4, false), (1, 4, true), (36, 4, true), (63, 5, false), (88, 5, false), (6, 5, true), (31, 5, true), (53, 6, false), (3, 6, false), (91, 6, true), (41, 6, true), (73, 7, false), (78, 7, false), (16, 7, true), (21, 7, true), (33, 8, false), (23, 8, false), (71, 8, true), (61, 8, true)]),
  (9, 27, 9, 0, 1,
   [(0, 0, false), (94, 0, false), (19, 0, true), (75, 0, true), (65, 1, false), (29, 1, false), (84, 1, true), (10, 1, true), (30, 2, false), (64, 2, false), (49, 2, true), (45, 2, true), (5, 3, false), (89, 3, false), (24, 3, true), (70, 3, true), (55, 4, false), (39, 4, false), (74, 4, true), (20, 4, true), (50, 5, false), (44, 5, false), (69, 5, true), (25, 5, true), (60, 6, false), (34, 6, false), (79, 6, true), (15, 6, true), (40, 7, false), (54, 7, false), (59, 7, true), (35, 7, true), (80, 8, false), (14, 8, false), (4, 8, true), (90, 8, true)]),
  (9, 27, 9, 0, 1,
   [(18, 0, false), (76, 0, false), (56, 0, true), (38, 0, true), (48, 1, false), (46, 1, false), (86, 1, true), (8, 1, true), (83, 2, false), (11, 2, false), (26, 2, true), (68, 2, true), (13, 3, false), (81, 3, false), (51, 3, true), (43, 3, true), (58, 4, false), (36, 4, false), (1, 4, true), (93, 4, true), (63, 5, false), (31, 5, false), (6, 5, true), (88, 5, true), (53, 6, false), (41, 6, false), (91, 6, true), (3, 6, true), (73, 7, false), (21, 7, false), (16, 7, true), (78, 7, true), (33, 8, false), (61, 8, false), (71, 8, true), (23, 8, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 95 seed 1000000001 84250 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 1971 h v

end

end Pilot.Q95

-- q = 99 (P design): a0 = 104749, J43f = 314248, JBf = 1731428, S = 472394, lm = 289383, TW = 81
namespace Pilot.Q99
open Pilot.SegP Pilot.WordsP Pilot.SegQ

noncomputable section

def seed : Nat := 1461519129974632844243187210109930292238082369168

set_option maxRecDepth 65536 in
def us : List Nat := [0, 2, 3, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 29, 30, 32, 33, 35, 36, 39, 41, 42, 44, 45, 47, 48, 50, 51, 53, 54, 56, 57, 59, 62, 63, 65, 66, 68, 69, 72, 74, 75, 77, 78, 80, 81, 83, 84, 86, 87, 89, 90, 92, 95, 96, 98]

set_option maxRecDepth 65536 in
def rs : List (Nat × Nat) := [(76, 14), (21, 13), (2, 5)]

set_option maxRecDepth 65536 in
def cfg : Cfg := [
  (10, 29, 9, 1, 0,
   [(0, 0, false), (54, 0, false), (66, 0, false), (21, 0, false), (33, 0, false), (87, 0, false), (62, 1, false), (14, 1, false), (29, 1, false), (80, 1, false), (95, 1, false), (47, 1, false), (57, 2, false), (63, 2, false), (24, 2, false), (30, 2, false), (90, 2, false), (96, 2, false), (50, 3, false), (59, 3, false), (17, 3, false), (26, 3, false), (83, 3, false), (92, 3, false), (9, 4, false), (12, 4, false), (75, 4, false), (78, 4, false), (42, 4, false), (45, 4, false), (11, 5, false), (65, 5, false), (77, 5, false), (32, 5, false), (44, 5, false), (98, 5, false), (51, 6, false), (3, 6, false), (18, 6, false), (69, 6, false), (84, 6, false), (36, 6, false), (2, 7, false), (8, 7, false), (68, 7, false), (74, 7, false), (35, 7, false), (41, 7, false), (6, 8, false), (15, 8, false), (72, 8, false), (81, 8, false), (39, 8, false), (48, 8, false), (53, 9, false), (56, 9, false), (20, 9, false), (23, 9, false), (86, 9, false), (89, 9, false)]),
  (10, 27, 9, 0, 1,
   [(0, 0, false), (66, 0, false), (33, 0, false), (54, 0, true), (21, 0, true), (87, 0, true), (62, 1, false), (29, 1, false), (95, 1, false), (14, 1, true), (80, 1, true), (47, 1, true), (57, 2, false), (24, 2, false), (90, 2, false), (63, 2, true), (30, 2, true), (96, 2, true), (59, 3, false), (26, 3, false), (92, 3, false), (50, 3, true), (17, 3, true), (83, 3, true), (12, 4, false), (78, 4, false), (45, 4, false), (9, 4, true), (75, 4, true), (42, 4, true), (11, 5, false), (77, 5, false), (44, 5, false), (65, 5, true), (32, 5, true), (98, 5, true), (51, 6, false), (18, 6, false), (84, 6, false), (3, 6, true), (69, 6, true), (36, 6, true), (2, 7, false), (68, 7, false), (35, 7, false), (8, 7, true), (74, 7, true), (41, 7, true), (15, 8, false), (81, 8, false), (48, 8, false), (6, 8, true), (72, 8, true), (39, 8, true), (56, 9, false), (23, 9, false), (89, 9, false), (53, 9, true), (20, 9, true), (86, 9, true)]),
  (10, 27, 9, 0, 1,
   [(0, 0, false), (54, 0, false), (33, 0, true), (87, 0, true), (62, 1, false), (80, 1, false), (29, 1, true), (47, 1, true), (63, 2, false), (90, 2, false), (24, 2, true), (96, 2, true), (17, 3, false), (26, 3, false), (83, 3, true), (92, 3, true), (9, 4, false), (45, 4, false), (78, 4, true), (42, 4, true), (44, 5, false), (98, 5, false), (11, 5, true), (65, 5, true), (18, 6, false), (36, 6, false), (51, 6, true), (69, 6, true), (8, 7, false), (35, 7, false), (2, 7, true), (74, 7, true), (72, 8, false), (81, 8, false), (6, 8, true), (15, 8, true), (53, 9, false), (89, 9, false), (56, 9, true), (20, 9, true)]),
  (10, 27, 9, 0, 1,
   [(66, 0, false), (21, 0, false), (33, 0, true), (87, 0, true), (14, 1, false), (95, 1, false), (29, 1, true), (47, 1, true), (57, 2, false), (30, 2, false), (24, 2, true), (96, 2, true), (50, 3, false), (59, 3, false), (83, 3, true), (92, 3, true), (12, 4, false), (75, 4, false), (78, 4, true), (42, 4, true), (77, 5, false), (32, 5, false), (11, 5, true), (65, 5, true), (3, 6, false), (84, 6, false), (51, 6, true), (69, 6, true), (68, 7, false), (41, 7, false), (2, 7, true), (74, 7, true), (39, 8, false), (48, 8, false), (6, 8, true), (15, 8, true), (23, 9, false), (86, 9, false), (56, 9, true), (20, 9, true)]),
  (10, 27, 9, 0, 1,
   [(0, 0, false), (87, 0, false), (54, 0, true), (33, 0, true), (62, 1, false), (47, 1, false), (29, 1, true), (80, 1, true), (90, 2, false), (96, 2, false), (63, 2, true), (24, 2, true), (26, 3, false), (83, 3, false), (17, 3, true), (92, 3, true), (42, 4, false), (45, 4, false), (9, 4, true), (78, 4, true), (65, 5, false), (44, 5, false), (11, 5, true), (98, 5, true), (18, 6, false), (69, 6, false), (51, 6, true), (36, 6, true), (74, 7, false), (35, 7, false), (2, 7, true), (8, 7, true), (6, 8, false), (81, 8, false), (15, 8, true), (72, 8, true), (20, 9, false), (89, 9, false), (53, 9, true), (56, 9, true)]),
  (10, 27, 9, 0, 1,
   [(66, 0, false), (87, 0, false), (21, 0, true), (33, 0, true), (95, 1, false), (47, 1, false), (14, 1, true), (29, 1, true), (57, 2, false), (96, 2, false), (24, 2, true), (30, 2, true), (59, 3, false), (83, 3, false), (50, 3, true), (92, 3, true), (12, 4, false), (42, 4, false), (75, 4, true), (78, 4, true), (65, 5, false), (77, 5, false), (11, 5, true), (32, 5, true), (69, 6, false), (84, 6, false), (51, 6, true), (3, 6, true), (68, 7, false), (74, 7, false), (2, 7, true), (41, 7, true), (6, 8, false), (48, 8, false), (15, 8, true), (39, 8, true), (20, 9, false), (23, 9, false), (56, 9, true), (86, 9, true)])]

/-- segment record of the batch (h, hu, cmin, j0) -/
def sg (h hu cmin j0 : Nat) : Nat := segRecB 99 seed 1000000001 104749 27 us cfg h hu cmin j0

/-- sentinel test of a stored segment (D3 generator interface) -/
def okS (h v : Nat) : Bool := okSegP 27 1640 h v

end

end Pilot.Q99

