import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs

/-! Prime modulus 53, R = 30575. Adapted from wanyank's
Task6e0f1bf5168b5b9e6f14218d, MParams and S1x (Apache-2.0). -/

namespace Pilot.Q53

noncomputable section

def seed : Nat := 1461517570932474106130986591455403435699114751529

def us : List Nat := [
  0, 27, 28, 30, 34, 42, 5, 37, 48, 17, 8, 43, 7, 41, 3, 33,
  40, 1, 29, 32, 38, 50, 21, 16, 6, 39, 52, 25, 24, 22, 18, 10,
  47, 15, 4, 35, 44, 9, 45, 11, 49, 19, 12, 51, 23, 20, 14, 2,
  31, 36, 46, 13]

def rs : List (Nat × Nat) := [
  (161, 13), (57, 12), (1, 11), (1, 10), (1, 9), (1, 6), (1, 4), (3, 3)]

def cfg : Pilot.SegP.Cfg := [
  (26, 29, 9, 1, 0, [
    (0, 0, false), (52, 0, false), (27, 1, false), (25, 1, false), (28, 2, false), (24, 2, false),
    (30, 3, false), (22, 3, false), (34, 4, false), (18, 4, false), (42, 5, false), (10, 5, false),
    (5, 6, false), (47, 6, false), (37, 7, false), (15, 7, false), (48, 8, false), (4, 8, false),
    (17, 9, false), (35, 9, false), (8, 10, false), (44, 10, false), (43, 11, false), (9, 11, false),
    (7, 12, false), (45, 12, false), (41, 13, false), (11, 13, false), (3, 14, false), (49, 14, false),
    (33, 15, false), (19, 15, false), (40, 16, false), (12, 16, false), (1, 17, false), (51, 17, false),
    (29, 18, false), (23, 18, false), (32, 19, false), (20, 19, false), (38, 20, false), (14, 20, false),
    (50, 21, false), (2, 21, false), (21, 22, false), (31, 22, false), (16, 23, false), (36, 23, false),
    (6, 24, false), (46, 24, false), (39, 25, false), (13, 25, false)]),
  (26, 27, 9, 0, 1, [
    (0, 0, false), (52, 0, true), (27, 1, false), (25, 1, true), (28, 2, false), (24, 2, true),
    (30, 3, false), (22, 3, true), (34, 4, false), (18, 4, true), (42, 5, false), (10, 5, true),
    (5, 6, false), (47, 6, true), (37, 7, false), (15, 7, true), (48, 8, false), (4, 8, true),
    (17, 9, false), (35, 9, true), (8, 10, false), (44, 10, true), (43, 11, false), (9, 11, true),
    (7, 12, false), (45, 12, true), (41, 13, false), (11, 13, true), (3, 14, false), (49, 14, true),
    (33, 15, false), (19, 15, true), (40, 16, false), (12, 16, true), (1, 17, false), (51, 17, true),
    (29, 18, false), (23, 18, true), (32, 19, false), (20, 19, true), (38, 20, false), (14, 20, true),
    (50, 21, false), (2, 21, true), (21, 22, false), (31, 22, true), (16, 23, false), (36, 23, true),
    (6, 24, false), (46, 24, true), (39, 25, false), (13, 25, true)])]

def sg (h hu cmin j0 : Nat) : Nat :=
  PrimeAP.SegQ.segRecB 53 seed 1000000001 114998 27 us cfg h hu cmin j0

def okS (h v : Nat) : Bool := Pilot.SegP.okSegP 27 1456 h v

end

end Pilot.Q53

namespace Pilot.S53
open Pilot.Q53

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b0 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,344996,?_,?_⟩, ⟨13,0,0,353187,?_,?_⟩, ⟨13,0,0,361378,?_,?_⟩, ⟨13,0,0,369569,?_,?_⟩,
    ⟨13,0,0,377760,?_,?_⟩, ⟨13,0,0,385951,?_,?_⟩, ⟨13,0,0,394142,?_,?_⟩, ⟨13,0,0,402333,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b8 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,410524,?_,?_⟩, ⟨13,0,0,418715,?_,?_⟩, ⟨13,0,0,426906,?_,?_⟩, ⟨13,0,0,435097,?_,?_⟩,
    ⟨13,0,0,443288,?_,?_⟩, ⟨13,0,0,451479,?_,?_⟩, ⟨13,0,0,459670,?_,?_⟩, ⟨13,0,0,467861,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b16 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,476052,?_,?_⟩, ⟨13,0,0,484243,?_,?_⟩, ⟨13,0,0,492434,?_,?_⟩, ⟨13,0,0,500625,?_,?_⟩,
    ⟨13,0,0,508816,?_,?_⟩, ⟨13,0,0,517007,?_,?_⟩, ⟨13,0,0,525198,?_,?_⟩, ⟨13,0,0,533389,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b24 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,541580,?_,?_⟩, ⟨13,0,0,549771,?_,?_⟩, ⟨13,0,0,557962,?_,?_⟩, ⟨13,0,0,566153,?_,?_⟩,
    ⟨13,0,0,574344,?_,?_⟩, ⟨13,0,0,582535,?_,?_⟩, ⟨13,0,0,590726,?_,?_⟩, ⟨13,0,0,598917,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b32 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,607108,?_,?_⟩, ⟨13,0,0,615299,?_,?_⟩, ⟨13,0,0,623490,?_,?_⟩, ⟨13,0,0,631681,?_,?_⟩,
    ⟨13,0,0,639872,?_,?_⟩, ⟨13,0,0,648063,?_,?_⟩, ⟨13,0,0,656254,?_,?_⟩, ⟨13,0,0,664445,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b40 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,672636,?_,?_⟩, ⟨13,0,0,680827,?_,?_⟩, ⟨13,0,0,689018,?_,?_⟩, ⟨13,0,0,697209,?_,?_⟩,
    ⟨13,0,0,705400,?_,?_⟩, ⟨13,0,0,713591,?_,?_⟩, ⟨13,0,0,721782,?_,?_⟩, ⟨13,0,0,729973,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b48 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,738164,?_,?_⟩, ⟨13,0,0,746355,?_,?_⟩, ⟨13,0,0,754546,?_,?_⟩, ⟨13,0,0,762737,?_,?_⟩,
    ⟨13,0,0,770928,?_,?_⟩, ⟨13,0,0,779119,?_,?_⟩, ⟨13,0,0,787310,?_,?_⟩, ⟨13,0,0,795501,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b56 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,803692,?_,?_⟩, ⟨13,0,0,811883,?_,?_⟩, ⟨13,0,0,820074,?_,?_⟩, ⟨13,0,0,828265,?_,?_⟩,
    ⟨13,0,0,836456,?_,?_⟩, ⟨13,0,0,844647,?_,?_⟩, ⟨13,0,0,852838,?_,?_⟩, ⟨13,0,0,861029,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b64 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,869220,?_,?_⟩, ⟨13,0,0,877411,?_,?_⟩, ⟨13,0,0,885602,?_,?_⟩, ⟨13,0,0,893793,?_,?_⟩,
    ⟨13,0,0,901984,?_,?_⟩, ⟨13,0,0,910175,?_,?_⟩, ⟨13,0,0,918366,?_,?_⟩, ⟨13,0,0,926557,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b72 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,934748,?_,?_⟩, ⟨13,0,0,942939,?_,?_⟩, ⟨13,0,0,951130,?_,?_⟩, ⟨13,0,0,959321,?_,?_⟩,
    ⟨13,0,0,967512,?_,?_⟩, ⟨13,0,0,975703,?_,?_⟩, ⟨13,0,0,983894,?_,?_⟩, ⟨13,0,0,992085,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b80 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1000276,?_,?_⟩, ⟨13,0,0,1008467,?_,?_⟩, ⟨13,0,0,1016658,?_,?_⟩, ⟨13,0,0,1024849,?_,?_⟩,
    ⟨13,0,0,1033040,?_,?_⟩, ⟨13,0,0,1041231,?_,?_⟩, ⟨13,0,0,1049422,?_,?_⟩, ⟨13,0,0,1057613,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b88 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1065804,?_,?_⟩, ⟨13,0,0,1073995,?_,?_⟩, ⟨13,0,0,1082186,?_,?_⟩, ⟨13,0,0,1090377,?_,?_⟩,
    ⟨13,0,0,1098568,?_,?_⟩, ⟨13,0,0,1106759,?_,?_⟩, ⟨13,0,0,1114950,?_,?_⟩, ⟨13,0,0,1123141,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b96 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1131332,?_,?_⟩, ⟨13,0,0,1139523,?_,?_⟩, ⟨13,0,0,1147714,?_,?_⟩, ⟨13,0,0,1155905,?_,?_⟩,
    ⟨13,0,0,1164096,?_,?_⟩, ⟨13,0,0,1172287,?_,?_⟩, ⟨13,0,0,1180478,?_,?_⟩, ⟨13,0,0,1188669,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b104 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1196860,?_,?_⟩, ⟨13,0,0,1205051,?_,?_⟩, ⟨13,0,0,1213242,?_,?_⟩, ⟨13,0,0,1221433,?_,?_⟩,
    ⟨13,0,0,1229624,?_,?_⟩, ⟨13,0,0,1237815,?_,?_⟩, ⟨13,0,0,1246006,?_,?_⟩, ⟨13,0,0,1254197,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b112 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1262388,?_,?_⟩, ⟨13,0,0,1270579,?_,?_⟩, ⟨13,0,0,1278770,?_,?_⟩, ⟨13,0,0,1286961,?_,?_⟩,
    ⟨13,0,0,1295152,?_,?_⟩, ⟨13,0,0,1303343,?_,?_⟩, ⟨13,0,0,1311534,?_,?_⟩, ⟨13,0,0,1319725,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b120 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1327916,?_,?_⟩, ⟨13,0,0,1336107,?_,?_⟩, ⟨13,0,0,1344298,?_,?_⟩, ⟨13,0,0,1352489,?_,?_⟩,
    ⟨13,0,0,1360680,?_,?_⟩, ⟨13,0,0,1368871,?_,?_⟩, ⟨13,0,0,1377062,?_,?_⟩, ⟨13,0,0,1385253,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b128 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1393444,?_,?_⟩, ⟨13,0,0,1401635,?_,?_⟩, ⟨13,0,0,1409826,?_,?_⟩, ⟨13,0,0,1418017,?_,?_⟩,
    ⟨13,0,0,1426208,?_,?_⟩, ⟨13,0,0,1434399,?_,?_⟩, ⟨13,0,0,1442590,?_,?_⟩, ⟨13,0,0,1450781,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b136 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,0,0,1458972,?_,?_⟩, ⟨13,0,0,1467163,?_,?_⟩, ⟨13,1,0,1475354,?_,?_⟩, ⟨13,1,1,1483545,?_,?_⟩,
    ⟨13,1,1,1491736,?_,?_⟩, ⟨13,1,1,1499927,?_,?_⟩, ⟨13,1,1,1508118,?_,?_⟩, ⟨13,1,1,1516309,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b144 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,1,1,1524500,?_,?_⟩, ⟨13,2,1,1532691,?_,?_⟩, ⟨13,2,2,1540882,?_,?_⟩, ⟨13,2,2,1549073,?_,?_⟩,
    ⟨13,2,2,1557264,?_,?_⟩, ⟨13,2,2,1565455,?_,?_⟩, ⟨13,2,2,1573646,?_,?_⟩, ⟨13,2,3,1581837,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b152 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,2,3,1590028,?_,?_⟩, ⟨13,3,3,1598219,?_,?_⟩, ⟨13,3,4,1606410,?_,?_⟩, ⟨13,3,4,1614601,?_,?_⟩,
    ⟨13,3,4,1622792,?_,?_⟩, ⟨13,3,5,1630983,?_,?_⟩, ⟨13,3,5,1639174,?_,?_⟩, ⟨13,3,6,1647365,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b160 : List (Pilot.SegBox sg) := by
  refine [
    ⟨13,3,7,1655556,?_,?_⟩, ⟨12,4,7,1663747,?_,?_⟩, ⟨12,4,8,1667842,?_,?_⟩, ⟨12,4,8,1671937,?_,?_⟩,
    ⟨12,4,8,1676032,?_,?_⟩, ⟨12,4,9,1680127,?_,?_⟩, ⟨12,4,9,1684222,?_,?_⟩, ⟨12,4,10,1688317,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b168 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,10,1692412,?_,?_⟩, ⟨12,4,11,1696507,?_,?_⟩, ⟨12,4,11,1700602,?_,?_⟩, ⟨12,4,12,1704697,?_,?_⟩,
    ⟨12,4,12,1708792,?_,?_⟩, ⟨12,4,13,1712887,?_,?_⟩, ⟨12,4,13,1716982,?_,?_⟩, ⟨12,4,14,1721077,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b176 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,4,15,1725172,?_,?_⟩, ⟨12,5,15,1729267,?_,?_⟩, ⟨12,5,16,1733362,?_,?_⟩, ⟨12,5,17,1737457,?_,?_⟩,
    ⟨12,5,18,1741552,?_,?_⟩, ⟨12,5,18,1745647,?_,?_⟩, ⟨12,5,19,1749742,?_,?_⟩, ⟨12,5,20,1753837,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b184 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,5,21,1757932,?_,?_⟩, ⟨12,5,22,1762027,?_,?_⟩, ⟨12,5,23,1766122,?_,?_⟩, ⟨12,5,24,1770217,?_,?_⟩,
    ⟨12,5,25,1774312,?_,?_⟩, ⟨12,5,27,1778407,?_,?_⟩, ⟨12,5,28,1782502,?_,?_⟩, ⟨12,5,29,1786597,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b192 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,30,1790692,?_,?_⟩, ⟨12,6,32,1794787,?_,?_⟩, ⟨12,6,33,1798882,?_,?_⟩, ⟨12,6,35,1802977,?_,?_⟩,
    ⟨12,6,37,1807072,?_,?_⟩, ⟨12,6,38,1811167,?_,?_⟩, ⟨12,6,40,1815262,?_,?_⟩, ⟨12,6,42,1819357,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b200 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,6,44,1823452,?_,?_⟩, ⟨12,6,46,1827547,?_,?_⟩, ⟨12,6,48,1831642,?_,?_⟩, ⟨12,6,50,1835737,?_,?_⟩,
    ⟨12,6,52,1839832,?_,?_⟩, ⟨12,6,55,1843927,?_,?_⟩, ⟨12,6,57,1848022,?_,?_⟩, ⟨12,6,60,1852117,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b208 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,63,1856212,?_,?_⟩, ⟨12,7,64,1860307,?_,?_⟩, ⟨12,7,64,1864402,?_,?_⟩, ⟨12,7,64,1868497,?_,?_⟩,
    ⟨12,7,64,1872592,?_,?_⟩, ⟨12,7,64,1876687,?_,?_⟩, ⟨12,7,64,1880782,?_,?_⟩, ⟨12,7,64,1884877,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b216 : List (Pilot.SegBox sg) := by
  refine [
    ⟨12,7,64,1888972,?_,?_⟩, ⟨12,7,64,1893067,?_,?_⟩, ⟨11,7,64,1897162,?_,?_⟩, ⟨10,7,64,1899209,?_,?_⟩,
    ⟨9,7,64,1900232,?_,?_⟩, ⟨6,7,64,1900743,?_,?_⟩, ⟨4,7,64,1900806,?_,?_⟩, ⟨3,7,64,1900821,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
def b224 : List (Pilot.SegBox sg) := by
  refine [
    ⟨3,7,64,1900828,?_,?_⟩, ⟨3,7,58,1900835,?_,?_⟩]
  all_goals try conv => rhs; whnf

set_option maxRecDepth 65536 in
def s53 : List (Pilot.SegBox sg) := [
  b0, b8, b16, b24, b32, b40, b48, b56, b64, b72, b80, b88,
  b96, b104, b112, b120, b128, b136, b144, b152, b160, b168, b176, b184,
  b192, b200, b208, b216, b224].flatten

def l53 : List Nat := s53.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem ok53 : s53.all (fun x => okS x.1 x.2.2.2.2.val) = true := by
  decide +kernel

end

end Pilot.S53
