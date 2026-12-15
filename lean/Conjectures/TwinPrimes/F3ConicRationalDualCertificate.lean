import Mathlib

namespace TCert
def num : List ℤ := [
      -10, 0, 0, 0, -8502, -3736, -2753, 5354, 12236, 20366, 14581, 0, 2781, 15777, 18293, 18623,
      19131, 0, 14110, 20354, 20106, 9744, 8726, 15925, 11065, 15050, 19282, -4270, -9529, -7602, -4481, 0,
      -5985, 16647, 21659, 14315, 20799, -2645, 26993, 12163, 9746, 19482, 25945, 35541, 36598, -7545, -6852, -3040,
      0, -402, 33990, 12057, 31589, 46488, 48354, 45730, 2222, -3856, -16155, 25547, 46442, 55644, 52975, 50639,
      6524, -18816, 49220, 47145, 52700, 50021, -18244, 40914, 51791, -15009, -11514, 40293, -9245, -11713, -12427, -13547,
      -12833, -9368, -5632, -3086, 0, 0, -16416, 22699, 29765, 10334, -8259, 15336, 10115, 30379, 51190, 56998,
      52140, -3851, -2821, -9145, -437, 20359, 55916, 79391, 76830, 74144, 15064, -22760, 51047, 84298, 87475, 84845,
      82844, -30055, 81601, 83804, 87136, -34298, 84538, -26756, -22036, 53426, -27698, -26928, -25225, -23813, -19081, -11907,
      -5511, 0, -12849, 4400, 46224, 94579, 99606, 99721, 99307, -32561, 90989, 114098, 115736, 116144, -45986, 119298,
      116948, -41971, -34657, -27155, 49991, -42349, -37257, -30305, -23051, -15374, -7957, 0, -41039, 112936, 125901, 123671,
      -42576, 120220, -34617, -28425, -22159, 53653, -33865, -24923, -18397, -12169, -6325, 0, -22443, -10462, -21647, -17646,
      56931, -20025, -14657, -9771, -4886, 0, 0, -15500, -15334, 58620, -12842, -8562, -4281, 0, 0, 0,
      58748, -8562, -4281, 0, 0, 58876, -4281, -69547, 118008, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102066, 81340, 113913, 0, 11549, 14139,
      72143, 58774, 104208, 92950, 65978, 0, 49718, 89775, 142657, 139278, 108379, 21419, -7070, 114265, 208828, 141145,
      38116, 82924, 238484, 98221, 111166, 126568, 126568, 124343, 50448, -77985, -52787, -40433, -25178, 0, 0, 137216,
      198926, 266654, 221557, 77585, 41637, 255372, 359735, 195886, 117271, 259689, 178342, 239902, 227882, 239902, 68699, -58630,
      -41156, -25336, 0, 62492, 320116, 304000, 172206, 277878, 298894, 300847, 301823, 129585, -13422, -2498, 0, 213086,
      254884, 244674, 245195, 245195, 72690, 18225, 0, 134956, 74333, 187927, 196875, 24371, 0, 0, 135432, 172504,
      0, 0, 0, 172504, 0, 0, 0, 0, 0, 0, -3792, 0, 0
    ]
def loInt : ℕ → ℕ := fun j => if j < 9 then 270 + 69 * j else 891 + 67 * (j - 9)
def hiInt : ℕ → ℕ := fun j =>
    if j < 8 then 270 + 69 * (j + 1)
    else if j = 8 then 891
    else if j < 35 then 891 + 67 * (j - 8)
    else 2700
def bags1782 : List (List ℕ) :=
    [[]] ++ (List.range 36).flatMap (fun j0 =>
      if loInt j0 ≤ 1782 then
        [[j0]] ++ ((List.range 36).drop j0).flatMap (fun j1 =>
          if loInt j0 + loInt j1 ≤ 1782 then
            [[j0, j1]] ++ ((List.range 36).drop j1).flatMap (fun j2 =>
              if loInt j0 + loInt j1 + loInt j2 ≤ 1782 then
                [[j0, j1, j2]] ++ ((List.range 36).drop j2).flatMap (fun j3 =>
                  if loInt j0 + loInt j1 + loInt j2 + loInt j3 ≤ 1782 then [[j0, j1, j2, j3]] else [])
              else [])
          else [])
      else [])
def F0 : List (List ℕ) := bags1782.filter (fun t => (t.map hiInt).sum ≤ 1782)
def F1 : List (List ℕ) := F0.filter (fun t => (t.map hiInt).sum ≤ 1512)
def cMu : List ℕ → List ℕ → ℕ := fun t mu =>
    ∏ j ∈ Finset.range 36, Nat.choose (t.count j) (mu.count j)
noncomputable def phi : List ℕ → ℝ → ℝ := fun t σ =>
    ((F0.zip (num.take 214)).map (fun p => ((p.2 : ℝ) / 1000000) * (cMu t p.1 : ℝ))).sum +
      σ * ((F1.zip (num.drop 214)).map (fun p => ((p.2 : ℝ) / 1000000) * (cMu t p.1 : ℝ))).sum
noncomputable def w : ℕ → ℝ := fun j => Real.log ((hiInt j : ℝ) / (loInt j : ℝ))
noncomputable def bMu : List ℕ → ℝ := fun mu =>
    ∏ j ∈ Finset.range 36, w j ^ (mu.count j) / ((Nat.factorial (mu.count j) : ℕ) : ℝ)
noncomputable def mainTerm : ℝ :=
    ((F0.zip (num.take 214)).map (fun p => ((p.2 : ℝ) / 1000000) * bMu p.1)).sum +
      (1 / 10 : ℝ) * ((F1.zip (num.drop 214)).map (fun p => ((p.2 : ℝ) / 1000000) * bMu p.1)).sum
def LogGoal : Prop :=
  (∀ j : ℕ, j < 36 →
    let x : ℝ := ((hiInt j : ℝ) - (loInt j : ℝ)) / ((hiInt j : ℝ) + (loInt j : ℝ));
    let L : ℝ := 2 * ∑ k ∈ Finset.range 8, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ);
    let U : ℝ := L + 2 * x ^ 17 / (17 * (1 - x ^ 2));
    L < w j ∧ w j < U)
def PointGoal : Prop :=
  (∀ (t : List ℕ), (∀ j ∈ t, j < 36) → t.Pairwise (· ≤ ·) → (t.map loInt).sum ≤ 2700 →
    ∀ (σ : ℝ),
      max 0 (1 - ((t.map hiInt).sum : ℝ) / 2700) ≤ σ →
      σ ≤ 1 - ((t.map loInt).sum : ℝ) / 2700 →
      phi t σ ≤ (if t ≠ [] ∧ ∀ j ∈ t, j < 9 then (1 : ℝ) else 0) - 1 / 100000)
def MainGoal : Prop :=
  ((769 : ℝ) / 1000000 < mainTerm ∧ mainTerm < (771 : ℝ) / 1000000)
end TCert

namespace TCert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem f0_eq : F0 = [[],[0],[0,0],[0,0,0],[0,0,0,0],[0,0,0,1],[0,0,0,2],[0,0,0,3],[0,0,0,4],[0,0,0,5],[0,0,0,6],[0,0,1],[0,0,1,1],[0,0,1,2],[0,0,1,3],[0,0,1,4],[0,0,1,5],[0,0,2],[0,0,2,2],[0,0,2,3],[0,0,2,4],[0,0,3],[0,0,3,3],[0,0,4],[0,0,5],[0,0,6],[0,0,7],[0,0,8],[0,0,9],[0,0,10],[0,0,11],[0,1],[0,1,1],[0,1,1,1],[0,1,1,2],[0,1,1,3],[0,1,1,4],[0,1,2],[0,1,2,2],[0,1,2,3],[0,1,3],[0,1,4],[0,1,5],[0,1,6],[0,1,7],[0,1,8],[0,1,9],[0,1,10],[0,2],[0,2,2],[0,2,2,2],[0,2,3],[0,2,4],[0,2,5],[0,2,6],[0,2,7],[0,2,8],[0,2,9],[0,3],[0,3,3],[0,3,4],[0,3,5],[0,3,6],[0,3,7],[0,3,8],[0,4],[0,4,4],[0,4,5],[0,4,6],[0,4,7],[0,5],[0,5,5],[0,5,6],[0,6],[0,7],[0,8],[0,9],[0,10],[0,11],[0,12],[0,13],[0,14],[0,15],[0,16],[1],[1,1],[1,1,1],[1,1,1,1],[1,1,1,2],[1,1,1,3],[1,1,2],[1,1,2,2],[1,1,3],[1,1,4],[1,1,5],[1,1,6],[1,1,7],[1,1,8],[1,1,9],[1,2],[1,2,2],[1,2,3],[1,2,4],[1,2,5],[1,2,6],[1,2,7],[1,2,8],[1,3],[1,3,3],[1,3,4],[1,3,5],[1,3,6],[1,3,7],[1,4],[1,4,4],[1,4,5],[1,4,6],[1,5],[1,5,5],[1,6],[1,7],[1,8],[1,9],[1,10],[1,11],[1,12],[1,13],[1,14],[1,15],[2],[2,2],[2,2,2],[2,2,3],[2,2,4],[2,2,5],[2,2,6],[2,2,7],[2,3],[2,3,3],[2,3,4],[2,3,5],[2,3,6],[2,4],[2,4,4],[2,4,5],[2,5],[2,6],[2,7],[2,8],[2,9],[2,10],[2,11],[2,12],[2,13],[2,14],[3],[3,3],[3,3,3],[3,3,4],[3,3,5],[3,4],[3,4,4],[3,5],[3,6],[3,7],[3,8],[3,9],[3,10],[3,11],[3,12],[3,13],[4],[4,4],[4,5],[4,6],[4,7],[4,8],[4,9],[4,10],[4,11],[4,12],[5],[5,5],[5,6],[5,7],[5,8],[5,9],[5,10],[5,11],[6],[6,6],[6,7],[6,8],[6,9],[6,10],[7],[7,7],[7,8],[7,9],[8],[8,8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21]] := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem f1_eq : F1 = [[],[0],[0,0],[0,0,0],[0,0,0,0],[0,0,0,1],[0,0,0,2],[0,0,1],[0,0,1,1],[0,0,2],[0,0,3],[0,0,4],[0,0,5],[0,0,6],[0,0,7],[0,1],[0,1,1],[0,1,2],[0,1,3],[0,1,4],[0,1,5],[0,1,6],[0,2],[0,2,2],[0,2,3],[0,2,4],[0,2,5],[0,3],[0,3,3],[0,3,4],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[0,11],[0,12],[1],[1,1],[1,1,1],[1,1,2],[1,1,3],[1,1,4],[1,1,5],[1,2],[1,2,2],[1,2,3],[1,2,4],[1,3],[1,3,3],[1,4],[1,5],[1,6],[1,7],[1,8],[1,9],[1,10],[1,11],[2],[2,2],[2,2,2],[2,2,3],[2,3],[2,4],[2,5],[2,6],[2,7],[2,8],[2,9],[2,10],[3],[3,3],[3,4],[3,5],[3,6],[3,7],[3,8],[3,9],[4],[4,4],[4,5],[4,6],[4,7],[4,8],[5],[5,5],[5,6],[5,7],[6],[6,6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17]] := by decide +kernel
def a0 : List (List ℕ × ℤ) := [([],-10),([0],0),([0,0],0),([0,0,0],0),([0,0,0,0],-8502),([0,0,0,1],-3736),([0,0,0,2],-2753),([0,0,0,3],5354),([0,0,0,4],12236),([0,0,0,5],20366),([0,0,0,6],14581),([0,0,1],0),([0,0,1,1],2781),([0,0,1,2],15777),([0,0,1,3],18293),([0,0,1,4],18623),([0,0,1,5],19131),([0,0,2],0),([0,0,2,2],14110),([0,0,2,3],20354),([0,0,2,4],20106),([0,0,3],9744),([0,0,3,3],8726),([0,0,4],15925),([0,0,5],11065),([0,0,6],15050),([0,0,7],19282),([0,0,8],-4270),([0,0,9],-9529),([0,0,10],-7602),([0,0,11],-4481),([0,1],0),([0,1,1],-5985),([0,1,1,1],16647),([0,1,1,2],21659),([0,1,1,3],14315),([0,1,1,4],20799),([0,1,2],-2645),([0,1,2,2],26993),([0,1,2,3],12163),([0,1,3],9746),([0,1,4],19482),([0,1,5],25945),([0,1,6],35541),([0,1,7],36598),([0,1,8],-7545),([0,1,9],-6852),([0,1,10],-3040),([0,2],0),([0,2,2],-402),([0,2,2,2],33990),([0,2,3],12057),([0,2,4],31589),([0,2,5],46488),([0,2,6],48354),([0,2,7],45730),([0,2,8],2222),([0,2,9],-3856),([0,3],-16155),([0,3,3],25547),([0,3,4],46442),([0,3,5],55644),([0,3,6],52975),([0,3,7],50639),([0,3,8],6524),([0,4],-18816),([0,4,4],49220),([0,4,5],47145),([0,4,6],52700),([0,4,7],50021),([0,5],-18244),([0,5,5],40914),([0,5,6],51791),([0,6],-15009),([0,7],-11514),([0,8],40293),([0,9],-9245),([0,10],-11713),([0,11],-12427),([0,12],-13547),([0,13],-12833),([0,14],-9368),([0,15],-5632),([0,16],-3086),([1],0),([1,1],0),([1,1,1],-16416),([1,1,1,1],22699),([1,1,1,2],29765),([1,1,1,3],10334),([1,1,2],-8259),([1,1,2,2],15336),([1,1,3],10115),([1,1,4],30379),([1,1,5],51190),([1,1,6],56998),([1,1,7],52140),([1,1,8],-3851),([1,1,9],-2821),([1,2],-9145),([1,2,2],-437),([1,2,3],20359),([1,2,4],55916),([1,2,5],79391),([1,2,6],76830),([1,2,7],74144),([1,2,8],15064),([1,3],-22760),([1,3,3],51047),([1,3,4],84298),([1,3,5],87475),([1,3,6],84845),([1,3,7],82844),([1,4],-30055),([1,4,4],81601),([1,4,5],83804),([1,4,6],87136),([1,5],-34298),([1,5,5],84538),([1,6],-26756),([1,7],-22036),([1,8],53426),([1,9],-27698),([1,10],-26928),([1,11],-25225),([1,12],-23813),([1,13],-19081),([1,14],-11907),([1,15],-5511),([2],0),([2,2],-12849),([2,2,2],4400),([2,2,3],46224),([2,2,4],94579),([2,2,5],99606),([2,2,6],99721),([2,2,7],99307),([2,3],-32561),([2,3,3],90989),([2,3,4],114098),([2,3,5],115736),([2,3,6],116144),([2,4],-45986),([2,4,4],119298),([2,4,5],116948),([2,5],-41971),([2,6],-34657),([2,7],-27155),([2,8],49991),([2,9],-42349),([2,10],-37257),([2,11],-30305),([2,12],-23051),([2,13],-15374),([2,14],-7957),([3],0),([3,3],-41039),([3,3,3],112936),([3,3,4],125901),([3,3,5],123671),([3,4],-42576),([3,4,4],120220),([3,5],-34617),([3,6],-28425),([3,7],-22159),([3,8],53653),([3,9],-33865),([3,10],-24923),([3,11],-18397),([3,12],-12169),([3,13],-6325),([4],0),([4,4],-22443),([4,5],-10462),([4,6],-21647),([4,7],-17646),([4,8],56931),([4,9],-20025),([4,10],-14657),([4,11],-9771),([4,12],-4886),([5],0),([5,5],0),([5,6],-15500),([5,7],-15334),([5,8],58620),([5,9],-12842),([5,10],-8562),([5,11],-4281),([6],0),([6,6],0),([6,7],0),([6,8],58748),([6,9],-8562),([6,10],-4281),([7],0),([7,7],0),([7,8],58876),([7,9],-4281),([8],-69547),([8,8],118008),([9],0),([10],0),([11],0),([12],0),([13],0),([14],0),([15],0),([16],0),([17],0),([18],0),([19],0),([20],0),([21],0)]
set_option maxRecDepth 10000 in
theorem a0_eq : F0.zip (num.take 214) = a0 := by
  rw [f0_eq]
  decide +kernel
def a1 : List (List ℕ × ℤ) := [([],0),([0],0),([0,0],0),([0,0,0],0),([0,0,0,0],102066),([0,0,0,1],81340),([0,0,0,2],113913),([0,0,1],0),([0,0,1,1],11549),([0,0,2],14139),([0,0,3],72143),([0,0,4],58774),([0,0,5],104208),([0,0,6],92950),([0,0,7],65978),([0,1],0),([0,1,1],49718),([0,1,2],89775),([0,1,3],142657),([0,1,4],139278),([0,1,5],108379),([0,1,6],21419),([0,2],-7070),([0,2,2],114265),([0,2,3],208828),([0,2,4],141145),([0,2,5],38116),([0,3],82924),([0,3,3],238484),([0,3,4],98221),([0,4],111166),([0,5],126568),([0,6],126568),([0,7],124343),([0,8],50448),([0,9],-77985),([0,10],-52787),([0,11],-40433),([0,12],-25178),([1],0),([1,1],0),([1,1,1],137216),([1,1,2],198926),([1,1,3],266654),([1,1,4],221557),([1,1,5],77585),([1,2],41637),([1,2,2],255372),([1,2,3],359735),([1,2,4],195886),([1,3],117271),([1,3,3],259689),([1,4],178342),([1,5],239902),([1,6],227882),([1,7],239902),([1,8],68699),([1,9],-58630),([1,10],-41156),([1,11],-25336),([2],0),([2,2],62492),([2,2,2],320116),([2,2,3],304000),([2,3],172206),([2,4],277878),([2,5],298894),([2,6],300847),([2,7],301823),([2,8],129585),([2,9],-13422),([2,10],-2498),([3],0),([3,3],213086),([3,4],254884),([3,5],244674),([3,6],245195),([3,7],245195),([3,8],72690),([3,9],18225),([4],0),([4,4],134956),([4,5],74333),([4,6],187927),([4,7],196875),([4,8],24371),([5],0),([5,5],0),([5,6],135432),([5,7],172504),([6],0),([6,6],0),([7],0),([8],172504),([9],0),([10],0),([11],0),([12],0),([13],0),([14],0),([15],-3792),([16],0),([17],0)]
set_option maxRecDepth 10000 in
theorem a1_eq : F1.zip (num.drop 214) = a1 := by
  rw [f1_eq]
  decide +kernel
end TCert

namespace TCert
abbrev Rows := List (List ℕ × ℤ)

def scaleRows (j r : ℕ) : Rows → Rows
  | [] => []
  | a :: xs =>
    let m := a.1.count j
    let s := scaleRows j r xs
    if m = 0 then a :: s
    else if m ≤ r then (a.1,a.2 * (Nat.choose r m : ℤ)) :: s
    else s

def tot (A : Rows) : ℤ := (A.map Prod.snd).sum

def endpoint (l u b : ℕ) (p q : ℤ) : Bool :=
  let target : ℤ := ((if 0 < l ∧ b = 0 then 1000000 else 0) - 10) * 2700
  decide (p * 2700 + q * ((2700 - u : ℕ) : ℤ) ≤ target) &&
  decide (p * 2700 + q * ((2700 - l : ℕ) : ℤ) ≤ target)

def sweep : ℕ → ℕ → ℕ → ℕ → Rows → Rows → Bool
  | 0, l, u, b, A, B => endpoint l u b (tot A) (tot B)
  | j+1, l, u, b, A, B =>
    (List.range ((2700 - l) / loInt j + 1)).all (fun r =>
      sweep j (l + r * loInt j) (u + r * hiInt j)
        (b + if j < 9 then 0 else r)
        (scaleRows j r A) (scaleRows j r B))
end TCert

namespace TCert

def discard : ℕ → Rows → Rows
  | 0, A => A
  | k+1, A => scaleRows (35-k) 0 (discard k A)

def start (n : ℕ) (A : Rows) : Rows := discard (36-n) A

def block (j : ℕ) : Bool :=
  (List.range (2700 / loInt j)).all (fun m =>
    sweep j ((m+1)*loInt j) ((m+1)*hiInt j) (if j<9 then 0 else m+1)
      (scaleRows j (m+1) (start (j+1) a0))
      (scaleRows j (m+1) (start (j+1) a1)))

def band (a k : ℕ) : Bool := (List.range k).all (fun i => block (a+i))

lemma band_ok {a k j : ℕ} (hb : band a k = true) (h : a ≤ j ∧ j < a+k) :
    block j = true := by
  have hh := List.all_eq_true.mp hb (j-a) (List.mem_range.mpr (by omega))
  change block (a+(j-a)) = true at hh
  rwa [show a + (j - a) = j by omega] at hh

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkBand0 : band 0 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkBand6 : band 6 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkBand8 : band 8 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkBand10 : band 10 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkBand12 : band 12 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkBand15 : band 15 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkBand19 : band 19 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkBand25 : band 25 11 = true := by decide +kernel

lemma all_blocks (j : ℕ) (hj : j < 36) : block j = true := by
  by_cases h6 : j < 6
  · exact band_ok checkBand0 (by omega)
  by_cases h8 : j < 8
  · exact band_ok checkBand6 (by omega)
  by_cases h10 : j < 10
  · exact band_ok checkBand8 (by omega)
  by_cases h12 : j < 12
  · exact band_ok checkBand10 (by omega)
  by_cases h15 : j < 15
  · exact band_ok checkBand12 (by omega)
  by_cases h19 : j < 19
  · exact band_ok checkBand15 (by omega)
  by_cases h25 : j < 25
  · exact band_ok checkBand19 (by omega)
  by_cases h36 : j < 36
  · exact band_ok checkBand25 (by omega)
  omega

end TCert

namespace TCert

open Finset

def weight (t : List ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, t.count j * f j

def binprod (t mu : List ℕ) (n : ℕ) : ℕ :=
  ∏ j ∈ range n, Nat.choose (t.count j) (mu.count j)

def cost (t : List ℕ) (n : ℕ) (A : Rows) : ℤ :=
  (A.map (fun p => p.2 * (binprod t p.1 n : ℤ))).sum

def big (j : ℕ) : ℕ := if j < 9 then 0 else 1

lemma wt_add (t : List ℕ) (f : ℕ → ℕ) (n : ℕ) :
    weight t f (n+1) = weight t f n + t.count n * f n :=
  sum_range_succ _ _

lemma wt_map (t : List ℕ) (f : ℕ → ℕ) (n : ℕ) (h : ∀ j ∈ t, j < n) :
    weight t f n = (t.map f).sum := by
  induction t with
  | nil => simp [weight]
  | cons j t ih =>
    have hj := h j (by simp)
    have he := ih (fun i hi => h i (List.mem_cons_of_mem j hi))
    simp only [weight] at he ⊢
    simp only [List.count_cons, beq_iff_eq, Nat.add_mul, ite_mul, one_mul, zero_mul,
      sum_add_distrib, sum_ite_eq, mem_range, ite_eq_left hj, he, List.map_cons, List.sum_cons]
    omega

lemma step_cost (t : List ℕ) (j : ℕ) (A : Rows) :
    cost t j (scaleRows j (t.count j) A) = cost t (j+1) A := by
  induction A with
  | nil => rfl
  | cons a xs ih =>
    have hcons (b : List ℕ × ℤ) (L : Rows) (n : ℕ) :
        cost t n (b::L) = b.2 * (binprod t b.1 n : ℤ) + cost t n L := rfl
    have hp : binprod t a.1 (j+1) = binprod t a.1 j * Nat.choose (t.count j) (a.1.count j) :=
      prod_range_succ _ _
    rw [hcons, hp, scaleRows]
    split
    · rename_i hz
      rw [hcons, ih, hz, Nat.choose_zero_right, mul_one]
    · split
      · rw [hcons, ih]
        simp only [Nat.cast_mul]
        ring
      · rename_i hlt
        rw [ih, Nat.choose_eq_zero_of_lt (lt_of_not_ge hlt)]
        simp

lemma lo_pos (j : ℕ) : 0 < loInt j := by
  unfold loInt
  split <;> omega

lemma sweep_sound (t : List ℕ) (n l u b : ℕ) (A B : Rows)
    (hlo : l + weight t loInt n ≤ 2700)
    (h : sweep n l u b A B = true) :
    endpoint (l + weight t loInt n) (u + weight t hiInt n) (b + weight t big n)
      (cost t n A) (cost t n B) = true := by
  induction n generalizing l u b A B with
  | zero =>
    simpa [weight,binprod,cost,tot,sweep] using h
  | succ j ih =>
    rw [sweep, List.all_eq_true] at h
    rw [wt_add] at hlo
    have hmem : t.count j ∈ List.range ((2700-l)/loInt j + 1) := by
      rw [List.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (lo_pos j)]
      omega
    have hh := ih _ _ _ _ _ (by omega) (h (t.count j) hmem)
    rw [step_cost,step_cost] at hh
    rw [wt_add, wt_add, wt_add]
    have he : t.count j * big j = if j < 9 then 0 else t.count j := by
      simp [big,mul_ite]
    rw [he]
    convert hh using 2 <;> omega

lemma cast_cost (t : List ℕ) (A : Rows) :
    (A.map (fun p => ((p.2 : ℝ) / 1000000) * (cMu t p.1 : ℝ))).sum =
      (cost t 36 A : ℝ) / 1000000 := by
  induction A with
  | nil => simp only [cost, List.map_nil, List.sum_nil, Int.cast_zero, zero_div]
  | cons a xs ih =>
    have hc : cost t 36 (a::xs) = a.2 * (cMu t a.1 : ℤ) + cost t 36 xs := rfl
    rw [List.map_cons,List.sum_cons,ih,hc]
    push_cast
    ring

lemma lo_nonempty (t : List ℕ) : 0 < (t.map loInt).sum ↔ t ≠ [] := by
  cases t with
  | nil => simp
  | cons a t =>
    simp only [List.map_cons,List.sum_cons,ne_eq,List.cons_ne_nil,not_false_eq_true,iff_true]
    exact Nat.add_pos_left (lo_pos a) _

lemma big_zero (t : List ℕ) : (t.map big).sum = 0 ↔ ∀ j ∈ t, j < 9 := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_eq_zero_iff,ih,List.forall_mem_cons]
    change ((if a < 9 then 0 else 1 : ℕ) = 0 ∧ _) ↔ _
    split <;> simp_all

lemma linear (l u b : ℕ) (p q : ℤ) (he : endpoint l u b p q = true)
    (hl : l ≤ 2700) (σ : ℝ)
    (hs : max 0 (1 - (u:ℝ)/2700) ≤ σ) (ht : σ ≤ 1 - (l:ℝ)/2700) :
    (p:ℝ) / 1000000 + σ * ((q:ℝ) / 1000000) ≤
      (if 0 < l ∧ b = 0 then (1:ℝ) else 0) - 1 / 100000 := by
  simp only [endpoint, Bool.and_eq_true, decide_eq_true_eq] at he
  let z : ℤ := if 0 < l ∧ b = 0 then 1000000 else 0
  have h₁ : (p:ℝ) * 2700 + (q:ℝ) * ((2700-u : ℕ):ℝ) ≤ ((z:ℝ)-10)*2700 := by
    exact_mod_cast (show p * 2700 + q * ((2700-u : ℕ):ℤ) ≤ (z-10)*2700 from he.1)
  have h₂ : (p:ℝ) * 2700 + (q:ℝ) * ((2700-l : ℕ):ℝ) ≤ ((z:ℝ)-10)*2700 := by
    exact_mod_cast (show p * 2700 + q * ((2700-l : ℕ):ℤ) ≤ (z-10)*2700 from he.2)
  have hlo : ((2700-u : ℕ) : ℝ) ≤ 2700*σ := by
    rw [max_le_iff] at hs
    by_cases hu : u ≤ 2700
    · rw [Nat.cast_sub hu]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : 2700 ≤ u), Nat.cast_zero]
      linarith
  have hhi : 2700*σ ≤ ((2700-l : ℕ) : ℝ) := by
    rw [Nat.cast_sub hl]
    push_cast
    linarith
  have hm : (p:ℝ)*2700 + (q:ℝ)*(2700*σ) ≤ ((z:ℝ)-10)*2700 := by
    rcases le_total 0 (q:ℝ) with hh|hh
    · exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hhi hh) _) h₂
    · exact le_trans (add_le_add_right (mul_le_mul_of_nonpos_left hlo hh) _) h₁
  have hz : (z:ℝ) = (if 0 < l ∧ b = 0 then (1:ℝ) else 0) * 1000000 := by
    unfold z
    split <;> norm_num
  rw [hz] at hm
  linarith

theorem point_of_sweep (h : sweep 36 0 0 0 a0 a1 = true) : PointGoal := by
  intro t ht _ hlo σ h1 h2
  have hl : 0 + weight t loInt 36 ≤ 2700 := by rw [zero_add,wt_map t loInt 36 ht]; exact hlo
  have he := sweep_sound t 36 0 0 0 a0 a1 hl h
  rw [zero_add,zero_add,zero_add,wt_map t loInt 36 ht,wt_map t hiInt 36 ht,
      wt_map t big 36 ht] at he
  have hh := linear _ _ _ _ _ he hlo σ h1 h2
  simp only [lo_nonempty,big_zero] at hh
  unfold phi
  rw [a0_eq,a1_eq,cast_cost,cast_cost]
  exact hh

end TCert

namespace TCert

lemma start_succ (j : ℕ) (hj : j < 36) (A : Rows) :
    start j A = scaleRows j 0 (start (j+1) A) := by
  unfold start
  conv_lhs => rw [show 36-j = 36-(j+1)+1 by omega, discard]
  rw [show 35-(36-(j+1)) = j by omega]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem zero_case : sweep 0 0 0 0 (start 0 a0) (start 0 a1) = true := by decide +kernel

lemma running (j : ℕ) (hj : j ≤ 36) :
    sweep j 0 0 0 (start j a0) (start j a1) = true := by
  induction j with
  | zero => exact zero_case
  | succ j ih =>
    rw [sweep, List.all_eq_true]
    intro m hm
    rw [List.mem_range, Nat.lt_succ_iff, Nat.sub_zero] at hm
    cases m with
    | zero =>
      have hh := ih (by omega)
      rw [start_succ j hj a0,start_succ j hj a1] at hh
      simpa only [Nat.zero_mul, Nat.zero_add, ite_self] using hh
    | succ m =>
      have hh := (List.all_eq_true.mp (all_blocks j hj)) m (List.mem_range.mpr (by omega))
      simp only [Nat.zero_add]
      exact hh

theorem point_goal : PointGoal := point_of_sweep (running 36 le_rfl)

end TCert

namespace TCert

theorem log_goal : LogGoal := by
  intro j hj
  let a : ℝ := hiInt j
  let b : ℝ := loInt j
  have hb : 0 < b := by
    change 0 < (loInt j : ℝ)
    exact_mod_cast (show 0 < loInt j by unfold loInt; split <;> omega)
  have hab : b < a := by
    change (loInt j : ℝ) < hiInt j
    exact_mod_cast (show loInt j < hiInt j by unfold loInt hiInt; split_ifs <;> omega)
  let x := (a - b) / (a + b)
  have ha := hb.trans hab
  have hx : 0 < x := div_pos (sub_pos.mpr hab) (by positivity)
  have h1 : x < 1 := (div_lt_one (by positivity : 0 < a + b)).mpr (by linarith)
  have hlog : HasSum (fun k : ℕ => 2 * (x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) (w j) := by
    have he : a / b = (1 + x) / (1 - x) := by
      apply (eq_div_iff (sub_pos.mpr h1).ne').mpr
      unfold x
      field_simp
      ring
    change HasSum _ (Real.log (a / b))
    rw [he, Real.log_div (by positivity) (sub_pos.mpr h1).ne']
    convert Real.hasSum_log_sub_log_of_abs_lt_one ((abs_of_pos hx).trans_lt h1) using 1
    ext k
    push_cast
    ring
  have ht := (hasSum_nat_add_iff' 8).mpr hlog
  rw [← Finset.mul_sum] at ht
  constructor
  · exact sub_pos.mp (lt_of_lt_of_le (by positivity) (le_hasSum ht 0 (fun _ _ => by positivity)))
  · have h2 : x ^ 2 < 1 := pow_lt_one₀ hx.le h1 (by decide)
    have hg := (hasSum_geometric_of_lt_one (sq_nonneg x) h2).mul_left (2 * x ^ 17 / 17)
    rw [← div_eq_mul_inv, div_div] at hg
    have he (k : ℕ) :
        2 * x ^ 17 / 17 * (x ^ 2) ^ k = 2 * (x ^ (2 * (k + 8) + 1) / 17) := by
      rw [show 2 * (k + 8) + 1 = 17 + 2 * k by ring, pow_add, pow_mul]
      ring
    apply sub_lt_iff_lt_add'.mp
    refine hasSum_lt (i := 1) ?_ ?_ ht hg
    · intro k
      dsimp only
      rw [he]
      gcongr
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · rw [he]
      gcongr
      norm_num

end TCert

namespace TCert
def qx (j : ℕ) : ℚ := (hiInt j - (loInt j : ℚ)) / (hiInt j + (loInt j : ℚ))
def ql (j : ℕ) : ℚ := 2 * ∑ k ∈ Finset.range 8, qx j ^ (2*k+1) / ((2*k+1 : ℕ) : ℚ)
def qu (j : ℕ) : ℚ := ql j + 2 * qx j ^ 17 / (17 * (1 - qx j ^ 2))

theorem ql_nonneg : ∀ j : Fin 36, 0 ≤ ql j := by decide +kernel

theorem qlog (hl : LogGoal) (j : ℕ) (hj : j < 36) :
    0 ≤ (ql j : ℝ) ∧ (ql j : ℝ) ≤ w j ∧ w j ≤ (qu j : ℝ) := by
  refine ⟨Rat.cast_nonneg.mpr (ql_nonneg ⟨j,hj⟩), ?_⟩
  simp only [qu, ql, qx, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_one,
    Rat.cast_div, Rat.cast_sum, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
  exact ⟨(hl j hj).1.le, (hl j hj).2.le⟩

def qb (f : ℕ → ℚ) (mu : List ℕ) : ℚ :=
  ∏ j ∈ mu.toFinset with j < 36, f j ^ (mu.count j) / ((mu.count j).factorial : ℚ)

theorem qb_cast (f : ℕ → ℚ) (mu : List ℕ) :
    (qb f mu : ℝ) =
      ∏ j ∈ Finset.range 36, (f j : ℝ) ^ (mu.count j) / ((mu.count j).factorial : ℝ) := by
  simp only [qb, Rat.cast_prod, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast]
  refine Finset.prod_subset (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2) ?_
  intro j hj hn
  have h : j ∉ mu := fun m =>
    hn (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m, Finset.mem_range.mp hj⟩)
  simp [List.count_eq_zero.mpr h]

theorem qb_bounds (hl : LogGoal) (mu : List ℕ) :
    (qb ql mu : ℝ) ≤ bMu mu ∧ bMu mu ≤ (qb qu mu : ℝ) := by
  rw [qb_cast, qb_cast, bMu]
  have step (f g : ℕ → ℝ) (h : ∀ j : ℕ, j < 36 → 0 ≤ f j ∧ f j ≤ g j) :
      (∏ j ∈ Finset.range 36, f j ^ (mu.count j) / ((mu.count j).factorial : ℝ)) ≤
       ∏ j ∈ Finset.range 36, g j ^ (mu.count j) / ((mu.count j).factorial : ℝ) := by
    apply Finset.prod_le_prod₀
    · exact fun j hj => div_nonneg (pow_nonneg (h j (Finset.mem_range.mp hj)).1 _) (by positivity)
    · intro j hj
      obtain ⟨h0, h1⟩ := h j (Finset.mem_range.mp hj)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h1 _) (by positivity)
  exact ⟨step _ _ (fun j hj => ⟨(qlog hl j hj).1, (qlog hl j hj).2.1⟩),
    step _ _ (fun j hj => ⟨(qlog hl j hj).1.trans (qlog hl j hj).2.1, (qlog hl j hj).2.2⟩)⟩

def qs (f g : ℕ → ℚ) (l : List (List ℕ × ℤ)) : ℚ :=
  (l.map (fun p => ((p.2 : ℚ) / 1000000) * qb (if 0 ≤ p.2 then f else g) p.1)).sum

noncomputable def rs (l : List (List ℕ × ℤ)) : ℝ :=
  (l.map (fun p => ((p.2 : ℝ) / 1000000) * bMu p.1)).sum

theorem qs_bounds (hl : LogGoal) (l : List (List ℕ × ℤ)) :
    (qs ql qu l : ℝ) ≤ rs l ∧ rs l ≤ (qs qu ql l : ℝ) := by
  simp only [qs, rs, Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  constructor <;> apply List.sum_le_sum <;> intro p _ <;> obtain ⟨h, k⟩ := qb_bounds hl p.1
  · split
    · exact mul_le_mul_of_nonneg_left h (by positivity)
    · rename_i hn
      exact mul_le_mul_of_nonpos_left k
        (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (le_of_not_ge hn)) (by positivity))
  · split
    · exact mul_le_mul_of_nonneg_left k (by positivity)
    · rename_i hn
      exact mul_le_mul_of_nonpos_left h
        (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (le_of_not_ge hn)) (by positivity))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem qs_check : 769/1000000 < qs ql qu a0 + 1/10 * qs ql qu a1 ∧
    qs qu ql a0 + 1/10 * qs qu ql a1 < 771/1000000 := by decide +kernel

theorem qs_finish (hl : LogGoal) (x y : List (List ℕ × ℤ))
    (hc : 769/1000000 < qs ql qu x + 1/10 * qs ql qu y ∧
    qs qu ql x + 1/10 * qs qu ql y < 771/1000000) :
    769/1000000 < rs x + 1/10 * rs y ∧ rs x + 1/10 * rs y < 771/1000000 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr hc.1
  have k := (Rat.cast_lt (K := ℝ)).mpr hc.2
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h k
  obtain ⟨h0, k0⟩ := qs_bounds hl x
  obtain ⟨h1, k1⟩ := qs_bounds hl y
  exact ⟨h.trans_le (add_le_add h0 (mul_le_mul_of_nonneg_left h1 (by positivity))),
    lt_of_le_of_lt (add_le_add k0 (mul_le_mul_of_nonneg_left k1 (by positivity))) k⟩

theorem main_goal (hl : LogGoal) : MainGoal := by
  unfold MainGoal mainTerm
  rw [a0_eq, a1_eq]
  exact qs_finish hl a0 a1 qs_check
end TCert

namespace TCert

set_option maxRecDepth 10000 in
lemma sizes : num.length = 317 ∧ F0.length = 214 ∧ F1.length = 103 := by
  rw [f0_eq, f1_eq]
  decide +kernel

end TCert


theorem Conjectures.TwinPrimes.F3ConicRationalDualCertificate : ((
  let num : List ℤ := [
      -10, 0, 0, 0, -8502, -3736, -2753, 5354, 12236, 20366, 14581, 0, 2781, 15777, 18293, 18623,
      19131, 0, 14110, 20354, 20106, 9744, 8726, 15925, 11065, 15050, 19282, -4270, -9529, -7602, -4481, 0,
      -5985, 16647, 21659, 14315, 20799, -2645, 26993, 12163, 9746, 19482, 25945, 35541, 36598, -7545, -6852, -3040,
      0, -402, 33990, 12057, 31589, 46488, 48354, 45730, 2222, -3856, -16155, 25547, 46442, 55644, 52975, 50639,
      6524, -18816, 49220, 47145, 52700, 50021, -18244, 40914, 51791, -15009, -11514, 40293, -9245, -11713, -12427, -13547,
      -12833, -9368, -5632, -3086, 0, 0, -16416, 22699, 29765, 10334, -8259, 15336, 10115, 30379, 51190, 56998,
      52140, -3851, -2821, -9145, -437, 20359, 55916, 79391, 76830, 74144, 15064, -22760, 51047, 84298, 87475, 84845,
      82844, -30055, 81601, 83804, 87136, -34298, 84538, -26756, -22036, 53426, -27698, -26928, -25225, -23813, -19081, -11907,
      -5511, 0, -12849, 4400, 46224, 94579, 99606, 99721, 99307, -32561, 90989, 114098, 115736, 116144, -45986, 119298,
      116948, -41971, -34657, -27155, 49991, -42349, -37257, -30305, -23051, -15374, -7957, 0, -41039, 112936, 125901, 123671,
      -42576, 120220, -34617, -28425, -22159, 53653, -33865, -24923, -18397, -12169, -6325, 0, -22443, -10462, -21647, -17646,
      56931, -20025, -14657, -9771, -4886, 0, 0, -15500, -15334, 58620, -12842, -8562, -4281, 0, 0, 0,
      58748, -8562, -4281, 0, 0, 58876, -4281, -69547, 118008, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102066, 81340, 113913, 0, 11549, 14139,
      72143, 58774, 104208, 92950, 65978, 0, 49718, 89775, 142657, 139278, 108379, 21419, -7070, 114265, 208828, 141145,
      38116, 82924, 238484, 98221, 111166, 126568, 126568, 124343, 50448, -77985, -52787, -40433, -25178, 0, 0, 137216,
      198926, 266654, 221557, 77585, 41637, 255372, 359735, 195886, 117271, 259689, 178342, 239902, 227882, 239902, 68699, -58630,
      -41156, -25336, 0, 62492, 320116, 304000, 172206, 277878, 298894, 300847, 301823, 129585, -13422, -2498, 0, 213086,
      254884, 244674, 245195, 245195, 72690, 18225, 0, 134956, 74333, 187927, 196875, 24371, 0, 0, 135432, 172504,
      0, 0, 0, 172504, 0, 0, 0, 0, 0, 0, -3792, 0, 0
    ];
  let loInt : ℕ → ℕ := fun j => if j < 9 then 270 + 69 * j else 891 + 67 * (j - 9);
  let hiInt : ℕ → ℕ := fun j =>
    if j < 8 then 270 + 69 * (j + 1)
    else if j = 8 then 891
    else if j < 35 then 891 + 67 * (j - 8)
    else 2700;
  let bags1782 : List (List ℕ) :=
    [[]] ++ (List.range 36).flatMap (fun j0 =>
      if loInt j0 ≤ 1782 then
        [[j0]] ++ ((List.range 36).drop j0).flatMap (fun j1 =>
          if loInt j0 + loInt j1 ≤ 1782 then
            [[j0, j1]] ++ ((List.range 36).drop j1).flatMap (fun j2 =>
              if loInt j0 + loInt j1 + loInt j2 ≤ 1782 then
                [[j0, j1, j2]] ++ ((List.range 36).drop j2).flatMap (fun j3 =>
                  if loInt j0 + loInt j1 + loInt j2 + loInt j3 ≤ 1782 then [[j0, j1, j2, j3]] else [])
              else [])
          else [])
      else []);
  let F0 : List (List ℕ) := bags1782.filter (fun t => (t.map hiInt).sum ≤ 1782);
  let F1 : List (List ℕ) := F0.filter (fun t => (t.map hiInt).sum ≤ 1512);
  let cMu : List ℕ → List ℕ → ℕ := fun t mu =>
    ∏ j ∈ Finset.range 36, Nat.choose (t.count j) (mu.count j);
  let phi : List ℕ → ℝ → ℝ := fun t σ =>
    ((F0.zip (num.take 214)).map (fun p => ((p.2 : ℝ) / 1000000) * (cMu t p.1 : ℝ))).sum +
      σ * ((F1.zip (num.drop 214)).map (fun p => ((p.2 : ℝ) / 1000000) * (cMu t p.1 : ℝ))).sum;
  let w : ℕ → ℝ := fun j => Real.log ((hiInt j : ℝ) / (loInt j : ℝ));
  let bMu : List ℕ → ℝ := fun mu =>
    ∏ j ∈ Finset.range 36, w j ^ (mu.count j) / ((Nat.factorial (mu.count j) : ℕ) : ℝ);
  let mainTerm : ℝ :=
    ((F0.zip (num.take 214)).map (fun p => ((p.2 : ℝ) / 1000000) * bMu p.1)).sum +
      (1 / 10 : ℝ) * ((F1.zip (num.drop 214)).map (fun p => ((p.2 : ℝ) / 1000000) * bMu p.1)).sum;
  (num.length = 317 ∧ F0.length = 214 ∧ F1.length = 103) ∧
  (∀ j : ℕ, j < 36 →
    let x : ℝ := ((hiInt j : ℝ) - (loInt j : ℝ)) / ((hiInt j : ℝ) + (loInt j : ℝ));
    let L : ℝ := 2 * ∑ k ∈ Finset.range 8, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ);
    let U : ℝ := L + 2 * x ^ 17 / (17 * (1 - x ^ 2));
    L < w j ∧ w j < U) ∧
  (∀ (t : List ℕ), (∀ j ∈ t, j < 36) → t.Pairwise (· ≤ ·) → (t.map loInt).sum ≤ 2700 →
    ∀ (σ : ℝ),
      max 0 (1 - ((t.map hiInt).sum : ℝ) / 2700) ≤ σ →
      σ ≤ 1 - ((t.map loInt).sum : ℝ) / 2700 →
      phi t σ ≤ (if t ≠ [] ∧ ∀ j ∈ t, j < 9 then (1 : ℝ) else 0) - 1 / 100000) ∧
  ((769 : ℝ) / 1000000 < mainTerm ∧ mainTerm < (771 : ℝ) / 1000000)
)) := by
  exact ⟨TCert.sizes,TCert.log_goal,TCert.point_goal,TCert.main_goal TCert.log_goal⟩
