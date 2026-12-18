import Mathlib.Combinatorics.SimpleGraph.Paths

namespace Zhan62

-- The graph on 62 vertices in Theorem 1 of Du and Zhan, The ST conjecture
-- on longest paths and its revised version, arXiv:2612.21926v1.
-- Vertices 0 through 36 are the path, and 37 through 61 are off the path.
def rows : Array (List (Fin 62)) := #[
  [1, 46, 47, 48, 49, 50, 51, 52, 53],
  [0, 2, 37],
  [1, 3, 46],
  [2, 4, 38],
  [3, 5, 47],
  [4, 6, 38],
  [5, 7, 48],
  [6, 8, 49],
  [7, 9, 39],
  [8, 10, 45],
  [9, 11, 39],
  [10, 12, 54],
  [11, 13, 40],
  [12, 14, 55],
  [13, 15, 40],
  [14, 16, 56],
  [15, 17, 57],
  [16, 18, 41],
  [17, 19, 37],
  [18, 20, 41],
  [19, 21, 50],
  [20, 22, 42],
  [21, 23, 51],
  [22, 24, 42],
  [23, 25, 52],
  [24, 26, 53],
  [25, 27, 43],
  [26, 28, 45],
  [27, 29, 43],
  [28, 30, 58],
  [29, 31, 44],
  [30, 32, 59],
  [31, 33, 44],
  [32, 34, 60],
  [33, 35, 61],
  [34, 36, 37],
  [35, 54, 55, 56, 57, 58, 59, 60, 61],
  [1, 18, 35],
  [3, 5],
  [8, 10],
  [12, 14],
  [17, 19],
  [21, 23],
  [26, 28],
  [30, 32],
  [9, 27],
  [0, 2],
  [0, 4],
  [0, 6],
  [0, 7],
  [0, 20],
  [0, 22],
  [0, 24],
  [0, 25],
  [11, 36],
  [13, 36],
  [15, 36],
  [16, 36],
  [29, 36],
  [31, 36],
  [33, 36],
  [34, 36]
]

def neighbors (u : Fin 62) : List (Fin 62) := rows[u.val]?.getD []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem symmetricData : ∀ u : Fin 62,
    ((neighbors u).all fun v => decide (u ∈ neighbors v)) = true := by decide

private theorem symmetricCheck : ∀ u v : Fin 62,
    v ∈ neighbors u → u ∈ neighbors v := by
  intro u v hv
  exact of_decide_eq_true (List.all_eq_true.mp (symmetricData u) v hv)

private theorem looplessCheck : ∀ u : Fin 62, u ∉ neighbors u := by decide

def G : SimpleGraph (Fin 62) where
  Adj u v := v ∈ neighbors u
  symm := ⟨symmetricCheck⟩
  loopless := ⟨looplessCheck⟩

instance (u v : Fin 62) : Decidable (G.Adj u v) :=
  inferInstanceAs (Decidable (v ∈ neighbors u))

end Zhan62
