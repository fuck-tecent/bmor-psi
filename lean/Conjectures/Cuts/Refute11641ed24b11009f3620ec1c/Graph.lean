import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Normalize

/- 81 点公开事实图。数据来源为 Jasper Luo 的 g81.edges；本定义与核验从零生成，不采用上游证明代码。 -/

namespace Independent180
open Finset
def row (v : Fin 81) : Finset (Fin 81) :=
  match v.val with
  | 0 => {1}
  | 1 => {0,2,4,12,22,33,40,50,61}
  | 2 => {1,12,40}
  | 3 => {4,5,6,7,8,68}
  | 4 => {1,3}
  | 5 => {3,6,7,8}
  | 6 => {3,5,7,8,9}
  | 7 => {3,5,6,8,10}
  | 8 => {3,5,6,7,11}
  | 9 => {6,14,17}
  | 10 => {7,42,45}
  | 11 => {8,15,16,43,44}
  | 12 => {1,2,13,40}
  | 13 => {12,21,32}
  | 14 => {9,15,25,26}
  | 15 => {11,14,16,27,28}
  | 16 => {11,15,17,36,37}
  | 17 => {9,16,38,39}
  | 18 => {22,23,24,69}
  | 19 => {23,25,27,70}
  | 20 => {21,26,28,71}
  | 21 => {13,20,24}
  | 22 => {1,18}
  | 23 => {18,19}
  | 24 => {18,21}
  | 25 => {14,19}
  | 26 => {14,20}
  | 27 => {15,19}
  | 28 => {15,20}
  | 29 => {33,34,35,72}
  | 30 => {34,36,38,73}
  | 31 => {32,37,39,74}
  | 32 => {13,31,35}
  | 33 => {1,29}
  | 34 => {29,30}
  | 35 => {29,32}
  | 36 => {16,30}
  | 37 => {16,31}
  | 38 => {17,30}
  | 39 => {17,31}
  | 40 => {1,2,12,41}
  | 41 => {40,49,60}
  | 42 => {10,43,53,54}
  | 43 => {11,42,44,55,56}
  | 44 => {11,43,45,64,65}
  | 45 => {10,44,66,67}
  | 46 => {50,51,52,75}
  | 47 => {51,53,55,76}
  | 48 => {49,54,56,77}
  | 49 => {41,48,52}
  | 50 => {1,46}
  | 51 => {46,47}
  | 52 => {46,49}
  | 53 => {42,47}
  | 54 => {42,48}
  | 55 => {43,47}
  | 56 => {43,48}
  | 57 => {61,62,63,78}
  | 58 => {62,64,66,79}
  | 59 => {60,65,67,80}
  | 60 => {41,59,63}
  | 61 => {1,57}
  | 62 => {57,58}
  | 63 => {57,60}
  | 64 => {44,58}
  | 65 => {44,59}
  | 66 => {45,58}
  | 67 => {45,59}
  | 68 => {3}
  | 69 => {18}
  | 70 => {19}
  | 71 => {20}
  | 72 => {29}
  | 73 => {30}
  | 74 => {31}
  | 75 => {46}
  | 76 => {47}
  | 77 => {48}
  | 78 => {57}
  | 79 => {58}
  | 80 => {59}
  | _ => ∅

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def witnessGraph : SimpleGraph (Fin 81) where
  Adj u v := v ∈ row u
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel witnessGraph.Adj := by
  intro u v
  change Decidable (v ∈ row u)
  infer_instance

def S : Finset (Fin 81) := {0,2,4,5,22,23,24,25,26,27,28,33,34,35,36,37,38,39,50,51,52,53,54,55,56,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80}
def Q : Finset (Fin 81) := {1,3,18,19,20,29,30,31,46,47,48,57,58,59}
def I : Finset (Fin 81) := {0,2,4,5,9,10,11,13,22,23,24,25,26,27,28,33,34,35,36,37,38,39,41,50,51,52,53,54,55,56,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80}
def T : Finset (Fin 81) := {9,10,11,13,41}
def C0 : Finset (Fin 81) := {1,12,40}
def C1 : Finset (Fin 81) := {3,6,7,8}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem card_S : S.card = 45 := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem card_I : I.card = 50 := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem S_independent : ∀ u ∈ S, ∀ v ∈ S, ¬witnessGraph.Adj u v := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem I_independent : ∀ u ∈ I, ∀ v ∈ I, ¬witnessGraph.Adj u v := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem S_small_rows : ∀ s ∈ S, s ≠ 2 → s ≠ 5 → (row s).card ≤ 2 := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem z_clique : ∀ u ∈ row 2, ∀ v ∈ row 2, u ≠ v → witnessGraph.Adj u v := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem y_clique : ∀ u ∈ row 5, ∀ v ∈ row 5, u ≠ v → witnessGraph.Adj u v := by decide

def depth (v : Fin 81) : ℕ :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 | 4 | 12 | 22 | 33 | 40 | 50 | 61 => 2
  | 3 | 13 | 18 | 29 | 41 | 46 | 57 => 3
  | 5 | 6 | 7 | 8 | 21 | 23 | 24 | 32 | 34 | 35 | 49 | 51 | 52 | 60 | 62 | 63 | 68 | 69 | 72 | 75 | 78 => 4
  | 9 | 10 | 11 | 19 | 20 | 30 | 31 | 47 | 48 | 58 | 59 => 5
  | 14 | 15 | 16 | 17 | 25 | 26 | 27 | 28 | 36 | 37 | 38 | 39 | 42 | 43 | 44 | 45 | 53 | 54 | 55 | 56 | 64 | 65 | 66 | 67 | 70 | 71 | 73 | 74 | 76 | 77 | 79 | 80 => 6
  | _ => 0

def parent (v : Fin 81) : Fin 81 :=
  match v.val with
  | 1 => 0
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 3
  | 9 => 6
  | 10 => 7
  | 11 => 8
  | 12 => 1
  | 13 => 12
  | 14 => 9
  | 15 => 11
  | 16 => 11
  | 17 => 9
  | 18 => 22
  | 19 => 23
  | 20 => 21
  | 21 => 13
  | 22 => 1
  | 23 => 18
  | 24 => 18
  | 25 => 19
  | 26 => 20
  | 27 => 19
  | 28 => 20
  | 29 => 33
  | 30 => 34
  | 31 => 32
  | 32 => 13
  | 33 => 1
  | 34 => 29
  | 35 => 29
  | 36 => 30
  | 37 => 31
  | 38 => 30
  | 39 => 31
  | 40 => 1
  | 41 => 40
  | 42 => 10
  | 43 => 11
  | 44 => 11
  | 45 => 10
  | 46 => 50
  | 47 => 51
  | 48 => 49
  | 49 => 41
  | 50 => 1
  | 51 => 46
  | 52 => 46
  | 53 => 47
  | 54 => 48
  | 55 => 47
  | 56 => 48
  | 57 => 61
  | 58 => 62
  | 59 => 60
  | 60 => 41
  | 61 => 1
  | 62 => 57
  | 63 => 57
  | 64 => 58
  | 65 => 59
  | 66 => 58
  | 67 => 59
  | 68 => 3
  | 69 => 18
  | 70 => 19
  | 71 => 20
  | 72 => 29
  | 73 => 30
  | 74 => 31
  | 75 => 46
  | 76 => 47
  | 77 => 48
  | 78 => 57
  | 79 => 58
  | 80 => 59
  | _ => 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem depth_zero : depth 0 = 0 := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem parent_edge : ∀ v : Fin 81, v ≠ 0 → witnessGraph.Adj (parent v) v := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem parent_depth : ∀ v : Fin 81, v ≠ 0 → depth (parent v) + 1 = depth v := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem edge_depth : ∀ u v : Fin 81, witnessGraph.Adj u v → depth u ≤ depth v + 1 := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem even_depth_count : (univ.filter (fun v : Fin 81 => Even (depth v))).card = 62 := by decide

def cell (g : Fin 4) (i : Fin 6) : Fin 81 :=
  match g.val, i.val with
  | 0, 0 => 18
  | 0, 1 => 19
  | 0, 2 => 20
  | 0, 3 => 21
  | 0, 4 => 14
  | 0, 5 => 15
  | 1, 0 => 29
  | 1, 1 => 30
  | 1, 2 => 31
  | 1, 3 => 32
  | 1, 4 => 16
  | 1, 5 => 17
  | 2, 0 => 46
  | 2, 1 => 47
  | 2, 2 => 48
  | 2, 3 => 49
  | 2, 4 => 42
  | 2, 5 => 43
  | 3, 0 => 57
  | 3, 1 => 58
  | 3, 2 => 59
  | 3, 3 => 60
  | 3, 4 => 44
  | 3, 5 => 45
  | _, _ => 0

def cellPort (g : Fin 4) (i : Fin 6) : Fin 81 :=
  match g.val, i.val with
  | 0, 0 => 23
  | 0, 1 => 24
  | 0, 2 => 25
  | 0, 3 => 27
  | 0, 4 => 26
  | 0, 5 => 28
  | 1, 0 => 34
  | 1, 1 => 35
  | 1, 2 => 36
  | 1, 3 => 38
  | 1, 4 => 37
  | 1, 5 => 39
  | 2, 0 => 51
  | 2, 1 => 52
  | 2, 2 => 53
  | 2, 3 => 55
  | 2, 4 => 54
  | 2, 5 => 56
  | 3, 0 => 62
  | 3, 1 => 63
  | 3, 2 => 64
  | 3, 3 => 66
  | 3, 4 => 65
  | 3, 5 => 67
  | _, _ => 0

def pair (i : Fin 6) : Fin 6 × Fin 6 :=
  match i.val with
  | 0 => (0,1)
  | 1 => (0,3)
  | 2 => (1,4)
  | 3 => (1,5)
  | 4 => (2,4)
  | _ => (2,5)

def cellSet (g : Fin 4) : Finset (Fin 81) := univ.image (cell g)

def block (i : Fin 8) : Finset (Fin 81) :=
  match i.val with
  | 0 => S
  | 1 => C0
  | 2 => C1
  | 3 => T
  | 4 => cellSet 0
  | 5 => cellSet 1
  | 6 => cellSet 2
  | 7 => cellSet 3
  | _ => ∅

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem cell_injective : ∀ g : Fin 4, Function.Injective (cell g) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem cell_port_S : ∀ g i, cellPort g i ∈ S := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem cell_port_edges : ∀ g i, witnessGraph.Adj (cellPort g i) (cell g (pair i).1) ∧ witnessGraph.Adj (cellPort g i) (cell g (pair i).2) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem cell_direct : ∀ g, witnessGraph.Adj (cell g 2) (cell g 3) ∧ witnessGraph.Adj (cell g 4) (cell g 5) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem cover_blocks : univ.biUnion block = (univ : Finset (Fin 81)) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row_z : row 2 = C0 := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row_y : row 5 = C1 := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem card_T : T.card = 5 := by decide

end Independent180
