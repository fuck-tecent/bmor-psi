import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Product
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankC
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.External
namespace O08DMod87.Q87
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
def res (i : ℕ) := ([1, 5, 25, 38, 16, 80, 52, 86, 82, 62, 49, 71, 7, 35, 17, 85, 77, 37, 11, 55, 14, 70, 2, 10, 50, 76, 32, 73, 28, 53, 4, 20, 13, 65, 64, 59, 34, 83, 67, 74, 22, 23, 41, 31, 68, 79, 47, 61, 44, 46, 56, 19, 8, 40, 26, 43] : List ℕ).getD i 0
def dl (i : ℕ) := ([0, 0, 22, 0, 30, 1, 0, 12, 52, 0, 23, 18, 0, 32, 20, 0, 4, 14, 0, 51, 31, 0, 40, 41, 0, 2, 54, 0, 28, 0, 0, 43, 26, 0, 36, 13, 0, 17, 3, 0, 53, 42, 0, 55, 48, 0, 49, 46, 0, 10, 24, 0, 6, 29, 0, 19, 50, 0, 0, 35, 0, 47, 9, 0, 34, 33, 0, 38, 44, 0, 21, 11, 0, 27, 39, 0, 25, 16, 0, 45, 5, 0, 8, 37, 0, 15, 7] : List ℕ).getD i 0
def G : GroupSpec 87 :=
  mkGroupSpec 56 res dl (gopRect 14 4) (cdivRect 14 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

def layout : Layout G := ⟨14, 4, by decide, rfl, by decide, rfl⟩
theorem res_lt_all : ∀ c < 56, res c < 87 := G.res_lt
def slotIdx : List ℕ := [72, 75, 88, 96, 82, 123, 105, 127, 124, 111, 103, 117, 76, 94, 83, 126, 121, 95, 79, 107, 81, 116, 73, 78, 104, 120, 92, 118, 90, 106, 74, 85, 80, 113, 112, 109, 93, 125, 114, 119, 86, 87, 98, 91, 115, 122, 102, 110, 100, 101, 108, 84, 77, 97, 89, 99]
abbrev E_87 (u : ℕ) := { x : ℕ // x = O08DBankC.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_87 72 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (72) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_87 75 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (75) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_87 88 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (88) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_87 96 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (96) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_87 82 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (82) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_87 123 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (123) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_87 105 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (105) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_87 127 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (127) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_87 124 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (124) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_87 111 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (111) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_87 103 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (103) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_87 117 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (117) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_87 76 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (76) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_87 94 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (94) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_87 83 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (83) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_87 126 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (126) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_87 121 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (121) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_87 95 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (95) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_87 79 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (79) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_87 107 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (107) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_87 81 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (81) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_87 116 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (116) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_87 73 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (73) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_87 78 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (78) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_87 104 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (104) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_87 120 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (120) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_87 92 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (92) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_87 118 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (118) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_87 90 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (90) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_87 106 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (106) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_87 74 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (74) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_87 85 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (85) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_87 80 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (80) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_87 113 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (113) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_87 112 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (112) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_87 109 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (109) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_87 93 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (93) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_87 125 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (125) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_87 114 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (114) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_87 119 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (119) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_87 86 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (86) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_87 87 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (87) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_87 98 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (98) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_87 91 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (91) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er44 : E_87 115 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (115) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er45 : E_87 122 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (122) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er46 : E_87 102 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (102) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er47 : E_87 110 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (110) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er48 : E_87 100 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (100) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er49 : E_87 101 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (101) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er50 : E_87 108 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (108) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er51 : E_87 84 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (84) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er52 : E_87 77 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (77) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er53 : E_87 97 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (97) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er54 : E_87 89 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (89) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er55 : E_87 99 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (99) := (by conv => rhs; whnf); ?_⟩; decide +kernel
noncomputable def rowExp : ℕ → ℕ
  | 0 => er0.1
  | 1 => er1.1
  | 2 => er2.1
  | 3 => er3.1
  | 4 => er4.1
  | 5 => er5.1
  | 6 => er6.1
  | 7 => er7.1
  | 8 => er8.1
  | 9 => er9.1
  | 10 => er10.1
  | 11 => er11.1
  | 12 => er12.1
  | 13 => er13.1
  | 14 => er14.1
  | 15 => er15.1
  | 16 => er16.1
  | 17 => er17.1
  | 18 => er18.1
  | 19 => er19.1
  | 20 => er20.1
  | 21 => er21.1
  | 22 => er22.1
  | 23 => er23.1
  | 24 => er24.1
  | 25 => er25.1
  | 26 => er26.1
  | 27 => er27.1
  | 28 => er28.1
  | 29 => er29.1
  | 30 => er30.1
  | 31 => er31.1
  | 32 => er32.1
  | 33 => er33.1
  | 34 => er34.1
  | 35 => er35.1
  | 36 => er36.1
  | 37 => er37.1
  | 38 => er38.1
  | 39 => er39.1
  | 40 => er40.1
  | 41 => er41.1
  | 42 => er42.1
  | 43 => er43.1
  | 44 => er44.1
  | 45 => er45.1
  | 46 => er46.1
  | 47 => er47.1
  | 48 => er48.1
  | 49 => er49.1
  | 50 => er50.1
  | 51 => er51.1
  | 52 => er52.1
  | 53 => er53.1
  | 54 => er54.1
  | 55 => er55.1
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 56 → rowExp c = O08DBankC.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | 48, _ => er48.2 | 49, _ => er49.2 | 50, _ => er50.2 | 51, _ => er51.2 | 52, _ => er52.2 | 53, _ => er53.2 | 54, _ => er54.2 | 55, _ => er55.2 | _ + 56, h => absurd h (by omega)
set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 56) :
    rowExp c = packed 24 n1 (fun i => count 87 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 56 0 (fun j => decide (slotIdx.getD j 0 < O08DBankC.unitSlotsA.length ∧ O08DBankC.unitSlotsA.getD (slotIdx.getD j 0) 0 = 91 + res j)) = true := by decide
  have hm := (allRange_eq 6 56 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankC.expRowA_eq_packed (slotIdx.getD c 0) 87 91 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankC.slotVal_q87 s sz _ (res_lt_all c hc))
set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 56) :
    rowExp c = (tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) := by
  let bin0 : ℕ → ℕ := fun m => logBin m - origin
  have hdeg : (tp G B0 bin0 1 c).natDegree < n1 := by
    by_cases h0 : tp G B0 bin0 1 c = 0
    · rw [h0, Polynomial.natDegree_zero]; dsimp only [n1]; omega
    · apply (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
      rw [Polynomial.degree_lt_iff_coeff_zero]; intro i hi
      rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]
      exact count_zero_of_gt logBin atom_le_topBin (by dsimp only [n1, origin, topBin] at hi ⊢; omega)
  have hev : (tp G B0 bin0 1 c).eval (2 ^ 24) = packed 24 n1 (tp G B0 bin0 1 c).coeff :=
    Polynomial.eval_eq_sum_range' hdeg (2 ^ 24)
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 87 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]


noncomputable abbrev z1 : ℕ → ℕ := rowExp
theorem good1 (N : ℕ) : Valid G 1 N z1 := fun c hc => by rw [show z1 c = term G 1 c from eval_rowExp_eq c hc]
def loLineW_q87 : ℕ := (Nat.add (Nat.add 0xed6167e47e38c57a80003dce15ad3c70003fffffed8057207844025e80003d4b0615f242003fffffed9efcae353e4a3180003cc90b6334ae003fffffedbd6137d210260980003c48235e2026003fffffeddb855ac05ffb7480003bc85656b142003fffffedf9698d6457b6c680003b497f345966003fffffee170e4df1929d0580003acbc195bccf003fffffee347440ec8f45ee80003a4f1af417d2003fffffee519bd4f4d23a1680003a71b2fb4315003fffffee6ecc878c7e326780003ac4d623fca3003fffffee8c36bb467fc09f80003a483e854d7f003fffffeea95ae6909d1187800039ccadfa35ce003fffffeec64148166ad5d1800039521fa6a067003fffffeee2ea632ec3b4d0800038d8970aa2cd003fffffeeff56ba86a1b4ec800038872348a866003fffffef1b93ce0e79368080003954da557723003fffffef3844f66d96aa15800038db56714630003fffffef54b2a5e01b88f680003862d8f0546b003fffffef70e42382601e8f800037eb54256a41003fffffef8cd9d78463ca8d80003774ce9e9ecf003fffffefa8944955f8bb97800036ff4362aad9003fffffefc413f57b42a7118000368ab0726ead003fffffefdf59512c5edbd88000361713ae6d7a003fffffeffa64ec33ba598f800035a46b09eee3003ffffff015372bf516e53880003530f426005c003ffffff02fd02b2818065f8000362d5cb45ff7003ffffff04ae6c1156b92e4800035ba922bef37003ffffff065c413492e938d80003548b7071d8a003ffffff080687a1285d423800035794556c7f9003ffffff09b1d9f22981ce5800035d186fd29b9003ffffff0b60d82ad609c898000355f8dd79cf4003ffffff0d0bd53a48c3ac6800034ee7f62d28b003ffffff0eb349d7846ce488000347e6562d06e003ffffff10573db8355624a8000340f324125ee003ffffff11f7b7ea61ece19800033a0ef84d725003ffffff1394c002bef33dd80003339daae96c2003ffffff152e78eb224871a8000343128b95307003ffffff16d01e36845e69d800033c2702991c0003ffffff186e335d2a48c398000335510205d7a003ffffff1a08dd3ae0afc9d800032e85cb8d064003ffffff1ba020c26e6cae18000327c94695ea7003ffffff1d34061b454dc2c80003211acb120d7003ffffff1ec4942ac63bab0800031a7a6900d18003ffffff2051d1f152b50c38000313e8018b181003ffffff21dbc69a2344708800030d6378b6b37003ffffff236278fdaa4b5228000306e99bb96c5003ffffff24e5ef4c293b245800030083bba3ff9003ffffff26663271c8759f480002fa59287e734003ffffff27e3544f776a946800030a63d3925d2003ffffff296896fa9fbdea78000303f44f3f2ea003ffffff2aea91d6b62161080002fd922f70872003ffffff2c695b80afa581f80002f73d86ea86d003ffffff2de4faec57365c48000301d07754657003ffffff2f6570b3931545e80003011bbe539f7003ffffff30e6644d160fa6080002fac088e5eda003ffffff3263c4dd9911bb180002f4728d9699a003ffffff33ddff261f3e69880002ee31dcca32d003ffffff355518a8e0cc07280002e7fe8972ba2003ffffff36c9188b3355d1f80002e1d4dfbfc16003ffffff383a0472eb281cf80002dbbea6816a7003ffffff39a7e50fcaec47680002d5b20e28a71003ffffff3b12bea7453b81780002cfb2374af3d003ffffff3c7a9851d9e77c480002c9bf07aa99b003ffffff3ddf787b165fc7480002c3d86478c44003ffffff3f41653a9f071fb80002bdfe6176874003ffffff40a065020f9c5ce80002b881e93c330003ffffff41fc944f80fc80b80002c8d6252e9e2003ffffff436116abe56bc4980002c2f2525a8ff003ffffff44c29071406a24180002bd1abc42f72003ffffff46211e605afc2b180002b74f772f63d003ffffff477cc6ac0a815f780002b18d94b380e003ffffff48d58ee57dd8e4880002abdd791fbd9003ffffff4a2b7ee7db8d52f80002a636baad9c0003ffffff4b7e9adc99d077980002a09bb8e3b62003ffffff4ccee8ea1f411de800029b0c895fa3b003ffffff4e1c702bb784da280002958911cb25a003ffffff4f67355610ee577800029011f66044f003ffffff50af3ebd61cd21c800028aa5482312b003ffffff51f491d4940b61c80002854468a52e4003ffffff5337349022b58d3800027feee0f3895003ffffff54772c86df92dde800027aa4980aeb7003ffffff55b47f583080e308000283b5f43e2b7003ffffff56f5fa9605ecc3880002865e67defb1003ffffff58397f42893c0c58000281076b99f19003ffffff597a03771805ac7800027bbb830065c003ffffff5ab7e1c2c7d6e5b80002767af2294c8003ffffff5bf31fb87a09649800027142ba8bb15003ffffff5d2bc25337d0b31800026c1a95d49ce003ffffff5e61d0b714973d38000266faf77a5d9003ffffff5f954ec33cd99ef8000261e5f8ccb31003ffffff60c6424586e389a800025cdbde5b357003ffffff61f4b0ac9fa9d138000257dc35b9b5e003ffffff63209f4b4e0c04480002588913df645003ffffff644c912d61606578000264256cc1c82003ffffff657ef4c5d9ee7ab800025f171387c57003ffffff66ae80d96838d99800025a138e53d54003ffffff67db8b33acce90080002551a6cd2169003ffffff690618db192473080002502bc500c68003ffffff6a2e2f5bf8e3af5800024ebe01a08b9003ffffff6b553ef824690c6800025c8f7f721a7003ffffff6c83d691a6fc5b6800025791c65fdbc003ffffff6dafa001c1159fa80002529af9c8b6e003ffffff6ed8ef099891849 (Nat.shiftLeft 0x78fc8be8003fffffdd9d2dc2a1499e0e80006246444c9300003fffffddce56ddc994ce8e8000617414d6843e003fffffddff1114959637498000614d6670bb63003fffffde2faa8ba9b26777800061785087bce8003fffffde606b81895cc3f3800061f9af50e762003fffffde9170c33cd634e3800061284b3ba24a003fffffdec2052129c5da458000605996dfa364003fffffdef232129cd5913380005f8b89f1eba0003fffffdf21f80aa10bdb2080005ec05b4302a4003fffffdf515863cddc51b680005df649a01cfa003fffffdf805391d3e9b4a380005d83b3c5d34f003fffffdfaf090ea1b10a8c80005ddfda219f4c003fffffdfde053d8d650fe580005e48af19ce08003fffffe00d1d4341d25c3880005dc7ffc0e658003fffffe03c0cf083a2f37080005d0023143a06003fffffe06a8d0d7d57673180005c39ee8804f9003fffffe098aa101b4fbbac80005c1c4a79e8bf003fffffe0c6ab936de39a0b80005c29c9edd055003fffffe0f4ccb9420ab4c980005b6580846b41003fffffe1227f8045387a1380005aa2b3f68b5c003fffffe14fd0d4f692409a800059e1967940e2003fffffe17cc1b5e2cc124e80005a7f29081f47003fffffe1a9fa60cfa61f62800059d97d8435a5003fffffe1d6ecf21763590f8000591a1a11581f003fffffe2037a0a6a8fa8978000599195948183003fffffe23037477726685c80005915611583d7003fffffe25cccd89792e7f480005857b529a654003fffffe288f8b3a6b44c7d8000579b95abe1e2003fffffe2b4c69515f9fb27800056e6dc815f59003fffffe2e038ba91f61e5d8000579f2efcc001003fffffe30c0a1f766ba419800056e4a8720804003fffffe3377c7f980466988000562bb035d31d003fffffe362925831de98228000557442f0f8ab003fffffe38d4c8fd432796d800054c8deb95389003fffffe3b7aeaef22639e5800055806e4f924f003fffffe3e271b0f610cd1e800055447e275373003fffffe40d0861fbfe69838000558b72d32e98003fffffe437d96db1b6296f800054d57bbb497a003fffffe462444234b609c98000542103471069003fffffe48c54cf7c4ba7aa8000536e092e2090003fffffe4b60bdfa1cce8dd800052bc36afc0d5003fffffe4df6a1da908ba0c8000520c838adeaa003fffffe508707d798734098000515df4a9ce19003fffffe5311f82579f6ac4800050b0d1dacd66003fffffe55977f752832e5a800050a748c302de003fffffe581c085a21a9211800050cee473d9a3003fffffe5aa32a9b1fadd46800050fb8eca3cb3003fffffe5d2a52c18449862800050ebed9d275c003fffffe5fb25e03b61d32b8000503fe0b034db003fffffe62345dc956ab24880004f9542e63f0f003fffffe64b108a9e6352c980004eec0b957266003fffffe672869c44428acf80004e443aabb07b003fffffe699a8c563eecf2180004eda431900a5003fffffe6c10b9e5c4b204080004e6aa1e46f56003fffffe6e84a40a4bc13b480004dc3f3352305003fffffe70f2c465dcd334a80004d1ea56c7be9003fffffe735bba51fc9f23c80004dc23bd0f15c003fffffe75c93a3313b1e1780004d496ee1b2b5003fffffe783407c4335523280004ca5373dfccc003fffffe7a993237ef215e780004c025b3a59aa003fffffe7cf945c99f1a42c80004b60d5062726003fffffe7f544d3577554ec80004ac0a79143e5003fffffe81aa5327b512e4980004a21ca634d90003fffffe83fb6224fea88ef800049843d697322003fffffe864784b94d9df8a800048e7fe0041d2003fffffe888ec4d35a7af6c8000484d094c07cb003fffffe8ad12ddd43cef5c800047b35f873f05003fffffe8d0eca3303a727b8000471afb1a6fd0003fffffe8f47a2a374988e680004683d66df9f7003fffffe917bc210d989094800045ed8ce91328003fffffe93ab30d99fceb83800045594d4cf68a003fffffe95d5fd6d6b9943f8000461e4fc7dd44003fffffe98068a111bbd4bd800045a30e3e8b8a003fffffe9a33f704c7d040c8000450f152c0cb3003fffffe9c5c706b62f0ffc8000447c58209409003fffffe9e80535498463f48000445e8acd3c9b003fffffea0a2b343f4ef6fe800044cb246d98ca003fffffea2c99e6a65893ee8000443903cc881f003fffffea4eb673317ccedb80004505e67664ae003fffffea713404f6e97fea80004486dfa302bf003fffffea937bb9272b7bbf800043f5614b028e003fffffeab5766bcae55a438000436513f0a543003fffffead7290a59956ae1800042ed07f2e78c003fffffeaf89ad1f48579dc800043b8971abc1b003fffffeb1a7c2ed361a24080004328dc08e575003fffffeb3c10a74f974e2780004367eb357a3e003fffffeb5dbb23c0bdfb278000437baff88930003fffffeb7f81ed4a676f23800042ec20230a15003fffffeba0f825549edc678000425e8400a72a003fffffebc2278a87dc74cb800041d1b2e8296a003fffffebe310700ed3e888800041d35f64740e003fffffec03f1142989877780004229e5ea0108003fffffec250edf922553da8000419ddc08a0c2003fffffec45ddea9026cae280004112ad6e612b003fffffec66674e5e86f17f80004088a7c57fa7003fffffec86abae840081e280003fff66b02d83003fffffeca6ab886d1179fe80003f780530de35003fffffecc667aadfbbd6f980003ef1636e7a0c003fffffece5e0672e88949e80003e6bde43c7e2003fffffed051660ccf2813e80003de77057c566003fffffed240a242c31ac1f80003d641a56e158003fffffed42bc3c846b939e80003d68311090b3003fffff 16384)) (Nat.shiftLeft 0x800088f68df3cae3003fffffc8eb167881ce1e3880008921f3bb73ee003fffffc92f9f8b77994376800088549f06fe5d003fffffc973d95601fd18868000876bcc1dab59003fffffc9b783608ff766598000878fbcd7b2b1003fffffc9fb570ab28ef8a1800086acaf7ed055003fffffca3ea0ee0a394d38800086ce196e89e4003fffffca82145d477b5edf800086ede043eec8003fffffcac57d7b62d82af58000860daf2564b6003fffffcb0891102a93b71b8000861d8e830e89003fffffcb4b9089875b7dfe8000854f9f39a6cc003fffffcb8e475d4d42ccea80008544231d699e003fffffcbd0d7d71ac4dfe080008496d2c46434003fffffcc1334ad223ed1fd80008379826e56dd003fffffcc54f165a1d21ab4800083b79189328e003fffffcc96c306ce98c56f800082c60b1e66db003fffffccd82f2b3a490b1e800082c80ad90fa7003fffffcd198252a4c138918000828005383a78003fffffcd5ac29606826e158000835212153b5d003fffffcd9c69af8ab86f1a800082ea8ef1973c003fffffcdddf0c06071c004800081d202fb1945003fffffce1ed9f8a260f645800080baeb6a1b60003fffffce5f375f3bde3a33800080d8cff50aac003fffffce9f952683652be8800080142e20983e003fffffcedfad626f5a9a4780007fbef0e68d9e003fffffcf1f7b4427b37f0880007f71167c1eff003fffffcf5f453af1f5e7be80007e5f458d6908003fffffcf9e74cfb4457a6e80007d4fc0acb7af003fffffcfdd1cc2c869436080007c42a4598b0a003fffffd01b3e0cdef2ebf580007b377ef5d5ad003fffffd058d9c63f342b3180007ba31870178d003fffffd096a6f2eb244b2d80007b2858bfa05b003fffffd0d42da348eadc8a80007be6c228b6e1003fffffd112202e7caa42e480007b9834ac5bdb003fffffd14ffd27b44b721f80007bd9fe6505b1003fffffd18ddec8e22b990280007b06af52632b003fffffd1cb6cdb208d3627800079feb520d7a7003fffffd2086c39ea484915800078f81e0de616003fffffd244e8782d9bd809800077f556800e29003fffffd280e364bcb5f6d3800076f3e8ce4a5a003fffffd2bc5d5bdfe5435380007748fe4f1574003fffffd2f7f81b3a9a6f548000767588c2c369003fffffd3333bf04386eef38000757763e96481003fffffd36df7a64b844dc28000747b606279e0003fffffd3a8355b2e8bbca48000742a2575b4da003fffffd3e23a7c892771d8800074d4600193a5003fffffd41ca3f46797f3e28000748e32cac97a003fffffd456faf171dca921800074a040d56e1f003fffffd4913abfca7fab7d8000741a4cb0051b003fffffd4cb576967ec5e76800073217991d8f8003fffffd504e82c7df59f68800073826627c391003fffffd53e9ff714c5ef568000741e8575a8b0003fffffd578b1cfa64cc6be80007339143aa2c4003fffffd5b252edefc100d080007256daab3962003fffffd5eb7a1c1faebbfb800072cc92f385bf003fffffd624e57911452a8a800071d6c94d4e44003fffffd65dd1320ca5967880007109683b56af003fffffd6964e27682c1c6c8000716fd5710cf0003fffffd6cf0e84325f878e8000707d0f1242d0003fffffd7074d5f0a23fc7480006fa9697b3bfb003fffffd73f1becb6dbefd48000701b939853ce003fffffd777309fc31af45280006f2bae87ea1a003fffffd7aec6cf4894c55480006e3e8aa38650003fffffd7e5e645661c0d5880006d52c5f41dd1003fffffd81c8fa649b2d7b380006c68b41e1d70003fffffd852c40fe662b17f80006cd02e7936a3003fffffd88921e4c857b45380006d4b886c9a4b003fffffd8bfc339d5dfd69e80006ca9b88673af003fffffd8f624bcd15812ff80006bc0d01d8cb6003fffffd92c05552abda99480006bae09964549003fffffd961cd9487259da680006b7201c58e1f003fffffd9979537a941144780006b0ccf09dcf9003fffffd9cd0d257cded16680006b75bfe52424003fffffda02c93bb1068d5480006bbb3d15098c003fffffda38b3fb320e153880006ad5a5fa0eb4003fffffda6e1ee9657b3f7e80006b5861fd1f1b003fffffdaa3c511e28f2e9180006a88d22a195e003fffffdad90e627690cb12800069a4a8a01014003fffffdb0de0ef3ed81fa9800068c3b20f5840003fffffdb4242ebdcb8243a800067e3f93ae008003fffffdb7634ff3fbc3698800067059112f1bd003fffffdba9b7f51b3bb4068000662a0b1bec54003fffffdbdccd1568a6632d8000669752df1f43003fffffdc100db2ff368829800065efec374893003fffffdc430fea466aee4680006516e73d2da4003fffffdc759b8c83a316da8000643f0fd3a1c0003fffffdca7bb1db41b684c800063690067d512003fffffdcd96f9a5fa7692480006294b7f973b2003fffffdd0aba0ddd013a2a800061c191885bfd003fffffdd3b9b0d42d780c78000617b642bf9c3003fffffdd6c4b9d7b20390e800061b5 32768))
def hiLineW_q87 : ℕ := (Nat.add (Nat.add 0xed6710b08600f58680003dc2d45ba937003fffffed861667de2059f180003d3fcccf631d003fffffeda4b69b7189bb7b80003cbdda34c64c003fffffedc315d681e3cd1580003c3cfa3c6507003fffffede134a0f2906dc280003bbd291f73e8003fffffedff13846cd3088380003b3e6c4de9f1003fffffee1cb3052379a97880003ac0b6d6ffe8003fffffee3a13abed1adc8380003a4406b9b63b003fffffee5735fc3f9deb6480003a6b8108b873003fffffee7445a97a19603480003ab9edd617d6003fffffee91c8a5a10f37f480003a3d5e642f8c003fffffeeaee79db62bb0a0800039c1d6449732003fffffeecbc8d289d830d3800039475601b92b003fffffeee86cc525a6ffc8800038cdd5c66959003fffffef04d3f70c5e3c0a800038818310997f003fffffef210445535d2f7b8000394a27c906d6003fffffef3dba2506977307800038d0b2203724003fffffef5a22c62e05047b8000385837484518003fffffef764f294da79253800037e0c0adc1a2003fffffef923fd084a49e1a8000376a43a79209003fffffefadf5389fefa950800036f4c0ecfa63003fffffefc96fdec2beef6d8000368036725a42003fffffefe4b03f138e6fe58000360ca2313497003fffffefffb6d4b15821388000359a0235cb36003ffffff01a8419bae305568000352872ee9cfd003ffffff03518966c9fcb8b8000362308c9faae003ffffff0502bf6b52a147f800035b046c9865a003ffffff06b045dca9a0c0a8000353e7a104ae8003ffffff085a3ddec7f488580003573cb976e9f003ffffff0a036ced188b12f800035c75f1abda3003ffffff0bb41530f0af4138000355568d26142003ffffff0d5ec4a568a5078800034e468e83d31003ffffff0f05ec1141033908000347451d3a412003ffffff10a992bb9876191800034052d2473f5003ffffff1249c03756103db80003396ed61c14a003ffffff13e67bac9b6acf580003335010ff100003ffffff157fd95e3817bc1800034273bd4e129003ffffff1721643b3fb64ac800033b8d5394ad5003ffffff18bf2f0264c35a08000334b34ccaa06003ffffff1a598c1c82da1b7800032de9011fcef003ffffff1bf0849299a250b80003272cadcf17d003ffffff1d841ed63caca2380003207ebfc67eb003ffffff1f14621a72a7d788000319deeb3b620003ffffff20a1556bbce260280003134d12f44ad003ffffff222affdfc1f2791800030cc91959162003ffffff23b168373fbbba7800030653b98310d003ffffff253495d5c12866880002ffea1e3ed6d003ffffff26b48e33cd90df280002fa115028697003ffffff2831617a5da042c8000309cbec98a01003ffffff29b68320e60e61f80003035c9b46bee003ffffff2b38352873037d980002fcfb0d91d67003ffffff2cb6b6608d1394380002f6a6f65deed003ffffff2e320d9be7cd744800030185faaac3d003ffffff2fb0f88733ef7018000300868a465f0003ffffff31330a09a80135f80002fa2b89107df003ffffff32b0237696c5da080002f3de1dc7d07003ffffff342a163cca9ab9480002ed9dfeb52e9003ffffff35a0e8d4879488a80002e76ae15c852003ffffff3714a1ed1285c3080002e14621cb9d8003ffffff3885489c659497180002db2c22e45db003ffffff39f2e1b8ee0575580002d5201d40fb0003ffffff3b5d755796975c880002cf20d9f66f6003ffffff3cc509361af2adc80002c92e3df2cae003ffffff3e29a3d5a1e04bb80002c3482e67189003ffffff3f8b4b4ef25ec7b80002bd6e634f3fb003ffffff40ea05db783d9c180002b84250b6654003ffffff4245e4b1e1f1e1c80002c84789fede0003ffffff43aa50678469cdb80002c263ef68093003ffffff450b85d2390dd6780002bc8cee30218003ffffff4669cfb4a86b26480002b6c23e058e6003ffffff47c534206a9c9d480002b1049cef715003ffffff491db9cac30231380002ab5169e345a003ffffff4a736552dfc7dd580002a5aae58a7af003ffffff4bc63dfcfaca24f80002a01079a4ec9003ffffff4d164980c24f1fb800029a81e00e244003ffffff4e638d99bedc9058000294feff46b1d003ffffff4fae103b635d7fe800028f8767f0b14003ffffff50f5d71ee31c7a1800028a1baaf76a0003ffffff523ae81f7de4c858000284bb6260988003ffffff537d48f51b411cc800027f66719ec92003ffffff54bcff4b3036747800027a1cc15bc1c003ffffff55fa10abaa7d50680002837919ac90d003ffffff57397bf6017ec7f8000285d79fe2ec1003ffffff587eb086ab51c3d800028080df259e1003ffffff59bef40ff3ada9a800027b358eb58cc003ffffff5afc91ea027b93a8000275f53a5148a003ffffff5c378f93bf445398000270c0e6a4c61003ffffff5d6ff30be482396800026b960f5361a003ffffff5ea5c0b4006cde5800026676ae5edc1003ffffff5fd8ff03f0b1bf480002616248de1eb003ffffff6109b31a88d31da800025c586be26e0003ffffff6237e23c89ca2958000257595e31cf4003ffffff636391d128378f680002585130d7bc2003ffffff648dc6c10d62cda8000263a3a87aa54003ffffff65c18c201765d80800025e95e7efe8b003ffffff66f0d9fd6b0c282800025992a1740ad003ffffff681da631c5ef3fd80002549a1a6d8f3003ffffff6947f61bb51e1dc800024fac0edafbd003ffffff6a6fcef9d707a2c800024e8911f488a003ffffff6b95af682d45614800025c107fd8c6b003ffffff6cc51d9c98637da800025713619f978003ffffff6df0aa28b883c5780002532d157b166003ffffff6f19c15af4f0180 (Nat.shiftLeft 0x13cf96ab003fffffdda54ba36ccf82fb8000623648b4efe8003fffffddd671f72526acb480006164d34327a3003fffffde0724e48fcacc4a8000614279bbd8e5003fffffde37a30ad768fed28000616e1ef77699003fffffde686e56d988bcfb800061e9ec558528003fffffde9972a1ff74046e800061193efea3bd003fffffdec9ffc5554b976e80006049e9b4930a003fffffdefa25246143e19b80005f7cbd26d4a8003fffffdf29e4047f86d2db80005eb0c9acdbcb003fffffdf593ccac24700bb80005de6c31cc37e003fffffdf8830abf4ec903a80005d792d63a6f4003fffffdfb6d3f69a8f928180005dd0738265ab003fffffdfe5d61dc294597880005e3ee9d6a977003fffffe014e04504898d1580005db8b91029de003fffffe043d19c2da35f3d80005cf0e7939e9f003fffffe0724a8bdf61f0d180005c2abe43cadf003fffffe0a06065dbec3e0880005c120dd26cc9003fffffe0ce463cec16a54980005c1ab4335af1003fffffe0fc7711fc47c4e880005b565d5518ac003fffffe12a22bed01b361880005a93b50b99bb003fffffe1576d12f701c300800059d2a2f29e37003fffffe18456dd0b83087780005a752fa5bd66003fffffe1b18847867f23fe800059caa4db7b59003fffffe1de7654fccbfc0c8000590b52c6d7df003fffffe20afc75741b55ab800059887c57c1a0003fffffe237ab927e23ef9980005906b4d2bf0f003fffffe26443a5aab85f34800058490ecc992d003fffffe29068a2ac5bf0548000578d00d40bd8003fffffe2bc2f97acf8b39a800056ddf7c31281003fffffe2e79a95cfb3cc2280005790afac59ec003fffffe31367ad6b892157800056d63ab6719a003fffffe33ed33df3109f828000561d4e46bd29003fffffe369e2574b3dcfa880005565e72770c2003fffffe39495bc1d06b6e8800054c024b3dc6b003fffffe3bef04bcd41a9db8000557234108edd003fffffe3e9afa28d294c068000553b2fd71997003fffffe4142cfa64b0f89b8000557d5457be96003fffffe43f0c461224c4bb800054c7637868e2003fffffe469706751b8066780005412f712d203003fffffe4937a52d6ccf8d7800053600914feb5003fffffe4bd2ac500c6ef27800052aeb6666b14003fffffe4e6828fa96b16d7800051fe9bc21839003fffffe50f8236800e5a488000515013416c78003fffffe5382aac69f5f53a800050a30288e9b6003fffffe5607c979f0f44608000509e68887d65003fffffe588a7a86339372b800050c12be2e7a3003fffffe5b12c8d72e5b2af800050f2c5449108003fffffe5d981eff9ebc29b800050de519b2b9e003fffffe602150efdce71e78000503250f76ad9003fffffe62a2e9fedb38a4d80004f87b9dbe50b003fffffe651f2e474abb1aa80004ede8f043f01003fffffe679629417513b4c80004e36ca895b57003fffffe6a07e5f2f4e708680004ed1bb8e3c24003fffffe6c7d4c8158d702880004e5d48ed731e003fffffe6ef156d8559ccf880004db6a6d3ccac003fffffe715f12718e03bc180004d1165a1e751003fffffe73c7a3dc7fd939580004db9e907171d003fffffe7634813efee3a8e80004d3c4c4efee5003fffffe789f4d2b87bfaa380004c981b9406be003fffffe7b041434f3739b780004bf5467a3766003fffffe7d63c49f1ece82380004b53cd06130c003fffffe7fbe69307753fae80004ab3a6ab73dd003fffffe82140c8179644b380004a14d63fae5a003fffffe8464b941bf381ce80004977562bc5ca003fffffe86b079f47a7c6fd800048db239e02c6003fffffe88f759057915988800048403bdd5e8c003fffffe8b3960b50aee5fb800047a6994f2fea003fffffe8d769b43056d1ed8000470e3c19ffac003fffffe8faf12f1c81f57080004677247b4c2e003fffffe91e2d1d6f6cf3c0800045e171f39793003fffffe9411e318e0fdcbe8000454cafbac9a9003fffffe963c4d18eaf874b80004616942137d8003fffffe986c6548abe41f98000459689064b6c003fffffe9a99ab7231e27b4800045029d1ef87d003fffffe9cc1c5f6cdf5a7a8000446fe78d5b58003fffffe9ee54ac2aacaf8d80004456fd01af56003fffffea105ecfe1553863800044becc4ef657003fffffea32dfc96f724af38000442cb8e9f373003fffffea54f67e1b7cb4ab800044fe6a282c65003fffffea776df74cf126c98000447aad594273003fffffea99b25925d25fdc800043e936a76caf003fffffeabba74bf355a13680004358f69a36a0003fffffeadd541df5b8df9c800042e62ccd9bac003fffffeafebcc4e8ae650a800043ac8cd4e768003fffffeb209dfdb7b05de28000431cd962c872003fffffeb422cc1dd0ac4ab80004360c8f5df69003fffffeb63b812a52cdd968000436fcc051f2f003fffffeb8594e6aa969b3b800042e0cc5674b8003fffffeba705a2030739b180004252b5384932003fffffebc82f3f1a9a606e800041c5ebea076e003fffffebe91288eb0dd0be800041cc703395cc003fffffec09d4c4bb3782d28000421e9bd8944e003fffffec2b0823c8a6c6fe8000419235f33561003fffffec4bd1855a502d648000410714f25395003fffffec6c5562512242e98000407d17327512003fffffec8c943fb7820db080003ff45f9ab870003fffffecac8ec07a4761af80003f6c846658a2003fffffeccc4541fc2a70ee80003ee5ea9bc392003fffffecebb8887445bd2480003e606d5d9870003fffffed0ae90f9d9c861080003ddc0d40d96b003fffffed29d7660c6e594580003d58c503ef3b003fffffed4884163d5ff04380003d61af5d1f23003fffff 16384)) (Nat.shiftLeft 0x800088e1f546b5cd003fffffc8f60273a1155b7e8000891186a16ae5003fffffc93a750b46d6e06a8000883f2cbb8b66003fffffc97eab029c40c13c8000875b8145df26003fffffc9c24802f75af6148000877a71331952003fffffca06174cb59a4a818000869c8aa5c6f7003fffffca4953b714629d28800086b8eee549a2003fffffca8cc352ab1400e2800086ddd9db6868003fffffcad020cdb14712ec800085f8a614d0ec003fffffcb132ed9f80d96b38000860ed81034df003fffffcb5621ddc33ec1458000853c2829f247003fffffcb98d47b9ac9650380008535e78363b2003fffffcbdb55b7109c6ef88000848213101fa0003fffffcc1db06a2699a0a180008364a178828a003fffffcc5f63845a316763800083a8001fd063003fffffcca12b8de893d650800082b29d90f8db003fffffcce290f5590c52ae800082ba122ae0c2003fffffcd23d5819822e8b480008270a7e17b17003fffffcd650c7b201d4b0d80008342cc2ac112003fffffcda6a8497a49abb0800082d79f389828003fffffcde833b28b03fcf7800081bdcdc5dac4003fffffce29131f13fa6882800080a6c2d074d9003fffffce69673be314fd52800080cb174c6dae003fffffcea9b884988d213c8000800028eda818003fffffcee9cce08596e9fa80007fb11d49b041003fffffcf298557249334df80007f5d2f292d3a003fffffcf695487a7c3aed680007e4b70ff3f56003fffffcfa87af6d01a60ce80007d3bf938fbdd003fffffcfe719a9fb54edc680007c2eb4d48569003fffffd02531c076c28c0380007b23d1f76e6d003fffffd062c45cf1409c1580007b9465cf9f4c003fffffd0a089ea8e1a9f6a80007b19dc2d74aa003fffffd0ddfd9616f60c0e80007bd959456e71003fffffd11be7361ad1eb4580007b84cf15ad7a003fffffd159ca6ab6941e7780007bccfdf3eaf3003fffffd197a17b708a953a80007af36e999d5b003fffffd1d52a7c7586912d800079eb81f2a778003fffffd21220eca81c57f6800078e629d92c3c003fffffd24e94aef5854834800077e23ed951f8003fffffd28a864a94e353be800076e0df06d753003fffffd2c5f764edad91498000773c517242ad003fffffd301881a299efd65800076629ee816e0003fffffd33cc6a2efe5b0c7800075648dda31c6003fffffd3777991e9fcfa30800074689860fae1003fffffd3b1ae84bd30d2118000741c6d2f1346003fffffd3eb9bbdec5b8ca8800074c7750cd218003fffffd425ff5d065ff26f8000747b9d842145003fffffd4605e99c429c86980007492c1675e08003fffffd49a8bf66763664980007407d809eece003fffffd4d4ac1df2053ffb8000730f135208bb003fffffd50e344a8198bc3b800073751008b310003fffffd547e2f85336c38f800074111e04c619003fffffd581effc1fb6075a80007327c269c66f003fffffd5bb8a69e14640f18000724a99eb98dc003fffffd5f4a7cc67939ef7800072bb5bbe0a80003fffffd62e0e3e8214afcc800071c5a4c9a51d003fffffd666f18dad26b17a800070fd4ca898a8003fffffd69f6346431c52fd8000715eca445857003fffffd6d82065a5f7fabb8000706c0b308ac7003fffffd71056e7c516c96380006f9d732a45a7003fffffd7481ab40d7cd6098000700ae05b09fb003fffffd7802be6c74d492880006f1b11ec023f003fffffd7b7b9e1af4eb79780006e2cecafc89c003fffffd7eed0c93feff56c80006d410526bd27003fffffd82571ebc1d7928280006c57347e25bf003fffffd85b9e1c8673da0480006cc3b99d358e003fffffd891f14104faf79d80006d3f260f4fb7003fffffd8c88a69c11869f880006c9868de0dd7003fffffd8feeaf38fe2a07880006bb05680efad003fffffd934c3b3157f0cf780006ba2dbae9d77003fffffd96a733fc393e32980006b60d8c9628d003fffffd9a04596a4f458b480006b00b186b208003fffffd9d5a790b6e59ec280006b69aefca759003fffffda0b63950963f31a80006bab0c75b567003fffffda41512d4b896ce980006ac4bd72f29c003fffffda76b4018275397680006b4c6227f8a6003fffffdaac53602c1ee0c480006a7807292514003fffffdae195f2cbf0cc8d80006994dbf3853b003fffffdb1660f161f9ac2e800068b306a590e6003fffffdb4abadfbdaeed9b800067d352262a14003fffffdb7ea517449da878800066f5b7987f40003fffffdbb22080123027398000661983f16089003fffffdbe52db213ceb3318000668bd0567664003fffffdc186304b8ce1373800065e067f887e3003fffffdc4b6397909de6898000650688a56a43003fffffdc7de7445c491f778000642ebbad778f003fffffdcafff2b10fcfc5180006358bc73d6f9003fffffdce1ac10fc51ab05800062848443af0a003fffffdd12eed9a924d731800061b2533a154e003fffffdd43c8886a08181d800061703a80f1d2003fffffdd745fd491f36c04800061ab 32768))
def lastLoV_q87 : ℕ := 77371248471963176109987775
def lastHiV_q87 : ℕ := 77371248475208712944983104

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 29 28 50 7 56 O08DExternalRegs.reg29 lastLoV_q87 lastHiV_q87 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 29 28 50 7 56 O08DExternalRegs.reg29 loLineW_q87 hiLineW_q87 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 29 28 50 7 56 O08DExternalRegs.reg29 loLineW_q87 hiLineW_q87 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 29 28 50 7 56 O08DExternalRegs.reg29 loLineW_q87 hiLineW_q87 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 29 28 50 7 56 O08DExternalRegs.reg29 loLineW_q87 hiLineW_q87 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 29 28 50 7 56 O08DExternalRegs.reg29 loLineW_q87 hiLineW_q87 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q87 : LinSpec 87 50 7 loLineW_q87 hiLineW_q87 lastLoV_q87 lastHiV_q87 (fun k => ((allNonzeroDivs B0 (nodeX k)).erase 29).card) (fun k => sumLogDivs ((allNonzeroDivs B0 (nodeX k)).erase 29)) (fun k => (centerOf ((O08DLong.divs B0 (nodeX k)).erase 29) B0 (nodeX k)).lo) (fun k => (centerOf ((O08DLong.divs B0 (nodeX k)).erase 29) B0 (nodeX k)).hi) :=
  linSpecS (q := 87) (qMulV := 29) (cMulV := 28) (E := 50) (E0 := 7) (phi := 56)
    (regW := O08DExternalRegs.reg29) (loLineW := loLineW_q87) (hiLineW := hiLineW_q87) (lastLoV := lastLoV_q87) (lastHiV := lastHiV_q87)
    (nzF := fun k => ((allNonzeroDivs B0 (nodeX k)).erase 29).card) (slF := fun k => sumLogDivs ((allNonzeroDivs B0 (nodeX k)).erase 29)) (ceLoF := fun k => (centerOf ((O08DLong.divs B0 (nodeX k)).erase 29) B0 (nodeX k)).lo) (ceHiF := fun k => (centerOf ((O08DLong.divs B0 (nodeX k)).erase 29) B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.centerPrime_use (q := 29) (by decide) (by decide) (by omega) (by omega : nodeX i / B0 ≤ 560), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (O08DExternalRegs.reg29_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.centerPrime_use (q := 29) (by decide) (by decide) (by omega) (by omega : nodeX i / B0 ≤ 560), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (O08DExternalRegs.reg29_spec hd1 hd2),
     by rw [← O08DRegisters.nzPrime_use (q := 29) (by decide) (by decide) (by omega) (by omega : nodeX i / B0 ≤ 560)]; exact (O08DExternalRegs.reg29_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNzPrime_use (q := 29) (by decide) (by decide) (by omega) (by omega : nodeX i / B0 ≤ 560)]; exact (O08DExternalRegs.reg29_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok
def halfPlan : O08DHalf.Plan where
  r := 14
  d := 4
  base := fun c => (c % 14) % 7 + 7*((c/14) % 2)
  ext := fun c => (c % 14)/7 + 2*((c/14)/2)
  div := cdivRect 7 2
  carry := fun i p => (if i % 7 < p % 7 then 1 else 0)+2*(if i/7<p/7 then 1 else 0)
  rp := by decide
  dp := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfSmall : O08DHalf.SmallSpec G halfPlan where
  sz := rfl
  bl := by
    have h : ∀ x : Fin 56, halfPlan.base x < 14 := by decide +kernel
    intro x hx; exact h ⟨x,hx⟩
  dl := by
    have h : ∀ x y : Fin 14, halfPlan.div x y < 14 := by decide +kernel
    intro x hx y hy; exact h ⟨x,hx⟩ ⟨y,hy⟩
  uniq := by
    have h : ∀ i j p : Fin 14, halfPlan.div i p=halfPlan.div j p → (i:ℕ)=(j:ℕ) := by decide +kernel
    intro i hi j hj p hp;exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨p,hp⟩
  act := by
    have h : ∀ x y : Fin 56, halfPlan.div (halfPlan.base (gopRect 14 4 x y)) (halfPlan.base x)=halfPlan.base y := by decide +kernel
    intro x hx y hy;exact h ⟨x,hx⟩ ⟨y,hy⟩
  phase := by
    have h : ∀ u : Fin 4, ∀ x y : Fin 56, O08DHalf.chi u (halfPlan.carry (halfPlan.base (gopRect 14 4 x y)) (halfPlan.base x)) * O08DHalf.chi u (halfPlan.ext x) * O08DHalf.chi u (halfPlan.ext y) = O08DHalf.chi u (halfPlan.ext (gopRect 14 4 x y)) := by decide +kernel
    intro u hu x hx y hy;exact h ⟨u,hu⟩ ⟨x,hx⟩ ⟨y,hy⟩
  ortho := by
    have h : ∀ c x : Fin 56, O08DHalf.sumI (fun u => if halfPlan.base c=halfPlan.base x then O08DHalf.chi u (halfPlan.ext c)*O08DHalf.chi u (halfPlan.ext x) else 0) 4 = if (c:ℕ)=(x:ℕ) then (4:ℤ) else 0 := by decide +kernel
    intro c hc x hx;exact h ⟨c,hc⟩ ⟨x,hx⟩
theorem halfSpec : O08DHalf.Spec G halfPlan := O08DHalf.expand halfSmall
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfTwist : O08DHalf.Twist halfPlan where
  inv := by
    have h : ∀ i p : Fin 14, halfPlan.div i (halfPlan.div i p)=(p:ℕ) := by decide +kernel
    intro i hi p hp;exact h ⟨i,hi⟩ ⟨p,hp⟩
  sym := by
    have h : ∀ i p : Fin 14, halfPlan.carry i (halfPlan.div i p)=halfPlan.carry i p := by decide +kernel
    intro i hi p hp;exact h ⟨i,hi⟩ ⟨p,hp⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c0 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 0 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 0 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c1 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 1 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 1 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c2 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 2 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 2 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c3 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 3 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 3 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c4 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 4 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 4 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c5 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 5 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 5 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c6 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 6 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 6 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c7 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 7 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 7 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c8 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 8 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 8 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c9 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 9 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 9 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c10 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 10 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 10 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c11 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 11 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 11 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c12 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 12 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 12 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c13 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 13 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 13 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c14 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 14 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 14 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c15 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 15 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 15 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c16 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 16 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 16 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c17 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 17 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 17 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c18 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 18 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 18 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c19 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 19 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 19 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c20 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 20 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 20 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c21 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 21 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 21 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c22 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 22 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 22 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c23 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 23 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 23 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c24 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 24 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 24 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c25 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 25 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 25 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c26 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 26 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 26 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c27 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 27 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 27 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c28 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 28 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 28 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c29 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 29 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 29 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c30 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 30 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 30 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c31 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 31 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 31 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c32 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 32 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 32 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c33 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 33 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 33 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c34 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 34 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 34 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c35 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 35 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 35 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c36 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 36 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 36 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c37 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 37 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 37 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c38 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 38 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 38 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c39 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 39 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 39 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c40 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 40 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 40 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c41 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 41 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 41 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c42 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 42 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 42 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c43 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 43 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 43 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c44 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 44 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 44 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c45 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 45 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 45 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c46 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 46 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 46 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c47 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 47 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 47 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c48 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 48 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 48 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c49 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 49 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 49 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c50 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 50 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 50 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c51 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 51 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 51 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c52 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 52 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 52 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c53 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 53 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 53 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c54 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 54 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 54 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c55 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 55 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 55 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
noncomputable def y1 : ℕ → ℕ
  | 0 => p1c0.1
  | 1 => p1c1.1
  | 2 => p1c2.1
  | 3 => p1c3.1
  | 4 => p1c4.1
  | 5 => p1c5.1
  | 6 => p1c6.1
  | 7 => p1c7.1
  | 8 => p1c8.1
  | 9 => p1c9.1
  | 10 => p1c10.1
  | 11 => p1c11.1
  | 12 => p1c12.1
  | 13 => p1c13.1
  | 14 => p1c14.1
  | 15 => p1c15.1
  | 16 => p1c16.1
  | 17 => p1c17.1
  | 18 => p1c18.1
  | 19 => p1c19.1
  | 20 => p1c20.1
  | 21 => p1c21.1
  | 22 => p1c22.1
  | 23 => p1c23.1
  | 24 => p1c24.1
  | 25 => p1c25.1
  | 26 => p1c26.1
  | 27 => p1c27.1
  | 28 => p1c28.1
  | 29 => p1c29.1
  | 30 => p1c30.1
  | 31 => p1c31.1
  | 32 => p1c32.1
  | 33 => p1c33.1
  | 34 => p1c34.1
  | 35 => p1c35.1
  | 36 => p1c36.1
  | 37 => p1c37.1
  | 38 => p1c38.1
  | 39 => p1c39.1
  | 40 => p1c40.1
  | 41 => p1c41.1
  | 42 => p1c42.1
  | 43 => p1c43.1
  | 44 => p1c44.1
  | 45 => p1c45.1
  | 46 => p1c46.1
  | 47 => p1c47.1
  | 48 => p1c48.1
  | 49 => p1c49.1
  | 50 => p1c50.1
  | 51 => p1c51.1
  | 52 => p1c52.1
  | 53 => p1c53.1
  | 54 => p1c54.1
  | 55 => p1c55.1
  | _ => 0
theorem halfGood1 : O08DHalf.Good G halfPlan 1 (lenBits 2) y1 := by
  apply O08DHalf.initial halfSpec z1 y1 (fun c hc => eval_rowExp_eq c hc)
  change ∀ c < 56, y1 c = O08DHalf.start halfPlan (lenBits 2) z1 c
  exact fun j hj => match j, hj with
  | 0, _ => p1c0.2
  | 1, _ => p1c1.2
  | 2, _ => p1c2.2
  | 3, _ => p1c3.2
  | 4, _ => p1c4.2
  | 5, _ => p1c5.2
  | 6, _ => p1c6.2
  | 7, _ => p1c7.2
  | 8, _ => p1c8.2
  | 9, _ => p1c9.2
  | 10, _ => p1c10.2
  | 11, _ => p1c11.2
  | 12, _ => p1c12.2
  | 13, _ => p1c13.2
  | 14, _ => p1c14.2
  | 15, _ => p1c15.2
  | 16, _ => p1c16.2
  | 17, _ => p1c17.2
  | 18, _ => p1c18.2
  | 19, _ => p1c19.2
  | 20, _ => p1c20.2
  | 21, _ => p1c21.2
  | 22, _ => p1c22.2
  | 23, _ => p1c23.2
  | 24, _ => p1c24.2
  | 25, _ => p1c25.2
  | 26, _ => p1c26.2
  | 27, _ => p1c27.2
  | 28, _ => p1c28.2
  | 29, _ => p1c29.2
  | 30, _ => p1c30.2
  | 31, _ => p1c31.2
  | 32, _ => p1c32.2
  | 33, _ => p1c33.2
  | 34, _ => p1c34.2
  | 35, _ => p1c35.2
  | 36, _ => p1c36.2
  | 37, _ => p1c37.2
  | 38, _ => p1c38.2
  | 39, _ => p1c39.2
  | 40, _ => p1c40.2
  | 41, _ => p1c41.2
  | 42, _ => p1c42.2
  | 43, _ => p1c43.2
  | 44, _ => p1c44.2
  | 45, _ => p1c45.2
  | 46, _ => p1c46.2
  | 47, _ => p1c47.2
  | 48, _ => p1c48.2
  | 49, _ => p1c49.2
  | 50, _ => p1c50.2
  | 51, _ => p1c51.2
  | 52, _ => p1c52.2
  | 53, _ => p1c53.2
  | 54, _ => p1c54.2
  | 55, _ => p1c55.2
  | _ + 56, h => absurd h (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c0 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 0 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 0 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c1 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 1 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 1 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c2 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 2 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 2 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c3 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 3 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 3 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c4 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 4 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 4 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c5 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 5 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 5 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c6 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 6 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 6 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c7 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 7 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 7 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c8 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 8 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 8 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c9 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 9 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 9 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c10 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 10 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 10 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c11 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 11 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 11 := (by conv => rhs; whnf); ?_⟩
  decide +kernel

end
end O08DMod87.Q87
