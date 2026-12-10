import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Product
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankB
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.External
namespace O08DMod93.Q93
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
def res (i : ℕ) := ([1, 2, 4, 8, 16, 32, 64, 35, 70, 47, 26, 52, 11, 22, 44, 88, 83, 73, 53, 13, 25, 50, 7, 14, 28, 56, 19, 38, 76, 59, 92, 91, 89, 85, 77, 61, 29, 58, 23, 46, 67, 41, 82, 71, 49, 5, 10, 20, 40, 80, 68, 43, 86, 79, 65, 37, 74, 55, 17, 34] : List ℕ).getD i 0
def dl (i : ℕ) := ([0, 0, 1, 0, 2, 45, 0, 22, 3, 0, 46, 12, 0, 19, 23, 0, 4, 58, 0, 26, 47, 0, 13, 38, 0, 20, 10, 0, 24, 36, 0, 0, 5, 0, 59, 7, 0, 55, 27, 0, 48, 41, 0, 51, 14, 0, 39, 9, 0, 44, 21, 0, 11, 18, 0, 57, 25, 0, 37, 29, 0, 35, 0, 0, 6, 54, 0, 40, 50, 0, 8, 43, 0, 17, 56, 0, 28, 34, 0, 53, 49, 0, 42, 16, 0, 33, 52, 0, 15, 32, 0, 31, 30] : List ℕ).getD i 0
def G : GroupSpec 93 :=
  mkGroupSpec 60 res dl (gopRect 10 6) (cdivRect 10 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

def layout : Layout G := ⟨10, 6, by decide, rfl, by decide, rfl⟩
theorem res_lt_all : ∀ c < 60, res c < 93 := G.res_lt
def slotIdx : List ℕ := [72, 73, 74, 77, 82, 92, 112, 94, 116, 102, 89, 105, 79, 86, 100, 128, 125, 118, 106, 80, 88, 104, 76, 81, 90, 108, 84, 96, 120, 110, 131, 130, 129, 126, 121, 111, 91, 109, 87, 101, 114, 98, 124, 117, 103, 75, 78, 85, 97, 123, 115, 99, 127, 122, 113, 95, 119, 107, 83, 93]
abbrev E_93 (u : ℕ) := { x : ℕ // x = O08DBankB.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_93 72 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (72) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_93 73 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (73) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_93 74 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (74) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_93 77 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (77) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_93 82 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (82) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_93 92 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (92) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_93 112 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (112) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_93 94 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (94) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_93 116 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (116) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_93 102 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (102) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_93 89 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (89) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_93 105 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (105) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_93 79 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (79) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_93 86 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (86) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_93 100 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (100) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_93 128 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (128) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_93 125 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (125) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_93 118 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (118) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_93 106 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (106) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_93 80 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (80) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_93 88 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (88) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_93 104 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (104) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_93 76 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (76) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_93 81 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (81) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_93 90 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (90) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_93 108 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (108) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_93 84 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (84) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_93 96 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (96) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_93 120 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (120) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_93 110 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (110) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_93 131 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (131) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_93 130 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (130) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_93 129 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (129) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_93 126 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (126) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_93 121 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (121) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_93 111 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (111) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_93 91 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (91) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_93 109 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (109) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_93 87 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (87) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_93 101 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (101) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_93 114 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (114) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_93 98 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (98) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_93 124 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (124) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_93 117 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (117) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er44 : E_93 103 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (103) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er45 : E_93 75 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (75) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er46 : E_93 78 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (78) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er47 : E_93 85 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (85) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er48 : E_93 97 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (97) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er49 : E_93 123 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (123) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er50 : E_93 115 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (115) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er51 : E_93 99 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (99) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er52 : E_93 127 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (127) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er53 : E_93 122 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (122) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er54 : E_93 113 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (113) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er55 : E_93 95 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (95) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er56 : E_93 119 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (119) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er57 : E_93 107 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (107) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er58 : E_93 83 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (83) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er59 : E_93 93 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (93) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | 56 => er56.1
  | 57 => er57.1
  | 58 => er58.1
  | 59 => er59.1
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 60 → rowExp c = O08DBankB.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | 48, _ => er48.2 | 49, _ => er49.2 | 50, _ => er50.2 | 51, _ => er51.2 | 52, _ => er52.2 | 53, _ => er53.2 | 54, _ => er54.2 | 55, _ => er55.2 | 56, _ => er56.2 | 57, _ => er57.2 | 58, _ => er58.2 | 59, _ => er59.2 | _ + 60, h => absurd h (by omega)
set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 60) :
    rowExp c = packed 24 n1 (fun i => count 93 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 60 0 (fun j => decide (slotIdx.getD j 0 < O08DBankB.unitSlotsA.length ∧ O08DBankB.unitSlotsA.getD (slotIdx.getD j 0) 0 = 95 + res j)) = true := by decide
  have hm := (allRange_eq 6 60 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankB.expRowA_eq_packed (slotIdx.getD c 0) 93 95 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankB.slotVal_q93 s sz _ (res_lt_all c hc))
set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 60) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 93 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]


noncomputable abbrev z1 : ℕ → ℕ := rowExp
theorem good1 (N : ℕ) : Valid G 1 N z1 := fun c hc => by rw [show z1 c = term G 1 c from eval_rowExp_eq c hc]
def loLineW_q93 : ℕ := (Nat.add (Nat.add 0xed62e8ea2b1bf1e280003dbe64b24706003fffffed81d04ba792aa7280003d3b7637ba20003fffffeda06e11644a887180003cb99c5c4246003fffffedbecae37bd7a55480003c38d4e9890a003fffffeddce75f10bd950680003bb927f8e7cf003fffffedfac3fa855ead6d80003b3a70e310d9003fffffee186133ebabe21980003abcd30b690d003fffffee35bfaf9cd267f380003a404bebc402003fffffee52dfdc13604c6280003a62d343dce1003fffffee700920c8ecb8e380003ab71c03824e003fffffee8d6c759efb3a6c80003a3aa166531f003fffffeeaa89d26799a86f800039bf2d9fc6c3003fffffeec76973b462d58e80003944bb9f5658003fffffeee40bdccc6b6076800038cb4f4f6cf0003fffffef0071905640ca808000387981c975f8003fffffef1ca7de61cd101180003948a1ab15c0003fffffef3952dfad391777800038cf376ee1f5003fffffef55ba7f9eae895580003856d3c94ae3003fffffef71e5fa9b8f4c7e800037df6839e29e003fffffef8dd5b893f17b9180003768fbeded36003fffffefa98a41058bc58c800036f389b7aa3c003fffffefc504104e26cbe88000367f0f986527003fffffefe0439b882ddb1e8000360b8b711171003fffffeffb49726dea474980003598fb3562e8003ffffff01615fa3f2cf280800035250eb54773003ffffff030a92def4d6f1680003622f38752eb003ffffff04bba68c543d893800035b03f117d92003ffffff06692914d67154c8000353e799bc421003ffffff08131d96c0a51fe8000356ef0a99d06003ffffff09be1d59923d5c3800035c84a38da55003ffffff0b6cd199139786c8000355664e7a9b1003ffffff0d17855ffe75cb7800034e569b3e233003ffffff0ebeb14eefbb53e80003475633580f9003ffffff10625d1ee0104d0800034064302c5b8003ffffff12028fd654ebcc0800033981376b36b003ffffff139f510d54eb8698000333089104952003ffffff1538c14547a014b8000342947c85f37003ffffff16da25b6b2910df800033baa006c606003ffffff1877fc5c3db39738000334d509c33d2003ffffff1a12683c3699cd1800032e0ad80f2c3003ffffff1ba96e497038f7780003274f5c48ef0003ffffff1d3d16ae0817cb88000320a1e47a9ff003ffffff1ecd684a6f54917800031a0283f6c6a003ffffff205a6a1d0bce8428000313711beadb4003ffffff21e423534c43068800030ced9060f32003ffffff236a9ac2ef6a7b4800030674b23b000003ffffff24edd69bf9ad7b680003000fcae598d003ffffff266ddfc7d397c7f80002f9dd92d85fc003ffffff27eac5bb16545fd8000309ff1812c41003ffffff296fd4323d2124b8000303906e6104c003ffffff2af19d1f0cc2a1f80002fd2f24190f4003ffffff2c703542294e1a380002f6db4f51528003ffffff2deba3927dfc1768000301704decd91003ffffff2f6be94ff12bdb48000300c85c67370003ffffff30ecb32d72ac09480002fa6ddd5a00b003ffffff3269ea686a85e4780002f420939b738003ffffff33e3fbb3f8402b580002ede092e1fab003ffffff355aec90bfc4cb780002e7adf1713f1003ffffff36cec426cbb674f80002e184f1ce14e003ffffff383f881768d492c80002db6f674be9e003ffffff39ad411467f10b980002d563792d10e003ffffff3b17f36076be32080002cf644b1a994003ffffff3c7fa6140c7139680002c971c2d9b7d003ffffff3de45f9ba4828c880002c38bc59e8f3003ffffff3f46260ae6ff42c80002bdb26a7bba0003ffffff40a4ffd6c12800080002b82e1cc894b003ffffff42010718ebd9c4f80002c898ab2d004003ffffff436568e77c21bdd80002c2b560a4477003ffffff44c6c433f958fad80002bcde4e67e72003ffffff462533eb6e116e080002b7138c10621003ffffff4780be40dc9614d80002b1522b62bf8003ffffff48d968c693d185f80002aba2902494d003ffffff4a2f3b5569a42c180002a5fc546d771003ffffff4b823a1723fa95c80002a061d0f9fa5003ffffff4cd26b2f768775f800029ad31eb884f003ffffff4e1fd5bd71042658000295502355327003ffffff4f6a7e71a786b70800028fd9865194d003ffffff50b26ba127b3af0800028a6d5580e5c003ffffff51f7a2bf427dd2980002850cef0cc90003ffffff533a29bd86dd554800027fb7df5c1ee003ffffff547a063300bcd5d800027a6e0d6de5d003ffffff55b73dbe92af18a80002837fb54ab63003ffffff56f89de5d3a3bc6800028635e105a8f003ffffff583c0e49740f13c8000280df40d4c9f003ffffff597c7e675b15b1c800027b93b03aebf003ffffff5aba48c9513fc5d80002765379ede40003ffffff5bf57301aac5d3380002711b98e928c003ffffff5d2e020b41a363d800026bf3c9c9990003ffffff5e63fd08cbc6acd8000266d483b6174003ffffff5f9767db8be6fcd8000261bfd9428a5003ffffff60c8484dd516776800025cb6159d5f3003ffffff61f6a3cf6f215028000257b6bfbea5e003ffffff63227fb2ee6a8b380002585eab8a2f8003ffffff644e5c6aa55eb0480002640db0a0196003ffffff6580b420fd5dab1800025eff8cd7498003ffffff66b0347117cb21c8000259fc3fe69ef003ffffff67dd3324ca0d41480002550352dde9f003ffffff6907b53d86c738b800025014df0b16e003ffffff6a2fc04d04dc15b800024ea0c792316003ffffff6b56c1565239235800025c861593da1003ffffff6c855438c4730a480002578873f4bf1003ffffff6db118ffb0abb93800025291b4b3bb8003ffffff6eda6367c8beed9 (Nat.shiftLeft 0x1f50c0eb003fffffdda5ce45e68da08d80006206d43c9e90003fffffddd6d78d3e4738d580006135293f7a7c003fffffde07724e176398d18000610ecee5b878003fffffde37ec816fc04c068000613aceaa287c003fffffde688ec2dd4492ec800061be056b5b6e003fffffde99761b943f06a6800060ed1df5e3a3003fffffdec9ece2aba1bc7b8000601ee4e06df8003fffffdef9fc7affc3abbf80005f515262ebdd003fffffdf29a5570d862bb580005e869cf204f1003fffffdf58e8d0f2553a0780005dbd03c4b041003fffffdf87c75bdd54405a80005d4a85d207bd003fffffdfb6604a27b9864280005da86051e75d003fffffdfe540b4169991fb80005e11cb75f0f7003fffffe0143d37d07aca1080005d924968b2e3003fffffe0431219d036f2de80005ccadcd10b43003fffffe07177939a4e4f0480005c05177090c2003fffffe09f7a2a9f51a88b80005be7b29ad4fd003fffffe0cd6168d38d112480005bf6abf16291003fffffe0fb68f8f1c21df880005b32cd3232bb003fffffe129026642e9861f80005a706a7c1ccc003fffffe1563a961316e8c0800059afb5f463ce003fffffe18312869ae5342580005a4ded1093a7003fffffe1b0327a2bf7d7fb800059a948a5707b003fffffe1dd0d0a1a9e94f6800058ea49a03abf003fffffe209823a2356e113800059624eba6249003fffffe23627c39f1f6ebe800058e733b69494003fffffe262a64dd77e83d080005829e869db8b003fffffe28ebb4277243a668000576e28588341003fffffe2ba726d2baa0d04800056b940ca113f003fffffe2e5cde3b3ac1b93800057735c26091a003fffffe3118940ae9db370800056b930ebe58e003fffffe33ce5e5014699b58000560093766869003fffffe367e62f276462c980005549806ff8a1003fffffe3928b05766a46af8000549deb4008b8003fffffe3bcd7c90b6de805800055573a7429f8003fffffe3e78613470236708000551b57b526ab003fffffe412083696523ae880005563c6b967f1003fffffe43cc56718c09062800054ae22b8f7a3003fffffe4671c8f0985486f800053f9fc7a6457003fffffe4911998d6e8a39e8000534753eb9a15003fffffe4babd4e4809754080005295d264f390003fffffe4e4085a10ebc315800051e66f5fa275003fffffe50cfbafb4e296e38000513830435ef0003fffffe53597d24032bfd88000508b5c29524a003fffffe55ddd8c60aac86480005081f0952b8f003fffffe58613738868c866800050aae65f961c003fffffe5ae7393e6d4ad9d800050d7cb59bac8003fffffe5d6d4392f3625e4800050c9607ac538003fffffe5ff43a22bf6aa418000501d9bc74e58003fffffe627527c0588289680004f7345d4eb7e003fffffe64f0c2b861f1a9a80004eca559124a6003fffffe67671621f131a8880004e22cb1ffa72003fffffe69d82d36ed9412f80004eb9444a1263003fffffe6c4d51cfa98e5d780004e4a9802a777003fffffe6ec03ca0dfb973b80004da42c515082003fffffe712d5ec4d64aabb80004cff20fa991f003fffffe7395588cf69b2d480004da32aa0a63f003fffffe7601def033061a780004d2b479af223003fffffe786bbc3b0a3e4a980004c874f3ce8f1003fffffe7acff76d89e04af80004be4b1fb0af3003fffffe7d2f1db4141c03380004b4369d0e189003fffffe7f8939c609be9e080004aa37a192bd8003fffffe81de564b6eef65880004a04d9f2ba47003fffffe842e7dc36b066ec800049678980b9d4003fffffe8679bab6b6b5fad800048cb8620b742003fffffe88c0171182a342e80004830ccf80e16003fffffe8b019e38d2ed804800047975e7720e7003fffffe8d3e5a8700cb42c800046ff34d290ad003fffffe8f7654c2b4a20d6800046684a3ed375003fffffe91a997ceb9269d6800045d23a71be9c003fffffe93d82c01d72f5e98000453e34184bf4003fffffe96021fcc8e2930180004603ab7beb57003fffffe9831d5b9a9ec1cf800045893ee895c1003fffffe9a5e75c121a57e7800044f57bd6df58003fffffe9c86225d634198380004462f48ff624003fffffe9ea93a299a3a0178000444511a8f00e003fffffea0cace872b1584f800044b304662f1b003fffffea2f0f87aa59e38f8000442116439698003fffffea51201d5e7bcbdf800044ee6ab0573e003fffffea7391d8b8b5c5ab800044702e4cc43f003fffffea95ce4ca6a7d9ad800043dedfac8720003fffffeab7bdbe6047c1928000434ec17145d4003fffffead96533b586a7c1800042d66396148d003fffffeafacbbe20ab01df800043a37b8cff91003fffffeb1ca278ae625a4780004313ece5cfcc003fffffeb3e2c797c820dbe8000435312b499bb003fffffeb5fcc8c5e7dbf9280004367f091a62d003fffffeb8189739ab4486e800042d88a2f2f27003fffffeba2f5e0b465bc268000424b173891e1003fffffebc41b8f9a475fc3800041be6f082186003fffffebe4fad332462942800041c0092f647c003fffffec05d1ced1dd6fd580004217cb093550003fffffec26e68a5ba8c1ce8000418be742e105003fffffec47ac9af6cc42ed80004100de4c46f1003fffffec682d174645e39f80004076fe2cb222003fffffec8868a2a37e21c880003fede22dc782003fffffeca85fba5a0847b080003f66a5bf64ec003fffffecc8132d06de58ed80003ee0289c4ea8003fffffece7834bd7e3428380003e5ac7c42ae6003fffffed06b0ba2245a53a80003dd67da9b1b3003fffffed259c04256760a180003d534b2ed46d003fffffed4445b4e532153180003d5746d32abe003fffff 16384)) (Nat.shiftLeft 0x8000884646946276003fffffc907579c3ab8dc40800088730317ab82003fffffc94b89200f90f047800087a7e4658485003fffffc98f6c98ffe3089e800086c005a4f971003fffffc9d2c0d4baa666e7800086e6b1dd1e50003fffffca163fe51115946b80008604937e95c6003fffffca5935ce546ec3a280008628aeee9bf2003fffffca9c5674900cc6b280008649f52edc1a003fffffcadf6d81be12354b8000856bd4d74613003fffffcb223044258a64a48000857d22a5caa5003fffffcb64df7af862ab3e800084b146aee21e003fffffcba7472e2ae2b5b0800084a71fa1c935003fffffcbe98924f6251336800083fbec9d0da1003fffffcc2b9888a0bbdb46800082dfde133be2003fffffcc6d086ebcf3ccfb8000831f621ee761003fffffccae8dde0f005f588000822fc6073799003fffffccefaef982f10977800082330f5339b9003fffffcd30b798e250689e800081ecb8c84a4a003fffffcd71ae4f5fe130c9800082c117f1daaf003fffffcdb30ceef38aadab8000825bc1514cc7003fffffcdf44c8637a38914800081445d729730003fffffce34eeeb7803a91f8000802e6c460d20003fffffce7506124ac5a27a8000804d950fd25b003fffffceb51e2ed6bac9a780007f8ad7488ec6003fffffcef4f1cbe7cdd17d80007f3692a651f7003fffffcf347b8fe2d5dfcc80007eeadb7e4f0e003fffffcf7402578aa27b0580007dda215eb4bb003fffffcfb2ef5a002fa17680007ccbb13f42f4003fffffcff1554520b1ee5a80007bbfa75be134003fffffd02f35107f3e762380007ab592554534003fffffd06c8fd3563cc12380007b227ff1074d003fffffd0aa1c911534ffd080007aa91ed64f88003fffffd0e763d59ce5a3f380007b699cbcfb59003fffffd12517cf6e254b1980007b1d15491e76003fffffd162b728ac34e35e80007b600ded7c60003fffffd1a05bb6ea1899f380007a8e6f8084fd003fffffd1ddadc34e88ebad800079876f53a49c003fffffd21a717efeb3af1a80007881d0a81d8e003fffffd256b296449856f98000777ffeabe812003fffffd29272d69d1322568000767f84f6d76a003fffffd2cdb29b8aebc785800076d5c0f02541003fffffd30913a18fc3ab4c80007603e86656c7003fffffd3441ec083e1364f80007506af9ef241003fffffd37ea21c2f9d2c6d8000740b96747776003fffffd3b8a7ebf19174f2800073bb130dd2cd003fffffd3f27592452f0de2800074672b6b8d6f003fffffd42ca86f985a421580007422de65b270003fffffd466c9b4408c08f280007435d5344ef8003fffffd4a0d45a39144485800073b1962b3633003fffffd4dabc9aef147cbe800072b99cd5a064003fffffd514196f84f6e63a8000731b980246e1003fffffd54d9db98bbf6252800073b97a035fff003fffffd5877d023db47bf6800072d57a39fd11003fffffd5c0ec764a1b718e800071f387876e8c003fffffd5f9e217feaf9ff58000726b779573f7003fffffd6331cca26e0cbbb8000717677bb39d1003fffffd66bd85a101d9836800070a961c38e40003fffffd6a42560f44ea6de80007111f4d8f6df003fffffd6dcb6b8c3e798b68000701ff1fbd1c7003fffffd714c704c923227a80006f4c8b5708ec003fffffd74c673fc0816dee80006fc0d9eb719d003fffffd7844e7993eb4c7d80006ed1b1a0062b003fffffd7bbb7aa63bd1b6280006de548a2aaee003fffffd7f2aa7f4309e69f80006cfa3dcfe7bf003fffffd829279bdf02005d80006c10e405fd60003fffffd85f301d5ac2361680006c7947833e0a003fffffd895626494fa3b5880006cf627422a48003fffffd8cbd9164973c69c80006c55c5e8a7a9003fffffd90210ac7978f42680006b6d8ca0b832003fffffd937c7a2e9fe603d80006b5b5cb1b4f6003fffffd96d6696443f386d80006b20f7568b38003fffffd9a305a99de5705c80006abc25aa2b03003fffffd9d8554d137a3d0280006b26825e5453003fffffda0de9c75aac041f80006b6de7a6e7c9003fffffda43adcf459dcb0e80006a88f1493fd4003fffffda78f262f91183fa80006b0c8d9d9e22003fffffdaae727d4af1270780006a3e3a8cdc63003fffffdae396a5a0ef2b1e8000695aac88b564003fffffdb184434302814328000687a4fb67179003fffffdb4c817f9929d5e58000679b300c141b003fffffdb804f2e42c304ba800066bd5f9b376d003fffffdbb3ae0b214b92fb800065e26fb6cce4003fffffdbe69f5da11e8cfd800066507b0c62c4003fffffdc19bc739c7ea775800065aa58aeb39f003fffffdc4c9bfc6c88fef8800064d1e482d23c003fffffdc7f051d365d180c800063fa9cf85c4d003fffffdcb10274d7715371800063251c0bab52003fffffdce294ff335e94048000625160f3ccb3003fffffdd13bdc72bfd28818000617ec6f161a8003fffffdd447d6124df177a80006138e39f3bbd003fffffdd750cb9b8697c4e80006174 32768))
def hiLineW_q93 : ℕ := (Nat.add (Nat.add 0xed6900e007f58c2680003db236d9987c003fffffed87fe907d83197980003d2f513e2a5c003fffffeda696862afd16de80003cad804eec50003fffffedc4ed94450f54e080003c2cc1bd00c1003fffffede304427267295b80003bad11f71184003fffffee00db1a5459746980003b2e7603d1b1003fffffee1e729fc74d1ad980003ab0e127f369003fffffee3bcb5bb4b8cb1e80003a345162fd5b003fffffee58e5d156e7601380003a5cd953bd40003fffffee75ede605f7afae80003aab4f58fcce003fffffee9369d6a7a2c21580003a2eddbca342003fffffeeb0818e498f557f800039b373359dc5003fffffeecd5b91904a038e800039391083c411003fffffeee9f8614ce93b81800038bfad689127003fffffef06587ee432d60c800038741eaa1866003fffffef2281cfd9e1defa8000393d0f9c4ec4003fffffef3f316dc72a994e800038c3b4d94f86003fffffef5b939044dc3f9b8000384b5446e40e003fffffef77b981dd6cab87800037d3f825b6e4003fffffef93a3c4c97ec21d8000375d952e5b4e003fffffefaf52d5a0f9753a800036e82c4d7284003fffffefcac7316c81066c80003673bb77c88f003fffffefe601543834091b8000360040a74e09003ffffff00101b908e6d1cf8000358db9e8ae42003ffffff01bc8d9e36fcdf08000351c4414a915003ffffff036573f1f05661580003617c8ae6009003ffffff0516545f033f9b4800035a51d947cef003ffffff06c38186298906e8000353367c820a2003ffffff086d20f575aa71d80003569be15b321003ffffff0a15fb612ab1b31800035bd4f038a40003ffffff0bc6574acfbb9378000354b6cf9a22c003ffffff0d70b6dff269e4a800034da818e3e24003ffffff0f178f1062df4678000346a7e655cc6003ffffff10bae71eae1f376800033fb6de2db21003ffffff125ac69fbc555fc8000338d41ba7a82003ffffff13f734b722c7eae8000332bfc06b8ed003ffffff159045c55e51ff88000341e8cd4a64e003ffffff17318f9b0087833800033b037d529ac003ffffff18cf15780190d0580003342a8e0fd1d003ffffff1a692e3215c92d0800032d615b04f6e003ffffff1bffe2d469dc19d8000326a61785de7003ffffff1d9339cc30d0db5800031ff93a70dd1003ffffff1f233a4cfef557680003195a74b12ba003ffffff20afeb624187a688000312c9a911c92003ffffff223954223134878800030c46b9fef66003ffffff23bf7b493444e228000305d25f47d5b003ffffff25426839c82564880002ff69ca5a9df003ffffff26c2206eb0f5c6e80002f99b08507ff003ffffff283eb421b095be080003095aed2ca32003ffffff29c3a1ad6e8741a8000302ec7d1c675003ffffff2b451ba50dc96b280002fc8bd22b74d003ffffff2cc3653e966fb1480002f6389bf3225003ffffff2e3e854d7bcec0d80003012b51673c8003ffffff2fbd40806135a828000300271e232d2003ffffff313f249beb6c50f80002f9ccd9ed7e0003ffffff32bc0eb0648164480002f3802d72941003ffffff3435d27f27abe9680002ed40cbafc2d003ffffff35ac767c720437380002e70e66dd713003ffffff372001586ee971b80002e0ea64f8567003ffffff38907a2a00a9cda80002dad11baaf8e003ffffff39fde5c1ee26e2680002d4c5cd7e536003ffffff3b684c39553ddc480002cec7403bc8e003ffffff3ccfb349f235d2d80002c8d558d461a003ffffff3e3421777dfc87880002c2effc7c201003ffffff3f959cd6c32207d80002bd16dfe32b1003ffffff40f42ba07a798e980002b7f4873ffda003ffffff424fdf28c95ef6880002c7fe9c259f8003ffffff43b42ac744562e180002c21b907930e003ffffff45153c030c48daf80002bc452058cc4003ffffff467361ff14ac49580002b67b0026915003ffffff47cea2cac20290580002b0bdedebf5f003ffffff4927051e113b0e180002ab0b48a0b3e003ffffff4a7c8d945b38f2f80002a5654da1e5c003ffffff4bcf43714dacf1d800029fcb6d4efda003ffffff4d1f2c6f53e7dcb800029a3d5e370ef003ffffff4e6c4e4624816aa8000294bb06dcf97003ffffff4fb6aeea4da70c7800028f43f49656b003ffffff50fe5412d6f687c8000289d8bb9f59b003ffffff5243439c1da92a0800028478f94e7fb003ffffff5385833d83d209f800027f248dc9da5003ffffff54c518a1fa133468000279db61bd516003ffffff5602095146c701a8000283497685825003ffffff574159aa21510fc8000285a45602e44003ffffff588677a370c162780002804df7f8416003ffffff59c6a1b969eda34800027b030cc3989003ffffff5b042652c1063b58000275c31987dd7003ffffff5c3f0aec576d7b380002708f298fc33003ffffff5d7755862a44496800026b64b531c63003ffffff5ead0a81673db7a800026645b3226c8003ffffff5fe03053e836e77800026131af177d2003ffffff6110cc1dc5b6103800025c282f868c6003ffffff623ee321be781ba80002572981d4536003ffffff636a7ac84da4f0880002582dc925d4d003ffffff64949985390667380002638197f0475003ffffff65c8524f467d49f800025e741a120a6003ffffff66f78f45c8c92dd8000259711277738003ffffff68244ab2bfe1c94800025478cd2542a003ffffff694e89f61f0f5ea800024f8b02cc620003ffffff6a76524e476edc9800024e730fd768a003ffffff6b9c23362fea86e800025bfcfb3d4b0003ffffff6ccb8c215bf40fd80002570001b21c5003ffffff6df70efd941bba5800025319e3e90c6003ffffff6f201c93a20a848 (Nat.shiftLeft 0x81b44fc5003fffffddae89455e450ffc800061f579984514003fffffdddf8f7f5961e16b8000612489b0c031003fffffde102247b1830e8380006103adafa890003fffffde4080bac24e5a95800061306977eae3003fffffde712d27cdf294cf800061ace88e48f9003fffffdea2133ff6d05d47800060dcb8eb2592003fffffded2822015116a8a8000600de051ebda003fffffdf02897a41c2df5e80005f412fa924a9003fffffdf322a9372e7752e80005e75b6e07f07003fffffdf6165d006d1d56b80005dac2a050bf1003fffffdf903c647f1273f580005d3fd4c08962003fffffdfbec2b0f76de57780005d97a94080f1003fffffdfeda8c39b7b342880005e07dd88fcbf003fffffe01c97417de0417580005d81b50fcda0003fffffe04b6d38205b714780005cba54e74234003fffffe079cade33cd277080005bf49c02211d003fffffe0a7c5a6c7397ff480005bdd51f0eee0003fffffe0d590d48ea98a0180005be64d6cbfa4003fffffe103a7c040fe7dcd80005b22627d76b5003fffffe131396f7b587ec280005a602544c7aa003fffffe15e69fb90fe8ac88000599f7d60433b003fffffe18b3a32ae49c84a80005a43d5b779f4003fffffe1b852e220a73660800059992d4f1509003fffffe1e5284024305409800058da4150bec6003fffffe21195d7b28115a1800059591ab422dd003fffffe23e2d2285457215800058d748ce959c003fffffe26aad9f6ed3c3a28000581a043c83af003fffffe296bb16faed7c6b8000575e5758f67a003fffffe2c26ab710117e9c800056b0462e1846003fffffe2edbe91a6cf3da080005763a2a3bd8c003fffffe319756c8c95f243800056a98aa6f18e003fffffe344caa4de9f2eb3800055f0fa3ca8b7003fffffe36fc39403c3b6fb80005539ee309fb9003fffffe39a60fc2c1ab3c880005495209a447a003fffffe3c4a5bee307013580005547cc88a2bd003fffffe3ef502bef4683a380005511fb17c583003fffffe419b89adb63c87e8000555476f0d90d003fffffe44483c52a0ee4d68000549ed9fdbbea003fffffe46ed3a17eb9bc80800053eac10c5f9c003fffffe498c971ecfbe1388000533825d7441a003fffffe4c265f249f49f368000528725474585003fffffe4eba9f434986ec8800051d75c18c6c0003fffffe51495fb07db3beb800051292431a352003fffffe53d2af9554f9a808000507c63d6701a003fffffe565699501dc19da800050790c49ca7d003fffffe58d81ae701e1c808000509c06c2f923003fffffe5b5f448d50705fa800050ceff87a484003fffffe5de3789eb3b0c65800050ba9fcc3286003fffffe606b90d43a7dbce8000500ee8a0651b003fffffe62ec0e9d92c8c2c80004f649a310d6e003fffffe656739e5bbb5e3380004ebbb7a4dbbe003fffffe67dd1e2399e69eb80004e143ae1002e003fffffe6a4dc654dc83fd180004eb0c0664e7c003fffffe6cc2235b73dd09780004e3c20e41e2a003fffffe6f352609321db3880004d95c306cdfe003fffffe71a1da82ad8435880004cf0c58538fe003fffffe740966e9bb4577e80004d9adff91965003fffffe76754aaa0d9f1c580004d1d0bbc4073003fffffe78df1dd07ed44e780004c791b1b74e6003fffffe7b42ecd327e68bb80004bd68597ea53003fffffe7da1a734e44912e80004b354b6c200e003fffffe7ffb57b80abd02180004a9563a3256d003fffffe825008ef6558edf800049f6d17d3525003fffffe849fc5882c816af800049598f2f70b0003fffffe86ea9801944196b800048bd99e92850003fffffe89308ac3753b56b80004822eef25c87003fffffe8b71a8088e2306a80004789887c7b27003fffffe8dadfa0ccf71e97800046f166e3fb4f003fffffe8fe58b105fae5578000465a8a9c433e003fffffe921865250dae76a800045c512f1eafe003fffffe9446936d5bef6da800045308ae8ebd6003fffffe96701c454597eb2800045fc06325987003fffffe989f5f324e845488000457bb007dc77003fffffe9acbcf4e2eb097d800044e7fb5f877e003fffffe9cf314c33c775ba800044557c66d78d003fffffe9f15c6344f5c5ab8000443d9e4ebc21003fffffea13598b24b56eca800044a5a6a64f9f003fffffea35ce3d5300938d80004413c6fdef8b003fffffea57d878ef8bd4af800044e70b53a373003fffffea7a443885984ddf80004462f9947f05003fffffea9c7cc91a52daf0800043d1b36eb371003fffffeabe65fa3205cb2680004341a3beb967003fffffeae00722acca9d92800042cfa8fb514d003fffffeb01643ce6e238fd800043967275b27b003fffffeb233ab28336cf3f80004306ec427ab6003fffffeb44be801900fb7b8000434c138d28a2003fffffeb663f3940d295e48000435b10ff3ac5003fffffeb8811eb8b1b6390800042cc3bef0b99003fffffeba9785e95bb176d8000423e4ee3728c003fffffebca97c84e48ed4a800041b1af5170c1003fffffebeb70f3b7d7911e800041b9417a37da003fffffec0c29502d9e31248000420b8a2617d7003fffffec2d536d45c698c78000417f4b3d5de3003fffffec4e135961d7bb62800040f4511e1f85003fffffec6e8dd4536c45d08000406a79bbb49e003fffffec8ec362e305a8fa80003fe1e867b15f003fffffecaeb4a7f06a297780003f5a32bf3b57003fffffecce62006893e5c580003ed3be681900003fffffecedcc30c4eabd4b80003e4e6650a28a003fffffed0cf3b4659423f180003dca2b436361003fffffed2bd919d2ff71e280003d4707ca77fc003fffffed4a7ceb49d103fd80003d50f63a24ca003fffff 16384)) (Nat.shiftLeft 0x8000882fb99ca46e003fffffc91317658837806b80008861d46f95a6003fffffc95731ecee16712780008790823f0063003fffffc99b10c394e95fdb800086aefd2052d0003fffffc9de5725ca805220800086cf7a6b7905003fffffca21d14dfbe1a6e2800085f3b4d6822d003fffffca64b8f0e9263cd7800086119c3c5128003fffffcaa7d53d7ad394138000863937fdd389003fffffcaeae03dc507a02b80008554e74166d3003fffffcb2d9c91d5cc27df8000856db8d44ac2003fffffcb703ed4c0ffd5818000849bee9a41c0003fffffcbb2a1846c3392b88000849834d34a4c003fffffcbf4d3a7d77ae34a800083e550144d2b003fffffcc36e0355bc732b9800082c9220621dd003fffffcc78458f3999d8a48000830f26443f59003fffffccb9c11098bcafca8000821a80f0d758003fffffccfada825eb5a2bd800082246ff18db3003fffffcd3bd4038cea30c8800081dcb655e68f003fffffcd7cc0deb7ab5712800082b12ec9b9a3003fffffcdbe13e7f9b733238000824700bb27ed003fffffcdff5751fd2c1b3b8000812e59f48da2003fffffce3fef0406cbe75c80008018770edd10003fffffce7ffbfa5ec8e1b68000803f3f45afb1003fffffcec0072938bed07280007f75091a7a5a003fffffceffd6209b6f635f80007f2825debc97003fffffcf3f49c621b7bc4780007ed52e689f25003fffffcf7ed54976bb698c80007dc48922a9a7003fffffcfbdb8441d93f70580007cb627c8a378003fffffcffc140e17fbb1a180007ba9f7924ed9003fffffd039e9c55fb2489e80007aa026a9dde2003fffffd0773a8bbb54d50d80007b133e521d08003fffffd0b4bf7bf903c40880007a9a14af3ba7003fffffd0f1f2f07aa7b4d580007b5ba75eb1ea003fffffd12f9dbf456dfb3b80007b07f7c14281003fffffd16d42d80c2cc4e580007b52845b067c003fffffd1aadc8bce26f90880007a797a7800e1003fffffd1e828b08fe408be800079728980619d003fffffd224e2a4162b3d828000786e2b0f5e60003fffffd2611a668baf8dc98000776b37b5488f003fffffd29cd07e2639b3dd8000766acd8a0f0a003fffffd2d8068f4dfa6eea800076c8951c9c43003fffffd3135d4b86540bad800075ef541d8d7f003fffffd34e6247607c0e1f800074f23135ee00003fffffd388dc0796f6344d800073f727c39a45003fffffd3c2d841aa1ec4bf800073ace1959b71003fffffd3fc8d5ffd41ab6b80007459c87b5eec003fffffd436ba2e66f4782f8000740ea73328b0003fffffd470e33c3201b65580007427e1786247003fffffd4aadaedd9f9a3908000739d82cffbcc003fffffd4e4c623b8ae7370800072a5998ae353003fffffd51e1992f6a3084f8000730dd1c338e9003fffffd557948ab63457d7800073aba3f22aa4003fffffd5916ed9f694bfba800072c28f6d8c72003fffffd5cad6b8ca697bde800071e6db4979ee003fffffd603c1ec0eb0022180007258aa9dbf55003fffffd63cf7540fb5a11280007163bf89bdeb003fffffd675a9b02fafa12f8000709cdee2db4b003fffffd6adeadf5c28ac5c800070ff58cc8026003fffffd6e67897071301708000700d5e7afce9003fffffd71e7fc27bce681180006f4031e88e65003fffffd756149d0b01c5aa80006fae9a37a92e003fffffd78df7fc84f8791980006ebf8a3521a2003fffffd7c5583328748db380006dd221dd2161003fffffd7fc41b500dce3d080006ce6f57e4ea1003fffffd832b5cf5fc9823180006bfddee7c953003fffffd868b554efed578180006c6c78aafba7003fffffd89edcbe33478dfa80006ce96c5cd294003fffffd8d54afcff8699ee80006c42f519b3dc003fffffd90b80f0fc458ea980006b5b92e0ba9a003fffffd9412f4e4a5720c080006b4fda8e2538003fffffd976b5124157db8e80006b0e513f3359003fffffd9ac5e6bbd0887ca80006aafb66a0df3003fffffd9e19794685e5ae780006b1a20c3675d003fffffda172bcfadcbeb0b80006b5c3e0b2f80003fffffda4cf253f87222a080006a7691a7897a003fffffda822e11fec4f7a780006b0041478dac003fffffdab7a75461d9babe80006a2bfb3c808a003fffffdaecc3eae2eadcc1800069496cf3ee22003fffffdb216931aed4b1dc800068683350011a003fffffdb559db5fafcc9858000678918d0650e003fffffdb8962d08cb909a5800066ac176e8398003fffffdbbcb968fac9df59800065d07bb7eee8003fffffdbefa21694f4f4a380006644b59856b2003fffffdc22b3bf496146ac800065996a283dfb003fffffdc5590eddec91724800064c01d21121b003fffffdc87f1649e31f298800063e8e147988c003fffffdcb9e65dd5d70be98000631372364cb4003fffffdceb709e5809de058000623fc905dd2f003fffffdd1c91091b56d9b18000616e25d5ba34003fffffdd4d48a0df2dd7638000612d803e88fa003fffffdd7dbe3e90d55b7180006169 32768))
def lastLoV_q93 : ℕ := 77371248479987320285660438
def lastHiV_q93 : ℕ := 77371248483466476382596837

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 31 30 52 9 60 O08DExternalRegs.reg31 lastLoV_q93 lastHiV_q93 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 31 30 52 9 60 O08DExternalRegs.reg31 loLineW_q93 hiLineW_q93 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 31 30 52 9 60 O08DExternalRegs.reg31 loLineW_q93 hiLineW_q93 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 31 30 52 9 60 O08DExternalRegs.reg31 loLineW_q93 hiLineW_q93 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 31 30 52 9 60 O08DExternalRegs.reg31 loLineW_q93 hiLineW_q93 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 31 30 52 9 60 O08DExternalRegs.reg31 loLineW_q93 hiLineW_q93 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q93 : LinSpec 93 52 9 loLineW_q93 hiLineW_q93 lastLoV_q93 lastHiV_q93 (fun k => ((allNonzeroDivs B0 (nodeX k)).erase 31).card) (fun k => sumLogDivs ((allNonzeroDivs B0 (nodeX k)).erase 31)) (fun k => (centerOf ((O08DLong.divs B0 (nodeX k)).erase 31) B0 (nodeX k)).lo) (fun k => (centerOf ((O08DLong.divs B0 (nodeX k)).erase 31) B0 (nodeX k)).hi) :=
  linSpecS (q := 93) (qMulV := 31) (cMulV := 30) (E := 52) (E0 := 9) (phi := 60)
    (regW := O08DExternalRegs.reg31) (loLineW := loLineW_q93) (hiLineW := hiLineW_q93) (lastLoV := lastLoV_q93) (lastHiV := lastHiV_q93)
    (nzF := fun k => ((allNonzeroDivs B0 (nodeX k)).erase 31).card) (slF := fun k => sumLogDivs ((allNonzeroDivs B0 (nodeX k)).erase 31)) (ceLoF := fun k => (centerOf ((O08DLong.divs B0 (nodeX k)).erase 31) B0 (nodeX k)).lo) (ceHiF := fun k => (centerOf ((O08DLong.divs B0 (nodeX k)).erase 31) B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.centerPrime_use (q := 31) (by decide) (by decide) (by omega) (by omega : nodeX i / B0 ≤ 560), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (O08DExternalRegs.reg31_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.centerPrime_use (q := 31) (by decide) (by decide) (by omega) (by omega : nodeX i / B0 ≤ 560), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (O08DExternalRegs.reg31_spec hd1 hd2),
     by rw [← O08DRegisters.nzPrime_use (q := 31) (by decide) (by decide) (by omega) (by omega : nodeX i / B0 ≤ 560)]; exact (O08DExternalRegs.reg31_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNzPrime_use (q := 31) (by decide) (by decide) (by omega) (by omega : nodeX i / B0 ≤ 560)]; exact (O08DExternalRegs.reg31_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok
def halfPlan : O08DHalf.Plan where
  r := 15
  d := 4
  base := fun c => (c % 10) % 5 + 5*((c/10) % 3)
  ext := fun c => (c % 10)/5 + 2*((c/10)/3)
  div := cdivRect 5 3
  carry := fun i p => (if i % 5 < p % 5 then 1 else 0)+2*(if i/5<p/5 then 1 else 0)
  rp := by decide
  dp := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfSmall : O08DHalf.SmallSpec G halfPlan where
  sz := rfl
  bl := by
    have h : ∀ x : Fin 60, halfPlan.base x < 15 := by decide +kernel
    intro x hx; exact h ⟨x,hx⟩
  dl := by
    have h : ∀ x y : Fin 15, halfPlan.div x y < 15 := by decide +kernel
    intro x hx y hy; exact h ⟨x,hx⟩ ⟨y,hy⟩
  uniq := by
    have h : ∀ i j p : Fin 15, halfPlan.div i p=halfPlan.div j p → (i:ℕ)=(j:ℕ) := by decide +kernel
    intro i hi j hj p hp;exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨p,hp⟩
  act := by
    have h : ∀ x y : Fin 60, halfPlan.div (halfPlan.base (gopRect 10 6 x y)) (halfPlan.base x)=halfPlan.base y := by decide +kernel
    intro x hx y hy;exact h ⟨x,hx⟩ ⟨y,hy⟩
  phase := by
    have h : ∀ u : Fin 4, ∀ x y : Fin 60, O08DHalf.chi u (halfPlan.carry (halfPlan.base (gopRect 10 6 x y)) (halfPlan.base x)) * O08DHalf.chi u (halfPlan.ext x) * O08DHalf.chi u (halfPlan.ext y) = O08DHalf.chi u (halfPlan.ext (gopRect 10 6 x y)) := by decide +kernel
    intro u hu x hx y hy;exact h ⟨u,hu⟩ ⟨x,hx⟩ ⟨y,hy⟩
  ortho := by
    have h : ∀ c x : Fin 60, O08DHalf.sumI (fun u => if halfPlan.base c=halfPlan.base x then O08DHalf.chi u (halfPlan.ext c)*O08DHalf.chi u (halfPlan.ext x) else 0) 4 = if (c:ℕ)=(x:ℕ) then (4:ℤ) else 0 := by decide +kernel
    intro c hc x hx;exact h ⟨c,hc⟩ ⟨x,hx⟩
theorem halfSpec : O08DHalf.Spec G halfPlan := O08DHalf.expand halfSmall
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfTwist : O08DHalf.Twist halfPlan where
  inv := by
    have h : ∀ i p : Fin 15, halfPlan.div i (halfPlan.div i p)=(p:ℕ) := by decide +kernel
    intro i hi p hp;exact h ⟨i,hi⟩ ⟨p,hp⟩
  sym := by
    have h : ∀ i p : Fin 15, halfPlan.carry i (halfPlan.div i p)=halfPlan.carry i p := by decide +kernel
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c56 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 56 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 56 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c57 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 57 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 57 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c58 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 58 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 58 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c59 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 59 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 59 := (by conv => rhs; whnf); ?_⟩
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
  | 56 => p1c56.1
  | 57 => p1c57.1
  | 58 => p1c58.1
  | 59 => p1c59.1
  | _ => 0
theorem halfGood1 : O08DHalf.Good G halfPlan 1 (lenBits 2) y1 := by
  apply O08DHalf.initial halfSpec z1 y1 (fun c hc => eval_rowExp_eq c hc)
  change ∀ c < 60, y1 c = O08DHalf.start halfPlan (lenBits 2) z1 c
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
  | 56, _ => p1c56.2
  | 57, _ => p1c57.2
  | 58, _ => p1c58.2
  | 59, _ => p1c59.2
  | _ + 60, h => absurd h (by omega)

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

end
end O08DMod93.Q93
