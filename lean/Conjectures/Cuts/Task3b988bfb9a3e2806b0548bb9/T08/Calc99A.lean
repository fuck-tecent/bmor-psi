import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Product
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankD
namespace O08DMod99.Q99
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
def res (i : ℕ) := ([1, 8, 64, 17, 37, 98, 91, 35, 82, 62, 23, 85, 86, 94, 59, 76, 14, 13, 5, 40, 34, 74, 97, 83, 70, 65, 25, 2, 16, 29, 89, 19, 53, 28, 26, 10, 80, 46, 71, 73, 67, 41, 31, 50, 4, 32, 58, 68, 49, 95, 56, 52, 20, 61, 92, 43, 47, 79, 38, 7] : List ℕ).getD i 0
def dl (i : ℕ) := ([0, 0, 27, 0, 44, 18, 0, 59, 1, 0, 35, 0, 0, 17, 16, 0, 28, 3, 0, 31, 52, 0, 0, 10, 0, 26, 34, 0, 33, 29, 0, 42, 45, 0, 20, 7, 0, 4, 58, 0, 19, 41, 0, 55, 0, 0, 37, 56, 0, 48, 43, 0, 51, 32, 0, 0, 50, 0, 46, 14, 0, 53, 9, 0, 2, 25, 0, 40, 47, 0, 24, 38, 0, 39, 21, 0, 15, 0, 0, 57, 36, 0, 8, 23, 0, 11, 12, 0, 0, 30, 0, 6, 54, 0, 13, 49, 0, 22, 5] : List ℕ).getD i 0
def G : GroupSpec 99 :=
  mkGroupSpec 60 res dl (gopRect 10 6) (cdivRect 10 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

def layout : Layout G := ⟨10, 6, by decide, rfl, by decide, rfl⟩
theorem res_lt_all : ∀ c < 60, res c < 99 := G.res_lt
def slotIdx : List ℕ := [48, 53, 86, 58, 70, 107, 102, 69, 97, 85, 61, 99, 100, 104, 83, 94, 56, 55, 51, 72, 68, 93, 106, 98, 90, 87, 62, 49, 57, 65, 101, 59, 80, 64, 63, 54, 96, 75, 91, 92, 88, 73, 66, 78, 50, 67, 82, 89, 77, 105, 81, 79, 60, 84, 103, 74, 76, 95, 71, 52]
abbrev E_99 (u : ℕ) := { x : ℕ // x = O08DBankD.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_99 48 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (48) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_99 53 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (53) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_99 86 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (86) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_99 58 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (58) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_99 70 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (70) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_99 107 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (107) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_99 102 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (102) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_99 69 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (69) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_99 97 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (97) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_99 85 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (85) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_99 61 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (61) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_99 99 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (99) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_99 100 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (100) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_99 104 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (104) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_99 83 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (83) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_99 94 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (94) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_99 56 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (56) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_99 55 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (55) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_99 51 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (51) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_99 72 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (72) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_99 68 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (68) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_99 93 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (93) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_99 106 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (106) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_99 98 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (98) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_99 90 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (90) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_99 87 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (87) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_99 62 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (62) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_99 49 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (49) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_99 57 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (57) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_99 65 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (65) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_99 101 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (101) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_99 59 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (59) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_99 80 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (80) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_99 64 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (64) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_99 63 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (63) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_99 54 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (54) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_99 96 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (96) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_99 75 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (75) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_99 91 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (91) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_99 92 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (92) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_99 88 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (88) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_99 73 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (73) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_99 66 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (66) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_99 78 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (78) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er44 : E_99 50 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (50) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er45 : E_99 67 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (67) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er46 : E_99 82 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (82) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er47 : E_99 89 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (89) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er48 : E_99 77 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (77) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er49 : E_99 105 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (105) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er50 : E_99 81 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (81) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er51 : E_99 79 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (79) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er52 : E_99 60 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (60) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er53 : E_99 84 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (84) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er54 : E_99 103 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (103) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er55 : E_99 74 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (74) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er56 : E_99 76 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (76) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er57 : E_99 95 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (95) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er58 : E_99 71 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (71) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er59 : E_99 52 := by refine ⟨?v, haveI _x : ?v = O08DBankD.expRowA (52) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 60 → rowExp c = O08DBankD.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | 48, _ => er48.2 | 49, _ => er49.2 | 50, _ => er50.2 | 51, _ => er51.2 | 52, _ => er52.2 | 53, _ => er53.2 | 54, _ => er54.2 | 55, _ => er55.2 | 56, _ => er56.2 | 57, _ => er57.2 | 58, _ => er58.2 | 59, _ => er59.2 | _ + 60, h => absurd h (by omega)
set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 60) :
    rowExp c = packed 24 n1 (fun i => count 99 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 60 0 (fun j => decide (slotIdx.getD j 0 < O08DBankD.unitSlotsA.length ∧ O08DBankD.unitSlotsA.getD (slotIdx.getD j 0) 0 = 105 + res j)) = true := by decide
  have hm := (allRange_eq 6 60 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankD.expRowA_eq_packed (slotIdx.getD c 0) 99 105 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankD.slotVal_q99 s sz _ (res_lt_all c hc))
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 99 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]


noncomputable abbrev z1 : ℕ → ℕ := rowExp
theorem good1 (N : ℕ) : Valid G 1 N z1 := fun c hc => by rw [show z1 c = term G 1 c from eval_rowExp_eq c hc]
def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 99
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 99 2 50 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 99 5 20 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 99 7 85 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 99 17 35 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 99 13 61 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 99 19 73 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 99 23 56 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem scan_ok : fastScanW 32 14 99 117810 [2, 5, 7, 17] 384 354432 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 99) (t : ℝ) :
    O08DDensity.points 99 (3 * O08DLogShort.wheel) a t = O08DDensity.points 99 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 3 ∣ 99)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 99 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (99 : ℕ).totient)) (25 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 99 99 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 99 198 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 50) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 99 990 rank2Q :=
    O08DEndpointRank.extend (p := 5) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 99 6930 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 85) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 99 117810 rank4Q :=
    O08DEndpointRank.extend (p := 17) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 99 117810 ((384 : ℝ) / 117810) ((354432 : ℝ) / 117810) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 5, 7, 17]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 117810)
    (by decide : (13 : ℕ).Coprime 99) (by decide +kernel : O08DDensity.Invertible 99 13) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 1531530)
    (by decide : (19 : ℕ).Coprime 99) (by decide +kernel : O08DDensity.Invertible 99 19) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 29099070)
    (by decide : (23 : ℕ).Coprime 99) (by decide +kernel : O08DDensity.Invertible 99 23) hb2
  have hW : 29099070 * 23 = 3 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (99 : ℕ).totient = 60 := by decide
  have hrho : ((384 : ℝ) / 117810) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (99 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((354432 : ℝ) / 117810)))) ≤ (25 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 99).all fun a => !decide (a.Coprime 99) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 60) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 5 * (O08DLogShort.wheel * 60))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 99 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (99 : ℕ).totient)) (5 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 99 99 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 99 198 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 50) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 99 990 rank2Q :=
    O08DEndpointRank.extend (p := 5) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 99 6930 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 85) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 99 117810 rank4Q :=
    O08DEndpointRank.extend (p := 17) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 99 1531530 rank5Q :=
    O08DEndpointRank.extend (p := 13) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 99 29099070 rank6Q :=
    O08DEndpointRank.extend (p := 19) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 99 669278610 rank7Q :=
    O08DEndpointRank.extend (p := 23) (z := 56) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 669278610 = 3 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 99 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 60)) (E0 := 5) (by decide) hrw ep_ok
  have hphi : (99 : ℕ).totient = 60 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep
def loLineW_q99 : ℕ := (Nat.add (Nat.add 0xed2a05cf872bcbc880003caeba7d5cb0003fffffed486538916796f580003c2dffe43a30003fffffed667c42bc2cffd680003bae5559c871003fffffed8453710a94538080003b2fb8b0f6a0003fffffeda1eb5dfd28cb3e80003ab231e61e68003fffffedbf447e0d79faa280003a359ccedb6e003fffffeddc5f4d2c19ea2f800039ba1c64098b003fffffedf93c6d06d2d3268000393fae296ca5003fffffee15dc4a437877198000396befd639d0003fffffee328a35baa22d1f800039c6cd75d794003fffffee4f754405708c958000394c45b2eea6003fffffee6c1b7298308b86800038d2c0bd0df4003fffffee8884dd18284ff58000385a398ba335003fffffeea4b204cb9e60a1800037e2b411b42e003fffffeec0a36a5ca5d4168000379674a8ef28003fffffeedc67e94a0733628000386ff3f98148003fffffeef8a6d934b9af9f800037f84b94399a003fffffef14a302ff05400d80003781a621332e003fffffef3063e6bc0eef788000370bf5278e02003fffffef4be9ead97da98f800036973fdc026b003fffffef673594f10359e98000362381185844003fffffef82475f9977c31d800035b0b6e50540003fffffef9d1fbe424971c88000353edf2a7f98003fffffefb7bf3e9d4d2f38800034cdf7e3b6aa003fffffefd2264477305fe88000345dfd9fcca7003fffffefec554c078f427e800035675be854ed003ffffff007095cf8c4d9cb800034f62cf44a6b003ffffff021847c2a620e4f80003485e9d929f8003ffffff03bc77c2066e6ee800034bf9c6ce967003ffffff0561fdd87abca3a8000351ecb05f42d003ffffff070b64bd7028d39800034ae45a8f008003ffffff08b0d7865508c758000343ea78ff773003ffffff0a52cd601eed6ec800033cffb5882b8003ffffff0bf14ded277c11180003362329ed60b003ffffff0d8c601d85112d2800032f557c3f6a2003ffffff0f240b73002bb4a80003291ae26261d003ffffff10b87bdda75b8e880003395457516d9003ffffff12554916ac3fa9980003327d17afbc6003ffffff13ee894275abd2f800032bbb2866f57003ffffff1584682cc11c1f3800032503dd347d9003ffffff1716eab9100e3be800031e5b20c2275003ffffff18a618fc6d9789f8000317c04168df3003ffffff1a31f9c3dcaf06780003113352cc2cd003ffffff1bba93fa7b837b0800030ab4366b8f0003ffffff1d3feeba9ab2791800030442d09d47f003ffffff1ec210c70118dcc80002fddbf8cb69d003ffffff2041003e46b150580002f788e606e6e003ffffff21bcc5f302109ea80002f18f6eabcd6003ffffff23357c481db44ad80003025c3bf8cd5003ffffff24b6c1c54e0889d80002fbfd6e89040003ffffff2634c12f439bd9980002f5abdfa138d003ffffff27af97ad3c30b6780002ef67a59b6dc003ffffff29274c25d414aec80002fac16bed2a5003ffffff2aa43aaba0d959c80002fa32ddcd24a003ffffff2c21b8ee658986680002f3e60bc57b1003ffffff2d9bac3ed1098c980002eda652afadc003ffffff2f128066a23ebbc80002e773c67f550003ffffff30863adabc58f8480002e14e7db1746003ffffff31f6e2b471376e880002db32bf965ad003ffffff33647d883c25d8980002d52a5204044003ffffff34cf13f725c4dfb80002cf2b6a2c7e4003ffffff3636aa394c3299780002c939275fa66003ffffff379b4758a2163b880002c3536f99c33003ffffff38fcf1b43bff04780002bd7a2846e26003ffffff3a5baf5279d1c7f80002b7ad68b0863003ffffff3bb7869b19de0ee80002b25d7b66e3f003ffffff3d109cd29c6a65280002c36c2a108f1003ffffff3e727104adfe07e80002bd939f38d70003ffffff3fd13b6e793888b80002b7c7366323a003ffffff412d1f97f360fae80002b2070755f59003ffffff428623a9108fc2980002ac5027a34d7003ffffff43dc4d29f6b5fdb80002a6aaf05fd4b003ffffff452fa3e6304af6b80002a10f06aee1a003ffffff46802bff232c832800029b7ebfda143003ffffff47cdeb8d95259978000295fa34fb0c4003ffffff4918e9a43d9deef8000290814bec4b0003ffffff4a612aeae3149a1800028b14aba3da4003ffffff4ba6b5ab664eac08000285b2643fce8003ffffff4ce98f4f341d42880002805bd1f5bde003ffffff4e29bdbd1c4b14f800027b10820ba1e003ffffff4f674682211dd8e8000275d05bac1e0003ffffff50a22f33093faca800027f8ad5aaf2b003ffffff51e194df248afa1800028268eeb8ed8003ffffff53231e4ae60ed7e800027d1a3450ee5003ffffff5461abe115928da8000277d6791ddb5003ffffff559d97a60afe98780002729e07f8736003ffffff56d6e723fa700f2800026d6ddea5593003ffffff580d9f4e45c9be680002684db1e8868003ffffff5941c73dde1870b80002633601054f7003ffffff5a7362cddfc3270800025e28dc069bb003ffffff5ba277c0274879e8000259268e3cd4f003ffffff5ccf0b7cb083d1c80002542e9ebf495003ffffff5df9234e527ca6d800025532baac824003ffffff5f236a29eda46a8800026151b09d6fa003ffffff605463851463881800025c493ba8412003ffffff618288ab8ac37d180002574b91c24f8003ffffff62ae2f07207eb358000252583c11b31003ffffff63d75b936ee1bbf800024d6f53fe4bf003ffffff64fe13dc60663fa800024c42f3e9be3003ffffff6623e60e737698e800025aa8c3bc5c8003ffffff67518a09cb1bcdb8000255af0239652003ffffff687c62172283d348000250bc1cbe034003ffffff69a4c1b2111e5fd (Nat.shiftLeft 0xc7a507b2003fffffdde1125a6c9fe5b380005e0f351e7a8a003fffffde10205a3ac84f6f80005d45c643f2f3003fffffde3ec367472c385280005d2fa5f80046003fffffde6d4e7b387647d380005d6c167a924b003fffffde9c0853d7eb243b80005e0003c989dd003fffffdecb1134bd90b11280005d36e0f83ddc003fffffdef9acdab802ff7280005c70571cc998003fffffdf27e52a254230a680005baa69d65a27003fffffdf55ba8f9d7640e680005ae74356760e003fffffdf832e5a9582231980005a252cab81ef003fffffdfb040f8903b3cea800059bf6ef3fe91003fffffdfdd149758c7a29880005a2bf54ab679003fffffe00a3689d699f78780005aa9401d1ab5003fffffe0377eee92c3a70680005a30c8bf6eb6003fffffe064a2da3f3bdac6800059705e8ef69a003fffffe0915b139c6d5fc8800058b18d135139003fffffe0bdb3e429b38efe800058a30f5ce55b003fffffe0e9f93312e70dcc800058bd68584aa5003fffffe11663b625d1f23f80005800384c6f2d003fffffe14263d7e1a2f8ae80005744772e76c4003fffffe16e060d455ae5d58000568a5627ae35003fffffe1994b4c4ffa804e8000573d29df7ac6003fffffe1c4e31a75dbf12a8000569d5fff62c4003fffffe1f0376b054d4fd8800055e4b21b8bde003fffffe21b29ce20aa35b88000566fc3e49dd3003fffffe246562cb1ec860d800055fa8fb64fa3003fffffe2715e3ba53f274b8000554354c48840003fffffe29bffe5aa789a838000548d988043ad003fffffe2c646c6feac1906800053e14d03c3cb003fffffe2f035af0a5a941d800054ab36f36f93003fffffe31a8d898771cc80800053f6d07a6c1a003fffffe34488fc9050b0bc80005343ebd47f18003fffffe36e2af22900235e8000529285c513ea003fffffe3977449c3816867800051ef5d2c9086003fffffe3c069294902568b800052b7f96984d3003fffffe3e9c86b9d6ed60480005288047c0b3c003fffffe4130132a9e6fdbc800052dbd3fe44b0003fffffe43c7a15e1e22aa48000522b6fbdc2fe003fffffe4658fe3107345ae8000517c7e60e9a0003fffffe48e4e2cdaaf242e800050ceffec1622003fffffe4b6b5b757ab70d0800050229f4b2d76003fffffe4dec72837699a3e80004f784f953d70003fffffe506836cb0b7a03d80004ecf1ac04b4e003fffffe52deb038bf9a48d80004e27467dfb10003fffffe554feb1ea30e1c080004e2aa3ce8f7a003fffffe57c0937510f89a280004e5d1efcaa7a003fffffe5a34227979b3ac180004e986f59fc21003fffffe5ca835ea39ddba280004e9185a35608003fffffe5f1d6906203c1ba80004dea5ac035ac003fffffe618cbc8de5ab39880004d44951789ad003fffffe63f6e1f283c51d280004ca02baa00a4003fffffe665be3ff76cd2d780004bfd1eaf22b7003fffffe68bbcda3a422b6680004ca50570775d003fffffe6b20521f2be70c880004c3a25d5f549003fffffe6d82b6b542eb72780004b98024d97bd003fffffe6fdf777c716bb3280004af73641bf18003fffffe723731e23ab3fb380004baccdc04ee9003fffffe7494077322fa35680004b381778909e003fffffe76ee48539b78dee80004a982aa091a1003fffffe79430a553f8d26c800049f99083fafd003fffffe7b92d784334ec688000495c432ff3d4003fffffe7dddba555afa6ab800048c046104ed8003fffffe8023bd2ecb2c48c80004825905486ec003fffffe8264ea4e3fc80048000478c223153c8003fffffe84a14bfb929b16b800046f3f9147d78003fffffe86d8ebe60f0ca8f8000465d12347afe003fffffe890bd52bed7433e800045c76e11de0c003fffffe8b3a11e84afb4ad8000453306f1b26b003fffffe8d63aaa9d82091b8000449fd718b213003fffffe8f88aa11a42b7f88000440d7bdebf0b003fffffe91a9183e41d9dd48000437d1f4b1b94003fffffe93c503521cd15da800044541f5200a3003fffffe95e7405bc63c83d800043dbafd632ca003fffffe98066f92977bbf68000434b68070c2c003fffffe9a20cb860f13f69800042bc54ccb666003fffffe9c36ae4d10a527a800042a81f02a600003fffffe9e4b5dfb58fdff48000431f88198ee8003fffffea064e8c4d95481b80004290df2bbe6e003fffffea279705db2099fa8000436f82e15adb003fffffea49498cb093346e800042f2ab9683bd003fffffea6ac6f24c447b6a80004264749a7a57003fffffea8bf92e170a133e800041d7679af4e4003fffffeaace4f5c3774501800041653e670261003fffffeacd9275f2c4be1e8000423e80d809b2003fffffeaeeb7279aceff90800041b1d6f78588003fffffeb0f901ce8d78898800041fd1a803a31003fffffeb308556b30eb67a80004217d2cfca9c003fffffeb519a03567346cc8000418b27248543003fffffeb725fbe144072e28000410066d6c204003fffffeb92e01404a881b0800040766cea7040003fffffebb31b560ef76d3780004081c7ea66a5003fffffebd35352f388c82d800040e1555ef093003fffffebf3ccab0799683a80004057f5095a9d003fffffec13f8c1dceaf1e980003fcf6b2cddf1003fffffec33e08426a8472e80003f4804fb6619003fffffec538492760b2d4a80003ec15edf3869003fffffec72e567c3e8b69d80003e3c911041d6003fffffec9203cf67e84d0d80003db87e968355003fffffecb0e018c3a5ac5680003d358365ae55003fffffeccf7ae46d66cea980003cb399fb31a5003fffffecedd4bc28dc7d1580003c32c342f6da003fffffed0bee2883169c7c80003c3fefe00628003fffff 16384)) (Nat.shiftLeft 0x80007d887db4e745003fffffca76eb304d59568780007dd5003cd34d003fffffcab5cd6eb32a33e780007d2064cbe9e3003fffffcaf46cb505c3e45180007c52e1908937003fffffcb3289da2648a2b980007c979c1d4738003fffffcb70e1d93dbcd0e680007bcf867d26a2003fffffcbaebcc15e74149880007c1118485de3003fffffcbecd20c02db613480007c548ad92bdd003fffffcc2aee9a4eb7965680007b8ac59b6f04003fffffcc68c08b7b249b5080007bbd45991be8003fffffcca6902cbc9b699d80007b05e5ce74dd003fffffcce421bce921752b80007b1b7c1e1583003fffffcd219ea51c07347480007a854bd36c6b003fffffcd5ef1dd7c7f348c8000797cd54986f7003fffffcd9bb03bdf46a82f800079ddd417046e003fffffcdd895237e3a2aba800079005bafebd7003fffffce151e3661b4fd0580007922a6cd42ed003fffffce519f2da9e27a6b800078f608b31276003fffffce8e1a77b9ee2b6f800079ed628940ae003fffffcecb0fbc5edb06278000799de224afde003fffffcf07ef3f662ce81480007898916e8873003fffffcf443bb99167740b8000779495b71d6f003fffffcf8005f2cc7933f5800077d25b9ebc7b003fffffcfbbe0bfd74fafc88000772154a74b7a003fffffcff77f37f0cfcfd7800076e760626b5f003fffffd032e26689c19abc800076b0eb470f52003fffffd06e4b21b9ed5123800075b13b0f3498003fffffd0a923aed5e49764800074b3b19a2c62003fffffd0e37d960de9f971800073b86a3f01f4003fffffd11d59c017893679800072bef770b1a8003fffffd156b932aba21ef78000734b5020a521003fffffd1905abadf92f4b0800072e6f8c5cd24003fffffd1c9c139f4ed7d08800073c6cbb54020003fffffd203a3f11e93ea368000738dd544893e003fffffd23d7aac5e4188a2800073ee1124542d003fffffd2776665a679eac88000732b2ac93ec1003fffffd2b106912484fa5a800072337859e754003fffffd2ea204e82df25b68000713d0e35a9e4003fffffd322bf00cb7b82348000704a44795c93003fffffd35ae45efe4e29b480006f58ba4fdd1d003fffffd39290bbd5348a5080006fcbaf2e39f9003fffffd3ca6cedc32d517c80006f0763cef7ec003fffffd401f980b146f9bb80006e18a431e1f5003fffffd43905d3f8eb1efb80006d2be6417ce5003fffffd46f9bc8f95a9f4980006cf1bd92df90003fffffd4a60598033176c880006db9f52aeb3a003fffffd4dce1cd05c9c87e80006d87062415e6003fffffd513b4477a11dabc80006db31ba0b16c003fffffd54a7e5856c7e02280006d3dc4d8fd71003fffffd5812bd9e40b41d580006c5329c6486d003fffffd5b75572790c2abc80006cd05c34bbba003fffffd5edb4577b18e5c480006d88c77f5e7c003fffffd6247b55b3a50c7380006cafd6a6d6ef003fffffd65ad78f8d79891980006bddc8db4024003fffffd690c1a191a0066880006c6bfda826ae003fffffd6c6fd3bd5c1237180006b836b42466c003fffffd6fcbf410e6adaa680006ac6692c6ca3003fffffd7321a51f63850ec80006b443d4725ed003fffffd767c53cd134676480006a5e40e1bdc6003fffffd79cf4abfa400eea8000699a38813ecd003fffffd7d1bb1c79b018bc80006a23b0af1b4f003fffffd806d45835db4873800069402a8a1b99003fffffd83b74c16f4a857c8000685f465f7381003fffffd86fa491ea996c8f8000677facc7daf1003fffffd8a364641f16188c800066a1ae362e76003fffffd8d6b548232383d48000672300146f12003fffffd90a3c98112741ab800067b6d9a129b3003fffffd93e13bf07f58181800067214da9e69d003fffffd971b0b33b89d0fb80006643e16178c4003fffffd9a4d2d1051b6cd680006645eea4d65a003fffffd9d7e7a7ed6553c9800066194645637e003fffffda0b0239c042a36c800065c5a1589df9003fffffda3dd7346f309faf80006645722f2c24003fffffda70fa75be369ea58000669e8a33821f003fffffdaa456d68890a7af800065c38854feba003fffffdad738b3b38777c18000665f79231969003fffffdb0a6296eb69340a800065992213d364003fffffdb3d33cf245f6e84800064bf3893172c003fffffdb6f93a0cef35be3800063e8642db5ce003fffffdba187f4503f2f0a80006312bd4337bc003fffffdbd311674b5ad8298000623e5536fee7003fffffdc0430bc546236b58000616cb3c8c433003fffffdc34e72ef124e313800061f1617541cd003fffffdc65d4db3217b11b80006153a3728cb9003fffffdc9688d592bf72c48000608429a1af8b003fffffdcc6cb1666f5a36080005fb5cdaecef7003fffffdcf6a604bcd91f8a80005ee925e330c2003fffffdd261a92e0f214fe80005e1e319cde65003fffffdd5529c10f2028f680005d54501bfae0003fffffdd83d41cef9ba88c80005d1e190521a8003fffffddb2568d721d257e80005d6a 32768))
def hiLineW_q99 : ℕ := (Nat.add (Nat.add 0xed303b91ca50e83080003ca28088bda7003fffffed4eb23eed83fc8d80003c21ced64ebd003fffffed6cc3724de90cd480003ba22d3f8fbc003fffffed8a94d5c961db3780003b23997f1ba0003fffffeda826eec317d86880003aa6100cc4eb003fffffedc57a449d75350780003a2995f8b04e003fffffede28f58faa6e598800039ae1e90fe02003fffffedff66b28e98a86a80003933a7de06b0003fffffee1c00d2627892a2800039615c270888003fffffee388a289dc090fe800039baf5c07a4e003fffffee558ee73487986c80003940770541b1003fffffee722f6a81fe1049800038c6fb554785003fffffee8e9330e1ccf02b8000384e8379198e003fffffeeaabab92460a952800037d7073a54af003fffffeec6a682b1c729798000378c7a4a2cde003fffffeee25c592c94c2068000386457d6cb3b003fffffeefe9f429037ad1f800037ecbef0a05d003fffffef1a95e939424a37800037761c96abe5003fffffef36513e1b3c6c68800037007b113d1e003fffffef51d1c1a061aa078000368bcf201716003fffffef6d17ee95cecf518000361819b790fd003fffffef8824403d490236800035a558d3b7ec003fffffefa2f730df93778e800035338a75d19b003fffffefbd9139c1e21dbc800034c2acb1975e003fffffefd7f2d32cf756f480003452dc6718c8003fffffeff21c83bf9720c98000355c2804d1f5003ffffff00ccb9dc138ee1b800034eb027209c5003ffffff0274161e027f4538000347acf056a17003ffffff0417f0bb2e81ac4800034b5daad5491003ffffff05bb1c4bd163e3480003513c7aa0846003ffffff07663b7016d3dbe800034a34599003c003ffffff090b59bf3ca9e5980003433b74cf54d003ffffff0aacfb92c1b7f26800033c50e6f9d0f003ffffff0c4b2816944021b80003357556ad90c003ffffff0de5e6c92e1c949800032ea7df83111003ffffff0f7d3eb7e38988b8000328894d3fe8d003ffffff111143b093fa1288000338a834a4c00003ffffff12adde20fde735b8000331d61ac3de4003ffffff1446cd4322e5cb2800032b1039c5520003ffffff15dc58c99158419800032459ed7b181003ffffff176e89abb3a0dc0800031db1698ed9e003ffffff18fd664326425f6800031717252ee44003ffffff1a88f5b00d9b02c80003108ad19649c003ffffff1c113eea9057bca800030a0c51dfc57003ffffff1d9648f5c70b31180003039b88c6104003ffffff1f181a7b21245e280002fd392e67ccc003ffffff2096baca4afda4080002f6e274816e6003ffffff22122f4b603510d80002f1047aa48fe003ffffff238a87d28f30b568000301b7ad874d6003ffffff250b93b3949a20180002fb5919ef9ac003ffffff268943f1b43a5ca80002f5082a92348003ffffff2803cbaf97d789e80002eec48f502f2003ffffff297b31b06374bda80002fa343f33f10003ffffff2af662ef26b62ce80002f99149f5b97003ffffff2c750a0f8b46b7280002f344b2f46e1003ffffff2deeb009b5f739080002ed059751fae003ffffff2f653686a5293b180002e6d3aa46138003ffffff30d8a3ec84f7c5d80002e0ae9e43691003ffffff3248fedd8cb879480002da97d980e6d003ffffff33b64e62c8fbf5780002d48bb1e330f003ffffff3520973f466063d80002ce8d6a2a7ec003ffffff3687e17e84dc18380002c89bc859378003ffffff37ec32ccbf210d380002c2b6b19863c003ffffff394d91a049452d180002bcde0b53f11003ffffff3aac0400a3da27f80002b7118a71ffd003ffffff3c07901958fa6c880002b1dc0a6cbff003ffffff3d6046c06cfd7cb80002c2d1d4aa0e2003ffffff3ec1ecb2005affb80002bcf988d2d67003ffffff40206ce498e855480002b72dc23d493003ffffff417c072c42a6d3680002b16e357983b003ffffff42d4c18d53a590a80002abbba0bee85003ffffff442aa2b4d13051d80002a61363316c9003ffffff457daf33334d54280002a077ba5b256003ffffff46cdee415cc0656800029ae816ca0d3003ffffff481b658f05d7df38000295642f37a0f003ffffff49661ac9466c389800028febea54574003ffffff4aae13da255e148800028a7ed59f42c003ffffff4bf3566e37fef2080002851d85820bd003ffffff4d35e8577f020ec800027fc7977d571003ffffff4e75cf4315b2315800027a7cebe14dc003ffffff4fb310d1bb3809b80002753d6b83df3003ffffff50edb281188752c800027f0d363dbcc003ffffff522ad455d251ae08000281d72c69b97003ffffff536e1bbd72f5126800027c88b442f80003ffffff54ac632da1688798000277459e90131003ffffff55e8090bf6e2e0980002720d70963b2003ffffff572112cd3464bf8800026ce135c04cf003ffffff5857866947a87518000267be66899b4003ffffff598b6839609a6b38000262a6f9c408e003ffffff5abcbeab6a3d01b800025d9a7b48139003ffffff5beb8ed79fcf06580002589871abf32003ffffff5d17ddf8f2a66e78000253a12a739ec003ffffff5e41b17020b440e8000254bac64f1c8003ffffff5f6a111e66de2568000260c56ea7ec1003ffffff609c714c8864852800025bbd9fb1bf7003ffffff61ca5303051bc638000256c03b34b35003ffffff62f5b6018afb15e8000251cd8d4dee0003ffffff641e9fa234cd08b800024ce54ec6b72003ffffff6545151d963de6b800024bce5bb21e8003ffffff6669955ac3693a7800025a1f8d7c46b003ffffff67980ddf872d11c800025526741a9f4003ffffff68c2a3f304c676a8000251442e6fcfb003ffffff69eac6aa898da13 (Nat.shiftLeft 0x49f64c17003fffffddea22d9cc19c0ad80005dfdb6d5cd1c003fffffde192caa2be0878380005d350055d481003fffffde47c7a9bcaa3e3b80005d1faa0ce5ec003fffffde7632a96abe09b580005d5cd50004ac003fffffdea4f6e2e8fc0f7580005deec558cc22003fffffded3fdb5ed0f45eb80005d2657c640dc003fffffdf0291619a706a8c80005c5f312ebe55003fffffdf30c1605f3ca33680005b9a229a6210003fffffdf5e8eef3aaa51bb80005ad63c19928c003fffffdf8bfa6aa4945f7e80005a1431d9e293003fffffdfb904ff4876e81c800059afe8985346003fffffdfe5c2c321fc2ffc80005a1b1e2ae508003fffffe012eb1ad3ea7d6f80005a9a7c7e34d1003fffffe04021e2ca55aa9f80005a20155a277e003fffffe06d47ffe8065de98000595fb7b0b022003fffffe099f853e1517e5d800058a0f2c818c2003fffffe0c649446017fc2980005893de033443003fffffe0f26e5e9a04ea2e800058acebf67576003fffffe11ee9e90b82f600800057efb02ead2b003fffffe14ae23bc931aa96800057341447098c003fffffe1767cbc11a7a5b380005679fffa0c07003fffffe1a1ba31345b057f8000572e453ebb3a003fffffe1cd47a85aa2f0308000568d280c822a003fffffe1f89763f7e283c3800055d48d44eda7003fffffe223821e59e1467980005661c224f5a9003fffffe24e9cc74f307b16800055ea89428a7f003fffffe279a7cbc4d6209380005533551fec3d003fffffe2a441e8bc802a608000547dac1dc7da003fffffe2ce813034339415800053d38701a38a003fffffe2f8679f287e35578000549b6307d3f1003fffffe322b96277db7a1c800053e70fdfc4cc003fffffe34cad5a85de1dcd800053343858a2c0003fffffe37647e5de7aa5be80005282d956bd92003fffffe39f89c0c54be1a6800051e1ca7bb176003fffffe3c875b0206d6aae800052a87245fcf1003fffffe3f1cf94afedc36c80005279e40a6808003fffffe41aeb0cf79d09f5800052cc6bf37d06003fffffe4447315b89294468000521c0ed22fbe003fffffe46d8189d95b088d8000516d2ad444b1003fffffe496388c92ec7b04800050bfb9caad71003fffffe4be98d45645389180005013d8b466ea003fffffe4e6a32d697e569680004f69246410fa003fffffe50e5815d9bbdcad80004ebff6d597be003fffffe535b87af5b5f07380004e1836630794003fffffe55cc4fd6a462f0580004e1d009dde0a003fffffe583addd66ab407c80004e4e2889fabd003fffffe5aafab43ebb902380004e8ae66a358d003fffffe5d21a8fede57e0980004e82af0f9007003fffffe5f9816a107438c880004ddb91c40ffd003fffffe6206f98ec7cf7c280004d35d3add662003fffffe6470ae7e6c8b8cd80004c91780744db003fffffe66d5409b3fc01e980004bee78c935bf003fffffe6934ba97f05b8f780004c97c80a6c00003fffffe6b9843b2181d81c80004c2b99fee649003fffffe6dfacd86e9a8efc80004b8984591fa8003fffffe70571fe8cd7ee7b80004ae8c630f4f4003fffffe72ae6c3355408c580004b9fcc2dd624003fffffe750a6d6ab2939b480004b29c7eb117b003fffffe7764af8fbd8998680004a89e2de11ba003fffffe79b904b0357c377800049eb508d8bc2003fffffe7c0865499bfd1ff8000494e11457bc0003fffffe7e52dbdbcb8c962800048b21c21c2c1003fffffe809872b79bbfe448000481774740b9d003fffffe82d93448dc071c28000477e14823cff003fffffe85152acddcbe3c5800046e5f98c6623003fffffe874c606e1afb9c98000464f20eb4066003fffffe897edf247cc0588800045b984e0899a003fffffe8bacb0eda08e3bf8000452525d944a3003fffffe8dd5dfcadb611b4800044920458fad5003fffffe8ffa758fadd0a39800044003fbc8235003fffffe921a7d20cd2d9498000436f6317ca5b003fffffe9435fc9ce7500bb80004447ca79e0be003fffffe9657977e833d802800043ce0eda310d003fffffe98769ff10e613f08000433dd5805010003fffffe9a90941b5b0ed39800042aeca9fd43b003fffffe9ca60fe2a89738b8000429bfe57f14e003fffffe9eb8c955225b8dd80004312193d8d2a003fffffea0d383c89c159ec800042837ed532e6003fffffea2e7a527070e4e88000436378c68287003fffffea5023fbb358465f800042e566b359a2003fffffea719e0340c0f21480004257383c0648003fffffea92c9f5344a06a1800041ca39d26302003fffffeab3af67315105ef80004159d9f547f0003fffffead45236e7e9ee2180004231688f76ac003fffffeaf5758908bbc2f9800041a4c72ccab1003fffffeb164842a24a9705800041f174d5cfaa003fffffeb371a7a1ea41ba98000420ae4f96c91003fffffeb584641413028fe8000417ec974f9c9003fffffeb7905f9b2ef66cc800040f390503a4f003fffffeb998002c8e782b0800040699f0b6031003fffffebb9b524b933c7a8800040765c868e86003fffffebd9cb21c7749e6e800040d506552d0b003fffffebfa5ae4cadf56538000404b4bc61f25003fffffec1a80cfea0a4d4080003fc2d0c989b9003fffffec3a628972a5176b80003f3b735d8f35003fffffec5a0093970b181780003eb556de54ec003fffffec795b8ea636a0f880003e3010f3f869003fffffec9873d501c876f980003dac074e5e98003fffffecb74a289cbb535c80003d2914e67fb6003fffffecd5df025650b00080003ca73a914def003fffffecf432ee3b23f54d80003c2672e32df6003fffffed124674113b683e80003c3500fa0d85003fffff 16384)) (Nat.shiftLeft 0x80007d71999eb472003fffffca835b330fd1ed3080007dbea6a86a9f003fffffcac2223c936090cf80007d08b3409378003fffffcb00bef50296c55880007c3cb0000687003fffffcb3ecb88dce5e3e080007c8016acd185003fffffcb7d1e91ab42066080007bb980f3a6a1003fffffcbbae8616628867480007bf9b8fa65cb003fffffcbf8f9609a12958380007c3ea93dc530003fffffcc3705a077f17ab380007b738cc91164003fffffcc74d2a335b1bcba80007ba8b2731024003fffffccb290b314a5f3cd80007af03b4a1ceb003fffffccf01f1ccff465ca80007b07684937a4003fffffcd2d86d230dccc1880007a6e66c4cbe5003fffffcd6ad9d81bff726f80007965d20b1ca4003fffffcda78d803661d68d800079c87adc6858003fffffcde464b12622d097800078eac90c8961003fffffce20e7253fb761ef8000790ee3b2fd9b003fffffce5d53fe1a2fc5dd800078e0ec216e08003fffffce99c365d9fb31cf800079d860d63e4e003fffffced6a9242796a6d380007988d65798f3003fffffcf138f9b62db277a800078824ab50d2e003fffffcf4fd13cc578cb268000777e5d81fa79003fffffcf8b911d625fe414800077bee9374e8a003fffffcfc75a98c653acef8000770b44c5d113003fffffd002f61cd617a93a800076d3da6da71e003fffffd03e3d7b81bbe1948000769afdc5ed32003fffffd079adf25a21b0bd8000759b62a1d4eb003fffffd0b47c51415a5a5d8000749de82ba481003fffffd0eecbf2ff9b46b7800073a27be48936003fffffd1289de41439de38800072a94c3ec69e003fffffd161f334ef68caf58000733700e74550003fffffd19b89ac0a148bf5800072d2e13bf726003fffffd1d4d838cd7e8c26800073b3c4f64380003fffffd20eae9315238eee800073787b887061003fffffd2488de8ddc58564800073db770502e8003fffffd2826afe30a448b980007315fac857e9003fffffd2bc0662981004eb8000721e57c2c6c9003fffffd2f516359dd584fa80007129279c0630003fffffd32dab6ec7b0b6118000703543258164003fffffd365c684981a331180006f43c8b8915b003fffffd39d690be455dd3680006fb9777a70ac003fffffd3d5374e510a4d4680006ef296918a89003fffffd40cbebe9f71d4dd80006e03ed059af5003fffffd443c155861f4cc780006d173efe7c03003fffffd47a4d940df969f080006cde89a42cc1003fffffd4b099b3ae6143df80006da78d6b16ed003fffffd4e76d3c014da0b080006d72989244ed003fffffd51e4a20f30ae4af80006da028e5bb45003fffffd554fc3822763cf380006d297c4d0106003fffffd58baf14bdc1fccd80006c3ef1785294003fffffd5c1cf2947dad50180006cbd998ff964003fffffd5f8213fc106800180006d75f725c096003fffffd62ee0fdb1378d6680006c9cb47d7d43003fffffd6653648995dbac980006bcc1ec1bb89003fffffd69b14aa4ef1a00580006c58faaa76a1003fffffd6d149a2a5feffde80006b707d3e0ddb003fffffd70702576d96fd4f80006ab4eb11277c003fffffd73c4faf2f3b097c80006b316ca802be003fffffd771f6431e005c6b80006a4b78ffebc2003fffffd7a71c75d61858a280006988e66c0f61003fffffd7dbd60b169103b280006a113cea8f1d003fffffd810ea5102510f568000692dcf11995b003fffffd84581a4470053938000684bf0d15871003fffffd879a807d878f8a48000676c36aa838b003fffffd8ad5ebd1841609e8000668e7a9d1b27003fffffd8e0a68ad9b7d1bb800067114116c95c003fffffd9141f7a6bdeb287800067a52fe7b94b003fffffd947eb3c7043c18b8000670e5074aa46003fffffd97b87f9085aacfd80006631b7a5efd6003fffffd9aea163580cf901800066357b4449dc003fffffd9e1983c1424b5278000660675065daf003fffffda14bf53ad307d3a800065b4474e1dd8003fffffda477983694bba11800066342711c801003fffffda7a9b5e4e1498ad8000668cb4037517003fffffdaadfab0c0a9d388800065b0ffb96be0003fffffdae0d3a0d75080338000664e468bb757003fffffdb13f3707739515a80006586badddfca003fffffdb46bdc8b532e0fb800064adcd2412f9003fffffdb79153acc373fc5800063d62022e2ea003fffffdbab00b0bed436a8800063007e8341d3003fffffdbdc817970d31e568000622ce2674ac6003fffffdc0d9872abf6a45a8000615a98855f7f003fffffdc3e462a07355323800061e0b98e4f71003fffffdc6f24f0ed9c279c800061428adecf4f003fffffdc9fd781dd332161800060723c29e9c4003fffffdcd01103a500145a80005fa3ec0629a3003fffffdcffe37dc92501c880005ed756343773003fffffdd2f4fabe0ca0d1d80005e0c73f3659a003fffffdd5e5667ba6d317880005d4385885920003fffffdd8cf8ab002c3f0180005d0dd748829e003fffffddbb5d34dd2ffbfe80005d5b 32768))
def lastLoV_q99 : ℕ := 77371248584561911934139486
def lastHiV_q99 : ℕ := 77371248588234152587240184

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 25 5 60 regW39 lastLoV_q99 lastHiV_q99 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 25 5 60 regW39 loLineW_q99 hiLineW_q99 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 25 5 60 regW39 loLineW_q99 hiLineW_q99 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 25 5 60 regW39 loLineW_q99 hiLineW_q99 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 25 5 60 regW39 loLineW_q99 hiLineW_q99 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 25 5 60 regW39 loLineW_q99 hiLineW_q99 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q99 : LinSpec 99 25 5 loLineW_q99 hiLineW_q99 lastLoV_q99 lastHiV_q99 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 99) (qMulV := 1) (cMulV := 1) (E := 25) (E0 := 5) (phi := 60)
    (regW := regW39) (loLineW := loLineW_q99) (hiLineW := hiLineW_q99) (lastLoV := lastLoV_q99) (lastHiV := lastHiV_q99)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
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
end O08DMod99.Q99
