import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Product
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankA
namespace O08DMod85.Q85
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
def res (i : ℕ) := ([1, 3, 9, 27, 81, 73, 49, 62, 16, 48, 59, 7, 21, 63, 19, 57, 13, 39, 32, 11, 33, 14, 42, 41, 38, 29, 2, 6, 18, 54, 77, 61, 84, 82, 76, 58, 4, 12, 36, 23, 69, 37, 26, 78, 64, 22, 66, 28, 72, 46, 53, 74, 52, 71, 43, 44, 47, 56, 83, 79, 67, 31, 8, 24] : List ℕ).getD i 0
def dl (i : ℕ) := ([0, 0, 26, 1, 36, 0, 27, 11, 62, 2, 0, 19, 37, 16, 21, 0, 8, 0, 28, 14, 0, 12, 45, 39, 63, 0, 42, 3, 47, 25, 0, 61, 18, 20, 0, 0, 38, 41, 24, 17, 0, 23, 22, 54, 55, 0, 49, 56, 9, 6, 0, 0, 52, 50, 29, 0, 57, 15, 35, 10, 0, 31, 7, 13, 44, 0, 46, 60, 0, 40, 0, 53, 48, 5, 51, 0, 34, 30, 43, 59, 0, 4, 33, 58, 32] : List ℕ).getD i 0
def G : GroupSpec 85 :=
  mkGroupSpec 64 res dl (gopRect 16 4) (cdivRect 16 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

def layout : Layout G := ⟨16, 4, by decide, rfl, by decide, rfl⟩
theorem res_lt_all : ∀ c < 64, res c < 85 := G.res_lt
def slotIdx : List ℕ := [36, 38, 43, 56, 96, 90, 73, 82, 48, 72, 80, 41, 51, 83, 50, 78, 46, 65, 60, 44, 61, 47, 67, 66, 64, 58, 37, 40, 49, 76, 93, 81, 99, 97, 92, 79, 39, 45, 62, 53, 87, 63, 55, 94, 84, 52, 85, 57, 89, 70, 75, 91, 74, 88, 68, 69, 71, 77, 98, 95, 86, 59, 42, 54]
abbrev E_85 (u : ℕ) := { x : ℕ // x = O08DHist16.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_85 36 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (36) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_85 38 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (38) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_85 43 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (43) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_85 56 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (56) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_85 96 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (96) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_85 90 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (90) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_85 73 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (73) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_85 82 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (82) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_85 48 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (48) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_85 72 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (72) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_85 80 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (80) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_85 41 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (41) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_85 51 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (51) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_85 83 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (83) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_85 50 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (50) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_85 78 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (78) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_85 46 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (46) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_85 65 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (65) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_85 60 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (60) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_85 44 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (44) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_85 61 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (61) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_85 47 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (47) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_85 67 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (67) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_85 66 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (66) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_85 64 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (64) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_85 58 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (58) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_85 37 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (37) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_85 40 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (40) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_85 49 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (49) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_85 76 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (76) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_85 93 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (93) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_85 81 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (81) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_85 99 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (99) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_85 97 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (97) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_85 92 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (92) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_85 79 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (79) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_85 39 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (39) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_85 45 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (45) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_85 62 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (62) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_85 53 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (53) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_85 87 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (87) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_85 63 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (63) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_85 55 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (55) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_85 94 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (94) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er44 : E_85 84 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (84) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er45 : E_85 52 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (52) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er46 : E_85 85 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (85) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er47 : E_85 57 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (57) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er48 : E_85 89 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (89) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er49 : E_85 70 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (70) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er50 : E_85 75 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (75) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er51 : E_85 91 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (91) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er52 : E_85 74 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (74) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er53 : E_85 88 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (88) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er54 : E_85 68 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (68) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er55 : E_85 69 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (69) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er56 : E_85 71 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (71) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er57 : E_85 77 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (77) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er58 : E_85 98 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (98) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er59 : E_85 95 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (95) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er60 : E_85 86 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (86) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er61 : E_85 59 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (59) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er62 : E_85 42 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (42) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er63 : E_85 54 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (54) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | 60 => er60.1
  | 61 => er61.1
  | 62 => er62.1
  | 63 => er63.1
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 64 → rowExp c = O08DHist16.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | 48, _ => er48.2 | 49, _ => er49.2 | 50, _ => er50.2 | 51, _ => er51.2 | 52, _ => er52.2 | 53, _ => er53.2 | 54, _ => er54.2 | 55, _ => er55.2 | 56, _ => er56.2 | 57, _ => er57.2 | 58, _ => er58.2 | 59, _ => er59.2 | 60, _ => er60.2 | 61, _ => er61.2 | 62, _ => er62.2 | 63, _ => er63.2 | _ + 64, h => absurd h (by omega)
set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 64) :
    rowExp c = packed 24 n1 (fun i => count 85 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 64 0 (fun j => decide (slotIdx.getD j 0 < O08DHist16.unitSlotsA.length ∧ O08DHist16.unitSlotsA.getD (slotIdx.getD j 0) 0 = 76 + res j)) = true := by decide
  have hm := (allRange_eq 6 64 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DHist16.expRowA_eq_packed (slotIdx.getD c 0) 85 76 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DHist16.slotVal_q85 s sz _ (res_lt_all c hc))
set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 64) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 85 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]


noncomputable abbrev z1 : ℕ → ℕ := rowExp
theorem good1 (N : ℕ) : Valid G 1 N z1 := fun c hc => by rw [show z1 c = term G 1 c from eval_rowExp_eq c hc]
def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 85
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 85 2 43 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 85 3 57 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 85 7 73 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 85 13 72 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 85 11 31 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 85 19 9 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 85 23 37 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem scan_ok : fastScanW 32 14 85 46410 [2, 3, 7, 13] 144 147408 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 85) (t : ℝ) :
    O08DDensity.points 85 (1 * O08DLogShort.wheel) a t = O08DDensity.points 85 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 1 ∣ 85)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 85 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (85 : ℕ).totient)) (26 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 85 85 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 85 170 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 85 510 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 57) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 85 3570 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 85 46410 rank4Q :=
    O08DEndpointRank.extend (p := 13) (z := 72) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 85 46410 ((144 : ℝ) / 46410) ((147408 : ℝ) / 46410) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 3, 7, 13]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 11) (by decide : (11 : ℕ).Coprime 46410)
    (by decide : (11 : ℕ).Coprime 85) (by decide +kernel : O08DDensity.Invertible 85 11) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 510510)
    (by decide : (19 : ℕ).Coprime 85) (by decide +kernel : O08DDensity.Invertible 85 19) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 9699690)
    (by decide : (23 : ℕ).Coprime 85) (by decide +kernel : O08DDensity.Invertible 85 23) hb2
  have hW : 9699690 * 23 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (85 : ℕ).totient = 64 := by decide
  have hrho : ((144 : ℝ) / 46410) * (1 - 1 / (11 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (85 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((147408 : ℝ) / 46410)))) ≤ (26 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 85).all fun a => !decide (a.Coprime 85) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 64) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 6 * (O08DLogShort.wheel * 64))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 85 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (85 : ℕ).totient)) (6 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 85 85 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 85 170 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 85 510 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 57) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 85 3570 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 85 46410 rank4Q :=
    O08DEndpointRank.extend (p := 13) (z := 72) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 85 510510 rank5Q :=
    O08DEndpointRank.extend (p := 11) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 85 9699690 rank6Q :=
    O08DEndpointRank.extend (p := 19) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 85 223092870 rank7Q :=
    O08DEndpointRank.extend (p := 23) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 223092870 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 85 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 64)) (E0 := 6) (by decide) hrw ep_ok
  have hphi : (85 : ℕ).totient = 64 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep
def loLineW_q85 : ℕ := (Nat.add (Nat.add 0xed29cc64c2305bfe80003caf310d5969003fffffed482c092e40afc680003c2e760a6341003fffffed66434e6126383f80003baecb161dda003fffffed841ab79033369880003b302e037863003fffffeda1b2df14e2434980003ab2a699e2b0003fffffedbf0c39840b824a80003a361118cc0f003fffffeddc2742cd038187800039ba90442684003fffffedf9049c9ae49a3780003940219fb5f6003fffffee15a4b38a6a5dc28000396c16cae1fd003fffffee3252b2a8ca0c12800039c73febf844003fffffee4f3dfa32fff1e58000394cb7bf3bae003fffffee6be461df54506e800038d3325f8754003fffffee884e052a2074758000385aaa8f5f1a003fffffeea47b656822d4be800037e324ab9c6d003fffffeec06d035afea83d8000379698e6fda0003fffffeedc319b34c610ba8000387063fd148b003fffffeef870bca1e689ea800037f8baf90f63003fffffef146d1e222085e58000378215511f23003fffffef302e396b8d09658000370c63b8bc7c003fffffef4bb474c27c531980003697ae035d3e003fffffef670055eacaa34480003623eed5df6f003fffffef8212576f87ac10800035b12438b8c4003fffffef9ceaecbb60f8888000353f4c145f74003fffffefb78aa38e6e5794800034ce6463c2e0003fffffefd1f1dfa71a284e8000345e1d9a0431003fffffefec210c3545709880003567c79d2254003ffffff006d53e654fa0ba800034f6983f442a003ffffff02150932229b4d6800034865485663d003ffffff03b93c87d635d4b800034bfbb4c9a57003ffffff055ec39916b80418000351f34e6f1a3003ffffff07082dce233e3df800034aeaf5503aa003ffffff08ada3e39bb12e78000343f109d4d9a003ffffff0a4f9d053826cfb800033d06430ef0c003ffffff0bee20d9e848725800033629ad884e4003ffffff0d89364b886e883800032f5bfc8bba7003ffffff0f20e4e0771c0c780003291ca20871f003ffffff10b55732e6cc35880003395acae9d10003ffffff125226a2fa1e29880003328384aae55003ffffff13eb6a0589e04c6800032bc18ec4e3f003ffffff15814c21afa695b80003250a39a6946003ffffff1713d1dbd46dac3800031e6179e5a0e003ffffff18a3034cdccdf708000317c693ef1e5003ffffff1a2ee73df23b7098000311399eb5318003ffffff1bb784994b65e23800030aba7bb7594003ffffff1d3ce27c80eadd58000304490f4bd7b003ffffff1ebf07a8b5a73a880002fde2342b5c5003ffffff203dfa3d3e16aad80002f78f1ac99ef003ffffff21b9c30b37cbf6380002f190e796376003ffffff23327b22d02e26d80003026260b8fb3003ffffff24b3c2b16ae418b80002fc038ffa94b003ffffff2631c52d6a9268c80002f5b1fa758f1003ffffff27ac9eb7c4c142b80002ef6db9d2898003ffffff2924563b1a3f34880002fac2c9b3673003ffffff2aa1457395c596d80002fa38e550538003ffffff2c1ec6bab42d76480002f3ec0ffa0cb003ffffff2d98bd0d8ca3a7980002edac504704f003ffffff2f0f94345b1fa5780002e779bd7971c003ffffff308351a30e17df080002e154715cf3e003ffffff31f3fc76745552080002db38a95602a003ffffff33619a3f2fa0b5e80002d53038750ed003ffffff34cc33a13a9eb9c80002cf314a004e6003ffffff3633ccd27dea70980002c93f00963c1003ffffff37986cdda8ac0fb80002c35942331e7003ffffff38fa1a237372d5b80002bd7ff443032003ffffff3a58daa6f62392b80002b7b3315e09c003ffffff3bb4b4d3f38ed9f80002b25e92c042f003ffffff3d0dcc9d198b5d280002c371e60a25b003ffffff3e6fa2ac27f0a9880002bd9957e3d06003ffffff3fce6ff25fce27180002b7cce870e29003ffffff412a56f4421896580002b20cb2c67a0003ffffff42835dda7f6957880002ac55cc76977003ffffff43d98a2ee1b18fb80002a6b08e95e44003ffffff452ce3bb4f6885c80002a114a19653f003ffffff467d6ea1eaed0ef800029b8454244c1003ffffff47cb30f955103278000295ffc2a809b003ffffff491631d8a9a274e800029086d2fc0df003ffffff4a5e75e4073b198800028b1a2f65000003ffffff4ba40366b7182bc8000285b7e4b2570003ffffff4ce6dfcb0d89bf08000280614bcb0bf003ffffff4e2710f579d98e8800027b15f543b57003ffffff4f649c73bace4bf8000275d5c846f73003ffffff509f87da9712205800027f8b9abd1f7003ffffff51deedef168b94280002826e51ee770003ffffff53207a0cf71cbd6800027d1f9437da8003ffffff545f0a51e6876c58000277dbd2678d2003ffffff559af8c33b5977c8000272a35df387f003ffffff56d44aeafeb1eb3800026d732e03335003ffffff580b05bcbd71978800026852faa9262003ffffff593f3050812643580002633b467751d003ffffff5a70ce83c6b7f66800025e2e1adb63a003ffffff5b9fe6154da346580002592bc9c2ffa003ffffff5ccc7c6e8ac59af800025433d3a8399003ffffff5df696da80246d1800025533491926d003ffffff5f20de012473768800026156dc21103003ffffff6051d9f1c0f2bc2800025c4e608ea74003ffffff618001aa99fcae3800025750b35a186003ffffff62abaa97aae2e1380002525d570c418003ffffff63d4d9afcbefe6e800024d74685b9ff003ffffff64fb9484901e67a800024c43642eb23003ffffff662166f3843609d800025aadd202fe1003ffffff674f0d75c05658c8000255b409e2cc3003ffffff6879e806f9ac57d8000250c113de583003ffffff69a24a204cb1db4 (Nat.shiftLeft 0x29849268003fffffdde0bf1ac94a8c4d80005e0fe54777e8003fffffde0fcd666669d25d80005d4675ce32d7003fffffde3e70cb35dc8b1680005d3005e2d012003fffffde6cfc0f5fc7230780005d6c75d4c4b3003fffffde9bb62450415b3380005e00b153787c003fffffdecabf4facbf2f5a80005d378de36f00003fffffdef95b4c14509cf680005c7103693d41003fffffdf2793f1a9071dc780005bab154f2682003fffffdf5569acd3ea6da980005ae7ee3084ee003fffffdf82ddcd3bad9f7980005a25d6e6d354003fffffdfaff0c03d1e08e7800059bfc9c2afac003fffffdfdcc48cacba317880005a2c9e1c0b94003fffffe009e6d3ad0d404f80005aa999c4bbe3003fffffe0372f608f58862680005a317026c787003fffffe06453a4f7e8fd8f80005971055791f0003fffffe0910c31c03a522e800058b2333d2f15003fffffe0bd655569e0513a800058a366aad9a2003fffffe0e9aad03cb7f94c800058be0d4d160b003fffffe11615a5cc19b2f580005800dca27d18003fffffe1421619bc3ec901800057451ae5c734003fffffe16db8a0e40ecdd58000568af940412a003fffffe198fe31727e6fdb8000573d7e0842a5003fffffe1c4961d68c276c18000569e01e2e343003fffffe1efeacb78f7deff800055e5532b650e003fffffe21add7f1d15044880005670164c9872003fffffe24609ff6ef673b4800055fb2f91165d003fffffe2711265f7a76ad580005543f4357b53003fffffe29bb45fb240b44b8000548e371d8f72003fffffe2c5fb905b4d7c03800053e19cdc40b4003fffffe2efeab176b78b45800054abd49092b6003fffffe31a42c9e426002b800053f76d43e7ee003fffffe3443e8b56eda3d08000534487ff3d71003fffffe36de0cefcb7b9b6800052932185fe9c003fffffe3972a747ac80ae9800051efaa48bc23003fffffe3c01f8b9c956d93800052b893c0733b003fffffe3e97f0a42087c4c800052885070908d003fffffe412b7f797c47327800052dc6d2020a2003fffffe43c3127716b95148000522c0875cb49003fffffe4654740ff1a88e18000517d167a346f003fffffe48e05d6d16fb6c5800050cf9766a377003fffffe4b66dad07c5533d800050233626fd50003fffffe4de7f69521ccc4880004f78e5d24fcf003fffffe5063bf8e74421e480004ecfb0938a06003fffffe52da3da9b67860580004e27db7d9278003fffffe554b7d38670026880004e2aea70b7a5003fffffe57bc27c8a104f9c80004e5db2fc1940003fffffe5a2fbb6e59d783180004e98b50918c5003fffffe5ca3d11139162c880004e92186db259003fffffe5f1908c32ce430380004deaecebd482003fffffe618860dc667047e80004d4526d954db003fffffe63f28acfed2825080004ca0bccd0e58003fffffe66579166204d32b80004bfdaf3372ef003fffffe68b77f8ea1bfb1e80004ca548005ec0003fffffe6b1c05d8bd159b580004c3ab55a1cdf003fffffe6d7e6f33a8874ad80004b98913301d8003fffffe6fdb34724e6885580004af7c4886bb8003fffffe7232f34aa311c7380004bad0df75aac003fffffe748fca6a128046180004b38a48a2ac8003fffffe76ea102d8dcfc4880004a98b7485824003fffffe793ed693f90a097800049fa1cc1edd8003fffffe7b8ea8246bf1a2b8000495ccecf2934003fffffe7dd98f530e4240b800048c0d145b091003fffffe801f9685c99a1bd800048261aeb2b2b003fffffe8260c7f8e0dad0b8000478cac293a8b003fffffe849d2df4ea52dd6800046f4826da6c1003fffffe86d4d22a68472878000465d9aeee6cc003fffffe8907bfb6d33f84e800045c7f6627632003fffffe8b3600b78b23023800045338ed876ea003fffffe8d5f9db67f6e462800044a05e60b917003fffffe8f84a159521e2dc8000440e02880894003fffffe91a513ba66718558000437da58a9176003fffffe93c10301d08f02c800044545816f68f003fffffe95e3410f2de5ec9800043dc3515800a003fffffe98027534d3f0af68000434beca79bf1003fffffe9a1cd54e4171e06800042bcd9037283003fffffe9c32bc36eef8212800042a855a25514003fffffe9e476d9e16325bb800043200b502263003fffffea060fc81d2bbe7e8000429161c3946e003fffffea275882ed89dffa8000436fb82b93e3003fffffea490b186cdfbb16800042f32d2e311b003fffffea6a88cb31ced1b880004264f5c8540e003fffffea8bbb477ed5ee26800041d7e82a1120003fffffeaaca74f8497cabd8000416571c052e0003fffffeacd54f5182c66a58000423f009be71f003fffffeaee79db27d1f255800041b256518f4e003fffffeb0f53100e9ddb2e800041fd4c83cabf003fffffeb30486315c3686c8000421850f4c1ec003fffffeb515d4ed37e55fc8000418ba4aabf17003fffffeb7223486abb117680004100e3f32831003fffffeb92a3dd0bdac01580004076e99d02c6003fffffebb2df5d78214b6d80004081f79b17e4003fffffebd317726e3577ce800040e1d1115a77003fffffebf391085baff39e800040587051f0da003fffffec13bd5cdf6d5d1e80003fcfe5d6b6b2003fffffec33a55c974e81c780003f487f3b6b34003fffffec5349a811dd47ed80003ec1d8808008003fffffec72aaba4a9ea0a480003e3d0a7c9fa2003fffffec91c95ea252271980003db8f7990d7a003fffffecb0a5e4717b663380003d35fbfe64d2003fffffeccf40ec5a28681e80003cb411f52aa7003fffffeced9b001441e62780003c333a9e3261003fffffed0bb4a81e5fd52b80003c401a7fd292003fffff 16384)) (Nat.shiftLeft 0x80007d897897d024003fffffca767807a5394cff80007dd5a901f82c003fffffcab55a92cbc8474e80007d215da982ea003fffffcaf3fa5d7a06bcf980007c5388588492003fffffcb3217e2694c9efc80007c9892f2267a003fffffcb707050e090b27680007bd02b493e06003fffffcbae4b92fc74005880007c120d496d35003fffffcbec6150fbda028480007c552e148903003fffffcc2a7e294afcc7ac80007b8bb8c8ae65003fffffcc68509be6fe402880007bbde6d879b3003fffffcca6208630fe8cf080007b06d6f2fa7a003fffffcce3b296df42ffa080007b1c1b2c7808003fffffcd212fcc9f1b063c80007a863b242216003fffffcd5e837f35c8853f8000797dc3c69553003fffffcd9b4254d81fb84b800079de70fb5add003fffffcdd8277e473ee4a1800079014824406f003fffffce14b1145d0860e58000792341807333003fffffce513256f05a6e9b800078f6a2d56334003fffffce8dadf30e4d867f800079edfbb25d24003fffffcecaa382684ff7c78000799ecb2eb6e8003fffffcf078379fdf278ee80007899796ffe5a003fffffcf43d0684005b41a800077957ce4ec08003fffffcf7f9b150351e70d800077d2f166e38c003fffffcfbb762564586ef1800077223a014a22003fffffcff715180e0e61bf800076e7f42e0b2e003fffffd0327890dd55e1ed800076b1cf0227dd003fffffd06de1be02691436800075b21dc1bc01003fffffd0a8babc6647557c800074b493790c7d003fffffd0e3151493f02b94800073b94b4a3ac0003fffffd11cf1af1798a805800072bfd7a84325003fffffd1565191bcbacfec8000734bdef1412c003fffffd18ff35022c596b8800072e786d047fc003fffffd1c95a2810faad37800073c758fb438e003fffffd2033d262085f1d68000738eb211cd2d003fffffd23d144fc425a7f9800073ee9ca40dab003fffffd27700428ba777f88000732c05c2b2bf003fffffd2b0a0e81a299a6880007234527fb403003fffffd2e9bb1286de052d8000713de787cf45003fffffd3225a316bbc70ec8000704b1cf7daa5003fffffd35a7ffbe401883680006f5991fab3e1003fffffd3922cc47402287480006fcc357d1bcb003fffffd3ca092d6f2953ec80006f0839dae892003fffffd4019637e69ed2d180006e1979354179003fffffd438a2f5a4c9677f80006d2cba71351b003fffffd46f3954be87676f80006cf2411e1675003fffffd4a5a365ccd7a55280006dba77f17c33003fffffd4dc7fdc65fca86580006d87d7e9a92f003fffffd51352bfbf546b5d80006db39ca09a69003fffffd54a1d116799c40580006d3e94ffaa9d003fffffd580cafb16e095a180006c53f9194e4b003fffffd5b6f4fb5bccbe2a80006cd0db0aa1ee003fffffd5ed54139706a0a480006d8945908a19003fffffd6241b4c193a280b80006cb0a3c4a1b4003fffffd65a77fdea45757180006bde452396bc003fffffd690625f3b89610080006c6cc9270b57003fffffd6c69e4e5c758f3280006b8435b899f2003fffffd6fc60b8cfdf359c80006ac6e34a70de003fffffd731bc130211bb8f80006b4506537d2a003fffffd767675681e5bb5980006a5f094f5787003fffffd79c9729e0b5b2438000699ab074cbfb003fffffd7d15de2749ff51a80006a24777dcef4003fffffd8067775b5f16dd080006940f08527ee003fffffd83b1841ed1bbf34800068600b86d888003fffffd86f4874f36ecd37800067807150827d003fffffd8a308a95582c64c800066a271b644e0003fffffd8d659ef2e7ba70e80006723737779c2003fffffd909e16cb0ab676b800067b74c3f3ac3003fffffd93db8d50c5c56d1800067220ef4c1ef003fffffd971562e9ea2f29d80006644a20d969a003fffffd9a478acc5159ddc800066465ee30c11003fffffd9d78dbc06ff770a8000661a0587850b003fffffda0aa8ada581b5a4800065c6106e1f24003fffffda3d7de00d42329e80006645e0b4800e003fffffda70a15b1281a3758000669f47406893003fffffdaa3fe183a862343800065c4448e3de0003fffffdad6e0537be91fd18000665fe57f8193003fffffdb0a0a5b8210a56480006599dce31641003fffffdb3cdc02ca63d1b9800064bff28eb2ba003fffffdb6f3c3174a1be81800063e91d55aa0d003fffffdba130e1a427b1528000631376015854003fffffdbd2bab1016d5a018000623f0d217831003fffffdc03da61e95eb82f8000616d6adf962e003fffffdc34913015aca67b800061f1c8dbeca0003fffffdc657f061e38bd4e80006154591f626a003fffffdc9633658dd2d62d80006084deafc7c1003fffffdcc67600fbaf566680005fb6821e29b3003fffffdcf651498239226680005ee9d97ee42e003fffffdd25c6316515209e80005e1ee464ea83003fffffdd54d5b917bcaaa480005d5502105fb0003fffffdd83806dfc5669dc80005d1e7baa1de1003fffffddb2031021e2e6be80005d6b 32768))
def hiLineW_q85 : ℕ := (Nat.add (Nat.add 0xed3074df38bb08d680003ca209f9ad2e003fffffed4eeb68df3ee7cf80003c2158b111ec003fffffed6cfc612069d82480003ba1b7842693003fffffed8acd89cb6886c180003b23242d861e003fffffeda85f68292463d580003aa59b59ece3003fffffedc5b283b647a04880003a2921afabee003fffffede2c75de07f3108800039adaab1cd49003fffffedff9e7d9036d3b3800039333468a99e003fffffee1c3863b45c9df18000396135335d8d003fffffee38c19127128366800039ba834b45df003fffffee55c62b9a5a7d518000394004f9e0e9003fffffee726675d1629521800038c689b3ba64003fffffee8eca03698314fb8000384e127649e9003fffffeeaaf15318e86e5e800037d696a158b1003fffffeec6dce447a08e5b8000378c560d1b98003fffffeee29286d7abe78280003863e7d42438003fffffeefed559af1983e4800037ec4f8cb6d4003fffffef1acbc8ad01809d80003775ad67ac30003fffffef3686e5fe1902f8800037000c80fae4003fffffef520732411ba0918000368b60f9a884003fffffef6d4d2828e6260480003617abfaf612003fffffef885942f73db8e0800035a4eb80f0a8003fffffefa32bfcf4e58e1e800035331d8cddfe003fffffefbdc5cf67119441800034c240327769003fffffefd8273296842db98000345270bba021003fffffeff250ad568157598000355bbc50f0cf003ffffff00cffb6f4792e48800034ea9727fc45003ffffff02775457111541e8000347a645a1a13003ffffff041b2b9f03a9ac2800034b5bbcea0d4003ffffff05be54eaf1008cf800035135dc9f710003ffffff076972096df454e800034a2dbedd8da003ffffff090e8d0b4b185e9800034334e408b65003ffffff0ab02b96737468a800033c4a5981cfb003ffffff0c4e54d38d4a98080003356ed321673003ffffff0de910445a750d7800032ea15f4584c003ffffff0f8064f2e73001b8000328878da9abe003ffffff111466c05ea800b8000338a1c11b209003ffffff12b1003d8fe60588000331cfadd7794003ffffff1449ec2ac4ee9a3800032b09d376278003ffffff15df747de76b1318000324539117c55003ffffff1771a231a9bdb25800031dab107a245003ffffff19007b9c6069334800031710d2b7692003ffffff1a8c07dfd3cbd4e80003108485bc091003ffffff1c144df42a928e5800030a060ca2bf3003ffffff1d9954de215001b8000303954a26448003ffffff1f1b2343df7330e80002fd32f3169e3003ffffff2099c075115675280002f6dc3fcd7a5003ffffff221531dd1a97e3e80002f10301c9f91003ffffff238d875a4d4832c8000301b188d5e38003ffffff250e927110a23a080002fb52f88cce1003ffffff268c3f9e150874580002f5020fcca24003ffffff2806c44e256ba0e80002eebe7b27d75003ffffff297e274609ced3480002fa32e17d874003ffffff2af95740a9da1be80002f98b42814e9003ffffff2c77fbecea6de5080002f33eaecea07003ffffff2df19ee47aa069880002ecff99c967b003ffffff2f682263bb5469780002e6cdb35abac003ffffff30db8ccd90a4f4480002e0a8aaa6ada003ffffff324be4c5d5e7ac380002da91efd0030003ffffff33b931573bad24480002d485cb80ea6003ffffff3523773fe29392d80002ce878a6572a003ffffff368abe90369147380002c895ef3165e003ffffff37ef0cf12a583ec80002c2b0df0dcc9003ffffff395068dc59fe5cf80002bcd83f66945003ffffff3aaed855fe1557b80002b70bc1d3405003ffffff3c0a6189a0b79ec80002b1daf323342003ffffff3d63155f4796fc480002c2cc18bf3b8003ffffff3ec4bab40d1cd6b80002bcf3d036a11003ffffff4023380b27e82da80002b728103e4e4003ffffff417ecf7a9be4aa580002b1688a17c34003ffffff42d787051b2169b80002abb5fbfa625003ffffff442d655af2ea2a280002a60dc50a210003ffffff45806f0953452b280002a0721f82771003ffffff46d0ab491ef63eb800029ae2828e995003ffffff481e1fcd564bb6380002955ea199678003ffffff4968d23fc91e0d0800028fe66353585003ffffff4ab0c88c224deb8800028a7951ece11003ffffff4bf6085d532cccf800028518051e475003ffffff4d389787006de5c800027fc21db6cd0003ffffff4e787bb6455c06d800027a7778b7fe2003ffffff4fb5ba8be11fddb800027537fef7ca1003ffffff50f05983d8ad2ae800027f0c713b633003ffffff522d7a20c3951ce8000281d1c942f40003ffffff5370bfa6d1a6fa8800027c83546acfd003ffffff54af04678b147068000277404555254003ffffff55eaa799b388c458000272081aa9ea9003ffffff5723aeb06804a43800026cdbe67136e003ffffff585a1fa53a425c28000267b91dd7bfa003ffffff598dfed15a2e5238000262a1b460ca8003ffffff5abf52a10ecaeb1800025d953c820fa003ffffff5bee202e3756ed580002589336348c6003ffffff5d1a6cb2212853380002539bf599728003ffffff5e443d8f2e302828000254ba37f24b2003ffffff5f6c9b401b689b08000260c043330f8003ffffff609efa8a94c0802800025bb87ada1d5003ffffff61ccd9aee12dbf88000256bb19abae6003ffffff62f83a1cdac30dc8000251c87262239003ffffff64212130404b03b800024ce03a78272003ffffff65479421a571df0800024bcdeb7cfdb003ffffff666c1237b193a86800025a1a7f44693003ffffff679a8a1e67272ec8000255216c7ffc3003ffffff68c51dae353293a80002513f375e3ed003ffffff69ed3de6e931495 (Nat.shiftLeft 0xe817be94003fffffddea75fbcd05e98280005dfd06adbbfe003fffffde197f986df3799b80005d3450cc80dd003fffffde481a40330c502b80005d1f4a231353003fffffde7684fa25851b5480005d5c75a6cf77003fffffdea548f6af62e16a80005dee17cfc9c3003fffffded44f95466dec7a80005d25aadbfbf8003fffffdf02e2ea8f35b11f80005c5e84e336ec003fffffdf3112933e2889cd80005b99772281f5003fffffdf5edfcc6cbcd80b80005ad591406fec003fffffdf8c4af25e4d85ce80005a13879f7d6e003fffffdfb95531f2d6ae8c800059af8dca9f5e003fffffdfe612aa5f0b73bc80005a1a755a7c2d003fffffe0133acb5fcf311a80005a9a22d790d6003fffffe040715f3a21323780005a1f6df3baed003fffffe06d972f9b543cb38000595f10e9010b003fffffe09a473020dd7d0d800058a04c9f2726003fffffe0c697cd7aa21ad98000589386b63d2f003fffffe0f2bca66accfb2a800058ac47029650003fffffe11f37f3c8f65df0800057ef0bd98b81003fffffe14b2ff463eef2be800057337090a55c003fffffe176ca22d86ecd93800056795ce26552003fffffe1a2074675ec0d648000572df116f08e003fffffe1cd9490e326f3ec8000568c8629edeb003fffffe1f8e3fdf15133d3800055d3ec3600b7003fffffe223ce67d06596a8800056616fbdf83d003fffffe24ee8e09af5bc9a800055e9e968b005003fffffe279f39bd421437c80005532b5afe56a003fffffe2a48d6916acad438000547d0d816855003fffffe2cecc61424176b1800053d3372a23d4003fffffe2f8b2823988b0c58000549ac56b9d0f003fffffe323041c8062e42c800053e673173538003fffffe34cf7c62a52a7bf800053339c2ed0a7003fffffe37692036d9c4fb0800052823d96bf21003fffffe39fd390739aabdb800051e17d60830c003fffffe3c8bf33fe83a96c800052a7d7effac9003fffffe3f218f06e25c124800052799816dfe9003fffffe41b3428a9f3e92f800052cbd2d28d54003fffffe444bbfe98629cb68000521b761b13b4003fffffe46dca2659afb11b8000516c92bbe622003fffffe49680dd1cc5c3a0800050bf22510c5c003fffffe4bee0d91e2320fe8000501341d98350003fffffe4e6eae6be20df0680004f688e27eadb003fffffe50e9f8409e3051d80004ebf61034546003fffffe535ff9e5021b8b980004e17a1645c6b003fffffe55d0bd63db6977480004e1cb9fcb311003fffffe583f47d1458dc7480004e4d948b7836003fffffe5ab411f63a3907180004e8aa0bc161b003fffffe5d260c7ef014fe580004e821c461ff6003fffffe5f9c768b2e9e06780004ddaff995d68003fffffe620b54e6f0ebfaf80004d3541ecf774003fffffe64750547df6a0ab80004c90e6e52368003fffffe66d992dc8c609b380004bede845d1c6003fffffe693908545ebe09e80004c97857b81cf003fffffe6b9c8eff699f5af80004c2b0a7baaf2003fffffe6dff14af98d209280004b88f574a1cd003fffffe705b629b1f2604b80004ae837eb3494003fffffe72b2aa729165a9580004b9f8bf7c794003fffffe750ea960431ca3480004b293ada6390003fffffe7768e75dfffa15e80004a8956373777003fffffe79bd38183f26b67800049eac4508526003fffffe7c0c945058e19d98000494d85a7329f003fffffe7e57068627ab135800048b190ed4d47003fffffe809c9908df1862780004816e9de539e003fffffe82dd5645f2999a68000477d8a8b427b003fffffe8519487bb28ab95800046e57034291b003fffffe875079d19c021e98000464e9831c0d9003fffffe8982f440f100d8d800045b8fc90ddb4003fffffe8bb0c1c65008baf800045249df36c64003fffffe8dd9ec64b2159a4800044917d11e011003fffffe8ffe7def97bf22d800043ffb91424ec003fffffe921e814bb6561428000436edcd940ba003fffffe9439fc9617b28ea8000444791b5e804003fffffe965b958672a82bc800043cd899bd00e003fffffe987a99f5bad1f468000433d50e0ac8c003fffffe9a9489fb2b7587c800042ae466a045e003fffffe9caa01a0e4f3ed88000429bc7b93f6c003fffffe9ebcb7b7d634abd800043119607e5ef003fffffea0d76fb380984d780004282fc3e4926003fffffea2eb8cfd3442fd880004363437d46b2003fffffea50625c6eade562800042e4e51c9884003fffffea71dc24e53f848280004256b70f18d2003fffffea9307d640df7953800041c9b9443306003fffffeab3ed07f4bd586e80004159a69cf4a3003fffffead48f9a602c173c80004230e8cc857f003fffffeaf5b2cfec5a1069800041a447d3ad2c003fffffeb168549f04b849b800041f142d33c4f003fffffeb375757cdbabd818000420a66d56182003fffffeb5882f040f0a19e8000417e4befac34003fffffeb794269eade3f31800040f31334c061003fffffeb99bc345344bb10800040692259b9eb003fffffebb9f117e4bf603e800040762cd6da7a003fffffebda06e5de044f26800040d48aa3af67003fffffebfa9681ebca99a38000404ad07e7529003fffffec1abc2f5fafb0a480003fc256209d37003fffffec3a9dab8bc49aa880003f3af91e765b003fffffec5a3b788824bb6780003eb4dd3df98d003fffffec799636be0a646780003e2f978886dd003fffffec98ae4040565a3c80003dab8e4cc0b4003fffffecb784576b0356d080003d289c4eb579003fffffecd618f4e8d2d35080003ca6c298412d003fffffecf46ca4e0a0389d80003c25fb88deaf003fffffed127feefe31cb8e80003c34d65b3e4f003fffff 16384)) (Nat.shiftLeft 0x80007d709ebcb7d3003fffffca83ce55d8f0798080007dbdfde442f3003fffffcac2950198bcd6c780007d07ba63e6b1003fffffcb013146c8fe82a880007c3c0939085e003fffffcb3f3d656b1b4a1380007c7f1fd8de83003fffffcb7d9014394de45380007bb8dc288c71003fffffcbbb596ff9604aa480007bf8c3fa42ba003fffffcbf96a15d3bc03ab80007c3e0603653d003fffffcc3775fd2c6d2ca580007b72999cbe43003fffffcc75428cfe4876eb80007ba81134af8d003fffffccb30043bd80e84a80007aef4a26838f003fffffccf08e3d0b7f723a80007b06c93bd251003fffffcd2df5973a84b3c780007a6d7775027a003fffffcd6b4830944ecfbf80007964e38efa87003fffffcda7fb6174f753ba800079c7ddf90f1c003fffffcde4d23f9f353caf800078e9dc992109003fffffce21544187f086d78000790e4900ca87003fffffce5dc0c24673e8d5800078e052001a7c003fffffce9a2fca02c8bddb800079d7c7ae1f0b003fffffced71546225806d480007987ed4e7e29003fffffcf13fb5b0250d2ca8000788162b48386003fffffcf503c88626396768000777d76551820003fffffcf8bfbf565bfcf7d800077be537024ac003fffffcfc7c51dba2db44b8000770a5f6cbeaa003fffffd0036036efe4198b800076d346a30482003fffffd03ea737485bbf608000769a1a0bc0e7003fffffd07a17505465178e8000759a7ff039c2003fffffd0b4e53ddb2a61168000749d064db0a7003fffffd0ef346ebc37eda1800073a19ada3caa003fffffd12905ef426324fa800072a86c082161003fffffd1625ad0125eb1c5800073367217a678003fffffd19bf0fe64941f3d800072d253327981003fffffd1d53f2a99b553ff800073b337b13d45003fffffd20f15452aa40208800073779ebc18b2003fffffd248f43fb798a534800073daeb86469e003fffffd282d109bed73c3d800073151fcfd02b003fffffd2bc6c05e20ebb598000721d7d9de659003fffffd2f57b6bdf4fdb53800071284e4acd0f003fffffd32e103869a6ac62800070346aa7ef92003fffffd3662ae2038bc99380006f42f10ea6d7003fffffd39dccfd8243139a80006fb8f12c8c0d003fffffd3d59af83ebe164780006ef1c0868623003fffffd40d2201b288f7ad80006e03180327b1003fffffd444242e1cbdcf9b80006d166acfb00d003fffffd47ab002911f4c8280006cde0619f310003fffffd4b0fbca06e2adf780006da70aa58327003fffffd4e7cf147bd529a880006d71c6cd9de3003fffffd51eaba2ed6d6e3780006d9fa7e6cf7b003fffffd5555d6d87b0b58980006d28ac27401a003fffffd58c0fedd645eae980006c3e222638f7003fffffd5c22f9ab649631880006cbd1abb1063003fffffd5f8816dbb75b6be80006d757915922c003fffffd62f40ee4fd0623c80006c9be7609ebd003fffffd66595d4942a0c4b80006bcba27a6224003fffffd69b73d2c221248d80006c582f2c7e39003fffffd6d1a88a65085cca80006b6fb2c8a695003fffffd70760d9ebee3a2580006ab470f42074003fffffd73cadd125a03f5c80006b30a39c97c2003fffffd7725423aa56d81b80006a4ab0933e40003fffffd7a779f23e48740c800069886e797f66003fffffd7dc3327047c1ef480006a10761cc7b9003fffffd811472ddc94d0be8000692d09177946003fffffd845de1e19a9750b8000684b2baadfaa003fffffd87a041f26c779f48000676b7222c83f003fffffd8adba7230f541fa8000668db71df0fd003fffffd8e101de25d1130080006710cdb4bbdf003fffffd9147a8f2106b927800067a4bd4aa56f003fffffd948461500a8c0db8000670d8f2abb35003fffffd97be277ffcd6fb580006630f6fabe3f003fffffd9aefb81e9fc9b90800066350b071157003fffffd9e1f210df0ec69480006605b5c52862003fffffda1518da28742fd7800065b3d83999df003fffffda47d2b865f666d580006633b88d714a003fffffda7af456dc9952f98000668bf6f77ae2003fffffdaae536960f4e2b1800065b0438118fa003fffffdae12bfb613baf6f8000664dda304c60003fffffdb144ba36305450880006586000f892e003fffffdb47158f64812013800064ad132963ab003fffffdb796ca481b15eb5800063d566fbdaea003fffffdbab57bdc93a358e800062ffc5c60d7a003fffffdbdcd82a1ee4fd0d8000622c2a7dbdbc003fffffdc0deec766b4632b80006159e16f79c4003fffffdc3e9c23379ef213800061e05228a1d1003fffffdc6f7ab0f634574c80006141d532e5de003fffffdca02cec34ec157580006071871cbdce003fffffdcd0661374b0a86680005fa33797bb27003fffffdd0038335f8d35a880005ed6a2997046003fffffdd2fa407a6e9e0fa80005e0bc12c45bc003fffffdd5eaa6a1944a58680005d42d394e090003fffffdd8d4c5460bb52de80005d0d74a48398003fffffddbbb093ed06711480005d5a 32768))
def lastLoV_q85 : ℕ := 77371248584434897744122366
def lastHiV_q85 : ℕ := 77371248588361141640558024

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 26 6 64 regW39 lastLoV_q85 lastHiV_q85 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 26 6 64 regW39 loLineW_q85 hiLineW_q85 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 26 6 64 regW39 loLineW_q85 hiLineW_q85 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 26 6 64 regW39 loLineW_q85 hiLineW_q85 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 26 6 64 regW39 loLineW_q85 hiLineW_q85 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 26 6 64 regW39 loLineW_q85 hiLineW_q85 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q85 : LinSpec 85 26 6 loLineW_q85 hiLineW_q85 lastLoV_q85 lastHiV_q85 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 85) (qMulV := 1) (cMulV := 1) (E := 26) (E0 := 6) (phi := 64)
    (regW := regW39) (loLineW := loLineW_q85) (hiLineW := hiLineW_q85) (lastLoV := lastLoV_q85) (lastHiV := lastHiV_q85)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok
def halfPlan : O08DHalf.Plan where
  r := 16
  d := 4
  base := fun c => (c % 16) % 8 + 8*((c/16) % 2)
  ext := fun c => (c % 16)/8 + 2*((c/16)/2)
  div := cdivRect 8 2
  carry := fun i p => (if i % 8 < p % 8 then 1 else 0)+2*(if i/8<p/8 then 1 else 0)
  rp := by decide
  dp := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfSmall : O08DHalf.SmallSpec G halfPlan where
  sz := rfl
  bl := by
    have h : ∀ x : Fin 64, halfPlan.base x < 16 := by decide +kernel
    intro x hx; exact h ⟨x,hx⟩
  dl := by
    have h : ∀ x y : Fin 16, halfPlan.div x y < 16 := by decide +kernel
    intro x hx y hy; exact h ⟨x,hx⟩ ⟨y,hy⟩
  uniq := by
    have h : ∀ i j p : Fin 16, halfPlan.div i p=halfPlan.div j p → (i:ℕ)=(j:ℕ) := by decide +kernel
    intro i hi j hj p hp;exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨p,hp⟩
  act := by
    have h : ∀ x y : Fin 64, halfPlan.div (halfPlan.base (gopRect 16 4 x y)) (halfPlan.base x)=halfPlan.base y := by decide +kernel
    intro x hx y hy;exact h ⟨x,hx⟩ ⟨y,hy⟩
  phase := by
    have h : ∀ u : Fin 4, ∀ x y : Fin 64, O08DHalf.chi u (halfPlan.carry (halfPlan.base (gopRect 16 4 x y)) (halfPlan.base x)) * O08DHalf.chi u (halfPlan.ext x) * O08DHalf.chi u (halfPlan.ext y) = O08DHalf.chi u (halfPlan.ext (gopRect 16 4 x y)) := by decide +kernel
    intro u hu x hx y hy;exact h ⟨u,hu⟩ ⟨x,hx⟩ ⟨y,hy⟩
  ortho := by
    have h : ∀ c x : Fin 64, O08DHalf.sumI (fun u => if halfPlan.base c=halfPlan.base x then O08DHalf.chi u (halfPlan.ext c)*O08DHalf.chi u (halfPlan.ext x) else 0) 4 = if (c:ℕ)=(x:ℕ) then (4:ℤ) else 0 := by decide +kernel
    intro c hc x hx;exact h ⟨c,hc⟩ ⟨x,hx⟩
theorem halfSpec : O08DHalf.Spec G halfPlan := O08DHalf.expand halfSmall
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfTwist : O08DHalf.Twist halfPlan where
  inv := by
    have h : ∀ i p : Fin 16, halfPlan.div i (halfPlan.div i p)=(p:ℕ) := by decide +kernel
    intro i hi p hp;exact h ⟨i,hi⟩ ⟨p,hp⟩
  sym := by
    have h : ∀ i p : Fin 16, halfPlan.carry i (halfPlan.div i p)=halfPlan.carry i p := by decide +kernel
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c60 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 60 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 60 := (by conv => rhs; whnf); ?_⟩
  decide +kernel

end
end O08DMod85.Q85
