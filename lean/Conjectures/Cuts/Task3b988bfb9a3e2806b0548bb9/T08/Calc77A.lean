import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Product
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankC
namespace O08DMod77.Q77
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
def res (i : ℕ) := ([1, 6, 36, 62, 64, 76, 71, 41, 15, 13, 12, 72, 47, 51, 75, 65, 5, 30, 26, 2, 67, 17, 25, 73, 53, 10, 60, 52, 4, 24, 34, 50, 69, 29, 20, 43, 27, 8, 48, 57, 23, 61, 58, 40, 9, 54, 16, 19, 37, 68, 45, 39, 3, 18, 31, 32, 38, 74, 59, 46] : List ℕ).getD i 0
def dl (i : ℕ) := ([0, 0, 19, 52, 28, 16, 1, 0, 37, 44, 25, 0, 10, 9, 0, 8, 46, 21, 53, 47, 34, 0, 0, 40, 29, 22, 18, 36, 0, 33, 17, 54, 55, 0, 30, 0, 2, 48, 56, 51, 43, 7, 0, 35, 0, 50, 59, 12, 38, 0, 31, 13, 27, 24, 45, 0, 0, 39, 42, 58, 26, 41, 3, 0, 4, 15, 0, 20, 49, 32, 0, 6, 11, 23, 57, 14, 5] : List ℕ).getD i 0
def G : GroupSpec 77 :=
  mkGroupSpec 60 res dl (gopRect 10 6) (cdivRect 10 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

def layout : Layout G := ⟨10, 6, by decide, rfl, by decide, rfl⟩
theorem res_lt_all : ∀ c < 60, res c < 77 := G.res_lt
def slotIdx : List ℕ := [128, 133, 155, 176, 177, 187, 182, 160, 139, 138, 137, 183, 164, 167, 186, 178, 132, 151, 148, 129, 179, 141, 147, 184, 169, 136, 174, 168, 131, 146, 154, 166, 181, 150, 144, 161, 149, 134, 165, 171, 145, 175, 172, 159, 135, 170, 140, 143, 156, 180, 162, 158, 130, 142, 152, 153, 157, 185, 173, 163]
abbrev E_77 (u : ℕ) := { x : ℕ // x = O08DBankC.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_77 128 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (128) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_77 133 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (133) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_77 155 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (155) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_77 176 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (176) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_77 177 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (177) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_77 187 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (187) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_77 182 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (182) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_77 160 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (160) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_77 139 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (139) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_77 138 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (138) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_77 137 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (137) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_77 183 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (183) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_77 164 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (164) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_77 167 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (167) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_77 186 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (186) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_77 178 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (178) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_77 132 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (132) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_77 151 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (151) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_77 148 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (148) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_77 129 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (129) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_77 179 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (179) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_77 141 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (141) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_77 147 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (147) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_77 184 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (184) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_77 169 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (169) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_77 136 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (136) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_77 174 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (174) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_77 168 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (168) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_77 131 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (131) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_77 146 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (146) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_77 154 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (154) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_77 166 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (166) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_77 181 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (181) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_77 150 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (150) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_77 144 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (144) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_77 161 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (161) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_77 149 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (149) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_77 134 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (134) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_77 165 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (165) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_77 171 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (171) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_77 145 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (145) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_77 175 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (175) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_77 172 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (172) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_77 159 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (159) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er44 : E_77 135 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (135) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er45 : E_77 170 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (170) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er46 : E_77 140 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (140) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er47 : E_77 143 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (143) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er48 : E_77 156 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (156) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er49 : E_77 180 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (180) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er50 : E_77 162 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (162) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er51 : E_77 158 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (158) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er52 : E_77 130 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (130) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er53 : E_77 142 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (142) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er54 : E_77 152 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (152) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er55 : E_77 153 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (153) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er56 : E_77 157 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (157) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er57 : E_77 185 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (185) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er58 : E_77 173 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (173) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er59 : E_77 163 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (163) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 60 → rowExp c = O08DBankC.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | 48, _ => er48.2 | 49, _ => er49.2 | 50, _ => er50.2 | 51, _ => er51.2 | 52, _ => er52.2 | 53, _ => er53.2 | 54, _ => er54.2 | 55, _ => er55.2 | 56, _ => er56.2 | 57, _ => er57.2 | 58, _ => er58.2 | 59, _ => er59.2 | _ + 60, h => absurd h (by omega)
set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 60) :
    rowExp c = packed 24 n1 (fun i => count 77 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 60 0 (fun j => decide (slotIdx.getD j 0 < O08DBankC.unitSlotsA.length ∧ O08DBankC.unitSlotsA.getD (slotIdx.getD j 0) 0 = 178 + res j)) = true := by decide
  have hm := (allRange_eq 6 60 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankC.expRowA_eq_packed (slotIdx.getD c 0) 77 178 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankC.slotVal_q77 s sz _ (res_lt_all c hc))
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 77 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]


noncomputable abbrev z1 : ℕ → ℕ := rowExp
theorem good1 (N : ℕ) : Valid G 1 N z1 := fun c hc => by rw [show z1 c = term G 1 c from eval_rowExp_eq c hc]
def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 77
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 77 2 39 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 77 3 26 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 77 5 31 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 77 17 68 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 77 13 6 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 77 19 73 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 77 23 67 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem scan_ok : fastScanW 32 14 77 39270 [2, 3, 5, 17] 128 105836 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 77) (t : ℝ) :
    O08DDensity.points 77 (1 * O08DLogShort.wheel) a t = O08DDensity.points 77 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 1 ∣ 77)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 77 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (77 : ℕ).totient)) (22 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 77 77 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 77 154 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 39) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 77 462 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 77 2310 rank3Q :=
    O08DEndpointRank.extend (p := 5) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 77 39270 rank4Q :=
    O08DEndpointRank.extend (p := 17) (z := 68) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 77 39270 ((128 : ℝ) / 39270) ((105836 : ℝ) / 39270) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 3, 5, 17]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 39270)
    (by decide : (13 : ℕ).Coprime 77) (by decide +kernel : O08DDensity.Invertible 77 13) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 510510)
    (by decide : (19 : ℕ).Coprime 77) (by decide +kernel : O08DDensity.Invertible 77 19) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 9699690)
    (by decide : (23 : ℕ).Coprime 77) (by decide +kernel : O08DDensity.Invertible 77 23) hb2
  have hW : 9699690 * 23 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (77 : ℕ).totient = 60 := by decide
  have hrho : ((128 : ℝ) / 39270) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (77 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((105836 : ℝ) / 39270)))) ≤ (22 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 77).all fun a => !decide (a.Coprime 77) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 60) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 4 * (O08DLogShort.wheel * 60))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 77 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (77 : ℕ).totient)) (4 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 77 77 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 77 154 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 39) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 77 462 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 77 2310 rank3Q :=
    O08DEndpointRank.extend (p := 5) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 77 39270 rank4Q :=
    O08DEndpointRank.extend (p := 17) (z := 68) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 77 510510 rank5Q :=
    O08DEndpointRank.extend (p := 13) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 77 9699690 rank6Q :=
    O08DEndpointRank.extend (p := 19) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 77 223092870 rank7Q :=
    O08DEndpointRank.extend (p := 23) (z := 67) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 223092870 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 77 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 60)) (E0 := 4) (by decide) hrw ep_ok
  have hphi : (77 : ℕ).totient = 60 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep
def loLineW_q77 : ℕ := (Nat.add (Nat.add 0xed2a03a0cc79087180003caebb07ca30003fffffed48630a1beb937580003c2e006ea7b0003fffffed667a148be7bc5680003bae55e435f1003fffffed8451431f85d00080003b2fb93b6420003fffffeda1e930575107be80003ab232708be8003fffffedbf4250acd8f72280003a359d5948ee003fffffeddc5d2010afa6af800039ba1cee770b003fffffedf93a40309f4fa68000393faeb3da25003fffffee15da1db27bb3998000396c3a039864003fffffee32882df6b1c291800039c6cdf70a94003fffffee4f733c8219a2458000394c463421a6003fffffee6c196b55732136800038d2c13e40f4003fffffee8882d6160465a58000385a3a0cd635003fffffeea4affe0a13f651800037e2b492e72e003fffffeec0a163dbb4e9c680003796bea8de9c003fffffeedc66012eab14a68000386ff47179c8003fffffeef8a4f7a63e02df800037f84c0c321a003fffffef14a121ac85d34d80003781a6992bae003fffffef306205a58bc2b88000370bf59f8682003fffffef4be809fef6bccf800036974053faeb003fffffef6733b45278ad2980003623819050c4003fffffef82457f36e9565d800035b0b75cfdc0003fffffef9d1dde1bb745088000353edfa27818003fffffefb7bd5eb2b74278800034cdf85baf2a003fffffefd22464c896b3288000345e4758d72d003fffffefec537ce46ed914800035675c5712ed003ffffff00707a214ce5e0b800034f62d63086b003ffffff02182c17dca928f80003485ea47e7f8003ffffff03bc5c1ab2e6b2e800034bfe6028bed003ffffff0561e47941daceb8000351ecb6b77ad003ffffff070b4b616362fd9800034ae460e7388003ffffff08b0be2d745ef158000343ea7f57af3003ffffff0a52b40a6a5f98c800033cffbbe0638003ffffff0bf1349a9f0a3b1800033623304598b003ffffff0d8c46ce28bb572800032f558297a22003ffffff0f23f226cff1dea80003291f788752b003ffffff10b863dd14d1b788000339545d15fd9003ffffff12553213e0f989980003327d1d744c6003ffffff13ee72428cadb2f800032bbb2e2b857003ffffff1584512fba65ff3800032503e2f90d9003ffffff1716d3beeba01be800031e5b2686b75003ffffff18a602052b7169f8000317c0472d6f3003ffffff1a31e2cf7cd0e678000311335890bcd003ffffff1bba7d08fded5b0800030ab43c301f0003ffffff1d3fd7cbff64591800030442d661d7f003ffffff1ec1f9db4812bcc80002fddbfe8ff9d003ffffff2040e9556ff330580002f788ebcb76e003ffffff21bcaf0d0d9a7ea80002f193ff96f8c003ffffff233566ac2e61ddd80003025c4129b55003ffffff24b6ad25dc757ed80002fbfd73b9ec0003ffffff2634ac926a7cce980002f5abe4d220d003ffffff27af8312fb85ab780002ef67aacc55c003ffffff2927378e2bdda3c80002fac5fa30486003ffffff2aa42856911f20b80002fa32e26a64a003ffffff2c21a69ba46f4e680002f3e61062bb1003ffffff2d9b99ee5e8f54980002eda6574cedc003ffffff2f126e187e6483c80002e773cb1c950003ffffff3086288ee71ec0480002e14e824eb46003ffffff31f6d06aea9d36880002db32c4339ad003ffffff33646b41042ba0980002d52a56a1444003ffffff34cf01b23c6aa7b80002cf2b6ec9be4003ffffff363697f6b17861780002c9392bfce66003ffffff379b351855fc03880002c3537437033003ffffff38fcdf763e84cc780002bd7a2ce4226003ffffff3a5b9d16caf78ff80002b7ad6d4dc63003ffffff3bb77461b9a3d6e80002b2620430a14003ffffff3d108be0b7536ba80002c36c2e1a271003ffffff3e72610d3341fae80002bd93a3426f0003ffffff3fd12b7903487bb80002b7c73a6cbba003ffffff412d0fa4823cede80002b2070b5f8d9003ffffff428613b7a437b5980002ac502bace57003ffffff43dc3d3a8f29f0b80002a6aaf4696cb003ffffff452f93f8cd8ae9b80002a10f0ab879a003ffffff46801c13c538762800029b7ec3e3ac3003ffffff47cddba43bfd8c78000295fa3904a44003ffffff4918d9bce941e1f8000290814ff5e30003ffffff4a611b0593848d1800028b14afad724003ffffff4ba6a5c81b8a9f08000285b26849668003ffffff4ce97f6dee2535880002805bd5ff55e003ffffff4e29addddb1f07f800027b10861539e003ffffff4f6736a4e4bdcbe8000275d05fb5b60003ffffff50a21f57d1ab9fa800027f8f578ed1d003ffffff51e18740610c34c800028268f22edd8003ffffff532310addd8811e800027d1a37c6de5003ffffff54619e45c803c7a8000277d67c93cb5003ffffff559d8a0c7867d2780002729e0b6e636003ffffff56d6d98c22d1492800026d6de21b493003ffffff580d91b82922f8680002684db55e768003ffffff5941b9a97c69aab800026336047b3f7003ffffff5a73553b390c610800025e28df7c8bb003ffffff5ba26a2f3b89b3e80002592691b2c4f003ffffff5ccefded7fbd0bc80002542ea235395003ffffff5df915c0dcade0d80002553737cc78f003ffffff5f235ed68e26f33800026151b37fb7a003ffffff60545833260a0f1800025c493e8a892003ffffff61827d5b0d8e04180002574b94a4978003ffffff62ae23b8146d3a58000252583ef3fb1003ffffff63d75045d3f442f800024d6f56e093f003ffffff64fe0890369cc6a800024c476e27921003ffffff6623dcfaf13b840800025aa8c60afc8003ffffff675180f77030b6b8000255af0488052003ffffff687c5905eee8bc48000250bc1f0ca34003ffffff69a4b8a204d348d (Nat.shiftLeft 0x154ed5a3003fffffdde10ce320f004ca80005e0f366ab48a003fffffde101aef8263682f80005d45c7902cf3003fffffde3ebdfd34e4511280005d2ff384d0a6003fffffde6d4937a055fa3380005d6c63f8fdd9003fffffde9c032ac97c4f3d80005e0005034edd003fffffdecb0c18354d3e7280005d36e23202dc003fffffdef9a7becca20cd280005c7058568e98003fffffdf27e00ed6c3be0680005baa6b101f27003fffffdf55b574ebda4e4680005ae744903b0e003fffffdf83294080c8b07980005a252de546ef003fffffdfb03bdf18644a4a800059bfbc3d6acd003fffffdfdd0fa43997269880005a2bf67b40f9003fffffe00a31974faebb8780005aa98d4f1ac7003fffffe0377a271981ffc680005a30c9e6beb6003fffffe0649e0e98f73266800059705fb6469a003fffffe091564889d0b768800058b18e3aa139003fffffe0bdaf19aabee69e800058a35c6dfe6f003fffffe0e9f48ed0952645800058bd69766025003fffffe1165f12728acaaf80005800396a84ad003fffffe1425f34bd66911e80005744784c8c44003fffffe16e016ab0293e458000568a5745c3b5003fffffe19946aa49d398be8000573d76c6da38003fffffe1c4deaabc52aefc8000569d61143dc4003fffffe1f032efb17a5768800055e4b33066de003fffffe21b25535744bd488000567010b079f3003fffffe24651df6883ef4d800055fa90c1f023003fffffe27159e77be0fdeb8000554355d028c0003fffffe29bfb9206eab1238000548d998be42d003fffffe2c64273e0ee6fa6800053e199b01365003fffffe2f03171b79e6a0d800054ab37f5d593003fffffe31a895cf56e40f0800053f6d17cd21a003fffffe34484d07f80252c80005343ecd6e518003fffffe36e26c6996297ce8000529286c779ea003fffffe397701eb516dcd7800051efa9b09b51003fffffe3c06513f8412413800052b7fa62b053003fffffe3e9c467021dcb048000528850e98b6b003fffffe412fd53f9e1b58d800052dbd4ee35b0003fffffe43c7637a9d562848000522b70adb3fe003fffffe4658c05505efd8e8000517c7f50daa0003fffffe48e4a4f92935c0e800050cf00dc0722003fffffe4b6b1da878828b080005022a03b1e76003fffffe4dec34bdf3ed21e80004f7850852e70003fffffe5067f90d085581d80004ecf1bb03c4e003fffffe52de72823bfdc6d80004e27476dec10003fffffe554fad6f9ef99a080004e2aeffab149003fffffe57c05822ba2f83380004e5d1fe360fa003fffffe5a33e72e589e96180004e98bb7009eb003fffffe5ca7fcfb164182880004e918680d208003fffffe5f1d301de87fe5a80004dea5b9db1ac003fffffe618c83ac99cf03880004d4495f505ad003fffffe63f6a91823c8e7280004ca02c877ca4003fffffe665bab2c02b0f7780004bfd1f8c9eb7003fffffe68bb94d71be680680004ca5515741de003fffffe6b201bf38aca69780004c3a26aa36c9003fffffe6d828049e27a5e780004b980321d93d003fffffe6fdf4117b3069f280004af737160098003fffffe7236fb841e5ae7380004bad1984f881003fffffe7493d3e3a2f570e80004b381843979e003fffffe76ee14554d9e0ce80004a982b6b98a1003fffffe7942d65d49ea54c800049f9914f01fd003fffffe7b92a39295e3f488000495c43fafad4003fffffe7ddd866a15c798b800048c046db55d8003fffffe80238949de3176c80004825911f8dec003fffffe8264b66fab052e48000478c22fc5ac8003fffffe84a11823561044b800046f3f9df8478003fffffe86d8b8142ab9d6f8000465d12ff81fe003fffffe890ba160615961e800045c76edce50c003fffffe8b39de23171878d8000453307bcb96b003fffffe8d6376eafc75bfb8000449fd7e3b913003fffffe8f88765920b8ad88000440d7ca9c60b003fffffe91a8e48c169f0b48000437d20162294003fffffe93c4cfa649ce8ba800044546ab0452e003fffffe95e70fc56d1dcb0800043dbb097ff4a003fffffe98063e431bcd6a68000434b68c8d8ac003fffffe9a209a3ca1c9a19800042bc558e82e6003fffffe9c367d09b1bed2a800042a86a40c932003fffffe9e4b2f0d436bcfb8000431f88d220e8003fffffea064b9dc885255b80004290dfe4506e003fffffea279417b259773a8000436fce01b569003fffffea4946cfb9ab0d4c800042f2ac45db3d003fffffea6ac429c0ee970a800042647549d1d7003fffffea8bf665e35feede800041d7684a4c64003fffffeaace22de778e0a18000416589680cde003fffffeacd8fc844d953b38000423e817e26b2003fffffeaeeb4854812a670800041b1d79da288003fffffeb0f8d7ae929af78800041fd6563eadf003fffffeb3082d9dafba0e780004217d36cad1c003fffffeb519786ccd1714c8000418b27c167c3003fffffeb725d41d90fdd62800041006773a484003fffffeb92dd9817e92c30800040766d8752c0003fffffebb318da70a957b78000408212a66502003fffffebd350fc691ac58f800040e155f29893003fffffebf3ca54c6ff65ca80004057f59d029d003fffffec13f66be624ef7980003fcf6bc085f1003fffffec33de2e79b644be80003f48058f0e19003fffffec53823d12ed2ada80003ec15f72e069003fffffec72e312aa9eb42d80003e3c91a3e9d6003fffffec92017a98724a9d80003db87f2a2b55003fffffecb0ddc43e03a9e680003d3583f95655003fffffeccf78903198cc3980003cb39a8ed9a5003fffffecedd26836e27aa580003c32c3d69eda003fffffed0bebd4daf09a0c80003c403a4ea28f003fffff 16384)) (Nat.shiftLeft 0x80007d88803ae645003fffffca76e05600b822f780007dd5513ce42a003fffffcab5c2c442e9d1dc80007d206748ae63003fffffcaf4620429134d3180007c53327cd955003fffffcb327f45ccc1d58780007c979e90d138003fffffcb70d751c289bd7680007bcfd753cdb3003fffffcbaeb25af549d01080007c111ab2ad63003fffffcbecc7add9c0791480007c54db9828c3003fffffcc2ae46bddf218fc80007b8ac7fc8404003fffffcc68b65693bdf88080007bbd964298d4003fffffcca6862781a3b17980007b05e8264f5d003fffffcce417b1341e207b80007b1bccb22d96003fffffcd2194c3d4ff6c9c80007a854e220c6b003fffffcd5ee7faea9bac1c8000797cd79826f7003fffffcd9ba65a74b31fbf800079de248eb9f5003fffffcdd88b7687672199800079005df55157003fffffce15147e0785e2c580007922f72fd3f1003fffffce5195a100925b6a800078f65907a1df003fffffce8e110cfc6ef907800079edb2cd9024003fffffcecb067b981ceeb28000799de44e65de003fffffcf07e5ffb449d0648000789893983e73003fffffcf44327af45f5c5b8000779497e0d36f003fffffcf7ffcb5444c1c45800077d2abc037fc003fffffcfbbd7b1b00192d18000772156c7c6fa003fffffcff776233ba672c7800076e7b06f32c0003fffffd032d9798d0fa24b800076b0ed5e5052003fffffd06e4235c8dbd893800075b13d267598003fffffd0a91ac3f0739ed4800074b3b3b16d62003fffffd0e374ac341980e1800073b86c5642f4003fffffd11d50d749593de9800072bef987f2a8003fffffd156b04ae912a6678000734b9ffd8a53003fffffd190520bc2f12800800072e748953480003fffffd1c9b8a16cfd4673800073c71b74aaf7003fffffd2039b80289e80128000738dd7401abe003fffffd23d723c6614de62800073ee60cd0da7003fffffd2775e29597c38788000732b2cbb95c1003fffffd2b0fe49ac3364fa800072337a4c3e54003fffffd2ea180803b910568000713d102800e4003fffffd322b6bb4580ecd48000704a466bb393003fffffd35adc1a717f145480006f58bc42341d003fffffd39288784190f4f080006fcbfea87063003fffffd3ca64ddbdc91e2c80006f0765b8146c003fffffd401f16581c4f9db80006e18a61afe75003fffffd438fdb9bdf75f1b80006d2be82a9965003fffffd46f93afb2f51f6980006cf20cec6e8a003fffffd4a5fda61c23017880006dba4474c371003fffffd4dcda02763d787980006d8707fabd66003fffffd513ac7dd5d94adc80006db36ad46557003fffffd54a76b5ff0c399480006d3dc6a66a71003fffffd581243873061b7580006c532b93b56d003fffffd5b74dd1eebd845c80006cd0ab4bff26003fffffd5edacea441cc3d480006d8916870a26003fffffd62474148707eec380006cafd861ceef003fffffd65ad03e55911e3980006bde17d00b11003fffffd690ba673cb0c11d80006c6bff59e42e003fffffd6c6f612a3e31c3180006b836cf403ec003fffffd6fcb818b56b936680006ac6b8053e6d003fffffd732134548add76680006b443eefa8ed003fffffd767be3c6bb8713480006a5e428a40c6003fffffd79cedac690598ba8000699a873e4e7d003fffffd7d1b43888dc0bbc80006a23b24e63cf003fffffd806cd8085b85dd3800069402c296419003fffffd83b6dea8ecbdadc8000685f47febc01003fffffd86f9dbbd9bf01ef8000677fae672371003fffffd8a35d8edddfedec800066a1afd576f6003fffffd8d6ae73b1919934800067234ea09825003fffffd90a35f69f313b03800067b7281e1994003fffffd93e0d3d032df850800067214f36ba1d003fffffd971aa2d7b1a5e1b80006643e2ee4c44003fffffd9a4cc4c0b15b9f6800066463d06bbd4003fffffd9d7e149d77d4bef8000661947c8fc7e003fffffda0afbdc6c271b7c800065c5efa58e37003fffffda3dd0fdf4c3df9e80006645c06d0f5f003fffffda70f463fc9f566d8000669e8ba4a61f003fffffdaa450c798e4008f800065c389c622ba003fffffdad732a57c6cd0a18000665fc742e996003fffffdb0a5cc08c7a53ff80006599237bbce4003fffffdb3d2de86472f1f4800064bf39fb00ac003fffffdb6f8dbac2fb9f53800063e865959f4e003fffffdba1820ef83c327a80006312beab213c003fffffdbd30b82a74c9b998000623e569ee867003fffffdc042ad86448ba258000616cb530adb3003fffffdc34e14bb5002683800061f1af60af3a003fffffdc65cf287d4ab30880006153a4d13bb9003fffffdc968319af2568a4800060842b005e8b003fffffdcc6c55b32b3194080005fb5cf0d7df7003fffffdcf6a04a37ee156a80005ee92741dfc2003fffffdd2614d90b5e8ade80005e1e32fb8d65003fffffdd552407e8e41ed680005d54517aa9e0003fffffdd83ce6478b71e6c80005d1e66bd74f9003fffffddb250fb8b089f5280005d6b 32768))
def hiLineW_q77 : ℕ := (Nat.add (Nat.add 0xed303dd79a0049a080003ca27ffe5027003fffffed4eb46d638a6d8d80003c21ce4be13d003fffffed6cc5a07eb8bdd480003ba22cb5223c003fffffed8a9703b4facc3780003b2398f4ae20003fffffeda8291c697a096880003aa60f82576b003fffffedc57c71fea0a60780003a29956e42ce003fffffede29186169b9698800039ae1e069082003fffffedff68df6556996a80003933a7539930003fffffee1c02fef3ffc3a28000396111f99759003fffffee388c44ce6833b6800039baf53f474e003fffffee5590eeb85fb5bc8000394076840eb1003fffffee723171c53cad99800038c6fad41485003fffffee8e9537e4720d7b8000384e82f7e68e003fffffeeaabcbfe66c46a2800037d706b921af003fffffeec6a889333946c98000378c304a2ad0003fffffeee25e5b687e0c9280003864575ed2bb003fffffeefea1241f2b525f800037ecbe78a7dd003fffffef1a97ca8c39af77800037761c1eb365003fffffef36531f323791a8800037007a99449e003fffffef51d3a27b608f478000368bcea81e96003fffffef6d19cf34d1749180003618193f987d003fffffef882620a04f6776800035a5585bbf6c003fffffefa2f911069d9cce8000353389fdd91b003fffffefbd9319acf002fc800034c2ac399ede003fffffefd7f4b2dc08fc3480003452dbef2048003fffffeff21e6332ac86098000355c279613f5003ffffff00ccd58a59e27db800034eb02034bc5003ffffff027431c8d2e2e138000347ace96ac17003ffffff04180c6288f5484800034b591179f71003ffffff05bb36eb1b171d480003513c74484c6003ffffff076654cc29f1e9e800034a345337cbc003ffffff090b731823abf3980003433b6e771cd003ffffff0aad14e87c9e006800033c50e0a198f003ffffff0c4b4169230a2fb800033575505558c003ffffff0de6001890caa29800032ea7d92ad91003ffffff0f7d58041a1b96b800032884b719ce5003ffffff11115cebef067908000338a82ee0300003ffffff12adf523cef1e5b8000331d614ff4e4003ffffff1446e44311a87b2800032b103400c20003ffffff15dc6fc69dd2f19800032459e7b6881003ffffff176ea0a5ddd38c0800031db163ca49e003ffffff18fd7d3a6e2d0f68000317171f6a544003ffffff1a890ca4733db2c80003108acbd1b9c003ffffff1c1155dc13b26ca800030a0c4c1b357003ffffff1d965fe4681de1180003039b8301804003ffffff1f183166dfef0e280002fd3928a33cc003ffffff2096d1b3278054080002f6e26ebcde6003ffffff221246315a6fc0d80002f0ffe9b83ae003ffffff238a9eac90d3db68000301b7a856656003ffffff250ba8530b5e13180002fb5914beb2c003ffffff2689588e928a4fa80002f50825614c8003ffffff2803e049ddb37ce80002eec48a1f472003ffffff297b464810dcb0a80002fa2fb0efa94003ffffff2af675d0d46637e80002f9914558797003ffffff2c751c6250fe2f280002f344ae572e1003ffffff2deec25a2d0eb1080002ed0592b4bae003ffffff2f6548d4cda0b3180002e6d3a5a8d38003ffffff30d8b6385ecf3dd80002e0ae99a6291003ffffff3249112717eff1480002da97d4e3a6d003ffffff33b660aa05936d780002d48bad45f0f003ffffff3520a9843457dbd80002ce8d658d3ec003ffffff3687f3c1243390380002c89bc3bbf78003ffffff37ec450d0fd885380002c2b6acfb23c003ffffff394da3de4b5ca5180002bcde06b6b11003ffffff3aac163c57519ff80002b71185d4bfd003ffffff3c07a252bdd1e4880002b1d781a1d90003ffffff3d6058e9f6abffe80002c2d1d0a0762003ffffff3ec1fca97f20a4b80002bcf984c93e7003ffffff40207cda12e1fa480002b72dbe33b13003ffffff417c171fb7d478680002b16e316febb003ffffff42d4d17ec40735a80002abbb9cb5505003ffffff442ab2a43cc5f6d80002a6135f27d49003ffffff457dbf209a16f9280002a077b6518d6003ffffff46cdfe2cbebe0a6800029ae812c0753003ffffff481b757863098438000295642b2e08f003ffffff49662ab09ed1dd9800028febe64abf4003ffffff4aae23bf78f7b98800028a7ed195aac003ffffff4bf3665186cc97080002851d817873d003ffffff4d35f838c903b3c800027fc79373bf1003ffffff4e75df225ae7d65800027a7ce7d7b5c003ffffff4fb320aefba1aeb80002753d677a473003ffffff50edc25c5424f7c800027f08b458b40003ffffff522ae2beb8d93588000281d728f3c97003ffffff536e295a7ef1c86800027c88b0cd080003ffffff54ac70c8f26d3d98000277459b1a231003ffffff55e816a58cef96980002720d6d204b2003ffffff572120650f79758800026ce1324a5cf003ffffff585793ff67c52b18000267be6313ab4003ffffff598b75cdc5bf2138000262a6f64e18e003ffffff5abccc3e1469b7b800025d9a77d2239003ffffff5beb9c688f03bc58000258986e36032003ffffff5d17eb8826e32478000253a126fdaec003ffffff5e41befd99f8f6e8000254b6492dfc3003ffffff5f6a1e167619a118000260c56bc5a41003ffffff609c7c9e79a0462800025bbd9ccf777003ffffff61ca5e5385338738000256c038526b5003ffffff62f5c15099eed6e8000251cd8a6ba60003ffffff641eaaefd29cc9b800024ce54be46f2003ffffff65452069c2e9a7b800024bc9e173210003ffffff6669a047b45617f800025a1f8b2da6b003ffffff679816f1e466c8c80002552671cbff4003ffffff68c2ad043ab02da8000251442c212fb003ffffff69eacfba9827583 (Nat.shiftLeft 0xfc4c6b8c003fffffddea28685ad1af1a80005dfdb589931c003fffffde193214e591a8c380005d34ff099a81003fffffde47cd13d03e5f7b80005d1f5c8002f2003fffffde763801ddcf8b4b80005d5c87818684003fffffdea4fc21696330dd80005deec41f0722003fffffded402d2768c7d8b80005d26568c7bdc003fffffdf02967d870b222c80005c5f2ff4f955003fffffdf30c67baef4dad680005b9a21609d10003fffffdf5e9409ed80095b80005ad63adfcd8c003fffffdf8bff84ba87971e80005a1430a01d93003fffffdfb90a18c1879fbc800059af9b4ed470003fffffdfe5c7d31452a08880005a1b1cfa5a88003fffffe012f00d5c0643ef80005a9a2f4c2224003fffffe04026b5d98cded780005a201432d77e003fffffe06d4ccb8f7256498000595fb6896022003fffffe099fd1ef51576bd800058a0f1a0c8c2003fffffe0c64e0ee033f4898000589390f20895003fffffe0f273179f66f8d0800058acead85ff6003fffffe11eee8cbfe83310800057efaf1097ab003fffffe14ae6deee8c27a6800057341328f40c003fffffe176815ea7f762c380005679fedbf687003fffffe1a1bed33ba0028f8000572df857492e003fffffe1cd4c269843282c8000568d26f7a72a003fffffe1f89bdf4cca5733800055d48c3012a7003fffffe2238699245b99e980005661755906ee003fffffe24ea122812636d3800055ea8836e9ff003fffffe279ac1fef3fea738000553354144bbd003fffffe2a4463c6119b4408000547dab12275a003fffffe2ce858352fcddf5800053d33a554156003fffffe2f86bf0de94fa1b8000549b62056df1003fffffe322bd8f0ae16bac800053e70edd5ecc003fffffe34cb18697b10f5d8000533437563cc0003fffffe3764c116f1a974e80005282d8545792003fffffe39f8debd4b8d336800051e17df79411003fffffe3c879d9351ec745800052a8714cd171003fffffe3f1d3994c37f9ec80005279979cd53e003fffffe41aef04b6388e51800052cc6b038c06003fffffe44476f3f18f4d668000521c0de23ebe003fffffe46d85679a5f41ad8000516d29e453b1003fffffe4963c69dbf83424800050bfb8dabc71003fffffe4be9cb1275871b180005013d7c475ea003fffffe4e6a709c2990fb680004f6923741ffa003fffffe50e5bf1bade15cd80004ebff5e5a6be003fffffe535bc565edfa99380004e1835731694003fffffe55cc8d85b77682580004e1cb471a9a0003fffffe583b1a76ab53a6c80004e4e27a3443d003fffffe5aafe68f1b3980380004e8a9a541528003fffffe5d21e2e71cda9b780004e82ae321407003fffffe5f984f894cd782880004ddb90e693fd003fffffe62073270218372280004d35d2d05a62003fffffe6470e758da5f82d80004c917729c8db003fffffe66d5796ec1b414980004bee77ebb9bf003fffffe6934f364866f85780004c977c238ee5003fffffe6b987a78926befd80004c2b992aa4c9003fffffe6dfb03f2575e1bc80004b898384de28003fffffe7057564d992813b80004ae8c55cb374003fffffe72aea2917eddb8580004b9f806919f2003fffffe750aa15d9bcf9d580004b29c7200a7b003fffffe7764e38e1814da680004a89e2130aba003fffffe79b938a837cf797800049eb4fc284c2003fffffe7c08993b461861f8000494e107a74c0003fffffe7e530fc71d6fd82800048b21b56bbc1003fffffe8098a69c956b2648000481773a9049d003fffffe82d968277d7a5e28000477e13b735ff003fffffe85155ea625f97e5800046e5f8c15f23003fffffe874c94400bfede98000464f20203966003fffffe897f12f0158b9a8800045b98415829a003fffffe8bace4b2e1217df80004525250e3da3003fffffe8dd61389c3bc5d480004492038df3d5003fffffe8ffaa9483df3e59800044003ef17b35003fffffe921ab0d30518d698000436f624cc35b003fffffe94363048c7034db800044477f1b8999003fffffe9657c8f96314aef800043ce0e18648d003fffffe9876d140962c5c08000433dd4be8390003fffffe9a90c564d475f09800042aec9de07bb003fffffe9ca64126139a55b8000429bb319bb81003fffffe9eb8f9d847f36a5800043121884fb2a003fffffea0d3b2b0f8a0eac800042837e1ca0e6003fffffea2e7d4099f099a8800043632da6155e003fffffea5026c6557864be800042e566040222003fffffea71a0cbccc62df480004257378caec8003fffffea92ccbd68a38281800041ca39230b82003fffffeab3b22f0dfec1cf800041598ef42ad9003fffffead454fbd00bf7b28000423167e959ac003fffffeaf5782b5c1e3919800041a4c686adb1003fffffeb164ae4a29e8d25800041f129f20c61003fffffeb371d06ea92cd418000420ae45c8a11003fffffeb5848bdcb6ee0fe8000417ec8d81749003fffffeb790875eebcdecc800040f38fb357cf003fffffeb99827eb643bab0800040699e6e7db1003fffffebb9b7a0581ebfa88000407611ca7d8e003fffffebd9cd8e9dd742fe800040d505c1850b003fffffebfa5d3b0c0d00c38000404b4b327725003fffffec1a8325e163f7b080003fc2d035e1b9003fffffec3a64df202ac1db80003f3b72c9e735003fffffec5a02e8fabcc28780003eb5564aacec003fffffec795de3c0144b6880003e3010605069003fffffec987629d1d2216980003dac06bab698003fffffecb74c7d22f0fdcc80003d291452d7b6003fffffecd5e15692b25a7080003ca739fda5ef003fffffecf435422db19fbd80003c26724f85f6003fffffed1248c7b9f512ae80003c34b68b5e85003fffff 16384)) (Nat.shiftLeft 0x80007d719718b572003fffffca83660d5ef91fc080007dbe55a84728003fffffcac22cf794c64dd180007d08b0c3cef8003fffffcb00c9a5e1c420f880007c3c5f13a3ce003fffffcb3ed6320e8904d380007c8014394785003fffffcb7d291928e8a3d080007bb9301cecf7003fffffcbbaf2e0ed840b4880007bf9b690164b003fffffcbf903bec597cd2380007c3e587eb5b0003fffffcc370fdcff37725380007b738a67fc64003fffffcc74dcd81f79748a80007ba861c9809e003fffffccb29ac7eb4ad4bf80007af038f2426b003fffffccf02928874f94fa80007b0717b50cf6003fffffcd2d90c0ecda3aee80007a6e64762be5003fffffcd6ae3bab0319adf80007965cfbc7ca4003fffffcda79761a343fefd800079c82a64a037003fffffcde46e6e9d611a55800078eac6c723e1003fffffce20f0dd9c2be1af8000790e935059fc003fffffce5d5d98a534b63b800078e09bcccc04003fffffce99ccea87cd5ae3800079d81091dc3e003fffffced6b276a0722ee380007988d42de2f3003fffffcf1398db16e7f52a80007882488b572e003fffffcf4fda7b64aa98d68000777e5b584479003fffffcf8b9a5aecb6b1c4800077be9915c06f003fffffcfc763b62b0f5fdd8000770b42a55593003fffffd002ff318d6181ca800076d38a60cd23003fffffd03e467bfb9cb9df8000769afbaeac32003fffffd079b6de4d4a6a4d8000759b608a93eb003fffffd0b4853c28e293ed8000749de6146381003fffffd0eed4dcdb830047800073a279cd4836003fffffd128a6cce48117c8800072a94a27859e003fffffd161fc1cb40f848580007336b10a4d83003fffffd19b926d651bf106800072d2916c7d30003fffffd1d4e0eadaed7174800073b37536c60f003fffffd20eb7169290d27c80007378798cdee1003fffffd2489658d7edc124800073db275c36d5003fffffd282734bcc94994f80007315f8d600e9003fffffd2bc0eaa1253f14b8000721e55d06fc9003fffffd2f51e7c1eedf15a8000712925a9af30003fffffd32db3b44f9da2718000703541332a64003fffffd365cec926db9f7180006f43c6c63a5b003fffffd39d714f79ebc99680006fb9280027a8003fffffd3d53f6eb472e5e280006ef294a86e09003fffffd40cc6d9d0dcf13d80006e03eb1c7e75003fffffd443c96fc2fc292780006d173d155f83003fffffd47a55ad5648065080006cde3a4a8b2d003fffffd4b0a1bb118483df80006da73e212c1b003fffffd4e775186a20a03880006d7296bb9d6d003fffffd51e51ea991a1c0f80006d9fd9b1f4bf003fffffd55503e5f7d1eb3d80006d297a7f9406003fffffd58bb6b63094902d80006c3eefaae594003fffffd5c1d6c9d3f6e86180006cbd4a78a35e003fffffd5f828bcae3865af80006d75a81e0252003fffffd62ee85197ec371280006c9cb2c28543003fffffd6653d99d3011da980006bcbcfccde02003fffffd69b1bf84149d6ad80006c58f8f8b921003fffffd6d150cbd98ec49e80006b707b8c505b003fffffd707097fc848020f80006ab49c384317003fffffd73c56d278e92db680006b316aff7fbe003fffffd771fd438524d59b80006a4b775768c2003fffffd7a7237568fb51d28000698897aeed16003fffffd7dbdd06d26443f480006a113b4b469d003fffffd810f128b41342768000692dcd7250db003fffffd845887b291e46b38000684bef320ff1003fffffd879aeddeaf2abc48000676c350b3b0b003fffffd8ad65925b16d3be8000668e78fdd2a7003fffffd8e0ad5f4ce904db80006710f28a8daf003fffffd914262c67c141f7800067a4e16ab6d0003fffffd947f1c9e169bf338000670e4ee7d6c6003fffffd97b8e7eca56f35d80006631b6191c56003fffffd9aea7e8539f7f61800066352ce251c8003fffffd9e19eaafa30567b800066067382c4af003fffffda14c5b102cf9e2a800065b3f9011aff003fffffda477fd2ca8029b580006633d8d3d22c003fffffda7aa18ba767e9c18000668cb2925117003fffffdaae00bfb1c79ea8800065b0fe4847e0003fffffdae0d9af0fdc4b538000664df86bd48f003fffffdb13f933f6459daa80006586b975f64a003fffffdb46c3af7687470b800064adcbbc2979003fffffdb791b20d996e5d5800063d61ebaf96a003fffffdbab0696183f1cb8800063007d1b5853003fffffdbdc875e164944668000622ce0ff6146003fffffdc0d9e569d780a6a8000615a971d75ff003fffffdc3e4c0d44c1f933800061e06ba2cf6a003fffffdc6f2ab296a95faa800061428980204f003fffffdc9fdd3dc22bda81800060723acb3ac4003fffffdcd016bedaa14d7a80005fa3eaa77aa3003fffffdcffe9384f6ebae880005ed754d58873003fffffdd2f5565b7bc463d80005e0c7294b69a003fffffdd5e5c20e207ea9880005d438429aa20003fffffdd8cfe63786f782180005d0d89901cb3003fffffddbb62dea1a31ff980005d5a 32768))
def lastLoV_q77 : ℕ := 77371248584549975249774286
def lastHiV_q77 : ℕ := 77371248588246089313941384

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 22 4 60 regW39 lastLoV_q77 lastHiV_q77 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 22 4 60 regW39 loLineW_q77 hiLineW_q77 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 22 4 60 regW39 loLineW_q77 hiLineW_q77 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 22 4 60 regW39 loLineW_q77 hiLineW_q77 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 22 4 60 regW39 loLineW_q77 hiLineW_q77 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 22 4 60 regW39 loLineW_q77 hiLineW_q77 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q77 : LinSpec 77 22 4 loLineW_q77 hiLineW_q77 lastLoV_q77 lastHiV_q77 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 77) (qMulV := 1) (cMulV := 1) (E := 22) (E0 := 4) (phi := 60)
    (regW := regW39) (loLineW := loLineW_q77) (hiLineW := hiLineW_q77) (lastLoV := lastLoV_q77) (lastHiV := lastHiV_q77)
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
end O08DMod77.Q77
