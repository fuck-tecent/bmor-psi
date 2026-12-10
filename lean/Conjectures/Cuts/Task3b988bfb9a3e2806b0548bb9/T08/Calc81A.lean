import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Product
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankA
namespace O08DMod81.Q81
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
def res (i : ℕ) := ([1, 4, 16, 64, 13, 52, 46, 22, 7, 28, 31, 43, 10, 40, 79, 73, 49, 34, 55, 58, 70, 37, 67, 25, 19, 76, 61, 80, 77, 65, 17, 68, 29, 35, 59, 74, 53, 50, 38, 71, 41, 2, 8, 32, 47, 26, 23, 11, 44, 14, 56, 62, 5, 20] : List ℕ).getD i 0
def dl (i : ℕ) := ([0, 0, 41, 0, 1, 52, 0, 8, 42, 0, 12, 47, 0, 4, 49, 0, 2, 30, 0, 24, 53, 0, 7, 46, 0, 23, 45, 0, 9, 32, 0, 10, 43, 0, 17, 33, 0, 21, 38, 0, 13, 40, 0, 11, 48, 0, 6, 44, 0, 16, 37, 0, 5, 36, 0, 18, 50, 0, 19, 34, 0, 26, 51, 0, 3, 29, 0, 22, 31, 0, 20, 39, 0, 15, 35, 0, 25, 28, 0, 14, 27] : List ℕ).getD i 0
def G : GroupSpec 81 :=
  mkGroupSpec 54 res dl (gopRect 27 2) (cdivRect 27 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

def layout : Layout G := ⟨27, 2, by decide, rfl, by decide, rfl⟩
theorem res_lt_all : ∀ c < 54, res c < 81 := G.res_lt
def slotIdx : List ℕ := [100, 102, 110, 142, 108, 134, 130, 114, 104, 118, 120, 128, 106, 126, 152, 148, 132, 122, 136, 138, 146, 124, 144, 116, 112, 150, 140, 153, 151, 143, 111, 145, 119, 123, 139, 149, 135, 133, 125, 147, 127, 101, 105, 121, 131, 117, 115, 107, 129, 109, 137, 141, 103, 113]
abbrev E_81 (u : ℕ) := { x : ℕ // x = O08DHist16.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_81 100 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (100) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_81 102 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (102) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_81 110 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (110) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_81 142 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (142) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_81 108 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (108) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_81 134 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (134) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_81 130 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (130) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_81 114 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (114) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_81 104 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (104) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_81 118 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (118) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_81 120 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (120) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_81 128 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (128) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_81 106 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (106) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_81 126 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (126) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_81 152 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (152) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_81 148 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (148) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_81 132 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (132) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_81 122 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (122) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_81 136 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (136) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_81 138 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (138) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_81 146 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (146) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_81 124 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (124) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_81 144 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (144) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_81 116 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (116) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_81 112 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (112) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_81 150 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (150) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_81 140 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (140) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_81 153 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (153) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_81 151 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (151) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_81 143 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (143) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_81 111 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (111) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_81 145 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (145) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_81 119 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (119) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_81 123 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (123) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_81 139 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (139) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_81 149 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (149) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_81 135 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (135) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_81 133 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (133) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_81 125 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (125) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_81 147 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (147) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_81 127 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (127) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_81 101 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (101) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_81 105 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (105) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_81 121 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (121) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er44 : E_81 131 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (131) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er45 : E_81 117 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (117) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er46 : E_81 115 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (115) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er47 : E_81 107 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (107) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er48 : E_81 129 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (129) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er49 : E_81 109 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (109) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er50 : E_81 137 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (137) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er51 : E_81 141 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (141) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er52 : E_81 103 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (103) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er53 : E_81 113 := by refine ⟨?v, haveI _x : ?v = O08DHist16.expRowA (113) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 54 → rowExp c = O08DHist16.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | 48, _ => er48.2 | 49, _ => er49.2 | 50, _ => er50.2 | 51, _ => er51.2 | 52, _ => er52.2 | 53, _ => er53.2 | _ + 54, h => absurd h (by omega)
set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 54) :
    rowExp c = packed 24 n1 (fun i => count 81 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 54 0 (fun j => decide (slotIdx.getD j 0 < O08DHist16.unitSlotsA.length ∧ O08DHist16.unitSlotsA.getD (slotIdx.getD j 0) 0 = 161 + res j)) = true := by decide
  have hm := (allRange_eq 6 54 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DHist16.expRowA_eq_packed (slotIdx.getD c 0) 81 161 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DHist16.slotVal_q81 s sz _ (res_lt_all c hc))
set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 54) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 81 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]


noncomputable abbrev z1 : ℕ → ℕ := rowExp
theorem good1 (N : ℕ) : Valid G 1 N z1 := fun c hc => by rw [show z1 c = term G 1 c from eval_rowExp_eq c hc]
def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 81
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 81 2 41 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 81 5 65 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 81 7 58 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 81 11 59 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 81 13 25 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 81 17 62 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 81 19 64 rank6Q
def rank8Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 81 23 74 rank7Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem scan_ok : fastScanW 32 14 81 62370 [2, 5, 7, 11] 240 200850 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 81) (t : ℝ) :
    O08DDensity.points 81 (27 * O08DLogShort.wheel) a t = O08DDensity.points 81 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 27 ∣ 81)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 81 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (81 : ℕ).totient)) (52 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 81 81 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 81 162 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 81 810 rank2Q :=
    O08DEndpointRank.extend (p := 5) (z := 65) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 81 5670 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 58) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 81 62370 rank4Q :=
    O08DEndpointRank.extend (p := 11) (z := 59) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 81 62370 ((240 : ℝ) / 62370) ((200850 : ℝ) / 62370) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 5, 7, 11]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 62370)
    (by decide : (13 : ℕ).Coprime 81) (by decide +kernel : O08DDensity.Invertible 81 13) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 810810)
    (by decide : (17 : ℕ).Coprime 81) (by decide +kernel : O08DDensity.Invertible 81 17) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 13783770)
    (by decide : (19 : ℕ).Coprime 81) (by decide +kernel : O08DDensity.Invertible 81 19) hb2
  have hb4 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 261891630)
    (by decide : (23 : ℕ).Coprime 81) (by decide +kernel : O08DDensity.Invertible 81 23) hb3
  have hW : 261891630 * 23 = 27 * O08DLogShort.wheel := by decide
  rw [hW] at hb4
  have hphi : (81 : ℕ).totient = 54 := by decide
  have hrho : ((240 : ℝ) / 62370) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (81 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (2 * (((200850 : ℝ) / 62370))))) ≤ (52 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb4 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 81).all fun a => !decide (a.Coprime 81) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 54) : ℕ) : ℤ) * (rank8Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 9 * (O08DLogShort.wheel * 54))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 81 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (81 : ℕ).totient)) (9 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 81 81 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 81 162 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 81 810 rank2Q :=
    O08DEndpointRank.extend (p := 5) (z := 65) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 81 5670 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 58) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 81 62370 rank4Q :=
    O08DEndpointRank.extend (p := 11) (z := 59) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 81 810810 rank5Q :=
    O08DEndpointRank.extend (p := 13) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 81 13783770 rank6Q :=
    O08DEndpointRank.extend (p := 17) (z := 62) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 81 261891630 rank7Q :=
    O08DEndpointRank.extend (p := 19) (z := 64) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have h8 : O08DEndpointRank.RankCorrect 81 6023507490 rank8Q :=
    O08DEndpointRank.extend (p := 23) (z := 74) (by decide) (by decide) (by decide) (by decide) (by decide) h7
  have hW : 6023507490 = 27 * O08DLogShort.wheel := by decide
  rw [hW] at h8
  have hrw : O08DEndpointRank.RankCorrect 81 O08DLogShort.wheel rank8Q := fun a ha hc n => by
    have h := h8 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 54)) (E0 := 9) (by decide) hrw ep_ok
  have hphi : (81 : ℕ).totient = 54 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep
def loLineW_q81 : ℕ := (Nat.add (Nat.add 0xed2a6cff41e1b8f980003cae03fa49db003fffffed48cc0ce3d2d74080003c2d49ffe4d6003fffffed66e2bc2cdc308480003bada0143092003fffffed84b98fd4bf23f080003b2f040a1c3d003fffffeda25122969fdceb80003ab17e2d603d003fffffedbfa9e8c32114c780003a34e9b4dabe003fffffeddcc45e4cb10ce7800039b969e8c656003fffffedf9a124e521ce118000393efc4ce6ea003fffffee1640a93feb622e8000396974398f8e003fffffee32ed58e1efbb19800039c61d693b0d003fffffee4fd80f1fed11a28000394b96450f99003fffffee6c7de5de98c0bd800038d211edec62003fffffee88e6f9009c358f800038598baa9ddc003fffffeea513c9b68a0eec800037e206cf6c51003fffffeec104d8871d32fd80003793fe84c4a5003fffffeedcc845850752c38000386f47e86523003fffffeef906b80af4a6fa800037f7a07139ad003fffffef15028c3e7af64d80003780fb4d91ff003fffffef30c31aa310c7998000370b4b42090b003fffffef4c48c9e45f0a288000369696953aef003fffffef67941f5cd82ae580003622d8704e43003fffffef82a595b500047c800035b00edbb8ba003fffffef9d7da06366a6908000353e37bff08d003fffffefb81ccd047c515d800034cd5117e51a003fffffefd2837f7a52f2708000345b900fa2be003fffffefecb1ceb7b5693580003566b69d0dd3003ffffff0076510300e38f1800034f58847c0cb003ffffff021dfdd32c69d9f80003485461abc91003ffffff03c228b32f2beef800034bd31a347f3003ffffff05679b912c4c1958000351e28c8113c003ffffff0710fd629bdb330800034ada3ba6bd4003ffffff08b66b1d4028a818000343e068f8f78003ffffff0a585befeafdda9800033cf5aa7797b003ffffff0bf6d77614fa01c8000336192dbe906003ffffff0d91e4a92b7fa55800032f4b850685a003ffffff0f298b041607ae28000328f49481981003ffffff10bdee7e07e582880003394a7821307003ffffff125ab0acddaaf67800033273426b56f003ffffff13f3ebed97c2260800032bb15d0e67c003ffffff1589c5f435dd7c08000324fa20bdb36003ffffff171c43a2de3c203800031e51694148f003ffffff18ab6d08d5aeef98000317b693d3d88003ffffff1a3748f8e571724800031129af22fdd003ffffff1bbfde5f86f0ed0800030aaa9cae37b003ffffff1d4534521ecaf1480003043940cbc85003ffffff1ec75195e9dc5b280002fdd26defd61003ffffff20463c48655e53980002f77f65172ad003ffffff21c1fd3e5d68a8180002f169b40346d003ffffff233aa6e75ce0ab5800030252d807a47003ffffff24bbe19d1547afb80002fbf40f8dc6f003ffffff2639dc55934080c80002f5a28a91d38003ffffff27b4ae2a90fc67680002ef5e5a77e01003ffffff292c5dfca40762580002fa9bef7e9a5003ffffff2aa939e1cb037cd80002fa29aab23e5003ffffff2c26b38a1e1024980002f3dcdda0809003ffffff2da0a242fb0ee6980002ed9d2e768b0003ffffff2f1771d86549e5080002e76aac3209f003ffffff308b27c0af0727b80002e145685a152003ffffff31fbcb0feec71f480002db29b920bf1003ffffff33696160661a10d80002d5215084546003ffffff34d3f34eb29a9cd80002cf227298a61003ffffff363b851642ab5cc80002c93039b7a5e003ffffff37a01dbfee3205080002c34a8bdd9a6003ffffff3901c3a853bdd4280002bd714e76914003ffffff3a607cdabf339dd80002b7a493d620f003ffffff3bbc4fb8e82169a80002b238934d45a003ffffff3d1559a1d12e04a80002c3636d3ed12003ffffff3e77236bb1a61fb80002bd8ae75d04f003ffffff3fd5e9796c3e25680002b7be8873294003ffffff4131c94cdc859dc80002b1fe6351d2e003ffffff428ac90cdbd36ba80002ac478d8b027003ffffff43e0ee3f1a18acf80002a6a26033616003ffffff453440b197ccac280002a1067b785a2003ffffff4684c484a00bb9e800029b763e8f646003ffffff47d27fd43017be38000295f1bd9c342003ffffff491d79ac68bb321800029078de794a9003ffffff4a65b6ba8c50e36800028b0c4326c5b003ffffff4bab3d465ee87a38000285aa00b8a5c003ffffff4cee12b7f214920800028053785a6cd003ffffff4e2e3cf9a6616aa800027b08325c288003ffffff4f6bc197635334c8000275c815e87c5003ffffff50a6a625ef940eb800027f669f6bd28003ffffff51e5f9d10e74135800028260bc08076003ffffff53277f22b118004800027d120695f3f003ffffff546608a3d07533c8000277ce554eb8b003ffffff55a1f057467c485800027295e91f3c9003ffffff56db3bc787c7405800026d65c9b7fa2003ffffff5811efe7b5bbf95800026845a6e6ff1003ffffff594613d21ca5ae480002632dfaf9b3d003ffffff5a77ab5e4829e5e800025e20dfe6d7c003ffffff5ba6bc52c04a3ef80002591e9712fce003ffffff5cd34c154b5f1bb800025426b18148f003ffffff5dfd5ff07ff2f6f80002550efbc00e3003ffffff5f279509b40a1cc800026149d6722ac003ffffff60588a78373efc7800025c416b68d3f003ffffff6186abb6a6b5f7a800025743c678ce3003ffffff62b24e2b90c6b2c8000252507ab4097003ffffff63db76d9b040c19800024d679c8c7a0003ffffff65022b4472dc4b7800024c1f7916383003ffffff6627ebd4b7dbfc1800025aa11a675a4003ffffff67558bfbc34091b8000255a762d03a9003ffffff68806039523b9d78000250b4962273e003ffffff69a8bc0cb4adb7b (Nat.shiftLeft 0xd7dc34a8003fffffdde1b9f79b2ec44180005e0e21acc57c003fffffde10c7235e67be2180005d44b3c05a1d003fffffde3f69a72c18ef7c80005d2cba0a9486003fffffde6df34712b1269480005d692bdb3d4f003fffffde9cabf659583edf80005dfef4e5c36e003fffffdecbb405a63da7f280005d35d30293a5003fffffdefa4f24b291075b80005c6f4a153b9a003fffffdf2886ed9a2d014080005ba95e0c471f003fffffdf565bcd3be9f24680005ae6387a7f3f003fffffdf83cf12c1f29d2a80005a2422bda758003fffffdfb0e12be8287f73800059bc8ccad4ca003fffffdfddb3637471d8f180005a2aedcb8290003fffffe00ad4ca23628ef780005aa660712e58003fffffe0381ba36958ae1e80005a2fc3aee17b003fffffe0653f29f497a58b8000596f5a6c8598003fffffe091f6e13655733e800058b089defc6f003fffffe0be4f301e47eaec800058a0343c507b003fffffe0ea931361680f81800058bc67433dcc003fffffe116fd15e6b2d422800057ff38257e8d003fffffe142fcb78117e3428000574377f5a25c003fffffe16e9e6d6bbdccc98000568957dcf606003fffffe199e32d5db77c0b8000573a54c6d5f8003fffffe1c57947402564408000569c63d3f285003fffffe1f0cd654db1b9e5800055e3b72d9695003fffffe21bbf4af0d6808b8000566cf24a30f4003fffffe246ea1c116a18ee800055f996e7a24b003fffffe271f1d53e9b6fa3800055425c949863003fffffe29c93033083819b8000548ca18dcec6003fffffe2c6d969022f7287800053de803765aa003fffffe2f0c75192b21245800054aa41d0e3e0003fffffe31b1e4c779d2b21800053f5dc955b5d003fffffe34519458633702380005342f8dd8a93003fffffe36ebac1afcf6dc280005291936cdce0003fffffe39803a0198ea0a9800051ec95bbc719003fffffe3c0f782bcc7975f800052b7097ff478003fffffe3ea55e843b5d879800052853f80424c003fffffe4138d4ea66da464800052dae633fc45003fffffe43d05bae027a1c48000522a8292380e003fffffe4661b11744cb7c68000517b92237ae8003fffffe48ed8e526a35ebe800050ce149cc3a3003fffffe4b73ffa01da741180005021b4e9f730003fffffe4df50f5b5f3663080004f7766222362003fffffe5070cc579bc34a780004ece31ebeebb003fffffe52e73e803ece95a80004e265ee71972003fffffe5558722832b071a80004e27e8d35762003fffffe57c904c43d9c94c80004e5c3935b210003fffffe5a3c8c986fa276180004e95b68010f8003fffffe5cb08a5fefe2e9b80004e90a1fba58f003fffffe5f25b65f00e9db180004de97806a16b003fffffe619502d0d6fd80780004d43b2fcb2e7003fffffe63ff212356fa6a480004c9f4a7d4617003fffffe66641c26a8a705a80004bfc3e708462003fffffe68c3fec896a116180004ca252bee2b8003fffffe6b286c18b32bfa580004c3947674027003fffffe6d8acb717dea41d80004b9724ccfed4003fffffe6fe7854c358b0d980004af659af4268003fffffe723f38cce9f3e0b80004baa1fa588db003fffffe749bf62f59c54a080004b373d055bde003fffffe76f633135daf7d680004a9750cc1a5c003fffffe794aee47109ecb7800049f8b74e4133003fffffe7b9ab4acff3b7168000495b6ae85642003fffffe7de590bb28839d1800048bf6e676ec2003fffffe802b8cd7e19084e80004824b999c30f003fffffe826cb3431bc8c778000478b4c64ac22003fffffe84a90e43963861d800046f32435f20b003fffffe86e0a786c9f9e5f8000465c3e440bca003fffffe89138a2c0f1c386800045c69ac02c52003fffffe8b41c04b1eacaeb80004532343ebe2d003fffffe8d6b5279caacff58000449f0553da0d003fffffe8f904b52465474a8000440cab08033d003fffffe91b0b2f96b9f59e8000437c4f131d41003fffffe93cc97892971e07800044517f86cb70003fffffe95eebb0f0203194800043dae16e1dab003fffffe980de878ac8c3c38000434a9a8d1346003fffffe9a283dfeea3cfe7800042bb87f17afa003fffffe9c3e1a5f20d490e800042a5836c3184003fffffe9e52b54f154932b8000431ebd0e3cb0003fffffea06c39bf6fab31380004290150e886e003fffffea280bb0838f4d6a8000436cea3f9c34003fffffea49bca2914fbecf800042f1e34936f1003fffffea6b39ee2c619d1e80004263acebeb05003fffffea8c6bc63ee08dee800041d6a0da81cb003fffffeaad572a706a5f9080004162a9a300f8003fffffeace03a6b19e8bbd8000423dbb98210f003fffffeaef27b12bb0214d800041b112565a60003fffffeb10004447855ab8800041fa88ace244003fffffeb30f437108b4fef80004217104de764003fffffeb5208826736345c8000418a6590be44003fffffeb72cddc39a3e923800040ffa5e1b880003fffffeb934dd17bc0685480004075ac942437003fffffebb388b34de3c43e8000407f3ace8c3a003fffffebd3bf6b8f10ff20800040e096d88dbd003fffffebf438645fa0d578800040573721b543003fffffec14641c31ee8fc380003fceae3354ce003fffffec344b7fd9142d4780003f4748a09a72003fffffec53ef2fea5343ff80003ec0a37288fa003fffffec734fa75a7915ca80003e3bd5f2f125003fffffec926db17388c48880003db7c417f01f003fffffecb1499da4c2543480003d34c985d89a003fffffeccfe40c72bfa6ea80003cb2e1097822003fffffecee3d87b2dd9dce80003c320b3f598f003fffffed0c569807e005ad80003c3d6cbef15b003fffff 16384)) (Nat.shiftLeft 0x80007d86ef977077003fffffca77ecd437cface380007dd18b29da61003fffffcab6cd2df53d935680007d1eda061719003fffffcaf56bdaf570a06180007c4f7015f918003fffffcb338791a0017db280007c9614b43754003fffffcb71de848d391eca80007bcc18acd50a003fffffcbafb7f00c20e10680007c0f93ecb228003fffffcbedcc3ff66a5b7c80007c51202718f0003fffffcc2be6eb312a914d80007b89444d2773003fffffcc69b84b71b228b480007bb9de8fc768003fffffcca7860b7a720ed980007b0467dcf033003fffffcce5170c3e61010d80007b18190be085003fffffcd2292353b40156880007a83d0ef4bea003fffffcd5fe4bf596c60b78000797b5ba2e16b003fffffcd9ca260e75434e7800079da7529ec09003fffffcdd9854d032b3615800078fee5660932003fffffce160df2acb953f58000791f4bd4f088003fffffce528d2ef0bc8d8b800078f2af053730003fffffce8f06eaa52ff8e7800079ea0ad9942b003fffffcecbfa78062ad59b8000799c71e9464f003fffffcf08d942e1d448b18000789722bff897003fffffcf452505949a4d838000779328460889003fffffcf80ee882d24e119800077cf0a19425c003fffffcfbcc77eee16a8f58000771fea439abd003fffffcff865713b166bf6800076e4127e3daa003fffffd033c6fac6feb325800076af83a16401003fffffd06f2f02014bef86800075afd4f662fb003fffffd0aa06dc2ae57d78800074b24cbed5bb003fffffd0e46010ebf271ae800073b706a12643003fffffd11e3b8938008f7c800072bd951050ec003fffffd1579a4aac085887800073480b34f045003fffffd19139c8426204d0800072e3b56f1e21003fffffd1ca9f11a1339332800073c38a0aeaa1003fffffd2048029edae322c8000738c78f2a197003fffffd23e5637086fccbb800073ead2de85bf003fffffd278400781cabc3080007329d184bb44003fffffd2b1dfd1e8b3db1d800072322052decd003fffffd2eaf8e34a5be73f8000713bb76c1c53003fffffd32396ea416a6d1480007048eeed49f7003fffffd35bbb9da4e6ac9080006f5766014578003fffffd39367507efaee2b80006fc87a237029003fffffd3cb419e2e508c8c80006f06123e65b2003fffffd402cdd3ca73fbe180006e17542e296f003fffffd439d97f20f9da3580006d2a977b3f55003fffffd4706eccbc1efb4980006cee8dafd874003fffffd4a6d705d038e1c380006db6c6f1b162003fffffd4ddb1a5c32e5b2280006d85bb9c6837003fffffd514837af036840580006daff0c6d7a9003fffffd54b4bf8481214ac80006d3c7d0f552e003fffffd581f8d5da7e0ea280006c51e33a1b20003fffffd5b821cb1fcbd84f80006ccd35808104003fffffd5ee7ed37b3f728880006d85a273cf27003fffffd62544231ccf6ca380006cae9409dac6003fffffd65ba02504001ae980006bdaa7108c72003fffffd691890d64fdeb6e80006c6abdc92ff2003fffffd6c7c3a26670155d80006b822cf02963003fffffd6fd850876aa056d80006ac34b82fbec003fffffd732ded39326931580006b430163af92003fffffd76888d943c4f84580006a5d05ec63a3003fffffd79db7aaf3b06843800069971ef70e85003fffffd7d27cd7d28b5ad880006a227877c699003fffffd80795305114e70d8000693ef39041d8003fffffd83c34fe0d47e4e48000685e10a314b6003fffffd8706433b76cf1c78000677e77f9985e003fffffd8a4236ba6e30a04800066a07af4c598003fffffd8d773b5eaeba5868000671feeed7d35003fffffd90af934486e7e9b800067b3ca1f6f11003fffffd93ecf0425a1d643800067201e57aee3003fffffd9726b7ca72bc5d180006642b2fd5d42003fffffd9a58d0334746a2480006642e38b054f003fffffd9d8a0568d68bbbe800066181a4feeaa003fffffda0bba5225ad6520800065c298a4ff26003fffffda3e8dca8ab2322e800066426acfc8b7003fffffda71af972355ba3d8000669d622d3e6f003fffffdaa50b56d5e965f7800065c2618c3601003fffffdad7eca0a5c8f3c18000665c75f89e81003fffffdb0b1499dcbfce9680006597fdb9b159003fffffdb3de5aa3ccb9245800064be15767017003fffffdb7044ea5641a06a800063e7424e89ae003fffffdba238acc09763be800063119c02c917003fffffdbd3c18f16d52da08000623d35340b39003fffffdc04e0543fdead2b8000616b95034b7a003fffffdc35963773b1964f800061ee6759f7a8003fffffdc66822b2292ca3e80006152871bbaaf003fffffdc9735d4bbeb0e72800060830e38f9b9003fffffdcc77787bfdf078680005fb4b334355e003fffffdcf751e8e3004c6180005ee80ca6121e003fffffdd26c5ea7f2bf40680005e1d199d3ab7003fffffdd55d48c7cdb172080005d533959d229003fffffdd847e5ced6077b580005d1b279da8bc003fffffddb2ff5694ee961780005d67 32768))
def hiLineW_q81 : ℕ := (Nat.add (Nat.add 0xed2fd3da9b863bf980003ca3370a6e1b003fffffed4e4b72c08f9e5280003c2284b941b7003fffffed6c5d012557beb480003ba2e283c53b003fffffed8a2ebf2f139d3880003b244e2493a4003fffffeda7c132684caa6480003aa6c3c420b6003fffffedc514e20c0d16e580003a2a49114e9f003fffffede22a500b41d7ae800039aed10aded8003fffffedff0202cb16aa818000393459b92a0a003fffffee1b9c7b7c19a47580003963d7c2d797003fffffee38268e767ca726800039bba5cbb475003fffffee552c24389c38e1800039412671be5e003fffffee71ccff556e00fc800038c7aa2306b6003fffffee8e311d0e7830a78000384f3158bc87003fffffeeaa58fc5b8739f5800037d7b47b3a2d003fffffeec6451ca4a90a078000378ef06d7c2e003fffffeee1fb626d3bcc228000386503e68501003fffffeefe3f6be3daed54800037ed6a123dea003fffffef1a366813791a3780003776c768eab4003fffffef35f21254a6cc658000370124f55fb5003fffffef5172eac2df9a108000368c78657c32003fffffef6cb96c52a04f5580003618c25e389e003fffffef87c61245ae1235800035a600dba212003fffffefa29956e4cc178e8000353431defe46003fffffefbd33b3752e4dbc800034c3537c068f003fffffefd795a03f97172f8000345381f40d02003fffffeff1bfa3940a70c98000355ccd4eb6b0003ffffff00c6ff29682f200800034eba71d3104003ffffff026e60906fdc7f78000347b72c2751e003ffffff0412404b529be7a800034b845761ad3003ffffff05b5774b0d953ee8000351469e688d7003ffffff0760a34ba50a3b6800034a3e786220f003ffffff0905c6aa1b2143b80003434584bfae8003ffffff0aa76d858e7051e800033c5af1f43ec003ffffff0c459f0ed9397d780003357f52c63b1003ffffff0de062bf8956f41800032eb1d6a5cf8003ffffff0f77bfa9df04e578000328af9b12ff6003ffffff110bc9e92f222fb8000338b213bed71003ffffff12a8770d4ae44288000331dfeff21da003ffffff14416b17bda7d95800032b1a0507b9c003ffffff15d6fb8403df545800032463a9dbbc5003ffffff176931449becefd800031dbb20f9924003ffffff18f812b80e5370c800031720d2adc4f003ffffff1a83a6fc097113a800031094752952c003ffffff1c0bf508b3f2cd2800030a15eb86f6b003ffffff1d9103deb06b3db8000303a5188169e003ffffff1f12da2c5a496f080002fd42b92d3a8003ffffff20917f415de7b4580002f6ebf55b048003ffffff220cf880eae424c80002f12a353f634003ffffff238555f6a13358a8000301c11162504003ffffff2506745d3b3498f80002fb6278d4b1d003ffffff2684294b6c1dd9580002f5117f8b73d003ffffff27feb5b4750401f80002eecdda5d96c003ffffff2976205903ea34980002fa59bb94cdc003ffffff2af160cd83d0aea80002f99a7cfa79c003ffffff2c700ff526394c580002f34de103428003ffffff2de9ba8723b6ca180002ed0ebb74f7a003ffffff2f60459483b5cc080002e6dcc47d389003ffffff30d3b7885e5158f80002e0b7b384a25003ffffff3244170274df0d880002daa0dfe05c8003ffffff33b16b095def85480002d494b34cbad003ffffff351bb8678820f7580002ce9661a830f003ffffff368307211169abb80002c8a4b5eb120003ffffff37e75ce7207ba0380002c2bf953e669003ffffff3948c02b1d6cbfc80002bce6e50e1c4003ffffff3aa736f974cebef80002b71a5f363f2003ffffff3c02c77db0bc02b80002b200f278ab2003ffffff3d5b82dc2b5b03c80002c2da9165a60003ffffff3ebd3acc8fc8d4d80002bd024098828003ffffff401bbf59d2a72a780002b73670171d9003ffffff41775df73ab6a9480002b176d967807003ffffff42d01cab940669f80002abc43ac10d6003ffffff4426021ef7e22a680002a61bf347b9e003ffffff457912e6ca502ab80002a080457b86e003ffffff46c9563bee143d2800029af097fe970003ffffff4816d1c92f7cb6780002956ca680531003ffffff49618b4092620fb800028ff457b131b003ffffff4aa98889a7a4ebc800028a873e06316003ffffff4beecf537a96cca800028525e8f30e9003ffffff4d31656d95eae60800027fcff102822003ffffff4e71508514ec07f800027a853b7aa12003ffffff4fae963ab6c2e0f800027545b1315ae003ffffff50e93c0e9a63285800027f316c6f29c003ffffff52266af8019f8b48000281df5f0479a003ffffff5369bb64626ba78800027c90e1e7cc6003ffffff54a806eab0b41d680002774dc2490fb003ffffff55e3b0da3a037498000272158f594bf003ffffff571cbeaa355a538800026ce94a97861003ffffff585336501a730928000267c67174fcb003ffffff59871c251939ff38000262aeffb97e8003ffffff5ab8769992b198e800025da27751b17003ffffff5be74ac34c189a48000258a068bfa53003ffffff5d139ddfacc50278000253a9179b792003ffffff5e3d754cfca7d488000254de852ddd6003ffffff5f65dc827258ac48000260cd48bd0ae003ffffff60984ad9374270d800025bc56fdb06a003ffffff61c630776f52b578000256c806680ea003ffffff62f1975b3a8b0528000251d54e9571a003ffffff641a84dc3db5f7f800024ced0622631003ffffff6540fe330c7fd55800024bf1d677f15003ffffff6665849096f9dac800025a2736bb22f003ffffff67940c6d3b4e46780002552e136da3d003ffffff68bea65035c4abe80002514bb4f5391003ffffff69e6cccfe94085d (Nat.shiftLeft 0x39be43ef003fffffdde97ab433d45cc980005dfeca461fca003fffffde1885e9587e303d80005d3612d80af6003fffffde47217234edb6e480005d2295f97679003fffffde758d6416fa2b4280005d5fbf9e7e76003fffffdea452c34c1d36bb80005defd43b3031003fffffded35aed8cf9b76c80005d2765ba88b3003fffffdf01ef201bb12c1f80005c603e34e9f3003fffffdf301fa54bb3b4a880005b9b2e6312b8003fffffdf5dedb9f4d7b32880005ad746f426fc003fffffdf8b59baddb8110280005a153bc65aca003fffffdfb864d46310e98c800059b2cac0a1da003fffffdfe52353f81d7c0480005a1c25a8b691003fffffe0124ce2e958b73680005a9d5c2945fb003fffffe03f84ee3c59985f80005a211a695259003fffffe06cabb886bc88b380005960bbd1bec4003fffffe0995c8ea86e790d800058a1f5fb0b2b003fffffe0c5ae00d97bc6cc80005896b922edf0003fffffe0f1d405670053c3800058aded0a1fee003fffffe11e5091ab637b28800057f0b0543b6c003fffffe14a49647011403280005735137e7b94003fffffe175e46449664b2f8000567afe4361d7003fffffe1a1225886d8bb13800057311a5684d6003fffffe1ccb12979d8cc388000568e24369008003fffffe1f8017202820b1f800055d588318090003fffffe222eca9d3f81e1c8000566493be8755003fffffe24e089125c40286800055eb820fd577003fffffe279143a8fe63b54800055344d4e79ba003fffffe2a3aed39a7fd52b8000547ea30eda61003fffffe2cdee9687a2cebd800053d653cd2679003fffffe2f7d585deb96b6c8000549c5828fd44003fffffe32228a7e71fd81b800053e803c37329003fffffe34c1d19e6aa4bba800053352b4e34e5003fffffe375b81ebaaea3da80005283cbad923c003fffffe39efa72ce27afb8800051e491eb9fb1003fffffe3c7e6e3b45b21d1800052a9622e2aed003fffffe3f142206d05205a8000527ca90555c5003fffffe41a5e5d396af297800052cd59bc6311003fffffe443e7790b2f72568000521cfbfc584e003fffffe46cf663c6f036ad8000516e17105109003fffffe495addc7df9f940800050c0a5189d90003fffffe4be0e99f00b06a180005014c3143ad0003fffffe4e619683bdc749680004f6a0dd5c8a8003fffffe50dcec56e924abd80004ec0dfa891f1003fffffe5352f9ed6e4ae8380004e191df886d1003fffffe55c3c9521ad3d0e80004e1fbb983aef003fffffe583264ed7344da480004e4f0e4f90c6003fffffe5aa741a9b35743980004e8d9f434583003fffffe5d194efdc76fc2d80004e8392b5de20003fffffe5f8fc9cce10f97880004ddc747c41de003fffffe61feb3d160288af80004d36b5c74ac8003fffffe64686fd2d7719b680004c9259329d08003fffffe66cd08f7a53328c80004bef590671b3003fffffe692c89f7645b99180004c9a7abb2572003fffffe6b90267a45a1d3680004c2c786c390a003fffffe6df2b94f9cfb10c80004b8a61d85631003fffffe704f129c50e208b80004ae9a2c20f44003fffffe72a665ccbcb4ab880004ba27a47c0ff003fffffe75027abeabc464f80004b2aa25ce3da003fffffe775cc5533e9b07480004a8abcb1269e003fffffe79b12143d222a52800049ec29c1e32b003fffffe7c0088a5f2388b48000494ee98bb6f1003fffffe7e4b05f9795d043800048b2f3c94077003fffffe8090a391b525534800048184b2d6d1a003fffffe82d16bd7ff0188a8000477eea4d8244003fffffe850d690aa74daac800046e6ce698f30003fffffe8744a5512b200cc8000464ff4da4d3b003fffffe89772aa8e679c8d800045ba5830d8f3003fffffe8ba5030e77dca7f80004525f88ad681003fffffe8dce3880be4486980004492d61c707c003fffffe8ff2d4d33a49168800044011091dba3003fffffe9212e2eaa13b04480004370334e664e003fffffe942e68e816f27d88000444a6a443abe003fffffe965017c294f5c92800043cedd40e3cd003fffffe986f279033663fa8000433ea2f8e697003fffffe9a892226132cd30800042af9779ad47003fffffe9c9ea45407ce3838000429e99ed8a97003fffffe9eb168abe372f2980004312e4477d03003fffffea0cc3351d5488288000428448f10686003fffffea2e05b011ede31080004366116765fb003fffffea4fb098d8438fbb800042e62eff440f003fffffea712b0f8bacaa9e80004257ffe9333a003fffffea92576557f7cf3b800041cb009173bb003fffffeab33d3ab7a0de678000415c6eb86e26003fffffead3e07da459495f800042322dcdfcef003fffffeaf50507c94ea47e800041a58bcc937a003fffffeb15d8239057c8bb800041f406a84c64003fffffeb36ab3e9ee3e4898000420ba779ed69003fffffeb57d7ca6ff17f9e8000417f8b075e68003fffffeb7897e3b2a34d5d800040f45143e173003fffffeb99124d722df9408000406a5f6049da003fffffebb947cf95ecce2f80004078e9a18dbf003fffffebd95e867721cde0800040d5c4da2d80003fffffebf9ef33be5a6ee98000404c09ac6220003fffffec1a157ddbd0360880003fc38dc1b07b003fffffec39f795ec95d01f80003f3c2fb6f87c003fffffec5995fe4a66a0b980003eb61249a1fb003fffffec78f1571cdcf9bd80003e30cc0fe6ba003fffffec9809fb3bb99fa380003dacc1cb8f6f003fffffecb6e0abfc774c4780003d29cec4f311003fffffecd575e28d1778a080003ca7f381a512003fffffecf3ca2ad2d58e0180003c272ae568e0003fffffed11de0cbb17d0b380003c37841a4720003fffff 16384)) (Nat.shiftLeft 0x80007d7327bac8e0003fffffca825997de14b91680007dc21bba8859003fffffcac122227d245ccf80007d0a3e0503e2003fffffcaffbfd7a570bb1b80007c402179bb73003fffffcb3dcd58174b977480007c819e147f09003fffffcb7c21eefd4c585080007bbceec31d07003fffffcbb9ecaba560b54c80007bfb3d54af26003fffffcbf7ff3545ad6f8380007c4213eefcea003fffffcc360d00822e325f80007b750e15f695003fffffcc73daebdbf1382580007bac197b8972003fffffccb19a7bcf05cfef80007af1b93a3f35003fffffccef29d61bf73b9680007b0acb5a916f003fffffcd2c92f69cb7f2bd80007a6fe1a78a06003fffffcd69e6fee0c23123800079674bb05fcf003fffffcda69b63c7436536800079cbd9c8a58a003fffffcde374296f7a7e4f800078ec3f5509a6003fffffce1ff7717bc4da24800079123eaa74cd003fffffce5c65b74d87a289800078e445ce6e1b003fffffce98d65a05419cd8800079dbb8850f9e003fffffced5be02e36abdeb8000798a4691a022003fffffcf12a5a081ae8d9e80007883b9623aa9003fffffcf4ee7f93e4c01278000777fcaf1acff003fffffcf8aa89097b2ea52800077c23abbed77003fffffcfc673836f407bc18000770caf281f6f003fffffd0020fec26e3d69a800076d72850f9a0003fffffd03d5876957895168000769c656a3623003fffffd078ca1a9c974cea8000759cc8b94428003fffffd0b3992c9b00466c8000749f4d0598c9003fffffd0ede980ab918307800073a3df810287003fffffd127bc239c606a59800072aaae9dc4f9003fffffd16112258edfa7218000733a45d21ef9003fffffd19aaa3560b29f74800072d62491caf7003fffffd1d3f9cad608c7b9800073b7069fbdcd003fffffd20dd1ef91ab990c80007379d7d8f5a7003fffffd247b266c2e660b4800073deb549f624003fffffd28190f91442ae1180007317540b7906003fffffd2bb2d2a639dccee8000721fafc86cf0003fffffd2f43da95d549cfa8000712a7e643161003fffffd32cd38ddda11e008000703698b0319f003fffffd364ef4e66fbeaf680006f451d05c6a0003fffffd39c927fcea8e53680006fbcac845f49003fffffd3d462403c99eff380006ef3e820ba62003fffffd40bea74091faf3180006e053d07f11b003fffffd442edb2e9d6b74980006d188dc35733003fffffd4797a98ce3a647480006ce1b98658ab003fffffd4afc7c8a2573a9780006daabba37592003fffffd4e69cfcb51634d080006d73e318903b003fffffd51d7af60d8f430780006da353beb9d5003fffffd5542e59283c8c3b80006d2ac41546e9003fffffd58ae22146b9a8e080006c4038031d81003fffffd5c102d917c4d10880006cc0c04358e8003fffffd5f7566a7557c04d80006d791c3074b8003fffffd62e17c42654c83c80006c9df719170b003fffffd6646dbb90827f7d80006bcf408b9409003fffffd69a4ccccd1bcbd580006c5a3a880afe003fffffd6d083449e12c1ca80006b71bb8ec884003fffffd7063c989705cf1680006ab808b9bd00003fffffd73b8aa942f2a2c480006b32a88a16b9003fffffd77132af419320ff80006a4cb3f3e384003fffffd7a6597f585e6d0c8000698bfff56476003fffffd7db13c3e1b5b8b880006a1275208174003fffffd8102981518f4fe68000692f060a10bc003fffffd844c170224a24338000684d268c54db003fffffd878e86e7aee59098000676d6b7763bd003fffffd8ac9fbe0bc251048000668faddd21a6003fffffd8dfe82580c4523380006714523ce007003fffffd913627f9dba8fcf800067a83f6898bb003fffffd9472fb8a197542b8000670f7fc57fa1003fffffd97acd380784f37d80006632e608a8f8003fffffd9ade739a0734f5980006638865d3fb4003fffffd9e0df2d6455b98780006607a0fa7023003fffffda140743a9ef51e8800065b75000e178003fffffda46c25ac95d8295800066372e70503b003fffffda79e5998b9258ed8000668ddc085666003fffffdaad4638eb7d5a7d800065b22680d23a003fffffdae01fbc5d28d75f8000665149b5570c003fffffdb134110e48af9e480006587df369f75003fffffdb460bf610a78c54800064aef03f57ae003fffffdb7863f9b008fb29800063d74200aca9003fffffdbaa5000b4e3020c800063019fc24e17003fffffdbdbd15a02fef9ba8000622e0268dc14003fffffdc0ce8e33cbf8fa78000615bb74975d7003fffffdc3d9729f91b4e5f800061e3b3a8be64003fffffdc6e774c488965aa80006143a7343ef9003fffffdc9f2a8b2c0171078000607357913d36003fffffdccf649aa9a3b42680005fa5067f60dc003fffffdcff37a20d7df17880005ed86f6ff3b6003fffffdd2ea45cc7584caa80005e0d8bf1a6e8003fffffdd5daba4a5b0c14a80005d449c491f77003fffffdd8c4e7352a51e9780005d10c8af2058003fffffddbab3df8e5c0d7480005d5e 32768))
def lastLoV_q81 : ℕ := 77371248584845818393034986
def lastHiV_q81 : ℕ := 77371248587950283467892804

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 52 9 54 regW39 lastLoV_q81 lastHiV_q81 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 52 9 54 regW39 loLineW_q81 hiLineW_q81 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 52 9 54 regW39 loLineW_q81 hiLineW_q81 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 52 9 54 regW39 loLineW_q81 hiLineW_q81 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 52 9 54 regW39 loLineW_q81 hiLineW_q81 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 52 9 54 regW39 loLineW_q81 hiLineW_q81 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q81 : LinSpec 81 52 9 loLineW_q81 hiLineW_q81 lastLoV_q81 lastHiV_q81 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 81) (qMulV := 1) (cMulV := 1) (E := 52) (E0 := 9) (phi := 54)
    (regW := regW39) (loLineW := loLineW_q81) (hiLineW := hiLineW_q81) (lastLoV := lastLoV_q81) (lastHiV := lastHiV_q81)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok
def halfPlan : O08DHalf.Plan where
  r := 27
  d := 2
  base := fun c => (c % 27) % 27 + 27*((c/27) % 1)
  ext := fun c => (c % 27)/27 + 1*((c/27)/1)
  div := cdivRect 27 1
  carry := fun i p => 0+1*(if i/27<p/27 then 1 else 0)
  rp := by decide
  dp := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfSmall : O08DHalf.SmallSpec G halfPlan where
  sz := rfl
  bl := by
    have h : ∀ x : Fin 54, halfPlan.base x < 27 := by decide +kernel
    intro x hx; exact h ⟨x,hx⟩
  dl := by
    have h : ∀ x y : Fin 27, halfPlan.div x y < 27 := by decide +kernel
    intro x hx y hy; exact h ⟨x,hx⟩ ⟨y,hy⟩
  uniq := by
    have h : ∀ i j p : Fin 27, halfPlan.div i p=halfPlan.div j p → (i:ℕ)=(j:ℕ) := by decide +kernel
    intro i hi j hj p hp;exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨p,hp⟩
  act := by
    have h : ∀ x y : Fin 54, halfPlan.div (halfPlan.base (gopRect 27 2 x y)) (halfPlan.base x)=halfPlan.base y := by decide +kernel
    intro x hx y hy;exact h ⟨x,hx⟩ ⟨y,hy⟩
  phase := by
    have h : ∀ u : Fin 2, ∀ x y : Fin 54, O08DHalf.chi u (halfPlan.carry (halfPlan.base (gopRect 27 2 x y)) (halfPlan.base x)) * O08DHalf.chi u (halfPlan.ext x) * O08DHalf.chi u (halfPlan.ext y) = O08DHalf.chi u (halfPlan.ext (gopRect 27 2 x y)) := by decide +kernel
    intro u hu x hx y hy;exact h ⟨u,hu⟩ ⟨x,hx⟩ ⟨y,hy⟩
  ortho := by
    have h : ∀ c x : Fin 54, O08DHalf.sumI (fun u => if halfPlan.base c=halfPlan.base x then O08DHalf.chi u (halfPlan.ext c)*O08DHalf.chi u (halfPlan.ext x) else 0) 2 = if (c:ℕ)=(x:ℕ) then (2:ℤ) else 0 := by decide +kernel
    intro c hc x hx;exact h ⟨c,hc⟩ ⟨x,hx⟩
theorem halfSpec : O08DHalf.Spec G halfPlan := O08DHalf.expand halfSmall
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfTwist : O08DHalf.Twist halfPlan where
  inv := by
    have h : ∀ i p : Fin 27, halfPlan.div i (halfPlan.div i p)=(p:ℕ) := by decide +kernel
    intro i hi p hp;exact h ⟨i,hi⟩ ⟨p,hp⟩
  sym := by
    have h : ∀ i p : Fin 27, halfPlan.carry i (halfPlan.div i p)=halfPlan.carry i p := by decide +kernel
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
  | _ => 0
theorem halfGood1 : O08DHalf.Good G halfPlan 1 (lenBits 2) y1 := by
  apply O08DHalf.initial halfSpec z1 y1 (fun c hc => eval_rowExp_eq c hc)
  change ∀ c < 54, y1 c = O08DHalf.start halfPlan (lenBits 2) z1 c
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
  | _ + 54, h => absurd h (by omega)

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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c12 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 12 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 12 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c13 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 13 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 13 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c14 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 14 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 14 := (by conv => rhs; whnf); ?_⟩
  decide +kernel

end
end O08DMod81.Q81
