import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Product
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankB
namespace O08DMod65.Q65
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
def res (i : ℕ) := ([1, 2, 4, 8, 16, 32, 64, 63, 61, 57, 49, 33, 12, 24, 48, 31, 62, 59, 53, 41, 17, 34, 3, 6, 14, 28, 56, 47, 29, 58, 51, 37, 9, 18, 36, 7, 38, 11, 22, 44, 23, 46, 27, 54, 43, 21, 42, 19] : List ℕ).getD i 0
def dl (i : ℕ) := ([0, 0, 1, 22, 2, 0, 23, 35, 3, 32, 0, 37, 12, 0, 24, 0, 4, 20, 33, 47, 0, 45, 38, 40, 13, 0, 0, 42, 25, 28, 0, 15, 5, 11, 21, 0, 34, 31, 36, 0, 0, 19, 46, 44, 39, 0, 41, 27, 14, 10, 0, 30, 0, 18, 43, 0, 26, 9, 29, 17, 0, 8, 16, 7, 6] : List ℕ).getD i 0
def G : GroupSpec 65 :=
  mkGroupSpec 48 res dl (gopRect 12 4) (cdivRect 12 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

def layout : Layout G := ⟨12, 4, by decide, rfl, by decide, rfl⟩
theorem res_lt_all : ∀ c < 48, res c < 65 := G.res_lt
def slotIdx : List ℕ := [132, 133, 135, 138, 143, 155, 179, 178, 176, 173, 168, 156, 141, 150, 167, 154, 177, 175, 170, 161, 144, 157, 134, 136, 142, 152, 172, 166, 153, 174, 169, 159, 139, 145, 158, 137, 160, 140, 148, 164, 149, 165, 151, 171, 163, 147, 162, 146]
abbrev E_65 (u : ℕ) := { x : ℕ // x = O08DBankB.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_65 132 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (132) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_65 133 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (133) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_65 135 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (135) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_65 138 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (138) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_65 143 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (143) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_65 155 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (155) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_65 179 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (179) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_65 178 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (178) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_65 176 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (176) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_65 173 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (173) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_65 168 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (168) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_65 156 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (156) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_65 141 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (141) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_65 150 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (150) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_65 167 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (167) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_65 154 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (154) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_65 177 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (177) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_65 175 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (175) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_65 170 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (170) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_65 161 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (161) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_65 144 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (144) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_65 157 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (157) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_65 134 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (134) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_65 136 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (136) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_65 142 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (142) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_65 152 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (152) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_65 172 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (172) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_65 166 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (166) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_65 153 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (153) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_65 174 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (174) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_65 169 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (169) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_65 159 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (159) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_65 139 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (139) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_65 145 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (145) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_65 158 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (158) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_65 137 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (137) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_65 160 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (160) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_65 140 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (140) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_65 148 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (148) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_65 164 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (164) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_65 149 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (149) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_65 165 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (165) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_65 151 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (151) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_65 171 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (171) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er44 : E_65 163 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (163) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er45 : E_65 147 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (147) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er46 : E_65 162 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (162) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er47 : E_65 146 := by refine ⟨?v, haveI _x : ?v = O08DBankB.expRowA (146) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 48 → rowExp c = O08DBankB.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | _ + 48, h => absurd h (by omega)
set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 48) :
    rowExp c = packed 24 n1 (fun i => count 65 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 48 0 (fun j => decide (slotIdx.getD j 0 < O08DBankB.unitSlotsA.length ∧ O08DBankB.unitSlotsA.getD (slotIdx.getD j 0) 0 = 188 + res j)) = true := by decide
  have hm := (allRange_eq 6 48 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankB.expRowA_eq_packed (slotIdx.getD c 0) 65 188 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankB.slotVal_q65 s sz _ (res_lt_all c hc))
set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 48) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 65 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]


noncomputable abbrev z1 : ℕ → ℕ := rowExp
theorem good1 (N : ℕ) : Valid G 1 N z1 := fun c hc => by rw [show z1 c = term G 1 c from eval_rowExp_eq c hc]
def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 65
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 65 2 33 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 65 3 22 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 65 7 28 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 65 17 23 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 65 11 6 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 65 19 24 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 65 23 17 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem scan_ok : fastScanW 32 14 65 46410 [2, 3, 7, 17] 192 135264 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 65) (t : ℝ) :
    O08DDensity.points 65 (1 * O08DLogShort.wheel) a t = O08DDensity.points 65 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 1 ∣ 65)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 65 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (65 : ℕ).totient)) (24 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 65 65 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 65 130 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 65 390 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 65 2730 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 65 46410 rank4Q :=
    O08DEndpointRank.extend (p := 17) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 65 46410 ((192 : ℝ) / 46410) ((135264 : ℝ) / 46410) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 3, 7, 17]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 11) (by decide : (11 : ℕ).Coprime 46410)
    (by decide : (11 : ℕ).Coprime 65) (by decide +kernel : O08DDensity.Invertible 65 11) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 510510)
    (by decide : (19 : ℕ).Coprime 65) (by decide +kernel : O08DDensity.Invertible 65 19) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 9699690)
    (by decide : (23 : ℕ).Coprime 65) (by decide +kernel : O08DDensity.Invertible 65 23) hb2
  have hW : 9699690 * 23 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (65 : ℕ).totient = 48 := by decide
  have hrho : ((192 : ℝ) / 46410) * (1 - 1 / (11 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (65 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((135264 : ℝ) / 46410)))) ≤ (24 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 65).all fun a => !decide (a.Coprime 65) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 48) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 7 * (O08DLogShort.wheel * 48))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 65 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (65 : ℕ).totient)) (7 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 65 65 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 65 130 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 65 390 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 65 2730 rank3Q :=
    O08DEndpointRank.extend (p := 7) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 65 46410 rank4Q :=
    O08DEndpointRank.extend (p := 17) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 65 510510 rank5Q :=
    O08DEndpointRank.extend (p := 11) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 65 9699690 rank6Q :=
    O08DEndpointRank.extend (p := 19) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 65 223092870 rank7Q :=
    O08DEndpointRank.extend (p := 23) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 223092870 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 65 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 48)) (E0 := 7) (by decide) hrw ep_ok
  have hphi : (65 : ℕ).totient = 48 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep
def loLineW_q65 : ℕ := (Nat.add (Nat.add 0xed2ab5e23916de1480003cad565ea887003fffffed491498e6760fb480003c2c9d0300fc003fffffed672af1c17c192280003bacf3b60a33003fffffed85016f36936c5080003b2e584ab359003fffffeda298ac3b79264f80003ab0d35c1392003fffffedbff11cf7e326dc80003a343f824b8e003fffffeddd0b3d601be78f800039b8c054f4a0003fffffedf9e7af29fd40b38000393e5357d2b0003fffffee1686df16a3856c8000396af5f9c1ed003fffffee33344d9d7b66a1800039c575ac1986003fffffee501eaff66534378000394aef26ab8d003fffffee6cc43308ba13b5800038d16b6e45d1003fffffee892cf2f486b8ea80003858e6191383003fffffeea55970d4a9dabf800037e161dc9f73003fffffeec14a2d0c862f3380003795833bd145003fffffeedd0e2abe06ba078000386ea38ecd7d003fffffeef94c7a92f3510c800037f6fd05be41003fffffef1547fd0b769fb5800037805831754f003fffffef310839f35ad2718000370aa9140894003fffffef4c8d98344addb180003695f505f7f3003fffffef67d89ce979aed180003622377fc8c2003fffffef82e9c2cd1738cb800035af6e89f0b4003fffffef9dc17d5cd50e488000353d980ce602003fffffefb8605a1fbee672800034ccb203980a003fffffefd2c6bd0d4b37e88000345d19759be3003fffffefecf5381864d07a80003566187154b8003ffffff007a8c112c7337e800034f4eabac52c003ffffff022233f7661c8c880003484a97bdd2a003ffffff03c659f107c3290800034bebbc4ad78003ffffff056bd8ff09358208000351d8d11c5cb003ffffff071535f12fa38c7800034ad08537f21003ffffff08ba9ed1d01a8668000343d6c16befd003ffffff0a5c8ad1989c406800033cec07e07bd003ffffff0bfb018520c1e8e80003360f9a09381003ffffff0d9609ef2cf4178800032f41f647193003ffffff0f2dab83c3a5a5380003290d684ef06003ffffff10c213e553bd450800033940f7eb036003ffffff125ed8b341bc98e800033269cc21019003ffffff13f80f386986cea800032ba7f0afea0003ffffff158de48ad7552748000324f0c340f93003ffffff17205d8b5628568800031e4810ba7a9003ffffff18af8243648ca738000317ad4538e1e003ffffff1a3b598b920233a8000311206a73dee003ffffff1bc3ea51b334b49800030aa161eaf07003ffffff1d493ba640c1bf08000304300ff458b003ffffff1ecb5450ed862b880002fdc9420e524003ffffff204a3a6e1bf9a5480002f77643217eb003ffffff21c5f6d4cdb6fff80002f182d1a0f28003ffffff233ea5934b74ffd800030249c991238003ffffff24bfe318589e1c880002fbeb060d31f003ffffff263dd94a1c5076080002f5998afd162003ffffff27b8a6a0dc875f480002ef5564cefa6003ffffff293051f7280d60680002fab52416470003ffffff2aad3a55d0d3a7180002fa20c392980003ffffff2c2aaf89afdcc6c80002f3d3fb76c62003ffffff2da499d0fbfa48180002ed945638a83003ffffff2f1b64f9fcdb0eb80002e761dddffee003ffffff308f167c73db5b280002e13c9efdf5e003ffffff31ffb5673c1cd4080002db20fea6636003ffffff336d475a5d7450a80002d5189affe48003ffffff34d7d4ee0a765df80002cf19c7000de003ffffff363f626101ca24180002c927980ae56003ffffff37a3f6bb0093d2880002c341f41cb19003ffffff390598562f62a7d80002bd68c0a1802003ffffff3a644d42c61b77b80002b79c0af6fba003ffffff3bc01bdc758ac4d80002b25210898db003ffffff3d192b13e43673280002c35af2e8eb3003ffffff3e7af7ee43f8c9080002bd8271fd0ae003ffffff3fd9b9c12bda53980002b7b61cff06e003ffffff4135955fd02cd2280002b1f601c9882003ffffff428e90efef85a2a80002ac3f35ee8f6003ffffff43e4b1f4c3d5ea280002a69a1282c60003ffffff4538003ec394ef880002a0fe32bdaaa003ffffff46887fed1f1d822800029b6dffc08c9003ffffff47d6371f0b287478000295e988b9340003ffffff49212cda11e306b800029070b382222003ffffff4a6965d0f183be3800028b041d25891003ffffff4baee8495164d658000285a1dfad550003ffffff4cf1b9a9e7da73080002804b613af3c003ffffff4e31dfe0a63251d800027b002528872003ffffff4f6f6078592f2228000275c012a0b2a003ffffff50aa4105c77b024800027f806d1dad0003ffffff51e9a17420f7f61800028258c253913003ffffff532b22c822f3f61800027d0a11d769a003ffffff5469a850b062ae78000277c66a7c061003ffffff55a58c0f253cc9380002728e034275c003ffffff56ded38e3699428800026d5dedc70b0003ffffff581583c0c56101b80002683dd4e1e7a003ffffff5949a3c2791dbcd8000263262dea884003ffffff5a7b37674cb3795800025e191cc383e003ffffff5baa447a73a6d89800025916d8e594d003ffffff5cd6d05f7ecd36a80002541efd3fb88003ffffff5e00e060c434148800025528fe49455003ffffff5f2b225ac396fc88000261422bc3edf003ffffff605c13f461c5a1e800025c39caa66ed003ffffff618a316288d7a3480002573c2aac54d003ffffff62b5d00885c1dc2800025248e8d367c003ffffff63def4f034d6f12800024d601497b01003ffffff6505a594870d84c800024c3996a8f33003ffffff662b7311c833cfd800025a99970ff80003ffffff67590f778627c5380002559fe964b00003ffffff6883dff84b85d728000250ad3584848003ffffff69ac3817209f7f1 (Nat.shiftLeft 0x178fe986003fffffdde215a79a6bc75f80005e0d2399ba6e003fffffde1122adfef679b380005d43b69b6b47003fffffde3fc4b33d49f38680005d2dfbe88c93003fffffde6e4ef1e6757eac80005d6a6e30c02e003fffffde9d07e66f56edc080005dfdfa30b9ff003fffffdecc0fd2021061c280005d34d93ba66f003fffffdefaaa7437a3526d80005c6e513c6a9c003fffffdf28e1c0b0fa94ca80005ba86670f117003fffffdf56b624939ee69680005ae541cd456f003fffffdf8428eebf02d9f280005a232cfe89c1003fffffdfb13a8d281404ec800059bdd4a1c403003fffffdfde0d5e9148a63880005a29f9e31527003fffffe00b2e530dc7cd3780005aa7a95b9df1003fffffe03875f26d3180c680005a2ed19d2441003fffffe06598dbfd267cb98000596e6948e496003fffffe092501aa2d892e4800058af99a977a6003fffffe0bea7f164df5343800058a17fddd186003fffffe0eaec784f33cd2c800058bb78950a73003fffffe11756037a4b31fd800057fe4a65676d003fffffe143552e26b109ce800057428b23a775003fffffe16ef66dcbb1afed800056886bf91757003fffffe19a3ab7d87233c08000573ba40d5239003fffffe1c5d1d28e1ec3558000569b79776547003fffffe1f12520081d9fc3800055e2ce0e844c003fffffe21c16911a7bc6f68000566e437e1ca9003fffffe24742390a458293800055f8af4fe173003fffffe272494e2313c83b80005541759b9506003fffffe29cea089d20b8f38000548bbbd2465f003fffffe2c72ffb87bb5c48800053dfd482bdbf003fffffe2f11e11afc11bdd800054a95d4d4e2d003fffffe31b7514b5466b4a800053f4f94f409f003fffffe3456f9c190f10d98000534216858c0e003fffffe36f10a7231299ae80005290b1b39bd6003fffffe3985914ab8aba73800051eded1fa3d4003fffffe3c14d26bb1044fb800052b6299d639c003fffffe3eaab968588e025800052869802ae19003fffffe413e3a6f02379e7800052da07d8bcda003fffffe43d5ba3e320c81480005229a4d5b61f003fffffe466708b945e59478000517ab5551531003fffffe48f2df0e65448b7800050cd38bc7a24003fffffe4b79497d74aa68280005020d9f7c9e9003fffffe4dfa5261742e11980004f768c1e1254003fffffe5076088dd0af84180004ecd58869b28003fffffe52ec73ecdaedd5780004e2586bf40d5003fffffe555da0d25785bdd80004e2947b7b960003fffffe57ce3e42553b21c80004e5b6245cc26003fffffe5a41bf5d091fd0180004e9716397399003fffffe5cb5c7ff482148880004e8fcc931116003fffffe5f2aed537cb0cd880004de8a38c292b003fffffe619a33215c48fdf80004d42df20f822003fffffe64044ad3b708edf80004c9e778fa78a003fffffe66693f3f603a10d80004bfb6c71020d003fffffe68c91b5107b8a8c80004ca3b5f6e9ae003fffffe6b2d95ac498db6780004c38769fb086003fffffe6d8fec6d42e329c80004b9654f38b6b003fffffe6fec9fc8bcd07d080004af58ac3eb37003fffffe72444cd19585d7a80004bab85853da2003fffffe74a118afcb2a42780004b366fa1561f003fffffe76fb4bb5045186780004a968406d218003fffffe795000833f93dab800049f7eb27b669003fffffe7b9fc088a2838348000495a9fafe7b1003fffffe7dea963c46e03a0800048bea3cdbdab003fffffe80308c04c24024780004823efee2e31003fffffe8271ac243b8cf218000478a83a7337d003fffffe84ae00e05711178800046f25c66959f003fffffe86e593e4bb9a8d78000465b7762cb96003fffffe89187051e0efa3e800045c5d47da999003fffffe8b46a03c1c017d2800045316e9af8ee003fffffe8d702c406054d068000449e409e3107003fffffe8f951ef20510d0c8000440be7407670003fffffe91b5807c2b704118000437b8bea4def003fffffe93d15ef04595cdd80004452ee1bcf49003fffffe95f39367d99ce73800043da1f7d410c003fffffe9812b525779be4880004349d98a52df003fffffe9a2d04a235292e4800042bac78d780e003fffffe9c42daff5a8b25a800042a6f4729894003fffffe9e578155df9dc3b8000431dfde22c77003fffffea070ffcc0e1b3728000428f56d0946e003fffffea2857b23c20967a8000436e5c7835a1003fffffea4a09b4deecd684800042f1264335a4003fffffea6b86482e78083980004262f084a734003fffffea8cb7c22c561276800041d5e5615a32003fffffeaada2c886a243bf800041641e07e14b003fffffeace4fa9c0d01dd88000423d01078d6c003fffffeaef73aa140fd43a800041b058648438003fffffeb104be0555c3e08800041fbfe4963fb003fffffeb31408bd85d48078000421657e362ad003fffffeb52547aedfdc0b580004189ae1455c5003fffffeb731978e0bb3df4800040feef040d7c003fffffeb939912803b6d8880004074f65536ae003fffffebb3d39925e279d580004080b2ec039a003fffffebd40b0b653286ff800040dfe1d192e8003fffffebf483a9b1f594278000405682b977e8003fffffec14af0740f37e9c80003fcdfab933ac003fffffec349611053564d180003f4695c536cb003fffffec5439679804abec80003ebff185418b003fffffec739985ea26c62f80003e3b24550874003fffffec92b73737fa8d3b80003db71318c4e9003fffffecb192cafe644d4a80003d3419256ade003fffffecd02ce1b051d02a80003cb23197269f003fffffecee860534cc0fbf80003c315cbb2445003fffffed0c9ebe444ac04f80003c3eea968ae8003fffff 16384)) (Nat.shiftLeft 0x80007d858b0760a8003fffffca7857977f98e6bf80007dd2769f5288003fffffcab7389abc8f334a80007d1d7835b4ce003fffffcaf5d660ca65ffd980007c505e0a7a4d003fffffcb33f2346a0425ff80007c94b5a8a170003fffffcb7248cf71ca18a680007bcd09086efa003fffffcbb0226f533e63d880007c0e375689ee003fffffcbee365241f7147c80007c521231e688003fffffcc2c51add013584980007b87ea2c6ce2003fffffcc6a2227807cda2080007bbad303b14a003fffffcca7f0990574bd4f80007b0310810209003fffffcce580b480f8711780007b19103999e5003fffffcd22fc68d630248480007a827c08cb69003fffffcd604e360ece481a8000797a07f9dbe0003fffffcd9d0b2dc6a67d10800079db6ed8e0d5003fffffcdd9eef2ae7f1f19800078fd9481d00e003fffffce1676919d3f516d800079204840dc33003fffffce52f65e274a97a8800078f3abed8acd003fffffce8f707172e772f7800079eb08c0e523003fffffcecc648b868930b38000799b254ba2c0003fffffcf0942b0056d34e680007895d7af2ebb003fffffcf458dcd0ea1b29380007791de72b9a4003fffffcf8156aad3881a0d800077d00c2c53cb003fffffcfbd3059a5348cf88000771ea2e5b981003fffffcff8cd6eea4755c6800076e5170469b7003fffffd0342f786eee6feb800076ae3e6991b0003fffffd06f96dcea49b251800075ae914b6a5e003fffffd0aa6e15587207f4800074b10a515814003fffffd0e4c6a8d9730e53800073b5c5712392003fffffd11ea1809edc8ce7800072bc551dc931003fffffd157ffa229bfb6b88000734915fc4b2e003fffffd191a022d726cc28800072e4c108b564003fffffd1cb056fc2163908800073c496576ecc003fffffd204e70c0018f1968000738b3d46af71003fffffd23ebc7b48e948dd800073ebe135ced6003fffffd278a72c0c573af080007328984e36c7003fffffd2b245fe6cc2147080007230e859d546003fffffd2eb5e73d8b781588000713a80b08dc2003fffffd323fbdf8537b08480007047b96f365c003fffffd35c1ff8205d083580006f5631c0acd3003fffffd393cb11049eaa9680006fc98f1c7d67003fffffd3cba641f36f14cc80006f04e023dbf9003fffffd40331835278454080006e1623a07969003fffffd43a3c9672e41c6f80006d29682b0a45003fffffd470d14c63c31e4980006cefa601d246003fffffd4a73a0f73e1928180006db7dffa0395003fffffd4de1539cf96bf3980006d848f5ad609003fffffd514e678d86cbee780006db10be0d92f003fffffd54baf817dadbf3f80006d3b52f3d1ec003fffffd5825bc9ec54d17880006c50ba5c12d4003fffffd5b8842ab901fbeb80006cce531b0edd003fffffd5eee21a8f782bdc80006d86c0c63a7b003fffffd625a81b82dc043b80006cad6deb169e003fffffd65c030b35924f6180006bdbc79d9d53003fffffd691ec06fd8c88cf80006c6999d07ab5003fffffd6c82684ab5426e080006b810a844dda003fffffd6fde759863f100480006ac46e96732a003fffffd733415d992b53bb80006b41e0ce8438003fffffd768eb293e6e3cd780006a5be6455481003fffffd79e196b1c5ef54d8000699844939ec6003fffffd7d2ded2780b2d0d80006a215af6c663003fffffd807f6f2663ec7878000693dd74cbc98003fffffd83c9632005fc6648000685cf59d0a6c003fffffd870c4da348539178000677d5de1aa4c003fffffd8a483853a1efd948000669f6269b139003fffffd8d7d343194d08df800067211a1fba66003fffffd90b59af4a74544b800067b4f60e2c7e003fffffd93f2fda487cffc68000671f088bdea8003fffffd972cba5de7956ce800066419e1fa940003fffffd9a5eca1f2acc3d280006644125b3be7003fffffd9d9008a90ebb11c800066170748ead7003fffffda0c19fc65d03424800065c3c8a7a44a003fffffda3eee0abc45fa1e800066439b41b9d1003fffffda72105d8b5a7e5d8000669c51e57ec0003fffffdaa56ba4e1c5c288800065c15281f147003fffffdad84c6735d00d998000665da8d69717003fffffdb0b757832180ba880006596f0861cce003fffffdb3e45816c33e2fe800064bd09805682003fffffdb70a43b87d2d1e9800063e63795eb0f003fffffdba297786e7945a28000631091e8e7f3003fffffdbd41fd5b31ff0488000623c2c57a50a003fffffdc053e168f7250608000616a8d646042003fffffdc35f375ed9c36bb800061efa05fc705003fffffdc66e04e2de0d8138000615181537fa5003fffffdc97932a98524c1080006082095edae8003fffffdcc7d45b134f8dd580005fb3af4832c5003fffffdcf7ae3a4afa1b2880005ee709f78a7b003fffffdd2721baa683f53680005e1c182c2e0a003fffffdd562fdbbaffa77380005d5239264071003fffffdd84d92c02da689580005d1c668c0c97003fffffddb35ac2e09c469e80005d69 32768))
def hiLineW_q65 : ℕ := (Nat.add (Nat.add 0xed2f8bad8f697ec780003ca3e4a4ad10003fffffed4e02eeec4ab9dd80003c2331b4c330003fffffed6c14d3e1bd29f780003ba38ee0893a003fffffed89e6e8060358c180003b24f9e29a28003fffffeda779b10b06b5d580003aa76e940b01003fffffedc4cdb60471722a80003a2af3427b6f003fffffede1e37931f08307800039af7a9d4e2d003fffffedfebb80a9efa5cf8000393502acdbe5003fffffee1b564dc45ceff280003962560097b3003fffffee37e03b902fc5b6800039bc4d87739c003fffffee54e58b8904b6ce80003941cd8ec00a003fffffee7186ba4d744ef0800038c850a14ae7003fffffee8deb2b37fc4e9b8000384fd6e8e480003fffffeeaa135d67c927fe800037d8596ca4ab003fffffeec5ffd044e8c7fb8000378d6bb4620a003fffffeee1b649efce295e80003865a83eba46003fffffeefdf9b18d71fee4800037ee0d7c56f7003fffffef19f0ff67e17bc7800037776a83a503003fffffef35acfb2c807dc680003701c721fdcc003fffffef512e24a80a9ba98000368d19f35cce003fffffef6c74f6f65ca0e980003619634d5bbf003fffffef8781ed593bb3c4800035a6a12c07b8003fffffefa25582196b091e80003534d190a671003fffffefbcf02e7c1e8f4c800034c3f28ef13f003fffffefd7526aca18a8bf800034541fc97cbc003fffffeff17cbd049d52428000355d6b790d6a003ffffff00c2c49c77ce808800034ec44a8ca43003ffffff026a2aef9bc8de08000347c0f5ff225003ffffff040e0f8f38d5482800034b6bb52a7c9003ffffff05b143c5e65381c80003515059b71e7003ffffff075c6b3e33a415c800034a482ebac63003ffffff09019377bd4022980003434f2c36903003ffffff0aa33f26e2142f6800033c64947534a003ffffff0c41758168625eb800033588e6656d6003ffffff0ddc3dfbf204d19800032ebb654f160003ffffff0f739fadab37c5b800032896c724ced003ffffff1107ae43326e5d88000338bb93dede3003ffffff12a44f89c43513e8000331e966264d1003ffffff143d484d07b5aa2800032b237150118003ffffff15d2dd6fa8aa22d80003246d0742508003ffffff176517df3974be5800031dc4796a3aa003ffffff18f3fdff2e983f480003172a213295a003ffffff1a7f96eac072e2280003109db9c24bb003ffffff1c07e99a15b197b800030a1f2634180003ffffff1d8cfd0b5ae70ce8000303ae4942b38003ffffff1f0ed7f1d7823de80002fd4be4f8984003ffffff208d819d37dd7f180002f6f5173a8a9003ffffff2208ff6bbf96efa80002f1111780df6003ffffff238161238d732b68000301ca1fc2ab3003ffffff25027363bb3274080002fb6b823f20e003ffffff26802cd74010b1380002f51a7f0a0b3003ffffff27fabdc0b0ebdae80002eed6cff0567003ffffff29722cde45c70e280002fa4086dc48e003ffffff2aed64fb6978f1e80002f9a36403fa1003ffffff2c6c147733e11c380002f356c316d70003ffffff2de5c37b068b9d880002ed17939cb47003ffffff2f5c52f2d9b79e180002e6e592b91da003ffffff30cfc94eb18025680002e0c07cca9b9003ffffff32402d2bd93addc80002daa99a44924003ffffff33ad858e717858b80002d49d68bb04b003ffffff3517d7484ad6c6d80002ce9f0d2aa32003ffffff367f2a56214c7b180002c8ad5781ac8003ffffff37e3846e078b6f380002c2c82ce9296003ffffff3944ebfc79a98e780002bcef72cd076003ffffff3aa36712d0388e780002b722e7ff3e7003ffffff3bfefbdc9552d2c80002b1e7751b8ac003ffffff3d57bb122ca464280002c2e30ba565f003ffffff3eb966cbd307f4a80002bd0ab5e256a003ffffff4017ef92824b4bb80002b73edb7519f003ffffff417392646abfc4a80002b17f3ad9a52003ffffff42cc554ace7487b80002abcc92475a6003ffffff44223ee8dab548280002a62440e22f4003ffffff457553d8df8849280002a0888e20106003ffffff46c59b53bfb15b6800029af8d6b748d003ffffff48131aff5b7ed43800029574db4d2d3003ffffff495dd892a2c92d5800028ffc8292342003ffffff4aa5d9f2b071092800028a8f63f1480003ffffff4beb24d105c7eaf80002852e09e8395003ffffff4d2dbefab781032800027fd8080bd53003ffffff4e6dae1ce0e724a800027a8d48981c8003ffffff4faaf7d84122fd580002754db462fea003ffffff50e5a1af6d2849f800027f179e9c770003ffffff5222c9c44643b388000281e758a2c9d003ffffff5366183de40bda8800027c98d69030b003ffffff54a467bdd3f1506800027755ad059c5003ffffff55e015a212dda5480002721d751fecc003ffffff571927644dd1868800026cf126724f3003ffffff584fa2f786873c28000267ce4363ee2003ffffff59838cb4eceb3238000262b6ccb2841003ffffff5ab4eb0f57ffc98800025daa3a5edf5003ffffff5be3c31a1703c968000258a826d6e74003ffffff5d101a15074d3578000253b0cbc6e38003ffffff5e39f55bfacd0728000254c48283ce0003ffffff5f625c0d87b469e8000260d4f35521c003ffffff6094c1dd0df23db800025bcd108745c003ffffff61c2ab4b42d77d18000256cfa21e61f003ffffff62ee15fc94e4cee8000251dce05fed4003ffffff6417074632e4c1b800024cf48e01070003ffffff653d8460b0839d2800024bd7b8c45e1003ffffff66620bbd3d149e4800025a2eb9fc5f3003ffffff679089714aaaa9f8000255358cc3086003ffffff68bb2710c32e101800025153157d027003ffffff69e35145a68e9af (Nat.shiftLeft 0xfa08818c003fffffdde91fbba799319a80005dffc857c879003fffffde182a671d8b365b80005d370ffb976c003fffffde46c66e964b8ceb80005d21541970e8003fffffde75325e8c82174180005d5e7d46ee12003fffffdea3f77cfc5bc3ff80005df0ceeed740003fffffded2ff29cded22fd80005d285f801389003fffffdf0193d9269c678f80005c61370c5891003fffffdf2fc4daaa76c02a80005b9c25fd0660003fffffdf5d936b09f28ea080005ad83d9ffe6b003fffffdf8affe75a6abc4f80005a1631841601003fffffdfb80b7ba9db64f9800059b182e7a51d003fffffdfe4ca325464149e80005a1d198fc19a003fffffe011f36274c110a680005a9c133cc8de003fffffe03f2afed0a33cf780005a220c79ad33003fffffe06c520ee53e772480005961acf3fd66003fffffe099035dafef378d800058a2e62f2d95003fffffe0c5554813db5559800058956d7f5f61003fffffe0f17b450ed0bbcc800058aedbb6f0e7003fffffe11df7ac8af35e3b800057f19e12f02c003fffffe149f0f62333731e80005736004f141c003fffffe1758c6c59face1f8000567bea25de26003fffffe1a0cad67ebf8df08000572fcb0dfb11003fffffe1cc5913b0135e318000568f0e91bae7003fffffe1f7a9bface8fa33800055d6714f3078003fffffe222956c0664dcd88000566342888e1b003fffffe24db0ddd3f71408800055ec69a633ef003fffffe278bcca2111323c8000553534461ab7003fffffe2a357d6a3241c1d8000547f88c90068003fffffe2cd980c6a4065a5800053d4ff7fc0e0003fffffe2f77f675906c9a98000549d3cab3098003fffffe321d1e819854acc800053e8e7082b87003fffffe34bc6cbbb1c8e7d800053360da4d10a003fffffe3756241bb0db66d80005284ad6570e6003fffffe39ea506abb39242800051e33a85b572003fffffe3c791dc866b810a800052aa420f5969003fffffe3f0ec7a9e97774a8000527b5080dc73003fffffe41a08c9b67317d3800052ce3816401b003fffffe44391986887aa058000521dd9b777de003fffffe46ca0f207bc3e9b8000516ef3dd5460003fffffe49558d904b9d105800050c180f784af003fffffe4bdba046dfeae81800050159e0505b7003fffffe4e5c5403ae3ec8680004f6ae7d87756003fffffe50d7b0a788d929d80004ec1b90c8324003fffffe534dc5075b3c65b80004e19f61efd0e003fffffe55be9b2df3024d180004e1e5cb1cb6c003fffffe582d35c4d71f5dc80004e4fe53e1450003fffffe5aa20f6ac4d821780004e8c3f87d55d003fffffe5d14193435bb4b980004e84681d1039003fffffe5f8a935e03b42f880004ddd48f557be003fffffe61f98407487a1f180004d3789a1a32e003fffffe646346a8997033680004c932c1ed935003fffffe66c7e66368debff80004bf02b0491a8003fffffe69276df43db432780004c99178110f8003fffffe6b8b01f99df29a480004c2d4932664b003fffffe6ded98d9a0c573980004b8b31b06739003fffffe7049f8a3eb9169580004aea71ac0415003fffffe72a1524d024911580004ba11465feb4003fffffe74fd5d1dee1950580004b2b6fbf873a003fffffe7757ad35ac33ff680004a8b89750c83003fffffe79ac0f8de1d89e7800049ecf5e70b95003fffffe7bfb7d50420b86a8000494fb4c2c322003fffffe7e4600fca74cfb2800048b3be618f2d003fffffe808ba4e8d5324b48000481914d79f98003fffffe82cc737baf2b82c8000477fb3099889003fffffe850876f38594a07800046e79637893d003fffffe873fb977d58405f80004650bbba2b0f003fffffe8972450870fac0d800045bb1e71f94d003fffffe8ba023a1f67aa2f80004526be2d3960003fffffe8dc95f40ceff824800044939ad0b722003fffffe8fee01b87b210e880004401d4580610003fffffe920e15edb02ff9e80004370f675d341003fffffe9429a204080476a80004448fbad2961003fffffe964b46a51b04a77800043cf9f305e0c003fffffe986a5b6969df9a68000433f63fa449e003fffffe9a845c0722fb2dc800042b057dc4dd3003fffffe9c99e43804f19438000429d28e51602003fffffe9eaca911279d48d80004313a3722adb003fffffea0c76dc9c4562ab80004285072d9826003fffffea2db9b6af278d98800043649f2cbf09003fffffea4f63f5840c4d41800042e6ec03e2fb003fffffea70debdbfe664cb80004258bc4f14ac003fffffea920b71c14dd993800041cbbc0938f4003fffffeab2f1a4dff338bf8000415afa51804f003fffffead39531722c598880004232e85d2e32003fffffeaf4b9173d1249bb800041a645bd0742003fffffeb158c8fd9eb3e1b800041f29109bd29003fffffeb365f6a0c83fc518000420c5fe30fc0003fffffeb578bda32c5961e8000418042826487003fffffeb784c4f3abab3de800040f508202a17003fffffeb98c7149828afc08000406b159dd503003fffffebb8fcf1e3aad4a680004077718208da003fffffebd913967f476466800040d679dfc5f6003fffffebf9a3f6c1079e838000404cbe133d1b003fffffec19ca9b1d14358480003fc4413a6f3d003fffffec39ad0cf6509f8280003f3ce290f9c3003fffffec594bcecdd8400e80003eb6c435870a003fffffec78a780a3e5694a80003e317dac6d0b003fffffec97c07dc658deee80003dad72c95845003fffffecb69786ed2d5b9f80003d2a7f23fe6d003fffffecd52d159524583080003ca8a2f29435003fffffecf381b57c193d7d80003c27d9683bcb003fffffed1195eeb6d2506480003c360640a00e003fffff 16384)) (Nat.shiftLeft 0x80007d748c49764f003fffffca81eedd789208a080007dc1304302ad003fffffcac0b7375fe00d1b80007d0b9fd403cd003fffffcaff555a8bf77de880007c3f33832cba003fffffcb3d635aa29285df80007c82fd1eb28d003fffffcb7bb7ace29f783380007bbbfe657593003fffffcbb982e5a94c9d7080007bfc99e97500003fffffcbf7952bc1100e5e80007c4121e221ce003fffffcc35a2b08a85956f80007b7668354ec6003fffffcc73711891211c8880007bab2505920c003fffffccb1306c5da5bf0580007af31094caff003fffffcceec036a137c3a080007b09d42aca8a003fffffcd2c2930990b6caa80007a71368ca827003fffffcd697d90f30dd49f800079689f5802fa003fffffcda6329fa6ddd8a7800079cae017a33a003fffffcde30b087da608eb800078ed9037e06a003fffffce1f8edb37b6556480007911423c7b9d003fffffce5bfcf0f203bb69800078e348e40cfa003fffffce986d9efa474f95800079daba9bb122003fffffced5547d1a1c2ec78000798b932de151003fffffcf123c3c1c2e2e2a800078850471a225003fffffcf4e7f3a63e871d68000778114c39985003fffffcf8a4076aaec2af3800077c138a6ce83003fffffcfc60b2408cbc1558000770df6849e4c003fffffd001a7f735cb860a800076d623c8c00e003fffffd03cf0943a5fa2348000769daaa0a613003fffffd07862485fdb9d8c8000759e0c62da66003fffffd0b331fc3e88676e800074a08f71b410003fffffd0ed82f16a7d73cb800073a520afa2d8003fffffd127563500902aec800072abee8eea54003fffffd160acd6d37337ab800073393b08b68c003fffffd19a446c64ac69f9800072d518f6262f003fffffd1d3943558419f79800073b5fa512c1d003fffffd20d6ba193e2c0188000737b1383856d003fffffd2474c2b3261f995800073dda6f09f88003fffffd2812a5f4a8cd349800073188d409b23003fffffd2bac7068f5a3b6180007220e7c01417003fffffd2f3d8217602db6a8000712bb51e5d92003fffffd32c6ea145c12c5f80007037ce2ce2db003fffffd3648afc810dc99580006f465144fce5003fffffd39c2ec7fd2c938c80006fbb97894488003fffffd3d3fe1fdf4f259280006ef51a39e1bc003fffffd40b86cd236c4b6d80006e066d943ec1003fffffd4428aa44328a34b80006d19bd1229e3003fffffd4791821c911a06c80006ce0a1325155003fffffd4af65692bd5d8cf80006da9a29915da003fffffd4e639f78754cc5480006d750f58c009003fffffd51d1800d4482b5180006da238a2aacb003fffffd553cb2eeb577a9980006d2bee2f67cb003fffffd58a7f35d1fb83b880006c4160dfc36e003fffffd5c0a08212e67c1880006cbfa2a6bd8a003fffffd5f6f39976c72d6080006d77fddbfbe0003fffffd62db46121b68fb080006c9f1d3678d4003fffffd6640adde919d9f980006bce1ffc75a3003fffffd699ea6f3ec6960580006c5b5e7f5dda003fffffd6d0206afdd7a53580006b72ddf941ad003fffffd705da503505028d80006ab6e5a4383f003fffffd73b28d1d44c02f680006b33c91ddfb4003fffffd770d067f85b7cfb80006a4dd3999046003fffffd7a5f7c7c6b498e68000698ada56c6b1003fffffd7dab2848b4476c280006a1392a01f4a003fffffd80fc7c7c193a2f980006930224c339c003fffffd8446044c32fc7228000684e4190fcc6003fffffd87887d087d54c348000676e858def70003fffffd8ac3fad0e8a944c80006690c666d3a4003fffffd8df88a0dbede5198000671327089551003fffffd913028970c39d47800067a71377cdca003fffffd946cf40e2754ed380006710958fed7b003fffffd97a6d17548a04d880006633fae4fa9a003fffffd9ad87a37380b0d180006637578afb98003fffffd9e07f808003aadb80006608b4001197003fffffda13a7a1e4e48a54800065b61ffc2ed0003fffffda4662de79e046a180006635fdfc519d003fffffda7985ab2e85c4cd8000668eec4eb3b6003fffffdaace5f36f8bc7b8800065b33589b493003fffffdadfbffe5cfa146f8000665016d550f2003fffffdb12e087e6917f5280006588ec68d1a0003fffffdb45ac276c469835800064affc340ee3003fffffdb7804b100be5704800063d84cb7e8e8003fffffdba9f13d848eadf080006302a9daccdb003fffffdbdb731bdb80f58c8000622f0b43dfe3003fffffdc0c8b298097dbaa8000615cbee6feb0003fffffdc3d39f40ac9ea73800061e27aa0e182003fffffdc6e19a229ccbbba80006144acfb17a3003fffffdc9ecd3dde22b5bd800060745c69f9a7003fffffdccf07cfca4ec8a780005fa60a6a0115003fffffdcfedb592692d63880005ed9721d18fa003fffffdd2e48953b5701a980005e0e8d615135003fffffdd5d505dd719460a80005d459c7b4ecf003fffffdd8bf3aca3f7737180005d0f89beaef8003fffffddba592f3b48073480005d5c 32768))
def lastLoV_q65 : ℕ := 77371248584963767775352606
def lastHiV_q65 : ℕ := 77371248587832372122256104

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 24 7 48 regW39 lastLoV_q65 lastHiV_q65 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 24 7 48 regW39 loLineW_q65 hiLineW_q65 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 24 7 48 regW39 loLineW_q65 hiLineW_q65 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 24 7 48 regW39 loLineW_q65 hiLineW_q65 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 24 7 48 regW39 loLineW_q65 hiLineW_q65 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 24 7 48 regW39 loLineW_q65 hiLineW_q65 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q65 : LinSpec 65 24 7 loLineW_q65 hiLineW_q65 lastLoV_q65 lastHiV_q65 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 65) (qMulV := 1) (cMulV := 1) (E := 24) (E0 := 7) (phi := 48)
    (regW := regW39) (loLineW := loLineW_q65) (hiLineW := hiLineW_q65) (lastLoV := lastLoV_q65) (lastHiV := lastHiV_q65)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok
def halfPlan : O08DHalf.Plan where
  r := 12
  d := 4
  base := fun c => (c % 12) % 6 + 6*((c/12) % 2)
  ext := fun c => (c % 12)/6 + 2*((c/12)/2)
  div := cdivRect 6 2
  carry := fun i p => (if i % 6 < p % 6 then 1 else 0)+2*(if i/6<p/6 then 1 else 0)
  rp := by decide
  dp := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfSmall : O08DHalf.SmallSpec G halfPlan where
  sz := rfl
  bl := by
    have h : ∀ x : Fin 48, halfPlan.base x < 12 := by decide +kernel
    intro x hx; exact h ⟨x,hx⟩
  dl := by
    have h : ∀ x y : Fin 12, halfPlan.div x y < 12 := by decide +kernel
    intro x hx y hy; exact h ⟨x,hx⟩ ⟨y,hy⟩
  uniq := by
    have h : ∀ i j p : Fin 12, halfPlan.div i p=halfPlan.div j p → (i:ℕ)=(j:ℕ) := by decide +kernel
    intro i hi j hj p hp;exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨p,hp⟩
  act := by
    have h : ∀ x y : Fin 48, halfPlan.div (halfPlan.base (gopRect 12 4 x y)) (halfPlan.base x)=halfPlan.base y := by decide +kernel
    intro x hx y hy;exact h ⟨x,hx⟩ ⟨y,hy⟩
  phase := by
    have h : ∀ u : Fin 4, ∀ x y : Fin 48, O08DHalf.chi u (halfPlan.carry (halfPlan.base (gopRect 12 4 x y)) (halfPlan.base x)) * O08DHalf.chi u (halfPlan.ext x) * O08DHalf.chi u (halfPlan.ext y) = O08DHalf.chi u (halfPlan.ext (gopRect 12 4 x y)) := by decide +kernel
    intro u hu x hx y hy;exact h ⟨u,hu⟩ ⟨x,hx⟩ ⟨y,hy⟩
  ortho := by
    have h : ∀ c x : Fin 48, O08DHalf.sumI (fun u => if halfPlan.base c=halfPlan.base x then O08DHalf.chi u (halfPlan.ext c)*O08DHalf.chi u (halfPlan.ext x) else 0) 4 = if (c:ℕ)=(x:ℕ) then (4:ℤ) else 0 := by decide +kernel
    intro c hc x hx;exact h ⟨c,hc⟩ ⟨x,hx⟩
theorem halfSpec : O08DHalf.Spec G halfPlan := O08DHalf.expand halfSmall
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfTwist : O08DHalf.Twist halfPlan where
  inv := by
    have h : ∀ i p : Fin 12, halfPlan.div i (halfPlan.div i p)=(p:ℕ) := by decide +kernel
    intro i hi p hp;exact h ⟨i,hi⟩ ⟨p,hp⟩
  sym := by
    have h : ∀ i p : Fin 12, halfPlan.carry i (halfPlan.div i p)=halfPlan.carry i p := by decide +kernel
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
  | _ => 0
theorem halfGood1 : O08DHalf.Good G halfPlan 1 (lenBits 2) y1 := by
  apply O08DHalf.initial halfSpec z1 y1 (fun c hc => eval_rowExp_eq c hc)
  change ∀ c < 48, y1 c = O08DHalf.start halfPlan (lenBits 2) z1 c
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
  | _ + 48, h => absurd h (by omega)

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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c15 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 15 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 15 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c16 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 16 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 16 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c17 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 17 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 17 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c18 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 18 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 18 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c19 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 19 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 19 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c20 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 20 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 20 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c21 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 21 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 21 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c22 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 22 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 22 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c23 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 23 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 23 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c24 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 24 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 24 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c25 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 25 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 25 := (by conv => rhs; whnf); ?_⟩
  decide +kernel

end
end O08DMod65.Q65
