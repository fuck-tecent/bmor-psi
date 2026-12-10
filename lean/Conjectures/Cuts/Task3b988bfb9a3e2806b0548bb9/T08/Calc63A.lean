import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Product
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankE
namespace O08DMod63.Q63
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
def res (i : ℕ) := ([1, 2, 4, 8, 16, 32, 5, 10, 20, 40, 17, 34, 25, 50, 37, 11, 22, 44, 62, 61, 59, 55, 47, 31, 58, 53, 43, 23, 46, 29, 38, 13, 26, 52, 41, 19] : List ℕ).getD i 0
def dl (i : ℕ) := ([0, 0, 1, 0, 2, 6, 0, 0, 3, 0, 7, 15, 0, 31, 0, 0, 4, 10, 0, 35, 8, 0, 16, 27, 0, 12, 32, 0, 0, 29, 0, 23, 5, 0, 11, 0, 0, 14, 30, 0, 9, 34, 0, 26, 17, 0, 28, 22, 0, 0, 13, 0, 33, 25, 0, 21, 0, 0, 24, 20, 0, 19, 18] : List ℕ).getD i 0
def G : GroupSpec 63 :=
  mkGroupSpec 36 res dl (gopRect 6 6) (cdivRect 6 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

def layout : Layout G := ⟨6, 6, by decide, rfl, by decide, rfl⟩
theorem res_lt_all : ∀ c < 36, res c < 63 := G.res_lt
def slotIdx : List ℕ := [84, 85, 86, 88, 92, 102, 87, 89, 95, 106, 93, 103, 98, 112, 104, 90, 96, 109, 119, 118, 117, 115, 111, 101, 116, 114, 108, 97, 110, 100, 105, 91, 99, 113, 107, 94]
abbrev E_63 (u : ℕ) := { x : ℕ // x = O08DBankE.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_63 84 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (84) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_63 85 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (85) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_63 86 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (86) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_63 88 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (88) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_63 92 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (92) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_63 102 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (102) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_63 87 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (87) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_63 89 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (89) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_63 95 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (95) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_63 106 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (106) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_63 93 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (93) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_63 103 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (103) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_63 98 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (98) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_63 112 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (112) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_63 104 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (104) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_63 90 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (90) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_63 96 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (96) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_63 109 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (109) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_63 119 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (119) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_63 118 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (118) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_63 117 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (117) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_63 115 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (115) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_63 111 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (111) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_63 101 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (101) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_63 116 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (116) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_63 114 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (114) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_63 108 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (108) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_63 97 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (97) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_63 110 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (110) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_63 100 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (100) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_63 105 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (105) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_63 91 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (91) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_63 99 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (99) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_63 113 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (113) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_63 107 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (107) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_63 94 := by refine ⟨?v, haveI _x : ?v = O08DBankE.expRowA (94) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 36 → rowExp c = O08DBankE.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | _ + 36, h => absurd h (by omega)
set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 36) :
    rowExp c = packed 24 n1 (fun i => count 63 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 36 0 (fun j => decide (slotIdx.getD j 0 < O08DBankE.unitSlotsA.length ∧ O08DBankE.unitSlotsA.getD (slotIdx.getD j 0) 0 = 144 + res j)) = true := by decide
  have hm := (allRange_eq 6 36 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankE.expRowA_eq_packed (slotIdx.getD c 0) 63 144 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankE.slotVal_q63 s sz _ (res_lt_all c hc))
set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 36) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 63 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]


noncomputable abbrev z1 : ℕ → ℕ := rowExp
theorem good1 (N : ℕ) : Valid G 1 N z1 := fun c hc => by rw [show z1 c = term G 1 c from eval_rowExp_eq c hc]
def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 63
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 63 2 32 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 63 5 38 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 63 13 34 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 63 17 26 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 63 11 23 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 63 19 10 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 63 23 11 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem scan_ok : fastScanW 32 14 63 139230 [2, 5, 13, 17] 768 447456 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 63) (t : ℝ) :
    O08DDensity.points 63 (3 * O08DLogShort.wheel) a t = O08DDensity.points 63 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 3 ∣ 63)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 63 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (63 : ℕ).totient)) (26 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 63 63 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 63 126 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 63 630 rank2Q :=
    O08DEndpointRank.extend (p := 5) (z := 38) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 63 8190 rank3Q :=
    O08DEndpointRank.extend (p := 13) (z := 34) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 63 139230 rank4Q :=
    O08DEndpointRank.extend (p := 17) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 63 139230 ((768 : ℝ) / 139230) ((447456 : ℝ) / 139230) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 5, 13, 17]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 11) (by decide : (11 : ℕ).Coprime 139230)
    (by decide : (11 : ℕ).Coprime 63) (by decide +kernel : O08DDensity.Invertible 63 11) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 1531530)
    (by decide : (19 : ℕ).Coprime 63) (by decide +kernel : O08DDensity.Invertible 63 19) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 29099070)
    (by decide : (23 : ℕ).Coprime 63) (by decide +kernel : O08DDensity.Invertible 63 23) hb2
  have hW : 29099070 * 23 = 3 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (63 : ℕ).totient = 36 := by decide
  have hrho : ((768 : ℝ) / 139230) * (1 - 1 / (11 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (63 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((447456 : ℝ) / 139230)))) ≤ (26 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 63).all fun a => !decide (a.Coprime 63) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 36) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 6 * (O08DLogShort.wheel * 36))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 63 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (63 : ℕ).totient)) (6 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 63 63 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 63 126 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 63 630 rank2Q :=
    O08DEndpointRank.extend (p := 5) (z := 38) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 63 8190 rank3Q :=
    O08DEndpointRank.extend (p := 13) (z := 34) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 63 139230 rank4Q :=
    O08DEndpointRank.extend (p := 17) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 63 1531530 rank5Q :=
    O08DEndpointRank.extend (p := 11) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 63 29099070 rank6Q :=
    O08DEndpointRank.extend (p := 19) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 63 669278610 rank7Q :=
    O08DEndpointRank.extend (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 669278610 = 3 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 63 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 36)) (E0 := 6) (by decide) hrw ep_ok
  have hphi : (63 : ℕ).totient = 36 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep
def loLineW_q63 : ℕ := (Nat.add (Nat.add 0xed2b65d3d11bd75480003cabf1da70de003fffffed49c3d7eedcaf5380003c2b39bc4449003fffffed67d97f4761998780003bab91acc876003fffffed85af4bb0672c3880003b2cf77eec91003fffffeda345d894dc680780003aaf746c853b003fffffedc09d99ca9d79bd80003a32e1d0382d003fffffedddb70b49ad4b97800039b763e05c36003fffffedfa92cecff555598000393cf820b53b003fffffee17315139da7a9f8000396a031840d3003fffffee33de46467b70e1800039c41d839c78003fffffee50c7fc7e212c5980003949983ba975003fffffee6d6cd3e0ab6c9d800038d015c0beaf003fffffee89d4e908ed7298800038579247c4d2003fffffeea600bce65e2596800037e00f48cbb7003fffffeec1f0cf95afda978000379498ca5058003fffffeeddb44edfffc9128000386d52cc1f33003fffffeef9f1ff14ed2252800037f5ae1f4867003fffffef15ecda0faaeec58000377f09e9bcf1003fffffef31ac6ff66c6543800037095ca888a6003fffffef4d31282ee0817380003694a9d7f2fb003fffffef687b8755bb335980003620ed8f3ec0003fffffef838c0848849e19800035ae25d6e1a7003fffffef9e631e93315a308000353c509751eb003fffffefb9015792040d13800034cb6bcb7eea003fffffefd36717673c3f888000345c3c46c6fa003fffffefed950a28a5ed2180003564d4a91e84003ffffff008480a3e5f53ea800034f3a83009ee003ffffff022c1e7ab5c49fa8000348368cd5a5d003ffffff03d03a6c0f144eb800034bde21f6379003ffffff0575b2a93ff7cda8000351c4ed325ea003ffffff071f05a643dbb6e800034abcab39cba003ffffff08c4649c4c5db378000343c30531507003ffffff0a6646bfbff0800800033cd85591b42003ffffff0c04b39774212eb8000335fc057df77003ffffff0d9fb238db646fe800032f2e6ba7b03003ffffff0f374a0a3a210038000329005e5f393003ffffff10cbaa81389f8b880003392d9449c93003ffffff126866fb09e53c38000332567c5776b003ffffff140193d772a57ac800032b94b4be0e9003ffffff15975f8fe569e358000324dda512a4c003ffffff1729cf0276b6219800031e34fc77fde003ffffff18b8ea2d188d7c080003179a44ce148003ffffff1a44b7f3e6f911480003110d7de0c0e003ffffff1bcd3f476d219e9800030a8e892f81d003ffffff1d52872e4ba4b5680003041d4b10997003ffffff1ed49675215f2e480002fdb687166ab003ffffff205373361b45ae380002f7639c01468003ffffff21cf264ca5f915480002f176a4adffc003ffffff2347cd931fad31d800030237535af1c003ffffff24c90337202cc8c80002fbd899c2d7e003ffffff2646f02ecaba28780002f587328a6b7003ffffff27c1b45c6b4f1e180002ef432033ff1003ffffff2939568e83332b980002faa94ce92b9003ffffff2ab638fde866aa880002fa0ea5f5cb7003ffffff2c33a52130a8bab80002f3c1e7c5d13003ffffff2dad865dac43b3980002ed82565f62b003ffffff2f2448862bb015380002e74ff1de68b003ffffff3097f1154e766a780002e12abce8376003ffffff3208870f78fae9880002db0f3a542bf003ffffff337610203f9b78b80002d506e09984c003ffffff34e094d6fee08c380002cf0820715d8003ffffff3648197915fa5eb80002c9160553e46003ffffff37aca50c0c8a19880002c330753d5ff003ffffff390e3de51f1efb380002bd575599ddd003ffffff3a6cea1e5d9dd3e80002b78aa9db311003ffffff3bc8b0076b502ac80002b24715eacd1003ffffff3d21b85d9a3746280002c349b8cb4f6003ffffff3e837df7a4ba37b80002bd7141cb46b003ffffff3fe237322e46c4e80002b7a500a4f21003ffffff413e0a4481c74fd80002b1e4f94722b003ffffff4296fd52284e2cb80002ac2e4143d95003ffffff43ed15d96fcc80980002a68931afbf5003ffffff45405bafbab992580002a0ed5bd67ba003ffffff4690d2f203ed2b2800029b5d3cb10cf003ffffff47de81c5ef0df978000295d8d98163c003ffffff49296f23d90ec878000290601822014003ffffff4a719fc977dd8c5800028af38bb13fe003ffffff4bb719f83969aaa8000285915824e38003ffffff4cf9e3141d8a4d880002803aed8a319003ffffff4e3a01123710352800027aefc54f745003ffffff4f77797b1d3b11d8000275afc69f4f4003ffffff50b251e396b501e800027f7674e6794003ffffff51f1ad4be620885800028248936484d003ffffff53332686e3bca4b800027cf9ecd4350003ffffff5471a4008a3e66d8000277b6595080c003ffffff55ad7fb739ae8a680002727dfc02c83003ffffff56e6bf36281e0d7800026d4dfa5f0cc003ffffff581d676fb57bd5780002682df55198c003ffffff59517f823fce9cf8000263165846111003ffffff5a830b3aa0775fa800025e095af6bc1003ffffff5bb2106d6200cb48000259072104a4b003ffffff5cde9479aa3a2f880002540f593677c003ffffff5e089ca94e3719c80002551fb20d712003ffffff5f32d9f952d8650800026132a4cd043003ffffff6063c3d059c28e2800025c2a5787347003ffffff6191d98522d29be80002572cc178f23003ffffff62bd70747837de88000252399377b48003ffffff63e68db6794affe800024d50d313ac2003ffffff650d36b51d7f9c5800024c30a9b4cf4003ffffff6632ffb540a553d800025a8a68b2737003ffffff676094848c58052800025590cededad003ffffff688b5d77e71c23780002509e4c99e5d003ffffff69b3ae19ca24ede (Nat.shiftLeft 0x6e230300003fffffdde318a53df2f65580005e0b11215851003fffffde1224b2f077a73e80005d41a5ff419c003fffffde40c5afe6e9b27380005d2c58890147003fffffde6f4f1c984761ec80005d68cc9a8008003fffffde9e072f2bac851680005dfbefb1d121003fffffdecd0e26297eca3280005d32d098f602003fffffdefba7c42725dd2880005c6c4a75f2a0003fffffdf29de0d3988b0ae80005ba662256f07003fffffdf57b16f1390c40680005ae33f5dfbd0003fffffdf852337ff40488b80005a212c6b7892003fffffdfb233d6639d0475800059bc410667f6003fffffdfdf05ddc14c2af880005a27fd9c1f55003fffffe00c25d3cccde40780005aa6195ad3f6003fffffe0396cb1a1c5259680005a2cd9a249cc003fffffe0668e982f5abd2c8000596c732a4292003fffffe09344dbb1456480800058ada5670e13003fffffe0bf9bb83bc4b6088000589ff7210426003fffffe0ebdf7a80c28f2c800058b987fffec2003fffffe118480d5b20b494800057fc5bac942c003fffffe14446408f359d55800057409e470ca5003fffffe16fe68a0c993c6d8000568680f8b4f8003fffffe19b29deb294e9998000573a2504b006003fffffe1c6c04a8bff16ea80005699922460ca003fffffe1f21293543d4dae800055e0e93675bb003fffffe21d0311f819366d8000566cc9e546cf003fffffe2482e0762e78b89800055f6ce2530c4003fffffe273342181cffc848000553f95ae5f4d003fffffe29dd3ec0e8f2abb80005489de600692003fffffe2c818f02d6fb2e3800053de62cdb726003fffffe2f20636303e0315800054a782e9aec6003fffffe31c5c62ff70951b800053f321669724003fffffe34655fe5f63fc368000534040791b04003fffffe36ff61e7bfc9b3e8000528edce4a5c2003fffffe3993da193ac97bf800051ec83e277b5003fffffe3c230e7ee315803800052b4591a88e4003fffffe3eb8e8672b1c06d800052853260c87e003fffffe414c5e39f9c5f1a800052d83b034005003fffffe43e3cf9f5a14e7c80005227d93db43f003fffffe46750fbd190d56780005178eb994bc2003fffffe4900d7c53465600800050cb70dce926003fffffe4b8733f603c44f48000501f13f4715c003fffffe4e082eaa87410b480004f74c7f6f238003fffffe5083d6b62bbb90580004ecb959cf602003fffffe52fa34010c6fee180004e23c650919b003fffffe556b52e0a283ef380004e27f27a5745003fffffe57dbe5a0830d99780004e59a4e5bd53003fffffe5a4f58cc3897e1980004e95c3f8f966003fffffe5cc356d67e4f73d80004e8e12e06024003fffffe5f386e5dedb017680004de6ebb5b0aa003fffffe61a7a66cd4115a680004d412887fa96003fffffe6411b067d81753380004c9cc2d2e270003fffffe6676972d24118c380004bf9b9907564003fffffe68d665a7325936b80004ca26d627416003fffffe6b3ad6585336acd80004c36c6cdc444003fffffe6d9d1effdcf1f2a80004b94a6fdd799003fffffe6ff9c4eac51054e80004af3deaa6fd7003fffffe72516491cff6c5a80004baa4433c983003fffffe74ae26ffdd3692080004b34c73538a0003fffffe77084c197a4632080004a94dcd82f8f003fffffe795cf3afa59e92a800049f645368ed6003fffffe7baca686d0a447980004958fb9af88f003fffffe7df76f184a9a10e800048bd00f6497f003fffffe803d57cb2a1007b800048224ef2f276003fffffe827e6ae600f5e7e80004788e4883033003fffffe84bab2ac3e131fe800046f0bf23cac5003fffffe86f238c5e39c72780004659dbfc392d003fffffe89250855a8c7146800045c43a549226003fffffe8b532b691a4bb378000452fd5af5c71003fffffe8d7caaab6eb51318000449ca98eccfb003fffffe8fa190a2450a2608000440a520d4ad4003fffffe91c1e5854d02a5580004379f7f49d49003fffffe93ddb754ff3e3e780004451c3cd115c003fffffe95ffe3845efd3fe800043d88e9630cd003fffffe981ef7b13b820c1800043484a7f7b11003fffffe9a393ab2ce10686800042b939c01b36003fffffe9c4f04a1a64f29a800042a5d0c9b7e6003fffffe9e63a1d72a2cc3b8000431c73237007003fffffea07d13f5cc012828000428dcdee106e003fffffea2918308205867a8000436d3cffd546003fffffea4ac9b3943d35b1800042efa06f520b003fffffea6c4573263018e8800042616bee3e91003fffffea8d762b16dbd58e800041d462a729ff003fffffeaae606fdebc4624800041630497481f003fffffeacf0cb47920fb4c8000423b80bd4025003fffffeaf03004552c046b800041aed957b1e7003fffffeb11077b4cd3ceff800041fae909a3ce003fffffeb31fb9bfcb8d2c780004214dc83ee3e003fffffeb530ecd4b0ef3be80004188349119c7003fffffeb73d30e39368226800040fd76be4c74003fffffeb9451eb4e489280800040737f4cf09b003fffffebb48bb655c17f5a8000407fa4e71822003fffffebd4c2a1651f843f800040de6dd7ed3c003fffffebf53a85b470fe1b800040550ffd4d33003fffffec156529c6f7498f80003fcc89d94168003fffffec354b7acf99c0ed80003f452622bf7c003fffffec54ee196fb1689580003ebe83bf02ad003fffffec744d808ff4140180003e39b72d8711003fffffec936a7b51780b7080003db5a72ebe7c003fffffecb245594c6a2c4580003d32ae78df68003fffffecd0debad060102480003cb0c8c6d399003fffffecef3729e7bae0a980003c2ff5c709b0003fffffed0d4f2f765a226280003c3dec46581a003fffff 16384)) (Nat.shiftLeft 0x80007d8296801f0b003fffffca79c36aa019897780007dcff3070d8e003fffffcab8a33673111d2080007d1a89cc8939003fffffcaf73f7a8e8cdc8180007c4de08aacda003fffffcb3559fe7e4d9f4480007c91cd67c9a8003fffffcb73af35ba8aa52680007bca919f9268003fffffcbb1878fa66848c880007c0b549f4879003fffffcbef9a0ab124caa480007c4f9fa0e563003fffffcc2db4374892acec80007b850cfec1c0003fffffcc6b8337d9d901f080007bb86689c1e2003fffffcca9507d6bd9ca2780007b00397baab4003fffffcce6df2296c48d2a80007b16aa758f6b003fffffcd2459a6553af9f480007a7faa8d0a67003fffffcd61aa074ee2b7e88000797738f910ca003fffffcd9e6597833bae6a800079d90fc16b14003fffffcddb483dfff30c70800078facba958c6003fffffce17ce66e4505fed8000791defdf7ed6003fffffce544d0cf9907335800078f15555c7f4003fffffce90c5eb1d6e473f800079e8b52e6c49003fffffcecdb8dde99d0de78000799866dc87a2003fffffcf0a95a3150c3478800078931c59c704003fffffcf46df623133a4148000778f259847d8003fffffcf82a6e3b4e7b2ad800077cdc2f60094003fffffcfbe7f78267efc998000771bef94de08003fffffcffa1b290ca367d5800076e2d3e5cb53003fffffd0357c1094e2c62b800076ab90038f0f003fffffd070e21d972b14b8800075abe5ff1b23003fffffd0abb8009341f94c800074ae617ffec5003fffffd0e60f3f98fc23fc800073b31f1ac02f003fffffd11fe8c455ed641c800072b9b1425bba003fffffd159459413584f7980007346e21ddb9a003fffffd192e5120909c608800072e28f93073a003fffffd1cc492e31cc5748800073c267488319003fffffd20629b2a3d449e080007388a3d49e25003fffffd23ffdd53bab9a31800073e9b79e4316003fffffd279e781d4b1adf0800073260465bbcd003fffffd2b384f92a11d9c68000722e56ec5038003fffffd2ec9c25ece9083a80007137f1bdfe9f003fffffd325384a469389dc800070452cf79d26003fffffd35d5b1c9352122f80006f53a7c40988003fffffd39504f0ce3575e380006fc77564f6d8003fffffd3ccdf25195490b480006f025b121186003fffffd4046912ffd254e580006e13a1a8625d003fffffd43b72e545ae9e0380006d26e8ade925003fffffd472065b73a5e16980006ced94cbf620003fffffd4a86e15afe2a50880006db5d12b21b5003fffffd4df48388df59ff980006d82173870ac003fffffd516183b7ec6ccf280006daf0289c81d003fffffd54ce03f1934713480006d38dfbc4567003fffffd5838b4dc00eb3db80006c4e499f7c3b003fffffd5b9b2761b379fda80006ccc5070875b003fffffd5f00f752b16b60c80006d84c082c60c003fffffd626d47c88081a7380006cab03ea7e4d003fffffd65d2e1fc0668c2980006bd9ccd49624003fffffd6931606ddaa7ae880006c6734babb3c003fffffd6c94f68f72d3e2f80006b7ea88841c8003fffffd6ff0f0cd54f994280006ac27a7a5508003fffffd73468062342f32980006b3f831e9382003fffffd76a10b31c72a31180006a598a719c3d003fffffd79f3dc713a0ece980006996572495b9003fffffd7d402275e1ec64880006a1f040de6f6003fffffd809192c0b15ae828000693b82ded317003fffffd83db7416da32f6c8000685aa3aa16d6003fffffd871e4c0c259ed878000677b0dcaef28003fffffd8a5a24400cb8af48000669d156ca97b003fffffd8d8f0db22d4f5d18000671f3ab294db003fffffd90c766806e49313800067b3190865ac003fffffd9404b998aa9d9388000671cc24ad533003fffffd973e63b7e3a31818000663f59bad83b003fffffd9a706154b8eaf75800066423ca1da9a003fffffd9da1912e02bfbaa80006614c730352f003fffffda0d316428f93224800065c1f68acdce003fffffda4004896957fb5e80006641caeda7ec003fffffda7325f0c7b474458000669a1888c761003fffffdaa6801e589ee1e1800065bf1ba02fd4003fffffdad95fc54e62a7f18000665bdf2dbfea003fffffdb0c88090e6989a380006594bdf076b8003fffffdb3f56e1107dcf18800064bad965a658003fffffdb71b483192fff8f800063e409f630d1003fffffdba3a6a8e13954128000630e6586a8ab003fffffdbd52defeb7340408000623a02705bae003fffffdc064b1c1718e1e48000616865f80cd1003fffffdc36ff67b2b24203800061ede5efcc29003fffffdc67eb729f29d0708000614f5e334790003fffffdc989d2d3100e3638000607fe81adb44003fffffdcc8dd4cd22fb65180005fb18fe06b92003fffffdcf8b61c6b0bd4cd80005ee4ed0ab934003fffffdd28288e7d7113ae80005e19fdba52af003fffffdd5735a1f7a4e43080005d50212f5b02003fffffdd85dde6264966de80005d1abab7377c003fffffddb45ea6a9c6362f80005d67 32768))
def hiLineW_q63 : ℕ := (Nat.add (Nat.add 0xed2edbecbdbb8b4c80003ca549261ff9003fffffed4d53c03753ccb480003c2494f8bb24003fffffed6b6656f4955d1480003ba4f0e70637003fffffed89391bf46aab7c80003b265aab9c2f003fffffeda6cc95377d289980003aa8cd80d498003fffffedc4214982b7054380003a2c50f1ca10003fffffede137bbb345360e800039b0d70f21d8003fffffedfe1071421378d4800039365de13499003fffffee1aabebd5cfe2a68000396348df3dbb003fffffee37366fc7d78c66800039bda5ad2bea003fffffee543c4f465bc5b0800039432476fd62003fffffee70de29b123fde0800038c9a64c0d49003fffffee8d434555c49d77800038512ab76e71003fffffeea96c21a22a16cf800037d9abfdb3a6003fffffeec5593dfe6256e28000378e562307e4003fffffeee1105aa1ceb8ba80003866f8fea3d1003fffffeefd543d66942654800037ef5c600810003fffffef194c329e65c31180003778b8c898a2003fffffef3508d571a6e55780003703138ab8fa003fffffef508aa50f93232b8000368e651e9d06003fffffef6bd21ce2c748618000361aad3b2101003fffffef86dfb82d087b32800035a7e9dc5204003fffffefa1b3f13719f08e80003536190375c7003fffffefbc4f41462f96a8800034c538c4459f003fffffefd6b220a30bd02f800034556383db31003fffffeff0dd14b17299c98000355eaf3e7ede003ffffff00b8d10bbd9e512800034ed8730c0c2003ffffff02604172a052b338000347d500bb032003ffffff040430173819189800034b794f516b5003ffffff05a76cdc5e45a988000351643d74d09003ffffff07529c8af70fcea800034a5c088ca09003ffffff08f7ceb137fdd69800034362e844e38003ffffff0a99843e5023e27800033c784697b05003ffffff0c37c471ddc415b80003359c7ac4620003ffffff0dd296b6aab8889800032eceefc232f003ffffff0f6a022dbb3d7c88000328a3d0e6d4e003ffffff10fe1a610e683ab8000338cef753cc6003ffffff129ac247539c6cb8000331fcb5c38be003ffffff1433c4add307029800032b36ad15a0f003ffffff15c9636ec3e57ca800032480254458f003ffffff175ba76de09a195800031dd78d806b5003ffffff18ea971875a797f80003173d217116f003ffffff1a763984cf6c3a18000310b0a6291db003ffffff1bfe95ab1494f4b800030a31fec33aa003ffffff1d83b28485b46948000303c10dfa26c003ffffff1f0596ce423999a80002fd5e9fc433d003ffffff208449d7f67eda880002f707be2e76c003ffffff21ffd0f60e224a780002f11d444620e003ffffff23783bdfafa36168000301dc95cc90f003ffffff24f95448210327080002fb7dee5d2ef003ffffff267716f2f26364380002f52cd75069e003ffffff27f1b109d7c08c280002eee9145f05c003ffffff296929461d1dbdd80002fa4c5ddbb32003ffffff2ae46817dbb7fce80002f9b581747aa003ffffff2c631fe2a2a08bf80002f368d69b7fe003ffffff2ddcd7f1ce650d380002ed299349adf003ffffff2f53706636ab0e380002e6f77e8e67d003ffffff30c6efb9b78d9a380002e0d25eb40e1003ffffff32375c84b06252480002dabb5e6a7db003ffffff33a4bdc655b9cbb80002d4af22f5187003ffffff350f185f3c3239d80002ceb0b38d078003ffffff3676743d5bc1edb80002c8beea0c619003ffffff37dad7209f1ae5c80002c2d9ab9c2f1003ffffff393c476baa5303f80002bd00dda85da003ffffff3a9acb39adfc01680002b73448eebd0003ffffff3bf668b6343045580002b1f26f8c9a3003ffffff3d4f307aa51069780002c2f44596b5c003ffffff3eb0e1c5d7f843d80002bd1be5e7cec003ffffff400f732218ed9cf80002b74ff7a2e2c003ffffff416b1e7fbb141ad80002b190432fbe9003ffffff42c3e9ecec7adab80002abdd86c5c47003ffffff4419dc03026d9b280002a6352188e9e003ffffff456cf96624f299780002a09964daf36003ffffff46bd494f36cdaf6800029b09999a7c7003ffffff480ad15a404d2738000295858a58b17003ffffff49559748094980180002900d1dc6090003ffffff4a9da0f8c0a35b4800028a9ff539453003ffffff4be2f422d3ac3df80002853e91445ed003ffffff4d25968e6b1754a800027fe87b904b5003ffffff4e658de8a22f758800027a9da844e35003ffffff4fa2dfd2381d51b80002755e0038160003ffffff50dd91d2add49bf800027f2196a5f99003ffffff521ac0043327d0a8000281f787658a2003ffffff535e157cceb55bb800027ca8fb67195003ffffff549c6d0dc4e4d04800027765be04d5a003ffffff55d822f9321b2a980002722d7c334e5003ffffff57113cbdaf59077800026d0119ae017003ffffff5847c0495258bf28000267de22c7f10003ffffff597bb1f54b06b538000262c6a22aaf4003ffffff5aad18395c654d5800025db9fbff5b2003ffffff5bdbf823e9b34c98000258b7de8b8b6003ffffff5d0856f9bc46b878000253c06fa3d85003ffffff5e323a11ba108df8000254cdce91f11003ffffff5f5aa7b909d55df8000260e47a1fbf7003ffffff608d1300e6c7b70800025bdc837a342003ffffff61bb0427e28efa38000256df0b25789003ffffff62e6768d0f7e4898000251ec358f548003ffffff640f6f80b0603a1800024d03cf58bef003ffffff6535f43b58e11ab800024be0a58ad0d003ffffff665a82aef0ea6f0800025a3de82d97c003ffffff67890563c152dbc800025544a71c919003ffffff68b3aa900d5040a800025161fe3b553003ffffff69dbdc4327da28b (Nat.shiftLeft 0xa3728d00003fffffdde81cef5fef991e80005e01dacd65d5003fffffde172872e0ef3f8b80005d392094fc57003fffffde45c582bb7735fb80005d22f7762121003fffffde743261c03ab7e280005d601eda5326003fffffdea2f8630f04f35b80005df2d96afb5e003fffffded200e6caf62f3880005d2a681fff36003fffffdf00969a420013cf80005c633dd00bcd003fffffdf2ec89ef7f50c5e80005b9e2a45c3b0003fffffdf5c98314e8b7ac080005ada400c834b003fffffdf8a05aef89e48b280005a1832146270003fffffdfb7124366a9913c800059b316802617003fffffdfe3d1ec70dec09a80005a1f15d3f2ac003fffffe010fbf28ce00e1680005a9da33ab7c5003fffffe03e342f79d6370080005a240471c2e8003fffffe06b5c636d5461df80005963a30fdaaa003fffffe0980ead75b2c23d800058a4da6ed268003fffffe0c461922b0c800980005896f63951ae003fffffe0f08870a1dba861800058b0cc4937d9003fffffe11d05b37d35b880800057f38cc8feac003fffffe148fff458eced1580005737ed28ea2b003fffffe1749c60e6eb68148000567dd5237bc5003fffffe19fdbc076a7482f800057314a13c231003fffffe1cb6a9155f5e7ba80005690f5e1faa4003fffffe1f6bc5d17d50ba3800055d856247a4a003fffffe221a8fbce518e7880005664bc1e88e3003fffffe24cc533bc0ebe40800055ee4ace1fde003fffffe277d2079ba06e2c8000553714308bb0003fffffe2a26e040a3d77ed8000548166387b75003fffffe2ccaf2882e3e181800053d67131ec65003fffffe2f6976fb796ab688000549f170c0b3e003fffffe320eaaa9e1c1205800053eabeee1042003fffffe34ae07a3206f5ed80005337e3ae7d54003fffffe3747cdb380bbdd3800052868231a23b003fffffe39dc08a914539eb800051e4a3c0067e003fffffe3c6ae4724909976800052ac128f6f60003fffffe3f0099b877b9b3a8000527cb61fe6fc003fffffe41926c08d8e87bd800052d004e8f831003fffffe442b053068ae25f8000521fa54cb4fe003fffffe46bc0927c2616cb80005170bd96590f003fffffe494795e148a4946800050c348d450ed003fffffe4bcdb6d7bb5c6b18000501764059984003fffffe4e4e78c5a41a4b680004f6cabfcd2b2003fffffe50c9e38bd51eaca80004ec37bf3638a003fffffe534005ff39ebe6580004e1bb68ae789003fffffe55b0ea2aa01bd2580004e1fb1ec5275003fffffe581f9143c0ed20480004e51a29b5e64003fffffe5a947705f35852380004e8d91c5747f003fffffe5d068cc051804fd80004e8621ccfc6b003fffffe5f7d135de1737a880004ddf00c90b7f003fffffe61ec11c7bdd36a080004d394037dbf9003fffffe6455e21fce637e680004c94e0d8d990003fffffe66ba8f7dad6c0e380004bf1dde25991003fffffe691a24a7b9db7c380004c9a6012ab7d003fffffe6b7dc19177feddf80004c2ef9018dce003fffffe6de06751b41073c80004b8cdfa3564b003fffffe703cd489430e6b380004aec1dc2bab5003fffffe72943b95c5f80d780004ba255b497c0003fffffe74f04d99ec8e17580004b2d1828dff9003fffffe774aadd8847432680004a8d30a0ea4c003fffffe799f1d6d1ee2d17800049ee9bd56e68003fffffe7bee985d1fdfb878000495158d4ed85003fffffe7e39292861eb302800048b561363e99003fffffe807eda29949a7c58000481ab5d01694003fffffe82bfb5c2af5db62800047815225d714003fffffe84fbc6320290d65800046e933778f57003fffffe8733159f0b4a39980004652571df8b8003fffffe8965ae0e878af3d800045bcb8984c00003fffffe8b93997d15d4d5f800045285716111d003fffffe8dbce1e23323b548000449531dd566e003fffffe8fe19111600f4188000440369886cec003fffffe9201b1ef51e82f4800043728a68bf26003fffffe941d4aa48e86a908000444a25f90c3b003fffffe963ef8d2135443d800043d13014a98a003fffffe985e19e8d8b603380004340f30257ab003fffffe9a7826fe6f3395e800042b1e5a6e5eb003fffffe9c8dbb9d568c0028000429e4c8b1b9e003fffffe9ea08bceedf919d800043152e2e228c003fffffea0bb5aa85b01de080004286900d5766003fffffea2cf9490871e8c880004365bea24452003fffffea4ea41a2b40e2b2800042e871d501d5003fffffea701fa32906be668000425a40e2b88f003fffffea914d1978975303800041cd3ec0a466003fffffeab2340df925d1fe8000415c13bf3e68003fffffead2d85764625d998000423468a4b6b9003fffffeaf3fccda913a419800041a7c4c714d3003fffffeb14d105861f384b800041f3a646a243003fffffeb35a48049d7d8398000420ddb3fbf6f003fffffeb56d1985e613d8e80004181bc02dbc5003fffffeb7792ca36127b50800040f68063265f003fffffeb980e4c147c97308000406c8ca35656003fffffebb844e4f4badc48800040787f84193f003fffffebd85c2fe40a4310800040d7edd6a6e1003fffffebf8ed2b5ea460548000404e30cca310003fffffec1914892db6977480003fc5b2179cc2003fffffec38f7b38db8a18b80003f3e5230ac52003fffffec58972d4e85e22f80003eb831f90128003fffffec77f3962198ab4680003e32ead129ae003fffffec970d4a4111c0fb80003daedeb099f2003fffffecb5e50929ebdda280003d2be9cdc524003fffffecd47b4cf6687a2080003caa0bc0227b003fffffecf2d0a115a2ff6d80003c29405991a0003fffffed10e58deb21b23f80003c37048df7c9003fffff 16384)) (Nat.shiftLeft 0x80007d7780cdf32c003fffffca80831bf137569080007dc3b3d86c94003fffffcabf4cc425ccfaf980007d0e8e3a6aa2003fffffcafdec5214007ed880007c41b1001f1a003fffffcb3bfbbeab92376f80007c85e55cc594003fffffcb7a5158037d72f180007bbe75cb7713003fffffcbb81dfa0f7a49e080007bff7c9df1b5003fffffcbf63184b63616d980007c43947047e1003fffffcc34404c0d07133d80007b7945603529003fffffcc72101996cdeab380007bad917ca660003fffffccafd0960639ec8280007af5e7975d94003fffffcced61d9f2ce1cfb80007b0c39ebf9f2003fffffcd2acc16939db11280007a740805a469003fffffcd6821d11aa5ba8f8000796b6e560951003fffffcda4d84740735ec5800079cd3f2c3de9003fffffcde1b1e558bf2e49800078f0590d92f2003fffffce1e37172284331e800079139a9afde8003fffffce5aa667b17e5563800078e59f78f4c0003fffffce97185abfe7a317800079dd0e2b4ee9003fffffced40054955fec1a8000798e519a37af003fffffcf10e95a638c740c80007887bfc4451c003fffffcf4d2db65b6a579080007783cd9b4691003fffffcf88f04f1791b0e3800077c381da46a8003fffffcfc4bc2c1caf628380007710a9d2b504003fffffd0005a4e6b0b8d01800076d866e48360003fffffd03ba428a45b24d2800076a05903e3f5003fffffd0771718e788049e800075a0b7ac64e0003fffffd0b1e82281eb6e48800074a33840489f003fffffd0ec3a6bdfd71abb800073a7c703417b003fffffd1260f02bba071f9800072ae9267930b003fffffd15f66f64a7a1ea48000733b6ee44b0d003fffffd198ffa7565a4d24800072d74a68f946003fffffd1d250abccf9a986800073b8295d3cbe003fffffd20c29262a0eec0a8000737dacf2d1fa003fffffd2460ae27d6fa5a4800073dfd0855036003fffffd27fea32bbb91a7d8000731b2126515d003fffffd2b9881d1024539780007223792ad465003fffffd2f29a808e69939a8000712e440e27f5003fffffd32b3247bac484c88000703a5aa1b751003fffffd3634fe917adc1c480006f48db3edb70003fffffd39af4f97a692bd680006fbdb13df004003fffffd3d2c5641997ca3e80006ef79f48e76f003fffffd40a4f4e99d74f5d80006e08ef89910d003fffffd4415466a5f9c72f80006d1c3c8c8643003fffffd477e323dd48e43c80006ce2b2655268003fffffd4ae3192035acae780006dabb1651ca7003fffffd4e50722e120063880006d77877860a6003fffffd51be64f6c2d22e480006da441f6e0ca003fffffd5529a92650c9f7080006d2e61642f90003fffffd5894fc3197256e380006c43d1999547003fffffd5bf7247ba5fef4880006cc1a54e69fa003fffffd5f5c630eecdae7080006d79fe1c953c003fffffd62c882b3a50b99c80006ca187344c64003fffffd662dfda54d5aa9480006bd01ac2a1bf003fffffd698c09baf3c0d9580006c5dc3925893003fffffd6cef797de2c232c80006b753ff28900003fffffd704b2ae23f8a0ab80006ab8d9bd7b4d003fffffd73a0259d3de042a80006b3626cb0ba9003fffffd76faaef60b4bd6080006a502f6a83cb003fffffd7a4d37ce0f679828000698cc7c2f4ac003fffffd7d98f61782a968080006a15e98639f7003fffffd80ea59f0b3243ee8000693276b7585d003fffffd8433f46620088118000685093812b9b003fffffd87767faf2182d2480006770d5a1e5d4003fffffd8ab20ff57ff953c80006693136116a2003fffffd8de6b19c995063b800067150672dfc9003fffffd911e5f898d996b7800067a8f07ab989003fffffd945b3a276a1391b80006712dbce3230003fffffd9795292a2c50653800066363f4706de003fffffd9ac6e412280d241800066392d4181d2003fffffd9df6720ee3e4ea18000660af416027e003fffffda12904afde0ecc4800065b7f2162a39003fffffda454c93a78d781d80006637ce4d8870003fffffda78704f6182d5d18000669125a8a654003fffffdaabd18affbb032f800065b56c68b146003fffffdadeacb14b4af01f80006651e07b4d0d003fffffdb11cdeddc0a6e2a8000658b1efbb2f7003fffffdb449ad8c5dce8a3800064b22c4bfa4d003fffffdb76f47a5bbfc70a800063da7a54de67003fffffdba8e21df4bb3e2880006304d63a4764003fffffdbda65127498a5d6800062313528647f003fffffdc0b7e35079aabb88000615ee6508d61003fffffdc3c2e1344b7daa3800061e4350e014b003fffffdc6d0ea5d3ce64c880006146d0188af8003fffffdc9dc34c4af56125800060767dab348b003fffffdccdfeeedc16141680005fa829cf0387003fffffdcfdd387f10ec13880005edb8f072580003fffffdd2d41d283878cb080005e10a7d067d0003fffffdd5c4aa861fe713a80005d47b46f6f7e003fffffdd8aef0336913ea180005d113590a901003fffffddb9557da168074b80005d5e 32768))
def lastLoV_q63 : ℕ := 77371248585364990582042206
def lastHiV_q63 : ℕ := 77371248587431224660749144

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 26 6 36 regW39 lastLoV_q63 lastHiV_q63 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 26 6 36 regW39 loLineW_q63 hiLineW_q63 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 26 6 36 regW39 loLineW_q63 hiLineW_q63 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 26 6 36 regW39 loLineW_q63 hiLineW_q63 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 26 6 36 regW39 loLineW_q63 hiLineW_q63 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 26 6 36 regW39 loLineW_q63 hiLineW_q63 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q63 : LinSpec 63 26 6 loLineW_q63 hiLineW_q63 lastLoV_q63 lastHiV_q63 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 63) (qMulV := 1) (cMulV := 1) (E := 26) (E0 := 6) (phi := 36)
    (regW := regW39) (loLineW := loLineW_q63) (hiLineW := hiLineW_q63) (lastLoV := lastLoV_q63) (lastHiV := lastHiV_q63)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok
def halfPlan : O08DHalf.Plan where
  r := 9
  d := 4
  base := fun c => (c % 6) % 3 + 3*((c/6) % 3)
  ext := fun c => (c % 6)/3 + 2*((c/6)/3)
  div := cdivRect 3 3
  carry := fun i p => (if i % 3 < p % 3 then 1 else 0)+2*(if i/3<p/3 then 1 else 0)
  rp := by decide
  dp := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfSmall : O08DHalf.SmallSpec G halfPlan where
  sz := rfl
  bl := by
    have h : ∀ x : Fin 36, halfPlan.base x < 9 := by decide +kernel
    intro x hx; exact h ⟨x,hx⟩
  dl := by
    have h : ∀ x y : Fin 9, halfPlan.div x y < 9 := by decide +kernel
    intro x hx y hy; exact h ⟨x,hx⟩ ⟨y,hy⟩
  uniq := by
    have h : ∀ i j p : Fin 9, halfPlan.div i p=halfPlan.div j p → (i:ℕ)=(j:ℕ) := by decide +kernel
    intro i hi j hj p hp;exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨p,hp⟩
  act := by
    have h : ∀ x y : Fin 36, halfPlan.div (halfPlan.base (gopRect 6 6 x y)) (halfPlan.base x)=halfPlan.base y := by decide +kernel
    intro x hx y hy;exact h ⟨x,hx⟩ ⟨y,hy⟩
  phase := by
    have h : ∀ u : Fin 4, ∀ x y : Fin 36, O08DHalf.chi u (halfPlan.carry (halfPlan.base (gopRect 6 6 x y)) (halfPlan.base x)) * O08DHalf.chi u (halfPlan.ext x) * O08DHalf.chi u (halfPlan.ext y) = O08DHalf.chi u (halfPlan.ext (gopRect 6 6 x y)) := by decide +kernel
    intro u hu x hx y hy;exact h ⟨u,hu⟩ ⟨x,hx⟩ ⟨y,hy⟩
  ortho := by
    have h : ∀ c x : Fin 36, O08DHalf.sumI (fun u => if halfPlan.base c=halfPlan.base x then O08DHalf.chi u (halfPlan.ext c)*O08DHalf.chi u (halfPlan.ext x) else 0) 4 = if (c:ℕ)=(x:ℕ) then (4:ℤ) else 0 := by decide +kernel
    intro c hc x hx;exact h ⟨c,hc⟩ ⟨x,hx⟩
theorem halfSpec : O08DHalf.Spec G halfPlan := O08DHalf.expand halfSmall
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfTwist : O08DHalf.Twist halfPlan where
  inv := by
    have h : ∀ i p : Fin 9, halfPlan.div i (halfPlan.div i p)=(p:ℕ) := by decide +kernel
    intro i hi p hp;exact h ⟨i,hi⟩ ⟨p,hp⟩
  sym := by
    have h : ∀ i p : Fin 9, halfPlan.carry i (halfPlan.div i p)=halfPlan.carry i p := by decide +kernel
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
  | _ => 0
theorem halfGood1 : O08DHalf.Good G halfPlan 1 (lenBits 2) y1 := by
  apply O08DHalf.initial halfSpec z1 y1 (fun c hc => eval_rowExp_eq c hc)
  change ∀ c < 36, y1 c = O08DHalf.start halfPlan (lenBits 2) z1 c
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
  | _ + 36, h => absurd h (by omega)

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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c26 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 26 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 26 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c27 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 27 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 27 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c28 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 28 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 28 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c29 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 29 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 29 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c30 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 30 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 30 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c31 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 31 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 31 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c32 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 32 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 32 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c33 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 33 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 33 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c34 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 34 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 34 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c35 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 35 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 35 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
noncomputable def y2 : ℕ → ℕ
  | 0 => p2c0.1
  | 1 => p2c1.1
  | 2 => p2c2.1
  | 3 => p2c3.1
  | 4 => p2c4.1
  | 5 => p2c5.1
  | 6 => p2c6.1
  | 7 => p2c7.1
  | 8 => p2c8.1
  | 9 => p2c9.1
  | 10 => p2c10.1
  | 11 => p2c11.1
  | 12 => p2c12.1
  | 13 => p2c13.1
  | 14 => p2c14.1
  | 15 => p2c15.1
  | 16 => p2c16.1
  | 17 => p2c17.1
  | 18 => p2c18.1
  | 19 => p2c19.1
  | 20 => p2c20.1
  | 21 => p2c21.1
  | 22 => p2c22.1
  | 23 => p2c23.1
  | 24 => p2c24.1
  | 25 => p2c25.1
  | 26 => p2c26.1
  | 27 => p2c27.1
  | 28 => p2c28.1
  | 29 => p2c29.1
  | 30 => p2c30.1
  | 31 => p2c31.1
  | 32 => p2c32.1
  | 33 => p2c33.1
  | 34 => p2c34.1
  | 35 => p2c35.1
  | _ => 0
theorem halfGood2 : O08DHalf.Good G halfPlan 2 (lenBits 2) y2 := by
  apply O08DHalf.next halfSpec y1 y1 y2 (O08DHalf.good_le halfGood1 (by decide : lenBits 2 ≤ lenBits 2)) (O08DHalf.good_le halfGood1 (by decide : lenBits 2 ≤ lenBits 2))
  intro t ht
  rw [← O08DHalf.sqAt_eq halfSpec halfTwist]
  have hh : ∀ c < 36, y2 c = O08DHalf.sqAt halfPlan (lenBits 2) y1 c := fun j hj => match j, hj with
    | 0, _ => p2c0.2
    | 1, _ => p2c1.2
    | 2, _ => p2c2.2
    | 3, _ => p2c3.2
    | 4, _ => p2c4.2
    | 5, _ => p2c5.2
    | 6, _ => p2c6.2
    | 7, _ => p2c7.2
    | 8, _ => p2c8.2
    | 9, _ => p2c9.2
    | 10, _ => p2c10.2
    | 11, _ => p2c11.2
    | 12, _ => p2c12.2
    | 13, _ => p2c13.2
    | 14, _ => p2c14.2
    | 15, _ => p2c15.2
    | 16, _ => p2c16.2
    | 17, _ => p2c17.2
    | 18, _ => p2c18.2
    | 19, _ => p2c19.2
    | 20, _ => p2c20.2
    | 21, _ => p2c21.2
    | 22, _ => p2c22.2
    | 23, _ => p2c23.2
    | 24, _ => p2c24.2
    | 25, _ => p2c25.2
    | 26, _ => p2c26.2
    | 27, _ => p2c27.2
    | 28, _ => p2c28.2
    | 29, _ => p2c29.2
    | 30, _ => p2c30.2
    | 31, _ => p2c31.2
    | 32, _ => p2c32.2
    | 33, _ => p2c33.2
    | 34, _ => p2c34.2
    | 35, _ => p2c35.2
    | _ + 36, h => absurd h (by omega)

  exact hh t ht
noncomputable def z2 := O08DHalf.recover halfPlan (lenBits 2) y2
theorem good2 : Valid G 2 (lenBits 2) z2 := O08DHalf.recover_valid halfSpec halfGood2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c0 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 0 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 0 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c1 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 1 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 1 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c2 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 2 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 2 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c3 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 3 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 3 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c4 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 4 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 4 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c5 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 5 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 5 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c6 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 6 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 6 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c7 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 7 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 7 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c8 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 8 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 8 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c9 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 9 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 9 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c10 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 10 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 10 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c11 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 11 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 11 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c12 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 12 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 12 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c13 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 13 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 13 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c14 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 14 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 14 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c15 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 15 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 15 := (by conv => rhs; whnf); ?_⟩
  decide +kernel

end
end O08DMod63.Q63
