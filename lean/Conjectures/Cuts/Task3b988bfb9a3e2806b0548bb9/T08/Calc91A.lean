import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Product
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankC
namespace O08DMod91.Q91
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
def mkGroupSpecWide {q : ℕ} (sz : ℕ) (res dl : ℕ → ℕ) (gop cdiv : ℕ → ℕ → ℕ)
    (hq : 0 < q) (hsz128 : sz ≤ 128) (hq128 : q ≤ 128)
    (h1 : allRange 7 sz 0 (fun c => decide (res c < q)) = true)
    (h2 : allRange 7 sz 0 (fun c => decide ((res c).Coprime q)) = true)
    (h3 : allRange 7 sz 0 (fun a => allRange 7 sz 0 (fun b => !decide (res a = res b) || decide (a = b))) = true)
    (h4 : allRange 7 q 0 (fun r => !decide (r.Coprime q) || (decide (dl r < sz) && decide (res (dl r) = r))) = true)
    (h5 : allRange 7 sz 0 (fun a => allRange 7 sz 0 (fun b => decide (gop a b < sz))) = true)
    (h6 : allRange 7 sz 0 (fun a => allRange 7 sz 0 (fun b => decide (res (gop a b) = (res a * res b) % q))) = true)
    (h7 : allRange 7 sz 0 (fun a => allRange 7 sz 0 (fun b => decide (cdiv a b < sz))) = true)
    (h8 : allRange 7 sz 0 (fun a => allRange 7 sz 0 (fun b => decide (cdiv (gop a b) a = b) && decide (gop a (cdiv b a) = b))) = true) :
    GroupSpec q where
  size := sz; res := res; dl := dl; gop := gop; cdiv := cdiv; hq := hq
  res_lt := fun c hc => by simpa using (allRange_eq 7 sz 0 _ hsz128).mp h1 c hc
  res_cop := fun c hc => by simpa using (allRange_eq 7 sz 0 _ hsz128).mp h2 c hc
  res_inj := fun a ha b hb heq => by
    have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h3 a ha; rw [Nat.zero_add] at ha1
    have hb1 := (allRange_eq 7 sz 0 _ hsz128).mp ha1 b hb; simp [heq] at hb1; exact hb1
  dl_spec := fun r hr hc => by
    have hr1 := (allRange_eq 7 q 0 _ hq128).mp h4 r hr; simp [hc] at hr1; exact hr1
  gop_lt := fun a ha b hb => by
    have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h5 a ha; rw [Nat.zero_add] at ha1
    simpa using (allRange_eq 7 sz 0 _ hsz128).mp ha1 b hb
  res_gop := fun a ha b hb => by
    have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h6 a ha; rw [Nat.zero_add] at ha1
    simpa using (allRange_eq 7 sz 0 _ hsz128).mp ha1 b hb
  cdiv_lt := fun a ha b hb => by
    have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h7 a ha; rw [Nat.zero_add] at ha1
    simpa using (allRange_eq 7 sz 0 _ hsz128).mp ha1 b hb
  gop_eq_iff := fun a ha b hb c hc => by
    constructor
    · intro h
      have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h8 a ha; rw [Nat.zero_add] at ha1
      have hb1 := (allRange_eq 7 sz 0 _ hsz128).mp ha1 b hb
      simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hb1
      rw [← h, hb1.1]
    · intro h
      have ha1 := (allRange_eq 7 sz 0 _ hsz128).mp h8 a ha; rw [Nat.zero_add] at ha1
      have hc1 := (allRange_eq 7 sz 0 _ hsz128).mp ha1 c hc
      simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hc1
      rw [h, hc1.2]

def res (i : ℕ) := ([1, 2, 4, 8, 16, 32, 64, 37, 74, 57, 23, 46, 3, 6, 12, 24, 48, 5, 10, 20, 40, 80, 69, 47, 9, 18, 36, 72, 53, 15, 30, 60, 29, 58, 25, 50, 27, 54, 17, 34, 68, 45, 90, 89, 87, 83, 75, 59, 81, 71, 51, 11, 22, 44, 88, 85, 79, 67, 43, 86, 61, 31, 62, 33, 66, 41, 82, 73, 55, 19, 38, 76] : List ℕ).getD i 0
def dl (i : ℕ) := ([0, 0, 1, 12, 2, 17, 13, 0, 3, 24, 18, 51, 14, 0, 0, 29, 4, 38, 25, 69, 19, 0, 52, 10, 15, 34, 0, 36, 0, 32, 30, 61, 5, 63, 39, 0, 26, 7, 70, 0, 20, 65, 0, 58, 53, 41, 11, 23, 16, 0, 35, 50, 0, 28, 37, 68, 0, 9, 33, 47, 31, 60, 62, 0, 6, 0, 64, 57, 40, 22, 0, 49, 27, 67, 8, 46, 71, 0, 0, 56, 21, 48, 66, 45, 0, 55, 59, 44, 54, 43, 42] : List ℕ).getD i 0
def G : GroupSpec 91 :=
  mkGroupSpecWide 72 res dl (gopRect 12 6) (cdivRect 12 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

def layout : Layout G := ⟨12, 6, by decide, rfl, by decide, rfl⟩
theorem res_lt_all : ∀ c < 72, res c < 91 := G.res_lt
def slotIdx : List ℕ := [0, 1, 3, 6, 12, 25, 50, 29, 58, 44, 18, 36, 2, 5, 10, 19, 38, 4, 8, 16, 31, 62, 54, 37, 7, 14, 28, 56, 41, 11, 23, 47, 22, 45, 20, 39, 21, 42, 13, 27, 53, 35, 71, 70, 68, 65, 59, 46, 63, 55, 40, 9, 17, 34, 69, 66, 61, 52, 33, 67, 48, 24, 49, 26, 51, 32, 64, 57, 43, 15, 30, 60]
abbrev E_91 (u : ℕ) := { x : ℕ // x = O08DBankC.expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_91 0 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_91 1 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_91 3 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_91 6 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_91 12 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_91 25 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (25) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_91 50 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (50) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_91 29 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (29) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_91 58 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (58) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_91 44 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (44) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_91 18 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (18) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_91 36 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (36) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_91 2 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_91 5 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (5) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_91 10 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_91 19 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (19) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_91 38 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (38) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_91 4 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_91 8 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (8) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_91 16 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (16) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_91 31 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (31) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_91 62 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (62) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_91 54 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (54) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_91 37 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (37) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_91 7 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_91 14 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_91 28 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (28) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_91 56 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (56) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_91 41 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (41) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_91 11 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (11) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_91 23 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (23) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_91 47 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (47) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_91 22 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (22) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_91 45 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (45) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_91 20 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (20) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_91 39 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (39) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_91 21 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (21) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_91 42 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (42) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_91 13 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_91 27 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (27) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_91 53 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (53) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_91 35 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (35) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_91 71 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (71) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_91 70 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (70) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er44 : E_91 68 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (68) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er45 : E_91 65 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (65) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er46 : E_91 59 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (59) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er47 : E_91 46 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (46) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er48 : E_91 63 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (63) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er49 : E_91 55 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (55) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er50 : E_91 40 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (40) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er51 : E_91 9 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er52 : E_91 17 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (17) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er53 : E_91 34 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (34) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er54 : E_91 69 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (69) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er55 : E_91 66 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (66) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er56 : E_91 61 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (61) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er57 : E_91 52 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (52) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er58 : E_91 33 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (33) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er59 : E_91 67 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (67) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er60 : E_91 48 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (48) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er61 : E_91 24 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (24) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er62 : E_91 49 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (49) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er63 : E_91 26 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (26) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er64 : E_91 51 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (51) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er65 : E_91 32 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (32) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er66 : E_91 64 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (64) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er67 : E_91 57 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (57) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er68 : E_91 43 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (43) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er69 : E_91 15 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er70 : E_91 30 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (30) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er71 : E_91 60 := by refine ⟨?v, haveI _x : ?v = O08DBankC.expRowA (60) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | 64 => er64.1
  | 65 => er65.1
  | 66 => er66.1
  | 67 => er67.1
  | 68 => er68.1
  | 69 => er69.1
  | 70 => er70.1
  | 71 => er71.1
  | _ => 0
theorem rowExp_eq_raw : ∀ (c : ℕ), c < 72 → rowExp c = O08DBankC.expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | 48, _ => er48.2 | 49, _ => er49.2 | 50, _ => er50.2 | 51, _ => er51.2 | 52, _ => er52.2 | 53, _ => er53.2 | 54, _ => er54.2 | 55, _ => er55.2 | 56, _ => er56.2 | 57, _ => er57.2 | 58, _ => er58.2 | 59, _ => er59.2 | 60, _ => er60.2 | 61, _ => er61.2 | 62, _ => er62.2 | 63, _ => er63.2 | 64, _ => er64.2 | 65, _ => er65.2 | 66, _ => er66.2 | 67, _ => er67.2 | 68, _ => er68.2 | 69, _ => er69.2 | 70, _ => er70.2 | 71, _ => er71.2 | _ + 72, h => absurd h (by omega)
set_option maxRecDepth 65536 in
theorem rowExp_eq (c : ℕ) (hc : c < 72) :
    rowExp c = packed 24 n1 (fun i => count 91 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 7 72 0 (fun j => decide (slotIdx.getD j 0 < O08DBankC.unitSlotsA.length ∧ O08DBankC.unitSlotsA.getD (slotIdx.getD j 0) 0 = 0 + res j)) = true := by decide
  have hm := (allRange_eq 7 72 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact O08DBankC.expRowA_eq_packed (slotIdx.getD c 0) 91 0 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => O08DBankC.slotVal_q91 s sz _ (res_lt_all c hc))
set_option maxRecDepth 65536 in
theorem eval_rowExp_eq (c : ℕ) (hc : c < 72) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 91 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]


noncomputable abbrev z1 : ℕ → ℕ := rowExp
theorem good1 (N : ℕ) : Valid G 1 N z1 := fun c hc => by rw [show z1 c = term G 1 c from eval_rowExp_eq c hc]
def rank0Q : ℕ → ℕ → ℕ := O08DEndpointRank.rank0 91
def rank1Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 91 2 46 rank0Q
def rank2Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 91 3 61 rank1Q
def rank3Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 91 5 73 rank2Q
def rank4Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 91 11 58 rank3Q
def rank5Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 91 17 75 rank4Q
def rank6Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 91 19 24 rank5Q
def rank7Q : ℕ → ℕ → ℕ := O08DEndpointRank.step 91 23 4 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem scan_ok : fastScanW 32 14 91 30030 [2, 3, 5, 11] 80 79910 = true := by decide +kernel

theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 91) (t : ℝ) :
    O08DDensity.points 91 (1 * O08DLogShort.wheel) a t = O08DDensity.points 91 O08DLogShort.wheel a t := by
  ext m; simp only [O08DDensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 1 ∣ 91)

set_option maxRecDepth 65536 in
theorem density_ok : O08DDensity.ErrorBound 91 O08DLogShort.wheel ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (91 : ℕ).totient)) (22 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 91 91 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 91 182 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 46) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 91 546 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 91 2730 rank3Q :=
    O08DEndpointRank.extend (p := 5) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 91 30030 rank4Q :=
    O08DEndpointRank.extend (p := 11) (z := 58) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : O08DDensity.ErrorBound 91 30030 ((80 : ℝ) / 30030) ((79910 : ℝ) / 30030) :=
    O08DSparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [2, 3, 5, 11]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := O08DDensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 30030)
    (by decide : (17 : ℕ).Coprime 91) (by decide +kernel : O08DDensity.Invertible 91 17) hb0
  have hb2 := O08DDensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 510510)
    (by decide : (19 : ℕ).Coprime 91) (by decide +kernel : O08DDensity.Invertible 91 19) hb1
  have hb3 := O08DDensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 9699690)
    (by decide : (23 : ℕ).Coprime 91) (by decide +kernel : O08DDensity.Invertible 91 23) hb2
  have hW : 9699690 * 23 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (91 : ℕ).totient = 72 := by decide
  have hrho : ((80 : ℝ) / 30030) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (91 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, O08DLogShort.wheel]
  have hE : 2 * (2 * (2 * (((79910 : ℝ) / 30030)))) ≤ (22 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold O08DDensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ep_ok : ((List.range 91).all fun a => !decide (a.Coprime 91) ||
    decide (Int.natAbs ((((O08DLogShort.wheel * 72) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 5 * (O08DLogShort.wheel * 72))) = true := by decide +kernel

theorem endpoint_ok : O08DLong.EndpointBound 91 O08DLogShort.wheel B0 ((phiWheel : ℝ) / ((O08DLogShort.wheel : ℝ) * (91 : ℕ).totient)) (5 : ℝ) := by
  have h0 : O08DEndpointRank.RankCorrect 91 91 rank0Q := O08DEndpointRank.initial (by decide)
  have h1 : O08DEndpointRank.RankCorrect 91 182 rank1Q :=
    O08DEndpointRank.extend (p := 2) (z := 46) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : O08DEndpointRank.RankCorrect 91 546 rank2Q :=
    O08DEndpointRank.extend (p := 3) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : O08DEndpointRank.RankCorrect 91 2730 rank3Q :=
    O08DEndpointRank.extend (p := 5) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : O08DEndpointRank.RankCorrect 91 30030 rank4Q :=
    O08DEndpointRank.extend (p := 11) (z := 58) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : O08DEndpointRank.RankCorrect 91 510510 rank5Q :=
    O08DEndpointRank.extend (p := 17) (z := 75) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : O08DEndpointRank.RankCorrect 91 9699690 rank6Q :=
    O08DEndpointRank.extend (p := 19) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : O08DEndpointRank.RankCorrect 91 223092870 rank7Q :=
    O08DEndpointRank.extend (p := 23) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 223092870 = 1 * O08DLogShort.wheel := by decide
  rw [hW] at h7
  have hrw : O08DEndpointRank.RankCorrect 91 O08DLogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold O08DDensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := O08DEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (O08DLogShort.wheel * 72)) (E0 := 5) (by decide) hrw ep_ok
  have hphi : (91 : ℕ).totient = 72 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep
def loLineW_q91 : ℕ := (Nat.add (Nat.add 0xed295420c5c239b480003cb01f6717d9003fffffed47b43c925e1e9680003c2f63907a63003fffffed65cbf8726666b180003bafb7c88dae003fffffed83a3d7ffa13ad880003b3119e240e8003fffffeda13c754567f0c680003ab3913b303f003fffffedbe96450f23cf0180003a36fae6724f003fffffeddbb1c349ae6d67800039bb793e2576003fffffedf88f919ac265f98000394109c60d9a003fffffee15301c8ceae9268000396d1e064492003fffffee31de9eeaa757f1800039c825fd13a2003fffffee4eca59861949c38000394d9cfcafbe003fffffee6b7133f80367ee800038d416c95416003fffffee87db496ae54b978000385b8dbbb0e6003fffffeea4091b506d4b1a800037e4070446ea003fffffeebffb2a995ede02800037979a450b2e003fffffeedbc0403aed9fe88000387145142a12003fffffeef7ffd4ff218459800037f99ad2a9f4003fffffef13fca6732fd6fd80003782f4c0e60d003fffffef2fbe315d5982df8000370d41eb086f003fffffef4b44dbaf416b94800036988b6201e3003fffffef66912b81187b6180003624cb60dcc6003fffffef81a39b465e43cf800035b1fff00ecc003fffffef9c7c9e603e4ba88000354026f80e2e003fffffefb71cc2ab566e5e800034cf3e73ca4a003fffffefd1846bc98afe488000345f15c11181003fffffefebb40ba1ff96c880003568a001c121003ffffff00668b2e0b0e21f800034f76fd03ba9003ffffff020e4733186b5dd800034872ad8e2c6003ffffff03b2813d4abfd8c800034c0b0e93404003ffffff05580ff79f452d480003520098f058f003ffffff070180d40ac77eb800034af839343ef003ffffff08a6fd89db286c48000343fe39e12e9003ffffff0a48fd424d88012800033d136c7e0b3003ffffff0be787ad7d979d4800033636c31fb95003ffffff0d82a3a8d3a7a6c800032f690b85eb1003ffffff0f1a58c3da4328180003292b9736d23003ffffff10aed22227ed6f8800033967bf2d77c003ffffff124ba87a1e30ce48000332906bb4173003ffffff13e4f250c40eeb4800032bce6893a0f003ffffff157adad727f12eb800032516ff9da20003ffffff170d66f381d238d800031e6e393f740003ffffff189c9ec669507d28000317d3460e7c9003ffffff1a28891154d9f0d800031146439a1ad003ffffff1bb12cbcac20590800030ac71361cda003ffffff1d3690ec97c14ab80003045599bbd73003ffffff1eb8bc5ef299a2080002fdeeb7fe216003ffffff2037b5348a270f680002f79b9161ef1003ffffff21b3843b89f851580002f19f425f036003ffffff232c43107c964ad80003026eb5fd871003ffffff24ad91388b83d4980002fc0fdea1e61003ffffff262b99de81801e280002f5be3be26b9003ffffff27a6798780faf2380002ef79ee04f11003ffffff291e372633c4da980002fad0e7cb9aa003ffffff2a9b2d69fbe3f0780002fa44fecc314003ffffff2c18b4bf087b2e080002f3f822d8aff003ffffff2d92b11bf59db5980002edb855eb335003ffffff2f098e45f96750d80002e785b5e32b3003ffffff307d51af18db80f80002e160632972d003ffffff31ee027b1c96ed780002db44874ad24003ffffff335ba632f35c48880002d53c0fcca40003ffffff34c645807bd849780002cf3d141d6ea003ffffff362de495339ff6d80002c94abd78e76003ffffff37928a7d42dd8c880002c364f1db54e003ffffff38f43d9caa204ca80002bd8b96b0c4a003ffffff3a5303eff14d00380002b7becd2e90d003ffffff3baee3eae43644880002b26c165881e003ffffff3d0802097b5368a80002c37d672422e003ffffff3e69de4414d43a380002bda4d260933003ffffff3fc8b147b95fb8680002b7d855b3307003ffffff41249dfeff561e380002b21812ce530003ffffff427daa941052d9880002ac611f43fb8003ffffff43d3dc93fe4708480002a6bbd428d36003ffffff45273bc567a9f4e80002a11fe08c08a003ffffff4677cc4be7dc7b2800029b8f85df8bd003ffffff47c59439d5bbb5780002960ae728d48003ffffff49109aaf15e9ce3800029091ea4263e003ffffff4a58e448772e6cf800028b25400e1b8003ffffff4b9e775413b97c48000285c2eebe380003ffffff4ce1593e0ed909080002806c489c780003ffffff4e218fe616d4cf1800027b20e4daaca003ffffff4f5f20db637586a8000275e0aaa3797003ffffff509a11b2bb65519800027f9868c0538003ffffff51d97e2eb7f05918000282792031a9e003ffffff531b0fb4c2ac174800027d2a5bddd2f003ffffff5459a55b1df4c348000277e68cd310a003ffffff559599291da2c548000272ae11c1d10003ffffff56cef0a874d935c800026d7dd497077003ffffff5805b0cd0674d8a80002685d9402856003ffffff5939e0ad0d057e9800026345d93376a003ffffff5a6b842ac6752eb800025e38a05d137003ffffff5b9aa0feb83c71a80002593648a7751003ffffff5cc73c95493cc6e80002543e45523a1003ffffff5df15c39d1778f980002553f9dfc9d2003ffffff5f1ba9875cf9ab080002616139b1c15003ffffff604caaa629b13d4800025c58b0e4e37003ffffff617ad7870cc725e80002575afd131a2003ffffff62a6859a58bb55f800025267938ace5003ffffff63cfb9cd63d4523800024d7e979fb7e003ffffff64f679bd120ecd1800024c4f75ac88f003ffffff661c523317c1e32800025ab7f3cb011003ffffff6749fdc5ba385cc8000255be1e705a5003ffffff6874dd6154ca55f8000250cb0759c20003ffffff699d447a0e05c39 (Nat.shiftLeft 0xaf1ca836003fffffdde00b022e1f799f80005e11488a7ea6003fffffde0f1a04b2abefeb80005d47d7d3be9e003fffffde3dbe1a80c247a580005d31874bed2e003fffffde6c4a1f270a412b80005d6df5fa18ae003fffffde9b04eeec31c1a080005e020f2e8bba003fffffdeca0ece613b5a8a80005d38ea810749003fffffdef8ab7906a606d780005c725ec95a94003fffffdf26e4cc4de626e280005bac6f07f537003fffffdf54bb3441c2f59680005ae946abd8ad003fffffdf823000ec8fc6a080005a272e24ac1d003fffffdfaf439f5f09cf48800059c1404eeb19003fffffdfdc1826d60a761880005a2df27100ca003fffffe0093b18348478bf80005aab0dcbb182003fffffe0368460e28c58b680005a32c192d92b003fffffe063a94c305823b3800059725586289e003fffffe09062811d99178c800058b3822e4acc003fffffe0bcbc4c4eaeb599800058a4d5ad90d6003fffffe0e9027e6a6c949e800058bf59bf21d6003fffffe1156dfa36f678788000580227d70dee003fffffe1416f13d3fe2df78000574664dcdd14003fffffe16d123fc838e2258000568c41f9dc14003fffffe1985874a28313458000573ee65b83b3003fffffe1c3f119d8affccf8000569f481d6e41003fffffe1ef4665c86e2c5d800055e697bea16f003fffffe21a39bbb7d0d0b1800056717adb64f9003fffffe24566f12b7654a3800055fc71a542d2003fffffe2706ff58fcdf8a28000554535760079003fffffe29b128fe4766e5b8000548f76b6c5fb003fffffe2c55a6066854844800053e2fbfd9cd8003fffffe2ef4a29fdb4ef25800054ad12148cfa003fffffe319a2e80f7cd2bf800053f8a9209395003fffffe3439f477aeff56f80005345c29e6e22003fffffe36d42285fc951de800052945b5187ff003fffffe3968c6ac9d1bb64800051f1038ef76b003fffffe3bf8227603f8b43800052b9caa3190b003fffffe3e8e248504a8b7c80005289a731ef49003fffffe4121be0e814a247800052dda183b686003fffffe43b95ab1502ae148000522d3c05b9de003fffffe464ac5e70dc532e8000517e48cca80f003fffffe48d6b8d63532085800050d0c87b9c20003fffffe4b5d3fc1c4a5bfe8000502465fe7b03003fffffe4dde6504bc3744380004f7a146c528d003fffffe505a377288c695280004ed0de59e575003fffffe52d0bef9e618cdc80004e29079c9f4a003fffffe554207eb2fb884a80004e2c35ec5314003fffffe57b2bcd4fad3edc80004e5edd05e9cd003fffffe5a2659cdab6d64980004e99fe69e2a8003fffffe5c9a79b91de037b80004e933ff872fa003fffffe5f0fbaa6dccd77c80004dec13391a2d003fffffe617f1bf2aed383180004d464c52f338003fffffe63e94f13b7075a580004ca1e10931bf003fffffe664e5ecc1aa65ba80004bfed2321b60003fffffe68ae560cf492ce780004ca68aaf51d3003fffffe6b12e684e9c34f280004c3bd643890b003fffffe6d7558c893d0b9980004b99b0def30e003fffffe6fd22705315be7b80004af8e2f6e1f9003fffffe7229eed1a5af20c80004bae4ba17cd5003fffffe7486d0112cd6e0280004b39c079911d003fffffe76e11e8430958d580004a99d264172a003fffffe7935edc28babc8d800049fb370a0590003fffffe7b85c8245e6f5c38000495de7d9c5f6003fffffe7dd0b81c5799edd800048c1e97ca604003fffffe8016c8100acdbf88000482731e4a5a8003fffffe82580238c8e86808000478dc1e53a12003fffffe849470e0a13a685800046f596ec2b52003fffffe86cc1dba83c41df8000465eae2ff067003fffffe88ff13e2696e1d6800045c908cfd87f003fffffe8b2d5d7a379a6e880004534a07231e8003fffffe8d5703025bc1a90800044a16ebcf91f003fffffe8f7c0f299d4b8448000440f11a6cda6003fffffe919c8a020078cf78000437eb3d5af39003fffffe93b881beea724378000445585df3354003fffffe95dac987f50f9a6800043dd414b6189003fffffe97fa05bb04dff8d8000434cf7a0027a003fffffe9a146e2e186b1d7800042bde32831be003fffffe9c2a5d67d81384a800042a97ed08352003fffffe9e3f181490189b280004321135fa559003fffffea058af39d7e83048000429268959c6e003fffffea26d431c4b043ba80004370de67e5a0003fffffea48875f7ff2acdb800042f431eafcd6003fffffea6a058f8fda28db80004265f9b1787a003fffffea8b388da81cce46800041d8ead5ba97003fffffeaac2517274080bc8000416693cccb67003fffffeaccd348e22b881480004240019c27f9003fffffeaedf8b411a1dfff800041b3567e28d9003fffffeb0ed268e6378841800041fe6b9e9a7e003fffffeb2fc84b3775fd67800042194ea24b8b003fffffeb50ddb5dbab25838000418ca11acdc1003fffffeb71a42dd794807080004101df8f8f8c003fffffeb9225408bf0ee7880004077e465c2d2003fffffebb2613e6df439398000408311aeb273003fffffebd299e026db73df800040e2c9c4de3e003fffffebf313f26e81a6fd800040596831cd53003fffffec1340c2f66ed01f80003fd0dc791835003fffffec33293e31ef940280003f49750a2568003fffffec52ce04aa2e199180003ec2cd11bf47003fffffec722f91600f11bb80003e3dfea40b39003fffffec914eafc68277c880003db9eaecd1c2003fffffecb02baf23db764b80003d36ee7e81cc003fffffeccec73031b837d880003cb50337ccab003fffffeced21bc9071551b80003c342aa3596f003fffffed0b3bdca1aee35980003c4129b24c08003fffff 16384)) (Nat.shiftLeft 0x80007d8b7415e3e2003fffffca7576b8eaa3de5f80007dd7c4775b91003fffffcab45a54ef0b112b80007d2355080bf8003fffffcaf2fb17fb3c8f0980007c559fa309f2003fffffcb3119a385c2925c80007c9a862a50ff003fffffcb6f73109f4eb31e80007bd23e68017f003fffffcbad4f5915909d1080007c13fcc50cd8003fffffcbeb6612230032ec80007c573dda4270003fffffcc2983f57e3e6f4180007b8da487c326003fffffcc67575a89cf8a5080007bbff2728465003fffffcca5284dcdb6b0c280007b08be8bb0b2003fffffcce2bb4f086a6a8880007b1e22310d01003fffffcd203989afdf521480007a881f004d6d003fffffcd5d8e2d32ef4fae8000797fa5fb720d003fffffcd9a4df3f1c601c5800079e073676bd5003fffffcdd73423dea1d579800079032632be9f003fffffce13bea39cd73a85800079253f572c78003fffffce5040e6564fb6e3800078f89f6881a4003fffffce8cbd7e8268091f800079eff62d2d6a003fffffcec9b40bee63c02c800079a0a229d8fd003fffffcf0694ef14317feb8000789b4e59fe2a003fffffcf42e2c7f78019ba8000779750279d3b003fffffcf7eae5e3ecb3285800077d4e4cb6d15003fffffcfba8a6b7e962aa28000772409877073003fffffcff62a42a6987718800076e9e367451d003fffffd0318eb2f0b8b8fb800076b39b3596f3003fffffd06cf8c65e39e34c800075b3e7e408d3003fffffd0a7d2a9b0851a9c800074b65bf40ab1003fffffd0e22de62813d858800073bb121dea57003fffffd11c0b63fe6dd3d4800072c19cd4a41e003fffffd1556c2924417a8d8000734dc3bfe944003fffffd18f0ee14fe64af8800072e969f1bf16003fffffd1c876a3268eac1d800073c93a6e5f9d003fffffd2025a91b31a8c0c80007390702ad20a003fffffd23c329a5ddcf14e800073f07a54c023003fffffd2761f811591b4188000732dc01f2cbb003fffffd2afc0fe9e97e0e4800072360b34df62003fffffd2e8dc055cc9cab48000713f9e95ac06003fffffd3217bffaef554848000704cd25e68c9003fffffd359a2a4e6e84b9a80006f5b45b9f368003fffffd39150471de66ae380006fce085a0c9e003fffffd3c92d9eddd0532480006f09ea4770df003fffffd400bb7c45ac083680006e1b2790a782003fffffd437c9111b36fbc080006d2e67254c85003fffffd46e604691e57a4980006cf40e233f37003fffffd4a4cb3ddeebedd880006dbc43486a78003fffffd4dba899c8866d5080006d897f9fa0c2003fffffd5127c510166121880006db5643560ec003fffffd549478649da320280006d403962eaf6003fffffd57ff642481ae35280006c559bd54006003fffffd5b62113f7d08aad80006cd29e06dded003fffffd5ec8112c0cc35cc80006d8b06de9a12003fffffd623492dbc82d2a380006cb241ec473f003fffffd659a6a72c16d7f980006be002b104e0003fffffd68f91e01b60156480006c6e63fbf9a7003fffffd6c5cea39afa392280006b85ce7c65fe003fffffd6fb91da6f763e6880006ac89c3f8c32003fffffd730ee0c309115e380006b469c2e65a2003fffffd7669a1f7cbb372180006a609decc50a003fffffd79bcabd2830cd7e8000699c64d1ae2e003fffffd7d0924ac498d1e580006a2608c8853c003fffffd805acab81856a588000694280288f9a003fffffd83a4e3f8acd6554800068619982f196003fffffd86e7f397dd040c780006781fe0f2095003fffffd8a2403411ba540c800066a3fc63c0b4003fffffd8d5923f6b319fc2800067251e3cf7e3003fffffd9091a9765346973800067b8f556b8ff003fffffd93cf2d0ed235f5580006723950df192003fffffd97090ebb964c4e88000664626e94b48003fffffd9a3b42c5b560f9a8000664802f8d33f003fffffd9d6ca0d5d17c9da8000661b877a5625003fffffda09e5c04a2ae624800065c7b1ffc6f4003fffffda3cbbc316eb0964800066478102103e003fffffda6fe00d2ac760b5800066a0c49eed7d003fffffdaa33d89efddb43d800065c5c045742d003fffffdad6208300750989800066618133c3ec003fffffdb094b60158228858000659b55b168fa003fffffdb3c1dbc601dfa3a800064c169b5b6d7003fffffdb6e7ea6a1966646800063ea92d55f8c003fffffdba07411c577186a80006314eaad6684003fffffdbd1fe9b7ef7400180006240802637c4003fffffdc031f05bca31d3a8000616edc3d0724003fffffdc33d68c9fee0f9b800061f35a23b82e003fffffdc64c52f60ef133c80006155c793efcd003fffffdc957a41d08cc9d8800060864be6da2e003fffffdcc5bd93ff26e94b80005fb7ee17c12a003fffffdcf59992746e548580005eeb43d12d08003fffffdd250f2f624164ee80005e204d0fe4bf003fffffdd541f6bab4cdaa080005d5669140b4f003fffffdd82cad4259418e380005d2002efdfa8003fffffddb14e39d03a590e80005d6c 32768))
def hiLineW_q91 : ℕ := (Nat.add (Nat.add 0xed30ed223c9cb12280003ca11ba1c73d003fffffed4f632a998345c080003c206b2cd34a003fffffed6d73abff57762480003ba0cad38f3f003fffffed8b445e6c7f64c180003b2238509619003fffffeda8d5c6f56481d580003aa4b0ba77d4003fffffedc6286d4b30fe5780003a2837e3de2e003fffffede33cd27291cf1e800039acc1b9a6d8003fffffee00137dbcf2b1f1800039324c442a7b003fffffee1cacefe4c1bbf2800039602df9cb34003fffffee3935a2e416d1ee800039b99d3c0300003fffffee5639c16f2a933a8000393f1fbe4559003fffffee72d998e6e8eb21800038c5a54bc622003fffffee8f3cb45d3faabe8000384d2f4bd09d003fffffeeab639253db4443800037d5b44a86b4003fffffeec74eb232c9a44b8000378b54b0de46003fffffeee303e24e89f3f68000386306bee731003fffffeeff46366b0bda64800037eb6fb4f4c3003fffffef1b3c358ab7172e80003774cdf9bdc6003fffffef36f6e33211d978800036ff2e508770003fffffef5276c068d7b7058000368a839cdc5e003fffffef6dbc47ad657c5980003616cf71d13b003fffffef88c7f441804f48800035a40fcb7320003fffffefa39a406deb649e8000353242ab07c5003fffffefbe33a577daaacc800034c16624487e003fffffefd8949ba8108424800034519854bfd3003fffffeff2bdaa3ad0edab8000355ae3ee2a81003ffffff00d6c37b9a8fe5f800034e9bf98dd46003ffffff027e15a7411643d800034798e08760a003ffffff0421e63ce8aeae2800034b4c633d763003ffffff05c5086c0c60246800035128923bba4003ffffff07701e57a9386ae800034a207b17115003ffffff091532b7c430749800034327b419e97003ffffff0ab6caab0260816800033c3d30303d4003ffffff0c54ed537a0ab07800033561bda7842003ffffff0defa2397d09239800032e945068dc2003ffffff0f86f060879817b80003287898984f5003ffffff111aebae25cd090800033894ccf501d003ffffff12b77db838a0e2b8000331c2c6ebcf6003ffffff14506335044d761800032afcf9c4f29003ffffff15e5e51b056df0d800032446cb3e3fb003ffffff17780c6b7e648c5800031d9e513dd93003ffffff1906df7633b40d480003170420b592e003ffffff1a92656035baad2800031077e0f4a7c003ffffff1c1aa521ab2569a8000309f97515d2d003ffffff1d9fa5c29886de1800030388bfd3cd0003ffffff1f216de2954e0a680002fd266f61613003ffffff20a004d14dd551080002f6cfc952b23003ffffff221b7000b5babe080002f0f4a71e30d003ffffff2393bf4cae9cec48000301a533aedfa003ffffff2514c33d2d8dffd80002fb46aa0304b003ffffff26926a4219683cb80002f4f5ce7d4dc003ffffff280ce8d0a13f66480002eeb24712f7c003ffffff298445b0d51699d80002fa24c382579003ffffff2aff6edcc0cd00e80002f97f2922f8e003ffffff2c7e0d3bfc2bee380002f3329c0d853003ffffff2df7aa291ca26f880002ecf39442c15003ffffff2f6e27a7c59a6dd80002e6c1bb0e895003ffffff30e18c144b2efad80002e09cb8f7b6a003ffffff3251de15d0b5b2380002da8611f8bb6003ffffff33bf24ba4ebf29e80002d479f446dd3003ffffff352964b60de998d80002ce7bc065da6003ffffff3690a623522b4d380002c88a326c428003ffffff37f4eea47e3643380002c2a52f831e2003ffffff395644b9be2062f80002bccc9d165ad003ffffff3ab4ae60ba7b5f380002b7002620414003ffffff3c1031c4fd61a4180002b1cd6fa7f8e003ffffff3d68dfd0afe1b8880002c2c097c2c64003ffffff3eca7e6f36c903580002bce855d7665003ffffff4028f60ac2a85ab80002b71ca319886003ffffff418487c537b8d5380002b15d2a2d725003ffffff42dd399e000996b80002abaaa94a864003ffffff4433124bf8e653e80002a6027f94b9e003ffffff45861655c25558280002a066e0aa4a6003ffffff46d64cf43f1a686800029ad750f0e19003ffffff4823bbe0ff83e338000295537d3624b003ffffff496e68bf436a3cd800028fdb4c2a8a6003ffffff4ab6597dfdae188800028a6e41614d9003ffffff4bfb93c4d7a0f7380002850cfb2fee5003ffffff4d3e1d6abdf612c800027fb72102e8f003ffffff4e7dfc1ccbf8355800027a6c893e8ef003ffffff4fbb357bc0d009e80002752d1cb8cfd003ffffff50f5cf00597158f800027effa35532d003ffffff5232e9904360fb28000281c6fb1d492003ffffff53762955ed6f528800027c788ce25f6003ffffff54b468b3d0c0c868000277358b0729c003ffffff55f00689b3191f98000271fd66f9298003ffffff572908476978fd4800026cd13ffaeab003ffffff585f73e9cd9ab258000267ae849be86003ffffff59934dca0f6aa9c80002629721c22dc003ffffff5ac49c512deb43e800025d8ab71de7c003ffffff5bf3649c505b455800025888b76d9f0003ffffff5d1fabe17c10ad7800025391840cfa0003ffffff5e4977865afc80a8000254ade32bd89003ffffff5f71cfc773776678000260b5e5bfe66003ffffff60a4292ba461cd2800025bae2aa1692003ffffff61d203284b830e38000256b0d01034a003ffffff62fd5e71e7cc5c88000251be36011eb003ffffff6426406780084fe800024cd60b51973003ffffff654cae41a7e32bf800024bc1da1c2aa003ffffff6671271bb2461d1800025a105d99ee2003ffffff679f99241ce9320800025517580ff61003ffffff68ca27a9ee7898a80002513544005cf003ffffff69f242e26386647 (Nat.shiftLeft 0x62817902003fffffddeb2a134aaff27080005dfba36c8dc0003fffffde1a32ef000b522f80005d32eec8cd95003fffffde48cce5b53c68ad80005d1dc8bbc672003fffffde7736e845c4895b80005d5af5834bb7003fffffdea5fa2a2da0316a80005decb9f68f05003fffffded5000b25d340c880005d244e403c2f003fffffdf0392b241cd452980005c5d2984f219003fffffdf31c1ad61725de280005b981d6b8bc0003fffffdf5f8e39d2b8ec6b80005ad438c6f4ad003fffffdf8cf8b36ffbda4280005a1230637d24003fffffdfba024782374296800059ae1740342c003fffffdfe6bf116785f12080005a1921075f77003fffffe013e67b9fba3c6680005a98aed26b72003fffffe0411c58b670e8d780005a1e1c8981c9003fffffe06e417d3d7879ce8000595dc0bc42dd003fffffe09af0d58ccdfa108000589efdafe3ee003fffffe0c740cb4dded7e98000589217b55636003fffffe0f364f619f29679800058aafa926304003fffffe11fdf9428185e4e800057edc0a6d32b003fffffe14bd6ef396a334e80005732269b67fd003fffffe1777078c1c34e4f80005678142aa2e9003fffffe1a2acf81099ce2f8000572c88c57fbc003fffffe1ce398fb411895e8000568b3ff13b6d003fffffe1f988587e80eee3800055d2a7a49cd6003fffffe22472201dfb91aa800056600b30fbf1003fffffe24f8be9b5549bfe800055e8a7565c10003fffffe27a960101c0219c80005531747138c4003fffffe2a52f2daabecb7d8000547bcdea0a4c003fffffe2cf6d860ec6d4da800053d1d80a97ec003fffffe2f95307a581f7ad8000549987e97b4a003fffffe323a3f321cd0099800053e5373c6211003fffffe34d96fedebd044d8000533261917876003fffffe377309ed286ec3e8000528103cd0e3e003fffffe3a0718ef205883a800051e0241c1800003fffffe3c95c9607cdac20800052a6a10f2d7a003fffffe3f2b5a727bbc34a8000527841575169003fffffe41bd03f3e87712f800052ca9e70cff0003fffffe445576fd59e47708000521a428cfd9e003fffffe46e64fdc8059b9d8000516b606b4b02003fffffe4971b1b8e35ee23800050bdf13dec33003fffffe4bf7a7efbad8bc1800050121203de1c003fffffe4e783f4a545898a80004f675f8fc09d003fffffe50f37fa9821efaf80004ebe333ec257003fffffe536977e22fae36880004e1675472819003fffffe55da31ff2aa020680004e1b6e82e7dd003fffffe5848b2a48ae97d480004e4c6a838029003fffffe5abd72e5669a11380004e89575d1c74003fffffe5d2f6393f15c53f80004e80f4bd37d5003fffffe5fa5c3f6061a5b880004dd9d94df03c003fffffe6214991e1bac4b380004d341c753197003fffffe647e4051ed6e5c880004c8fc2aad881003fffffe66e2c4c69da8ef380004becc54901d5003fffffe69423125034a5cf80004c9642ce5ef8003fffffe6ba5ade41ffa6e480004c29e9941746003fffffe6e082a68f52457e80004b87d5ca8916003fffffe70646f58b78c4f880004ae7197e96d3003fffffe72bbae3af5dff4980004b9e4e4f75a6003fffffe7517a35b141ea6680004b281eecd5bc003fffffe7771d857e3863b680004a883b1d50f1003fffffe79c620374f96da7800049e9aa0a45ef003fffffe7c15739e6e35c2f8000494c6c9e6e5e003fffffe7e5fdd0d19e3392800048b078b83054003fffffe80a566cf3e3485a80004815d2e6b1a1003fffffe82e61b559699be38000477c74d11b74003fffffe852204de736eddc800046e45bb77d0a003fffffe87592d9151ca4298000464d84f28fbd003fffffe898b9f642bacfa1800045b7ea2553e7003fffffe8bb964539f98deb800045238c5b89e6003fffffe8de28665ee89be4800044906cb77889003fffffe90070f6e9917475800043fea9f7385a003fffffe92270a5254923848000436dce8ffb76003fffffe94427d2ae2d2b108000444663ef7b7b003fffffe96640cbfa8491cd800043cc7d67c70f003fffffe988308bd77225d68000433c45ea1e83003fffffe9a9cf06b7579f0c800042ad3c471da4003fffffe9cb25fc04cac5828000429a9e8ce16a003fffffe9ec50d40e76dcfd800043108dfa3b79003fffffea0dfbc4b5165eed80004281f56e19a6003fffffea2f3d15e83949f8800043621d42c530003fffffea50e61076ca7c90800042e3e061a549003fffffea725f559cd3701680004255b327cce5003fffffea938a8501e8a4b3800041c8b69a620f003fffffeab46f355cbbc3c58000415884924c58003fffffead51145e2ec99798000422fe7ce1d25003fffffeaf633ebe5452908800041a347a8ec21003fffffeb1705e601b8dd5b800041f023ba3ccb003fffffeb37d76bb1613521800042096929b062003fffffeb59027e33be7c3d8000417d4f81760b003fffffeb79c1799c3b5a1a800040f2179a3187003fffffeb9a3ac5f7b11600800040682792d25f003fffffebba6f2c19bafb0a8000407512c51027003fffffebda847705d7b0b0800040d391f2041f003fffffebfb138cc44b335680004049d8a07130003fffffec1b38be3a4c8a7480003fc15f801434003fffffec3b19bf05fdb47b80003f3a035194a6003fffffec5ab7110afa151b80003eb3e8ae92cf003fffffec7a1154e6fbfe4680003e2ea362f3c6003fffffec9928e40f64341980003daa9afad4ec003fffffecb7fe81b22d70b380003d27a9d070ff003fffffecd692a611192d2080003ca5d15777a9003fffffecf4e5dd8782d26d80003c250b859021003fffffed12f8af8cb0a55e80003c33c72a9513003fffff 16384)) (Nat.shiftLeft 0x80007d6ea3407c95003fffffca84cf98db3b2fab80007dbbe270afc9003fffffcac3953b1bdb4de380007d05c3073622003fffffcb023080c2c1335380007c39f1f0533a003fffffcb403ba20ce2c67f80007c7d2ca28c7e003fffffcb7e8d48e1ddcea380007bb6c90b9933003fffffcbbc55a90dbae2a080007bf6d4807b96003fffffcbfa6549175f72a880007c3bf63f7c0b003fffffcc38702b927cf41180007b70addf8202003fffffcc763bc2c9bc811380007ba6059c7516003fffffccb3f877600abac780007aed628fa5d6003fffffccf185794b00df9980007b04c2390d94003fffffcd2eebd4e7463a8880007a6b939aafa3003fffffcd6c3d76ff94218f80007963015bf64e003fffffcda8efb6cf68e5c3800079c5db8ece60003fffffcde5c595cc94d1c7800078e7fe8c7b59003fffffce2246a6d46093a48000790c4b2be17e003fffffce5eb22d12a39947800078de556ecc47003fffffce9b203e6184fadc800079d5cd351f01003fffffced804b8e1bc07c28000798616553494003fffffcf14e9da5f6f58278000787f8dcc5c36003fffffcf512a1d46e25bf68000777ba3143f6e003fffffcf8ce8a0a39ed523800077bc600d6b5e003fffffcfc8b0d2bae871c7800077088fe870da003fffffd0044b00ca42323a800076d1576b9ace003fffffd03f9112221d4f24800076984dda2a51003fffffd07b003c82cfda3e80007598b5cfc571003fffffd0b5cd44ea0f63fe8000749b3dd48af3003fffffd0f01b91b217305b8000739fd4086593003fffffd129ec2ebcbca7b8800072a6a6dd98e7003fffffd163402d17b27475800073348d4ace9b003fffffd19cd56a0e5ff13e800072d07012d2a3003fffffd1d622af2229be15800073b1563ff172003fffffd20ff7d6196d2bb280007375e0a4ec54003fffffd249d5e9a1ce56ee800073d90dd76462003fffffd283b1c760ac65358000731365752eaf003fffffd2bd4be3e150b3d58000721bc4ea937a003fffffd2f65a6d98c013b280007126973ec8ce003fffffd32eee5eaf45251880007032b54339ee003fffffd367082da758821580006f413d513fd0003fffffd39ea96f563e0c2180006fb71e516b75003fffffd3d67682ee21172f80006ef0101bd656003fffffd40dfcb1e8ae614580006e0169a99a29003fffffd444fe072f9e794380006d14be1d7123003fffffd47b890552bb366080006cdc39169a89003fffffd4b1d3efef248e0f80006da53f50651d003fffffd4e8a6536dc6823080006d701f197ed0003fffffd51f82062ed0cd1f80006d9de053d934003fffffd55632f24b666f3a80006d2707c5d841003fffffd58ce49b3fd406c280006c3c7f6c1fbb003fffffd5c30376c0b9bf0a80006cbb57c0a4a0003fffffd5f9546a0595a4a580006d73b7c9526e003fffffd630130985be017e80006c9a493ad1b2003fffffd66667200575361680006bc9e4eec43b003fffffd69c444f25a3db0580006c5694596868003fffffd6d27829b5d6686780006b6e1a06b309003fffffd7082faccfc585f180006ab2b800d55b003fffffd73d7bd681a3acbe80006b2f0dc387c9003fffffd773214f2d5334eb80006a491bf7a93d003fffffd7a8465397db10df80006986ba1e6d6e003fffffd7dcfebe01628b1480006a0ee4d3e9f0003fffffd81211ecc961eff38000692b7975ea1a003fffffd846a8152099d444800068499db09f1b003fffffd87acd4f4e5b192180006769e56602a7003fffffd8ae82dc16ac216c8000668c2c724da9003fffffd8e1c9829bab32348000670f22f10df9003fffffd91541606e592be7800067a31434f76e003fffffd9490c12d82b3d738000670c09136411003fffffd97ca7af9da6de628000662f7220e212003fffffd9afbff6fb134a718000663366f31a65003fffffd9e2b5bb5a403ed68000660433d42fc8003fffffda15dbbc483f1701800065b236a9c24b003fffffda4894d4d29cfa75800066321841b155003fffffda7bb5a5851d074d8000668a799ace78003fffffdaaf13ec53631f9b800065aec7cbbb2d003fffffdae1ebc0848e2c568000664c3e7dda42003fffffdb150a9bde104d5a8000658487430ef4003fffffdb47d3ca7c9c0891800064ab9c04380e003fffffdb7a2a240e3d8709800063d3f17dfdeb003fffffdbac148267b79e1d800062fe511bd7ca003fffffdbdd94346cd3a5cd8000622ab77ad6a9003fffffdc0eaa1836144bce800061587013e14e003fffffdc3f56bb5a701aa3800061dec0e2a67e003fffffdc703482ff556f328000614066c030fb003fffffdca0e6049ae5b2a58000607019e783e1003fffffdcd11e753d2885a680005fa1cb9ffc30003fffffdd00efdf280352df80005ed53848ffed003fffffdd305afe415e3e6980005e0a58832400003fffffdd5f60ac57b742ca80005d416c930d71003fffffdd8e01e3152c303180005d0bed60920c003fffffddbc65696742da2080005d59 32768))
def lastLoV_q91 : ℕ := 77371248584151184630670766
def lastHiV_q91 : ℕ := 77371248588644804576572664

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : chkLastS 1 1 22 5 72 regW39 lastLoV_q91 lastHiV_q91 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 22 5 72 regW39 loLineW_q91 hiLineW_q91 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 22 5 72 regW39 loLineW_q91 hiLineW_q91 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 22 5 72 regW39 loLineW_q91 hiLineW_q91 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 22 5 72 regW39 loLineW_q91 hiLineW_q91 = true := by decide +kernel

theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 22 5 72 regW39 loLineW_q91 hiLineW_q91 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

theorem linSpec_q91 : LinSpec 91 22 5 loLineW_q91 hiLineW_q91 lastLoV_q91 lastHiV_q91 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 91) (qMulV := 1) (cMulV := 1) (E := 22) (E0 := 5) (phi := 72)
    (regW := regW39) (loLineW := loLineW_q91) (hiLineW := hiLineW_q91) (lastLoV := lastLoV_q91) (lastHiV := lastHiV_q91)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← O08DRegisters.center_use B0 (nodeX i), hlog, O08DRegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← O08DRegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← O08DRegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok
def halfPlan : O08DHalf.Plan where
  r := 18
  d := 4
  base := fun c => (c % 12) % 6 + 6*((c/12) % 3)
  ext := fun c => (c % 12)/6 + 2*((c/12)/3)
  div := cdivRect 6 3
  carry := fun i p => (if i % 6 < p % 6 then 1 else 0)+2*(if i/6<p/6 then 1 else 0)
  rp := by decide
  dp := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfSmall : O08DHalf.SmallSpec G halfPlan where
  sz := rfl
  bl := by
    have h : ∀ x : Fin 72, halfPlan.base x < 18 := by decide +kernel
    intro x hx; exact h ⟨x,hx⟩
  dl := by
    have h : ∀ x y : Fin 18, halfPlan.div x y < 18 := by decide +kernel
    intro x hx y hy; exact h ⟨x,hx⟩ ⟨y,hy⟩
  uniq := by
    have h : ∀ i j p : Fin 18, halfPlan.div i p=halfPlan.div j p → (i:ℕ)=(j:ℕ) := by decide +kernel
    intro i hi j hj p hp;exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨p,hp⟩
  act := by
    have h : ∀ x y : Fin 72, halfPlan.div (halfPlan.base (gopRect 12 6 x y)) (halfPlan.base x)=halfPlan.base y := by decide +kernel
    intro x hx y hy;exact h ⟨x,hx⟩ ⟨y,hy⟩
  phase := by
    have h : ∀ u : Fin 4, ∀ x y : Fin 72, O08DHalf.chi u (halfPlan.carry (halfPlan.base (gopRect 12 6 x y)) (halfPlan.base x)) * O08DHalf.chi u (halfPlan.ext x) * O08DHalf.chi u (halfPlan.ext y) = O08DHalf.chi u (halfPlan.ext (gopRect 12 6 x y)) := by decide +kernel
    intro u hu x hx y hy;exact h ⟨u,hu⟩ ⟨x,hx⟩ ⟨y,hy⟩
  ortho := by
    have h : ∀ c x : Fin 72, O08DHalf.sumI (fun u => if halfPlan.base c=halfPlan.base x then O08DHalf.chi u (halfPlan.ext c)*O08DHalf.chi u (halfPlan.ext x) else 0) 4 = if (c:ℕ)=(x:ℕ) then (4:ℤ) else 0 := by decide +kernel
    intro c hc x hx;exact h ⟨c,hc⟩ ⟨x,hx⟩
theorem halfSpec : O08DHalf.Spec G halfPlan := O08DHalf.expand halfSmall
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem halfTwist : O08DHalf.Twist halfPlan where
  inv := by
    have h : ∀ i p : Fin 18, halfPlan.div i (halfPlan.div i p)=(p:ℕ) := by decide +kernel
    intro i hi p hp;exact h ⟨i,hi⟩ ⟨p,hp⟩
  sym := by
    have h : ∀ i p : Fin 18, halfPlan.carry i (halfPlan.div i p)=halfPlan.carry i p := by decide +kernel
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

end
end O08DMod91.Q91
