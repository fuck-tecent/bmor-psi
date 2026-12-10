import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankLeaves

noncomputable section

namespace M69c.Psi15

open Psi14 (linkTy linkLM linkPM LMem PM)
open scoped Classical

noncomputable def qs5_0 : ℕ := 0
noncomputable def qs5_1 : ℕ := (W11bHighBank.quickSlice Psi14.qc8 16 0 8382738)
noncomputable def qs5_2 : ℕ := (W11bHighBank.quickSlice Psi14.qc8 16 0 19109665)
noncomputable def qs5_3 : ℕ := (Psi14.catP (W11bHighBank.quickSlice Psi14.qc8 16 8382738 18180961) (W11bHighBank.quickSlice Psi14.qc9 16 0 730172) (Nat.mul 16 18180961))
noncomputable def qs5_4 : ℕ := (Psi14.catP (W11bHighBank.quickSlice Psi14.qc8 16 8382738 18180961) (W11bHighBank.quickSlice Psi14.qc9 16 0 11457099) (Nat.mul 16 18180961))
noncomputable def qs5_5 : ℕ := (W11bHighBank.quickSlice Psi14.qc9 16 730172 18911133)
noncomputable def qs5_6 : ℕ := (Psi14.catP (W11bHighBank.quickSlice Psi14.qc9 16 730172 25833527) (W11bHighBank.quickSlice Psi14.qc10 16 0 3804533) (Nat.mul 16 25833527))
noncomputable def qs5_7 : ℕ := (Psi14.catP (W11bHighBank.quickSlice Psi14.qc9 16 19641305 6922394) (W11bHighBank.quickSlice Psi14.qc10 16 0 11988739) (Nat.mul 16 6922394))
noncomputable def qs5_8 : ℕ := (Psi14.catP (W11bHighBank.quickSlice Psi14.qc9 16 19641305 6922394) (W11bHighBank.quickSlice Psi14.qc10 16 0 22715666) (Nat.mul 16 6922394))
noncomputable def qs5_9 : ℕ := (Psi14.catP (W11bHighBank.quickSlice Psi14.qc10 16 11988739 14574960) (W11bHighBank.quickSlice Psi14.qc11 16 0 11988739) (Nat.mul 16 14574960))
noncomputable def qs5_10 : ℕ := (Psi14.catP (W11bHighBank.quickSlice Psi14.qc10 16 11988739 14574960) (W11bHighBank.quickSlice Psi14.qc11 16 0 22715666) (Nat.mul 16 14574960))
noncomputable def qs5_11 : ℕ := (Psi14.catP (W11bHighBank.quickSlice Psi14.qc11 16 11988739 14574960) (W11bHighBank.quickSlice Psi14.qc12 16 0 11988739) (Nat.mul 16 14574960))
noncomputable def qs5_12 : ℕ := (Psi14.catP (W11bHighBank.quickSlice Psi14.qc11 16 11988739 14574960) (W11bHighBank.quickSlice Psi14.qc12 16 0 22715666) (Nat.mul 16 14574960))
noncomputable def qs5_13 : ℕ := (Psi14.catP (W11bHighBank.quickSlice Psi14.qc12 16 11988739 14574960) (W11bHighBank.quickSlice Psi14.qc13 16 0 22715666) (Nat.mul 16 14574960))
theorem qs5_0_eq : qs5_0 = Psi14.slQ 212509592 0 := (Psi14.sq_zero 212509592).symm
theorem qs5_1_eq : qs5_1 = Psi14.slQ 212509592 8382738 := (Psi14.sq_sub (a := 0) (t' := 212509592) 8382738 Psi14.qc8_eq (by decide))
theorem qs5_2_eq : qs5_2 = Psi14.slQ 212509592 19109665 := (Psi14.sq_sub (a := 0) (t' := 212509592) 19109665 Psi14.qc8_eq (by decide))
theorem qs5_3_eq : qs5_3 = Psi14.slQ 220892330 18911133 := (Psi14.sq_cat (s := Nat.mul 16 18180961) 18911133 (Psi14.sq_sub (a := 8382738) (t' := 220892330) 18180961 Psi14.qc8_eq (by decide)) (Psi14.sq_sub (a := 0) (t' := 239073291) 730172 Psi14.qc9_eq (by decide)) (by decide))
theorem qs5_4_eq : qs5_4 = Psi14.slQ 220892330 29638060 := (Psi14.sq_cat (s := Nat.mul 16 18180961) 29638060 (Psi14.sq_sub (a := 8382738) (t' := 220892330) 18180961 Psi14.qc8_eq (by decide)) (Psi14.sq_sub (a := 0) (t' := 239073291) 11457099 Psi14.qc9_eq (by decide)) (by decide))
theorem qs5_5_eq : qs5_5 = Psi14.slQ 239803463 18911133 := (Psi14.sq_sub (a := 730172) (t' := 239803463) 18911133 Psi14.qc9_eq (by decide))
theorem qs5_6_eq : qs5_6 = Psi14.slQ 239803463 29638060 := (Psi14.sq_cat (s := Nat.mul 16 25833527) 29638060 (Psi14.sq_sub (a := 730172) (t' := 239803463) 25833527 Psi14.qc9_eq (by decide)) (Psi14.sq_sub (a := 0) (t' := 265636990) 3804533 Psi14.qc10_eq (by decide)) (by decide))
theorem qs5_7_eq : qs5_7 = Psi14.slQ 258714596 18911133 := (Psi14.sq_cat (s := Nat.mul 16 6922394) 18911133 (Psi14.sq_sub (a := 19641305) (t' := 258714596) 6922394 Psi14.qc9_eq (by decide)) (Psi14.sq_sub (a := 0) (t' := 265636990) 11988739 Psi14.qc10_eq (by decide)) (by decide))
theorem qs5_8_eq : qs5_8 = Psi14.slQ 258714596 29638060 := (Psi14.sq_cat (s := Nat.mul 16 6922394) 29638060 (Psi14.sq_sub (a := 19641305) (t' := 258714596) 6922394 Psi14.qc9_eq (by decide)) (Psi14.sq_sub (a := 0) (t' := 265636990) 22715666 Psi14.qc10_eq (by decide)) (by decide))
theorem qs5_9_eq : qs5_9 = Psi14.slQ 277625729 26563699 := (Psi14.sq_cat (s := Nat.mul 16 14574960) 26563699 (Psi14.sq_sub (a := 11988739) (t' := 277625729) 14574960 Psi14.qc10_eq (by decide)) (Psi14.sq_sub (a := 0) (t' := 292200689) 11988739 Psi14.qc11_eq (by decide)) (by decide))
theorem qs5_10_eq : qs5_10 = Psi14.slQ 277625729 37290626 := (Psi14.sq_cat (s := Nat.mul 16 14574960) 37290626 (Psi14.sq_sub (a := 11988739) (t' := 277625729) 14574960 Psi14.qc10_eq (by decide)) (Psi14.sq_sub (a := 0) (t' := 292200689) 22715666 Psi14.qc11_eq (by decide)) (by decide))
theorem qs5_11_eq : qs5_11 = Psi14.slQ 304189428 26563699 := (Psi14.sq_cat (s := Nat.mul 16 14574960) 26563699 (Psi14.sq_sub (a := 11988739) (t' := 304189428) 14574960 Psi14.qc11_eq (by decide)) (Psi14.sq_sub (a := 0) (t' := 318764388) 11988739 Psi14.qc12_eq (by decide)) (by decide))
theorem qs5_12_eq : qs5_12 = Psi14.slQ 304189428 37290626 := (Psi14.sq_cat (s := Nat.mul 16 14574960) 37290626 (Psi14.sq_sub (a := 11988739) (t' := 304189428) 14574960 Psi14.qc11_eq (by decide)) (Psi14.sq_sub (a := 0) (t' := 318764388) 22715666 Psi14.qc12_eq (by decide)) (by decide))
theorem qs5_13_eq : qs5_13 = Psi14.slQ 330753127 37290626 := (Psi14.sq_cat (s := Nat.mul 16 14574960) 37290626 (Psi14.sq_sub (a := 11988739) (t' := 330753127) 14574960 Psi14.qc12_eq (by decide)) (Psi14.sq_sub (a := 0) (t' := 345328087) 22715666 Psi14.qc13_eq (by decide)) (by decide))

noncomputable def slQT5 : List (ℕ × ℕ × ℕ) := [(212509592, 0, qs5_0), (212509592, 8382738, qs5_1), (212509592, 19109665, qs5_2), (220892330, 18911133, qs5_3), (220892330, 29638060, qs5_4), (239803463, 18911133, qs5_5), (239803463, 29638060, qs5_6), (258714596, 18911133, qs5_7), (258714596, 29638060, qs5_8), (277625729, 26563699, qs5_9), (277625729, 37290626, qs5_10), (304189428, 26563699, qs5_11), (304189428, 37290626, qs5_12), (330753127, 37290626, qs5_13)]
noncomputable def slQV5 (t len : ℕ) : ℕ := Psi14.lk2 slQT5 t len (Psi14.slQ t len)

theorem slQV5_eq : slQV5 = Psi14.slQ :=
  funext fun t => funext fun len => Psi14.lk2_eq Psi14.slQ slQT5 (Psi14.tab2_cons qs5_0_eq (Psi14.tab2_cons qs5_1_eq (Psi14.tab2_cons qs5_2_eq (Psi14.tab2_cons qs5_3_eq (Psi14.tab2_cons qs5_4_eq (Psi14.tab2_cons qs5_5_eq (Psi14.tab2_cons qs5_6_eq (Psi14.tab2_cons qs5_7_eq (Psi14.tab2_cons qs5_8_eq (Psi14.tab2_cons qs5_9_eq (Psi14.tab2_cons qs5_10_eq (Psi14.tab2_cons qs5_11_eq (Psi14.tab2_cons qs5_12_eq (Psi14.tab2_cons qs5_13_eq (Psi14.tab2_nil Psi14.slQ))))))))))))))) t len

noncomputable def chunkOut3 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) : List ℕ := [Psi14.secSum [v0, v1, v2] (Psi14.secOff 0) (secLen5 0), Psi14.secSum [v0, v1, v2] (Psi14.secOff 1) (secLen5 1), Psi14.secSum [v0, v1, v2] (Psi14.secOff 2) (secLen5 2), Psi14.secSum [v0, v1, v2] (Psi14.secOff 3) (secLen5 3), Psi14.secSum [v0, v1, v2] (Psi14.secOff 4) (secLen5 4), Psi14.secSum [v0, v1, v2] (Psi14.secOff 5) (secLen5 5), Nat.shiftRight v0 (Nat.mul 16 WN), Nat.shiftRight v1 (Nat.mul 16 WN), Nat.shiftRight v2 (Nat.mul 16 WN)]
theorem chunkOut3_getD_0 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) : (chunkOut3 v0 v1 v2).getD 0 0 = Psi14.secSum [v0, v1, v2] (Psi14.secOff 0) (secLen5 0) := (Psi14.getD_at0 _ _)
theorem chunkOut3_getD_1 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) : (chunkOut3 v0 v1 v2).getD 1 0 = Psi14.secSum [v0, v1, v2] (Psi14.secOff 1) (secLen5 1) := (Psi14.getD_at1 _ _ _)
theorem chunkOut3_getD_2 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) : (chunkOut3 v0 v1 v2).getD 2 0 = Psi14.secSum [v0, v1, v2] (Psi14.secOff 2) (secLen5 2) := (Psi14.getD_at2 _ _ _ _)
theorem chunkOut3_getD_3 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) : (chunkOut3 v0 v1 v2).getD 3 0 = Psi14.secSum [v0, v1, v2] (Psi14.secOff 3) (secLen5 3) := (Psi14.getD_at3 _ _ _ _ _)
theorem chunkOut3_getD_4 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) : (chunkOut3 v0 v1 v2).getD 4 0 = Psi14.secSum [v0, v1, v2] (Psi14.secOff 4) (secLen5 4) := (Psi14.getD_at4 _ _ _ _ _ _)
theorem chunkOut3_getD_5 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) : (chunkOut3 v0 v1 v2).getD 5 0 = Psi14.secSum [v0, v1, v2] (Psi14.secOff 5) (secLen5 5) := (Psi14.getD_at5 _ _ _ _ _ _ _)
theorem chunkOut3_getD_6 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) : (chunkOut3 v0 v1 v2).getD 6 0 = Nat.shiftRight v0 (Nat.mul 16 WN) := (Psi14.getD_at6 _ _ _ _ _ _ _ _)
theorem chunkOut3_getD_7 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) : (chunkOut3 v0 v1 v2).getD 7 0 = Nat.shiftRight v1 (Nat.mul 16 WN) := (Psi14.getD_at7 _ _ _ _ _ _ _ _ _)
theorem chunkOut3_getD_8 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) : (chunkOut3 v0 v1 v2).getD 8 0 = Nat.shiftRight v2 (Nat.mul 16 WN) := (Psi14.getD_at8 _ _ _ _ _ _ _ _ _ _)

noncomputable def chunkOut4 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : List ℕ := [Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 0) (secLen5 0), Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 1) (secLen5 1), Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 2) (secLen5 2), Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 3) (secLen5 3), Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 4) (secLen5 4), Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 5) (secLen5 5), Nat.shiftRight v0 (Nat.mul 16 WN), Nat.shiftRight v1 (Nat.mul 16 WN), Nat.shiftRight v2 (Nat.mul 16 WN), Nat.shiftRight v3 (Nat.mul 16 WN)]
theorem chunkOut4_getD_0 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : (chunkOut4 v0 v1 v2 v3).getD 0 0 = Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 0) (secLen5 0) := (Psi14.getD_at0 _ _)
theorem chunkOut4_getD_1 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : (chunkOut4 v0 v1 v2 v3).getD 1 0 = Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 1) (secLen5 1) := (Psi14.getD_at1 _ _ _)
theorem chunkOut4_getD_2 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : (chunkOut4 v0 v1 v2 v3).getD 2 0 = Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 2) (secLen5 2) := (Psi14.getD_at2 _ _ _ _)
theorem chunkOut4_getD_3 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : (chunkOut4 v0 v1 v2 v3).getD 3 0 = Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 3) (secLen5 3) := (Psi14.getD_at3 _ _ _ _ _)
theorem chunkOut4_getD_4 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : (chunkOut4 v0 v1 v2 v3).getD 4 0 = Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 4) (secLen5 4) := (Psi14.getD_at4 _ _ _ _ _ _)
theorem chunkOut4_getD_5 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : (chunkOut4 v0 v1 v2 v3).getD 5 0 = Psi14.secSum [v0, v1, v2, v3] (Psi14.secOff 5) (secLen5 5) := (Psi14.getD_at5 _ _ _ _ _ _ _)
theorem chunkOut4_getD_6 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : (chunkOut4 v0 v1 v2 v3).getD 6 0 = Nat.shiftRight v0 (Nat.mul 16 WN) := (Psi14.getD_at6 _ _ _ _ _ _ _ _)
theorem chunkOut4_getD_7 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : (chunkOut4 v0 v1 v2 v3).getD 7 0 = Nat.shiftRight v1 (Nat.mul 16 WN) := (Psi14.getD_at7 _ _ _ _ _ _ _ _ _)
theorem chunkOut4_getD_8 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : (chunkOut4 v0 v1 v2 v3).getD 8 0 = Nat.shiftRight v2 (Nat.mul 16 WN) := (Psi14.getD_at8 _ _ _ _ _ _ _ _ _ _)
theorem chunkOut4_getD_9 (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) : (chunkOut4 v0 v1 v2 v3).getD 9 0 = Nat.shiftRight v3 (Nat.mul 16 WN) := (Psi14.getD_at9 _ _ _ _ _ _ _ _ _ _ _)

end M69c.Psi15
