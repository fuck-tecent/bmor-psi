import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.StageProof
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Second
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Run10
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Run11
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Run12
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Run13
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Run20
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Run21
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Run22
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Run23

namespace TF
open LR

private def Good (v : Fin 11 → ZMod 401) (L : List (ℕ × ℕ)) : Prop :=
  ∀ s : Fin 11 → ZMod 401, s 6 = 0 → ((s 8).val,(s 10).val) ∈ L → 51 ≤ score v Q s

private lemma joinGood {v : Fin 11 → ZMod 401} {A B : List (ℕ × ℕ)}
    (ha : Good v A) (hb : Good v B) : Good v (A ++ B) := by
  intro s hs h
  rcases List.mem_append.mp h with h|h
  · exact ha s hs h
  · exact hb s hs h

private lemma both {w y l b : ℕ} {v : Fin 11 → ZMod 401}
    {L : List (ℕ × ℕ)} (hk : taFlags w y l b + lowBits l b L = taOnes (401*b))
    (hv : (v = v₁ ∧ w = 71 ∧ y = 234) ∨ (v = v₂ ∧ w = 150 ∧ y = 101))
    (hl : Good v L)
    (hb : l+b ≤ 401) (hc : L.length < 1023)
    (s : Fin 11 → ZMod 401) (hs : s 6 = 0) (he : score v J s ≤ 50)
    (hr : l ≤ (s 8).val ∧ (s 8).val < l+b) : 51 ≤ score v Q s := by
  rcases stage L hb hc hk hv s hs hr with h|h
  · omega
  · exact hl s hs h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem four1 : ∀ s : Fin 11 → ZMod 401, s 6 = 0 → score v₁ J s ≤ 50 → 51 ≤ score v₁ Q s := by
  intro s hs he
  have hv : (v₁ = v₁ ∧ 71 = 71 ∧ 234 = 234) ∨ (v₁ = v₂ ∧ 71 = 150 ∧ 234 = 101) :=
    Or.inl ⟨rfl,rfl,rfl⟩
  have bound := (s 8).val_lt
  by_cases h0 : (s 8).val < 26
  · exact both first_p1_0 hv (second (L := L1_0_0) four_L1_0_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h1 : (s 8).val < 52
  · exact both first_p1_1 hv (joinGood (A := L1_1_0) (B := L1_1_26) (second (L := L1_1_0) four_L1_1_0 hv) (second (L := L1_1_26) four_L1_1_26 hv)) (by decide) (by decide) s hs he (by omega)
  by_cases h2 : (s 8).val < 78
  · exact both first_p1_2 hv (joinGood (A := L1_2_0) (B := L1_2_26) (second (L := L1_2_0) four_L1_2_0 hv) (second (L := L1_2_26) four_L1_2_26 hv)) (by decide) (by decide) s hs he (by omega)
  by_cases h3 : (s 8).val < 104
  · exact both first_p1_3 hv (second (L := L1_3_0) four_L1_3_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h4 : (s 8).val < 130
  · exact both first_p1_4 hv (second (L := L1_4_0) four_L1_4_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h5 : (s 8).val < 156
  · exact both first_p1_5 hv (second (L := L1_5_0) four_L1_5_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h6 : (s 8).val < 182
  · exact both first_p1_6 hv (second (L := L1_6_0) four_L1_6_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h7 : (s 8).val < 208
  · exact both first_p1_7 hv (second (L := L1_7_0) four_L1_7_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h8 : (s 8).val < 234
  · exact both first_p1_8 hv (second (L := L1_8_0) four_L1_8_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h9 : (s 8).val < 260
  · exact both first_p1_9 hv (second (L := L1_9_0) four_L1_9_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h10 : (s 8).val < 286
  · exact both first_p1_10 hv (second (L := L1_10_0) four_L1_10_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h11 : (s 8).val < 312
  · exact both first_p1_11 hv (second (L := L1_11_0) four_L1_11_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h12 : (s 8).val < 338
  · exact both first_p1_12 hv (second (L := L1_12_0) four_L1_12_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h13 : (s 8).val < 364
  · exact both first_p1_13 hv (second (L := L1_13_0) four_L1_13_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h14 : (s 8).val < 390
  · exact both first_p1_14 hv (second (L := L1_14_0) four_L1_14_0 hv) (by decide) (by decide) s hs he (by omega)
  exact both first_p1_15 hv (second (L := L1_15_0) four_L1_15_0 hv) (by decide) (by decide) s hs he (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem four2 : ∀ s : Fin 11 → ZMod 401, s 6 = 0 → score v₂ J s ≤ 50 → 51 ≤ score v₂ Q s := by
  intro s hs he
  have hv : (v₂ = v₁ ∧ 150 = 71 ∧ 101 = 234) ∨ (v₂ = v₂ ∧ 150 = 150 ∧ 101 = 101) :=
    Or.inr ⟨rfl,rfl,rfl⟩
  have bound := (s 8).val_lt
  by_cases h0 : (s 8).val < 26
  · exact both first_p2_0 hv (joinGood (A := L2_0_0) (B := L2_0_26 ++ L2_0_52 ++ L2_0_78) (second (L := L2_0_0) four_L2_0_0 hv) (joinGood (A := L2_0_26) (B := L2_0_52 ++ L2_0_78) (second (L := L2_0_26) four_L2_0_26 hv) (joinGood (A := L2_0_52) (B := L2_0_78) (second (L := L2_0_52) four_L2_0_52 hv) (second (L := L2_0_78) four_L2_0_78 hv)))) (by decide) (by decide) s hs he (by omega)
  by_cases h1 : (s 8).val < 52
  · exact both first_p2_1 hv (second (L := L2_1_0) four_L2_1_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h2 : (s 8).val < 78
  · exact both first_p2_2 hv (joinGood (A := L2_2_0) (B := L2_2_26 ++ L2_2_52) (second (L := L2_2_0) four_L2_2_0 hv) (joinGood (A := L2_2_26) (B := L2_2_52) (second (L := L2_2_26) four_L2_2_26 hv) (second (L := L2_2_52) four_L2_2_52 hv))) (by decide) (by decide) s hs he (by omega)
  by_cases h3 : (s 8).val < 104
  · exact both first_p2_3 hv (second (L := L2_3_0) four_L2_3_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h4 : (s 8).val < 130
  · exact both first_p2_4 hv (joinGood (A := L2_4_0) (B := L2_4_26 ++ L2_4_52 ++ L2_4_78) (second (L := L2_4_0) four_L2_4_0 hv) (joinGood (A := L2_4_26) (B := L2_4_52 ++ L2_4_78) (second (L := L2_4_26) four_L2_4_26 hv) (joinGood (A := L2_4_52) (B := L2_4_78) (second (L := L2_4_52) four_L2_4_52 hv) (second (L := L2_4_78) four_L2_4_78 hv)))) (by decide) (by decide) s hs he (by omega)
  by_cases h5 : (s 8).val < 156
  · exact both first_p2_5 hv (joinGood (A := L2_5_0) (B := L2_5_26) (second (L := L2_5_0) four_L2_5_0 hv) (second (L := L2_5_26) four_L2_5_26 hv)) (by decide) (by decide) s hs he (by omega)
  by_cases h6 : (s 8).val < 182
  · exact both first_p2_6 hv (joinGood (A := L2_6_0) (B := L2_6_26) (second (L := L2_6_0) four_L2_6_0 hv) (second (L := L2_6_26) four_L2_6_26 hv)) (by decide) (by decide) s hs he (by omega)
  by_cases h7 : (s 8).val < 208
  · exact both first_p2_7 hv (joinGood (A := L2_7_0) (B := L2_7_26) (second (L := L2_7_0) four_L2_7_0 hv) (second (L := L2_7_26) four_L2_7_26 hv)) (by decide) (by decide) s hs he (by omega)
  by_cases h8 : (s 8).val < 234
  · exact both first_p2_8 hv (joinGood (A := L2_8_0) (B := L2_8_26 ++ L2_8_52) (second (L := L2_8_0) four_L2_8_0 hv) (joinGood (A := L2_8_26) (B := L2_8_52) (second (L := L2_8_26) four_L2_8_26 hv) (second (L := L2_8_52) four_L2_8_52 hv))) (by decide) (by decide) s hs he (by omega)
  by_cases h9 : (s 8).val < 260
  · exact both first_p2_9 hv (joinGood (A := L2_9_0) (B := L2_9_26 ++ L2_9_52) (second (L := L2_9_0) four_L2_9_0 hv) (joinGood (A := L2_9_26) (B := L2_9_52) (second (L := L2_9_26) four_L2_9_26 hv) (second (L := L2_9_52) four_L2_9_52 hv))) (by decide) (by decide) s hs he (by omega)
  by_cases h10 : (s 8).val < 286
  · exact both first_p2_10 hv (joinGood (A := L2_10_0) (B := L2_10_26 ++ L2_10_52) (second (L := L2_10_0) four_L2_10_0 hv) (joinGood (A := L2_10_26) (B := L2_10_52) (second (L := L2_10_26) four_L2_10_26 hv) (second (L := L2_10_52) four_L2_10_52 hv))) (by decide) (by decide) s hs he (by omega)
  by_cases h11 : (s 8).val < 312
  · exact both first_p2_11 hv (joinGood (A := L2_11_0) (B := L2_11_26 ++ L2_11_52) (second (L := L2_11_0) four_L2_11_0 hv) (joinGood (A := L2_11_26) (B := L2_11_52) (second (L := L2_11_26) four_L2_11_26 hv) (second (L := L2_11_52) four_L2_11_52 hv))) (by decide) (by decide) s hs he (by omega)
  by_cases h12 : (s 8).val < 338
  · exact both first_p2_12 hv (second (L := L2_12_0) four_L2_12_0 hv) (by decide) (by decide) s hs he (by omega)
  by_cases h13 : (s 8).val < 364
  · exact both first_p2_13 hv (joinGood (A := L2_13_0) (B := L2_13_26 ++ L2_13_52) (second (L := L2_13_0) four_L2_13_0 hv) (joinGood (A := L2_13_26) (B := L2_13_52) (second (L := L2_13_26) four_L2_13_26 hv) (second (L := L2_13_52) four_L2_13_52 hv))) (by decide) (by decide) s hs he (by omega)
  by_cases h14 : (s 8).val < 390
  · exact both first_p2_14 hv (second (L := L2_14_0) four_L2_14_0 hv) (by decide) (by decide) s hs he (by omega)
  exact both first_p2_15 hv (joinGood (A := L2_15_0) (B := L2_15_26) (second (L := L2_15_0) four_L2_15_0 hv) (second (L := L2_15_26) four_L2_15_26 hv)) (by decide) (by decide) s hs he (by omega)

end TF
