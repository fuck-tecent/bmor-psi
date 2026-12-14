import Conjectures.Vizing.ThirteenVertexFourAllPartners.Weighted5Defs

section

open Finset

namespace Vizing13


noncomputable section

private def kMatch5 (k1 k2 k3 k4 k5 m : ℕ) : ℕ :=
  match m with | 1 => k1 | 3 => k2 | 7 => k3 | 15 => k4 | 31 => k5 | _ => 0

private def term5 (k1 k2 k3 k4 k5 : ℕ) (nr a : ℕ → ℕ) (cs : List ℕ) (B C : ℕ) : ℕ :=
  let u := B ||| C
  let ks := if u == 1 || u == 3 || u == 7 || u == 15 || u == 31 then [kMatch5 k1 k2 k3 k4 k5 u] else []
  let ds := (cs.filter fun D => maskImprove5 B C D).map a
  match ks ++ ds with
  | [] => nr B
  | xs => w5O (nr B) (orList id xs)

private def pushes5_ref (k1 k2 k3 k4 k5 : ℕ) (nr a : ℕ → ℕ) (cs : List ℕ) (C : ℕ) : ℕ :=
  andList (fun B => term5 k1 k2 k3 k4 k5 nr a cs B C) (List.range 31)

private theorem pushes5_ref_bit {h k1 k2 k3 k4 k5 : ℕ} {nr a : ℕ → ℕ} {cs : List ℕ} {C B : ℕ}
    (hB : B < 31)
    (hp : (pushes5_ref k1 k2 k3 k4 k5 nr a cs C).testBit h = true)
    (hnr : (nr B).testBit h ≠ true) :
    (kMatch5 k1 k2 k3 k4 k5 (B ||| C)).testBit h = true ∨
    ∃ D ∈ cs, maskImprove5 B C D = true ∧ (a D).testBit h = true := by
  have ht := andList_bit (by decide : List.range 31 ≠ []) hp B (List.mem_range.mpr hB)
  unfold term5 at ht
  dsimp only at ht
  set ks := if (B ||| C) == 1 || (B ||| C) == 3 || (B ||| C) == 7 || (B ||| C) == 15 || (B ||| C) == 31
    then [kMatch5 k1 k2 k3 k4 k5 (B ||| C)] else []
  set ds := (cs.filter fun D => maskImprove5 B C D).map a
  cases hxs : ks ++ ds with
  | nil =>
    rw [hxs] at ht
    exact absurd ht hnr
  | cons x rest =>
    rw [hxs] at ht
    have h1 := (natLor_bit.mp ht).resolve_left hnr
    obtain ⟨v, hv_mem, hv_bit⟩ := orList_bit h1
    rw [← hxs, List.mem_append] at hv_mem
    rcases hv_mem with hvk | hvd
    · left
      by_cases hu : ((B ||| C) == 1 || (B ||| C) == 3 || (B ||| C) == 7 || (B ||| C) == 15 || (B ||| C) == 31) = true
      · simp only [ks, hu, ite_true, List.mem_singleton] at hvk
        subst hvk; exact hv_bit
      · simp only [ks, hu, Bool.false_eq_true, ite_false, List.not_mem_nil] at hvk
    · right
      simp only [ds, List.mem_map, List.mem_filter] at hvd
      obtain ⟨D, ⟨hD_in, hD_imp⟩, rfl⟩ := hvd
      exact ⟨D, hD_in, hD_imp, hv_bit⟩

private theorem xor_full_bit5 {full x h : ℕ} (hf : full.testBit h = true) :
    (w5X full x).testBit h = true ↔ x.testBit h ≠ true := by
  simp only [w5X, natXor_tb, hf]
  cases x.testBit h <;> simp

private theorem pushes5_r1_bit {h k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a1 a2 a4 a8 a16 C B : ℕ}
    (hC : C ∈ [1, 2, 4, 8, 16]) (hB : B < 31)
    (hp : (pushes5_r1 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a1 a2 a4 a8 a16 C).testBit h = true)
    (hnr : (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0).testBit h ≠ true) :
    (kMatch5 k1 k2 k3 k4 k5 (B ||| C)).testBit h = true ∨
    ∃ D ∈ [1, 2, 4, 8, 16], maskImprove5 B C D = true ∧ (match D with | 1 => a1 | 2 => a2 | 4 => a4 | 8 => a8 | 16 => a16 | _ => 0).testBit h = true := by
  let nrF : ℕ → ℕ := fun b => match b with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0
  let aF : ℕ → ℕ := fun d => match d with | 1 => a1 | 2 => a2 | 4 => a4 | 8 => a8 | 16 => a16 | _ => 0
  have heq : pushes5_r1 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a1 a2 a4 a8 a16 C = pushes5_ref k1 k2 k3 k4 k5 nrF aF [1, 2, 4, 8, 16] C := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [heq] at hp
  exact pushes5_ref_bit hB hp hnr

private theorem pass5_ok_r1 {fullT h k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a1 a2 a4 a8 a16 : ℕ}
    (hf : fullT.testBit h = true)
    (hp : (pass5_r1 fullT k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a1 a2 a4 a8 a16).testBit h = true) :
    ∃ U : Finset ℕ, U.Nonempty ∧
      (∀ C ∈ U, C ∈ [1, 2, 4, 8, 16] ∧ (match C with | 1 => a1 | 2 => a2 | 4 => a4 | 8 => a8 | 16 => a16 | _ => 0).testBit h = true) ∧
      (∀ C ∈ U, ∀ B < 31,
        (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0).testBit h ≠ true →
        (kMatch5 k1 k2 k3 k4 k5 (B ||| C)).testBit h = true ∨
        ∃ D ∈ U, maskImprove5 B C D = true) := by
  unfold pass5_r1 at hp
  dsimp only at hp
  set u1 := w5L a1 (pushes5_r1 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a1 a2 a4 a8 a16 1)
  set u2 := w5L a2 (pushes5_r1 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a1 a2 a4 a8 a16 2)
  set u4 := w5L a4 (pushes5_r1 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a1 a2 a4 a8 a16 4)
  set u8 := w5L a8 (pushes5_r1 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a1 a2 a4 a8 a16 8)
  set u16 := w5L a16 (pushes5_r1 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a1 a2 a4 a8 a16 16)
  rcases (by simpa only [w5L, natLand_bit] using hp) with ⟨hne, h1, h2, h4, h8, h16⟩
  let uVal : ℕ → ℕ | 1 => u1 | 2 => u2 | 4 => u4 | 8 => u8 | 16 => u16 | _ => 0
  let U : Finset ℕ := ([1, 2, 4, 8, 16].toFinset).filter fun C => (uVal C).testBit h = true
  have hmemU : ∀ C, C ∈ U ↔ C ∈ [1, 2, 4, 8, 16] ∧ (uVal C).testBit h = true := fun C => by simp [U]
  refine ⟨U, ?_, ?_, ?_⟩
  · rcases (by simpa only [w5O, natLor_bit] using hne) with hu | hu | hu | hu | hu
    · exact ⟨1, (hmemU 1).mpr ⟨by decide, hu⟩⟩
    · exact ⟨2, (hmemU 2).mpr ⟨by decide, hu⟩⟩
    · exact ⟨4, (hmemU 4).mpr ⟨by decide, hu⟩⟩
    · exact ⟨8, (hmemU 8).mpr ⟨by decide, hu⟩⟩
    · exact ⟨16, (hmemU 16).mpr ⟨by decide, hu⟩⟩
  · intro C hC
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    refine ⟨hCin, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
    rcases hCin with rfl | rfl | rfl | rfl | rfl <;> exact (natLand_bit.mp huC).1
  · intro C hC B hB hnr
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    have hpush : (pushes5_r1 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 u1 u2 u4 u8 u16 C).testBit h = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
      rcases hCin with rfl | rfl | rfl | rfl | rfl
      · exact (natLor_bit.mp h1).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h2).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h4).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h8).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h16).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
    rcases pushes5_r1_bit hCin hB hpush hnr with hfull | ⟨D, hDin, himp, huD⟩
    · exact Or.inl hfull
    · exact Or.inr ⟨D, (hmemU D).mpr ⟨hDin, huD⟩, himp⟩
private theorem pushes5_r2_bit {h k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 C B : ℕ}
    (hC : C ∈ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]) (hB : B < 31)
    (hp : (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 C).testBit h = true)
    (hnr : (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0).testBit h ≠ true) :
    (kMatch5 k1 k2 k3 k4 k5 (B ||| C)).testBit h = true ∨
    ∃ D ∈ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24], maskImprove5 B C D = true ∧ (match D with | 3 => a3 | 5 => a5 | 6 => a6 | 9 => a9 | 10 => a10 | 12 => a12 | 17 => a17 | 18 => a18 | 20 => a20 | 24 => a24 | _ => 0).testBit h = true := by
  let nrF : ℕ → ℕ := fun b => match b with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0
  let aF : ℕ → ℕ := fun d => match d with | 3 => a3 | 5 => a5 | 6 => a6 | 9 => a9 | 10 => a10 | 12 => a12 | 17 => a17 | 18 => a18 | 20 => a20 | 24 => a24 | _ => 0
  have heq : pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 C = pushes5_ref k1 k2 k3 k4 k5 nrF aF [3, 5, 6, 9, 10, 12, 17, 18, 20, 24] C := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [heq] at hp
  exact pushes5_ref_bit hB hp hnr

private theorem pass5_ok_r2 {fullT h k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 : ℕ}
    (hf : fullT.testBit h = true)
    (hp : (pass5_r2 fullT k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24).testBit h = true) :
    ∃ U : Finset ℕ, U.Nonempty ∧
      (∀ C ∈ U, C ∈ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24] ∧ (match C with | 3 => a3 | 5 => a5 | 6 => a6 | 9 => a9 | 10 => a10 | 12 => a12 | 17 => a17 | 18 => a18 | 20 => a20 | 24 => a24 | _ => 0).testBit h = true) ∧
      (∀ C ∈ U, ∀ B < 31,
        (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0).testBit h ≠ true →
        (kMatch5 k1 k2 k3 k4 k5 (B ||| C)).testBit h = true ∨
        ∃ D ∈ U, maskImprove5 B C D = true) := by
  unfold pass5_r2 at hp
  dsimp only at hp
  set u3 := w5L a3 (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 3)
  set u5 := w5L a5 (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 5)
  set u6 := w5L a6 (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 6)
  set u9 := w5L a9 (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 9)
  set u10 := w5L a10 (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 10)
  set u12 := w5L a12 (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 12)
  set u17 := w5L a17 (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 17)
  set u18 := w5L a18 (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 18)
  set u20 := w5L a20 (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 20)
  set u24 := w5L a24 (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a3 a5 a6 a9 a10 a12 a17 a18 a20 a24 24)
  rcases (by simpa only [w5L, natLand_bit] using hp) with ⟨hne, h3, h5, h6, h9, h10, h12, h17, h18, h20, h24⟩
  let uVal : ℕ → ℕ | 3 => u3 | 5 => u5 | 6 => u6 | 9 => u9 | 10 => u10 | 12 => u12 | 17 => u17 | 18 => u18 | 20 => u20 | 24 => u24 | _ => 0
  let U : Finset ℕ := ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24].toFinset).filter fun C => (uVal C).testBit h = true
  have hmemU : ∀ C, C ∈ U ↔ C ∈ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24] ∧ (uVal C).testBit h = true := fun C => by simp [U]
  refine ⟨U, ?_, ?_, ?_⟩
  · rcases (by simpa only [w5O, natLor_bit] using hne) with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu
    · exact ⟨3, (hmemU 3).mpr ⟨by decide, hu⟩⟩
    · exact ⟨5, (hmemU 5).mpr ⟨by decide, hu⟩⟩
    · exact ⟨6, (hmemU 6).mpr ⟨by decide, hu⟩⟩
    · exact ⟨9, (hmemU 9).mpr ⟨by decide, hu⟩⟩
    · exact ⟨10, (hmemU 10).mpr ⟨by decide, hu⟩⟩
    · exact ⟨12, (hmemU 12).mpr ⟨by decide, hu⟩⟩
    · exact ⟨17, (hmemU 17).mpr ⟨by decide, hu⟩⟩
    · exact ⟨18, (hmemU 18).mpr ⟨by decide, hu⟩⟩
    · exact ⟨20, (hmemU 20).mpr ⟨by decide, hu⟩⟩
    · exact ⟨24, (hmemU 24).mpr ⟨by decide, hu⟩⟩
  · intro C hC
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    refine ⟨hCin, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
    rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (natLand_bit.mp huC).1
  · intro C hC B hB hnr
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    have hpush : (pushes5_r2 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 u3 u5 u6 u9 u10 u12 u17 u18 u20 u24 C).testBit h = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
      rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (natLor_bit.mp h3).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h5).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h6).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h9).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h10).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h12).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h17).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h18).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h20).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h24).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
    rcases pushes5_r2_bit hCin hB hpush hnr with hfull | ⟨D, hDin, himp, huD⟩
    · exact Or.inl hfull
    · exact Or.inr ⟨D, (hmemU D).mpr ⟨hDin, huD⟩, himp⟩
private theorem pushes5_r3_bit {h k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 C B : ℕ}
    (hC : C ∈ [7, 11, 13, 14, 19, 21, 22, 25, 26, 28]) (hB : B < 31)
    (hp : (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 C).testBit h = true)
    (hnr : (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0).testBit h ≠ true) :
    (kMatch5 k1 k2 k3 k4 k5 (B ||| C)).testBit h = true ∨
    ∃ D ∈ [7, 11, 13, 14, 19, 21, 22, 25, 26, 28], maskImprove5 B C D = true ∧ (match D with | 7 => a7 | 11 => a11 | 13 => a13 | 14 => a14 | 19 => a19 | 21 => a21 | 22 => a22 | 25 => a25 | 26 => a26 | 28 => a28 | _ => 0).testBit h = true := by
  let nrF : ℕ → ℕ := fun b => match b with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0
  let aF : ℕ → ℕ := fun d => match d with | 7 => a7 | 11 => a11 | 13 => a13 | 14 => a14 | 19 => a19 | 21 => a21 | 22 => a22 | 25 => a25 | 26 => a26 | 28 => a28 | _ => 0
  have heq : pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 C = pushes5_ref k1 k2 k3 k4 k5 nrF aF [7, 11, 13, 14, 19, 21, 22, 25, 26, 28] C := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [heq] at hp
  exact pushes5_ref_bit hB hp hnr

private theorem pass5_ok_r3 {fullT h k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 : ℕ}
    (hf : fullT.testBit h = true)
    (hp : (pass5_r3 fullT k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28).testBit h = true) :
    ∃ U : Finset ℕ, U.Nonempty ∧
      (∀ C ∈ U, C ∈ [7, 11, 13, 14, 19, 21, 22, 25, 26, 28] ∧ (match C with | 7 => a7 | 11 => a11 | 13 => a13 | 14 => a14 | 19 => a19 | 21 => a21 | 22 => a22 | 25 => a25 | 26 => a26 | 28 => a28 | _ => 0).testBit h = true) ∧
      (∀ C ∈ U, ∀ B < 31,
        (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0).testBit h ≠ true →
        (kMatch5 k1 k2 k3 k4 k5 (B ||| C)).testBit h = true ∨
        ∃ D ∈ U, maskImprove5 B C D = true) := by
  unfold pass5_r3 at hp
  dsimp only at hp
  set u7 := w5L a7 (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 7)
  set u11 := w5L a11 (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 11)
  set u13 := w5L a13 (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 13)
  set u14 := w5L a14 (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 14)
  set u19 := w5L a19 (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 19)
  set u21 := w5L a21 (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 21)
  set u22 := w5L a22 (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 22)
  set u25 := w5L a25 (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 25)
  set u26 := w5L a26 (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 26)
  set u28 := w5L a28 (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 28)
  rcases (by simpa only [w5L, natLand_bit] using hp) with ⟨hne, h7, h11, h13, h14, h19, h21, h22, h25, h26, h28⟩
  let uVal : ℕ → ℕ | 7 => u7 | 11 => u11 | 13 => u13 | 14 => u14 | 19 => u19 | 21 => u21 | 22 => u22 | 25 => u25 | 26 => u26 | 28 => u28 | _ => 0
  let U : Finset ℕ := ([7, 11, 13, 14, 19, 21, 22, 25, 26, 28].toFinset).filter fun C => (uVal C).testBit h = true
  have hmemU : ∀ C, C ∈ U ↔ C ∈ [7, 11, 13, 14, 19, 21, 22, 25, 26, 28] ∧ (uVal C).testBit h = true := fun C => by simp [U]
  refine ⟨U, ?_, ?_, ?_⟩
  · rcases (by simpa only [w5O, natLor_bit] using hne) with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu
    · exact ⟨7, (hmemU 7).mpr ⟨by decide, hu⟩⟩
    · exact ⟨11, (hmemU 11).mpr ⟨by decide, hu⟩⟩
    · exact ⟨13, (hmemU 13).mpr ⟨by decide, hu⟩⟩
    · exact ⟨14, (hmemU 14).mpr ⟨by decide, hu⟩⟩
    · exact ⟨19, (hmemU 19).mpr ⟨by decide, hu⟩⟩
    · exact ⟨21, (hmemU 21).mpr ⟨by decide, hu⟩⟩
    · exact ⟨22, (hmemU 22).mpr ⟨by decide, hu⟩⟩
    · exact ⟨25, (hmemU 25).mpr ⟨by decide, hu⟩⟩
    · exact ⟨26, (hmemU 26).mpr ⟨by decide, hu⟩⟩
    · exact ⟨28, (hmemU 28).mpr ⟨by decide, hu⟩⟩
  · intro C hC
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    refine ⟨hCin, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
    rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (natLand_bit.mp huC).1
  · intro C hC B hB hnr
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    have hpush : (pushes5_r3 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 u7 u11 u13 u14 u19 u21 u22 u25 u26 u28 C).testBit h = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
      rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (natLor_bit.mp h7).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h11).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h13).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h14).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h19).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h21).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h22).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h25).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h26).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h28).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
    rcases pushes5_r3_bit hCin hB hpush hnr with hfull | ⟨D, hDin, himp, huD⟩
    · exact Or.inl hfull
    · exact Or.inr ⟨D, (hmemU D).mpr ⟨hDin, huD⟩, himp⟩
private theorem pushes5_r4_bit {h k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a15 a23 a27 a29 a30 C B : ℕ}
    (hC : C ∈ [15, 23, 27, 29, 30]) (hB : B < 31)
    (hp : (pushes5_r4 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a15 a23 a27 a29 a30 C).testBit h = true)
    (hnr : (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0).testBit h ≠ true) :
    (kMatch5 k1 k2 k3 k4 k5 (B ||| C)).testBit h = true ∨
    ∃ D ∈ [15, 23, 27, 29, 30], maskImprove5 B C D = true ∧ (match D with | 15 => a15 | 23 => a23 | 27 => a27 | 29 => a29 | 30 => a30 | _ => 0).testBit h = true := by
  let nrF : ℕ → ℕ := fun b => match b with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0
  let aF : ℕ → ℕ := fun d => match d with | 15 => a15 | 23 => a23 | 27 => a27 | 29 => a29 | 30 => a30 | _ => 0
  have heq : pushes5_r4 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a15 a23 a27 a29 a30 C = pushes5_ref k1 k2 k3 k4 k5 nrF aF [15, 23, 27, 29, 30] C := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [heq] at hp
  exact pushes5_ref_bit hB hp hnr

private theorem pass5_ok_r4 {fullT h k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a15 a23 a27 a29 a30 : ℕ}
    (hf : fullT.testBit h = true)
    (hp : (pass5_r4 fullT k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a15 a23 a27 a29 a30).testBit h = true) :
    ∃ U : Finset ℕ, U.Nonempty ∧
      (∀ C ∈ U, C ∈ [15, 23, 27, 29, 30] ∧ (match C with | 15 => a15 | 23 => a23 | 27 => a27 | 29 => a29 | 30 => a30 | _ => 0).testBit h = true) ∧
      (∀ C ∈ U, ∀ B < 31,
        (match B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0).testBit h ≠ true →
        (kMatch5 k1 k2 k3 k4 k5 (B ||| C)).testBit h = true ∨
        ∃ D ∈ U, maskImprove5 B C D = true) := by
  unfold pass5_r4 at hp
  dsimp only at hp
  set u15 := w5L a15 (pushes5_r4 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a15 a23 a27 a29 a30 15)
  set u23 := w5L a23 (pushes5_r4 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a15 a23 a27 a29 a30 23)
  set u27 := w5L a27 (pushes5_r4 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a15 a23 a27 a29 a30 27)
  set u29 := w5L a29 (pushes5_r4 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a15 a23 a27 a29 a30 29)
  set u30 := w5L a30 (pushes5_r4 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 a15 a23 a27 a29 a30 30)
  rcases (by simpa only [w5L, natLand_bit] using hp) with ⟨hne, h15, h23, h27, h29, h30⟩
  let uVal : ℕ → ℕ | 15 => u15 | 23 => u23 | 27 => u27 | 29 => u29 | 30 => u30 | _ => 0
  let U : Finset ℕ := ([15, 23, 27, 29, 30].toFinset).filter fun C => (uVal C).testBit h = true
  have hmemU : ∀ C, C ∈ U ↔ C ∈ [15, 23, 27, 29, 30] ∧ (uVal C).testBit h = true := fun C => by simp [U]
  refine ⟨U, ?_, ?_, ?_⟩
  · rcases (by simpa only [w5O, natLor_bit] using hne) with hu | hu | hu | hu | hu
    · exact ⟨15, (hmemU 15).mpr ⟨by decide, hu⟩⟩
    · exact ⟨23, (hmemU 23).mpr ⟨by decide, hu⟩⟩
    · exact ⟨27, (hmemU 27).mpr ⟨by decide, hu⟩⟩
    · exact ⟨29, (hmemU 29).mpr ⟨by decide, hu⟩⟩
    · exact ⟨30, (hmemU 30).mpr ⟨by decide, hu⟩⟩
  · intro C hC
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    refine ⟨hCin, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
    rcases hCin with rfl | rfl | rfl | rfl | rfl <;> exact (natLand_bit.mp huC).1
  · intro C hC B hB hnr
    obtain ⟨hCin, huC⟩ := (hmemU C).mp hC
    have hpush : (pushes5_r4 k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30 u15 u23 u27 u29 u30 C).testBit h = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
      rcases hCin with rfl | rfl | rfl | rfl | rfl
      · exact (natLor_bit.mp h15).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h23).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h27).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h29).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
      · exact (natLor_bit.mp h30).resolve_left (by rw [xor_full_bit5 hf]; exact not_not.mpr huC)
    rcases pushes5_r4_bit hCin hB hpush hnr with hfull | ⟨D, hDin, himp, huD⟩
    · exact Or.inl hfull
    · exact Or.inr ⟨D, (hmemU D).mpr ⟨hDin, huD⟩, himp⟩

private theorem card_bitSet5_r1 {C : ℕ} (hC : C ∈ [1, 2, 4, 8, 16]) : (bitSet 5 C).card = 1 ∧ C < 31 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem card_bitSet5_r2 {C : ℕ} (hC : C ∈ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]) : (bitSet 5 C).card = 2 ∧ C < 31 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem card_bitSet5_r3 {C : ℕ} (hC : C ∈ [7, 11, 13, 14, 19, 21, 22, 25, 26, 28]) : (bitSet 5 C).card = 3 ∧ C < 31 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem card_bitSet5_r4 {C : ℕ} (hC : C ∈ [15, 23, 27, 29, 30]) : (bitSet 5 C).card = 4 ∧ C < 31 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bitSet5_or5 {a b : ℕ} : bitSet 5 (a ||| b) = bitSet 5 a ∪ bitSet 5 b := by
  ext i; simp [mem_bitSet, Nat.testBit_or]

private theorem maskFor5_lt5 (B : Finset (Fin 5)) : maskFor B < 32 := maskFor_lt B

private theorem bitSet5_sub_k5 {C k : ℕ} (hC : C < 2 ^ k) :
    bitSet 5 C ⊆ bitSet 5 (2 ^ k - 1) := by
  intro i hi
  rw [mem_bitSet] at hi ⊢
  have hik : i.val < k := by
    by_contra hge
    have hlt : C < 2 ^ i.val := hC.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at hi; exact Bool.noConfusion hi
  have : 2 ^ k - 1 = ones k := by rw [ones, Nat.shiftLeft_eq, one_mul]
  rw [this, ones_bit]; exact hik

private theorem match_k5_eq {m h k1 k2 k3 k4 k5 : ℕ}
    (hm : (kMatch5 k1 k2 k3 k4 k5 m).testBit h = true) :
    (m = 1 ∧ k1.testBit h = true) ∨ (m = 3 ∧ k2.testBit h = true) ∨
    (m = 7 ∧ k3.testBit h = true) ∨ (m = 15 ∧ k4.testBit h = true) ∨
    (m = 31 ∧ k5.testBit h = true) := by
  unfold kMatch5 at hm
  split at hm
  · exact Or.inl ⟨rfl, hm⟩
  · exact Or.inr (Or.inl ⟨rfl, hm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hm⟩)))
  · simp at hm

private theorem monoAllW5_sub {fullT h A B : ℕ} {W : Matrix}
    (hf : fullT.testBit h = true) (hm : monoAllW5 fullT W = true)
    (hA : A < 31) (hB : B < 31) (hsub : ∀ i, A.testBit i = true → B.testBit i = true) :
    ∀ x : V, (W A x.val).testBit h = true → (W B x.val).testBit h = true := by
  have hstep : ∀ A' k, A' < 31 → k < 5 → (A' ||| (1 <<< k)) < 31 →
      ∀ x : V, (W A' x.val).testBit h = true → (W (A' ||| (1 <<< k)) x.val).testBit h = true := by
    intro A' k hA' hk hlt
    unfold monoAllW5 at hm
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hm
    have h1 := (hm A' hA' k hk).resolve_left (not_not.mpr hlt)
    exact monoPairW_bit hf (by rw [h1]; exact hf)
  have hshl1 : ∀ k i, (1 <<< k).testBit i = decide (k = i) := fun k i => by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  have hb_step : ∀ (A' k : ℕ), A' < 31 → k < 5 → (∀ i, A'.testBit i = true → B.testBit i = true) →
      let A'' := if B.testBit k then A' ||| (1 <<< k) else A'
      A'' < 31 ∧ (∀ i, A''.testBit i = true → B.testBit i = true) ∧
      (∀ i < k + 1, A''.testBit i = B.testBit i ∨ i < k ∧ A'.testBit i ≠ B.testBit i) ∧
      (∀ x : V, (W A' x.val).testBit h = true → (W A'' x.val).testBit h = true) := by
    intro A' k hA' hk hle
    by_cases hBk : B.testBit k = true
    · have hsub'' : ∀ i, (A' ||| (1 <<< k)).testBit i = true → B.testBit i = true := by
        intro i hi
        rw [Nat.testBit_or, Bool.or_eq_true] at hi
        rcases hi with h1 | h2
        · exact hle i h1
        · rw [hshl1] at h2; have : k = i := of_decide_eq_true h2; subst this; exact hBk
      have hle_nat : A' ||| (1 <<< k) ≤ B := by
        have hand : (A' ||| (1 <<< k)) &&& B = A' ||| (1 <<< k) := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and]
          cases h1 : (A' ||| (1 <<< k)).testBit i
          · simp
          · simp [hsub'' i h1]
        rw [← hand]; exact Nat.and_le_right
      have hlt'' : A' ||| (1 <<< k) < 31 := hle_nat.trans_lt hB
      refine ⟨by simpa [hBk] using hlt'', by simpa [hBk] using hsub'', ?_, ?_⟩
      · intro i hi
        simp only [hBk, ite_true]
        by_cases hik : i = k
        · subst hik; left; rw [Nat.testBit_or, hshl1]; simp [hBk]
        · by_cases heq : A'.testBit i = B.testBit i
          · left; rw [Nat.testBit_or, hshl1, decide_eq_false (Ne.symm hik), Bool.or_false, heq]
          · right; exact ⟨by omega, heq⟩
      · intro x hx; simpa [hBk] using hstep A' k hA' hk hlt'' x hx
    · have hBkf : B.testBit k = false := Bool.eq_false_iff.mpr hBk
      refine ⟨by simpa [hBkf] using hA', by simpa [hBkf] using hle, ?_, fun x hx => by simpa [hBkf] using hx⟩
      intro i hi
      simp only [hBkf, Bool.false_eq_true, ite_false]
      by_cases hik : i = k
      · subst hik; left
        cases h1 : A'.testBit i
        · exact hBkf.symm
        · exact absurd (hle i h1) hBk
      · by_cases heq : A'.testBit i = B.testBit i
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, heq⟩
  have s0 := hb_step A 0 hA (by decide) hsub
  set A1 := if B.testBit 0 then A ||| (1 <<< 0) else A
  have s1 := hb_step A1 1 s0.1 (by decide) s0.2.1
  set A2 := if B.testBit 1 then A1 ||| (1 <<< 1) else A1
  have s2 := hb_step A2 2 s1.1 (by decide) s1.2.1
  set A3 := if B.testBit 2 then A2 ||| (1 <<< 2) else A2
  have s3 := hb_step A3 3 s2.1 (by decide) s2.2.1
  set A4 := if B.testBit 3 then A3 ||| (1 <<< 3) else A3
  have s4 := hb_step A4 4 s3.1 (by decide) s3.2.1
  set A5 := if B.testBit 4 then A4 ||| (1 <<< 4) else A4
  have hA5 : A5 = B := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 5
    · have h0 : A1.testBit 0 = B.testBit 0 := (s0.2.2.1 0 (by decide)).resolve_right (by omega)
      have h1 : ∀ j < 2, A2.testBit j = B.testBit j := fun j hj => by
        rcases s1.2.2.1 j hj with h | ⟨h, hne⟩
        · exact h
        · have hj0 : j = 0 := by omega
          subst hj0; exact absurd h0 hne
      have h2 : ∀ j < 3, A3.testBit j = B.testBit j := fun j hj => by
        rcases s2.2.2.1 j hj with h | ⟨h, hne⟩
        · exact h
        · exact absurd (h1 j h) hne
      have h3 : ∀ j < 4, A4.testBit j = B.testBit j := fun j hj => by
        rcases s3.2.2.1 j hj with h | ⟨h, hne⟩
        · exact h
        · exact absurd (h2 j h) hne
      rcases s4.2.2.1 i hi with h | ⟨h, hne⟩
      · exact h
      · exact absurd (h3 i h) hne
    · have hp : 32 ≤ 2 ^ i := calc 32 = 2 ^ 5 := rfl
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [Nat.testBit_lt_two_pow (by have := s4.1; omega), Nat.testBit_lt_two_pow (by omega)]
  intro x hx
  rw [← hA5]
  exact s4.2.2.2 x (s3.2.2.2 x (s2.2.2.2 x (s1.2.2.2 x (s0.2.2.2 x hx))))

private theorem checkStateW5Core_spec {G S g p0 p1 p2 p3 p4 p5 limit : ℕ} {swarC : Array ℕ}
    (hG : G ≤ 128) (hg : g < G)
    (hCsum : ∀ g' < G, (∑ s : Fin S, lane32 (swarC.getD s.val 0) g' * 7) < 2 ^ 31)
    (hlim_lt : ∀ g' < G, lane32 limit g' < 2 ^ 31)
    (hcore : checkStateW5Core G S (ones G) (ones (G * S)) p0 p1 p2 p3 p4 p5 swarC (guardMask32 G) (Nat.add (guardMask32 G) limit) = true) :
    ∃ cost : Fin S → ℕ,
      (∀ s : Fin S,
        let h := s.val * G + g
        (cost s = 0 ∧ p0.testBit h = true) ∨
        (cost s = 1 ∧ p1.testBit h = true) ∨
        (cost s = 2 ∧ p2.testBit h = true) ∨
        (cost s = 3 ∧ p3.testBit h = true) ∨
        (cost s = 4 ∧ p4.testBit h = true) ∨
        (cost s = 5 ∧ p5.testBit h = true)) ∧
      (∑ s : Fin S, lane32 (swarC.getD s.val 0) g * cost s ≤ lane32 limit g) := by
  let fullT := ones (G * S)
  let c1m := w5L p1 (w5X fullT p0)
  let u1 := w5O p0 c1m
  let c2m := w5L p2 (w5X fullT u1)
  let u2 := w5O u1 c2m
  let c3m := w5L p3 (w5X fullT u2)
  let u3 := w5O u2 c3m
  let c4m := w5L p4 (w5X fullT u3)
  let u4 := w5O u3 c4m
  let c5m := w5L p5 (w5X fullT u4)
  let u5 := w5O u4 c5m
  let b0 := w5O c1m (w5O c3m c5m)
  let b1 := w5O c2m c3m
  let b2 := w5O c4m c5m
  let acc := swarAccum32 G (ones G) swarC b0 b1 b2 S
  have hcore' : (u5 == fullT) && (w5L (Nat.sub (Nat.add (guardMask32 G) limit) acc) (guardMask32 G) == guardMask32 G) = true := hcore
  simp only [Bool.and_eq_true, beq_iff_eq] at hcore'
  rcases hcore' with ⟨hu5, hguard⟩
  let cost (s : Fin S) : ℕ :=
    (b0.testBit (s.val * G + g)).toNat + 2 * (b1.testBit (s.val * G + g)).toNat + 4 * (b2.testBit (s.val * G + g)).toNat
  refine ⟨cost, ?_, ?_⟩
  · intro s
    have hf : fullT.testBit (s.val * G + g) = true := by
      rw [ones_bit, Nat.mul_comm G S]
      have : s.val * G + g < (s.val + 1) * G := by rw [Nat.succ_mul]; omega
      exact this.trans_le (Nat.mul_le_mul_right G s.isLt)
    have hu5b : u5.testBit (s.val * G + g) = true := by rw [hu5]; exact hf
    simp only [cost, b0, b1, b2, c1m, c2m, c3m, c4m, c5m, u1, u2, u3, u4, u5, w5L, w5O, w5X, natLand_tb, natLor_tb, natXor_tb, hf] at hu5b ⊢
    cases hp0 : p0.testBit (s.val * G + g) <;> cases hp1 : p1.testBit (s.val * G + g) <;>
      cases hp2 : p2.testBit (s.val * G + g) <;> cases hp3 : p3.testBit (s.val * G + g) <;>
      cases hp4 : p4.testBit (s.val * G + g) <;> cases hp5 : p5.testBit (s.val * G + g) <;> simp_all
  · have hacc_lane := lane32_swarAccum32 hG swarC b0 b1 b2
      (fun g' hg' => (hCsum g' hg').trans (by decide : 2 ^ 31 < 2 ^ 32))
    have hacc_lt : ∀ g' < G, lane32 acc g' < 2 ^ 31 := fun g' hg' => by
      rw [hacc_lane g' hg']
      have hle : (∑ s : Fin S, lane32 (swarC.getD s.val 0) g' *
          ((b0.testBit (s.val * G + g')).toNat + 2 * (b1.testBit (s.val * G + g')).toNat + 4 * (b2.testBit (s.val * G + g')).toNat)) ≤
          ∑ s : Fin S, lane32 (swarC.getD s.val 0) g' * 7 := by
        apply Finset.sum_le_sum; intro s _
        apply Nat.mul_le_mul_left
        cases b0.testBit (s.val * G + g') <;> cases b1.testBit (s.val * G + g') <;> cases b2.testBit (s.val * G + g') <;> decide
      exact hle.trans_lt (hCsum g' hg')
    have hle_swar := swar_sub_guard hlim_lt hacc_lt (of_decide_eq_true hguard) g hg
    rw [hacc_lane g hg] at hle_swar
    exact hle_swar

set_option maxHeartbeats 1200000 in
theorem weightedBatch5_transfer {G S g : ℕ} {rows : List (List ℕ)} {W : Matrix}
    {k1 k2 k3 k4 k5 swarM : ℕ} {swarC : Array ℕ} {H : SimpleGraph V}
    (hpass : weightedBatch5 G S rows W k1 k2 k3 k4 k5 swarC swarM = true)
    (hg : g < G)
    (hH : EncodesRows H (fun i => (rows[g]?.getD [])[i]?.getD 0)) : Transfer H := by
  unfold weightedBatch5 at hpass
  dsimp only at hpass
  set fullG := ones G
  set fullT := ones (G * S)
  set gm := guardMask32 G
  set nArr : Array (Array ℕ) := Array.ofFn (n := 13) fun i =>
    Array.ofFn (n := 13) fun j => repG G S (rowsBit rows i.val j.val)
  let N (i j : ℕ) : ℕ := (nArr.getD i #[]).getD j 0
  simp only [Bool.and_eq_true, beq_iff_eq] at hpass
  rcases hpass with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrowLen, hstatic⟩, ⟨⟨⟨⟨h12, h123⟩, h1234⟩, h12345⟩, huAll⟩⟩, hsumK⟩, hmono⟩, _htop⟩, hchk0⟩, hchk1⟩, hchk2⟩, hchk3⟩
  obtain ⟨hG128, hstat⟩ := checkStaticSWAR_true hstatic
  have hMpos : 0 < lane32 swarM g := (hstat g hg).1
  have hCsum : ∀ g' < G, (∑ s : Fin S, lane32 (swarC.getD s.val 0) g' * 7) < 2 ^ 31 := fun g' hg' => (hstat g' hg').2.2
  have hN_eq : ∀ i < 13, ∀ j < 13, N i j = repG G S (rowsBit rows i j) := by
    intro i hi j hj; simp [N, nArr, Array.getD, hi, hj]
  have hfull_bit : ∀ s : Fin S, fullT.testBit (s.val * G + g) = true := fun s => by
    rw [ones_bit, Nat.mul_comm G S]
    have : s.val * G + g < (s.val + 1) * G := by rw [Nat.succ_mul]; omega
    exact this.trans_le (Nat.mul_le_mul_right G s.isLt)
  have hN_bit : ∀ (s : Fin S) (x y : V), (N x.val y.val).testBit (s.val * G + g) = true ↔ Cvr H x y := by
    intro s x y
    rw [hN_eq x.val x.isLt y.val y.isLt]
    have hlt : rowsBit rows x.val y.val < 2 ^ G := by rw [← hrowLen]; exact rowsBit_lt rows x.val y.val
    rw [repG_testBit hlt s.isLt hg, rowsBit_testBit rows x.val y.val g (hrowLen ▸ hg)]
    have hg_row : (rows[g]?.getD []) = rows[g]'(hrowLen ▸ hg) := by simp [List.getElem?_eq_getElem (hrowLen ▸ hg)]
    rw [← hg_row]; exact hH x y
  have hk_excl : ∀ s : Fin S,
      let h := s.val * G + g
      (k1.testBit h = true ∧ k2.testBit h = false ∧ k3.testBit h = false ∧ k4.testBit h = false ∧ k5.testBit h = false) ∨
      (k1.testBit h = false ∧ k2.testBit h = true ∧ k3.testBit h = false ∧ k4.testBit h = false ∧ k5.testBit h = false) ∨
      (k1.testBit h = false ∧ k2.testBit h = false ∧ k3.testBit h = true ∧ k4.testBit h = false ∧ k5.testBit h = false) ∨
      (k1.testBit h = false ∧ k2.testBit h = false ∧ k3.testBit h = false ∧ k4.testBit h = true ∧ k5.testBit h = false) ∨
      (k1.testBit h = false ∧ k2.testBit h = false ∧ k3.testBit h = false ∧ k4.testBit h = false ∧ k5.testBit h = true) := by
    intro s
    set h := s.val * G + g
    have hall : (w5O (w5O (w5O (w5O k1 k2) k3) k4) k5).testBit h = true := huAll ▸ hfull_bit s
    have hd12 : (w5L k1 k2).testBit h = false := by rw [h12]; exact Nat.zero_testBit h
    have hd123 : (w5L (w5O k1 k2) k3).testBit h = false := by rw [h123]; exact Nat.zero_testBit h
    have hd1234 : (w5L (w5O (w5O k1 k2) k3) k4).testBit h = false := by rw [h1234]; exact Nat.zero_testBit h
    have hd12345 : (w5L (w5O (w5O (w5O k1 k2) k3) k4) k5).testBit h = false := by rw [h12345]; exact Nat.zero_testBit h
    simp only [w5L, w5O, natLand_tb, natLor_tb] at hall hd12 hd123 hd1234 hd12345
    cases hk1 : k1.testBit h <;> cases hk2 : k2.testBit h <;> cases hk3 : k3.testBit h <;>
      cases hk4 : k4.testBit h <;> cases hk5 : k5.testBit h <;> simp_all
  let ks (s : Fin S) : ℕ :=
    let h := s.val * G + g
    if k1.testBit h then 1 else if k2.testBit h then 2 else if k3.testBit h then 3 else if k4.testBit h then 4 else 5
  let kMask (s : Fin S) : ℕ := 2 ^ (ks s) - 1
  let Kset (s : Fin S) : Finset (Fin 5) := bitSet 5 (kMask s)
  have hkM_cases : ∀ s : Fin S,
      let h := s.val * G + g
      (k1.testBit h = true ∧ k2.testBit h = false ∧ k3.testBit h = false ∧ k4.testBit h = false ∧ k5.testBit h = false ∧ ks s = 1 ∧ kMask s = 1 ∧ Kset s = bitSet 5 1) ∨
      (k1.testBit h = false ∧ k2.testBit h = true ∧ k3.testBit h = false ∧ k4.testBit h = false ∧ k5.testBit h = false ∧ ks s = 2 ∧ kMask s = 3 ∧ Kset s = bitSet 5 3) ∨
      (k1.testBit h = false ∧ k2.testBit h = false ∧ k3.testBit h = true ∧ k4.testBit h = false ∧ k5.testBit h = false ∧ ks s = 3 ∧ kMask s = 7 ∧ Kset s = bitSet 5 7) ∨
      (k1.testBit h = false ∧ k2.testBit h = false ∧ k3.testBit h = false ∧ k4.testBit h = true ∧ k5.testBit h = false ∧ ks s = 4 ∧ kMask s = 15 ∧ Kset s = bitSet 5 15) ∨
      (k1.testBit h = false ∧ k2.testBit h = false ∧ k3.testBit h = false ∧ k4.testBit h = false ∧ k5.testBit h = true ∧ ks s = 5 ∧ kMask s = 31 ∧ Kset s = bitSet 5 31) := by
    intro s
    rcases hk_excl s with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · left; refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩ <;> simp only [Kset, kMask, ks, h1, ite_true] <;> rfl
    · right; left; refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩ <;> simp only [Kset, kMask, ks, h1, h2, ite_true, Bool.false_eq_true, ite_false] <;> rfl
    · right; right; left; refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩ <;> simp only [Kset, kMask, ks, h1, h2, h3, ite_true, Bool.false_eq_true, ite_false] <;> rfl
    · right; right; right; left; refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩ <;> simp only [Kset, kMask, ks, h1, h2, h3, h4, ite_true, Bool.false_eq_true, ite_false] <;> rfl
    · right; right; right; right; refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩ <;> simp only [Kset, kMask, ks, h1, h2, h3, h4, Bool.false_eq_true, ite_false] <;> rfl
  have hKcard : ∀ s : Fin S, (Kset s).card = ks s := fun s => by
    rcases hkM_cases s with ⟨_, _, _, _, _, hks, _, hKs⟩ | ⟨_, _, _, _, _, hks, _, hKs⟩ | ⟨_, _, _, _, _, hks, _, hKs⟩ | ⟨_, _, _, _, _, hks, _, hKs⟩ | ⟨_, _, _, _, _, hks, _, hKs⟩ <;>
      (rw [hks, hKs]; decide)
  have hsumK_eq : ∑ s : Fin S, lane32 (swarC.getD s.val 0) g * (Kset s).card = 4 * lane32 swarM g := by
    have hacc := lane32_swarAccum32 hG128 swarC (w5O k1 (w5O k3 k5)) (w5O k2 k3) (w5O k4 k5)
      (fun g' hg' => (hCsum g' hg').trans (by decide : 2 ^ 31 < 2 ^ 32)) g hg
    have hshl := lane32_shl2_of_lt (G := G) (a := swarM) (fun g' hg' => by have := (hstat g' hg').2.1; omega) g hg
    rw [hsumK] at hacc
    rw [hshl] at hacc
    rw [Nat.mul_comm 4, hacc]
    apply Finset.sum_congr rfl
    intro s _
    rw [hKcard s]
    congr 1
    simp only [w5O, natLor_tb]
    rcases hkM_cases s with ⟨h1, h2, h3, h4, h5, hks, _, _⟩ | ⟨h1, h2, h3, h4, h5, hks, _, _⟩ | ⟨h1, h2, h3, h4, h5, hks, _, _⟩ | ⟨h1, h2, h3, h4, h5, hks, _, _⟩ | ⟨h1, h2, h3, h4, h5, hks, _, _⟩ <;>
      simp [hks, h1, h2, h3, h4, h5]
  let supply (s : Fin S) (B : Finset (Fin 5)) : Finset V :=
    if Kset s ⊆ B then univ else univ.filter fun x => (W (maskFor (B ∩ Kset s)) x.val).testBit (s.val * G + g) = true
  have hsupply_mono : ∀ s : Fin S, Monotone (supply s) := by
    intro s B1 B2 h12
    simp only [supply]
    by_cases h2 : Kset s ⊆ B2
    · rw [ite_eq_left h2]; exact subset_univ _
    · have h1 : ¬ Kset s ⊆ B1 := fun h => h2 (h.trans h12)
      rw [ite_eq_right h1, ite_eq_right h2]
      have hsubI : B1 ∩ Kset s ⊆ B2 ∩ Kset s := Finset.inter_subset_inter_right h12
      have hltK : ∀ Y : Finset (Fin 5), Y ⊆ Kset s → ¬ Kset s ⊆ Y → maskFor Y < 31 := by
        intro Y hYK hne
        have hlt_kM : maskFor Y < kMask s := by
          have hle_kM : maskFor Y ≤ kMask s := by
            have hbit : ∀ i, (maskFor Y).testBit i = true → (kMask s).testBit i = true := by
              intro i hi
              by_cases hi5 : i < 5
              · have hm : (⟨i, hi5⟩ : Fin 5) ∈ Y := by
                  have := mem_bitSet (n := 5) (m := maskFor Y) (i := ⟨i, hi5⟩)
                  rw [bitSet_maskFor] at this; exact this.mpr hi
                exact mem_bitSet.mp (hYK hm)
              · exfalso
                have := Nat.testBit_lt_two_pow ((maskFor5_lt5 Y).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
                rw [this] at hi; exact Bool.noConfusion hi
            have hand : maskFor Y &&& kMask s = maskFor Y := by
              apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
              cases h0 : (maskFor Y).testBit i
              · simp
              · simp [hbit i h0]
            rw [← hand]; exact Nat.and_le_right
          have hne_m : maskFor Y ≠ kMask s := fun heq => hne ((show Y = Kset s by rw [← bitSet_maskFor Y, heq]) ▸ Subset.rfl)
          omega
        have hkM_le : kMask s ≤ 31 := by
          rcases hkM_cases s with ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩
          · rw [hkm]; decide
          · rw [hkm]; decide
          · rw [hkm]; decide
          · rw [hkm]; decide
          · rw [hkm]
        omega
      have hA : maskFor (B1 ∩ Kset s) < 31 := hltK _ Finset.inter_subset_right (fun h => h1 (h.trans Finset.inter_subset_left))
      have hB : maskFor (B2 ∩ Kset s) < 31 := hltK _ Finset.inter_subset_right (fun h => h2 (h.trans Finset.inter_subset_left))
      have hsub_tb : ∀ i, (maskFor (B1 ∩ Kset s)).testBit i = true → (maskFor (B2 ∩ Kset s)).testBit i = true := by
        intro i hi
        by_cases hi5 : i < 5
        · have hm : (⟨i, hi5⟩ : Fin 5) ∈ B1 ∩ Kset s := by
            have := mem_bitSet (n := 5) (m := maskFor (B1 ∩ Kset s)) (i := ⟨i, hi5⟩)
            rw [bitSet_maskFor] at this; exact this.mpr hi
          have hm2 := hsubI hm
          have := mem_bitSet (n := 5) (m := maskFor (B2 ∩ Kset s)) (i := ⟨i, hi5⟩)
          rw [bitSet_maskFor] at this; exact this.mp hm2
        · exfalso
          have := Nat.testBit_lt_two_pow ((maskFor5_lt5 (B1 ∩ Kset s)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
          rw [this] at hi; exact Bool.noConfusion hi
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact monoAllW5_sub (hfull_bit s) hmono hA hB hsub_tb x hx
  let ge4 := w5O k4 k5
  let ge3 := w5O k3 ge4
  let ge2 := w5O k2 ge3
  have hguard_b : ∀ (s : Fin S) (b : ℕ), b < kMask s →
      ((1 ≤ b ∧ b ≤ 2) → ge2.testBit (s.val * G + g) = true) ∧
      ((3 ≤ b ∧ b ≤ 6) → ge3.testBit (s.val * G + g) = true) ∧
      ((7 ≤ b ∧ b ≤ 14) → ge4.testBit (s.val * G + g) = true) ∧
      ((15 ≤ b ∧ b ≤ 30) → k5.testBit (s.val * G + g) = true) := by
    intro s b hb
    simp only [ge2, ge3, ge4, w5O, natLor_tb]
    rcases hkM_cases s with ⟨_, h2, h3, h4, h5, _, hm, _⟩ | ⟨_, h2, h3, h4, h5, _, hm, _⟩ | ⟨_, h2, h3, h4, h5, _, hm, _⟩ | ⟨_, h2, h3, h4, h5, _, hm, _⟩ | ⟨_, h2, h3, h4, h5, _, hm, _⟩ <;>
      rw [hm] at hb
    · exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · exact ⟨fun _ => by simp only [h2, Bool.true_or], fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · exact ⟨fun _ => by simp only [h3, Bool.true_or, Bool.or_true], fun _ => by simp only [h3, Bool.true_or], fun _ => by omega, fun _ => by omega⟩
    · exact ⟨fun _ => by simp only [h4, Bool.true_or, Bool.or_true], fun _ => by simp only [h4, Bool.true_or, Bool.or_true], fun _ => by simp only [h4, Bool.true_or], fun _ => by omega⟩
    · exact ⟨fun _ => by simp only [h5, Bool.or_true], fun _ => by simp only [h5, Bool.or_true], fun _ => by simp only [h5, Bool.or_true], fun _ => h5⟩
  have hunion_K : ∀ (s : Fin S) (B : Finset (Fin 5)) (C : ℕ),
      (kMatch5 k1 k2 k3 k4 k5 (maskFor B ||| C)).testBit (s.val * G + g) = true →
      B ∪ bitSet 5 C = Kset s := by
    intro s B C hm
    have heq : maskFor B ||| C = kMask s := by
      rcases match_k5_eq hm with ⟨heq', ht⟩ | ⟨heq', ht⟩ | ⟨heq', ht⟩ | ⟨heq', ht⟩ | ⟨heq', ht⟩
      · rcases hkM_cases s with ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨h1, _, _, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _, _, _⟩
        · rw [hkm, heq']
        · rw [h1] at ht; exact Bool.noConfusion ht
        · rw [h1] at ht; exact Bool.noConfusion ht
        · rw [h1] at ht; exact Bool.noConfusion ht
        · rw [h1] at ht; exact Bool.noConfusion ht
      · rcases hkM_cases s with ⟨_, h2, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, h2, _, _, _, _, _, _⟩ | ⟨_, h2, _, _, _, _, _, _⟩ | ⟨_, h2, _, _, _, _, _, _⟩
        · rw [h2] at ht; exact Bool.noConfusion ht
        · rw [hkm, heq']
        · rw [h2] at ht; exact Bool.noConfusion ht
        · rw [h2] at ht; exact Bool.noConfusion ht
        · rw [h2] at ht; exact Bool.noConfusion ht
      · rcases hkM_cases s with ⟨_, _, h3, _, _, _, _, _⟩ | ⟨_, _, h3, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, _, h3, _, _, _, _, _⟩ | ⟨_, _, h3, _, _, _, _, _⟩
        · rw [h3] at ht; exact Bool.noConfusion ht
        · rw [h3] at ht; exact Bool.noConfusion ht
        · rw [hkm, heq']
        · rw [h3] at ht; exact Bool.noConfusion ht
        · rw [h3] at ht; exact Bool.noConfusion ht
      · rcases hkM_cases s with ⟨_, _, _, h4, _, _, _, _⟩ | ⟨_, _, _, h4, _, _, _, _⟩ | ⟨_, _, _, h4, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, _, _, h4, _, _, _, _⟩
        · rw [h4] at ht; exact Bool.noConfusion ht
        · rw [h4] at ht; exact Bool.noConfusion ht
        · rw [h4] at ht; exact Bool.noConfusion ht
        · rw [hkm, heq']
        · rw [h4] at ht; exact Bool.noConfusion ht
      · rcases hkM_cases s with ⟨_, _, _, _, h5, _, _, _⟩ | ⟨_, _, _, _, h5, _, _, _⟩ | ⟨_, _, _, _, h5, _, _, _⟩ | ⟨_, _, _, _, h5, _, _, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩
        · rw [h5] at ht; exact Bool.noConfusion ht
        · rw [h5] at ht; exact Bool.noConfusion ht
        · rw [h5] at ht; exact Bool.noConfusion ht
        · rw [h5] at ht; exact Bool.noConfusion ht
        · rw [hkm, heq']
    rw [← bitSet_maskFor B, ← bitSet5_or5, heq]
  have hC_sub_K : ∀ (s : Fin S) (C : ℕ),
      ((C < 2) ∨ (C < 4 ∧ ge2.testBit (s.val * G + g) = true) ∨
       (C < 8 ∧ ge3.testBit (s.val * G + g) = true) ∨
       (C < 16 ∧ ge4.testBit (s.val * G + g) = true) ∨
       (C < 32 ∧ k5.testBit (s.val * G + g) = true)) →
      bitSet 5 C ⊆ Kset s := by
    intro s C hcK
    simp only [ge2, ge3, ge4, w5O, natLor_tb] at hcK
    have hlt : C < 2 ^ (ks s) := by
      rcases hkM_cases s with ⟨_, h2, h3, h4, h5, hks, _, _⟩ | ⟨_, h2, h3, h4, h5, hks, _, _⟩ | ⟨_, h2, h3, h4, h5, hks, _, _⟩ | ⟨_, h2, h3, h4, h5, hks, _, _⟩ | ⟨_, h2, h3, h4, h5, hks, _, _⟩ <;>
        rw [hks] <;>
        simp only [h2, h3, h4, h5, Bool.true_or, Bool.or_true, Bool.false_or, Bool.false_eq_true, and_false, and_true, or_false] at hcK <;>
        omega
    exact bitSet5_sub_k5 hlt
  -- Unified state check lemma
  have hstate : ∀ (St : Finset V) (card : ℕ) (limit : ℕ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℕ) (rawFit : ℕ → ℕ),
      (∀ g' < G, lane32 limit g' = lane32 swarM g' * card) →
      card ≤ 3 →
      (∀ s : Fin S, ∀ x : V,
        (match x.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8 | 9 => c9 | 10 => c10 | 11 => c11 | _ => c12).testBit (s.val * G + g) = true ↔
        ∃ y ∈ St, Cvr H y x) →
      (∀ s : Fin S, ∀ C < 31, (rawFit C).testBit (s.val * G + g) = true ↔ ∀ y ∈ St, (W C y.val).testBit (s.val * G + g) = true) →
      checkStateW5 G S fullG fullT k1 k2 k3 k4 k5 W swarC gm (Nat.add gm limit) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 rawFit = true →
      ∃ (opt : Fin S → Finset (Finset (Fin 5))) (cost : Fin S → ℕ),
        (∀ s, (opt s).Nonempty) ∧
        (∀ s C, C ∈ opt s → C ⊆ Kset s ∧ St ⊆ supply s C ∧ C.card = cost s) ∧
        (∀ s B C, B ⊆ Kset s → C ∈ opt s → uncovered H St ⊆ supply s B → B ∪ C ≠ Kset s → ∃ D ∈ opt s, Improves B C D) ∧
        (∑ s : Fin S, lane32 (swarC.getD s.val 0) g * cost s ≤ lane32 swarM g * card) := by
    clear hchk0 hchk1 hchk2 hchk3 hsumK hmono _htop h12 h123 h1234 h12345 huAll hN_eq hN_bit
    intro St card limit c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 rawFit hlim hcard hc hfit hchk
    let nr0 := w5X fullT (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 0)
    let nr1 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 1) ge2)
    let nr2 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 2) ge2)
    let nr3 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 3) ge3)
    let nr4 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 4) ge3)
    let nr5 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 5) ge3)
    let nr6 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 6) ge3)
    let nr7 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 7) ge4)
    let nr8 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 8) ge4)
    let nr9 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 9) ge4)
    let nr10 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 10) ge4)
    let nr11 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 11) ge4)
    let nr12 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 12) ge4)
    let nr13 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 13) ge4)
    let nr14 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 14) ge4)
    let nr15 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 15) k5)
    let nr16 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 16) k5)
    let nr17 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 17) k5)
    let nr18 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 18) k5)
    let nr19 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 19) k5)
    let nr20 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 20) k5)
    let nr21 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 21) k5)
    let nr22 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 22) k5)
    let nr23 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 23) k5)
    let nr24 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 24) k5)
    let nr25 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 25) k5)
    let nr26 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 26) k5)
    let nr27 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 27) k5)
    let nr28 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 28) k5)
    let nr29 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 29) k5)
    let nr30 := w5X fullT (w5L (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W 30) k5)
    let p0 := (w5L (rawFit 0) (w5L nr0 (w5L nr1 (w5L nr2 (w5L nr3 (w5L nr4 (w5L nr5 (w5L nr6 (w5L nr7 (w5L nr8 (w5L nr9 (w5L nr10 (w5L nr11 (w5L nr12 (w5L nr13 (w5L nr14 (w5L nr15 (w5L nr16 (w5L nr17 (w5L nr18 (w5L nr19 (w5L nr20 (w5L nr21 (w5L nr22 (w5L nr23 (w5L nr24 (w5L nr25 (w5L nr26 (w5L nr27 (w5L nr28 (w5L nr29 nr30)))))))))))))))))))))))))))))))
    let p1 := pass5_r1 fullT k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30
      (rawFit 1) (w5L (rawFit 2) ge2) (w5L (rawFit 4) ge3) (w5L (rawFit 8) ge4) (w5L (rawFit 16) k5)
    let p2 := pass5_r2 fullT k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30
      (w5L (rawFit 3) ge2) (w5L (rawFit 5) ge3) (w5L (rawFit 6) ge3) (w5L (rawFit 9) ge4) (w5L (rawFit 10) ge4) (w5L (rawFit 12) ge4) (w5L (rawFit 17) k5) (w5L (rawFit 18) k5) (w5L (rawFit 20) k5) (w5L (rawFit 24) k5)
    let p3 := pass5_r3 fullT k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30
      (w5L (rawFit 7) ge3) (w5L (rawFit 11) ge4) (w5L (rawFit 13) ge4) (w5L (rawFit 14) ge4) (w5L (rawFit 19) k5) (w5L (rawFit 21) k5) (w5L (rawFit 22) k5) (w5L (rawFit 25) k5) (w5L (rawFit 26) k5) (w5L (rawFit 28) k5)
    let p4 := pass5_r4 fullT k1 k2 k3 k4 k5 nr0 nr1 nr2 nr3 nr4 nr5 nr6 nr7 nr8 nr9 nr10 nr11 nr12 nr13 nr14 nr15 nr16 nr17 nr18 nr19 nr20 nr21 nr22 nr23 nr24 nr25 nr26 nr27 nr28 nr29 nr30
      (w5L (rawFit 15) ge4) (w5L (rawFit 23) k5) (w5L (rawFit 27) k5) (w5L (rawFit 29) k5) (w5L (rawFit 30) k5)
    have hcore : checkStateW5Core G S (ones G) (ones (G * S)) p0 p1 p2 p3 p4 k5 swarC (guardMask32 G) (Nat.add (guardMask32 G) limit) = true := hchk
    have hlim_lt : ∀ g' < G, lane32 limit g' < 2 ^ 31 := fun g' hg' => by rw [hlim g' hg']; have h1 := (hstat g' hg').2.1; exact (Nat.mul_le_mul_left _ hcard).trans_lt (by omega)
    obtain ⟨cost, hcost_p, hcost_sum⟩ := checkStateW5Core_spec hG128 hg hCsum hlim_lt hcore
    have hnr_false : ∀ (s : Fin S) (B : Finset (Fin 5)), B ⊆ Kset s → B ≠ Kset s → uncovered H St ⊆ supply s B →
        maskFor B < 31 ∧
        (match maskFor B with | 0 => nr0 | 1 => nr1 | 2 => nr2 | 3 => nr3 | 4 => nr4 | 5 => nr5 | 6 => nr6 | 7 => nr7 | 8 => nr8 | 9 => nr9 | 10 => nr10 | 11 => nr11 | 12 => nr12 | 13 => nr13 | 14 => nr14 | 15 => nr15 | 16 => nr16 | 17 => nr17 | 18 => nr18 | 19 => nr19 | 20 => nr20 | 21 => nr21 | 22 => nr22 | 23 => nr23 | 24 => nr24 | 25 => nr25 | 26 => nr26 | 27 => nr27 | 28 => nr28 | 29 => nr29 | 30 => nr30 | _ => 0).testBit (s.val * G + g) ≠ true := by
      intro s B hBK hBne hunc
      let h := s.val * G + g
      have hlt_kM : maskFor B < kMask s := by
        have hle : maskFor B ≤ kMask s := by
          have hand : maskFor B &&& kMask s = maskFor B := by
            apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
            cases h0 : (maskFor B).testBit i
            · exact Bool.false_and _
            · have hi5 : i < 5 := by
                by_contra hge
                have := Nat.testBit_lt_two_pow ((maskFor5_lt5 B).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
                rw [this] at h0; exact Bool.noConfusion h0
              have hm : (⟨i, hi5⟩ : Fin 5) ∈ B := by
                have := mem_bitSet (n := 5) (m := maskFor B) (i := ⟨i, hi5⟩)
                rw [bitSet_maskFor] at this; exact this.mpr h0
              simp only [mem_bitSet.mp (hBK hm), Bool.and_true]
          rw [← hand]; exact Nat.and_le_right
        have hne_m : maskFor B ≠ kMask s := fun heq => hBne (by rw [← bitSet_maskFor B, heq])
        omega
      have hkM_le : kMask s ≤ 31 := by
        rcases hkM_cases s with ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩ | ⟨_, _, _, _, _, _, hkm, _⟩
        · rw [hkm]; decide
        · rw [hkm]; decide
        · rw [hkm]; decide
        · rw [hkm]; decide
        · rw [hkm]
      have hBlt31 : maskFor B < 31 := hlt_kM.trans_le hkM_le
      refine ⟨hBlt31, ?_⟩
      have hsup : (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W (maskFor B)).testBit h = true := by
        have hvx : ∀ x : V,
            (match x.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8 | 9 => c9 | 10 => c10 | 11 => c11 | _ => c12).testBit h = true ∨
            (W (maskFor B) x.val).testBit h = true := by
          intro x
          by_cases hx : ∃ y ∈ St, Cvr H y x
          · exact Or.inl ((hc s x).mpr hx)
          · right
            have hxu : x ∈ uncovered H St := by
              simp only [uncovered, mem_filter, mem_univ, true_and]
              intro y hy hcv; exact hx ⟨y, hy, hcv⟩
            have hxs := hunc hxu
            have hnotK : ¬ Kset s ⊆ B := fun hsub => hBne (Finset.Subset.antisymm hBK hsub)
            simp only [supply, ite_eq_right hnotK, Finset.inter_eq_left.mpr hBK, mem_filter, mem_univ, true_and] at hxs
            exact hxs
        rw [sup13W_bit]
        exact ⟨hvx 0, hvx 1, hvx 2, hvx 3, hvx 4, hvx 5, hvx 6, hvx 7, hvx 8, hvx 9, hvx 10, hvx 11, hvx 12⟩
      have hgb := hguard_b s (maskFor B) hlt_kM
      have hf := hfull_bit s
      set b := maskFor B
      interval_cases b
      · change nr0.testBit _ ≠ true; dsimp only [nr0]; rw [ne_eq, xor_full_bit5 hf]; exact not_not.mpr hsup
      · change nr1.testBit _ ≠ true; dsimp only [nr1]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.1 (by decide)⟩
      · change nr2.testBit _ ≠ true; dsimp only [nr2]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.1 (by decide)⟩
      · change nr3.testBit _ ≠ true; dsimp only [nr3]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.1 (by decide)⟩
      · change nr4.testBit _ ≠ true; dsimp only [nr4]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.1 (by decide)⟩
      · change nr5.testBit _ ≠ true; dsimp only [nr5]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.1 (by decide)⟩
      · change nr6.testBit _ ≠ true; dsimp only [nr6]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.1 (by decide)⟩
      · change nr7.testBit _ ≠ true; dsimp only [nr7]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr8.testBit _ ≠ true; dsimp only [nr8]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr9.testBit _ ≠ true; dsimp only [nr9]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr10.testBit _ ≠ true; dsimp only [nr10]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr11.testBit _ ≠ true; dsimp only [nr11]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr12.testBit _ ≠ true; dsimp only [nr12]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr13.testBit _ ≠ true; dsimp only [nr13]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr14.testBit _ ≠ true; dsimp only [nr14]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.1 (by decide)⟩
      · change nr15.testBit _ ≠ true; dsimp only [nr15]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr16.testBit _ ≠ true; dsimp only [nr16]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr17.testBit _ ≠ true; dsimp only [nr17]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr18.testBit _ ≠ true; dsimp only [nr18]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr19.testBit _ ≠ true; dsimp only [nr19]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr20.testBit _ ≠ true; dsimp only [nr20]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr21.testBit _ ≠ true; dsimp only [nr21]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr22.testBit _ ≠ true; dsimp only [nr22]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr23.testBit _ ≠ true; dsimp only [nr23]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr24.testBit _ ≠ true; dsimp only [nr24]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr25.testBit _ ≠ true; dsimp only [nr25]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr26.testBit _ ≠ true; dsimp only [nr26]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr27.testBit _ ≠ true; dsimp only [nr27]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr28.testBit _ ≠ true; dsimp only [nr28]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr29.testBit _ ≠ true; dsimp only [nr29]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
      · change nr30.testBit _ ≠ true; dsimp only [nr30]; rw [ne_eq, xor_full_bit5 hf, not_not, w5L, natLand_bit]; exact ⟨hsup, hgb.2.2.2 (by decide)⟩
    have hSt_sup : ∀ (s : Fin S) (C : ℕ), C < 31 → bitSet 5 C ⊆ Kset s → (rawFit C).testBit (s.val * G + g) = true →
        St ⊆ supply s (bitSet 5 C) := by
      intro s C hC31 hCK hrf
      simp only [supply]
      by_cases hK : Kset s ⊆ bitSet 5 C
      · rw [ite_eq_left hK]; exact subset_univ _
      · rw [ite_eq_right hK, Finset.inter_eq_left.mpr hCK, maskFor_bitSet (by omega : C < 2 ^ 5)]
        intro y hy
        simp only [mem_filter, mem_univ, true_and]
        exact (hfit s C hC31).mp hrf y hy
    have hslot : ∀ s : Fin S,
        ∃ opt : Finset (Finset (Fin 5)), opt.Nonempty ∧
          (∀ C ∈ opt, C ⊆ Kset s ∧ St ⊆ supply s C ∧ C.card = cost s) ∧
          (∀ B C, B ⊆ Kset s → C ∈ opt → uncovered H St ⊆ supply s B → B ∪ C ≠ Kset s → ∃ D ∈ opt, Improves B C D) := by
      intro s
      set h := s.val * G + g
      have hf := hfull_bit s
      rcases hcost_p s with ⟨hcv, hp0⟩ | ⟨hcv, hp1⟩ | ⟨hcv, hp2⟩ | ⟨hcv, hp3⟩ | ⟨hcv, hp4⟩ | ⟨hcv, hk5t⟩
      · rcases (by simpa only [p0, w5L, natLand_bit] using hp0) with ⟨hrf0, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30⟩
        refine ⟨{∅}, singleton_nonempty _, ?_, ?_⟩
        · intro C hC
          rw [mem_singleton.mp hC]
          refine ⟨empty_subset _, ?_, by simp [hcv]⟩
          have h0eq : (∅ : Finset (Fin 5)) = bitSet 5 0 := by decide
          rw [h0eq]; exact hSt_sup s 0 (by decide) (by rw [← h0eq]; exact empty_subset _) hrf0
        · intro B C hBK hC hunc hne
          rw [mem_singleton.mp hC, union_empty] at hne
          obtain ⟨hB31, hnrB⟩ := hnr_false s B hBK hne hunc
          set b := maskFor B
          interval_cases b <;> contradiction
      · obtain ⟨U, hUne, hUa, hUex⟩ := pass5_ok_r1 hf hp1
        refine ⟨U.image (bitSet 5), hUne.image _, ?_, ?_⟩
        · intro C' hC'
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hcardC : (bitSet 5 C).card = 1 ∧ C < 31 := card_bitSet5_r1 hCin
          have hCK_rf : bitSet 5 C ⊆ Kset s ∧ (rawFit C).testBit h = true := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl | rfl
            · exact ⟨hC_sub_K s 1 (Or.inl (by decide)), haC⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 2 (Or.inr (Or.inl ⟨by decide, g'⟩)), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 4 (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 8 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 16 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
          exact ⟨hCK_rf.1, hSt_sup s C hcardC.2 hCK_rf.1 hCK_rf.2, by rw [hcardC.1, hcv]⟩
        · intro B C' hBK hC' hunc hne
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hCK : bitSet 5 C ⊆ Kset s := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl | rfl
            · exact hC_sub_K s 1 (Or.inl (by decide))
            · exact hC_sub_K s 2 (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩))
            · exact hC_sub_K s 4 (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 8 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 16 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
          have hBne : B ≠ Kset s := fun heq => hne (by rw [heq, Finset.union_eq_left.mpr hCK])
          obtain ⟨hB31, hnrB⟩ := hnr_false s B hBK hBne hunc
          rcases hUex C hCU (maskFor B) hB31 hnrB with hfull | ⟨D, hDU, himp⟩
          · exact absurd (hunion_K s B C hfull) hne
          · exact ⟨bitSet 5 D, mem_image_of_mem _ hDU, by simpa only [bitSet_maskFor] using maskImprove5_iff himp⟩
      · obtain ⟨U, hUne, hUa, hUex⟩ := pass5_ok_r2 hf hp2
        refine ⟨U.image (bitSet 5), hUne.image _, ?_, ?_⟩
        · intro C' hC'
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hcardC : (bitSet 5 C).card = 2 ∧ C < 31 := card_bitSet5_r2 hCin
          have hCK_rf : bitSet 5 C ⊆ Kset s ∧ (rawFit C).testBit h = true := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 3 (Or.inr (Or.inl ⟨by decide, g'⟩)), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 5 (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 6 (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 9 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 10 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 12 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 17 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 18 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 20 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 24 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
          exact ⟨hCK_rf.1, hSt_sup s C hcardC.2 hCK_rf.1 hCK_rf.2, by rw [hcardC.1, hcv]⟩
        · intro B C' hBK hC' hunc hne
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hCK : bitSet 5 C ⊆ Kset s := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hC_sub_K s 3 (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩))
            · exact hC_sub_K s 5 (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 6 (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 9 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 10 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 12 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 17 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 18 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 20 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 24 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
          have hBne : B ≠ Kset s := fun heq => hne (by rw [heq, Finset.union_eq_left.mpr hCK])
          obtain ⟨hB31, hnrB⟩ := hnr_false s B hBK hBne hunc
          rcases hUex C hCU (maskFor B) hB31 hnrB with hfull | ⟨D, hDU, himp⟩
          · exact absurd (hunion_K s B C hfull) hne
          · exact ⟨bitSet 5 D, mem_image_of_mem _ hDU, by simpa only [bitSet_maskFor] using maskImprove5_iff himp⟩
      · obtain ⟨U, hUne, hUa, hUex⟩ := pass5_ok_r3 hf hp3
        refine ⟨U.image (bitSet 5), hUne.image _, ?_, ?_⟩
        · intro C' hC'
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hcardC : (bitSet 5 C).card = 3 ∧ C < 31 := card_bitSet5_r3 hCin
          have hCK_rf : bitSet 5 C ⊆ Kset s ∧ (rawFit C).testBit h = true := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 7 (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 11 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 13 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 14 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 19 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 21 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 22 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 25 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 26 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 28 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
          exact ⟨hCK_rf.1, hSt_sup s C hcardC.2 hCK_rf.1 hCK_rf.2, by rw [hcardC.1, hcv]⟩
        · intro B C' hBK hC' hunc hne
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hCK : bitSet 5 C ⊆ Kset s := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hC_sub_K s 7 (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩)))
            · exact hC_sub_K s 11 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 13 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 14 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 19 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 21 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 22 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 25 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 26 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 28 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
          have hBne : B ≠ Kset s := fun heq => hne (by rw [heq, Finset.union_eq_left.mpr hCK])
          obtain ⟨hB31, hnrB⟩ := hnr_false s B hBK hBne hunc
          rcases hUex C hCU (maskFor B) hB31 hnrB with hfull | ⟨D, hDU, himp⟩
          · exact absurd (hunion_K s B C hfull) hne
          · exact ⟨bitSet 5 D, mem_image_of_mem _ hDU, by simpa only [bitSet_maskFor] using maskImprove5_iff himp⟩
      · obtain ⟨U, hUne, hUa, hUex⟩ := pass5_ok_r4 hf hp4
        refine ⟨U.image (bitSet 5), hUne.image _, ?_, ?_⟩
        · intro C' hC'
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hcardC : (bitSet 5 C).card = 4 ∧ C < 31 := card_bitSet5_r4 hCin
          have hCK_rf : bitSet 5 C ⊆ Kset s ∧ (rawFit C).testBit h = true := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl | rfl
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 15 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 23 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 27 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 29 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
            · obtain ⟨r, g'⟩ := natLand_bit.mp haC; exact ⟨hC_sub_K s 30 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, g'⟩)))), r⟩
          exact ⟨hCK_rf.1, hSt_sup s C hcardC.2 hCK_rf.1 hCK_rf.2, by rw [hcardC.1, hcv]⟩
        · intro B C' hBK hC' hunc hne
          obtain ⟨C, hCU, rfl⟩ := mem_image.mp hC'
          obtain ⟨hCin, haC⟩ := hUa C hCU
          have hCK : bitSet 5 C ⊆ Kset s := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hCin
            rcases hCin with rfl | rfl | rfl | rfl | rfl
            · exact hC_sub_K s 15 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 23 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 27 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 29 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
            · exact hC_sub_K s 30 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, (natLand_bit.mp haC).2⟩))))
          have hBne : B ≠ Kset s := fun heq => hne (by rw [heq, Finset.union_eq_left.mpr hCK])
          obtain ⟨hB31, hnrB⟩ := hnr_false s B hBK hBne hunc
          rcases hUex C hCU (maskFor B) hB31 hnrB with hfull | ⟨D, hDU, himp⟩
          · exact absurd (hunion_K s B C hfull) hne
          · exact ⟨bitSet 5 D, mem_image_of_mem _ hDU, by simpa only [bitSet_maskFor] using maskImprove5_iff himp⟩
      · have hks5 : ks s = 5 := by
          rcases hkM_cases s with ⟨_, _, _, _, h5, _, _, _⟩ | ⟨_, _, _, _, h5, _, _, _⟩ | ⟨_, _, _, _, h5, _, _, _⟩ | ⟨_, _, _, _, h5, _, _, _⟩ | ⟨_, _, _, _, _, hks, _, _⟩
          · rw [h5] at hk5t; exact Bool.noConfusion hk5t
          · rw [h5] at hk5t; exact Bool.noConfusion hk5t
          · rw [h5] at hk5t; exact Bool.noConfusion hk5t
          · rw [h5] at hk5t; exact Bool.noConfusion hk5t
          · exact hks
        refine ⟨{Kset s}, singleton_nonempty _, ?_, ?_⟩
        · intro C hC
          rw [mem_singleton.mp hC]
          exact ⟨Subset.rfl, by simp only [supply, Subset.rfl, ite_true]; exact subset_univ _, by rw [hKcard s, hks5, hcv]⟩
        · intro B C hBK hC _ hne
          rw [mem_singleton.mp hC, Finset.union_eq_right.mpr hBK] at hne
          exact absurd rfl hne
    choose opt hne hopt hex using hslot
    exact ⟨opt, cost, hne, hopt, hex, by rw [← hlim g hg]; exact hcost_sum⟩
  have hall_states : ∀ St : Finset V,
      ∃ (opt : Fin S → Finset (Finset (Fin 5))) (cost : Fin S → ℕ),
        (∀ s, (opt s).Nonempty) ∧
        (∀ s C, C ∈ opt s → C ⊆ Kset s ∧ St ⊆ supply s C ∧ C.card = cost s) ∧
        (∀ s B C, B ⊆ Kset s → C ∈ opt s → uncovered H St ⊆ supply s B → B ∪ C ≠ Kset s → ∃ D ∈ opt s, Improves B C D) ∧
        (∑ s : Fin S, lane32 (swarC.getD s.val 0) g * cost s ≤ lane32 swarM g * St.card) := by
    intro St
    by_cases h0 : St.card = 0
    · have hSt : St = ∅ := card_eq_zero.mp h0
      subst hSt
      have hchk0' : checkStateW5 G S fullG fullT k1 k2 k3 k4 k5 W swarC gm (Nat.add gm 0) 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ => fullT) = true := by
        simpa [Nat.add_zero] using hchk0
      exact hstate ∅ 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ => fullT)
        (fun g' _ => by simp [lane32]) (by decide)
        (fun s x => by constructor <;> intro hx; fin_cases x <;> simp at hx; rcases hx with ⟨y, hy, _⟩; exact absurd hy (notMem_empty y))
        (fun s C _ => by simp [hfull_bit s]) hchk0'
    · by_cases h1 : St.card = 1
      · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
        have hchk1i := allL1_true hchk1 i.val i.isLt
        exact hstate {i} 1 swarM (N i.val 0) (N i.val 1) (N i.val 2) (N i.val 3) (N i.val 4) (N i.val 5) (N i.val 6)
          (N i.val 7) (N i.val 8) (N i.val 9) (N i.val 10) (N i.val 11) (N i.val 12) (fun C => W C i.val)
          (fun g' _ => by simp) (by decide)
          (fun s x => by
            have hxN : (match x.val with | 0 => N i.val 0 | 1 => N i.val 1 | 2 => N i.val 2 | 3 => N i.val 3 | 4 => N i.val 4 | 5 => N i.val 5 | 6 => N i.val 6 | 7 => N i.val 7 | 8 => N i.val 8 | 9 => N i.val 9 | 10 => N i.val 10 | 11 => N i.val 11 | _ => N i.val 12) = N i.val x.val := by fin_cases x <;> rfl
            rw [hxN, hN_bit s i x]; simp)
          (fun s C _ => by simp) hchk1i
      · by_cases h2 : St.card = 2
        · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
          obtain ⟨i, j, hij, hpair⟩ : ∃ i j : V, i.val < j.val ∧ ({a, b} : Finset V) = {i, j} := by
            by_cases hlt : a.val < b.val
            · exact ⟨a, b, hlt, rfl⟩
            · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h); exact ⟨b, a, by omega, pair_comm a b⟩
          rw [hpair]
          have hchk2ij := allL2_true hchk2 i.val j.val hij j.isLt
          have hcard2 : ({i, j} : Finset V).card = 2 := by rw [← hpair]; exact card_pair hab
          rw [hcard2]
          exact hstate {i, j} 2 (Nat.shiftLeft swarM 1)
            (w5O (N i.val 0) (N j.val 0)) (w5O (N i.val 1) (N j.val 1)) (w5O (N i.val 2) (N j.val 2))
            (w5O (N i.val 3) (N j.val 3)) (w5O (N i.val 4) (N j.val 4)) (w5O (N i.val 5) (N j.val 5))
            (w5O (N i.val 6) (N j.val 6)) (w5O (N i.val 7) (N j.val 7)) (w5O (N i.val 8) (N j.val 8))
            (w5O (N i.val 9) (N j.val 9)) (w5O (N i.val 10) (N j.val 10)) (w5O (N i.val 11) (N j.val 11))
            (w5O (N i.val 12) (N j.val 12)) (fun C => w5L (W C i.val) (W C j.val))
            (fun g' hg' => lane32_shl1_of_lt (fun k hk => by have := (hstat k hk).2.1; omega) g' hg') (by decide)
            (fun s x => by
              have hxN : (match x.val with | 0 => w5O (N i.val 0) (N j.val 0) | 1 => w5O (N i.val 1) (N j.val 1) | 2 => w5O (N i.val 2) (N j.val 2) | 3 => w5O (N i.val 3) (N j.val 3) | 4 => w5O (N i.val 4) (N j.val 4) | 5 => w5O (N i.val 5) (N j.val 5) | 6 => w5O (N i.val 6) (N j.val 6) | 7 => w5O (N i.val 7) (N j.val 7) | 8 => w5O (N i.val 8) (N j.val 8) | 9 => w5O (N i.val 9) (N j.val 9) | 10 => w5O (N i.val 10) (N j.val 10) | 11 => w5O (N i.val 11) (N j.val 11) | _ => w5O (N i.val 12) (N j.val 12)) = w5O (N i.val x.val) (N j.val x.val) := by fin_cases x <;> rfl
              rw [hxN, w5O, natLor_bit, hN_bit s i x, hN_bit s j x]; simp)
            (fun s C _ => by simp [w5L]) hchk2ij
        · by_cases h3 : St.card = 3
          · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h3
            have hsort : ∃ i j k : V, i.val < j.val ∧ j.val < k.val ∧ ({a, b, c} : Finset V) = {i, j, k} := by
              have hne_ab : a.val ≠ b.val := fun h => hab (Fin.ext h)
              have hne_ac : a.val ≠ c.val := fun h => hac (Fin.ext h)
              have hne_bc : b.val ≠ c.val := fun h => hbc (Fin.ext h)
              by_cases h1 : a.val < b.val
              · by_cases h2 : b.val < c.val
                · exact ⟨a, b, c, h1, h2, rfl⟩
                · by_cases h3 : a.val < c.val
                  · exact ⟨a, c, b, h3, by omega, by ext x; simp; tauto⟩
                  · exact ⟨c, a, b, by omega, h1, by ext x; simp; tauto⟩
              · by_cases h2 : a.val < c.val
                · exact ⟨b, a, c, by omega, h2, by ext x; simp; tauto⟩
                · by_cases h3 : b.val < c.val
                  · exact ⟨b, c, a, h3, by omega, by ext x; simp; tauto⟩
                  · exact ⟨c, b, a, by omega, by omega, by ext x; simp; tauto⟩
            obtain ⟨i, j, k, hij, hjk, htri⟩ := hsort
            rw [htri]
            have hcard3 : ({i, j, k} : Finset V).card = 3 := by rw [← htri]; exact h3
            rw [hcard3]
            have hchk3ijk := allL3_true hchk3 i.val j.val k.val hij hjk k.isLt
            exact hstate {i, j, k} 3 (Nat.add swarM (Nat.shiftLeft swarM 1))
              (w5O (w5O (N i.val 0) (N j.val 0)) (N k.val 0)) (w5O (w5O (N i.val 1) (N j.val 1)) (N k.val 1))
              (w5O (w5O (N i.val 2) (N j.val 2)) (N k.val 2)) (w5O (w5O (N i.val 3) (N j.val 3)) (N k.val 3))
              (w5O (w5O (N i.val 4) (N j.val 4)) (N k.val 4)) (w5O (w5O (N i.val 5) (N j.val 5)) (N k.val 5))
              (w5O (w5O (N i.val 6) (N j.val 6)) (N k.val 6)) (w5O (w5O (N i.val 7) (N j.val 7)) (N k.val 7))
              (w5O (w5O (N i.val 8) (N j.val 8)) (N k.val 8)) (w5O (w5O (N i.val 9) (N j.val 9)) (N k.val 9))
              (w5O (w5O (N i.val 10) (N j.val 10)) (N k.val 10)) (w5O (w5O (N i.val 11) (N j.val 11)) (N k.val 11))
              (w5O (w5O (N i.val 12) (N j.val 12)) (N k.val 12))
              (fun C => w5L (w5L (W C i.val) (W C j.val)) (W C k.val))
              (fun g' hg' => by
                have hs1 := lane32_shl1_of_lt (G := G) (a := swarM) (fun m hm => by have := (hstat m hm).2.1; omega)
                change lane32 (_ + _) g' = _
                rw [lane32_add_of_lt (a := swarM) (b := Nat.shiftLeft swarM 1) (fun m hm => by rw [hs1 m hm]; have := (hstat m hm).2.1; omega) g' hg', hs1 g' hg']
                omega)
              (by decide)
              (fun s x => by
                have hxN : (match x.val with | 0 => w5O (w5O (N i.val 0) (N j.val 0)) (N k.val 0) | 1 => w5O (w5O (N i.val 1) (N j.val 1)) (N k.val 1) | 2 => w5O (w5O (N i.val 2) (N j.val 2)) (N k.val 2) | 3 => w5O (w5O (N i.val 3) (N j.val 3)) (N k.val 3) | 4 => w5O (w5O (N i.val 4) (N j.val 4)) (N k.val 4) | 5 => w5O (w5O (N i.val 5) (N j.val 5)) (N k.val 5) | 6 => w5O (w5O (N i.val 6) (N j.val 6)) (N k.val 6) | 7 => w5O (w5O (N i.val 7) (N j.val 7)) (N k.val 7) | 8 => w5O (w5O (N i.val 8) (N j.val 8)) (N k.val 8) | 9 => w5O (w5O (N i.val 9) (N j.val 9)) (N k.val 9) | 10 => w5O (w5O (N i.val 10) (N j.val 10)) (N k.val 10) | 11 => w5O (w5O (N i.val 11) (N j.val 11)) (N k.val 11) | _ => w5O (w5O (N i.val 12) (N j.val 12)) (N k.val 12)) = w5O (w5O (N i.val x.val) (N j.val x.val)) (N k.val x.val) := by fin_cases x <;> rfl
                rw [hxN, w5O, natLor_bit, natLor_bit, hN_bit s i x, hN_bit s j x, hN_bit s k x]; simp [or_assoc])
              (fun s C _ => by simp [w5L, and_assoc]) hchk3ijk
          · have hge4 : 4 ≤ St.card := by omega
            refine ⟨fun s => {Kset s}, fun s => (Kset s).card, fun s => singleton_nonempty _, ?_, ?_, ?_⟩
            · intro s C hC; rw [mem_singleton.mp hC]; exact ⟨Subset.rfl, by simp only [supply, Subset.rfl, ite_true]; exact subset_univ _, rfl⟩
            · intro s B C hBK hC _ hne; rw [mem_singleton.mp hC, Finset.union_eq_right.mpr hBK] at hne; exact absurd rfl hne
            · rw [hsumK_eq, Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ hge4
  choose opt cost hne hopt hex hbud using hall_states
  let grp (s : Fin S) : PaletteGroup 5 H :=
    { K := Kset s
      options := fun St => opt St s
      supply := supply s
      nonempty := fun St => hne St s
      within := fun St C hC => (hopt St s C hC).1
      state_supply := fun St C hC => (hopt St s C hC).2.1
      mono := hsupply_mono s
      exchange := fun St B C hBK hC hunc hne' => hex St s B C hBK hC hunc hne' }
  apply palette_transfer (ι := Σ s : Fin S, Fin (lane32 (swarC.getD s.val 0) g))
    (fun j => grp j.1) (lane32 swarM g) hMpos
  · simp only [grp, Fintype.sum_sigma, sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; exact hsumK_eq
  · intro St C hC
    have hcard_eq : ∀ j : (Σ s : Fin S, Fin (lane32 (swarC.getD s.val 0) g)), (C j).card = cost St j.1 :=
      fun j => (hopt St j.1 (C j) (hC j)).2.2
    simp only [hcard_eq, Fintype.sum_sigma, sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hbud St

end

end Vizing13

end
