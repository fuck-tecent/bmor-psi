import Conjectures.Tfc.Route255.Linearize
import Conjectures.Tfc.Tf076.GroundEmbed
import Conjectures.Tfc.Tf076.RefBoostData

namespace Tf076RefBoost

open MeasureTheory Real Set Filter Topology
open scoped ENNReal BigOperators
open Route255Helpers Route255Banach Route255CertData Route255Cert Route255Linearize
open Tf076RefBoostData

/-! ### Section 1: List L1 Combinator Soundness -/

lemma l1List_eq_sum (L : List Int) (k : ℕ) :
    (l1List k L : ℝ) = ∑ i ∈ Finset.range L.length, ((k + i : ℝ) + 1) * |(getListI L i : ℝ)| := by
  induction L generalizing k with
  | nil => simp [l1List]
  | cons a as ih =>
    rw [l1List, List.length_cons, Finset.sum_range_succ']
    push_cast
    rw [ih (k + 1)]
    have h0 : getListI (a :: as) 0 = a := rfl
    rw [h0, add_zero]
    have hshift : ∑ i ∈ Finset.range as.length, (((k + 1 : ℕ) : ℝ) + (i : ℝ) + 1) * |(getListI as i : ℝ)| =
        ∑ i ∈ Finset.range as.length, ((k : ℝ) + ((i : ℝ) + 1) + 1) * |(getListI (a :: as) (i + 1) : ℝ)| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : getListI (a :: as) (i + 1) = getListI as i := rfl
      rw [hs]; push_cast; ring
    rw [hshift]; ring

lemma l1Norm_ofU_le_l1List {A : List Int} {D : ℕ} {B : Int}
    (hD : 0 < D) (h : l1List 0 A ≤ B) :
    l1Norm (ofU A D) ≤ (B : ℝ) / (D : ℝ) := by
  rw [l1Norm_eq_finset_sum A.length (fun k hk => ofU_eq_zero_of_ge A D hk)]
  have hsum : ∑ k ∈ Finset.range A.length, |ofU A D k| = (l1List 0 A : ℝ) / (D : ℝ) := by
    rw [l1List_eq_sum A 0, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [ofU]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
      abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ))]
    simp only [Nat.cast_zero, zero_add]
  rw [hsum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma headD_eq_getListI (L : List Int) : L.headD 0 = getListI L 0 := by
  cases L <;> rfl

lemma getListI_tail (L : List Int) (i : ℕ) : getListI L.tail i = getListI L (i + 1) := by
  cases L <;> rfl

lemma zipDiffL1_eq_sum (sA sB : Int) (fuel k : ℕ) (as bs : List Int)
    (hf : as.length ≤ fuel) (hf2 : bs.length ≤ fuel) :
    (zipDiffL1 sA sB fuel k as bs : ℝ) =
      ∑ i ∈ Finset.range fuel,
        ((k + i : ℝ) + 1) * |(sA : ℝ) * (getListI as i : ℝ) - (sB : ℝ) * (getListI bs i : ℝ)| := by
  induction fuel generalizing k as bs with
  | zero =>
    simp [zipDiffL1]
  | succ n ih =>
    cases as with
    | nil =>
      cases bs with
      | nil =>
        simp only [zipDiffL1, Int.cast_zero]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : getListI [] i = 0 := by simp [getListI]
        rw [h1]; simp
      | cons b bs' =>
        dsimp only [zipDiffL1]
        rw [Finset.sum_range_succ']
        simp only [List.headD_nil, List.tail_nil, List.headD_cons, List.tail_cons]
        push_cast
        rw [ih (k + 1) [] bs' (by simp) (by simpa using hf2)]
        have h0a : getListI [] 0 = 0 := rfl
        have h0b : getListI (b :: bs') 0 = b := rfl
        rw [h0a, h0b, add_zero, Int.cast_zero]
        have hsh : ∑ i ∈ Finset.range n,
              (((k + 1 : ℕ) : ℝ) + (i : ℝ) + 1) * |(sA : ℝ) * (getListI [] i : ℝ) - (sB : ℝ) * (getListI bs' i : ℝ)| =
            ∑ i ∈ Finset.range n,
              ((k : ℝ) + ((i : ℝ) + 1) + 1) * |(sA : ℝ) * (getListI [] (i + 1) : ℝ) - (sB : ℝ) * (getListI (b :: bs') (i + 1) : ℝ)| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : getListI [] i = 0 := by simp [getListI]
          have h2 : getListI [] (i + 1) = 0 := by simp [getListI]
          have h3 : getListI (b :: bs') (i + 1) = getListI bs' i := rfl
          rw [h1, h2, h3]; push_cast; ring
        rw [hsh]; ring
    | cons a as' =>
      dsimp only [zipDiffL1]
      rw [Finset.sum_range_succ']
      simp only [List.headD_cons, List.tail_cons]
      push_cast
      have htl : bs.tail.length ≤ n := by cases bs <;> simp at hf2 ⊢ <;> omega
      rw [ih (k + 1) as' bs.tail (by simpa using hf) htl]
      rw [headD_eq_getListI bs]
      have h0a : getListI (a :: as') 0 = a := rfl
      rw [h0a, add_zero]
      have hsh : ∑ i ∈ Finset.range n,
            (((k + 1 : ℕ) : ℝ) + (i : ℝ) + 1) * |(sA : ℝ) * (getListI as' i : ℝ) - (sB : ℝ) * (getListI bs.tail i : ℝ)| =
          ∑ i ∈ Finset.range n,
            ((k : ℝ) + ((i : ℝ) + 1) + 1) * |(sA : ℝ) * (getListI (a :: as') (i + 1) : ℝ) - (sB : ℝ) * (getListI bs (i + 1) : ℝ)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [getListI_tail bs i]
        have ha : getListI (a :: as') (i + 1) = getListI as' i := rfl
        rw [ha]; push_cast; ring
      rw [hsh]; ring

lemma zip3L1_eq_sum (s1 s2 s3 : Int) (fuel k : ℕ) (as bs cs : List Int)
    (hf1 : as.length ≤ fuel) (hf2 : bs.length ≤ fuel) (hf3 : cs.length ≤ fuel) :
    (zip3L1 s1 s2 s3 fuel k as bs cs : ℝ) =
      ∑ i ∈ Finset.range fuel,
        ((k + i : ℝ) + 1) *
          |(s1 : ℝ) * (getListI as i : ℝ) + (s2 : ℝ) * (getListI bs i : ℝ) + (s3 : ℝ) * (getListI cs i : ℝ)| := by
  induction fuel generalizing k as bs cs with
  | zero => simp [zip3L1]
  | succ n ih =>
    have hstep : ∀ (hne : ¬ (as = [] ∧ bs = [] ∧ cs = [])),
        (zip3L1 s1 s2 s3 (n + 1) k as bs cs : ℝ) =
        ((k : ℝ) + 1) * |(s1 : ℝ) * (as.headD 0 : ℝ) + (s2 : ℝ) * (bs.headD 0 : ℝ) + (s3 : ℝ) * (cs.headD 0 : ℝ)| +
          (zip3L1 s1 s2 s3 n (k + 1) as.tail bs.tail cs.tail : ℝ) := by
      intro hne
      cases as with
      | nil =>
        cases bs with
        | nil =>
          cases cs with
          | nil => exact absurd ⟨rfl, rfl, rfl⟩ hne
          | cons c cs' => simp [zip3L1]
        | cons b bs' => simp [zip3L1]
      | cons a as' => simp [zip3L1]
    by_cases hnil : as = [] ∧ bs = [] ∧ cs = []
    · rcases hnil with ⟨rfl, rfl, rfl⟩
      simp only [zip3L1, Int.cast_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : getListI [] i = 0 := by simp [getListI]
      rw [h0]; simp
    · rw [hstep hnil, Finset.sum_range_succ']
      have h1 : as.tail.length ≤ n := by cases as <;> simp at hf1 ⊢ <;> omega
      have h2 : bs.tail.length ≤ n := by cases bs <;> simp at hf2 ⊢ <;> omega
      have h3 : cs.tail.length ≤ n := by cases cs <;> simp at hf3 ⊢ <;> omega
      rw [ih (k + 1) as.tail bs.tail cs.tail h1 h2 h3,
        headD_eq_getListI as, headD_eq_getListI bs, headD_eq_getListI cs, Nat.cast_zero, add_zero]
      have hsh : ∑ i ∈ Finset.range n,
            (((k + 1 : ℕ) : ℝ) + (i : ℝ) + 1) * |(s1 : ℝ) * (getListI as.tail i : ℝ) + (s2 : ℝ) * (getListI bs.tail i : ℝ) + (s3 : ℝ) * (getListI cs.tail i : ℝ)| =
          ∑ i ∈ Finset.range n,
            ((k : ℝ) + ((i + 1 : ℕ) : ℝ) + 1) * |(s1 : ℝ) * (getListI as (i + 1) : ℝ) + (s2 : ℝ) * (getListI bs (i + 1) : ℝ) + (s3 : ℝ) * (getListI cs (i + 1) : ℝ)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [getListI_tail as i, getListI_tail bs i, getListI_tail cs i]
        push_cast; ring
      rw [hsh]; ring

lemma zipF1_eq_sum (fuel k : ℕ) (as bs cs : List Int)
    (hf1 : as.length ≤ fuel) (hf2 : bs.length ≤ fuel) (hf3 : cs.length ≤ fuel) :
    (zipF1 fuel k as bs cs : ℝ) =
      ∑ i ∈ Finset.range fuel,
        |((k + i : ℝ) + 1) * (256 * (getListI as i : ℝ) + (getListI bs i : ℝ)) - 320 * (getListI cs i : ℝ)| := by
  induction fuel generalizing k as bs cs with
  | zero => simp [zipF1]
  | succ n ih =>
    have hstep : ∀ (hne : ¬ (as = [] ∧ bs = [] ∧ cs = [])),
        (zipF1 (n + 1) k as bs cs : ℝ) =
        |((k : ℝ) + 1) * (256 * (as.headD 0 : ℝ) + (bs.headD 0 : ℝ)) - 320 * (cs.headD 0 : ℝ)| +
          (zipF1 n (k + 1) as.tail bs.tail cs.tail : ℝ) := by
      intro hne
      cases as with
      | nil =>
        cases bs with
        | nil =>
          cases cs with
          | nil => exact absurd ⟨rfl, rfl, rfl⟩ hne
          | cons c cs' => simp [zipF1]
        | cons b bs' => simp [zipF1]
      | cons a as' => simp [zipF1]
    by_cases hnil : as = [] ∧ bs = [] ∧ cs = []
    · rcases hnil with ⟨rfl, rfl, rfl⟩
      simp only [zipF1, Int.cast_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : getListI [] i = 0 := by simp [getListI]
      rw [h0]; simp
    · rw [hstep hnil, Finset.sum_range_succ']
      have h1 : as.tail.length ≤ n := by cases as <;> simp at hf1 ⊢ <;> omega
      have h2 : bs.tail.length ≤ n := by cases bs <;> simp at hf2 ⊢ <;> omega
      have h3 : cs.tail.length ≤ n := by cases cs <;> simp at hf3 ⊢ <;> omega
      rw [ih (k + 1) as.tail bs.tail cs.tail h1 h2 h3,
        headD_eq_getListI as, headD_eq_getListI bs, headD_eq_getListI cs, Nat.cast_zero, add_zero]
      have hsh : ∑ i ∈ Finset.range n,
            |(((k + 1 : ℕ) : ℝ) + (i : ℝ) + 1) * (256 * (getListI as.tail i : ℝ) + (getListI bs.tail i : ℝ)) - 320 * (getListI cs.tail i : ℝ)| =
          ∑ i ∈ Finset.range n,
            |((k : ℝ) + ((i + 1 : ℕ) : ℝ) + 1) * (256 * (getListI as (i + 1) : ℝ) + (getListI bs (i + 1) : ℝ)) - 320 * (getListI cs (i + 1) : ℝ)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [getListI_tail as i, getListI_tail bs i, getListI_tail cs i]
        push_cast; ring_nf
      rw [hsh]; ring

lemma l1Norm_sub_ofU_le_zip (A B : List Int) (D₁ D₂ sA sB fuel : ℕ) {bound : Int}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hsA : 0 < sA) (hbal : sA * D₁ = sB * D₂)
    (hf1 : A.length ≤ fuel) (hf2 : B.length ≤ fuel)
    (h : zipDiffL1 (sA : Int) (sB : Int) fuel 0 A B ≤ bound) :
    l1Norm (fun k => ofU A D₁ k - ofU B D₂ k) ≤ (bound : ℝ) / ((sA * D₁ : ℕ) : ℝ) := by
  have hsupp : ∀ k, fuel ≤ k → ofU A D₁ k - ofU B D₂ k = 0 := fun k hk => by
    rw [ofU_eq_zero_of_ge A D₁ (le_trans hf1 hk), ofU_eq_zero_of_ge B D₂ (le_trans hf2 hk), sub_self]
  rw [l1Norm_eq_finset_sum fuel hsupp]
  have hsum : ∑ k ∈ Finset.range fuel, |ofU A D₁ k - ofU B D₂ k| =
      (zipDiffL1 (sA : Int) (sB : Int) fuel 0 A B : ℝ) / ((sA * D₁ : ℕ) : ℝ) := by
    rw [zipDiffL1_eq_sum (sA : Int) (sB : Int) fuel 0 A B hf1 hf2, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.cast_zero, zero_add, Int.cast_natCast]
    dsimp only [ofU]
    have hD1ne : (D₁ : ℝ) ≠ 0 := by positivity
    have hD2ne : (D₂ : ℝ) ≠ 0 := by positivity
    have hsAne : (sA : ℝ) ≠ 0 := by positivity
    have hbalR : (sA : ℝ) * (D₁ : ℝ) = (sB : ℝ) * (D₂ : ℝ) := by exact_mod_cast hbal
    have heq : ((k : ℝ) + 1) * (getListI A k : ℝ) / (D₁ : ℝ) -
        ((k : ℝ) + 1) * (getListI B k : ℝ) / (D₂ : ℝ) =
        ((k : ℝ) + 1) * ((sA : ℝ) * (getListI A k : ℝ) - (sB : ℝ) * (getListI B k : ℝ)) /
          ((sA : ℝ) * (D₁ : ℝ)) := by
      rw [div_sub_div _ _ hD1ne hD2ne, div_eq_div_iff (mul_ne_zero hD1ne hD2ne) (mul_ne_zero hsAne hD1ne)]
      linear_combination -((k : ℝ) + 1) * (getListI B k : ℝ) * (D₁ : ℝ) * hbalR
    rw [heq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
      abs_of_pos (by positivity : (0 : ℝ) < (sA : ℝ) * (D₁ : ℝ))]
    push_cast; rfl
  rw [hsum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-! ### Section 2: High-Precision Reference Sequences and Newton Bootstrap -/

noncomputable abbrev z1Seq : ℕ → ℝ := ofU Az1 Dz1
noncomputable abbrev b1Seq : ℕ → ℝ := ofU Ab1 Db1
noncomputable abbrev y12Seq : ℕ → ℝ := ofU Ay12 Db1
noncomputable abbrev y13Seq : ℕ → ℝ := ofU Ay13 Db1
noncomputable abbrev y14Seq : ℕ → ℝ := ofU Ay14 Db1
noncomputable abbrev y15Seq : ℕ → ℝ := ofU Ay15 Db1
noncomputable abbrev y18Seq : ℕ → ℝ := ofU Ay18 Db1
noncomputable abbrev phiCertSeq : ℕ → ℝ := ofU Aphi Dphi
noncomputable abbrev v5Seq : ℕ → ℝ := ofU Av5 1024

lemma bmul_v_v4 : bmul vSeq v4Seq = v5Seq :=
  bmul_ofU Av Av4 (by decide) (by decide)

lemma l1Norm_v5Seq : l1Norm v5Seq ≤ 1 := by
  rw [← bmul_v_v4]
  have h := l1Norm_bmul_le (isL1_ofU Av 4) (isL1_ofU Av4 256)
  rw [l1Norm_vSeq', l1Norm_v4Seq'] at h
  linarith

lemma evalB_v5Seq (t : ISet) : evalB v5Seq t = (vFun t) ^ 5 := by
  rw [← bmul_v_v4, evalB_bmul (isL1_ofU Av 4) (isL1_ofU Av4 256), evalB_vSeq']
  have hv4 : evalB v4Seq t = (vFun t) ^ 4 := by
    have hv4_eq : v4Seq = ofU [42, 48, 27, 8, 1] 256 := rfl
    rw [hv4_eq, ← bpow_vSeq_four, evalB_bpow (isL1_ofU [2, 1] 4) t 4, evalB_vSeq]
  rw [hv4]; ring

lemma z1_norm_le : l1Norm z1Seq ≤ 2 / 10000000 :=
  le_trans (l1Norm_ofU_le_l1List (by decide : 0 < Dz1) cert_z1_norm) (by dsimp only [Dz1]; norm_num)

lemma b1_norm_le : l1Norm b1Seq ≤ 13 / 10 :=
  le_trans (l1Norm_ofU_le_l1List (by decide : 0 < Db1) cert_b1_norm) (by dsimp only [Db1]; norm_num)

lemma y12_norm_le : l1Norm y12Seq ≤ 17 / 10 :=
  le_trans (l1Norm_ofU_le_l1List (by decide : 0 < Db1) cert_y12_norm) (by dsimp only [Db1]; norm_num)

lemma y14_norm_le : l1Norm y14Seq ≤ 3 :=
  le_trans (l1Norm_ofU_le_l1List (by decide : 0 < Db1) cert_y14_norm) (by dsimp only [Db1]; norm_num)

lemma phiCert_norm_le : l1Norm phiCertSeq ≤ 11 :=
  le_trans (l1Norm_ofU_le_l1List (by decide : 0 < Dphi) cert_phi_norm) (by dsimp only [Dphi]; norm_num)

lemma len_AA1 : AA1.length = 90 := by
  simp [AA1]

lemma getListI_AA1 (k : ℕ) :
    getListI AA1 k =
      if k < 90 then
        sumTree (fun j => AA1Col j k) 0 24 + (if 24 ≤ k then (Da : Int) * getListI Az1 k else 0)
      else 0 := by
  dsimp only [getListI, AA1]
  by_cases hk : k < 90
  · simp [hk]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hk]

lemma A_op_z1Seq : A_op z1Seq = ofU AA1 (Da * Dz1) := by
  ext k
  dsimp only [A_op, A_fin, ofU]
  rw [getListI_AA1 k]
  have hDa : (Da : ℝ) ≠ 0 := by dsimp only [Da]; norm_num
  have hDz1 : (Dz1 : ℝ) ≠ 0 := by dsimp only [Dz1]; norm_num
  by_cases hk : k < 90
  · rw [if_pos hk]
    push_cast
    rw [sumTree_eq_finset_sum _ 0 24 (by decide)]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    have hfin : ∑ j : Fin 24, z1Seq j.val * (((k : ℝ) + 1) * (getListI (AfinCols j) k : ℝ) / (Da : ℝ)) =
        ((k : ℝ) + 1) * (∑ j : Fin 24, (AA1Col j.val k : ℝ)) / ((Da : ℝ) * (Dz1 : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [z1Seq, ofU, AA1Col]
      rw [dite_eq_left j.isLt]
      push_cast; field_simp [hDa, hDz1]
    rw [hfin]
    by_cases hk24 : 24 ≤ k
    · simp only [hk24, ↓reduceIte, zero_add]
      dsimp only [z1Seq, ofU]
      push_cast; field_simp [hDa, hDz1]
    · simp only [hk24, ↓reduceIte, zero_add]
      push_cast; ring
  · rw [if_neg hk, Int.cast_zero, mul_zero, zero_div]
    have hzero1 : ∑ j : Fin 24, z1Seq j.val * (((k : ℝ) + 1) * (getListI (AfinCols j) k : ℝ) / (Da : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hlen : (AfinCols j).length = 24 := cert_Afin_len j
      have hg0 : getListI (AfinCols j) k = 0 := by
        dsimp only [getListI]; rw [List.getElem?_eq_none (by omega)]; rfl
      rw [hg0]; simp
    have hzero2 : z1Seq k = 0 := ofU_eq_zero_of_ge Az1 Dz1 (by have : Az1.length = 90 := (by decide); omega)
    rw [hzero1, hzero2]; split_ifs <;> ring

noncomputable def b1ExSeq : ℕ → ℝ := fun k => b0Seq k + bmul gSeq (A_op z1Seq) k

lemma isL1_b1ExSeq : IsL1 b1ExSeq :=
  isL1_add (isL1_ofU _ _) (isL1_bmul (isL1_ofU _ _) (isL1_A_op (isL1_ofU _ _)))

private lemma len_gA1Ex : gA1Ex.length = 109 := by
  have h1 : Ag ≠ [] := by decide
  have h2 : AA1 ≠ [] := List.ne_nil_of_length_pos (by rw [len_AA1]; omega)
  rw [gA1Ex, length_umulList Ag AA1 h1 h2, len_AA1]
  have : Ag.length = 20 := by decide
  omega

private lemma len_y12Ex : y12Ex.length = 183 := by
  rw [y12Ex, length_umulList Ab1 Ab1 (by decide) (by decide)]; decide
private lemma len_y13Ex : y13Ex.length = 187 := by
  rw [y13Ex, length_umulList Ab1 Ay12 (by decide) (by decide)]; decide
private lemma len_y14Ex : y14Ex.length = 191 := by
  rw [y14Ex, length_umulList Ay12 Ay12 (by decide) (by decide)]; decide
private lemma len_y15Ex : y15Ex.length = 187 := by
  rw [y15Ex, length_umulList Ab1 Ay14 (by decide) (by decide)]; decide
private lemma len_y18Ex : y18Ex.length = 191 := by
  rw [y18Ex, length_umulList Ay14 Ay14 (by decide) (by decide)]; decide
private lemma len_P1Ex : P1Ex.length = 100 := by
  rw [P1Ex, length_umulList Av4 Ay15 (by decide) (by decide)]; decide
private lemma len_Q1Ex : Q1Ex.length = 97 := by
  rw [Q1Ex, length_umulList Av Ay13 (by decide) (by decide)]; decide
private lemma len_vAy12Ex : vAy12Ex.length = 97 := by
  rw [vAy12Ex, length_umulList Av Ay12 (by decide) (by decide)]; decide
private lemma len_vAy14Ex : vAy14Ex.length = 97 := by
  rw [vAy14Ex, length_umulList Av Ay14 (by decide) (by decide)]; decide
private lemma len_v4Ay14Ex : v4Ay14Ex.length = 100 := by
  rw [v4Ay14Ex, length_umulList Av4 Ay14 (by decide) (by decide)]; decide
private lemma len_v4Ay14PhiEx : v4Ay14PhiEx.length = 185 := by
  have h1 : v4Ay14Ex ≠ [] := List.ne_nil_of_length_pos (by rw [len_v4Ay14Ex]; omega)
  rw [v4Ay14PhiEx, length_umulList v4Ay14Ex Aphi h1 (by decide), len_v4Ay14Ex]
  have : Aphi.length = 86 := by decide
  omega

lemma b1Ex_sub_b1_le : l1Norm (fun k => b1ExSeq k - b1Seq k) ≤ 1 / 100000000000 := by
  have hgA : bmul gSeq (A_op z1Seq) = ofU gA1Ex (Dg * (Da * Dz1)) := by
    rw [A_op_z1Seq]
    exact bmul_ofU Ag AA1 (by decide) (by decide)
  have hsupp : ∀ k, 130 ≤ k → b1ExSeq k - b1Seq k = 0 := fun k hk => by
    dsimp only [b1ExSeq, b0Seq, b1Seq]; rw [hgA]
    rw [ofU_eq_zero_of_ge Ab0 Db (by have : Ab0.length = 60 := (by decide); omega),
      ofU_eq_zero_of_ge gA1Ex _ (by rw [len_gA1Ex]; omega),
      ofU_eq_zero_of_ge Ab1 Db1 (by have : Ab1.length = 92 := (by decide); omega)]
    ring
  rw [l1Norm_eq_finset_sum 130 hsupp]
  have hsum : ∑ k ∈ Finset.range 130, |b1ExSeq k - b1Seq k| =
      (zip3L1 1000000000000000 1 (-100000000000) 130 0 Ab0 gA1Ex Ab1 : ℝ) / ((Dg * (Da * Dz1) : ℕ) : ℝ) := by
    rw [zip3L1_eq_sum _ _ _ 130 0 Ab0 gA1Ex Ab1 (by decide) (by rw [len_gA1Ex]; decide) (by decide), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.cast_zero, zero_add]
    dsimp only [b1ExSeq]; rw [hgA]; dsimp only [b0Seq, b1Seq, ofU]
    have hD : (0 : ℝ) < ((Dg * (Da * Dz1) : ℕ) : ℝ) := by dsimp only [Dg, Da, Dz1]; positivity
    have heq : ((k : ℝ) + 1) * (getListI Ab0 k : ℝ) / (Db : ℝ) +
        ((k : ℝ) + 1) * (getListI gA1Ex k : ℝ) / ((Dg * (Da * Dz1) : ℕ) : ℝ) -
        ((k : ℝ) + 1) * (getListI Ab1 k : ℝ) / (Db1 : ℝ) =
        ((k : ℝ) + 1) * ((1000000000000000 : ℝ) * (getListI Ab0 k : ℝ) +
          (1 : ℝ) * (getListI gA1Ex k : ℝ) + (-100000000000 : ℝ) * (getListI Ab1 k : ℝ)) /
          ((Dg * (Da * Dz1) : ℕ) : ℝ) := by
      dsimp only [Db, Dg, Da, Dz1, Db1]; push_cast; ring
    rw [heq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_of_pos hD]
    push_cast; rfl
  rw [hsum]
  have hc : (zip3L1 1000000000000000 1 (-100000000000) 130 0 Ab0 gA1Ex Ab1 : ℝ) ≤ 1000000000000000 := by
    exact_mod_cast cert_b1_round
  exact le_trans (div_le_div_of_nonneg_right hc (by dsimp only [Dg, Da, Dz1]; positivity))
    (by dsimp only [Dg, Da, Dz1]; norm_num)

lemma y12_err : l1Norm (fun k => bpow b1Seq 2 k - y12Seq k) ≤ 1 / 100000000000 := by
  have hrew : bpow b1Seq 2 = ofU y12Ex (Db1 * Db1) := by
    rw [bpow2_eq _ (isL1_ofU _ _)]; exact bmul_ofU Ab1 Ab1 (by decide) (by decide)
  rw [hrew]
  exact le_trans (l1Norm_sub_ofU_le_zip y12Ex Ay12 (Db1 * Db1) Db1 1 Db1 200
    (by decide) (by decide) (by decide) (by decide) (by rw [len_y12Ex]; decide) (by decide)
    cert_y12_err) (by dsimp only [Db1]; norm_num)

lemma y13_err : l1Norm (fun k => bpow b1Seq 3 k - y13Seq k) ≤ 3 / 100000000000 := by
  have hstep : l1Norm (fun k => bmul b1Seq y12Seq k - y13Seq k) ≤ 1 / 100000000000 := by
    have hrew : bmul b1Seq y12Seq = ofU y13Ex (Db1 * Db1) := bmul_ofU Ab1 Ay12 (by decide) (by decide)
    rw [hrew]
    exact le_trans (l1Norm_sub_ofU_le_zip y13Ex Ay13 (Db1 * Db1) Db1 1 Db1 200
      (by decide) (by decide) (by decide) (by decide) (by rw [len_y13Ex]; decide) (by decide)
      cert_y13_err) (by dsimp only [Db1]; norm_num)
  have hsplit : (fun k => bpow b1Seq 3 k - y13Seq k) =
      fun k => bmul b1Seq (fun j => bpow b1Seq 2 j - y12Seq j) k + (bmul b1Seq y12Seq k - y13Seq k) := by
    ext k; rw [bpow3_eq _ (isL1_ofU _ _),
      bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _)]; ring
  rw [hsplit]
  have h1 := l1Norm_add_le
    (isL1_bmul (isL1_ofU Ab1 Db1) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 2) (isL1_ofU Ay12 Db1)))
    (isL1_sub (isL1_bmul (isL1_ofU Ab1 Db1) (isL1_ofU Ay12 Db1)) (isL1_ofU Ay13 Db1))
  have h2 := l1Norm_bmul_le (isL1_ofU Ab1 Db1) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 2) (isL1_ofU Ay12 Db1))
  nlinarith [b1_norm_le, y12_err, hstep, l1Norm_nonneg b1Seq, l1Norm_nonneg (fun j => bpow b1Seq 2 j - y12Seq j)]

lemma bpow_sub_split {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) :
    (fun k => bmul a a k - bmul b b k) = bmul (fun j => a j + b j) (fun j => a j - b j) := by
  refine eq_of_evalB_eq (isL1_sub (isL1_bmul ha ha) (isL1_bmul hb hb))
    (isL1_bmul (isL1_add ha hb) (isL1_sub ha hb)) fun t => ?_
  rw [evalB_sub (isL1_bmul ha ha) (isL1_bmul hb hb), evalB_bmul ha ha, evalB_bmul hb hb,
    evalB_bmul (isL1_add ha hb) (isL1_sub ha hb), evalB_add ha hb, evalB_sub ha hb]
  ring

lemma y14_err : l1Norm (fun k => bpow b1Seq 4 k - y14Seq k) ≤ 5 / 100000000000 := by
  have hstep : l1Norm (fun k => bmul y12Seq y12Seq k - y14Seq k) ≤ 1 / 100000000000 := by
    have hrew : bmul y12Seq y12Seq = ofU y14Ex (Db1 * Db1) := bmul_ofU Ay12 Ay12 (by decide) (by decide)
    rw [hrew]
    exact le_trans (l1Norm_sub_ofU_le_zip y14Ex Ay14 (Db1 * Db1) Db1 1 Db1 200
      (by decide) (by decide) (by decide) (by decide) (by rw [len_y14Ex]; decide) (by decide)
      cert_y14_err) (by dsimp only [Db1]; norm_num)
  have hb12_norm : l1Norm (bpow b1Seq 2) ≤ 169 / 100 := by
    have h1 := l1Norm_bpow_le (isL1_ofU Ab1 Db1) 2
    nlinarith [b1_norm_le, l1Norm_nonneg b1Seq]
  have hsplit : (fun k => bpow b1Seq 4 k - y14Seq k) =
      fun k => bmul (fun j => bpow b1Seq 2 j + y12Seq j) (fun j => bpow b1Seq 2 j - y12Seq j) k +
        (bmul y12Seq y12Seq k - y14Seq k) := by
    have heq := bpow_sub_split (isL1_bpow (isL1_ofU Ab1 Db1) 2) (isL1_ofU Ay12 Db1)
    rw [← bpow4_eq b1Seq (isL1_ofU Ab1 Db1)] at heq
    ext k; have := congr_fun heq k; linarith
  rw [hsplit]
  have h1 := l1Norm_add_le
    (isL1_bmul (isL1_add (isL1_bpow (isL1_ofU Ab1 Db1) 2) (isL1_ofU Ay12 Db1))
      (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 2) (isL1_ofU Ay12 Db1)))
    (isL1_sub (isL1_bmul (isL1_ofU Ay12 Db1) (isL1_ofU Ay12 Db1)) (isL1_ofU Ay14 Db1))
  have h2 := l1Norm_bmul_le (isL1_add (isL1_bpow (isL1_ofU Ab1 Db1) 2) (isL1_ofU Ay12 Db1))
    (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 2) (isL1_ofU Ay12 Db1))
  have hsum_le : l1Norm (fun j => bpow b1Seq 2 j + y12Seq j) ≤ 34 / 10 := by
    have := l1Norm_add_le (isL1_bpow (isL1_ofU Ab1 Db1) 2) (isL1_ofU Ay12 Db1)
    linarith [hb12_norm, y12_norm_le]
  nlinarith [y12_err, hstep, l1Norm_nonneg (fun j => bpow b1Seq 2 j - y12Seq j),
    l1Norm_nonneg (fun j => bpow b1Seq 2 j + y12Seq j)]

lemma y15_err : l1Norm (fun k => bpow b1Seq 5 k - y15Seq k) ≤ 8 / 100000000000 := by
  have hstep : l1Norm (fun k => bmul b1Seq y14Seq k - y15Seq k) ≤ 1 / 100000000000 := by
    have hrew : bmul b1Seq y14Seq = ofU y15Ex (Db1 * Db1) := bmul_ofU Ab1 Ay14 (by decide) (by decide)
    rw [hrew]
    exact le_trans (l1Norm_sub_ofU_le_zip y15Ex Ay15 (Db1 * Db1) Db1 1 Db1 200
      (by decide) (by decide) (by decide) (by decide) (by rw [len_y15Ex]; decide) (by decide)
      cert_y15_err) (by dsimp only [Db1]; norm_num)
  have hsplit : (fun k => bpow b1Seq 5 k - y15Seq k) =
      fun k => bmul b1Seq (fun j => bpow b1Seq 4 j - y14Seq j) k + (bmul b1Seq y14Seq k - y15Seq k) := by
    ext k; rw [bpow5_eq _ (isL1_ofU _ _),
      bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 4) (isL1_ofU _ _)]; ring
  rw [hsplit]
  have h1 := l1Norm_add_le
    (isL1_bmul (isL1_ofU Ab1 Db1) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 4) (isL1_ofU Ay14 Db1)))
    (isL1_sub (isL1_bmul (isL1_ofU Ab1 Db1) (isL1_ofU Ay14 Db1)) (isL1_ofU Ay15 Db1))
  have h2 := l1Norm_bmul_le (isL1_ofU Ab1 Db1) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 4) (isL1_ofU Ay14 Db1))
  nlinarith [b1_norm_le, y14_err, hstep, l1Norm_nonneg b1Seq, l1Norm_nonneg (fun j => bpow b1Seq 4 j - y14Seq j)]

lemma bpow8_eq (a : ℕ → ℝ) (ha : IsL1 a) : bpow a 8 = bmul (bpow a 4) (bpow a 4) := by
  refine eq_of_evalB_eq (isL1_bpow ha 8) (isL1_bmul (isL1_bpow ha 4) (isL1_bpow ha 4)) fun t => ?_
  rw [evalB_bpow ha t 8, evalB_bmul (isL1_bpow ha 4) (isL1_bpow ha 4), evalB_bpow ha t 4]; ring

lemma y18_err : l1Norm (fun k => bpow b1Seq 8 k - y18Seq k) ≤ 4 / 10000000000 := by
  have hstep : l1Norm (fun k => bmul y14Seq y14Seq k - y18Seq k) ≤ 2 / 100000000000 := by
    have hrew : bmul y14Seq y14Seq = ofU y18Ex (Db1 * Db1) := bmul_ofU Ay14 Ay14 (by decide) (by decide)
    rw [hrew]
    exact le_trans (l1Norm_sub_ofU_le_zip y18Ex Ay18 (Db1 * Db1) Db1 1 Db1 200
      (by decide) (by decide) (by decide) (by decide) (by rw [len_y18Ex]; decide) (by decide)
      cert_y18_err) (by dsimp only [Db1]; norm_num)
  have hb14_norm : l1Norm (bpow b1Seq 4) ≤ 3 := by
    have h1 := l1Norm_bpow_le (isL1_ofU Ab1 Db1) 4
    have h2 : (l1Norm b1Seq) ^ 4 ≤ (13 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (l1Norm_nonneg _) b1_norm_le 4
    have h3 : (13 / 10 : ℝ) ^ 4 ≤ 3 := by norm_num
    linarith
  have hsplit : (fun k => bpow b1Seq 8 k - y18Seq k) =
      fun k => bmul (fun j => bpow b1Seq 4 j + y14Seq j) (fun j => bpow b1Seq 4 j - y14Seq j) k +
        (bmul y14Seq y14Seq k - y18Seq k) := by
    have heq := bpow_sub_split (isL1_bpow (isL1_ofU Ab1 Db1) 4) (isL1_ofU Ay14 Db1)
    rw [← bpow8_eq b1Seq (isL1_ofU Ab1 Db1)] at heq
    ext k; have := congr_fun heq k; linarith
  rw [hsplit]
  have h1 := l1Norm_add_le
    (isL1_bmul (isL1_add (isL1_bpow (isL1_ofU Ab1 Db1) 4) (isL1_ofU Ay14 Db1))
      (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 4) (isL1_ofU Ay14 Db1)))
    (isL1_sub (isL1_bmul (isL1_ofU Ay14 Db1) (isL1_ofU Ay14 Db1)) (isL1_ofU Ay18 Db1))
  have h2 := l1Norm_bmul_le (isL1_add (isL1_bpow (isL1_ofU Ab1 Db1) 4) (isL1_ofU Ay14 Db1))
    (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 4) (isL1_ofU Ay14 Db1))
  have hsum_le : l1Norm (fun j => bpow b1Seq 4 j + y14Seq j) ≤ 6 := by
    have := l1Norm_add_le (isL1_bpow (isL1_ofU Ab1 Db1) 4) (isL1_ofU Ay14 Db1)
    linarith [hb14_norm, y14_norm_le]
  nlinarith [y14_err, hstep, l1Norm_nonneg (fun j => bpow b1Seq 4 j - y14Seq j),
    l1Norm_nonneg (fun j => bpow b1Seq 4 j + y14Seq j)]

lemma F1_b1_norm_le : l1Norm (F_op b1Seq) ≤ 3 / 10000000000 := by
  let Fap : ℕ → ℝ := fun k => b1Seq k + bmul v4Seq y15Seq k - S_op (fun j => 5 * bmul vSeq y13Seq j) k
  have hFap_norm : l1Norm Fap ≤ 5 / 100000000000 := by
    have hP : bmul v4Seq y15Seq = ofU P1Ex (256 * Db1) := bmul_ofU Av4 Ay15 (by decide) (by decide)
    have hQ : bmul vSeq y13Seq = ofU Q1Ex (4 * Db1) := bmul_ofU Av Ay13 (by decide) (by decide)
    have hsupp : ∀ k, 130 ≤ k → Fap k = 0 := fun k hk => by
      dsimp only [Fap, S_op, b1Seq]; rw [hP, hQ]
      rw [ofU_eq_zero_of_ge Ab1 Db1 (by have : Ab1.length = 92 := (by decide); omega),
        ofU_eq_zero_of_ge P1Ex (256 * Db1) (by rw [len_P1Ex]; omega),
        ofU_eq_zero_of_ge Q1Ex (4 * Db1) (by rw [len_Q1Ex]; omega)]
      ring
    rw [l1Norm_eq_finset_sum 130 hsupp]
    have hsum : ∑ k ∈ Finset.range 130, |Fap k| =
        (zipF1 130 0 Ab1 P1Ex Q1Ex : ℝ) / ((256 * Db1 : ℕ) : ℝ) := by
      rw [zipF1_eq_sum 130 0 Ab1 P1Ex Q1Ex (by decide) (by rw [len_P1Ex]; decide) (by rw [len_Q1Ex]; decide),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.cast_zero, zero_add]
      dsimp only [Fap, S_op]; rw [hP, hQ]; dsimp only [b1Seq, ofU]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hDb1 : (Db1 : ℝ) ≠ 0 := by dsimp only [Db1]; norm_num
      have heq : ((k : ℝ) + 1) * (getListI Ab1 k : ℝ) / (Db1 : ℝ) +
          ((k : ℝ) + 1) * (getListI P1Ex k : ℝ) / ((256 * Db1 : ℕ) : ℝ) -
          5 * (((k : ℝ) + 1) * (getListI Q1Ex k : ℝ) / ((4 * Db1 : ℕ) : ℝ)) / ((k : ℝ) + 1) =
          (((k : ℝ) + 1) * (256 * (getListI Ab1 k : ℝ) + (getListI P1Ex k : ℝ)) -
            320 * (getListI Q1Ex k : ℝ)) / ((256 : ℝ) * (Db1 : ℝ)) := by
        push_cast; field_simp [hk1, hDb1]; ring
      have hpos : (0 : ℝ) < (256 : ℝ) * (Db1 : ℝ) := by dsimp only [Db1]; positivity
      rw [heq, abs_div, abs_of_pos hpos]; push_cast; rfl
    rw [hsum]
    have hc : (zipF1 130 0 Ab1 P1Ex Q1Ex : ℝ) ≤ 10000000 := by exact_mod_cast cert_F1_ap
    exact le_trans (div_le_div_of_nonneg_right hc (by dsimp only [Db1]; positivity))
      (by dsimp only [Db1]; norm_num)
  have hdiff : (fun k => F_op b1Seq k - Fap k) =
      fun k => bmul v4Seq (fun j => bpow b1Seq 5 j - y15Seq j) k -
        S_op (fun j => 5 * bmul vSeq (fun m => bpow b1Seq 3 m - y13Seq m) j) k := by
    ext k; dsimp only [F_op, Fap, S_op]
    rw [bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 5) (isL1_ofU _ _),
      bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 3) (isL1_ofU _ _)]
    ring
  have hsplit : F_op b1Seq = fun k => Fap k + (F_op b1Seq k - Fap k) := by ext k; ring
  have hFap_l1 : IsL1 Fap :=
    isL1_sub (isL1_add (isL1_ofU _ _) (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _)))
      (isL1_S_op (isL1_smul 5 (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _))))
  rw [hsplit]
  have htri := l1Norm_add_le hFap_l1 (isL1_sub (isL1_F_op (isL1_ofU Ab1 Db1)) hFap_l1)
  rw [hdiff] at htri
  have hsub := l1Norm_sub_le
    (isL1_bmul (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 5) (isL1_ofU Ay15 Db1)))
    (isL1_S_op (isL1_smul 5 (isL1_bmul (isL1_ofU Av 4) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 3) (isL1_ofU Ay13 Db1)))))
  have h1 := l1Norm_bmul_le (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 5) (isL1_ofU Ay15 Db1))
  rw [l1Norm_v4Seq', one_mul] at h1
  have h2 : l1Norm (S_op (fun j => 5 * bmul vSeq (fun m => bpow b1Seq 3 m - y13Seq m) j)) ≤
      5 * l1Norm (fun m => bpow b1Seq 3 m - y13Seq m) := by
    refine le_trans (l1Norm_S_op_le (isL1_smul 5 (isL1_bmul (isL1_ofU Av 4)
      (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 3) (isL1_ofU Ay13 Db1))))) ?_
    rw [l1Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have := l1Norm_bmul_le (isL1_ofU Av 4) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 3) (isL1_ofU Ay13 Db1))
    rw [l1Norm_vSeq', one_mul] at this; linarith
  linarith [htri, hsub, h1, h2, hFap_norm, y15_err, y13_err]

lemma l1Norm_bpow_sub_le {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) (n : ℕ) {M : ℝ}
    (hMa : l1Norm a ≤ M) (hMb : l1Norm b ≤ M) :
    l1Norm (fun k => bpow a n k - bpow b n k) ≤ (n : ℝ) * M ^ (n - 1) * l1Norm (fun k => a k - b k) := by
  have hM0 : 0 ≤ M := le_trans (l1Norm_nonneg a) hMa
  induction n with
  | zero =>
    simp [bpow, l1Norm_zero]
  | succ m ih =>
    have hsplit : (fun k => bpow a (m + 1) k - bpow b (m + 1) k) =
        fun k => bmul (fun j => a j - b j) (bpow a m) k + bmul b (fun j => bpow a m j - bpow b m j) k := by
      refine eq_of_evalB_eq (isL1_sub (isL1_bpow ha (m + 1)) (isL1_bpow hb (m + 1)))
        (isL1_add (isL1_bmul (isL1_sub ha hb) (isL1_bpow ha m))
          (isL1_bmul hb (isL1_sub (isL1_bpow ha m) (isL1_bpow hb m)))) fun t => ?_
      rw [evalB_sub (isL1_bpow ha (m + 1)) (isL1_bpow hb (m + 1)),
        evalB_add (isL1_bmul (isL1_sub ha hb) (isL1_bpow ha m))
          (isL1_bmul hb (isL1_sub (isL1_bpow ha m) (isL1_bpow hb m))),
        evalB_bmul (isL1_sub ha hb) (isL1_bpow ha m),
        evalB_bmul hb (isL1_sub (isL1_bpow ha m) (isL1_bpow hb m)),
        evalB_sub ha hb, evalB_sub (isL1_bpow ha m) (isL1_bpow hb m),
        evalB_bpow ha t (m + 1), evalB_bpow hb t (m + 1), evalB_bpow ha t m, evalB_bpow hb t m]
      ring
    rw [hsplit]
    have htri := l1Norm_add_le (isL1_bmul (isL1_sub ha hb) (isL1_bpow ha m))
      (isL1_bmul hb (isL1_sub (isL1_bpow ha m) (isL1_bpow hb m)))
    have h1 := l1Norm_bmul_le (isL1_sub ha hb) (isL1_bpow ha m)
    have h2 := l1Norm_bmul_le hb (isL1_sub (isL1_bpow ha m) (isL1_bpow hb m))
    have ham : l1Norm (bpow a m) ≤ M ^ m :=
      le_trans (l1Norm_bpow_le ha m) (pow_le_pow_left₀ (l1Norm_nonneg a) hMa m)
    have hd_nn : 0 ≤ l1Norm (fun k => a k - b k) := l1Norm_nonneg _
    have hterm1 : l1Norm (fun k => a k - b k) * l1Norm (bpow a m) ≤ M ^ m * l1Norm (fun k => a k - b k) := by
      have := mul_le_mul_of_nonneg_left ham hd_nn
      linarith
    have hterm2 : l1Norm b * l1Norm (fun k => bpow a m k - bpow b m k) ≤
        (m : ℝ) * M ^ m * l1Norm (fun k => a k - b k) := by
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zero_mul] at ih ⊢
        have hnn := l1Norm_nonneg (fun k => bpow a 0 k - bpow b 0 k)
        have h0 : l1Norm (fun k => bpow a 0 k - bpow b 0 k) = 0 := le_antisymm ih hnn
        rw [h0, mul_zero]
      | succ k =>
        have hmul := mul_le_mul hMb ih (l1Norm_nonneg _) hM0
        have hpow : M * (((k + 1 : ℕ) : ℝ) * M ^ k * l1Norm (fun j => a j - b j)) =
            ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * l1Norm (fun j => a j - b j) := by
          rw [pow_succ']; ring
        rw [Nat.add_sub_cancel] at hmul
        exact le_trans hmul (le_of_eq hpow)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linarith

lemma F1_b1Ex_norm_le : l1Norm (F_op b1ExSeq) ≤ 75 / 100000000000 := by
  have hb1Ex_norm : l1Norm b1ExSeq ≤ 131 / 100 := by
    have hsp : b1ExSeq = fun k => b1Seq k + (b1ExSeq k - b1Seq k) := by ext k; ring
    rw [hsp]
    have h := l1Norm_add_le (isL1_ofU Ab1 Db1) (isL1_sub isL1_b1ExSeq (isL1_ofU Ab1 Db1))
    linarith [b1_norm_le, b1Ex_sub_b1_le]
  have hb1_131 : l1Norm b1Seq ≤ 131 / 100 := by linarith [b1_norm_le]
  have h5 := l1Norm_bpow_sub_le isL1_b1ExSeq (isL1_ofU Ab1 Db1) 5 hb1Ex_norm hb1_131
  have h3 := l1Norm_bpow_sub_le isL1_b1ExSeq (isL1_ofU Ab1 Db1) 3 hb1Ex_norm hb1_131
  have hdiff : (fun k => F_op b1ExSeq k - F_op b1Seq k) =
      fun k => ((b1ExSeq k - b1Seq k) + bmul v4Seq (fun j => bpow b1ExSeq 5 j - bpow b1Seq 5 j) k) -
        S_op (fun j => 5 * bmul vSeq (fun m => bpow b1ExSeq 3 m - bpow b1Seq 3 m) j) k := by
    ext k; dsimp only [F_op, S_op]
    rw [bmul_sub_right (isL1_ofU _ _) (isL1_bpow isL1_b1ExSeq 5) (isL1_bpow (isL1_ofU _ _) 5),
      bmul_sub_right (isL1_ofU _ _) (isL1_bpow isL1_b1ExSeq 3) (isL1_bpow (isL1_ofU _ _) 3)]
    ring
  have hsplit : F_op b1ExSeq = fun k => F_op b1Seq k + (F_op b1ExSeq k - F_op b1Seq k) := by ext k; ring
  rw [hsplit]
  have htri := l1Norm_add_le (isL1_F_op (isL1_ofU Ab1 Db1)) (isL1_sub (isL1_F_op isL1_b1ExSeq) (isL1_F_op (isL1_ofU Ab1 Db1)))
  rw [hdiff] at htri
  have hs1 := l1Norm_sub_le
    (isL1_add (isL1_sub isL1_b1ExSeq (isL1_ofU Ab1 Db1))
      (isL1_bmul (isL1_ofU Av4 256) (isL1_sub (isL1_bpow isL1_b1ExSeq 5) (isL1_bpow (isL1_ofU Ab1 Db1) 5))))
    (isL1_S_op (isL1_smul 5 (isL1_bmul (isL1_ofU Av 4) (isL1_sub (isL1_bpow isL1_b1ExSeq 3) (isL1_bpow (isL1_ofU Ab1 Db1) 3)))))
  have hs2 := l1Norm_add_le (isL1_sub isL1_b1ExSeq (isL1_ofU Ab1 Db1))
    (isL1_bmul (isL1_ofU Av4 256) (isL1_sub (isL1_bpow isL1_b1ExSeq 5) (isL1_bpow (isL1_ofU Ab1 Db1) 5)))
  have hv4 := l1Norm_bmul_le (isL1_ofU Av4 256) (isL1_sub (isL1_bpow isL1_b1ExSeq 5) (isL1_bpow (isL1_ofU Ab1 Db1) 5))
  rw [l1Norm_v4Seq', one_mul] at hv4
  have hv3 : l1Norm (S_op (fun j => 5 * bmul vSeq (fun m => bpow b1ExSeq 3 m - bpow b1Seq 3 m) j)) ≤
      5 * l1Norm (fun m => bpow b1ExSeq 3 m - bpow b1Seq 3 m) := by
    refine le_trans (l1Norm_S_op_le (isL1_smul 5 (isL1_bmul (isL1_ofU Av 4)
      (isL1_sub (isL1_bpow isL1_b1ExSeq 3) (isL1_bpow (isL1_ofU Ab1 Db1) 3))))) ?_
    rw [l1Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have := l1Norm_bmul_le (isL1_ofU Av 4) (isL1_sub (isL1_bpow isL1_b1ExSeq 3) (isL1_bpow (isL1_ofU Ab1 Db1) 3))
    rw [l1Norm_vSeq', one_mul] at this; linarith
  have h5' : (5 : ℝ) * (131 / 100 : ℝ) ^ 4 ≤ 15 := by norm_num
  have h3' : (3 : ℝ) * (131 / 100 : ℝ) ^ 2 ≤ 52 / 10 := by norm_num
  norm_num at h5 h3
  nlinarith [htri, hs1, hs2, hv4, hv3, h5, h3, h5', h3', F1_b1_norm_le, b1Ex_sub_b1_le,
    l1Norm_nonneg (fun k => b1ExSeq k - b1Seq k)]

lemma zStar_sub_z1_le : l1Norm (fun k => zStar k - z1Seq k) ≤ 17 / 10000000000 := by
  have hsplit : (fun k => zStar k - z1Seq k) =
      fun k => (T_op zStar k - T_op z1Seq k) + (T_op z1Seq k - z1Seq k) := by
    ext k; rw [zStar_spec.2.2]; ring
  have hT1 : (fun k => T_op z1Seq k - z1Seq k) = fun k => -F_op b1ExSeq k := by
    ext k; change z1Seq k - F_op b1ExSeq k - z1Seq k = -F_op b1ExSeq k; ring
  have htri := l1Norm_add_le
    (isL1_sub (isL1_T_op zStar_spec.1) (isL1_T_op (isL1_ofU Az1 Dz1)))
    (isL1_sub (isL1_T_op (isL1_ofU Az1 Dz1)) (isL1_ofU Az1 Dz1))
  rw [← hsplit, hT1, l1Norm_neg] at htri
  have hlip := T_op_lip zStar_spec.1 zStar_spec.2.1 (isL1_ofU Az1 Dz1) (by linarith [z1_norm_le])
  linarith [htri, hlip, F1_b1Ex_norm_le]

lemma bStar_sub_b1_le : l1Norm (fun k => bStar k - b1Seq k) ≤ 24 / 1000000000 := by
  have h1 : (fun k => bStar k - b1ExSeq k) = bmul gSeq (A_op (fun j => zStar j - z1Seq j)) := by
    ext k; dsimp only [bStar, b1ExSeq]
    rw [A_op_sub, bmul_sub_right (isL1_ofU _ _) (isL1_A_op zStar_spec.1) (isL1_A_op (isL1_ofU _ _))]
    ring
  have hb_ex : l1Norm (fun k => bStar k - b1ExSeq k) ≤ 235 / 10000000000 := by
    rw [h1]
    have c1 := l1Norm_bmul_le (isL1_ofU Ag Dg) (isL1_A_op (isL1_sub zStar_spec.1 (isL1_ofU Az1 Dz1)))
    have c2 := l1Norm_A_op_le (isL1_sub zStar_spec.1 (isL1_ofU Az1 Dz1))
    nlinarith [c1, c2, g_norm_le, zStar_sub_z1_le, l1Norm_nonneg gSeq,
      l1Norm_nonneg (A_op (fun j => zStar j - z1Seq j)), l1Norm_nonneg (fun j => zStar j - z1Seq j)]
  have hsp : (fun k => bStar k - b1Seq k) = fun k => (bStar k - b1ExSeq k) + (b1ExSeq k - b1Seq k) := by
    ext k; ring
  rw [hsp]
  have htri := l1Norm_add_le (isL1_sub isL1_bStar isL1_b1ExSeq) (isL1_sub isL1_b1ExSeq (isL1_ofU Ab1 Db1))
  linarith [htri, hb_ex, b1Ex_sub_b1_le]

lemma bStar_norm_le : l1Norm bStar ≤ 131 / 100 := by
  have hsp : bStar = fun k => b1Seq k + (bStar k - b1Seq k) := by ext k; ring
  rw [hsp]
  have h := l1Norm_add_le (isL1_ofU Ab1 Db1) (isL1_sub isL1_bStar (isL1_ofU Ab1 Db1))
  linarith [b1_norm_le, bStar_sub_b1_le]

/-! ### Section 3: Exact Chebyshev Representation of phiCert and Bound |phiStar - phiCert| < 10^-6 -/

lemma cheb_U_sub_U_eq_two_T (n : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ)).eval x -
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x =
      2 * (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ)).eval x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      have hU2 : (Polynomial.Chebyshev.U ℝ (2 : ℤ)).eval x = 4 * x ^ 2 - 1 := by
        have := Polynomial.Chebyshev.U_add_two ℝ (0 : ℤ)
        simp only [zero_add] at this
        rw [this]; simp; ring
      have hT2 : (Polynomial.Chebyshev.T ℝ (2 : ℤ)).eval x = 2 * x ^ 2 - 1 := by
        have := Polynomial.Chebyshev.T_add_two ℝ (0 : ℤ)
        simp only [zero_add] at this
        rw [this]; simp; ring
      change (Polynomial.Chebyshev.U ℝ (2 : ℤ)).eval x - (Polynomial.Chebyshev.U ℝ (0 : ℤ)).eval x =
        2 * (Polynomial.Chebyshev.T ℝ (2 : ℤ)).eval x
      rw [hU2, hT2]; simp; ring
    | 1 =>
      have hU2 : (Polynomial.Chebyshev.U ℝ (2 : ℤ)).eval x = 4 * x ^ 2 - 1 := by
        have := Polynomial.Chebyshev.U_add_two ℝ (0 : ℤ)
        simp only [zero_add] at this
        rw [this]; simp; ring
      have hU3 : (Polynomial.Chebyshev.U ℝ (3 : ℤ)).eval x = 8 * x ^ 3 - 4 * x := by
        have := Polynomial.Chebyshev.U_add_two ℝ (1 : ℤ)
        norm_num at this
        rw [this]; simp [hU2]; ring
      have hT2 : (Polynomial.Chebyshev.T ℝ (2 : ℤ)).eval x = 2 * x ^ 2 - 1 := by
        have := Polynomial.Chebyshev.T_add_two ℝ (0 : ℤ)
        simp only [zero_add] at this
        rw [this]; simp; ring
      have hT3 : (Polynomial.Chebyshev.T ℝ (3 : ℤ)).eval x = 4 * x ^ 3 - 3 * x := by
        have := Polynomial.Chebyshev.T_add_two ℝ (1 : ℤ)
        norm_num at this
        rw [this]; simp [hT2]; ring
      change (Polynomial.Chebyshev.U ℝ (3 : ℤ)).eval x - (Polynomial.Chebyshev.U ℝ (1 : ℤ)).eval x =
        2 * (Polynomial.Chebyshev.T ℝ (3 : ℤ)).eval x
      rw [hU3, hT3]; simp; ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hUk4 := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ ((k : ℤ) + 2))
      have hUk2 := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ (k : ℤ))
      have hTk4 := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_add_two ℝ ((k : ℤ) + 2))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at hUk4 hUk2 hTk4
      have hc4 : (((k + 2 + 2 : ℕ) : ℤ)) = (k : ℤ) + 2 + 2 := by omega
      have hc3 : (((k + 1 + 2 : ℕ) : ℤ)) = (k : ℤ) + 2 + 1 := by omega
      have hc2 : (((k + 2 : ℕ) : ℤ)) = (k : ℤ) + 2 := by omega
      have hc1 : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by omega
      rw [hc4, hc2]
      rw [hc3, hc1] at h1
      rw [hc2] at h2
      linear_combination hUk4 - hUk2 - 2 * hTk4 + 2 * x * h1 - h2

noncomputable def phiCertFun (t : ISet) : ℝ :=
  ((getListI cPhi 0 : ℝ) +
    2 * ∑ d ∈ Finset.Ico 1 86, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val) /
    (Dphi : ℝ)

private theorem cert_Aphi_cPhi :
    (List.range 86).all (fun k => decide (getListI Aphi k = getListI cPhi k - getListI cPhi (k + 2))) = true := by
  decide +kernel

lemma Aphi_eq_cPhi_diff (k : ℕ) (hk : k < 86) :
    getListI Aphi k = getListI cPhi k - getListI cPhi (k + 2) := by
  have h := List.all_eq_true.mp cert_Aphi_cPhi k (List.mem_range.mpr hk)
  exact of_decide_eq_true h

lemma phiCertFun_eq_evalB (t : ISet) : phiCertFun t = evalB phiCertSeq t := by
  rw [evalB_ofU]
  have hlen : Aphi.length = 86 := by decide
  rw [hlen]
  dsimp only [phiCertFun]
  apply congrArg (· / (Dphi : ℝ))
  have hsum : ∑ k ∈ Finset.range 86, (getListI Aphi k : ℝ) * UFun k t =
      ∑ k ∈ Finset.range 86, (getListI cPhi k : ℝ) * UFun k t -
      ∑ k ∈ Finset.range 86, (getListI cPhi (k + 2) : ℝ) * UFun k t := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Aphi_eq_cPhi_diff k (Finset.mem_range.mp hk)]
    push_cast; ring
  rw [hsum]
  have hzero86 : getListI cPhi 86 = 0 := by decide
  have hzero87 : getListI cPhi 87 = 0 := by decide
  have hshift : ∑ k ∈ Finset.range 86, (getListI cPhi (k + 2) : ℝ) * UFun k t =
      ∑ d ∈ Finset.Ico 2 86, (getListI cPhi d : ℝ) * UFun (d - 2) t := by
    have hsplit : ∑ k ∈ Finset.range 86, (getListI cPhi (k + 2) : ℝ) * UFun k t =
        (∑ k ∈ Finset.range 84, (getListI cPhi (k + 2) : ℝ) * UFun k t) +
        (getListI cPhi 86 : ℝ) * UFun 84 t + (getListI cPhi 87 : ℝ) * UFun 85 t := by
      rw [show (86 : ℕ) = 85 + 1 from rfl, Finset.sum_range_succ,
        show (85 : ℕ) = 84 + 1 from rfl, Finset.sum_range_succ]
    rw [hsplit, hzero86, hzero87]; simp only [Int.cast_zero, zero_mul, add_zero]
    symm
    refine Finset.sum_bij (fun d _ => d - 2) ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_Ico] at hd; rw [Finset.mem_range]; omega
    · intro d1 hd1 d2 hd2 heq; rw [Finset.mem_Ico] at hd1 hd2; omega
    · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      rw [Finset.mem_Ico] at hd
      have hd2 : d - 2 + 2 = d := by omega
      rw [hd2]
  rw [hshift]
  have hsplit1 : ∑ k ∈ Finset.range 86, (getListI cPhi k : ℝ) * UFun k t =
      (getListI cPhi 0 : ℝ) * UFun 0 t + (getListI cPhi 1 : ℝ) * UFun 1 t +
      ∑ d ∈ Finset.Ico 2 86, (getListI cPhi d : ℝ) * UFun d t := by
    have h1 := Finset.sum_range_add_sum_Ico (fun k => (getListI cPhi k : ℝ) * UFun k t) (by decide : 2 ≤ 86)
    rw [← h1, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsplit1]
  have hcomb : (getListI cPhi 0 : ℝ) * UFun 0 t + (getListI cPhi 1 : ℝ) * UFun 1 t +
      ∑ d ∈ Finset.Ico 2 86, (getListI cPhi d : ℝ) * UFun d t -
      ∑ d ∈ Finset.Ico 2 86, (getListI cPhi d : ℝ) * UFun (d - 2) t =
      (getListI cPhi 0 : ℝ) * UFun 0 t + (getListI cPhi 1 : ℝ) * UFun 1 t +
      ∑ d ∈ Finset.Ico 2 86, (getListI cPhi d : ℝ) * (UFun d t - UFun (d - 2) t) := by
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    apply congrArg ((getListI cPhi 0 : ℝ) * UFun 0 t + (getListI cPhi 1 : ℝ) * UFun 1 t + ·)
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hcomb]
  have hT_Ico : ∑ d ∈ Finset.Ico 1 86, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val =
      (getListI cPhi 1 : ℝ) * (Polynomial.Chebyshev.T ℝ (1 : ℤ)).eval t.val +
      ∑ d ∈ Finset.Ico 2 86, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by decide : 1 < 86)]; rfl
  rw [hT_Ico, mul_add, Finset.mul_sum]
  have hU0 : UFun 0 t = 1 := by simp [UFun]
  have hU1 : UFun 1 t = 2 * (Polynomial.Chebyshev.T ℝ (1 : ℤ)).eval t.val := by simp [UFun]
  rw [hU0, hU1, mul_one]
  have htail : ∑ d ∈ Finset.Ico 2 86, (getListI cPhi d : ℝ) * (UFun d t - UFun (d - 2) t) =
      ∑ d ∈ Finset.Ico 2 86, 2 * ((getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Ico] at hd
    have hsub := cheb_U_sub_U_eq_two_T (d - 2) t.val
    have he : d - 2 + 2 = d := by omega
    rw [he] at hsub
    change (getListI cPhi d : ℝ) *
      ((Polynomial.Chebyshev.U ℝ (d : ℤ)).eval t.val - (Polynomial.Chebyshev.U ℝ ((d - 2 : ℕ) : ℤ)).eval t.val) = _
    rw [hsub]; ring
  rw [htail]; ring

lemma phiStar_sub_phiCert_lt (t : ISet) : |phiStar t - phiCertFun t| < 1 / 1000000 := by
  rw [phiCertFun_eq_evalB t]
  obtain ⟨hv0, hv1⟩ := vFun_bounds t
  set v := vFun t
  set yS := yStarField t
  set y1 := evalB b1Seq t
  have hyS_b := yStar_bounds t
  have hy_diff : |yS - y1| ≤ 24 / 1000000000 := by
    have heq : yS - y1 = evalB (fun k => bStar k - b1Seq k) t := by
      change evalB bStar t - evalB b1Seq t = _
      exact (evalB_sub isL1_bStar (isL1_ofU Ab1 Db1) t).symm
    rw [heq]
    exact le_trans (abs_evalB_le (isL1_sub isL1_bStar (isL1_ofU Ab1 Db1)) t) bStar_sub_b1_le
  have hy1_b : 0 ≤ y1 ∧ y1 ≤ 99 / 100 := by
    rw [abs_le] at hy_diff
    exact ⟨by linarith, by linarith⟩
  set phi1 : ℝ := 15 * v * y1 ^ 2 / (1 + 5 * v ^ 4 * y1 ^ 4)
  have hpart1 : |phiStar t - phi1| ≤ 72 / 100000000 := by
    dsimp only [phiStar, phi1]
    have hdS : 0 < 1 + 5 * v ^ 4 * yS ^ 4 := by positivity
    have hd1 : 0 < 1 + 5 * v ^ 4 * y1 ^ 4 := by positivity
    have hfac : 15 * v * yS ^ 2 / (1 + 5 * v ^ 4 * yS ^ 4) -
        15 * v * y1 ^ 2 / (1 + 5 * v ^ 4 * y1 ^ 4) =
        15 * v * (yS - y1) * (yS + y1) * (1 - 5 * v ^ 4 * yS ^ 2 * y1 ^ 2) /
          ((1 + 5 * v ^ 4 * yS ^ 4) * (1 + 5 * v ^ 4 * y1 ^ 4)) := by
      field_simp [hdS.ne', hd1.ne']; ring
    rw [hfac, abs_div, abs_of_pos (mul_pos hdS hd1), div_le_iff₀ (mul_pos hdS hd1)]
    have hmid : |1 - 5 * v ^ 4 * yS ^ 2 * y1 ^ 2| ≤ (1 + 5 * v ^ 4 * yS ^ 4) * (1 + 5 * v ^ 4 * y1 ^ 4) := by
      rw [abs_le]
      have hsq : 0 ≤ 5 * v ^ 4 * (yS ^ 2 - y1 ^ 2) ^ 2 := by positivity
      have hnn : 0 ≤ 25 * v ^ 8 * yS ^ 4 * y1 ^ 4 := by positivity
      have hnn2 : 0 ≤ 5 * v ^ 4 * yS ^ 2 * y1 ^ 2 := by positivity
      have hnn3 : 0 ≤ 5 * v ^ 4 * yS ^ 4 := by positivity
      have hnn4 : 0 ≤ 5 * v ^ 4 * y1 ^ 4 := by positivity
      constructor <;> nlinarith
    have hpre : |15 * v * (yS - y1) * (yS + y1)| ≤ 72 / 100000000 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15),
        abs_of_nonneg hv0, abs_of_nonneg (by linarith : 0 ≤ yS + y1)]
      have h1 : 15 * v * |yS - y1| ≤ 15 * 1 * (24 / 1000000000) := by
        have := mul_le_mul hv1 hy_diff (abs_nonneg _) (by norm_num)
        linarith
      nlinarith [abs_nonneg (yS - y1)]
    rw [abs_mul]
    exact mul_le_mul hpre hmid (abs_nonneg _) (by norm_num)
  have hpart2 : |phi1 - evalB phiCertSeq t| ≤ 25 / 100000000 := by
    have hd1 : 1 ≤ 1 + 5 * v ^ 4 * y1 ^ 4 := by nlinarith [show 0 ≤ 5 * v ^ 4 * y1 ^ 4 by positivity]
    have heq : phi1 - evalB phiCertSeq t =
        (15 * v * y1 ^ 2 - (1 + 5 * v ^ 4 * y1 ^ 4) * evalB phiCertSeq t) / (1 + 5 * v ^ 4 * y1 ^ 4) := by
      dsimp only [phi1]
      field_simp [show (0 : ℝ) < 1 + 5 * v ^ 4 * y1 ^ 4 by linarith]
    rw [heq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + 5 * v ^ 4 * y1 ^ 4)]
    refine le_trans (div_le_self (abs_nonneg _) hd1) ?_
    let resAp : ℕ → ℝ := fun k => 15 * bmul vSeq y12Seq k - phiCertSeq k - 5 * bmul (bmul v4Seq y14Seq) phiCertSeq k
    have hresAp_l1 : IsL1 resAp :=
      isL1_sub (isL1_sub (isL1_smul 15 (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _))) (isL1_ofU _ _))
        (isL1_smul 5 (isL1_bmul (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _)) (isL1_ofU _ _)))
    have hresAp_norm : l1Norm resAp ≤ 24 / 100000000 := by
      have h1 : bmul vSeq y12Seq = ofU vAy12Ex (4 * Db1) := bmul_ofU Av Ay12 (by decide) (by decide)
      have h2 : bmul v4Seq y14Seq = ofU v4Ay14Ex (256 * Db1) := bmul_ofU Av4 Ay14 (by decide) (by decide)
      have h3 : bmul (bmul v4Seq y14Seq) phiCertSeq = ofU v4Ay14PhiEx (256 * Db1 * Dphi) := by
        rw [h2]; exact bmul_ofU v4Ay14Ex Aphi (by decide) (by decide)
      have hsupp : ∀ k, 210 ≤ k → resAp k = 0 := fun k hk => by
        dsimp only [resAp, phiCertSeq]; rw [h1, h3]
        rw [ofU_eq_zero_of_ge vAy12Ex _ (by rw [len_vAy12Ex]; omega),
          ofU_eq_zero_of_ge Aphi Dphi (by have : Aphi.length = 86 := (by decide); omega),
          ofU_eq_zero_of_ge v4Ay14PhiEx _ (by rw [len_v4Ay14PhiEx]; omega)]
        ring
      rw [l1Norm_eq_finset_sum 210 hsupp]
      have hsum : ∑ k ∈ Finset.range 210, |resAp k| =
          (zip3L1 (960 * (Dphi : Int)) (-(256 * (Db1 : Int))) (-5) 210 0 vAy12Ex Aphi v4Ay14PhiEx : ℝ) /
            ((256 * Db1 * Dphi : ℕ) : ℝ) := by
        rw [zip3L1_eq_sum _ _ _ 210 0 vAy12Ex Aphi v4Ay14PhiEx
          (by rw [len_vAy12Ex]; decide) (by decide) (by rw [len_v4Ay14PhiEx]; decide), Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Nat.cast_zero, zero_add]
        dsimp only [resAp]; rw [h1, h3]; dsimp only [phiCertSeq, ofU]
        have hpos : (0 : ℝ) < ((256 * Db1 * Dphi : ℕ) : ℝ) := by dsimp only [Db1, Dphi]; positivity
        have heq : 15 * (((k : ℝ) + 1) * (getListI vAy12Ex k : ℝ) / ((4 * Db1 : ℕ) : ℝ)) -
            ((k : ℝ) + 1) * (getListI Aphi k : ℝ) / (Dphi : ℝ) -
            5 * (((k : ℝ) + 1) * (getListI v4Ay14PhiEx k : ℝ) / ((256 * Db1 * Dphi : ℕ) : ℝ)) =
            ((k : ℝ) + 1) * (((960 * (Dphi : Int) : Int) : ℝ) * (getListI vAy12Ex k : ℝ) +
              ((-(256 * (Db1 : Int)) : Int) : ℝ) * (getListI Aphi k : ℝ) +
              ((-5 : Int) : ℝ) * (getListI v4Ay14PhiEx k : ℝ)) /
              ((256 * Db1 * Dphi : ℕ) : ℝ) := by
          dsimp only [Db1, Dphi]; push_cast; ring
        rw [heq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_of_pos hpos]
      rw [hsum]
      have hc : (zip3L1 (960 * (Dphi : Int)) (-(256 * (Db1 : Int))) (-5) 210 0 vAy12Ex Aphi v4Ay14PhiEx : ℝ) ≤
          600000000000000000000 := by exact_mod_cast cert_phi_res
      exact le_trans (div_le_div_of_nonneg_right hc (by dsimp only [Db1, Dphi]; positivity))
        (by dsimp only [Db1, Dphi]; norm_num)
    have hrew : 15 * v * y1 ^ 2 - (1 + 5 * v ^ 4 * y1 ^ 4) * evalB phiCertSeq t =
        evalB resAp t + 15 * v * evalB (fun j => bpow b1Seq 2 j - y12Seq j) t -
        5 * v ^ 4 * evalB phiCertSeq t * evalB (fun j => bpow b1Seq 4 j - y14Seq j) t := by
      have hv4 : evalB v4Seq t = v ^ 4 := by
        have hv4_eq : v4Seq = ofU [42, 48, 27, 8, 1] 256 := rfl
        rw [hv4_eq, ← bpow_vSeq_four, evalB_bpow (isL1_ofU [2, 1] 4) t 4, evalB_vSeq]
      dsimp only [resAp, y1]
      rw [evalB_sub (isL1_sub (isL1_smul 15 (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _))) (isL1_ofU _ _))
            (isL1_smul 5 (isL1_bmul (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _)) (isL1_ofU _ _))),
        evalB_sub (isL1_smul 15 (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _))) (isL1_ofU _ _),
        evalB_smul, evalB_bmul (isL1_ofU _ _) (isL1_ofU _ _), evalB_vSeq',
        evalB_smul, evalB_bmul (isL1_bmul (isL1_ofU _ _) (isL1_ofU _ _)) (isL1_ofU _ _),
        evalB_bmul (isL1_ofU _ _) (isL1_ofU _ _), hv4,
        evalB_sub (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _), evalB_bpow (isL1_ofU _ _) t 2,
        evalB_sub (isL1_bpow (isL1_ofU _ _) 4) (isL1_ofU _ _), evalB_bpow (isL1_ofU _ _) t 4]
      ring
    rw [hrew]
    have hb0 : |evalB resAp t| ≤ 24 / 100000000 := le_trans (abs_evalB_le hresAp_l1 t) hresAp_norm
    have hb2 : |evalB (fun j => bpow b1Seq 2 j - y12Seq j) t| ≤ 1 / 100000000000 :=
      le_trans (abs_evalB_le (isL1_sub (isL1_bpow (isL1_ofU _ _) 2) (isL1_ofU _ _)) t) y12_err
    have hb4 : |evalB (fun j => bpow b1Seq 4 j - y14Seq j) t| ≤ 5 / 100000000000 :=
      le_trans (abs_evalB_le (isL1_sub (isL1_bpow (isL1_ofU _ _) 4) (isL1_ofU _ _)) t) y14_err
    have hbph : |evalB phiCertSeq t| ≤ 11 := le_trans (abs_evalB_le (isL1_ofU Aphi Dphi) t) phiCert_norm_le
    have hv4_le : v ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hv0 hv1 4
    have hterm2 : |15 * v * evalB (fun j => bpow b1Seq 2 j - y12Seq j) t| ≤ 15 / 100000000000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15), abs_of_nonneg hv0]
      nlinarith [abs_nonneg (evalB (fun j => bpow b1Seq 2 j - y12Seq j) t)]
    have hterm3 : |5 * v ^ 4 * evalB phiCertSeq t * evalB (fun j => bpow b1Seq 4 j - y14Seq j) t| ≤
        275 / 100000000000 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
        abs_of_nonneg (pow_nonneg hv0 4)]
      have h1 : 5 * v ^ 4 * |evalB phiCertSeq t| ≤ 55 := by nlinarith [abs_nonneg (evalB phiCertSeq t)]
      nlinarith [abs_nonneg (evalB (fun j => bpow b1Seq 4 j - y14Seq j) t)]
    have ht' := abs_add_le (evalB resAp t) (15 * v * evalB (fun j => bpow b1Seq 2 j - y12Seq j) t)
    have ht2 : |evalB resAp t + 15 * v * evalB (fun j => bpow b1Seq 2 j - y12Seq j) t -
        5 * v ^ 4 * evalB phiCertSeq t * evalB (fun j => bpow b1Seq 4 j - y14Seq j) t| ≤
        |evalB resAp t + 15 * v * evalB (fun j => bpow b1Seq 2 j - y12Seq j) t| +
        |5 * v ^ 4 * evalB phiCertSeq t * evalB (fun j => bpow b1Seq 4 j - y14Seq j) t| := by
      rw [sub_eq_add_neg]
      exact le_trans (abs_add_le _ _) (by rw [abs_neg])
    linarith
  have htri := abs_sub_le (phiStar t) phi1 (evalB phiCertSeq t)
  linarith

/-! ### Section 4: Matrix Entries of phiCert and Upper Bound phiStar ≤ 39/10 -/

lemma interval_integral_cos_nat (k : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ)) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hcomp := intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hkne (a := (0 : ℝ)) (b := Real.pi)
    have hcos_int : (∫ x in (0 : ℝ)..((k : ℝ) * Real.pi), Real.cos x) =
        Real.sin ((k : ℝ) * Real.pi) - Real.sin 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
        (Real.continuous_cos.intervalIntegrable _ _)
    rw [hcomp, mul_zero, hcos_int, Real.sin_nat_mul_pi, Real.sin_zero, sub_zero, smul_zero, if_neg hk]

lemma integral_T_U_U (d i j : ℕ) :
    (∫ t : ISet, (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t ∂mu) =
      (if d = 0 then 1 else (1 / 2 : ℝ)) *
        ((if d = i - j + (j - i) then (1 : ℝ) else 0) - (if d = i + j + 2 then (1 : ℝ) else 0)) := by
  have hcont : Continuous (fun t : ISet => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t) := by
    refine (((Polynomial.continuous _).comp continuous_subtype_val).mul ?_).mul ?_ <;>
      exact (Polynomial.continuous _).comp continuous_subtype_val
  rw [integral_mu_eq _ hcont]
  have htrig : ∀ θ : ℝ,
      ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (cosI θ).val * UFun i (cosI θ) * UFun j (cosI θ)) * Real.sin θ ^ 2 =
      (1 / 4 : ℝ) * (Real.cos (((i - j + (j - i) + d : ℕ) : ℝ) * θ) +
        Real.cos (((i - j + (j - i) - d + (d - (i - j + (j - i))) : ℕ) : ℝ) * θ) -
        Real.cos (((i + j + 2 + d : ℕ) : ℝ) * θ) -
        Real.cos (((i + j + 2 - d + (d - (i + j + 2)) : ℕ) : ℝ) * θ)) := by
    intro θ
    dsimp only [cosI, UFun]
    have hT : (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ) = Real.cos ((d : ℝ) * θ) := by
      simpa using Polynomial.Chebyshev.T_real_cos θ (d : ℤ)
    have hUi : (Polynomial.Chebyshev.U ℝ (i : ℤ)).eval (Real.cos θ) * Real.sin θ = Real.sin (((i : ℝ) + 1) * θ) := by
      have h := Polynomial.Chebyshev.U_real_cos θ (i : ℤ)
      push_cast at h; exact h
    have hUj : (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ) * Real.sin θ = Real.sin (((j : ℝ) + 1) * θ) := by
      have h := Polynomial.Chebyshev.U_real_cos θ (j : ℤ)
      push_cast at h; exact h
    have hstep : (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ) *
        (Polynomial.Chebyshev.U ℝ (i : ℤ)).eval (Real.cos θ) *
        (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ) * Real.sin θ ^ 2 =
        Real.cos ((d : ℝ) * θ) * (Real.sin (((i : ℝ) + 1) * θ) * Real.sin (((j : ℝ) + 1) * θ)) := by
      rw [← hT, ← hUi, ← hUj]; ring
    rw [hstep]
    have hcos_abs (a b : ℕ) : Real.cos (((a - b + (b - a) : ℕ) : ℝ) * θ) = Real.cos (((a : ℝ) - (b : ℝ)) * θ) := by
      rcases le_total a b with hab | hba
      · have he : a - b + (b - a) = b - a := by omega
        rw [he, Nat.cast_sub hab, show ((b : ℝ) - a) * θ = -(((a : ℝ) - b) * θ) by ring, Real.cos_neg]
      · have he : a - b + (b - a) = a - b := by omega
        rw [he, Nat.cast_sub hba]
    rw [hcos_abs (i - j + (j - i)) d, hcos_abs (i + j + 2) d]
    have habs_ij : Real.cos (((i - j + (j - i) : ℕ) : ℝ) * θ) = Real.cos (((i : ℝ) - (j : ℝ)) * θ) := hcos_abs i j
    have hsin_prod : Real.sin (((i : ℝ) + 1) * θ) * Real.sin (((j : ℝ) + 1) * θ) =
        (1 / 2 : ℝ) * (Real.cos (((i - j + (j - i) : ℕ) : ℝ) * θ) - Real.cos (((i + j + 2 : ℕ) : ℝ) * θ)) := by
      rw [habs_ij]
      have h1 : ((i : ℝ) - (j : ℝ)) * θ = ((i : ℝ) + 1) * θ - ((j : ℝ) + 1) * θ := by ring
      have h2 : ((i + j + 2 : ℕ) : ℝ) * θ = ((i : ℝ) + 1) * θ + ((j : ℝ) + 1) * θ := by push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
    rw [hsin_prod]
    have hp1 : ((i - j + (j - i) + d : ℕ) : ℝ) * θ = ((i - j + (j - i) : ℕ) : ℝ) * θ + (d : ℝ) * θ := by push_cast; ring
    have hm1 : (((i - j + (j - i) : ℕ) : ℝ) - (d : ℝ)) * θ = ((i - j + (j - i) : ℕ) : ℝ) * θ - (d : ℝ) * θ := by ring
    have hp2 : ((i + j + 2 + d : ℕ) : ℝ) * θ = ((i + j + 2 : ℕ) : ℝ) * θ + (d : ℝ) * θ := by push_cast; ring
    have hm2 : (((i + j + 2 : ℕ) : ℝ) - (d : ℝ)) * θ = ((i + j + 2 : ℕ) : ℝ) * θ - (d : ℝ) * θ := by ring
    rw [hp1, hm1, hp2, hm2, Real.cos_add, Real.cos_sub, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [htrig]
  have hi (k : ℕ) : IntervalIntegrable (fun θ => Real.cos ((k : ℝ) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (((hi _).add (hi _)).sub (hi _)) (hi _),
    intervalIntegral.integral_sub ((hi _).add (hi _)) (hi _),
    intervalIntegral.integral_add (hi _) (hi _),
    interval_integral_cos_nat, interval_integral_cos_nat,
    interval_integral_cos_nat, interval_integral_cos_nat]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hne1 : i + j + 2 + d ≠ 0 := by omega
  have hne2 : i + j + 2 ≠ 0 := by omega
  have hiff (a b : ℕ) : a - b + (b - a) = 0 ↔ b = a := by omega
  rw [ite_eq_right hne1]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte, add_zero, Nat.sub_zero, Nat.zero_sub]
    rw [ite_eq_right hne2, ite_eq_right (show ¬ (0 = i + j + 2) by omega)]
    by_cases hij : i - j + (j - i) = 0
    · rw [ite_eq_left hij, ite_eq_left hij.symm]; field_simp [hpi]; ring
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]; ring
  · rw [ite_eq_right hd0, ite_eq_right (show i - j + (j - i) + d ≠ 0 by omega)]
    simp only [hiff]
    by_cases h1 : d = i - j + (j - i) <;> by_cases h2 : d = i + j + 2
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2, ite_eq_left h2]; field_simp [hpi]; ring
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h2]; field_simp [hpi]; ring
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]; field_simp [hpi]; ring
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]; ring

lemma phiCert_matrix_entry (i j : ℕ) :
    (∫ t : ISet, phiCertFun t * UFun i t * UFun j t ∂mu) =
      (getListI cPhi (i - j + (j - i)) : ℝ) / (10 : ℝ) ^ 10 -
      (getListI cPhi (i + j + 2) : ℝ) / (10 : ℝ) ^ 10 := by
  have hphi_eq : ∀ t : ISet, phiCertFun t * UFun i t * UFun j t =
      ((getListI cPhi 0 : ℝ) * ((Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval t.val * UFun i t * UFun j t) +
        ∑ d ∈ Finset.Ico 1 86, (2 * (getListI cPhi d : ℝ)) *
          ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t)) / (Dphi : ℝ) := by
    intro t; dsimp only [phiCertFun]
    simp only [Polynomial.Chebyshev.T_zero, Polynomial.eval_one, one_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply congrArg (· / (Dphi : ℝ))
    rw [add_mul, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply congrArg₂ (· + ·)
    · ring
    · refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hphi_eq]
  have hcont_t (d : ℕ) : Continuous (fun t : ISet => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t) := by
    refine (((Polynomial.continuous _).comp continuous_subtype_val).mul ?_).mul ?_ <;>
      exact (Polynomial.continuous _).comp continuous_subtype_val
  have hint (d : ℕ) : Integrable (fun t : ISet => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t) mu :=
    integrable_mu_of_continuous (hcont_t d)
  have hint0 : Integrable (fun t : ISet => (getListI cPhi 0 : ℝ) * ((Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval t.val * UFun i t * UFun j t)) mu :=
    (hint 0).const_mul _
  have hint_sum : Integrable (fun t : ISet =>
      ∑ d ∈ Finset.Ico 1 86, (2 * (getListI cPhi d : ℝ)) *
        ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t)) mu :=
    integrable_mu_of_continuous (by fun_prop)
  have hsum_int : ∀ s : Finset ℕ,
      (∫ t : ISet, ∑ d ∈ s, (2 * (getListI cPhi d : ℝ)) *
          ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t) ∂mu) =
        ∑ d ∈ s, ∫ t : ISet, (2 * (getListI cPhi d : ℝ)) *
          ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t) ∂mu := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : (fun t : ISet => ∑ d ∈ insert a s, (2 * (getListI cPhi d : ℝ)) *
          ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t)) =
          fun t => (2 * (getListI cPhi a : ℝ)) * ((Polynomial.Chebyshev.T ℝ (a : ℤ)).eval t.val * UFun i t * UFun j t) +
            ∑ d ∈ s, (2 * (getListI cPhi d : ℝ)) * ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val * UFun i t * UFun j t) := by
        ext t; exact Finset.sum_insert ha
      rw [h1, integral_add ((hint a).const_mul _) (integrable_mu_of_continuous (by fun_prop)),
        ih, Finset.sum_insert ha]
  rw [integral_div, integral_add hint0 hint_sum, integral_const_mul, hsum_int]
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, integral_T_U_U 0 i j]
  simp_rw [integral_const_mul, integral_T_U_U]
  simp only [↓reduceIte, one_mul]
  have hsum_all : (getListI cPhi 0 : ℝ) *
        ((if 0 = i - j + (j - i) then (1 : ℝ) else 0) - (if 0 = i + j + 2 then (1 : ℝ) else 0)) +
      ∑ d ∈ Finset.Ico 1 86, 2 * (getListI cPhi d : ℝ) * ((if d = 0 then 1 else (1 / 2 : ℝ)) *
        ((if d = i - j + (j - i) then (1 : ℝ) else 0) - (if d = i + j + 2 then (1 : ℝ) else 0))) =
      ∑ d ∈ Finset.range 86, (getListI cPhi d : ℝ) *
        ((if d = i - j + (j - i) then (1 : ℝ) else 0) - (if d = i + j + 2 then (1 : ℝ) else 0)) := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun d => (getListI cPhi d : ℝ) *
      ((if d = i - j + (j - i) then (1 : ℝ) else 0) - (if d = i + j + 2 then (1 : ℝ) else 0))) (by decide : 1 ≤ 86)
    rw [← hsplit, Finset.sum_range_one]
    apply congrArg ((getListI cPhi 0 : ℝ) * ((if 0 = i - j + (j - i) then (1 : ℝ) else 0) - (if 0 = i + j + 2 then (1 : ℝ) else 0)) + ·)
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Ico] at hd
    rw [ite_eq_right (by omega : d ≠ 0)]; ring
  rw [hsum_all]
  have hlen : cPhi.length = 86 := by decide
  have heval_pick (m : ℕ) :
      ∑ d ∈ Finset.range 86, (getListI cPhi d : ℝ) * (if d = m then (1 : ℝ) else 0) = (getListI cPhi m : ℝ) := by
    by_cases hm : m < 86
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hdm; simp [hdm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · have h0 : getListI cPhi m = 0 := by
        dsimp only [getListI]; rw [List.getElem?_eq_none (by omega)]; rfl
      rw [h0, Int.cast_zero]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [if_neg (by omega), mul_zero]
  have hsub : ∑ d ∈ Finset.range 86, (getListI cPhi d : ℝ) *
      ((if d = i - j + (j - i) then (1 : ℝ) else 0) - (if d = i + j + 2 then (1 : ℝ) else 0)) =
      (getListI cPhi (i - j + (j - i)) : ℝ) - (getListI cPhi (i + j + 2) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, heval_pick]
  rw [hsub, sub_div]
  have hD : (Dphi : ℝ) = (10 : ℝ) ^ 10 := by dsimp only [Dphi]; norm_num
  rw [hD]

lemma hasDerivAt_cheb_T (d : ℕ) (x : ℝ) :
    HasDerivAt (fun s => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s)
      ((d : ℝ) * (if d = 0 then 0 else (Polynomial.Chebyshev.U ℝ ((d - 1 : ℕ) : ℤ)).eval x)) x := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      simp only [Nat.cast_zero, ↓reduceIte, zero_mul, Polynomial.Chebyshev.T_zero, Polynomial.eval_one]
      exact hasDerivAt_const x (1 : ℝ)
    | 1 =>
      simp only [Nat.cast_one, one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
        Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_zero, Polynomial.eval_X, Polynomial.eval_one, mul_one]
      exact hasDerivAt_id x
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hrec : (fun s => (Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ)).eval s) =
          fun s => 2 * s * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval s -
            (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval s := by
        ext s
        have h := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
        rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, h,
          show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
        simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      rw [hrec]
      have hd_mul : HasDerivAt (fun s => 2 * s * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval s)
          (2 * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval x +
            2 * x * (((k + 1 : ℕ) : ℝ) * (if k + 1 = 0 then 0 else (Polynomial.Chebyshev.U ℝ ((k + 1 - 1 : ℕ) : ℤ)).eval x))) x := by
        have hlin : HasDerivAt (fun s => 2 * s) 2 x := by
          simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
        exact hlin.mul h1
      have hd := hd_mul.sub h2
      convert hd using 1
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      cases k with
      | zero =>
        simp [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one]
        ring
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have h2T := cheb_U_sub_U_eq_two_T m x
        have hUrec := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ (m : ℤ))
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at hUrec
        have hm2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by omega
        have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
        have hsub : m + 1 + 2 - 1 = m + 2 := by omega
        rw [hsub, hm2]
        rw [hm2] at h2T
        push_cast
        linear_combination ((m : ℝ) + 2) * hUrec + h2T

lemma abs_T_sub_T_le (d : ℕ) {a b : ℝ} (ha : a ∈ ISet) (hb : b ∈ ISet) :
    |(Polynomial.Chebyshev.T ℝ (d : ℤ)).eval a - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval b| ≤
      (d : ℝ) ^ 2 * |a - b| := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  · have hbound : ∀ x ∈ ISet,
        |(d : ℝ) * (if d = 0 then 0 else (Polynomial.Chebyshev.U ℝ ((d - 1 : ℕ) : ℤ)).eval x)| ≤ (d : ℝ) ^ 2 := by
      intro x hx
      cases d with
      | zero => simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
        have hU : |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x| ≤ (k : ℝ) + 1 := abs_U_le k ⟨x, hx⟩
        have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hk1, sq]
        exact mul_le_mul_of_nonneg_left hU (by positivity)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcont : ContinuousOn (fun s => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s) (Set.Icc a b) :=
        (Polynomial.continuous _).continuousOn
      obtain ⟨ξ, hξm, hξ⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont (fun x _ => hasDerivAt_cheb_T d x)
      have hξI : ξ ∈ ISet := ⟨le_trans ha.1 hξm.1.le, le_trans hξm.2.le hb.2⟩
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have heq : (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval b - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval a =
          ((d : ℝ) * (if d = 0 then 0 else (Polynomial.Chebyshev.U ℝ ((d - 1 : ℕ) : ℤ)).eval ξ)) * (b - a) :=
        ((eq_div_iff hba).mp hξ).symm
      rw [← abs_neg, neg_sub, heq, abs_mul, ← abs_neg (a - b), neg_sub]
      exact mul_le_mul_of_nonneg_right (hbound ξ hξI) (abs_nonneg _)
    · have hcont : ContinuousOn (fun s => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s) (Set.Icc b a) :=
        (Polynomial.continuous _).continuousOn
      obtain ⟨ξ, hξm, hξ⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont (fun x _ => hasDerivAt_cheb_T d x)
      have hξI : ξ ∈ ISet := ⟨le_trans hb.1 hξm.1.le, le_trans hξm.2.le ha.2⟩
      have hab : a - b ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have heq : (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval a - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval b =
          ((d : ℝ) * (if d = 0 then 0 else (Polynomial.Chebyshev.U ℝ ((d - 1 : ℕ) : ℤ)).eval ξ)) * (a - b) :=
        ((eq_div_iff hab).mp hξ).symm
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound ξ hξI) (abs_nonneg _)

lemma abs_T_le_one (d : ℕ) (t : ISet) : |(Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val| ≤ 1 := by
  have h := Polynomial.Chebyshev.T_real_cos (Real.arccos t.val) (d : ℤ)
  rw [Real.cos_arccos t.property.1 t.property.2] at h
  rw [h]; exact Real.abs_cos_le_one _

lemma evalPhi16Go_spec (num : Int) (cs : List Int) (k : ℕ) (sPrev sCurr acc : Int)
    (hPrev : (sPrev : ℝ) = (512 : ℝ) ^ k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((num : ℝ) / 512))
    (hCurr : (sCurr : ℝ) = (512 : ℝ) ^ (k + 1) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval ((num : ℝ) / 512)) :
    (evalPhi16Go num cs sPrev sCurr acc : ℝ) =
      (512 : ℝ) ^ cs.length * (acc : ℝ) +
      (512 : ℝ) ^ (k + cs.length) *
        (2 * ∑ j ∈ Finset.range cs.length,
          (getListI cs j : ℝ) * (Polynomial.Chebyshev.T ℝ ((k + 1 + j : ℕ) : ℤ)).eval ((num : ℝ) / 512)) := by
  induction cs generalizing k sPrev sCurr acc with
  | nil => simp [evalPhi16Go]
  | cons c cs ih =>
    rw [evalPhi16Go, List.length_cons]
    have hNext : ((2 * num * sCurr - 262144 * sPrev : Int) : ℝ) =
        (512 : ℝ) ^ (k + 2) * (Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ)).eval ((num : ℝ) / 512) := by
      have hT := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, hT]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      push_cast
      rw [hPrev, hCurr, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
      ring
    rw [ih (k + 1) sCurr (2 * num * sCurr - 262144 * sPrev) (512 * acc + 2 * c * sCurr) hCurr hNext]
    rw [Finset.sum_range_succ']
    have h0 : getListI (c :: cs) 0 = c := rfl
    rw [h0, add_zero]
    have hsh : ∑ j ∈ Finset.range cs.length,
          (getListI cs j : ℝ) * (Polynomial.Chebyshev.T ℝ ((k + 1 + 1 + j : ℕ) : ℤ)).eval ((num : ℝ) / 512) =
        ∑ j ∈ Finset.range cs.length,
          (getListI (c :: cs) (j + 1) : ℝ) * (Polynomial.Chebyshev.T ℝ ((k + 1 + (j + 1) : ℕ) : ℤ)).eval ((num : ℝ) / 512) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : getListI (c :: cs) (j + 1) = getListI cs j := rfl
      have ha : k + 1 + 1 + j = k + 1 + (j + 1) := by omega
      rw [hs, ha]
    rw [hsh]
    push_cast
    rw [hCurr]
    have hp1 : (512 : ℝ) ^ (cs.length + 1) = (512 : ℝ) ^ cs.length * 512 := pow_succ _ _
    have hp2 : (512 : ℝ) ^ (k + 1 + cs.length) = (512 : ℝ) ^ (k + (cs.length + 1)) := by congr 1; omega
    have hp3 : (512 : ℝ) ^ cs.length * (512 : ℝ) ^ (k + 1) = (512 : ℝ) ^ (k + (cs.length + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hp1, hp2]
    have hTk1 : (Polynomial.Chebyshev.T ℝ (((k : ℤ) + 1 : ℤ))).eval ((num : ℝ) / 512) =
        (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval ((num : ℝ) / 512) := by
      congr 2
    rw [hTk1]
    linear_combination 2 * (c : ℝ) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval ((num : ℝ) / 512) * hp3

lemma checkPhi16GridAux_sound (n : ℕ) (start : Int) (h : checkPhi16GridAux n start = true) :
    ∀ k : ℕ, k < n → evalPhi16At (start + (k : Int)) ≤ phi16Bound := by
  induction n generalizing start with
  | zero => intro k hk; omega
  | succ m ih =>
    dsimp only [checkPhi16GridAux] at h
    rw [Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using of_decide_eq_true h.1
    | succ j =>
      have h1 := ih (start + 1) h.2 j (by omega)
      have heq : start + 1 + (j : Int) = start + ((j + 1 : ℕ) : Int) := by omega
      rwa [heq] at h1

lemma foldl_abs_eq (L : List Int) (init : Int) :
    ((L.foldl (fun s c => s + (c.natAbs : Int)) init : Int) : ℝ) =
      (init : ℝ) + ∑ j ∈ Finset.range L.length, |(getListI L j : ℝ)| := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih, List.length_cons, Finset.sum_range_succ']
    have h0 : getListI (a :: as) 0 = a := rfl
    rw [h0]; push_cast
    have hsh : ∑ j ∈ Finset.range as.length, |(getListI as j : ℝ)| =
        ∑ j ∈ Finset.range as.length, |(getListI (a :: as) (j + 1) : ℝ)| :=
      Finset.sum_congr rfl fun j _ => rfl
    rw [hsh]; ring

lemma phiDeriv16Go_eq (d : ℕ) (L : List Int) :
    (phiDeriv16Go d L : ℝ) =
      ∑ j ∈ Finset.range L.length, ((d + j : ℕ) : ℝ) ^ 2 * |(getListI L j : ℝ)| := by
  induction L generalizing d with
  | nil => simp [phiDeriv16Go]
  | cons a as ih =>
    rw [phiDeriv16Go, List.length_cons, Finset.sum_range_succ']
    push_cast
    rw [ih (d + 1)]
    have h0 : getListI (a :: as) 0 = a := rfl
    rw [h0, add_zero]
    have hsh : ∑ j ∈ Finset.range as.length, ((d + 1 + j : ℕ) : ℝ) ^ 2 * |(getListI as j : ℝ)| =
        ∑ j ∈ Finset.range as.length, ((d + (j + 1) : ℕ) : ℝ) ^ 2 * |(getListI (a :: as) (j + 1) : ℝ)| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : getListI (a :: as) (j + 1) = getListI as j := rfl
      have ha : d + 1 + j = d + (j + 1) := by omega
      rw [hs, ha]
    rw [hsh]; push_cast; ring

lemma phiCertFun_le_3898 (t : ISet) : phiCertFun t ≤ 3898 / 1000 := by
  let num : Int := Int.floor (512 * t.val + 1 / 2)
  have hnum_lo : -512 ≤ num := by
    have h1 : (-512 : ℝ) ≤ 512 * t.val + 1 / 2 := by linarith [t.property.1]
    exact Int.le_floor.mpr (by exact_mod_cast h1)
  have hnum_hi : num ≤ 512 := by
    have h1 : 512 * t.val + 1 / 2 < (513 : ℝ) := by linarith [t.property.2]
    have hlt : num < 513 := Int.floor_lt.mpr (by exact_mod_cast h1)
    omega
  set s : ℝ := (num : ℝ) / 512
  have hsI : s ∈ ISet := by
    have h1 : (-512 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum_lo
    have h2 : (num : ℝ) ≤ (512 : ℝ) := by exact_mod_cast hnum_hi
    exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
  have hts : |t.val - s| ≤ 1 / 1024 := by
    have hf1 : (num : ℝ) ≤ 512 * t.val + 1 / 2 := Int.floor_le _
    have hf2 : 512 * t.val + 1 / 2 < (num : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]; dsimp only [s]; constructor <;> linarith
  let phi16 : ℝ → ℝ := fun x =>
    ((getListI cPhi 0 : ℝ) +
      2 * ∑ d ∈ Finset.Ico 1 17, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x) / (Dphi : ℝ)
  have hgrid : phi16 s ≤ 381 / 100 := by
    have hk_lt : (num + 512).toNat < 1025 := by omega
    have hchk := checkPhi16GridAux_sound 1025 (-512) cert_phi16_grid (num + 512).toNat hk_lt
    have hnum_eq : (-512 : Int) + (((num + 512).toNat : ℕ) : Int) = num := by omega
    rw [hnum_eq] at hchk
    have hspec := evalPhi16Go_spec num cPhi16Tail 0 1 num (cPhi.headD 0)
      (by simp) (by simp; ring)
    have hlen16 : cPhi16Tail.length = 16 := by decide
    rw [hlen16, zero_add] at hspec
    have hget16 : ∀ j ∈ Finset.range 16, getListI cPhi16Tail j = getListI cPhi (j + 1) := by
      intro j hj
      have h := Finset.mem_range.mp hj
      dsimp only [getListI, cPhi16Tail]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      congr 2; omega
    have hsum16 : ∑ j ∈ Finset.range 16,
          (getListI cPhi16Tail j : ℝ) * (Polynomial.Chebyshev.T ℝ ((0 + 1 + j : ℕ) : ℤ)).eval s =
        ∑ d ∈ Finset.Ico 1 17, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro j1 _ j2 _ heq; omega
      · intro d hd; rw [Finset.mem_Ico] at hd; exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [hget16 j hj]
        have ha : 0 + 1 + j = j + 1 := by omega
        rw [ha]
    have hhead : cPhi.headD 0 = getListI cPhi 0 := headD_eq_getListI cPhi
    have heval : (evalPhi16At num : ℝ) = (512 : ℝ) ^ 16 * (Dphi : ℝ) * phi16 s := by
      dsimp only [evalPhi16At, phi16]
      rw [hspec, hsum16, hhead]
      have hD : (Dphi : ℝ) ≠ 0 := by dsimp only [Dphi]; norm_num
      field_simp [hD]
    have hchkR : (evalPhi16At num : ℝ) ≤ (phi16Bound : ℝ) := by exact_mod_cast hchk
    rw [heval] at hchkR
    dsimp only [phi16Bound, Dphi] at hchkR
    push_cast at hchkR
    have hpos : (0 : ℝ) < (512 : ℝ) ^ 16 * 10000000000 := by positivity
    nlinarith
  have hlip : |phi16 t.val - phi16 s| ≤ 65 / 1000 := by
    dsimp only [phi16]
    have hsub : ((getListI cPhi 0 : ℝ) + 2 * ∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val) / (Dphi : ℝ) -
        ((getListI cPhi 0 : ℝ) + 2 * ∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s) / (Dphi : ℝ) =
        (2 * ∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) *
          ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s)) / (Dphi : ℝ) := by
      rw [← sub_div]
      congr 1
      have hdiff_s : (∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val) -
          (∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s) =
          ∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) *
            ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => by ring
      linarith
    rw [hsub, abs_div, abs_of_pos (by dsimp only [Dphi]; positivity : (0 : ℝ) < (Dphi : ℝ)),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum_b : |∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) *
        ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s)| ≤
        (∑ d ∈ Finset.Ico (1 : ℕ) 17, (d : ℝ) ^ 2 * |(getListI cPhi d : ℝ)|) * |t.val - s| := by
      rw [Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
      rw [abs_mul]
      have hTd := abs_T_sub_T_le d t.property hsI
      have hmul := mul_le_mul_of_nonneg_left hTd (abs_nonneg (getListI cPhi d : ℝ))
      linarith
    have hderiv_eq : (phiDeriv16Int : ℝ) = 2 * ∑ d ∈ Finset.Ico (1 : ℕ) 17, (d : ℝ) ^ 2 * |(getListI cPhi d : ℝ)| := by
      dsimp only [phiDeriv16Int]
      rw [Int.cast_mul, Int.cast_ofNat, phiDeriv16Go_eq 1 cPhi16Tail]
      have hlen16 : cPhi16Tail.length = 16 := by decide
      rw [hlen16]
      apply congrArg (2 * ·)
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro j1 _ j2 _ heq; omega
      · intro d hd; rw [Finset.mem_Ico] at hd; exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have h := Finset.mem_range.mp hj
        have hget : getListI cPhi16Tail j = getListI cPhi (j + 1) := by
          dsimp only [getListI, cPhi16Tail]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 2; omega
        rw [hget, show 1 + j = j + 1 by omega]
    have hderiv_le : (phiDeriv16Int : ℝ) ≤ 662000000000 := by exact_mod_cast cert_phi_deriv16
    have hprod : 2 * |∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) *
        ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s)| ≤
        662000000000 * (1 / 1024 : ℝ) := by
      have h1 : 2 * |∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) *
          ((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval s)| ≤
          (2 * ∑ d ∈ Finset.Ico (1 : ℕ) 17, (d : ℝ) ^ 2 * |(getListI cPhi d : ℝ)|) * |t.val - s| := by linarith
      have h2 : (2 * ∑ d ∈ Finset.Ico (1 : ℕ) 17, (d : ℝ) ^ 2 * |(getListI cPhi d : ℝ)|) * |t.val - s| ≤
          662000000000 * (1 / 1024 : ℝ) :=
        mul_le_mul (by linarith [hderiv_eq, hderiv_le]) hts (abs_nonneg _) (by norm_num)
      linarith
    have hdiv := div_le_div_of_nonneg_right hprod (by dsimp only [Dphi]; positivity : (0 : ℝ) ≤ (Dphi : ℝ))
    exact le_trans hdiv (by dsimp only [Dphi]; norm_num)
  have htail : |phiCertFun t - phi16 t.val| ≤ 22 / 1000 := by
    dsimp only [phiCertFun, phi16]
    have hsp := Finset.sum_Ico_consecutive (fun d => (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val)
      (by decide : 1 ≤ 17) (by decide : 17 ≤ 86)
    rw [← hsp]
    have hsub : ((getListI cPhi 0 : ℝ) + 2 * ((∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val) +
          ∑ d ∈ Finset.Ico (17 : ℕ) 86, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val)) / (Dphi : ℝ) -
        ((getListI cPhi 0 : ℝ) + 2 * ∑ d ∈ Finset.Ico (1 : ℕ) 17, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val) / (Dphi : ℝ) =
        (2 * ∑ d ∈ Finset.Ico (17 : ℕ) 86, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val) / (Dphi : ℝ) := by ring
    rw [hsub, abs_div, abs_of_pos (by dsimp only [Dphi]; positivity : (0 : ℝ) < (Dphi : ℝ)),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsb : |∑ d ∈ Finset.Ico (17 : ℕ) 86, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val| ≤
        ∑ d ∈ Finset.Ico (17 : ℕ) 86, |(getListI cPhi d : ℝ)| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
      rw [abs_mul]
      have h1 := mul_le_mul_of_nonneg_left (abs_T_le_one d t) (abs_nonneg (getListI cPhi d : ℝ))
      simpa using h1
    have htail_eq : (phiTail17Int : ℝ) = 2 * ∑ d ∈ Finset.Ico (17 : ℕ) 86, |(getListI cPhi d : ℝ)| := by
      dsimp only [phiTail17Int]
      rw [Int.cast_mul, Int.cast_ofNat, foldl_abs_eq (cPhi.drop 17) 0]
      simp only [Int.cast_zero, zero_add]
      have hlen17 : (cPhi.drop 17).length = 69 := by decide
      rw [hlen17]
      apply congrArg (2 * ·)
      refine Finset.sum_bij (fun j _ => j + 17) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro j1 _ j2 _ heq; omega
      · intro d hd; rw [Finset.mem_Ico] at hd; exact ⟨d - 17, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        have hget : getListI (cPhi.drop 17) j = getListI cPhi (j + 17) := by
          dsimp only [getListI]; rw [List.getElem?_drop]; congr 2; omega
        rw [hget]
    have ht_le : (phiTail17Int : ℝ) ≤ 220000000 := by exact_mod_cast cert_phi_tail17
    have hdiv := div_le_div_of_nonneg_right (show 2 * |∑ d ∈ Finset.Ico (17 : ℕ) 86, (getListI cPhi d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val| ≤ 220000000 by linarith)
      (by dsimp only [Dphi]; positivity : (0 : ℝ) ≤ (Dphi : ℝ))
    exact le_trans hdiv (by dsimp only [Dphi]; norm_num)
  rw [abs_le] at hlip htail
  linarith

set_option maxRecDepth 4000 in
lemma phiStar_le_39_10 (t : ISet) : phiStar t ≤ 39 / 10 := by
  have h1 : phiStar t - phiCertFun t < 1 / 1000000 := (abs_lt.mp (phiStar_sub_phiCert_lt t)).2
  have h2 : phiCertFun t ≤ 3898 / 1000 := phiCertFun_le_3898 t
  have h3 : phiStar t < 1 / 1000000 + 3898 / 1000 := by
    have := add_lt_add_of_lt_of_le h1 h2
    rwa [sub_add_cancel] at this
  exact le_of_lt (lt_trans h3 (by norm_num))

/-! ### Section 5: Tight Low-3 Approximation of cStar and Energy Cap a(c) ≤ 41827/10^6 -/

noncomputable def refApprox : Fin 3 → ℝ :=
  fun i => match i.val with
    | 0 => 295209728 / 1000000000
    | 1 => 222943367 / 1000000000
    | _ => 139862963 / 1000000000

lemma WStar_sub_W1_le :
    l1Norm (fun k => WStarSeq k - (b1Seq k + bmul v4Seq y15Seq k)) ≤ 4 / 10000000 := by
  have hrew : (fun k => WStarSeq k - (b1Seq k + bmul v4Seq y15Seq k)) =
      fun k => (bStar k - b1Seq k) +
        (bmul v4Seq (fun j => bpow bStar 5 j - bpow b1Seq 5 j) k +
         bmul v4Seq (fun j => bpow b1Seq 5 j - y15Seq j) k) := by
    ext k; dsimp only [WStarSeq]
    rw [bmul_sub_right (isL1_ofU _ _) (isL1_bpow isL1_bStar 5) (isL1_bpow (isL1_ofU _ _) 5),
      bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 5) (isL1_ofU _ _)]
    ring
  rw [hrew]
  have hsub5 := l1Norm_bpow_sub_le isL1_bStar (isL1_ofU Ab1 Db1) 5 bStar_norm_le (by linarith [b1_norm_le])
  have htri1 := l1Norm_add_le (isL1_sub isL1_bStar (isL1_ofU Ab1 Db1))
    (isL1_add (isL1_bmul (isL1_ofU Av4 256) (isL1_sub (isL1_bpow isL1_bStar 5) (isL1_bpow (isL1_ofU Ab1 Db1) 5)))
      (isL1_bmul (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 5) (isL1_ofU Ay15 Db1))))
  have htri2 := l1Norm_add_le
    (isL1_bmul (isL1_ofU Av4 256) (isL1_sub (isL1_bpow isL1_bStar 5) (isL1_bpow (isL1_ofU Ab1 Db1) 5)))
    (isL1_bmul (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 5) (isL1_ofU Ay15 Db1)))
  have h1 := l1Norm_bmul_le (isL1_ofU Av4 256) (isL1_sub (isL1_bpow isL1_bStar 5) (isL1_bpow (isL1_ofU Ab1 Db1) 5))
  rw [l1Norm_v4Seq', one_mul] at h1
  have h2 := l1Norm_bmul_le (isL1_ofU Av4 256) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 5) (isL1_ofU Ay15 Db1))
  rw [l1Norm_v4Seq', one_mul] at h2
  norm_num at hsub5
  nlinarith [htri1, htri2, h1, h2, hsub5, bStar_sub_b1_le, y15_err, l1Norm_nonneg (fun k => bStar k - b1Seq k)]

lemma cStar_low3_approx (i : Fin 3) :
    |cStar ⟨i.val, by omega⟩ - refApprox i| ≤ 1 / 1000000 := by
  have hP1 : bmul v4Seq y15Seq = ofU P1Ex (256 * Db1) := bmul_ofU Av4 Ay15 (by decide) (by decide)
  have hci : cStar ⟨i.val, by omega⟩ = WStarSeq i.val / ((i.val : ℝ) + 1) := cf_evalB isL1_WStarSeq i.val
  have hW1i : (b1Seq i.val + bmul v4Seq y15Seq i.val) / ((i.val : ℝ) + 1) =
      ((256 * getListI Ab1 i.val + getListI P1Ex i.val : Int) : ℝ) / ((256 * Db1 : ℕ) : ℝ) := by
    rw [hP1]; dsimp only [b1Seq, ofU]
    have hi : ((i.val : ℝ) + 1) ≠ 0 := by positivity
    have hDb1 : (Db1 : ℝ) ≠ 0 := by dsimp only [Db1]; norm_num
    push_cast; field_simp [hi, hDb1]
  have hpart1 : |cStar ⟨i.val, by omega⟩ -
      ((256 * getListI Ab1 i.val + getListI P1Ex i.val : Int) : ℝ) / ((256 * Db1 : ℕ) : ℝ)| ≤ 4 / 10000000 := by
    rw [hci, ← hW1i, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i.val : ℝ) + 1)]
    have h1 := abs_le_l1Norm (isL1_sub isL1_WStarSeq
      (isL1_add (isL1_ofU Ab1 Db1) (isL1_bmul (isL1_ofU Av4 256) (isL1_ofU Ay15 Db1)))) i.val
    have hdiv : |WStarSeq i.val - (b1Seq i.val + bmul v4Seq y15Seq i.val)| / ((i.val : ℝ) + 1) ≤
        |WStarSeq i.val - (b1Seq i.val + bmul v4Seq y15Seq i.val)| :=
      div_le_self (abs_nonneg _) (by linarith)
    linarith [WStar_sub_W1_le]
  have hpart2 : |((256 * getListI Ab1 i.val + getListI P1Ex i.val : Int) : ℝ) / ((256 * Db1 : ℕ) : ℝ) -
      refApprox i| ≤ 1 / 1000000000 := by
    have hcancel : (1 / 1000000000 : ℝ) * (256 * (Db1 : ℝ) * 1000000000) = 256 * (Db1 : ℝ) := by ring
    fin_cases i
    · have hc : (((256 * getListI Ab1 0 + getListI P1Ex 0) * 1000000000 - 295209728 * 256 * (Db1 : Int) : Int).natAbs : ℝ) ≤
          (256 * Db1 : ℝ) := by exact_mod_cast cert_c0_diff
      change |((256 * getListI Ab1 0 + getListI P1Ex 0 : Int) : ℝ) / ((256 * Db1 : ℕ) : ℝ) - 295209728 / 1000000000| ≤ 1 / 1000000000
      have hpos : (0 : ℝ) < (256 * Db1 : ℝ) * 1000000000 := by dsimp only [Db1]; positivity
      have heq : ((256 * getListI Ab1 0 + getListI P1Ex 0 : Int) : ℝ) / ((256 * Db1 : ℕ) : ℝ) - 295209728 / 1000000000 =
          (((256 * getListI Ab1 0 + getListI P1Ex 0) * 1000000000 - 295209728 * 256 * (Db1 : Int) : Int) : ℝ) /
            ((256 * Db1 : ℝ) * 1000000000) := by
        dsimp only [Db1]; push_cast; ring
      rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have hab : |(((256 * getListI Ab1 0 + getListI P1Ex 0) * 1000000000 - 295209728 * 256 * (Db1 : Int) : Int) : ℝ)| =
          ((((256 * getListI Ab1 0 + getListI P1Ex 0) * 1000000000 - 295209728 * 256 * (Db1 : Int) : Int).natAbs : ℕ) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      rw [hab, hcancel]; exact hc
    · have hc : (((256 * getListI Ab1 1 + getListI P1Ex 1) * 1000000000 - 222943367 * 256 * (Db1 : Int) : Int).natAbs : ℝ) ≤
          (256 * Db1 : ℝ) := by exact_mod_cast cert_c1_diff
      change |((256 * getListI Ab1 1 + getListI P1Ex 1 : Int) : ℝ) / ((256 * Db1 : ℕ) : ℝ) - 222943367 / 1000000000| ≤ 1 / 1000000000
      have hpos : (0 : ℝ) < (256 * Db1 : ℝ) * 1000000000 := by dsimp only [Db1]; positivity
      have heq : ((256 * getListI Ab1 1 + getListI P1Ex 1 : Int) : ℝ) / ((256 * Db1 : ℕ) : ℝ) - 222943367 / 1000000000 =
          (((256 * getListI Ab1 1 + getListI P1Ex 1) * 1000000000 - 222943367 * 256 * (Db1 : Int) : Int) : ℝ) /
            ((256 * Db1 : ℝ) * 1000000000) := by
        dsimp only [Db1]; push_cast; ring
      rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have hab : |(((256 * getListI Ab1 1 + getListI P1Ex 1) * 1000000000 - 222943367 * 256 * (Db1 : Int) : Int) : ℝ)| =
          ((((256 * getListI Ab1 1 + getListI P1Ex 1) * 1000000000 - 222943367 * 256 * (Db1 : Int) : Int).natAbs : ℕ) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      rw [hab, hcancel]; exact hc
    · have hc : (((256 * getListI Ab1 2 + getListI P1Ex 2) * 1000000000 - 139862963 * 256 * (Db1 : Int) : Int).natAbs : ℝ) ≤
          (256 * Db1 : ℝ) := by exact_mod_cast cert_c2_diff
      change |((256 * getListI Ab1 2 + getListI P1Ex 2 : Int) : ℝ) / ((256 * Db1 : ℕ) : ℝ) - 139862963 / 1000000000| ≤ 1 / 1000000000
      have hpos : (0 : ℝ) < (256 * Db1 : ℝ) * 1000000000 := by dsimp only [Db1]; positivity
      have heq : ((256 * getListI Ab1 2 + getListI P1Ex 2 : Int) : ℝ) / ((256 * Db1 : ℕ) : ℝ) - 139862963 / 1000000000 =
          (((256 * getListI Ab1 2 + getListI P1Ex 2) * 1000000000 - 139862963 * 256 * (Db1 : Int) : Int) : ℝ) /
            ((256 * Db1 : ℝ) * 1000000000) := by
        dsimp only [Db1]; push_cast; ring
      rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have hab : |(((256 * getListI Ab1 2 + getListI P1Ex 2) * 1000000000 - 139862963 * 256 * (Db1 : Int) : Int) : ℝ)| =
          ((((256 * getListI Ab1 2 + getListI P1Ex 2) * 1000000000 - 139862963 * 256 * (Db1 : Int) : Int).natAbs : ℕ) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      rw [hab, hcancel]; exact hc
  have htri := abs_sub_le (cStar ⟨i.val, by omega⟩)
    (((256 * getListI Ab1 i.val + getListI P1Ex i.val : Int) : ℝ) / ((256 * Db1 : ℕ) : ℝ)) (refApprox i)
  linarith

lemma aStar_bounds :
    418247 / 10000000 ≤ (∫ t : ISet, vFun t * (yStarField t) ^ 4 ∂mu) ∧
    (∫ t : ISet, vFun t * (yStarField t) ^ 4 ∂mu) ≤ 418253 / 10000000 := by
  have heval : (fun t : ISet => vFun t * (yStarField t) ^ 4) = evalB (bmul vSeq (bpow bStar 4)) := by
    ext t; change vFun t * (evalB bStar t) ^ 4 = _
    rw [evalB_bmul (isL1_ofU _ _) (isL1_bpow isL1_bStar 4), evalB_vSeq', evalB_bpow isL1_bStar t 4]
  have hint : (∫ t : ISet, vFun t * (yStarField t) ^ 4 ∂mu) = bmul vSeq (bpow bStar 4) 0 := by
    have hcf := cf_evalB (isL1_bmul (isL1_ofU Av 4) (isL1_bpow isL1_bStar 4)) 0
    rw [← heval] at hcf
    dsimp only [cfFun, UFun] at hcf
    simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.eval_one, mul_one, zero_add, div_one] at hcf
    exact hcf
  have hvAy : bmul vSeq y14Seq = ofU vAy14Ex (4 * Db1) := bmul_ofU Av Ay14 (by decide) (by decide)
  have hdiff : |bmul vSeq (bpow bStar 4) 0 - bmul vSeq y14Seq 0| ≤ 25 / 100000000 := by
    have hsp : (fun k => bmul vSeq (bpow bStar 4) k - bmul vSeq y14Seq k) =
        fun k => bmul vSeq (fun j => bpow bStar 4 j - bpow b1Seq 4 j) k +
          bmul vSeq (fun j => bpow b1Seq 4 j - y14Seq j) k := by
      ext k
      rw [bmul_sub_right (isL1_ofU _ _) (isL1_bpow isL1_bStar 4) (isL1_bpow (isL1_ofU _ _) 4),
        bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 4) (isL1_ofU _ _)]
      ring
    have h0 := abs_le_l1Norm (isL1_sub (isL1_bmul (isL1_ofU Av 4) (isL1_bpow isL1_bStar 4))
      (isL1_bmul (isL1_ofU Av 4) (isL1_ofU Ay14 Db1))) 0
    rw [hsp] at h0
    have htri := l1Norm_add_le
      (isL1_bmul (isL1_ofU Av 4) (isL1_sub (isL1_bpow isL1_bStar 4) (isL1_bpow (isL1_ofU Ab1 Db1) 4)))
      (isL1_bmul (isL1_ofU Av 4) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 4) (isL1_ofU Ay14 Db1)))
    have h1 := l1Norm_bmul_le (isL1_ofU Av 4) (isL1_sub (isL1_bpow isL1_bStar 4) (isL1_bpow (isL1_ofU Ab1 Db1) 4))
    rw [l1Norm_vSeq', one_mul] at h1
    have h2 := l1Norm_bmul_le (isL1_ofU Av 4) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 4) (isL1_ofU Ay14 Db1))
    rw [l1Norm_vSeq', one_mul] at h2
    have h4 := l1Norm_bpow_sub_le isL1_bStar (isL1_ofU Ab1 Db1) 4 bStar_norm_le (by linarith [b1_norm_le])
    norm_num at h4
    nlinarith [h0, htri, h1, h2, h4, bStar_sub_b1_le, y14_err, l1Norm_nonneg (fun k => bStar k - b1Seq k)]
  have hap : 41825005 / 1000000000 ≤ bmul vSeq y14Seq 0 ∧ bmul vSeq y14Seq 0 ≤ 41825006 / 1000000000 := by
    rw [hvAy]; dsimp only [ofU]; simp only [Nat.cast_zero, zero_add, one_mul]
    have hlo : (167300021000000 : ℝ) ≤ (getListI vAy14Ex 0 : ℝ) := by exact_mod_cast cert_a_ap_lo
    have hhi : (getListI vAy14Ex 0 : ℝ) ≤ (167300023000000 : ℝ) := by exact_mod_cast cert_a_ap_hi
    dsimp only [Db1]; push_cast
    constructor <;> linarith
  rw [hint]; rw [abs_le] at hdiff
  exact ⟨by linarith, by linarith⟩

lemma bStar_bounds :
    11948 / 1000000 ≤ (∫ t : ISet, (vFun t) ^ 5 * (yStarField t) ^ 8 ∂mu) ∧
    (∫ t : ISet, (vFun t) ^ 5 * (yStarField t) ^ 8 ∂mu) ≤ 11953 / 1000000 := by
  have heval : (fun t : ISet => (vFun t) ^ 5 * (yStarField t) ^ 8) = evalB (bmul v5Seq (bpow bStar 8)) := by
    ext t; change (vFun t) ^ 5 * (evalB bStar t) ^ 8 = _
    rw [evalB_bmul (isL1_ofU _ _) (isL1_bpow isL1_bStar 8), evalB_v5Seq, evalB_bpow isL1_bStar t 8]
  have hint : (∫ t : ISet, (vFun t) ^ 5 * (yStarField t) ^ 8 ∂mu) = bmul v5Seq (bpow bStar 8) 0 := by
    have hcf := cf_evalB (isL1_bmul (isL1_ofU Av5 1024) (isL1_bpow isL1_bStar 8)) 0
    rw [← heval] at hcf
    dsimp only [cfFun, UFun] at hcf
    simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.eval_one, mul_one, zero_add, div_one] at hcf
    exact hcf
  have hv5y : bmul v5Seq y18Seq = ofU v5Ay18Ex (1024 * Db1) := bmul_ofU Av5 Ay18 (by decide) (by decide)
  have hdiff : |bmul v5Seq (bpow bStar 8) 0 - bmul v5Seq y18Seq 0| ≤ 15 / 10000000 := by
    have hsp : (fun k => bmul v5Seq (bpow bStar 8) k - bmul v5Seq y18Seq k) =
        fun k => bmul v5Seq (fun j => bpow bStar 8 j - bpow b1Seq 8 j) k +
          bmul v5Seq (fun j => bpow b1Seq 8 j - y18Seq j) k := by
      ext k
      rw [bmul_sub_right (isL1_ofU _ _) (isL1_bpow isL1_bStar 8) (isL1_bpow (isL1_ofU _ _) 8),
        bmul_sub_right (isL1_ofU _ _) (isL1_bpow (isL1_ofU _ _) 8) (isL1_ofU _ _)]
      ring
    have h0 := abs_le_l1Norm (isL1_sub (isL1_bmul (isL1_ofU Av5 1024) (isL1_bpow isL1_bStar 8))
      (isL1_bmul (isL1_ofU Av5 1024) (isL1_ofU Ay18 Db1))) 0
    rw [hsp] at h0
    have htri := l1Norm_add_le
      (isL1_bmul (isL1_ofU Av5 1024) (isL1_sub (isL1_bpow isL1_bStar 8) (isL1_bpow (isL1_ofU Ab1 Db1) 8)))
      (isL1_bmul (isL1_ofU Av5 1024) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 8) (isL1_ofU Ay18 Db1)))
    have h1 := l1Norm_bmul_le (isL1_ofU Av5 1024) (isL1_sub (isL1_bpow isL1_bStar 8) (isL1_bpow (isL1_ofU Ab1 Db1) 8))
    have h2 := l1Norm_bmul_le (isL1_ofU Av5 1024) (isL1_sub (isL1_bpow (isL1_ofU Ab1 Db1) 8) (isL1_ofU Ay18 Db1))
    have h8 := l1Norm_bpow_sub_le isL1_bStar (isL1_ofU Ab1 Db1) 8 bStar_norm_le (by linarith [b1_norm_le])
    norm_num at h8
    nlinarith [h0, htri, h1, h2, h8, l1Norm_v5Seq, bStar_sub_b1_le, y18_err,
      l1Norm_nonneg v5Seq, l1Norm_nonneg (fun k => bStar k - b1Seq k),
      l1Norm_nonneg (fun k => bpow bStar 8 k - bpow b1Seq 8 k),
      l1Norm_nonneg (fun k => bpow b1Seq 8 k - y18Seq k)]
  have hap : 11950 / 1000000 ≤ bmul v5Seq y18Seq 0 ∧ bmul v5Seq y18Seq 0 ≤ 11951 / 1000000 := by
    rw [hv5y]; dsimp only [ofU]; simp only [Nat.cast_zero, zero_add, one_mul]
    have hlo : (12236801000000000 : ℝ) ≤ (getListI v5Ay18Ex 0 : ℝ) := by exact_mod_cast cert_b_ap_lo
    have hhi : (getListI v5Ay18Ex 0 : ℝ) ≤ (12236802000000000 : ℝ) := by exact_mod_cast cert_b_ap_hi
    dsimp only [Db1]; push_cast
    constructor <;> linarith
  rw [hint]; rw [abs_le] at hdiff
  exact ⟨by linarith, by linarith⟩

lemma YYFun_cStar (t : ISet) : Route256Part02Helpers.YYFun cStar t = yStarField t := by
  have hfc : TfcRoute251.field 5 cStar = WStarField := field5_cStar
  change Function.invFun (Route256Part02Helpers.phiV (vFun t)) (TfcRoute251.field 5 cStar t) = yStarField t
  rw [hfc]
  have hEq : Route256Part02Helpers.phiV (vFun t) (yStarField t) = WStarField t := (WStar_eq t).symm
  rw [← hEq]
  exact Function.leftInverse_invFun (Route256Part02Helpers.strictMono_phiV (vFun t)).injective _

theorem minimumEnergy_le_41827 :
    7 * Tf076GroundEmbed.minimumEnergy ≤ 250 * Real.pi ^ 2 * (41827 / 1000000) := by
  let uStar : TfcRoute251.X3 → ℝ := fun z => Tf076GroundEmbed.amplitude cStar z ^ 2
  have hlp : TfcTf000.AdmissibleFunction Tf076GroundEmbed.params uStar := by
    have h := Tf076GroundEmbed.reconstructed_lp cStar
    exact ⟨h.1, h.2⟩
  have hpot : ∀ x : TfcRoute251.X3, TfcRoute251.potentialFun uStar x =
      TfcRoute251.vfFun x * WStarField (TfcRoute251.tpFun x) := by
    intro x
    let g := TfcRoute251.nsC WStarField
    have hg (z : TfcRoute251.X3) : |uStar z| ^ ((3 : ℝ) / 2) =
        TfcRoute251.vFun z ^ 2 * g (TfcRoute251.clampI (TfcRoute251.SFun z 3)) / 5 := by
      have hv : 0 ≤ TfcRoute251.vfFun z := (TfcRoute251.vfFun_eq_vFun z).symm ▸ (TfcRoute251.vFun_pos z).le
      have hy : 0 ≤ Route256Part02Helpers.YYFun cStar (TfcRoute251.tpFun z) := by
        rw [YYFun_cStar]; exact (yStar_pos _).le
      have hz : 0 ≤ Tf076GroundEmbed.amplitude cStar z := mul_nonneg hv hy
      dsimp only [uStar]
      rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast (Tf076GroundEmbed.amplitude cStar z) 2, ← Real.rpow_mul hz]
      norm_num
      change Tf076GroundEmbed.amplitude cStar z ^ 3 =
        TfcRoute251.vFun z ^ 2 * nsFun WStarField (TfcRoute251.clampI (TfcRoute251.SFun z 3)) / 5
      rw [← TfcRoute251.tpFun_eq_clampI, nsFun_WStar,
        show vFun (TfcRoute251.tpFun z) = TfcRoute251.vfFun z from Tf076GroundEmbed.v_tp z,
        ← TfcRoute251.vfFun_eq_vFun]
      dsimp only [Tf076GroundEmbed.amplitude]
      rw [YYFun_cStar]; ring
    unfold TfcRoute251.potentialFun
    simp_rw [TfcRoute251.KFun_eq, hg]
    have fm : Measurable (fun z : TfcRoute251.Y4 => g (TfcRoute251.clampI (z 3))) :=
      g.continuous.measurable.comp (TfcRoute251.continuous_clampI.measurable.comp (by fun_prop))
    calc
      _ = ∫ y : TfcRoute251.X3,
            (TfcRoute251.vFun y ^ 2 * g (TfcRoute251.clampI (TfcRoute251.SFun y 3)) / 5) /
            (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) := by
          congr 1; funext y; ring
      _ = TfcRoute251.vfFun x * WStarField (TfcRoute251.tpFun x) := by
          rw [TfcRoute251.V2F3_potential_eq (f := fun z => g (TfcRoute251.clampI (z 3))) fm x,
            TfcRoute251.sphere_zonal_eq_Kzonal g (TfcRoute251.SFun_mem_sphere x)]
          have hfeq := Tf076GroundEmbed.field_integral_equation cStar residual5_cStar
          rw [show TfcRoute251.field 5 cStar = WStarField from field5_cStar] at hfeq
          have hf := congrArg (fun (v : FieldT) => v (TfcRoute251.tpFun x)) hfeq
          rw [← TfcRoute251.tpFun_eq_clampI, ← TfcRoute251.vfFun_eq_vFun]
          exact congrArg (TfcRoute251.vfFun x * ·) hf.symm
  set aS : ℝ := ∫ t : ISet, vFun t * (yStarField t) ^ 4 ∂mu
  set bS : ℝ := ∫ t : ISet, (vFun t) ^ 5 * (yStarField t) ^ 8 ∂mu
  have hAS : Route256Part02Helpers.AFun cStar = 250 * Real.pi ^ 2 * aS := by
    dsimp only [Route256Part02Helpers.AFun, aS]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [YYFun_cStar t]
  have hBS : Route256Part02Helpers.BFun cStar = 250 * Real.pi ^ 2 * bS := by
    dsimp only [Route256Part02Helpers.BFun, bS]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [YYFun_cStar t]
  have hCS : TfcRoute251.CFun uStar = 250 * Real.pi ^ 2 * (aS / 2 + bS / 4) := by
    unfold TfcRoute251.CFun
    have hm := Tf076GroundEmbed.two_masses cStar
    rw [hm.1, hm.2, hAS, hBS]; ring
  have hDS : TfcRoute251.DFun uStar = 250 * Real.pi ^ 2 * (aS + bS) := by
    have hp (x : TfcRoute251.X3) : TfcRoute251.potentialFun uStar x * |uStar x| ^ ((3 : ℝ) / 2) =
        Tf076GroundEmbed.amplitude cStar x ^ 4 + Tf076GroundEmbed.amplitude cStar x ^ 8 := by
      have hv : 0 ≤ TfcRoute251.vfFun x := (TfcRoute251.vfFun_eq_vFun x).symm ▸ (TfcRoute251.vFun_pos x).le
      have hy : 0 ≤ Route256Part02Helpers.YYFun cStar (TfcRoute251.tpFun x) := by
        rw [YYFun_cStar]; exact (yStar_pos _).le
      have hz : 0 ≤ Tf076GroundEmbed.amplitude cStar x := mul_nonneg hv hy
      rw [hpot x, WStar_eq]
      dsimp only [uStar]
      rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast (Tf076GroundEmbed.amplitude cStar x) 2, ← Real.rpow_mul hz]
      norm_num
      have hvt : vFun (TfcRoute251.tpFun x) = TfcRoute251.vfFun x := Tf076GroundEmbed.v_tp x
      dsimp only [Tf076GroundEmbed.amplitude]
      rw [YYFun_cStar, hvt]; ring
    unfold TfcRoute251.DFun
    simp_rw [hp]
    rw [integral_add (Tf076GroundEmbed.amplitude_moments cStar 1).1 (Tf076GroundEmbed.amplitude_moments cStar 5).1]
    have e1 := (Tf076GroundEmbed.amplitude_moments cStar 1).2
    have e5 := (Tf076GroundEmbed.amplitude_moments cStar 5).2
    simp only [pow_one] at e1
    rw [e1, e5]
    change Route256Part02Helpers.AFun cStar + Route256Part02Helpers.BFun cStar = 250 * Real.pi ^ 2 * (aS + bS)
    rw [hAS, hBS]; ring
  have haS_b := aStar_bounds
  have hbS_b := bStar_bounds
  have hpi_pos : 0 < 250 * Real.pi ^ 2 := by positivity
  have hCpos : 0 < TfcRoute251.CFun uStar := by rw [hCS]; nlinarith
  have hDpos : 0 < TfcRoute251.DFun uStar := by rw [hDS]; nlinarith
  have hnz : TfcTf000.NonzeroAE uStar := by
    intro h0
    have hzero : (∫ x : TfcRoute251.X3, |uStar x| ^ 2) = 0 := by
      calc _ = ∫ _ : TfcRoute251.X3, (0 : ℝ) := integral_congr_ae (by
              filter_upwards [h0] with x hx; change uStar x = 0 at hx; simp [hx])
           _ = 0 := by simp
    rw [(Tf076GroundEmbed.two_masses cStar).1, hAS] at hzero
    nlinarith
  have hrb := Tf076GroundEmbed.restored_bound hlp hnz hCpos hDpos
  rw [hCS, hDS] at hrb
  have hsimp : (250 * Real.pi ^ 2 * (aS / 2 + bS / 4) / 4) *
      (9 * (250 * Real.pi ^ 2 * (aS / 2 + bS / 4)) / (4 * (250 * Real.pi ^ 2 * (aS + bS)))) ^ 3 =
      250 * Real.pi ^ 2 * ((729 / 65536 : ℝ) * ((2 * aS + bS) ^ 4 / (aS + bS) ^ 3)) := by
    have hne1 : aS + bS ≠ 0 := by linarith
    field_simp [hpi_pos.ne', hne1]; ring
  rw [hsimp] at hrb
  set r : ℝ := aS / (aS + bS)
  set R : ℝ := (418253 / 10000000 : ℝ) / ((418253 / 10000000 : ℝ) + (11948 / 1000000 : ℝ))
  have hs_pos : 0 < aS + bS := by linarith
  have hr_pos : 0 < r := div_pos (by linarith) hs_pos
  have hr_ge : 1 / 2 ≤ r := by
    dsimp only [r]; rw [le_div_iff₀ hs_pos]; linarith
  have hr_le : r ≤ R := by
    dsimp only [r, R]
    rw [div_le_div_iff₀ hs_pos (by norm_num)]
    nlinarith
  have hR_pos : 0 < R := by dsimp only [R]; norm_num
  have hmono : (1 + r) ^ 4 / r ≤ (1 + R) ^ 4 / R := by
    rw [div_le_div_iff₀ hr_pos hR_pos]
    have hid : (1 + R) ^ 4 * r - (1 + r) ^ 4 * R =
        (R - r) * (6 * (R * r) + 4 * R * r * (R + r) + R * r * (R ^ 2 + R * r + r ^ 2) - 1) := by ring
    have hfac1 : 0 ≤ R - r := by linarith
    have hfac2 : 0 ≤ 6 * (R * r) + 4 * R * r * (R + r) + R * r * (R ^ 2 + R * r + r ^ 2) - 1 := by
      have hRr : 1 / 4 ≤ R * r := by nlinarith
      have hpos1 : 0 ≤ 4 * R * r * (R + r) := by positivity
      have hpos2 : 0 ≤ R * r * (R ^ 2 + R * r + r ^ 2) := by positivity
      have h6 : 0 ≤ 6 * (R * r) - 1 :=
        sub_nonneg.mpr (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hRr (by norm_num : (0 : ℝ) ≤ 6)))
      have hsum : 0 ≤ (6 * (R * r) - 1) + 4 * R * r * (R + r) + R * r * (R ^ 2 + R * r + r ^ 2) := by
        linarith
      convert hsum using 1; ring
    nlinarith [mul_nonneg hfac1 hfac2]
  have hrew : (2 * aS + bS) ^ 4 / (aS + bS) ^ 3 = aS * ((1 + r) ^ 4 / r) := by
    dsimp only [r]
    have ha_ne : aS ≠ 0 := by linarith
    field_simp [hs_pos.ne', ha_ne]; ring
  have hbound_val : 7 * ((729 / 65536 : ℝ) * ((2 * aS + bS) ^ 4 / (aS + bS) ^ 3)) ≤ 41827 / 1000000 := by
    have hmul1 : (2 * aS + bS) ^ 4 / (aS + bS) ^ 3 ≤ (418253 / 10000000 : ℝ) * ((1 + R) ^ 4 / R) := by
      rw [hrew]
      exact mul_le_mul haS_b.2 hmono (by positivity) (by norm_num)
    have hnum : 7 * ((729 / 65536 : ℝ) * ((418253 / 10000000 : ℝ) * ((1 + R) ^ 4 / R))) ≤ 41827 / 1000000 := by
      dsimp only [R]; norm_num
    linarith
  have h7 : 7 * Tf076GroundEmbed.minimumEnergy ≤
      250 * Real.pi ^ 2 * (7 * ((729 / 65536 : ℝ) * ((2 * aS + bS) ^ 4 / (aS + bS) ^ 3))) := by linarith
  exact le_trans h7 (mul_le_mul_of_nonneg_left hbound_val hpi_pos.le)

lemma ground_a_le_cap :
    ∀ c ∈ Tf076GroundEmbed.candSet,
      (∫ t : ISet, vFun t * (Route256Part02Helpers.YYFun c t) ^ 4 ∂mu) ≤ 41827 / 1000000 := by
  intro c hc
  have hpi_pos : 0 < 250 * Real.pi ^ 2 := by positivity
  have hle : 250 * Real.pi ^ 2 * (∫ t : ISet, vFun t * (Route256Part02Helpers.YYFun c t) ^ 4 ∂mu) ≤
      250 * Real.pi ^ 2 * (41827 / 1000000) := hc.2
  exact le_of_mul_le_mul_left hle hpi_pos

end Tf076RefBoost
