import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound2b

/-!
Adapted from helixnow, Apache 2.0, revision ed105857729e11b563f6f2424f40f6352bbed63d.
The two finite tables are first split at the level of functions. To keep
closed computations small, combine the previously certified eight-cell blocks.

Proves upper bounds on `droppedD5` and `droppedD9` at `maynardDecimalCutoffs X`
from `DropEnv X η`, matching `DropCert.totalU5` and `DropCert.totalU9`.
-/

namespace LargeBaseDigits.Cells
open Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter




private theorem splitSum5 (f : ℕ → ℕ) : (∑ ia ∈ Finset.range 48, f ia) =
    DropCert.sumPow2 f 3 0 + DropCert.sumPow2 f 3 8 + DropCert.sumPow2 f 3 16 +
    DropCert.sumPow2 f 3 24 + DropCert.sumPow2 f 3 32 + DropCert.sumPow2 f 3 40 := by
  simp only [DropCert.sumPow2_eq_finset_sum]
  have h3 : (2 : ℕ) ^ 3 = 8 := by norm_num
  rw [h3]
  have h8a : 0 + 8 = 8 := rfl
  have h16a : 8 + 8 = 16 := rfl
  have h24a : 16 + 8 = 24 := rfl
  have h32a : 24 + 8 = 32 := rfl
  have h40a : 32 + 8 = 40 := rfl
  have h48a : 40 + 8 = 48 := rfl
  rw [h8a, h16a, h24a, h32a, h40a, h48a]
  rw [Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 8) (by omega : 8 ≤ 16),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 16) (by omega : 16 ≤ 24),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 24) (by omega : 24 ≤ 32),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 32) (by omega : 32 ≤ 40),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 40) (by omega : 40 ≤ 48),
      Nat.Ico_zero_eq_range]

private theorem entry5 (ia : ℕ) :
    (
    let a0 := DropCert.gridPt (DropCert.TH2 / 2) DropCert.TH1 48 ia
    let a1 := DropCert.gridPt (DropCert.TH2 / 2) DropCert.TH1 48 (ia + 1)
    let blo := max DropCert.GAP (DropCert.TH2 - a1)
    let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.Z6 - a0 + 1) / 2))
    if blo < bhi then
      let la := DropCert.logUbN a0 a1
      ∑ ib ∈ Finset.range 24,
        let b0 := DropCert.gridPt blo bhi 24 ib
        let b1 := DropCert.gridPt blo bhi 24 (ib + 1)
        let clo := DropCert.GAP
        let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
        if b0 < b1 ∧ clo < chi then
          let lab := DropCert.mulV la (DropCert.logUbN b0 b1)
          let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
            DropCert.exclPair (a0 + b0) (a1 + b1)
          let cIvs := DropCert.subIvs [(clo, chi)] cExcls
          DropCert.sumList (fun civ =>
            ∑ ic ∈ Finset.range 8,
              let c0 := DropCert.gridPt civ.1 civ.2 8 ic
              let c1 := DropCert.gridPt civ.1 civ.2 8 (ic + 1)
              let dlo := DropCert.GAP
              let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
              if c0 < c1 ∧ dlo < dhi then
                let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                let dExcls :=
                  DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                  DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                  DropCert.exclPair (b0 + c0) (b1 + c1) ++ DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                DropCert.sumList (fun div_ =>
                  DropCert.mulV labc
                    (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
              else 0) cIvs
        else 0
    else 0) = DropCert.cellU5 ia := by
  have h3 : (2 : ℕ) ^ 3 = 8 := by norm_num
  unfold DropCert.cellU5; dsimp only
  split_ifs
  · rw [sumNat_eq_sum_range]
    refine Finset.sum_congr rfl fun ib _ => ?_
    split_ifs
    · have hlist : ∀ (l : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℕ),
          (∀ x ∈ l, f x = g x) → DropCert.sumList f l = DropCert.sumList g l := by
        intro l f g hfg
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          unfold DropCert.sumList
          rw [hfg hd List.mem_cons_self, ih fun x hx => hfg x (List.mem_cons_of_mem _ hx)]
      refine hlist _ _ _ fun civ _ => ?_
      rw [DropCert.sumPow2_zero_eq_range, h3]
    · rfl
  · rfl


private theorem pieces5 (f : ℕ → ℕ) (hf : ∀ ia, f ia = DropCert.cellU5 ia) :
    (∑ ia ∈ Finset.range 48, f ia) = (DropCert.sumPow2 DropCert.cellU5 3 0 + DropCert.sumPow2 DropCert.cellU5 3 8 + DropCert.sumPow2 DropCert.cellU5 3 16 +
  DropCert.sumPow2 DropCert.cellU5 3 24 + DropCert.sumPow2 DropCert.cellU5 3 32 + DropCert.sumPow2 DropCert.cellU5 3 40) := by
  have eq := funext hf
  rw [eq]
  exact splitSum5 DropCert.cellU5

theorem dropTotal5 : (∑ ia ∈ Finset.range 48,
    let a0 := DropCert.gridPt (DropCert.TH2 / 2) DropCert.TH1 48 ia
    let a1 := DropCert.gridPt (DropCert.TH2 / 2) DropCert.TH1 48 (ia + 1)
    let blo := max DropCert.GAP (DropCert.TH2 - a1)
    let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.Z6 - a0 + 1) / 2))
    if blo < bhi then
      let la := DropCert.logUbN a0 a1
      ∑ ib ∈ Finset.range 24,
        let b0 := DropCert.gridPt blo bhi 24 ib
        let b1 := DropCert.gridPt blo bhi 24 (ib + 1)
        let clo := DropCert.GAP
        let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
        if b0 < b1 ∧ clo < chi then
          let lab := DropCert.mulV la (DropCert.logUbN b0 b1)
          let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
            DropCert.exclPair (a0 + b0) (a1 + b1)
          let cIvs := DropCert.subIvs [(clo, chi)] cExcls
          DropCert.sumList (fun civ =>
            ∑ ic ∈ Finset.range 8,
              let c0 := DropCert.gridPt civ.1 civ.2 8 ic
              let c1 := DropCert.gridPt civ.1 civ.2 8 (ic + 1)
              let dlo := DropCert.GAP
              let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
              if c0 < c1 ∧ dlo < dhi then
                let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                let dExcls :=
                  DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                  DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                  DropCert.exclPair (b0 + c0) (b1 + c1) ++ DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                DropCert.sumList (fun div_ =>
                  DropCert.mulV labc
                    (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
              else 0) cIvs
        else 0
    else 0) = (DropCert.sumPow2 DropCert.cellU5 3 0 + DropCert.sumPow2 DropCert.cellU5 3 8 + DropCert.sumPow2 DropCert.cellU5 3 16 +
  DropCert.sumPow2 DropCert.cellU5 3 24 + DropCert.sumPow2 DropCert.cellU5 3 32 + DropCert.sumPow2 DropCert.cellU5 3 40) := pieces5 _ entry5

private theorem splitSum9 (f : ℕ → ℕ) : (∑ ia ∈ Finset.range 8, f ia) =
    DropCert.sumPow2 f 3 0 := by
  rw [DropCert.sumPow2_zero_eq_range]
  have h3 : (2 : ℕ) ^ 3 = 8 := by norm_num
  rw [h3]

private theorem entry9 (ia : ℕ) :
    (
    let a0 := DropCert.gridPt DropCert.TH2 (DropCert.C / 2) 8 ia
    let a1 := DropCert.gridPt DropCert.TH2 (DropCert.C / 2) 8 (ia + 1)
    let blo := max DropCert.GAP (DropCert.TH2 - a1)
    let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.Z6 - a0 + 1) / 2))
    if blo < bhi then
      let la := DropCert.logUbN a0 a1
      ∑ ib ∈ Finset.range 8,
        let b0 := DropCert.gridPt blo bhi 8 ib
        let b1 := DropCert.gridPt blo bhi 8 (ib + 1)
        let clo := DropCert.GAP
        let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
        if b0 < b1 ∧ clo < chi then
          let lab := DropCert.mulV la (DropCert.logUbN b0 b1)
          let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
            DropCert.exclPair (a0 + b0) (a1 + b1)
          let cIvs := DropCert.subIvs [(clo, chi)] cExcls
          DropCert.sumList (fun civ =>
            ∑ ic ∈ Finset.range 4,
              let c0 := DropCert.gridPt civ.1 civ.2 4 ic
              let c1 := DropCert.gridPt civ.1 civ.2 4 (ic + 1)
              let dlo := DropCert.GAP
              let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
              if c0 < c1 ∧ dlo < dhi then
                let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                let dExcls :=
                  DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                  DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                  DropCert.exclPair (b0 + c0) (b1 + c1) ++ DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                DropCert.sumList (fun div_ =>
                  DropCert.mulV labc
                    (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
              else 0) cIvs
        else 0
    else 0) = DropCert.cellU9 ia := by
  have h3 : (2 : ℕ) ^ 3 = 8 := by norm_num
  have h2 : (2 : ℕ) ^ 2 = 4 := by norm_num
  unfold DropCert.cellU9; dsimp only
  split_ifs
  · rw [DropCert.sumPow2_zero_eq_range, h3]
    refine Finset.sum_congr rfl fun ib _ => ?_
    split_ifs
    · have hlist : ∀ (l : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℕ),
          (∀ x ∈ l, f x = g x) → DropCert.sumList f l = DropCert.sumList g l := by
        intro l f g hfg
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          unfold DropCert.sumList
          rw [hfg hd List.mem_cons_self, ih fun x hx => hfg x (List.mem_cons_of_mem _ hx)]
      refine hlist _ _ _ fun civ _ => ?_
      rw [DropCert.sumPow2_zero_eq_range, h2]
    · rfl
  · rfl


private theorem pieces9 (f : ℕ → ℕ) (hf : ∀ ia, f ia = DropCert.cellU9 ia) :
    (∑ ia ∈ Finset.range 8, f ia) = (DropCert.sumPow2 DropCert.cellU9 3 0) := by
  have eq := funext hf
  rw [eq]
  exact splitSum9 DropCert.cellU9

theorem dropTotal9 : (∑ ia ∈ Finset.range 8,
    let a0 := DropCert.gridPt DropCert.TH2 (DropCert.C / 2) 8 ia
    let a1 := DropCert.gridPt DropCert.TH2 (DropCert.C / 2) 8 (ia + 1)
    let blo := max DropCert.GAP (DropCert.TH2 - a1)
    let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.Z6 - a0 + 1) / 2))
    if blo < bhi then
      let la := DropCert.logUbN a0 a1
      ∑ ib ∈ Finset.range 8,
        let b0 := DropCert.gridPt blo bhi 8 ib
        let b1 := DropCert.gridPt blo bhi 8 (ib + 1)
        let clo := DropCert.GAP
        let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
        if b0 < b1 ∧ clo < chi then
          let lab := DropCert.mulV la (DropCert.logUbN b0 b1)
          let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
            DropCert.exclPair (a0 + b0) (a1 + b1)
          let cIvs := DropCert.subIvs [(clo, chi)] cExcls
          DropCert.sumList (fun civ =>
            ∑ ic ∈ Finset.range 4,
              let c0 := DropCert.gridPt civ.1 civ.2 4 ic
              let c1 := DropCert.gridPt civ.1 civ.2 4 (ic + 1)
              let dlo := DropCert.GAP
              let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
              if c0 < c1 ∧ dlo < dhi then
                let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                let dExcls :=
                  DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                  DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                  DropCert.exclPair (b0 + c0) (b1 + c1) ++ DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                DropCert.sumList (fun div_ =>
                  DropCert.mulV labc
                    (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
              else 0) cIvs
        else 0
    else 0) = (DropCert.sumPow2 DropCert.cellU9 3 0) := pieces9 _ entry9

lemma sum_5_le : (DropCert.sumPow2 DropCert.cellU5 3 0 + DropCert.sumPow2 DropCert.cellU5 3 8 + DropCert.sumPow2 DropCert.cellU5 3 16 +
  DropCert.sumPow2 DropCert.cellU5 3 24 + DropCert.sumPow2 DropCert.cellU5 3 32 + DropCert.sumPow2 DropCert.cellU5 3 40) ≤ 12569000 := by
  have h0 := DropCert.cert_U5_0
  have h1 := DropCert.cert_U5_1
  have h2 := DropCert.cert_U5_2
  have h3 := DropCert.cert_U5_3
  have h4 := DropCert.cert_U5_4
  have h5 := DropCert.cert_U5_5
  omega

theorem region5_le {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η) :
    droppedD5 (maynardDecimalCutoffs X hX) ≤
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((((DropCert.sumPow2 DropCert.cellU5 3 0 + DropCert.sumPow2 DropCert.cellU5 3 8 + DropCert.sumPow2 DropCert.cellU5 3 16 +
  DropCert.sumPow2 DropCert.cellU5 3 24 + DropCert.sumPow2 DropCert.cellU5 3 32 + DropCert.sumPow2 DropCert.cellU5 3 40) : ℕ) : ℝ) / (DropCert.V : ℝ)) +
      72 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  let C := maynardDecimalCutoffs X hX
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hCX : C.X = X := rfl
  have hnn : ∀ w : ℕ × ℕ × ℕ × ℕ, 0 ≤ siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
    fun w => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
  have hreg5_info : ∀ w ∈ reg5 C,
      w.1.Prime ∧ w.2.1.Prime ∧ w.2.2.1.Prime ∧ w.2.2.2.Prime ∧
      natPowX X (DropCert.TH2 / 2) < w.1 ∧ w.1 ≤ natPowX X DropCert.TH1 ∧
      natPowX X DropCert.GAP ≤ w.2.1 ∧ w.2.1 < w.1 ∧
      natPowX X DropCert.GAP ≤ w.2.2.1 ∧ w.2.2.1 < w.2.1 ∧
      natPowX X DropCert.GAP ≤ w.2.2.2 ∧ w.2.2.2 < w.2.2.1 ∧
      natPowX X DropCert.TH2 ≤ w.1 * w.2.1 ∧ w.1 * w.2.1 < natPowX X DropCert.Z5 ∧
      w.1 * w.2.1 * w.2.1 < natPowX X DropCert.Z6 ∧
      w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 < X ∧
      noTypeII4 C w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
      w.1 ≤ X ∧ w.2.1 ≤ X ∧ w.2.2.1 ≤ X ∧ w.2.2.2 ≤ X := by
    intro w hw
    unfold reg5 reg4Tuple at hw
    rcases Finset.mem_image.mp hw with ⟨⟨⟨⟨p, q⟩, r⟩, s⟩, hmem, hmk⟩
    rcases Finset.mem_sigma.mp hmem with ⟨hpqr, hs⟩
    rcases Finset.mem_sigma.mp hpqr with ⟨hpq, hr⟩
    rcases Finset.mem_filter.mp hs with ⟨hs_ico, hno4, hltX⟩
    rcases Finset.mem_filter.mp hs_ico with ⟨hs_Ico, hs_pr⟩
    rcases Finset.mem_Ico.mp hs_Ico with ⟨hs_ge, hs_lt⟩
    rcases Finset.mem_filter.mp hr with ⟨hr_Ico, hr_pr⟩
    rcases Finset.mem_Ico.mp hr_Ico with ⟨hr_ge, hr_lt⟩
    rcases Finset.mem_filter.mp hpq with ⟨hpair, _, hz3, hz5, hz6⟩
    rcases Finset.mem_filter.mp (mem_pairSet.mp hpair).1 with ⟨hp_Ico, hp_pr⟩
    rcases Finset.mem_Ico.mp hp_Ico with ⟨_, hp_lt⟩
    rcases Finset.mem_filter.mp (mem_pairSet.mp hpair).2 with ⟨hq_Ico, hq_pr⟩
    rcases Finset.mem_Ico.mp hq_Ico with ⟨hq_ge, hq_lt⟩
    rw [hCX] at hltX
    rw [maynardDecimalCutoffs_z1] at hq_ge hr_ge hs_ge
    rw [maynardDecimalCutoffs_z2] at hp_lt
    rw [maynardDecimalCutoffs_z3] at hz3
    rw [maynardDecimalCutoffs_z5] at hz5
    rw [maynardDecimalCutoffs_z6] at hz6
    have hp_gt : natPowX X (DropCert.TH2 / 2) < p := by
      by_contra hle
      have h1 : (p : ℝ) ≤ (X : ℝ) ^ (((DropCert.TH2 / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) :=
        le_rpow_of_le_natPowX (by omega)
      have hsq : (p : ℝ) * (p : ℝ) ≤ (X : ℝ) ^ ((DropCert.TH2 : ℝ) / (DropCert.C : ℝ)) := by
        have hm := mul_le_mul h1 h1 (by positivity) (by positivity)
        rw [← Real.rpow_add hX_pos] at hm
        have hexp : ((DropCert.TH2 / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) +
            ((DropCert.TH2 / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) ≤ (DropCert.TH2 : ℝ) / (DropCert.C : ℝ) := by
          unfold DropCert.TH2 DropCert.C; norm_num
        exact le_trans hm (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp)
      have hnat : p * p ≤ natPowX X DropCert.TH2 := by unfold natPowX; exact Nat.le_floor (by exact_mod_cast hsq)
      nlinarith
    have hpX : p ≤ X := le_trans (Nat.le_mul_of_pos_right p
      (Nat.mul_pos (Nat.mul_pos hq_pr.one_le hr_pr.one_le) (Nat.mul_pos hs_pr.one_le hs_pr.one_le)))
      (by linarith [show p * (q * r * (s * s)) = p * q * r * s * s by ring])
    rcases w with ⟨w1, w2, w3, w4⟩
    simp only [Prod.mk.injEq] at hmk
    rcases hmk with ⟨rfl, rfl, rfl, rfl⟩
    have hqX : q ≤ X := le_trans (le_of_lt hq_lt) hpX
    have hrX : r ≤ X := le_trans (le_of_lt hr_lt) hqX
    have hsX : s ≤ X := le_trans (le_of_lt hs_lt) hrX
    exact ⟨hp_pr, hq_pr, hr_pr, hs_pr, hp_gt, le_of_lt hp_lt, hq_ge, hq_lt, hr_ge, hr_lt, hs_ge, hs_lt,
      hz3, hz5, hz6, hltX, hno4, hpX, hqX, hrX, hsX⟩
  -- Peel off `¬ noExactHit4`, `r = natPowX X GAP`, `s = natPowX X GAP`
  let S_main := (reg5 C).filter (fun w => noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
    natPowX X DropCert.GAP < w.2.2.1 ∧ natPowX X DropCert.GAP < w.2.2.2)
  let S_hit := (reg5 C).filter (fun w => ¬ noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2)
  let S_req := (reg5 C).filter (fun w => w.2.2.1 = natPowX X DropCert.GAP)
  let S_seq := (reg5 C).filter (fun w => w.2.2.2 = natPowX X DropCert.GAP)
  have hsplit : droppedD5 C ≤
      (∑ w ∈ S_main, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
      (∑ w ∈ S_hit, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
      (∑ w ∈ S_req, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
      (∑ w ∈ S_seq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
    unfold droppedD5; rw [hCX]
    have hsub : reg5 C ⊆ S_main ∪ (S_hit ∪ (S_req ∪ S_seq)) := by
      intro w hw
      have hi := hreg5_info w hw
      simp only [S_main, S_hit, S_req, S_seq, Finset.mem_union, Finset.mem_filter]
      by_cases hh : noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2
      · by_cases hr : w.2.2.1 = natPowX X DropCert.GAP
        · exact Or.inr (Or.inr (Or.inl ⟨hw, hr⟩))
        · by_cases hs : w.2.2.2 = natPowX X DropCert.GAP
          · exact Or.inr (Or.inr (Or.inr ⟨hw, hs⟩))
          · exact Or.inl ⟨hw, hh, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨hw, hh⟩)
    have hule : ∀ (A B : Finset (ℕ × ℕ × ℕ × ℕ)),
        ∑ w ∈ A ∪ B, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
        (∑ w ∈ A, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
        (∑ w ∈ B, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
      intro A B
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
        (f := fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
      have hi : 0 ≤ ∑ w ∈ A ∩ B, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
        Finset.sum_nonneg fun w _ => hnn w
      linarith
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hnn w
    have h2 := hule S_main (S_hit ∪ (S_req ∪ S_seq))
    have h3 := hule S_hit (S_req ∪ S_seq)
    have h4 := hule S_req S_seq
    linarith
  have htail_hit : ∑ w ∈ S_hit, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      22 * (η * (X : ℝ) / Real.log (X : ℝ)) :=
    sum_not_noExactHit4_le hX env fun w hw => by
      have hi := hreg5_info w hw
      exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have htail_req : ∑ w ∈ S_req, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
    have hbij : ∑ w ∈ S_req, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
        ∑ y ∈ S_req.image (fun w => (w.1, w.2.1, w.2.2.2)),
          siftSum oneWeight X (y.1 * y.2.1 * y.2.2 * natPowX X DropCert.GAP) y.2.2 := by
      symm; rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]; congr 1; ring
      · intro a ha b hb hab
        rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
        simp only [Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl, rfl⟩
        have ha3 := (Finset.mem_filter.mp ha).2; have hb3 := (Finset.mem_filter.mp hb).2
        dsimp only at ha3 hb3; rw [ha3, hb3]
    rw [hbij]
    refine tail_3var_point_le env (le_refl _) ?_ (fun y => y.2.2)
    intro y hy; rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have hi := hreg5_info w (Finset.mem_filter.mp hw).1
    exact ⟨hi.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hi.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hi.2.2.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have htail_seq : ∑ w ∈ S_seq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
    have hbij : ∑ w ∈ S_seq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
        ∑ y ∈ S_seq.image (fun w => (w.1, w.2.1, w.2.2.1)),
          siftSum oneWeight X (y.1 * y.2.1 * y.2.2 * natPowX X DropCert.GAP) (natPowX X DropCert.GAP) := by
      symm; rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      · intro a ha b hb hab
        rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
        simp only [Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl, rfl⟩
        have ha4 := (Finset.mem_filter.mp ha).2; have hb4 := (Finset.mem_filter.mp hb).2
        dsimp only at ha4 hb4; rw [ha4, hb4]
    rw [hbij]
    refine tail_3var_point_le env (le_refl _) ?_ (fun _ => natPowX X DropCert.GAP)
    intro y hy; rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have hi := hreg5_info w (Finset.mem_filter.mp hw).1
    exact ⟨hi.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hi.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hi.2.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hb := bound_4d_reg59 hX env (aLo := DropCert.TH2 / 2) (aHi := DropCert.TH1)
    (nA := 48) (nB := 24) (nC := 8)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold DropCert.GAP DropCert.TH2; norm_num)
    (by unfold DropCert.TH1 DropCert.C; norm_num)
    (by unfold DropCert.TH2 DropCert.TH1; norm_num)
    (by unfold DropCert.TH1 DropCert.Z5; norm_num)
    (by unfold DropCert.TH1 DropCert.Z6; norm_num)
    S_main (fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hw5, hneh, hrgt, hsgt⟩
      have hi := hreg5_info w hw5
      exact ⟨mem_primeIoc.mpr ⟨hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.1⟩,
        hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
        hrgt, hi.2.2.2.2.2.2.2.2.2.1, hsgt, hi.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hneh⟩)
  rw [dropTotal5] at hb
  linarith only [hsplit,htail_hit,htail_req,htail_seq,hb]

lemma sum_9_le : (DropCert.sumPow2 DropCert.cellU9 3 0) ≤ 721000 := by decide

theorem region9_le {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η) :
    droppedD9 (maynardDecimalCutoffs X hX) ≤
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((((DropCert.sumPow2 DropCert.cellU9 3 0) : ℕ) : ℝ) / (DropCert.V : ℝ)) +
      33 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  let C := maynardDecimalCutoffs X hX
  have hX1 : 1 ≤ X := by omega
  have hCX : C.X = X := rfl
  have hnn : ∀ w : ℕ × ℕ × ℕ × ℕ, 0 ≤ siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
    fun w => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
  have hreg9_info : ∀ w ∈ reg9 C,
      w.1.Prime ∧ w.2.1.Prime ∧ w.2.2.1.Prime ∧ w.2.2.2.Prime ∧
      natPowX X DropCert.TH2 ≤ w.1 ∧ w.1 ≤ natPowX X (DropCert.C / 2) ∧
      natPowX X DropCert.GAP ≤ w.2.1 ∧ w.2.1 < w.1 ∧
      natPowX X DropCert.GAP ≤ w.2.2.1 ∧ w.2.2.1 < w.2.1 ∧
      natPowX X DropCert.GAP ≤ w.2.2.2 ∧ w.2.2.2 < w.2.2.1 ∧
      natPowX X DropCert.TH2 ≤ w.1 * w.2.1 ∧ w.1 * w.2.1 < natPowX X DropCert.Z5 ∧
      w.1 * w.2.1 * w.2.1 < natPowX X DropCert.Z6 ∧
      w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 < X ∧
      noTypeII4 C w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
      w.1 ≤ X ∧ w.2.1 ≤ X ∧ w.2.2.1 ≤ X ∧ w.2.2.2 ≤ X := by
    intro w hw
    unfold reg9 reg4Tuple at hw
    rcases Finset.mem_image.mp hw with ⟨⟨⟨⟨p, q⟩, r⟩, s⟩, hmem, hmk⟩
    rcases Finset.mem_sigma.mp hmem with ⟨hpqr, hs⟩
    rcases Finset.mem_sigma.mp hpqr with ⟨hpq, hr⟩
    rcases Finset.mem_filter.mp hs with ⟨hs_ico, hno4, hltX⟩
    rcases Finset.mem_filter.mp hs_ico with ⟨hs_Ico, hs_pr⟩
    rcases Finset.mem_Ico.mp hs_Ico with ⟨hs_ge, hs_lt⟩
    rcases Finset.mem_filter.mp hr with ⟨hr_Ico, hr_pr⟩
    rcases Finset.mem_Ico.mp hr_Ico with ⟨hr_ge, hr_lt⟩
    rcases Finset.mem_filter.mp hpq with ⟨hpair, _, hz3, hz5, hz6⟩
    rcases Finset.mem_filter.mp (mem_pairSet.mp hpair).1 with ⟨hp_Ico, hp_pr⟩
    rcases Finset.mem_Ico.mp hp_Ico with ⟨hp_ge, hp_lt⟩
    rcases Finset.mem_filter.mp (mem_pairSet.mp hpair).2 with ⟨hq_Ico, hq_pr⟩
    rcases Finset.mem_Ico.mp hq_Ico with ⟨hq_ge, hq_lt⟩
    rw [hCX] at hltX
    rw [maynardDecimalCutoffs_z1] at hq_ge hr_ge hs_ge
    rw [maynardDecimalCutoffs_z3] at hp_ge hz3
    rw [maynardDecimalCutoffs_z4] at hp_lt
    rw [maynardDecimalCutoffs_z5] at hz5
    rw [maynardDecimalCutoffs_z6] at hz6
    have hpX : p ≤ X := le_trans (Nat.le_mul_of_pos_right p
      (Nat.mul_pos (Nat.mul_pos hq_pr.one_le hr_pr.one_le) (Nat.mul_pos hs_pr.one_le hs_pr.one_le)))
      (by linarith [show p * (q * r * (s * s)) = p * q * r * s * s by ring])
    rcases w with ⟨w1, w2, w3, w4⟩
    simp only [Prod.mk.injEq] at hmk
    rcases hmk with ⟨rfl, rfl, rfl, rfl⟩
    have hqX : q ≤ X := le_trans (le_of_lt hq_lt) hpX
    have hrX : r ≤ X := le_trans (le_of_lt hr_lt) hqX
    have hsX : s ≤ X := le_trans (le_of_lt hs_lt) hrX
    exact ⟨hp_pr, hq_pr, hr_pr, hs_pr, hp_ge, Nat.lt_succ_iff.mp hp_lt, hq_ge, hq_lt, hr_ge, hr_lt, hs_ge, hs_lt,
      hz3, hz5, hz6, hltX, hno4, hpX, hqX, hrX, hsX⟩
  let S_main := (reg9 C).filter (fun w => noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
    natPowX X DropCert.TH2 < w.1 ∧ natPowX X DropCert.GAP < w.2.2.1 ∧ natPowX X DropCert.GAP < w.2.2.2)
  let S_hit := (reg9 C).filter (fun w => ¬ noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2)
  let S_peq := (reg9 C).filter (fun w => w.1 = natPowX X DropCert.TH2)
  let S_req := (reg9 C).filter (fun w => w.2.2.1 = natPowX X DropCert.GAP)
  let S_seq := (reg9 C).filter (fun w => w.2.2.2 = natPowX X DropCert.GAP)
  have hsplit : droppedD9 C ≤
      (∑ w ∈ S_main, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
      (∑ w ∈ S_hit, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
      (∑ w ∈ S_peq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
      (∑ w ∈ S_req, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
      (∑ w ∈ S_seq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
    unfold droppedD9; rw [hCX]
    have hsub : reg9 C ⊆ S_main ∪ (S_hit ∪ (S_peq ∪ (S_req ∪ S_seq))) := by
      intro w hw
      have hi := hreg9_info w hw
      simp only [S_main, S_hit, S_peq, S_req, S_seq, Finset.mem_union, Finset.mem_filter]
      by_cases hh : noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2
      · by_cases hp : w.1 = natPowX X DropCert.TH2
        · exact Or.inr (Or.inr (Or.inl ⟨hw, hp⟩))
        · by_cases hr : w.2.2.1 = natPowX X DropCert.GAP
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, hr⟩)))
          · by_cases hs : w.2.2.2 = natPowX X DropCert.GAP
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, hs⟩)))
            · exact Or.inl ⟨hw, hh, by omega, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨hw, hh⟩)
    have hule : ∀ (A B : Finset (ℕ × ℕ × ℕ × ℕ)),
        ∑ w ∈ A ∪ B, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
        (∑ w ∈ A, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
        (∑ w ∈ B, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
      intro A B
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
        (f := fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
      have hi : 0 ≤ ∑ w ∈ A ∩ B, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
        Finset.sum_nonneg fun w _ => hnn w
      linarith
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hnn w
    have h2 := hule S_main (S_hit ∪ (S_peq ∪ (S_req ∪ S_seq)))
    have h3 := hule S_hit (S_peq ∪ (S_req ∪ S_seq))
    have h4 := hule S_peq (S_req ∪ S_seq)
    have h5 := hule S_req S_seq
    linarith
  have htail_hit : ∑ w ∈ S_hit, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      22 * (η * (X : ℝ) / Real.log (X : ℝ)) :=
    sum_not_noExactHit4_le hX env fun w hw => by
      have hi := hreg9_info w hw
      exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have htail_peq : ∑ w ∈ S_peq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
    have hbij : ∑ w ∈ S_peq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
        ∑ y ∈ S_peq.image (fun w => (w.2.1, w.2.2.1, w.2.2.2)),
          siftSum oneWeight X (y.1 * y.2.1 * y.2.2 * natPowX X DropCert.TH2) y.2.2 := by
      symm; rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]; congr 1; ring
      · intro a ha b hb hab
        rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
        simp only [Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl, rfl⟩
        have ha1 := (Finset.mem_filter.mp ha).2; have hb1 := (Finset.mem_filter.mp hb).2
        dsimp only at ha1 hb1; rw [ha1, hb1]
    rw [hbij]
    refine tail_3var_point_le env (natPowX_mono hX1 (by unfold DropCert.GAP DropCert.TH2; norm_num)) ?_ (fun y => y.2.2)
    intro y hy; rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have hi := hreg9_info w (Finset.mem_filter.mp hw).1
    exact ⟨hi.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hi.2.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hi.2.2.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have htail_req : ∑ w ∈ S_req, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
    have hbij : ∑ w ∈ S_req, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
        ∑ y ∈ S_req.image (fun w => (w.1, w.2.1, w.2.2.2)),
          siftSum oneWeight X (y.1 * y.2.1 * y.2.2 * natPowX X DropCert.GAP) y.2.2 := by
      symm; rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]; congr 1; ring
      · intro a ha b hb hab
        rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
        simp only [Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl, rfl⟩
        have ha3 := (Finset.mem_filter.mp ha).2; have hb3 := (Finset.mem_filter.mp hb).2
        dsimp only at ha3 hb3; rw [ha3, hb3]
    rw [hbij]
    refine tail_3var_point_le env (le_refl _) ?_ (fun y => y.2.2)
    intro y hy; rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have hi := hreg9_info w (Finset.mem_filter.mp hw).1
    exact ⟨hi.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hi.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hi.2.2.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have htail_seq : ∑ w ∈ S_seq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
    have hbij : ∑ w ∈ S_seq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
        ∑ y ∈ S_seq.image (fun w => (w.1, w.2.1, w.2.2.1)),
          siftSum oneWeight X (y.1 * y.2.1 * y.2.2 * natPowX X DropCert.GAP) (natPowX X DropCert.GAP) := by
      symm; rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      · intro a ha b hb hab
        rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
        simp only [Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl, rfl⟩
        have ha4 := (Finset.mem_filter.mp ha).2; have hb4 := (Finset.mem_filter.mp hb).2
        dsimp only at ha4 hb4; rw [ha4, hb4]
    rw [hbij]
    refine tail_3var_point_le env (le_refl _) ?_ (fun _ => natPowX X DropCert.GAP)
    intro y hy; rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have hi := hreg9_info w (Finset.mem_filter.mp hw).1
    exact ⟨hi.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hi.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hi.2.2.1.one_le, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hb := bound_4d_reg59 hX env (aLo := DropCert.TH2) (aHi := DropCert.C / 2)
    (nA := 8) (nB := 8) (nC := 4)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold DropCert.GAP DropCert.TH2; norm_num)
    (by unfold DropCert.C; norm_num)
    (by unfold DropCert.TH2 DropCert.C; norm_num)
    (by unfold DropCert.Z5 DropCert.C; norm_num)
    (by unfold DropCert.Z6 DropCert.C; norm_num)
    S_main (fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hw9, hneh, hpgt, hrgt, hsgt⟩
      have hi := hreg9_info w hw9
      exact ⟨mem_primeIoc.mpr ⟨hpgt, hi.2.2.2.2.2.1, hi.1⟩,
        hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
        hrgt, hi.2.2.2.2.2.2.2.2.2.1, hsgt, hi.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hneh⟩)
  rw [dropTotal9] at hb
  linarith only [hsplit,htail_hit,htail_peq,htail_req,htail_seq,hb]

end LargeBaseDigits.Cells
