import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound2Core

/-!
# Dropped-Region Model Upper Bounds (Part 2b: Generic 4D Bound for U5 and U9)

Proves `bound_4d_reg59` matching `DropCert.cellU5` and `DropCert.cellU9`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter

section Regions5And9

set_option maxHeartbeats 2000000 in
/-- Generic 4D region bound matching both `cellU5` and `cellU9` (parameterized by `aLo, aHi, nA, nB, nC`). -/
lemma bound_4d_reg59 {X aLo aHi nA nB nC : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η)
    (hnA : 0 < nA) (hnB : 0 < nB) (hnC : 0 < nC)
    (haLo_gap : DropCert.GAP ≤ aLo) (haHi_C : aHi ≤ DropCert.C) (haLt : aLo < aHi)
    (haHi_th2 : aHi ≤ DropCert.Z5) (haHi_z6 : aHi ≤ DropCert.Z6)
    (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ w ∈ S,
      w.1 ∈ primeIoc (natPowX X aLo) (natPowX X aHi) ∧
      w.2.1.Prime ∧ w.2.2.1.Prime ∧ w.2.2.2.Prime ∧
      natPowX X DropCert.GAP ≤ w.2.1 ∧ w.2.1 < w.1 ∧
      natPowX X DropCert.GAP < w.2.2.1 ∧ w.2.2.1 < w.2.1 ∧
      natPowX X DropCert.GAP < w.2.2.2 ∧ w.2.2.2 < w.2.2.1 ∧
      natPowX X DropCert.TH2 ≤ w.1 * w.2.1 ∧ w.1 * w.2.1 < natPowX X DropCert.Z5 ∧
      w.1 * w.2.1 * w.2.1 < natPowX X DropCert.Z6 ∧
      w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 < X ∧
      noTypeII4 (maynardDecimalCutoffs X hX) w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
      noExactHit4 (maynardDecimalCutoffs X hX) w.1 w.2.1 w.2.2.1 w.2.2.2) :
    ∑ w ∈ S, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((((∑ ia ∈ Finset.range nA,
            let a0 := DropCert.gridPt aLo aHi nA ia
            let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
            let blo := max DropCert.GAP (DropCert.TH2 - a1)
            let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.Z6 - a0 + 1) / 2))
            if blo < bhi then
              let la := DropCert.logUbN a0 a1
              ∑ ib ∈ Finset.range nB,
                let b0 := DropCert.gridPt blo bhi nB ib
                let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                let clo := DropCert.GAP
                let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
                if b0 < b1 ∧ clo < chi then
                  let lab := DropCert.mulV la (DropCert.logUbN b0 b1)
                  let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
                    DropCert.exclPair (a0 + b0) (a1 + b1)
                  let cIvs := DropCert.subIvs [(clo, chi)] cExcls
                  DropCert.sumList (fun civ =>
                    ∑ ic ∈ Finset.range nC,
                      let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                      let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                      let dlo := DropCert.GAP
                      let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                      if c0 < c1 ∧ dlo < dhi then
                        let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                        let dExcls :=
                          DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                          DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                          DropCert.exclPair (b0 + c0) (b1 + c1) ++
                          DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                        let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                        DropCert.sumList (fun div_ =>
                          DropCert.mulV labc
                            (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
                      else 0) cIvs
                else 0
            else 0) : ℕ) : ℝ) / (DropCert.V : ℝ)) +
      (nA : ℝ) * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by have := env.hη; positivity) env.hlogX
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hnn : ∀ w : ℕ × ℕ × ℕ × ℕ, 0 ≤ siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
    fun w => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
  let fP : ℕ → ℝ := fun p =>
    ∑ w ∈ S.filter (fun w => w.1 = p), siftSum oneWeight X (p * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2
  have hgrpP : ∑ w ∈ S, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
      ∑ p ∈ primeIoc (natPowX X aLo) (natPowX X aHi), fP p := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun w hw => (hS w hw).1)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
  rw [hgrpP]
  have hpartP := sum_primeIoc_partition (X := X) (n := nA) (pt := DropCert.gridPt aLo aHi nA)
    (fun i _ => gridPt_mono haLt.le (Nat.le_succ i)) fP (fun p => Finset.sum_nonneg fun w _ =>
      siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _)
  rw [gridPt_zero hnA, gridPt_self] at hpartP
  have hcell : ∀ ia ∈ Finset.range nA,
      ∑ p ∈ primeIoc (natPowX X (DropCert.gridPt aLo aHi nA ia))
          (natPowX X (DropCert.gridPt aLo aHi nA (ia + 1))), fP p ≤
        (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
          ((((let a0 := DropCert.gridPt aLo aHi nA ia
             let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
             let blo := max DropCert.GAP (DropCert.TH2 - a1)
             let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.Z6 - a0 + 1) / 2))
             if blo < bhi then
               let la := DropCert.logUbN a0 a1
               ∑ ib ∈ Finset.range nB,
                 let b0 := DropCert.gridPt blo bhi nB ib
                 let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                 let clo := DropCert.GAP
                 let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
                 if b0 < b1 ∧ clo < chi then
                   let lab := DropCert.mulV la (DropCert.logUbN b0 b1)
                   let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
                     DropCert.exclPair (a0 + b0) (a1 + b1)
                   let cIvs := DropCert.subIvs [(clo, chi)] cExcls
                   DropCert.sumList (fun civ =>
                     ∑ ic ∈ Finset.range nC,
                       let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                       let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                       let dlo := DropCert.GAP
                       let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                       if c0 < c1 ∧ dlo < dhi then
                         let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                         let dExcls :=
                           DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                           DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                           DropCert.exclPair (b0 + c0) (b1 + c1) ++
                           DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                         let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                         DropCert.sumList (fun div_ =>
                           DropCert.mulV labc
                             (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
                       else 0) cIvs
                 else 0
             else 0) : ℕ) : ℝ) / (DropCert.V : ℝ)) +
        η * (X : ℝ) / Real.log (X : ℝ) := by
    intro ia _
    let a0 := DropCert.gridPt aLo aHi nA ia
    let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
    let blo := max DropCert.GAP (DropCert.TH2 - a1)
    let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.Z6 - a0 + 1) / 2))
    have ha0_ge : aLo ≤ a0 := gridPt_ge_lo haLt.le
    have ha1_le : a1 ≤ aHi := gridPt_le_hi haLt.le
    by_cases ha_lt : a0 < a1
    · have hq_bds : ∀ w ∈ S, w.1 ∈ primeIoc (natPowX X a0) (natPowX X a1) →
          natPowX X blo ≤ w.2.1 ∧ w.2.1 ≤ natPowX X bhi := by
        intro w hw hpa
        have hi := hS w hw
        rcases mem_primeIoc.mp hpa with ⟨hpa_lo, hpa_hi, hp_pr⟩
        have hq_th2 : natPowX X (DropCert.TH2 - a1) ≤ w.2.1 := by
          by_cases h1 : a1 ≤ DropCert.TH2
          · have hsum : DropCert.TH2 - a1 + a1 = DropCert.TH2 := by omega
            exact natPowX_le_of_mul_ge_natPowX hX1 hpa_hi hp_pr.pos (by rw [hsum]; exact hi.2.2.2.2.2.2.2.2.2.2.1)
          · have : DropCert.TH2 - a1 = 0 := by omega
            rw [this]; have h0 : natPowX X 0 = 1 := by unfold natPowX; simp
            rw [h0]; exact hi.2.1.one_le
        have hq_z5 : w.2.1 ≤ natPowX X (DropCert.Z5 - a0) :=
          le_natPowX_sub_of_mul_lt_natPowX hX1 (by omega) hpa_lo hi.2.2.2.2.2.2.2.2.2.2.2.1
        have hq_z6 : w.2.1 ≤ natPowX X ((DropCert.Z6 - a0 + 1) / 2) :=
          le_natPowX_half_sub_of_mul_sq_lt_natPowX hX1 (by omega) hpa_lo hi.2.2.2.2.2.2.2.2.2.2.2.2.1
        constructor
        · dsimp only [blo]
          by_cases h1 : DropCert.GAP ≤ DropCert.TH2 - a1
          · rw [Nat.max_eq_right h1]; exact hq_th2
          · rw [Nat.max_eq_left (by omega)]; exact hi.2.2.2.2.1
        · dsimp only [bhi]
          by_cases h1 : a1 ≤ min (DropCert.Z5 - a0) ((DropCert.Z6 - a0 + 1) / 2)
          · rw [Nat.min_eq_left h1]; omega
          · rw [Nat.min_eq_right (by omega)]
            by_cases h2 : DropCert.Z5 - a0 ≤ (DropCert.Z6 - a0 + 1) / 2
            · rw [Nat.min_eq_left h2]; exact hq_z5
            · rw [Nat.min_eq_right (by omega)]; exact hq_z6
      let S_cell := S.filter (fun w => w.1 ∈ primeIoc (natPowX X a0) (natPowX X a1))
      have hcell_eq : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), fP p =
          ∑ w ∈ S_cell, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 := by
        symm
        rw [← Finset.sum_fiberwise_of_maps_to (fun w hw => (Finset.mem_filter.mp hw).2)]
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp [fP]
        have hfeq : S_cell.filter (fun w => w.1 = p) = S.filter (fun w => w.1 = p) := by
          ext w; simp only [S_cell, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hm, _⟩, rfl⟩; exact ⟨hm, rfl⟩
          · rintro ⟨hm, rfl⟩; exact ⟨⟨hm, hp⟩, rfl⟩
        rw [hfeq]
        refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      let S_qgt := S_cell.filter (fun w => natPowX X blo < w.2.1)
      let S_qeq := S_cell.filter (fun w => w.2.1 = natPowX X blo)
      have hsplit_q : ∑ w ∈ S_cell, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
          (∑ w ∈ S_qgt, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
          (∑ w ∈ S_qeq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
        have hsub : S_cell ⊆ S_qgt ∪ S_qeq := by
          intro w hw
          simp only [S_qgt, S_qeq, Finset.mem_union, Finset.mem_filter]
          have hqb := (hq_bds w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2).1
          by_cases heq : w.2.1 = natPowX X blo
          · exact Or.inr ⟨hw, heq⟩
          · exact Or.inl ⟨hw, by omega⟩
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hnn w) ?_
        have hun := Finset.sum_union_inter (s₁ := S_qgt) (s₂ := S_qeq)
          (f := fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
        have hinter : 0 ≤ ∑ w ∈ S_qgt ∩ S_qeq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
          Finset.sum_nonneg fun w _ => hnn w
        linarith
      have htail_q : ∑ w ∈ S_qeq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
          η * (X : ℝ) / Real.log (X : ℝ) := by
        have hbij : ∑ w ∈ S_qeq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
            ∑ y ∈ S_qeq.image (fun w => (w.1, w.2.2.1, w.2.2.2)),
              siftSum oneWeight X (y.1 * y.2.1 * y.2.2 * natPowX X blo) y.2.2 := by
          symm; rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun w hw => ?_
            have heq := (Finset.mem_filter.mp hw).2; rw [heq]; congr 1; ring
          · intro a ha b hb hab
            rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
            simp only [Prod.mk.injEq] at hab
            rcases hab with ⟨h1, h2, h3⟩
            have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb).2
            dsimp only at ha2 hb2; subst h1; subst h2; subst h3; rw [ha2, hb2]
        rw [hbij]
        refine tail_3var_point_le env (natPowX_mono hX1 (le_max_left _ _)) ?_ (fun y => y.2.2)
        intro y hy; rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
        have hi := hS w (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
        have hp_pr := (mem_primeIoc.mp hi.1).2.2
        have hltX := hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hpX : w.1 ≤ X := le_trans (Nat.le_mul_of_pos_right w.1
          (Nat.mul_pos (Nat.mul_pos hi.2.1.one_le hi.2.2.1.one_le) (Nat.mul_pos hi.2.2.2.1.one_le hi.2.2.2.1.one_le)))
          (by linarith [show w.1 * (w.2.1 * w.2.2.1 * (w.2.2.2 * w.2.2.2)) = w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 by ring])
        have hrX : w.2.2.1 ≤ X := by omega
        have hsX : w.2.2.2 ≤ X := by omega
        exact ⟨hp_pr.one_le, hpX, hi.2.2.1.one_le, hrX, hi.2.2.2.1.one_le, hsX⟩
      rw [hcell_eq]
      by_cases hb_lt : blo < bhi
      · have hif_a : (let a0 := DropCert.gridPt aLo aHi nA ia
             let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
             let blo := max DropCert.GAP (DropCert.TH2 - a1)
             let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.Z6 - a0 + 1) / 2))
             if blo < bhi then
               let la := DropCert.logUbN a0 a1
               ∑ ib ∈ Finset.range nB,
                 let b0 := DropCert.gridPt blo bhi nB ib
                 let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                 let clo := DropCert.GAP
                 let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
                 if b0 < b1 ∧ clo < chi then
                   let lab := DropCert.mulV la (DropCert.logUbN b0 b1)
                   let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
                     DropCert.exclPair (a0 + b0) (a1 + b1)
                   let cIvs := DropCert.subIvs [(clo, chi)] cExcls
                   DropCert.sumList (fun civ =>
                     ∑ ic ∈ Finset.range nC,
                       let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                       let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                       let dlo := DropCert.GAP
                       let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                       if c0 < c1 ∧ dlo < dhi then
                         let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                         let dExcls :=
                           DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                           DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                           DropCert.exclPair (b0 + c0) (b1 + c1) ++
                           DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                         let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                         DropCert.sumList (fun div_ =>
                           DropCert.mulV labc
                             (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
                       else 0) cIvs
                 else 0
             else 0) =
            ∑ ib ∈ Finset.range nB,
              let b0 := DropCert.gridPt blo bhi nB ib
              let b1 := DropCert.gridPt blo bhi nB (ib + 1)
              let clo := DropCert.GAP
              let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
              if b0 < b1 ∧ clo < chi then
                let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
                  DropCert.exclPair (a0 + b0) (a1 + b1)
                let cIvs := DropCert.subIvs [(clo, chi)] cExcls
                DropCert.sumList (fun civ =>
                  ∑ ic ∈ Finset.range nC,
                    let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                    let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                    let dlo := DropCert.GAP
                    let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                    if c0 < c1 ∧ dlo < dhi then
                      let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                      let dExcls :=
                        DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                        DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                        DropCert.exclPair (b0 + c0) (b1 + c1) ++
                        DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                      let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                      DropCert.sumList (fun div_ =>
                        DropCert.mulV labc
                          (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
                    else 0) cIvs
              else 0 := if_pos hb_lt
        rw [hif_a]
        -- Group `S_qgt` by `q ∈ primeIoc blo bhi`, partition into `nB` subintervals
        let fQ : ℕ → ℝ := fun q =>
          ∑ w ∈ S_qgt.filter (fun w => w.2.1 = q), siftSum oneWeight X (w.1 * q * w.2.2.1 * w.2.2.2) w.2.2.2
        have hq_mem : ∀ w ∈ S_qgt, w.2.1 ∈ primeIoc (natPowX X blo) (natPowX X bhi) := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwc, hqgt⟩
          rcases Finset.mem_filter.mp hwc with ⟨hwS, hpa⟩
          exact mem_primeIoc.mpr ⟨hqgt, (hq_bds w hwS hpa).2, (hS w hwS).2.1⟩
        have hgrpQ : ∑ w ∈ S_qgt, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
            ∑ q ∈ primeIoc (natPowX X blo) (natPowX X bhi), fQ q := by
          rw [← Finset.sum_fiberwise_of_maps_to hq_mem]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        have hpartQ := sum_primeIoc_partition (X := X) (n := nB) (pt := DropCert.gridPt blo bhi nB)
          (fun i _ => gridPt_mono hb_lt.le (Nat.le_succ i)) fQ (fun q => Finset.sum_nonneg fun w _ =>
            siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _)
        rw [gridPt_zero hnB, gridPt_self] at hpartQ
        have hqcell : ∀ ib ∈ Finset.range nB,
            ∑ q ∈ primeIoc (natPowX X (DropCert.gridPt blo bhi nB ib))
                (natPowX X (DropCert.gridPt blo bhi nB (ib + 1))), fQ q ≤
              (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
                ((((let b0 := DropCert.gridPt blo bhi nB ib
                   let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                   let clo := DropCert.GAP
                   let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
                   if b0 < b1 ∧ clo < chi then
                     let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                     let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
                       DropCert.exclPair (a0 + b0) (a1 + b1)
                     let cIvs := DropCert.subIvs [(clo, chi)] cExcls
                     DropCert.sumList (fun civ =>
                       ∑ ic ∈ Finset.range nC,
                         let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                         let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                         let dlo := DropCert.GAP
                         let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                         if c0 < c1 ∧ dlo < dhi then
                           let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                           let dExcls :=
                             DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                             DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                             DropCert.exclPair (b0 + c0) (b1 + c1) ++
                             DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                           let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                           DropCert.sumList (fun div_ =>
                             DropCert.mulV labc
                               (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
                         else 0) cIvs
                   else 0) : ℕ) : ℝ) / (DropCert.V : ℝ)) := by
          intro ib _
          let b0 := DropCert.gridPt blo bhi nB ib
          let b1 := DropCert.gridPt blo bhi nB (ib + 1)
          let clo := DropCert.GAP
          let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
          have hb0_gap : DropCert.GAP ≤ b0 := le_trans (le_max_left _ _) (gridPt_ge_lo hb_lt.le)
          have hb1_C : b1 ≤ DropCert.C := le_trans (gridPt_le_hi hb_lt.le) (le_trans (min_le_left _ _) (le_trans ha1_le haHi_C))
          by_cases hcondB : b0 < b1 ∧ clo < chi
          · have hif_b : (let b0 := DropCert.gridPt blo bhi nB ib
                   let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                   let clo := DropCert.GAP
                   let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
                   if b0 < b1 ∧ clo < chi then
                     let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                     let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
                       DropCert.exclPair (a0 + b0) (a1 + b1)
                     let cIvs := DropCert.subIvs [(clo, chi)] cExcls
                     DropCert.sumList (fun civ =>
                       ∑ ic ∈ Finset.range nC,
                         let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                         let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                         let dlo := DropCert.GAP
                         let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                         if c0 < c1 ∧ dlo < dhi then
                           let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                           let dExcls :=
                             DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                             DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                             DropCert.exclPair (b0 + c0) (b1 + c1) ++
                             DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                           let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                           DropCert.sumList (fun div_ =>
                             DropCert.mulV labc
                               (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
                         else 0) cIvs
                   else 0) =
                  DropCert.sumList (fun civ =>
                    ∑ ic ∈ Finset.range nC,
                      let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                      let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                      let dlo := DropCert.GAP
                      let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                      if c0 < c1 ∧ dlo < dhi then
                        let labc := DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
                          (DropCert.logUbN c0 c1)
                        let dExcls :=
                          DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                          DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                          DropCert.exclPair (b0 + c0) (b1 + c1) ++
                          DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                        let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                        DropCert.sumList (fun div_ =>
                          DropCert.mulV labc
                            (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
                      else 0)
                    (DropCert.subIvs [(clo, chi)] (DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
                      DropCert.exclPair (a0 + b0) (a1 + b1))) := if_pos hcondB
            rw [hif_b]
            let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
            let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair (a0 + b0) (a1 + b1)
            let cIvs := DropCert.subIvs [(clo, chi)] cExcls
            -- Define the `r`-level total (before multiplying by `lab`)
            let B_c (civ : ℕ × ℕ) (ic : ℕ) : ℕ :=
              let c0 := DropCert.gridPt civ.1 civ.2 nC ic
              let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
              let dlo := DropCert.GAP
              let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
              if c0 < c1 ∧ dlo < dhi then
                let dExcls :=
                  DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                  DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                  DropCert.exclPair (b0 + c0) (b1 + c1) ++ DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                DropCert.sumList (fun div_ =>
                  DropCert.mulV (DropCert.mulV lab (DropCert.logUbN c0 c1))
                    (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
              else 0
            -- Prove the bound by first bounding `∑ w ∈ S_qgt with p ∈ (a0,a1], q ∈ (b0,b1], r ∈ (c0,c1]`
            -- for fixed `p, q`, then summing over `r` via `cIvs`, then peeling `p` and `q`!
            -- Actually, let's define `R_pq (p q : ℕ)` = sum over `(r, s)` for fixed `p, q`
            have hinner_pq : ∀ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
                ∀ q ∈ primeIoc (natPowX X b0) (natPowX X b1),
                ∑ w ∈ S_qgt.filter (fun w => w.1 = p ∧ w.2.1 = q),
                    siftSum oneWeight X (p * q * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
                  (1 + η) ^ 3 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                    (cIvs.map (fun civ =>
                      ∑ ic ∈ Finset.range nC,
                        let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                        let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                        let dlo := DropCert.GAP
                        let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                        if c0 < c1 ∧ dlo < dhi then
                          ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) *
                          ((DropCert.sumList (fun div_ =>
                            DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))
                            (DropCert.subIvs [(dlo, dhi)]
                              (DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                               DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                               DropCert.exclPair (b0 + c0) (b1 + c1) ++
                               DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1))) : ℝ) / (DropCert.V : ℝ))
                        else 0)).sum := by
              intro p hp q hq
              have hpb := mem_primeIoc_natPowX_bounds hp
              have hqb := mem_primeIoc_natPowX_bounds hq
              have hpq0 : (X : ℝ) ^ (((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((p * q : ℕ) : ℝ) := by
                have hm := mul_lt_mul'' hpb.1 hqb.1 (by positivity) (by positivity)
                rw [← Real.rpow_add hX_pos] at hm
                have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) =
                    ((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                rw [heq] at hm; exact_mod_cast hm
              have hpq1 : ((p * q : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + b1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
                have hm := mul_le_mul hpb.2 hqb.2 (by positivity) (by positivity)
                rw [← Real.rpow_add hX_pos] at hm
                have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (b1 : ℝ) / (DropCert.C : ℝ) =
                    ((a1 + b1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                rw [heq] at hm; exact_mod_cast hm
              let Spq := S_qgt.filter (fun w => w.1 = p ∧ w.2.1 = q)
              let Sr := Spq.image (fun w => w.2.2.1)
              let fR : ℕ → ℝ := fun r =>
                ∑ w ∈ Spq.filter (fun w => w.2.2.1 = r),
                  siftSum oneWeight X (p * q * r * w.2.2.2) w.2.2.2
              have hgrpR : ∑ w ∈ Spq, siftSum oneWeight X (p * q * w.2.2.1 * w.2.2.2) w.2.2.2 =
                  ∑ r ∈ Sr, fR r := by
                rw [← Finset.sum_fiberwise_of_maps_to (s := Spq) (t := Sr) (g := fun w => w.2.2.1)
                  (fun w hw => Finset.mem_image.mpr ⟨w, hw, rfl⟩)]
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun w hw => by
                  rw [(Finset.mem_filter.mp hw).2]
              rw [hgrpR]
              have hcov_r : ∀ r ∈ Sr, ∃ civ ∈ cIvs, natPowX X civ.1 < r ∧ r ≤ natPowX X civ.2 := by
                intro r hr
                rcases Finset.mem_image.mp hr with ⟨w, hw, rfl⟩
                rcases Finset.mem_filter.mp hw with ⟨hwg, rfl, rfl⟩
                have hwS := (Finset.mem_filter.mp (Finset.mem_filter.mp hwg).1).1
                have hi := hS w hwS
                have hr_lo : natPowX X clo < w.2.2.1 := hi.2.2.2.2.2.2.1
                have hr_b1 : w.2.2.1 ≤ natPowX X b1 := le_trans hi.2.2.2.2.2.2.2.1.le (mem_primeIoc.mp hq).2.1
                have hr_rem : w.2.2.1 ≤ natPowX X (DropCert.C - a0 - b0 - 2 * DropCert.GAP) := by
                  by_contra hgt
                  have hr_gt : (X : ℝ) ^ (((DropCert.C - a0 - b0 - 2 * DropCert.GAP : ℕ) : ℝ) / (DropCert.C : ℝ)) < (w.2.2.1 : ℝ) :=
                    rpow_lt_of_natPowX_lt (by omega)
                  have hs_gt : (X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) < (w.2.2.2 : ℝ) :=
                    rpow_lt_of_natPowX_lt hi.2.2.2.2.2.2.2.2.1
                  have hm := mul_lt_mul'' (mul_lt_mul'' (mul_lt_mul'' hpq0 hr_gt (by positivity) (by positivity))
                    hs_gt (by positivity) (by positivity)) hs_gt (by positivity) (by positivity)
                  rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
                  have hexp : (1 : ℝ) ≤ ((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                      ((DropCert.C - a0 - b0 - 2 * DropCert.GAP : ℕ) : ℝ) / (DropCert.C : ℝ) +
                      (DropCert.GAP : ℝ) / (DropCert.C : ℝ) + (DropCert.GAP : ℝ) / (DropCert.C : ℝ) := by
                    have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
                    rw [← add_div, ← add_div, ← add_div, one_le_div hC_pos]
                    have hnat : DropCert.C ≤ (a0 + b0) + (DropCert.C - a0 - b0 - 2 * DropCert.GAP) +
                        DropCert.GAP + DropCert.GAP := by omega
                    have hr' : (DropCert.C : ℝ) ≤ (((a0 + b0) + (DropCert.C - a0 - b0 - 2 * DropCert.GAP) +
                        DropCert.GAP + DropCert.GAP : ℕ) : ℝ) := Nat.cast_le.mpr hnat
                    simp only [Nat.cast_add] at hr' ⊢; linarith
                  have hX_le : (X : ℝ) ≤ (X : ℝ) ^ (((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                      ((DropCert.C - a0 - b0 - 2 * DropCert.GAP : ℕ) : ℝ) / (DropCert.C : ℝ) +
                      (DropCert.GAP : ℝ) / (DropCert.C : ℝ) + (DropCert.GAP : ℝ) / (DropCert.C : ℝ)) := by
                    conv_lhs => rw [← Real.rpow_one (X : ℝ)]
                    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp
                  have hlt_r : ((w.1 * w.2.1 : ℕ) : ℝ) * (w.2.2.1 : ℝ) * (w.2.2.2 : ℝ) * (w.2.2.2 : ℝ) < (X : ℝ) := by
                    push_cast; exact_mod_cast hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  linarith
                have hr_hi : w.2.2.1 ≤ natPowX X chi := by
                  dsimp [chi]; by_cases h1 : b1 ≤ DropCert.C - a0 - b0 - 2 * DropCert.GAP
                  · rw [Nat.min_eq_left h1]; exact hr_b1
                  · rw [Nat.min_eq_right (by omega)]; exact hr_rem
                refine subIvs_natPowX_cover hX1 ⟨(clo, chi), List.mem_cons_self, hr_lo, hr_hi⟩ ?_
                intro e he hlt_e
                simp only [cExcls, List.mem_append] at he
                have hno4 := hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hneh := hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                rcases he with (ha | hb) | hab
                · exact not_mem_exclPair_of_not_inTypeII hX hpb.1.le hpb.2
                    hno4.2.1 hneh.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.1 e ha hlt_e
                · exact not_mem_exclPair_of_not_inTypeII hX hqb.1.le hqb.2
                    hno4.2.2.2.1 hneh.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e hb hlt_e
                · exact not_mem_exclPair_of_not_inTypeII hX hpq0.le hpq1
                    hno4.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e hab hlt_e
              have hciv_bds := subIvs_bounds (lo_min := clo) (hi_max := chi)
                (ivs := [(clo, chi)]) (es := cExcls) (fun iv hiv => by
                  simp only [List.mem_singleton] at hiv; subst hiv; exact ⟨le_refl _, le_refl _⟩)
              -- Bound each `civ ∈ cIvs` by partitioning into `nC` subintervals `(c0, c1]`
              have hciv_step : ∀ civ ∈ cIvs,
                  ∑ r ∈ Sr.filter (fun r => natPowX X civ.1 < r ∧ r ≤ natPowX X civ.2), fR r ≤
                    (1 + η) ^ 3 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                      (∑ ic ∈ Finset.range nC,
                        let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                        let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                        let dlo := DropCert.GAP
                        let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                        if c0 < c1 ∧ dlo < dhi then
                          ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) *
                          ((DropCert.sumList (fun div_ =>
                            DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))
                            (DropCert.subIvs [(dlo, dhi)]
                              (DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                               DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                               DropCert.exclPair (b0 + c0) (b1 + c1) ++
                               DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1))) : ℝ) / (DropCert.V : ℝ))
                        else 0) := by
                intro civ hciv
                have hcb := hciv_bds civ hciv
                by_cases hciv_lt : civ.1 < civ.2
                · have hsub_civ : Sr.filter (fun r => natPowX X civ.1 < r ∧ r ≤ natPowX X civ.2) ⊆
                      primeIoc (natPowX X civ.1) (natPowX X civ.2) := by
                    intro r hr
                    rcases Finset.mem_filter.mp hr with ⟨hrS, hlo, hhi⟩
                    rcases Finset.mem_image.mp hrS with ⟨w, hw, rfl⟩
                    have hwS := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1
                    exact mem_primeIoc.mpr ⟨hlo, hhi, (hS w hwS).2.2.1⟩
                  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fR) hsub_civ fun r _ _ => by
                    dsimp only [fR]
                    exact Finset.sum_nonneg fun w _ => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
                  have hpartC := sum_primeIoc_partition (X := X) (n := nC) (pt := DropCert.gridPt civ.1 civ.2 nC)
                    (fun i _ => gridPt_mono hciv_lt.le (Nat.le_succ i)) fR (fun r => Finset.sum_nonneg fun w _ =>
                      siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _)
                  rw [gridPt_zero hnC, gridPt_self] at hpartC
                  have hc_step : ∀ ic ∈ Finset.range nC,
                      ∑ r ∈ primeIoc (natPowX X (DropCert.gridPt civ.1 civ.2 nC ic))
                          (natPowX X (DropCert.gridPt civ.1 civ.2 nC (ic + 1))), fR r ≤
                        (1 + η) ^ 3 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                          (let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                           let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                           let dlo := DropCert.GAP
                           let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                           if c0 < c1 ∧ dlo < dhi then
                             ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) *
                             ((DropCert.sumList (fun div_ =>
                               DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))
                               (DropCert.subIvs [(dlo, dhi)]
                                 (DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                                  DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                                  DropCert.exclPair (b0 + c0) (b1 + c1) ++
                                  DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1))) : ℝ) / (DropCert.V : ℝ))
                           else 0) := by
                    intro ic _
                    let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                    let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                    let dlo := DropCert.GAP
                    let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                    have hc0_gap : DropCert.GAP ≤ c0 := le_trans hcb.1 (gridPt_ge_lo hciv_lt.le)
                    have hc1_C : c1 ≤ DropCert.C := le_trans (gridPt_le_hi hciv_lt.le)
                      (le_trans hcb.2 (le_trans (min_le_left _ _) hb1_C))
                    by_cases hcondC : c0 < c1 ∧ dlo < dhi
                    · have hif_c : (let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                           let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                           let dlo := DropCert.GAP
                           let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                           if c0 < c1 ∧ dlo < dhi then
                             ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) *
                             ((DropCert.sumList (fun div_ =>
                               DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))
                               (DropCert.subIvs [(dlo, dhi)]
                                 (DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                                  DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                                  DropCert.exclPair (b0 + c0) (b1 + c1) ++
                                  DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1))) : ℝ) / (DropCert.V : ℝ))
                           else 0) =
                          ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) *
                          ((DropCert.sumList (fun div_ =>
                            DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))
                            (DropCert.subIvs [(dlo, dhi)]
                              (DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                               DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                               DropCert.exclPair (b0 + c0) (b1 + c1) ++
                               DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1))) : ℝ) / (DropCert.V : ℝ)) := if_pos hcondC
                      rw [hif_c]
                      let dExcls :=
                        DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                        DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                        DropCert.exclPair (b0 + c0) (b1 + c1) ++ DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                      let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                      let B_s : ℕ := DropCert.sumList (fun div_ =>
                        DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2)) dIvs
                      -- Inner `s`-bound for fixed `r ∈ primeIoc c0 c1`
                      have hinner_s : ∀ r ∈ primeIoc (natPowX X c0) (natPowX X c1),
                          fR r ≤ (1 + η) ^ 2 * ((X : ℝ) / (((p * q * r : ℕ) : ℝ) * Real.log (X : ℝ))) *
                            ((B_s : ℝ) / (DropCert.V : ℝ)) := by
                        intro r hr
                        have hrb := mem_primeIoc_natPowX_bounds hr
                        have hpr0 : (X : ℝ) ^ (((a0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((p * r : ℕ) : ℝ) := by
                          have hm := mul_lt_mul'' hpb.1 hrb.1 (by positivity) (by positivity)
                          rw [← Real.rpow_add hX_pos] at hm
                          have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
                              ((a0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                          rw [heq] at hm; exact_mod_cast hm
                        have hpr1 : ((p * r : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
                          have hm := mul_le_mul hpb.2 hrb.2 (by positivity) (by positivity)
                          rw [← Real.rpow_add hX_pos] at hm
                          have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
                              ((a1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                          rw [heq] at hm; exact_mod_cast hm
                        have hqr0 : (X : ℝ) ^ (((b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((q * r : ℕ) : ℝ) := by
                          have hm := mul_lt_mul'' hqb.1 hrb.1 (by positivity) (by positivity)
                          rw [← Real.rpow_add hX_pos] at hm
                          have heq : (b0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
                              ((b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                          rw [heq] at hm; exact_mod_cast hm
                        have hqr1 : ((q * r : ℕ) : ℝ) ≤ (X : ℝ) ^ (((b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
                          have hm := mul_le_mul hqb.2 hrb.2 (by positivity) (by positivity)
                          rw [← Real.rpow_add hX_pos] at hm
                          have heq : (b1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
                              ((b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                          rw [heq] at hm; exact_mod_cast hm
                        have hpqr0 : (X : ℝ) ^ (((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((p * q * r : ℕ) : ℝ) := by
                          have hm := mul_lt_mul'' hpq0 hrb.1 (by positivity) (by positivity)
                          rw [← Real.rpow_add hX_pos] at hm
                          have heq : ((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
                              ((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                          rw [heq] at hm; exact_mod_cast hm
                        have hpqr1 : ((p * q * r : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
                          have hm := mul_le_mul hpq1 hrb.2 (by positivity) (by positivity)
                          rw [← Real.rpow_add hX_pos] at hm
                          have heq : ((a1 + b1 : ℕ) : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
                              ((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                          rw [heq] at hm; exact_mod_cast hm
                        let Ss := (Spq.filter (fun w => w.2.2.1 = r)).image (fun w => w.2.2.2)
                        have hbij_s : fR r = ∑ s ∈ Ss, siftSum oneWeight X (p * q * r * s) s := by
                          dsimp [fR]; symm; rw [Finset.sum_image]
                          · intro a ha b hb hab
                            rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
                            rcases Finset.mem_filter.mp ha with ⟨hapq, ha3⟩
                            rcases Finset.mem_filter.mp hb with ⟨hbpq, hb3⟩
                            have ha12 := (Finset.mem_filter.mp hapq).2
                            have hb12 := (Finset.mem_filter.mp hbpq).2
                            dsimp only at ha12 hb12 ha3 hb3 hab
                            exact Prod.ext (ha12.1.trans hb12.1.symm)
                              (Prod.ext (ha12.2.trans hb12.2.symm) (Prod.ext (ha3.trans hb3.symm) hab))
                        rw [hbij_s]
                        have hcov_s : ∀ s ∈ Ss, ∃ div_ ∈ dIvs, natPowX X div_.1 < s ∧ s ≤ natPowX X div_.2 := by
                          intro s hs
                          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
                          rcases Finset.mem_filter.mp hw with ⟨hwpq, rfl⟩
                          rcases Finset.mem_filter.mp hwpq with ⟨hwg, rfl, rfl⟩
                          have hwS := (Finset.mem_filter.mp (Finset.mem_filter.mp hwg).1).1
                          have hi := hS w hwS
                          have hs_lo : natPowX X dlo < w.2.2.2 := hi.2.2.2.2.2.2.2.2.1
                          have hs_c1 : w.2.2.2 ≤ natPowX X c1 :=
                            le_trans hi.2.2.2.2.2.2.2.2.2.1.le (mem_primeIoc.mp hr).2.1
                          have hs_half : w.2.2.2 ≤ natPowX X ((DropCert.C - a0 - b0 - c0 + 1) / 2) := by
                            by_contra hgt
                            have hs_gt : (X : ℝ) ^ ((((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) < (w.2.2.2 : ℝ) :=
                              rpow_lt_of_natPowX_lt (by omega)
                            have hm := mul_lt_mul'' (mul_lt_mul'' hpqr0 hs_gt (by positivity) (by positivity))
                              hs_gt (by positivity) (by positivity)
                            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
                            have hexp : (1 : ℝ) ≤ ((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                                (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                                (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) := by
                              have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
                              rw [← add_div, ← add_div, one_le_div hC_pos]
                              have hnat : DropCert.C ≤ (a0 + b0 + c0) + (DropCert.C - a0 - b0 - c0 + 1) / 2 +
                                  (DropCert.C - a0 - b0 - c0 + 1) / 2 := by omega
                              have hr' : (DropCert.C : ℝ) ≤ (((a0 + b0 + c0) + (DropCert.C - a0 - b0 - c0 + 1) / 2 +
                                  (DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
                              simp only [Nat.cast_add] at hr' ⊢; linarith
                            have hX_le : (X : ℝ) ≤ (X : ℝ) ^ (((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                                (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                                (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
                              conv_lhs => rw [← Real.rpow_one (X : ℝ)]
                              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp
                            have hlt_r : ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) * (w.2.2.2 : ℝ) * (w.2.2.2 : ℝ) < (X : ℝ) := by
                              push_cast; exact_mod_cast hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            linarith
                          have hs_hi : w.2.2.2 ≤ natPowX X dhi := by
                            dsimp [dhi]; by_cases h1 : c1 ≤ (DropCert.C - a0 - b0 - c0 + 1) / 2
                            · rw [Nat.min_eq_left h1]; exact hs_c1
                            · rw [Nat.min_eq_right (by omega)]; exact hs_half
                          refine subIvs_natPowX_cover hX1 ⟨(dlo, dhi), List.mem_cons_self, hs_lo, hs_hi⟩ ?_
                          intro e he hlt_e
                          simp only [dExcls, List.mem_append] at he
                          have hno4 := hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          have hneh := hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                          rcases he with (((((ha | hb) | hc) | hab) | hac) | hbc) | habc
                          · exact not_mem_exclPair_of_not_inTypeII hX hpb.1.le hpb.2
                              hno4.2.2.1 hneh.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e ha hlt_e
                          · exact not_mem_exclPair_of_not_inTypeII hX hqb.1.le hqb.2
                              hno4.2.2.2.2.1 hneh.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e hb hlt_e
                          · exact not_mem_exclPair_of_not_inTypeII hX hrb.1.le hrb.2
                              hno4.2.2.2.2.2.1 hneh.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e hc hlt_e
                          · exact not_mem_exclPair_of_not_inTypeII hX hpq0.le hpq1
                              hno4.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e hab hlt_e
                          · exact not_mem_exclPair_of_not_inTypeII hX hpr0.le hpr1
                              hno4.2.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e hac hlt_e
                          · exact not_mem_exclPair_of_not_inTypeII hX hqr0.le hqr1
                              hno4.2.2.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e hbc hlt_e
                          · exact not_mem_exclPair_of_not_inTypeII hX hpqr0.le hpqr1
                              hno4.2.2.2.2.2.2.2.2.2.2 hneh.2.2.2.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 e habc hlt_e
                        have hdiv_bds := subIvs_bounds (lo_min := dlo) (hi_max := dhi)
                          (ivs := [(dlo, dhi)]) (es := dExcls) (fun iv hiv => by
                            simp only [List.mem_singleton] at hiv; subst hiv; exact ⟨le_refl _, le_refl _⟩)
                        have hstep_div : ∀ div_ ∈ dIvs,
                            ∑ s ∈ Ss.filter (fun s => natPowX X div_.1 < s ∧ s ≤ natPowX X div_.2),
                                siftSum oneWeight X (p * q * r * s) s ≤
                              (1 + η) ^ 2 * ((X : ℝ) / (((p * q * r : ℕ) : ℝ) * Real.log (X : ℝ))) *
                                ((DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2) : ℝ) /
                                  (DropCert.V : ℝ)) := by
                          intro div_ hdiv
                          have hdb := hdiv_bds div_ hdiv
                          by_cases hdiv_lt : div_.1 < div_.2
                          · have hsub_s : Ss.filter (fun s => natPowX X div_.1 < s ∧ s ≤ natPowX X div_.2) ⊆
                                (primeIoc (natPowX X div_.1) (natPowX X div_.2)).filter (fun s => (p * q * r) * s * s < X) := by
                              intro s hs
                              rcases Finset.mem_filter.mp hs with ⟨hsS, hlo, hhi⟩
                              rcases Finset.mem_image.mp hsS with ⟨w, hw, rfl⟩
                              rcases Finset.mem_filter.mp hw with ⟨hwpq, rfl⟩
                              rcases Finset.mem_filter.mp hwpq with ⟨hwg, rfl, rfl⟩
                              have hwS := (Finset.mem_filter.mp (Finset.mem_filter.mp hwg).1).1
                              have hi := hS w hwS
                              exact Finset.mem_filter.mpr ⟨mem_primeIoc.mpr ⟨hlo, hhi, hi.2.2.2.1⟩,
                                hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
                            exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun s _ _ =>
                              siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _)
                              (env.hlastFac (p * q * r) (a0 + b0 + c0) (a1 + b1 + c1) div_.1 div_.2
                                hdb.1 hdiv_lt (le_trans hdb.2 (le_trans (min_le_left _ _) hc1_C)) hpqr0 hpqr1)
                          · have hemp : Ss.filter (fun s => natPowX X div_.1 < s ∧ s ≤ natPowX X div_.2) = ∅ := by
                              ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                              rintro ⟨_, h1, h2⟩
                              have := natPowX_mono hX1 (by omega : div_.2 ≤ div_.1); omega
                            rw [hemp, Finset.sum_empty]; have := env.hη; positivity
                        have hsum_div := sum_le_sumList_natPowX_cover (X := X) (S := Ss)
                          (f := fun s => siftSum oneWeight X (p * q * r * s) s)
                          (fun s => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _)
                          hcov_s hstep_div (fun _ _ => by have := env.hη; positivity)
                        have hcast_div : (dIvs.map (fun div_ =>
                            (1 + η) ^ 2 * ((X : ℝ) / (((p * q * r : ℕ) : ℝ) * Real.log (X : ℝ))) *
                              ((DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2) : ℝ) /
                                (DropCert.V : ℝ)))).sum =
                            (1 + η) ^ 2 * ((X : ℝ) / (((p * q * r : ℕ) : ℝ) * Real.log (X : ℝ))) *
                              ((B_s : ℝ) / (DropCert.V : ℝ)) := by
                          have hgen : ∀ (l : List (ℕ × ℕ)) (c : ℝ) (g : ℕ × ℕ → ℕ),
                              (l.map (fun iv => c * ((g iv : ℝ) / (DropCert.V : ℝ)))).sum =
                                c * ((DropCert.sumList g l : ℝ) / (DropCert.V : ℝ)) := by
                            intro l c g
                            induction l with
                            | nil => simp [DropCert.sumList]
                            | cons hd tl ih =>
                              simp only [List.map_cons, List.sum_cons, DropCert.sumList, Nat.cast_add]
                              rw [ih]; ring
                          exact hgen dIvs _ _
                        linarith
                      -- Peel `r ∈ primeIoc c0 c1` using `env.hprime_inv`
                      have hr_sum : ∑ r ∈ primeIoc (natPowX X c0) (natPowX X c1), fR r ≤
                          ((1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) * ((B_s : ℝ) / (DropCert.V : ℝ))) *
                            ∑ r ∈ primeIoc (natPowX X c0) (natPowX X c1), (1 : ℝ) / (r : ℝ) := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_le_sum fun r hr => ?_
                        have h := hinner_s r hr
                        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_primeIoc.mp hr).2.2.pos
                        have hpq_pos : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by
                          exact_mod_cast Nat.mul_pos (mem_primeIoc.mp hp).2.2.pos (mem_primeIoc.mp hq).2.2.pos
                        have heq : (1 + η) ^ 2 * ((X : ℝ) / (((p * q * r : ℕ) : ℝ) * Real.log (X : ℝ))) *
                              ((B_s : ℝ) / (DropCert.V : ℝ)) =
                            ((1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) * ((B_s : ℝ) / (DropCert.V : ℝ))) *
                              ((1 : ℝ) / (r : ℝ)) := by push_cast; field_simp
                        linarith
                      have hr_inv := env.hprime_inv c0 c1 hc0_gap hcondC.1 hc1_C
                      have hr_mul := mul_le_mul_of_nonneg_left hr_inv
                        (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) * ((B_s : ℝ) / (DropCert.V : ℝ)))
                      have heq : ((1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) * ((B_s : ℝ) / (DropCert.V : ℝ))) *
                            ((1 + η) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) =
                          (1 + η) ^ 3 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                            (((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) * ((B_s : ℝ) / (DropCert.V : ℝ))) := by ring
                      linarith
                    · have hif_c : (let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                           let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                           let dlo := DropCert.GAP
                           let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                           if c0 < c1 ∧ dlo < dhi then
                             ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) *
                             ((DropCert.sumList (fun div_ =>
                               DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))
                               (DropCert.subIvs [(dlo, dhi)]
                                 (DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                                  DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                                  DropCert.exclPair (b0 + c0) (b1 + c1) ++
                                  DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1))) : ℝ) / (DropCert.V : ℝ))
                           else 0) = 0 := if_neg hcondC
                      rw [hif_c, mul_zero]
                      by_cases hclt : c0 < c1
                      · have hdle : dhi ≤ dlo := by omega
                        have hzero : ∀ r ∈ primeIoc (natPowX X c0) (natPowX X c1), fR r = 0 := by
                          intro r hr
                          dsimp [fR]
                          have hemp : Spq.filter (fun w => w.2.2.1 = r) = ∅ := by
                            ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                            rintro ⟨hwpq, rfl⟩
                            rcases Finset.mem_filter.mp hwpq with ⟨hwg, rfl, rfl⟩
                            have hwS := (Finset.mem_filter.mp (Finset.mem_filter.mp hwg).1).1
                            have hi := hS w hwS
                            have hs_gt : natPowX X dlo < w.2.2.2 := hi.2.2.2.2.2.2.2.2.1
                            have hs_c1 : w.2.2.2 ≤ natPowX X c1 :=
                              le_trans hi.2.2.2.2.2.2.2.2.2.1.le (mem_primeIoc.mp hr).2.1
                            have hrb := mem_primeIoc_natPowX_bounds hr
                            have hpqr0 : (X : ℝ) ^ (((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) := by
                              have hm := mul_lt_mul'' hpq0 hrb.1 (by positivity) (by positivity)
                              rw [← Real.rpow_add hX_pos] at hm
                              have heq : ((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
                                  ((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                              rw [heq] at hm; exact_mod_cast hm
                            have hs_half : w.2.2.2 ≤ natPowX X ((DropCert.C - a0 - b0 - c0 + 1) / 2) := by
                              by_contra hgt
                              have hs_gt' : (X : ℝ) ^ ((((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) < (w.2.2.2 : ℝ) :=
                                rpow_lt_of_natPowX_lt (by omega)
                              have hm := mul_lt_mul'' (mul_lt_mul'' hpqr0 hs_gt' (by positivity) (by positivity))
                                hs_gt' (by positivity) (by positivity)
                              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
                              have hexp : (1 : ℝ) ≤ ((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                                  (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                                  (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) := by
                                have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
                                rw [← add_div, ← add_div, one_le_div hC_pos]
                                have hnat : DropCert.C ≤ (a0 + b0 + c0) + (DropCert.C - a0 - b0 - c0 + 1) / 2 +
                                    (DropCert.C - a0 - b0 - c0 + 1) / 2 := by omega
                                have hr' : (DropCert.C : ℝ) ≤ (((a0 + b0 + c0) + (DropCert.C - a0 - b0 - c0 + 1) / 2 +
                                    (DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
                                simp only [Nat.cast_add] at hr' ⊢; linarith
                              have hX_le : (X : ℝ) ≤ (X : ℝ) ^ (((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                                  (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                                  (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
                                conv_lhs => rw [← Real.rpow_one (X : ℝ)]
                                exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp
                              have hlt_r : ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) * (w.2.2.2 : ℝ) * (w.2.2.2 : ℝ) < (X : ℝ) := by
                                push_cast; exact_mod_cast hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                              linarith
                            have hs_dhi : w.2.2.2 ≤ natPowX X dhi := by
                              dsimp [dhi]; by_cases h1 : c1 ≤ (DropCert.C - a0 - b0 - c0 + 1) / 2
                              · rw [Nat.min_eq_left h1]; exact hs_c1
                              · rw [Nat.min_eq_right (by omega)]; exact hs_half
                            have := natPowX_mono hX1 hdle; omega
                          rw [hemp, Finset.sum_empty]
                        rw [Finset.sum_eq_zero hzero]
                      · rw [primeIoc_empty_of_ge (natPowX_mono hX1 (by omega)), Finset.sum_empty]
                  have hcsum := Finset.sum_le_sum hc_step
                  rw [← Finset.mul_sum] at hcsum
                  linarith
                · have hemp : Sr.filter (fun r => natPowX X civ.1 < r ∧ r ≤ natPowX X civ.2) = ∅ := by
                    ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                    rintro ⟨_, h1, h2⟩
                    have := natPowX_mono hX1 (by omega : civ.2 ≤ civ.1); omega
                  rw [hemp, Finset.sum_empty]
                  have := env.hη
                  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ic _ => ?_)
                  dsimp only; split_ifs <;> positivity
              have hsum_civ := sum_le_sumList_natPowX_cover (X := X) (S := Sr) (f := fR)
                (fun r => Finset.sum_nonneg fun w _ => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _)
                hcov_r hciv_step (fun civ _ => by
                  have := env.hη
                  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ic _ => ?_)
                  dsimp only; split_ifs <;> positivity)
              have hmap_mul : ∀ (l : List (ℕ × ℕ)) (c : ℝ) (g : ℕ × ℕ → ℝ),
                  (l.map (fun civ => c * g civ)).sum = c * (l.map g).sum := by
                intro l c g
                induction l with
                | nil => simp
                | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
              rw [hmap_mul] at hsum_civ
              exact hsum_civ
            -- Now peel `p ∈ primeIoc a0 a1` and `q ∈ primeIoc b0 b1` using `env.hprime_inv`
            let innerR : ℝ := (cIvs.map (fun civ =>
              ∑ ic ∈ Finset.range nC,
                let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                let dlo := DropCert.GAP
                let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                if c0 < c1 ∧ dlo < dhi then
                  ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) *
                  ((DropCert.sumList (fun div_ =>
                    DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))
                    (DropCert.subIvs [(dlo, dhi)]
                      (DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                       DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                       DropCert.exclPair (b0 + c0) (b1 + c1) ++
                       DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1))) : ℝ) / (DropCert.V : ℝ))
                else 0)).sum
            have hinnerR_nn : 0 ≤ innerR := by
              refine List.sum_nonneg fun x hx => ?_
              rcases List.mem_map.mp hx with ⟨civ, _, rfl⟩
              refine Finset.sum_nonneg fun ic _ => ?_
              dsimp only; split_ifs <;> positivity
            have hpeel_pq : ∑ q ∈ primeIoc (natPowX X b0) (natPowX X b1), fQ q ≤
                (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
                  (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
                   ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) * innerR) := by
              have hq_bd : ∀ q ∈ primeIoc (natPowX X b0) (natPowX X b1),
                  fQ q ≤ (1 + η) ^ 4 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) *
                    (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * innerR) := by
                intro q hq
                have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeIoc.mp hq).2.2.pos
                have hgrpP_q : fQ q = ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
                    ∑ w ∈ S_qgt.filter (fun w => w.1 = p ∧ w.2.1 = q),
                      siftSum oneWeight X (p * q * w.2.2.1 * w.2.2.2) w.2.2.2 := by
                  dsimp [fQ]
                  rw [← Finset.sum_fiberwise_of_maps_to (fun w hw =>
                    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).2)]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  have hfeq : (S_qgt.filter (fun w => w.2.1 = q)).filter (fun w => w.1 = p) =
                      S_qgt.filter (fun w => w.1 = p ∧ w.2.1 = q) := by
                    ext w; simp only [Finset.mem_filter]; tauto
                  rw [hfeq]
                  refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2.1]
                rw [hgrpP_q]
                have hs1 : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
                      ∑ w ∈ S_qgt.filter (fun w => w.1 = p ∧ w.2.1 = q),
                        siftSum oneWeight X (p * q * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
                    ((1 + η) ^ 3 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) * innerR) *
                      ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), (1 : ℝ) / (p : ℝ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun p hp => ?_
                  have h := hinner_pq p hp q hq
                  have heq : (1 + η) ^ 3 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) * innerR =
                      ((1 + η) ^ 3 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) * innerR) *
                        ((1 : ℝ) / (p : ℝ)) := by push_cast; field_simp
                  linarith
                have hp_inv := env.hprime_inv a0 a1 (le_trans haLo_gap ha0_ge) ha_lt (le_trans ha1_le haHi_C)
                have hs2 := mul_le_mul_of_nonneg_left hp_inv
                  (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 3 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) * innerR)
                have heq : ((1 + η) ^ 3 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) * innerR) *
                      ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) =
                    (1 + η) ^ 4 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) *
                      (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * innerR) := by ring
                linarith
              have hs3 : ∑ q ∈ primeIoc (natPowX X b0) (natPowX X b1), fQ q ≤
                  ((1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) *
                    (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * innerR)) *
                    ∑ q ∈ primeIoc (natPowX X b0) (natPowX X b1), (1 : ℝ) / (q : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun q hq => ?_
                have h := hq_bd q hq
                have heq : (1 + η) ^ 4 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) *
                      (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * innerR) =
                    ((1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) *
                      (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * innerR)) *
                      ((1 : ℝ) / (q : ℝ)) := by ring
                linarith
              have hq_inv := env.hprime_inv b0 b1 hb0_gap hcondB.1 hb1_C
              have hs4 := mul_le_mul_of_nonneg_left hq_inv
                (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) *
                  (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * innerR))
              have heq : ((1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) *
                    (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * innerR)) *
                    ((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) =
                  (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
                    (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
                     ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) * innerR) := by ring
              linarith
            -- Now bound `((la/V) * (lb/V)) * innerR ≤ (sumList ... B_c : ℝ) / V`
            have hbound_inner : ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
                ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) * innerR ≤
                ((DropCert.sumList (fun civ => ∑ ic ∈ Finset.range nC, B_c civ ic) cIvs : ℕ) : ℝ) / (DropCert.V : ℝ) := by
              have hlab := mulV_ge (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
              have h1 : ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
                  ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) * innerR ≤
                  ((lab : ℝ) / (DropCert.V : ℝ)) * innerR :=
                mul_le_mul_of_nonneg_right hlab hinnerR_nn
              -- Distribute `(lab / V)` into `cIvs.map`, then into `∑ ic`, then into `dIvs`
              have hdist : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) (g : ℕ × ℕ → ℕ),
                  (∀ civ ∈ l, ((lab : ℝ) / (DropCert.V : ℝ)) * f civ ≤ (g civ : ℝ) / (DropCert.V : ℝ)) →
                  ((lab : ℝ) / (DropCert.V : ℝ)) * (l.map f).sum ≤ (DropCert.sumList g l : ℝ) / (DropCert.V : ℝ) := by
                intro l f g hfg
                induction l with
                | nil => simp [DropCert.sumList]
                | cons hd tl ih =>
                  simp only [List.map_cons, List.sum_cons, DropCert.sumList, Nat.cast_add, add_div, mul_add]
                  exact add_le_add (hfg hd List.mem_cons_self)
                    (ih fun civ hciv => hfg civ (List.mem_cons_of_mem _ hciv))
              refine le_trans h1 (hdist cIvs _ _ fun civ _ => ?_)
              rw [Finset.mul_sum, Nat.cast_sum, Finset.sum_div]
              refine Finset.sum_le_sum fun ic _ => ?_
              dsimp only [B_c]
              let c0 := DropCert.gridPt civ.1 civ.2 nC ic
              let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
              let dlo := DropCert.GAP
              let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
              by_cases hcondC : c0 < c1 ∧ dlo < dhi
              · have hcondC' : DropCert.gridPt civ.1 civ.2 nC ic < DropCert.gridPt civ.1 civ.2 nC (ic + 1) ∧
                    DropCert.GAP < min (DropCert.gridPt civ.1 civ.2 nC (ic + 1))
                      ((DropCert.C - a0 - b0 - DropCert.gridPt civ.1 civ.2 nC ic + 1) / 2) := hcondC
                rw [if_pos hcondC', if_pos hcondC']
                let dExcls :=
                  DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                  DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                  DropCert.exclPair (b0 + c0) (b1 + c1) ++ DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                let B_s := DropCert.sumList (fun div_ =>
                  DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2)) dIvs
                have hlc := mulV_ge lab (DropCert.logUbN c0 c1)
                have hlcs := mulV_ge (DropCert.mulV lab (DropCert.logUbN c0 c1)) B_s
                have hsub := mulV_sumList_le (DropCert.mulV lab (DropCert.logUbN c0 c1))
                  (fun div_ => DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2)) dIvs
                have hstep1 : ((lab : ℝ) / (DropCert.V : ℝ)) *
                      (((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) * ((B_s : ℝ) / (DropCert.V : ℝ))) =
                    (((lab : ℝ) / (DropCert.V : ℝ)) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) *
                      ((B_s : ℝ) / (DropCert.V : ℝ)) := by ring
                rw [hstep1]
                exact le_trans (mul_le_mul_of_nonneg_right hlc (by positivity))
                  (le_trans hlcs (div_le_div_of_nonneg_right (by exact_mod_cast hsub) hV_pos.le))
              · have hcondC' : ¬ (DropCert.gridPt civ.1 civ.2 nC ic < DropCert.gridPt civ.1 civ.2 nC (ic + 1) ∧
                    DropCert.GAP < min (DropCert.gridPt civ.1 civ.2 nC (ic + 1))
                      ((DropCert.C - a0 - b0 - DropCert.gridPt civ.1 civ.2 nC ic + 1) / 2)) := hcondC
                rw [if_neg hcondC', if_neg hcondC']
                simp only [mul_zero, Nat.cast_zero, zero_div, le_refl]
            exact le_trans hpeel_pq (mul_le_mul_of_nonneg_left hbound_inner (by have := env.hη; positivity))
          · -- `¬ (b0 < b1 ∧ clo < chi)`
            have hif_b : (let b0 := DropCert.gridPt blo bhi nB ib
                   let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                   let clo := DropCert.GAP
                   let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
                   if b0 < b1 ∧ clo < chi then
                     let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                     let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
                       DropCert.exclPair (a0 + b0) (a1 + b1)
                     let cIvs := DropCert.subIvs [(clo, chi)] cExcls
                     DropCert.sumList (fun civ =>
                       ∑ ic ∈ Finset.range nC,
                         let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                         let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                         let dlo := DropCert.GAP
                         let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                         if c0 < c1 ∧ dlo < dhi then
                           let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                           let dExcls :=
                             DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                             DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                             DropCert.exclPair (b0 + c0) (b1 + c1) ++
                             DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                           let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                           DropCert.sumList (fun div_ =>
                             DropCert.mulV labc
                               (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
                         else 0) cIvs
                   else 0) = 0 := if_neg hcondB
            rw [hif_b, Nat.cast_zero, zero_div, mul_zero]
            by_cases hblt : b0 < b1
            · have hcle : chi ≤ clo := by omega
              have hzero : ∀ q ∈ primeIoc (natPowX X b0) (natPowX X b1), fQ q = 0 := by
                intro q hq
                dsimp [fQ]
                have hemp : S_qgt.filter (fun w => w.2.1 = q) = ∅ := by
                  ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                  rintro ⟨hwg, rfl⟩
                  rcases Finset.mem_filter.mp hwg with ⟨hwc, _⟩
                  rcases Finset.mem_filter.mp hwc with ⟨hwS, hpa⟩
                  have hi := hS w hwS
                  have hpb := mem_primeIoc_natPowX_bounds hpa
                  have hqb := mem_primeIoc_natPowX_bounds hq
                  have hr_gt : natPowX X clo < w.2.2.1 := hi.2.2.2.2.2.2.1
                  have hr_b1 : w.2.2.1 ≤ natPowX X b1 := le_trans hi.2.2.2.2.2.2.2.1.le (mem_primeIoc.mp hq).2.1
                  have hr_rem : w.2.2.1 ≤ natPowX X (DropCert.C - a0 - b0 - 2 * DropCert.GAP) := by
                    by_contra hgt
                    have hr_gt' : (X : ℝ) ^ (((DropCert.C - a0 - b0 - 2 * DropCert.GAP : ℕ) : ℝ) / (DropCert.C : ℝ)) < (w.2.2.1 : ℝ) :=
                      rpow_lt_of_natPowX_lt (by omega)
                    have hs_gt' : (X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) < (w.2.2.2 : ℝ) :=
                      rpow_lt_of_natPowX_lt hi.2.2.2.2.2.2.2.2.1
                    have hm := mul_lt_mul'' (mul_lt_mul'' (mul_lt_mul'' (mul_lt_mul'' hpb.1 hqb.1 (by positivity) (by positivity))
                      hr_gt' (by positivity) (by positivity)) hs_gt' (by positivity) (by positivity)) hs_gt' (by positivity) (by positivity)
                    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
                    have hexp : (1 : ℝ) ≤ (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) +
                        ((DropCert.C - a0 - b0 - 2 * DropCert.GAP : ℕ) : ℝ) / (DropCert.C : ℝ) +
                        (DropCert.GAP : ℝ) / (DropCert.C : ℝ) + (DropCert.GAP : ℝ) / (DropCert.C : ℝ) := by
                      have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
                      rw [← add_div, ← add_div, ← add_div, ← add_div, one_le_div hC_pos]
                      have hnat : DropCert.C ≤ a0 + b0 + (DropCert.C - a0 - b0 - 2 * DropCert.GAP) +
                          DropCert.GAP + DropCert.GAP := by omega
                      have hr' : (DropCert.C : ℝ) ≤ ((a0 + b0 + (DropCert.C - a0 - b0 - 2 * DropCert.GAP) +
                          DropCert.GAP + DropCert.GAP : ℕ) : ℝ) := by exact_mod_cast hnat
                      push_cast at hr'; linarith
                    have hX_le : (X : ℝ) ≤ (X : ℝ) ^ ((a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) +
                        ((DropCert.C - a0 - b0 - 2 * DropCert.GAP : ℕ) : ℝ) / (DropCert.C : ℝ) +
                        (DropCert.GAP : ℝ) / (DropCert.C : ℝ) + (DropCert.GAP : ℝ) / (DropCert.C : ℝ)) := by
                      conv_lhs => rw [← Real.rpow_one (X : ℝ)]
                      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp
                    have hlt_r : (w.1 : ℝ) * (w.2.1 : ℝ) * (w.2.2.1 : ℝ) * (w.2.2.2 : ℝ) * (w.2.2.2 : ℝ) < (X : ℝ) := by
                      exact_mod_cast hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    linarith
                  have hr_chi : w.2.2.1 ≤ natPowX X chi := by
                    dsimp [chi]; by_cases h1 : b1 ≤ DropCert.C - a0 - b0 - 2 * DropCert.GAP
                    · rw [Nat.min_eq_left h1]; exact hr_b1
                    · rw [Nat.min_eq_right (by omega)]; exact hr_rem
                  have := natPowX_mono hX1 hcle; omega
                rw [hemp, Finset.sum_empty]
              rw [Finset.sum_eq_zero hzero]
            · rw [primeIoc_empty_of_ge (natPowX_mono hX1 (by omega)), Finset.sum_empty]
        have hqsum := Finset.sum_le_sum hqcell
        rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum] at hqsum
        exact le_trans hsplit_q (add_le_add (le_trans (by rw [hgrpQ]; exact hpartQ) hqsum) htail_q)
      · have hif_a : (let a0 := DropCert.gridPt aLo aHi nA ia
             let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
             let blo := max DropCert.GAP (DropCert.TH2 - a1)
             let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.Z6 - a0 + 1) / 2))
             if blo < bhi then
               let la := DropCert.logUbN a0 a1
               ∑ ib ∈ Finset.range nB,
                 let b0 := DropCert.gridPt blo bhi nB ib
                 let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                 let clo := DropCert.GAP
                 let chi := min b1 (DropCert.C - a0 - b0 - 2 * DropCert.GAP)
                 if b0 < b1 ∧ clo < chi then
                   let lab := DropCert.mulV la (DropCert.logUbN b0 b1)
                   let cExcls := DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++
                     DropCert.exclPair (a0 + b0) (a1 + b1)
                   let cIvs := DropCert.subIvs [(clo, chi)] cExcls
                   DropCert.sumList (fun civ =>
                     ∑ ic ∈ Finset.range nC,
                       let c0 := DropCert.gridPt civ.1 civ.2 nC ic
                       let c1 := DropCert.gridPt civ.1 civ.2 nC (ic + 1)
                       let dlo := DropCert.GAP
                       let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
                       if c0 < c1 ∧ dlo < dhi then
                         let labc := DropCert.mulV lab (DropCert.logUbN c0 c1)
                         let dExcls :=
                           DropCert.exclPair a0 a1 ++ DropCert.exclPair b0 b1 ++ DropCert.exclPair c0 c1 ++
                           DropCert.exclPair (a0 + b0) (a1 + b1) ++ DropCert.exclPair (a0 + c0) (a1 + c1) ++
                           DropCert.exclPair (b0 + c0) (b1 + c1) ++
                           DropCert.exclPair (a0 + b0 + c0) (a1 + b1 + c1)
                         let dIvs := DropCert.subIvs [(dlo, dhi)] dExcls
                         DropCert.sumList (fun div_ =>
                           DropCert.mulV labc
                             (DropCert.lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
                       else 0) cIvs
                 else 0
             else 0) = 0 := if_neg hb_lt
        rw [hif_a, Nat.cast_zero, zero_div, mul_zero, zero_add]
        have hemp : S_qgt = ∅ := by
          ext w; simp only [S_qgt, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hwc, hqgt⟩
          have hqb := hq_bds w (Finset.mem_filter.mp hwc).1 (Finset.mem_filter.mp hwc).2
          have := natPowX_mono hX1 (by omega : bhi ≤ blo); omega
        rw [hemp, Finset.sum_empty, zero_add] at hsplit_q
        exact le_trans hsplit_q htail_q
    · rw [primeIoc_empty_of_ge (natPowX_mono hX1 (by omega)), Finset.sum_empty]
      have := env.hη; positivity
  have hsumP := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum] at hsumP
  exact le_trans hpartP hsumP

end Regions5And9

end Maynard2019PrimesMissingDecimalDigit
