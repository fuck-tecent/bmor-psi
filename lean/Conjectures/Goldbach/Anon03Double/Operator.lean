import Conjectures.Goldbach.Anon03Double.Bijection

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaTypicalLiouvilleCancellation.
The determinant here is b(mn+h) minus a(rs+h). We identify the positive
energy with the plus-sign operator in MoebiusShiftedPrimesLargeShift.
-/

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace ADouble.Min

/-- Exact operator quadratic form identity with NO roughness on `β` (using `b.Coprime s ∧ a.Coprime n`
and `Unord (a * b * n * s)`). -/
lemma qk8_chowla (l : GoldbachMod8b.Mod8bDynCfg) {Z : ℕ}
    (hpool_le : ∀ i : Fin l.k, ∀ p ∈ l.P.pool i, p ≤ Z)
    (h5Y : 5 * l.Y < (Z : ℝ))
    (hα : ∀ m ∈ Ioc l.M (2 * l.M), l.α m ≠ 0 → m.Coprime l.h ∧ ∀ p ∈ m.primeFactors, Z < p)
    (hβ : ∀ n ∈ Ioc l.N (2 * l.N), l.β n ≠ 0 → n.Coprime l.h) :
    let Unord := fun (W : ℕ) => (i : Fin l.k) → { S : Finset ℕ // S ∈ ((l.P.pool i).filter (fun p => ¬ (p ∣ W))).powersetCard l.J_aux }
    let dOf := fun {W : ℕ} (S : Unord W) => ∏ i : Fin l.k, ∏ p ∈ (S i).1, p
    let cPad : ℝ := ((l.J_aux.factorial : ℝ) ^ l.k) * (l.V_tot ^ (-(l.J_aux : ℝ)))
    let cV2 : ℂ := ((l.V_tot ^ (-2 : ℝ) : ℝ) : ℂ)
    GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) / (l.D : ℂ) =
      cV2 * ∑ ta : (i : Fin l.k) → GoldbachQuasiRh.q01 l.P i, ∑ tb : (i : Fin l.k) → GoldbachQuasiRh.q01 l.P i,
        let a := ∏ i : Fin l.k, (ta i).1
        let b := ∏ i : Fin l.k, (tb i).1
        if a.Coprime b then
          ∑ m ∈ Ioc l.M (2 * l.M), ∑ n ∈ Ioc l.N (2 * l.N),
          ∑ r ∈ Ioc l.M (2 * l.M), ∑ s ∈ Ioc l.N (2 * l.N),
            if b.Coprime s ∧ a.Coprime n then
              (GoldbachVaughan.jv l.j a : ℂ) * (GoldbachVaughan.jv l.j b : ℂ) *
              l.α m * star (l.α r) * l.β n * star (l.β s) *
              GoldbachMod8b.q6u l.b l.h l.A0 l.L l.Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) *
              ((cPad * ∑ S : Unord (a * b * n * s),
                if l.D ≤ (dOf S : ℝ) ∧ (dOf S : ℝ) < 2 * l.D then (1 : ℝ) / (dOf S : ℝ) else 0 : ℝ) : ℂ)
            else 0
        else 0 := by
  intro Unord dOf cPad cV2
  have hYpos := l.Y_pos
  have hhpos : (0 : ℝ) < (l.h : ℝ) := Nat.cast_pos.mpr l.hh
  have hlhs : GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) / (l.D : ℂ) =
      ∑ st : l.PhysState × l.PhysState, (l.κ_J : ℂ) * star (l.fD st.1) * l.TD st.1 st.2 * l.fD st.2 * (l.κ_J : ℂ) / (l.D : ℂ) := by
    unfold GoldbachQuasiRh.q2c GoldbachQuasiRh.q0k
    rw [Finset.sum_div, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine sum_congr rfl fun t _ => by simp only [Complex.star_def]; ring
  rw [hlhs]
  have hrhs_eq :
      (cV2 * ∑ ta : (i : Fin l.k) → GoldbachQuasiRh.q01 l.P i, ∑ tb : (i : Fin l.k) → GoldbachQuasiRh.q01 l.P i,
        let a := ∏ i : Fin l.k, (ta i).1; let b := ∏ i : Fin l.k, (tb i).1
        if a.Coprime b then
          ∑ m ∈ Ioc l.M (2 * l.M), ∑ n ∈ Ioc l.N (2 * l.N), ∑ r ∈ Ioc l.M (2 * l.M), ∑ s ∈ Ioc l.N (2 * l.N),
            if b.Coprime s ∧ a.Coprime n then
              (GoldbachVaughan.jv l.j a : ℂ) * (GoldbachVaughan.jv l.j b : ℂ) *
              l.α m * star (l.α r) * l.β n * star (l.β s) *
              GoldbachMod8b.q6u l.b l.h l.A0 l.L l.Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) *
              ((cPad * ∑ S : Unord (a * b * n * s),
                if l.D ≤ (dOf S : ℝ) ∧ (dOf S : ℝ) < 2 * l.D then (1 : ℝ) / (dOf S : ℝ) else 0 : ℝ) : ℂ)
            else 0
        else 0) = ∑ x ∈ qhr_chowla l, qd2_chowla l x := by
    have hflat : (∑ x ∈ qhr_chowla l, qd2_chowla l x) =
        ∑ ta : (i : Fin l.k) → GoldbachQuasiRh.q01 l.P i, ∑ tb : (i : Fin l.k) → GoldbachQuasiRh.q01 l.P i,
        ∑ S ∈ Fintype.piFinset (fun i : Fin l.k => (l.P.pool i).powersetCard l.J_aux),
        ∑ m ∈ Ioc l.M (2 * l.M), ∑ n ∈ Ioc l.N (2 * l.N), ∑ r ∈ Ioc l.M (2 * l.M), ∑ s ∈ Ioc l.N (2 * l.N),
          if q7r_chowla l (ta, tb, S, m, n, r, s) then qd2_chowla l (ta, tb, S, m, n, r, s) else 0 := by
      dsimp only [qhr_chowla]; rw [Finset.sum_filter, Finset.sum_product]
      refine sum_congr rfl fun ta _ => ?_; rw [Finset.sum_product]
      refine sum_congr rfl fun tb _ => ?_; rw [Finset.sum_product]
      refine sum_congr rfl fun S _ => ?_; rw [Finset.sum_product]
      refine sum_congr rfl fun m _ => ?_; rw [Finset.sum_product]
      refine sum_congr rfl fun n _ => ?_; rw [Finset.sum_product]
    rw [hflat, Finset.mul_sum]; refine sum_congr rfl fun ta _ => ?_
    rw [Finset.mul_sum]; refine sum_congr rfl fun tb _ => ?_
    set a := ∏ i : Fin l.k, (ta i).1; set b := ∏ i : Fin l.k, (tb i).1
    by_cases hab : a.Coprime b
    · rw [if_pos hab]
      have hswS : ∀ (F : ((i : Fin l.k) → Finset ℕ) → ℕ → ℕ → ℕ → ℕ → ℂ),
          (∑ S ∈ Fintype.piFinset (fun i : Fin l.k => (l.P.pool i).powersetCard l.J_aux),
            ∑ m ∈ Ioc l.M (2 * l.M), ∑ n ∈ Ioc l.N (2 * l.N), ∑ r ∈ Ioc l.M (2 * l.M), ∑ s ∈ Ioc l.N (2 * l.N), F S m n r s) =
          ∑ m ∈ Ioc l.M (2 * l.M), ∑ n ∈ Ioc l.N (2 * l.N), ∑ r ∈ Ioc l.M (2 * l.M), ∑ s ∈ Ioc l.N (2 * l.N),
            ∑ S ∈ Fintype.piFinset (fun i : Fin l.k => (l.P.pool i).powersetCard l.J_aux), F S m n r s := fun F => by
        rw [Finset.sum_comm]; refine sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun r _ => Finset.sum_comm
      rw [hswS, Finset.mul_sum]; refine sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]; refine sum_congr rfl fun n hn => ?_
      rw [Finset.mul_sum]; refine sum_congr rfl fun r hr => ?_
      rw [Finset.mul_sum]; refine sum_congr rfl fun s hs => ?_
      by_cases hcop_sn : b.Coprime s ∧ a.Coprime n
      · rw [if_pos hcop_sn]
        by_cases hnz : GoldbachVaughan.jv l.j a ≠ 0 ∧ GoldbachVaughan.jv l.j b ≠ 0 ∧
            l.α m ≠ 0 ∧ l.α r ≠ 0 ∧ l.β n ≠ 0 ∧ l.β s ≠ 0 ∧
            (l.h : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) ∧
            |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| < 5 * (l.h : ℝ) * l.Y
        · have hS_eq :
              ((cPad * ∑ S : Unord (a * b * n * s),
                if l.D ≤ (dOf S : ℝ) ∧ (dOf S : ℝ) < 2 * l.D then (1 : ℝ) / (dOf S : ℝ) else 0 : ℝ) : ℂ) =
              ∑ S ∈ Fintype.piFinset (fun i : Fin l.k => (l.P.pool i).powersetCard l.J_aux),
                if (∀ i : Fin l.k, S i ∈ ((l.P.pool i).filter (fun p => ¬ (p ∣ a * b * n * s))).powersetCard l.J_aux) ∧
                    l.D ≤ ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ) ∧ ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ) < 2 * l.D then
                  ((cPad * ((1 : ℝ) / ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ)) : ℝ) : ℂ)
                else 0 := by
            have hf1 :
                (∑ S ∈ Fintype.piFinset (fun i : Fin l.k => (l.P.pool i).powersetCard l.J_aux),
                  if (∀ i : Fin l.k, S i ∈ ((l.P.pool i).filter (fun p => ¬ (p ∣ a * b * n * s))).powersetCard l.J_aux) ∧
                      l.D ≤ ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ) ∧ ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ) < 2 * l.D then
                    ((cPad * ((1 : ℝ) / ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
                ∑ S ∈ (Fintype.piFinset (fun i : Fin l.k => (l.P.pool i).powersetCard l.J_aux)).filter
                    (fun S => ∀ i : Fin l.k, S i ∈ ((l.P.pool i).filter (fun p => ¬ (p ∣ a * b * n * s))).powersetCard l.J_aux),
                  if l.D ≤ ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ) ∧ ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ) < 2 * l.D then
                    ((cPad * ((1 : ℝ) / ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ)) : ℝ) : ℂ) else 0 := by
              rw [Finset.sum_filter]; refine sum_congr rfl fun S _ => ?_
              by_cases h1 : ∀ i : Fin l.k, S i ∈ ((l.P.pool i).filter (fun p => ¬ (p ∣ a * b * n * s))).powersetCard l.J_aux
              · by_cases h2 : l.D ≤ ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ) ∧ ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ) < 2 * l.D
                · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
                · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]
              · rw [if_neg (fun h => h1 h.1), if_neg h1]
            rw [hf1, Finset.mul_sum, Complex.ofReal_sum]
            refine Finset.sum_bij (fun (S : Unord (a * b * n * s)) _ => fun i => (S i).1) ?_ ?_ ?_ ?_
            · intro S _
              rw [mem_filter, Fintype.mem_piFinset]
              refine ⟨fun i => ?_, fun i => (S i).2⟩
              have h1 := mem_powersetCard.mp (S i).2
              exact mem_powersetCard.mpr ⟨h1.1.trans (filter_subset _ _), h1.2⟩
            · intro S1 _ S2 _ heq; funext i; exact Subtype.ext (congrFun heq i)
            · intro S hS; exact ⟨fun i => ⟨S i, (mem_filter.mp hS).2 i⟩, mem_univ _, rfl⟩
            · intro S _; dsimp only [dOf]; split_ifs <;> simp
          rw [hS_eq, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun S _ => ?_
          have hiff : q7r_chowla l (ta, tb, S, m, n, r, s) ↔
              (∀ i : Fin l.k, S i ∈ ((l.P.pool i).filter (fun p => ¬ (p ∣ a * b * n * s))).powersetCard l.J_aux) ∧
              l.D ≤ ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ) ∧ ((∏ i : Fin l.k, ∏ p ∈ S i, p : ℕ) : ℝ) < 2 * l.D := by
            dsimp only [q7r_chowla]; tauto
          by_cases hd : q7r_chowla l (ta, tb, S, m, n, r, s)
          · rw [if_pos hd, if_pos (hiff.mp hd)]; unfold qd2_chowla; dsimp only [cPad, cV2]; ring
          · rw [if_neg hd, if_neg (mt hiff.mpr hd)]; ring
        · have hz : (∑ S ∈ Fintype.piFinset (fun i : Fin l.k => (l.P.pool i).powersetCard l.J_aux),
              if q7r_chowla l (ta, tb, S, m, n, r, s) then qd2_chowla l (ta, tb, S, m, n, r, s) else 0) = 0 :=
            sum_eq_zero fun S _ => if_neg fun hv =>
              hnz ⟨hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1,
                hv.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          rw [hz]
          by_cases hH0 : GoldbachMod8b.q6u l.b l.h l.A0 l.L l.Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) = 0
          · simp [hH0]
          · have hq5 := GoldbachMod8b.q5j l.b l.hh (A0 := l.A0) (L := l.L) hYpos ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
            have hdvd : (l.h : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) := by
              by_contra hnd; rw [if_neg hnd] at hq5; exact hH0 hq5
            have hlt : |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| < 5 * (l.h : ℝ) * l.Y := by
              by_contra hge; push Not at hge; apply hH0; unfold GoldbachMod8b.q6u
              have h5 : 5 ≤ |(((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) / ((l.h : ℝ) * l.Y)| := by
                rw [abs_div, abs_of_pos (mul_pos hhpos hYpos), le_div_iff₀ (mul_pos hhpos hYpos)]
                have hc : ((((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ)) = ((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ) := by push_cast; rfl
                rw [hc]; linarith
              rw [l.b.h_zero_five _ h5]; simp
            have hzero : GoldbachVaughan.jv l.j a = 0 ∨ GoldbachVaughan.jv l.j b = 0 ∨
                l.α m = 0 ∨ l.α r = 0 ∨ l.β n = 0 ∨ l.β s = 0 := by
              by_contra hall; push Not at hall
              exact hnz ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1, hall.2.2.2.2.2, hdvd, hlt⟩
            rcases hzero with h0 | h0 | h0 | h0 | h0 | h0 <;> simp [h0]
      · rw [if_neg hcop_sn, mul_zero]; symm
        exact sum_eq_zero fun S _ => if_neg fun hv => hcop_sn ⟨hv.2.1, hv.2.2.1⟩
    · rw [if_neg hab, mul_zero]; symm
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg fun hv => hab hv.1
  rw [hrhs_eq]
  have hfilt : (∑ st : l.PhysState × l.PhysState, (l.κ_J : ℂ) * star (l.fD st.1) * l.TD st.1 st.2 * l.fD st.2 * (l.κ_J : ℂ) / (l.D : ℂ)) =
      ∑ st ∈ qe2_chowla l, (l.κ_J : ℂ) * star (l.fD st.1) * l.TD st.1 st.2 * l.fD st.2 * (l.κ_J : ℂ) / (l.D : ℂ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun st _ hnot => ?_
    by_cases hf1 : l.fD st.1 = 0; · simp [hf1]
    by_cases hf2 : l.fD st.2 = 0; · simp [hf2]
    unfold GoldbachMod8b.Mod8bDynCfg.TD
    by_cases hc : st.1.1.1.1.1 = st.2.1.1.1.1 ∧
        GoldbachMod8b.Mod8bDynCfg.isSwapPair st.1.1.2 st.2.1.2 ∧
        l.D ≤ (GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℝ) ∧
        (GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℝ) < 2 * l.D ∧
        ((GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℕ) : ℤ) ∣ GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2
    · rw [if_pos hc]; dsimp only
      by_cases hea : GoldbachVaughan.jv l.j (GoldbachMod8b.Mod8bDynCfg.swapDiffProd st.2.1.2 st.1.1.2) = 0; · simp [hea]
      by_cases heb : GoldbachVaughan.jv l.j (GoldbachMod8b.Mod8bDynCfg.swapDiffProd st.1.1.2 st.2.1.2) = 0; · simp [heb]
      have hge5 : 5 * l.Y ≤ |(GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2 /
          (GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℤ) : ℝ)| := by
        by_contra hlt; push Not at hlt
        exact hnot (mem_filter.mpr ⟨mem_univ _, hf1, hf2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hea, heb, hlt⟩)
      have hψ0 : l.b.ψ (((GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2 /
          (GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℤ) : ℤ) : ℝ) / l.Y) = 0 := by
        refine l.b.h_zero_five _ ?_
        rw [abs_div, abs_of_pos hYpos, le_div_iff₀ hYpos]
        obtain ⟨q, hq⟩ := hc.2.2.2.2
        have hd0 : (GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℤ) ≠ 0 := by
          have := GoldbachMod8b.Mod8bDynCfg.swapSharedD_pos st.1.1.2 st.2.1.2; omega
        have hdiv : GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2 /
            (GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℤ) = q := by
          rw [hq, Int.mul_ediv_cancel_left _ hd0]
        have hR : (GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2 : ℝ) /
            ((GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℕ) : ℝ) = (q : ℝ) := by
          have hc' : (GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2 : ℝ) =
              ((GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hq
          rw [hc']; field_simp [show ((GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℕ) : ℝ) ≠ 0 by exact_mod_cast hd0]
        rw [hdiv, ← hR]; exact hge5
      unfold GoldbachMod8b.q2k; simp [hψ0]
    · rw [if_neg hc]; simp
  rw [hfilt]
  have hfwd := qiw_chowla l hpool_le h5Y hα hβ
  symm
  refine Finset.sum_bij (fun x hx => Classical.choose (hfwd x hx))
    (fun x hx => (Classical.choose_spec (hfwd x hx)).1) ?_ ?_
    (fun x hx => (Classical.choose_spec (hfwd x hx)).2.2.2.2.2.symm)
  · -- Injectivity
    intro x1 hx1 x2 hx2 heq
    have hs1 := Classical.choose_spec (hfwd x1 hx1)
    have hs2 := Classical.choose_spec (hfwd x2 hx2)
    rw [heq] at hs1
    rcases x1 with ⟨ta1, tb1, S1, m1, n1, r1, s1⟩
    rcases x2 with ⟨ta2, tb2, S2, m2, n2, r2, s2⟩
    have hv1 := (mem_filter.mp hx1).2; have hv2 := (mem_filter.mp hx2).2
    dsimp only [q7r_chowla] at hv1 hv2
    have hug : ∀ i, insert (tb1 i).1 (S1 i) = insert (tb2 i).1 (S2 i) := fun i => (hs1.2.2.2.1 i).symm.trans (hs2.2.2.2.1 i)
    have hup : ∀ i, insert (ta1 i).1 (S1 i) = insert (ta2 i).1 (S2 i) := fun i => (hs1.2.2.2.2.1 i).symm.trans (hs2.2.2.2.2.1 i)
    have hS : S1 = S2 := by
      funext i
      have h1 : insert (tb1 i).1 (S1 i) ∩ insert (ta1 i).1 (S1 i) = S1 i := by
        ext p; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hp, h2 | hp'⟩
          · exfalso; have hp0 := l.P.prime_mem i _ (ta1 i).2
            exact hp0.not_dvd_one (hv1.1.gcd_eq_one ▸ Nat.dvd_gcd (Finset.dvd_prod_of_mem _ (mem_univ i)) (h2 ▸ Finset.dvd_prod_of_mem _ (mem_univ i)))
          · exact hp'
          · exact hp
          · exact hp
        · intro hp; exact ⟨Or.inr hp, Or.inr hp⟩
      have h2 : insert (tb2 i).1 (S2 i) ∩ insert (ta2 i).1 (S2 i) = S2 i := by
        ext p; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hp, h2 | hp'⟩
          · exfalso; have hp0 := l.P.prime_mem i _ (ta2 i).2
            exact hp0.not_dvd_one (hv2.1.gcd_eq_one ▸ Nat.dvd_gcd (Finset.dvd_prod_of_mem _ (mem_univ i)) (h2 ▸ Finset.dvd_prod_of_mem _ (mem_univ i)))
          · exact hp'
          · exact hp
          · exact hp
        · intro hp; exact ⟨Or.inr hp, Or.inr hp⟩
      rw [← h1, hug i, hup i, h2]
    subst hS
    have htb : tb1 = tb2 := by
      funext i; apply Subtype.ext
      have hnot : (tb1 i).1 ∉ S1 i := fun hm =>
        (mem_filter.mp ((mem_powersetCard.mp (hv1.2.2.2.1 i)).1 hm)).2
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (mem_univ i)) _) _) _)
      exact (mem_insert.mp (hug i ▸ mem_insert_self _ _)).resolve_right hnot
    have hta : ta1 = ta2 := by
      funext i; apply Subtype.ext
      have hnot : (ta1 i).1 ∉ S1 i := fun hm =>
        (mem_filter.mp ((mem_powersetCard.mp (hv1.2.2.2.1 i)).1 hm)).2
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (mem_univ i)) _) _) _)
      exact (mem_insert.mp (hup i ▸ mem_insert_self _ _)).resolve_right hnot
    subst hta htb
    have hj1 := hs1.2.1.symm.trans hs2.2.1
    have hj2 := hs1.2.2.1.symm.trans hs2.2.2.1
    simp only [Prod.mk.injEq, Int.ofNat_inj] at hj1 hj2
    have hdpos : 0 < ∏ i : Fin l.k, ∏ p ∈ S1 i, p := Finset.prod_pos fun i _ => Finset.prod_pos fun p hp =>
      (l.P.prime_mem i p (mem_filter.mp ((mem_powersetCard.mp (hv1.2.2.2.1 i)).1 hp)).1).pos
    have hapos : 0 < ∏ i : Fin l.k, (ta1 i).1 := Finset.prod_pos fun i _ => (l.P.prime_mem i _ (ta1 i).2).pos
    have hbpos : 0 < ∏ i : Fin l.k, (tb1 i).1 := Finset.prod_pos fun i _ => (l.P.prime_mem i _ (tb1 i).2).pos
    have hm_eq : m1 = m2 := mul_left_cancel₀ (Nat.mul_pos hbpos hdpos).ne' hj1.1
    have hr_eq : r1 = r2 := mul_left_cancel₀ (Nat.mul_pos hapos hdpos).ne' hj2.1
    rw [hm_eq, hr_eq, hj1.2, hj2.2]
  · -- Surjectivity
    intro st hst
    have hf := (mem_filter.mp hst).2
    rcases hf with ⟨hf1_ne, hf2_ne, hlam_eq, hswap, hd_lo, hd_hi, hd_dvd, haE, hbE, hlt_vt⟩
    have ho : ∀ i : Fin l.k, ∃ p, (st.1.1.2 i).1 \ (st.2.1.2 i).1 = {p} := fun i => Finset.card_eq_one.mp (hswap i).1
    have hv : ∀ i : Fin l.k, ∃ p, (st.2.1.2 i).1 \ (st.1.1.2 i).1 = {p} := fun i => Finset.card_eq_one.mp (hswap i).2
    let tb : (i : Fin l.k) → GoldbachQuasiRh.q01 l.P i := fun i => ⟨Classical.choose (ho i), by
      have h5 := Classical.choose_spec (ho i)
      have ha : Classical.choose (ho i) ∈ (st.1.1.2 i).1 \ (st.2.1.2 i).1 :=
        (Finset.ext_iff.mp h5 _).mpr (mem_singleton_self _)
      exact (mem_powersetCard.mp (st.1.1.2 i).2).1 (mem_sdiff.mp ha).1⟩
    let ta : (i : Fin l.k) → GoldbachQuasiRh.q01 l.P i := fun i => ⟨Classical.choose (hv i), by
      have h5 := Classical.choose_spec (hv i)
      have ha : Classical.choose (hv i) ∈ (st.2.1.2 i).1 \ (st.1.1.2 i).1 :=
        (Finset.ext_iff.mp h5 _).mpr (mem_singleton_self _)
      exact (mem_powersetCard.mp (st.2.1.2 i).2).1 (mem_sdiff.mp ha).1⟩
    let S : (i : Fin l.k) → Finset ℕ := fun i => (st.1.1.2 i).1 ∩ (st.2.1.2 i).1
    have ha_eq : (∏ i : Fin l.k, (ta i).1) = GoldbachMod8b.Mod8bDynCfg.swapDiffProd st.2.1.2 st.1.1.2 := by
      unfold GoldbachMod8b.Mod8bDynCfg.swapDiffProd
      refine prod_congr rfl fun i _ => ?_
      dsimp only [ta]
      conv_rhs => rw [Classical.choose_spec (hv i)]
      simp
    have hb_eq : (∏ i : Fin l.k, (tb i).1) = GoldbachMod8b.Mod8bDynCfg.swapDiffProd st.1.1.2 st.2.1.2 := by
      unfold GoldbachMod8b.Mod8bDynCfg.swapDiffProd
      refine prod_congr rfl fun i _ => ?_
      dsimp only [tb]
      conv_rhs => rw [Classical.choose_spec (ho i)]
      simp
    have hd_eq : (∏ i : Fin l.k, ∏ p ∈ S i, p) = GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 := rfl
    have hab : (∏ i : Fin l.k, (ta i).1).Coprime (∏ i : Fin l.k, (tb i).1) := by
      apply Nat.coprime_of_dvd'; intro p hp hpa hpb
      obtain ⟨i1, _, hi1⟩ := nat_prime_dvd_finset_prod_minor hp hpa
      obtain ⟨i2, _, hi2⟩ := nat_prime_dvd_finset_prod_minor hp hpb
      have he1 := (Nat.prime_dvd_prime_iff_eq hp (l.P.prime_mem i1 _ (ta i1).2)).mp hi1
      have he2 := (Nat.prime_dvd_prime_iff_eq hp (l.P.prime_mem i2 _ (tb i2).2)).mp hi2
      have hii : i1 = i2 := by
        by_contra hne; exact Finset.disjoint_left.mp (l.P.disjoint_pools i1 i2 hne) (ta i1).2 ((he1.symm.trans he2) ▸ (tb i2).2)
      subst hii
      have hmt : (ta i1).1 ∈ (st.2.1.2 i1).1 \ (st.1.1.2 i1).1 :=
        (Finset.ext_iff.mp (Classical.choose_spec (hv i1)) _).mpr (mem_singleton_self _)
      have hms : (tb i1).1 ∈ (st.1.1.2 i1).1 \ (st.2.1.2 i1).1 :=
        (Finset.ext_iff.mp (Classical.choose_spec (ho i1)) _).mpr (mem_singleton_self _)
      exact False.elim ((mem_sdiff.mp hmt).2 ((he1.symm.trans he2) ▸ (mem_sdiff.mp hms).1))
    have hst1 : st.1.1.1 ∈ l.physGoodV ∧ (∀ i : Fin l.k, ((l.P.pool i).filter (· ∣ st.1.1.1.vec.1.natAbs)).card = l.J_aux + 1) ∧
        l.activeDivProd st.1.1.1.vec.1.natAbs ∣ st.1.1.1.vec.1.natAbs ∧
        st.1.1.1.vec.1.natAbs / l.activeDivProd st.1.1.1.vec.1.natAbs ∈ Ioc l.M (2 * l.M) ∧
        st.1.1.1.vec.2.natAbs ∈ Ioc l.N (2 * l.N) ∧
        l.α (st.1.1.1.vec.1.natAbs / l.activeDivProd st.1.1.1.vec.1.natAbs) ≠ 0 ∧
        l.β st.1.1.1.vec.2.natAbs ≠ 0 := by
      unfold GoldbachMod8b.Mod8bDynCfg.fD GoldbachMod8b.Mod8bDynCfg.cV at hf1_ne
      by_cases hc : st.1.1.1 ∈ l.physGoodV ∧ (∀ i : Fin l.k, ((l.P.pool i).filter (· ∣ st.1.1.1.vec.1.natAbs)).card = l.J_aux + 1) ∧
          l.activeDivProd st.1.1.1.vec.1.natAbs ∣ st.1.1.1.vec.1.natAbs ∧
          st.1.1.1.vec.1.natAbs / l.activeDivProd st.1.1.1.vec.1.natAbs ∈ Ioc l.M (2 * l.M) ∧
          st.1.1.1.vec.2.natAbs ∈ Ioc l.N (2 * l.N)
      · rw [if_pos hc] at hf1_ne
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, fun h0 => hf1_ne (by simp [h0]), fun h0 => hf1_ne (by simp [h0])⟩
      · rw [if_neg hc] at hf1_ne; exact absurd rfl hf1_ne
    have hst2 : st.2.1.1 ∈ l.physGoodV ∧ (∀ i : Fin l.k, ((l.P.pool i).filter (· ∣ st.2.1.1.vec.1.natAbs)).card = l.J_aux + 1) ∧
        l.activeDivProd st.2.1.1.vec.1.natAbs ∣ st.2.1.1.vec.1.natAbs ∧
        st.2.1.1.vec.1.natAbs / l.activeDivProd st.2.1.1.vec.1.natAbs ∈ Ioc l.M (2 * l.M) ∧
        st.2.1.1.vec.2.natAbs ∈ Ioc l.N (2 * l.N) ∧
        l.α (st.2.1.1.vec.1.natAbs / l.activeDivProd st.2.1.1.vec.1.natAbs) ≠ 0 ∧
        l.β st.2.1.1.vec.2.natAbs ≠ 0 := by
      unfold GoldbachMod8b.Mod8bDynCfg.fD GoldbachMod8b.Mod8bDynCfg.cV at hf2_ne
      by_cases hc : st.2.1.1 ∈ l.physGoodV ∧ (∀ i : Fin l.k, ((l.P.pool i).filter (· ∣ st.2.1.1.vec.1.natAbs)).card = l.J_aux + 1) ∧
          l.activeDivProd st.2.1.1.vec.1.natAbs ∣ st.2.1.1.vec.1.natAbs ∧
          st.2.1.1.vec.1.natAbs / l.activeDivProd st.2.1.1.vec.1.natAbs ∈ Ioc l.M (2 * l.M) ∧
          st.2.1.1.vec.2.natAbs ∈ Ioc l.N (2 * l.N)
      · rw [if_pos hc] at hf2_ne
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, fun h0 => hf2_ne (by simp [h0]), fun h0 => hf2_ne (by simp [h0])⟩
      · rw [if_neg hc] at hf2_ne; exact absurd rfl hf2_ne
    have hact1 : l.activeDivProd st.1.1.1.vec.1.natAbs = l.cProd st.1.1.2 := by
      unfold GoldbachMod8b.Mod8bDynCfg.activeDivProd GoldbachMod8b.Mod8bDynCfg.cProd
      refine prod_congr rfl fun i _ => congrArg (Finset.prod · id) ?_
      have hsub : (st.1.1.2 i).1 ⊆ (l.P.pool i).filter (· ∣ st.1.1.1.vec.1.natAbs) := fun p hp =>
        mem_filter.mpr ⟨(mem_powersetCard.mp (st.1.1.2 i).2).1 hp,
          dvd_trans (dvd_trans (Finset.dvd_prod_of_mem _ hp) (Finset.dvd_prod_of_mem _ (mem_univ i))) (Int.natCast_dvd.mp st.1.2)⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hst1.2.1 i, (mem_powersetCard.mp (st.1.1.2 i).2).2])).symm
    have hact2 : l.activeDivProd st.2.1.1.vec.1.natAbs = l.cProd st.2.1.2 := by
      unfold GoldbachMod8b.Mod8bDynCfg.activeDivProd GoldbachMod8b.Mod8bDynCfg.cProd
      refine prod_congr rfl fun i _ => congrArg (Finset.prod · id) ?_
      have hsub : (st.2.1.2 i).1 ⊆ (l.P.pool i).filter (· ∣ st.2.1.1.vec.1.natAbs) := fun p hp =>
        mem_filter.mpr ⟨(mem_powersetCard.mp (st.2.1.2 i).2).1 hp,
          dvd_trans (dvd_trans (Finset.dvd_prod_of_mem _ hp) (Finset.dvd_prod_of_mem _ (mem_univ i))) (Int.natCast_dvd.mp st.2.2)⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hst2.2.1 i, (mem_powersetCard.mp (st.2.1.2 i).2).2])).symm
    let m := st.1.1.1.vec.1.natAbs / l.cProd st.1.1.2
    let s := st.1.1.1.vec.2.natAbs
    let r := st.2.1.1.vec.1.natAbs / l.cProd st.2.1.2
    let n := st.2.1.1.vec.2.natAbs
    have hv1_eq : st.1.1.1.vec.1.natAbs = (∏ i, (tb i).1) * (∏ i, ∏ p ∈ S i, p) * m := by
      have hd1 : l.cProd st.1.1.2 ∣ st.1.1.1.vec.1.natAbs := hact1 ▸ hst1.2.2.1
      rw [hb_eq, hd_eq, GoldbachMod8b.Mod8bDynCfg.swapDiff_mul_shared]; exact (Nat.mul_div_cancel' hd1).symm
    have hv2_eq : st.2.1.1.vec.1.natAbs = (∏ i, (ta i).1) * (∏ i, ∏ p ∈ S i, p) * r := by
      have hd2 : l.cProd st.2.1.2 ∣ st.2.1.1.vec.1.natAbs := hact2 ▸ hst2.2.2.1
      rw [ha_eq, hd_eq, ← GoldbachMod8b.Mod8bDynCfg.swapSharedD_symm st.1.1.2 st.2.1.2,
        GoldbachMod8b.Mod8bDynCfg.swapDiff_mul_shared]; exact (Nat.mul_div_cancel' hd2).symm
    -- Extract b.Coprime s, d.Coprime s, a.Coprime n, d.Coprime n directly from physGoodV!
    have hcop_v1 : ((∏ i, (tb i).1) * (∏ i, ∏ p ∈ S i, p) * m).Coprime s := by
      rw [← hv1_eq]; exact (mem_filter.mp hst1.1).2.1
    have hcop_v2 : ((∏ i, (ta i).1) * (∏ i, ∏ p ∈ S i, p) * r).Coprime n := by
      rw [← hv2_eq]; exact (mem_filter.mp hst2.1).2.1
    have hbs : (∏ i, (tb i).1).Coprime s := hcop_v1.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hds : (∏ i, ∏ p ∈ S i, p).Coprime s := hcop_v1.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have han : (∏ i, (ta i).1).Coprime n := hcop_v2.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hdn : (∏ i, ∏ p ∈ S i, p).Coprime n := hcop_v2.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have hS_pc : ∀ i : Fin l.k,
        S i ∈ ((l.P.pool i).filter (fun p => ¬ (p ∣ (∏ j, (ta j).1) * (∏ j, (tb j).1) * n * s))).powersetCard l.J_aux := by
      intro i
      have hcardS : (S i).card = l.J_aux := by
        have hu := Finset.card_sdiff_add_card_inter (st.1.1.2 i).1 (st.2.1.2 i).1
        rw [(hswap i).1, (mem_powersetCard.mp (st.1.1.2 i).2).2] at hu; dsimp only [S]; omega
      refine mem_powersetCard.mpr ⟨fun p hp => ?_, hcardS⟩
      have h1 := mem_inter.mp hp
      have hpool : p ∈ l.P.pool i := (mem_powersetCard.mp (st.1.1.2 i).2).1 h1.1
      have hp_pr := l.P.prime_mem i p hpool
      refine mem_filter.mpr ⟨hpool, fun hdvd => ?_⟩
      have hp_d : p ∣ ∏ j, ∏ q ∈ S j, q := dvd_trans (Finset.dvd_prod_of_mem _ hp) (Finset.dvd_prod_of_mem _ (mem_univ i))
      rcases hp_pr.dvd_mul.mp hdvd with habn | hps
      · rcases hp_pr.dvd_mul.mp habn with hab' | hpn
        · rcases hp_pr.dvd_mul.mp hab' with hpa | hpb
          · obtain ⟨j, _, hj⟩ := nat_prime_dvd_finset_prod_minor hp_pr hpa
            have heq := (Nat.prime_dvd_prime_iff_eq hp_pr (l.P.prime_mem j _ (ta j).2)).mp hj
            have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (l.P.disjoint_pools i j hne) hpool (heq ▸ (ta j).2)
            subst hij
            have hmt : (ta i).1 ∈ (st.2.1.2 i).1 \ (st.1.1.2 i).1 :=
              (Finset.ext_iff.mp (Classical.choose_spec (hv i)) _).mpr (mem_singleton_self _)
            exact (mem_sdiff.mp hmt).2 (heq ▸ h1.1)
          · obtain ⟨j, _, hj⟩ := nat_prime_dvd_finset_prod_minor hp_pr hpb
            have heq := (Nat.prime_dvd_prime_iff_eq hp_pr (l.P.prime_mem j _ (tb j).2)).mp hj
            have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (l.P.disjoint_pools i j hne) hpool (heq ▸ (tb j).2)
            subst hij
            have hms : (tb i).1 ∈ (st.1.1.2 i).1 \ (st.2.1.2 i).1 :=
              (Finset.ext_iff.mp (Classical.choose_spec (ho i)) _).mpr (mem_singleton_self _)
            exact (mem_sdiff.mp hms).2 (heq ▸ h1.2)
        · exact hp_pr.not_dvd_one (hdn.gcd_eq_one ▸ Nat.dvd_gcd hp_d hpn)
      · exact hp_pr.not_dvd_one (hds.gcd_eq_one ▸ Nat.dvd_gcd hp_d hps)
    have hpos1 := st.1.1.1.vec_pos; have hpos2 := st.2.1.1.vec_pos
    have hdet_vec : GoldbachQuasiRh.q21 st.1.1.1.vec st.2.1.1.vec =
        ((∏ i, ∏ p ∈ S i, p : ℕ) : ℤ) * (((∏ i, (tb i).1) * m * n : ℤ) - ((∏ i, (ta i).1) * r * s : ℤ)) := by
      have h1 : st.1.1.1.vec = (((st.1.1.1.vec.1.natAbs : ℕ) : ℤ), ((s : ℕ) : ℤ)) :=
        Prod.ext (Int.natAbs_of_nonneg hpos1.1.le).symm (Int.natAbs_of_nonneg hpos1.2.le).symm
      have h2 : st.2.1.1.vec = (((st.2.1.1.vec.1.natAbs : ℕ) : ℤ), ((n : ℕ) : ℤ)) :=
        Prod.ext (Int.natAbs_of_nonneg hpos2.1.le).symm (Int.natAbs_of_nonneg hpos2.2.le).symm
      rw [h1, h2, hv1_eq, hv2_eq]; unfold GoldbachQuasiRh.q21; push_cast; ring
    obtain ⟨qD, hqD⟩ := hd_dvd
    have hdvd_h : ((∏ i, (tb i).1) * m * n : ℤ) - ((∏ i, (ta i).1) * r * s : ℤ) = (l.h : ℤ) * qD := by
      have hB : GoldbachQuasiRh.q21 st.1.1.1.vec st.2.1.1.vec = (l.h : ℤ) * GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2 := by
        unfold GoldbachMod8b.Mod8bDynCfg.PhysBaseV.vec; rw [hlam_eq, GoldbachMod8b.q83]
      have hmul : ((∏ i, ∏ p ∈ S i, p : ℕ) : ℤ) * (((∏ i, (tb i).1) * m * n : ℤ) - ((∏ i, (ta i).1) * r * s : ℤ)) =
          ((∏ i, ∏ p ∈ S i, p : ℕ) : ℤ) * ((l.h : ℤ) * qD) := by rw [← hdet_vec, hB, hqD, ← hd_eq]; ring
      have hd0 : ((∏ i, ∏ p ∈ S i, p : ℕ) : ℤ) ≠ 0 := by
        have := GoldbachMod8b.Mod8bDynCfg.swapSharedD_pos st.1.1.2 st.2.1.2; rw [← hd_eq] at this; omega
      exact mul_left_cancel₀ hd0 hmul
    have hlt5 : |(((∏ i, (tb i).1) * m * n : ℤ) - ((∏ i, (ta i).1) * r * s : ℤ) : ℝ)| < 5 * (l.h : ℝ) * l.Y := by
      have hqR : (GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2 : ℝ) /
          ((GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℕ) : ℝ) = (qD : ℝ) := by
        have h1 : (GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2 : ℝ) =
            ((GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℕ) : ℝ) * (qD : ℝ) := by exact_mod_cast hqD
        have hposD : (0 : ℝ) < ((GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (GoldbachMod8b.Mod8bDynCfg.swapSharedD_pos _ _)
        rw [h1]; field_simp [hposD.ne']
      rw [Int.cast_natCast, hqR] at hlt_vt
      have hR2 : (((∏ i, (tb i).1) * m * n : ℤ) - ((∏ i, (ta i).1) * r * s : ℤ) : ℝ) = (l.h : ℝ) * (qD : ℝ) := by exact_mod_cast hdvd_h
      rw [hR2, abs_mul, abs_of_pos hhpos]; nlinarith
    let x0 : QbrC l := (ta, tb, S, m, n, r, s)
    have hmI : m ∈ Ioc l.M (2 * l.M) := by dsimp only [m]; rw [← hact1]; exact hst1.2.2.2.1
    have hrI : r ∈ Ioc l.M (2 * l.M) := by dsimp only [r]; rw [← hact2]; exact hst2.2.2.2.1
    have hαm : l.α m ≠ 0 := by dsimp only [m]; rw [← hact1]; exact hst1.2.2.2.2.2.1
    have hαr : l.α r ≠ 0 := by dsimp only [r]; rw [← hact2]; exact hst2.2.2.2.2.2.1
    have hx0 : x0 ∈ qhr_chowla l := by
      refine mem_filter.mpr ⟨?_, ?_⟩
      · exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _,
          mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_powersetCard.mpr
            ⟨(mem_powersetCard.mp (hS_pc i)).1.trans (filter_subset _ _), (mem_powersetCard.mp (hS_pc i)).2⟩,
            mem_product.mpr ⟨hmI, mem_product.mpr ⟨hst2.2.2.2.2.1, mem_product.mpr ⟨hrI, hst1.2.2.2.2.1⟩⟩⟩⟩⟩⟩
      · dsimp only [x0, q7r_chowla]
        exact ⟨hab, hbs, han, hS_pc, hd_eq ▸ hd_lo, hd_eq ▸ hd_hi, hmI, hst2.2.2.2.2.1, hrI, hst1.2.2.2.2.1,
          ha_eq ▸ haE, hb_eq ▸ hbE, hαm, hαr, hst2.2.2.2.2.2.2, hst1.2.2.2.2.2.2, ⟨qD, hdvd_h⟩, hlt5⟩
    refine ⟨x0, hx0, ?_⟩
    have hspec := Classical.choose_spec (hfwd x0 hx0)
    set w2 := Classical.choose (hfwd x0 hx0)
    have hw1g : w2.1.1.1 ∈ l.physGoodV := by
      have hne := (mem_filter.mp hspec.1).2.1
      unfold GoldbachMod8b.Mod8bDynCfg.fD GoldbachMod8b.Mod8bDynCfg.cV at hne
      by_contra hng; rw [if_neg (fun h => hng h.1)] at hne; exact hne rfl
    have hw2g : w2.2.1.1 ∈ l.physGoodV := by
      have hne := (mem_filter.mp hspec.1).2.2.1
      unfold GoldbachMod8b.Mod8bDynCfg.fD GoldbachMod8b.Mod8bDynCfg.cV at hne
      by_contra hng; rw [if_neg (fun h => hng h.1)] at hne; exact hne rfl
    have hw1v : w2.1.1.1 = st.1.1.1 := by
      have hu : st.1.1.1.vec = (((((∏ i, (tb i).1) * (∏ i, ∏ p ∈ S i, p) * m : ℕ) : ℤ)), (s : ℤ)) := by
        rw [← hv1_eq]; exact Prod.ext (Int.natAbs_of_nonneg hpos1.1.le).symm (Int.natAbs_of_nonneg hpos1.2.le).symm
      exact physBaseV_eq_of_vec hw1g hst1.1 (hspec.2.1.trans hu.symm)
    have hw2v : w2.2.1.1 = st.2.1.1 := by
      have hu : st.2.1.1.vec = (((((∏ i, (ta i).1) * (∏ i, ∏ p ∈ S i, p) * r : ℕ) : ℤ)), (n : ℤ)) := by
        rw [← hv2_eq]; exact Prod.ext (Int.natAbs_of_nonneg hpos2.1.le).symm (Int.natAbs_of_nonneg hpos2.2.le).symm
      exact physBaseV_eq_of_vec hw2g hst2.1 (hspec.2.2.1.trans hu.symm)
    have hw1c : w2.1.1.2 = st.1.1.2 := by
      funext i; apply Subtype.ext; rw [hspec.2.2.2.1 i]
      have h1 : (st.1.1.2 i).1 = ((st.1.1.2 i).1 \ (st.2.1.2 i).1) ∪ ((st.1.1.2 i).1 ∩ (st.2.1.2 i).1) :=
        (Finset.sdiff_union_inter _ _).symm
      conv_rhs => rw [h1, Classical.choose_spec (ho i)]
      rw [Finset.singleton_union]
    have hw2c : w2.2.1.2 = st.2.1.2 := by
      funext i; apply Subtype.ext; rw [hspec.2.2.2.2.1 i]
      have h1 : (st.2.1.2 i).1 = ((st.2.1.2 i).1 \ (st.1.1.2 i).1) ∪ ((st.2.1.2 i).1 ∩ (st.1.1.2 i).1) :=
        (Finset.sdiff_union_inter _ _).symm
      conv_rhs => rw [h1, Classical.choose_spec (hv i)]
      rw [Finset.singleton_union, Finset.inter_comm]
    exact Prod.ext (Subtype.ext (Prod.ext hw1v hw1c)) (Subtype.ext (Prod.ext hw2v hw2c))

end ADouble.Min
end
