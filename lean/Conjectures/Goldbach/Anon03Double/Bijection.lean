import Conjectures.Goldbach.Anon03Double.Excise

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

/-! ### Part 2: Non-rough-`β` bijection `qiw_chowla` / `qk8_chowla` and dyadic reconstruction `qf2_chowla` -/

lemma physBaseV_eq_of_vec {l : GoldbachMod8b.Mod8bDynCfg} {v1 v2 : l.PhysBaseV}
    (h1 : v1 ∈ l.physGoodV) (h2 : v2 ∈ l.physGoodV) (heq : v1.vec = v2.vec) : v1 = v2 := by
  have h5 := v1.vec_pos
  have hv1 : ((v1.vec.1.natAbs : ℕ) : ℤ) = v1.vec.1 := Int.natAbs_of_nonneg h5.1.le
  have hv2 : ((v1.vec.2.natAbs : ℕ) : ℤ) = v1.vec.2 := Int.natAbs_of_nonneg h5.2.le
  have hz : v1.vec = ((v1.vec.1.natAbs : ℤ), (v1.vec.2.natAbs : ℤ)) := Prod.ext hv1.symm hv2.symm
  have h3 := (mem_filter.mp v1.2).2
  have h4 := (mem_filter.mp h1).2
  have ho : l.A_box ≤ (v1.vec.1.natAbs : ℝ) ∧ (v1.vec.1.natAbs : ℝ) ≤ 16 * l.A_box ∧
      l.B_box ≤ (v1.vec.2.natAbs : ℝ) ∧ (v1.vec.2.natAbs : ℝ) ≤ 2 * l.B_box := by
    have ha : (v1.vec.1.natAbs : ℝ) = (v1.vec.1 : ℝ) := by
      simpa [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hv1
    have hb : (v1.vec.2.natAbs : ℝ) = (v1.vec.2 : ℝ) := by
      simpa [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hv2
    rw [ha, hb]; exact ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩
  obtain ⟨vU, _, huniq⟩ := GoldbachMod8b.qcn l ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 h4.1 h4.2
  exact (huniq v1 ⟨h1, hz⟩).trans (huniq v2 ⟨h2, heq.symm.trans hz⟩).symm

abbrev QbrC (cfg : GoldbachMod8b.Mod8bDynCfg) :=
  ((i : Fin cfg.k) → GoldbachQuasiRh.q01 cfg.P i) ×
  ((i : Fin cfg.k) → GoldbachQuasiRh.q01 cfg.P i) ×
  ((i : Fin cfg.k) → Finset ℕ) × ℕ × ℕ × ℕ × ℕ

def q7r_chowla (cfg : GoldbachMod8b.Mod8bDynCfg) (x : QbrC cfg) : Prop :=
  let ta := x.1; let tb := x.2.1; let S := x.2.2.1
  let m := x.2.2.2.1; let n := x.2.2.2.2.1; let r := x.2.2.2.2.2.1; let s := x.2.2.2.2.2.2
  let a := ∏ i : Fin cfg.k, (ta i).1
  let b := ∏ i : Fin cfg.k, (tb i).1
  let d := ∏ i : Fin cfg.k, ∏ p ∈ S i, p
  a.Coprime b ∧ b.Coprime s ∧ a.Coprime n ∧
  (∀ i : Fin cfg.k, S i ∈ ((cfg.P.pool i).filter (fun p => ¬ (p ∣ a * b * n * s))).powersetCard cfg.J_aux) ∧
  cfg.D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * cfg.D ∧
  m ∈ Ioc cfg.M (2 * cfg.M) ∧ n ∈ Ioc cfg.N (2 * cfg.N) ∧
  r ∈ Ioc cfg.M (2 * cfg.M) ∧ s ∈ Ioc cfg.N (2 * cfg.N) ∧
  GoldbachVaughan.jv cfg.j a ≠ 0 ∧ GoldbachVaughan.jv cfg.j b ≠ 0 ∧
  cfg.α m ≠ 0 ∧ cfg.α r ≠ 0 ∧ cfg.β n ≠ 0 ∧ cfg.β s ≠ 0 ∧
  (cfg.h : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) ∧
  |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| < 5 * (cfg.h : ℝ) * cfg.Y

def qhr_chowla (cfg : GoldbachMod8b.Mod8bDynCfg) : Finset (QbrC cfg) :=
  (univ ×ˢ univ ×ˢ (Fintype.piFinset fun i : Fin cfg.k => (cfg.P.pool i).powersetCard cfg.J_aux) ×ˢ
    Ioc cfg.M (2 * cfg.M) ×ˢ Ioc cfg.N (2 * cfg.N) ×ˢ Ioc cfg.M (2 * cfg.M) ×ˢ Ioc cfg.N (2 * cfg.N)).filter
    (q7r_chowla cfg)

def qd2_chowla (cfg : GoldbachMod8b.Mod8bDynCfg) (x : QbrC cfg) : ℂ :=
  let ta := x.1; let tb := x.2.1; let S := x.2.2.1
  let m := x.2.2.2.1; let n := x.2.2.2.2.1; let r := x.2.2.2.2.2.1; let s := x.2.2.2.2.2.2
  let a := ∏ i : Fin cfg.k, (ta i).1
  let b := ∏ i : Fin cfg.k, (tb i).1
  let d := ∏ i : Fin cfg.k, ∏ p ∈ S i, p
  let cPad : ℝ := ((cfg.J_aux.factorial : ℝ) ^ cfg.k) * (cfg.V_tot ^ (-(cfg.J_aux : ℝ)))
  let cV2 : ℂ := ((cfg.V_tot ^ (-2 : ℝ) : ℝ) : ℂ)
  cV2 * ((cPad * ((1 : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
    (GoldbachVaughan.jv cfg.j a : ℂ) * (GoldbachVaughan.jv cfg.j b : ℂ) *
    cfg.α m * star (cfg.α r) * cfg.β n * star (cfg.β s) *
    GoldbachMod8b.q6u cfg.b cfg.h cfg.A0 cfg.L cfg.Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)

def qe2_chowla (cfg : GoldbachMod8b.Mod8bDynCfg) : Finset (cfg.PhysState × cfg.PhysState) :=
  univ.filter fun st =>
    cfg.fD st.1 ≠ 0 ∧ cfg.fD st.2 ≠ 0 ∧
    st.1.1.1.1.1 = st.2.1.1.1.1 ∧
    GoldbachMod8b.Mod8bDynCfg.isSwapPair st.1.1.2 st.2.1.2 ∧
    cfg.D ≤ (GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℝ) ∧
    (GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℝ) < 2 * cfg.D ∧
    ((GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℕ) : ℤ) ∣
      GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2 ∧
    GoldbachVaughan.jv cfg.j (GoldbachMod8b.Mod8bDynCfg.swapDiffProd st.2.1.2 st.1.1.2) ≠ 0 ∧
    GoldbachVaughan.jv cfg.j (GoldbachMod8b.Mod8bDynCfg.swapDiffProd st.1.1.2 st.2.1.2) ≠ 0 ∧
    |(GoldbachQuasiRh.q21 st.1.1.1.1.2 st.2.1.1.1.2 /
      (GoldbachMod8b.Mod8bDynCfg.swapSharedD st.1.1.2 st.2.1.2 : ℤ) : ℝ)| < 5 * cfg.Y

set_option maxHeartbeats 800000 in
/-- Forward map of the exact bijection `qhr_chowla l ≃ qe2_chowla l` with ZERO roughness on `β`. -/
lemma qiw_chowla (l : GoldbachMod8b.Mod8bDynCfg) {Z : ℕ}
    (hpool_le : ∀ i : Fin l.k, ∀ p ∈ l.P.pool i, p ≤ Z)
    (h5Y : 5 * l.Y < (Z : ℝ))
    (hα : ∀ m ∈ Ioc l.M (2 * l.M), l.α m ≠ 0 → m.Coprime l.h ∧ ∀ p ∈ m.primeFactors, Z < p)
    (hβ : ∀ n ∈ Ioc l.N (2 * l.N), l.β n ≠ 0 → n.Coprime l.h)
    (x : QbrC l) (hx : x ∈ qhr_chowla l) :
    ∃ st : l.PhysState × l.PhysState, st ∈ qe2_chowla l ∧
      let ta := x.1; let tb := x.2.1; let S := x.2.2.1
      let m := x.2.2.2.1; let n := x.2.2.2.2.1; let r := x.2.2.2.2.2.1; let s := x.2.2.2.2.2.2
      let a := ∏ i : Fin l.k, (ta i).1
      let b := ∏ i : Fin l.k, (tb i).1
      let d := ∏ i : Fin l.k, ∏ p ∈ S i, p
      st.1.1.1.vec = (((b * d * m : ℕ) : ℤ), (s : ℤ)) ∧
      st.2.1.1.vec = (((a * d * r : ℕ) : ℤ), (n : ℤ)) ∧
      (∀ i : Fin l.k, (st.1.1.2 i).1 = insert (tb i).1 (S i)) ∧
      (∀ i : Fin l.k, (st.2.1.2 i).1 = insert (ta i).1 (S i)) ∧
      (l.κ_J : ℂ) * star (l.fD st.1) * l.TD st.1 st.2 * l.fD st.2 * (l.κ_J : ℂ) / (l.D : ℂ) = qd2_chowla l x := by
  have hDpos := l.D_pos; have hYpos := l.Y_pos; have hVpos := l.V_tot_pos; have hκpos := l.κ_J_pos
  have hhpos : (0 : ℝ) < (l.h : ℝ) := Nat.cast_pos.mpr l.hh
  have hh0 : (l.h : ℤ) ≠ 0 := by have := l.hh; omega
  have hJ1pos : (0 : ℝ) < ((l.J_aux + 1 : ℕ) : ℝ) := by positivity
  let cPad : ℝ := ((l.J_aux.factorial : ℝ) ^ l.k) * (l.V_tot ^ (-(l.J_aux : ℝ)))
  let cV2 : ℂ := ((l.V_tot ^ (-2 : ℝ) : ℝ) : ℂ)
  have hscale : ∀ d : ℕ, 0 < d →
      (((l.κ_J : ℂ) * ((1 / l.κ_J : ℝ) : ℂ) * ((1 / (((l.J_aux + 1 : ℕ) : ℝ) ^ l.k) : ℝ) : ℂ) *
        ((l.D / (d : ℝ) : ℝ) : ℂ) * ((1 / l.V_tot : ℝ) : ℂ) * (l.κ_J : ℂ)) / (l.D : ℂ)) =
      cV2 * ((cPad * ((1 : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
    intro d hd
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    dsimp only [cV2, cPad, GoldbachMod8b.Mod8bDynCfg.κ_J]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hVpos.le, Real.rpow_natCast,
      Real.rpow_neg hVpos.le, Real.rpow_natCast, Real.rpow_neg hVpos.le, Real.rpow_natCast]
    have hfac : ((l.J_aux + 1).factorial : ℝ) = ((l.J_aux + 1 : ℕ) : ℝ) * (l.J_aux.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, mul_pow, pow_succ]
    have h1 : (l.D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have h2 : (d : ℂ) ≠ 0 := by exact_mod_cast hdR.ne'
    have h3 : (l.V_tot : ℂ) ≠ 0 := by exact_mod_cast hVpos.ne'
    have h4 : (((l.J_aux + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hJ1pos.ne'
    push_cast; field_simp [h1, h2, h3, h4, hVpos.ne', hJ1pos.ne']
  have hrough_ndvd : ∀ {m : ℕ}, 1 ≤ m → (∀ p ∈ m.primeFactors, Z < p) →
      ∀ i : Fin l.k, ∀ p ∈ l.P.pool i, ¬ (p ∣ m) := by
    intro m hm1 hmR i p hp hdvd
    have hm := hmR p (Nat.mem_primeFactors.mpr ⟨l.P.prime_mem i p hp, hdvd, by omega⟩)
    have hle := hpool_le i p hp; omega
  rcases x with ⟨ta, tb, S, m, n, r, s⟩
  have hv := (mem_filter.mp hx).2; dsimp only [q7r_chowla] at hv
  rcases hv with ⟨hab, hbs, han, hS_pc, hd_lo, hd_hi, hmI, hnI, hrI, hsI, haE, hbE, hαm, hαr, hβn, hβs, hdvdH, hlt5⟩
  set a := ∏ i : Fin l.k, (ta i).1
  set b := ∏ i : Fin l.k, (tb i).1
  set d := ∏ i : Fin l.k, ∏ p ∈ S i, p
  have ha_v := GoldbachVaughan.q0v haE; have hb_v := GoldbachVaughan.q0v hbE
  have hm_prop := hα m hmI hαm; have hr_prop := hα r hrI hαr
  have hn_cop := hβ n hnI hβn; have hs_cop := hβ s hsI hβs
  have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hmI).1; omega
  have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hnI).1; omega
  have hr1 : 1 ≤ r := by have := (mem_Ioc.mp hrI).1; omega
  have hs1 : 1 ≤ s := by have := (mem_Ioc.mp hsI).1; omega
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => Finset.prod_pos fun p hp =>
    (l.P.prime_mem i p (mem_filter.mp ((mem_powersetCard.mp (hS_pc i)).1 hp)).1).pos
  have ha_h : a.Coprime l.h := Nat.Coprime.prod_left fun i _ => l.hPoolCopH i _ (ta i).2
  have hb_h : b.Coprime l.h := Nat.Coprime.prod_left fun i _ => l.hPoolCopH i _ (tb i).2
  have hd_h : d.Coprime l.h := Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun p hp =>
    l.hPoolCopH i p (mem_filter.mp ((mem_powersetCard.mp (hS_pc i)).1 hp)).1
  -- Nonzero determinant `b*m*n ≠ a*r*s` using ONLY `a.Coprime b`, `m` Z-rough, and `a.Coprime n`!
  have hdet_ne : ((b * m * n : ℤ) - (a * r * s : ℤ)) ≠ 0 := by
    intro heq
    have h0 : Fin l.k := ⟨0, l.hk⟩
    set p0 := (ta h0).1
    have hp0 : p0.Prime := l.P.prime_mem h0 p0 (ta h0).2
    have hp0_a : p0 ∣ a := Finset.dvd_prod_of_mem _ (mem_univ h0)
    have hnat : b * m * n = a * r * s := by
      have hz : ((b * m * n : ℕ) : ℤ) = ((a * r * s : ℕ) : ℤ) := by push_cast; exact sub_eq_zero.mp heq
      exact_mod_cast hz
    have hp0_bmn : p0 ∣ b * m * n := hnat ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp0_a r) s
    have hnot_b : ¬ (p0 ∣ b) := fun h => hp0.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hp0_a h)
    have hnot_n : ¬ (p0 ∣ n) := fun h => hp0.not_dvd_one (han.gcd_eq_one ▸ Nat.dvd_gcd hp0_a h)
    rcases hp0.dvd_mul.mp hp0_bmn with hbm | hpn
    · rcases hp0.dvd_mul.mp hbm with hpb | hpm
      · exact hnot_b hpb
      · exact hrough_ndvd hm1 hm_prop.2 h0 p0 (ta h0).2 hpm
    · exact hnot_n hpn
  -- Coprimality `(b * d).Coprime s` and `(a * d).Coprime n` directly from `hbs`, `han`, and `Unord (a*b*n*s)`!
  have hds : d.Coprime s := Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun p hp => by
    have hmf := mem_filter.mp ((mem_powersetCard.mp (hS_pc i)).1 hp)
    exact (l.P.prime_mem i p hmf.1).coprime_iff_not_dvd.mpr fun hps => hmf.2 (dvd_mul_of_dvd_right hps _)
  have hdn : d.Coprime n := Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun p hp => by
    have hmf := mem_filter.mp ((mem_powersetCard.mp (hS_pc i)).1 hp)
    exact (l.P.prime_mem i p hmf.1).coprime_iff_not_dvd.mpr fun hpn =>
      hmf.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpn _) _)
  have hbds : (b * d).Coprime s := hbs.mul_left hds
  have hadn : (a * d).Coprime n := han.mul_left hdn
  -- Coprimality `m.Coprime s` and `r.Coprime n` using ONLY roughness of `m` and `r`!
  have hms : m.Coprime s := by
    apply Nat.coprime_of_dvd'; intro p hp hpm hps
    have hgtZ : Z < p := hm_prop.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
    have hp_h : p.Coprime l.h := hm_prop.1.coprime_dvd_left hpm
    have hp_det : (p : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) :=
      dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpm) _) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hps) _)
    obtain ⟨qH, hqH⟩ := hdvdH
    have hp_qH : (p : ℤ) ∣ qH := by
      rw [hqH] at hp_det; exact (Nat.isCoprime_iff_coprime.mpr hp_h).dvd_of_dvd_mul_left hp_det
    have hqH_ne : qH ≠ 0 := fun h0 => hdet_ne (by rw [hqH, h0, mul_zero])
    have hp_le : p ≤ qH.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hqH_ne) (Int.natCast_dvd.mp hp_qH)
    have hqH_lt : (qH.natAbs : ℝ) < 5 * l.Y := by
      have h1 : ((l.h : ℤ) * qH : ℝ) = ((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ) := by exact_mod_cast hqH.symm
      have h2 : (l.h : ℝ) * |(qH : ℝ)| < 5 * (l.h : ℝ) * l.Y := by
        calc (l.h : ℝ) * |(qH : ℝ)| = |((l.h : ℤ) * qH : ℝ)| := by push_cast; rw [abs_mul, abs_of_pos hhpos]
          _ = |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| := by rw [h1]
          _ < 5 * (l.h : ℝ) * l.Y := hlt5
      have h3 : (qH.natAbs : ℝ) = |(qH : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      nlinarith
    have g1 : (Z : ℝ) < (p : ℝ) := by exact_mod_cast hgtZ
    have g2 : (p : ℝ) ≤ (qH.natAbs : ℝ) := by exact_mod_cast hp_le
    linarith
  have hrn : r.Coprime n := by
    apply Nat.coprime_of_dvd'; intro p hp hpr hpn
    have hgtZ : Z < p := hr_prop.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩)
    have hp_h : p.Coprime l.h := hr_prop.1.coprime_dvd_left hpr
    have hp_det : (p : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) :=
      dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpr) _) _)
    obtain ⟨qH, hqH⟩ := hdvdH
    have hp_qH : (p : ℤ) ∣ qH := by
      rw [hqH] at hp_det; exact (Nat.isCoprime_iff_coprime.mpr hp_h).dvd_of_dvd_mul_left hp_det
    have hqH_ne : qH ≠ 0 := fun h0 => hdet_ne (by rw [hqH, h0, mul_zero])
    have hp_le : p ≤ qH.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hqH_ne) (Int.natCast_dvd.mp hp_qH)
    have hqH_lt : (qH.natAbs : ℝ) < 5 * l.Y := by
      have h1 : ((l.h : ℤ) * qH : ℝ) = ((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ) := by exact_mod_cast hqH.symm
      have h2 : (l.h : ℝ) * |(qH : ℝ)| < 5 * (l.h : ℝ) * l.Y := by
        calc (l.h : ℝ) * |(qH : ℝ)| = |((l.h : ℤ) * qH : ℝ)| := by push_cast; rw [abs_mul, abs_of_pos hhpos]
          _ = |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| := by rw [h1]
          _ < 5 * (l.h : ℝ) * l.Y := hlt5
      have h3 : (qH.natAbs : ℝ) = |(qH : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      nlinarith
    have g1 : (Z : ℝ) < (p : ℝ) := by exact_mod_cast hgtZ
    have g2 : (p : ℝ) ≤ (qH.natAbs : ℝ) := by exact_mod_cast hp_le
    linarith
  -- Box bounds for (b*d*m, s) and (a*d*r, n)
  have hbox1 : l.A_box ≤ ((b * d * m : ℕ) : ℝ) ∧ ((b * d * m : ℕ) : ℝ) ≤ 16 * l.A_box ∧
      l.B_box ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * l.B_box := by
    have hmB := mem_Ioc.mp hmI; have hsB := mem_Ioc.mp hsI
    have h1 : (l.M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmB.1.le
    have h2 : (m : ℝ) ≤ 2 * (l.M : ℝ) := by exact_mod_cast hmB.2
    have h3 : (l.N : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsB.1.le
    have h4 : (s : ℝ) ≤ 2 * (l.N : ℝ) := by exact_mod_cast hsB.2
    unfold GoldbachMod8b.Mod8bDynCfg.A_box GoldbachMod8b.Mod8bDynCfg.B_box
    refine ⟨?_, ?_, h3, h4⟩
    · rw [Nat.cast_mul, Nat.cast_mul]
      have hbd : l.D * l.Y ≤ (b : ℝ) * (d : ℝ) :=
        calc l.D * l.Y = l.Y * l.D := mul_comm _ _
          _ ≤ (b : ℝ) * (d : ℝ) := mul_le_mul hb_v.2.1.le hd_lo hDpos.le (Nat.cast_nonneg _)
      exact mul_le_mul hbd h1 (Nat.cast_nonneg _) (by positivity)
    · rw [Nat.cast_mul, Nat.cast_mul]
      have hbd : (b : ℝ) * (d : ℝ) ≤ 8 * l.D * l.Y :=
        (mul_le_mul hb_v.2.2.le hd_hi.le (Nat.cast_nonneg _) (by positivity)).trans_eq
          (by unfold GoldbachMod8b.Mod8bDynCfg.Y; ring)
      exact (mul_le_mul hbd h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hbox2 : l.A_box ≤ ((a * d * r : ℕ) : ℝ) ∧ ((a * d * r : ℕ) : ℝ) ≤ 16 * l.A_box ∧
      l.B_box ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * l.B_box := by
    have hrB := mem_Ioc.mp hrI; have hnB := mem_Ioc.mp hnI
    have h1 : (l.M : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrB.1.le
    have h2 : (r : ℝ) ≤ 2 * (l.M : ℝ) := by exact_mod_cast hrB.2
    have h3 : (l.N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnB.1.le
    have h4 : (n : ℝ) ≤ 2 * (l.N : ℝ) := by exact_mod_cast hnB.2
    unfold GoldbachMod8b.Mod8bDynCfg.A_box GoldbachMod8b.Mod8bDynCfg.B_box
    refine ⟨?_, ?_, h3, h4⟩
    · rw [Nat.cast_mul, Nat.cast_mul]
      have had : l.D * l.Y ≤ (a : ℝ) * (d : ℝ) :=
        calc l.D * l.Y = l.Y * l.D := mul_comm _ _
          _ ≤ (a : ℝ) * (d : ℝ) := mul_le_mul ha_v.2.1.le hd_lo hDpos.le (Nat.cast_nonneg _)
      exact mul_le_mul had h1 (Nat.cast_nonneg _) (by positivity)
    · rw [Nat.cast_mul, Nat.cast_mul]
      have had : (a : ℝ) * (d : ℝ) ≤ 8 * l.D * l.Y :=
        (mul_le_mul ha_v.2.2.le hd_hi.le (Nat.cast_nonneg _) (by positivity)).trans_eq
          (by unfold GoldbachMod8b.Mod8bDynCfg.Y; ring)
      exact (mul_le_mul had h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hmode1 : if l.leftMode then (b * d * m).Coprime l.h else s.Coprime l.h := by
    split_ifs
    · exact (hb_h.mul_left hd_h).mul_left hm_prop.1
    · exact hs_cop
  have hmode2 : if l.leftMode then (a * d * r).Coprime l.h else n.Coprime l.h := by
    split_ifs
    · exact (ha_h.mul_left hd_h).mul_left hr_prop.1
    · exact hn_cop
  obtain ⟨vs, ⟨hvs_g, hvs_v⟩, _⟩ := GoldbachMod8b.qcn l hbox1.1 hbox1.2.1 hbox1.2.2.1 hbox1.2.2.2 (hbds.mul_left hms) hmode1
  obtain ⟨vt, ⟨hvt_g, hvt_v⟩, _⟩ := GoldbachMod8b.qcn l hbox2.1 hbox2.2.1 hbox2.2.2.1 hbox2.2.2.2 (hadn.mul_left hrn) hmode2
  have htb_notS : ∀ i : Fin l.k, (tb i).1 ∉ S i := fun i hmem =>
    (mem_filter.mp ((mem_powersetCard.mp (hS_pc i)).1 hmem)).2
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (mem_univ i)) a) n) s)
  have hta_notS : ∀ i : Fin l.k, (ta i).1 ∉ S i := fun i hmem =>
    (mem_filter.mp ((mem_powersetCard.mp (hS_pc i)).1 hmem)).2
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (mem_univ i)) b) n) s)
  have hta_ne_tb : ∀ i : Fin l.k, (ta i).1 ≠ (tb i).1 := fun i heq => by
    have hp := l.P.prime_mem i _ (ta i).2
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd (Finset.dvd_prod_of_mem _ (mem_univ i)) (heq ▸ Finset.dvd_prod_of_mem _ (mem_univ i)))
  let cs : l.PhysPrimeTuple := fun i => ⟨insert (tb i).1 (S i), mem_powersetCard.mpr
    ⟨Finset.insert_subset (tb i).2 ((mem_powersetCard.mp (hS_pc i)).1.trans (filter_subset _ _)),
     by rw [Finset.card_insert_of_notMem (htb_notS i), (mem_powersetCard.mp (hS_pc i)).2]⟩⟩
  let ct : l.PhysPrimeTuple := fun i => ⟨insert (ta i).1 (S i), mem_powersetCard.mpr
    ⟨Finset.insert_subset (ta i).2 ((mem_powersetCard.mp (hS_pc i)).1.trans (filter_subset _ _)),
     by rw [Finset.card_insert_of_notMem (hta_notS i), (mem_powersetCard.mp (hS_pc i)).2]⟩⟩
  have hcs_prod : l.cProd cs = b * d := by
    unfold GoldbachMod8b.Mod8bDynCfg.cProd; dsimp only [cs, b, d]
    rw [← Finset.prod_mul_distrib]; exact prod_congr rfl fun i _ => Finset.prod_insert (htb_notS i)
  have hct_prod : l.cProd ct = a * d := by
    unfold GoldbachMod8b.Mod8bDynCfg.cProd; dsimp only [ct, a, d]
    rw [← Finset.prod_mul_distrib]; exact prod_congr rfl fun i _ => Finset.prod_insert (hta_notS i)
  let st1 : l.PhysState := ⟨(vs, cs), by rw [hvs_v, hcs_prod]; dsimp only; exact_mod_cast dvd_mul_right (b * d) m⟩
  let st2 : l.PhysState := ⟨(vt, ct), by rw [hvt_v, hct_prod]; dsimp only; exact_mod_cast dvd_mul_right (a * d) r⟩
  have hinter : ∀ i : Fin l.k, (cs i).1 ∩ (ct i).1 = S i := fun i => by
    ext p; simp only [cs, ct, mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | hp, h2 | hp'⟩
      · exact absurd h2.symm (hta_ne_tb i)
      · exact hp'
      · exact hp
      · exact hp
    · intro hp; exact ⟨Or.inr hp, Or.inr hp⟩
  have hsdiff1 : ∀ i : Fin l.k, (cs i).1 \ (ct i).1 = {(tb i).1} := fun i => by
    ext p; simp only [cs, ct, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | hp, hnot⟩
      · rfl
      · exact absurd (Or.inr hp) hnot
    · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; rintro (h1 | h2)
      · exact hta_ne_tb i h1.symm
      · exact htb_notS i h2
  have hsdiff2 : ∀ i : Fin l.k, (ct i).1 \ (cs i).1 = {(ta i).1} := fun i => by
    ext p; simp only [cs, ct, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | hp, hnot⟩
      · rfl
      · exact absurd (Or.inr hp) hnot
    · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; rintro (h1 | h2)
      · exact hta_ne_tb i h1
      · exact hta_notS i h2
  have hswap : GoldbachMod8b.Mod8bDynCfg.isSwapPair cs ct := fun i => by rw [hsdiff1 i, hsdiff2 i]; simp
  have hsh : GoldbachMod8b.Mod8bDynCfg.swapSharedD cs ct = d := by
    unfold GoldbachMod8b.Mod8bDynCfg.swapSharedD; exact prod_congr rfl fun i _ => by rw [hinter i]
  have hdf1 : GoldbachMod8b.Mod8bDynCfg.swapDiffProd cs ct = b := by
    unfold GoldbachMod8b.Mod8bDynCfg.swapDiffProd; exact prod_congr rfl fun i _ => by rw [hsdiff1 i, prod_singleton]
  have hdf2 : GoldbachMod8b.Mod8bDynCfg.swapDiffProd ct cs = a := by
    unfold GoldbachMod8b.Mod8bDynCfg.swapDiffProd; exact prod_congr rfl fun i _ => by rw [hsdiff2 i, prod_singleton]
  have hf1 : l.fD st1 = star (l.α m) * l.β s := by
    unfold GoldbachMod8b.Mod8bDynCfg.fD GoldbachMod8b.Mod8bDynCfg.cV; dsimp only [st1]; rw [hvs_v]
    simp only [Int.natAbs_natCast, Complex.star_def]
    have hu := GoldbachMod8b.qay l cs m (hrough_ndvd hm1 hm_prop.2)
    rw [hcs_prod] at hu
    rw [hu.2, Nat.mul_div_cancel_left m (Nat.mul_pos hb_v.1 hd_pos)]
    rw [if_pos ⟨hvs_g, fun i => by rw [hu.1 i]; exact (mem_powersetCard.mp (cs i).2).2, dvd_mul_right _ _, hmI, hsI⟩]
  have hf2 : l.fD st2 = star (l.α r) * l.β n := by
    unfold GoldbachMod8b.Mod8bDynCfg.fD GoldbachMod8b.Mod8bDynCfg.cV; dsimp only [st2]; rw [hvt_v]
    simp only [Int.natAbs_natCast, Complex.star_def]
    have hu := GoldbachMod8b.qay l ct r (hrough_ndvd hr1 hr_prop.2)
    rw [hct_prod] at hu
    rw [hu.2, Nat.mul_div_cancel_left r (Nat.mul_pos ha_v.1 hd_pos)]
    rw [if_pos ⟨hvt_g, fun i => by rw [hu.1 i]; exact (mem_powersetCard.mp (ct i).2).2, dvd_mul_right _ _, hrI, hnI⟩]
  have hdet_vec : GoldbachQuasiRh.q21 vs.vec vt.vec = (d : ℤ) * ((b * m * n : ℤ) - (a * r * s : ℤ)) := by
    rw [hvs_v, hvt_v]; unfold GoldbachQuasiRh.q21; push_cast; ring
  have hlam : vs.1.1 = vt.1.1 :=
    (GoldbachMod8b.qh3 l hvs_g hvt_g).mpr (by rw [hdet_vec]; exact dvd_mul_of_dvd_right hdvdH _)
  obtain ⟨qH, hqH⟩ := hdvdH
  have hdet_base : GoldbachQuasiRh.q21 vs.1.2 vt.1.2 = (d : ℤ) * qH := by
    have h1 : (l.h : ℤ) * GoldbachQuasiRh.q21 vs.1.2 vt.1.2 = (l.h : ℤ) * ((d : ℤ) * qH) := by
      have hB : GoldbachQuasiRh.q21 vs.vec vt.vec = (l.h : ℤ) * GoldbachQuasiRh.q21 vs.1.2 vt.1.2 := by
        unfold GoldbachMod8b.Mod8bDynCfg.PhysBaseV.vec; rw [hlam, GoldbachMod8b.q83]
      rw [← hB, hdet_vec, hqH]; ring
    exact mul_left_cancel₀ hh0 h1
  have hdiv_eq : GoldbachQuasiRh.q21 vs.1.2 vt.1.2 / (d : ℤ) = ((b * m * n : ℤ) - (a * r * s : ℤ)) / (l.h : ℤ) := by
    have hd0 : (d : ℤ) ≠ 0 := by omega
    rw [hdet_base, hqH, Int.mul_ediv_cancel_left _ hd0, Int.mul_ediv_cancel_left _ hh0]
  have hlt_q21 : |(GoldbachQuasiRh.q21 vs.1.2 vt.1.2 / (d : ℤ) : ℝ)| < 5 * l.Y := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hR1 : (GoldbachQuasiRh.q21 vs.1.2 vt.1.2 : ℝ) / (d : ℝ) = ((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ) / (l.h : ℝ) := by
      have h1 : (GoldbachQuasiRh.q21 vs.1.2 vt.1.2 : ℝ) = (d : ℝ) * (qH : ℝ) := by exact_mod_cast hdet_base
      have h2 : ((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ) = (l.h : ℝ) * (qH : ℝ) := by exact_mod_cast hqH
      rw [h1, h2, mul_div_cancel_left₀ _ hdR, mul_div_cancel_left₀ _ hhpos.ne']
    rw [Int.cast_natCast, hR1, abs_div, abs_of_pos hhpos, div_lt_iff₀ hhpos]
    exact hlt5.trans_eq (by ring)
  refine ⟨(st1, st2), ?_, hvs_v, hvt_v, fun _ => rfl, fun _ => rfl, ?_⟩
  · unfold qe2_chowla
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, hlam, hswap,
      by rw [hsh]; exact hd_lo, by rw [hsh]; exact hd_hi,
      by rw [hsh]; exact ⟨qH, hdet_base⟩, by rw [hdf2]; exact haE, by rw [hdf1]; exact hbE,
      by rw [hsh]; exact hlt_q21⟩
    · rw [hf1]; exact mul_ne_zero (fun h0 => hαm (star_eq_zero.mp h0)) hβs
    · rw [hf2]; exact mul_ne_zero (fun h0 => hαr (star_eq_zero.mp h0)) hβn
  · unfold GoldbachMod8b.Mod8bDynCfg.TD; dsimp only [st1, st2]
    rw [if_pos ⟨hlam, hswap, by rw [hsh]; exact hd_lo, by rw [hsh]; exact hd_hi, by rw [hsh]; exact ⟨qH, hdet_base⟩⟩]
    rw [hsh, hdf1, hdf2, hf1, hf2, hdiv_eq]
    have hq2k : GoldbachMod8b.q2k l.b l.A0 l.L l.Y (((b * m * n : ℤ) - (a * r * s : ℤ)) / (l.h : ℤ)) (a : ℤ) (b : ℤ) =
        GoldbachMod8b.q6u l.b l.h l.A0 l.L l.Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) := by
      rw [GoldbachMod8b.q5j l.b l.hh hYpos, if_pos ⟨qH, hqH⟩]
    rw [hq2k, star_mul', star_star]
    have hsc := hscale d hd_pos
    unfold qd2_chowla; dsimp only
    have hring : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : ℂ,
        x1 * (x2 * x3) * (x4 * x5 * x6 * x7 * x8 * x9 * x10) * (x11 * x12) * x1 / x13 =
        (x1 * x4 * x5 * x6 * x7 * x1 / x13) * (x8 * x9 * x2 * x11 * x12 * x3 * x10) :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by ring
    have hring2 : ∀ p1 p2 q1 q2 q3 q4 q5 q6 q7 : ℂ,
        (p1 * p2) * (q1 * q2 * q3 * q4 * q5 * q6 * q7) =
        p1 * p2 * q1 * q2 * q3 * q4 * q5 * q6 * q7 :=
      fun _ _ _ _ _ _ _ _ _ => by ring
    rw [hring, hsc, hring2]

end ADouble.Min
end
