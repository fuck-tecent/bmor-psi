import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamSepCoreFI

/-!
# Type II Dispersion Seam Single-Slice QLS Bound (`TypeIIDispersionSeamSepQLSFI`)

Proves `harmonic_sum_oddSqf_le` and `seam_single_hmk_qls_bound` for a fixed `(h, m', k, e')`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real

/-! ### Section 3: Single-`t₀` QLS Bound on `seamMainSepSum` -/

lemma harmonic_sum_oddSqf_le (B : ℕ) (hB : 1 ≤ B) :
    (∑ r ∈ oddSqf B, (1 : ℝ) / (r : ℝ)) ≤ Real.log (B : ℝ) + 2 := by
  have hharm : ∀ m : ℕ, 1 ≤ m → (∑ r ∈ Finset.Icc 1 m, (1 : ℝ) / (r : ℝ)) ≤ Real.log (m : ℝ) + 1 := by
    intro m hm
    induction m with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : 1 ≤ n := by omega
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
          have h1 : (1 : ℝ) - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
            have hinv := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
            rwa [inv_div] at hinv
          have heq : (1 : ℝ) - ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 / ((n + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          linarith
        have hih := ih hn1
        linarith
  have hsub : oddSqf B ⊆ Finset.Icc 1 B := fun r hr => by
    simp only [oddSqf, Finset.mem_filter] at hr; exact hr.1
  have hle1 : (∑ r ∈ oddSqf B, (1 : ℝ) / (r : ℝ)) ≤ ∑ r ∈ Finset.Icc 1 B, (1 : ℝ) / (r : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  linarith [hharm B hB]

set_option maxHeartbeats 600000 in
/-- Single `(h, m', k, e')` QLS bound inside `seam_main_sep_single_t0_qls_bound`. -/
theorem seam_single_hmk_qls_bound {C_hb ε : ℝ} (hC_hb : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {L D p K_bad G_bad B_sq T_bad R_small R_hi B_u M D₀ J N t₀ g e e' h m' k : ℕ}
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hp : p.Prime)
    (hK : 2 ≤ K_bad) (hKp : 2 * K_bad ≤ p) (hKL : 3 * K_bad * p ≤ L)
    (hG : 1 ≤ G_bad) (hBsq : 1 ≤ B_sq) (hT : 1 ≤ T_bad)
    (hRsmall : 1 ≤ R_small) (hBu : 1 ≤ B_u)
    (hM : 1 ≤ M) (hD₀ : 1 ≤ D₀) (hD₀_le : (D₀ + 1) * (G_bad * B_sq ^ 4 * B_u) ≤ R_small)
    (hJ : 9 * (2 * M + 1) * M ^ 2 < 2 ^ J)
    (hg1 : 1 ≤ g) (hg_le : g ≤ G_bad) (hh_dvd : h ∣ g)
    (hm'_1 : 1 ≤ m') (hm'_le : m' ≤ B_sq) (hk_1 : 1 ≤ k) (hk_le : k ≤ B_sq)
    {T_ξ B_max : ℝ} (hTξ : 1 ≤ T_ξ) (hBmax_nn : 0 ≤ B_max)
    (hBmax : ∀ R : ℕ, R_small / (2 * (G_bad * B_sq ^ 4 * B_u)) ≤ R → R ≤ R_hi → 1 ≤ R →
      let L_f := 2 * M + 2
      let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
      let M_qls : ℝ := (D₀ : ℝ) +
        4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
          ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
      8 * (T_bad : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
          48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_bad : ℝ) / (R : ℝ)) * M_qls ≤ B_max)
    (hgood_t0 : ((p / K_bad : ℕ) : ℤ) ^ 2 ≤ z2NormSq (seamBasis p t₀ hp.one_le).1)
    {S : Finset (ℤ × ℤ)} (hS_lat : S ⊆ (boxPrimOdd L).filter (fun z => InCongLattice (p ^ 2) t₀ z))
    {P_uv : Finset (ℤ × ℤ)}
    (hP_uv : ∀ uv ∈ P_uv,
      let v₁ := (seamBasis p t₀ hp.one_le).1
      let v₂ := (seamBasis p t₀ hp.one_le).2
      let z := (uv.1 * v₁.1 + uv.2 * v₂.1, uv.1 * v₁.2 + uv.2 * v₂.2)
      z ∈ S ∧ seamUCoord p t₀ hp.one_le z = uv.1 ∧ seamVCoord p t₀ hp.one_le z = uv.2 ∧
      uv.1 ≠ 0 ∧ |uv.1| ≤ (M : ℤ) ∧ |uv.2| ≤ (M : ℤ) ∧ Int.gcd uv.1 uv.2 = 1 ∧ (g : ℤ) ∣ z.1)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    let v₁ := (seamBasis p t₀ hp.one_le).1
    let v₂ := (seamBasis p t₀ hp.one_le).2
    let z_of : ℤ × ℤ → ℤ × ℤ := fun uv => (uv.1 * v₁.1 + uv.2 * v₂.1, uv.1 * v₁.2 + uv.2 * v₂.2)
    let Q_div := Nat.lcm (k ^ 2) h * m' ^ 2
    ‖∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
        if z2Det uv₁ uv₂ ≠ 0 then
          let z₁ := z_of uv₁; let z₂ := z_of uv₂
          (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
            ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                r.divisors.card ≤ T_bad ∧
                Nat.gcd (r / Nat.gcd r (g * Q_div)) uv₁.1.natAbs ≤ B_u),
              if ((g * 2 ^ e' * Q_div * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                    (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
              else 0
        else 0‖ ≤
      (G_bad : ℝ) * (B_sq : ℝ) ^ 2 * (Real.log (B_u : ℝ) + 2) *
        (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
         6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
           (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
  dsimp only
  have hp1 : 1 ≤ p := hp.one_le
  set v₁ := (seamBasis p t₀ hp1).1
  set v₂ := (seamBasis p t₀ hp1).2
  set z_of : ℤ × ℤ → ℤ × ℤ := fun uv => (uv.1 * v₁.1 + uv.2 * v₂.1, uv.1 * v₁.2 + uv.2 * v₂.2)
  set Q_div := Nat.lcm (k ^ 2) h * m' ^ 2
  have hh_pos : 1 ≤ h := Nat.pos_of_dvd_of_pos hh_dvd (by omega)
  have hQdiv_pos : 1 ≤ Q_div := by
    have h1 : 1 ≤ Nat.lcm (k ^ 2) h := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by positivity) (by omega))
    exact Nat.mul_pos h1 (pow_pos hm'_1 2)
  set R1_set := (oddSqf (g * k * m')).filter (fun r₁ => r₁ ∣ (g * Q_div))
  set R3_set := oddSqf B_u
  -- Exact factorization `r_sf ↔ (r₁, r₃, r₂')`!
  have hfac_sum : (∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
        if z2Det uv₁ uv₂ ≠ 0 then
          let z₁ := z_of uv₁; let z₂ := z_of uv₂
          (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
            ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                r.divisors.card ≤ T_bad ∧
                Nat.gcd (r / Nat.gcd r (g * Q_div)) uv₁.1.natAbs ≤ B_u),
              if ((g * 2 ^ e' * Q_div * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                    (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
              else 0
        else 0) =
      ∑ r₁ ∈ R1_set, ∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃),
        let S_r3 := P_uv.filter (fun uv => (r₃ : ℤ) ∣ uv.1)
        let Q_all := g * 2 ^ e' * Q_div * r₁ * r₃
        let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
        let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
        let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
        let K_sc : ℝ := ((g * 2 ^ e * m' ^ 2 * r₁ * r₃ : ℕ) : ℝ) * (D : ℝ)
        let w_eff : ℕ → ℂ := fun r₂' =>
          if Nat.Coprime (Q_div * r₁ * r₃) r₂' ∧ (r₁ * r₃ * r₂').divisors.card ≤ T_bad then 1 else 0
        let β₁ : ℤ × ℤ → ℂ := fun uv =>
          α (z_of uv) * (seamSpinF1 g e (z_of uv) : ℂ) * (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
        let β₂ : ℤ × ℤ → ℂ := fun uv =>
          starRingEnd ℂ (α (z_of uv)) * (seamSpinF2 g e (z_of uv) : ℂ) *
            (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
        ∑ uv₁ ∈ S_r3, ∑ uv₂ ∈ S_r3,
          if z2Det uv₁ uv₂ ≠ 0 ∧ (Q_all : ℤ) ∣ z2Det uv₁ uv₂ then
            β₁ uv₁ * β₂ uv₂ *
              ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                  Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs),
                w_eff r₂' *
                ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) / (K_sc * (r₂' : ℝ))) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym (((uv₁.1 * v₁.1 + uv₁.2 * v₂.1) / (g : ℤ)) *
                    ((uv₂.1 * v₁.1 + uv₂.2 * v₂.1) / (g : ℤ))) r₂' : ℂ)
          else 0 := by
    have hRHS_sw : (∑ r₁ ∈ R1_set, ∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃),
          let S_r3 := P_uv.filter (fun uv => (r₃ : ℤ) ∣ uv.1)
          let Q_all := g * 2 ^ e' * Q_div * r₁ * r₃
          let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
          let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
          let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
          let K_sc : ℝ := ((g * 2 ^ e * m' ^ 2 * r₁ * r₃ : ℕ) : ℝ) * (D : ℝ)
          let w_eff : ℕ → ℂ := fun r₂' =>
            if Nat.Coprime (Q_div * r₁ * r₃) r₂' ∧ (r₁ * r₃ * r₂').divisors.card ≤ T_bad then 1 else 0
          let β₁ : ℤ × ℤ → ℂ := fun uv =>
            α (z_of uv) * (seamSpinF1 g e (z_of uv) : ℂ) * (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
          let β₂ : ℤ × ℤ → ℂ := fun uv =>
            starRingEnd ℂ (α (z_of uv)) * (seamSpinF2 g e (z_of uv) : ℂ) *
              (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
          ∑ uv₁ ∈ S_r3, ∑ uv₂ ∈ S_r3,
            if z2Det uv₁ uv₂ ≠ 0 ∧ (Q_all : ℤ) ∣ z2Det uv₁ uv₂ then
              β₁ uv₁ * β₂ uv₂ *
                ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                    Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs),
                  w_eff r₂' *
                  ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) / (K_sc * (r₂' : ℝ))) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (((uv₁.1 * v₁.1 + uv₁.2 * v₂.1) / (g : ℤ)) *
                      ((uv₂.1 * v₁.1 + uv₂.2 * v₂.1) / (g : ℤ))) r₂' : ℂ)
            else 0) =
        ∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
          if z2Det uv₁ uv₂ ≠ 0 then
            let z₁ := z_of uv₁; let z₂ := z_of uv₂
            (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
              ∑ r₁ ∈ R1_set, ∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃),
                if (r₃ : ℤ) ∣ uv₁.1 ∧ (r₃ : ℤ) ∣ uv₂.1 ∧
                    ((g * 2 ^ e' * Q_div * r₁ * r₃ : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                  let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
                  let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
                  let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
                  ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                      Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs ∧
                      Nat.Coprime (Q_div * r₁ * r₃) r ∧ (r₁ * r₃ * r).divisors.card ≤ T_bad),
                    ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * ((r₁ * r₃ * r₂' : ℕ) : ℝ))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) (r₁ * r₃ * r₂') : ℂ)
                else 0
          else 0 := by
      have hinner_sw : ∀ r₁ ∈ R1_set, ∀ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃),
          (let S_r3 := P_uv.filter (fun uv => (r₃ : ℤ) ∣ uv.1)
           let Q_all := g * 2 ^ e' * Q_div * r₁ * r₃
           let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
           let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
           let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
           let K_sc : ℝ := ((g * 2 ^ e * m' ^ 2 * r₁ * r₃ : ℕ) : ℝ) * (D : ℝ)
           let w_eff : ℕ → ℂ := fun r₂' =>
             if Nat.Coprime (Q_div * r₁ * r₃) r₂' ∧ (r₁ * r₃ * r₂').divisors.card ≤ T_bad then 1 else 0
           let β₁ : ℤ × ℤ → ℂ := fun uv =>
             α (z_of uv) * (seamSpinF1 g e (z_of uv) : ℂ) * (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
           let β₂ : ℤ × ℤ → ℂ := fun uv =>
             starRingEnd ℂ (α (z_of uv)) * (seamSpinF2 g e (z_of uv) : ℂ) *
               (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
           ∑ uv₁ ∈ S_r3, ∑ uv₂ ∈ S_r3,
             if z2Det uv₁ uv₂ ≠ 0 ∧ (Q_all : ℤ) ∣ z2Det uv₁ uv₂ then
               β₁ uv₁ * β₂ uv₂ *
                 ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                     Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs),
                   w_eff r₂' *
                   ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) / (K_sc * (r₂' : ℝ))) ^ 2)) : ℝ) : ℂ) *
                   (jacobiSym (((uv₁.1 * v₁.1 + uv₁.2 * v₂.1) / (g : ℤ)) *
                       ((uv₂.1 * v₁.1 + uv₂.2 * v₂.1) / (g : ℤ))) r₂' : ℂ)
             else 0) =
          ∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
            if z2Det uv₁ uv₂ ≠ 0 then
              let z₁ := z_of uv₁; let z₂ := z_of uv₂
              (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                (if (r₃ : ℤ) ∣ uv₁.1 ∧ (r₃ : ℤ) ∣ uv₂.1 ∧
                    ((g * 2 ^ e' * Q_div * r₁ * r₃ : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                  let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
                  let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
                  let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
                  ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                      Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs ∧
                      Nat.Coprime (Q_div * r₁ * r₃) r ∧ (r₁ * r₃ * r).divisors.card ≤ T_bad),
                    ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * ((r₁ * r₃ * r₂' : ℕ) : ℝ))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) (r₁ * r₃ * r₂') : ℂ)
                else 0)
            else 0 := by
        intro r₁ hr₁ r₃ hr₃
        dsimp only
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun uv₁ _ => ?_)
        by_cases h1 : (r₃ : ℤ) ∣ uv₁.1
        · rw [if_pos h1, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun uv₂ _ => ?_)
          by_cases h2 : (r₃ : ℤ) ∣ uv₂.1
          · rw [if_pos h2]
            by_cases hne : z2Det uv₁ uv₂ ≠ 0
            · rw [if_pos hne]
              by_cases hQ : ((g * 2 ^ e' * Q_div * r₁ * r₃ : ℕ) : ℤ) ∣ z2Det uv₁ uv₂
              · rw [if_pos ⟨hne, hQ⟩, if_pos ⟨h1, h2, hQ⟩]
                set Rset' := (oddSqf (R_hi / (m' ^ 2 * r₁ * r₃))).filter
                  (fun r => max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃)) ≤ r ∧
                    r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
                have hrearr : (α (z_of uv₁) * (seamSpinF1 g e (z_of uv₁) : ℂ) * (jacobiSym ((z_of uv₁).1 / (g : ℤ)) (r₁ * r₃) : ℂ)) *
                    (starRingEnd ℂ (α (z_of uv₂)) * (seamSpinF2 g e (z_of uv₂) : ℂ) * (jacobiSym ((z_of uv₂).1 / (g : ℤ)) (r₁ * r₃) : ℂ)) =
                    ((α (z_of uv₁) * (seamSpinF1 g e (z_of uv₁) : ℂ)) * (starRingEnd ℂ (α (z_of uv₂)) * (seamSpinF2 g e (z_of uv₂) : ℂ))) *
                    ((jacobiSym ((z_of uv₁).1 / (g : ℤ)) (r₁ * r₃) : ℂ) * (jacobiSym ((z_of uv₂).1 / (g : ℤ)) (r₁ * r₃) : ℂ)) := by ring
                rw [hrearr, mul_assoc, Finset.mul_sum]
                apply congrArg (fun x => (α (z_of uv₁) * (seamSpinF1 g e (z_of uv₁) : ℂ)) *
                  (starRingEnd ℂ (α (z_of uv₂)) * (seamSpinF2 g e (z_of uv₂) : ℂ)) * x)
                have hrew_r : (∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                      Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs),
                    ((jacobiSym ((z_of uv₁).1 / (g : ℤ)) (r₁ * r₃) : ℂ) * (jacobiSym ((z_of uv₂).1 / (g : ℤ)) (r₁ * r₃) : ℂ)) *
                    ((if Nat.Coprime (Q_div * r₁ * r₃) r₂' ∧ (r₁ * r₃ * r₂').divisors.card ≤ T_bad then (1 : ℂ) else 0) *
                      ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                          (((g * 2 ^ e * m' ^ 2 * r₁ * r₃ : ℕ) : ℝ) * (D : ℝ) * (r₂' : ℝ))) ^ 2)) : ℝ) : ℂ) *
                      (jacobiSym (((uv₁.1 * v₁.1 + uv₁.2 * v₂.1) / (g : ℤ)) *
                          ((uv₂.1 * v₁.1 + uv₂.2 * v₂.1) / (g : ℤ))) r₂' : ℂ))) =
                    ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                      Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs),
                      if Nat.Coprime (Q_div * r₁ * r₃) r₂' ∧ (r₁ * r₃ * r₂').divisors.card ≤ T_bad then
                        ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                            (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * ((r₁ * r₃ * r₂' : ℕ) : ℝ))) ^ 2)) : ℝ) : ℂ) *
                        (jacobiSym (((z_of uv₁).1 / (g : ℤ)) * ((z_of uv₂).1 / (g : ℤ))) (r₁ * r₃ * r₂') : ℂ)
                      else 0 := by
                  refine Finset.sum_congr rfl (fun r₂' hr₂' => ?_)
                  have hr₁_pos : 0 < r₁ := by
                    have h1 := (Finset.mem_filter.mp hr₁).1
                    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at h1; omega
                  have hr₃_pos : 0 < r₃ := by
                    have h1 := (Finset.mem_filter.mp hr₃).1
                    simp only [R3_set, oddSqf, Finset.mem_filter, Finset.mem_Icc] at h1; omega
                  have hr₂'_pos : 0 < r₂' := by
                    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂').1).1
                    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at h1; omega
                  haveI : NeZero (r₁ * r₃) := ⟨(Nat.mul_pos hr₁_pos hr₃_pos).ne'⟩
                  haveI : NeZero r₂' := ⟨hr₂'_pos.ne'⟩
                  split_ifs with hw
                  · have hden : (((g * 2 ^ e * m' ^ 2 * r₁ * r₃ : ℕ) : ℝ) * (D : ℝ) * (r₂' : ℝ)) =
                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * ((r₁ * r₃ * r₂' : ℕ) : ℝ)) := by push_cast; ring
                    have hj : (jacobiSym ((z_of uv₁).1 / (g : ℤ)) (r₁ * r₃) : ℂ) *
                        (jacobiSym ((z_of uv₂).1 / (g : ℤ)) (r₁ * r₃) : ℂ) *
                        (jacobiSym (((uv₁.1 * v₁.1 + uv₁.2 * v₂.1) / (g : ℤ)) *
                          ((uv₂.1 * v₁.1 + uv₂.2 * v₂.1) / (g : ℤ))) r₂' : ℂ) =
                        (jacobiSym (((z_of uv₁).1 / (g : ℤ)) * ((z_of uv₂).1 / (g : ℤ))) (r₁ * r₃ * r₂') : ℂ) := by
                      have hjZ : jacobiSym ((z_of uv₁).1 / (g : ℤ)) (r₁ * r₃) *
                          jacobiSym ((z_of uv₂).1 / (g : ℤ)) (r₁ * r₃) *
                          jacobiSym (((z_of uv₁).1 / (g : ℤ)) * ((z_of uv₂).1 / (g : ℤ))) r₂' =
                          jacobiSym (((z_of uv₁).1 / (g : ℤ)) * ((z_of uv₂).1 / (g : ℤ))) (r₁ * r₃ * r₂') := by
                        rw [← jacobiSym.mul_left, ← jacobiSym.mul_right]
                      have hjC : ((jacobiSym ((z_of uv₁).1 / (g : ℤ)) (r₁ * r₃) *
                          jacobiSym ((z_of uv₂).1 / (g : ℤ)) (r₁ * r₃) *
                          jacobiSym (((z_of uv₁).1 / (g : ℤ)) * ((z_of uv₂).1 / (g : ℤ))) r₂' : ℤ) : ℂ) =
                          (jacobiSym (((z_of uv₁).1 / (g : ℤ)) * ((z_of uv₂).1 / (g : ℤ))) (r₁ * r₃ * r₂') : ℂ) :=
                        congr_arg Int.cast hjZ
                      simpa only [z_of, Int.cast_mul] using hjC
                    rw [hden, ← hj]; ring
                  · ring
                rw [hrew_r, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext r; simp only [Finset.mem_filter]; tauto
              · rw [if_neg (fun hc => hQ hc.2), if_neg (fun hc => hQ hc.2.2), mul_zero]
            · rw [if_neg (fun hc => hne hc.1), if_neg hne]
          · rw [if_neg h2]; split_ifs with hne hcond
            · exact absurd hcond.2.1 h2
            · rw [mul_zero]
            · rfl
        · rw [if_neg h1]; symm; refine Finset.sum_eq_zero (fun uv₂ _ => ?_)
          split_ifs with hne hcond
          · exact absurd hcond.1 h1
          · rw [mul_zero]
          · rfl
      rw [Finset.sum_congr rfl (fun r₁ hr₁ => Finset.sum_congr rfl (fun r₃ hr₃ => hinner_sw r₁ hr₁ r₃ hr₃))]
      simp_rw [← Finset.sum_product' (s := P_uv) (t := P_uv)]
      have hsw1 : ∀ r₁ ∈ R1_set,
          (∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃), ∑ uv ∈ P_uv ×ˢ P_uv,
            if z2Det uv.1 uv.2 ≠ 0 then
              let z₁ := z_of uv.1; let z₂ := z_of uv.2
              (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                (if (r₃ : ℤ) ∣ uv.1.1 ∧ (r₃ : ℤ) ∣ uv.2.1 ∧
                    ((g * 2 ^ e' * Q_div * r₁ * r₃ : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                  let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
                  let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
                  let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
                  ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv.1 uv.2 ∧
                      Nat.Coprime r uv.1.1.natAbs ∧ Nat.Coprime r uv.2.1.natAbs ∧
                      Nat.Coprime (Q_div * r₁ * r₃) r ∧ (r₁ * r₃ * r).divisors.card ≤ T_bad),
                    ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * ((r₁ * r₃ * r₂' : ℕ) : ℝ))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) (r₁ * r₃ * r₂') : ℂ)
                else 0)
            else 0) =
          ∑ uv ∈ P_uv ×ˢ P_uv, ∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃),
            if z2Det uv.1 uv.2 ≠ 0 then
              let z₁ := z_of uv.1; let z₂ := z_of uv.2
              (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                (if (r₃ : ℤ) ∣ uv.1.1 ∧ (r₃ : ℤ) ∣ uv.2.1 ∧
                    ((g * 2 ^ e' * Q_div * r₁ * r₃ : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                  let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
                  let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
                  let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
                  ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv.1 uv.2 ∧
                      Nat.Coprime r uv.1.1.natAbs ∧ Nat.Coprime r uv.2.1.natAbs ∧
                      Nat.Coprime (Q_div * r₁ * r₃) r ∧ (r₁ * r₃ * r).divisors.card ≤ T_bad),
                    ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * ((r₁ * r₃ * r₂' : ℕ) : ℝ))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) (r₁ * r₃ * r₂') : ℂ)
                else 0)
            else 0 := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hsw1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun uv _ => ?_)
      by_cases hne : z2Det uv.1 uv.2 ≠ 0
      · rw [if_pos hne]
        have hinner : ∀ r₁ ∈ R1_set,
            (∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃),
              if z2Det uv.1 uv.2 ≠ 0 then
                let z₁ := z_of uv.1; let z₂ := z_of uv.2
                (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                  (if (r₃ : ℤ) ∣ uv.1.1 ∧ (r₃ : ℤ) ∣ uv.2.1 ∧
                      ((g * 2 ^ e' * Q_div * r₁ * r₃ : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                    let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
                    let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
                    let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
                    ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv.1 uv.2 ∧
                        Nat.Coprime r uv.1.1.natAbs ∧ Nat.Coprime r uv.2.1.natAbs ∧
                        Nat.Coprime (Q_div * r₁ * r₃) r ∧ (r₁ * r₃ * r).divisors.card ≤ T_bad),
                      ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                          (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * ((r₁ * r₃ * r₂' : ℕ) : ℝ))) ^ 2)) : ℝ) : ℂ) *
                      (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) (r₁ * r₃ * r₂') : ℂ)
                  else 0)
              else 0) =
            (α (z_of uv.1) * (seamSpinF1 g e (z_of uv.1) : ℂ)) *
              (starRingEnd ℂ (α (z_of uv.2)) * (seamSpinF2 g e (z_of uv.2) : ℂ)) *
              ∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃),
                if (r₃ : ℤ) ∣ uv.1.1 ∧ (r₃ : ℤ) ∣ uv.2.1 ∧
                    ((g * 2 ^ e' * Q_div * r₁ * r₃ : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                  let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
                  let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
                  let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
                  ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv.1 uv.2 ∧
                      Nat.Coprime r uv.1.1.natAbs ∧ Nat.Coprime r uv.2.1.natAbs ∧
                      Nat.Coprime (Q_div * r₁ * r₃) r ∧ (r₁ * r₃ * r).divisors.card ≤ T_bad),
                    ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * ((r₁ * r₃ * r₂' : ℕ) : ℝ))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (((z_of uv.1).1 / (g : ℤ)) * ((z_of uv.2).1 / (g : ℤ))) (r₁ * r₃ * r₂') : ℂ)
                else 0 := by
          intro r₁ _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun r₃ _ => by rw [if_pos hne])
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      · simp [hne]
    rw [hRHS_sw]
    refine Finset.sum_congr rfl (fun uv₁ huv₁ => Finset.sum_congr rfl (fun uv₂ huv₂ => ?_))
    have h1_ok := hP_uv uv₁ huv₁
    have h2_ok := hP_uv uv₂ huv₂
    by_cases hne : z2Det uv₁ uv₂ ≠ 0
    · rw [if_pos hne, if_pos hne]
      apply congrArg (fun x => (α (z_of uv₁) * (seamSpinF1 g e (z_of uv₁) : ℂ)) *
        (starRingEnd ℂ (α (z_of uv₂)) * (seamSpinF2 g e (z_of uv₂) : ℂ)) * x)
      set Lset := ((oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
          r.divisors.card ≤ T_bad ∧ Nat.gcd (r / Nat.gcd r (g * Q_div)) uv₁.1.natAbs ≤ B_u)).filter
        (fun r_sf => ((g * 2 ^ e' * Q_div * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂)
      rw [← Finset.sum_filter]
      let blk : (ℕ × ℕ) → Finset ℕ := fun r13 =>
        if (r13.2 : ℤ) ∣ uv₁.1 ∧ (r13.2 : ℤ) ∣ uv₂.1 ∧
            ((g * 2 ^ e' * Q_div * r13.1 * r13.2 : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
          let R_lo' := max 1 ((R_small + m' ^ 2 * r13.1 * r13.2 - 1) / (m' ^ 2 * r13.1 * r13.2))
          let R_hi' := R_hi / (m' ^ 2 * r13.1 * r13.2)
          let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
          Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
            Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs ∧
            Nat.Coprime (Q_div * r13.1 * r13.2) r ∧ (r13.1 * r13.2 * r).divisors.card ≤ T_bad)
        else ∅
      set Ridx := (R1_set ×ˢ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃)).sigma blk
      have hRHS_sig : (∑ r₁ ∈ R1_set, ∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃),
            if (r₃ : ℤ) ∣ uv₁.1 ∧ (r₃ : ℤ) ∣ uv₂.1 ∧
                ((g * 2 ^ e' * Q_div * r₁ * r₃ : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
              let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
              let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
              let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
              ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                  Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs ∧
                  Nat.Coprime (Q_div * r₁ * r₃) r ∧ (r₁ * r₃ * r).divisors.card ≤ T_bad),
                ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                    (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * ((r₁ * r₃ * r₂' : ℕ) : ℝ))) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym (((z_of uv₁).1 / (g : ℤ)) * ((z_of uv₂).1 / (g : ℤ))) (r₁ * r₃ * r₂') : ℂ)
            else 0) =
          ∑ x ∈ Ridx,
            ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * ((x.1.1 * x.1.2 * x.2 : ℕ) : ℝ))) ^ 2)) : ℝ) : ℂ) *
            (jacobiSym (((z_of uv₁).1 / (g : ℤ)) * ((z_of uv₂).1 / (g : ℤ))) (x.1.1 * x.1.2 * x.2) : ℂ) := by
        rw [Finset.sum_sigma, Finset.sum_product]
        refine Finset.sum_congr rfl (fun r₁ _ => Finset.sum_congr rfl (fun r₃ _ => ?_))
        dsimp only [blk]; split_ifs <;> simp
      rw [hRHS_sig]
      refine (Finset.sum_bij (fun x _ => x.1.1 * x.1.2 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hx13, hxr2⟩
        rcases Finset.mem_product.mp hx13 with ⟨hr1, hr3⟩
        have hr1_m := Finset.mem_filter.mp hr1
        have hr3_m := Finset.mem_filter.mp hr3
        have hcond : (x.1.2 : ℤ) ∣ uv₁.1 ∧ (x.1.2 : ℤ) ∣ uv₂.1 ∧
            ((g * 2 ^ e' * Q_div * x.1.1 * x.1.2 : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ := by
          by_contra hc
          have hemp : blk x.1 = ∅ := if_neg hc
          rw [hemp] at hxr2
          exact Finset.notMem_empty _ hxr2
        have hblk_eq : blk x.1 =
            ((oddSqf (R_hi / (m' ^ 2 * x.1.1 * x.1.2))).filter (fun r =>
              max 1 ((R_small + m' ^ 2 * x.1.1 * x.1.2 - 1) / (m' ^ 2 * x.1.1 * x.1.2)) ≤ r ∧
              r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)).filter (fun r : ℕ =>
              (r : ℤ) ∣ z2Det uv₁ uv₂ ∧ Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs ∧
              Nat.Coprime (Q_div * x.1.1 * x.1.2) r ∧ (x.1.1 * x.1.2 * r).divisors.card ≤ T_bad) :=
          if_pos hcond
        rw [hblk_eq] at hxr2
        simp only [Finset.mem_filter] at hxr2
        rcases hxr2 with ⟨⟨hr2_os, hr2_lo, _, hr2_cg⟩, hr2_det, hr2_cu1, _, hr2_cQ, htau_tot⟩
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hr2_os
        have hr1_os := hr1_m.1; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hr1_os
        have hr3_os := hr3_m.1; simp only [R3_set, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hr3_os
        have hcop13 : Nat.Coprime x.1.1 x.1.2 := hr3_m.2.coprime_dvd_left hr1_m.2
        have hcop12 : Nat.Coprime x.1.1 x.2 := hr2_cQ.coprime_dvd_left ((dvd_mul_left x.1.1 Q_div).trans (dvd_mul_right _ x.1.2))
        have hcop32 : Nat.Coprime x.1.2 x.2 := hr2_cQ.coprime_dvd_left (dvd_mul_left x.1.2 (Q_div * x.1.1))
        have hsqf_tot : Squarefree (x.1.1 * x.1.2 * x.2) :=
          (Nat.squarefree_mul (hcop12.mul_left hcop32)).mpr ⟨(Nat.squarefree_mul hcop13).mpr ⟨hr1_os.2.2, hr3_os.2.2⟩, hr2_os.2.2⟩
        have hodd_tot : Odd (x.1.1 * x.1.2 * x.2) := (hr1_os.2.1.mul hr3_os.2.1).mul hr2_os.2.1
        have hhi_tot : m' ^ 2 * (x.1.1 * x.1.2 * x.2) ≤ R_hi := by
          calc m' ^ 2 * (x.1.1 * x.1.2 * x.2) = m' ^ 2 * x.1.1 * x.1.2 * x.2 := by ring
            _ ≤ m' ^ 2 * x.1.1 * x.1.2 * (R_hi / (m' ^ 2 * x.1.1 * x.1.2)) := Nat.mul_le_mul_left _ hr2_os.1.2
            _ ≤ R_hi := Nat.mul_div_le _ _
        have hlo_tot : R_small ≤ m' ^ 2 * (x.1.1 * x.1.2 * x.2) := by
          have hM_pos' : 1 ≤ m' ^ 2 * x.1.1 * x.1.2 :=
            Nat.mul_pos (Nat.mul_pos (pow_pos hm'_1 2) hr1_os.1.1) hr3_os.1.1
          have hge : (R_small + m' ^ 2 * x.1.1 * x.1.2 - 1) / (m' ^ 2 * x.1.1 * x.1.2) ≤ x.2 := (le_max_right _ _).trans hr2_lo
          have h2 : R_small ≤ m' ^ 2 * x.1.1 * x.1.2 *
              ((R_small + m' ^ 2 * x.1.1 * x.1.2 - 1) / (m' ^ 2 * x.1.1 * x.1.2)) := by
            have hdm := Nat.div_add_mod (R_small + m' ^ 2 * x.1.1 * x.1.2 - 1) (m' ^ 2 * x.1.1 * x.1.2)
            have hml := Nat.mod_lt (R_small + m' ^ 2 * x.1.1 * x.1.2 - 1) hM_pos'
            omega
          calc R_small ≤ m' ^ 2 * x.1.1 * x.1.2 * x.2 := h2.trans (Nat.mul_le_mul_left _ hge)
            _ = m' ^ 2 * (x.1.1 * x.1.2 * x.2) := by ring
        have hcop_gQ_r2 : Nat.Coprime (g * Q_div) x.2 :=
          hr2_cg.mul_left (hr2_cQ.coprime_dvd_left ((dvd_mul_right Q_div x.1.1).trans (dvd_mul_right _ x.1.2)))
        have hr1_rec : Nat.gcd (x.1.1 * x.1.2 * x.2) (g * Q_div) = x.1.1 := by
          rw [mul_assoc, Nat.Coprime.gcd_mul_right_cancel x.1.1 (hr3_m.2.symm.mul_left hcop_gQ_r2.symm),
            Nat.gcd_eq_left hr1_m.2]
        have hr3_rec : Nat.gcd (x.1.1 * x.1.2 * x.2 / Nat.gcd (x.1.1 * x.1.2 * x.2) (g * Q_div)) uv₁.1.natAbs = x.1.2 := by
          rw [hr1_rec, mul_assoc, Nat.mul_div_cancel_left _ (by have := hr1_os.1.1; omega),
            Nat.Coprime.gcd_mul_right_cancel x.1.2 hr2_cu1, Nat.gcd_eq_left (Int.natCast_dvd.mp hcond.1)]
        have hdvd_tot : ((g * 2 ^ e' * Q_div * (x.1.1 * x.1.2 * x.2) : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ := by
          have hcop_all : Nat.Coprime (g * 2 ^ e' * Q_div * x.1.1 * x.1.2) x.2 := by
            have h2 : Nat.Coprime (2 ^ e') x.2 := (Nat.coprime_two_left.mpr hr2_os.2.1).pow_left e'
            have hQ' : Nat.Coprime Q_div x.2 := hr2_cQ.coprime_dvd_left
              ((dvd_mul_right Q_div x.1.1).trans (dvd_mul_right _ x.1.2))
            exact (((hr2_cg.mul_left h2).mul_left hQ').mul_left hcop12).mul_left hcop32
          have hid : g * 2 ^ e' * Q_div * (x.1.1 * x.1.2 * x.2) = (g * 2 ^ e' * Q_div * x.1.1 * x.1.2) * x.2 := by ring
          rw [hid, Int.natCast_dvd]
          exact hcop_all.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hcond.2.2) (Int.natCast_dvd.mp hr2_det)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hlo_tot, hhi_tot, htau_tot, hr3_rec.symm ▸ hr3_os.1.2⟩, hdvd_tot⟩
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
        have h1_tot : 1 ≤ x.1.1 * x.1.2 * x.2 := Nat.mul_pos (Nat.mul_pos hr1_os.1.1 hr3_os.1.1) hr2_os.1.1
        have hle_Rhi : x.1.1 * x.1.2 * x.2 ≤ R_hi := by
          have : 1 * (x.1.1 * x.1.2 * x.2) ≤ m' ^ 2 * (x.1.1 * x.1.2 * x.2) := Nat.mul_le_mul_right _ (by nlinarith)
          omega
        exact ⟨⟨h1_tot, hle_Rhi⟩, hodd_tot, hsqf_tot⟩
      · intro x hx y hy heq
        have hrec_x : ∀ z ∈ Ridx,
            z.1.1 = Nat.gcd (z.1.1 * z.1.2 * z.2) (g * Q_div) ∧
            z.1.2 = Nat.gcd ((z.1.1 * z.1.2 * z.2) / z.1.1) uv₁.1.natAbs ∧
            z.2 = (z.1.1 * z.1.2 * z.2) / (z.1.1 * z.1.2) := by
          intro z hz
          rcases Finset.mem_sigma.mp hz with ⟨hz13, hzr2⟩
          rcases Finset.mem_product.mp hz13 with ⟨hr1, hr3⟩
          have hr1_m := Finset.mem_filter.mp hr1
          have hr3_m := Finset.mem_filter.mp hr3
          have hcond : (z.1.2 : ℤ) ∣ uv₁.1 ∧ (z.1.2 : ℤ) ∣ uv₂.1 ∧
              ((g * 2 ^ e' * Q_div * z.1.1 * z.1.2 : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ := by
            by_contra hc
            have hemp : blk z.1 = ∅ := if_neg hc
            rw [hemp] at hzr2
            exact Finset.notMem_empty _ hzr2
          have hblk_eq : blk z.1 =
              ((oddSqf (R_hi / (m' ^ 2 * z.1.1 * z.1.2))).filter (fun r =>
                max 1 ((R_small + m' ^ 2 * z.1.1 * z.1.2 - 1) / (m' ^ 2 * z.1.1 * z.1.2)) ≤ r ∧
                r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)).filter (fun r : ℕ =>
                (r : ℤ) ∣ z2Det uv₁ uv₂ ∧ Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs ∧
                Nat.Coprime (Q_div * z.1.1 * z.1.2) r ∧ (z.1.1 * z.1.2 * r).divisors.card ≤ T_bad) :=
            if_pos hcond
          rw [hblk_eq] at hzr2
          simp only [Finset.mem_filter] at hzr2
          have hr1_pos : 0 < z.1.1 := by have := hr1_m.1; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; omega
          have hr3_pos : 0 < z.1.2 := by have := hr3_m.1; simp only [R3_set, oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; omega
          have hcop_gQ_r2 : Nat.Coprime (g * Q_div) z.2 :=
            hzr2.1.2.2.2.mul_left (hzr2.2.2.2.2.1.coprime_dvd_left
              ((dvd_mul_right Q_div z.1.1).trans (dvd_mul_right _ z.1.2)))
          have h1 : z.1.1 = Nat.gcd (z.1.1 * z.1.2 * z.2) (g * Q_div) := by
            rw [mul_assoc, Nat.Coprime.gcd_mul_right_cancel z.1.1 (hr3_m.2.symm.mul_left hcop_gQ_r2.symm),
              Nat.gcd_eq_left hr1_m.2]
          have h2 : z.1.2 = Nat.gcd ((z.1.1 * z.1.2 * z.2) / z.1.1) uv₁.1.natAbs := by
            rw [mul_assoc, Nat.mul_div_cancel_left _ hr1_pos, Nat.Coprime.gcd_mul_right_cancel z.1.2 hzr2.2.2.1,
              Nat.gcd_eq_left (Int.natCast_dvd.mp hcond.1)]
          have h3 : z.2 = (z.1.1 * z.1.2 * z.2) / (z.1.1 * z.1.2) := by
            rw [Nat.mul_div_cancel_left _ (Nat.mul_pos hr1_pos hr3_pos)]
          exact ⟨h1, h2, h3⟩
        have rx := hrec_x x hx; have ry := hrec_x y hy
        have h1 : x.1.1 = y.1.1 := by rw [rx.1, ry.1, heq]
        have h2 : x.1.2 = y.1.2 := by rw [rx.2.1, ry.2.1, heq, h1]
        have h3 : x.2 = y.2 := by rw [rx.2.2, ry.2.2, heq, h1, h2]
        exact Sigma.ext (Prod.ext h1 h2) (heq_of_eq h3)
      · intro r_sf hr_sf
        rcases Finset.mem_filter.mp hr_sf with ⟨hr_cand, hdvd_rsf⟩
        rcases Finset.mem_filter.mp hr_cand with ⟨hr_os, hr_lo, hr_hi, hr_tau, hr3_le_Bu⟩
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hr_os
        set r₁ := Nat.gcd r_sf (g * Q_div)
        set r_rest := r_sf / r₁
        set r₃ := Nat.gcd r_rest uv₁.1.natAbs
        set r₂' := r_rest / r₃
        have hr1_dvd_rsf : r₁ ∣ r_sf := Nat.gcd_dvd_left _ _
        have hr1_dvd_gQ : r₁ ∣ (g * Q_div) := Nat.gcd_dvd_right _ _
        have hr_sf_eq1 : r₁ * r_rest = r_sf := Nat.mul_div_cancel' hr1_dvd_rsf
        have hsqf_r1 : Squarefree r₁ := hr_os.2.2.squarefree_of_dvd hr1_dvd_rsf
        have hsqf_rest : Squarefree r_rest := hr_os.2.2.squarefree_of_dvd ⟨r₁, by rw [mul_comm, hr_sf_eq1]⟩
        have hcop_rest_gQ : Nat.Coprime r_rest (g * Q_div) := by
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
          obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
          have hqr : q ∣ r_rest := hqd.trans (Nat.gcd_dvd_left _ _)
          have hq_r1 : q ∣ r₁ := Nat.dvd_gcd (hqr.trans ⟨r₁, by rw [mul_comm, hr_sf_eq1]⟩) (hqd.trans (Nat.gcd_dvd_right _ _))
          exact hq.not_isUnit (hr_os.2.2 q (by rw [← hr_sf_eq1]; exact mul_dvd_mul hq_r1 hqr))
        have hr3_dvd_rest : r₃ ∣ r_rest := Nat.gcd_dvd_left _ _
        have hr_rest_eq : r₃ * r₂' = r_rest := Nat.mul_div_cancel' hr3_dvd_rest
        have hprod_eq : r₁ * r₃ * r₂' = r_sf := by rw [mul_assoc, hr_rest_eq, hr_sf_eq1]
        have hr_rest_det : (r_rest : ℤ) ∣ z2Det uv₁ uv₂ :=
          (Int.natCast_dvd.mpr ⟨g * 2 ^ e' * Q_div * r₁, by
            calc g * 2 ^ e' * Q_div * r_sf = g * 2 ^ e' * Q_div * (r₁ * r_rest) := by rw [hr_sf_eq1]
              _ = r_rest * (g * 2 ^ e' * Q_div * r₁) := by ring⟩).trans hdvd_rsf
        have hr3_eq_u2 : r₃ = Nat.gcd r_rest uv₂.1.natAbs :=
          seam_sqf_gcd_u_eq hsqf_rest h1_ok.2.2.2.2.2.2.1 h2_ok.2.2.2.2.2.2.1 hr_rest_det
        have hr1_dvd_gkm : r₁ ∣ (g * k * m') := by
          have hpos_gkm : g * k * m' ≠ 0 := by positivity
          have hr1_ne : r₁ ≠ 0 := hsqf_r1.ne_zero
          rw [← Nat.factorization_le_iff_dvd hr1_ne hpos_gkm]
          intro q
          by_cases hq : q.Prime
          · by_cases hqr1 : q ∣ r₁
            · have hle1 : r₁.factorization q ≤ 1 := by
                by_contra hgt
                have hq2 : q ^ 2 ∣ r₁ := (Nat.Prime.pow_dvd_iff_le_factorization hq hr1_ne).mpr (by omega)
                exact hq.not_isUnit (hsqf_r1 q (by simpa [sq] using hq2))
              have hqgQ : q ∣ g * (k ^ 2 * h * m' ^ 2) :=
                hqr1.trans (hr1_dvd_gQ.trans (mul_dvd_mul_left g (mul_dvd_mul_right (Nat.lcm_dvd_mul (k ^ 2) h) (m' ^ 2))))
              have hqgkm : q ∣ g * k * m' := by
                rcases hq.dvd_mul.mp hqgQ with hqg | hqrest
                · exact hqg.trans ((dvd_mul_right g k).trans (dvd_mul_right _ m'))
                · rcases hq.dvd_mul.mp hqrest with hqkh | hqm2
                  · rcases hq.dvd_mul.mp hqkh with hqk2 | hqh
                    · exact (hq.dvd_of_dvd_pow hqk2).trans ((dvd_mul_left k g).trans (dvd_mul_right _ m'))
                    · exact (hqh.trans hh_dvd).trans ((dvd_mul_right g k).trans (dvd_mul_right _ m'))
                  · exact (hq.dvd_of_dvd_pow hqm2).trans (dvd_mul_left m' (g * k))
              have hge1 : 1 ≤ (g * k * m').factorization q :=
                (Nat.Prime.pow_dvd_iff_le_factorization hq hpos_gkm).mp (by simpa using hqgkm)
              omega
            · have h0 : r₁.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqr1; omega
          · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
        have hr1_mem : r₁ ∈ R1_set := by
          refine Finset.mem_filter.mpr ⟨?_, hr1_dvd_gQ⟩
          simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨Nat.pos_of_ne_zero hsqf_r1.ne_zero, Nat.le_of_dvd (by positivity) hr1_dvd_gkm⟩,
            (Nat.odd_mul.mp (hr_sf_eq1 ▸ hr_os.2.1)).1, hsqf_r1⟩
        have hodd_rest : Odd r_rest := (Nat.odd_mul.mp (hr_sf_eq1 ▸ hr_os.2.1)).2
        have hr3_mem : r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃) := by
          refine Finset.mem_filter.mpr ⟨?_, hcop_rest_gQ.symm.coprime_dvd_right hr3_dvd_rest⟩
          simp only [R3_set, oddSqf, Finset.mem_filter, Finset.mem_Icc]
          have hsq3 : Squarefree r₃ := hsqf_rest.squarefree_of_dvd hr3_dvd_rest
          exact ⟨⟨Nat.pos_of_ne_zero hsq3.ne_zero, hr3_le_Bu⟩,
            (Nat.odd_mul.mp (hr_rest_eq ▸ hodd_rest)).1, hsq3⟩
        have hcop_r2_u : ∀ (u : ℕ), r₃ = Nat.gcd r_rest u → Nat.Coprime r₂' u := by
          intro u hu_eq
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
          obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
          have hq2' : q ∣ r₂' := hqd.trans (Nat.gcd_dvd_left _ _)
          have hq_r3 : q ∣ r₃ := hu_eq.symm ▸ Nat.dvd_gcd (hq2'.trans ⟨r₃, by rw [mul_comm, hr_rest_eq]⟩) (hqd.trans (Nat.gcd_dvd_right _ _))
          exact hq.not_isUnit (hsqf_rest q (by rw [← hr_rest_eq]; exact mul_dvd_mul hq_r3 hq2'))
        have hcop_r2_r1 : Nat.Coprime r₁ r₂' :=
          (hcop_rest_gQ.symm.coprime_dvd_left hr1_dvd_gQ).coprime_dvd_right ⟨r₃, by rw [mul_comm, hr_rest_eq]⟩
        have hcop_r2_r3 : Nat.Coprime r₃ r₂' := (Nat.squarefree_mul_iff.mp (hr_rest_eq.symm ▸ hsqf_rest)).1
        have hcop_r2_g : Nat.Coprime g r₂' :=
          (hcop_rest_gQ.symm.coprime_dvd_left (dvd_mul_right g Q_div)).coprime_dvd_right ⟨r₃, by rw [mul_comm, hr_rest_eq]⟩
        have hcop_r2_Q : Nat.Coprime (Q_div * r₁ * r₃) r₂' :=
          (((hcop_rest_gQ.symm.coprime_dvd_left (dvd_mul_left Q_div g)).coprime_dvd_right ⟨r₃, by rw [mul_comm, hr_rest_eq]⟩).mul_left
            hcop_r2_r1).mul_left hcop_r2_r3
        have hcond_13 : (r₃ : ℤ) ∣ uv₁.1 ∧ (r₃ : ℤ) ∣ uv₂.1 ∧
            ((g * 2 ^ e' * Q_div * r₁ * r₃ : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ :=
          ⟨Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _),
           Int.natCast_dvd.mpr (hr3_eq_u2.symm ▸ Nat.gcd_dvd_right _ _),
           (Int.natCast_dvd.mpr ⟨r₂', by calc g * 2 ^ e' * Q_div * r_sf = g * 2 ^ e' * Q_div * (r₁ * r₃ * r₂') := by rw [hprod_eq]
              _ = g * 2 ^ e' * Q_div * r₁ * r₃ * r₂' := by ring⟩).trans hdvd_rsf⟩
        refine ⟨⟨(r₁, r₃), r₂'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hr1_mem, hr3_mem⟩, ?_⟩, hprod_eq⟩
        dsimp only [blk]; rw [if_pos hcond_13]; simp only [Finset.mem_filter]
        have hsq2' : Squarefree r₂' := hsqf_rest.squarefree_of_dvd ⟨r₃, by rw [mul_comm, hr_rest_eq]⟩
        have hr2'_pos : 1 ≤ r₂' := Nat.pos_of_ne_zero hsq2'.ne_zero
        have hr2'_odd : Odd r₂' := (Nat.odd_mul.mp (hr_rest_eq ▸ hodd_rest)).2
        have hM_pos' : 0 < m' ^ 2 * r₁ * r₃ := by
          have := Nat.pos_of_ne_zero hsqf_r1.ne_zero
          have := Nat.pos_of_ne_zero (hsqf_rest.squarefree_of_dvd hr3_dvd_rest).ne_zero
          positivity
        have hr2'_le : r₂' ≤ R_hi / (m' ^ 2 * r₁ * r₃) :=
          (Nat.le_div_iff_mul_le hM_pos').mpr (by
            calc r₂' * (m' ^ 2 * r₁ * r₃) = m' ^ 2 * r_sf := by rw [← hprod_eq]; ring
              _ ≤ R_hi := hr_hi)
        have hr2'_lo : max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃)) ≤ r₂' := by
          refine max_le hr2'_pos ?_
          rw [Nat.div_le_iff_le_mul_add_pred hM_pos']
          have h1 : R_small ≤ m' ^ 2 * r₁ * r₃ * r₂' := by
            calc R_small ≤ m' ^ 2 * r_sf := hr_lo
              _ = m' ^ 2 * r₁ * r₃ * r₂' := by rw [← hprod_eq]; ring
          have hM1 : 1 ≤ m' ^ 2 * r₁ * r₃ := hM_pos'
          calc R_small + m' ^ 2 * r₁ * r₃ - 1
              = R_small + (m' ^ 2 * r₁ * r₃ - 1) := by omega
            _ ≤ m' ^ 2 * r₁ * r₃ * r₂' + (m' ^ 2 * r₁ * r₃ - 1) := Nat.add_le_add_right h1 _
        have hr2'_tau : r₂'.divisors.card ≤ T_bad :=
          (Finset.card_le_card (Nat.divisors_subset_of_dvd hr_os.2.2.ne_zero
            ⟨r₁ * r₃, by rw [mul_comm, hprod_eq]⟩)).trans hr_tau
        have hr2'_det : (r₂' : ℤ) ∣ z2Det uv₁ uv₂ :=
          (Int.natCast_dvd.mpr ⟨r₃, (mul_comm r₃ r₂' ▸ hr_rest_eq).symm⟩).trans hr_rest_det
        refine ⟨⟨?_, hr2'_lo, hr2'_tau, hcop_r2_g⟩, hr2'_det,
          hcop_r2_u uv₁.1.natAbs rfl, hcop_r2_u uv₂.1.natAbs hr3_eq_u2,
          hcop_r2_Q, hprod_eq.symm ▸ hr_tau⟩
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hr2'_pos, hr2'_le⟩, hr2'_odd, hsq2'⟩
    · rw [if_neg hne, if_neg hne]
  rw [hfac_sum]
  -- Now apply `seam_box_full_swapped_bilinear_le` to each `(r₁, r₃)` and sum!
  refine (norm_sum_le _ _).trans ?_
  have hper_r1 : ∀ r₁ ∈ R1_set,
      ‖∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃),
        let S_r3 := P_uv.filter (fun uv => (r₃ : ℤ) ∣ uv.1)
        let Q_all := g * 2 ^ e' * Q_div * r₁ * r₃
        let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
        let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
        let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
        let K_sc : ℝ := ((g * 2 ^ e * m' ^ 2 * r₁ * r₃ : ℕ) : ℝ) * (D : ℝ)
        let w_eff : ℕ → ℂ := fun r₂' =>
          if Nat.Coprime (Q_div * r₁ * r₃) r₂' ∧ (r₁ * r₃ * r₂').divisors.card ≤ T_bad then 1 else 0
        let β₁ : ℤ × ℤ → ℂ := fun uv =>
          α (z_of uv) * (seamSpinF1 g e (z_of uv) : ℂ) * (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
        let β₂ : ℤ × ℤ → ℂ := fun uv =>
          starRingEnd ℂ (α (z_of uv)) * (seamSpinF2 g e (z_of uv) : ℂ) *
            (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
        ∑ uv₁ ∈ S_r3, ∑ uv₂ ∈ S_r3,
          if z2Det uv₁ uv₂ ≠ 0 ∧ (Q_all : ℤ) ∣ z2Det uv₁ uv₂ then
            β₁ uv₁ * β₂ uv₂ *
              ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                  Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs),
                w_eff r₂' *
                ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) / (K_sc * (r₂' : ℝ))) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym (((uv₁.1 * v₁.1 + uv₁.2 * v₂.1) / (g : ℤ)) *
                    ((uv₂.1 * v₁.1 + uv₂.2 * v₂.1) / (g : ℤ))) r₂' : ℂ)
          else 0‖ ≤
      (Real.log (B_u : ℝ) + 2) *
        (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
         6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
           (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
    intro r₁ hr₁
    have hr1_os := (Finset.mem_filter.mp hr₁).1
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hr1_os
    have hr1_pos : 1 ≤ r₁ := hr1_os.1.1
    have hr1_le : r₁ ≤ G_bad * B_sq ^ 2 := by
      have h1 : g * k * m' ≤ G_bad * B_sq * B_sq :=
        Nat.mul_le_mul (Nat.mul_le_mul hg_le hk_le) hm'_le
      calc r₁ ≤ g * k * m' := hr1_os.1.2
        _ ≤ G_bad * B_sq * B_sq := h1
        _ = G_bad * B_sq ^ 2 := by ring
    refine (norm_sum_le _ _).trans ?_
    have hper_r3 : ∀ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃),
        ‖let S_r3 := P_uv.filter (fun uv => (r₃ : ℤ) ∣ uv.1)
         let Q_all := g * 2 ^ e' * Q_div * r₁ * r₃
         let R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
         let R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
         let Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
         let K_sc : ℝ := ((g * 2 ^ e * m' ^ 2 * r₁ * r₃ : ℕ) : ℝ) * (D : ℝ)
         let w_eff : ℕ → ℂ := fun r₂' =>
           if Nat.Coprime (Q_div * r₁ * r₃) r₂' ∧ (r₁ * r₃ * r₂').divisors.card ≤ T_bad then 1 else 0
         let β₁ : ℤ × ℤ → ℂ := fun uv =>
           α (z_of uv) * (seamSpinF1 g e (z_of uv) : ℂ) * (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
         let β₂ : ℤ × ℤ → ℂ := fun uv =>
           starRingEnd ℂ (α (z_of uv)) * (seamSpinF2 g e (z_of uv) : ℂ) *
             (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
         ∑ uv₁ ∈ S_r3, ∑ uv₂ ∈ S_r3,
           if z2Det uv₁ uv₂ ≠ 0 ∧ (Q_all : ℤ) ∣ z2Det uv₁ uv₂ then
             β₁ uv₁ * β₂ uv₂ *
               ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                   Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs),
                 w_eff r₂' *
                 ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) / (K_sc * (r₂' : ℝ))) ^ 2)) : ℝ) : ℂ) *
                 (jacobiSym (((uv₁.1 * v₁.1 + uv₁.2 * v₂.1) / (g : ℤ)) *
                     ((uv₂.1 * v₁.1 + uv₂.2 * v₂.1) / (g : ℤ))) r₂' : ℂ)
           else 0‖ ≤
        ((1 : ℝ) / (r₃ : ℝ)) *
          (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
           6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
             (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
      intro r₃ hr₃
      dsimp only
      have hr3_os := (Finset.mem_filter.mp hr₃).1
      simp only [R3_set, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hr3_os
      have hr3_pos : 1 ≤ r₃ := hr3_os.1.1
      have hr3_le : r₃ ≤ B_u := hr3_os.1.2
      set S_r3 := P_uv.filter (fun uv => (r₃ : ℤ) ∣ uv.1)
      set Q_all := g * 2 ^ e' * Q_div * r₁ * r₃
      set R_lo' := max 1 ((R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃))
      set R_hi' := R_hi / (m' ^ 2 * r₁ * r₃)
      set Rset' := (oddSqf R_hi').filter (fun r => R_lo' ≤ r ∧ r.divisors.card ≤ T_bad ∧ Nat.Coprime g r)
      set K_sc : ℝ := ((g * 2 ^ e * m' ^ 2 * r₁ * r₃ : ℕ) : ℝ) * (D : ℝ)
      set w_eff : ℕ → ℂ := fun r₂' =>
        if Nat.Coprime (Q_div * r₁ * r₃) r₂' ∧ (r₁ * r₃ * r₂').divisors.card ≤ T_bad then 1 else 0
      set β₁ : ℤ × ℤ → ℂ := fun uv =>
        α (z_of uv) * (seamSpinF1 g e (z_of uv) : ℂ) * (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
      set β₂ : ℤ × ℤ → ℂ := fun uv =>
        starRingEnd ℂ (α (z_of uv)) * (seamSpinF2 g e (z_of uv) : ℂ) *
          (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℂ)
      by_cases hR_ok : R_lo' ≤ R_hi'
      · have hM_prod_le : m' ^ 2 * r₁ * r₃ ≤ G_bad * B_sq ^ 4 * B_u := by
          have hm2 : m' ^ 2 ≤ B_sq ^ 2 := Nat.pow_le_pow_left hm'_le 2
          calc m' ^ 2 * r₁ * r₃ ≤ B_sq ^ 2 * (G_bad * B_sq ^ 2) * B_u :=
                Nat.mul_le_mul (Nat.mul_le_mul hm2 hr1_le) hr3_le
            _ = G_bad * B_sq ^ 4 * B_u := by ring
        have hM_prod_pos : 1 ≤ m' ^ 2 * r₁ * r₃ :=
          Nat.mul_pos (Nat.mul_pos (pow_pos hm'_1 2) hr1_pos) hr3_pos
        have hRlo_ge : R_small / (G_bad * B_sq ^ 4 * B_u) ≤ R_lo' := by
          have h1 : R_small / (G_bad * B_sq ^ 4 * B_u) ≤ R_small / (m' ^ 2 * r₁ * r₃) :=
            Nat.div_le_div_left hM_prod_le hM_prod_pos
          have h2 : R_small / (m' ^ 2 * r₁ * r₃) ≤ (R_small + m' ^ 2 * r₁ * r₃ - 1) / (m' ^ 2 * r₁ * r₃) :=
            Nat.div_le_div_right (by omega)
          exact (h1.trans h2).trans (le_max_right _ _)
        have hD0_ok : D₀ ≤ R_lo' := by
          have hdiv1 : D₀ + 1 ≤ R_small / (G_bad * B_sq ^ 4 * B_u) :=
            (Nat.le_div_iff_mul_le (by positivity)).mpr hD₀_le
          omega
        have hBmax_sub : ∀ R : ℕ, R_lo' / 2 ≤ R → R ≤ R_hi' → 1 ≤ R →
            let L_f := 2 * M + 2
            let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
            let M_qls : ℝ := (D₀ : ℝ) +
              4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
                ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
            8 * (T_bad : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
                48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
            4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_bad : ℝ) / (R : ℝ)) * M_qls ≤ B_max := by
          intro R hR1 hR2 hRpos
          have hRlo_half : R_small / (2 * (G_bad * B_sq ^ 4 * B_u)) ≤ R_lo' / 2 := by
            rw [mul_comm 2, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right hRlo_ge
          exact hBmax R (hRlo_half.trans hR1) (hR2.trans (Nat.div_le_self _ _)) hRpos
        have hS_r3_ok : ∀ uv ∈ S_r3, uv.1 ≠ 0 ∧ |uv.1| ≤ (M : ℤ) ∧ |uv.2| ≤ (M : ℤ) ∧
            Int.gcd uv.1 uv.2 = 1 ∧ (g : ℤ) ∣ (uv.1 * v₁.1 + uv.2 * v₂.1) := by
          intro uv huv
          have hok := hP_uv uv (Finset.mem_filter.mp huv).1
          exact ⟨hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2⟩
        have hβ1_le : ∀ uv, ‖β₁ uv‖ ≤ 1 := by
          intro uv; dsimp only [β₁]; rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
          have h1 := hα (z_of uv); have h2 := seamSpinF1_abs_le_one g e (z_of uv)
          have h3 : |(jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) with h | h | h <;> (rw [h]; norm_num)
          have h12 : ‖α (z_of uv)‖ * |(seamSpinF1 g e (z_of uv) : ℝ)| ≤ 1 := by
            nlinarith [norm_nonneg (α (z_of uv)), abs_nonneg (seamSpinF1 g e (z_of uv) : ℝ)]
          nlinarith [abs_nonneg (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℝ),
            mul_nonneg (norm_nonneg (α (z_of uv))) (abs_nonneg (seamSpinF1 g e (z_of uv) : ℝ))]
        have hβ2_le : ∀ uv, ‖β₂ uv‖ ≤ 1 := by
          intro uv; dsimp only [β₂]; rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_intCast, Complex.norm_intCast]
          have h1 := hα (z_of uv); have h2 := seamSpinF2_abs_le_one g e (z_of uv)
          have h3 : |(jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) with h | h | h <;> (rw [h]; norm_num)
          have h12 : ‖α (z_of uv)‖ * |(seamSpinF2 g e (z_of uv) : ℝ)| ≤ 1 := by
            nlinarith [norm_nonneg (α (z_of uv)), abs_nonneg (seamSpinF2 g e (z_of uv) : ℝ)]
          nlinarith [abs_nonneg (jacobiSym ((z_of uv).1 / (g : ℤ)) (r₁ * r₃) : ℝ),
            mul_nonneg (norm_nonneg (α (z_of uv))) (abs_nonneg (seamSpinF2 g e (z_of uv) : ℝ))]
        have hw_le : ∀ r, ‖w_eff r‖ ≤ 1 := fun r => by dsimp only [w_eff]; split_ifs <;> norm_num
        have hbox := seam_box_full_swapped_bilinear_le (T_τ := T_bad) (Q := Q_all) (N := N)
          hC_hb hε hPrimal hM (le_max_left _ _) hR_ok hD₀ hD0_ok hg1 hJ hTξ
          (by positivity : 0 < K_sc) hBmax_nn hBmax_sub v₁ v₂ hS_r3_ok hβ1_le hβ2_le hw_le
        -- Bound `S_r3.card` via `card_good_t0_u_dvd_le`!
        have hSr3_card : (S_r3.card : ℝ) ≤ 28 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ)) := by
          have hinj : S_r3.card ≤ (S.filter (fun z => seamUCoord p t₀ hp1 z ≠ 0 ∧ (r₃ : ℤ) ∣ seamUCoord p t₀ hp1 z)).card := by
            refine Finset.card_le_card_of_injOn z_of ?_ ?_
            · intro uv huv
              have huvP := (Finset.mem_filter.mp huv).1
              have hdvd := (Finset.mem_filter.mp huv).2
              have hok := hP_uv uv huvP
              exact Finset.mem_filter.mpr ⟨hok.1, hok.2.1.symm ▸ hok.2.2.2.1, hok.2.1.symm ▸ hdvd⟩
            · intro u₁ h1 u₂ h2 heq
              have h1ok := hP_uv u₁ (Finset.mem_filter.mp h1).1
              have h2ok := hP_uv u₂ (Finset.mem_filter.mp h2).1
              dsimp only [z_of] at heq
              exact Prod.ext (by rw [← h1ok.2.1, ← h2ok.2.1, heq]) (by rw [← h1ok.2.2.1, ← h2ok.2.2.1, heq])
          exact (Nat.cast_le.mpr hinj).trans (card_good_t0_u_dvd_le hL hp1 hK hKp hKL hr3_pos hgood_t0 hS_lat)
        have hlog_le : ((Nat.log 2 R_hi' + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right (Nat.div_le_self _ _))
        have hRhi_le : (R_hi' : ℝ) ≤ (R_hi : ℝ) := by exact_mod_cast Nat.div_le_self R_hi _
        have hSr3_sq : (S_r3.card : ℝ) ^ 2 ≤ ((1 : ℝ) / (r₃ : ℝ)) * (28 * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) ^ 2 := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSr3_card 2
          have hr3_ge1 : (1 : ℝ) ≤ (r₃ : ℝ) := by exact_mod_cast hr3_pos
          have hr3_inv : (1 : ℝ) / (r₃ : ℝ) ^ 2 ≤ (1 : ℝ) / (r₃ : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
          calc (S_r3.card : ℝ) ^ 2
              ≤ (28 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ))) ^ 2 := h1
            _ = ((1 : ℝ) / (r₃ : ℝ) ^ 2) * (28 * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) ^ 2 := by ring
            _ ≤ ((1 : ℝ) / (r₃ : ℝ)) * (28 * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) ^ 2 :=
                mul_le_mul_of_nonneg_right hr3_inv (sq_nonneg _)
        have herr_nn : 0 ≤ 4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N := by
          exact add_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
            (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
        have h1_term : 1728 * ((Nat.log 2 R_hi' + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * (S_r3.card : ℝ) ≤
            ((1 : ℝ) / (r₃ : ℝ)) * (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max *
              ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) := by
          calc 1728 * ((Nat.log 2 R_hi' + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * (S_r3.card : ℝ)
              ≤ 1728 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max *
                  (28 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ))) := by
                have hA : 1728 * ((Nat.log 2 R_hi' + 1 : ℕ) : ℝ) * (J : ℝ) * B_max ≤
                    1728 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max := by gcongr
                exact mul_le_mul hA hSr3_card (Nat.cast_nonneg _) (by positivity)
            _ = ((1 : ℝ) / (r₃ : ℝ)) * (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max *
                  ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) := by ring
        have h2_term : 8 * ((Nat.log 2 R_hi' + 1 : ℕ) : ℝ) * (S_r3.card : ℝ) ^ 2 * (R_hi' : ℝ) *
              (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) ≤
            ((1 : ℝ) / (r₃ : ℝ)) * (6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) *
              ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
              (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
          calc 8 * ((Nat.log 2 R_hi' + 1 : ℕ) : ℝ) * (S_r3.card : ℝ) ^ 2 * (R_hi' : ℝ) *
                (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)
              ≤ 8 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) *
                  (((1 : ℝ) / (r₃ : ℝ)) * (28 * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) ^ 2) * (R_hi : ℝ) *
                  (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by
                have hA : 8 * ((Nat.log 2 R_hi' + 1 : ℕ) : ℝ) * (S_r3.card : ℝ) ^ 2 ≤
                    8 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) *
                      (((1 : ℝ) / (r₃ : ℝ)) * (28 * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) hSr3_sq (sq_nonneg _) (by positivity)
                exact mul_le_mul_of_nonneg_right (mul_le_mul hA hRhi_le (Nat.cast_nonneg _) (by positivity)) herr_nn
            _ = ((1 : ℝ) / (r₃ : ℝ)) * (6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) *
                  ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
                  (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by ring
        calc ‖_‖ ≤ 1728 * ((Nat.log 2 R_hi' + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * (S_r3.card : ℝ) +
              8 * ((Nat.log 2 R_hi' + 1 : ℕ) : ℝ) * (S_r3.card : ℝ) ^ 2 * (R_hi' : ℝ) *
                (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := hbox
          _ ≤ ((1 : ℝ) / (r₃ : ℝ)) * (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max *
                ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) +
              ((1 : ℝ) / (r₃ : ℝ)) * (6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) *
                ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
                (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := add_le_add h1_term h2_term
          _ = _ := by ring
      · -- `R_hi' < R_lo'`, so `Rset' = ∅` and the sum is identically `0`!
        have hemp : Rset' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun r hr => by
          rcases Finset.mem_filter.mp hr with ⟨h_os, hlo, _, _⟩
          simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at h_os
          omega)
        have hzero : (∑ uv₁ ∈ S_r3, ∑ uv₂ ∈ S_r3,
            if z2Det uv₁ uv₂ ≠ 0 ∧ (Q_all : ℤ) ∣ z2Det uv₁ uv₂ then
              β₁ uv₁ * β₂ uv₂ *
                ∑ r₂' ∈ Rset'.filter (fun r : ℕ => (r : ℤ) ∣ z2Det uv₁ uv₂ ∧
                    Nat.Coprime r uv₁.1.natAbs ∧ Nat.Coprime r uv₂.1.natAbs),
                  w_eff r₂' *
                  ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) / (K_sc * (r₂' : ℝ))) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (((uv₁.1 * v₁.1 + uv₁.2 * v₂.1) / (g : ℤ)) *
                      ((uv₂.1 * v₁.1 + uv₂.2 * v₂.1) / (g : ℤ))) r₂' : ℂ)
            else 0) = 0 := Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by
          rw [hemp]; simp))
        rw [hzero, norm_zero]
        have herr_nn : 0 ≤ 4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N := by
          exact add_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
            (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
        positivity
    have hsum_r3 : (∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃), (1 : ℝ) / (r₃ : ℝ)) ≤
        Real.log (B_u : ℝ) + 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
        (harmonic_sum_oddSqf_le B_u hBu)
    calc (∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃), _)
        ≤ ∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃), ((1 : ℝ) / (r₃ : ℝ)) *
            (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
             6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
               (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := Finset.sum_le_sum hper_r3
      _ = (∑ r₃ ∈ R3_set.filter (fun r₃ => Nat.Coprime (g * Q_div) r₃), (1 : ℝ) / (r₃ : ℝ)) *
            (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
             6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
               (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.log (B_u : ℝ) + 2) *
            (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
             6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
               (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
          have herr_nn : 0 ≤ 4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N := by
            exact add_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
              (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
          exact mul_le_mul_of_nonneg_right hsum_r3 (by positivity)
  have hR1_card : (R1_set.card : ℝ) ≤ (G_bad : ℝ) * (B_sq : ℝ) ^ 2 := by
    have hc : R1_set.card ≤ g * k * m' := by
      have hsub : R1_set ⊆ Finset.Icc 1 (g * k * m') := fun r hr => by
        have h1 := (Finset.mem_filter.mp hr).1
        simp only [oddSqf, Finset.mem_filter] at h1
        exact h1.1
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hc2 : g * k * m' ≤ G_bad * B_sq ^ 2 := by
      calc g * k * m' ≤ G_bad * B_sq * B_sq := Nat.mul_le_mul (Nat.mul_le_mul hg_le hk_le) hm'_le
        _ = G_bad * B_sq ^ 2 := by ring
    exact_mod_cast hc.trans hc2
  have hlogBu_nn : 0 ≤ Real.log (B_u : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (B_u : ℝ) := by exact_mod_cast hBu
    linarith [Real.log_nonneg this]
  have herr_nn : 0 ≤ 4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N := by
    exact add_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  calc (∑ r₁ ∈ R1_set, _)
      ≤ ∑ _r₁ ∈ R1_set, (Real.log (B_u : ℝ) + 2) *
          (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
           6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
             (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := Finset.sum_le_sum hper_r1
    _ = (R1_set.card : ℝ) * ((Real.log (B_u : ℝ) + 2) *
          (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
           6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
             (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((G_bad : ℝ) * (B_sq : ℝ) ^ 2) * ((Real.log (B_u : ℝ) + 2) *
          (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
           6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
             (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N))) :=
        mul_le_mul_of_nonneg_right hR1_card (by positivity)
    _ = _ := by ring


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
