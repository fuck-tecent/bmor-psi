import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIQuad

/-!
# Type I Bilinear Bounds on Bohr-Localized Locally Quadratic Phases (Leng Prop 5.1)

Partitions arithmetic progressions `d * m` into Bohr-aligned sub-progressions of length `H`,
extracts major-arc Diophantine relations for `quadBracket φ (d * q_step) (d * q_step)`,
and establishes the Type I bilinear correlation bound `typeI_locQuad_bohr`.
-/

namespace MrtTt2018

open Finset

noncomputable section

/-- Partitioning `[1, L]` into arithmetic progressions of step `q_step` and length `H`
extracts a major-arc Diophantine relation for `quadBracket φ (d * q_step) (d * q_step)`. -/
theorem typeI_ap_locQuad_bohr {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    (ψ₀ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hψ₀_supp : ∀ x, x ∉ BohrSet S ρ → ψ₀ x = 0)
    (hψ₀_L1 : fourierL1 P ψ₀ ≤ M₁)
    {d L H q_step : ℕ} (hL : 1 ≤ L) (hH : 1 ≤ H) (hq_step : 1 ≤ q_step)
    (hstep_bohr : ((q_step : ZMod P) * (d : ZMod P)) ∈ BohrSet S (15 * ρ / (H : ℝ)))
    {η : ℝ} (hη : 0 < η)
    (hshort : M₁ * ((q_step * H : ℕ) : ℝ) ≤ (η / 2) * (L : ℝ))
    (hsum : η * (L : ℝ) ≤
      ‖∑ m ∈ Icc 1 L, ψ₀ (((d * m : ℕ) : ZMod P)) * eR (φ (((d * m : ℕ) : ZMod P)))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 * (2 * M₁ / η) ^ 4 ∧
      torusDist ((q : ℝ) *
        quadBracket φ ((d * q_step : ℕ) : ZMod P) ((d * q_step : ℕ) : ZMod P)) ≤
        2560 * (2 * M₁ / η) ^ 4 / (H : ℝ) ^ 2 := by
  set B : ℕ := q_step * H
  have hB_pos : 1 ≤ B := by dsimp [B]; nlinarith
  set Q : ℕ := L / B
  have hQB_le : Q * B ≤ L := Nat.div_mul_le_self L B
  have hrem_lt : L - Q * B < B := by
    have hdm := Nat.div_add_mod L B
    have hlt := Nat.mod_lt L (by omega : 0 < B)
    dsimp only [Q]; rw [mul_comm] at hdm; omega
  have hη_le_M₁ : η ≤ M₁ := by
    have htriv : ‖∑ m ∈ Icc 1 L, ψ₀ (((d * m : ℕ) : ZMod P)) * eR (φ (((d * m : ℕ) : ZMod P)))‖ ≤
        M₁ * (L : ℝ) := by
      calc _ ≤ ∑ m ∈ Icc 1 L, ‖ψ₀ (((d * m : ℕ) : ZMod P)) * eR (φ (((d * m : ℕ) : ZMod P)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ Icc 1 L, M₁ := Finset.sum_le_sum fun m _ => by
            rw [norm_mul, norm_eR, mul_one]; exact (norm_le_fourierL1 P ψ₀ _).trans hψ₀_L1
        _ = M₁ * (L : ℝ) := by simp [mul_comm]
    have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    nlinarith
  have hQ_pos : 1 ≤ Q := by
    by_contra hQ0; push Not at hQ0
    have hQeq : L / B = 0 := Nat.lt_one_iff.mp hQ0
    have hLlt : L < B := (Nat.div_eq_zero_iff.mp hQeq).resolve_left (by omega)
    have hBL : (B : ℝ) ≤ (L : ℝ) / 2 := by
      have h1 : M₁ * (B : ℝ) ≤ (η / 2) * (L : ℝ) := hshort
      nlinarith
    have hLltR : (L : ℝ) < (B : ℝ) := by exact_mod_cast hLlt
    linarith [Nat.cast_nonneg (α := ℝ) L]
  let f : ℕ → ℂ := fun m => ψ₀ (((d * m : ℕ) : ZMod P)) * eR (φ (((d * m : ℕ) : ZMod P)))
  have hsplit : ∑ m ∈ Icc 1 L, f m =
      (∑ m ∈ Icc 1 (Q * B), f m) + (∑ m ∈ Icc (Q * B + 1) L, f m) := by
    rw [← Finset.sum_union]
    · congr 1; ext m; simp only [mem_Icc, Finset.mem_union]; omega
    · exact Finset.disjoint_left.mpr fun m h1 h2 => by
        have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega
  have htail : ‖∑ m ∈ Icc (Q * B + 1) L, f m‖ ≤ M₁ * (B : ℝ) := by
    calc ‖∑ m ∈ Icc (Q * B + 1) L, f m‖
        ≤ ∑ m ∈ Icc (Q * B + 1) L, ‖f m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc (Q * B + 1) L, M₁ := Finset.sum_le_sum fun m _ => by
          dsimp [f]; rw [norm_mul, norm_eR, mul_one]; exact (norm_le_fourierL1 P ψ₀ _).trans hψ₀_L1
      _ = ((Icc (Q * B + 1) L).card : ℝ) * M₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B : ℝ) * M₁ := mul_le_mul_of_nonneg_right
          (by rw [Nat.card_Icc]; exact_mod_cast (by omega : L + 1 - (Q * B + 1) ≤ B)) hM₁.le
      _ = M₁ * (B : ℝ) := mul_comm _ _
  have hmain_lb : (η / 2) * (L : ℝ) ≤ ‖∑ m ∈ Icc 1 (Q * B), f m‖ := by
    have htri := norm_add_le (∑ m ∈ Icc 1 (Q * B), f m) (∑ m ∈ Icc (Q * B + 1) L, f m)
    rw [← hsplit] at htri; linarith
  set Pidx := Finset.range Q ×ˢ Icc 1 q_step
  let progSum : ℕ × ℕ → ℂ := fun p =>
    ∑ j ∈ Icc 0 (H - 1), f ((p.1 * H + j) * q_step + p.2)
  have hpart : ∑ m ∈ Icc 1 (Q * B), f m = ∑ p ∈ Pidx, progSum p := by
    dsimp only [progSum]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun m => (((m - 1) / q_step / H, (m - 1) % q_step + 1), (m - 1) / q_step % H))
      (fun m hm => by
        have hmI := mem_Icc.mp hm
        have hm_lt : m - 1 < (Q * H) * q_step := by
          have hQB_eq : Q * B = (Q * H) * q_step := by dsimp [B]; ring
          omega
        have hlt1 : (m - 1) / q_step < Q * H :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hm_lt
        have hltQ : (m - 1) / q_step / H < Q :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt1
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hltQ,
           mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt (m - 1) (by omega))⟩⟩,
          mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))⟩⟩)
      (fun m₁ hm₁ m₂ hm₂ hEq => by
        have h1 := mem_Icc.mp hm₁; have h2 := mem_Icc.mp hm₂
        simp only [Prod.mk.injEq] at hEq
        have hd : (m₁ - 1) / q_step = (m₂ - 1) / q_step := by
          have e1 := Nat.div_add_mod ((m₁ - 1) / q_step) H
          have e2 := Nat.div_add_mod ((m₂ - 1) / q_step) H
          rw [hEq.1.1, hEq.2] at e1; omega
        have hr : (m₁ - 1) % q_step = (m₂ - 1) % q_step := by omega
        have e1 := Nat.div_add_mod (m₁ - 1) q_step
        have e2 := Nat.div_add_mod (m₂ - 1) q_step
        rw [hd, hr] at e1; omega)
      (fun t ht => by
        rcases Finset.mem_product.mp ht with ⟨hp, hj⟩
        rcases Finset.mem_product.mp hp with ⟨hb, hr⟩
        have hb' := Finset.mem_range.mp hb; have hr' := mem_Icc.mp hr; have hj' := mem_Icc.mp hj
        set m := (t.1.1 * H + t.2) * q_step + t.1.2
        have hm_sub : m - 1 = (t.1.1 * H + t.2) * q_step + (t.1.2 - 1) := by omega
        have hm_le : m ≤ Q * B := by
          have h1 : t.1.1 * H + t.2 + 1 ≤ (t.1.1 + 1) * H := by
            have : t.2 + 1 ≤ H := by omega
            nlinarith
          have h2 : (t.1.1 + 1) * H ≤ Q * H := Nat.mul_le_mul_right H (Nat.succ_le_of_lt hb')
          have h3 : (t.1.1 * H + t.2) * q_step + t.1.2 ≤ (t.1.1 * H + t.2 + 1) * q_step := by
            nlinarith
          have h4 : (t.1.1 * H + t.2 + 1) * q_step ≤ (Q * H) * q_step :=
            Nat.mul_le_mul_right q_step (h1.trans h2)
          have hQB_eq : Q * B = (Q * H) * q_step := by dsimp [B]; ring
          omega
        refine ⟨m, mem_Icc.mpr ⟨by omega, hm_le⟩, ?_⟩
        have hdiv1 : (m - 1) / q_step = t.1.1 * H + t.2 := by
          rw [hm_sub, mul_comm (t.1.1 * H + t.2) q_step, Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (by omega), add_zero]
        have hmod1 : (m - 1) % q_step = t.1.2 - 1 := by
          rw [hm_sub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdiv2 : (t.1.1 * H + t.2) / H = t.1.1 := by
          rw [mul_comm t.1.1 H, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hmod2 : (t.1.1 * H + t.2) % H = t.2 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · dsimp only; rw [hdiv1, hdiv2]
        · dsimp only; rw [hmod1]; omega
        · dsimp only; rw [hdiv1, hmod2])
      (fun m hm => by
        have hmI := mem_Icc.mp hm
        have h1 : ((m - 1) / q_step / H * H + (m - 1) / q_step % H) = (m - 1) / q_step := by
          rw [mul_comm]; exact Nat.div_add_mod _ H
        have h2 : (m - 1) / q_step * q_step + ((m - 1) % q_step + 1) = m := by
          have := Nat.div_add_mod (m - 1) q_step; rw [mul_comm] at this; omega
        dsimp only; rw [h1, h2])
  have hPidx_card : (Pidx.card : ℝ) = (Q : ℝ) * (q_step : ℝ) := by
    simp [Pidx, Nat.cast_mul]
  have hPidx_pos : (0 : ℝ) < (Pidx.card : ℝ) := by rw [hPidx_card]; positivity
  have hQBH : (Q : ℝ) * (q_step : ℝ) * (H : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (show Q * q_step * H ≤ L by dsimp [B] at hQB_le; linarith)
  have hex_p : ∃ p ∈ Pidx, (η / 2) * (H : ℝ) ≤ ‖progSum p‖ := by
    by_contra hno; push Not at hno
    have hlt : ‖∑ p ∈ Pidx, progSum p‖ < (η / 2) * (L : ℝ) := by
      have hne : Pidx.Nonempty := Finset.card_pos.mp (by exact_mod_cast hPidx_pos)
      calc ‖∑ p ∈ Pidx, progSum p‖
          ≤ ∑ p ∈ Pidx, ‖progSum p‖ := norm_sum_le _ _
        _ < ∑ _p ∈ Pidx, ((η / 2) * (H : ℝ)) := Finset.sum_lt_sum_of_nonempty hne hno
        _ = (Pidx.card : ℝ) * ((η / 2) * (H : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (η / 2) * ((Q : ℝ) * (q_step : ℝ) * (H : ℝ)) := by rw [hPidx_card]; ring
        _ ≤ (η / 2) * (L : ℝ) := mul_le_mul_of_nonneg_left hQBH (by positivity)
    rw [hpart] at hmain_lb; linarith
  obtain ⟨p, _, hp_lb⟩ := hex_p
  set x₀ : ZMod P := ((d * (p.1 * H * q_step + p.2) : ℕ) : ZMod P)
  set step : ZMod P := ((d * q_step : ℕ) : ZMod P)
  have hstep_eq : step = (q_step : ZMod P) * (d : ZMod P) := by dsimp [step]; push_cast; ring
  have hstep_r : step ∈ BohrSet S (15 * ρ / (H : ℝ)) := hstep_eq ▸ hstep_bohr
  have hHR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hex_j₀ : ∃ j₀ ∈ Icc 0 (H - 1), x₀ + (j₀ : ZMod P) * step ∈ BohrSet S ρ := by
    by_contra hno; push Not at hno
    have h0 : progSum p = 0 := Finset.sum_eq_zero fun j hj => by
      dsimp [f]
      have hcast : ((d * ((p.1 * H + j) * q_step + p.2) : ℕ) : ZMod P) = x₀ + (j : ZMod P) * step := by
        dsimp [x₀, step]; push_cast; ring
      rw [hcast, hψ₀_supp _ (hno j hj), zero_mul]
    rw [h0, norm_zero] at hp_lb
    linarith [mul_pos (half_pos hη) hHR]
  obtain ⟨j₀, hj₀_mem, hj₀_bohr⟩ := hex_j₀
  have hstay16 : ∀ j : ℕ, j ≤ H - 1 → x₀ + (j : ZMod P) * step ∈ BohrSet S (16 * ρ) := by
    intro j hj
    have hdiff : x₀ + (j : ZMod P) * step =
        (x₀ + (j₀ : ZMod P) * step) + (((j : ℤ) - (j₀ : ℤ) : ℤ) : ZMod P) * step := by
      push_cast; ring
    have habs : ((|(j : ℤ) - (j₀ : ℤ)| : ℤ) : ℝ) ≤ (H : ℝ) := by
      have h1 := mem_Icc.mp hj₀_mem
      have habsZ : |(j : ℤ) - (j₀ : ℤ)| ≤ (H : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast habsZ
    have hmul := int_mul_mem_bohrSet (by positivity : 0 ≤ 15 * ρ / (H : ℝ)) hstep_r ((j : ℤ) - (j₀ : ℤ))
    have hmul' : (((j : ℤ) - (j₀ : ℤ) : ℤ) : ZMod P) * step ∈ BohrSet S (15 * ρ) :=
      bohrSet_mono S (by
        calc ((|(j : ℤ) - (j₀ : ℤ)| : ℤ) : ℝ) * (15 * ρ / (H : ℝ))
            ≤ (H : ℝ) * (15 * ρ / (H : ℝ)) := mul_le_mul_of_nonneg_right habs (by positivity)
          _ = 15 * ρ := by field_simp [hHR.ne']) hmul
    rw [hdiff]
    have ha := add_mem_bohrSet hj₀_bohr hmul'
    rwa [show ρ + 15 * ρ = 16 * ρ by ring] at ha
  have hx₀16 : x₀ ∈ BohrSet S (16 * ρ) := by simpa using hstay16 0 (Nat.zero_le _)
  have hstep16 : step ∈ BohrSet S (16 * ρ) :=
    bohrSet_mono S (by
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      rw [div_le_iff₀ hHR]; nlinarith) hstep_r
  have hstay64 : ∀ j : ℕ, j ≤ H - 1 → x₀ + (j : ZMod P) * step ∈ BohrSet S (64 * ρ) :=
    fun j hj => bohrSet_mono S (by linarith) (hstay16 j hj)
  have hprog_eq : progSum p = eR (φ x₀) *
      ∑ j ∈ Icc 0 (H - 1), ψ₀ (x₀ + step * (j : ZMod P)) *
        eR ((quadBracket φ step step / 2) * (j : ℝ) ^ 2 +
            (φ (x₀ + step) - φ x₀ - quadBracket φ step step / 2) * (j : ℝ)) := by
    dsimp only [progSum, f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hcast : ((d * ((p.1 * H + j) * q_step + p.2) : ℕ) : ZMod P) = x₀ + (j : ZMod P) * step := by
      dsimp [x₀, step]; push_cast; ring
    rw [hcast, eR_locQuad_ap hρ hφ hx₀16 hstep16 hstay64 j (mem_Icc.mp hj).2,
      eR_add, mul_comm step (j : ZMod P)]
    ring
  rw [hprog_eq, norm_mul, norm_eR, one_mul] at hp_lb
  have hcardH : ((Icc 0 (H - 1)).card : ℝ) = (H : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : H - 1 + 1 - 0 = H)
  rw [← hcardH] at hp_lb
  obtain ⟨q, hq1, hq_le, htd_le⟩ :=
    weyl_quad_fourierL1_ap_major_arc ψ₀ hM₁ hψ₀_L1 x₀ step (Nat.zero_le _) (half_pos hη) hp_lb
  rw [hcardH] at htd_le
  have h2M : 1280 * M₁ ^ 4 / (η / 2) ^ 4 = 1280 * (2 * M₁ / η) ^ 4 := by
    field_simp [hη.ne']
  have h2M2 : 1280 * M₁ ^ 4 / ((η / 2) ^ 4 * (H : ℝ) ^ 2) =
      1280 * (2 * M₁ / η) ^ 4 / (H : ℝ) ^ 2 := by
    field_simp [hη.ne', hHR.ne']
  rw [h2M] at hq_le; rw [h2M2] at htd_le
  refine ⟨q, hq1, hq_le, ?_⟩
  have hdouble : torusDist ((q : ℝ) * quadBracket φ step step) ≤
      2 * torusDist ((q : ℝ) * (quadBracket φ step step / 2)) := by
    have heq : (q : ℝ) * quadBracket φ step step =
        ((2 : ℕ) : ℝ) * ((q : ℝ) * (quadBracket φ step step / 2)) := by push_cast; ring
    rw [heq]; exact_mod_cast torusDist_nat_mul_le 2 ((q : ℝ) * (quadBracket φ step step / 2))
  calc torusDist ((q : ℝ) * quadBracket φ step step)
      ≤ 2 * torusDist ((q : ℝ) * (quadBracket φ step step / 2)) := hdouble
    _ ≤ 2 * (1280 * (2 * M₁ / η) ^ 4 / (H : ℝ) ^ 2) := by linarith
    _ = 2560 * (2 * M₁ / η) ^ 4 / (H : ℝ) ^ 2 := by ring

/-- Type I bilinear estimate on Bohr-localized locally quadratic phases (Leng Prop 5.1):
large Type I correlation forces a dense set of divisors `G ⊆ [1, D]` on every one of which
either the inner progression `N / d` is short relative to `q_step * H` or the locally quadratic
bracket satisfies a quantitative major-arc Diophantine relation. -/
theorem typeI_locQuad_bohr {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    (ψ₀ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hψ₀_supp : ∀ x, x ∉ BohrSet S ρ → ψ₀ x = 0)
    (hψ₀_L1 : fourierL1 P ψ₀ ≤ M₁)
    {D N H : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hHρ : 15 * ρ / (H : ℝ) ≤ 2)
    (a : ℕ → ℂ) {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ A)
    (hsum : δ * (N : ℝ) ≤
      ‖∑ d ∈ Icc 1 D, a d *
        ∑ m ∈ Icc 1 (N / d), ψ₀ (((d * m : ℕ) : ZMod P)) * eR (φ (((d * m : ℕ) : ZMod P)))‖) :
    let η : ℝ := δ / (2 * A * (1 + Real.log (D : ℝ)))
    let G : Finset ℕ := (Icc 1 D).filter fun d =>
      1 ≤ N / d ∧
      η * ((N / d : ℕ) : ℝ) ≤
        ‖∑ m ∈ Icc 1 (N / d), ψ₀ (((d * m : ℕ) : ZMod P)) * eR (φ (((d * m : ℕ) : ZMod P)))‖
    (δ / (2 * A * M₁)) * (N : ℝ) ≤ ∑ d ∈ G, ((N / d : ℕ) : ℝ) ∧
    ∀ d ∈ G, ∃ q_step : ℕ, 1 ≤ q_step ∧
      (q_step : ℝ) ≤ (2 * (H : ℝ) / (15 * ρ)) ^ S.card ∧
      ((q_step : ZMod P) * (d : ZMod P)) ∈ BohrSet S (15 * ρ / (H : ℝ)) ∧
      (((N / d : ℕ) : ℝ) < (2 * M₁ / η) * ((q_step * H : ℕ) : ℝ) ∨
       ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 * (2 * M₁ / η) ^ 4 ∧
         torusDist ((q : ℝ) *
           quadBracket φ ((d * q_step : ℕ) : ZMod P) ((d * q_step : ℕ) : ZMod P)) ≤
           2560 * (2 * M₁ / η) ^ 4 / (H : ℝ) ^ 2) := by
  intro η G
  have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let T : ℕ → ℂ := fun d =>
    ∑ m ∈ Icc 1 (N / d), ψ₀ (((d * m : ℕ) : ZMod P)) * eR (φ (((d * m : ℕ) : ZMod P)))
  have hT_le : ∀ d : ℕ, ‖T d‖ ≤ M₁ * ((N / d : ℕ) : ℝ) := fun d => by
    calc ‖T d‖ ≤ ∑ m ∈ Icc 1 (N / d), ‖ψ₀ (((d * m : ℕ) : ZMod P)) * eR (φ (((d * m : ℕ) : ZMod P)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 (N / d), M₁ := Finset.sum_le_sum fun m _ => by
          rw [norm_mul, norm_eR, mul_one]; exact (norm_le_fourierL1 P ψ₀ _).trans hψ₀_L1
      _ = M₁ * ((N / d : ℕ) : ℝ) := by simp [mul_comm]
  have hharm : ∑ d ∈ Icc 1 D, ((N / d : ℕ) : ℝ) ≤ (N : ℝ) * (1 + Real.log (D : ℝ)) := by
    calc ∑ d ∈ Icc 1 D, ((N / d : ℕ) : ℝ)
        ≤ ∑ d ∈ Icc 1 D, (N : ℝ) * (1 / (d : ℝ)) := Finset.sum_le_sum fun d hd => by
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hd).1
          rw [mul_one_div, le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self N d
      _ = (N : ℝ) * ∑ d ∈ Icc 1 D, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) * (1 + Real.log (D : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log hD) (Nat.cast_nonneg N)
  have hbad : ∑ d ∈ (Icc 1 D).filter (fun d => ¬ (1 ≤ N / d ∧ η * ((N / d : ℕ) : ℝ) ≤ ‖T d‖)),
      ‖a d‖ * ‖T d‖ ≤ (δ / 2) * (N : ℝ) := by
    have hterm_bad : ∀ d ∈ (Icc 1 D).filter (fun d => ¬ (1 ≤ N / d ∧ η * ((N / d : ℕ) : ℝ) ≤ ‖T d‖)),
        ‖a d‖ * ‖T d‖ ≤ A * η * ((N / d : ℕ) : ℝ) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdI, hnot⟩
      by_cases hdiv : 1 ≤ N / d
      · have hlt : ‖T d‖ < η * ((N / d : ℕ) : ℝ) := by
          by_contra hge; exact hnot ⟨hdiv, not_lt.mp hge⟩
        calc ‖a d‖ * ‖T d‖ ≤ A * (η * ((N / d : ℕ) : ℝ)) :=
              mul_le_mul (ha d hdI) hlt.le (norm_nonneg _) hA.le
          _ = A * η * ((N / d : ℕ) : ℝ) := by ring
      · have h0 : N / d = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hdiv)
        have hT0 : T d = 0 := by simp [T, h0]
        rw [hT0, norm_zero, mul_zero]; positivity
    calc _ ≤ ∑ d ∈ (Icc 1 D).filter (fun d => ¬ (1 ≤ N / d ∧ η * ((N / d : ℕ) : ℝ) ≤ ‖T d‖)),
            A * η * ((N / d : ℕ) : ℝ) := Finset.sum_le_sum hterm_bad
      _ ≤ ∑ d ∈ Icc 1 D, A * η * ((N / d : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = A * η * ∑ d ∈ Icc 1 D, ((N / d : ℕ) : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ A * η * ((N : ℝ) * (1 + Real.log (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = (δ / 2) * (N : ℝ) := by
          dsimp [η]; field_simp [hA.ne', (show 1 + Real.log (D : ℝ) ≠ 0 by linarith)]
  have hgood_ub : ∑ d ∈ G, ‖a d‖ * ‖T d‖ ≤ A * M₁ * ∑ d ∈ G, ((N / d : ℕ) : ℝ) := by
    calc ∑ d ∈ G, ‖a d‖ * ‖T d‖
        ≤ ∑ d ∈ G, A * (M₁ * ((N / d : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun d hd =>
            mul_le_mul (ha d (Finset.mem_filter.mp hd).1) (hT_le d) (norm_nonneg _) hA.le
      _ = A * M₁ * ∑ d ∈ G, ((N / d : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have htot : δ * (N : ℝ) ≤ (∑ d ∈ G, ‖a d‖ * ‖T d‖) +
      ∑ d ∈ (Icc 1 D).filter (fun d => ¬ (1 ≤ N / d ∧ η * ((N / d : ℕ) : ℝ) ≤ ‖T d‖)),
        ‖a d‖ * ‖T d‖ := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hsum.trans ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
  constructor
  · have h1 : (δ / 2) * (N : ℝ) ≤ A * M₁ * ∑ d ∈ G, ((N / d : ℕ) : ℝ) := by linarith
    have h2 : (δ / (2 * A * M₁)) * (N : ℝ) = ((δ / 2) * (N : ℝ)) / (A * M₁) := by
      field_simp [hA.ne', hM₁.ne']
    rw [h2, div_le_iff₀ (mul_pos hA hM₁)]; linarith
  · intro d hd
    have hd_prop := (Finset.mem_filter.mp hd).2
    have hHR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    obtain ⟨q_step, hqs1, hqs_le, hqs_bohr⟩ :=
      exists_bohr_step S (d : ZMod P) (r := 15 * ρ / (H : ℝ)) (by positivity) hHρ
    have hrew : 2 / (15 * ρ / (H : ℝ)) = 2 * (H : ℝ) / (15 * ρ) := by
      field_simp [hρ.ne', hHR.ne']
    rw [hrew] at hqs_le
    refine ⟨q_step, hqs1, hqs_le, hqs_bohr, ?_⟩
    by_cases hshort : ((N / d : ℕ) : ℝ) < (2 * M₁ / η) * ((q_step * H : ℕ) : ℝ)
    · exact Or.inl hshort
    · right
      push Not at hshort
      have hshort' : M₁ * ((q_step * H : ℕ) : ℝ) ≤ (η / 2) * ((N / d : ℕ) : ℝ) := by
        have hmul : (2 * M₁ * ((q_step * H : ℕ) : ℝ)) / η ≤ ((N / d : ℕ) : ℝ) := by
          linarith [show (2 * M₁ / η) * ((q_step * H : ℕ) : ℝ) =
            (2 * M₁ * ((q_step * H : ℕ) : ℝ)) / η by ring]
        have h1 : 2 * M₁ * ((q_step * H : ℕ) : ℝ) ≤ ((N / d : ℕ) : ℝ) * η :=
          (div_le_iff₀ hη_pos).mp hmul
        linarith
      exact typeI_ap_locQuad_bohr S hρ hφ ψ₀ hM₁ hψ₀_supp hψ₀_L1
        hd_prop.1 hH hqs1 hqs_bohr hη_pos hshort' hd_prop.2

end

end MrtTt2018
