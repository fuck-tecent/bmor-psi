import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIBiAux

/-!
# Type II Bohr-Progression Major-Arc Bounds and Hyperbola Cutoff (Leng Prop 6.1)

Combines Cauchy-Schwarz pair extraction with Bohr-progression quadratic Weyl differencing
to prove 	ypeII_locQuad_bohr and the hyperbola-cutoff version 	ypeII_locQuad_bohr_cutoff.
-/

namespace MrtTt2018

open Finset

noncomputable section
set_option maxHeartbeats 400000 in
/-- Bohr-progression Weyl major-arc extraction for a single Type II pair `(u₁, u₂)`. -/
theorem typeII_pair_locQuad_major_arc {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    (ψ₀ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hψ₀_supp : ∀ x, x ∉ BohrSet S ρ → ψ₀ x = 0)
    (hψ₀_L1 : fourierL1 P ψ₀ ≤ M₁)
    {K H u₁ u₂ : ℕ} (hK : 1 ≤ K) (hH : 1 ≤ H) (hHρ : 15 * ρ / (H : ℝ) ≤ 2)
    {η : ℝ} (hη : 0 < η)
    (hpair : η * (K : ℝ) ≤ ‖typeIIPairSum ψ₀ φ K u₁ u₂‖) :
    ∃ q_step : ℕ, 1 ≤ q_step ∧
      (q_step : ℝ) ≤ (2 * (H : ℝ) / (15 * ρ)) ^ (2 * S.card) ∧
      ((u₁ * q_step : ℕ) : ZMod P) ∈ BohrSet S (15 * ρ / (H : ℝ)) ∧
      ((u₂ * q_step : ℕ) : ZMod P) ∈ BohrSet S (15 * ρ / (H : ℝ)) ∧
      ((K : ℝ) < (2 * M₁ ^ 2 / η) * ((q_step * H : ℕ) : ℝ) ∨
       ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 * (4 * M₁ ^ 2 / η) ^ 4 ∧
         torusDist ((q : ℝ) *
           (quadBracket φ ((u₁ * q_step : ℕ) : ZMod P) ((u₁ * q_step : ℕ) : ZMod P) -
            quadBracket φ ((u₂ * q_step : ℕ) : ZMod P) ((u₂ * q_step : ℕ) : ZMod P))) ≤
           2560 * (4 * M₁ ^ 2 / η) ^ 4 / (H : ℝ) ^ 2) := by
  have hHR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  set S₂ : Finset (ZMod P) := S.image ((u₁ : ZMod P) * ·) ∪ S.image ((u₂ : ZMod P) * ·)
  have hS₂_card : S₂.card ≤ 2 * S.card := by
    calc S₂.card ≤ (S.image ((u₁ : ZMod P) * ·)).card + (S.image ((u₂ : ZMod P) * ·)).card :=
          Finset.card_union_le _ _
      _ ≤ S.card + S.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * S.card := by ring
  obtain ⟨q_step, hqs1, hqs_le, hqs_bohr⟩ :=
    exists_bohr_step S₂ (1 : ZMod P) (r := 15 * ρ / (H : ℝ)) (by positivity) hHρ
  rw [mul_one] at hqs_bohr
  have hrew : 2 / (15 * ρ / (H : ℝ)) = 2 * (H : ℝ) / (15 * ρ) := by field_simp [hρ.ne', hHR.ne']
  have hbase1 : 1 ≤ 2 * (H : ℝ) / (15 * ρ) := by
    rw [← hrew]; exact (one_le_div (by positivity)).mpr hHρ
  have hqs_le' : (q_step : ℝ) ≤ (2 * (H : ℝ) / (15 * ρ)) ^ (2 * S.card) := by
    rw [hrew] at hqs_le
    exact hqs_le.trans (pow_le_pow_right₀ hbase1 hS₂_card)
  have hstep1 : ((u₁ * q_step : ℕ) : ZMod P) ∈ BohrSet S (15 * ρ / (H : ℝ)) :=
    mem_bohrSet.mpr fun ξ hξ => by
      have hm := mem_bohrSet.mp hqs_bohr ((u₁ : ZMod P) * ξ)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hξ))
      have heq : ((u₁ : ZMod P) * ξ) * (q_step : ZMod P) = ξ * ((u₁ * q_step : ℕ) : ZMod P) := by
        push_cast; ring
      rwa [heq] at hm
  have hstep2 : ((u₂ * q_step : ℕ) : ZMod P) ∈ BohrSet S (15 * ρ / (H : ℝ)) :=
    mem_bohrSet.mpr fun ξ hξ => by
      have hm := mem_bohrSet.mp hqs_bohr ((u₂ : ZMod P) * ξ)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hξ))
      have heq : ((u₂ : ZMod P) * ξ) * (q_step : ZMod P) = ξ * ((u₂ * q_step : ℕ) : ZMod P) := by
        push_cast; ring
      rwa [heq] at hm
  refine ⟨q_step, hqs1, hqs_le', hstep1, hstep2, ?_⟩
  by_cases hshort : (K : ℝ) < (2 * M₁ ^ 2 / η) * ((q_step * H : ℕ) : ℝ)
  · exact Or.inl hshort
  · right
    push Not at hshort
    set B : ℕ := q_step * H
    set L : ℕ := K + 1
    have hB_pos : 1 ≤ B := by dsimp [B]; nlinarith
    have hshort' : M₁ ^ 2 * (B : ℝ) ≤ (η / 2) * (K : ℝ) := by
      have h1 : (2 * M₁ ^ 2 * (B : ℝ)) / η ≤ (K : ℝ) := by
        linarith [show (2 * M₁ ^ 2 / η) * (B : ℝ) = (2 * M₁ ^ 2 * (B : ℝ)) / η by ring]
      have h2 := (div_le_iff₀ hη).mp h1
      linarith
    have hη_le : η ≤ 2 * M₁ ^ 2 := by
      have htriv := norm_typeIIPairSum_le ψ₀ φ hM₁ hψ₀_L1 hK u₁ u₂
      have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      nlinarith
    set Q : ℕ := L / B
    have hQB_le : Q * B ≤ L := Nat.div_mul_le_self L B
    have hQ_pos : 1 ≤ Q := by
      by_contra hQ0; push Not at hQ0
      have hLlt : L < B := (Nat.div_eq_zero_iff.mp (Nat.lt_one_iff.mp hQ0)).resolve_left (by omega)
      have hBL : (B : ℝ) ≤ (K : ℝ) := by nlinarith [sq_pos_of_pos hM₁]
      have hLltR : (K : ℝ) + 1 < (B : ℝ) := by exact_mod_cast hLlt
      linarith
    let W : ZMod P → ℂ := fun v =>
      ψ₀ ((u₁ : ZMod P) * v) * starRingEnd ℂ (ψ₀ ((u₂ : ZMod P) * v))
    have hW_L1 : fourierL1 P W ≤ M₁ ^ 2 := by
      have h1 : fourierL1 P (fun v : ZMod P => ψ₀ ((u₁ : ZMod P) * v)) ≤ M₁ := by
        simpa using (fourierL1_comp_affine_le P ψ₀ 0 (u₁ : ZMod P)).trans hψ₀_L1
      have h2 : fourierL1 P (fun v : ZMod P => starRingEnd ℂ (ψ₀ ((u₂ : ZMod P) * v))) ≤ M₁ := by
        rw [fourierL1_conj]
        simpa using (fourierL1_comp_affine_le P ψ₀ 0 (u₂ : ZMod P)).trans hψ₀_L1
      have hprod : W = (fun v : ZMod P => ψ₀ ((u₁ : ZMod P) * v)) *
          (fun v : ZMod P => starRingEnd ℂ (ψ₀ ((u₂ : ZMod P) * v))) := rfl
      rw [hprod, sq]
      exact (fourierL1_mul_le P _ _).trans (mul_le_mul h1 h2 (fourierL1_nonneg _ _) hM₁.le)
    let f : ℕ → ℂ := fun m =>
      W ((K - 1 + m : ℕ) : ZMod P) *
        eR (φ ((u₁ * (K - 1 + m) : ℕ) : ZMod P) - φ ((u₂ * (K - 1 + m) : ℕ) : ZMod P))
    have hT_shift : typeIIPairSum ψ₀ φ K u₁ u₂ = ∑ m ∈ Icc 1 L, f m := by
      unfold typeIIPairSum
      refine Finset.sum_nbij (fun v => v + 1 - K)
        (fun v hv => mem_Icc.mpr (by have := mem_Icc.mp hv; dsimp [L]; omega))
        (fun v₁ hv₁ v₂ hv₂ hEq => by
          dsimp only at hEq; have := mem_Icc.mp hv₁; have := mem_Icc.mp hv₂; omega)
        (fun m hm => ⟨K - 1 + m, mem_Icc.mpr (by have := mem_Icc.mp hm; dsimp [L] at this; omega),
          by dsimp only; have := mem_Icc.mp hm; omega⟩)
        (fun v hv => by
          have hvI := mem_Icc.mp hv
          have heq : K - 1 + (v + 1 - K) = v := by omega
          dsimp only [f, W]; rw [heq, Nat.cast_mul, Nat.cast_mul])
    have hsplit : ∑ m ∈ Icc 1 L, f m =
        (∑ m ∈ Icc 1 (Q * B), f m) + (∑ m ∈ Icc (Q * B + 1) L, f m) := by
      rw [← Finset.sum_union]
      · congr 1; ext m; simp only [mem_Icc, Finset.mem_union]; omega
      · exact Finset.disjoint_left.mpr fun m h1 h2 => by
          have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega
    have hrem_lt : L - Q * B < B := by
      have hdm := Nat.div_add_mod L B; have hlt := Nat.mod_lt L (by omega : 0 < B)
      dsimp only [Q]; rw [mul_comm] at hdm; omega
    have htail : ‖∑ m ∈ Icc (Q * B + 1) L, f m‖ ≤ M₁ ^ 2 * (B : ℝ) := by
      calc _ ≤ ∑ m ∈ Icc (Q * B + 1) L, ‖f m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Icc (Q * B + 1) L, M₁ ^ 2 := Finset.sum_le_sum fun m _ => by
            dsimp [f]; rw [norm_mul, norm_eR, mul_one]; exact (norm_le_fourierL1 P W _).trans hW_L1
        _ = ((Icc (Q * B + 1) L).card : ℝ) * M₁ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B : ℝ) * M₁ ^ 2 := mul_le_mul_of_nonneg_right
            (by rw [Nat.card_Icc]; exact_mod_cast (by omega : L + 1 - (Q * B + 1) ≤ B)) (sq_nonneg M₁)
        _ = M₁ ^ 2 * (B : ℝ) := mul_comm _ _
    have hmain_lb : (η / 2) * (K : ℝ) ≤ ‖∑ m ∈ Icc 1 (Q * B), f m‖ := by
      rw [hT_shift, hsplit] at hpair
      linarith [norm_add_le (∑ m ∈ Icc 1 (Q * B), f m) (∑ m ∈ Icc (Q * B + 1) L, f m)]
    set Pidx := Finset.range Q ×ˢ Icc 1 q_step
    let progSum : ℕ × ℕ → ℂ := fun p =>
      ∑ j ∈ Icc 0 (H - 1), f ((p.1 * H + j) * q_step + p.2)
    have hpart : ∑ m ∈ Icc 1 (Q * B), f m = ∑ p ∈ Pidx, progSum p := by
      dsimp only [progSum]; rw [← Finset.sum_product']
      refine Finset.sum_nbij (fun m => (((m - 1) / q_step / H, (m - 1) % q_step + 1), (m - 1) / q_step % H))
        (fun m hm => by
          have hmI := mem_Icc.mp hm
          have hm_lt : m - 1 < (Q * H) * q_step := by
            have hQB_eq : Q * B = (Q * H) * q_step := by dsimp [B]; ring
            omega
          have hlt1 : (m - 1) / q_step < Q * H := (Nat.div_lt_iff_lt_mul (by omega)).mpr hm_lt
          have hltQ : (m - 1) / q_step / H < Q := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt1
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
          have e1 := Nat.div_add_mod (m₁ - 1) q_step; have e2 := Nat.div_add_mod (m₂ - 1) q_step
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
            have h3 : (t.1.1 * H + t.2) * q_step + t.1.2 ≤ (t.1.1 * H + t.2 + 1) * q_step := by nlinarith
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
    have hPidx_card : (Pidx.card : ℝ) = (Q : ℝ) * (q_step : ℝ) := by simp [Pidx, Nat.cast_mul]
    have hPidx_pos : (0 : ℝ) < (Pidx.card : ℝ) := by rw [hPidx_card]; positivity
    have hQBH : (Q : ℝ) * (q_step : ℝ) * (H : ℝ) ≤ 2 * (K : ℝ) := by
      have h1 : Q * q_step * H ≤ 2 * K := by
        have hEq : Q * q_step * H = Q * B := by dsimp [B]; ring
        dsimp [L] at hQB_le; omega
      exact_mod_cast h1
    have hex_p : ∃ p ∈ Pidx, (η / 4) * (H : ℝ) ≤ ‖progSum p‖ := by
      by_contra hno; push Not at hno
      have hne : Pidx.Nonempty := Finset.card_pos.mp (by exact_mod_cast hPidx_pos)
      have hlt : ‖∑ p ∈ Pidx, progSum p‖ < (η / 2) * (K : ℝ) := by
        calc ‖∑ p ∈ Pidx, progSum p‖ ≤ ∑ p ∈ Pidx, ‖progSum p‖ := norm_sum_le _ _
          _ < ∑ _p ∈ Pidx, ((η / 4) * (H : ℝ)) := Finset.sum_lt_sum_of_nonempty hne hno
          _ = (η / 4) * ((Q : ℝ) * (q_step : ℝ) * (H : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hPidx_card]; ring
          _ ≤ (η / 4) * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hQBH (by positivity)
          _ = (η / 2) * (K : ℝ) := by ring
      rw [hpart] at hmain_lb; linarith
    obtain ⟨p, _, hp_lb⟩ := hex_p
    set v₀ : ZMod P := ((K - 1 + (p.1 * H * q_step + p.2) : ℕ) : ZMod P)
    set x₁ : ZMod P := (u₁ : ZMod P) * v₀
    set x₂ : ZMod P := (u₂ : ZMod P) * v₀
    set s₁ : ZMod P := ((u₁ * q_step : ℕ) : ZMod P)
    set s₂ : ZMod P := ((u₂ * q_step : ℕ) : ZMod P)
    have hex_j₀ : ∃ j₀ ∈ Icc 0 (H - 1),
        x₁ + (j₀ : ZMod P) * s₁ ∈ BohrSet S ρ ∧ x₂ + (j₀ : ZMod P) * s₂ ∈ BohrSet S ρ := by
      by_contra hno; push Not at hno
      have h0 : progSum p = 0 := Finset.sum_eq_zero fun j hj => by
        dsimp only [f, W]
        have hc1 : (u₁ : ZMod P) * ((K - 1 + ((p.1 * H + j) * q_step + p.2) : ℕ) : ZMod P) =
            x₁ + (j : ZMod P) * s₁ := by dsimp [x₁, v₀, s₁]; push_cast; ring
        have hc2 : (u₂ : ZMod P) * ((K - 1 + ((p.1 * H + j) * q_step + p.2) : ℕ) : ZMod P) =
            x₂ + (j : ZMod P) * s₂ := by dsimp [x₂, v₀, s₂]; push_cast; ring
        rw [hc1, hc2]
        by_cases h1 : x₁ + (j : ZMod P) * s₁ ∈ BohrSet S ρ
        · have h2 : x₂ + (j : ZMod P) * s₂ ∉ BohrSet S ρ := hno j hj h1
          rw [hψ₀_supp _ h2, map_zero, mul_zero, zero_mul]
        · rw [hψ₀_supp _ h1, zero_mul, zero_mul]
      rw [h0, norm_zero] at hp_lb
      linarith [mul_pos (show 0 < η / 4 by linarith) hHR]
    obtain ⟨j₀, hj₀_mem, hj₀_1, hj₀_2⟩ := hex_j₀
    have hstay : ∀ (x s : ZMod P),
        x + (j₀ : ZMod P) * s ∈ BohrSet S ρ → s ∈ BohrSet S (15 * ρ / (H : ℝ)) →
        (∀ j : ℕ, j ≤ H - 1 → x + (j : ZMod P) * s ∈ BohrSet S (16 * ρ)) := by
      intro x s hx_j₀ hs_r j hj
      have hdiff : x + (j : ZMod P) * s =
          (x + (j₀ : ZMod P) * s) + (((j : ℤ) - (j₀ : ℤ) : ℤ) : ZMod P) * s := by push_cast; ring
      have habs : ((|(j : ℤ) - (j₀ : ℤ)| : ℤ) : ℝ) ≤ (H : ℝ) := by
        have h1 := mem_Icc.mp hj₀_mem
        exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |(j : ℤ) - (j₀ : ℤ)| ≤ (H : ℤ))
      have hmul := int_mul_mem_bohrSet (by positivity : 0 ≤ 15 * ρ / (H : ℝ)) hs_r ((j : ℤ) - (j₀ : ℤ))
      have hmul' : (((j : ℤ) - (j₀ : ℤ) : ℤ) : ZMod P) * s ∈ BohrSet S (15 * ρ) :=
        bohrSet_mono S (by
          calc ((|(j : ℤ) - (j₀ : ℤ)| : ℤ) : ℝ) * (15 * ρ / (H : ℝ))
              ≤ (H : ℝ) * (15 * ρ / (H : ℝ)) := mul_le_mul_of_nonneg_right habs (by positivity)
            _ = 15 * ρ := by field_simp [hHR.ne']) hmul
      rw [hdiff]
      have ha := add_mem_bohrSet hx_j₀ hmul'
      rwa [show ρ + 15 * ρ = 16 * ρ by ring] at ha
    have hstay1 := hstay x₁ s₁ hj₀_1 hstep1
    have hstay2 := hstay x₂ s₂ hj₀_2 hstep2
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hs1_16 : s₁ ∈ BohrSet S (16 * ρ) :=
      bohrSet_mono S (by rw [div_le_iff₀ hHR]; nlinarith) hstep1
    have hs2_16 : s₂ ∈ BohrSet S (16 * ρ) :=
      bohrSet_mono S (by rw [div_le_iff₀ hHR]; nlinarith) hstep2
    have hx1_16 : x₁ ∈ BohrSet S (16 * ρ) := by simpa using hstay1 0 (Nat.zero_le _)
    have hx2_16 : x₂ ∈ BohrSet S (16 * ρ) := by simpa using hstay2 0 (Nat.zero_le _)
    set α₁₂ : ℝ := (quadBracket φ s₁ s₁ - quadBracket φ s₂ s₂) / 2
    set β₁₂ : ℝ := (φ (x₁ + s₁) - φ x₁ - quadBracket φ s₁ s₁ / 2) -
        (φ (x₂ + s₂) - φ x₂ - quadBracket φ s₂ s₂ / 2)
    have hprog_eq : progSum p = eR (φ x₁ - φ x₂) *
        ∑ j ∈ Icc 0 (H - 1), W (v₀ + (q_step : ZMod P) * (j : ZMod P)) *
          eR (α₁₂ * (j : ℝ) ^ 2 + β₁₂ * (j : ℝ)) := by
      dsimp only [progSum, f]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hv_eq : ((K - 1 + ((p.1 * H + j) * q_step + p.2) : ℕ) : ZMod P) =
          v₀ + (q_step : ZMod P) * (j : ZMod P) := by dsimp [v₀]; push_cast; ring
      have hc1 : ((u₁ * (K - 1 + ((p.1 * H + j) * q_step + p.2)) : ℕ) : ZMod P) =
          x₁ + (j : ZMod P) * s₁ := by dsimp [x₁, v₀, s₁]; push_cast; ring
      have hc2 : ((u₂ * (K - 1 + ((p.1 * H + j) * q_step + p.2)) : ℕ) : ZMod P) =
          x₂ + (j : ZMod P) * s₂ := by dsimp [x₂, v₀, s₂]; push_cast; ring
      have hap1 := eR_locQuad_ap hρ hφ hx1_16 hs1_16
        (fun k hk => bohrSet_mono S (by linarith) (hstay1 k hk)) j (mem_Icc.mp hj).2
      have hap2 := eR_locQuad_ap hρ hφ hx2_16 hs2_16
        (fun k hk => bohrSet_mono S (by linarith) (hstay2 k hk)) j (mem_Icc.mp hj).2
      rw [hv_eq, hc1, hc2, sub_eq_add_neg, eR_add, eR_neg, hap1, hap2, ← eR_neg, ← eR_add]
      have hphase : eR (φ x₁ - φ x₂) * eR (α₁₂ * (j : ℝ) ^ 2 + β₁₂ * (j : ℝ)) =
          eR ((quadBracket φ s₁ s₁ / 2) * (j : ℝ) ^ 2 +
              (φ (x₁ + s₁) - φ x₁ - quadBracket φ s₁ s₁ / 2) * (j : ℝ) + φ x₁ +
              -((quadBracket φ s₂ s₂ / 2) * (j : ℝ) ^ 2 +
              (φ (x₂ + s₂) - φ x₂ - quadBracket φ s₂ s₂ / 2) * (j : ℝ) + φ x₂)) := by
        rw [← eR_add]; congr 1; dsimp [α₁₂, β₁₂]; ring
      linear_combination -W (v₀ + (q_step : ZMod P) * (j : ZMod P)) * hphase
    rw [hprog_eq, norm_mul, norm_eR, one_mul] at hp_lb
    have hcardH : ((Icc 0 (H - 1)).card : ℝ) = (H : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : H - 1 + 1 - 0 = H)
    rw [← hcardH] at hp_lb
    obtain ⟨q, hq1, hq_le, htd_le⟩ :=
      weyl_quad_fourierL1_ap_major_arc W (sq_pos_of_pos hM₁) hW_L1
        v₀ (q_step : ZMod P) (Nat.zero_le _) (by positivity : 0 < η / 4) hp_lb
    rw [hcardH] at htd_le
    have h4M : 1280 * (M₁ ^ 2) ^ 4 / (η / 4) ^ 4 = 1280 * (4 * M₁ ^ 2 / η) ^ 4 := by
      field_simp [hη.ne']
    have h4M2 : 1280 * (M₁ ^ 2) ^ 4 / ((η / 4) ^ 4 * (H : ℝ) ^ 2) =
        1280 * (4 * M₁ ^ 2 / η) ^ 4 / (H : ℝ) ^ 2 := by
      field_simp [hη.ne', hHR.ne']
    rw [h4M] at hq_le; rw [h4M2] at htd_le
    refine ⟨q, hq1, hq_le, ?_⟩
    have hdouble : torusDist ((q : ℝ) * (quadBracket φ s₁ s₁ - quadBracket φ s₂ s₂)) ≤
        2 * torusDist ((q : ℝ) * α₁₂) := by
      have heq : (q : ℝ) * (quadBracket φ s₁ s₁ - quadBracket φ s₂ s₂) =
          ((2 : ℕ) : ℝ) * ((q : ℝ) * α₁₂) := by dsimp [α₁₂]; ring
      have h2 := torusDist_nat_mul_le 2 ((q : ℝ) * α₁₂)
      rw [heq]; simpa using h2
    calc torusDist ((q : ℝ) * (quadBracket φ s₁ s₁ - quadBracket φ s₂ s₂))
        ≤ 2 * torusDist ((q : ℝ) * α₁₂) := hdouble
      _ ≤ 2 * (1280 * (4 * M₁ ^ 2 / η) ^ 4 / (H : ℝ) ^ 2) := by linarith
      _ = 2560 * (4 * M₁ ^ 2 / η) ^ 4 / (H : ℝ) ^ 2 := by ring

/-- Master Type II bilinear bound on Bohr-localized locally quadratic phases (Leng Prop 6.1):
large bilinear correlation forces a dense set `G` of off-diagonal pairs `(u₁, u₂) ∈ [M, 2M]^2`,
on every one of which either `K` is short relative to `q_step * H` or the quadratic bracket
difference satisfies a major-arc Diophantine relation. -/
theorem typeII_locQuad_bohr {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    (ψ₀ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hψ₀_supp : ∀ x, x ∉ BohrSet S ρ → ψ₀ x = 0)
    (hψ₀_L1 : fourierL1 P ψ₀ ≤ M₁)
    {M K H : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hH : 1 ≤ H) (hHρ : 15 * ρ / (H : ℝ) ≤ 2)
    (α β : ℕ → ℂ) {U₀ V₀ δ : ℝ} (hU₀ : 0 < U₀) (hV₀ : 0 < V₀) (hδ : 0 < δ)
    (hα : ∀ u ∈ Icc M (2 * M), ‖α u‖ ≤ U₀)
    (hβ : ∀ v ∈ Icc K (2 * K), ‖β v‖ ≤ V₀)
    (hM_big : 16 * M₁ ^ 2 ≤ δ ^ 2 * (M : ℝ))
    (hsum : δ * U₀ * V₀ * (M : ℝ) * (K : ℝ) ≤
      ‖∑ u ∈ Icc M (2 * M), ∑ v ∈ Icc K (2 * K),
        α u * β v * ψ₀ ((u * v : ℕ) : ZMod P) * eR (φ ((u * v : ℕ) : ZMod P))‖) :
    let η : ℝ := δ ^ 2 / 32
    let G := ((Icc M (2 * M)) ×ˢ (Icc M (2 * M))).filter fun p =>
      p.1 ≠ p.2 ∧ η * (K : ℝ) ≤ ‖typeIIPairSum ψ₀ φ K p.1 p.2‖
    (δ ^ 2 / (16 * M₁ ^ 2)) * (M : ℝ) ^ 2 ≤ (G.card : ℝ) ∧
    ∀ p ∈ G, ∃ q_step : ℕ, 1 ≤ q_step ∧
      (q_step : ℝ) ≤ (2 * (H : ℝ) / (15 * ρ)) ^ (2 * S.card) ∧
      ((p.1 * q_step : ℕ) : ZMod P) ∈ BohrSet S (15 * ρ / (H : ℝ)) ∧
      ((p.2 * q_step : ℕ) : ZMod P) ∈ BohrSet S (15 * ρ / (H : ℝ)) ∧
      ((K : ℝ) < (2 * M₁ ^ 2 / η) * ((q_step * H : ℕ) : ℝ) ∨
       ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 * (4 * M₁ ^ 2 / η) ^ 4 ∧
         torusDist ((q : ℝ) *
           (quadBracket φ ((p.1 * q_step : ℕ) : ZMod P) ((p.1 * q_step : ℕ) : ZMod P) -
            quadBracket φ ((p.2 * q_step : ℕ) : ZMod P) ((p.2 * q_step : ℕ) : ZMod P))) ≤
           2560 * (4 * M₁ ^ 2 / η) ^ 4 / (H : ℝ) ^ 2) := by
  intro η G
  refine ⟨typeII_cauchy_schwarz_good_pairs ψ₀ φ hM₁ hψ₀_L1 hM hK α β hU₀ hV₀ hδ hα hβ hM_big hsum,
    fun p hp => typeII_pair_locQuad_major_arc S hρ hφ ψ₀ hM₁ hψ₀_supp hψ₀_L1 hK hH hHρ
      (by dsimp [η]; positivity) (Finset.mem_filter.mp hp).2.2⟩

/-- Hyperbola-cutoff Type II bound removing `u * v ≤ N` via `intervalInd P 1 N` and
`fourierL1_interval_le`, at a cost of `4 * log P` in Fourier L1 complexity. -/
theorem typeII_locQuad_bohr_cutoff {P : ℕ} [NeZero P] (hP : 2 ≤ P) (S : Finset (ZMod P))
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    (ψ₀ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hψ₀_supp : ∀ x, x ∉ BohrSet S ρ → ψ₀ x = 0)
    (hψ₀_L1 : fourierL1 P ψ₀ ≤ M₁)
    {N M K H : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hMKP : 4 * M * K < P) (hHρ : 15 * ρ / (H : ℝ) ≤ 2)
    (α β : ℕ → ℂ) {U₀ V₀ δ : ℝ} (hU₀ : 0 < U₀) (hV₀ : 0 < V₀) (hδ : 0 < δ)
    (hα : ∀ u ∈ Icc M (2 * M), ‖α u‖ ≤ U₀)
    (hβ : ∀ v ∈ Icc K (2 * K), ‖β v‖ ≤ V₀)
    (hM_big : 16 * (M₁ * (4 * Real.log (P : ℝ))) ^ 2 ≤ δ ^ 2 * (M : ℝ))
    (hsum : δ * U₀ * V₀ * (M : ℝ) * (K : ℝ) ≤
      ‖∑ u ∈ Icc M (2 * M), ∑ v ∈ (Icc K (2 * K)).filter (fun v => u * v ≤ N),
        α u * β v * ψ₀ ((u * v : ℕ) : ZMod P) * eR (φ ((u * v : ℕ) : ZMod P))‖) :
    let ψ₁ : ZMod P → ℂ := ψ₀ * intervalInd P 1 N
    let M₁' : ℝ := M₁ * (4 * Real.log (P : ℝ))
    let η : ℝ := δ ^ 2 / 32
    let G := ((Icc M (2 * M)) ×ˢ (Icc M (2 * M))).filter fun p =>
      p.1 ≠ p.2 ∧ η * (K : ℝ) ≤ ‖typeIIPairSum ψ₁ φ K p.1 p.2‖
    (δ ^ 2 / (16 * M₁' ^ 2)) * (M : ℝ) ^ 2 ≤ (G.card : ℝ) ∧
    ∀ p ∈ G, ∃ q_step : ℕ, 1 ≤ q_step ∧
      (q_step : ℝ) ≤ (2 * (H : ℝ) / (15 * ρ)) ^ (2 * S.card) ∧
      ((p.1 * q_step : ℕ) : ZMod P) ∈ BohrSet S (15 * ρ / (H : ℝ)) ∧
      ((p.2 * q_step : ℕ) : ZMod P) ∈ BohrSet S (15 * ρ / (H : ℝ)) ∧
      ((K : ℝ) < (2 * M₁' ^ 2 / η) * ((q_step * H : ℕ) : ℝ) ∨
       ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1280 * (4 * M₁' ^ 2 / η) ^ 4 ∧
         torusDist ((q : ℝ) *
           (quadBracket φ ((p.1 * q_step : ℕ) : ZMod P) ((p.1 * q_step : ℕ) : ZMod P) -
            quadBracket φ ((p.2 * q_step : ℕ) : ZMod P) ((p.2 * q_step : ℕ) : ZMod P))) ≤
           2560 * (4 * M₁' ^ 2 / η) ^ 4 / (H : ℝ) ^ 2) := by
  intro ψ₁ M₁' η G
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hM₁' : 0 < M₁' := by dsimp [M₁']; positivity
  have hψ₁_supp : ∀ x, x ∉ BohrSet S ρ → ψ₁ x = 0 := fun x hx => by
    simp [ψ₁, hψ₀_supp x hx]
  have hψ₁_L1 : fourierL1 P ψ₁ ≤ M₁' :=
    (fourierL1_mul_le P ψ₀ (intervalInd P 1 N)).trans
      (mul_le_mul hψ₀_L1 (fourierL1_interval_le hP 1 N) (fourierL1_nonneg _ _) hM₁.le)
  have hsum_eq : ∑ u ∈ Icc M (2 * M), ∑ v ∈ (Icc K (2 * K)).filter (fun v => u * v ≤ N),
        α u * β v * ψ₀ ((u * v : ℕ) : ZMod P) * eR (φ ((u * v : ℕ) : ZMod P)) =
      ∑ u ∈ Icc M (2 * M), ∑ v ∈ Icc K (2 * K),
        α u * β v * ψ₁ ((u * v : ℕ) : ZMod P) * eR (φ ((u * v : ℕ) : ZMod P)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    have huI := mem_Icc.mp hu; have hvI := mem_Icc.mp hv
    have huv_pos : 1 ≤ u * v := by nlinarith
    have huv_lt : u * v < P := by nlinarith
    have hval : ((u * v : ℕ) : ZMod P).val = u * v := ZMod.val_natCast_of_lt huv_lt
    simp only [ψ₁, Pi.mul_apply, intervalInd, hval, huv_pos, true_and]
    split_ifs <;> ring
  rw [hsum_eq] at hsum
  exact typeII_locQuad_bohr S hρ hφ ψ₁ hM₁' hψ₁_supp hψ₁_L1 hM hK hH hHρ
    α β hU₀ hV₀ hδ hα hβ hM_big hsum

end

end MrtTt2018
