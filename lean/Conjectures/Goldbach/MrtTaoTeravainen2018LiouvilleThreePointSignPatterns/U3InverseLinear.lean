import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.U3InverseBsg

/-! # Bogolyubov Linearization of U3 Frequencies on a Bohr Set -/

namespace MrtTt2018

open scoped Pointwise

noncomputable section

private lemma bohr_corr_from_shifted_subset {P : ℕ} [NeZero P] {δ α₂ ρ' : ℝ}
    (hδ : 0 < δ) (hα₂ : 0 < α₂) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1 / 8)
    {f : ZMod P → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {S₂ S' Yg : Finset (ZMod P)} (hS₂S' : S₂ ⊆ S')
    {M : ZMod P → ZMod P} (hM_add : IsLocAdd S₂ (1 / 4) M)
    (hM_neg : ∀ x ∈ BohrSet S₂ (1 / 4), M (-x) = -M x)
    (hYg_sub : Yg ⊆ BohrSet S' (ρ' / 2))
    (hYg_card : α₂ * ((BohrSet S' (ρ' / 2)).card : ℝ) ≤ (Yg.card : ℝ))
    {hstar cstar : ZMod P}
    (hYg_corr : ∀ y ∈ Yg, δ ^ 8 / 2 ≤ ‖dft P (diffOp (hstar + y) f) (M y + cstar)‖ ^ 2) :
    (α₂ * δ ^ 16 / 4) / (4 : ℝ) ^ S'.card ≤
      ((BohrSet S' ρ').card : ℝ)⁻¹ * ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2 := by
  classical
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  set B' : Finset (ZMod P) := BohrSet S' (ρ' / 2)
  have hB'_sub : B' ⊆ BohrSet S₂ (1 / 4) :=
    (bohrSet_subset_of_subset hS₂S').trans (bohrSet_mono S₂ (by linarith))
  have hB'_pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S' (by linarith))
  have hYg_pos : (0 : ℝ) < (Yg.card : ℝ) := lt_of_lt_of_le (mul_pos hα₂ hB'_pos) hYg_card
  set Hsh : Finset (ZMod P) := Yg.image (hstar + ·)
  let ξsh : ZMod P → ZMod P := fun h => M (h - hstar) + cstar
  have hcs_sh := avg_dft_sq_le_double_sum hf Hsh ξsh
  have hcs_mul : (∑ h ∈ Hsh, ‖dft P (diffOp h f) (ξsh h)‖ ^ 2) ^ 2 ≤
      ∑ h₁' ∈ Hsh, ∑ h₂' ∈ Hsh, ‖dft P (diffOp (h₂' - h₁') f) (ξsh h₂' - ξsh h₁')‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcs_sh (sq_nonneg (P : ℝ))
    have hL : ((P : ℝ)⁻¹ * ∑ h ∈ Hsh, ‖dft P (diffOp h f) (ξsh h)‖ ^ 2) ^ 2 * (P : ℝ) ^ 2 =
        (∑ h ∈ Hsh, ‖dft P (diffOp h f) (ξsh h)‖ ^ 2) ^ 2 := by field_simp [hPR.ne']
    have hR : (P : ℝ)⁻¹ ^ 2 * (∑ h₁' ∈ Hsh, ∑ h₂' ∈ Hsh,
          ‖dft P (diffOp (h₂' - h₁') f) (ξsh h₂' - ξsh h₁')‖ ^ 2) * (P : ℝ) ^ 2 =
        ∑ h₁' ∈ Hsh, ∑ h₂' ∈ Hsh, ‖dft P (diffOp (h₂' - h₁') f) (ξsh h₂' - ξsh h₁')‖ ^ 2 := by
      field_simp [hPR.ne']
    rw [hL, hR] at hmul; exact hmul
  have hinj_sh : Function.Injective (fun y : ZMod P => hstar + y) := fun _ _ h => add_left_cancel h
  have hsum_lhs : (Yg.card : ℝ) * (δ ^ 8 / 2) ≤ ∑ h ∈ Hsh, ‖dft P (diffOp h f) (ξsh h)‖ ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj_sh h)]
    calc (Yg.card : ℝ) * (δ ^ 8 / 2) = ∑ _y ∈ Yg, (δ ^ 8 / 2) := by simp
      _ ≤ ∑ y ∈ Yg, ‖dft P (diffOp (hstar + y) f) (ξsh (hstar + y))‖ ^ 2 :=
          Finset.sum_le_sum fun y hy => by
            dsimp only [ξsh]; rw [add_sub_cancel_left]; exact hYg_corr y hy
  have hsum_rhs : ∑ h₁' ∈ Hsh, ∑ h₂' ∈ Hsh, ‖dft P (diffOp (h₂' - h₁') f) (ξsh h₂' - ξsh h₁')‖ ^ 2 ≤
      (Yg.card : ℝ) * ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj_sh h)]
    have hinner_img : ∑ y₁' ∈ Yg, ∑ h₂' ∈ Hsh,
          ‖dft P (diffOp (h₂' - (hstar + y₁')) f) (ξsh h₂' - ξsh (hstar + y₁'))‖ ^ 2 =
        ∑ y₁' ∈ Yg, ∑ y₂' ∈ Yg,
          ‖dft P (diffOp (hstar + y₂' - (hstar + y₁')) f) (ξsh (hstar + y₂') - ξsh (hstar + y₁'))‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_image (fun _ _ _ _ h => hinj_sh h)
    rw [hinner_img]
    have hrew : ∑ y₁' ∈ Yg, ∑ y₂' ∈ Yg,
          ‖dft P (diffOp (hstar + y₂' - (hstar + y₁')) f) (ξsh (hstar + y₂') - ξsh (hstar + y₁'))‖ ^ 2 =
        ∑ y₁' ∈ Yg, ∑ y₂' ∈ Yg, ‖dft P (diffOp (y₂' - y₁') f) (M (y₂' - y₁'))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun y₁' hy₁' => Finset.sum_congr rfl fun y₂' hy₂' => ?_
      dsimp only [ξsh]
      rw [add_sub_cancel_left, add_sub_cancel_left, show hstar + y₂' - (hstar + y₁') = y₂' - y₁' by ring,
        show M y₂' + cstar - (M y₁' + cstar) = M y₂' - M y₁' by ring]
      have h1 := hB'_sub (hYg_sub hy₁'); have h2 := hB'_sub (hYg_sub hy₂')
      have h12 : y₂' - y₁' ∈ BohrSet S₂ (1 / 4) := by
        have := sub_mem_bohrSet (hYg_sub hy₂') (hYg_sub hy₁')
        rw [show ρ' / 2 + ρ' / 2 = ρ' by ring] at this
        exact bohrSet_mono S₂ (by linarith) (bohrSet_subset_of_subset hS₂S' this)
      have hMsub : M (y₂' - y₁') = M y₂' - M y₁' := by
        rw [sub_eq_add_neg, hM_add y₂' h2 (-y₁') (neg_mem_bohrSet h1) (by rwa [← sub_eq_add_neg]),
          hM_neg y₁' h1, ← sub_eq_add_neg]
      rw [hMsub]
    rw [hrew, Finset.mul_sum]
    have hswap : ∑ y₁' ∈ Yg, ∑ y₂' ∈ Yg, ‖dft P (diffOp (y₂' - y₁') f) (M (y₂' - y₁'))‖ ^ 2 ≤
        ∑ y₁' ∈ Yg, ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2 := by
      refine Finset.sum_le_sum fun y₁' hy₁' => ?_
      have himg : Yg.image (· - y₁') ⊆ BohrSet S' ρ' := fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨y₂', hy₂', rfl⟩
        have := sub_mem_bohrSet (hYg_sub hy₂') (hYg_sub hy₁')
        rwa [show ρ' / 2 + ρ' / 2 = ρ' by ring] at this
      calc ∑ y₂' ∈ Yg, ‖dft P (diffOp (y₂' - y₁') f) (M (y₂' - y₁'))‖ ^ 2
          = ∑ z ∈ Yg.image (· - y₁'), ‖dft P (diffOp z f) (M z)‖ ^ 2 :=
            (Finset.sum_image (f := fun z => ‖dft P (diffOp z f) (M z)‖ ^ 2)
              (fun _ _ _ _ h => sub_left_inj.mp h)).symm
        _ ≤ ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
    exact hswap.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum])
  have hsq_ineq : (Yg.card : ℝ) * ((Yg.card : ℝ) * (δ ^ 16 / 4)) ≤
      (Yg.card : ℝ) * ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2 := by
    calc (Yg.card : ℝ) * ((Yg.card : ℝ) * (δ ^ 16 / 4))
        = ((Yg.card : ℝ) * (δ ^ 8 / 2)) ^ 2 := by ring
      _ ≤ (∑ h ∈ Hsh, ‖dft P (diffOp h f) (ξsh h)‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_lhs 2
      _ ≤ ∑ h₁' ∈ Hsh, ∑ h₂' ∈ Hsh, ‖dft P (diffOp (h₂' - h₁') f) (ξsh h₂' - ξsh h₁')‖ ^ 2 := hcs_mul
      _ ≤ (Yg.card : ℝ) * ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2 := hsum_rhs
  have hsum_lb : (Yg.card : ℝ) * (δ ^ 16 / 4) ≤ ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2 :=
    le_of_mul_le_mul_left hsq_ineq hYg_pos
  have hdbl := bohrSet_card_double S' (r := ρ' / 2) (by linarith)
  rw [show 2 * (ρ' / 2) = ρ' by ring] at hdbl
  have hBρ'_pos : (0 : ℝ) < ((BohrSet S' ρ').card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S' hρ'0.le)
  have hB'_lb : ((BohrSet S' ρ').card : ℝ) / (4 : ℝ) ^ S'.card ≤ (B'.card : ℝ) :=
    (div_le_iff₀' (by positivity)).mpr hdbl
  have hfin : (α₂ * δ ^ 16 / 4) / (4 : ℝ) ^ S'.card * ((BohrSet S' ρ').card : ℝ) ≤
      ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2 := by
    calc (α₂ * δ ^ 16 / 4) / (4 : ℝ) ^ S'.card * ((BohrSet S' ρ').card : ℝ)
        = α₂ * (((BohrSet S' ρ').card : ℝ) / (4 : ℝ) ^ S'.card) * (δ ^ 16 / 4) := by ring
      _ ≤ α₂ * (B'.card : ℝ) * (δ ^ 16 / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB'_lb hα₂.le) (by positivity)
      _ ≤ (Yg.card : ℝ) * (δ ^ 16 / 4) :=
          mul_le_mul_of_nonneg_right hYg_card (by positivity)
      _ ≤ ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2 := hsum_lb
  have hmul := mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr hBρ'_pos.le)
  rwa [← mul_assoc, mul_comm ((BohrSet S' ρ').card : ℝ)⁻¹, mul_assoc,
    inv_mul_cancel₀ hBρ'_pos.ne', mul_one] at hmul

/-- Linearization step: for prime `P ≥ P₀(δ)` and 1-bounded `f` with `u3NormPow8 f ≥ δ^8`,
produces a bounded-rank Bohr set `BohrSet S₂ (1/4)` and an exact locally additive map
`M : ZMod P → ZMod P` on `BohrSet S₂ (1/4)` with strong Fourier correlation on every sub-Bohr set. -/
theorem u3_inverse_linear_step (δ : ℝ) (hδ : 0 < δ) :
    ∃ (P₀ d₂ : ℕ) (c_lin : ℝ), 0 < c_lin ∧
      ∀ (P : ℕ) [NeZero P], Nat.Prime P → 3 ≤ P → P₀ ≤ P →
        ∀ (f : ZMod P → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ^ 8 ≤ u3NormPow8 f →
          ∃ (S₂ : Finset (ZMod P)) (M : ZMod P → ZMod P),
            S₂.card ≤ d₂ ∧
            IsLocAdd S₂ (1 / 4) M ∧
            M 0 = 0 ∧
            (∀ x ∈ BohrSet S₂ (1 / 4), M (-x) = -M x) ∧
            ∀ (S' : Finset (ZMod P)) (ρ' : ℝ), S₂ ⊆ S' → 0 < ρ' → ρ' ≤ 1 / 8 →
              c_lin / (4 : ℝ) ^ S'.card ≤
                ((BohrSet S' ρ').card : ℝ)⁻¹ *
                  ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2 := by
  classical
  obtain ⟨α₁, K₁, hα₁, hK₁, hbsg⟩ := bsg_graph_step δ hδ
  set dR : ℕ := ⌊1 / α₁ ^ 2⌋₊
  set M₀ : ℝ := K₁ ^ 36 * (8 : ℝ) ^ dR
  have hM₀_pos : 0 < M₀ := by positivity
  set M₀n : ℕ := max 1 ⌈M₀⌉₊
  have hM₀n_pos : 0 < M₀n := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hM₀_le : M₀ ≤ (M₀n : ℝ) := (Nat.le_ceil M₀).trans (by exact_mod_cast le_max_right 1 ⌈M₀⌉₊)
  set P₀ : ℕ := 64 * M₀n
  set α₂ : ℝ := α₁ / (64 * (M₀n : ℝ))
  have hα₂ : 0 < α₂ := by positivity
  set dS₀ : ℕ := ⌊1 / α₂ ^ 2⌋₊
  set dS₁ : ℕ := dS₀ + M₀n
  set α₃ : ℝ := (1 / 128 : ℝ) ^ dS₁
  have hα₃ : 0 < α₃ := by positivity
  set d₂ : ℕ := ⌊1 / α₃ ^ 2⌋₊
  set c_lin : ℝ := α₂ * (min δ 1) ^ 16 / 4
  refine ⟨P₀, d₂, c_lin, by positivity, ?_⟩
  intro P _ hP hP3 hPP₀ f hf hu3
  have : Fact (Nat.Prime P) := ⟨hP⟩
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP.pos
  have hδ1 : δ ≤ 1 := by
    have h1 := hu3.trans (u3NormPow8_le_one hf)
    by_contra hgt; push Not at hgt
    linarith [one_lt_pow₀ hgt (by norm_num : 8 ≠ 0)]
  obtain ⟨H, ξ, hHcard, hHdft, hHeng⟩ := u3_inverse_energy_step hδ f hf hu3
  obtain ⟨H₁, hH₁sub, hH₁card, hΓ₁dbl⟩ := hbsg P H ξ hδ1 hHcard hHeng
  set Γ₁ : Finset (ZMod P × ZMod P) := H₁.image fun h => (h, ξ h)
  have hΓ₁_card : Γ₁.card = H₁.card :=
    Finset.card_image_of_injective H₁ (fun _ _ h => (Prod.mk.injEq ..).mp h |>.1)
  have hH₁ne : H₁.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hH₁card : (0 : ℝ) < (H₁.card : ℝ)))
  have hΓ₁ne : Γ₁.Nonempty := hH₁ne.image _
  obtain ⟨R, hRcard, hRcov⟩ := bogolyubov_bohrSet hP H₁ hα₁ hH₁card
  have hRcard_le : R.card ≤ dR := Nat.le_floor hRcard
  set F₁₆ : Finset (ZMod P) := Finset.univ.filter fun η => ((0 : ZMod P), η) ∈ 16 • Γ₁ - 16 • Γ₁
  have hF₁₆_card : F₁₆.card ≤ M₀n := by
    have hlift : ∀ x ∈ BohrSet R (1 / 4), ∃ y : ZMod P, (x, y) ∈ 2 • Γ₁ - 2 • Γ₁ := fun x hx => by
      have hx' : x ∈ 2 • H₁ - 2 • H₁ := hRcov hx
      rw [show 2 • H₁ - 2 • H₁ = (2 • Γ₁ - 2 • Γ₁).image (AddMonoidHom.fst (ZMod P) (ZMod P)) by
        rw [image_nsmul_sub_addHom]; congr 2 <;> (ext z; simp [Γ₁])] at hx'
      rcases Finset.mem_image.mp hx' with ⟨p, hp, rfl⟩
      exact ⟨p.2, hp⟩
    choose yof hyof using hlift
    have hinj : (BohrSet R (1 / 4)).card * F₁₆.card ≤ (18 • Γ₁ - 18 • Γ₁).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p => (p.1, (if h : p.1 ∈ BohrSet R (1 / 4) then yof p.1 h else 0) + p.2))
        ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨hx, hη⟩
        simp only [Finset.mem_coe, hx, ↓reduceDIte]
        have h1 : (p.1, yof p.1 hx) ∈ 2 • Γ₁ - 2 • Γ₁ := hyof p.1 hx
        have h2 : ((0 : ZMod P), p.2) ∈ 16 • Γ₁ - 16 • Γ₁ := (Finset.mem_filter.mp hη).2
        have h3 := nsmul_sub_add_subset Γ₁ 2 2 16 16 (Finset.add_mem_add h1 h2)
        simpa only [Prod.mk_add_mk, add_zero] using h3
      · intro p₁ hp₁ p₂ hp₂ hEq
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨hx1, _⟩
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨hx2, _⟩
        simp only [hx1, hx2, ↓reduceDIte, Prod.mk.injEq] at hEq
        rcases hEq with ⟨h1, h2⟩
        rcases p₁ with ⟨x₁, η₁⟩; rcases p₂ with ⟨x₂, η₂⟩; dsimp only at h1 h2; subst h1
        exact Prod.ext rfl (add_left_cancel h2)
    have hPR18 : ((18 • Γ₁ - 18 • Γ₁).card : ℝ) ≤ K₁ ^ 36 * (P : ℝ) := by
      have h1 := pluennecke_ruzsa_finset hΓ₁ne hΓ₁dbl 18 18
      have hleP : (Γ₁.card : ℝ) ≤ (P : ℝ) := by
        rw [hΓ₁_card]; exact_mod_cast (Finset.card_le_univ H₁).trans_eq (by simp [ZMod.card P])
      exact h1.trans (mul_le_mul_of_nonneg_left hleP (by positivity))
    have hBR_lb : (1 / 8 : ℝ) ^ dR * (P : ℝ) ≤ ((BohrSet R (1 / 4)).card : ℝ) := by
      have h1 := bohrSet_card_lower_bound R (ρ := 1 / 4) (by norm_num) (by norm_num)
      rw [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at h1
      have hpow : (1 / 8 : ℝ) ^ dR ≤ (1 / 8 : ℝ) ^ R.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hRcard_le
      exact (mul_le_mul_of_nonneg_right hpow hPR.le).trans h1
    have hprodR : (1 / 8 : ℝ) ^ dR * (P : ℝ) * (F₁₆.card : ℝ) ≤ K₁ ^ 36 * (P : ℝ) := by
      calc (1 / 8 : ℝ) ^ dR * (P : ℝ) * (F₁₆.card : ℝ)
          ≤ ((BohrSet R (1 / 4)).card : ℝ) * (F₁₆.card : ℝ) :=
            mul_le_mul_of_nonneg_right hBR_lb (Nat.cast_nonneg _)
        _ ≤ ((18 • Γ₁ - 18 • Γ₁).card : ℝ) := by exact_mod_cast hinj
        _ ≤ K₁ ^ 36 * (P : ℝ) := hPR18
    have hF_le : (F₁₆.card : ℝ) ≤ M₀ := by
      have hpos : (0 : ℝ) < (1 / 8 : ℝ) ^ dR * (P : ℝ) := by positivity
      have hdiv := (le_div_iff₀' hpos).mpr hprodR
      refine hdiv.trans_eq ?_
      dsimp only [M₀]; field_simp [hPR.ne']; rw [← mul_pow]; norm_num
    exact_mod_cast hF_le.trans hM₀_le
  set L : ℕ := P / (32 * M₀n)
  have hL_ge : 1 ≤ L := Nat.div_pos (by dsimp [P₀] at hPP₀; omega) (by omega)
  have hL_lt_P : L < P := Nat.div_lt_self hP.pos (by omega)
  have h16LM : 16 * M₀n * L < P := by
    have hmul : 32 * M₀n * L ≤ P := Nat.mul_div_le P (32 * M₀n)
    nlinarith
  have hLR : (P : ℝ) / (64 * (M₀n : ℝ)) ≤ (L : ℝ) := by
    have hrem : P < 32 * M₀n * (L + 1) := by
      simpa only [L] using Nat.lt_mul_div_succ P (show 0 < 32 * M₀n by omega)
    have h2 : P ≤ 64 * M₀n * L := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (by linarith : P ≤ L * (64 * M₀n))
  set I : Finset (ZMod P) := Finset.univ.filter fun x => x.val < L
  have hI_card : I.card = L := by
    refine (Finset.card_nbij (fun x : ZMod P => x.val) (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => ZMod.val_injective P h) (fun n hn => ?_)).trans (Finset.card_range L)
    have hnL : n < L := Finset.mem_range.mp hn
    exact ⟨(n : ZMod P), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only; rw [ZMod.val_natCast_of_lt (hnL.trans hL_lt_P)]; exact hnL⟩,
      ZMod.val_natCast_of_lt (hnL.trans hL_lt_P)⟩
  have havg_I : ∑ h₀ : ZMod P, (H₁.filter fun h => h - h₀ ∈ I).card = H₁.card * L := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ h ∈ H₁, ∑ h₀ : ZMod P, (if h - h₀ ∈ I then 1 else 0)
        = ∑ _h ∈ H₁, I.card := Finset.sum_congr rfl fun h _ => by
          have hbij : ∑ h₀ : ZMod P, (if h - h₀ ∈ I then 1 else 0) = ∑ z : ZMod P, (if z ∈ I then 1 else 0) :=
            Fintype.sum_equiv (Equiv.subLeft h) _ _ fun _ => rfl
          rw [hbij, ← Finset.card_filter]; simp
      _ = H₁.card * L := by rw [Finset.sum_const, smul_eq_mul, hI_card]
  obtain ⟨h₀, _, hh₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod P))
    (fun h₀ => (H₁.filter fun h => h - h₀ ∈ I).card) ⟨0, Finset.mem_univ 0⟩
  set H₂ : Finset (ZMod P) := H₁.filter fun h => h - h₀ ∈ I
  have hH₂_card : α₂ * (P : ℝ) ≤ (H₂.card : ℝ) := by
    have hsum_le : H₁.card * L ≤ P * H₂.card := by
      rw [← havg_I]
      calc ∑ x : ZMod P, (H₁.filter fun h => h - x ∈ I).card
          ≤ ∑ _x : ZMod P, H₂.card := Finset.sum_le_sum fun x _ => hh₀_max x (Finset.mem_univ x)
        _ = P * H₂.card := by simp [ZMod.card P]
    have hsumR : (H₁.card : ℝ) * (L : ℝ) ≤ (P : ℝ) * (H₂.card : ℝ) := by exact_mod_cast hsum_le
    have h1 : α₁ * (P : ℝ) * ((P : ℝ) / (64 * (M₀n : ℝ))) ≤ (P : ℝ) * (H₂.card : ℝ) :=
      (mul_le_mul hH₁card hLR (by positivity) (Nat.cast_nonneg _)).trans hsumR
    have h2 : (P : ℝ) * (α₂ * (P : ℝ)) ≤ (P : ℝ) * (H₂.card : ℝ) := by
      dsimp only [α₂]; linarith [show α₁ * (P : ℝ) * ((P : ℝ) / (64 * (M₀n : ℝ))) = (P : ℝ) * (α₁ / (64 * (M₀n : ℝ)) * (P : ℝ)) by ring]
    exact le_of_mul_le_mul_left h2 hPR
  set Γ₂ : Finset (ZMod P × ZMod P) := H₂.image fun h => (h, ξ h)
  have hΓ₂_sub : Γ₂ ⊆ Γ₁ := Finset.image_subset_image (Finset.filter_subset _ _)
  have hΓ₂_card : Γ₂.card = H₂.card :=
    Finset.card_image_of_injective H₂ (fun _ _ h => (Prod.mk.injEq ..).mp h |>.1)
  have hH₂ne : H₂.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hH₂_card : (0 : ℝ) < (H₂.card : ℝ)))
  have hΓ₂ne : Γ₂.Nonempty := hH₂ne.image _
  set D₂ : Finset (ZMod P × ZMod P) := 8 • Γ₂ - 8 • Γ₂
  have hD₂_lt_P : D₂.card < P := by
    have hD₂_sub : D₂ ⊆ 8 • Γ₁ - 8 • Γ₁ := by
      intro p hp
      rcases Finset.mem_sub.mp hp with ⟨u, hu, v, hv, rfl⟩
      obtain ⟨fu, hfu, rfl⟩ := mem_nsmul_eq_sum_fin hu
      obtain ⟨fv, hfv, rfl⟩ := mem_nsmul_eq_sum_fin hv
      have hsum_mem : ∀ (g : Fin 8 → ZMod P × ZMod P), (∀ i, g i ∈ Γ₁) → (∑ i, g i) ∈ 8 • Γ₁ := fun g hg => by
        have hstep : ∀ (k : ℕ) (g' : Fin k → ZMod P × ZMod P), (∀ i, g' i ∈ Γ₁) → (∑ i, g' i) ∈ k • Γ₁ := by
          intro k; induction k with
          | zero => intro _ _; simp
          | succ m ih =>
            intro g' hg'
            rw [Fin.sum_univ_castSucc, succ_nsmul]
            exact Finset.add_mem_add (ih (fun i => g' i.castSucc) (fun i => hg' _)) (hg' _)
        exact hstep 8 g hg
      exact Finset.mem_sub.mpr ⟨_, hsum_mem fu (fun i => hΓ₂_sub (hfu i)), _, hsum_mem fv (fun i => hΓ₂_sub (hfv i)), rfl⟩
    have hfib_le : ∀ x : ZMod P, (D₂.filter fun p => p.1 = x).card ≤ M₀n := fun x => by
      by_cases hne : (D₂.filter fun p => p.1 = x).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        refine (Finset.card_le_card_of_injOn (fun p => p.2 - p₀.2) ?_ ?_).trans hF₁₆_card
        · intro p hp
          have hpD : p ∈ 8 • Γ₁ - 8 • Γ₁ := hD₂_sub (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
          have hp0D : p₀ ∈ 8 • Γ₁ - 8 • Γ₁ := hD₂_sub (Finset.mem_filter.mp hp₀).1
          have hx1 : p.1 = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
          have hx0 : p₀.1 = x := (Finset.mem_filter.mp hp₀).2
          have hsub := nsmul_sub_sub_subset Γ₁ 8 8 8 8 (Finset.sub_mem_sub hpD hp0D)
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have h0 : p - p₀ = (0, p.2 - p₀.2) := Prod.ext (by simp [hx1, hx0]) rfl
          rwa [← h0]
        · intro p₁ hp₁ p₂ hp₂ hEq
          have hx1 : p₁.1 = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
          have hx2 : p₂.1 = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
          exact Prod.ext (hx1.trans hx2.symm) (sub_left_inj.mp hEq)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    set Xproj : Finset (ZMod P) := D₂.image Prod.fst
    have hXproj_le : Xproj.card ≤ 16 * L := by
      set J : Finset ℤ := Finset.Ico (-(8 * (L : ℤ))) (8 * (L : ℤ))
      have hsubJ : Xproj ⊆ J.image (Int.cast : ℤ → ZMod P) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases Finset.mem_sub.mp hp with ⟨u, hu, v, hv, rfl⟩
        obtain ⟨fu, hfu, rfl⟩ := mem_nsmul_eq_sum_fin hu
        obtain ⟨fv, hfv, rfl⟩ := mem_nsmul_eq_sum_fin hv
        have ha : ∀ i : Fin 8, ((fu i).1 - h₀).val < L := fun i => by
          rcases Finset.mem_image.mp (hfu i) with ⟨h, hh, hEq⟩
          rw [← hEq]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hh).2).2
        have hb : ∀ i : Fin 8, ((fv i).1 - h₀).val < L := fun i => by
          rcases Finset.mem_image.mp (hfv i) with ⟨h, hh, hEq⟩
          rw [← hEq]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hh).2).2
        let z : ℤ := (∑ i : Fin 8, (((fu i).1 - h₀).val : ℤ)) - ∑ i : Fin 8, (((fv i).1 - h₀).val : ℤ)
        refine Finset.mem_image.mpr ⟨z, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
        · have h1 : (0 : ℤ) ≤ ∑ i : Fin 8, (((fu i).1 - h₀).val : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have h2 : ∑ i : Fin 8, (((fv i).1 - h₀).val : ℤ) < 8 * (L : ℤ) := by
            calc ∑ i : Fin 8, (((fv i).1 - h₀).val : ℤ)
                ≤ ∑ _i : Fin 8, ((L : ℤ) - 1) := Finset.sum_le_sum fun i _ => by have := hb i; omega
              _ = 8 * ((L : ℤ) - 1) := by simp; ring
              _ < 8 * (L : ℤ) := by omega
          dsimp only [z]; linarith
        · have h1 : ∑ i : Fin 8, (((fu i).1 - h₀).val : ℤ) < 8 * (L : ℤ) := by
            calc ∑ i : Fin 8, (((fu i).1 - h₀).val : ℤ)
                ≤ ∑ _i : Fin 8, ((L : ℤ) - 1) := Finset.sum_le_sum fun i _ => by have := ha i; omega
              _ = 8 * ((L : ℤ) - 1) := by simp; ring
              _ < 8 * (L : ℤ) := by omega
          have h2 : (0 : ℤ) ≤ ∑ i : Fin 8, (((fv i).1 - h₀).val : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          dsimp only [z]; linarith
        · dsimp only [z]
          push_cast
          simp_rw [ZMod.natCast_zmod_val, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [Prod.fst_sub, Prod.fst_sum]; abel
      have hJcard : J.card = 16 * L := by
        dsimp only [J]; rw [Int.card_Ico]; omega
      exact (Finset.card_le_card hsubJ).trans (Finset.card_image_le.trans_eq hJcard)
    have hpart := Finset.card_eq_sum_card_fiberwise (s := D₂) (t := Xproj) (f := Prod.fst)
      (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
    rw [hpart]
    calc ∑ x ∈ Xproj, (D₂.filter fun p => p.1 = x).card
        ≤ ∑ _x ∈ Xproj, M₀n := Finset.sum_le_sum fun x _ => hfib_le x
      _ = Xproj.card * M₀n := by simp
      _ ≤ (16 * L) * M₀n := Nat.mul_le_mul_right M₀n hXproj_le
      _ < P := by linarith
  set bad : Finset (ZMod P) := (D₂.erase 0).image fun d => -(d.1 * d.2⁻¹)
  have hbad_lt : bad.card < (Finset.univ : Finset (ZMod P)).card := by
    rw [Finset.card_univ, ZMod.card P]
    exact Finset.card_image_le.trans_lt ((Finset.card_erase_le).trans_lt hD₂_lt_P)
  have hne_sdiff : ((Finset.univ : Finset (ZMod P)) \ bad).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact not_le_of_gt hbad_lt (Finset.card_le_card h)
  obtain ⟨lam, hlam_mem⟩ := hne_sdiff
  have hlam_not : lam ∉ bad := (Finset.mem_sdiff.mp hlam_mem).2
  let π : ZMod P × ZMod P →+ ZMod P :=
    { toFun := fun p => p.1 + lam * p.2
      map_zero' := by simp
      map_add' := fun p q => by simp; ring }
  have hker : ∀ d ∈ D₂, π d = 0 → d = 0 := fun d hd hπ => by
    by_contra hd0
    have hd_er : d ∈ D₂.erase 0 := Finset.mem_erase.mpr ⟨hd0, hd⟩
    by_cases h2 : d.2 = 0
    · have h1 : d.1 = 0 := by simpa [π, h2] using hπ
      exact hd0 (Prod.ext h1 h2)
    · have hlam_eq : lam = -(d.1 * d.2⁻¹) := by
        have hmul : lam * d.2 = -d.1 := eq_neg_of_add_eq_zero_right hπ
        calc lam = (lam * d.2) * d.2⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h2, mul_one]
          _ = -(d.1 * d.2⁻¹) := by rw [hmul, neg_mul]
      exact hlam_not (Finset.mem_image.mpr ⟨d, hd_er, hlam_eq.symm⟩)
  set B : Finset (ZMod P) := Γ₂.image π
  have hπ_inj_2 : Set.InjOn π ((2 • Γ₂ - 2 • Γ₂ : Finset (ZMod P × ZMod P)) : Set _) := fun p₁ hp₁ p₂ hp₂ hEq => by
    have hsub : p₁ - p₂ ∈ D₂ := nsmul_sub_nsmul_mono hΓ₂ne (by omega : 4 ≤ 8)
      (nsmul_sub_sub_subset Γ₂ 2 2 2 2 (Finset.sub_mem_sub (Finset.mem_coe.mp hp₁) (Finset.mem_coe.mp hp₂)))
    exact sub_eq_zero.mp (hker _ hsub (by rw [map_sub, hEq, sub_self]))
  have hπ_inj_Γ₂ : Set.InjOn π (Γ₂ : Set _) := fun p₁ hp₁ p₂ hp₂ hEq => by
    have hsub : p₁ - p₂ ∈ D₂ := nsmul_sub_nsmul_mono hΓ₂ne (by omega : 1 ≤ 8)
      (by rw [one_nsmul]; exact Finset.sub_mem_sub (Finset.mem_coe.mp hp₁) (Finset.mem_coe.mp hp₂))
    exact sub_eq_zero.mp (hker _ hsub (by rw [map_sub, hEq, sub_self]))
  have hB_card : α₂ * (P : ℝ) ≤ (B.card : ℝ) := by
    rw [Finset.card_image_of_injOn hπ_inj_Γ₂, hΓ₂_card]; exact hH₂_card
  obtain ⟨S₀, hS₀card, hS₀cov⟩ := bogolyubov_bohrSet hP B hα₂ hB_card
  have h2B_eq : 2 • B - 2 • B = (2 • Γ₂ - 2 • Γ₂).image π := (image_nsmul_sub_addHom π Γ₂ 2 2).symm
  have hpre : ∀ u : ZMod P, ∃ p : ZMod P × ZMod P,
      u ∈ 2 • B - 2 • B → p ∈ 2 • Γ₂ - 2 • Γ₂ ∧ π p = u := fun u => by
    by_cases hu : u ∈ 2 • B - 2 • B
    · rw [h2B_eq] at hu; rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      exact ⟨p, fun _ => ⟨hp, rfl⟩⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose invπ hinvπ using hpre
  let X : ZMod P → ZMod P := fun u => (invπ u).1
  let Y : ZMod P → ZMod P := fun u => (invπ u).2
  have hinvπ_left : ∀ p ∈ 2 • Γ₂ - 2 • Γ₂, invπ (π p) = p := fun p hp => by
    have hmem : π p ∈ 2 • B - 2 • B := h2B_eq.symm ▸ Finset.mem_image_of_mem π hp
    exact hπ_inj_2 (hinvπ _ hmem).1 hp (hinvπ _ hmem).2
  have hinvπ_add : ∀ u ∈ 2 • B - 2 • B, ∀ v ∈ 2 • B - 2 • B, u + v ∈ 2 • B - 2 • B →
      invπ (u + v) = invπ u + invπ v := fun u hu v hv huv => by
    have h1 := hinvπ u hu; have h2 := hinvπ v hv; have h3 := hinvπ (u + v) huv
    have hdiff : invπ (u + v) - (invπ u + invπ v) ∈ D₂ :=
      nsmul_sub_nsmul_mono hΓ₂ne (by omega : 6 ≤ 8)
        (nsmul_sub_sub_subset Γ₂ 2 2 4 4 (Finset.sub_mem_sub h3.1 (nsmul_sub_add_subset Γ₂ 2 2 2 2 (Finset.add_mem_add h1.1 h2.1))))
    exact sub_eq_zero.mp (hker _ hdiff (by rw [map_sub, map_add, h1.2, h2.2, h3.2, sub_self]))
  have hinvπ_zero : invπ 0 = 0 := by
    have h0 : (0 : ZMod P × ZMod P) ∈ 2 • Γ₂ - 2 • Γ₂ := by
      obtain ⟨g₀, hg₀⟩ := hΓ₂ne
      exact Finset.mem_sub.mpr ⟨2 • g₀, nsmul_mem_nsmul hg₀ 2, 2 • g₀, nsmul_mem_nsmul hg₀ 2, sub_self _⟩
    simpa [map_zero] using hinvπ_left 0 h0
  have h2B_neg : ∀ u ∈ 2 • B - 2 • B, -u ∈ 2 • B - 2 • B := fun u hu => by
    rcases Finset.mem_sub.mp hu with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_sub.mpr ⟨b, hb, a, ha, by abel⟩
  have hinvπ_neg : ∀ u ∈ 2 • B - 2 • B, invπ (-u) = -invπ u := fun u hu => by
    have h0 : (0 : ZMod P) ∈ 2 • B - 2 • B := by
      rw [h2B_eq]; obtain ⟨g₀, hg₀⟩ := hΓ₂ne
      exact Finset.mem_image.mpr ⟨0, Finset.mem_sub.mpr ⟨2 • g₀, nsmul_mem_nsmul hg₀ 2, 2 • g₀, nsmul_mem_nsmul hg₀ 2, sub_self _⟩, map_zero π⟩
    have ha := hinvπ_add u hu (-u) (h2B_neg u hu) (by simpa using h0)
    rw [add_neg_cancel, hinvπ_zero] at ha
    exact eq_neg_of_add_eq_zero_right ha.symm
  set U₀ : Finset (ZMod P) := (2 • B - 2 • B).filter fun u => X u = 0 ∧ u ≠ 0
  have hU₀_card : U₀.card ≤ M₀n := by
    refine (Finset.card_le_card_of_injOn Y ?_ ?_).trans hF₁₆_card
    · intro u hu
      have huB : u ∈ 2 • B - 2 • B := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
      have huX : X u = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.1
      have hmem2 : invπ u ∈ 2 • Γ₂ - 2 • Γ₂ := (hinvπ u huB).1
      have hmem2' : invπ u ∈ 2 • Γ₁ - 2 • Γ₁ := by
        rcases Finset.mem_sub.mp hmem2 with ⟨a, ha, b, hb, hEq⟩
        rw [two_nsmul] at ha hb
        rcases Finset.mem_add.mp ha with ⟨a1, ha1, a2, ha2, rfl⟩
        rcases Finset.mem_add.mp hb with ⟨b1, hb1, b2, hb2, rfl⟩
        rw [← hEq]; exact Finset.mem_sub.mpr ⟨a1 + a2, by rw [two_nsmul]; exact Finset.add_mem_add (hΓ₂_sub ha1) (hΓ₂_sub ha2),
          b1 + b2, by rw [two_nsmul]; exact Finset.add_mem_add (hΓ₂_sub hb1) (hΓ₂_sub hb2), rfl⟩
      have hmem16 : invπ u ∈ 16 • Γ₁ - 16 • Γ₁ := nsmul_sub_nsmul_mono hΓ₁ne (by omega : 2 ≤ 16) hmem2'
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hpair : ((0 : ZMod P), Y u) = invπ u := Prod.ext huX.symm rfl
      rwa [hpair]
    · intro u₁ hu₁ u₂ hu₂ hEq
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)
      have hp1 : u₁ = π (invπ u₁) := (hinvπ u₁ h1.1).2.symm
      have hp2 : u₂ = π (invπ u₂) := (hinvπ u₂ h2.1).2.symm
      rw [hp1, hp2]; dsimp only [π]
      change X u₁ + lam * Y u₁ = X u₂ + lam * Y u₂
      rw [h1.2.1, h2.2.1, hEq]
  set S₁ : Finset (ZMod P) := S₀ ∪ U₀.image fun u => u⁻¹ * ((P / 2 : ℕ) : ZMod P)
  have hS₁_card : S₁.card ≤ dS₁ := by
    calc S₁.card ≤ S₀.card + (U₀.image fun u => u⁻¹ * ((P / 2 : ℕ) : ZMod P)).card := Finset.card_union_le _ _
      _ ≤ dS₀ + M₀n := Nat.add_le_add (Nat.le_floor hS₀card) (Finset.card_image_le.trans hU₀_card)
  have hS₁_cov : BohrSet S₁ (1 / 4) ⊆ 2 • B - 2 • B :=
    (bohrSet_subset_of_subset Finset.subset_union_left).trans hS₀cov
  have hX_zero : ∀ u ∈ BohrSet S₁ (1 / 4), X u = 0 → u = 0 := fun u hu hXu => by
    by_contra hu0
    have huU₀ : u ∈ U₀ := Finset.mem_filter.mpr ⟨hS₁_cov hu, hXu, hu0⟩
    have hr_mem : u⁻¹ * ((P / 2 : ℕ) : ZMod P) ∈ S₁ :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ huU₀)
    have htd := mem_bohrSet.mp hu _ hr_mem
    have hprod : u⁻¹ * ((P / 2 : ℕ) : ZMod P) * u = ((P / 2 : ℕ) : ZMod P) := by
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    rw [hprod, ZMod.val_natCast_of_lt (Nat.div_lt_self hP.pos (by norm_num))] at htd
    have hhalf : ((P / 2 : ℕ) : ℝ) / (P : ℝ) ≤ 1 / 2 := (div_le_iff₀ hPR).mpr (by
      have hle : (2 : ℝ) * ((P / 2 : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 2 * (P / 2) ≤ P)
      linarith)
    have hthird : (1 / 3 : ℝ) ≤ ((P / 2 : ℕ) : ℝ) / (P : ℝ) := (le_div_iff₀ hPR).mpr (by
      have hle : (P : ℝ) ≤ (3 : ℝ) * ((P / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : P ≤ 3 * (P / 2))
      linarith)
    rw [torusDist_of_nonneg_of_le_half (by positivity) hhalf] at htd
    linarith
  have hX_inj : Set.InjOn X ((BohrSet S₁ (1 / 8) : Finset (ZMod P)) : Set _) := fun u₁ hu₁ u₂ hu₂ hEq => by
    have hdiff : u₁ - u₂ ∈ BohrSet S₁ (1 / 4) := by
      have hs := sub_mem_bohrSet (Finset.mem_coe.mp hu₁) (Finset.mem_coe.mp hu₂)
      rwa [show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] at hs
    have h1 := hS₁_cov (bohrSet_mono S₁ (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4) (Finset.mem_coe.mp hu₁))
    have h2 := hS₁_cov (bohrSet_mono S₁ (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4) (Finset.mem_coe.mp hu₂))
    have hXd : X (u₁ - u₂) = 0 := by
      dsimp only [X]
      rw [sub_eq_add_neg, hinvπ_add u₁ h1 (-u₂) (h2B_neg u₂ h2) (by rw [← sub_eq_add_neg]; exact hS₁_cov hdiff),
        hinvπ_neg u₂ h2]
      simp [show (invπ u₁).1 = (invπ u₂).1 from hEq]
    exact sub_eq_zero.mp (hX_zero _ hdiff hXd)
  set W' : Finset (ZMod P) := (BohrSet S₁ (1 / 64)).image X
  have hW'_card : α₃ * (P : ℝ) ≤ (W'.card : ℝ) := by
    have hinj64 : Set.InjOn X ((BohrSet S₁ (1 / 64) : Finset (ZMod P)) : Set _) :=
      hX_inj.mono (by exact_mod_cast bohrSet_mono S₁ (by norm_num : (1 / 64 : ℝ) ≤ 1 / 8))
    rw [Finset.card_image_of_injOn hinj64]
    have hlb := bohrSet_card_lower_bound S₁ (ρ := 1 / 64) (by norm_num) (by norm_num)
    rw [show (1 / 64 : ℝ) / 2 = 1 / 128 by norm_num] at hlb
    have hpow : α₃ ≤ (1 / 128 : ℝ) ^ S₁.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hS₁_card
    exact (mul_le_mul_of_nonneg_right hpow hPR.le).trans hlb
  obtain ⟨S₂, hS₂card, hS₂cov⟩ := bogolyubov_bohrSet hP W' hα₃ hW'_card
  have hS₂_sub_X : BohrSet S₂ (1 / 4) ⊆ (BohrSet S₁ (1 / 16)).image X := by
    intro w hw
    rcases Finset.mem_sub.mp (hS₂cov hw) with ⟨a, ha, b, hb, rfl⟩
    rw [two_nsmul] at ha hb
    rcases Finset.mem_add.mp ha with ⟨w1, hw1, w2, hw2, rfl⟩
    rcases Finset.mem_add.mp hb with ⟨w3, hw3, w4, hw4, rfl⟩
    rcases Finset.mem_image.mp hw1 with ⟨u1, hu1, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨u2, hu2, rfl⟩
    rcases Finset.mem_image.mp hw3 with ⟨u3, hu3, rfl⟩
    rcases Finset.mem_image.mp hw4 with ⟨u4, hu4, rfl⟩
    have hu12 : u1 + u2 ∈ BohrSet S₁ (1 / 32) := by
      have := add_mem_bohrSet hu1 hu2; rwa [show (1 / 64 : ℝ) + 1 / 64 = 1 / 32 by norm_num] at this
    have hu34 : u3 + u4 ∈ BohrSet S₁ (1 / 32) := by
      have := add_mem_bohrSet hu3 hu4; rwa [show (1 / 64 : ℝ) + 1 / 64 = 1 / 32 by norm_num] at this
    have hall : u1 + u2 - (u3 + u4) ∈ BohrSet S₁ (1 / 16) := by
      have := sub_mem_bohrSet hu12 hu34; rwa [show (1 / 32 : ℝ) + 1 / 32 = 1 / 16 by norm_num] at this
    have hm : ∀ {r : ℝ} {z : ZMod P}, r ≤ 1 / 4 → z ∈ BohrSet S₁ r → z ∈ 2 • B - 2 • B :=
      fun hr hz => hS₁_cov (bohrSet_mono S₁ hr hz)
    refine Finset.mem_image.mpr ⟨u1 + u2 - (u3 + u4), hall, ?_⟩
    dsimp only [X]
    rw [sub_eq_add_neg,
      hinvπ_add (u1 + u2) (hm (by norm_num) hu12) (-(u3 + u4)) (h2B_neg _ (hm (by norm_num) hu34))
        (by rw [← sub_eq_add_neg]; exact hm (by norm_num) hall),
      hinvπ_neg _ (hm (by norm_num) hu34),
      hinvπ_add u1 (hm (by norm_num) hu1) u2 (hm (by norm_num) hu2) (hm (by norm_num) hu12),
      hinvπ_add u3 (hm (by norm_num) hu3) u4 (hm (by norm_num) hu4) (hm (by norm_num) hu34)]
    simp [sub_eq_add_neg]
  have hXpre : ∀ z : ZMod P, ∃ u : ZMod P,
      z ∈ BohrSet S₂ (1 / 4) → u ∈ BohrSet S₁ (1 / 16) ∧ X u = z := fun z => by
    by_cases hz : z ∈ BohrSet S₂ (1 / 4)
    · rcases Finset.mem_image.mp (hS₂_sub_X hz) with ⟨u, hu, rfl⟩; exact ⟨u, fun _ => ⟨hu, rfl⟩⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose Xinv hXinv using hXpre
  let M : ZMod P → ZMod P := fun z => Y (Xinv z)
  have hXinv_add : ∀ x ∈ BohrSet S₂ (1 / 4), ∀ y ∈ BohrSet S₂ (1 / 4), x + y ∈ BohrSet S₂ (1 / 4) →
      Xinv (x + y) = Xinv x + Xinv y := fun x hx y hy hxy => by
    have h1 := hXinv x hx; have h2 := hXinv y hy; have h3 := hXinv (x + y) hxy
    have h12 : Xinv x + Xinv y ∈ BohrSet S₁ (1 / 8) := by
      have := add_mem_bohrSet h1.1 h2.1; rwa [show (1 / 16 : ℝ) + 1 / 16 = 1 / 8 by norm_num] at this
    have h3' : Xinv (x + y) ∈ BohrSet S₁ (1 / 8) := bohrSet_mono S₁ (by norm_num) h3.1
    refine hX_inj h3' h12 ?_
    rw [h3.2]
    dsimp only [X]
    rw [hinvπ_add _ (hS₁_cov (bohrSet_mono S₁ (by norm_num) h1.1))
      _ (hS₁_cov (bohrSet_mono S₁ (by norm_num) h2.1))
      (hS₁_cov (bohrSet_mono S₁ (by norm_num) h12))]
    simp [show (invπ (Xinv x)).1 = x from h1.2, show (invπ (Xinv y)).1 = y from h2.2]
  have hM_add : IsLocAdd S₂ (1 / 4) M := fun x hx y hy hxy => by
    dsimp only [M]
    rw [hXinv_add x hx y hy hxy]
    have h1 := (hXinv x hx).1; have h2 := (hXinv y hy).1
    have h12 : Xinv x + Xinv y ∈ BohrSet S₁ (1 / 8) := by
      have := add_mem_bohrSet h1 h2; rwa [show (1 / 16 : ℝ) + 1 / 16 = 1 / 8 by norm_num] at this
    dsimp only [Y]
    rw [hinvπ_add _ (hS₁_cov (bohrSet_mono S₁ (by norm_num) h1))
      _ (hS₁_cov (bohrSet_mono S₁ (by norm_num) h2))
      (hS₁_cov (bohrSet_mono S₁ (by norm_num) h12))]
    rfl
  have hXinv_zero : Xinv 0 = 0 := by
    have h0 := hXinv 0 (zero_mem_bohrSet S₂ (by norm_num))
    exact hX_zero _ (bohrSet_mono S₁ (by norm_num) h0.1) h0.2
  have hM_zero : M 0 = 0 := by dsimp only [M, Y]; rw [hXinv_zero, hinvπ_zero]; rfl
  have hM_neg : ∀ x ∈ BohrSet S₂ (1 / 4), M (-x) = -M x := fun x hx => by
    have ha := hM_add x hx (-x) (neg_mem_bohrSet hx) (by rw [add_neg_cancel]; exact zero_mem_bohrSet S₂ (by norm_num))
    rw [add_neg_cancel, hM_zero] at ha
    exact eq_neg_of_add_eq_zero_right ha.symm
  refine ⟨S₂, M, Nat.le_floor hS₂card, hM_add, hM_zero, hM_neg, ?_⟩
  intro S' ρ' hS₂S' hρ'0 hρ'1
  set B' : Finset (ZMod P) := BohrSet S' (ρ' / 2)
  have hB'_sub : B' ⊆ BohrSet S₂ (1 / 4) :=
    (bohrSet_subset_of_subset hS₂S').trans (bohrSet_mono S₂ (by linarith))
  have hXinv_inj : Set.InjOn Xinv (B' : Set (ZMod P)) := fun x hx y hy hEq => by
    rw [← (hXinv x (hB'_sub hx)).2, ← (hXinv y (hB'_sub hy)).2, hEq]
  set U' : Finset (ZMod P) := B'.image Xinv
  have hU'_card : U'.card = B'.card := Finset.card_image_of_injOn hXinv_inj
  have havg_U' : ∑ b₀ : ZMod P, (B.filter fun b => b - b₀ ∈ U').card = B.card * B'.card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    calc ∑ b ∈ B, ∑ b₀ : ZMod P, (if b - b₀ ∈ U' then 1 else 0)
        = ∑ _b ∈ B, U'.card := Finset.sum_congr rfl fun b _ => by
          have hbij : ∑ b₀ : ZMod P, (if b - b₀ ∈ U' then 1 else 0) = ∑ z : ZMod P, (if z ∈ U' then 1 else 0) :=
            Fintype.sum_equiv (Equiv.subLeft b) _ _ fun _ => rfl
          rw [hbij, ← Finset.card_filter]; simp
      _ = B.card * B'.card := by rw [Finset.sum_const, smul_eq_mul, hU'_card]
  obtain ⟨b₀, _, hb₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod P))
    (fun b₀ => (B.filter fun b => b - b₀ ∈ U').card) ⟨0, Finset.mem_univ 0⟩
  set Bg : Finset (ZMod P) := B.filter fun b => b - b₀ ∈ U'
  have hBg_card : α₂ * (B'.card : ℝ) ≤ (Bg.card : ℝ) := by
    have hsum_le : B.card * B'.card ≤ P * Bg.card := by
      rw [← havg_U']
      calc ∑ x : ZMod P, (B.filter fun b => b - x ∈ U').card
          ≤ ∑ _x : ZMod P, Bg.card := Finset.sum_le_sum fun x _ => hb₀_max x (Finset.mem_univ x)
        _ = P * Bg.card := by simp [ZMod.card P]
    have hsumR : (B.card : ℝ) * (B'.card : ℝ) ≤ (P : ℝ) * (Bg.card : ℝ) := by exact_mod_cast hsum_le
    have h1 : (P : ℝ) * (α₂ * (B'.card : ℝ)) ≤ (P : ℝ) * (Bg.card : ℝ) := by
      calc (P : ℝ) * (α₂ * (B'.card : ℝ)) = (α₂ * (P : ℝ)) * (B'.card : ℝ) := by ring
        _ ≤ (B.card : ℝ) * (B'.card : ℝ) := mul_le_mul_of_nonneg_right hB_card (Nat.cast_nonneg _)
        _ ≤ (P : ℝ) * (Bg.card : ℝ) := hsumR
    exact le_of_mul_le_mul_left h1 hPR
  have hB'_pos : 0 < B'.card := bohrSet_card_pos S' (by linarith)
  have hBg_ne : Bg.Nonempty := Finset.card_pos.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hα₂ (Nat.cast_pos.mpr hB'_pos)) hBg_card))
  obtain ⟨b₁, hb₁⟩ := hBg_ne
  have hb_data : ∀ b ∈ Bg, ∃ h ∈ H₂, ∃ y ∈ B', b = π (h, ξ h) ∧ b - b₀ = Xinv y := fun b hb => by
    rcases Finset.mem_filter.mp hb with ⟨hbB, hbU⟩
    rcases Finset.mem_image.mp hbB with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨h, hh, rfl⟩
    rcases Finset.mem_image.mp hbU with ⟨y, hy, hyEq⟩
    exact ⟨h, hh, y, hy, rfl, hyEq.symm⟩
  obtain ⟨h₁, hh₁, y₁, hy₁, hb₁_eq, hb₁_sub⟩ := hb_data b₁ hb₁
  set hstar : ZMod P := h₁ - y₁
  set cstar : ZMod P := ξ h₁ - M y₁
  set Yg : Finset (ZMod P) := Bg.image fun b => X (b - b₀)
  have hYg_sub : Yg ⊆ B' := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    obtain ⟨_, _, y', hy', _, hsub⟩ := hb_data b hb
    rw [hsub, (hXinv y' (hB'_sub hy')).2]; exact hy'
  have hYg_card : Yg.card = Bg.card := Finset.card_image_of_injOn fun b hb b' hb' hEq => by
    obtain ⟨_, _, y, hy, _, hsub⟩ := hb_data b hb
    obtain ⟨_, _, y', hy', _, hsub'⟩ := hb_data b' hb'
    rw [hsub, hsub', (hXinv y (hB'_sub hy)).2, (hXinv y' (hB'_sub hy')).2] at hEq
    subst hEq
    exact sub_left_inj.mp (hsub.trans hsub'.symm)
  have hYg_corr : ∀ y ∈ Yg, δ ^ 8 / 2 ≤ ‖dft P (diffOp (hstar + y) f) (M y + cstar)‖ ^ 2 := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    obtain ⟨h, hh, y', hy', hb_eq, hb_sub⟩ := hb_data b hb
    have hy_eq : X (b - b₀) = y' := by rw [hb_sub, (hXinv y' (hB'_sub hy')).2]
    rw [hy_eq]
    have hdiff_mem : b - b₁ ∈ BohrSet S₁ (1 / 8) := by
      have hsub : b - b₁ = Xinv y' - Xinv y₁ := by rw [← hb_sub, ← hb₁_sub]; abel
      rw [hsub]
      have := sub_mem_bohrSet (hXinv y' (hB'_sub hy')).1 (hXinv y₁ (hB'_sub hy₁)).1
      rwa [show (1 / 16 : ℝ) + 1 / 16 = 1 / 8 by norm_num] at this
    have hdiff_2Γ : (h - h₁, ξ h - ξ h₁) ∈ 2 • Γ₂ - 2 • Γ₂ :=
      nsmul_sub_nsmul_mono hΓ₂ne (by omega : 1 ≤ 2) (by
        rw [one_nsmul]; exact Finset.sub_mem_sub (Finset.mem_image_of_mem _ hh) (Finset.mem_image_of_mem _ hh₁))
    have hπ_diff : π (h - h₁, ξ h - ξ h₁) = b - b₁ := by
      rw [hb_eq, hb₁_eq, ← map_sub]; rfl
    have hinv_eq : invπ (b - b₁) = (h - h₁, ξ h - ξ h₁) := by
      rw [← hπ_diff]; exact hinvπ_left _ hdiff_2Γ
    have hinv_lin : invπ (b - b₁) = invπ (Xinv y') - invπ (Xinv y₁) := by
      have hsub : b - b₁ = Xinv y' - Xinv y₁ := by rw [← hb_sub, ← hb₁_sub]; abel
      rw [hsub, sub_eq_add_neg,
        hinvπ_add _ (hS₁_cov (bohrSet_mono S₁ (by norm_num) (hXinv y' (hB'_sub hy')).1))
          _ (h2B_neg _ (hS₁_cov (bohrSet_mono S₁ (by norm_num) (hXinv y₁ (hB'_sub hy₁)).1)))
          (by rw [← sub_eq_add_neg, ← hsub]; exact hS₁_cov (bohrSet_mono S₁ (by norm_num) hdiff_mem)),
        hinvπ_neg _ (hS₁_cov (bohrSet_mono S₁ (by norm_num) (hXinv y₁ (hB'_sub hy₁)).1)), ← sub_eq_add_neg]
    have hpair := hinv_eq.symm.trans hinv_lin
    have hh_eq : h = hstar + y' := by
      have h1 := congrArg Prod.fst hpair
      dsimp only [Prod.fst_sub] at h1
      rw [show (invπ (Xinv y')).1 = y' from (hXinv y' (hB'_sub hy')).2,
        show (invπ (Xinv y₁)).1 = y₁ from (hXinv y₁ (hB'_sub hy₁)).2] at h1
      dsimp only [hstar]; linear_combination h1
    have hξ_eq : ξ h = M y' + cstar := by
      have h2 := congrArg Prod.snd hpair
      dsimp only [Prod.snd_sub] at h2
      dsimp only [cstar, M, Y]; linear_combination h2
    rw [← hh_eq, ← hξ_eq]
    exact hHdft h (hH₁sub (Finset.mem_filter.mp hh).1)
  have hc_eq : c_lin = α₂ * δ ^ 16 / 4 := by dsimp only [c_lin]; rw [min_eq_left hδ1]
  rw [hc_eq]
  exact bohr_corr_from_shifted_subset hδ hα₂ hρ'0 hρ'1 hf hS₂S' hM_add hM_neg hYg_sub
    (by rw [hYg_card]; exact hBg_card) hYg_corr

end

end MrtTt2018
