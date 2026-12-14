import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SCell
namespace KcShift95.Reduction
open scoped BigOperators
open Classical KcThm26.BadB.Sh
noncomputable def rFibS (N : ℤ) (g : ℕ) (v : ℕ × ℕ) : ℝ :=
  (((((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
def CellProp3 (X : ℝ) (N : ℤ) (δ c₀ C_F : ℝ) : Prop :=
  ∀ D Y M N₀ c a G i₁ i₂ i₃ : ℕ, ∀ j₁ j₀ : ℤ,
    1 ≤ D → 1 ≤ Y → X ^ δ ≤ (M : ℝ) → X ^ δ ≤ (N₀ : ℝ) →
    (N.natAbs : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
    Squarefree c → Squarefree a → Nat.Coprime c a → Nat.Coprime c N.natAbs → Nat.Coprime a N.natAbs →
    ((c * a : ℕ) : ℝ) ≤ X ^ c₀ →
    (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) →
    1 ≤ G → i₁ < G → i₂ < G → i₃ < G →
    let A : ℝ := (D : ℝ) * (Y : ℝ) * (M : ℝ)
    let a₁ : ℝ := 1 + 15 * (i₁ : ℝ) / (G : ℝ)
    let a₂ : ℝ := 1 + 15 * ((i₁ : ℝ) + 1) / (G : ℝ)
    let b₁ : ℝ := 1 + (i₂ : ℝ) / (G : ℝ)
    let b₂ : ℝ := 1 + ((i₂ : ℝ) + 1) / (G : ℝ)
    ((((Finset.range N.natAbs) ×ˢ (Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ
        Finset.Icc N₀ (2 * N₀))).filter
      (fun t : ℕ × (ℕ × ℕ) =>
        N ∣ (t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ) ∧
        Int.gcd (t.2.1 : ℤ) (((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N) = 1 ∧
        c ∣ t.2.1 ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) +
          j₁ * ((((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℕ) : ℤ) ∧
        A * a₁ ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ A * a₂ ∧
        (N₀ : ℝ) * b₁ ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ (N₀ : ℝ) * b₂ ∧
        (i₃ : ℝ) / (G : ℝ) ≤ rFibS N t.1 t.2 ∧
        rFibS N t.1 t.2 ≤ ((i₃ : ℝ) + 1) / (G : ℝ))).card : ℝ) ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
          C_F * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-c₀))


set_option maxHeartbeats 4000000 in
theorem cell3_of_fiber (hF : KcShiftTII.FiberEquiShiftStmt) {δ : ℝ} (hδ0 : 0 < δ)
    (N : ℤ) (hN : N ≠ 0) :
    ∃ c₀ C_F : ℝ, 0 < c₀ ∧ 0 < C_F ∧ ∃ X₇ : ℝ, ∀ X : ℝ, X₇ ≤ X → CellProp3 X N δ c₀ C_F := by
  classical
  obtain ⟨C, hC, hmat⟩ := hF
  have hNa0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have hτ1 : (1 : ℝ) ≤ ((-N).natAbs.divisors.card : ℝ) := by
    rw [Int.natAbs_neg]
    have : 0 < N.natAbs.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hNa0⟩
    exact_mod_cast this
  refine ⟨δ / 64, C * ((-N).natAbs.divisors.card : ℝ) ^ 3, by positivity,
    mul_pos hC (by positivity), 1, ?_⟩
  intro X hX D Y M N₀ c a G i₁ i₂ i₃ j₁ j₀ hD hY hM hN₀ hHDYMN hcsq hasq hca hcH haH hcaH hline hG hi₁ hi₂ hi₃
  have hXpos : (0 : ℝ) < X := by linarith
  have hXd : (1 : ℝ) ≤ X ^ δ := Real.one_le_rpow hX hδ0.le
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by linarith) hM
  have hN₀pos : (0 : ℝ) < N₀ := lt_of_lt_of_le (by linarith) hN₀
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  set A : ℝ := (D : ℝ) * Y * M with hAdef
  have hMA : (M : ℝ) ≤ A := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) * Y := by nlinarith
    nlinarith
  have hA : X ^ δ ≤ A := hM.trans hMA
  have hApos : 0 < A := by linarith
  have hc1 : 0 < c := Nat.pos_of_ne_zero hcsq.ne_zero
  have ha1 : 0 < a := Nat.pos_of_ne_zero hasq.ne_zero
  have hS1 : 0 < c * a := Nat.mul_pos hc1 ha1
  have hSsq : Squarefree (c * a) := (Nat.squarefree_mul hca).mpr ⟨hcsq, hasq⟩
  have hSH : Nat.Coprime (c * a) (-N).natAbs := by
    rw [Int.natAbs_neg]; exact Nat.Coprime.mul_left hcH haH
  let ap : ℕ → ℤ := fun p => if p ∣ c then 1 else j₀
  let bp : ℕ → ℤ := fun p => if p ∣ c then 0 else j₁
  have hlineF : ∀ p ∈ (c * a).primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p) := by
    intro p hp ⟨h1, h2⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hpc : p ∣ c
    · simp only [ap, hpc, ite_true] at h1
      have : p ∣ 1 := by exact_mod_cast h1
      exact hpp.not_dvd_one this
    · simp only [ap, bp, hpc, ite_false] at h1 h2
      have hpa : p ∣ a :=
        ((Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left hpc
      exact hline p (Nat.mem_primeFactors.mpr ⟨hpp, hpa, hasq.ne_zero⟩) ⟨h1, h2⟩
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  set a₁ : ℝ := 1 + 15 * (i₁ : ℝ) / (G : ℝ)
  set a₂ : ℝ := 1 + 15 * ((i₁ : ℝ) + 1) / (G : ℝ)
  set b₁ : ℝ := 1 + (i₂ : ℝ) / (G : ℝ)
  set b₂ : ℝ := 1 + ((i₂ : ℝ) + 1) / (G : ℝ)
  set c₁ : ℝ := (i₃ : ℝ) / (G : ℝ)
  set c₂ : ℝ := ((i₃ : ℝ) + 1) / (G : ℝ)
  have ha₁ : 1 ≤ a₁ := by
    have : 0 ≤ 15 * (i₁ : ℝ) / (G : ℝ) := by positivity
    linarith
  have ha₁₂ : a₁ ≤ a₂ := by
    have : 15 * (i₁ : ℝ) / (G : ℝ) ≤ 15 * ((i₁ : ℝ) + 1) / (G : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hGpos.le
    linarith
  have ha₂ : a₂ ≤ 16 := by
    have h1 : ((i₁ : ℝ) + 1) / (G : ℝ) ≤ 1 := by
      rw [div_le_one hGpos]
      have : i₁ + 1 ≤ G := hi₁
      exact_mod_cast this
    have h2 : 15 * ((i₁ : ℝ) + 1) / (G : ℝ) = 15 * (((i₁ : ℝ) + 1) / (G : ℝ)) := by ring
    linarith
  have hb₁ : 1 ≤ b₁ := by
    have : 0 ≤ (i₂ : ℝ) / (G : ℝ) := by positivity
    linarith
  have hb₁₂ : b₁ ≤ b₂ := by
    have : (i₂ : ℝ) / (G : ℝ) ≤ ((i₂ : ℝ) + 1) / (G : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hGpos.le
    linarith
  have hb₂ : b₂ ≤ 2 := by
    have h1 : ((i₂ : ℝ) + 1) / (G : ℝ) ≤ 1 := by
      rw [div_le_one hGpos]
      have : i₂ + 1 ≤ G := hi₂
      exact_mod_cast this
    linarith
  have hc₁ : (0 : ℝ) ≤ (i₃ : ℝ) / G := by positivity
  have hc₁₂ : (i₃ : ℝ) / G ≤ ((i₃ : ℝ) + 1) / G :=
    div_le_div_of_nonneg_right (by linarith) hGpos.le
  have hc₂ : ((i₃ : ℝ) + 1) / G ≤ 1 := by
    rw [div_le_one hGpos]
    have : i₃ + 1 ≤ G := hi₃
    exact_mod_cast this
  have hmin : X ^ δ ≤ min A (N₀ : ℝ) := le_min hA hN₀
  have hminpos : 0 < min A (N₀ : ℝ) := lt_of_lt_of_le (by linarith) hmin
  have hSsmall : ((c * a : ℕ) : ℝ) ≤ min A (N₀ : ℝ) ^ (1 / 64 : ℝ) := by
    refine hcaH.trans ?_
    calc X ^ (δ / 64) = (X ^ δ) ^ (1 / 64 : ℝ) := by
          rw [← Real.rpow_mul hXpos.le]; ring_nf
      _ ≤ min A (N₀ : ℝ) ^ (1 / 64 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hmin (by norm_num)
  have hDAB : ((-N).natAbs : ℝ) ≤ A * (N₀ : ℝ) := by
    rw [Int.natAbs_neg]; rw [hAdef]; linarith
  set W : ℤ := 32 * (((D * Y * M : ℕ) : ℤ) + 1) * ((N₀ : ℤ) + 1) with hWdef
  have hW : 32 * (A + 1) * ((N₀ : ℝ) + 1) ≤ (W : ℝ) := by
    rw [hWdef, hAdef]; push_cast; exact le_rfl
  have h := hmat (-N) (c * a) A (N₀ : ℝ) a₁ a₂ b₁ b₂ ((i₃ : ℝ) / G) (((i₃ : ℝ) + 1) / G) ap bp W
    (neg_ne_zero.mpr hN) hS1 hApos hN₀pos hDAB hSsq hSH hSsmall hlineF ha₁ ha₁₂ ha₂ hb₁ hb₁₂ (by linarith) hc₁ hc₁₂ hc₂ hW
  -- the injection into the matrix region
  set T := ((Finset.range N.natAbs) ×ˢ (Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ
        Finset.Icc N₀ (2 * N₀))).filter
      (fun t : ℕ × (ℕ × ℕ) =>
        N ∣ (t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ) ∧
        Int.gcd (t.2.1 : ℤ) (((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N) = 1 ∧
        c ∣ t.2.1 ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) +
          j₁ * ((((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℕ) : ℤ) ∧
        A * a₁ ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ A * a₂ ∧
        (N₀ : ℝ) * b₁ ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ (N₀ : ℝ) * b₂ ∧
        (i₃ : ℝ) / (G : ℝ) ≤
          (((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ) ∧
        (((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ) ≤ ((i₃ : ℝ) + 1) / (G : ℝ)) with hTdef
  have hM1 : 0 < M := Nat.cast_pos.mp hMpos
  have hDYM : 0 < D * Y * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1
  have hmem : ∀ t ∈ T, cellMat N t ∈
      KcShiftTII.fiberRegion (-N) A (N₀ : ℝ) a₁ a₂ b₁ b₂ ((i₃ : ℝ) / G) (((i₃ : ℝ) + 1) / G) (c * a) ap bp W := by
    intro t ht
    simp only [hTdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at ht
    obtain ⟨⟨htH, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hdvd, hgcd, hcx, hax, hxa1, hxa2, hyb1, hyb2, hr1, hr2⟩ := ht
    have hxpos : 0 < t.2.1 := lt_of_lt_of_le hDYM hx1
    have hxr : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hxpos
    set z : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N with hz
    obtain ⟨hzx, hlt⟩ := inv_props hxpos hgcd
    set x0 : ℤ := ((((z : ZMod t.2.1)⁻¹).val : ℕ) : ℤ) with hx0
    have hyz : (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + N * z := by
      rw [hz, Int.mul_ediv_cancel' hdvd]; ring
    have hxd : (t.2.1 : ℤ) ∣ x0 * (t.2.2 : ℤ) - N := by
      obtain ⟨q, hq⟩ := hzx
      exact ⟨x0 * (t.1 : ℤ) + N * q, by rw [hyz]; linear_combination N * hq⟩
    have hdet : (t.2.1 : ℤ) * ((x0 * (t.2.2 : ℤ) - N) / (t.2.1 : ℤ)) - x0 * (t.2.2 : ℤ) =
        -N := by
      rw [Int.mul_ediv_cancel' hxd]; ring
    have hx1r : A * a₁ ≤ ((t.2.1 : ℤ) : ℝ) := by exact_mod_cast hxa1
    have hx2r : ((t.2.1 : ℤ) : ℝ) ≤ A * a₂ := by exact_mod_cast hxa2
    have hy1r : (N₀ : ℝ) * b₁ ≤ ((t.2.2 : ℤ) : ℝ) := by exact_mod_cast hyb1
    have hy2r : ((t.2.2 : ℤ) : ℝ) ≤ (N₀ : ℝ) * b₂ := by exact_mod_cast hyb2
    have hcx1 : (i₃ : ℝ) / G * ((t.2.1 : ℤ) : ℝ) ≤ (x0 : ℝ) := by
      have := (le_div_iff₀ hxr).mp hr1
      rw [hx0]; push_cast at this ⊢; exact this
    have hcx2 : (x0 : ℝ) ≤ ((i₃ : ℝ) + 1) / G * ((t.2.1 : ℤ) : ℝ) := by
      have := (div_le_iff₀ hxr).mp hr2
      rw [hx0]; push_cast at this ⊢; exact this
    obtain ⟨hcb, hdb⟩ := KcShiftTII.C1.entries_le (D := -N) hApos hN₀pos hDAB ha₁ ha₂ hb₁ (by linarith) hc₁ hc₂ hx1r hx2r hy1r hy2r hcx1 hcx2 hdet
    have hc' := abs_le.mp (le_trans hcb hW)
    have hd' := abs_le.mp (le_trans hdb hW)
    show (((t.2.1 : ℤ), x0), ((t.2.2 : ℤ), (x0 * (t.2.2 : ℤ) - N) / (t.2.1 : ℤ))) ∈ _
    rw [KcShiftTII.C1.mem_fiber]
    refine ⟨⟨hx1r, hx2r, ?_, ?_, hy1r, hy2r, ?_, ?_⟩, ?_, hcx1, hcx2, hdet, ?_, ?_⟩
    · have : ((-W : ℤ) : ℝ) ≤ (x0 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast hc'.2
    · have : ((-W : ℤ) : ℝ) ≤
          (((x0 * (t.2.2 : ℤ) - N) / (t.2.1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast hd'.2
    · exact_mod_cast hxpos.ne'
    · obtain ⟨q, hq⟩ := hzx
      exact ⟨-q, z, by linear_combination hq⟩
    · intro p hp
      by_cases hpc : p ∣ c
      · simp only [ap, bp, hpc, ite_true]
        have : (p : ℤ) ∣ (t.2.1 : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hpc hcx)
        simpa using this
      · simp only [ap, bp, hpc, ite_false]
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpa : p ∣ a :=
          ((Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left hpc
        exact dvd_trans (Int.natCast_dvd_natCast.mpr hpa) hax
  have hinj : Set.InjOn (cellMat N) (T : Set (ℕ × (ℕ × ℕ))) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [hTdef, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc, Set.mem_setOf_eq] at ht₁ ht₂
    exact cellMat_inj hN ht₁.1.1 ht₂.1.1 (lt_of_lt_of_le hDYM ht₁.1.2.1.1) ht₁.2.1 ht₂.2.1
      ht₁.2.2.1 ht₂.2.2.1 heq
  have hcard : (T.card : ℝ) ≤
      ((KcShiftTII.fiberRegion (-N) A (N₀ : ℝ) a₁ a₂ b₁ b₂ ((i₃ : ℝ) / G) (((i₃ : ℝ) + 1) / G) (c * a) ap bp
        W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (cellMat N) hmem hinj
  -- the main term and the error term
  have hP := KcThm26.BadB.L7_prod_inv_succ_le (c * a) hSsq
  have hP0 : 0 ≤ ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hcG : ((i₃ : ℝ) + 1) / G - i₃ / G = 1 / G := by field_simp; ring
  have hca_r : ((c * a : ℕ) : ℝ) = (c : ℝ) * a := by push_cast; ring
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc1
  have har : (0 : ℝ) < a := by exact_mod_cast ha1
  have haG : a₂ - a₁ = 15 / (G : ℝ) := by simp only [a₁, a₂]; field_simp; ring
  have hbG : b₂ - b₁ = 1 / (G : ℝ) := by simp only [b₁, b₂]; field_simp; ring
  have hmain : (6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (((i₃ : ℝ) + 1) / G - i₃ / G) *
      (∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) ≤ 10 / ((G : ℝ)^3 * c * a) := by
    rw [haG, hbG, hcG]
    rw [hca_r] at hP
    have hpi0 : 0 < Real.pi ^ 2 := by positivity
    have h6 : 6 / Real.pi ^ 2 * 15 ≤ 10 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpi0]
      nlinarith [Real.pi_gt_three]
    calc 6 / Real.pi ^ 2 * (15 / (G : ℝ)) * (1 / (G : ℝ)) * (1 / (G : ℝ)) *
          ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
        = (6 / Real.pi ^ 2 * 15) * (1 / (G : ℝ)^3) *
          ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by ring
      _ ≤ 10 * (1 / (G : ℝ)^3) * (1 / ((c : ℝ) * a)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h6 (by positivity)) hP hP0 (by positivity)
      _ = 10 / ((G : ℝ)^3 * c * a) := by field_simp
  have hS1r : (1 : ℝ) ≤ ((c * a : ℕ) : ℝ) := by exact_mod_cast hS1
  have hS45 : ((c * a : ℕ) : ℝ) ^ 4 ≤ ((c * a : ℕ) : ℝ) ^ 5 :=
    pow_le_pow_right₀ hS1r (by norm_num)
  have hminX : min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤ X ^ (-(δ / 64)) := by
    calc min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤ (X ^ δ) ^ (-1 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hmin (by norm_num)
      _ = X ^ (-(δ / 8)) := by rw [← Real.rpow_mul hXpos.le]; ring_nf
      _ ≤ X ^ (-(δ / 64)) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hτ0 : (0 : ℝ) ≤ ((-N).natAbs.divisors.card : ℝ) ^ 3 := by positivity
  have habs := abs_le.mp h
  calc (T.card : ℝ)
      ≤ _ := hcard
    _ ≤ A * (N₀ : ℝ) * ((6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (((i₃ : ℝ) + 1) / G - i₃ / G) *
          (∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1))) +
        C * ((c * a : ℕ) : ℝ) ^ 4 * A * (N₀ : ℝ) * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
          min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) := by linarith [habs.2]
    _ ≤ A * (N₀ : ℝ) * (10 / ((G : ℝ)^3 * c * a)) +
        A * (N₀ : ℝ) * (C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 *
          X ^ (-(δ / 64))) := by
        have hAN : 0 ≤ A * (N₀ : ℝ) := by positivity
        refine add_le_add (mul_le_mul_of_nonneg_left hmain hAN) ?_
        have e : C * ((c * a : ℕ) : ℝ) ^ 4 * A * (N₀ : ℝ) * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
            min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) = A * (N₀ : ℝ) * (C * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
              (((c * a : ℕ) : ℝ) ^ 4 * min A (N₀ : ℝ) ^ (-1 / 8 : ℝ))) := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ hAN
        have e2 : C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 *
            X ^ (-(δ / 64)) = C * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
              (((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64))) := by ring
        rw [e2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hS45 hminX (by positivity) (by positivity)
    _ = (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        (10 / ((G : ℝ)^3 * (c : ℝ) * (a : ℝ)) +
          C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64))) := by
        rw [hAdef]; ring

end KcShift95.Reduction
