import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.ExtReindex
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.ExtJ0
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.ExtGrid
namespace KcShift95.Reduction
open scoped BigOperators
open Classical KcThm26.BadB.Sh
noncomputable def badIntervals (G : ℕ) (Bad : ℝ → Prop) : Finset ℕ :=
  (Finset.range G).filter (fun i => ∃ r : ℝ, (i : ℝ)/G ≤ r ∧ r ≤ ((i : ℝ)+1)/G ∧
    0 ≤ r ∧ r < 1 ∧ Bad r)
lemma lift_one_cell_bound (G : ℝ) (hG : 1 ≤ G) (I : ℝ) (hI : 0 ≤ I) (AB : ℝ)
    (hAB : 0 ≤ AB) (c a e : ℝ) (he : 0 ≤ e) :
    18*I*AB*(10/(G*c*a)+e) ≤ 18*(G^2*I)*AB*(10/(G^3*c*a)+e) := by
  have hG0 : G ≠ 0 := by linarith
  have main : 18*I*AB*(10/(G*c*a)) = 18*(G^2*I)*AB*(10/(G^3*c*a)) := by
    field_simp
    <;> ring
  have hG2 : 1 ≤ G^2 := by nlinarith
  have er : 18*I*AB*e ≤ 18*(G^2*I)*AB*e := by nlinarith [mul_nonneg hI hAB, mul_nonneg (mul_nonneg hI hAB) he]
  simpa only [mul_add] using add_le_add main.le er
variable {ι δ : ℝ}
set_option maxHeartbeats 4000000 in
theorem ext_rows_core (N : ℤ) (hN : N ≠ 0) (c₀ C_F : ℝ) (hc₀ : 0 < c₀) (hC_F : 0 < C_F)
    (H₇ : ℕ) (hcell : ∀ H : ℕ, H₇ ≤ H → KcThm26.BadB.Sh.CellProp (H : ℝ) N δ c₀ C_F) {θ₂ ϱ A₀ C E K' Cμ CZ : ℝ} {k : ℕ} {η ψ : ℝ → ℝ}
    (hθ₂ : 0 < θ₂) (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1) (hA₀ : 0 < A₀) (hk : 1 ≤ k)
    (hC : 0 < C) (hE : 0 < E) (hK' : 0 ≤ K') (hCμ : 0 ≤ Cμ) (hCZ : 0 ≤ CZ)
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      Real.exp 20 ≤ Real.log (H : ℝ) ∧ 7 / 3 * Real.log (H : ℝ) ^ θ₂ ≤ Real.log (H : ℝ) ∧
      ∀ Bd : ℕ, H ≤ Bd → ∀ (Λ : ℕ → ℝ) (Jp : Finset ℕ) (T K : ℝ), MHs (H : ℝ) k Λ Jp T K →
      K ≤ 7 / 3 * Real.log (H : ℝ) ^ θ₂ →
      let L := Real.log (H : ℝ)
      let J := ⌊L ^ ι⌋₊
      let inInt := fun j p : ℕ =>
        p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (Λ j) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Λ j)
      let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
      let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
      let V := ∏ j ∈ Jp, V_j j
      let isActiveProd := fun a : ℕ =>
        ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
      let isProdCard := fun (m c : ℕ) =>
        ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
          c = ∏ j ∈ Jp, ∏ p ∈ S j, p
      ∀ M N₀ Y D : ℕ,
        (H : ℝ) ^ δ ≤ (M : ℝ) → (H : ℝ) ^ δ ≤ (N₀ : ℝ) →
        1 ≤ Y → (N.natAbs : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
        1 ≤ D → D ≤ (4 * Y) ^ (2 * J) →
        ∀ Bad : ℕ → ℝ → Prop,
          (∀ c : ℕ, 1 ≤ c → c ≤ 8 * D * Y → isProdCard (J + 1) c →
            let G := ⌈(H : ℝ) ^ (c₀ / 6)⌉₊
            ((badIntervals G (Bad c)).card : ℝ) ≤
              (G : ℝ) * min 1 (Cμ * L ^ (-(E + 4 * C + 3 * A₀))) +
                54 * (CZ * L ^ K' * (D : ℝ) * (Y : ℝ))) →
          let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
          let M_arc : Set ℝ :=
            {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
              ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
          let H_min := fun (t : ℤ) (a b : ℕ) =>
            if N ∣ t then
              ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
          let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
            N ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
              Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N) = 1
          let S_fiber := fun (α : ℕ) =>
            (B_D.filter (inFiber α)).biUnion (fun v =>
              (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
                (fun c => (v, c)))
          let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
            let d := Nat.gcd u.2 u'.2
            let b := u.2 / d
            let a := u'.2 / d
            let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
            if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
              (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
                H_min (detv / (d : ℤ)) a b
            else 0
          ∀ w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ, (∀ α u, w α u ≤ 1) →
            (∀ α u, u ∈ S_fiber α → w α u ≠ 0 → Bad u.2 (rFibS N α u.1)) →
            2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α,
              w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖) ≤
              (63720 * Cμ + 1) * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by
  classical
  obtain ⟨H₉, hH₉, hnum⟩ := KcSec10.W.ext_choose (ι := ι) (θ₂ := θ₂) (ϱ := ϱ) (A₀ := A₀) (C := C) (E := E)
    (c₀ := c₀) (C_F := C_F) (K' := K') (CZ := CZ) (k := k) hθ₂ hι hsum hϱ1 hA₀ hk hC hE hc₀
    hC_F hK' hCZ
  refine ⟨max (max H₇ H₉) N.natAbs,
    le_trans hH₉ ((le_max_right _ _).trans (le_max_left _ _)), fun H hH => ?_⟩
  have hH7 : H₇ ≤ H := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hH
  have hH9 : H₉ ≤ H := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hH
  have hH4 : 4 ≤ H := le_trans hH₉ hH9
  obtain ⟨h20, hθL, hYD⟩ := hnum H hH9
  refine ⟨h20, hθL, ?_⟩
  intro Bd hBd Λ Jp T K hJp hKθ L J inInt P_j V_j V isActiveProd isProdCard
    M N₀ Y D hM_lo hN₀_lo hY1 hHYMN hAY_ne hD1 hD_hi Bad hext
    A_Y M_arc m_arc H_min κ_J B_D inFiber S_fiber K_T w hw1 hwsupp
  have hK0 : 0 ≤ K :=
    le_trans (Finset.sum_nonneg (fun j _ => by linarith [hJp.lo j, hJp.T40])) hJp.sum
  obtain ⟨a₀, ha₀⟩ := hAY_ne
  obtain ⟨ha₀I, ha₀P⟩ := Finset.mem_filter.1 ha₀
  obtain ⟨-, -, -, -, haK⟩ := activeProd_props (by exact_mod_cast hH4) hk hJp ha₀P
  obtain ⟨hYa1, _⟩ := Finset.mem_Icc.1 ha₀I
  have hY_hi : (Y : ℝ) ≤ Real.exp K := (by exact_mod_cast hYa1 : (Y : ℝ) ≤ a₀).trans haK
  obtain ⟨hS32, hG10, hfinal⟩ := hYD K hK0 hKθ Y D hY1 hY_hi hD1 hD_hi
  obtain ⟨hVj, hV_lo, _⟩ := Vj_bounds (by exact_mod_cast hH4) hN (by exact_mod_cast le_trans (le_max_right _ _) hH) (by exact_mod_cast hBd) hJp
  have hVj' : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j := fun j hj => (hVj j hj).1
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hL1 : (1 : ℝ) < L := KcThm26.MinRed.one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hH1r : (1 : ℝ) ≤ (H : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ0.le
  have hM1' : 1 ≤ M := by
    have h2 : (1 : ℝ) ≤ (M : ℝ) := hH1r.trans hM_lo
    exact_mod_cast h2
  obtain ⟨G, hG_def⟩ : ∃ G : ℕ, G = ⌈(H : ℝ) ^ (c₀ / 6)⌉₊ := ⟨_, rfl⟩
  have hHc : (0 : ℝ) < (H : ℝ) ^ (c₀ / 6) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < H)) _
  have hG_lo : (H : ℝ) ^ (c₀ / 6) ≤ (G : ℝ) := by rw [hG_def]; exact Nat.le_ceil _
  have hG_hi : (G : ℝ) ≤ (H : ℝ) ^ (c₀ / 6) + 1 := by
    rw [hG_def]; exact (Nat.ceil_lt_add_one hHc.le).le
  have hG1 : 1 ≤ G := by rw [hG_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hHc).ne'
  have hG10' : ((10 * D * Y : ℕ) : ℝ) ≤ (G : ℝ) := hG10.trans hG_lo
  have hGn : 10 * D * Y ≤ G := by exact_mod_cast hG10'
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hVpos.le _)
  -- Step 1: reindexing
  have hre := ext_reindex (ι := ι) (X := (H : ℝ)) (N := N) (Bd := Bd) (k := k) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀) (Y := Y)
    (D := D) (G := G) (by exact_mod_cast hH4) hN hk hA₀ hY1 hD1 hM1' hη01 hψ0 hψ01 Bad hJp hVpos w hw1 hwsupp
  -- Step 2: card facts, kb sum, 3D j0 sum, and L8_aux_sum
  have h8a := L8a_card_facts (X := (H : ℝ)) (N := N) (Bd := Bd) (k := k) (ι := ι) (ζ := 0) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀) (Y := Y)
    (D := D) (G := G) (by exact_mod_cast hH4) (by exact_mod_cast hBd) hk hY1 hD1 hJp hVj' hJp.KL
  have hBcard := h8a.2.1
  have hAsum := h8a.2.2.1
  have hκsum := h8a.2.2.2.1
  have hCcard := h8a.2.2.2.2.1
  have hAcard := h8a.2.2.2.2.2.1
  have hCprops := h8a.2.2.2.2.2.2.1
  have hAprops := h8a.2.2.2.2.2.2.2
  have h3 := L3c_sum_kb (X := (H : ℝ)) (N := N) (Bd := Bd) (k := k) (ι := ι) (ζ := 0) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀) (Y := Y)
    (D := D) (G := G) hA₀ (by exact_mod_cast hH4) hY1 hVpos
  have h7 := ext_j0_sum (ι := ι) (ζ := 0) (δ := δ) (X := (H : ℝ)) (N := N) (Bd := Bd)
    (k := k) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M) (N₀ := N₀)
    (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀)
    (Y := Y) (D := D) (G := G) Bad (by exact_mod_cast hH4) hk hY1 hD1 hG1 hC_F.le
    (hcell H hH7) hM_lo hN₀_lo hHYMN hS32 hJp hJp.KL
  set μ : ℝ := min 1 (Cμ * L ^ (-(E + 4 * C + 3 * A₀))) with hμdef
  have hμ0 : 0 ≤ μ := le_min zero_le_one (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμC : μ ≤ Cμ * L ^ (-(E + 4 * C + 3 * A₀)) := min_le_right _ _
  set NB : ℝ := (G : ℝ) ^ 3 * μ + 54 * (G : ℝ) ^ 2 * (CZ * L ^ K' * (D : ℝ) * (Y : ℝ)) with hNBdef
  have hNB0 : 0 ≤ NB := by positivity
  have hABpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by
    have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM_lo
    have hN0pos : (0 : ℝ) < N₀ := lt_of_lt_of_le (by positivity) hN₀_lo
    positivity
  have hHAB : (N.natAbs : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by
    have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    have h0 : (0 : ℝ) ≤ (Y : ℝ) * M * N₀ := by positivity
    nlinarith
  set C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
  set Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
  set kb := fun (b a : ℕ) (m : ℤ) =>
    (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
      ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
  set x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
    ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val
  set Next := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
    (((Finset.range N.natAbs) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
      inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ Bad c (rFibS N t.1 t.2) ∧
      Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
      (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
      (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * rFibS N t.1 t.2 ∧
      (j₀ : ℝ) + (j₁ : ℝ) * rFibS N t.1 t.2 ≤ 16)).card
  set R0 : ℕ := 16 + 10 * D * Y
  have hbad_le : ∀ c ∈ C_set, (G : ℝ)^2 * ((badIntervals G (Bad c)).card : ℝ) ≤ NB := by
    intro c hc
    obtain ⟨hcI, hcP⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hcI
    have he := hext c hc1 hc8 hcP
    dsimp only at he
    rw [← hG_def] at he
    have hh := mul_le_mul_of_nonneg_left he (sq_nonneg (G : ℝ))
    convert hh using 1 <;> dsimp only [NB, μ] <;> ring
  have hinner : ∀ c ∈ C_set, ∀ b ∈ Bset c, ∀ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
        ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          kb b a m * (Next c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) ≤
      (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * 18 * NB *
        ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
        (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
          C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) := by
    intro c hc b hb a ha
    obtain ⟨hcI, hcP⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hcI
    have ha4 := (hAprops a ha).2.2.2
    have hlt2D : c / b < 2 * D := (Finset.mem_filter.mp hb).2.2.2
    have hca : ((c * a : ℕ) : ℝ) ^ 5 ≤ (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 := by
      have h1 : c * a ≤ 32 * D * Y ^ 2 := by
        calc c * a ≤ (8 * D * Y) * (4 * Y) := Nat.mul_le_mul hc8 ha4
          _ = 32 * D * Y ^ 2 := by ring
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) 5
    have hb1 : (0 : ℝ) ≤ 10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
        C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀) := by positivity
    have hb2 : 10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
          C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀) ≤
        10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
          C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀) := by
      have hHc0 : (0 : ℝ) ≤ (H : ℝ) ^ (-c₀) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hca hC_F.le
      have h2 := mul_le_mul_of_nonneg_right h1 hHc0
      linarith
    have hb3 := le_trans hb1 hb2
    have hNBX : (0 : ℝ) ≤ 18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) := by positivity
    calc ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
          ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
            kb b a m * (Next c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
        = ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m *
            ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
              (Next c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m *
            (18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hkb0 : 0 ≤ kb b a m := by
            show 0 ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
              ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
            have hif : (0 : ℝ) ≤ (if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            positivity
          refine mul_le_mul_of_nonneg_left ?_ hkb0
          have hm' := Finset.mem_Icc.mp hm
          have hmabs : |m| ≤ 5 * (Y : ℤ) := abs_le.mpr ⟨hm'.1, hm'.2⟩
          have hd : ((c / b : ℕ) : ℤ) ≤ 2 * (D : ℤ) := by exact_mod_cast hlt2D.le
          have hj1 : |((c / b : ℕ) : ℤ) * m| ≤ (G : ℤ) := by
            rw [abs_mul, Nat.abs_cast]
            calc ((c / b : ℕ) : ℤ) * |m| ≤ (2 * (D : ℤ)) * (5 * (Y : ℤ)) :=
                  mul_le_mul hd hmabs (abs_nonneg _) (by positivity)
              _ = ((10 * D * Y : ℕ) : ℤ) := by push_cast; ring
              _ ≤ (G : ℤ) := by exact_mod_cast hGn
          refine (h7 c hc a ha _ hj1).trans ?_
          refine (lift_one_cell_bound (G : ℝ) (by exact_mod_cast hG1)
            ((badIntervals G (Bad c)).card : ℝ) (Nat.cast_nonneg _)
            ((D : ℝ)*Y*M*N₀) hABpos.le (c : ℝ) (a : ℝ)
            (C_F * ((c*a : ℕ) : ℝ)^5 * (H : ℝ)^(-c₀)) (by positivity)).trans ?_
          have hbc := hbad_le c hc
          calc 18 * ((G : ℝ)^2 * ((badIntervals G (Bad c)).card : ℝ)) *
                ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                  C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀))
              ≤ 18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                  C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
                refine mul_le_mul_of_nonneg_right ?_ hb1
                refine mul_le_mul_of_nonneg_right ?_ hABpos.le
                linarith
            _ ≤ 18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                  C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) :=
                mul_le_mul_of_nonneg_left hb2 hNBX
      _ = (∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m) *
            (18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) := by
          rw [Finset.sum_mul]
      _ ≤ (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) *
            (18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) :=
          mul_le_mul_of_nonneg_right (h3 b a) (mul_nonneg hNBX hb3)
      _ = (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * 18 * NB *
            ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
            (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
              C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) := by ring
  have hG3pos : (0 : ℝ) < (G : ℝ) ^ 3 := by positivity
  have hKbQ : (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * ((J + 1 : ℝ) ^ k) =
      (1 + 176 * L ^ (3 * A₀)) / V := by
    have hQpos : (0 : ℝ) < ((J + 1 : ℝ) ^ k) := by positivity
    field_simp
  have h8 := KcThm26.BadB.L8_aux_sum C_set Bset A_Y
    (fun c b a => ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
      ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Next c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ))
    κ_J ((1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V)) NB
    ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) ((G : ℝ) ^ 3) V (1 + 176 * L ^ (3 * A₀))
    ((J + 1 : ℝ) ^ k) (D : ℝ) (Y : ℝ) C_F ((32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5) ((H : ℝ) ^ (-c₀))
    hκ_nn (by positivity) hNB0 hABpos.le hG3pos hVpos (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity)
    (fun c hc => by exact_mod_cast (hCprops c hc).2.2.1)
    (fun a ha => by exact_mod_cast le_trans hY1 (hAprops a ha).2.2.1)
    hinner (fun c hc => by exact_mod_cast hBcard c hc) hAsum hκsum hCcard hAcard hKbQ
  have h9 := hfinal G V κ_J μ hG_lo hG_hi hV_lo hκ_nn le_rfl hμ0 hμ1
  have hμ_fin : 63720 * L ^ (4 * C + 3 * A₀) * μ ≤ 63720 * Cμ / L ^ E := by
    have hLE : L ^ (4 * C + 3 * A₀) * L ^ (-(E + 4 * C + 3 * A₀)) = 1 / L ^ E := by
      rw [← Real.rpow_add hLpos, show 4 * C + 3 * A₀ + -(E + 4 * C + 3 * A₀) = -E by ring,
        Real.rpow_neg hLpos.le, one_div]
    calc 63720 * L ^ (4 * C + 3 * A₀) * μ
        ≤ 63720 * L ^ (4 * C + 3 * A₀) * (Cμ * L ^ (-(E + 4 * C + 3 * A₀))) := by gcongr
      _ = 63720 * Cμ * (L ^ (4 * C + 3 * A₀) * L ^ (-(E + 4 * C + 3 * A₀))) := by ring
      _ = 63720 * Cμ / L ^ E := by rw [hLE]; ring
  have hP := le_trans hre h8
  calc 2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α,
          w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖)
      ≤ 2 * (L ^ C * L ^ C) ^ 2 * (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (180 * (1 + 176 * L ^ (3 * A₀)) * (NB / (G : ℝ) ^ 3) +
            κ_J * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * L ^ (3 * A₀)) / V * 18 * NB *
              C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (2 * (L ^ C * L ^ C) ^ 2 *
            (180 * (1 + 176 * L ^ (3 * A₀)) * (NB / (G : ℝ) ^ 3) +
              κ_J * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * L ^ (3 * A₀)) / V * 18 * NB *
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) := by ring
    _ ≤ ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (63720 * L ^ (4 * C + 3 * A₀) * μ + 1 / L ^ E) :=
        mul_le_mul_of_nonneg_left h9 hABpos.le
    _ ≤ ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) * (63720 * Cμ / L ^ E + 1 / L ^ E) :=
        mul_le_mul_of_nonneg_left (add_le_add hμ_fin le_rfl) hABpos.le
    _ = (63720 * Cμ + 1) * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by ring

end KcShift95.Reduction
