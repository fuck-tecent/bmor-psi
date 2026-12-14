import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.ExtFixed
namespace KcShift95.Reduction
open scoped BigOperators
open Classical MeasureTheory KcThm26.BadB.Sh
noncomputable def r2FibS (N : ℤ) (g : ℕ) (v : ℕ × ℕ) : ℝ :=
  Int.fract (-rFibS N g v+(N : ℝ)/((v.1 : ℝ)*(v.2 : ℝ)))
variable {ι δ : ℝ}
set_option maxHeartbeats 4000000 in
theorem ext_rows_actual (N : ℤ) (hN : N ≠ 0) {θ₂ ϱ A₀ C E K' Cμ CZ : ℝ} {k : ℕ} {η ψ : ℝ → ℝ}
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
        ∀ ext : ℕ → ℝ → Prop,
          (∀ c : ℕ, 1 ≤ c → c ≤ 8 * D * Y → isProdCard (J + 1) c →
            (∀ r : ℝ, ∀ m : ℤ, ext c (r+m) ↔ ext c r) ∧
            volume.real (Set.Icc (0 : ℝ) 1 ∩ {r | ¬ ext c r}) ≤ Cμ*L^(-(E+4*C+3*A₀)) ∧
            ∃ Z : Finset ℝ, (Z.card : ℝ) ≤ CZ*L^K'*(D : ℝ)*(Y : ℝ) ∧
              (∀ z ∈ Z, 0 ≤ z ∧ z < 1) ∧
              ∀ r r' : ℝ, r ≤ r' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (r ≤ z+m ∧ z+m ≤ r')) →
                (ext c r ↔ ext c r')) →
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
            (∀ α u, u ∈ S_fiber α → w α u ≠ 0 → ¬ ext u.2 (r2FibS N α u.1)) →
            2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α,
              w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖) ≤
              (63720 * Cμ + 1) * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by
  classical
  obtain ⟨c₀, C_F, hc₀, hcδ, hC_F, H₇, hcell⟩ := cell_small_exponent hδ0 N hN
  obtain ⟨H₁, hH₁, hcore⟩ := ext_rows_core (ι := ι) (δ := δ) N hN c₀ C_F hc₀ hC_F H₇ hcell
    hθ₂ hι hsum hϱ1 hA₀ hk hC hE hK' hCμ hCZ hη01 hψ0 hψ01 hδ0 hδ1
  have hev : ∀ᶠ H : ℕ in Filter.atTop, 2*|(N : ℝ)| ≤ (H : ℝ)^δ :=
    ((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨H₂, hH₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), ?_⟩
  intro H hH
  have hH1 : H₁ ≤ H := (le_max_left _ _).trans hH
  have hH2 : H₂ ≤ H := (le_max_right _ _).trans hH
  obtain ⟨h20, hθL, core⟩ := hcore H hH1
  refine ⟨h20, hθL, ?_⟩
  intro Bd hBd Λ Jp T K hJp hKθ L J inInt P_j V_j V isActiveProd isProdCard
    M N₀ Y D hM hN₀ hY hNM hAY hD hDhi ext hext
    A_Y M_arc m_arc H_min κ_J B_D inFiber S_fiber K_T w hw1 hwsupp
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hX1 : (1 : ℝ) ≤ (H : ℝ)^δ := Real.one_le_rpow hHr hδ0.le
  have hMr : 0 < (M : ℝ) := by linarith
  have hNr : 0 < (N₀ : ℝ) := by linarith
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  let A : ℝ := (D : ℝ)*(Y : ℝ)*(M : ℝ)
  have hA0 : 0 < A := by dsimp only [A]; positivity
  have hMA : (M : ℝ) ≤ A := by
    have hDY : (1 : ℝ) ≤ (D : ℝ)*Y := by nlinarith
    dsimp only [A]; nlinarith
  let ε : ℝ := |(N : ℝ)|/(A*(N₀ : ℝ))
  let pos := decide (0 ≤ (N : ℝ))
  let Bad : ℕ → ℝ → Prop := fun c => extBad ε pos (ext c)
  let G := ⌈(H : ℝ)^(c₀/6)⌉₊
  have hg := grid_resolution hHr hδ0.le (by linarith : c₀/6 ≤ δ) (hH₂ H hH2)
    (hM.trans hMA) hN₀
  change 1 ≤ G ∧ ε ≤ 1/(G : ℝ) ∧ ε ≤ 1 ∧ ε ≤ 16/(G : ℝ) at hg
  have hε0 : 0 ≤ ε := div_nonneg (abs_nonneg _) (mul_pos hA0 hNr).le
  have hBad : ∀ c : ℕ, 1 ≤ c → c ≤ 8*D*Y → isProdCard (J+1) c →
      ((badIntervals G (Bad c)).card : ℝ) ≤
        (G : ℝ)*min 1 (Cμ*L^(-(E+4*C+3*A₀))) + 54*(CZ*L^K'*(D : ℝ)*(Y : ℝ)) := by
    intro c hc1 hc8 hcP
    obtain ⟨hp, hm, Z, hZ, hZ01, hs⟩ := hext c hc1 hc8 hcP
    have he := extBad_card G hg.1 ε hε0 hg.2.2.1 hg.2.2.2 pos (ext c) hp _ hm Z hZ01 hs
    exact he.trans (by gcongr)
  have key := core Bd hBd Λ Jp T K hJp hKθ M N₀ Y D hM hN₀ hY hNM hAY hD hDhi Bad hBad
  apply key w hw1
  intro α u hu hw
  have huB : u.1 ∈ B_D := by
    simp only [S_fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hu
    obtain ⟨v, hv, c, _, rfl⟩ := hu
    exact hv.1
  have hx : A ≤ (u.1.1 : ℝ) := by
    have hx := (Finset.mem_Icc.mp (Finset.mem_product.mp huB).1).1
    dsimp only [A]; exact_mod_cast hx
  have hy : (N₀ : ℝ) ≤ u.1.2 := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp huB).2).1
  have hcP : isProdCard (J+1) u.2 ∧ 1 ≤ u.2 ∧ u.2 ≤ 8*D*Y := by
    simp only [S_fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors] at hu
    obtain ⟨v, _, c, ⟨⟨hcv, hv0⟩, hc8, hcP⟩, rfl⟩ := hu
    have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (fun hc => hv0 (Nat.eq_zero_of_zero_dvd (hc ▸ hcv)))
    exact ⟨hcP, hc1, hc8⟩
  exact actual_extBad (N : ℝ) A N₀ u.1.1 u.1.2 (rFibS N α u.1) ε hA0 hNr hx hy le_rfl
    (ext u.2) (hext u.2 hcP.2.1 hcP.2.2 hcP.1).1 (hwsupp α u hu hw)

end KcShift95.Reduction
