import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Fiber
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Bad.L69
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Bad.Trans
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Transfer

/-!
Uniform-in-`η` bad-state removal and base-point transfer for
`Conjectures.Goldbach.KcTargetThm18SupIntervals`.
Reuses `KcTargetThm16Interval.Minor.Bad.{L69,Trans}` and
`KcTargetThm16Interval.Minor.Transfer.main_def` verbatim, moving
`∀ η : ℝ → ℝ, (∀ u, 0 ≤ η u ∧ η u ≤ 1) →` inside `∃ C' N₀`.
-/

namespace KcThm18

open KcThm16 KcThm16.BadB KcThm16.MinRed

noncomputable section

open Classical in
/-- Uniform-in-`η` version of `KcThm16.BadB.bad_core`: `H₀` is independent of `η`. -/
theorem bad_core_unif {ι ζ δ : ℝ} (hFib : FiberEquiStmt) {θ₂ ϱ A₀ C E B₀ : ℝ} {k : ℕ}
    {ψ : ℝ → ℝ}
    (hθ₂ : 0 < θ₂) (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1) (hA₀ : 0 < A₀) (hk : 1 ≤ k)
    (hC : 0 < C) (hE : 0 < E)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) (hψ_even : ∀ u, ψ (-u) = ψ u)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    (hB₀ : 50 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      Real.exp 20 ≤ Real.log (H : ℝ) ∧ 7 / 3 * Real.log (H : ℝ) ^ θ₂ ≤ Real.log (H : ℝ) ∧
      ∀ (η : ℝ → ℝ), (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ (Λ : ℕ → ℝ) (Jp : Finset ℕ) (T K : ℝ), MH H k Λ Jp T K →
      B₀ * Real.log (Real.log (H : ℝ)) ≤ T → K ≤ 7 / 3 * Real.log (H : ℝ) ^ θ₂ →
      let L := Real.log (H : ℝ)
      let z := Real.exp (L ^ ζ)
      let J := ⌊L ^ ι⌋₊
      let inInt := fun j p : ℕ =>
        p.Prime ∧ ¬ p ∣ H ∧
          Real.exp (Λ j) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * Λ j)
      let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
      let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
      let V := ∏ j ∈ Jp, V_j j
      let isActiveProd := fun a : ℕ =>
        ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
      let isProdCard := fun (m c : ℕ) =>
        ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
          c = ∏ j ∈ Jp, ∏ p ∈ S j, p
      ∀ M N₀ M₁ M₂ N₁ N₂ Y D : ℕ,
        (H : ℝ) ^ δ ≤ (M : ℝ) → (H : ℝ) ^ δ ≤ (N₀ : ℝ) →
        M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
        N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
        M * N₀ ≤ H →
        1 ≤ Y →
        (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
        1 ≤ D →
        D ≤ (4 * Y) ^ (2 * J) →
      ∀ αc β : ℕ → ℂ, (∀ m, ‖αc m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
        let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
        let I_M := (Finset.Ioc M₁ M₂).filter
          (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
        let I_N := (Finset.Ioc N₁ N₂).filter
          (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n H)
        let M_arc : Set ℝ :=
          {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
            ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
              Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
        let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
        let H_min := fun (t : ℤ) (a b : ℕ) =>
          if (H : ℤ) ∣ t then
            ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          else 0
        let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
        let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
        let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
          (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
            Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
        let S_fiber := fun (α : ℕ) =>
          (B_D.filter (inFiber α)).biUnion (fun v =>
            (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
              (fun c => (v, c)))
        let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
          (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
        let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
        let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
          ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
        let goodState := fun (c : ℕ) (r : ℝ) =>
          (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
            ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
              (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
          (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
            let i_star := I.max' hI
            let lam_star := Λ i_star
            let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
            let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
            let V_out := ∏ j ∈ Jp \ I, V_j j
            let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
              (fun b => c / b)
            let badT := fun (Tf : ℕ) =>
              ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                d₁ * Z₁ ≠ d₂ * Z₂ ∧
                distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                  100 * Real.exp (-lam_star)
            ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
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
        let K_A := fun (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
          if goodState u.2 (r_fib α u.1) ∧ goodState u'.2 (r_fib α u'.1) then K_T u u' else 0
        let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
          if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
            αc (u.1.1 / u.2) * β u.1.2
          else 0
        let pairT : ℂ :=
          ∑ α ∈ Finset.range H, (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_T u u' * f_D u'
        let pairA : ℂ :=
          ∑ α ∈ Finset.range H, (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_A α u u' * f_D u'
        ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by
  obtain ⟨c₀, C_F, hc₀, hC_F, H₇, hH₇, hcell⟩ := L7a_cell_count (δ := δ) hFib hδ0 hδ1
  obtain ⟨H₉, hH₉, hnum⟩ := L9_choose (ι := ι) (θ₂ := θ₂) (ϱ := ϱ) (A₀ := A₀) (C := C) (E := E)
    (c₀ := c₀) (C_F := C_F) (B₀ := B₀) (k := k) hθ₂ hι hsum hϱ1 hA₀ hk hC hE hc₀ hC_F hB₀
  refine ⟨max H₇ H₉, le_trans hH₉ (le_max_right _ _), fun H hH => ?_⟩
  have hH7 : H₇ ≤ H := le_trans (le_max_left _ _) hH
  have hH9 : H₉ ≤ H := le_trans (le_max_right _ _) hH
  have hH4 : 4 ≤ H := le_trans hH₉ hH9
  obtain ⟨h20, hθL, hYD⟩ := hnum H hH9
  refine ⟨h20, hθL, ?_⟩
  intro η hη01 Λ Jp T K hJp hT hKθ L z J inInt P_j V_j V isActiveProd isProdCard
    M N₀ M₁ M₂ N₁ N₂ Y D hM_lo hN₀_lo hM1 hM12 hM2 hN01 hN12 hN2 hMN hY1 hHYMN
    hAY_ne hD1 hD_hi αc β hα hβ A_Y I_M I_N M_arc m_arc H_min κ_J B_D inFiber S_fiber r_fib
    distInt isProdOn goodState K_T K_A f_D pairT pairA
  have hK0 : 0 ≤ K :=
    le_trans (Finset.sum_nonneg (fun j _ => by linarith [hJp.lo j, hJp.T40])) hJp.sum
  obtain ⟨a₀, ha₀⟩ := hAY_ne
  obtain ⟨ha₀I, ha₀P⟩ := Finset.mem_filter.1 ha₀
  obtain ⟨-, -, -, haT, haK⟩ := activeProd_props hH4 hk hJp ha₀P
  obtain ⟨hYa1, hYa2⟩ := Finset.mem_Icc.1 ha₀I
  have hYa1' : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa1
  have hYa2' : (a₀ : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hYa2
  have hY_lo : Real.exp T / 4 ≤ (Y : ℝ) := by linarith
  have hY_hi : (Y : ℝ) ≤ Real.exp K := hYa1'.trans haK
  obtain ⟨hS32, hG10, hfinal⟩ := hYD T K hT hK0 hKθ Y D hY1 hY_lo hY_hi hD1 hD_hi
  obtain ⟨hVj, hV_lo, _hV_hi⟩ := Vj_bounds hH4 hJp
  have hVj' : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j := fun j hj => (hVj j hj).1
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hH1r : (1 : ℝ) ≤ (H : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ0.le
  have hM1' : 1 ≤ M := by
    have h2 : (1 : ℝ) ≤ (M : ℝ) := hH1r.trans hM_lo
    exact_mod_cast h2
  obtain ⟨G, hG_def⟩ : ∃ G : ℕ, G = ⌈(H : ℝ) ^ (c₀ / 2)⌉₊ := ⟨_, rfl⟩
  have hHc : (0 : ℝ) < (H : ℝ) ^ (c₀ / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < H)) _
  have hG_lo : (H : ℝ) ^ (c₀ / 2) ≤ (G : ℝ) := by rw [hG_def]; exact Nat.le_ceil _
  have hG_hi : (G : ℝ) ≤ (H : ℝ) ^ (c₀ / 2) + 1 := by
    rw [hG_def]; exact (Nat.ceil_lt_add_one hHc.le).le
  have hG1 : 1 ≤ G := by rw [hG_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hHc).ne'
  have hG10' : ((10 * D * Y : ℕ) : ℝ) ≤ (G : ℝ) := hG10.trans hG_lo
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hVpos.le _)
  have hF : 0 ≤ L ^ C * L ^ C := by positivity
  let w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ := fun α u =>
    if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1) then 1 else 0
  have hw0 : ∀ α u, 0 ≤ w α u := by
    intro α u
    show 0 ≤ (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  have hw1 : ∀ α u, w α u ≤ 1 := by
    intro α u
    show (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  have hwsupp : ∀ α u, w α u ≠ 0 →
      (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ ¬ goodState u.2 (r_fib α u.1) := by
    intro α u h
    by_contra hc
    apply h
    show (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (fun h' => hc ⟨h'.1.1, h'.1.2, h'.2⟩)]
  have hwf : ∀ α u, f_D u ≠ 0 → ¬ goodState u.2 (r_fib α u.1) → 1 ≤ w α u := by
    intro α u hf hg
    have hc : (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N := by
      by_contra hc
      apply hf
      show (if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        αc (u.1.1 / u.2) * β u.1.2 else 0) = 0
      rw [ite_eq_right hc]
    show 1 ≤ (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0)
    rw [ite_eq_left ⟨hc, hg⟩]
  have hf : ∀ u, ‖f_D u‖ ≤ L ^ C * L ^ C := fun u => L1b_fD_norm hF (fun m n => by
    rw [norm_mul]; exact mul_le_mul (hα m) (hβ n) (norm_nonneg _) (Real.rpow_nonneg hLpos.le _)) u
  have hHsym : ∀ t a b, H_min (-t) b a = star (H_min t a b) := fun t a b =>
    H_min_conj_symm (H := H) (Y := Y) (m_arc := m_arc) hψ_even t a b
  have hK : ∀ u u', ‖K_T u' u‖ = ‖K_T u u'‖ := by
    intro u u'
    have h' : K_T u' u = star (K_T u u') :=
      L1c_KT_symm (J := J) (k := k) (D := D) (Y := Y) (V := V) (η := η)
        (A_Y := A_Y) hD1 hHsym u u'
    rw [h', norm_star]
  have h1 := L1_reduction (Finset.range H) S_fiber κ_J (L ^ C * L ^ C) hκ_nn hF f_D K_T K_A
    (fun α u => goodState u.2 (r_fib α u.1)) w hf hK
    (fun α u u' h₁ h₂ => ite_eq_left ⟨h₁, h₂⟩) (fun α u u' h => ite_eq_right h) hw0 hwf
  have h4 := L4_reindex (ι := ι) (ζ := ζ) (H := H) (k := k) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
    (D := D) (G := G) hH4 hk hA₀ hY1 hD1 hM1' hη01 hψ0 hψ01 hJp hVpos w hw0 hw1 hwsupp
  have h8 := L8_sum (ι := ι) (ζ := ζ) (δ := δ) (H := H) (k := k) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
    (D := D) (G := G) hH4 hk hA₀ hc₀ hC_F (hcell H hH7) hY1 hD1 hG1
    hM_lo hN₀_lo hHYMN hJp hVj' hJp.KL hY_hi hG10' hS32
  have h9 := hfinal G V κ_J hG_lo hG_hi hV_lo hκ_nn le_rfl
  have hX : 0 ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by positivity
  have hP : κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α, w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖ ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        PhiB H k J Y D G T K A₀ c₀ C_F V κ_J := le_trans h4 h8
  calc ‖pairT - pairA‖
      ≤ 2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α,
          w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖) := h1
    _ ≤ 2 * (L ^ C * L ^ C) ^ 2 * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
          PhiB H k J Y D G T K A₀ c₀ C_F V κ_J) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (2 * (L ^ C * L ^ C) ^ 2 * PhiB H k J Y D G T K A₀ c₀ C_F V κ_J) := by ring
    _ ≤ ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) * (1 / L ^ E) :=
        mul_le_mul_of_nonneg_left h9 hX
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by ring

/-- Uniform-in-`η` sharp bad-state removal statement. -/
def MinBadSharpUnifStmt : Prop :=
  by
    classical
    exact ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
      ϱ < 1 - θ₂ →
      ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k → ∀ C E : ℝ, 0 < C → 0 < E →
      ∀ ψ : ℝ → ℝ, IsCutoff ψ →
      ∃ B₁ : ℝ, ∀ B₀ : ℝ, 2 ≤ B₀ → B₁ ≤ B₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ η : ℝ → ℝ, (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
        let L := Real.log (N : ℝ)
        let z := Real.exp (L ^ ζ)
        let J := ⌊L ^ ι⌋₊
        let P := markSet N k lam
        let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        let V := Vmass N k lam
        let isProdCard := fun (m c : ℕ) =>
          ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
            c = ∏ i, ∏ p ∈ S i, p
        ∀ M₁ M₂ x₁ x₂ y₁ y₂ Y D : ℕ,
          (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          M₁ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 2 * M₁ →
          M₂ ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * M₂ →
          M₁ * M₂ ≤ N →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) →
          (AY N k lam Y).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
        ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
          let A_Y := AY N k lam Y
          let I_M := (Finset.Ioc x₁ x₂).filter
            (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N)
          let I_N := (Finset.Ioc y₁ y₂).filter
            (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n N)
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
          let H_min := fun (t : ℤ) (a b : ℕ) =>
            if (N : ℤ) ∣ t then
              ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((t / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let B_D := Finset.Icc (D * Y * M₁) (16 * D * Y * M₁) ×ˢ Finset.Icc M₂ (2 * M₂)
          let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
            (N : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
              Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (N : ℤ)) = 1
          let S_fiber := fun (g : ℕ) =>
            (B_D.filter (inFiber g)).biUnion (fun v =>
              (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
                (fun c => (v, c)))
          let r_fib := fun (g : ℕ) (v : ℕ × ℕ) =>
            (((((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (N : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
          let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
          let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
            ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
          let goodStateSharp := fun (c : ℕ) (r : ℝ) =>
            (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
              ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
                (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
            (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
              let i_star := I.max' hI
              let lam_star := lam ((i_star : ℕ) + 1)
              let Z_set := (Finset.Icc 1 N).filter (isProdOn (I.erase i_star))
              let T_set := (Finset.Icc 1 N).filter (isProdOn (Finset.univ \ I))
              let V_out := ∏ i ∈ Finset.univ \ I, V_i i
              let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
                (fun b => c / b)
              let badT := fun (Tf : ℕ) =>
                ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                  d₁ * Z₁ ≠ d₂ * Z₂ ∧
                  distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                    100 * Real.exp (-lam_star)
              ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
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
          let K_A := fun (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
            if goodStateSharp u.2 (r_fib g u.1) ∧ goodStateSharp u'.2 (r_fib g u'.1) then K_T u u' else 0
          let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
            if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then α (u.1.1 / u.2) * β u.1.2 else 0
          let pairT : ℂ :=
            ∑ g ∈ Finset.range N, (κ_J : ℂ) *
              ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
          let pairA : ℂ :=
            ∑ g ∈ Finset.range N, (κ_J : ℂ) *
              ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
          ‖pairT - pairA‖ ≤ C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ E

theorem minBadSharpUnif_of_fiber (hFib : FiberEquiStmt) : MinBadSharpUnifStmt := by
  classical
  unfold MinBadSharpUnifStmt
  intro θ₂ ζ ι ϱ hθ₂ hθ₂h hθζ hζ1 hι hsum hϱ A₀ hA₀ k hk C E hC hE ψ hψ
  refine ⟨50 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3), ?_⟩
  intro B₀ hB₀2 hB₀ δ hδ0 hδ1
  have hϱ1 : ϱ < 1 := by linarith
  obtain ⟨H₀, hH₀, hcore⟩ := bad_core_unif (ι := ι) (ζ := ζ) (δ := δ) (ψ := ψ) hFib hθ₂ hι
    hsum hϱ1 hA₀ hk hC hE hψ.2.2.1 hψ.2.2.2.1 hψ.2.2.2.2 hB₀ hδ0 hδ1
  refine ⟨1, one_pos, H₀, hH₀, ?_⟩
  intro N hN η hη01 lam hF
  have hN3 : 3 ≤ N := by omega
  have hB0 : 0 < B₀ := by linarith
  obtain ⟨h20, hθL, hc⟩ := hcore N hN
  obtain ⟨hMH, hK⟩ := MH_of_family hF hB₀2 hθ₂h hN3 hk h20 hθL
  have key := hc η hη01 (LamExt k lam) (Finset.range k) (lam 1) _ hMH hF.1 hK
  have hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ↔ p ∈ markSet N k lam ⟨j, hj⟩ := by
    intro j hj p
    apply inInt_iff_mark hj _ (by omega)
    have h1 := hMH.le_K (Finset.mem_range.2 hj)
    rw [LamExt_lt hj] at h1
    exact h1.trans hMH.KL
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => markSet_disjoint hF hB0 hN3 hij
  have hA' := fun a => (inA_iff_old hdisj hP a).symm
  have hV := (Vmass_eq hP).symm
  have hPC := fun m c => (prodCard_iff (N := N) (k := k) (lam := lam)
    (fun j => (Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)))
    (fun j hj => by
      ext p
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, hp⟩; exact (hP j hj p).1 hp
      · intro hp; exact ⟨(mem_markSet.1 hp).1, (hP j hj p).2 hp⟩) m c).symm
  have hG := fun A Y D c r => (good_iff hP A Y D c r).symm
  dsimp only at hG
  intro L z J P V_i V isProdCard M₁ M₂ x₁ x₂ y₁ y₂ Y D hM₁ hM₂ hx₁ hx₁₂ hx₂ hy₁ hy₁₂ hy₂ hxy
    hY1 hNY hAY hD1 _hDlo hDhi α β hα hβ
  have hAY' : ((Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N ∧ Real.exp (LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ∧ a = ∏ j ∈ Finset.range k, f j)).Nonempty := by
    obtain ⟨a, ha⟩ := hAY
    refine ⟨a, ?_⟩
    unfold AY at ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, (hA' a).2 ha.2⟩
  have key2 := key M₁ M₂ x₁ x₂ y₁ y₂ Y D hM₁ hM₂ hx₁ hx₁₂ hx₂ hy₁ hy₁₂ hy₂ hxy hY1 hNY hAY' hD1
    hDhi α β hα hβ
  dsimp only at key2
  simp only [hA', hV, hPC] at key2
  intro A_Y I_M I_N m_arc H_min κ_J B_D inFiber S_fiber r_fib distInt isProdOn goodState K_T K_A
    f_D pairT pairA
  simp only [pairT, pairA, K_T, K_A, f_D, S_fiber, r_fib, inFiber, B_D, κ_J, H_min, m_arc, I_M,
    I_N, A_Y, goodState, isProdOn, distInt, isProdCard, V, V_i, P, J, z, L]
  have hAYeq : AY N k lam Y = (Finset.Icc Y (4 * Y)).filter (fun x => InA N k lam x) := by
    unfold AY; exact Finset.filter_congr (fun _ _ => Iff.rfl)
  convert key2 using 30
  all_goals first
    | exact Iff.rfl
    | (rw [hAYeq]; exact Iff.symm (hG _ Y D _ _))

theorem minBadSharpUnif : MinBadSharpUnifStmt :=
  minBadSharpUnif_of_fiber KcThm16.fiberEqui

/-- Uniform-in-`η` sharp base-point transfer statement. -/
def MinTransferSharpUnifStmt : Prop :=
  by
    classical
    exact ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
      ϱ < 1 - θ₂ →
      ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k → ∀ E : ℝ, 0 < E →
      ∀ ψ : ℝ → ℝ, IsCutoff ψ →
      ∃ B₁ : ℝ, ∀ B₀ : ℝ, 2 ≤ B₀ → B₁ ≤ B₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ η : ℝ → ℝ, (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
        let L := Real.log (N : ℝ)
        let J := ⌊L ^ ι⌋₊
        let R := 2 ^ ⌊(ϱ * Real.log L / Real.log 2)⌋₊
        let P := markSet N k lam
        let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        let V := Vmass N k lam
        let isProdCard := fun (m c : ℕ) =>
          ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
            c = ∏ i, ∏ p ∈ S i, p
        ∀ M₁ M₂ Y D : ℕ,
          (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          M₁ * M₂ ≤ N →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) →
          (AY N k lam Y).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
          let A_Y := AY N k lam Y
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
          let H_min := fun (t : ℤ) (a b : ℕ) =>
            if (N : ℤ) ∣ t then
              ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((t / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0
          let H_min_rel := fun (u : ℤ) (a b : ℕ) =>
            ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let B_D := Finset.Icc (D * Y * M₁) (16 * D * Y * M₁) ×ˢ Finset.Icc M₂ (2 * M₂)
          let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
            (N : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
              Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (N : ℤ)) = 1
          let S_fiber := fun (g : ℕ) =>
            (B_D.filter (inFiber g)).biUnion (fun v =>
              (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
                (fun c => (v, c)))
          let r_fib := fun (g : ℕ) (v : ℕ × ℕ) =>
            (((((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (N : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
          let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
          let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
            ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
          let goodStateSharp := fun (c : ℕ) (r : ℝ) =>
            (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
              ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
                (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
            (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
              let i_star := I.max' hI
              let lam_star := lam ((i_star : ℕ) + 1)
              let Z_set := (Finset.Icc 1 N).filter (isProdOn (I.erase i_star))
              let T_set := (Finset.Icc 1 N).filter (isProdOn (Finset.univ \ I))
              let V_out := ∏ i ∈ Finset.univ \ I, V_i i
              let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
                (fun b => c / b)
              let badT := fun (Tf : ℕ) =>
                ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                  d₁ * Z₁ ≠ d₂ * Z₂ ∧
                  distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                    100 * Real.exp (-lam_star)
              ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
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
          let K_A := fun (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
            if goodStateSharp u.2 (r_fib g u.1) ∧ goodStateSharp u'.2 (r_fib g u'.1) then K_T u u' else 0
          let A_pow : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun g m =>
            Nat.rec
              (fun u u' => if u = u' then (1 : ℂ) else 0)
              (fun _ prev u u' => ∑ w ∈ S_fiber g, K_A g u w * prev w u')
              m
          let T_R : ℂ :=
            ∑ g ∈ Finset.range N, ∑ v ∈ B_D.filter (inFiber g), (κ_J : ℂ) *
              ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
                ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
                  A_pow g (2 * R) (v, c) (v, c')
          let W_bound : ℤ := 520 * (D : ℤ) * (Y : ℤ) + 20
          let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
          let r_rel := fun (w : ℤ × ℤ) (r_tilde : ℝ) =>
            ((-(Int.gcdB w.1 w.2 : ℝ) + r_tilde * (Int.gcdA w.1 w.2 : ℝ)) /
              ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)))
          let M_R := fun (s t₀ r_tilde : ℝ) =>
            let W_box :=
              ((Finset.Icc (-W_bound) W_bound) ×ˢ (Finset.Icc (-W_bound) W_bound)).filter
                (fun w =>
                  Int.gcd w.1 w.2 = 1 ∧
                  1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
                  s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
                  1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                    ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
                  t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                    ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)
            let relStates := (W_box ×ˢ C_set).filter (fun sc => goodStateSharp sc.2 (r_rel sc.1 r_tilde))
            let validLoop := fun (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) =>
              (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
              (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
              (∀ j : Fin (2 * R),
                let u := γ j.castSucc
                let u' := γ j.succ
                let d := Nat.gcd u.2 u'.2
                (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧
                (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
              (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
                  (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))
            ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) => relStates)).filter validLoop,
              (κ_J : ℂ) *
                (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                  (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
                (∏ j : Fin (2 * R),
                  let u := γ j.castSucc
                  let u' := γ j.succ
                  let d := Nat.gcd u.2 u'.2
                  let b := u.2 / d
                  let a := u'.2 / d
                  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
                  (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                    η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
                    H_min_rel ((-detw) / (d : ℤ)) a b)
          let avgM : ℂ :=
            ((6 / Real.pi ^ 2 : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
                (fun s : ℝ =>
                  MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
                    (fun t₀ : ℝ =>
                      MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
                        (fun r_tilde : ℝ => M_R s t₀ r_tilde)))
          ‖T_R / (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ) - avgM‖ ≤
            C' * L ^ (-(2 * (R : ℝ)) * E)

theorem minTransferSharpUnif_of_fiber (hF : FiberEquiStmt) : MinTransferSharpUnifStmt := by
  unfold MinTransferSharpUnifStmt
  intro θ₂ ζ ι ϱ hθ0 hθ1 _ _ hι hϱι hϱ1 A₀ hA₀ k hk E hE ψ hψ
  refine ⟨2, fun B₀ hB₀ _ δ hδ0 hδ1 => ?_⟩
  obtain ⟨C, hC, H₀, hH₀, hmain⟩ :=
    KcThm16.MT.main_def hF θ₂ ι ϱ δ k E hθ0 hι hϱι hϱ1 hδ0 hδ1 hk hE
  refine ⟨C, hC, H₀, hH₀, ?_⟩
  intro N hN η hη01 lam hfam L J R P V_i V isProdCard M₁ M₂ Y D hM hN' hMN hY1 hHYMN hAY hD1 _ hDhi
  have hN4 : 4 ≤ N := le_trans hH₀ hN
  have hlam1 : 2 * Real.log (Real.log (N : ℝ)) ≤ lam 1 := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have hL1 : 1 ≤ Real.log (N : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hll : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1
    have := hfam.1
    nlinarith
  exact hmain ⟨θ₂, ι, ϱ, δ, A₀, k, η, ψ, N, lam, M₁, M₂, Y, D⟩ rfl rfl rfl rfl rfl
    ⟨hθ0, hθ1, hι, hϱι, hϱ1, hδ0, hδ1, hA₀, hk, hη01, hψ.2.2.2.2, hψ.2.2.1, hN4, hlam1,
      hfam.2.1, hfam.2.2, hM, hN', hMN, hY1, hHYMN, hAY, hD1, hDhi⟩ hN

theorem minTransferSharpUnif : MinTransferSharpUnifStmt :=
  minTransferSharpUnif_of_fiber KcThm16.fiberEqui

end

end KcThm18
