import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Major

/- Proof of Proposition 3.3 supplied in the locked upstream Major module.
Expose its explicit choice of A₁ for the prescribed mark intervals. -/
noncomputable section
open Finset
open scoped Classical
namespace KcThm26
def majorTwist (C E A₀ : ℝ) : ℝ :=
  let D := C+A₀+3
  let κ := C+3*A₀+3*D+E
  let z := C+2*A₀+3*κ+4*D+E
  2*z+4*A₀+4
def ExplicitMajorStmt : Prop :=
  ∀ (θ₂ ζ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
  ∀ (C E A₀ : ℝ), 0 < C → 0 < E → 0 < A₀ →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  let A₁ := majorTwist C E A₀
  ∀ k : ℕ, 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ → A₁ + 2 ≤ B₀ →
  ∀ (δ ηc : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < ηc → ηc ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ : ℕ, Ranges N δ ηc M₁ M₂ a b c₂ d₂ →
  ∀ α β : ℕ → ℂ, Coeffs N C ζ a b c₂ d₂ α β → CondM N A₀ A₁ M₁ α → HypP N A₀ A₁ (lam 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY N k lam Y).Nonempty →
    ‖QmajY N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)
end KcThm26
set_option maxHeartbeats 1600000 in
open KcMaj in
/-- Proposition 3.3 (major arcs). -/
theorem KcThm26.explicitMajor : KcThm26.ExplicitMajorStmt := by
  intro θ₂ ζ hθ₂ hθ₂' hζ hζ1 C E A₀ hC hE hA₀ η ψ hη hψ
  set D : ℝ := C + A₀ + 3 with hDdef
  set κ : ℝ := C + 3 * A₀ + 3 * D + E with hκdef
  set z : ℝ := C + 2 * A₀ + 3 * κ + 4 * D + E with hzdef
  set A₁ : ℝ := 2 * z + 4 * A₀ + 4 with hA₁def
  have hD0 : 0 < D := by rw [hDdef]; linarith
  have hκ0 : 0 < κ := by rw [hκdef]; linarith
  have hz0 : 0 < z := by rw [hzdef]; linarith
  dsimp only
  intro k hk B₀ hB₀2 hB₀A δc ηc hδc _ hηc _
  change A₁ + 2 ≤ B₀ at hB₀A
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨Cb, hCb, hBox⟩ := boxEst_exists
  -- Lipschitz constant of the bump
  have hcs : HasCompactSupport η := HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 5))
    (fun x hx => hη.2.1 x (by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h
      · left; linarith
      · right; linarith))
  obtain ⟨Cl, hCl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hη.1 (by simp)
  set Cη : ℝ := (Cl : ℝ) with hCηdef
  have hlip : ∀ x y, |η x - η y| ≤ Cη * |x - y| := by
    intro x y
    have := hCl.dist_le_mul x y
    simpa [Real.dist_eq] using this
  have hCη0 : 0 ≤ Cη := Cl.2
  obtain ⟨C₃, hC₃, N₃, hτ⟩ := tau_bound
  -- the threshold for L = log N
  set ck : ℝ := 5 * (Cη + 16) + 108 * ((k' : ℝ) + 4) with hckdef
  set L₀ : ℝ := max (max 5 (8 * C₃ * ((N₃ : ℝ) + 5))) (max ck ((2 * A₀ / ζ + 1) ^ (2 / ζ)))
    with hL₀def
  refine ⟨2048 * Cb, by positivity, max (⌈Real.exp L₀⌉₊) (N₃ + 8), ?_⟩
  intro N _ hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP Y hY hne
  set L := Real.log (N : ℝ) with hLdef
  have hN8 : N₃ + 8 ≤ N := (le_max_right _ _).trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLL₀ : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN)
    rw [hLdef, ← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hL5 : 5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀
  have hL4 : 4 ≤ L := by linarith
  have hLC3 : 8 * C₃ * ((N₃ : ℝ) + 5) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
  have hLck : ck ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLL₀
  have hLζ : (2 * A₀ / ζ + 1) ^ (2 / ζ) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLL₀
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hexpL : Real.exp L = N := by rw [hLdef, Real.exp_log hNr]
  obtain ⟨hlam1, hlamk, hsep⟩ := hfam
  -- lam 1 facts
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hpos : 0 < lam 1 := by
    have : 0 < B₀ * Real.log L := by positivity
    linarith
  have hexpB : L ^ B₀ ≤ Real.exp (lam 1) := by
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hlam1)
  have hWexp : L ^ A₀ < Real.exp (lam 1) :=
    lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hL1 (by rw [hA₁def] at hB₀A; linarith)) hexpB
  have hlam1k : lam 1 ≤ L ^ θ₂ :=
    (lam_ge_first hpos hsep (k' + 1) (by omega) le_rfl).trans hlamk
  have hsqrt : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have hsqrt2 : 2 ≤ L ^ ((1 : ℝ) / 2) := by
    have : (4 : ℝ) ^ ((1 : ℝ) / 2) ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hL4 (by norm_num)
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hexp2 : Real.exp (2 * lam 1) ≤ N := by
    rw [← hexpL]
    apply Real.exp_le_exp.mpr
    have h1 : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hL1.le hθ₂'.le
    have h2 : 0 ≤ L ^ ((1 : ℝ) / 2) := by positivity
    nlinarith
  -- W < exp (L ^ ζ)
  have hWz : L ^ A₀ < Real.exp (L ^ ζ) := by
    have hζ0 : 0 < ζ := hθ₂.trans hζ
    have h1 : Real.log L ≤ L ^ (ζ / 2) / (ζ / 2) := Real.log_le_rpow_div hL0.le (by linarith)
    have h2 : 2 * A₀ / ζ + 1 ≤ L ^ (ζ / 2) := by
      have := Real.rpow_le_rpow (by positivity) hLζ (show (0 : ℝ) ≤ ζ / 2 by linarith)
      rwa [← Real.rpow_mul (by positivity), show 2 / ζ * (ζ / 2) = 1 by field_simp,
        Real.rpow_one] at this
    have h3 : L ^ (ζ / 2) * L ^ (ζ / 2) = L ^ ζ := by rw [← Real.rpow_add hL0]; ring_nf
    have h4 : A₀ * Real.log L < L ^ ζ := by
      have hp : 0 < L ^ (ζ / 2) := by positivity
      calc A₀ * Real.log L ≤ A₀ * (L ^ (ζ / 2) / (ζ / 2)) := mul_le_mul_of_nonneg_left h1 hA₀.le
        _ = (2 * A₀ / ζ) * L ^ (ζ / 2) := by field_simp
        _ < (2 * A₀ / ζ + 1) * L ^ (ζ / 2) := by nlinarith
        _ ≤ L ^ (ζ / 2) * L ^ (ζ / 2) := mul_le_mul_of_nonneg_right h2 hp.le
        _ = L ^ ζ := h3
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hWN : L ^ A₀ ≤ N := by
    rw [← hexpL]
    refine hWz.le.trans (Real.exp_le_exp.mpr ?_)
    have := Real.rpow_le_rpow_of_exponent_le hL1.le hζ1.le
    simpa using this
  -- P and its properties
  have hL3 : L ^ (3 : ℝ) = L ^ 3 := by norm_cast
  obtain ⟨hP100, hP4⟩ := P_facts hL5 (show 3 ≤ D by rw [hDdef]; linarith)
  have hPC : L ^ C ≤ L ^ D := Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [hDdef]; linarith)
  have hWP : L ^ A₀ ≤ L ^ D := Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [hDdef]; linarith)
  -- divisor moment
  have hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * (L ^ D) ^ 3 := by
    intro X hX
    rcases Nat.eq_zero_or_pos X with h0 | hX1
    · subst h0; simp
    have hMN : M₁ * M₂ ≤ N := by exact_mod_cast hran.2.2.2.1
    have hXN : X ≤ 4 * N := hX.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hMN)
    have hlog : Real.log ((X + N₃ + 4 : ℕ) : ℝ) ≤ 2 * L := by
      have h1 : ((X + N₃ + 4 : ℕ) : ℝ) ≤ (N : ℝ) * N := by
        have : X + N₃ + 4 ≤ N * N := by nlinarith
        exact_mod_cast this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hNr.ne' hNr.ne'] at h2
      linarith
    have hlog0 : 0 ≤ Real.log ((X + N₃ + 4 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hsize : ((X + N₃ + 4 : ℕ) : ℝ) ≤ X * ((N₃ : ℝ) + 5) := by push_cast; nlinarith
    refine (hτ X).trans ?_
    have hL3D : 8 * C₃ * ((N₃ : ℝ) + 5) * L ^ 3 ≤ (L ^ D) ^ 3 := by
      have : L ^ 3 * L ≤ (L ^ D) ^ 3 := by
        have h1 : L ^ (3 : ℝ) * L ^ (1 : ℝ) ≤ (L ^ D) ^ 3 := by
          rw [← Real.rpow_add hL0, ← Real.rpow_mul_natCast hL0.le]
          apply Real.rpow_le_rpow_of_exponent_le hL1.le
          rw [hDdef]; push_cast; nlinarith
        rwa [hL3, Real.rpow_one] at h1
      have h0 : 0 ≤ L ^ 3 := by positivity
      nlinarith
    calc C₃ * ((X + N₃ + 4 : ℕ) : ℝ) * Real.log ((X + N₃ + 4 : ℕ) : ℝ) ^ 3
        ≤ C₃ * (X * ((N₃ : ℝ) + 5)) * (2 * L) ^ 3 := by gcongr
      _ = X * (8 * C₃ * ((N₃ : ℝ) + 5) * L ^ 3) := by ring
      _ ≤ X * (L ^ D) ^ 3 := by gcongr
  -- parameters K, K₂
  have hLκ : 1 ≤ L ^ κ := Real.one_le_rpow hL1.le hκ0.le
  obtain ⟨hK1, hK2, hK0⟩ := ceil_bounds hLκ
  have hLA2 : 1 ≤ L ^ (A₁ / 2) := Real.one_le_rpow hL1.le (by rw [hA₁def]; linarith)
  obtain ⟨hK₂1, hK₂2, hK₂0⟩ := ceil_bounds hLA2
  -- hZU
  have hZU : (L ^ C)⁻¹ * L ^ (-A₁) ≤ 1 / L ^ z := by
    rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0, one_div, ← Real.rpow_neg hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [hA₁def]; linarith)
  -- hLsmall
  have hLsmall := lsmall_lemma (k' := k') hL1 hA₀ hCη0 hz0.le (show A₁ = 2 * z + 4 * A₀ + 4 from hA₁def)
    (show ck ≤ L by rw [hckdef] at hLck; exact hLck) hK₂1 hK₂2
  have hfinal := final_ineq (L := L) (C := C) (A₀ := A₀) (D := D) (κ := κ) (z := z) (E := E)
    (Cb := Cb) (K := (⌈L ^ κ⌉₊ : ℝ)) hL1.le hCb hK1 hK2 (by rw [hκdef]; ring)
    (by rw [hzdef]; ring) hD0.le hE.le
  exact main_estimate (P := L ^ D) (Z := L ^ z) (K := ⌈L ^ κ⌉₊) (K₂ := ⌈L ^ (A₁ / 2)⌉₊)
    hBox hCb hlip hη hψ hA₀ ⟨hlam1, hlamk, hsep⟩ hran hηc hco hM hP hY hne hK0 hK₂0 hL1 hpos
    hWexp hWz hexp2 hWN hP100 hPC hWP hP4 (by positivity) hD hZU hLsmall hfinal
