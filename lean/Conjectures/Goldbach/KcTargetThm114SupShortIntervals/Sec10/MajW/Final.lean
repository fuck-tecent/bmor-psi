import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Main

/-! KTM: `MajWStmt` ((10.16)): the choice of the parameters and the size conditions for large `N`
(following `KcThm26.prop33`), then `qmaj_reduce` and `energy_point`. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace KcSec10.MajW

/-- The final power count: `W⁸ L⁵ L^{-A₁} (L^C)⁴ ≤ L^{-E}`. -/
theorem power_count {L A₀ C E : ℝ} (hL1 : 1 ≤ L) (hA₀ : 0 < A₀) :
    (L ^ A₀) ^ 8 * L ^ 5 * L ^ (-(E + 17 * A₀ + 4 * C + 5)) * (L ^ C) ^ 4 ≤ L ^ (-E) := by
  have hL0 : 0 < L := by linarith
  have e1 : (L ^ A₀) ^ 8 = L ^ (8 * A₀) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  have e2 : (L ^ C) ^ 4 = L ^ (4 * C) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  have e3 : L ^ (5 : ℕ) = L ^ (5 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  rw [e1, e2, e3, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
  exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)

set_option maxHeartbeats 8000000 in
theorem majW : MajWStmt := by
  intro θ₂ ζ hθ₂ hθ₂' hζ hζ1 C E A₀ hC hE hA₀ η ψ hη hψ k hk B₀ hB₀2 hB₀A δ hδ _
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨CF, hCF, hS⟩ := sep
  obtain ⟨CP, hCP, cψ, hcψ, hψs⟩ := psi_sep ψ hψ.1 (fun u hu => hψ.2.2.1 u hu)
  obtain ⟨C₃, hC₃, N₃, hτ⟩ := KcMaj.tau_bound
  set A₁ : ℝ := E + 17 * A₀ + 4 * C + 5 with hA₁def
  set C3' : ℝ := C₃ * ((N₃ : ℝ) + 5) with hC3'
  have hC3'0 : 0 ≤ C3' := by positivity
  set κ1 : ℝ := 640 + 15360 * ((k' : ℝ) + 4) * C3' with hκ1
  set κ2 : ℝ := 150 * CF ^ 2 * κ1 + 81920 * CF ^ 4 * C3' with hκ2
  have hκ10 : 0 ≤ κ1 := by positivity
  have hκ20 : 0 ≤ κ2 := by positivity
  set L₀ : ℝ := max (max 5 (8 * C₃ * ((N₃ : ℝ) + 5))) ((2 * A₀ / ζ + 1) ^ (2 / ζ)) with hL₀def
  refine ⟨25920 * CP * κ2 + 1, by positivity, max (⌈Real.exp L₀⌉₊) (N₃ + 8), ?_⟩
  intro N _ hN lam hfam hP M₁ M₂ x₁ x₂ y₁ y₂ hM1δ hM2δ hMN hx₁ hx₂ hy₁ hy₂ α β α' β'
    hco hco' hMPα hMPα' h₁ h₂ hh₁ hh₂ Y hY hne
  set L := Real.log (N : ℝ) with hLdef
  have hN8 : N₃ + 8 ≤ N := (le_max_right _ _).trans hN
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hLL₀ : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN)
    rw [hLdef, ← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hL5 : 5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀
  have hLC3 : 8 * C₃ * ((N₃ : ℝ) + 5) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
  have hLζ : (2 * A₀ / ζ + 1) ^ (2 / ζ) ≤ L := le_trans (le_max_right _ _) hLL₀
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hexpL : Real.exp L = N := by rw [hLdef, Real.exp_log hNr]
  obtain ⟨hlam1, hlamk, hsep⟩ := hfam
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hpos : 0 < lam 1 := by
    have : 0 < B₀ * Real.log L := by positivity
    linarith
  have hexpB : L ^ B₀ ≤ Real.exp (lam 1) := by
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hlam1)
  have hWexp : L ^ A₀ < Real.exp (lam 1) :=
    lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hL1 (by linarith)) hexpB
  have hlam1k : lam 1 ≤ L ^ θ₂ :=
    (KcMaj.lam_ge_first hpos hsep (k' + 1) (by omega) le_rfl).trans hlamk
  have hsqrt : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have hsqrt2 : 2 ≤ L ^ ((1 : ℝ) / 2) := by
    have : (4 : ℝ) ^ ((1 : ℝ) / 2) ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hexp2 : Real.exp (2 * lam 1) ≤ N := by
    rw [← hexpL]
    apply Real.exp_le_exp.mpr
    have h1 : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hL1.le hθ₂'.le
    have h2 : 0 ≤ L ^ ((1 : ℝ) / 2) := by positivity
    nlinarith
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
  set W : ℝ := L ^ A₀ with hWdef
  have hW1 : 1 ≤ W := Real.one_le_rpow hL1.le hA₀.le
  -- ranges
  have hNd : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNr _
  have hM10 : 0 < M₁ := by exact_mod_cast hNd.trans_le hM1δ
  have hM20 : 0 < M₂ := by exact_mod_cast hNd.trans_le hM2δ
  have hMNn : M₁ * M₂ ≤ N := by exact_mod_cast hMN
  have hY0 : 0 < Y := hY
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY0
  obtain ⟨hαb, hβb, hαs, _⟩ := hco
  obtain ⟨hαb', hβb', hαs', _⟩ := hco'
  set I := (Ioc x₁ x₂).filter (fun m => (m = 1 ∨ Real.exp (Real.log N ^ ζ) < (m.minFac : ℝ)) ∧
    Nat.Coprime m N) with hIdef
  set J := Ioc y₁ y₂ with hJdef
  have hIsub : I ⊆ Ioc x₁ x₂ := filter_subset _ _
  have hα0 : ∀ m ∈ Ioc x₁ x₂, m ∉ I → α m = 0 := by
    intro m hm hmI
    apply hαs m
    rintro ⟨h1, h2, h3, h4⟩
    exact hmI (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2⟩, h3, h4⟩)
  have hα0' : ∀ m ∈ Ioc x₁ x₂, m ∉ I → α' m = 0 := by
    intro m hm hmI
    apply hαs' m
    rintro ⟨h1, h2, h3, h4⟩
    exact hmI (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2⟩, h3, h4⟩)
  have hIM : I ⊆ Ioc M₁ (2 * M₁) := fun m hm => by
    obtain ⟨h1, h2⟩ := mem_Ioc.mp (hIsub hm)
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hJM : J ⊆ Ioc M₂ (2 * M₂) := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hA4 : KcThm26.AY N (k' + 1) lam Y ⊆ Icc Y (4 * Y) := filter_subset _ _
  have hIcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ m ∈ I, m.Coprime (q * N) := by
    intro q hq1 hqW m hm
    obtain ⟨_, hr, hcN⟩ := mem_filter.mp hm
    refine Nat.Coprime.mul_right ?_ hcN
    rcases hr with h | h
    · rw [h]; exact Nat.coprime_one_left q
    · apply Nat.coprime_of_lt_minFac (by omega)
      have : (q : ℝ) < m.minFac := hqW.trans_lt (hWz.trans h)
      exact_mod_cast this
  have hAcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W →
      ∀ b ∈ KcThm26.AY N (k' + 1) lam Y, b.Coprime (q * N) :=
    fun q hq1 hqW => KcMaj.AY_coprime hpos hsep hq1 (hqW.trans_lt hWexp)
  have hYk : Y ≤ N ^ (k' + 1) := KcMaj.AY_le hpos hsep hne
  have hlogY : Real.log (4 * Y) ≤ 2 + (k' + 1) * Real.log N := by
    have h1 : Real.log (4 * (Y : ℝ)) = Real.log 4 + Real.log Y :=
      Real.log_mul (by norm_num) (by positivity)
    have h2 : Real.log (Y : ℝ) ≤ (k' + 1) * Real.log N := by
      have : (Y : ℝ) ≤ (N : ℝ) ^ (k' + 1) := by exact_mod_cast hYk
      have h3 := Real.log_le_log (by positivity) this
      rw [Real.log_pow] at h3
      push_cast at h3
      exact h3
    have h4 : Real.log (4 : ℝ) ≤ 2 := by
      have h5 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    linarith
  -- sizes of the products
  have hmnX : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂ := by
    intro m hm n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.mp (hIM hm)
    obtain ⟨h3, h4⟩ := mem_Ioc.mp (hJM hn)
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul h2 h4
      _ = 4 * M₁ * M₂ := by ring
  have hsize : ∀ a ∈ KcThm26.AY N (k' + 1) lam Y, ∀ m ∈ I, ∀ n ∈ J,
      ((a * m * n : ℕ) : ℝ) ≤ 16 * N * Y := by
    intro a ha m hm n hn
    have h1 := (mem_Icc.mp (hA4 ha)).2
    have h2 := (hmnX m hm n hn).2
    have h3 : a * m * n ≤ 16 * N * Y := by
      calc a * m * n = a * (m * n) := by ring
        _ ≤ (4 * Y) * (4 * M₁ * M₂) := Nat.mul_le_mul h1 h2
        _ = 16 * Y * (M₁ * M₂) := by ring
        _ ≤ 16 * Y * N := Nat.mul_le_mul_left _ hMNn
        _ = 16 * N * Y := by ring
    exact_mod_cast h3
  -- divisor moment
  set Pt : ℝ := 8 * C₃ * ((N₃ : ℝ) + 5) * L ^ 3 with hPt
  have hPt0 : 0 ≤ Pt := by positivity
  have hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * Pt := by
    intro X hX
    rcases Nat.eq_zero_or_pos X with h0 | hX1
    · subst h0; simp
    have hτX := hτ X
    have hX1r : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hXN4 : (X : ℝ) ≤ 4 * N := by
      have : X ≤ 4 * N := hX.trans (by
        calc 4 * M₁ * M₂ = 4 * (M₁ * M₂) := by ring
          _ ≤ 4 * N := Nat.mul_le_mul_left _ hMNn)
      exact_mod_cast this
    have hsz : (((X + N₃ + 4 : ℕ) : ℝ)) ≤ (X : ℝ) * ((N₃ : ℝ) + 5) := by
      push_cast; nlinarith
    have hpos' : (0 : ℝ) < ((X + N₃ + 4 : ℕ) : ℝ) := by positivity
    have hlog : Real.log (((X + N₃ + 4 : ℕ) : ℝ)) ≤ 2 * L := by
      have h5 : (((X + N₃ + 4 : ℕ) : ℝ)) ≤ (N : ℝ) * N := by
        have hN8r : ((N₃ : ℝ) + 8) ≤ N := by exact_mod_cast hN8
        push_cast; nlinarith
      have := Real.log_le_log hpos' h5
      rw [Real.log_mul hNr.ne' hNr.ne'] at this
      linarith
    have hlog0 : 0 ≤ Real.log (((X + N₃ + 4 : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      have : (1 : ℕ) ≤ X + N₃ + 4 := by omega
      exact_mod_cast this
    refine hτX.trans ?_
    have h3 : Real.log (((X + N₃ + 4 : ℕ) : ℝ)) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlog0 hlog 3
    calc C₃ * (((X + N₃ + 4 : ℕ) : ℝ)) * Real.log (((X + N₃ + 4 : ℕ) : ℝ)) ^ 3
        ≤ C₃ * ((X : ℝ) * ((N₃ : ℝ) + 5)) * (2 * L) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsz hC₃.le) h3 (pow_nonneg hlog0 3) (by positivity)
      _ = X * Pt := by rw [hPt]; ring
  -- the quantities of the final count
  set Mp : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hMp
  have hMp0 : 0 < Mp := by positivity
  have hMpN : Mp ≤ N := hMN
  have hX : ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * Mp := by rw [hMp]; push_cast; ring
  set s : ℝ := L ^ (-A₁) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1.le (by linarith)
  set c : ℝ := L ^ C with hcdef
  have hc1 : 1 ≤ c := Real.one_le_rpow hL1.le hC.le
  set T : ℝ := L ^ (A₁ / 2) with hTdef
  have hT : 0 < T := by positivity
  have hT2 : s * T ^ 2 = 1 := by
    rw [hsdef, hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    norm_num
  have hTA : T ≤ L ^ A₁ := Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  set ε : ℝ := 3 * s * ((((4 * Y : ℕ) : ℝ)) * (1 + Real.log (((4 * Y : ℕ) : ℝ)))) with hε
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ Real.log (((4 * Y : ℕ) : ℝ)) := Real.log_nonneg (by
      have : (1 : ℕ) ≤ 4 * Y := by omega
      exact_mod_cast this)
    positivity
  have hoff : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ [NeZero (N * q)]
      (χ : DirichletCharacter ℂ (N * q)), χ ≠ 1 →
      ‖∑ b ∈ KcThm26.AY N (k' + 1) lam Y, χ (b : ZMod (N * q))‖ ≤ ε := by
    intro q hq1 hqW _ χ hχ
    exact KcMaj.asum (by omega) hpos hsep hP hq1 hqW χ hχ hexp2 Y (4 * Y) hY0 le_rfl
  have hMPgen : ∀ (α₀ : ℕ → ℂ), KcThm114.MPlus N A₀ A₁ M₁ α₀ →
      (∀ m ∈ Ioc x₁ x₂, m ∉ I → α₀ m = 0) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ [NeZero (N * q)] (χ : DirichletCharacter ℂ (N * q))
        (τ : ℝ), |τ| ≤ T →
        ‖∑ m ∈ I, α₀ m * ((m : ℂ) ^ (Complex.I * (τ : ℂ))) * χ (m : ZMod (N * q))‖ ≤
          (M₁ : ℝ) * s := by
    intro α₀ hMP h0 q hq1 hqW _ χ τ hτ
    have h := hMP q hq1 hqW χ τ (hτ.trans hTA) x₁ x₂ hx₁ hx₂
    have e : (∑ m ∈ I, α₀ m * ((m : ℂ) ^ (Complex.I * (τ : ℂ))) * χ (m : ZMod (N * q))) =
        ∑ m ∈ Ioc x₁ x₂, α₀ m * χ (m : ZMod (N * q)) * ((m : ℂ) ^ (Complex.I * (τ : ℂ))) := by
      rw [← Finset.sum_subset hIsub (fun m hm hmI => by rw [h0 m hm hmI]; ring)]
      exact sum_congr rfl fun m _ => by ring
    rw [e]; exact h
  have hlwN : Real.log (W * N) ≤ 2 * L := by
    have h1 : W * N ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right hWN hNr.le
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hNr.ne' hNr.ne'] at this
    linarith
  have hlwN0 : 0 ≤ Real.log (W * N) :=
    Real.log_nonneg (by nlinarith)
  set Zb : ℝ := 50 * CF ^ 2 * ((128 * (2 * Real.log (W * N) + 1) * (Y : ℝ) ^ 2 *
      ((M₁ : ℝ) * s) ^ 2 * c ^ 2 * (M₂ : ℝ) ^ 2 / N +
      8 * Y * ε * ((((4 * M₁ * M₂ : ℕ) : ℝ)) / N + 1) * c ^ 4 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Pt) *
      (1 + Real.log (W * N))) +
      32 * CF ^ 4 * c ^ 4 * ((4 * (Y : ℝ)) ^ 2 * (((((4 * M₁ * M₂ : ℕ) : ℝ)) / N + 1) *
        (((4 * M₁ * M₂ : ℕ) : ℝ) * Pt))) / T ^ 2 with hZb
  have hZb0 : 0 ≤ Zb := by rw [hZb]; positivity
  have hEgen : ∀ (w α₀ β₀ : ℕ → ℂ), (∀ b ∈ KcThm26.AY N (k' + 1) lam Y, ‖w b‖ ≤ 1) →
      KcThm114.MPlus N A₀ A₁ M₁ α₀ → (∀ m ∈ Ioc x₁ x₂, m ∉ I → α₀ m = 0) →
      (∀ m, ‖α₀ m‖ ≤ c) → (∀ n, ‖β₀ n‖ ≤ c) → ∀ j : ℤ, ∀ θ ∈ KcMaj.arcs W Y,
      KcMaj.eng N (KcThm26.AY N (k' + 1) lam Y) I J (tw N (fun b m n => w b * α₀ m * β₀ n *
        KcMaj.ee ((j : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40)) θ) ≤
        W * (1 + (2 * W + |(j : ℝ)| / 40)) ^ 4 * Zb := by
    intro w α₀ β₀ hw hMP h0 hαc hβc j θ hθ
    have := energy_point (X := 4 * M₁ * M₂) hY0 hM10 hM20 hMNn j hW1 hT hCF hS hA4 hIM hJM
      hAcop hIcop hw hαc hβc hε0 hoff (hMPgen α₀ hMP h0) hmnX hPt0 hD θ hθ
    rw [hZb]; exact this
  refine (qmaj_reduce hY0 hWdef hW1 hZb0 hCP.le hcψ hψs hIsub hα0 hα0' hsize
    (fun j θ hθ => hEgen (fun b => ((η ((b : ℝ) / Y) : ℝ) : ℂ) * h₂ b) α β ?_ hMPα hα0 hαb hβb j θ hθ)
    (fun j θ hθ => hEgen (fun b => ((η ((b : ℝ) / Y) : ℝ) : ℂ) * conj (h₁ b)) α' β' ?_ hMPα' hα0'
      hαb' hβb' j θ hθ)).trans ?_
  · intro b _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |η ((b : ℝ) / Y)| ≤ 1 := by
      rw [abs_of_nonneg (hη.2.2 _).1]; exact (hη.2.2 _).2
    exact mul_le_one₀ h1 (norm_nonneg _) (hh₂ b)
  · intro b _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    have h1 : |η ((b : ℝ) / Y)| ≤ 1 := by
      rw [abs_of_nonneg (hη.2.2 _).1]; exact (hη.2.2 _).2
    exact mul_le_one₀ h1 (norm_nonneg _) (hh₁ b)
  have hXN : ((4 * M₁ * M₂ : ℕ) : ℝ) / N + 1 ≤ 5 := by
    rw [hX]
    have : 4 * Mp / N ≤ 4 := by rw [div_le_iff₀ hNr]; linarith
    linarith
  have hXN0 : 0 ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) / N + 1 := by positivity
  have hYr1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY0
  have hε' : ε ≤ 12 * ((k' : ℝ) + 4) * Y * L * s := by
    rw [hε]
    push_cast
    have hl0 : 0 ≤ Real.log (4 * (Y : ℝ)) := Real.log_nonneg (by nlinarith)
    have h1 : 1 + Real.log (4 * (Y : ℝ)) ≤ ((k' : ℝ) + 4) * L := by
      have := hlogY
      have hk0 : (0 : ℝ) ≤ k' := by positivity
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (Y : ℝ) * s by positivity)
    nlinarith
  have hPt' : Pt = 8 * C3' * L ^ 3 := by rw [hPt, hC3']; ring
  set lw := Real.log (W * N) with hlwdef
  have hKa : 128 * (2 * lw + 1) * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * s) ^ 2 * c ^ 2 * (M₂ : ℝ) ^ 2 / N ≤
      640 * L * (Y : ℝ) ^ 2 * Mp * s ^ 2 * c ^ 2 := by
    have h1 : ((M₁ : ℝ) * s) ^ 2 * (M₂ : ℝ) ^ 2 / N ≤ Mp * s ^ 2 := by
      rw [div_le_iff₀ hNr]
      have : Mp * Mp ≤ Mp * N := mul_le_mul_of_nonneg_left hMpN hMp0.le
      have e : ((M₁ : ℝ) * s) ^ 2 * (M₂ : ℝ) ^ 2 = (Mp * Mp) * s ^ 2 := by rw [hMp]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_right this (sq_nonneg s)
      linarith
    have h2 : 128 * (2 * lw + 1) ≤ 640 * L := by linarith
    have hY2c : 0 ≤ (Y : ℝ) ^ 2 * c ^ 2 := by positivity
    calc 128 * (2 * lw + 1) * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * s) ^ 2 * c ^ 2 * (M₂ : ℝ) ^ 2 / N =
        (128 * (2 * lw + 1)) * ((Y : ℝ) ^ 2 * c ^ 2) * (((M₁ : ℝ) * s) ^ 2 * (M₂ : ℝ) ^ 2 / N) := by
          ring
      _ ≤ (640 * L) * ((Y : ℝ) ^ 2 * c ^ 2) * (Mp * s ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h2 hY2c) h1 (by positivity) (by positivity)
      _ = _ := by ring
  have hKb : 8 * Y * ε * (((4 * M₁ * M₂ : ℕ) : ℝ) / N + 1) * c ^ 4 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Pt ≤
      15360 * ((k' : ℝ) + 4) * C3' * (Y : ℝ) ^ 2 * Mp * L ^ 4 * s * c ^ 4 := by
    rw [hX, hPt']
    have hX' : ((4 * M₁ * M₂ : ℕ) : ℝ) / N + 1 ≤ 5 := hXN
    rw [hX] at hX' hXN0
    have hA : 0 ≤ 8 * (Y : ℝ) * c ^ 4 * (4 * Mp) * (8 * C3' * L ^ 3) := by positivity
    calc 8 * Y * ε * (4 * Mp / N + 1) * c ^ 4 * (4 * Mp) * (8 * C3' * L ^ 3) =
        (8 * (Y : ℝ) * c ^ 4 * (4 * Mp) * (8 * C3' * L ^ 3)) * (ε * (4 * Mp / N + 1)) := by ring
      _ ≤ (8 * (Y : ℝ) * c ^ 4 * (4 * Mp) * (8 * C3' * L ^ 3)) *
          ((12 * ((k' : ℝ) + 4) * Y * L * s) * 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hε' hX' hXN0 (by positivity)) hA
      _ = _ := by ring
  have hLs : L * s ^ 2 * c ^ 2 ≤ L ^ 4 * s * c ^ 4 := by
    have h1 : s ^ 2 ≤ s := pow_le_of_le_one hs0.le hs1 (by norm_num)
    have h2 : c ^ 2 ≤ c ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
    have h3 : L ≤ L ^ 4 := le_self_pow₀ hL1.le (by norm_num)
    exact mul_le_mul (mul_le_mul h3 h1 (by positivity) (by positivity)) h2
      (by positivity) (by positivity)
  set Kb : ℝ := 128 * (2 * lw + 1) * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * s) ^ 2 * c ^ 2 * (M₂ : ℝ) ^ 2 / N +
      8 * Y * ε * (((4 * M₁ * M₂ : ℕ) : ℝ) / N + 1) * c ^ 4 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Pt
    with hKbdef
  have hK : Kb ≤ κ1 * (Y : ℝ) ^ 2 * Mp * L ^ 4 * s * c ^ 4 := by
    rw [hKbdef, hκ1]
    have : 640 * L * (Y : ℝ) ^ 2 * Mp * s ^ 2 * c ^ 2 ≤ 640 * (Y : ℝ) ^ 2 * Mp * (L ^ 4 * s * c ^ 4) := by
      have := mul_le_mul_of_nonneg_left hLs (show 0 ≤ 640 * (Y : ℝ) ^ 2 * Mp by positivity)
      linarith
    linarith
  have hK0 : 0 ≤ Kb := by rw [hKbdef]; positivity
  have hZ : Zb ≤ κ2 * (Y : ℝ) ^ 2 * Mp * L ^ 5 * s * c ^ 4 := by
    have hZe : Zb = 50 * CF ^ 2 * (Kb * (1 + lw)) +
        32 * CF ^ 4 * c ^ 4 * ((4 * (Y : ℝ)) ^ 2 *
          ((((4 * M₁ * M₂ : ℕ) : ℝ) / N + 1) * (((4 * M₁ * M₂ : ℕ) : ℝ) * Pt))) * s := by
      rw [hZb, hKbdef]
      have hT0' : T ^ 2 ≠ 0 := by positivity
      have : 1 / T ^ 2 = s := by field_simp; linarith [hT2]
      rw [div_eq_mul_one_div _ (T ^ 2), this]
    rw [hZe]
    have h1 : 1 + lw ≤ 3 * L := by linarith
    have h2 : (4 * (Y : ℝ)) ^ 2 * ((((4 * M₁ * M₂ : ℕ) : ℝ) / N + 1) *
        (((4 * M₁ * M₂ : ℕ) : ℝ) * Pt)) ≤ 2560 * C3' * (Y : ℝ) ^ 2 * Mp * L ^ 3 := by
      have hXPt : ((4 * M₁ * M₂ : ℕ) : ℝ) * Pt = 32 * Mp * C3' * L ^ 3 := by
        rw [hX, hPt']; ring
      rw [hXPt]
      have h0 : 0 ≤ 32 * Mp * C3' * L ^ 3 := by positivity
      calc (4 * (Y : ℝ)) ^ 2 * ((((4 * M₁ * M₂ : ℕ) : ℝ) / N + 1) * (32 * Mp * C3' * L ^ 3)) ≤
          (4 * (Y : ℝ)) ^ 2 * (5 * (32 * Mp * C3' * L ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXN h0) (by positivity)
        _ = _ := by ring
    have hL35 : L ^ 3 ≤ L ^ 5 := pow_le_pow_right₀ hL1.le (by norm_num)
    have hlw0 : 0 ≤ 1 + lw := by linarith
    have e1 : 50 * CF ^ 2 * (Kb * (1 + lw)) ≤
        50 * CF ^ 2 * ((κ1 * (Y : ℝ) ^ 2 * Mp * L ^ 4 * s * c ^ 4) * (3 * L)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hK h1 hlw0 (by positivity)
    have e2 : 32 * CF ^ 4 * c ^ 4 * ((4 * (Y : ℝ)) ^ 2 *
          ((((4 * M₁ * M₂ : ℕ) : ℝ) / N + 1) * (((4 * M₁ * M₂ : ℕ) : ℝ) * Pt))) * s ≤
        32 * CF ^ 4 * c ^ 4 * (2560 * C3' * (Y : ℝ) ^ 2 * Mp * L ^ 5) * s := by
      apply mul_le_mul_of_nonneg_right _ hs0.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left hL35 (show 0 ≤ 2560 * C3' * (Y : ℝ) ^ 2 * Mp by positivity)
      linarith
    have e3 : 50 * CF ^ 2 * ((κ1 * (Y : ℝ) ^ 2 * Mp * L ^ 4 * s * c ^ 4) * (3 * L)) +
        32 * CF ^ 4 * c ^ 4 * (2560 * C3' * (Y : ℝ) ^ 2 * Mp * L ^ 5) * s =
        κ2 * (Y : ℝ) ^ 2 * Mp * L ^ 5 * s * c ^ 4 := by rw [hκ2]; ring
    linarith
  have hpow := power_count (L := L) (A₀ := A₀) (C := C) (E := E) hL1.le hA₀
  have hpow' : W ^ 8 * L ^ 5 * s * c ^ 4 ≤ L ^ (-E) := hpow
  have hLE : 0 ≤ L ^ (-E) := by positivity
  calc 5 * (CP * (W * Zb * (16 * W ^ 3 / Y)) * (4 * (3 * W) ^ 4)) =
      25920 * CP * W ^ 8 * Zb / Y := by field_simp; ring
    _ ≤ 25920 * CP * W ^ 8 * (κ2 * (Y : ℝ) ^ 2 * Mp * L ^ 5 * s * c ^ 4) / Y := by
        apply div_le_div_of_nonneg_right _ hYr.le
        exact mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = (25920 * CP * κ2) * Mp * Y * (W ^ 8 * L ^ 5 * s * c ^ 4) := by field_simp
    _ ≤ (25920 * CP * κ2) * Mp * Y * L ^ (-E) :=
        mul_le_mul_of_nonneg_left hpow' (by positivity)
    _ ≤ (25920 * CP * κ2 + 1) * Mp * Y * L ^ (-E) := by
        have : 0 ≤ Mp * Y * L ^ (-E) := by positivity
        nlinarith

end KcSec10.MajW
