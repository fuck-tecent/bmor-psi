import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage2A1

/-!
`Part2DispStage2B1`: First half of Stage-2B dispersion (Poisson summation in `k₂'` and exact
shifted Kloosterman CRT cancellation, zero-mode Ramanujan bound, and Fourier tail bound):
1. `kloostermanSumSafe` and `shifted_kloosterman_crt_eq` (exact elementary algebraic proof
   holding for ALL `u₁ ≥ 1` and ALL `r_eff ≥ 1`, without parity or coprimality on `u₁`).
2. `stage2Off2_poisson_kloosterman`: exact `k₂'`-Poisson summation on `stage2Off2`.
3. Exact smooth decomposition `stage2Off2 = stage2Off2Zero + stage2Off2Main + stage2Off2Tail`.
4. `stage2Off2Zero_bound` (Ramanujan divisor + harmonic bound) and `stage2Off2Tail_bound`
   (arbitrary-order Schwartz Fourier decay tail bound).
-/

noncomputable section

namespace MaynardPascadi.Part2DispStage2B

open Finset Filter MeasureTheory Set ArithmeticFunction
open scoped BigOperators FourierTransform SchwartzMap Real Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Factor
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage1C
open MaynardPascadi.Part2Stage2Smooth
open MaynardPascadi.Part2DispStage2A

/-! ### 1. Safe Kloosterman sum and exact shifted CRT identity -/

/-- Totalized Kloosterman sum `S(a, b; q)` returning `0` when `q = 0`. -/
def kloostermanSumSafe (q : ℕ) (a b : ℤ) : ℂ :=
  if hq : q ≠ 0 then
    let : NeZero q := ⟨hq⟩
    kloostermanSum q (a : ZMod q) (b : ZMod q)
  else 0

theorem kloostermanSumSafe_eq {q : ℕ} [NeZero q] (a b : ℤ) :
    kloostermanSumSafe q a b = kloostermanSum q (a : ZMod q) (b : ZMod q) := by
  unfold kloostermanSumSafe
  rw [dite_eq_left (NeZero.ne q)]

theorem norm_kloostermanSumSafe_le (q : ℕ) (a b : ℤ) :
    ‖kloostermanSumSafe q a b‖ ≤ (q : ℝ) := by
  unfold kloostermanSumSafe
  by_cases hq : q ≠ 0
  · rw [dite_eq_left hq]
    let : NeZero q := ⟨hq⟩
    unfold kloostermanSum
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ u : (ZMod q)ˣ,
        ‖ZMod.stdAddChar ((a : ZMod q) * (u : ZMod q) + (b : ZMod q) * (↑u⁻¹ : ZMod q))‖ ≤ 1 := by
      intro u
      set z : ZMod q := (a : ZMod q) * (u : ZMod q) + (b : ZMod q) * (↑u⁻¹ : ZMod q)
      have hz : z = ((z.val : ℤ) : ZMod q) := by simp
      rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
    refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.totient_le q
  · rw [dite_eq_right hq, norm_zero]; positivity

theorem norm_kloostermanSumSafe_zero_le {q : ℕ} (hq : 1 ≤ q) {E : ℤ} (hE : E ≠ 0) :
    ‖kloostermanSumSafe q 0 E‖ ≤ ∑ d ∈ E.natAbs.divisors, if d ∣ q then (d : ℝ) else 0 := by
  let : NeZero q := ⟨by omega⟩
  rw [kloostermanSumSafe_eq, Int.cast_zero]
  exact norm_kloostermanSum_zero_le hE

private theorem invPhaseZ_mul_conj_eq_stdAddChar
    {M₀ v₁' v₂' : ℕ} (hM₀ : 1 ≤ M₀) (hv₁' : 1 ≤ v₁') (hv₂' : 1 ≤ v₂')
    (_hcop_v : v₁'.Coprime v₂') (x : ℕ) (t₁ t₂ : ℤ) :
    let Q_mod := M₀ * v₁' * v₂'
    let : NeZero Q_mod := ⟨by positivity⟩
    invPhaseZ (M₀ * v₁') (x : ℤ) t₁ * starRingEnd ℂ (invPhaseZ (M₀ * v₂') (x : ℤ) t₂) =
      if hcop : x.Coprime Q_mod then
        ZMod.stdAddChar (((t₁ * (v₂' : ℤ) - t₂ * (v₁' : ℤ) : ℤ) : ZMod Q_mod) *
          (↑(ZMod.unitOfCoprime x hcop)⁻¹ : ZMod Q_mod))
      else 0 := by
  intro Q_mod _
  have hM₁ : 1 ≤ M₀ * v₁' := Nat.mul_pos hM₀ hv₁'
  have hM₂ : 1 ≤ M₀ * v₂' := Nat.mul_pos hM₀ hv₂'
  let : NeZero (M₀ * v₁') := ⟨by omega⟩
  let : NeZero (M₀ * v₂') := ⟨by omega⟩
  rw [invPhaseZ_natCast hM₁, invPhaseZ_natCast hM₂]
  have hiff : x.Coprime Q_mod ↔ x.Coprime (M₀ * v₁') ∧ x.Coprime (M₀ * v₂') := by
    dsimp only [Q_mod]
    constructor
    · intro h
      refine ⟨h.coprime_dvd_right ⟨v₂', rfl⟩, h.coprime_dvd_right ⟨v₁', by ring⟩⟩
    · rintro ⟨h1, h2⟩
      have hM : x.Coprime M₀ := (Nat.coprime_mul_iff_right.mp h1).1
      have hv1 : x.Coprime v₁' := (Nat.coprime_mul_iff_right.mp h1).2
      have hv2 : x.Coprime v₂' := (Nat.coprime_mul_iff_right.mp h2).2
      exact (hM.mul_right hv1).mul_right hv2
  by_cases hcop : x.Coprime Q_mod
  · rw [dite_eq_left hcop]
    have ⟨hcop₁, hcop₂⟩ := hiff.mp hcop
    rw [invPhase_eq_stdAddChar hcop₁, invPhase_eq_stdAddChar hcop₂]
    set uQ : (ZMod Q_mod)ˣ := ZMod.unitOfCoprime x hcop
    set y : ℕ := ((↑uQ⁻¹ : ZMod Q_mod)).val
    have hxy_Q : (x : ZMod Q_mod) * (y : ZMod Q_mod) = 1 := by
      dsimp only [y]; rw [ZMod.natCast_zmod_val]
      exact_mod_cast Units.mul_inv uQ
    have hxy_dvd : (Q_mod : ℤ) ∣ (x : ℤ) * (y : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hxy_Q, sub_self]
    have hinv_proj : ∀ {m : ℕ} [NeZero m] (hm : m ∣ Q_mod) (hcm : x.Coprime m),
        (↑(ZMod.unitOfCoprime x hcm)⁻¹ : ZMod m) = (y : ZMod m) := by
      intro m _ hm hcm
      have hxy_m : (x : ZMod m) * (y : ZMod m) = 1 := by
        have hd : (m : ℤ) ∣ (x : ℤ) * (y : ℤ) - 1 := dvd_trans (Int.ofNat_dvd.mpr hm) hxy_dvd
        have hz : ((x * y - 1 : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
        push_cast at hz; exact sub_eq_zero.mp hz
      have hux : (x : ZMod m) = (ZMod.unitOfCoprime x hcm : ZMod m) := rfl
      calc (↑(ZMod.unitOfCoprime x hcm)⁻¹ : ZMod m)
          = (↑(ZMod.unitOfCoprime x hcm)⁻¹ : ZMod m) * ((x : ZMod m) * (y : ZMod m)) := by rw [hxy_m, mul_one]
        _ = ((↑(ZMod.unitOfCoprime x hcm)⁻¹ : ZMod m) * (ZMod.unitOfCoprime x hcm : ZMod m)) * (y : ZMod m) := by
            rw [hux, mul_assoc]
        _ = (y : ZMod m) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [hinv_proj ⟨v₂', rfl⟩ hcop₁, hinv_proj ⟨v₁', by dsimp only [Q_mod]; ring⟩ hcop₂]
    have h1 : (t₁ : ZMod (M₀ * v₁')) * (y : ZMod (M₀ * v₁')) = ((t₁ * (y : ℤ) : ℤ) : ZMod (M₀ * v₁')) := by
      push_cast; rfl
    have h2 : (t₂ : ZMod (M₀ * v₂')) * (y : ZMod (M₀ * v₂')) = ((t₂ * (y : ℤ) : ℤ) : ZMod (M₀ * v₂')) := by
      push_cast; rfl
    rw [h1, h2, stdAddChar_intCast_eq_e, stdAddChar_intCast_eq_e, crossCuspExp_conj, ← crossCuspExp_add_eq]
    have hM0pos : (0 : ℝ) < (M₀ : ℝ) := by positivity
    have hv1pos : (0 : ℝ) < (v₁' : ℝ) := by positivity
    have hv2pos : (0 : ℝ) < (v₂' : ℝ) := by positivity
    have harg : ((t₁ * (y : ℤ) : ℤ) : ℝ) / ((M₀ * v₁' : ℕ) : ℝ) +
        -(((t₂ * (y : ℤ) : ℤ) : ℝ) / ((M₀ * v₂' : ℕ) : ℝ)) =
        ((((t₁ * (v₂' : ℤ) - t₂ * (v₁' : ℤ)) * (y : ℤ) : ℤ) : ℝ)) / (Q_mod : ℝ) := by
      dsimp only [Q_mod]; push_cast
      field_simp [hM0pos.ne', hv1pos.ne', hv2pos.ne']
      ring
    rw [harg, ← stdAddChar_intCast_eq_e Q_mod]
    congr 1
    push_cast
    dsimp only [y]
    rw [ZMod.natCast_zmod_val]
  · rw [dite_eq_right hcop]
    have hnot : ¬ x.Coprime (M₀ * v₁') ∨ ¬ x.Coprime (M₀ * v₂') := by
      by_contra h; push Not at h; exact hcop (hiff.mpr h)
    rcases hnot with h1 | h2
    · unfold invPhase; rw [dite_eq_left (by omega), dite_eq_right h1, zero_mul]
    · unfold invPhase; rw [dite_eq_left (by omega : M₀ * v₂' ≠ 0), dite_eq_right h2, RingHom.map_zero, mul_zero]

/-- Exact CRT + Poisson-shift cancellation identity for Stage-2B (`shifted_kloosterman_crt_eq`):
holds unconditionally for ALL `u₁ ≥ 1` (even or odd, with no coprimality on `u₁`) and ALL `r_eff ≥ 1`. -/
theorem shifted_kloosterman_crt_eq
    {s_r : ℤ} {r_eff g_k r' u₁ g_kv g_vv v₁' v₂' v_0 : ℕ} {m₀ t₁ t₂ : ℤ}
    (_hs_r : s_r = 1 ∨ s_r = -1)
    (hr_eff : 1 ≤ r_eff) (hg_k : 1 ≤ g_k) (hgr : g_k * r' = r_eff)
    (hu₁ : 1 ≤ u₁) (hg_kv : 1 ≤ g_kv) (hg_vv : 1 ≤ g_vv) (hv₁' : 1 ≤ v₁') (hv₂' : 1 ≤ v₂')
    (hcop_v : v₁'.Coprime v₂')
    (hcop_v1r : (g_vv * v₁').Coprime r_eff) (hv0_cop : v_0.Coprime r_eff)
    (hmod1 : (g_vv * v₁') % r_eff = v_0) (hmod2 : (g_vv * v₂') % r_eff = v_0) :
    let : NeZero r_eff := ⟨by omega⟩
    let M₀ := g_k * u₁ * g_kv * g_vv
    let Q_mod := M₀ * v₁' * v₂'
    let delta_q : ℤ :=
      s_r * ((u₁ * g_kv : ℕ) : ℤ) * (((g_vv * v₂' : ℕ) : ℤ) - ((g_vv * v₁' : ℕ) : ℤ)) / (r' : ℤ)
    let b_shift : ℤ :=
      -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
    crossCuspExp
        (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
      (∑ r₀ ∈ Finset.range Q_mod,
        invPhaseZ (M₀ * v₁') (r₀ : ℤ) t₁ *
        starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) t₂) *
        crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ))) =
    crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
      kloostermanSumSafe Q_mod m₀ (t₁ * (v₂' : ℤ) - t₂ * (v₁' : ℤ)) := by
  intro _ M₀ Q_mod delta_q b_shift
  have hr'_pos : 1 ≤ r' := by
    by_contra h0; push Not at h0
    have : r' = 0 := by omega
    rw [this, mul_zero] at hgr; omega
  have hM₀_pos : 1 ≤ M₀ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_k hu₁) hg_kv) hg_vv
  have hM₁_pos : 1 ≤ M₀ * v₁' := Nat.mul_pos hM₀_pos hv₁'
  have hM₂_pos : 1 ≤ M₀ * v₂' := Nat.mul_pos hM₀_pos hv₂'
  have hQ_pos : 1 ≤ Q_mod := Nat.mul_pos hM₁_pos hv₂'
  let : NeZero Q_mod := ⟨by omega⟩
  set inv_v0 : ℕ := ((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val
  have hinv_v0_mul : (v_0 : ZMod r_eff) * (inv_v0 : ZMod r_eff) = 1 := by
    dsimp only [inv_v0]; rw [ZMod.natCast_zmod_val]
    exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime v_0 hv0_cop)
  have hv1_zmod : ((g_vv * v₁' : ℕ) : ZMod r_eff) = (v_0 : ZMod r_eff) := by
    rw [← ZMod.natCast_mod, hmod1]
  have hv2_zmod : ((g_vv * v₂' : ℕ) : ZMod r_eff) = (v_0 : ZMod r_eff) := by
    rw [← ZMod.natCast_mod, hmod2]
  have hdvd_w1 : (r_eff : ℤ) ∣ ((g_vv * inv_v0 * v₁' : ℕ) : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    calc (g_vv : ZMod r_eff) * (inv_v0 : ZMod r_eff) * (v₁' : ZMod r_eff) - 1
        = ((g_vv * v₁' : ℕ) : ZMod r_eff) * (inv_v0 : ZMod r_eff) - 1 := by push_cast; ring
      _ = (v_0 : ZMod r_eff) * (inv_v0 : ZMod r_eff) - 1 := by rw [hv1_zmod]
      _ = 0 := by rw [hinv_v0_mul, sub_self]
  have hdvd_w2 : (r_eff : ℤ) ∣ ((g_vv * inv_v0 * v₂' : ℕ) : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    calc (g_vv : ZMod r_eff) * (inv_v0 : ZMod r_eff) * (v₂' : ZMod r_eff) - 1
        = ((g_vv * v₂' : ℕ) : ZMod r_eff) * (inv_v0 : ZMod r_eff) - 1 := by push_cast; ring
      _ = (v_0 : ZMod r_eff) * (inv_v0 : ZMod r_eff) - 1 := by rw [hv2_zmod]
      _ = 0 := by rw [hinv_v0_mul, sub_self]
  have hgvv_cop_r : g_vv.Coprime r_eff := (Nat.coprime_mul_iff_left.mp hcop_v1r).1
  have hdvd_diff : (r_eff : ℤ) ∣ (v₂' : ℤ) - (v₁' : ℤ) := by
    have hd1 : (r_eff : ℤ) ∣ (g_vv : ℤ) * ((v₂' : ℤ) - (v₁' : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hrew : (((g_vv : ℤ) * ((v₂' : ℤ) - (v₁' : ℤ)) : ℤ) : ZMod r_eff) =
          ((g_vv * v₂' : ℕ) : ZMod r_eff) - ((g_vv * v₁' : ℕ) : ZMod r_eff) := by push_cast; ring
      rw [hrew, hv2_zmod, hv1_zmod, sub_self]
    exact hgvv_cop_r.symm.isCoprime.dvd_of_dvd_mul_left hd1
  obtain ⟨w₁, hw₁⟩ := hdvd_w1
  obtain ⟨w₂, hw₂⟩ := hdvd_w2
  obtain ⟨t, ht⟩ := hdvd_diff
  have hdelta_eq : delta_q = s_r * (M₀ : ℤ) * t := by
    dsimp only [delta_q, M₀]
    have hnum : s_r * ((u₁ * g_kv : ℕ) : ℤ) * (((g_vv * v₂' : ℕ) : ℤ) - ((g_vv * v₁' : ℕ) : ℤ)) =
        (s_r * ((g_k * u₁ * g_kv * g_vv : ℕ) : ℤ) * t) * (r' : ℤ) := by
      have hgrZ : (g_k : ℤ) * (r' : ℤ) = (r_eff : ℤ) := by exact_mod_cast hgr
      push_cast
      linear_combination s_r * (u₁ : ℤ) * (g_kv : ℤ) * (g_vv : ℤ) * (ht + t * hgrZ.symm)
    rw [hnum, Int.mul_ediv_cancel _ (by omega : (r' : ℤ) ≠ 0)]
  have hrel_w : (v₁' : ℤ) * w₂ - t = (v₂' : ℤ) * w₁ := by
    apply mul_left_cancel₀ (by omega : (r_eff : ℤ) ≠ 0)
    have h1 : (r_eff : ℤ) * ((v₁' : ℤ) * w₂ - t) = (v₁' : ℤ) * ((r_eff : ℤ) * w₂) - (r_eff : ℤ) * t := by ring
    have h2 : (r_eff : ℤ) * ((v₂' : ℤ) * w₁) = (v₂' : ℤ) * ((r_eff : ℤ) * w₁) := by ring
    rw [h1, h2, ← hw₂, ← ht, ← hw₁]; push_cast; ring
  set S : ℤ := s_r * (M₀ : ℤ) * (v₁' : ℤ) * w₂
  -- Bijection `r₀ ↦ ((r₀ + S) % Q_mod).toNat` on `Finset.range Q_mod`.
  let φ : ℕ → ℕ := fun r₀ => (((r₀ : ℤ) + S) % (Q_mod : ℤ)).toNat
  let ψ : ℕ → ℕ := fun x => (((x : ℤ) - S) % (Q_mod : ℤ)).toNat
  have hφ_mem : ∀ r₀ ∈ Finset.range Q_mod, φ r₀ ∈ Finset.range Q_mod := fun r₀ _ => by
    refine Finset.mem_range.mpr ?_
    have h1 := Int.emod_nonneg ((r₀ : ℤ) + S) (by omega : (Q_mod : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos ((r₀ : ℤ) + S) (by omega : (0 : ℤ) < (Q_mod : ℤ))
    dsimp only [φ]; omega
  have hψ_mem : ∀ x ∈ Finset.range Q_mod, ψ x ∈ Finset.range Q_mod := fun x _ => by
    refine Finset.mem_range.mpr ?_
    have h1 := Int.emod_nonneg ((x : ℤ) - S) (by omega : (Q_mod : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos ((x : ℤ) - S) (by omega : (0 : ℤ) < (Q_mod : ℤ))
    dsimp only [ψ]; omega
  have hφ_cast : ∀ r₀ : ℕ, ((φ r₀ : ℕ) : ℤ) = ((r₀ : ℤ) + S) % (Q_mod : ℤ) := fun r₀ =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hψ_cast : ∀ x : ℕ, ((ψ x : ℕ) : ℤ) = ((x : ℤ) - S) % (Q_mod : ℤ) := fun x =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hψφ : ∀ r₀ ∈ Finset.range Q_mod, ψ (φ r₀) = r₀ := fun r₀ hr₀ => by
    have hlt := Finset.mem_range.mp hr₀
    have hZ : ((ψ (φ r₀) : ℕ) : ℤ) = (r₀ : ℤ) := by
      rw [hψ_cast, hφ_cast, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    exact_mod_cast hZ
  have hφψ : ∀ x ∈ Finset.range Q_mod, φ (ψ x) = x := fun x hx => by
    have hlt := Finset.mem_range.mp hx
    have hZ : ((φ (ψ x) : ℕ) : ℤ) = (x : ℤ) := by
      rw [hφ_cast, hψ_cast, Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    exact_mod_cast hZ
  have hphase_shift :
      ∀ (r₀ : ℕ),
        crossCuspExp
            (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
          crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ)) =
        crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
          crossCuspExp (((m₀ * ((φ r₀ : ℕ) : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ)) := by
    intro r₀
    rw [← crossCuspExp_add_eq, ← crossCuspExp_add_eq]
    have hmodQ : (Q_mod : ℤ) ∣ ((r₀ : ℤ) + S) - ((φ r₀ : ℕ) : ℤ) := by
      rw [hφ_cast]
      exact ⟨((r₀ : ℤ) + S) / (Q_mod : ℤ), by have := Int.mul_ediv_add_emod ((r₀ : ℤ) + S) (Q_mod : ℤ); linarith⟩
    obtain ⟨q_div, hq_div⟩ := hmodQ
    have hr0_eq : ((r₀ : ℤ) : ℝ) = ((φ r₀ : ℕ) : ℝ) - (S : ℝ) + (Q_mod : ℝ) * (q_div : ℝ) := by
      have hZ : (r₀ : ℤ) = ((φ r₀ : ℕ) : ℤ) - S + (Q_mod : ℤ) * q_div := by linarith
      exact_mod_cast hZ
    have hQposR : (0 : ℝ) < (Q_mod : ℝ) := by positivity
    have hr'posR : (0 : ℝ) < (r' : ℝ) := by positivity
    have hreffR : (0 : ℝ) < (r_eff : ℝ) := by positivity
    have hg_kR : (0 : ℝ) < (g_k : ℝ) := by positivity
    have hu1R : (0 : ℝ) < (u₁ : ℝ) := by positivity
    have hgkvR : (0 : ℝ) < (g_kv : ℝ) := by positivity
    have hgvvR : (0 : ℝ) < (g_vv : ℝ) := by positivity
    have hv1R : (0 : ℝ) < (v₁' : ℝ) := by positivity
    have hv2R : (0 : ℝ) < (v₂' : ℝ) := by positivity
    have hgrR : (g_k : ℝ) * (r' : ℝ) = (r_eff : ℝ) := by exact_mod_cast hgr
    have hw2R : (g_vv : ℝ) * (inv_v0 : ℝ) * (v₂' : ℝ) - 1 = (r_eff : ℝ) * (w₂ : ℝ) := by
      have : ((g_vv * inv_v0 * v₂' : ℕ) : ℤ) - 1 = (r_eff : ℤ) * w₂ := hw₂
      exact_mod_cast this
    have hdiff_int :
        (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ) +
          ((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ)) =
        (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ) +
          ((m₀ * ((φ r₀ : ℕ) : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ)) + ((m₀ * q_div : ℤ) : ℝ) := by
      rw [show ((m₀ * (r₀ : ℤ) : ℤ) : ℝ) = (m₀ : ℝ) * ((r₀ : ℤ) : ℝ) by push_cast; rfl, hr0_eq]
      have h1 : -((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ) =
          -(s_r : ℝ) * (m₀ : ℝ) / ((r_eff : ℝ) * (v₂' : ℝ)) := by
        dsimp only [Q_mod, M₀]; push_cast
        rw [← hgrR]
        field_simp [hr'posR.ne', hg_kR.ne', hu1R.ne', hgkvR.ne', hgvvR.ne', hv1R.ne', hv2R.ne']
      have h2 : (m₀ : ℝ) * (-(S : ℝ)) / (Q_mod : ℝ) = -(s_r : ℝ) * (m₀ : ℝ) * (w₂ : ℝ) / (v₂' : ℝ) := by
        dsimp only [S, Q_mod, M₀]; push_cast
        field_simp [hg_kR.ne', hu1R.ne', hgkvR.ne', hgvvR.ne', hv1R.ne', hv2R.ne']
      have h3 : -(s_r : ℝ) * (m₀ : ℝ) / ((r_eff : ℝ) * (v₂' : ℝ)) + -(s_r : ℝ) * (m₀ : ℝ) * (w₂ : ℝ) / (v₂' : ℝ) =
          ((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ) := by
        dsimp only [b_shift]; push_cast
        field_simp [hreffR.ne', hv2R.ne']
        linear_combination (s_r : ℝ) * (m₀ : ℝ) * hw2R
      have h4 : (m₀ : ℝ) * (((φ r₀ : ℕ) : ℝ) - (S : ℝ) + (Q_mod : ℝ) * (q_div : ℝ)) / (Q_mod : ℝ) =
          ((m₀ * ((φ r₀ : ℕ) : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ) + (m₀ : ℝ) * (-(S : ℝ)) / (Q_mod : ℝ) +
          ((m₀ * q_div : ℤ) : ℝ) := by
        push_cast; field_simp [hQposR.ne']; ring
      rw [h1, h4, h2]; linarith [h3]
    rw [hdiff_int, crossCuspExp_add_int]
  -- Pull the prefactor inside the sum, apply `hphase_shift` and congruence on `invPhaseZ`, then reindex by `φ`.
  rw [Finset.mul_sum]
  have hterm_eq : ∀ r₀ ∈ Finset.range Q_mod,
      crossCuspExp
          (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
        (invPhaseZ (M₀ * v₁') (r₀ : ℤ) t₁ *
          starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) t₂) *
          crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ))) =
      crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
        (invPhaseZ (M₀ * v₁') ((φ r₀ : ℕ) : ℤ) t₁ *
          starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((φ r₀ : ℕ) : ℤ) t₂) *
          crossCuspExp (((m₀ * ((φ r₀ : ℕ) : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ))) := by
    intro r₀ _
    have hmodQ : ((φ r₀ : ℕ) : ℤ) ≡ (r₀ : ℤ) + S [ZMOD (Q_mod : ℤ)] := by
      rw [hφ_cast]; exact Int.mod_modEq _ _
    have hmodM1 : (((φ r₀ : ℕ) : ℤ) : ZMod (M₀ * v₁')) = ((r₀ : ℤ) : ZMod (M₀ * v₁')) := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hd1 : ((M₀ * v₁' : ℕ) : ℤ) ∣ ((φ r₀ : ℕ) : ℤ) - ((r₀ : ℤ) + S) :=
        dvd_trans (Int.ofNat_dvd.mpr ⟨v₂', rfl⟩) (Int.modEq_iff_dvd.mp hmodQ.symm)
      have hd2 : ((M₀ * v₁' : ℕ) : ℤ) ∣ S := ⟨s_r * w₂, by dsimp only [S]; push_cast; ring⟩
      have hadd := dvd_add hd1 hd2
      rwa [show (((φ r₀ : ℕ) : ℤ) - ((r₀ : ℤ) + S)) + S = ((φ r₀ : ℕ) : ℤ) - (r₀ : ℤ) by ring] at hadd
    have hmodM2 : (((φ r₀ : ℕ) : ℤ) : ZMod (M₀ * v₂')) = (((r₀ : ℤ) + delta_q : ℤ) : ZMod (M₀ * v₂')) := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hd1 : ((M₀ * v₂' : ℕ) : ℤ) ∣ ((φ r₀ : ℕ) : ℤ) - ((r₀ : ℤ) + S) :=
        dvd_trans (Int.ofNat_dvd.mpr ⟨v₁', by dsimp only [Q_mod]; ring⟩) (Int.modEq_iff_dvd.mp hmodQ.symm)
      have hd2 : ((M₀ * v₂' : ℕ) : ℤ) ∣ S - delta_q := by
        refine ⟨s_r * w₁, ?_⟩
        rw [hdelta_eq]; dsimp only [S]; push_cast
        linear_combination s_r * (M₀ : ℤ) * hrel_w
      have hadd := dvd_add hd1 hd2
      rwa [show (((φ r₀ : ℕ) : ℤ) - ((r₀ : ℤ) + S)) + (S - delta_q) =
          ((φ r₀ : ℕ) : ℤ) - ((r₀ : ℤ) + delta_q) by ring] at hadd
    rw [invPhaseZ_congr_mod hM₁_pos hmodM1.symm, invPhaseZ_congr_mod hM₂_pos hmodM2.symm]
    calc _ = (invPhaseZ (M₀ * v₁') ((φ r₀ : ℕ) : ℤ) t₁ *
                starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((φ r₀ : ℕ) : ℤ) t₂)) *
              (crossCuspExp
                  (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
                crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ))) := by ring
      _ = (invPhaseZ (M₀ * v₁') ((φ r₀ : ℕ) : ℤ) t₁ *
            starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((φ r₀ : ℕ) : ℤ) t₂)) *
          (crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
            crossCuspExp (((m₀ * ((φ r₀ : ℕ) : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ))) := by rw [hphase_shift r₀]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  congr 1
  have hbij_range :
      (∑ r₀ ∈ Finset.range Q_mod,
        invPhaseZ (M₀ * v₁') ((φ r₀ : ℕ) : ℤ) t₁ *
          starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((φ r₀ : ℕ) : ℤ) t₂) *
          crossCuspExp (((m₀ * ((φ r₀ : ℕ) : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ))) =
      ∑ x ∈ Finset.range Q_mod,
        invPhaseZ (M₀ * v₁') (x : ℤ) t₁ *
          starRingEnd ℂ (invPhaseZ (M₀ * v₂') (x : ℤ) t₂) *
          crossCuspExp (((m₀ * (x : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ)) :=
    Finset.sum_bij (fun r₀ _ => φ r₀) hφ_mem
      (fun a ha b hb hab => by rw [← hψφ a ha, ← hψφ b hb, hab])
      (fun x hx => ⟨ψ x, hψ_mem x hx, hφψ x hx⟩)
      (fun _ _ => rfl)
  rw [hbij_range, kloostermanSumSafe_eq, kloostermanSum]
  have hrew_x : ∀ x ∈ Finset.range Q_mod,
      invPhaseZ (M₀ * v₁') (x : ℤ) t₁ *
        starRingEnd ℂ (invPhaseZ (M₀ * v₂') (x : ℤ) t₂) *
        crossCuspExp (((m₀ * (x : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ)) =
      if hcop : x.Coprime Q_mod then
        ZMod.stdAddChar
          ((m₀ : ZMod Q_mod) * (ZMod.unitOfCoprime x hcop : ZMod Q_mod) +
            ((t₁ * (v₂' : ℤ) - t₂ * (v₁' : ℤ) : ℤ) : ZMod Q_mod) *
              (↑(ZMod.unitOfCoprime x hcop)⁻¹ : ZMod Q_mod))
      else 0 := fun x _ => by
    rw [invPhaseZ_mul_conj_eq_stdAddChar hM₀_pos hv₁' hv₂' hcop_v x t₁ t₂]
    by_cases hcop : x.Coprime Q_mod
    · rw [dite_eq_left hcop, dite_eq_left hcop, ← stdAddChar_intCast_eq_e Q_mod (m₀ * (x : ℤ)),
        ← AddChar.map_add_eq_mul]
      congr 1
      have hmx : ((m₀ * (x : ℤ) : ℤ) : ZMod Q_mod) =
          (m₀ : ZMod Q_mod) * (ZMod.unitOfCoprime x hcop : ZMod Q_mod) := by
        push_cast; rfl
      rw [hmx, add_comm]
    · rw [dite_eq_right hcop, dite_eq_right hcop, zero_mul]
  have hfilt :
      (∑ x ∈ Finset.range Q_mod,
        if hcop : x.Coprime Q_mod then
          ZMod.stdAddChar
            ((m₀ : ZMod Q_mod) * (ZMod.unitOfCoprime x hcop : ZMod Q_mod) +
              ((t₁ * (v₂' : ℤ) - t₂ * (v₁' : ℤ) : ℤ) : ZMod Q_mod) *
                (↑(ZMod.unitOfCoprime x hcop)⁻¹ : ZMod Q_mod))
        else 0) =
      ∑ x ∈ (Finset.range Q_mod).filter (fun x => x.Coprime Q_mod),
        if hcop : x.Coprime Q_mod then
          ZMod.stdAddChar
            ((m₀ : ZMod Q_mod) * (ZMod.unitOfCoprime x hcop : ZMod Q_mod) +
              ((t₁ * (v₂' : ℤ) - t₂ * (v₁' : ℤ) : ℤ) : ZMod Q_mod) *
                (↑(ZMod.unitOfCoprime x hcop)⁻¹ : ZMod Q_mod))
        else 0 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot =>
      dite_eq_right fun hc => hnot (Finset.mem_filter.mpr ⟨hx, hc⟩)).symm
  rw [Finset.sum_congr rfl hrew_x, hfilt]
  have hclean :
      (∑ x ∈ (Finset.range Q_mod).filter (fun x => x.Coprime Q_mod),
        if hcop : x.Coprime Q_mod then
          ZMod.stdAddChar
            ((m₀ : ZMod Q_mod) * (ZMod.unitOfCoprime x hcop : ZMod Q_mod) +
              ((t₁ * (v₂' : ℤ) - t₂ * (v₁' : ℤ) : ℤ) : ZMod Q_mod) *
                (↑(ZMod.unitOfCoprime x hcop)⁻¹ : ZMod Q_mod))
        else 0) =
      ∑ u : (ZMod Q_mod)ˣ,
        ZMod.stdAddChar
          ((m₀ : ZMod Q_mod) * (u : ZMod Q_mod) +
            ((t₁ * (v₂' : ℤ) - t₂ * (v₁' : ℤ) : ℤ) : ZMod Q_mod) * (↑u⁻¹ : ZMod Q_mod)) := by
    refine Finset.sum_bij
      (fun x hx => ZMod.unitOfCoprime x (Finset.mem_filter.mp hx).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hval : ((x₁ : ZMod Q_mod)).val = ((x₂ : ZMod Q_mod)).val := by
        have := congrArg (fun u : (ZMod Q_mod)ˣ => (u : ZMod Q_mod)) hEq
        exact congrArg ZMod.val this
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1)] at hval
      exact hval
    · intro u _
      set x := (u : ZMod Q_mod).val
      have hx_lt : x < Q_mod := ZMod.val_lt (u : ZMod Q_mod)
      have hx_cop : x.Coprime Q_mod :=
        (ZMod.isUnit_iff_coprime x Q_mod).mp ⟨u, by dsimp only [x]; exact (ZMod.natCast_zmod_val (u : ZMod Q_mod)).symm⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, hx_cop⟩, ?_⟩
      ext; dsimp only [ZMod.unitOfCoprime, x]; exact ZMod.natCast_zmod_val _
    · intro x hx
      rw [dite_eq_left (Finset.mem_filter.mp hx).2]
  exact hclean

/-! ### 2. Exact `k₂'`-Poisson summation on `stage2Off2` -/

set_option maxHeartbeats 1200000 in
private theorem stage2Off2_inner_k2_poisson
    {s_r : ℤ} {r_eff g_k r' u₁ g_kv v₁ v₂ v_0 : ℕ} {a' s_h : ℤ} {K_j : ℝ}
    (hs_r : s_r = 1 ∨ s_r = -1)
    (hr_eff : 1 ≤ r_eff) (hg_k : 1 ≤ g_k) (hgr : g_k * r' = r_eff)
    (hu₁ : 1 ≤ u₁) (hg_kv : 1 ≤ g_kv) (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂)
    (hcop_v1r : v₁.Coprime r_eff) (hv0_cop : v_0.Coprime r_eff)
    (hmod1 : v₁ % r_eff = v_0) (hmod2 : v₂ % r_eff = v_0)
    (hK : 0 < K_j) :
    let : NeZero r_eff := ⟨by omega⟩
    let g_vv := v₁.gcd v₂
    let v₁' := v₁ / g_vv
    let v₂' := v₂ / g_vv
    let Q_mod := g_k * g_kv * g_vv * v₁' * v₂' * u₁
    let b_shift : ℤ :=
      -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
    ∀ (h₁ h₂ : ℕ),
      (∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
        (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
          if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
              ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
            invPhaseZ (g_k * u₁ * g_kv * v₁)
                (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                (-s_h * a' * (h₁ : ℤ)) *
              starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                (-s_h * a' * (h₂ : ℤ)))
          else 0) =
      (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
        ∑' m₀ : ℤ,
          𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
            crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
            kloostermanSumSafe Q_mod m₀
              (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ))) := by
  intro _ g_vv v₁' v₂' Q_mod b_shift h₁ h₂
  have hr'_pos : 1 ≤ r' := by
    by_contra h0; push Not at h0
    have : r' = 0 := by omega
    rw [this, mul_zero] at hgr; omega
  have hg_vv_pos : 1 ≤ g_vv := Nat.gcd_pos_of_pos_left v₂ hv₁
  have hv₁_eq : g_vv * v₁' = v₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left v₁ v₂)
  have hv₂_eq : g_vv * v₂' = v₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ v₂)
  have hv₁'_pos : 1 ≤ v₁' := Nat.div_pos (Nat.le_of_dvd hv₁ (Nat.gcd_dvd_left v₁ v₂)) hg_vv_pos
  have hv₂'_pos : 1 ≤ v₂' := Nat.div_pos (Nat.le_of_dvd hv₂ (Nat.gcd_dvd_right v₁ v₂)) hg_vv_pos
  have hcop_v : v₁'.Coprime v₂' := Nat.coprime_div_gcd_div_gcd hg_vv_pos
  set M₀ : ℕ := g_k * u₁ * g_kv * g_vv
  have hQ_eq : Q_mod = M₀ * v₁' * v₂' := by dsimp only [Q_mod, M₀]; ring
  have hM₁_eq : g_k * u₁ * g_kv * v₁ = M₀ * v₁' := by dsimp only [M₀]; rw [← hv₁_eq]; ring
  have hM₂_eq : g_k * u₁ * g_kv * v₂ = M₀ * v₂' := by dsimp only [M₀]; rw [← hv₂_eq]; ring
  have hQ_pos : 1 ≤ Q_mod := by
    rw [hQ_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_k hu₁) hg_kv) hg_vv_pos) hv₁'_pos) hv₂'_pos
  have hrQ_pos : 1 ≤ r' * Q_mod := Nat.mul_pos hr'_pos hQ_pos
  have hsr_sq : s_r * s_r = 1 := by rcases hs_r with rfl | rfl <;> norm_num
  -- Step 1: extend `Icc 1 ⌊3 * K_j⌋₊` to `Icc 1 ⌈3 * K_j⌉₊` (`dispPhi = 0` beyond `5/2 * K_j`).
  have hfl_le_ceil : ⌊3 * K_j⌋₊ ≤ ⌈3 * K_j⌉₊ :=
    Nat.floor_le_ceil (3 * K_j)
  have hextend :
      (∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
        (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
          if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
              ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
            invPhaseZ (g_k * u₁ * g_kv * v₁)
                (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                (-s_h * a' * (h₁ : ℤ)) *
              starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                (-s_h * a' * (h₂ : ℤ)))
          else 0) =
      ∑ k₂' ∈ Finset.Icc 1 ⌈3 * K_j⌉₊,
        (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
          if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
            invPhaseZ (M₀ * v₁')
                (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                (-s_h * a' * (h₁ : ℤ)) *
              starRingEnd ℂ (invPhaseZ (M₀ * v₂')
                (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                (-s_h * a' * (h₂ : ℤ)))
          else 0 := by
    have hdvd_v12 : (r' : ℤ) ∣ (v₂ : ℤ) - (v₁ : ℤ) := by
      have hre : (r_eff : ℤ) ∣ (v₂ : ℤ) - (v₁ : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [← ZMod.natCast_mod v₂ r_eff, ← ZMod.natCast_mod v₁ r_eff, hmod2, hmod1, sub_self]
      have hgrZ : (r_eff : ℤ) = (r' : ℤ) * (g_k : ℤ) := by exact_mod_cast (mul_comm g_k r' ▸ hgr.symm)
      exact dvd_trans ⟨(g_k : ℤ), hgrZ⟩ hre
    have hiff_r' : ∀ k₂' : ℕ,
        (((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
          ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ))) ↔
        ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) := fun k₂' => by
      constructor
      · exact fun h => h.1
      · intro h1
        refine ⟨h1, ?_⟩
        have hd2 : (r' : ℤ) ∣ ((u₁ * g_kv : ℕ) : ℤ) * ((v₂ : ℤ) - (v₁ : ℤ)) := dvd_mul_of_dvd_right hdvd_v12 _
        have hadd := dvd_add h1 hd2
        rwa [show (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) + ((u₁ * g_kv : ℕ) : ℤ) * ((v₂ : ℤ) - (v₁ : ℤ)) =
            ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ) by push_cast; ring] at hadd
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le_ceil) fun k₂' hk₂' hnot => ?_).trans
      (Finset.sum_congr rfl fun k₂' _ => by
        by_cases h1 : (r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)
        · rw [ite_eq_left ((hiff_r' k₂').mpr h1), ite_eq_left h1, hM₁_eq, hM₂_eq]
        · rw [ite_eq_right (mt (hiff_r' k₂').mp h1), ite_eq_right h1])
    have hk_gt : ⌊3 * K_j⌋₊ < k₂' := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have := (Finset.mem_Icc.mp hk₂').1; omega
    have hk_real : 3 * K_j < (k₂' : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hk_gt)
    have hgt52 : (5 / 2 : ℝ) < (k₂' : ℝ) / K_j := (lt_div_iff₀ hK).mpr (by linarith)
    rw [dispPhi_eq_zero_of_not_mem (fun hm => not_lt_of_ge hm.2 hgt52), Complex.ofReal_zero, zero_mul]
  rw [hextend]
  -- Step 2: partition `k₂'` by residue `r₀ ∈ range Q_mod` of `q₁(k₂') mod Q_mod`.
  set delta_q : ℤ :=
    s_r * ((u₁ * g_kv : ℕ) : ℤ) * (((g_vv * v₂' : ℕ) : ℤ) - ((g_vv * v₁' : ℕ) : ℤ)) / (r' : ℤ)
  have hdvd_vdiff : (r' : ℤ) ∣ s_r * ((u₁ * g_kv : ℕ) : ℤ) * (((g_vv * v₂' : ℕ) : ℤ) - ((g_vv * v₁' : ℕ) : ℤ)) := by
    have hre : (r_eff : ℤ) ∣ ((g_vv * v₂' : ℕ) : ℤ) - ((g_vv * v₁' : ℕ) : ℤ) := by
      rw [hv₁_eq, hv₂_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [← ZMod.natCast_mod v₂ r_eff, ← ZMod.natCast_mod v₁ r_eff, hmod2, hmod1, sub_self]
    have hgrZ : (r_eff : ℤ) = (r' : ℤ) * (g_k : ℤ) := by exact_mod_cast (mul_comm g_k r' ▸ hgr.symm)
    exact dvd_mul_of_dvd_right (dvd_trans ⟨(g_k : ℤ), hgrZ⟩ hre) _
  let b_res (r₀ : ℕ) : ℤ := ((u₁ * g_kv * v₁ : ℕ) : ℤ) - s_r * (r' : ℤ) * (r₀ : ℤ)
  have hpart :
      (∑ k₂' ∈ Finset.Icc 1 ⌈3 * K_j⌉₊,
        (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
          if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
            invPhaseZ (M₀ * v₁')
                (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                (-s_h * a' * (h₁ : ℤ)) *
              starRingEnd ℂ (invPhaseZ (M₀ * v₂')
                (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                (-s_h * a' * (h₂ : ℤ)))
          else 0) =
      ∑ r₀ ∈ Finset.range Q_mod,
        (invPhaseZ (M₀ * v₁') (r₀ : ℤ) (-s_h * a' * (h₁ : ℤ)) *
          starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) (-s_h * a' * (h₂ : ℤ)))) *
        ∑ k₂' ∈ (Finset.Icc 1 ⌈3 * K_j⌉₊).filter (fun k₂' : ℕ => (k₂' : ℤ) ≡ b_res r₀ [ZMOD ((r' * Q_mod : ℕ) : ℤ)]),
          (dispPhiS ((k₂' : ℝ) / K_j) : ℂ) := by
    have hsplit_r0 : ∀ k₂' : ℕ,
        (if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
          invPhaseZ (M₀ * v₁')
              (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
              (-s_h * a' * (h₁ : ℤ)) *
            starRingEnd ℂ (invPhaseZ (M₀ * v₂')
              (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
              (-s_h * a' * (h₂ : ℤ)))
        else 0) =
        ∑ r₀ ∈ Finset.range Q_mod,
          if (k₂' : ℤ) ≡ b_res r₀ [ZMOD ((r' * Q_mod : ℕ) : ℤ)] then
            invPhaseZ (M₀ * v₁') (r₀ : ℤ) (-s_h * a' * (h₁ : ℤ)) *
              starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) (-s_h * a' * (h₂ : ℤ)))
          else 0 := by
      intro k₂'
      have hmod_iff : ∀ r₀ : ℕ,
          ((k₂' : ℤ) ≡ b_res r₀ [ZMOD ((r' * Q_mod : ℕ) : ℤ)]) ↔
            (((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
              (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)) ≡ (r₀ : ℤ) [ZMOD (Q_mod : ℤ)]) := by
        intro r₀
        constructor
        · intro hmod
          obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod.symm
          have hsub : ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ) =
              (r' : ℤ) * (s_r * (r₀ : ℤ) - (Q_mod : ℤ) * c) := by
            dsimp only [b_res] at hc; rw [Nat.cast_mul r' Q_mod] at hc; linear_combination -hc
          have hd1 : (r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ) := ⟨_, hsub⟩
          refine ⟨hd1, ?_⟩
          have hq1 : s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ) =
              (r₀ : ℤ) - s_r * (Q_mod : ℤ) * c := by
            rw [hsub]
            have hnum : s_r * ((r' : ℤ) * (s_r * (r₀ : ℤ) - (Q_mod : ℤ) * c)) =
                ((r₀ : ℤ) - s_r * (Q_mod : ℤ) * c) * (r' : ℤ) := by
              linear_combination (r₀ : ℤ) * (r' : ℤ) * hsr_sq
            rw [hnum, Int.mul_ediv_cancel _ (by omega : (r' : ℤ) ≠ 0)]
          rw [hq1, Int.modEq_iff_dvd]
          exact ⟨s_r * c, by ring⟩
        · rintro ⟨hd1, hq_mod⟩
          obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hq_mod.symm
          have hq1_mul : (r' : ℤ) * (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)) =
              s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) :=
            Int.mul_ediv_cancel' (dvd_mul_of_dvd_right hd1 s_r)
          rw [Int.modEq_iff_dvd]
          refine ⟨s_r * c, ?_⟩
          dsimp only [b_res]; rw [Nat.cast_mul r' Q_mod]
          have hsr_mul : s_r * (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ))) =
              ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ) := by linear_combination (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) * hsr_sq
          linear_combination s_r * (r' : ℤ) * hc - s_r * hq1_mul - hsr_mul
      by_cases hd1 : (r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)
      · rw [ite_eq_left hd1]
        set q₁ : ℤ := s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)
        set rStar : ℕ := (q₁ % (Q_mod : ℤ)).toNat
        have hr_mem : rStar ∈ Finset.range Q_mod := Finset.mem_range.mpr (by
          have h1 := Int.emod_nonneg q₁ (by omega : (Q_mod : ℤ) ≠ 0)
          have h2 := Int.emod_lt_of_pos q₁ (by omega : (0 : ℤ) < (Q_mod : ℤ))
          dsimp only [rStar]; omega)
        have hr_cast : (rStar : ℤ) = q₁ % (Q_mod : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have hr_mod : q₁ ≡ (rStar : ℤ) [ZMOD (Q_mod : ℤ)] := by
          rw [hr_cast]; exact (Int.mod_modEq q₁ (Q_mod : ℤ)).symm
        rw [Finset.sum_eq_single rStar]
        · rw [ite_eq_left ((hmod_iff rStar).mpr ⟨hd1, hr_mod⟩)]
          have hq2_eq : s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ) = q₁ + delta_q := by
            dsimp only [q₁, delta_q]
            have hsum_num : s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) =
                s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) +
                s_r * ((u₁ * g_kv : ℕ) : ℤ) * (((g_vv * v₂' : ℕ) : ℤ) - ((g_vv * v₁' : ℕ) : ℤ)) := by
              rw [hv₁_eq, hv₂_eq]; push_cast; ring
            rw [hsum_num, Int.add_ediv_of_dvd_left (dvd_mul_of_dvd_right hd1 s_r)]
          rw [hq2_eq]
          have hM₁_pos : 1 ≤ M₀ * v₁' := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_k hu₁) hg_kv) hg_vv_pos) hv₁'_pos
          have hM₂_pos : 1 ≤ M₀ * v₂' := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_k hu₁) hg_kv) hg_vv_pos) hv₂'_pos
          have hm1 : (q₁ : ZMod (M₀ * v₁')) = ((rStar : ℤ) : ZMod (M₀ * v₁')) := by
            rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact dvd_trans (Int.ofNat_dvd.mpr ⟨v₂', hQ_eq⟩) (Int.modEq_iff_dvd.mp hr_mod.symm)
          have hm2 : ((q₁ + delta_q : ℤ) : ZMod (M₀ * v₂')) = (((rStar : ℤ) + delta_q : ℤ) : ZMod (M₀ * v₂')) := by
            rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hsub : (q₁ + delta_q) - ((rStar : ℤ) + delta_q) = q₁ - (rStar : ℤ) := by ring
            rw [hsub]
            exact dvd_trans (Int.ofNat_dvd.mpr ⟨v₁', by rw [hQ_eq]; ring⟩) (Int.modEq_iff_dvd.mp hr_mod.symm)
          rw [invPhaseZ_congr_mod hM₁_pos hm1, invPhaseZ_congr_mod hM₂_pos hm2]
        · intro r₀ hr₀ hne
          rw [ite_eq_right]
          intro hmod
          have hq0 : q₁ ≡ (r₀ : ℤ) [ZMOD (Q_mod : ℤ)] := ((hmod_iff r₀).mp hmod).2
          have heq_mod : (r₀ : ℤ) ≡ (rStar : ℤ) [ZMOD (Q_mod : ℤ)] := hq0.symm.trans hr_mod
          have hlt0 := Finset.mem_range.mp hr₀
          have hlts := Finset.mem_range.mp hr_mem
          obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp heq_mod
          have hc0 : c = 0 := by nlinarith
          rw [hc0, mul_zero] at hc
          exact hne (by omega)
        · intro hnot; exact absurd hr_mem hnot
      · rw [ite_eq_right hd1]
        symm
        refine Finset.sum_eq_zero fun r₀ _ => ?_
        rw [ite_eq_right (fun h => hd1 ((hmod_iff r₀).mp h).1)]
    simp_rw [hsplit_r0, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k₂' _ => ?_
    split_ifs <;> simp [dispPhiS_apply, mul_comm]
  rw [hpart]
  -- Step 3: apply `poisson_Icc_modEq` to each `r₀` and reindex `m = -s_r * m₀`.
  have hpois : ∀ r₀ ∈ Finset.range Q_mod,
      (∑ k₂' ∈ (Finset.Icc 1 ⌈3 * K_j⌉₊).filter (fun k₂' : ℕ => (k₂' : ℤ) ≡ b_res r₀ [ZMOD ((r' * Q_mod : ℕ) : ℤ)]),
        (dispPhiS ((k₂' : ℝ) / K_j) : ℂ)) =
      (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
        ∑' m₀ : ℤ,
          𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
            crossCuspExp
              (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
            crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ)) := by
    intro r₀ _
    rw [poisson_Icc_modEq dispPhiS (fun x hx => by rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero]) hK hrQ_pos le_rfl (b_res r₀)]
    refine congrArg ((((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) * ·) ?_
    let e : ℤ ≃ ℤ := {
      toFun := fun m₀ => -s_r * m₀
      invFun := fun m => -s_r * m
      left_inv := fun m₀ => by linear_combination m₀ * hsr_sq
      right_inv := fun m => by linear_combination m * hsr_sq
    }
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun m₀ => ?_
    have he : e m₀ = -s_r * m₀ := rfl
    rw [he]
    have hQposR : (0 : ℝ) < (Q_mod : ℝ) := by positivity
    have hr'posR : (0 : ℝ) < (r' : ℝ) := by positivity
    have harg1 : ((-s_r * m₀ : ℤ) : ℝ) * K_j / ((r' * Q_mod : ℕ) : ℝ) =
        ((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ) := by
      push_cast; field_simp [hr'posR.ne', hQposR.ne']
    have harg2 : ((b_res r₀ * (-s_r * m₀) : ℤ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ) =
        -((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ) +
          ((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ) := by
      dsimp only [b_res]; rw [hv₁_eq]
      have hsrR : (s_r : ℝ) * (s_r : ℝ) = 1 := by exact_mod_cast hsr_sq
      push_cast; field_simp [hr'posR.ne', hQposR.ne']
      linear_combination (r' : ℝ) * (r₀ : ℝ) * (m₀ : ℝ) * hsrR
    rw [harg1, harg2, crossCuspExp_add_eq, ← mul_assoc]
  rw [Finset.sum_congr rfl fun r₀ hr₀ => by rw [hpois r₀ hr₀]]
  -- Step 4: pull out `K_j / (r' * Q_mod)` and swap `∑ r₀` with `∑' m₀`, then apply `shifted_kloosterman_crt_eq`.
  have hsumm_base : Summable (fun m₀ : ℤ =>
      ‖𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ))‖) := by
    set L : ℝ := ((r' * Q_mod : ℕ) : ℝ) / K_j
    have hLpos : 0 < L := by positivity
    have h1 := (summable_schwartz_fourier_scaled dispPhiS hLpos).norm
    have hrew : (fun m : ℤ => ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ))‖) =
        fun m : ℤ => L * ‖((L⁻¹ : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) / L)‖ := by
      funext m
      have hQposR : (0 : ℝ) < (Q_mod : ℝ) := by positivity
      have hr'posR : (0 : ℝ) < (r' : ℝ) := by positivity
      have harg : (m : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ) = (m : ℝ) / L := by
        dsimp only [L]; push_cast; field_simp [hK.ne', hr'posR.ne', hQposR.ne']
      rw [harg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos),
        ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
    have h2 : Summable (fun m : ℤ => ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ))‖) := by
      rw [hrew]; exact h1.mul_left L
    let e : ℤ ≃ ℤ := {
      toFun := fun m₀ => -s_r * m₀
      invFun := fun m => -s_r * m
      left_inv := fun m₀ => by linear_combination m₀ * hsr_sq
      right_inv := fun m => by linear_combination m * hsr_sq
    }
    exact (e.summable_iff).mpr h2
  have hsumm_r0 : ∀ r₀ ∈ Finset.range Q_mod,
      Summable (fun m₀ : ℤ =>
        (invPhaseZ (M₀ * v₁') (r₀ : ℤ) (-s_h * a' * (h₁ : ℤ)) *
          starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) (-s_h * a' * (h₂ : ℤ)))) *
        (𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
          crossCuspExp
            (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
          crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ)))) := fun r₀ _ => by
    refine Summable.of_norm_bounded hsumm_base fun m₀ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
      crossCuspExp_norm, crossCuspExp_norm, mul_one, mul_one]
    have hph : ‖invPhaseZ (M₀ * v₁') (r₀ : ℤ) (-s_h * a' * (h₁ : ℤ))‖ *
        ‖invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) (-s_h * a' * (h₂ : ℤ))‖ ≤ 1 :=
      (mul_le_mul (invPhaseZ_norm_le_one _ _ _) (invPhaseZ_norm_le_one _ _ _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    exact (mul_le_mul_of_nonneg_right hph (norm_nonneg _)).trans_eq (one_mul _)
  have hpull_K :
      (∑ r₀ ∈ Finset.range Q_mod,
        (invPhaseZ (M₀ * v₁') (r₀ : ℤ) (-s_h * a' * (h₁ : ℤ)) *
          starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) (-s_h * a' * (h₂ : ℤ)))) *
        ((((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
          ∑' m₀ : ℤ,
            𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
              crossCuspExp
                (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
              crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ)))) =
      (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
        ∑' m₀ : ℤ,
          ∑ r₀ ∈ Finset.range Q_mod,
            (invPhaseZ (M₀ * v₁') (r₀ : ℤ) (-s_h * a' * (h₁ : ℤ)) *
              starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) (-s_h * a' * (h₂ : ℤ)))) *
            (𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
              crossCuspExp
                (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
              crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ))) := by
    have h1 : ∀ r₀ ∈ Finset.range Q_mod,
        (invPhaseZ (M₀ * v₁') (r₀ : ℤ) (-s_h * a' * (h₁ : ℤ)) *
          starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) (-s_h * a' * (h₂ : ℤ)))) *
        ((((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
          ∑' m₀ : ℤ,
            𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
              crossCuspExp
                (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
              crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ))) =
        (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
          ∑' m₀ : ℤ,
            (invPhaseZ (M₀ * v₁') (r₀ : ℤ) (-s_h * a' * (h₁ : ℤ)) *
              starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) (-s_h * a' * (h₂ : ℤ)))) *
            (𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
              crossCuspExp
                (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
              crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ))) := fun r₀ _ => by
      rw [← mul_assoc, mul_comm _ ((((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ)), mul_assoc, ← tsum_mul_left]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    exact (Summable.tsum_finsetSum hsumm_r0).symm
  rw [hpull_K]
  congr 1
  refine tsum_congr fun m₀ => ?_
  have hcrt := shifted_kloosterman_crt_eq (m₀ := m₀) (t₁ := -s_h * a' * (h₁ : ℤ)) (t₂ := -s_h * a' * (h₂ : ℤ))
    hs_r hr_eff hg_k hgr hu₁ hg_kv hg_vv_pos hv₁'_pos hv₂'_pos hcop_v
    (hv₁_eq.symm ▸ hcop_v1r) hv0_cop (hv₁_eq.symm ▸ hmod1) (hv₂_eq.symm ▸ hmod2)
  have hfactor :
      (∑ r₀ ∈ Finset.range Q_mod,
        (invPhaseZ (M₀ * v₁') (r₀ : ℤ) (-s_h * a' * (h₁ : ℤ)) *
          starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) (-s_h * a' * (h₂ : ℤ)))) *
        (𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
          crossCuspExp
            (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
          crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ)))) =
      𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
        (crossCuspExp
            (-((s_r * m₀ : ℤ) : ℝ) * ((u₁ * g_kv * (g_vv * v₁') : ℕ) : ℝ) / ((r' * Q_mod : ℕ) : ℝ)) *
          ∑ r₀ ∈ Finset.range Q_mod,
            invPhaseZ (M₀ * v₁') (r₀ : ℤ) (-s_h * a' * (h₁ : ℤ)) *
            starRingEnd ℂ (invPhaseZ (M₀ * v₂') ((r₀ : ℤ) + delta_q) (-s_h * a' * (h₂ : ℤ))) *
            crossCuspExp (((m₀ * (r₀ : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r₀ _ => by ring
  rw [hfactor]
  have hQ_eq' : M₀ * v₁' * v₂' = Q_mod := hQ_eq.symm
  have harg_k : (-s_h * a' * (h₁ : ℤ)) * (v₂' : ℤ) - (-s_h * a' * (h₂ : ℤ)) * (v₁' : ℤ) =
      -s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)) := by ring
  dsimp only at hcrt
  rw [hQ_eq', harg_k] at hcrt
  rw [hcrt, ← mul_assoc]

set_option maxHeartbeats 600000 in
/-- Exact `k₂'`-Poisson summation identity for `stage2Off2`. -/
theorem stage2Off2_poisson_kloosterman
    {s_r : ℤ} {r_eff g_k r' g_kv v_0 : ℕ} {a' s_h : ℤ}
    {B ξ U_eff K_j : ℝ} {V₁set : Finset ℕ} {c_V : ℕ → ℂ}
    (hs_r : s_r = 1 ∨ s_r = -1)
    (hr_eff : 1 ≤ r_eff) (hg_k : 1 ≤ g_k) (hgr : g_k * r' = r_eff)
    (hg_kv : 1 ≤ g_kv) (hv0_cop : v_0.Coprime r_eff) (hK : 0 < K_j)
    (hV₁ : ∀ v ∈ V₁set, 1 ≤ v ∧ v.Coprime r_eff ∧ v % r_eff = v_0) :
    let : NeZero r_eff := ⟨by omega⟩
    stage2Off2 s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V =
      ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
        let g_vv := v₁.gcd v₂
        let v₁' := v₁ / g_vv
        let v₂' := v₂ / g_vv
        let b_shift : ℤ :=
          -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
        (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ ≠ h₂ * v₁ then
            (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
            ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
              let Q_mod := g_k * g_kv * g_vv * v₁' * v₂' * u₁
              (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
                (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
                ∑' m₀ : ℤ,
                  𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                    kloostermanSumSafe Q_mod m₀
                      (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)))
          else 0 := by
  intro _
  unfold stage2Off2
  -- Swap `(u₁, k₂')` inside `(v₁, v₂, h₁, h₂)` and apply `stage2Off2_inner_k2_poisson`.
  have hswap :
      (∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
        (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
          ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
            (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
              ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if h₁ * v₂ ≠ h₂ * v₁ ∧
                      ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
                      ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
                    (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
                      (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                      (invPhaseZ (g_k * u₁ * g_kv * v₁)
                          (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                          (-s_h * a' * (h₁ : ℤ)) *
                        starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                          (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                          (-s_h * a' * (h₂ : ℤ))))
                  else 0) =
      ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
        (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ ≠ h₂ * v₁ then
            (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
            ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
              (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
                ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
                  (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
                    if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
                        ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
                      invPhaseZ (g_k * u₁ * g_kv * v₁)
                          (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                          (-s_h * a' * (h₁ : ℤ)) *
                        starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                          (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                          (-s_h * a' * (h₂ : ℤ)))
                    else 0
          else 0 := by
    let F (u₁ k₂' v₁ v₂ h₁ h₂ : ℕ) : ℂ :=
      (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
        if h₁ * v₂ ≠ h₂ * v₁ ∧
            ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
            ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
          (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
            (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
            (invPhaseZ (g_k * u₁ * g_kv * v₁)
                (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                (-s_h * a' * (h₁ : ℤ)) *
              starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                (-s_h * a' * (h₂ : ℤ))))
        else 0
    have hL :
        (∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
          (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
            ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
              (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
                ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if h₁ * v₂ ≠ h₂ * v₁ ∧
                        ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
                        ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
                      (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
                        (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                        (invPhaseZ (g_k * u₁ * g_kv * v₁)
                            (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                            (-s_h * a' * (h₁ : ℤ)) *
                          starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                            (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                            (-s_h * a' * (h₂ : ℤ))))
                    else 0) =
        ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊, ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
          ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            F u₁ k₂' v₁ v₂ h₁ h₂ := by
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂' _ => ?_
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
    have hR :
        (∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
          (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₁ * v₂ ≠ h₂ * v₁ then
              (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
              ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
                  ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
                    (dispPhi ((k₂' : ℝ) / K_j) : ℂ) *
                      if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
                          ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) then
                        invPhaseZ (g_k * u₁ * g_kv * v₁)
                            (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                            (-s_h * a' * (h₁ : ℤ)) *
                          starRingEnd ℂ (invPhaseZ (g_k * u₁ * g_kv * v₂)
                            (s_r * (((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
                            (-s_h * a' * (h₂ : ℤ)))
                      else 0
            else 0) =
        ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊, ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
            F u₁ k₂' v₁ v₂ h₁ h₂ := by
      refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => ?_
      by_cases hne : h₁ * v₂ ≠ h₂ * v₁
      · rw [ite_eq_left hne, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂' _ => ?_
        dsimp only [F]
        by_cases h1 : ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
            ((r' : ℤ) ∣ ((u₁ * g_kv * v₂ : ℕ) : ℤ) - (k₂' : ℤ))
        · rw [ite_eq_left h1, ite_eq_left ⟨hne, h1⟩]; ring
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]; ring
      · rw [ite_eq_right hne, mul_zero]
        symm
        refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun k₂' _ => ?_
        dsimp only [F]; rw [ite_eq_right (fun h => hne h.1), mul_zero]
    rw [hL, hR]
    -- Push `k₂'` past `(v₁, v₂, h₁, h₂)`, then push `u₁` past `(v₁, v₂, h₁, h₂)`.
    have hpush : ∀ {ι : Type} (S : Finset ι) (G : ι → ℕ → ℕ → ℕ → ℕ → ℂ),
        (∑ i ∈ S, ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          G i v₁ v₂ h₁ h₂) =
        ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          ∑ i ∈ S, G i v₁ v₂ h₁ h₂ := fun S G => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
    calc (∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊, ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊,
            ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              F u₁ k₂' v₁ v₂ h₁ h₂)
        = ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
            ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊, F u₁ k₂' v₁ v₂ h₁ h₂ :=
          Finset.sum_congr rfl fun u₁ _ => hpush (Finset.Icc 1 ⌊3 * K_j⌋₊) (F u₁)
      _ = _ := hpush (Finset.Icc 1 ⌊3 * U_eff⌋₊) (fun u₁ v₁ v₂ h₁ h₂ => ∑ k₂' ∈ Finset.Icc 1 ⌊3 * K_j⌋₊, F u₁ k₂' v₁ v₂ h₁ h₂)
  rw [hswap]
  refine Finset.sum_congr rfl fun v₁ hv₁ => Finset.sum_congr rfl fun v₂ hv₂ => ?_
  have hp1 := hV₁ v₁ hv₁
  have hp2 := hV₁ v₂ hv₂
  congr 1
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  split_ifs with hne
  · congr 1
    refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
    have hu1_pos : 1 ≤ u₁ := (Finset.mem_Icc.mp hu₁).1
    rw [stage2Off2_inner_k2_poisson hs_r hr_eff hg_k hgr hu1_pos hg_kv hp1.1 hp2.1 hp1.2.1 hv0_cop
      hp1.2.2 hp2.2.2 hK h₁ h₂, ← mul_assoc]
  · rfl

/-! ### 3. Zero-mode, smooth main-mode, and Fourier-tail split of `stage2Off2` -/

/-- The `m₀ = 0` Ramanujan contribution to `stage2Off2`. -/
def stage2Off2Zero (r' g_k g_kv : ℕ) (a' s_h : ℤ)
    (B ξ U_eff K_j : ℝ) (V₁set : Finset ℕ) (c_V : ℕ → ℂ) : ℂ :=
  ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
    let g_vv := v₁.gcd v₂
    let v₁' := v₁ / g_vv
    let v₂' := v₂ / g_vv
    (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
      if h₁ * v₂ ≠ h₂ * v₁ then
        (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
        ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
          let Q_mod := g_k * g_kv * g_vv * v₁' * v₂' * u₁
          (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
            (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
            (𝓕 (dispPhiS : ℝ → ℂ) 0 *
              kloostermanSumSafe Q_mod 0
                (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ))))
      else 0

/-- The smoothly truncated `1 ≤ |m₀| ≤ 2^(J_M + 1)` Kloosterman contribution to `stage2Off2`. -/
def stage2Off2Main (J_M : ℕ) (s_r : ℤ) (r_eff g_k r' g_kv v_0 : ℕ) (hv0_cop : v_0.Coprime r_eff)
    (hr_eff : 1 ≤ r_eff) (a' s_h : ℤ) (B ξ U_eff K_j : ℝ) (V₁set : Finset ℕ) (c_V : ℕ → ℂ) : ℂ :=
  let : NeZero r_eff := ⟨by omega⟩
  ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
    let g_vv := v₁.gcd v₂
    let v₁' := v₁ / g_vv
    let v₂' := v₂ / g_vv
    let b_shift : ℤ :=
      -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
    (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
      if h₁ * v₂ ≠ h₂ * v₁ then
        (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
        ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
          let Q_mod := g_k * g_kv * g_vv * v₁' * v₂' * u₁
          (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
            (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
            ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
              (smoothFreqCut J_M m₀ : ℂ) *
                𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                kloostermanSumSafe Q_mod m₀
                  (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)))
      else 0

/-- The high-frequency `|m₀| > 2^J_M` tail of `stage2Off2`. -/
def stage2Off2Tail (J_M : ℕ) (s_r : ℤ) (r_eff g_k r' g_kv v_0 : ℕ) (hv0_cop : v_0.Coprime r_eff)
    (hr_eff : 1 ≤ r_eff) (a' s_h : ℤ) (B ξ U_eff K_j : ℝ) (V₁set : Finset ℕ) (c_V : ℕ → ℂ) : ℂ :=
  let : NeZero r_eff := ⟨by omega⟩
  ∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set,
    let g_vv := v₁.gcd v₂
    let v₁' := v₁ / g_vv
    let v₂' := v₂ / g_vv
    let b_shift : ℤ :=
      -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
    (c_V v₁ * starRingEnd ℂ (c_V v₂)) *
    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
      if h₁ * v₂ ≠ h₂ * v₁ then
        (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
        ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
          let Q_mod := g_k * g_kv * g_vv * v₁' * v₂' * u₁
          (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
            (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
            ((∑' m₀ : ℤ,
                𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                  crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                  kloostermanSumSafe Q_mod m₀
                    (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)))) -
              (𝓕 (dispPhiS : ℝ → ℂ) 0 *
                kloostermanSumSafe Q_mod 0
                  (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)))) -
              ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                (smoothFreqCut J_M m₀ : ℂ) *
                  𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                  crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                  kloostermanSumSafe Q_mod m₀
                    (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ))))
      else 0

theorem stage2Off2_eq_zero_add_main_add_tail
    (J_M : ℕ) {s_r : ℤ} {r_eff g_k r' g_kv v_0 : ℕ} {a' s_h : ℤ}
    {B ξ U_eff K_j : ℝ} {V₁set : Finset ℕ} {c_V : ℕ → ℂ}
    (hs_r : s_r = 1 ∨ s_r = -1)
    (hr_eff : 1 ≤ r_eff) (hg_k : 1 ≤ g_k) (hgr : g_k * r' = r_eff)
    (hg_kv : 1 ≤ g_kv) (hv0_cop : v_0.Coprime r_eff) (hK : 0 < K_j)
    (hV₁ : ∀ v ∈ V₁set, 1 ≤ v ∧ v.Coprime r_eff ∧ v % r_eff = v_0) :
    stage2Off2 s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V =
      stage2Off2Zero r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V +
      stage2Off2Main J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff a' s_h B ξ U_eff K_j V₁set c_V +
      stage2Off2Tail J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff a' s_h B ξ U_eff K_j V₁set c_V := by
  rw [stage2Off2_poisson_kloosterman hs_r hr_eff hg_k hgr hg_kv hv0_cop hK hV₁]
  unfold stage2Off2Zero stage2Off2Main stage2Off2Tail
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
  rw [← mul_add, ← mul_add]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  split_ifs with hne
  · rw [← mul_add, ← mul_add]
    congr 1
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    ring
  · ring


end MaynardPascadi.Part2DispStage2B
end
