import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.Major.Base
import Conjectures.Goldbach.KcTargetThm16Interval.Major.Struct
import Conjectures.Goldbach.KcTargetThm16Interval.Major.Smooth
import Conjectures.Goldbach.KcTargetThm16Interval.Major.Layer

/- Major-arc estimate assembly for Prop 10.3(i) Step (3) (KcThm16.prop33_sharp).
Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Main (Karalis-Cleveland Zenodo v4):
no condition (c) on m * n < N, using Ranges103, CoeffsRough, the Fourier-separated majorC bound,
and the 4-to-1 fiber energy bound. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace KcThm16Maj

theorem AY_coprime {N k' Y q : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hq1 : 1 ≤ q) (hq : (q : ℝ) < Real.exp (lam 1)) :
    ∀ b ∈ KcThm16.AY N (k' + 1) lam Y, b.Coprime (q * N) := by
  intro b hb
  have hA := (mem_filter.mp hb).2
  have hdis := mark_disj (N := N) hpos hsep
  obtain ⟨f, hf, rfl⟩ := exists_of_inP (KcThm16.markSet N (k' + 1) lam) hdis hA
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  have hp := mem_filter.mp (hf i)
  obtain ⟨_, hpr, hnd, hlo, _⟩ := hp
  have hl := lam_ge_first hpos hsep ((i : ℕ) + 1) (by omega) (by omega)
  have hqp : (q : ℝ) < f i := hq.trans ((Real.exp_le_exp.mpr hl).trans_lt hlo)
  have hqp' : q < f i := by exact_mod_cast hqp
  rw [Nat.Prime.coprime_iff_not_dvd hpr]
  intro hd
  rcases (Nat.Prime.dvd_mul hpr).mp hd with h | h
  · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · exact hnd h

theorem AY_le {N k' Y : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hne : (KcThm16.AY N (k' + 1) lam Y).Nonempty) : Y ≤ N ^ (k' + 1) := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨hbI, hA⟩ := mem_filter.mp hb
  have h1 := (mem_Icc.mp hbI).1
  have h2 := prod_le_of_inP (KcThm16.markSet N (k' + 1) lam) (mark_disj hpos hsep) N
    (fun i p hp => mark_le i p hp) hA
  simpa using h1.trans h2

def BoxEst (C : ℝ) : Prop :=
    ∀ (H M N Y R K : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
      (W V E F δ : ℝ),
      0 < M → 0 < N → 0 < Y → 0 < K → 0 ≤ W → 0 ≤ V →
      0 ≤ E → 0 ≤ F → M * N ≤ H →
      A ⊆ Finset.Icc Y (4 * Y) → I ⊆ Finset.Ioc M (2 * M) →
      J ⊆ Finset.Ioc N (2 * N) →
      (∀ b ∈ A, ‖w b‖ ≤ 1) → (∀ m ∈ I, ‖u m‖ ≤ 1) →
      (∀ n ∈ J, ‖v n‖ ≤ V) → |δ| ≤ 2 * W / (Y : ℝ) →
      eng R A I J (fun _ _ _ => 1) ≤ F →
      (∀ a, cvx A a → ∀ i, cvx I i → ∀ j ⊆ J,
        eng R a i j (fun b m n => w b * u m * v n) ≤ E) →
      eng R A I J (fun b m n => w b * u m * v n * ee (δ * (↑(b * m * n) : ℝ) / H)) ≤
        C * ((K : ℝ)^6 * E + (W / K)^2 * V^2 * F)

theorem boxEst_exists : ∃ C : ℝ, 0 < C ∧ BoxEst C := box_phase

def MajEst (ψ : ℝ → ℝ) (Cψ : ℝ) : Prop :=
    ∀ (H Y : ℕ) (A I J : Finset ℕ) (η : ℝ → ℝ) (u v : ℕ → ℂ) (W E : ℝ),
      1 ≤ W → 0 < H → 0 < Y →
      (∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J, b * m * n ≤ 16 * Y * H) →
      0 ≤ E →
      (∀ k : ℤ, ∀ θ ∈ arcs W Y,
        eng H A I J (phaseShift H Y (etaW η Y) u v θ k) ≤ (1 + |(k : ℝ)|) ^ 2 * E) →
      ‖majorC (arcs W Y) H Y A I J η ψ u v‖ ≤ Cψ * (E * (16 * W ^ 3 / Y))

theorem majEst_exists (ψ : ℝ → ℝ)
    (hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : ∀ x, 5 ≤ |x| → ψ x = 0) :
    ∃ Cψ : ℝ, 0 < Cψ ∧ MajEst ψ Cψ :=
  majorC_bound_exists ψ hψ_diff hψ_supp

/-- The m-sum against an exceptional character, from condition M. -/
theorem U_part {N q Q M₁ a b : ℕ} [NeZero q] {A₀ A₁ Z : ℝ} {α u : ℕ → ℂ} {cL : ℂ}
    (hu : ∀ m, u m = cL⁻¹ * α m) (I : Finset ℕ) (hIsub : I ⊆ Ioc a b)
    (hα0 : ∀ m, m ∉ I → α m = 0) (hcop : ∀ m ∈ I, m.Coprime (q * N))
    (ha1 : M₁ ≤ a) (hb1 : b ≤ 2 * M₁) (hM : KcThm16.CondM N A₀ A₁ M₁ α)
    (hqW : (q : ℝ) ≤ Real.log N ^ A₀) (hL0 : 0 ≤ Real.log (N : ℝ))
    (hcZ : ‖cL⁻¹‖ * Real.log N ^ (-A₁) ≤ 1 / Z)
    (i' : Finset ℕ) (hi' : cvx I i') (χ : DirichletCharacter ℂ Q) (hχ : χ ∈ exc q N Q) :
    ‖ch Q i' u χ‖ ≤ M₁ / Z := by
  have hZ : 0 ≤ 1 / Z := (by positivity : 0 ≤ ‖cL⁻¹‖ * Real.log N ^ (-A₁)).trans hcZ
  obtain ⟨ξ, hξ⟩ := exc_char hχ
  rcases i'.eq_empty_or_nonempty with he | hne'
  · simp only [ch, he, sum_empty, norm_zero]
    have : (0 : ℝ) ≤ M₁ * (1 / Z) := by positivity
    simpa [div_eq_mul_inv] using this
  have hlo : i'.min' hne' ∈ I := hi'.1 (min'_mem _ _)
  have hhi : i'.max' hne' ∈ I := hi'.1 (max'_mem _ _)
  obtain ⟨hlo1, _⟩ := mem_Ioc.mp (hIsub hlo)
  obtain ⟨_, hhi2⟩ := mem_Ioc.mp (hIsub hhi)
  have hsub' : i' ⊆ Ioc (i'.min' hne' - 1) (i'.max' hne') := fun m hm =>
    mem_Ioc.mpr ⟨by have := i'.min'_le m hm; omega, i'.le_max' m hm⟩
  have hsum : ch Q i' u χ = cL⁻¹ * ∑ m ∈ Ioc (i'.min' hne' - 1) (i'.max' hne'),
      α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ))) := by
    unfold ch
    have e1 : (∑ m ∈ i', u m * χ (m : ZMod Q)) = ∑ m ∈ i', cL⁻¹ *
        (α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ)))) := by
      refine sum_congr rfl fun m hm => ?_
      rw [hξ m (hcop m (hi'.1 hm)), hu m]
      simp only [Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one]
      ring
    rw [e1, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_subset hsub' (fun m hm hm' => ?_)
    have h0 : α m = 0 := by
      by_contra hα
      have hmI : m ∈ I := by
        by_contra h
        exact hα (hα0 m h)
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hm
      exact hm' (hi'.2 _ (min'_mem _ _) _ (max'_mem _ _) m hmI (by omega) h2)
    simp [h0]
  rw [hsum, norm_mul]
  have hc := hM q ξ hqW 0 (by simpa using Real.rpow_nonneg hL0 A₁) (i'.min' hne' - 1)
    (i'.max' hne') (by omega) (by omega)
  calc ‖cL⁻¹‖ * ‖∑ m ∈ Ioc (i'.min' hne' - 1) (i'.max' hne'), α m * ξ (m : ZMod q) *
        ((m : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ)))‖ ≤ ‖cL⁻¹‖ * (M₁ * Real.log N ^ (-A₁)) :=
        mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ = M₁ * (‖cL⁻¹‖ * Real.log N ^ (-A₁)) := by ring
    _ ≤ M₁ * (1 / Z) := mul_le_mul_of_nonneg_left hcZ (by positivity)
    _ = M₁ / Z := by ring

/-- Arithmetic for the sum over A. -/
theorem L_arith {q W Y Cη K₂ L A₁ Z kk : ℝ} (hq : q ≤ W) (hq0 : 0 ≤ q) (hY : 1 ≤ Y)
    (hC : 0 ≤ Cη) (hW : 0 ≤ W) (hK₂ : 0 < K₂) (hLA : 0 ≤ L ^ (-A₁))
    (hlogY : Real.log (4 * Y) ≤ 2 + kk) (hlog4 : 0 ≤ Real.log (4 * Y))
    (hsmall : W * (5 * ((Cη + 16 * W) / K₂) + (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * (3 + kk)))) ≤
      1 / Z) :
    q * ((4 * Y + 1) * ((Cη + 16 * W) / K₂) +
      (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y))))) ≤ Y / Z := by
  have h0 : 0 ≤ (Cη + 16 * W) / K₂ := by positivity
  have t1 : (4 * Y + 1) * ((Cη + 16 * W) / K₂) ≤ Y * (5 * ((Cη + 16 * W) / K₂)) := by nlinarith
  have t2 : 3 * L ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y))) ≤
      Y * (3 * L ^ (-A₁) * (4 * (3 + kk))) := by
    have : 4 * Y * (1 + Real.log (4 * Y)) ≤ Y * (4 * (3 + kk)) := by nlinarith
    calc 3 * L ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y))) ≤
        3 * L ^ (-A₁) * (Y * (4 * (3 + kk))) := by gcongr
      _ = _ := by ring
  calc q * ((4 * Y + 1) * ((Cη + 16 * W) / K₂) +
        (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y)))))
      ≤ W * (Y * (5 * ((Cη + 16 * W) / K₂)) +
        (4 * K₂ + 1) * (Y * (3 * L ^ (-A₁) * (4 * (3 + kk))))) := by
        gcongr
    _ = Y * (W * (5 * ((Cη + 16 * W) / K₂) +
        (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * (3 + kk))))) := by ring
    _ ≤ Y * (1 / Z) := mul_le_mul_of_nonneg_left hsmall (by linarith)
    _ = Y / Z := by ring

theorem count_part {R M₁ M₂ Y : ℕ} {P : ℝ} (A I J : Finset ℕ) (hR : 0 < R) (hY : 1 ≤ Y)
    (hA4 : A ⊆ Icc Y (4 * Y)) (hAc : ∀ b ∈ A, b.Coprime R)
    (hprod : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂ ∧ m * n ≤ 4 * R)
    (hD : (∑ x ∈ Icc 1 (4 * M₁ * M₂), (x.divisors.card : ℝ) ^ 2) ≤ (4 * M₁ * M₂ : ℕ) * P ^ 3) :
    eng R A I J (fun _ _ _ => 1) ≤ 256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) := by
  refine (fiber_count_bound R (4 * M₁ * M₂) A I J hR hAc hprod).trans ?_
  have hAc' : (A.card : ℝ) ≤ 4 * Y := by
    have h := card_le_card hA4
    rw [Nat.card_Icc] at h
    have : A.card ≤ 4 * Y := by omega
    exact_mod_cast this
  have hP3 : 0 ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) * P ^ 3 :=
    (by positivity : (0 : ℝ) ≤ ∑ x ∈ Icc 1 (4 * M₁ * M₂), (x.divisors.card : ℝ) ^ 2).trans hD
  calc 4 * (A.card : ℝ) ^ 2 * ∑ x ∈ Icc 1 (4 * M₁ * M₂), (x.divisors.card : ℝ) ^ 2
      ≤ 4 * (4 * Y) ^ 2 * (((4 * M₁ * M₂ : ℕ) : ℝ) * P ^ 3) := by
        have h1 : 4 * (A.card : ℝ) ^ 2 ≤ 4 * (4 * Y) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAc' 2) (by norm_num)
        exact mul_le_mul h1 hD (by positivity) (by positivity)
    _ = 256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) := by push_cast; ring

set_option maxHeartbeats 1600000 in
theorem arc_energy {N k' M₁ M₂ a b Y K K₂ : ℕ} [NeZero N] {lam : ℕ → ℝ}
    {A₀ A₁ Cη Cb P Z W kk : ℝ} {A I J : Finset ℕ} {α u β : ℕ → ℂ} {cL : ℂ} {η : ℝ → ℝ}
    (hA : A = KcThm16.AY N (k' + 1) lam Y)
    (hBox : BoxEst Cb) (hCb : 0 < Cb)
    (hlip : ∀ x y, |η x - η y| ≤ Cη * |x - y|) (hη1 : ∀ x, |η x| ≤ 1)
    (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hP : KcThm16.HypP N A₀ A₁ (lam 1)) (hexp2 : Real.exp (2 * lam 1) ≤ N)
    (hM : KcThm16.CondM N A₀ A₁ M₁ α) (hu : ∀ m, u m = cL⁻¹ * α m)
    (hα0 : ∀ m, m ∉ I → α m = 0) (hIsub : I ⊆ Ioc a b) (ha1 : M₁ ≤ a) (hb1 : b ≤ 2 * M₁)
    (hIM : I ⊆ Ioc M₁ (2 * M₁)) (hJM : J ⊆ Ioc M₂ (2 * M₂))
    (hu1 : ∀ m, ‖u m‖ ≤ 1) (hvP : ∀ n, ‖β n‖ ≤ P)
    (hMN : M₁ * M₂ ≤ N)
    (hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hY : 1 ≤ Y) (hK : 0 < K) (hK₂ : 0 < K₂) (hM10 : 0 < M₁) (hM20 : 0 < M₂)
    (hL1 : 1 < Real.log N) (hW : W = Real.log N ^ A₀) (hW1 : 1 ≤ W) (hWP : W ≤ P) (hWN : W ≤ N)
    (hP100 : 100 ≤ P) (hP4 : 4 * Real.log N + 2 ≤ P) (hZ0 : 0 < Z)
    (hcZ : ‖cL⁻¹‖ * Real.log N ^ (-A₁) ≤ 1 / Z)
    (hIcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ m ∈ I, m.Coprime (q * N))
    (hAcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ b ∈ A, b.Coprime (q * N))
    (hlogY : Real.log (4 * Y) ≤ 2 + kk)
    (hLsmall : W * (5 * ((Cη + 16 * W) / K₂) +
        (4 * K₂ + 1) * (3 * Real.log N ^ (-A₁) * (4 * (3 + kk)))) ≤ 1 / Z)
    (k : ℤ) (θ : ℝ) (hθ : θ ∈ arcs W Y) :
    eng N A I J (phaseShift N Y (etaW η Y) u β θ k) ≤ (1 + |(k : ℝ)|) ^ 2 *
      ((Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) *
        (W * Cb * ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (W / K) ^ 2 * P ^ 2 * (256 * P ^ 3)))) := by
  obtain ⟨_, _, q, hq, j, _, _, hδ⟩ := hθ
  obtain ⟨hq1, hq2⟩ := mem_Icc.mp hq
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : 1 ≤ N := hN0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hY0 : 0 < Y := hY
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hP0 : 0 < P := by linarith
  have hqW : (q : ℝ) ≤ W := (Nat.cast_le.mpr hq2).trans (Nat.floor_le (by linarith))
  have hqW' : (q : ℝ) ≤ Real.log N ^ A₀ := hW ▸ hqW
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero (N * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  haveI : NeZero (q * N) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hR : 0 < q * N := Nat.mul_pos (by omega) hN0
  have hA4 : A ⊆ Icc Y (4 * Y) := by rw [hA]; exact filter_subset _ _
  set δ := θ - (j : ℝ) / q with hδdef
  let w' : ℕ → ℂ := fun b => etaW η Y b * ee (-θ * b)
  have hw' : ∀ b ∈ A, ‖w' b‖ ≤ 1 := by
    intro b _
    simp only [w', etaW]
    rw [norm_mul, ee_size, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hη1 _
  have hlogqN : Real.log ((q * N : ℕ) : ℝ) ≤ 2 * Real.log N := by
    have hqN : (q : ℝ) * N ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right (hqW.trans hWN) hNr.le
    have h1 : Real.log ((q * N : ℕ) : ℝ) ≤ Real.log ((N : ℝ) * N) := by
      apply Real.log_le_log (by positivity)
      push_cast; exact hqN
    rw [Real.log_mul hNr.ne' hNr.ne'] at h1
    linarith
  have hphi : ∀ Q : ℕ, 0 < Q → Q ∣ q * N → (Q : ℝ) ≤ Q.totient * P := by
    intro Q hQ0 hQ
    refine (totient_lower Q hQ0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : Real.log (Q : ℝ) ≤ Real.log ((q * N : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hQ0) (by exact_mod_cast Nat.le_of_dvd hR hQ)
    linarith
  have hsumd : (∑ d ∈ (q * N).divisors, (1 : ℝ) / d) ≤ P :=
    (sum_inv_divisors_le (q * N)).trans (by linarith)
  have hprod : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂ ∧ m * n ≤ 4 * (q * N) := by
    intro m hm n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.mp (hIM hm)
    obtain ⟨h3, h4⟩ := mem_Ioc.mp (hJM hn)
    have hmn4 : m * n ≤ 4 * M₁ * M₂ := by
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul h2 h4
        _ = 4 * M₁ * M₂ := by ring
    refine ⟨Nat.mul_pos (by omega) (by omega), hmn4, ?_⟩
    calc m * n ≤ 4 * (M₁ * M₂) := by simpa [mul_assoc] using hmn4
      _ ≤ 4 * N := Nat.mul_le_mul_left 4 hMN
      _ ≤ 4 * (q * N) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left N (by omega))
  have hcount := count_part (P := P) A I J hR hY hA4 (hAcop q hq1 hqW) hprod (hD _ le_rfl)
  have hEc : ∀ a', cvx A a' → ∀ i', cvx I i' → ∀ j' ⊆ J,
      eng (q * N) a' i' j' (fun b m n => w' b * u m * β n) ≤
        P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2 := by
    intro a' ha' i' hi' j' hj'
    have hUq : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ ∈ exc q N Q,
        ‖ch Q i' u χ‖ ≤ M₁ / Z := fun Q _ _ χ hχ =>
      U_part hu I hIsub hα0 (hIcop q hq1 hqW) ha1 hb1 hM hqW' hL0.le hcZ i' hi' χ hχ
    have hLq : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ, χ ∉ exc q N Q →
        ‖ch Q a' w' χ‖ ≤ Y / Z := by
      intro Q _ hQ χ hχ
      have hQ' : Q ∣ N * q := by rw [mul_comm]; exact hQ
      have ha'' : cvx (KcThm16.AY N (k' + 1) lam Y) a' := hA ▸ ha'
      have h := L_bound (k' := k') hN1 hpos hsep hP hq1 hqW' hexp2 hY
        (hA ▸ hAcop q hq1 hqW) hQ' χ hχ η Cη hlip hη1 K₂ hK₂ W δ (by linarith) hδ j θ
        (by rw [hδdef]; ring) a' ha''
      have he : ch Q a' w' χ = ∑ b ∈ a', ((η ((b : ℝ) / Y) : ℝ) : ℂ) * ee (-θ * b) *
          χ (b : ZMod Q) := rfl
      rw [he]
      refine h.trans (L_arith hqW (by positivity) hYr ?_ (by linarith)
        (by exact_mod_cast hK₂) (Real.rpow_nonneg hL0.le _) hlogY
        (Real.log_nonneg (by linarith)) hLsmall)
      have h' := hlip 1 0
      have h'' : 0 ≤ Cη * |(1 : ℝ) - 0| := (abs_nonneg _).trans h'
      simpa using h''
    exact cell_bound q N a' i' j' w' u β Y M₁ M₂ P Z hY hP100 hZ0 (ha'.1.trans hA4)
      (fun b hb => hw' b (ha'.1 hb)) (fun b hb => hAcop q hq1 hqW b (ha'.1 hb))
      (hi'.1.trans hIM) (fun m _ => hu1 m) (fun m hm => hIcop q hq1 hqW m (hi'.1 hm))
      (hj'.trans hJM) hvP hMN hD hphi hsumd (hqW.trans hWP) hUq hLq
  set W' : ℝ := W * (1 + |(k : ℝ)|) with hW'def
  set δ' : ℝ := δ + (k : ℝ) / (40 * (Y : ℝ)) with hδ'def
  have hW'0 : 0 ≤ W' := by rw [hW'def]; positivity
  have hδ' : |δ'| ≤ 2 * W' / (Y : ℝ) := by
    rw [hδ'def, hW'def]
    have h1 : |δ + (k : ℝ) / (40 * (Y : ℝ))| ≤ |δ| + |(k : ℝ) / (40 * (Y : ℝ))| := abs_add_le _ _
    have h2 : |(k : ℝ) / (40 * (Y : ℝ))| = |(k : ℝ)| / (40 * (Y : ℝ)) := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 40 * (Y : ℝ) by positivity)]
    have h3 : |(k : ℝ)| / (40 * (Y : ℝ)) ≤ 2 * W * |(k : ℝ)| / (Y : ℝ) := by
      rw [div_le_div_iff₀ (show (0 : ℝ) < 40 * (Y : ℝ) by positivity) (by positivity)]
      have hky : 0 ≤ |(k : ℝ)| * (Y : ℝ) := by positivity
      have heq : 2 * W * |(k : ℝ)| * (40 * (Y : ℝ)) = (80 * W) * (|(k : ℝ)| * (Y : ℝ)) := by ring
      rw [heq]
      nlinarith
    have h4 : 2 * W / (Y : ℝ) + 2 * W * |(k : ℝ)| / (Y : ℝ) =
        2 * (W * (1 + |(k : ℝ)|)) / (Y : ℝ) := by ring
    linarith
  have hbx := hBox N M₁ M₂ Y (q * N) K A I J w' u β W' P
    (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2)
    (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))
    δ' hM10 hM20 hY0 hK hW'0 hP0.le (by positivity) (by positivity) hMN hA4 hIM hJM hw'
    (fun m _ => hu1 m) (fun n _ => hvP n) hδ' hcount hEc
  have hk1 : (1 : ℝ) ≤ (1 + |(k : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (k : ℝ)]
  have hbx' :
      Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
          (W' / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))) ≤
      (1 + |(k : ℝ)|) ^ 2 *
        (Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
          (W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)))) := by
    have hterm1 : (K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) ≤
        (1 + |(k : ℝ)|) ^ 2 *
          ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2)) :=
      le_mul_of_one_le_left (by positivity) hk1
    have hterm2 : (W' / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)) =
        (1 + |(k : ℝ)|) ^ 2 *
          ((W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))) := by
      rw [hW'def]; ring
    rw [hterm2]
    have hsum := add_le_add hterm1 (le_refl
      ((1 + |(k : ℝ)|) ^ 2 *
        ((W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)))))
    calc Cb * _ ≤ Cb * ((1 + |(k : ℝ)|) ^ 2 *
            ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2)) +
          (1 + |(k : ℝ)|) ^ 2 *
            ((W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)))) :=
          mul_le_mul_of_nonneg_left hsum hCb.le
      _ = _ := by ring
  calc eng N A I J (phaseShift N Y (etaW η Y) u β θ k)
      ≤ q * eng (q * N) A I J (fun b m n => etaW η Y b * ee (-θ * b) * u m * β n *
          ee (((θ - (j : ℝ) / q) + (k : ℝ) / (40 * (Y : ℝ))) * (↑(b * m * n) : ℝ) / N)) :=
        phaseShift_le N Y q A I J (etaW η Y) u β j k θ hN0 hY0 hq1
    _ ≤ q * (Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
          (W' / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)))) :=
        mul_le_mul_of_nonneg_left hbx (by positivity)
    _ ≤ q * ((1 + |(k : ℝ)|) ^ 2 *
          (Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
            (W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))))) :=
        mul_le_mul_of_nonneg_left hbx' (by positivity)
    _ ≤ W * ((1 + |(k : ℝ)|) ^ 2 *
          (Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
            (W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))))) :=
        mul_le_mul_of_nonneg_right hqW (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem main_estimate {θ₂ ζ C E A₀ A₁ B₀ δc γ₀ Cη Cb Cψ C' P Z : ℝ} {N k' : ℕ} [NeZero N]
    {lam : ℕ → ℝ} {M₁ M₂ a b c₂ d₂ Y K K₂ : ℕ} {α β : ℕ → ℂ} {η ψ : ℝ → ℝ}
    (hBox : BoxEst Cb) (hCb : 0 < Cb)
    (hMaj : MajEst ψ Cψ) (hCψ : 0 < Cψ)
    (hlip : ∀ x y, |η x - η y| ≤ Cη * |x - y|) (hηb : KcThm16.IsBump η)
    (hA₀ : 0 < A₀)
    (hfam : KcThm16.Family N (k' + 1) lam B₀ θ₂)
    (hran : KcThm16.Ranges103 N δc γ₀ M₁ M₂ a b c₂ d₂)
    (hco : KcThm16.CoeffsRough N C ζ a b c₂ d₂ α β)
    (hM : KcThm16.CondM N A₀ A₁ M₁ α) (hP : KcThm16.HypP N A₀ A₁ (lam 1))
    (hY : 1 ≤ Y) (hne : (KcThm16.AY N (k' + 1) lam Y).Nonempty)
    (hK : 0 < K) (hK₂ : 0 < K₂)
    (hL1 : 1 < Real.log N)
    (hpos : 0 < lam 1)
    (hWexp : Real.log N ^ A₀ < Real.exp (lam 1))
    (hWz : Real.log N ^ A₀ < Real.exp (Real.log N ^ ζ))
    (hexp2 : Real.exp (2 * lam 1) ≤ N)
    (hWN : Real.log N ^ A₀ ≤ N)
    (hP100 : 100 ≤ P) (hPC : Real.log N ^ C ≤ P) (hWP : Real.log N ^ A₀ ≤ P)
    (hP4 : 4 * Real.log N + 2 ≤ P) (hZ0 : 0 < Z)
    (hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hZU : (Real.log N ^ C)⁻¹ * Real.log N ^ (-A₁) ≤ 1 / Z)
    (hLsmall : Real.log N ^ A₀ * (5 * ((Cη + 16 * Real.log N ^ A₀) / K₂) +
        (4 * K₂ + 1) * (3 * Real.log N ^ (-A₁) * (4 * (3 + (k' + 1) * Real.log N)))) ≤ 1 / Z)
    (hfinal : Cψ * ((Real.log N ^ C) ^ 2 * (Real.log N ^ A₀ * Cb *
        ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (256 * P ^ 3))) *
          (16 * (Real.log N ^ A₀) ^ 3)) ≤ C' * Real.log N ^ (-E)) :
    ‖KcThm16.QmajY N (k' + 1) lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E) := by
  obtain ⟨_, _, hsep⟩ := hfam
  obtain ⟨hM1, hM2, _, hX2, ha1, _, hb1, hc1, _, hd1⟩ := hran
  obtain ⟨hαb, hβb, hαs, _⟩ := hco
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hW1 : 1 ≤ Real.log N ^ A₀ := Real.one_le_rpow hL1.le hA₀.le
  have hY0 : 0 < Y := hY
  have hNd : 0 < (N : ℝ) ^ δc := Real.rpow_pos_of_pos hNr _
  have hM10 : 0 < M₁ := by exact_mod_cast hNd.trans_le hM1
  have hM20 : 0 < M₂ := by exact_mod_cast hNd.trans_le hM2
  have hMN : M₁ * M₂ ≤ N := by exact_mod_cast hX2
  have hη1 : ∀ x, |η x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hηb.2.2 x).1]; exact (hηb.2.2 x).2
  have hLC : 0 < Real.log (N : ℝ) ^ C := Real.rpow_pos_of_pos hL0 C
  set I := (Ioc a b).filter (fun m => (m = 1 ∨ Real.exp (Real.log N ^ ζ) < (m.minFac : ℝ)) ∧
    Nat.Coprime m N) with hIdef
  set cL : ℂ := ((Real.log N ^ C : ℝ) : ℂ) with hcLdef
  have hcL : cL ≠ 0 := by rw [hcLdef]; exact_mod_cast hLC.ne'
  set u : ℕ → ℂ := fun m => cL⁻¹ * α m with hudef
  have hα0 : ∀ m, m ∉ I → α m = 0 := by
    intro m hm
    apply hαs m
    rintro ⟨h1, h2, h3, h4⟩
    exact hm (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2⟩, h3, h4⟩)
  have hIsub : I ⊆ Ioc a b := filter_subset _ _
  have hIM : I ⊆ Ioc M₁ (2 * M₁) := fun m hm => by
    obtain ⟨h1, h2⟩ := mem_Ioc.mp (hIsub hm)
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hJM : Ioc c₂ d₂ ⊆ Ioc M₂ (2 * M₂) := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hcn : ‖cL⁻¹‖ = (Real.log N ^ C)⁻¹ := by
    rw [hcLdef, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLC]
  have hu1 : ∀ m, ‖u m‖ ≤ 1 := by
    intro m
    rw [hudef, norm_mul, hcn, inv_mul_le_iff₀ hLC, mul_one]
    exact hαb m
  have hIcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ A₀ → ∀ m ∈ I, m.Coprime (q * N) := by
    intro q hq1 hqW m hm
    obtain ⟨_, hr, hcN⟩ := mem_filter.mp hm
    refine Nat.Coprime.mul_right ?_ hcN
    rcases hr with h | h
    · rw [h]; exact Nat.coprime_one_left q
    · apply Nat.coprime_of_lt_minFac (by omega)
      have : (q : ℝ) < m.minFac := hqW.trans_lt (hWz.trans h)
      exact_mod_cast this
  have hAcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ A₀ →
      ∀ b ∈ KcThm16.AY N (k' + 1) lam Y, b.Coprime (q * N) :=
    fun q hq1 hqW => AY_coprime hpos hsep hq1 (hqW.trans_lt hWexp)
  have hYk : Y ≤ N ^ (k' + 1) := AY_le hpos hsep hne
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
  have hsu : ∀ r, star (u r) = cL⁻¹ * star (α r) := by
    intro r
    rw [hudef, hcLdef]
    simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hker : ∀ t a' b', KcThm16.Hmaj N ψ A₀ Y t a' b' =
      ker (arcs (Real.log N ^ A₀) Y) ψ N Y t a' b' := fun _ _ _ => rfl
  have hQ : KcThm16.QmajY N (k' + 1) lam η ψ A₀ (Ioc a b) (Ioc c₂ d₂) α β Y =
      cL ^ 2 * majorC (arcs (Real.log N ^ A₀) Y) N Y (KcThm16.AY N (k' + 1) lam Y) I
        (Ioc c₂ d₂) η ψ u β := by
    unfold KcThm16.QmajY majorC
    rw [Finset.mul_sum]
    refine sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_subset hIsub (fun m _ hm => by simp [hα0 m hm]), Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_subset hIsub (fun r _ hr => by simp [hα0 r hr]), Finset.mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [hsu, hker, hudef]
    field_simp
  set Et : ℝ := (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) * (Real.log N ^ A₀ * Cb * ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 +
    (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (256 * P ^ 3))) with hEt
  have hEt0 : 0 ≤ Et := by
    have : 0 ≤ P := by linarith
    positivity
  have hb : ∀ k : ℤ, ∀ θ ∈ arcs (Real.log N ^ A₀) Y,
      eng N (KcThm16.AY N (k' + 1) lam Y) I (Ioc c₂ d₂) (phaseShift N Y (etaW η Y) u β θ k) ≤
        (1 + |(k : ℝ)|) ^ 2 * Et :=
    fun k θ hθ => arc_energy rfl hBox hCb hlip hη1 hpos hsep hP hexp2 hM (fun m => rfl) hα0 hIsub
      ha1 hb1 hIM hJM hu1 (fun n => (hβb n).trans hPC) hMN hD hY hK hK₂ hM10 hM20 hL1 rfl
      hW1 hWP hWN hP100 hP4 hZ0 (by rw [hcn]; exact hZU) hIcop hAcop hlogY hLsmall k θ hθ
  have hmn16 : ∀ b' ∈ KcThm16.AY N (k' + 1) lam Y, ∀ m ∈ I, ∀ n ∈ Ioc c₂ d₂,
      b' * m * n ≤ 16 * Y * N := by
    intro b' hb' m hm n hn
    have hb4 : b' ≤ 4 * Y := (mem_Icc.mp ((filter_subset _ _) hb')).2
    have hm2 : m ≤ 2 * M₁ := (mem_Ioc.mp (hIM hm)).2
    have hn2 : n ≤ 2 * M₂ := (mem_Ioc.mp (hJM hn)).2
    calc b' * m * n ≤ (4 * Y) * (2 * M₁) * (2 * M₂) :=
          Nat.mul_le_mul (Nat.mul_le_mul hb4 hm2) hn2
      _ = 16 * Y * (M₁ * M₂) := by ring
      _ ≤ 16 * Y * N := Nat.mul_le_mul_left (16 * Y) hMN
  have hmaj := hMaj N Y (KcThm16.AY N (k' + 1) lam Y) I (Ioc c₂ d₂) η u β
    (Real.log N ^ A₀) Et hW1 hN0 hY0 hmn16 hEt0 hb
  rw [hQ, norm_mul, norm_pow]
  have hcn' : ‖cL‖ = Real.log N ^ C := by
    rw [hcLdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLC]
  rw [hcn']
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY0
  calc (Real.log N ^ C) ^ 2 * ‖majorC (arcs (Real.log N ^ A₀) Y) N Y (KcThm16.AY N (k' + 1) lam Y)
        I (Ioc c₂ d₂) η ψ u β‖ ≤ (Real.log N ^ C) ^ 2 *
        (Cψ * (Et * (16 * (Real.log N ^ A₀) ^ 3 / Y))) :=
        mul_le_mul_of_nonneg_left hmaj (by positivity)
    _ = ((M₁ : ℝ) * M₂) * Y * (Cψ * ((Real.log N ^ C) ^ 2 * (Real.log N ^ A₀ * Cb *
          ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (256 * P ^ 3))) *
          (16 * (Real.log N ^ A₀) ^ 3))) := by
        rw [hEt]; field_simp
    _ ≤ ((M₁ : ℝ) * M₂) * Y * (C' * Real.log N ^ (-E)) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = _ := by ring

end KcThm16Maj
