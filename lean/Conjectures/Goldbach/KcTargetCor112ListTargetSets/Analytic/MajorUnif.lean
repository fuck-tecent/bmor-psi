import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Major
import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetMajor

/-! Uniform major-arc bilinear estimate for KcTargetCor112ListTargetSets.
Replaces the Lipschitz weight bound in KcThm16Maj by Halasz-Montgomery duality on
`w' b = etaW η Y b * ee (-θ * b)`, holding uniformly over all `η : ℝ → ℝ` with
`0 ≤ η x ≤ 1`, with `Ranges103` and `CoeffsRough`. -/

noncomputable section

namespace GoldbachCor112

open Finset Filter KcThm16 KcThm16Maj GoldbachCor110
open scoped Classical ComplexConjugate

private lemma off_char_bound_16 {A₀ A₁ : ℝ} {N k' Y q Q : ℕ} {lam : ℕ → ℝ} [NeZero q]
    [NeZero (N * q)] [NeZero Q] (hN : 1 ≤ N) (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hP : KcThm16.HypP N A₀ A₁ (lam 1)) (hq1 : 1 ≤ q) (hqL : (q : ℝ) ≤ Real.log N ^ A₀)
    (hN2 : Real.exp (2 * lam 1) ≤ N) (hY : 1 ≤ Y)
    (hcop : ∀ b ∈ KcThm16.AY N (k' + 1) lam Y, b.Coprime (q * N))
    (hQ : Q ∣ N * q) (ψ : DirichletCharacter ℂ Q) (hψ : ψ ≠ 1)
    (a : Finset ℕ) (ha : KcThm16Maj.cvx (KcThm16.AY N (k' + 1) lam Y) a) :
    ‖∑ b ∈ a, ψ (b : ZMod Q)‖ ≤
      3 * Real.log N ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y))) := by
  let ψ' := DirichletCharacter.changeLevel hQ ψ
  have hψ' : ψ' ≠ 1 := GoldbachCor110.lift_ne_one hQ ψ hψ
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h1Y : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hlog4 : 0 ≤ Real.log (4 * (Y : ℝ)) := Real.log_nonneg (by linarith)
  let B : ℝ := 3 * Real.log N ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y)))
  have hB0 : 0 ≤ B := by positivity
  have hsum : (∑ b ∈ a, ψ (b : ZMod Q)) = ∑ b ∈ a, ψ' (b : ZMod (N * q)) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbc : b.Coprime (N * q) := by rw [mul_comm]; exact hcop b (ha.1 hb)
    have e := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hQ (Nat.isCoprime_iff_coprime.mpr hbc)
    simp only [Int.cast_natCast] at e
    exact e.symm
  rw [hsum]
  refine KcThm16Maj.AY_cvx_sum _ B ?_ hB0 a ha
  intro lo hi h1 h2 h3
  have hlo : 1 ≤ lo := hY.trans h1
  have h := KcThm16Maj.asum hN hpos hsep hP hq1 hqL ψ' hψ' hN2 lo hi hlo (by omega)
  refine h.trans ?_
  have hhi : (1 : ℝ) ≤ hi := by exact_mod_cast hlo.trans h2
  have hhi4 : (hi : ℝ) ≤ 4 * Y := by exact_mod_cast h3
  have hl1 : Real.log (hi : ℝ) ≤ Real.log (4 * Y) := Real.log_le_log (by linarith) hhi4
  have hl0 : 0 ≤ Real.log (hi : ℝ) := Real.log_nonneg hhi
  simp only [B]
  gcongr

private lemma U_part_full_16 {N q Q M₁ a b : ℕ} [NeZero q] [NeZero (N * q)] {A₀ A₁ Zu : ℝ}
    {α u : ℕ → ℂ} {cL : ℂ} (hu : ∀ m, u m = cL⁻¹ * α m) (I : Finset ℕ) (hIsub : I ⊆ Finset.Ioc a b)
    (hα0 : ∀ m, m ∉ I → α m = 0) (hcop : ∀ m ∈ I, m.Coprime (q * N))
    (ha1 : M₁ ≤ a) (hb1 : b ≤ 2 * M₁) (hM : GoldbachCor110.CondMFull N A₀ A₁ M₁ α)
    (hQ : Q ∣ N * q) (hqW : (q : ℝ) ≤ Real.log N ^ A₀)
    (hcZ : ‖cL⁻¹‖ * Real.log N ^ (-A₁) ≤ 1 / Zu)
    (i' : Finset ℕ) (hi' : KcThm16Maj.cvx I i') (χ : DirichletCharacter ℂ Q) :
    ‖KcThm16Maj.ch Q i' u χ‖ ≤ M₁ / Zu := by
  have hZ : 0 ≤ 1 / Zu := (by positivity : 0 ≤ ‖cL⁻¹‖ * Real.log N ^ (-A₁)).trans hcZ
  rcases i'.eq_empty_or_nonempty with he | hne'
  · simp only [KcThm16Maj.ch, he, Finset.sum_empty, norm_zero]
    have : (0 : ℝ) ≤ M₁ * (1 / Zu) := by positivity
    simpa [div_eq_mul_inv] using this
  let χ' := DirichletCharacter.changeLevel hQ χ
  have hlo : i'.min' hne' ∈ I := hi'.1 (Finset.min'_mem _ _)
  have hhi : i'.max' hne' ∈ I := hi'.1 (Finset.max'_mem _ _)
  obtain ⟨hlo1, _⟩ := Finset.mem_Ioc.mp (hIsub hlo)
  obtain ⟨_, hhi2⟩ := Finset.mem_Ioc.mp (hIsub hhi)
  have hsub' : i' ⊆ Finset.Ioc (i'.min' hne' - 1) (i'.max' hne') := fun m hm =>
    Finset.mem_Ioc.mpr ⟨by have := i'.min'_le m hm; omega, i'.le_max' m hm⟩
  have hsum : KcThm16Maj.ch Q i' u χ = cL⁻¹ * ∑ m ∈ Finset.Ioc (i'.min' hne' - 1) (i'.max' hne'),
      α m * χ' (m : ZMod (N * q)) := by
    unfold KcThm16Maj.ch
    have e1 : (∑ m ∈ i', u m * χ (m : ZMod Q)) =
        ∑ m ∈ i', cL⁻¹ * (α m * χ' (m : ZMod (N * q))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmc : m.Coprime (N * q) := by rw [mul_comm]; exact hcop m (hi'.1 hm)
      have e := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hQ (Nat.isCoprime_iff_coprime.mpr hmc)
      simp only [Int.cast_natCast] at e
      rw [← e, hu m]; ring
    rw [e1, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_subset hsub' fun m hm hm' => ?_
    have h0 : α m = 0 := by
      by_contra hα
      have hmI : m ∈ I := by by_contra h; exact hα (hα0 m h)
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
      exact hm' (hi'.2 _ (Finset.min'_mem _ _) _ (Finset.max'_mem _ _) m hmI (by omega) h2)
    simp [h0]
  rw [hsum, norm_mul]
  have hc := hM q χ' hqW (i'.min' hne' - 1) (i'.max' hne') (by omega) (by omega)
  calc ‖cL⁻¹‖ * ‖∑ m ∈ Finset.Ioc (i'.min' hne' - 1) (i'.max' hne'), α m * χ' (m : ZMod (N * q))‖
      ≤ ‖cL⁻¹‖ * ((M₁ : ℝ) * Real.log N ^ (-A₁)) := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ = M₁ * (‖cL⁻¹‖ * Real.log N ^ (-A₁)) := by ring
    _ ≤ M₁ * (1 / Zu) := mul_le_mul_of_nonneg_left hcZ (by positivity)
    _ = M₁ / Zu := by ring

private lemma layer_bound_split_16 {Q : ℕ} [NeZero Q] (a i j : Finset ℕ) (w u v : ℕ → ℂ)
    (S : Finset (DirichletCharacter ℂ Q)) (Y M P Zw Zu s Tj : ℝ) (X : ℕ)
    (hY : 0 ≤ Y) (hM : 0 ≤ M) (hP : 0 ≤ P) (_hZw : 0 < Zw) (_hZu : 0 < Zu) (_hTj : 0 ≤ Tj)
    (hw : ∀ b ∈ a, ‖w b‖ ≤ 1) (hacard : (a.card : ℝ) ≤ 4 * Y)
    (hu : ∀ m ∈ i, ‖u m‖ ≤ 1) (hv : ∀ l ∈ j, ‖v l‖ ≤ P) (hjc : (j.card : ℝ) ≤ Tj)
    (hmn : ∀ m ∈ i, ∀ l ∈ j, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l ≤ 4 * Q)
    (hS : (S.card : ℝ) ≤ s) (hUS : ∀ χ ∈ S, ‖KcThm16Maj.ch Q i u χ‖ ≤ M / Zu)
    (hLS : ∀ χ, χ ∉ S → ‖KcThm16Maj.ch Q a w χ‖ ≤ Y / Zw) :
    KcThm16Maj.layer Q a i j w u v ≤
      (Y / Zw) ^ 2 * (4 * P ^ 2 * ∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) +
      (Q.totient : ℝ)⁻¹ * (s * (4 * Y * (M / Zu) * (P * Tj)) ^ 2) := by
  have hL : ∀ χ : DirichletCharacter ℂ Q, ‖KcThm16Maj.ch Q a w χ‖ ≤ 4 * Y := by
    intro χ
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _b ∈ a, (1 : ℝ) := Finset.sum_le_sum fun b hb => by
            rw [norm_mul]
            exact mul_le_one₀ (hw b hb) (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
      _ = a.card := by simp
      _ ≤ _ := hacard
  have hV : ∀ χ : DirichletCharacter ℂ Q, ‖KcThm16Maj.ch Q j v χ‖ ≤ P * Tj := by
    intro χ
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _b ∈ j, P := Finset.sum_le_sum fun b hb => by
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans
              (hv b hb)
      _ = j.card * P := by simp
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hjc hP
  let c : ℝ := (4 * Y * (M / Zu) * (P * Tj)) ^ 2
  have hpt : ∀ χ : DirichletCharacter ℂ Q,
      ‖KcThm16Maj.ch Q a w χ * KcThm16Maj.ch Q i u χ * KcThm16Maj.ch Q j v χ‖ ^ 2 ≤
      (Y / Zw) ^ 2 * ‖KcThm16Maj.ch Q i u χ * KcThm16Maj.ch Q j v χ‖ ^ 2 +
        (if χ ∈ S then c else 0) := by
    intro χ
    by_cases h : χ ∈ S
    · rw [if_pos h]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [norm_mul, norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      gcongr
      · exact hL χ
      · exact hUS χ h
      · exact hV χ
    · rw [if_neg h, add_zero, mul_assoc, norm_mul, mul_pow]
      gcongr
      exact hLS χ h
  have hpair := KcThm16Maj.fiber_pair_bound Q X i j u v P hP hu hv hmn
  have hsum : (∑ χ : DirichletCharacter ℂ Q,
        ‖KcThm16Maj.ch Q a w χ * KcThm16Maj.ch Q i u χ * KcThm16Maj.ch Q j v χ‖ ^ 2) ≤
      (Y / Zw) ^ 2 * (∑ χ : DirichletCharacter ℂ Q,
        ‖KcThm16Maj.ch Q i u χ * KcThm16Maj.ch Q j v χ‖ ^ 2) + s * c := by
    refine (Finset.sum_le_sum fun χ _ => hpt χ).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    gcongr
  unfold KcThm16Maj.layer
  have hφ : 0 ≤ (Q.totient : ℝ)⁻¹ := by positivity
  calc (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
        ‖KcThm16Maj.ch Q a w χ * KcThm16Maj.ch Q i u χ * KcThm16Maj.ch Q j v χ‖ ^ 2
      ≤ (Q.totient : ℝ)⁻¹ * ((Y / Zw) ^ 2 *
          (∑ χ : DirichletCharacter ℂ Q,
            ‖KcThm16Maj.ch Q i u χ * KcThm16Maj.ch Q j v χ‖ ^ 2) + s * c) :=
        mul_le_mul_of_nonneg_left hsum hφ
    _ = (Y / Zw) ^ 2 * ((Q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ Q,
            ‖KcThm16Maj.ch Q i u χ * KcThm16Maj.ch Q j v χ‖ ^ 2) +
        (Q.totient : ℝ)⁻¹ * (s * c) := by ring
    _ ≤ _ := by gcongr

private lemma cell_bound_split_16 (q N : ℕ) [NeZero q] [NeZero N] (a i j : Finset ℕ)
    (w u v : ℕ → ℂ) (Y M T : ℕ) (P Z : ℝ) (hY : 1 ≤ Y) (hP : 100 ≤ P) (hZ : 0 < Z)
    (ha : a ⊆ Finset.Icc Y (4 * Y)) (hw : ∀ b ∈ a, ‖w b‖ ≤ 1) (hab : ∀ b ∈ a, b.Coprime (q * N))
    (hi : i ⊆ Finset.Ioc M (2 * M)) (hu : ∀ m ∈ i, ‖u m‖ ≤ 1) (him : ∀ m ∈ i, m.Coprime (q * N))
    (hj : j ⊆ Finset.Ioc T (2 * T)) (hv : ∀ n, ‖v n‖ ≤ P)
    (hMT : M * T ≤ N)
    (hD : ∀ X : ℕ, X ≤ 4 * M * T → (∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hphi : ∀ Q : ℕ, 0 < Q → Q ∣ q * N → (Q : ℝ) ≤ Q.totient * P)
    (hsumd : (∑ d ∈ (q * N).divisors, (1 : ℝ) / d) ≤ P)
    (hU : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ : DirichletCharacter ℂ Q,
      ‖KcThm16Maj.ch Q i u χ‖ ≤ M / Z ^ 2)
    (B : ℝ) (hB : 0 ≤ B)
    (hOff : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ ψ : DirichletCharacter ℂ Q, ψ ≠ 1 →
      ‖∑ b ∈ a, ψ (b : ZMod Q)‖ ≤ B)
    (hSmall : 8 * B / (Y : ℝ) ≤ 1 / Z ^ 2) :
    KcThm16Maj.eng (q * N) a i j (fun b m n => w b * u m * v n) ≤
      P ^ 7 * (Y : ℝ) ^ 2 * ((M : ℝ) * T) / Z ^ 2 := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hR : 0 < q * N := Nat.mul_pos hq0 hN0
  have hP0 : 0 < P := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hMTr : (M : ℝ) * T ≤ N := by exact_mod_cast hMT
  have hacard : (a.card : ℝ) ≤ 4 * Y := by
    have h := Finset.card_le_card ha
    rw [Nat.card_Icc] at h
    exact_mod_cast h.trans (by omega : 4 * Y + 1 - Y ≤ 4 * Y)
  rw [KcThm16Maj.fiber_eq (q * N) a i j w u v hR hab him]
  let cst : ℝ := (Y : ℝ) ^ 2 * ((M : ℝ) * T) / Z ^ 2
  have hcst : 0 ≤ cst := by positivity
  have hlay : ∀ d ∈ (q * N).divisors,
      KcThm16Maj.lay (q * N) d a i j w u v ≤ P ^ 6 * cst * (1 / d) := by
    intro d hd
    obtain ⟨hdR, _⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdR hR
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    set Q := q * N / d with hQdef
    have hQ0 : 0 < Q := Nat.div_pos (Nat.le_of_dvd hR hdR) hd0
    have hdQ : d * Q = q * N := Nat.mul_div_cancel' hdR
    have hQR : Q ∣ q * N := ⟨d, by rw [← hdQ, mul_comm]⟩
    haveI : NeZero Q := ⟨hQ0.ne'⟩
    have hQr : (Q : ℝ) * d = q * N := by
      have : ((d * Q : ℕ) : ℝ) = ((q * N : ℕ) : ℝ) := by rw [hdQ]
      push_cast at this; linarith
    unfold KcThm16Maj.lay
    rw [dif_neg hQ0.ne']
    let X := 4 * M * T / d
    have hXr : (X : ℝ) ≤ 4 * M * T / d := by
      have := Nat.cast_div_le (α := ℝ) (m := 4 * M * T) (n := d)
      push_cast at this; exact this
    have hmn' : ∀ m ∈ i, ∀ l ∈ KcThm16Maj.divset j d, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l ≤ 4 * Q := by
      intro m hm l hl
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hnj, hdn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp (hi hm)
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp (hj hnj)
      have he : m * (n / d) * d = m * n := by rw [mul_assoc, Nat.div_mul_cancel hdn]
      have hmn4 : m * n ≤ 4 * M * T := by
        calc m * n ≤ (2 * M) * (2 * T) := Nat.mul_le_mul hm2 hn2
          _ = 4 * M * T := by ring
      refine ⟨?_, ?_, ?_⟩
      · have : 0 < m * n := Nat.mul_pos (by omega) (by omega)
        exact Nat.pos_of_mul_pos_right (show 0 < m * (n / d) * d by omega)
      · apply (Nat.le_div_iff_mul_le hd0).mpr
        rw [he]; exact hmn4
      · have h1 : m * (n / d) * d ≤ 4 * Q * d := by
          rw [he]
          calc m * n ≤ 4 * (M * T) := by simpa [mul_assoc] using hmn4
            _ ≤ 4 * N := Nat.mul_le_mul_left 4 hMT
            _ ≤ 4 * (q * N) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left N hq0)
            _ = 4 * (d * Q) := by rw [hdQ]
            _ = 4 * Q * d := by ring
        exact Nat.le_of_mul_le_mul_right h1 hd0
    have hjc := KcThm16Maj.card_divset_le j T d hj hd0
    let S := (Finset.univ : Finset (DirichletCharacter ℂ Q)).filter
      (fun χ => (Y : ℝ) / Z < ‖KcThm16Maj.ch Q a w χ‖)
    have hScard : (S.card : ℝ) ≤ 32 * Z ^ 2 :=
      GoldbachCor110.halasz_montgomery_card a w hY ha hw
        (fun b hb => (hab b hb).coprime_dvd_right hQR) B Z hB hZ (hOff Q hQR) hSmall
    have hLS : ∀ χ : DirichletCharacter ℂ Q, χ ∉ S → ‖KcThm16Maj.ch Q a w χ‖ ≤ Y / Z := by
      intro χ hχ
      by_contra hlt
      exact hχ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
    have hlb := layer_bound_split_16 a i (KcThm16Maj.divset j d) w u (fun l => v (d * l)) S
      (Y : ℝ) (M : ℝ) P Z (Z ^ 2) (32 * Z ^ 2) (2 * T / d) X (by positivity) (by positivity)
      hP0.le hZ (by positivity) (by positivity) hw hacard hu (fun l _ => hv _) hjc hmn'
      hScard (fun χ _ => hU Q hQR χ) hLS
    refine hlb.trans ?_
    have hDX := hD X (Nat.div_le_self _ _)
    have hφ : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ0
    have hφ' : (Q.totient : ℝ)⁻¹ ≤ P * d / N := by
      have h1 := hphi Q hQ0 hQR
      rw [inv_le_iff_one_le_mul₀ hφ]
      have hqN : (N : ℝ) ≤ Q * d := by
        rw [hQr]
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
        nlinarith
      calc (1 : ℝ) = N / N := (div_self hNr.ne').symm
        _ ≤ (Q * d) / N := by gcongr
        _ ≤ (Q.totient * P) * d / N := by gcongr
        _ = _ := by ring
    have t1 : (Y / Z : ℝ) ^ 2 * (4 * P ^ 2 * ∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤
        16 * P ^ 5 * cst * (1 / d) := by
      calc _ ≤ (Y / Z : ℝ) ^ 2 * (4 * P ^ 2 * ((4 * M * T / d) * P ^ 3)) := by
            gcongr
            exact hDX.trans (mul_le_mul_of_nonneg_right hXr (by positivity))
        _ = _ := by simp only [cst]; field_simp; ring
    have t2 : (Q.totient : ℝ)⁻¹ * (32 * Z ^ 2 * (4 * Y * (M / Z ^ 2) * (P * (2 * T / d))) ^ 2) ≤
        2048 * P ^ 3 * cst * (1 / d) := by
      calc _ ≤ (P * d / N) * (32 * Z ^ 2 * (4 * Y * (M / Z ^ 2) * (P * (2 * T / d))) ^ 2) :=
            mul_le_mul_of_nonneg_right hφ' (by positivity)
        _ = 2048 * P ^ 3 * cst * (1 / d) * ((M * T) / N) := by
            simp only [cst]; field_simp; ring
        _ ≤ 2048 * P ^ 3 * cst * (1 / d) * 1 := by
            gcongr
            rw [div_le_one hNr]; exact hMTr
        _ = _ := by ring
    have hP2 : 16 * P ^ 5 + 2048 * P ^ 3 ≤ P ^ 6 := by
      have h3 : 0 ≤ P ^ 3 := by positivity
      have h4 : 16 * P ^ 2 + 2048 ≤ P ^ 3 := by nlinarith
      calc 16 * P ^ 5 + 2048 * P ^ 3 = P ^ 3 * (16 * P ^ 2 + 2048) := by ring
        _ ≤ P ^ 3 * P ^ 3 := mul_le_mul_of_nonneg_left h4 h3
        _ = P ^ 6 := by ring
    calc _ ≤ 16 * P ^ 5 * cst * (1 / d) + 2048 * P ^ 3 * cst * (1 / d) := add_le_add t1 t2
      _ = (16 * P ^ 5 + 2048 * P ^ 3) * (cst * (1 / d)) := by ring
      _ ≤ P ^ 6 * (cst * (1 / d)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ d ∈ (q * N).divisors, P ^ 6 * cst * (1 / d) := Finset.sum_le_sum hlay
    _ = P ^ 6 * cst * ∑ d ∈ (q * N).divisors, (1 : ℝ) / d := by rw [Finset.mul_sum]
    _ ≤ P ^ 6 * cst * P := by gcongr
    _ = _ := by simp only [cst]; ring

set_option maxHeartbeats 1600000 in
private theorem arc_energy_unif_16 {N k' M₁ M₂ a b Y K : ℕ} [NeZero N] {lam : ℕ → ℝ}
    {A₀ A₁ Cb P Z W kk : ℝ} {A I J : Finset ℕ} {α u β : ℕ → ℂ} {cL : ℂ} {η : ℝ → ℝ}
    (hA : A = KcThm16.AY N (k' + 1) lam Y)
    (hBox : KcThm16Maj.BoxEst Cb) (hCb : 0 < Cb)
    (hη1 : ∀ x, |η x| ≤ 1)
    (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hP : KcThm16.HypP N A₀ A₁ (lam 1)) (hexp2 : Real.exp (2 * lam 1) ≤ N)
    (hM : GoldbachCor110.CondMFull N A₀ A₁ M₁ α) (hu : ∀ m, u m = cL⁻¹ * α m)
    (hα0 : ∀ m, m ∉ I → α m = 0) (hIsub : I ⊆ Finset.Ioc a b) (ha1 : M₁ ≤ a) (hb1 : b ≤ 2 * M₁)
    (hIM : I ⊆ Finset.Ioc M₁ (2 * M₁)) (hJM : J ⊆ Finset.Ioc M₂ (2 * M₂))
    (hu1 : ∀ m, ‖u m‖ ≤ 1) (hvP : ∀ n, ‖β n‖ ≤ P)
    (hMN : M₁ * M₂ ≤ N)
    (hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hY : 1 ≤ Y) (hK : 0 < K) (hM10 : 0 < M₁) (hM20 : 0 < M₂)
    (hL1 : 1 < Real.log N) (hW : W = Real.log N ^ A₀) (hW1 : 1 ≤ W) (hWN : W ≤ N)
    (hP100 : 100 ≤ P) (hP4 : 4 * Real.log N + 2 ≤ P) (hZ0 : 0 < Z)
    (hcZ : ‖cL⁻¹‖ * Real.log N ^ (-A₁) ≤ 1 / Z ^ 2)
    (hIcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ m ∈ I, m.Coprime (q * N))
    (hAcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ b ∈ A, b.Coprime (q * N))
    (hlogY : Real.log (4 * Y) ≤ 2 + kk)
    (hLsmall : 96 * (3 + kk) * Real.log N ^ (-A₁) ≤ 1 / Z ^ 2)
    (k : ℤ) (θ : ℝ) (hθ : θ ∈ KcThm16Maj.arcs W Y) :
    KcThm16Maj.eng N A I J (KcThm16Maj.phaseShift N Y (KcThm16Maj.etaW η Y) u β θ k) ≤
      (1 + |(k : ℝ)|) ^ 2 *
      ((Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) *
        (W * Cb * ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (W / K) ^ 2 * P ^ 2 * (256 * P ^ 3)))) := by
  obtain ⟨_, _, q, hq, j, _, _, hδ⟩ := hθ
  obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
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
  have hA4 : A ⊆ Finset.Icc Y (4 * Y) := by rw [hA]; exact Finset.filter_subset _ _
  set δ := θ - (j : ℝ) / q with hδdef
  let w' : ℕ → ℂ := fun b => KcThm16Maj.etaW η Y b * KcThm16Maj.ee (-θ * b)
  have hw' : ∀ b ∈ A, ‖w' b‖ ≤ 1 := by
    intro b _
    simp only [w', KcThm16Maj.etaW]
    rw [norm_mul, KcThm16Maj.ee_size, mul_one, Complex.norm_real, Real.norm_eq_abs]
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
    refine (KcThm16Maj.totient_lower Q hQ0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : Real.log (Q : ℝ) ≤ Real.log ((q * N : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hQ0) (by exact_mod_cast Nat.le_of_dvd hR hQ)
    linarith
  have hsumd : (∑ d ∈ (q * N).divisors, (1 : ℝ) / d) ≤ P :=
    (KcThm16Maj.sum_inv_divisors_le (q * N)).trans (by linarith)
  have hprod : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂ ∧ m * n ≤ 4 * (q * N) := by
    intro m hm n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (hIM hm)
    obtain ⟨h3, h4⟩ := Finset.mem_Ioc.mp (hJM hn)
    have hmn4 : m * n ≤ 4 * M₁ * M₂ := by
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul h2 h4
        _ = 4 * M₁ * M₂ := by ring
    refine ⟨Nat.mul_pos (by omega) (by omega), hmn4, ?_⟩
    calc m * n ≤ 4 * (M₁ * M₂) := by simpa [mul_assoc] using hmn4
      _ ≤ 4 * N := Nat.mul_le_mul_left 4 hMN
      _ ≤ 4 * (q * N) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left N (by omega))
  have hcount := KcThm16Maj.count_part (P := P) A I J hR hY hA4 (hAcop q hq1 hqW) hprod (hD _ le_rfl)
  let Boff : ℝ := 3 * Real.log N ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y)))
  have hlog4 : 0 ≤ Real.log (4 * (Y : ℝ)) := Real.log_nonneg (by linarith)
  have hBoff0 : 0 ≤ Boff := by positivity
  have hSmall : 8 * Boff / (Y : ℝ) ≤ 1 / Z ^ 2 := by
    have hYpos : (0 : ℝ) < Y := by positivity
    have h8 : 8 * Boff / (Y : ℝ) = 96 * (1 + Real.log (4 * (Y : ℝ))) * Real.log N ^ (-A₁) := by
      simp only [Boff]; field_simp; ring
    rw [h8]
    calc 96 * (1 + Real.log (4 * (Y : ℝ))) * Real.log N ^ (-A₁)
        ≤ 96 * (3 + kk) * Real.log N ^ (-A₁) := by
          have : 1 + Real.log (4 * (Y : ℝ)) ≤ 3 + kk := by linarith
          gcongr
      _ ≤ 1 / Z ^ 2 := hLsmall
  have hEc : ∀ a', KcThm16Maj.cvx A a' → ∀ i', KcThm16Maj.cvx I i' → ∀ j' ⊆ J,
      KcThm16Maj.eng (q * N) a' i' j' (fun b m n => w' b * u m * β n) ≤
        P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2 := by
    intro a' ha' i' hi' j' hj'
    have hUq : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ : DirichletCharacter ℂ Q,
        ‖KcThm16Maj.ch Q i' u χ‖ ≤ M₁ / Z ^ 2 := fun Q _ hQ χ =>
      U_part_full_16 hu I hIsub hα0 (hIcop q hq1 hqW) ha1 hb1 hM
        (by rw [mul_comm]; exact hQ) hqW' hcZ i' hi' χ
    have hOff : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ ψ : DirichletCharacter ℂ Q, ψ ≠ 1 →
        ‖∑ b ∈ a', ψ (b : ZMod Q)‖ ≤ Boff := fun Q _ hQ ψ hψ =>
      off_char_bound_16 (k' := k') hN1 hpos hsep hP hq1 hqW' hexp2 hY
        (hA ▸ hAcop q hq1 hqW) (by rw [mul_comm]; exact hQ) ψ hψ a' (hA ▸ ha')
    exact cell_bound_split_16 q N a' i' j' w' u β Y M₁ M₂ P Z hY hP100 hZ0 (ha'.1.trans hA4)
      (fun b hb => hw' b (ha'.1 hb)) (fun b hb => hAcop q hq1 hqW b (ha'.1 hb))
      (hi'.1.trans hIM) (fun m _ => hu1 m) (fun m hm => hIcop q hq1 hqW m (hi'.1 hm))
      (hj'.trans hJM) hvP hMN hD hphi hsumd hUq Boff hBoff0 hOff hSmall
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
      rw [heq]; nlinarith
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
  calc KcThm16Maj.eng N A I J (KcThm16Maj.phaseShift N Y (KcThm16Maj.etaW η Y) u β θ k)
      ≤ q * KcThm16Maj.eng (q * N) A I J (fun b m n =>
          KcThm16Maj.etaW η Y b * KcThm16Maj.ee (-θ * b) * u m * β n *
          KcThm16Maj.ee (((θ - (j : ℝ) / q) + (k : ℝ) / (40 * (Y : ℝ))) * (↑(b * m * n) : ℝ) / N)) :=
        KcThm16Maj.phaseShift_le N Y q A I J (KcThm16Maj.etaW η Y) u β j k θ hN0 hY0 hq1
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
private theorem main_estimate_unif_16 {θ₂ ζ C E A₀ A₁ B₀ δc γ₀ Cb Cψ C' P Z : ℝ} {N k' : ℕ}
    [NeZero N] {lam : ℕ → ℝ} {M₁ M₂ a b c₂ d₂ Y K : ℕ} {α β : ℕ → ℂ} {η ψ : ℝ → ℝ}
    (hBox : KcThm16Maj.BoxEst Cb) (hCb : 0 < Cb)
    (hMaj : KcThm16Maj.MajEst ψ Cψ) (hCψ : 0 < Cψ)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hA₀ : 0 < A₀)
    (hfam : KcThm16.Family N (k' + 1) lam B₀ θ₂)
    (hran : KcThm16.Ranges103 N δc γ₀ M₁ M₂ a b c₂ d₂)
    (hco : KcThm16.CoeffsRough N C ζ a b c₂ d₂ α β)
    (hM : GoldbachCor110.CondMFull N A₀ A₁ M₁ α) (hP : KcThm16.HypP N A₀ A₁ (lam 1))
    (hY : 1 ≤ Y) (hne : (KcThm16.AY N (k' + 1) lam Y).Nonempty)
    (hK : 0 < K)
    (hL1 : 1 < Real.log N)
    (hpos : 0 < lam 1)
    (hWexp : Real.log N ^ A₀ < Real.exp (lam 1))
    (hWz : Real.log N ^ A₀ < Real.exp (Real.log N ^ ζ))
    (hexp2 : Real.exp (2 * lam 1) ≤ N)
    (hWN : Real.log N ^ A₀ ≤ N)
    (hP100 : 100 ≤ P) (hPC : Real.log N ^ C ≤ P) (hP4 : 4 * Real.log N + 2 ≤ P) (hZ0 : 0 < Z)
    (hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hZU : (Real.log N ^ C)⁻¹ * Real.log N ^ (-A₁) ≤ 1 / Z ^ 2)
    (hLsmall : 96 * (3 + (k' + 1) * Real.log N) * Real.log N ^ (-A₁) ≤ 1 / Z ^ 2)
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
    rw [abs_of_nonneg (hη01 x).1]; exact (hη01 x).2
  have hLC : 0 < Real.log (N : ℝ) ^ C := Real.rpow_pos_of_pos hL0 C
  set I := (Finset.Ioc a b).filter (fun m =>
    (m = 1 ∨ Real.exp (Real.log N ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N) with hIdef
  set cL : ℂ := ((Real.log N ^ C : ℝ) : ℂ) with hcLdef
  have hcL : cL ≠ 0 := by rw [hcLdef]; exact_mod_cast hLC.ne'
  set u : ℕ → ℂ := fun m => cL⁻¹ * α m with hudef
  have hα0 : ∀ m, m ∉ I → α m = 0 := by
    intro m hm
    apply hαs m
    rintro ⟨h1, h2, h3, h4⟩
    exact hm (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, h3, h4⟩)
  have hIsub : I ⊆ Finset.Ioc a b := Finset.filter_subset _ _
  have hIM : I ⊆ Finset.Ioc M₁ (2 * M₁) := fun m hm => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (hIsub hm)
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hJM : Finset.Ioc c₂ d₂ ⊆ Finset.Ioc M₂ (2 * M₂) := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hcn : ‖cL⁻¹‖ = (Real.log N ^ C)⁻¹ := by
    rw [hcLdef, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLC]
  have hu1 : ∀ m, ‖u m‖ ≤ 1 := by
    intro m
    rw [hudef, norm_mul, hcn, inv_mul_le_iff₀ hLC, mul_one]
    exact hαb m
  have hIcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ A₀ → ∀ m ∈ I, m.Coprime (q * N) := by
    intro q hq1 hqW m hm
    obtain ⟨_, hr, hcN⟩ := Finset.mem_filter.mp hm
    refine Nat.Coprime.mul_right ?_ hcN
    rcases hr with h | h
    · rw [h]; exact Nat.coprime_one_left q
    · apply Nat.coprime_of_lt_minFac (by omega)
      have : (q : ℝ) < m.minFac := hqW.trans_lt (hWz.trans h)
      exact_mod_cast this
  have hAcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ A₀ →
      ∀ b ∈ KcThm16.AY N (k' + 1) lam Y, b.Coprime (q * N) :=
    fun q hq1 hqW => KcThm16Maj.AY_coprime hpos hsep hq1 (hqW.trans_lt hWexp)
  have hYk : Y ≤ N ^ (k' + 1) := KcThm16Maj.AY_le hpos hsep hne
  have hlogY : Real.log (4 * Y) ≤ 2 + (k' + 1) * Real.log N := by
    have h1 : Real.log (4 * (Y : ℝ)) = Real.log 4 + Real.log Y :=
      Real.log_mul (by norm_num) (by positivity)
    have h2 : Real.log (Y : ℝ) ≤ (k' + 1) * Real.log N := by
      have : (Y : ℝ) ≤ (N : ℝ) ^ (k' + 1) := by exact_mod_cast hYk
      have h3 := Real.log_le_log (by positivity) this
      rw [Real.log_pow] at h3
      push_cast at h3; exact h3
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
      KcThm16Maj.ker (KcThm16Maj.arcs (Real.log N ^ A₀) Y) ψ N Y t a' b' := fun _ _ _ => rfl
  have hQ : KcThm16.QmajY N (k' + 1) lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y =
      cL ^ 2 * KcThm16Maj.majorC (KcThm16Maj.arcs (Real.log N ^ A₀) Y) N Y
        (KcThm16.AY N (k' + 1) lam Y) I (Finset.Ioc c₂ d₂) η ψ u β := by
    unfold KcThm16.QmajY KcThm16Maj.majorC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_subset hIsub (fun m _ hm => by simp [hα0 m hm]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_subset hIsub (fun r _ hr => by simp [hα0 r hr]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsu, hker, hudef]
    field_simp
  set Et : ℝ := (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) * (Real.log N ^ A₀ * Cb * ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 +
    (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (256 * P ^ 3))) with hEt
  have hEt0 : 0 ≤ Et := by
    have : 0 ≤ P := by linarith
    positivity
  have hb : ∀ k : ℤ, ∀ θ ∈ KcThm16Maj.arcs (Real.log N ^ A₀) Y,
      KcThm16Maj.eng N (KcThm16.AY N (k' + 1) lam Y) I (Finset.Ioc c₂ d₂)
        (KcThm16Maj.phaseShift N Y (KcThm16Maj.etaW η Y) u β θ k) ≤
        (1 + |(k : ℝ)|) ^ 2 * Et :=
    fun k θ hθ => arc_energy_unif_16 rfl hBox hCb hη1 hpos hsep hP hexp2 hM (fun m => rfl) hα0 hIsub
      ha1 hb1 hIM hJM hu1 (fun n => (hβb n).trans hPC) hMN hD hY hK hM10 hM20 hL1 rfl
      hW1 hWN hP100 hP4 hZ0 (by rw [hcn]; exact hZU) hIcop hAcop hlogY hLsmall k θ hθ
  have hmn16 : ∀ b' ∈ KcThm16.AY N (k' + 1) lam Y, ∀ m ∈ I, ∀ n ∈ Finset.Ioc c₂ d₂,
      b' * m * n ≤ 16 * Y * N := by
    intro b' hb' m hm n hn
    have hb4 : b' ≤ 4 * Y := (Finset.mem_Icc.mp ((Finset.filter_subset _ _) hb')).2
    have hm2 : m ≤ 2 * M₁ := (Finset.mem_Ioc.mp (hIM hm)).2
    have hn2 : n ≤ 2 * M₂ := (Finset.mem_Ioc.mp (hJM hn)).2
    calc b' * m * n ≤ (4 * Y) * (2 * M₁) * (2 * M₂) :=
          Nat.mul_le_mul (Nat.mul_le_mul hb4 hm2) hn2
      _ = 16 * Y * (M₁ * M₂) := by ring
      _ ≤ 16 * Y * N := Nat.mul_le_mul_left (16 * Y) hMN
  have hmaj := hMaj N Y (KcThm16.AY N (k' + 1) lam Y) I (Finset.Ioc c₂ d₂) η u β
    (Real.log N ^ A₀) Et hW1 hN0 hY0 hmn16 hEt0 hb
  rw [hQ, norm_mul, norm_pow]
  have hcn' : ‖cL‖ = Real.log N ^ C := by
    rw [hcLdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLC]
  rw [hcn']
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY0
  calc (Real.log N ^ C) ^ 2 * ‖KcThm16Maj.majorC (KcThm16Maj.arcs (Real.log N ^ A₀) Y) N Y
        (KcThm16.AY N (k' + 1) lam Y) I (Finset.Ioc c₂ d₂) η ψ u β‖
      ≤ (Real.log N ^ C) ^ 2 * (Cψ * (Et * (16 * (Real.log N ^ A₀) ^ 3 / Y))) :=
        mul_le_mul_of_nonneg_left hmaj (by positivity)
    _ = ((M₁ : ℝ) * M₂) * Y * (Cψ * ((Real.log N ^ C) ^ 2 * (Real.log N ^ A₀ * Cb *
          ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (256 * P ^ 3))) *
          (16 * (Real.log N ^ A₀) ^ 3))) := by
        rw [hEt]; field_simp
    _ ≤ ((M₁ : ℝ) * M₂) * Y * (C' * Real.log N ^ (-E)) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- Uniform-in-weight sharp major-arc bound matching `KcThm16.prop33_sharp`,
holding for all `η : ℝ → ℝ` with `0 ≤ η x ≤ 1` without Lipschitz dependence on `η`. -/
theorem prop33_sharp_unif
    (θ₂ ζ : ℝ) (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (C E A₀ γ₀ : ℝ) (hC : 0 < C) (hE : 0 < E) (hA₀ : 0 < A₀) (_hγ₀ : 1 ≤ γ₀)
    (ψ : ℝ → ℝ) (hψ : KcThm16.IsCutoff ψ) :
    ∃ A₁ : ℝ, 0 < A₁ ∧
      ∀ k : ℕ, 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ → A₁ + 2 ≤ B₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ (η : ℝ → ℝ), (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
        ∀ lam : ℕ → ℝ, KcThm16.Family N k lam B₀ θ₂ →
        ∀ M₁ M₂ a b c₂ d₂ : ℕ, KcThm16.Ranges103 N δ γ₀ M₁ M₂ a b c₂ d₂ →
        ∀ α β : ℕ → ℂ, KcThm16.CoeffsRough N C ζ a b c₂ d₂ α β →
          GoldbachCor110.CondMFull N A₀ A₁ M₁ α →
          KcThm16.HypP N A₀ A₁ (lam 1) →
        ∀ Y : ℕ, 1 ≤ Y → (KcThm16.AY N k lam Y).Nonempty →
          ‖KcThm16.QmajY N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
            C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E) := by
  set D : ℝ := C + A₀ + 3 with hDdef
  set κ : ℝ := C + 3 * A₀ + 3 * D + E with hκdef
  set z : ℝ := C + 2 * A₀ + 3 * κ + 4 * D + E with hzdef
  set A₁ : ℝ := 2 * z + 4 * A₀ + 4 with hA₁def
  have hD0 : 0 < D := by rw [hDdef]; linarith
  have hκ0 : 0 < κ := by rw [hκdef]; linarith
  have hz0 : 0 < z := by rw [hzdef]; linarith
  have hA₁0 : 0 < A₁ := by rw [hA₁def]; linarith
  refine ⟨A₁, hA₁0, ?_⟩
  intro k hk B₀ hB₀2 hB₀A δ _hδc _hδc2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨Cb, hCb, hBox⟩ := KcThm16Maj.boxEst_exists
  obtain ⟨Cψ, hCψ, hMaj⟩ := KcThm16Maj.majEst_exists ψ hψ.1 hψ.2.2.1
  obtain ⟨C₃, hC₃, N₃, hτ⟩ := KcThm16Maj.tau_bound
  set ck : ℝ := 96 * ((k' : ℝ) + 4) with hckdef
  set L₀ : ℝ := max (max 5 (8 * C₃ * ((N₃ : ℝ) + 5))) (max ck ((2 * A₀ / ζ + 1) ^ (2 / ζ)))
    with hL₀def
  refine ⟨5120 * Cψ * Cb, by positivity, max (⌈Real.exp L₀⌉₊) (N₃ + 8), ?_⟩
  intro N _ hN η hη01 lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP Y hY hne
  set L := Real.log (N : ℝ) with hLdef
  have hN8 : N₃ + 8 ≤ N := (le_max_right _ _).trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLL₀ : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN)
    rw [hLdef, ← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hL5 : 5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀
  have hLC3 : 8 * C₃ * ((N₃ : ℝ) + 5) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
  have hLck : ck ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLL₀
  have hLζ : (2 * A₀ / ζ + 1) ^ (2 / ζ) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLL₀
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
    lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hL1 (by rw [hA₁def] at hB₀A; linarith)) hexpB
  have hlam1k : lam 1 ≤ L ^ θ₂ :=
    (KcThm16Maj.lam_ge_first hpos hsep (k' + 1) (by omega) le_rfl).trans hlamk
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
  have hL3 : L ^ (3 : ℝ) = L ^ 3 := by norm_cast
  obtain ⟨hP100, hP4⟩ := KcThm16Maj.P_facts hL5 (show 3 ≤ D by rw [hDdef]; linarith)
  have hPC : L ^ C ≤ L ^ D := Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [hDdef]; linarith)
  have hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * (L ^ D) ^ 3 := by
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
  have hLκ : 1 ≤ L ^ κ := Real.one_le_rpow hL1.le hκ0.le
  obtain ⟨hK1, hK2, hK0⟩ := KcThm16Maj.ceil_bounds hLκ
  have hZU : (L ^ C)⁻¹ * L ^ (-A₁) ≤ 1 / (L ^ z) ^ 2 := by
    rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0, one_div,
      ← Real.rpow_natCast (L ^ z) 2, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le]
    apply Real.rpow_le_rpow_of_exponent_le hL1.le
    rw [hA₁def]; push_cast; linarith
  have hLsmall : 96 * (3 + (k' + 1) * L) * L ^ (-A₁) ≤ 1 / (L ^ z) ^ 2 := by
    have h1 : 3 + ((k' : ℝ) + 1) * L ≤ ((k' : ℝ) + 4) * L := by nlinarith
    have h2 : 96 * (3 + ((k' : ℝ) + 1) * L) ≤ L * L := by
      have hck' : 96 * ((k' : ℝ) + 4) ≤ L := hLck
      calc 96 * (3 + ((k' : ℝ) + 1) * L) ≤ 96 * (((k' : ℝ) + 4) * L) := by gcongr
        _ = (96 * ((k' : ℝ) + 4)) * L := by ring
        _ ≤ L * L := mul_le_mul_of_nonneg_right hck' hL0.le
    have h3 : (L * L) * L ^ (-A₁) = L ^ (2 - A₁) := by
      rw [← pow_two L, ← Real.rpow_natCast L 2, ← Real.rpow_add hL0]
      congr 1
    have h4 : L ^ (2 - A₁) ≤ 1 / (L ^ z) ^ 2 := by
      rw [one_div, ← Real.rpow_natCast (L ^ z) 2, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le]
      apply Real.rpow_le_rpow_of_exponent_le hL1.le
      rw [hA₁def]; push_cast; linarith
    calc 96 * (3 + ((k' : ℝ) + 1) * L) * L ^ (-A₁)
        ≤ (L * L) * L ^ (-A₁) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL0.le _)
      _ = L ^ (2 - A₁) := h3
      _ ≤ 1 / (L ^ z) ^ 2 := h4
  have hfinal0 := KcThm16Maj.final_ineq (L := L) (C := C) (A₀ := A₀) (D := D) (κ := κ) (z := z)
    (E := E) (Cb := Cb) (K := (⌈L ^ κ⌉₊ : ℝ)) hL1.le hCb hK1 hK2 (by rw [hκdef]; ring)
    (by rw [hzdef]; ring) hD0.le hE.le
  have hfinal : Cψ * ((L ^ C) ^ 2 * (L ^ A₀ * Cb *
      ((⌈L ^ κ⌉₊ : ℝ) ^ 6 * (L ^ D) ^ 7 / (L ^ z) ^ 2 +
        (L ^ A₀ / (⌈L ^ κ⌉₊ : ℝ)) ^ 2 * (L ^ D) ^ 2 * (256 * (L ^ D) ^ 3))) *
      (16 * (L ^ A₀) ^ 3)) ≤ (5120 * Cψ * Cb) * L ^ (-E) := by
    calc Cψ * _ ≤ Cψ * (5120 * Cb * L ^ (-E)) := mul_le_mul_of_nonneg_left hfinal0 hCψ.le
      _ = (5120 * Cψ * Cb) * L ^ (-E) := by ring
  exact main_estimate_unif_16 (P := L ^ D) (Z := L ^ z) (K := ⌈L ^ κ⌉₊)
    hBox hCb hMaj hCψ hη01 hA₀ ⟨hlam1, hlamk, hsep⟩ hran hco hM hP hY hne hK0 hL1 hpos
    hWexp hWz hexp2 hWN hP100 hPC hP4 (by positivity) hD hZU hLsmall hfinal

/-- Bridge from `GoldbachCor110.small_twists_full` to the twisted rough Mobius coefficient
used in `WeightedBilinear`. -/
theorem condMFull_rough_twist {δ A₀ A₁ G₀ ζ : ℝ}
    (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hG : 0 < G₀) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (M₁ a₁ b₁ : ℕ), (N : ℝ) ^ δ ≤ (M₁ : ℝ) → M₁ ≤ N →
      M₁ < a₁ → b₁ ≤ 2 * M₁ →
      ∀ t : ℝ, |t| ≤ Real.log (N : ℝ) ^ G₀ →
        GoldbachCor110.CondMFull N A₀ A₁ M₁ (fun m =>
          (if m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
              ∀ p ∈ m.primeFactors, Real.exp (Real.log (N : ℝ) ^ ζ) < (p : ℝ)
            then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
            ((m : ℂ) ^ (Complex.I * (t : ℂ)))) := by
  filter_upwards [GoldbachCor110.small_twists_full hδ hhalf hA₀ hA₁ hG hζ hζ1] with N hs
  intro M₁ a₁ b₁ hM₁ hM₁N ha₁ hb₁ t ht
  have hbase := hs M₁ (a₁ - 1) b₁ hM₁ hM₁N (by omega) hb₁ t 0 ht le_rfl zero_le_one
  intro q _ _ χ hq u w hu hw
  convert hbase q χ hq u w hu hw using 2
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  unfold GoldbachPowers113.roughMobiusCoeff
  have hiff : (m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
      ∀ p ∈ m.primeFactors, Real.exp (Real.log (N : ℝ) ^ ζ) < (p : ℝ)) ↔
      (a₁ - 1 < m ∧ m ≤ b₁ ∧ Nat.Coprime m N ∧
      ∀ p ∈ m.primeFactors, Real.exp (Real.log (N : ℝ) ^ ζ) < (p : ℝ)) := by
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by omega, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by omega, h2⟩, h3, h4⟩
  dsimp only
  by_cases hcond : m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
      ∀ p ∈ m.primeFactors, Real.exp (Real.log (N : ℝ) ^ ζ) < (p : ℝ)
  · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
    simp only [Complex.ofReal_zero, Complex.cpow_zero, one_mul, neg_zero, zero_add, mul_comm Complex.I]
  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mpr h)), zero_mul]

end GoldbachCor112
