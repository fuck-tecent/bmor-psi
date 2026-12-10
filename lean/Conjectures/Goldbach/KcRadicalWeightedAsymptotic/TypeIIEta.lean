import Mathlib
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.WindowEta

namespace KcRadWAsym

open Complex Finset Filter
open scoped BigOperators Classical

noncomputable section

/-- Dyadic box overlap condition for the middle range `[u0 η N, v0 η N]`. -/
def BoxCanMeetEta (η : ℝ) (N M₁ M₂ : ℕ) : Prop :=
  KcSieveInterior.u0 η N ≤ 4 * M₁ * M₂ ∧ M₁ * M₂ ≤ N

theorem boxCanMeetEta_of_product {η : ℝ} (hη : 0 < η) {N M₁ M₂ d r : ℕ}
    (hd : d ∈ Finset.Ioc M₁ (2 * M₁)) (hr : r ∈ Finset.Ioc M₂ (2 * M₂))
    (hlo : KcSieveInterior.u0 η N ≤ d * r) (hhi : d * r ≤ KcSieveInterior.v0 η N) :
    BoxCanMeetEta η N M₁ M₂ := by
  obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.mp hd
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
  have hvN : KcSieveInterior.v0 η N ≤ N := by
    apply Nat.floor_le_of_le
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨?_, ?_⟩
  · calc KcSieveInterior.u0 η N ≤ d * r := hlo
      _ ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hd2 hr2
      _ = 4 * M₁ * M₂ := by ring
  · exact (Nat.mul_le_mul hd1.le hr1.le).trans (hhi.trans hvN)

theorem active_box_card_eta {η : ℝ} (hη : 0 < η) {N M R n : ℕ} (hM : 0 < M) (hR : 0 < R) :
    ((Finset.range n).filter (fun j => BoxCanMeetEta η N M (R * 2 ^ j))).card ≤
      Nat.ceil (4 / η) + 1 := by
  let A := (Finset.range n).filter (fun j => BoxCanMeetEta η N M (R * 2 ^ j))
  change A.card ≤ Nat.ceil (4 / η) + 1
  by_cases hA : A.Nonempty
  · let j₀ := A.min' hA
    have hj₀ : j₀ ∈ A := A.min'_mem hA
    have hlo₀ : KcSieveInterior.u0 η N ≤ 4 * M * (R * 2 ^ j₀) := (Finset.mem_filter.mp hj₀).2.1
    have hsub : A ⊆ Finset.Icc j₀ (j₀ + Nat.ceil (4 / η)) := by
      intro j hj
      have hjge : j₀ ≤ j := A.min'_le j hj
      have htop : M * (R * 2 ^ j) ≤ N := (Finset.mem_filter.mp hj).2.2
      have hNpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos hM (Nat.mul_pos hR (Nat.two_pow_pos j))) htop
      have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have hηN : η * (N : ℝ) ≤ (4 * M * (R * 2 ^ j₀) : ℝ) := by
        have h1 : η * (N : ℝ) ≤ (KcSieveInterior.u0 η N : ℝ) := Nat.le_ceil _
        have h2 : (KcSieveInterior.u0 η N : ℝ) ≤ ((4 * M * (R * 2 ^ j₀) : ℕ) : ℝ) := by
          exact_mod_cast hlo₀
        push_cast at h2; linarith
      have hmul : 2 ^ (j - j₀) * (M * (R * 2 ^ j₀)) = M * (R * 2 ^ j) := by
        have : j₀ + (j - j₀) = j := Nat.add_sub_of_le hjge
        calc 2 ^ (j - j₀) * (M * (R * 2 ^ j₀))
            = M * (R * (2 ^ j₀ * 2 ^ (j - j₀))) := by ring
          _ = M * (R * 2 ^ (j₀ + (j - j₀))) := by rw [← pow_add]
          _ = M * (R * 2 ^ j) := by rw [this]
      have hpow_le : ((2 ^ (j - j₀) : ℕ) : ℝ) * (4 * M * (R * 2 ^ j₀)) ≤ 4 * (N : ℝ) := by
        have h1 : 4 * (2 ^ (j - j₀) * (M * (R * 2 ^ j₀))) ≤ 4 * N := by
          rw [hmul]; omega
        have h2 : ((4 * (2 ^ (j - j₀) * (M * (R * 2 ^ j₀))) : ℕ) : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by
          exact_mod_cast h1
        push_cast at h2 ⊢; linarith
      have h2d : ((2 ^ (j - j₀) : ℕ) : ℝ) ≤ 4 / η := by
        have h1 : ((2 ^ (j - j₀) : ℕ) : ℝ) * (η * (N : ℝ)) ≤ 4 * (N : ℝ) :=
          (mul_le_mul_of_nonneg_left hηN (by positivity)).trans hpow_le
        have h2 : ((2 ^ (j - j₀) : ℕ) : ℝ) * η ≤ 4 := by nlinarith only [h1, hN0]
        exact (le_div_iff₀ hη).mpr h2
      have hdj : (j - j₀ : ℝ) ≤ 4 / η := by
        have hlt : j - j₀ ≤ 2 ^ (j - j₀) := (Nat.lt_two_pow_self (n := j - j₀)).le
        exact (by exact_mod_cast hlt : (j - j₀ : ℝ) ≤ ((2 ^ (j - j₀) : ℕ) : ℝ)).trans h2d
      have hdj_nat : j - j₀ ≤ Nat.ceil (4 / η) := by
        exact_mod_cast hdj.trans (Nat.le_ceil _)
      exact Finset.mem_Icc.mpr ⟨hjge, by omega⟩
    exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]; omega

theorem typeII_GfB_eq_zero {ζ B : ℝ} {N k : ℕ} (hA : ABGood ζ B N k) (c : ℕ → ℂ)
    (hc0 : ∀ n, ¬ Nat.Coprime n N → c n = 0) (v : ℕ) (hv : v ≤ N) (hcop : ¬ Nat.Coprime v N) :
    GfB B N k c (N - v) = 0 := by
  rw [GfB_eq_sum_AsetB]
  suffices hsum : ∑ a ∈ (AsetB B N k).filter (fun a => a ∣ N - v), c ((N - v) / a) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨haA, hdvd⟩ := Finset.mem_filter.mp ha
  apply hc0
  intro hq
  apply hcop
  have haN : Nat.Coprime a N := hA.cop a haA
  have hprod : Nat.Coprime (a * ((N - v) / a)) N := haN.mul_left hq
  rw [Nat.mul_div_cancel' hdvd] at hprod
  exact (Nat.coprime_self_sub_left hv).mp hprod

theorem typeII_FcB_eq_zero {ζ B : ℝ} {N k : ℕ} (hA : ABGood ζ B N k) (η : ℝ) (c : ℕ → ℂ)
    (hc0 : ∀ n, ¬ Nat.Coprime n N → c n = 0) (v : ℕ) (hv : v ≤ N) (hcop : ¬ Nat.Coprime v N) :
    FcB B η N k c v = 0 := by
  unfold FcB
  split_ifs
  · exact typeII_GfB_eq_zero hA c hc0 v hv hcop
  · rfl

/-- The normalized dyadic bilinear box for `B` and `η`. -/
def bilinearBoxB (ζ B η : ℝ) (N k M R : ℕ) (c β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ioc M (2 * M),
    (if m = 1 ∨ KcSieveInterior.zz ζ N < (m.minFac : ℝ) then
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
    (if Nat.Coprime m N then (1 : ℂ) else 0) *
    ∑ r ∈ (Finset.Ioc R (2 * R)).filter
        (fun r => Nat.Coprime r N ∧ KcSieveInterior.u0 η N ≤ m * r ∧ m * r ≤ KcSieveInterior.v0 η N),
      β r * GfB B N k c (N - m * r)

theorem typeII_normalized_box_B_eq {ζ B η : ℝ} (hη : 0 < η) {N k M R : ℕ} (hN : 2 ≤ N)
    (hA : ABGood ζ B N k) (c : ℕ → ℂ) (hc0 : ∀ n, ¬ Nat.Coprime n N → c n = 0) :
    (∑ d ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
      KcSieveInterior.nu (KcSieveInterior.zz ζ N) d * KcSieveInterior.cV (KcSieveInterior.V0 N) r *
        KcSieveInterior.Rz (KcSieveInterior.zz ζ N) r * FcB B η N k c (d * r)) =
    (Real.log (N : ℝ) : ℂ) * bilinearBoxB ζ B η N k M R c (KcRadWAsym.Loc.vaughanBeta ζ N R) := by
  have hvN : KcSieveInterior.v0 η N ≤ N := by
    apply Nat.floor_le_of_le
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hL : (Real.log (N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by exact_mod_cast show 1 < N by omega)).ne'
  unfold bilinearBoxB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmpos : 0 < m := (Finset.mem_Ioc.mp hm).1.pos
  have hnu : KcSieveInterior.nu (KcSieveInterior.zz ζ N) m =
      if m = 1 ∨ KcSieveInterior.zz ζ N < (m.minFac : ℝ) then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 :=
    KcRadWAsym.Loc.typeII_nu_eq (KcSieveInterior.zz ζ N) m
  rw [← hnu, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
  have hLHS : ∑ r ∈ Finset.Ioc R (2 * R),
      KcSieveInterior.nu (KcSieveInterior.zz ζ N) m * KcSieveInterior.cV (KcSieveInterior.V0 N) r *
        KcSieveInterior.Rz (KcSieveInterior.zz ζ N) r * FcB B η N k c (m * r) =
      ∑ r ∈ Finset.Ioc R (2 * R),
        (Real.log (N : ℝ) : ℂ) * (KcSieveInterior.nu (KcSieveInterior.zz ζ N) m *
          (if Nat.Coprime m N then (1 : ℂ) else 0) *
          if Nat.Coprime r N ∧ KcSieveInterior.u0 η N ≤ m * r ∧ m * r ≤ KcSieveInterior.v0 η N then
            KcRadWAsym.Loc.vaughanBeta ζ N R r * GfB B N k c (N - m * r) else 0) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hRr, hrR⟩ := Finset.mem_Ioc.mp hr
    by_cases hwin : KcSieveInterior.u0 η N ≤ m * r ∧ m * r ≤ KcSieveInterior.v0 η N
    · have hmrN : m * r ≤ N := hwin.2.trans hvN
      have hrN : r ≤ N := (Nat.le_mul_of_pos_left r hmpos).trans hmrN
      by_cases hcop : Nat.Coprime m N ∧ Nat.Coprime r N
      · have hcond : Nat.Coprime r N ∧ KcSieveInterior.u0 η N ≤ m * r ∧ m * r ≤ KcSieveInterior.v0 η N :=
          ⟨hcop.2, hwin⟩
        have hvb : R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ r ≤ N := ⟨hRr, hrR, hcop.2, hrN⟩
        simp only [FcB, ite_eq_left hwin, ite_eq_left hcop.1, ite_eq_left hcond,
          KcRadWAsym.Loc.vaughanBeta, ite_eq_left hvb]
        field_simp [hL]
      · have hnotcop : ¬ Nat.Coprime (m * r) N := fun h => hcop ⟨h.coprime_mul_right, h.coprime_mul_left⟩
        have hzero : FcB B η N k c (m * r) = 0 := typeII_FcB_eq_zero hA η c hc0 (m * r) hmrN hnotcop
        rw [hzero, mul_zero]
        by_cases hmcop : Nat.Coprime m N
        · have hrcop : ¬ Nat.Coprime r N := fun h => hcop ⟨hmcop, h⟩
          simp [hmcop, hrcop]
        · simp [hmcop]
    · simp only [FcB, if_neg hwin, mul_zero]
      have hcond : ¬ (Nat.Coprime r N ∧ KcSieveInterior.u0 η N ≤ m * r ∧ m * r ≤ KcSieveInterior.v0 η N) :=
        fun h => hwin h.2
      simp [hcond]
  rw [hLHS]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

private theorem norm_active_box_sum_eta {η : ℝ} (hη : 0 < η) {N D R n : ℕ}
    (hD : 0 < D) (hR : 0 < R) {Bnd : ℝ} (hBnd : 0 ≤ Bnd) (F : ℕ → ℕ → ℂ)
    (hzero : ∀ i j, ¬ BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j) → F i j = 0)
    (hbound : ∀ i j, BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j) → ‖F i j‖ ≤ Bnd) :
    ‖∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j‖ ≤
      ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * (n : ℝ) * Bnd := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range n, ‖∑ j ∈ Finset.range n, F i j‖
      ≤ ∑ _i ∈ Finset.range n, ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * Bnd := by
        refine Finset.sum_le_sum fun i _ => ?_
        let A := (Finset.range n).filter (fun j => BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j))
        have hA : (A.card : ℝ) ≤ ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) := by
          exact_mod_cast active_box_card_eta hη (Nat.mul_pos hD (Nat.two_pow_pos i)) hR
        have hsum : ∑ j ∈ Finset.range n, F i j = ∑ j ∈ A, F i j := by
          dsimp only [A]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j)
          · rw [if_pos hj]
          · rw [if_neg hj, hzero i j hj]
        rw [hsum]
        calc ‖∑ j ∈ A, F i j‖ ≤ ∑ j ∈ A, ‖F i j‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ A, Bnd := Finset.sum_le_sum fun j hj => hbound i j (Finset.mem_filter.mp hj).2
          _ = (A.card : ℝ) * Bnd := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * Bnd := mul_le_mul_of_nonneg_right hA hBnd
    _ = ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * (n : ℝ) * Bnd := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem typeII_T3_of_window_eta {B η W σ τ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hB : 2 ≤ B) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hW : 0 < W) (hτ : 0 < τ)
    (hE : 0 ≤ (544 / 100 : ℝ) / 2 + σ / 2 - 1 / 200 - τ)
    (c : ℕ → ℕ → ℂ) (hc : ∀ N n, ‖c N n‖ ≤ 1)
    (hc0 : ∀ N n, ¬ Nat.Coprime n N → c N n = 0)
    (hms : ∀ᶠ N : ℕ in atTop, KcThm26.MinRed.CoeffMeanSquare N (c N) W σ)
    (hwin : ∃ B₀ : ℝ, 2 ≤ B₀ ∧ B₀ ≤ B ∧
      ∀ δ η' W' σ' τ' : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < η' → η' ≤ 1 / 2 → 0 < W' → 0 < τ' →
      0 ≤ (544 / 100 : ℝ) / 2 + σ' / 2 - 1 / 200 - τ' →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ (99 / 100 : ℝ))
      ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ (1 / 100 : ℝ) →
        (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
        lam k ≤ 1 * L ^ (1 / 200 : ℝ) →
      let G := KcThm26.MinRed.fixedKDivisorWeight N k lam
      ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) → M₁ * M₂ ≤ N →
      ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
      ∀ u v : ℕ, η' * (N : ℝ) ≤ (u : ℝ) → (v : ℝ) ≤ (1 - η') * (N : ℝ) →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
        (∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ (n = 1 ∨ z < (n.minFac : ℝ))) →
      ∀ c' : ℕ → ℂ, (∀ n, ‖c' n‖ ≤ 1) → KcThm26.MinRed.CoeffMeanSquare N c' W' σ' →
        ‖∑ m ∈ Ioc a b,
            (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
            (if Nat.Coprime m N then (1 : ℂ) else 0) *
            ∑ n ∈ (Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
              β n * G c' (N - m * n)‖ ≤ C₀ * (N : ℝ) * L ^ (-((544 / 100 : ℝ) / 2 + σ' / 2 - 1 / 200 - τ'))) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
      ‖KcSieveInterior.T3 (99 / 100) N (FcB B η N k (c N))‖ ≤
        K * (N : ℝ) * Real.log (N : ℝ) ^ (-(((544 / 100 : ℝ) / 2 + σ / 2 - 1 / 200 - τ) - 2)) := by
  obtain ⟨B₀, _, hB₀B, hw⟩ := hwin
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := hw (1 / 20) η W σ τ (by norm_num) (by norm_num) hη (by linarith) hW hτ hE
  obtain ⟨N₂, hN₂⟩ := KcRadWAsym.Loc.typeII_eventually
  obtain ⟨N₃, hN₃⟩ := eventually_log_log_le_rpow ((7 : ℝ) ^ (k - 1) * B) (1 / 200) (by norm_num)
  obtain ⟨N₄, hN₄⟩ := KcRadWAsym.Loc.aFacts_eventually_log_gt 1
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp hms
  let a := (544 / 100 : ℝ) / 2 + σ / 2 - 1 / 200 - τ
  refine ⟨3 * ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * C₀, by positivity,
    max (max N₁ N₂) (max (max N₃ N₄) N₅), fun N hN _ hG => ?_⟩
  have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNN₃ : N₃ ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hNN₄ : N₄ ≤ N := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hNN₅ : N₅ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hN2, hD, hR, hL3⟩ := hN₂ N hNN₂
  have hL1 := hN₄ N hNN₄
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 1 ≤ N by omega
  have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  let D := KcSieveInterior.D0 N
  let R := KcSieveInterior.R0 N
  let n := Nat.log 2 N + 1
  have hDpos : 0 < D := by exact_mod_cast (hpow.trans hD : (1 : ℝ) ≤ D)
  have hRpos : 0 < R := by exact_mod_cast (hpow.trans hR : (1 : ℝ) ≤ R)
  have hvN : KcSieveInterior.v0 η N ≤ N := by
    apply Nat.floor_le_of_le; nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hsize : N < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num) N
  let f : ℕ → ℕ → ℂ := fun d r =>
    KcSieveInterior.nu (KcSieveInterior.zz (99 / 100) N) d *
      KcSieveInterior.cV (KcSieveInterior.V0 N) r *
      KcSieveInterior.Rz (KcSieveInterior.zz (99 / 100) N) r * FcB B η N k (c N) (d * r)
  have hvanish : ∀ d r, 1 ≤ d → 1 ≤ r → (N < d ∨ N < r) → f d r = 0 := by
    intro d r hd hr h
    have hdr : N < d * r := h.elim
      (fun h' => h'.trans_le (Nat.le_mul_of_pos_right d hr))
      (fun h' => h'.trans_le (Nat.le_mul_of_pos_left r hd))
    have hout : ¬ (KcSieveInterior.u0 η N ≤ d * r ∧ d * r ≤ KcSieveInterior.v0 η N) :=
      fun hh => (not_le.mpr hdr) (hh.2.trans hvN)
    simp only [f, FcB, if_neg hout, mul_zero]
  let F : ℕ → ℕ → ℂ := fun i j => ∑ d ∈ Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
    ∑ r ∈ Ioc (R * 2 ^ j) (2 * (R * 2 ^ j)), f d r
  have hT : KcSieveInterior.T3 (99 / 100) N (FcB B η N k (c N)) =
      ∑ i ∈ range n, ∑ j ∈ range n, F i j :=
    KcRadWAsym.Loc.typeII_sum_dyadic2 f D R N n (hsize.le.trans (Nat.le_mul_of_pos_left _ hDpos))
      (hsize.le.trans (Nat.le_mul_of_pos_left _ hRpos)) hvanish
  have hzero : ∀ i j, ¬ BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j) → F i j = 0 := by
    intro i j hij; refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
    have hout : ¬ (KcSieveInterior.u0 η N ≤ d * r ∧ d * r ≤ KcSieveInterior.v0 η N) :=
      fun hh => hij (boxCanMeetEta_of_product hη hd hr hh.1 hh.2)
    simp only [f, FcB, if_neg hout, mul_zero]
  have hlam1 : B₀ * Real.log (Real.log (N : ℝ)) ≤ polyLam B N 1 := by
    rw [polyLam_one]
    exact mul_le_mul_of_nonneg_right hB₀B (Real.log_pos hL1).le
  have hlamSmall : polyLam B N k ≤ 1 * Real.log (N : ℝ) ^ (1 / 200 : ℝ) := by
    rw [one_mul, polyLam_eq]; exact hN₃ N hNN₃
  have hlamk : polyLam B N k ≤ Real.log (N : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 : polyLam B N k ≤ Real.log (N : ℝ) ^ (1 / 200 : ℝ) := by simpa [one_mul] using hlamSmall
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num))
  have hlam7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * polyLam B N i ≤ polyLam B N (i + 1) :=
    fun i hi _ => (polyLam_succ B N i hi).ge
  have hF : ∀ i j, BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j) →
      ‖F i j‖ ≤ Real.log (N : ℝ) * (C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-a)) := by
    intro i j hij
    have hi : (N : ℝ) ^ (1 / 20 : ℝ) ≤ ((D * 2 ^ i : ℕ) : ℝ) :=
      hD.trans (by exact_mod_cast Nat.le_mul_of_pos_right D (Nat.two_pow_pos i))
    have hj : (N : ℝ) ^ (1 / 20 : ℝ) ≤ ((R * 2 ^ j : ℕ) : ℝ) :=
      hR.trans (by exact_mod_cast Nat.le_mul_of_pos_right R (Nat.two_pow_pos j))
    have hu : η * (N : ℝ) ≤ (KcSieveInterior.u0 η N : ℝ) := Nat.le_ceil _
    have hv : (KcSieveInterior.v0 η N : ℝ) ≤ (1 - η) * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg N))
    have hbox := hN₁ N hNN₁ (polyLam B N) hlam1 hlamk hlam7 hlamSmall
      (D * 2 ^ i) (R * 2 ^ j) hi hj hij.2 (D * 2 ^ i) (2 * (D * 2 ^ i)) le_rfl le_rfl
      (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N) hu hv
      (KcRadWAsym.Loc.vaughanBeta (99 / 100) N (R * 2 ^ j))
      (fun r => KcRadWAsym.Loc.vaughanBeta_norm_le_one hN2 (R * 2 ^ j) r)
      (fun _ hr => KcRadWAsym.Loc.vaughanBeta_support hr)
      (c N) (hc N) (hN₅ N hNN₅)
    have hbox' : ‖bilinearBoxB (99 / 100) B η N k (D * 2 ^ i) (R * 2 ^ j) (c N)
        (KcRadWAsym.Loc.vaughanBeta (99 / 100) N (R * 2 ^ j))‖ ≤
        C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-a) := by
      convert hbox using 2
      unfold bilinearBoxB KcSieveInterior.zz KcSieveParameters.cutoff
      simp_rw [GfB_eq_fixedKDivisorWeight]
    dsimp only [F, f]
    rw [typeII_normalized_box_B_eq hη hN2 hG (c N) (hc0 N), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hLp.le]
    exact mul_le_mul_of_nonneg_left hbox' hLp.le
  have hcount : (n : ℝ) ≤ 3 * Real.log (N : ℝ) := KcRadWAsym.Loc.typeII_count N hN2 hL3
  have hpow' : Real.log (N : ℝ) * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-a)) =
      Real.log (N : ℝ) ^ (-(a - 2)) := by
    calc Real.log (N : ℝ) * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-a))
        = (Real.log (N : ℝ) ^ (1 : ℝ) * Real.log (N : ℝ) ^ (1 : ℝ)) * Real.log (N : ℝ) ^ (-a) := by
            simp [Real.rpow_one, mul_assoc]
      _ = Real.log (N : ℝ) ^ (-(a - 2)) := by
            rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]; congr 1; ring
  rw [hT]
  calc ‖∑ i ∈ range n, ∑ j ∈ range n, F i j‖
      ≤ ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * (n : ℝ) *
          (Real.log (N : ℝ) * (C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-a))) :=
        norm_active_box_sum_eta hη hDpos hRpos (by positivity) F hzero hF
    _ ≤ ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * (3 * Real.log (N : ℝ)) *
          (Real.log (N : ℝ) * (C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-a))) := by gcongr
    _ = 3 * ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(a - 2)) := by
        rw [← hpow']; ring

/-- Main Type II theorem for any fixed `k ≥ 8`: one `B ≥ 12` depending only on `k` gives
power-of-log savings for both `c1` (`L^{-1.21}`) and `c2` (`L^{-0.71}`) on every middle range `η ∈ (0, 1/4]`. -/
theorem exists_B_typeII_k8 (k : ℕ) (hk : 8 ≤ k) :
    ∃ B : ℝ, 12 ≤ B ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      (∃ K₁ : ℝ, 0 < K₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
        ‖KcSieveInterior.T3 (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N))‖ ≤
          K₁ * (N : ℝ) * Real.log (N : ℝ) ^ (-(121 / 100 : ℝ))) ∧
      (∃ K₂ : ℝ, 0 < K₂ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
        ‖KcSieveInterior.T3 (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N))‖ ≤
          K₂ * (N : ℝ) * Real.log (N : ℝ) ^ (-(71 / 100 : ℝ))) := by
  obtain ⟨B₀, hB₀2, hw⟩ := fixedK_window_for_k8 k hk
  refine ⟨max 12 B₀, le_max_left _ _, fun η hη hη4 => ⟨?_, ?_⟩⟩
  · have hms1 : ∀ᶠ N : ℕ in atTop,
        KcThm26.MinRed.CoeffMeanSquare N (KcSieveInterior.c1 N) (2 * (Real.log 4 + 1)) 1 :=
      KcRadWAsym.Loc.eventually_c1_mean_square.mono fun N hN U hU _ => by
        simpa [Real.rpow_neg_one, div_eq_mul_inv] using hN U hU
    have h1 := typeII_T3_of_window_eta (B := max 12 B₀) (η := η) (W := 2 * (Real.log 4 + 1))
      (σ := 1) (τ := 1 / 200) (k := k) (by omega) ((by norm_num : (2 : ℝ) ≤ 12).trans (le_max_left _ _))
      hη hη4 (by have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num); positivity) (by norm_num) (by norm_num)
      KcSieveInterior.c1 KcRadWAsym.Loc.c1_norm_le_one KcRadWAsym.Loc.c1_eq_zero_of_not_coprime
      hms1 ⟨B₀, hB₀2, le_max_right _ _, hw⟩
    have hexp1 : -(((544 / 100 : ℝ) / 2 + 1 / 2 - 1 / 200 - 1 / 200) - 2) = -(121 / 100 : ℝ) := by norm_num
    rwa [hexp1] at h1
  · have hms2 : ∀ᶠ N : ℕ in atTop,
        KcThm26.MinRed.CoeffMeanSquare N (KcSieveInterior.c2 N) 1 0 :=
      Eventually.of_forall fun N U _ _ => by simpa using KcRadWAsym.Loc.c2_mean_square N U
    have h2 := typeII_T3_of_window_eta (B := max 12 B₀) (η := η) (W := 1)
      (σ := 0) (τ := 1 / 200) (k := k) (by omega) ((by norm_num : (2 : ℝ) ≤ 12).trans (le_max_left _ _))
      hη hη4 one_pos (by norm_num) (by norm_num)
      KcSieveInterior.c2 KcRadWAsym.Loc.c2_norm_le_one KcRadWAsym.Loc.c2_eq_zero_of_not_coprime
      hms2 ⟨B₀, hB₀2, le_max_right _ _, hw⟩
    have hexp2 : -(((544 / 100 : ℝ) / 2 + 0 / 2 - 1 / 200 - 1 / 200) - 2) = -(71 / 100 : ℝ) := by norm_num
    rwa [hexp2] at h2

end

end KcRadWAsym
