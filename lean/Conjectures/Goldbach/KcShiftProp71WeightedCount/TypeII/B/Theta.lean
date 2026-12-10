import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Decomp
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Fourier
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.SideConc

/-! Block H-B, the bound on one point `θ` of the arc of `j/q` (Steps 1 to 7 of Section 4),
with all the analytic inputs as hypotheses: `|G(θ)| ≤ Q⁴ (C_ρ/|Ξ|) (K_s + 2(Λ/x)² K_b) π Λ`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-- The bound `K_b` for all `σ`. -/
def KbF (CB T U S : ℝ) : ℝ := CB ^ 2 * (80 * (T + U) * S)

/-- The bound `K_s` for `|σ| ≤ x`. -/
def KsF (x CB T U S ρ KM KN : ℝ) : ℝ :=
  CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (T + U) * S) + ρ ^ 2 * (80 * (T + U) * S) + CB ^ 2 * KM ^ 2 * KN

lemma AY_range {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {Y b : ℕ} (hb : b ∈ AY x N k lam Y) :
    Y ≤ b ∧ b ≤ 4 * Y ∧ 0 < b := by
  classical
  unfold AY at hb
  rw [mem_filter, mem_Icc] at hb
  exact ⟨hb.1.1, hb.1.2, Nat.pos_of_ne_zero hb.2.1.ne_zero⟩

lemma star_dpoly (I : Finset ℕ) (hI : ∀ n ∈ I, 0 < n) (α : ℕ → ℂ) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (τ : ℝ) :
    ‖∑ m ∈ I, star (α m) * χ (m : ZMod Q) * (m : ℂ) ^ (Complex.I * (τ : ℂ))‖ =
      ‖∑ m ∈ I, α m * χ⁻¹ (m : ZMod Q) * (m : ℂ) ^ (Complex.I * ((-τ : ℝ) : ℂ))‖ := by
  rw [← norm_star, star_sum]
  refine congr_arg norm (sum_congr rfl fun m hm => ?_)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hI m hm
  rw [star_mul, star_mul, star_star, MulChar.star_apply', mul_comm]
  have := star_cpowI hm0 τ
  simp only [Complex.ofReal_natCast] at this
  rw [this]
  ring

theorem theta_bound (x : ℝ) (hx : 2 ≤ x) {N : ℤ} (hN : N ≠ 0) (k : ℕ) (lam : ℕ → ℝ)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (h : ℕ → ℂ) (hh : ∀ a, ‖h a‖ ≤ 1)
    {M₁ M₂ a b c₂ d₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁)
    (hc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂) (α β : ℕ → ℂ) {K : ℝ} (hK0 : 0 ≤ K)
    (hα : ∀ m, ‖α m‖ ≤ K) (hβ : ∀ n, ‖β n‖ ≤ K) {Y : ℕ} (hY : 0 < Y)
    {CB : ℝ} (hCB0 : 0 ≤ CB)
    (hCB : ∀ wB : ℕ → ℂ, (∀ b, ‖wB b‖ ≤ 1) → ∀ τ : ℝ,
      ‖∑ b ∈ AY x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ CB)
    {ρ mT : ℝ} (hρ : 0 ≤ ρ)
    (hExc : ∀ wB : ℕ → ℂ, (∀ b, ‖wB b‖ ≤ 1) → (∀ b, ¬ (Y ≤ b ∧ b ≤ 4 * Y) → wB b = 0) →
      ∀ s : ℝ, volume.real (excSet x s ρ
        (fun τ => ∑ b ∈ AY x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ)))) ≤ mT)
    {KM : ℝ} (hKM : 0 ≤ KM) {Qmax : ℝ}
    (hdstar : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), (Q : ℝ) ≤ Qmax →
      ∀ t : ℝ, |t| ≤ x ^ 3 →
        ‖∑ m ∈ Finset.Ioc a b, α m * χ (m : ZMod Q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ KM)
    {KN : ℝ}
    (hLS : ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ K) → ∀ T₀ : ℝ, ∀ E : Set ℝ, MeasurableSet E →
      E ⊆ Set.Icc T₀ (T₀ + 5 * x ^ 2) → volume.real E ≤ mT →
        ∫ τ in E, ‖∑ n ∈ Ioc c₂ d₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤ KN)
    (C31 : ℝ) (hC31 : 0 < C31)
    (hdiv : ∀ y : ℝ, 3 ≤ y →
      ∑ u ∈ Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤ C31 * y * Real.log y ^ 3)
    (θ : ℝ) {q : ℕ} (hq : 0 < q) (j : ℤ) (hQmax : ((N.natAbs * q : ℕ) : ℝ) ≤ Qmax)
    (hbU : ∀ b' ∈ AY x N k lam Y, Nat.Coprime b' (N.natAbs * q))
    (hmU : ∀ m, α m ≠ 0 → Nat.Coprime m (N.natAbs * q))
    (F : ℝ × ℝ → ℂ) (hFc : Continuous F) (hFi : Integrable F) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hrep : ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      Kf ψ (((M₁ * M₂ : ℕ) : ℝ) / N) ((θ - (j : ℝ) / q) * Y) w w' =
        ∫ p : ℝ × ℝ, F p * ((w : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
          ((w' : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)))
    {Λ Ξa : ℝ} (hΛ : Λ = 1 + |(θ - (j : ℝ) / q) * Y|) (hΞa : Ξa = |((M₁ * M₂ : ℕ) : ℝ) / N|)
    (hΞ1 : 1 ≤ Ξa)
    (hFb : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤ Cρ / Ξa * wt Λ 0 (τ₁ + τ₂) * wt (Λ * Ξa) 0 (τ₁ - τ₂))
    (hTx : Λ * Ξa / 2 ≤ x ^ 2) (hΛx : Λ ≤ x) :
    ‖Gθ x N k lam η ψ h (Ioc a b) (Ioc c₂ d₂) α β Y θ‖ ≤
      ((N.natAbs * q : ℕ) : ℝ) ^ 4 * (Cρ / Ξa * ((KsF x CB (Λ * Ξa / 2) ((4 * M₁ * M₂ : ℕ) : ℝ)
          (K ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3))
          ρ KM KN +
        2 * (Λ / x) ^ 2 * KbF CB (Λ * Ξa / 2) ((4 * M₁ * M₂ : ℕ) : ℝ)
          (K ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3))) *
        (Λ * Real.pi))) := by
  set Q := N.natAbs * q with hQ
  have : NeZero Q := ⟨by rw [hQ]; exact Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hN) hq.ne'⟩
  set Xr : ℝ := ((M₁ * M₂ : ℕ) : ℝ) with hXr
  have hXr0 : 0 < Xr := by rw [hXr]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith [abs_nonneg ((θ - (j : ℝ) / q) * Y)]
  have hΛ0 : 0 < Λ := by linarith
  have hT₂ : 0 < Λ * Ξa := by positivity
  -- the coefficients of the characters
  choose A hA1 hA2 using fun (c : ZMod Q) (n : ℕ) =>
    unit_expand Q (fun u => if u * (n : ZMod Q) = c then (1 : ℂ) else 0)
      (fun z => by split_ifs <;> simp)
  have hbU' : ∀ b' ∈ AY x N k lam Y, IsUnit (b' : ZMod Q) :=
    fun b' hb' => (ZMod.isUnit_iff_coprime b' Q).mpr (hbU b' hb')
  have hmU' : ∀ m ∈ Ioc a b, α m ≠ 0 → IsUnit (m : ZMod Q) :=
    fun m _ hm => (ZMod.isUnit_iff_coprime m Q).mpr (hmU m hm)
  have hposS : ∀ b' ∈ AY x N k lam Y, 0 < b' := fun b' hb' => (AY_range hb').2.2
  have hpos₁ : ∀ m ∈ Ioc a b, 0 < m := fun m hm => by have := (mem_Ioc.mp hm).1; omega
  have hpos₂ : ∀ n ∈ Ioc c₂ d₂, 0 < n := fun n hn => by have := (mem_Ioc.mp hn).1; omega
  -- the range of w
  have hwr : ∀ b' ∈ AY x N k lam Y, ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂,
      1 ≤ wfun Y Xr b' m n ∧ wfun Y Xr b' m n ≤ 16 := by
    intro b' hb' m hm n hn
    obtain ⟨h1, h2, _⟩ := AY_range hb'
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    unfold wfun
    rw [hXr, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · have : Y * (M₁ * M₂) ≤ b' * m * n := by
        calc Y * (M₁ * M₂) = Y * M₁ * M₂ := by ring
          _ ≤ b' * m * n := Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega)
      have : ((Y * (M₁ * M₂) : ℕ) : ℝ) ≤ ((b' * m * n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢
      linarith
    · have : b' * m * n ≤ 16 * (Y * (M₁ * M₂)) := by
        calc b' * m * n ≤ (4 * Y) * (2 * M₁) * (2 * M₂) :=
              Nat.mul_le_mul (Nat.mul_le_mul h2 (by omega)) (by omega)
          _ = 16 * (Y * (M₁ * M₂)) := by ring
      have : ((b' * m * n : ℕ) : ℝ) ≤ ((16 * (Y * (M₁ * M₂)) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢
      linarith
  have hK : ∀ b' ∈ AY x N k lam Y, ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂,
      ∀ a' ∈ AY x N k lam Y, ∀ r ∈ Ioc a b, ∀ s ∈ Ioc c₂ d₂,
      Kf ψ (Xr / N) ((θ - (j : ℝ) / q) * Y) (wfun Y Xr b' m n) (wfun Y Xr a' r s) =
        ∫ p : ℝ × ℝ, F p * ((wfun Y Xr b' m n : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
          ((wfun Y Xr a' r s : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)) := by
    intro b' hb' m hm n hn a' ha' r hr s hs
    obtain ⟨w1, w2⟩ := hwr b' hb' m hm n hn
    obtain ⟨w1', w2'⟩ := hwr a' ha' r hr s hs
    exact hrep _ _ w1 w2 w1' w2'
  have hdec := G_decomp x hN k lam η ψ h (Ioc a b) (Ioc c₂ d₂) α β hY θ hq j Q hQ A hA2 hbU' hmU'
    hXr0 F hFi hK ⟨hposS, hpos₁, hpos₂⟩
  rw [hdec]
  -- bounds for the coefficients
  have hηb : ∀ u, ‖((η u : ℝ) : ℂ)‖ ≤ 1 := fun u => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη.2.2 u).1]; exact (hη.2.2 u).2
  have hη0 : ∀ b' : ℕ, ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → η ((b' : ℝ) / (Y : ℝ)) = 0 := by
    intro b' hb'
    apply hη.2.1
    by_contra hcon
    push Not at hcon
    apply hb'
    constructor
    · have : (1 : ℝ) < (b' : ℝ) / Y := hcon.1
      rw [lt_div_iff₀ hYr, one_mul] at this
      exact_mod_cast this.le
    · have : (b' : ℝ) / Y < 4 := hcon.2
      rw [div_lt_iff₀ hYr] at this
      exact_mod_cast this.le
  have hχb : ∀ (χ : DirichletCharacter ℂ Q) (u : ZMod Q), ‖χ u‖ ≤ 1 :=
    fun χ u => DirichletCharacter.norm_le_one χ u
  set U : ℝ := ((4 * M₁ * M₂ : ℕ) : ℝ) with hU
  set S : ℝ := K ^ 4 * (C31 * U * Real.log U ^ 3) with hS
  set Kb := KbF CB (Λ * Ξa / 2) U S with hKb
  set Ks := KsF x CB (Λ * Ξa / 2) U S ρ KM KN with hKs
  have hmT : 0 ≤ mT :=
    le_trans measureReal_nonneg (hExc (fun _ => 0) (fun _ => by simp) (fun _ _ => rfl) 0)
  have hKN : 0 ≤ KN := by
    have := hLS (fun _ => 0) (fun _ => by simp [hK0]) 0 ∅ MeasurableSet.empty
      (Set.empty_subset _) (by simp [hmT])
    simpa using this
  have hS0 : 0 ≤ S := by
    have : 0 ≤ Real.log U := Real.log_nonneg (by rw [hU]; exact_mod_cast (by nlinarith : 1 ≤ 4 * M₁ * M₂))
    positivity
  have hKb0 : 0 ≤ Kb := by
    simp only [hKb, KbF]
    have : 0 ≤ Λ * Ξa / 2 := by positivity
    have : (0 : ℝ) ≤ U := by positivity
    positivity
  have hKs0 : 0 ≤ Ks := by
    simp only [hKs, KsF]
    have : 0 ≤ Λ * Ξa / 2 := by positivity
    have : (0 : ℝ) ≤ U := by positivity
    positivity
  -- one double integral
  have hone : ∀ i : ZMod Q × ZMod Q × DirichletCharacter ℂ Q × DirichletCharacter ℂ Q,
      ‖∫ p : ℝ × ℝ, F p *
          P3 (AY x N k lam Y) (Ioc a b) (Ioc c₂ d₂) (wBx Q η h Y θ i.2.2.1) (fx Q α i.2.2.1)
            (gx Q β A i.1 i.2.2.1) Y Xr p.1 *
          P3 (AY x N k lam Y) (Ioc a b) (Ioc c₂ d₂) (wBy Q η h Y θ i.2.2.2) (fy Q α i.2.2.2)
            (gy Q β A i.2.1 i.2.2.2) Y Xr p.2‖ ≤
        Cρ / Ξa * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
    rintro ⟨c, d, χ, χ'⟩
    simp only
    -- the weights
    have hwx : ∀ b', ‖wBx Q η h Y θ χ b'‖ ≤ 1 := by
      intro b'
      unfold wBx
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_ee, mul_one]
      calc ‖((η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ)‖ * ‖h b'‖ * ‖χ (b' : ZMod Q)‖ ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul (hηb _) (hh _) (norm_nonneg _) zero_le_one) (hχb _ _)
              (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hwy : ∀ a', ‖wBy Q η h Y θ χ' a'‖ ≤ 1 := by
      intro a'
      unfold wBy
      rw [norm_mul, norm_mul, norm_mul, norm_ee, mul_one]
      calc ‖((η ((a' : ℝ) / (Y : ℝ)) : ℝ) : ℂ)‖ * ‖h a'‖ * ‖χ' (a' : ZMod Q)‖ ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul (hηb _) (hh _) (norm_nonneg _) zero_le_one) (hχb _ _)
              (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hwx0 : ∀ b', ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → wBx Q η h Y θ χ b' = 0 := by
      intro b' hb'; unfold wBx; rw [hη0 b' hb']; simp
    have hwy0 : ∀ a', ¬ (Y ≤ a' ∧ a' ≤ 4 * Y) → wBy Q η h Y θ χ' a' = 0 := by
      intro a' ha'; unfold wBy; rw [hη0 a' ha']; simp
    have hfx : ∀ m, ‖fx Q α χ m‖ ≤ K := fun m => by
      unfold fx; rw [norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hχb _ _) (norm_nonneg _)) (by rw [mul_one]; exact hα m)
    have hfy : ∀ m, ‖fy Q α χ' m‖ ≤ K := fun m => by
      unfold fy; rw [norm_mul, norm_star]
      exact le_trans (mul_le_mul_of_nonneg_left (hχb _ _) (norm_nonneg _)) (by rw [mul_one]; exact hα m)
    have hgx : ∀ n, ‖gx Q β A c χ n‖ ≤ K := fun n => by
      unfold gx; rw [norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hA1 c n χ) (norm_nonneg _)) (by rw [mul_one]; exact hβ n)
    have hgy : ∀ n, ‖gy Q β A d χ' n‖ ≤ K := fun n => by
      unfold gy; rw [norm_mul, norm_star]
      exact le_trans (mul_le_mul_of_nonneg_left (hA1 d n χ') (norm_nonneg _)) (by rw [mul_one]; exact hβ n)
    -- (d*) on both sides
    have hMx : ∀ τ : ℝ, |τ| ≤ x ^ 3 →
        ‖∑ m ∈ Ioc a b, fx Q α χ m * (m : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ KM := by
      intro τ hτ
      have := hdstar Q χ hQmax τ hτ
      simpa only [fx] using this
    have hMy : ∀ τ : ℝ, |τ| ≤ x ^ 3 →
        ‖∑ m ∈ Ioc a b, fy Q α χ' m * (m : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ KM := by
      intro τ hτ
      simp only [fy]
      rw [star_dpoly _ hpos₁ α χ' τ]
      exact hdstar Q χ'⁻¹ hQmax (-τ) (by rw [abs_neg]; exact hτ)
    -- the two sides
    have sx := side_concrete hx hM₁ hM₂ ha hb hc hd hK0 hCB0 hKM hρ (T := Λ * Ξa / 2)
      (by positivity) hTx C31 hC31 hdiv
      (fun τ => ∑ b' ∈ AY x N k lam Y, wBx Q η h Y θ χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)))
      (continuous_dpoly _ hposS _) (hCB _ hwx) (fx Q α χ) (gx Q β A c χ) hfx hgx
      (P3 (AY x N k lam Y) (Ioc a b) (Ioc c₂ d₂) (wBx Q η h Y θ χ) (fx Q α χ) (gx Q β A c χ) Y Xr)
      (fun τ => norm_P3 _ _ _ hposS hpos₁ hpos₂ _ _ _ hYr hXr0 τ) hMx
      (hExc _ hwx hwx0) (hLS _ hgx)
    have sy := side_concrete hx hM₁ hM₂ ha hb hc hd hK0 hCB0 hKM hρ (T := Λ * Ξa / 2)
      (by positivity) hTx C31 hC31 hdiv
      (fun τ => ∑ a' ∈ AY x N k lam Y, wBy Q η h Y θ χ' a' * (a' : ℂ) ^ (Complex.I * (τ : ℂ)))
      (continuous_dpoly _ hposS _) (hCB _ hwy) (fy Q α χ') (gy Q β A d χ') hfy hgy
      (P3 (AY x N k lam Y) (Ioc a b) (Ioc c₂ d₂) (wBy Q η h Y θ χ') (fy Q α χ') (gy Q β A d χ') Y Xr)
      (fun τ => norm_P3 _ _ _ hposS hpos₁ hpos₂ _ _ _ hYr hXr0 τ) hMy
      (hExc _ hwy hwy0) (hLS _ hgy)
    have hT2 : Λ * Ξa / 2 = (Λ * Ξa) / 2 := rfl
    refine fourier_bound F hFc (by positivity) hΛ0 hT₂ hΛx hKs0 hKb0 hFb _ _
      (continuous_P3 _ _ _ hposS hpos₁ hpos₂ _ _ _ hYr hXr0)
      (continuous_P3 _ _ _ hposS hpos₁ hpos₂ _ _ _ hYr hXr0)
      ((∑ b' ∈ AY x N k lam Y, ∑ m ∈ Ioc a b, ∑ n ∈ Ioc c₂ d₂,
          ‖wBx Q η h Y θ χ b' * fx Q α χ m * gx Q β A c χ n‖) +
        ∑ b' ∈ AY x N k lam Y, ∑ m ∈ Ioc a b, ∑ n ∈ Ioc c₂ d₂,
          ‖wBy Q η h Y θ χ' b' * fy Q α χ' m * gy Q β A d χ' n‖)
      (fun τ => le_trans (norm_P3_le _ _ _ _ _ _ hYr hXr0 hposS hpos₁ hpos₂ τ)
        (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          sum_nonneg fun _ _ => norm_nonneg _)))
      (fun τ => le_trans (norm_P3_le _ _ _ _ _ _ hYr hXr0 hposS hpos₁ hpos₂ τ)
        (le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          sum_nonneg fun _ _ => norm_nonneg _)))
      sx.1 sx.2 sy.1 sy.2
  -- the sum over `c, d, χ, χ'`
  calc ‖∑ i : ZMod Q × ZMod Q × DirichletCharacter ℂ Q × DirichletCharacter ℂ Q,
        Phi N q j ((i.1.val : ℤ) - (i.2.1.val : ℤ)) *
          ∫ p : ℝ × ℝ, F p *
            P3 (AY x N k lam Y) (Ioc a b) (Ioc c₂ d₂) (wBx Q η h Y θ i.2.2.1) (fx Q α i.2.2.1)
              (gx Q β A i.1 i.2.2.1) Y Xr p.1 *
            P3 (AY x N k lam Y) (Ioc a b) (Ioc c₂ d₂) (wBy Q η h Y θ i.2.2.2) (fy Q α i.2.2.2)
              (gy Q β A i.2.1 i.2.2.2) Y Xr p.2‖
      ≤ ∑ _i : ZMod Q × ZMod Q × DirichletCharacter ℂ Q × DirichletCharacter ℂ Q,
          Cρ / Ξa * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
        refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (norm_Phi_le _ _ _ _) (norm_nonneg _))
          (by rw [one_mul]; exact hone i)
    _ = (Fintype.card (ZMod Q × ZMod Q × DirichletCharacter ℂ Q × DirichletCharacter ℂ Q) : ℝ) *
          (Cρ / Ξa * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (Q : ℝ) ^ 4 * (Cρ / Ξa * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card]
        have hch := card_chars_le Q
        rw [card_univ] at hch
        push_cast
        have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
        have hc0 : (0 : ℝ) ≤ (Fintype.card (DirichletCharacter ℂ Q) : ℝ) := Nat.cast_nonneg _
        calc (Q : ℝ) * ((Q : ℝ) * ((Fintype.card (DirichletCharacter ℂ Q) : ℝ) *
              (Fintype.card (DirichletCharacter ℂ Q) : ℝ)))
            ≤ (Q : ℝ) * ((Q : ℝ) * ((Q : ℝ) * (Q : ℝ))) := by gcongr
          _ = (Q : ℝ) ^ 4 := by ring

end KcShiftTII.HB
