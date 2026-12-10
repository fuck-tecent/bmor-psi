import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P054
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P073
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P057
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P075
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P059
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P077
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P078
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P042

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Step3App.
Source SHA256 dab54d57a74f025e2ca79ad9c40a59002e98c841a71fdc33661732b767e25b96; Git blob 0165789f7319d3c0fb34dfb83d74f5a136f8b330.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Step 3 for one modulus, in the variables of Proposition 7.1

For the weight `G_a(q) = W(q) 1_(q prime, a q + N ∈ J_a)` and a weight `ω(v)` that is
non-decreasing with values in `[0, Ω]` on `J_a`, the sum over `q` with `m ∣ a q + N` is
`φ(m)⁻¹` times the full sum, up to `4 Ω (E(Y; m) + E(Y; 1)/φ(m))`.
-/

namespace KcShiftP71.TypeI

open Finset

theorem sum_rng_eq_Ioc (x : ℝ) (N : ℤ) (a : ℕ) (ha : 1 ≤ a) (W : ℝ → ℝ) (u v : ℕ → ℝ)
    (hu : (N : ℝ) < u a) (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (F : ℕ → ℝ) :
    ∑ q ∈ rng x N, Gw N W u v a q * F q =
      ∑ q ∈ Ioc (Nat.ceil ((u a - N) / a) - 1) (Nat.floor ((v a - N) / a)),
        (if q.Prime then W (q : ℝ) * F q else 0) := by
  have hsub : Ioc (Nat.ceil ((u a - N) / a) - 1) (Nat.floor ((v a - N) / a)) ⊆ rng x N := by
    intro q hq
    unfold rng
    rw [Finset.mem_range]
    have h1 := (Finset.mem_Ioc.mp hq).2
    have h2 : Nat.floor ((v a - N) / a) ≤ Nat.floor (x + (N.natAbs : ℝ)) := Nat.floor_le_floor hvx
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro q hq
    unfold Gw
    have hw := (window_iff a ha N (u a) (v a) hu q).mpr hq
    by_cases hp : q.Prime
    · rw [if_pos ⟨hp, hw⟩, if_pos hp]
    · rw [if_neg (fun h => hp h.1), if_neg hp, zero_mul]
  · intro q _ hq
    unfold Gw
    rw [if_neg, zero_mul]
    rintro ⟨_, hw⟩
    exact hq ((window_iff a ha N (u a) (v a) hu q).mp hw)

/-- Step 3 at one modulus `m`. -/
theorem step3_term (x Y : ℝ) (hY : 0 ≤ Y) (N : ℤ) (a : ℕ) (ha : 1 ≤ a) (W : ℝ → ℝ)
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hWm : ∀ s t, s ≤ t → W s ≤ W t)
    (u v : ℕ → ℝ) (hu : (N : ℝ) < u a) (hu0 : 0 < u a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y)
    (ω : ℕ → ℝ) (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (hω0 : ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → 0 ≤ ω n)
    (hωΩ : ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → ω n ≤ Ω)
    (hωm : ∀ n n' : ℕ, u a ≤ (n : ℝ) → n ≤ n' → (n' : ℝ) ≤ v a → ω n ≤ ω n')
    (m : ℕ) (hm : 1 ≤ m) (ham : Nat.Coprime a m) (hNm : Int.gcd N m = 1) :
    |∑ q ∈ rng x N, Gw N W u v a q *
        (if m ∣ Int.toNat ((a : ℤ) * (q : ℤ) + N) then ω (Int.toNat ((a : ℤ) * (q : ℤ) + N))
          else 0) -
      (1 / (m.totient : ℝ)) * ∑ q ∈ rng x N, Gw N W u v a q *
        ω (Int.toNat ((a : ℤ) * (q : ℤ) + N))| ≤
      4 * Ω * (ChenCore.maxPrimeAPError Y m + ChenCore.maxPrimeAPError Y 1 / (m.totient : ℝ)) := by
  set lo := Nat.ceil ((u a - N) / a) - 1
  set hi := Nat.floor ((v a - N) / a)
  set nq : ℕ → ℕ := fun q => Int.toNat ((a : ℤ) * (q : ℤ) + N) with hnq
  have hwin : ∀ q, q ∈ Ioc lo hi →
      (u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) :=
    fun q hq => (window_iff a ha N (u a) (v a) hu q).mpr hq
  -- on the window, `nq q = a q + N`
  have hnqR : ∀ q, q ∈ Ioc lo hi → ((nq q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
    intro q hq
    have h1 := (hwin q hq).1
    have hpos : (0 : ℝ) < (a : ℝ) * (q : ℝ) + (N : ℝ) := by linarith
    have hposZ : (0 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) ≤ (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hZ : ((nq q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ
    have : (((nq q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hZ]
    push_cast at this
    exact this
  have hnqZ : ∀ q, q ∈ Ioc lo hi → ((nq q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := by
    intro q hq
    have h := hnqR q hq
    have : (((nq q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; exact h
    exact_mod_cast this
  obtain ⟨c, hc, hcm, hres⟩ := residue_of_dvd a m N hm ham hNm
  rw [sum_rng_eq_Ioc x N a ha W u v hu hvx, sum_rng_eq_Ioc x N a ha W u v hu hvx]
  have e1 : ∑ q ∈ Ioc lo hi, (if q.Prime then W (q : ℝ) *
        (if m ∣ nq q then ω (nq q) else 0) else 0) =
      ∑ q ∈ Ioc lo hi, (if q.Prime ∧ Nat.mod q m = c then W (q : ℝ) * ω (nq q) else 0) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hd : (m ∣ nq q ↔ Nat.mod q m = c) := by
      rw [← hres q, ← hnqZ q hq]
      exact Int.natCast_dvd_natCast.symm
    by_cases hp : q.Prime
    · by_cases hmq : m ∣ nq q
      · rw [if_pos hp, if_pos hmq, if_pos ⟨hp, hd.mp hmq⟩]
      · rw [if_pos hp, if_neg hmq, if_neg (fun h => hmq (hd.mpr h.2)), mul_zero]
    · rw [if_neg hp, if_neg (fun h => hp h.1)]
  rw [e1]
  rcases le_or_gt lo hi with hlh | hlh
  · have hhiY : (hi : ℝ) ≤ Y := by
      rcases le_or_gt 0 ((v a - N) / a) with h | h
      · exact le_trans (Nat.floor_le h) hvY
      · have hz : hi = 0 := Nat.floor_eq_zero.mpr (by linarith)
        rw [hz, Nat.cast_zero]
        exact hY
    have hstep := step3_progression Y hY m hm c hc hcm lo hi hlh hhiY
      (fun q => W (q : ℝ) * ω (nq q)) Ω hΩ
      (fun q h1 h2 => mul_nonneg (hW0 _) (by
        have hw := hwin q (Finset.mem_Ioc.mpr ⟨h1, h2⟩)
        rw [← hnqR q (Finset.mem_Ioc.mpr ⟨h1, h2⟩)] at hw
        exact hω0 _ hw.1 hw.2))
      (fun q h1 h2 => by
        have hw := hwin q (Finset.mem_Ioc.mpr ⟨h1, h2⟩)
        rw [← hnqR q (Finset.mem_Ioc.mpr ⟨h1, h2⟩)] at hw
        have h0 := hω0 _ hw.1 hw.2
        have hΩ' := hωΩ _ hw.1 hw.2
        calc W (q : ℝ) * ω (nq q) ≤ 1 * Ω := mul_le_mul (hW1 _) hΩ' h0 (by norm_num)
          _ = Ω := one_mul Ω)
      (fun q h1 h2 => by
        have hq1 : q ∈ Ioc lo hi := Finset.mem_Ioc.mpr ⟨h1, h2.le⟩
        have hq2 : q + 1 ∈ Ioc lo hi := Finset.mem_Ioc.mpr ⟨by omega, h2⟩
        have hw1 := hwin q hq1
        have hw2 := hwin (q + 1) hq2
        rw [← hnqR q hq1] at hw1
        rw [← hnqR (q + 1) hq2] at hw2
        have hle : nq q ≤ nq (q + 1) := by
          have h3 := hnqR q hq1
          have h4 := hnqR (q + 1) hq2
          have : ((nq q : ℕ) : ℝ) ≤ ((nq (q + 1) : ℕ) : ℝ) := by
            rw [h3, h4]; push_cast
            have : (0 : ℝ) ≤ a := by positivity
            nlinarith
          exact_mod_cast this
        have hωle := hωm _ _ hw1.1 hle hw2.2
        have h0 := hω0 _ hw1.1 hw1.2
        have hWle := hWm (q : ℝ) ((q + 1 : ℕ) : ℝ) (by push_cast; linarith)
        exact mul_le_mul hWle hωle h0 (hW0 _))
    convert hstep using 3
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty, mul_zero, sub_zero,
      abs_zero]
    have h1 := PrimeBV.maxPrimeAPError_nonneg Y m
    have h2 := PrimeBV.maxPrimeAPError_nonneg Y 1
    have h3 : (0 : ℝ) ≤ (m.totient : ℝ) := Nat.cast_nonneg _
    positivity

end KcShiftP71.TypeI

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Theta.
Source SHA256 9e64ff86f631f0ad1b5e56c580e0d064c73548519073cf9440e9b145b27e24bc; Git blob a49ecee7c37ad1f2ca0d6f027e4497824208712d.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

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

end
end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Transfer.Size.
Source SHA256 110d0a25d409389108291a4a25b0be2bcc18103997992ed89c5f2b219aed6192; Git blob 8129cfa173cf1f37e20bc129965ea54bb6f1c4a5.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-!
Block H-C2 (Proposition 5.4 at a fixed shift): size bounds, forked from
KcTargetThm26BilinearV2/Minor/Transfer/Size.  The norm bounds for the edge weights are copied
from the verified module Conjectures.Goldbach.ChowlaHadicMomentTransfer, section G17 (the weight
`h` has norm at most 1); the bound `V ≥ 24^(-k)` comes from KcShiftTII.HA.Vmass_lower
(TypeII/A/Basic).  The box radius is now `2^18 R D Y`, so `R` enters the size bounds.  The size bounds of
the last section are new: every size is at most `exp(A (J + R + 1) T)` with `T = 2 k L^θ₂`,
which is `exp(O(L^(ϱ + θ₂)))`.
-/

namespace KcShiftMTS

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree depPts G18a_c G18a_add G18a_mul G18a_pow G17_prod_le)

variable (P : Prm)

/-! ## S1. Norms of the weights -/

theorem G17_norm_H_min_rel_le (hP : Hyp P) (u : ℤ) (a b : ℕ) : ‖H_min_rel P u a b‖ ≤ 1 := by
  unfold H_min_rel KcShiftTII.HminRel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.hψ _).1]
  have hvol : MeasureTheory.volume (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y) ≤ 1 := by
    calc MeasureTheory.volume (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y) ≤
          MeasureTheory.volume (Set.Icc (0 : ℝ) 1) :=
          MeasureTheory.measure_mono Set.sdiff_subset
      _ = 1 := by rw [Real.volume_Icc]; norm_num
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y)) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact lt_of_le_of_lt hvol ENNReal.one_lt_top
  have hbd : ∀ θ : ℝ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
      (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))‖ ≤ 1 := by
    intro θ
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ) =
        ((2 * Real.pi * θ * ((u - (b : ℤ) + (a : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := MeasureTheory.volume.restrict (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y)) (C := (1 : ℝ))
    (MeasureTheory.ae_of_all _ hbd)
  rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at h1
  have h2 : (MeasureTheory.volume (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y)).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hvol
    simpa using this
  calc P.ψ ((u : ℝ) / (P.Y : ℝ)) * ‖MeasureTheory.integral _ _‖ ≤ 1 * 1 :=
        mul_le_mul (hP.hψ _).2 (h1.trans h2) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem G17_one_le_30pow_mul (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P) : 1 ≤ (30 : ℝ) ^ P.k * Vp P := by
  have h := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 30 ^ P.k)
  rwa [← mul_pow, show (30 : ℝ) * (1 / 30) = 1 by norm_num, one_pow] at h

theorem G17_norm_relEdge_le (hP : Hyp P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    (u u' : (ℤ × ℤ) × ℕ) (hd : P.D ≤ Nat.gcd u.2 u'.2) :
    ‖relEdge P u u'‖ ≤ (30 : ℝ) ^ P.k := by
  have hVpos : 0 < Vp P := lt_of_lt_of_le (by positivity) hV
  have hJ : (1 : ℝ) ≤ ((JJ P : ℝ) + 1) ^ P.k :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (JJ P) : (0 : ℝ) ≤ JJ P)])
  have h30 := G17_one_le_30pow_mul P hV
  have hA : 1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) ≤ 30 ^ P.k := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : (0 : ℝ) ≤ 30 ^ P.k * Vp P := by positivity
    nlinarith
  have hA0 : 0 ≤ 1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) := by positivity
  have hDd : (P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hd) (Nat.cast_nonneg _)
  have hDd0 : 0 ≤ (P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ) := by positivity
  have heq : relEdge P u u' =
      (((1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) * ((P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ)) *
        P.η (((u'.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) *
        P.η (((u.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) : ℝ) : ℂ) *
      H_min_rel P ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ))
        (u'.2 / Nat.gcd u.2 u'.2) (u.2 / Nat.gcd u.2 u'.2)) *
      (P.h (u'.2 / Nat.gcd u.2 u'.2) * star (P.h (u.2 / Nat.gcd u.2 u'.2))) := by
    unfold relEdge
    push_cast
    ring
  have hhh : ‖P.h (u'.2 / Nat.gcd u.2 u'.2) * star (P.h (u.2 / Nat.gcd u.2 u'.2))‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    have h1 := hP.hh (u'.2 / Nat.gcd u.2 u'.2)
    have h2 := hP.hh (u.2 / Nat.gcd u.2 u'.2)
    nlinarith [norm_nonneg (P.h (u'.2 / Nat.gcd u.2 u'.2))]
  rw [heq, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hhh).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact G17_prod_le _ _ _ _ _ _ hA0 hA hDd0 hDd (hP.hη _).1 (hP.hη _).2 (hP.hη _).1 (hP.hη _).2
    (norm_nonneg _) (G17_norm_H_min_rel_le P hP _ _ _)

theorem norm_wt_le (hP : Hyp P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) : ‖wt P γ‖ ≤ WtB P := by
  have hVpos : 0 < Vp P := lt_of_lt_of_le (by positivity) hV
  have hloop := (Finset.mem_filter.mp hγ).2.2.2.1
  have hκ : ‖(κ_J P : ℂ)‖ ≤
      ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k * (30 : ℝ) ^ (P.k * (JJ P + 1)) := by
    have hκ0 : 0 ≤ κ_J P := by unfold κ_J; positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0]
    unfold κ_J
    rw [div_le_iff₀ (by positivity)]
    have h30 : 1 ≤ (30 : ℝ) ^ (P.k * (JJ P + 1)) * Vp P ^ (JJ P + 1) := by
      rw [pow_mul, ← mul_pow]
      exact one_le_pow₀ (G17_one_le_30pow_mul P hV)
    have hf : 0 ≤ ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k := by positivity
    nlinarith
  have hprod : ‖∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ)‖ ≤
      ((30 : ℝ) ^ P.k) ^ (2 * RR P) := by
    rw [norm_prod]
    calc ∏ j : Fin (2 * RR P), ‖relEdge P (γ j.castSucc) (γ j.succ)‖
        ≤ ∏ _j : Fin (2 * RR P), (30 : ℝ) ^ P.k :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun j _ => G17_norm_relEdge_le P hP hV _ _ (hloop j).2.2.1)
      _ = ((30 : ℝ) ^ P.k) ^ (2 * RR P) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold wt WtB
  rw [norm_mul]
  exact mul_le_mul hκ hprod (norm_nonneg _) (by positivity)

/-! ## S2. The family, `V`, `Y`, `J` and `R` -/

theorem hyp_family (hP : Hyp P) : KcShiftTII.Family P.x P.k P.lam 2 P.θ₂ :=
  ⟨hP.hlam1, hP.hlamk, hP.hlam7⟩

theorem Vp_lower (hP : Hyp P) (h40 : 40 ≤ P.lam 1)
    (hk5 : Real.exp (2 * P.lam P.k) ≤ 5 * P.x) : ((1 : ℝ) / 30) ^ P.k ≤ Vp P := by
  have hL : 1 < Real.log P.x := G15_one_lt_Lg P hP
  have h := KcShiftTII.HA.Vmass_lower (N := P.N) (hyp_family P hP) (by norm_num) hL h40 hk5
  refine le_trans ?_ h
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem Y_le_Ymax (hP : Hyp P) : (P.Y : ℝ) ≤ Ymax P := by
  obtain ⟨a, ha⟩ := hP.hAY
  have hab := mem_A_Y_bounds P ha
  have hInA : KcShiftTII.InA P.x P.N P.k P.lam a := by
    unfold A_Y KcShiftTII.AY at ha
    exact (Finset.mem_filter.mp ha).2
  have hdisj : ∀ i j : Fin P.k, i ≠ j →
      Disjoint (KcShiftTII.markSet P.x P.N P.k P.lam i)
        (KcShiftTII.markSet P.x P.N P.k P.lam j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact G6_mark_disjoint P hP hij h1 h2
  obtain ⟨f, hf, rfl⟩ := KcShiftTII.HA.inA_prod hdisj hInA
  have hprod : isProdOn P Finset.univ (∏ i, f i) := ⟨f, fun i _ => hf i, rfl⟩
  have h1 := isProdOn_le P hP hprod
  have h2 : (P.Y : ℝ) ≤ ((∏ i, f i : ℕ) : ℝ) := by exact_mod_cast hab.1
  linarith

theorem Lg_pos (hP : Hyp P) : 1 < Lg P := G15_one_lt_Lg P hP

theorem JJ_le (hP : Hyp P) : (JJ P : ℝ) ≤ (Lg P) ^ P.ι := by
  unfold JJ KcShiftTII.Jpar
  have h1 := Lg_pos P hP
  unfold Lg at h1
  exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)

theorem RR_le (hP : Hyp P) : (RR P : ℝ) ≤ (Lg P) ^ P.ϱ := by
  have hL := Lg_pos P hP
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hϱ : 0 < P.ϱ := by linarith [hP.hθ0, hP.hι, hP.hϱι]
  have hx : 0 ≤ P.ϱ * Real.log (Lg P) / Real.log 2 :=
    div_nonneg (mul_nonneg hϱ.le (Real.log_nonneg hL.le)) hlog2.le
  have hn := Nat.floor_le hx
  unfold RR KcShiftTII.Rpar
  push_cast
  calc (2 : ℝ) ^ ⌊P.ϱ * Real.log (Lg P) / Real.log 2⌋₊
      = Real.exp ((⌊P.ϱ * Real.log (Lg P) / Real.log 2⌋₊ : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    _ ≤ Real.exp (P.ϱ * Real.log (Lg P)) := by
        apply Real.exp_le_exp.mpr
        rwa [le_div_iff₀ hlog2] at hn
    _ = (Lg P) ^ P.ϱ := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm]

/-! ## S3. Sizes: everything is `exp(O((J + R + 1) L^θ₂))` -/

noncomputable section

/-- the size scale `T = 2 k L^θ₂`, so that `Ymax = exp T` -/
def Tsz : ℝ := 2 * (P.k : ℝ) * (Lg P) ^ P.θ₂

/-- the constant of the size bounds -/
def Abig : ℝ := 2 ^ P.k + 300000 * (P.k : ℝ)

end

/-- `a ≤ exp(x T)` with `a, x ≥ 0` -/
abbrev Sz (T a x : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ x ∧ a ≤ Real.exp (x * T)

theorem sz_final {T a x X : ℝ} (h : Sz T a x) (hx : x ≤ X) (hT : 0 ≤ T) :
    a ≤ Real.exp (X * T) :=
  h.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx hT))

theorem Tsz_ge (hP : Hyp P) : 2 ≤ Tsz P := by
  have hL := Lg_pos P hP
  have h1 : 1 ≤ (Lg P) ^ P.θ₂ := Real.one_le_rpow hL.le hP.hθ0.le
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  unfold Tsz
  nlinarith

theorem Ymax_eq : Ymax P = Real.exp (1 * Tsz P) := by
  unfold Ymax Tsz
  rw [one_mul]

theorem sz_Ymax : Sz (Tsz P) (Ymax P) 1 :=
  ⟨(Real.exp_pos _).le, zero_le_one, (Ymax_eq P).le⟩

theorem sz_Y (hP : Hyp P) : Sz (Tsz P) (P.Y : ℝ) 1 :=
  ⟨Nat.cast_nonneg _, zero_le_one, (Y_le_Ymax P hP).trans (Ymax_eq P).le⟩

theorem sz_D (hP : Hyp P) : Sz (Tsz P) (P.D : ℝ) (((2 * JJ P : ℕ) : ℝ) * (4 + 1)) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have h4Y := G18a_mul (G18a_c 4 _ (by norm_num) hT1) (sz_Y P hP)
  have hp := G18a_pow h4Y (2 * JJ P)
  have hD : (P.D : ℝ) ≤ (4 * (P.Y : ℝ)) ^ (2 * JJ P) := by exact_mod_cast hP.hDhi
  exact ⟨Nat.cast_nonneg _, hp.2.1, hD.trans hp.2.2⟩

theorem W_real : ((W_bound P : ℤ) : ℝ) = 2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ) := by
  unfold W_bound KcShiftTII.Wpar
  push_cast
  ring

theorem sz_R (hP : Hyp P) : Sz (Tsz P) (RR P : ℝ) (RR P : ℝ) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  refine ⟨hR0, hR0, ?_⟩
  have h1 := Real.add_one_le_exp ((RR P : ℝ) * Tsz P)
  nlinarith

theorem exp_le_Lam (hP : Hyp P)
    (hbig : 6 * (P.k : ℝ) * Abig P * (Lg P) ^ (P.ϱ + P.θ₂) ≤ (Lg P) ^ (sig P)) :
    Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) ≤ Lam P := by
  have hL := Lg_pos P hP
  have hL0 : 0 < Lg P := by linarith
  have hJ := JJ_le P hP
  have hR := RR_le P hP
  have hιϱ : P.ι ≤ P.ϱ := by linarith [hP.hθ0, hP.hϱι]
  have hϱ0 : 0 ≤ P.ϱ := by linarith [hP.hθ0, hP.hι, hP.hϱι]
  have h1 : (Lg P) ^ P.ι ≤ (Lg P) ^ P.ϱ := Real.rpow_le_rpow_of_exponent_le hL.le hιϱ
  have h2 : 1 ≤ (Lg P) ^ P.ϱ := Real.one_le_rpow hL.le hϱ0
  have hsum : (JJ P : ℝ) + (RR P : ℝ) + 1 ≤ 3 * (Lg P) ^ P.ϱ := by linarith
  have hA : 0 ≤ Abig P := by unfold Abig; positivity
  have hT0 : 0 ≤ Tsz P := by linarith [Tsz_ge P hP]
  unfold Lam
  apply Real.exp_le_exp.mpr
  have hmul : (Lg P) ^ (P.ϱ + P.θ₂) = (Lg P) ^ P.ϱ * (Lg P) ^ P.θ₂ := Real.rpow_add hL0 _ _
  have e : Tsz P = 2 * (P.k : ℝ) * (Lg P) ^ P.θ₂ := rfl
  calc Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P ≤ Abig P * (3 * (Lg P) ^ P.ϱ) * Tsz P := by
        gcongr
    _ = 6 * (P.k : ℝ) * Abig P * (Lg P) ^ (P.ϱ + P.θ₂) := by rw [hmul, e]; ring
    _ ≤ _ := hbig

theorem size_Sg (hP : Hyp P) :
    ((8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) : ℕ) : ℝ) ≤
      Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have h8 := G18a_mul (G18a_mul (G18a_c 8 _ (by norm_num) hT1) (sz_D P hP)) (sz_Y P hP)
  have h4 := G18a_pow (G18a_mul (G18a_c 4 _ (by norm_num) hT1) (sz_Y P hP)) (2 * RR P)
  have h := G18a_mul h8 h4
  have e : ((8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) : ℕ) : ℝ) =
      8 * (P.D : ℝ) * (P.Y : ℝ) * (4 * (P.Y : ℝ)) ^ (2 * RR P) := by push_cast; ring
  rw [e]
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0)]

theorem size_Nmin (hP : Hyp P) :
    NminB P ≤ Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hW := G18a_mul (G18a_mul (G18a_mul (G18a_c (2 ^ 18) _ (by norm_num) hT1) (sz_R P hP))
    (sz_D P hP)) (sz_Y P hP)
  have h := G18a_add hT1 (G18a_mul (G18a_c 32 _ (by norm_num) hT1) hW)
    (G18a_c 32 _ (by norm_num) hT1)
  have e : NminB P = 32 * (2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 32 := by
    unfold NminB; rw [W_real]
  rw [e]
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0)]

theorem size_Gam (hP : Hyp P) :
    (((Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) : ℕ) : ℝ) ≤
      Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hY := sz_Y P hP
  have hW := G18a_mul (G18a_mul (G18a_mul (G18a_c (2 ^ 18) _ (by norm_num) hT1) (sz_R P hP))
    (sz_D P hP)) hY
  have hG := G18a_add hT1 (G18a_mul (G18a_c 64 _ (by norm_num) hT1) hW)
    (G18a_c 1 _ (by norm_num) hT1)
  have h8 := G18a_mul (G18a_mul (G18a_c 8 _ (by norm_num) hT1) (sz_D P hP)) hY
  have h3 := G18a_add hT1 (G18a_mul (G18a_c 3 _ (by norm_num) hT1) hY)
    (G18a_c 1 _ (by norm_num) hT1)
  have h10 := G18a_add hT1 (G18a_mul (G18a_c 10 _ (by norm_num) hT1) hY)
    (G18a_c 1 _ (by norm_num) hT1)
  have hK := G18a_mul (G18a_mul (G18a_mul h3 h3) h10) (G18a_c 544 _ (by norm_num) hT1)
  have h := G18a_mul hG (G18a_mul h8 (G18a_pow hK (2 * RR P)))
  have e : (((Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) : ℕ) : ℝ) =
      (64 * (2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 1) * (8 * (P.D : ℝ) * (P.Y : ℝ) *
        ((3 * (P.Y : ℝ) + 1) * (3 * (P.Y : ℝ) + 1) * (10 * (P.Y : ℝ) + 1) * 544) ^
          (2 * RR P)) := by
    have hg := Gn_cast P hP
    rw [W_real] at hg
    unfold Kst
    push_cast
    rw [hg]
  rw [e]
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0), mul_nonneg (by linarith : (0 : ℝ) ≤ P.k - 1)
    (add_nonneg hJ0 hR0)]

theorem size_Wt (hP : Hyp P) (hJT : (JJ P : ℝ) + 1 ≤ Real.exp (1 * Tsz P)) :
    WtB P ≤ Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have sJ : Sz (Tsz P) ((JJ P : ℝ) + 1) 1 := ⟨by positivity, zero_le_one, hJT⟩
  have hp1 := G18a_pow sJ (JJ P + 1)
  have hfac : ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ≤ ((JJ P : ℝ) + 1) ^ (JJ P + 1) := by
    have := Nat.factorial_le_pow (JJ P + 1)
    exact_mod_cast this
  have hf : Sz (Tsz P) ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) (((JJ P + 1 : ℕ) : ℝ) * 1) :=
    ⟨Nat.cast_nonneg _, hp1.2.1, hfac.trans hp1.2.2⟩
  have h := G18a_mul (G18a_mul (G18a_pow hf P.k)
    (G18a_pow (G18a_c 30 _ (by norm_num) hT1) (P.k * (JJ P + 1))))
    (G18a_pow (G18a_pow (G18a_c 30 _ (by norm_num) hT1) P.k) (2 * RR P))
  unfold WtB
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  have hk0 : (0 : ℝ) ≤ P.k := by linarith
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0), mul_nonneg hk0 hJ0, mul_nonneg hk0 hR0]

theorem size_XB (hP : Hyp P) :
    XB P ≤ Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hY := sz_Y P hP
  have hW := G18a_mul (G18a_mul (G18a_mul (G18a_c (2 ^ 18) _ (by norm_num) hT1) (sz_R P hP))
    (sz_D P hP)) hY
  have h8 := G18a_mul (G18a_mul (G18a_c 8 _ (by norm_num) hT1) (sz_D P hP)) hY
  have hYm1 := G18a_add hT1 (sz_Ymax P) (G18a_c 1 _ (by norm_num) hT1)
  have hTB1 := G18a_add hT1 (G18a_mul h8 hY)
    (G18a_mul (G18a_mul (G18a_c (2 ^ P.k) _ (by positivity) hT1) (G18a_pow h8 2))
      (G18a_pow hYm1 3))
  have hTB2 := G18a_add hT1 (G18a_mul h8 hY) (G18a_mul h8 (G18a_pow hYm1 2))
  have hin := G18a_mul (G18a_c 2 _ (by norm_num) hT1)
    (G18a_add hT1 (G18a_c 1 _ (by norm_num) hT1) (G18a_mul hTB1
      (G18a_mul (G18a_c 2 _ (by norm_num) hT1)
        (G18a_add hT1 (G18a_mul (G18a_c 512 _ (by norm_num) hT1) hTB2)
          (G18a_c 4 _ (by norm_num) hT1)))))
  have hW1 := G18a_mul (G18a_c 10000 _ (by norm_num) hT1)
    (G18a_add hT1 hW (G18a_c 1 _ (by norm_num) hT1))
  have hRR : 0 ≤ 2 * (RR P : ℝ) + 1 := by positivity
  have h := G18a_mul (G18a_c (2 * (RR P : ℝ) + 1) _ hRR hT1) (G18a_add hT1 hW1 hin)
  have e : XB P = (2 * (RR P : ℝ) + 1) *
      (10000 * ((2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 1) + 2 * (1 + TB1 P *
        (2 * (512 * TB2 P + 4)))) := by
    unfold XB; rw [W_real]
  rw [e]
  unfold TB1 TB2
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0), mul_nonneg (by linarith : (0 : ℝ) ≤ P.k - 1)
    (add_nonneg hJ0 hR0)]

end KcShiftMTS

end SourcePart003

