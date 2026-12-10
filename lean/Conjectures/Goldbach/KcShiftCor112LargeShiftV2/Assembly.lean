import Mathlib
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Defs
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Count
import Conjectures.Goldbach.KcShiftCor112LargeShiftV2.Defs
import Conjectures.Goldbach.KcShiftCor112LargeShiftV2.Count
import Conjectures.Goldbach.KcShiftCor112LargeShiftV2.Split
import Conjectures.Goldbach.KcShiftCor112LargeShiftV2.Algebra
import Conjectures.Goldbach.KcShiftCor112LargeShiftV2.Eventually

/-!
Corollary 1.12 (large shifts, `|N| ≤ x ^ θ`): Theorem 1.11 with `D = 0` and the logarithmic
weights removed.  The weighted count is taken over `[x / (log x) ^ 3, x]`, where
`log p * log q = (log x) ^ 2 * (1 + O(log log x / log x))`; the primes below that point are
counted trivially, and above it the multiplier of a prime is unique.
-/

namespace KcC112

theorem Ser_ge_one (N : ℤ) : (1 : ℝ) ≤ KcShiftP71.Ser N := by
  have h := KcT111.Sa_ge_one N 1
  simpa only [KcShiftP71.Sa, Nat.primeFactors_one, Finset.prod_empty, mul_one] using h

theorem core {k : ℕ} {B γ θ C₁ x₀' x₁ : ℝ} (badP : ℝ → ℤ → Prop)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hθ0 : 0 < θ) (hθh : θ < 1 / 2) (hB : 0 ≤ B) (hC₁ : 0 < C₁)
    (hP : ∀ x : ℝ, x₀' ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → badP x N →
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
        |∑ a ∈ Tset k B x N, KcT111.Rw x N a u v -
            (v - u) * ∑ a ∈ Tset k B x N, KcShiftP71.Sa N a / (a : ℝ)| ≤
          C₁ * x * (Real.log x) ^ (-0 - γ)) ∧
      (∃ E : Finset ℕ, E ⊆ Tset k B x N ∧
        (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C₁ * (Real.log x) ^ (-(γ / 2)) ∧
        ((E.card : ℝ) ≤ C₁ * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) *
          ((Tset k B x N).card : ℝ)) ∧
        ∀ a ∈ Tset k B x N, a ∉ E → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
          |KcT111.Rw x N a u v - KcShiftP71.Sa N a * (v - u) / (a : ℝ)| ≤
            (Real.log x) ^ (-0 - γ / 2) * KcShiftP71.Sa N a * x / (a : ℝ)))
    (hQ : ∀ x : ℝ, x₁ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → badP x N →
      |∑ a ∈ Tset k B x N, KcShiftP71.Sa N a / (a : ℝ) - (Real.log 2) ^ k * KcShiftP71.Ser N| ≤
        1 / 2 * (Real.log 2) ^ k * KcShiftP71.Ser N) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N →
      (N.natAbs : ℝ) ≤ x ^ θ → badP x N →
      (|(((cntPd k B x N 0 x).card : ℝ)) -
          (∑ a ∈ Tset k B x N, KcShiftP71.Sa N a / (a : ℝ)) * x / (Real.log x) ^ 2| ≤
        C * (Real.log x) ^ (-(γ / 2)) * (∑ a ∈ Tset k B x N, KcShiftP71.Sa N a / (a : ℝ)) * x /
          (Real.log x) ^ 2) ∧
      (∃ E : Finset ℕ, E ⊆ Tset k B x N ∧
        (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧
        ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) *
          ((Tset k B x N).card : ℝ)) ∧
        ∀ a ∈ Tset k B x N, a ∉ E →
          |(((cntd x N a).card : ℝ)) - KcShiftP71.Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2)| ≤
            C * (Real.log x) ^ (-(γ / 2)) * KcShiftP71.Sa N a * x /
              ((a : ℝ) * (Real.log x) ^ 2)) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((7 : ℝ) ^ k - 1) * B / 3 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    have h7 : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [hM]
    exact div_nonneg (mul_nonneg (by linarith) hB) (by norm_num)
  obtain ⟨X, hX3, hX⟩ := eventually_sizes M γ θ hM0 hγ0 hγ1 hθ0 hθh
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (Real.log 2) ^ k / 2 := ⟨_, rfl⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (3 * C₁ + 3) / c₀ + 10 := ⟨_, rfl⟩
  refine ⟨max 7 (max C₁ K), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max (max x₀' x₁) X, le_trans hX3 (le_max_right _ _), ?_⟩
  intro x hx N hN0 hNe hNθ hbad
  have hx0' : x₀' ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxX : X ≤ x := le_trans (le_max_right _ _) hx
  have h7C : (7 : ℝ) ≤ max 7 (max C₁ K) := le_max_left _ _
  have hC₁C : C₁ ≤ max 7 (max C₁ K) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKC : K ≤ max 7 (max C₁ K) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max 7 (max C₁ K) := ⟨_, rfl⟩
  rw [← hC] at h7C hC₁C hKC ⊢
  obtain ⟨hxe4, hlogL1, hlog2L, hδlog, hηq, h6L, hy1, hθy, huniq, hLMy⟩ := hX x hxX
  obtain ⟨hP2, E, hEsub, hErec, hEcard, hEbd⟩ := hP x hx0' N hN0 hNe hNθ hbad
  have hQx := hQ x hx1 N hN0 hNe hNθ hbad
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hL4 : 4 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe4
  have hL0 : 0 < Real.log x := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x / (Real.log x) ^ 3 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (Real.log x) ^ (-(γ / 2)) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (M + 8) * Real.log (Real.log x) / Real.log x := ⟨_, rfl⟩
  rw [← hy] at hy1 hθy huniq hLMy
  rw [← hη] at hηq h6L hδlog hErec hEcard ⊢
  rw [← hδ] at hδlog
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyx : y ≤ x := by
    rw [hy]; exact div_le_self hxpos.le (one_le_pow₀ (by linarith))
  have hNy : (N.natAbs : ℝ) ≤ y / 2 := le_trans hNθ hθy
  have hδ0 : 0 ≤ δ := by
    rw [hδ]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hL0.le
  have hδq : δ ≤ η / 4 := by linarith
  have hδh : δ ≤ 1 / 2 := by linarith
  have hTb := Tset_bounds (k := k) (B := B) (N := N) hL0 hM
  have hper : ∀ a ∈ Tset k B x N,
      (1 - δ) * (Real.log x) ^ 2 * ((cntHi x N a y).card : ℝ) ≤ KcT111.Rw x N a y x ∧
      KcT111.Rw x N a y x ≤ (1 + δ) * (Real.log x) ^ 2 * ((cntHi x N a y).card : ℝ) :=
    fun a ha => Rw_between_cnt_hi hxe4 (hTb a ha).1 (hTb a ha).2 hM0 hy hNy
      ⟨by linarith, hlogL1, hlog2L⟩ hδ hδh
  have hSa1 : ∀ a : ℕ, (1 : ℝ) ≤ KcShiftP71.Sa N a := fun a => KcT111.Sa_ge_one N a
  have hll : 0 ≤ Real.log (Real.log x) := by linarith
  refine ⟨?_, E, hEsub, ?_, ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ∑ a ∈ Tset k B x N, KcShiftP71.Sa N a / (a : ℝ) := ⟨_, rfl⟩
    rw [← hσ] at hQx ⊢
    have hP2' := hP2 y x hy0 hyx le_rfl
    rw [← hσ] at hP2'
    have hS1 := Ser_ge_one N
    have hσc : c₀ ≤ σ := by
      have h1 := (abs_le.mp hQx).1
      have hl0 : 0 ≤ (Real.log 2) ^ k := by positivity
      have h2 : (Real.log 2) ^ k * 1 ≤ (Real.log 2) ^ k * KcShiftP71.Ser N :=
        mul_le_mul_of_nonneg_left hS1 hl0
      rw [hc₀]
      linarith
    have hLγ : (Real.log x) ^ (-0 - γ) ≤ η := by
      rw [hη]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hWs : |∑ a ∈ Tset k B x N, KcT111.Rw x N a y x - (x - y) * σ| ≤ C₁ * x * η :=
      le_trans hP2' (mul_le_mul_of_nonneg_left hLγ (by positivity))
    have hsplit := cntP_split (T := Tset k B x N) (N := N) hxpos.le hy0 hTb
      (by linarith : (Real.log x) ^ M * (Real.log x) ^ M + (N.natAbs : ℝ) < y)
    have hW1 : (1 - δ) * (Real.log x) ^ 2 * (∑ a ∈ Tset k B x N, ((cntHi x N a y).card : ℝ)) ≤
        ∑ a ∈ Tset k B x N, KcT111.Rw x N a y x := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a ha => (hper a ha).1
    have hW2 : ∑ a ∈ Tset k B x N, KcT111.Rw x N a y x ≤
        (1 + δ) * (Real.log x) ^ 2 * (∑ a ∈ Tset k B x N, ((cntHi x N a y).card : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a ha => (hper a ha).2
    have hH0 : 0 ≤ ∑ a ∈ Tset k B x N, ((cntHi x N a y).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1L : 1 / Real.log x ≤ η := by
      have : 1 / Real.log x ≤ 6 / Real.log x := div_le_div_of_nonneg_right (by norm_num) hL0.le
      linarith
    have hmain := total_bound (by linarith : (1 : ℝ) ≤ Real.log x) hxpos hy hy1 hc₀0 hσc hC₁.le
      hH0 hsplit.1 hsplit.2 hW1 hW2 hWs hδ0 hδq hη0 hηq h1L
    rw [← hK] at hmain
    have hσ0 : 0 ≤ σ := by linarith
    have hnn : 0 ≤ η * σ * x / (Real.log x) ^ 2 := by positivity
    have hmono := mul_le_mul_of_nonneg_right hKC hnn
    have e1 : K * η * σ * x / (Real.log x) ^ 2 = K * (η * σ * x / (Real.log x) ^ 2) := by ring
    have e2 : C * η * σ * x / (Real.log x) ^ 2 = C * (η * σ * x / (Real.log x) ^ 2) := by ring
    have hcp : cntPd k B x N 0 x = cntPT (Tset k B x N) x N 0 x := rfl
    rw [hcp]
    linarith
  · exact le_trans hErec (mul_le_mul_of_nonneg_right hC₁C hη0)
  · have hnn : 0 ≤ (Real.log (Real.log x)) ^ k * η * ((Tset k B x N).card : ℝ) :=
      mul_nonneg (mul_nonneg (pow_nonneg hll k) hη0) (Nat.cast_nonneg _)
    have hmono := mul_le_mul_of_nonneg_right hC₁C hnn
    have e1 : C₁ * (Real.log (Real.log x)) ^ k * η * ((Tset k B x N).card : ℝ) =
        C₁ * ((Real.log (Real.log x)) ^ k * η * ((Tset k B x N).card : ℝ)) := by ring
    have e2 : C * (Real.log (Real.log x)) ^ k * η * ((Tset k B x N).card : ℝ) =
        C * ((Real.log (Real.log x)) ^ k * η * ((Tset k B x N).card : ℝ)) := by ring
    linarith
  · intro a ha haE
    have hb := hEbd a ha haE y x hy0 hyx le_rfl
    have hexp : (Real.log x) ^ (-0 - γ / 2) = η := by
      rw [hη]; congr 1; ring
    rw [hexp] at hb
    obtain ⟨ha1, haM⟩ := hTb a ha
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hay : (a : ℝ) ≤ y := le_trans haM hLMy
    have hlo := cnt_lo_card_le (x := x) (N := N) ha1 hy0
    have hres := per_a_bound hL0 hxpos hy ha1R hay (hSa1 a) (Nat.cast_nonneg _) hNy
      (Nat.cast_nonneg _) hlo (Nat.cast_nonneg _) (hper a ha).1 (hper a ha).2 hb hδ0 hδq hηq h6L
    rw [card_split x N a y]
    have hS0 : 0 ≤ KcShiftP71.Sa N a := by linarith [hSa1 a]
    have hnn : 0 ≤ η * KcShiftP71.Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg hη0 hS0) hxpos.le) (by positivity)
    have hmono := mul_le_mul_of_nonneg_right h7C hnn
    have e1 : 7 * η * KcShiftP71.Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2) =
        7 * (η * KcShiftP71.Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2)) := by ring
    have e2 : C * η * KcShiftP71.Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2) =
        C * (η * KcShiftP71.Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2)) := by ring
    linarith

theorem main (h : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0; let msetN := fun (k : ℕ) (B x : ℝ) (N : ℤ) => (mset k B x).filter (fun a => Nat.Coprime a N.natAbs); let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; ∀ (D γ θ : ℝ), 0 ≤ D → 0 < γ → 0 < θ → θ < 1 / 2 → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
  ∃ B₅ : ℝ, 2 ≤ B₅ ∧ ∃ ζ : ℝ, 99 / 100 ≤ ζ ∧ ζ < 1 ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
    ((∀ B : ℝ, B₅ ≤ B → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧
        ((∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ bad x ζ A₀ N.natAbs →
            (∀ u v : ℕ → ℝ, (∀ a ∈ msetN k B x N, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
              ∑ a ∈ msetN k B x N, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤ C * x * (Real.log x) ^ (-D - γ)) ∧
            (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
              |∑ a ∈ msetN k B x N, Rw x N a u v - (v - u) * ∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)| ≤ C * x * (Real.log x) ^ (-D - γ)) ∧
            (∃ E : Finset ℕ, E ⊆ msetN k B x N ∧ (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧
              ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ)) ∧
              ∀ a ∈ msetN k B x N, a ∉ E → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
                |Rw x N a u v - Sa N a * (v - u) / (a : ℝ)| ≤ (Real.log x) ^ (-D - γ / 2) * Sa N a * x / (a : ℝ))) ∧
         (∀ ε : ℝ, 0 < ε → ∃ x₁ : ℝ, x₀ ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ bad x ζ A₀ N.natAbs →
            |∑ a ∈ msetN k B x N, Sa N a / (a : ℝ) - (Real.log 2) ^ k * S N| ≤ ε * (Real.log 2) ^ k * S N)) ∧
     (∀ A : ℝ, 0 < A → ∃ x₂ : ℝ, 3 ≤ x₂ ∧ ∀ x : ℝ, x₂ ≤ x →
        (∀ Y : ℝ, 1 ≤ Y → Y ≤ x → ((@Finset.filter ℕ (bad x ζ A₀) (Classical.decPred (bad x ζ A₀)) (Finset.Icc 1 (Nat.floor Y))).card : ℝ) ≤ Y * (Real.log x) ^ (-A)) ∧
        (∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ x → (∏ p ∈ H.primeFactors, (p : ℝ)) ≤ (Real.log x) ^ A → ¬ bad x ζ A₀ H) ∧
        ((@Finset.filter ℕ (fun l : ℕ => Nat.Prime l ∧ bad x ζ A₀ (2 * l)) (Classical.decPred _) (Finset.Icc 1 (Nat.floor (x / 2)))).card : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 50 : ℝ))))))) : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let msetN := fun (k : ℕ) (B x : ℝ) (N : ℤ) => (mset k B x).filter (fun a => Nat.Coprime a N.natAbs); let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; let cnt := fun (x : ℝ) (N : ℤ) (a : ℕ) => @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) (Classical.decPred _) (Finset.range (Nat.floor x + 1)); let cntP := fun (k : ℕ) (B x : ℝ) (N : ℤ) (u v : ℝ) => @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v ∧ ∃ a ∈ msetN k B x N, ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) (Classical.decPred _) (Finset.range (Nat.floor x + 1)); ∀ k : ℕ, 7 ≤ k → ∀ γ θ : ℝ, 0 < γ → γ ≤ 1 → γ < ((k : ℝ) - 6) / 4 → 0 < θ → θ < 1 / 2 →
  ∃ B₅ : ℝ, 2 ≤ B₅ ∧ ∃ ζ : ℝ, 99 / 100 ≤ ζ ∧ ζ < 1 ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
    ∀ B : ℝ, B₅ ≤ B → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ bad x ζ A₀ N.natAbs →
        (|(((cntP k B x N 0 x).card : ℝ)) - (∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)) * x / (Real.log x) ^ 2| ≤
          C * (Real.log x) ^ (-(γ / 2)) * (∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)) * x / (Real.log x) ^ 2) ∧
        (∃ E : Finset ℕ, E ⊆ msetN k B x N ∧ (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧
          ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ)) ∧
          ∀ a ∈ msetN k B x N, a ∉ E →
            |(((cnt x N a).card : ℝ)) - Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2)| ≤ C * (Real.log x) ^ (-(γ / 2)) * Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2))) := by
  intro mult mset S Sa msetN bad cnt cntP k hk γ θ hγ0 hγ1 hγk hθ0 hθh
  have hk6 : 6 + 4 * ((0 : ℝ) + γ) < (k : ℝ) := by linarith
  obtain ⟨B₅, hB₅, ζ, hζ1, hζ2, A₀, hA₀, hmain⟩ := h 0 γ θ le_rfl hγ0 hθ0 hθh k hk6
  refine ⟨B₅, hB₅, ζ, hζ1, hζ2, A₀, hA₀, ?_⟩
  intro B hB
  obtain ⟨C₁, hC₁, x₀', -, ⟨hP, hQ⟩, -⟩ := hmain B hB
  obtain ⟨x₁, -, hQ1⟩ := hQ (1 / 2) (by norm_num)
  exact core (k := k) (B := B) (fun x N => ¬ bad x ζ A₀ N.natAbs) hγ0 hγ1 hθ0 hθh
    (by linarith) hC₁
    (fun x hx N h1 h2 h3 h4 => ⟨(hP x hx N h1 h2 h3 h4).2.1, (hP x hx N h1 h2 h3 h4).2.2⟩)
    (fun x hx N h1 h2 h3 h4 => hQ1 x hx N h1 h2 h3 h4)

end KcC112
