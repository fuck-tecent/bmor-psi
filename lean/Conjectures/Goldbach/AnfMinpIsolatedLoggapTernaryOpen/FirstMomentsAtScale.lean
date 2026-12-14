import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.ModFourScale
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.FirstWeightMoments

namespace Goldbach.IsolatedLoggap

open Filter Finset
open scoped BigOperators

private theorem eventually_length_budget {K M : ℝ} (hK : 0 < K) (hM : 2 < M) :
    ∀ᶠ H : ℝ in atTop, let J := ⌊K*H⌋₊; let B := ⌊H^M⌋₊
      0 < B ∧ 2*J ≤ B ∧ 2*(J : ℝ)^2/(B : ℝ) ≤ 4*K^2*(H^2/H^M) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (show 0 < M-2 by linarith)).eventually_ge_atTop (4*K)]
    with H hH hlarge
  dsimp only
  let J := ⌊K*H⌋₊
  let B := ⌊H^M⌋₊
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hHp : 0 < H^M := Real.rpow_pos_of_pos hH0 _
  have hHsq : H^2 ≤ H^M := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hH1 hM.le
  have hB : H^M/2 ≤ (B : ℝ) := by
    nlinarith only [hHsq,hH,sq_nonneg (H-2),Nat.lt_floor_add_one (H^M)]
  have hB0 : 0 < B := by exact_mod_cast (show (0:ℝ) < B by linarith)
  have hJ : (J : ℝ) ≤ K*H := Nat.floor_le (by positivity)
  have hHscale : 4*K*H ≤ H^M := by
    calc
      _ ≤ 4*K*H^2 := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hH1) hH0.le]) (by positivity)
      _ ≤ H^(M-2)*H^2 := mul_le_mul_of_nonneg_right hlarge (sq_nonneg H)
      _ = _ := by rw [← Real.rpow_two, ← Real.rpow_add hH0]; ring_nf
  have h2J : 2*J ≤ B := by exact_mod_cast (show 2*(J : ℝ) ≤ B by linarith)
  refine ⟨hB0,h2J,?_⟩
  calc
    _ ≤ 2*(K*H)^2/(B : ℝ) := by gcongr
    _ ≤ 2*(K*H)^2/(H^M/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hB
    _ = _ := by ring

private theorem density_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : 0 ≤ sieveDensity P := by
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by linarith))



theorem eventually_gabdullin_first_moments {ξ M a K : ℝ}
    (hξ : 1 < ξ) (hM : 2 < M) (ha : 0 < a) (hK : 0 < K) :
    ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (y H : ℝ) (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (i : ℕ)
        [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)],
        x ≤ y → y ≤ x^2 → H₀ ≤ H → H^2*Real.log (Real.log x)^2 ≤ Real.log x →
        (i = 1 ∨ i = 3) → (∀ p ∈ P₁, p.Prime) →
        (∀ p ∈ P₂, p.Prime ∧ ⌊H^M⌋₊ < p ∧ p ≤ ⌊(y/H)/ξ⌋₊) →
        let Q := primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊
        let J := ⌊K*H⌋₊
        let e := 4*K^2*(H^2/H^M)
        (∀ (r s : ℤ) (A : ℝ), 0 < r.natAbs → (r.natAbs : ℝ) ≤ a*H^2 →
          0 ≤ A → A ≤ a*H^2 →
          (∑ q ∈ Q, collisionError P₂ A ((q : ℤ)*r+s)) ≤
            (32*a+1)*(Q.card : ℝ)*(H^2/H^M)) ∧
        (|mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
          ∑ n ∈ N, ∑ q ∈ Q, weight P₂ a₂ (retained P₁ a₁ q n J))) -
            (N.card : ℝ)*Q.card| ≤ e*N.card*Q.card) ∧
        (∀ h ∈ Icc 1 J,
          |mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
            ∑ n ∈ N, ∑ q ∈ Q, anchoredWeight P₁ P₂ a₁ a₂ q n J h)) -
              (N.card : ℝ)*Q.card*sieveDensity P₁| ≤ e*sieveDensity P₁*N.card*Q.card) := by
  obtain ⟨Hc,hHc,hcollision⟩ := eventually_gabdullin_64 hξ hM ha
  obtain ⟨Hw,hwindow⟩ := eventually_atTop.mp (eventually_length_budget hK hM)
  refine ⟨max Hc Hw, hHc.trans (le_max_left _ _),?_⟩
  filter_upwards [hcollision,eventually_ge_atTop (0:ℝ)] with x hx hx0
  intro y H P₁ P₂ N i _ _ hxy hy hH hcap hi hP₁ hP₂
  dsimp only
  let L := ⌊(y/H)/ξ⌋₊
  let Q := primeClass 4 i L ⌊y/H⌋₊
  let J := ⌊K*H⌋₊
  let B := ⌊H^M⌋₊
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hHc' : Hc ≤ H := (le_max_left _ _).trans hH
  have hH0 : 0 < H := by linarith
  obtain ⟨hB,hJ,hbudget⟩ := hwindow H ((le_max_right _ _).trans hH)
  have hL : L ≤ ⌊y/H⌋₊ :=
    Nat.floor_le_floor (div_le_self (div_nonneg hy0 hH0.le) (by linarith))
  have hq (q : ℕ) (hq : q ∈ Q) : q.Prime := (mem_filter.mp hq).2.2
  have hpq (q : ℕ) (hq : q ∈ Q) (p : ℕ) (hp : p ∈ P₂) :
      p.Prime ∧ B < p ∧ p < q := by
    obtain ⟨hp',hpB,hpL⟩ := hP₂ p hp
    exact ⟨hp',hpB,hpL.trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1⟩
  refine ⟨?_,?_,?_⟩
  · intro r s A hr hrA hA hAa
    exact hx y H A P₂ i r s hxy hy hHc' hcap hi hr hrA hA hAa (fun p hp =>
      ⟨(hP₂ p hp).1,(hP₂ p hp).2.1,(hP₂ p hp).2.2.trans hL⟩)
  · exact (first_weight_moment P₁ P₂ N Q J B hq hB hJ hpq).trans (by gcongr)
  · intro h hh
    have hσ := density_nonneg P₁ hP₁
    exact (first_anchored_weight_moment P₁ P₂ N Q J B h hq hB hJ hh hP₁ hpq).trans (by gcongr)

end Goldbach.IsolatedLoggap
