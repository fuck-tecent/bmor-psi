import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DecoupleTransfer
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDecouple
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Directional

/-! Paired short-shape estimates on the two integer lifts. -/
noncomputable section
namespace ShortAP.Decouple
open Finset Filter ShortAP.Directional
open scoped BigOperators

private theorem large_eventually {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X in atTop, 1 ≤ X ∧ 41 ≤ (L X:ℝ) ∧ 1000 ≤ δ^2*(L X:ℝ) ∧ 100 * H X ≤ X := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp L_tendsto
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 41),
    ht.eventually (eventually_ge_atTop (1000 / δ^2)), eventually_H_le] with X hx hl hb hh
  exact ⟨hx,hl, (div_le_iff₀' (by positivity : 0 < δ^2)).mp hb,hh⟩

theorem lift_P (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {q : ℕ} {ν : ℤ → ℝ} {E J Y : Finset ℤ}
      {A B : Vec 2 → Fin 2 → ℤ} {r s : ℤ},
      q.Prime → L X ^ 59 ≤ q ^ 10 → 20 * q * W X ≤ H X →
      LiftP q A B r s → LinearShift A r → LinearShift B s →
      (∀ l ∈ box 2 q, ∀ i, |A l i| ≤ 10 * (q:ℤ)) →
      (∀ l ∈ box 2 q, ∀ i, |B l i| ≤ 10 * (q:ℤ)) →
      Sieve X ν → Long X J → Long X Y →
      (∀ x ∈ J, (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ)) →
      (∀ y ∈ Y, (X:ℤ) ≤ 4*y ∧ 10*y ≤ 19*(X:ℤ)) →
      (∀ n ∈ E, ∀ y ∈ Y, (X:ℤ) ≤ 4*(n-y) ∧ 10*(n-y) ≤ 19*(X:ℤ)) →
      (∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y) →
      (X:ℝ) ≤ (E.card:ℝ)*(L X:ℝ)^C → (∀ n ∈ E, |n| ≤ 2*(X:ℤ)) →
      Reflected q X A B ν E J Y ε := by
  let δ := ε / 200
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨η,_,hr⟩ := crt_bounds C hd
  filter_upwards [large_eventually hd, hr, test_P C (pow_pos hd 2)] with X hx hc ht
  intro q ν E J Y A B r s hq hq₁ hq₂ hr hA hB ha hb hs hj hy hu hv hv' hY he hE
  have htx := ht hq hq₁ hq₂ hr hA hB ha hb hs hj hy hu hY he hE
  have step := transfer (C:=C) (η:=η) hc hd (by decide) hx.1 hx.2.1 hx.2.2.1
    hx.2.2.2 hq₂ ha hb hs hj hy hu hv hv' hY he hE htx
  rwa [show 200 * δ = ε by unfold δ; ring] at step

theorem lift_T (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {q : ℕ} {ν : ℤ → ℝ} {E J Y : Finset ℤ}
      {A : Vec 4 → Fin 2 → ℤ} {B : Vec 4 → Fin 4 → ℤ} {r s : ℤ},
      q.Prime → L X ^ 59 ≤ q ^ 10 → 20 * q * W X ≤ H X →
      LiftT q A B r s → LinearShift A r → LinearShift B s →
      (∀ l ∈ box 4 q, ∀ i, |A l i| ≤ 10 * (q:ℤ)) →
      (∀ l ∈ box 4 q, ∀ i, |B l i| ≤ 10 * (q:ℤ)) →
      Sieve X ν → Long X J → Long X Y →
      (∀ x ∈ J, (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ)) →
      (∀ y ∈ Y, (X:ℤ) ≤ 4*y ∧ 10*y ≤ 19*(X:ℤ)) →
      (∀ n ∈ E, ∀ y ∈ Y, (X:ℤ) ≤ 4*(n-y) ∧ 10*(n-y) ≤ 19*(X:ℤ)) →
      (∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y) →
      (X:ℝ) ≤ (E.card:ℝ)*(L X:ℝ)^C → (∀ n ∈ E, |n| ≤ 2*(X:ℤ)) →
      Reflected q X A B ν E J Y ε := by
  let δ := ε / 200
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨η,_,hr⟩ := crt_bounds C hd
  filter_upwards [large_eventually hd, hr, test_T C (pow_pos hd 2)] with X hx hc ht
  intro q ν E J Y A B r s hq hq₁ hq₂ hr hA hB ha hb hs hj hy hu hv hv' hY he hE
  have htx := ht hq hq₁ hq₂ hr hA hB ha hb hs hj hy hu hY he hE
  have step := transfer (C:=C) (η:=η) hc hd (by decide) hx.1 hx.2.1 hx.2.2.1
    hx.2.2.2 hq₂ ha hb hs hj hy hu hv hv' hY he hE htx
  rwa [show 200 * δ = ε by unfold δ; ring] at step

end ShortAP.Decouple
