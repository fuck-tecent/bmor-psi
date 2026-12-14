import Conjectures.Goldbach.Anon03Single.AsOuterBounds
import Conjectures.Goldbach.Anon03Single.AsChar
import Conjectures.Goldbach.Anon03Single.AsGcd

open Finset Filter ArithmeticFunction
open scoped Classical
noncomputable section
namespace ASingle

/-- The exceptional set is charged on the progression itself. Only the
remaining sum is expanded in characters and split by the common divisor. -/
theorem outer
    (atyp : ∀ {ε B D : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < D → ∀ k : ℕ,
      ∀ᶠ H : ℕ in atTop, ∀ a T q b : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log H)^B →
        (H:ℝ)/(Real.log H)^D ≤ T → a + T ≤ H →
        (((Ico a (a+T)).filter fun n => n % q = b % q ∧ ¬ Typical ε H k n).card:ℝ)
          ≤ (T:ℝ)/q*(Real.log H)^(-(1/2:ℝ)+ε/2))
    (core : Core) : (by
  classical
  exact
    let l := fun n : ℕ => (-1 : ℝ)^n.primeFactorsList.length
    ∀ B D ε : ℝ, 0 < B → 0 < D → 0 < ε → ε < 1/2 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ X a H h q b : ℕ, N ≤ X → X ≤ a → a+H ≤ 2*X → (X : ℝ)/(Real.log X)^D ≤ H →
    1 ≤ h → (h : ℝ) ≤ (Real.log X)^B → 1 ≤ q → (q : ℝ) ≤ (Real.log X)^B →
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → f 1 = 1 → (∀ m n, Nat.Coprime m n → f (m*n) = f m * f n) → ‖∑ n ∈ (Finset.Ico a (a+H)).filter (fun n => n % q = b % q), (f n * (l (n+h) : ℂ))‖ ≤ C * ((H : ℝ)/q) * (Real.log X)^(-1/2+ε)) := by
  intro l B D ε hB hD he he'
  have he1 : ε < 1 := by linarith
  let D' := D+B+1
  have hD' : 0 < D' := by unfold D'; positivity
  let A := D'+B+1
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨k, _, ht⟩ := typical_unrestricted core he he1 hB hA
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.mp
    ((ht.and (atyp he he1 hB hD' k)).and (pool_coprime he hB))
  have hl : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((eventually_ge_atTop H₀).and (eventually_ge_atTop 1)).and (hl.eventually_ge_atTop 4))
  refine ⟨3, by norm_num, N, ?_⟩
  intro X a T h q b hx hx' hend hlength hh hh' hq hq' f hf _ hm
  obtain ⟨⟨hX₀,hX⟩,hL⟩ := hN X hx
  let H := 4*X*h
  have h4 : (H:ℝ) = 4 * (X:ℝ) * h := by unfold H; push_cast; rfl
  have hd : h ∣ H := dvd_mul_left h _
  obtain ⟨hXH,haH⟩ := Outer.endpoints hX hh hend
  obtain ⟨⟨hgood,hbad⟩,hc⟩ := hH₀ H (hX₀.trans hXH)
  have hXM : Real.log (X:ℝ) ≤ Real.log (H:ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hX) (Nat.cast_le.mpr hXH)
  have hpow := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log (X:ℝ)) hXM hB.le
  have hvol := Outer.volume (Nat.cast_nonneg X) (Nat.cast_nonneg T) hB hD hL hXM hh' h4 hlength
  have hqM := hq'.trans hpow
  obtain ⟨hs,hb⟩ := Outer.gain (Nat.cast_nonneg T) (Nat.cast_pos.mpr hq)
    hL hXM he he' hqM hvol
  let E := (T:ℝ) / q * (Real.log X) ^ (-1/2+ε)
  let P := Typical ε H k
  let R := fun n : ℕ => n % q = b % q
  let W := fun n : ℕ => (l (n+h) : ℂ)
  have hmain : ‖∑ n ∈ ((Ico a (a+T)).filter R).filter P, f n * W n‖ ≤ 2 * E := by
    have hcomm : ((Ico a (a+T)).filter R).filter P = ((Ico a (a+T)).filter P).filter R := by
      ext n
      simp only [mem_filter, and_right_comm]
    rw [hcomm]
    have hpos : ∀ n ∈ (Ico a (a+T)).filter P, 0 < n := fun n hn =>
      (hX.trans hx').trans (mem_Ico.mp (mem_filter.mp hn).1).1
    refine char_bound hq (hc q hq hqM) b f hf hm _ hpos W _ ?_
    intro F σ hF
    refine Outer.window a T h H (hX.trans hx') haH P F E ?_
    intro Y hY
    exact (hgood Y h hh hd (hh'.trans hpow) hY F σ hF).trans hs
  have hrest :
      ‖∑ n ∈ ((Ico a (a+T)).filter R).filter (fun n => ¬ P n), f n * W n‖ ≤ E := by
    rw [filter_filter]
    exact (Outer.trivial_sum _ f hf h).trans ((hbad a T q b hq hqM hvol
      ((Nat.le_add_right _ h).trans haH)).trans hb)
  change ‖∑ n ∈ (Ico a (a+T)).filter R, f n * W n‖ ≤
    3 * ((T:ℝ) / q) * (Real.log X) ^ (-1/2+ε)
  rw [← sum_filter_add_sum_filter_not _ P]
  exact (norm_add_le _ _).trans ((add_le_add hmain hrest).trans_eq (by unfold E; ring))

end ASingle
