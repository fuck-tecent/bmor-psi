import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PrunedAnchorConcentration

namespace Goldbach.IsolatedLoggap

open Finset Filter
open scoped BigOperators Classical


theorem eventually_inverse_small_sieve_le_rpow {M k : ℝ} (hM : 0 < M) (hk : 0 < k) :
    ∀ᶠ H : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ ⌊H^M⌋₊) →
      (sieveDensity P)⁻¹ ≤ H^k := by
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp eventually_reciprocal_sum
  have hs : 0 < 1/(M^4) := by positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 4 hk).bound hs
  filter_upwards [eventually_ge_atTop (2:ℝ), hlog,
    (tendsto_rpow_atTop hM).eventually_ge_atTop ((max U₀ 2:ℕ):ℝ)] with H hH hHlog hB
  intro P hP
  let B := ⌊H^M⌋₊
  have hH0 : 0 < H := by linarith
  have hB' : max U₀ 2 ≤ B := (Nat.le_floor_iff (by positivity)).2 hB
  have hB₂ : 2 ≤ B := (le_max_right _ _).trans hB'
  have hBlog : 0 < Real.log (B:ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < B by omega))
  have hden := (sieveDensity_pos_le_one P (fun p hp => (hP p hp).1)).1
  have hsuminv := hU₀ B ((le_max_left _ _).trans hB') P hP
  have hd : (sieveDensity P)⁻¹ ≤ Real.log (B:ℝ)^4 := by
    apply (Real.log_le_log_iff (inv_pos.mpr hden) (by positivity)).1
    rw [Real.log_inv, Real.log_pow]
    norm_num
    linarith [log_sieveDensity_lower P (fun p hp => (hP p hp).1)]
  have hBval : (B:ℝ) ≤ H^M := Nat.floor_le (by positivity)
  have hBupper : Real.log (B:ℝ) ≤ M*Real.log H := by
    rw [← Real.log_rpow hH0]
    exact Real.log_le_log (by exact_mod_cast (show 0 < B by omega)) hBval
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have hh : Real.log H ^ (4:ℕ) ≤ (1/M^4)*H^k := by
    rw [← Real.rpow_natCast, show ((4:ℕ):ℝ) = 4 by norm_num]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogH _),
      abs_of_nonneg (Real.rpow_nonneg hH0.le _)] using hHlog
  calc
    _ ≤ Real.log (B:ℝ)^4 := hd
    _ ≤ (M*Real.log H)^4 := by gcongr
    _ = M^4 * (Real.log H)^4 := by ring
    _ ≤ M^4 * ((1/M^4)*H^k) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by field_simp


theorem mean_badAnchorsAfterPruning_at_scale (P₁ P₂ : Finset ℕ)
    (N : Finset ℤ) (Y J : ℕ) (Q : Finset ℕ) (l : ℤ)
    [∀ p : P₁, NeZero (p:ℕ)] [∀ p : P₂, NeZero (p:ℕ)]
    (hP₂ : ∀ p ∈ P₂, p.Prime) (hcover : CoversStarts N Q J Y l)
    (hJ : 0 < J) (hQ : Q.Nonempty)
    {M ε H y C : ℝ} (hH : 0 < H)
    (hm : mean₂ (fun a₁ a₂ =>
      ∑ q ∈ badPrimeSteps P₁ P₂ Y Q l J (y/H^(1+ε)) a₁ a₂,
        stepWeightSum P₁ P₂ Y l J a₁ a₂ q) ≤ C*y*Q.card/H^(M-4-2*ε)) :
    mean₂ (fun a₁ a₂ =>
      ((badAnchorsAfterPruning P₁ P₂ N Y Q l J (y/H^(1+ε))
        (anchorCenter P₂ Q J/H^(1+ε)) a₁ a₂).card:ℝ)) ≤
      C*sieveDensity P₂*y/H^(M-5-3*ε) := by
  have hσ := (sieveDensity_pos_le_one P₂ hP₂).1
  have hJ' : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hQ' : 0 < (Q.card:ℝ) := by exact_mod_cast hQ.card_pos
  have hC : 0 < anchorCenter P₂ Q J := by unfold anchorCenter; positivity
  have hh : 0 < H^(1+ε) := Real.rpow_pos_of_pos hH _
  refine (mean_badAnchorsAfterPruning_le P₁ P₂ N Y J Q l hP₂ hcover (div_pos hC hh) hm).trans_eq ?_
  rw [show M-4-2*ε = (M-5-3*ε)+(1+ε) by ring, Real.rpow_add hH]
  unfold anchorCenter
  field_simp [hσ.ne',hJ'.ne',hQ'.ne',hh.ne']



theorem eventually_pruning_failure_le {M ε : ℝ} (hε : 0 < ε) (hM : 6+5*ε < M) :
    ∀ᶠ H : ℝ in atTop, ∀ (P₁ P₂ : Finset ℕ) (y C : ℝ),
      (∀ p ∈ P₁, p.Prime ∧ p ≤ ⌊H^M⌋₊) → (∀ p ∈ P₂, p.Prime) → 0 < y → 0 ≤ C →
      ∀ (f : ResidueChoices P₁ → ResidueChoices P₂ → ℝ)
        [∀ p : P₁, NeZero (p:ℕ)] [∀ p : P₂, NeZero (p:ℕ)],
        (∀ a₁ a₂, 0 ≤ f a₁ a₂) →
        mean₂ f ≤ C*sieveDensity P₂*y/H^(M-5-3*ε) →
        mean₂ (fun a₁ a₂ =>
          if sieveDensity P₁*sieveDensity P₂*y/H^(1+ε) < f a₁ a₂ then (1:ℝ) else 0) ≤
          C/H^ε := by
  have hM0 : 0 < M := by linarith
  have hk : 0 < M-6-5*ε := by linarith
  filter_upwards [eventually_inverse_small_sieve_le_rpow hM0 hk, eventually_ge_atTop (2:ℝ)]
    with H hsmall hH
  intro P₁ P₂ y C hP₁ hP₂ hy hC f _ _ hf hmean
  have hH0 : 0 < H := by linarith
  have hσ₁ := (sieveDensity_pos_le_one P₁ (fun p hp => (hP₁ p hp).1)).1
  have hσ₂ := (sieveDensity_pos_le_one P₂ hP₂).1
  have hpow (r : ℝ) : 0 < H^r := Real.rpow_pos_of_pos hH0 r
  have hcap : 0 < sieveDensity P₁*sieveDensity P₂*y/H^(1+ε) := by positivity
  refine (mean₂_bad_event_le f hf hcap).trans ((div_le_div_of_nonneg_right hmean hcap.le).trans ?_)
  calc
    _ = (C*(sieveDensity P₁)⁻¹)/(H^ε * H^(M-6-5*ε)) := by
      rw [show M-5-3*ε = (1+ε)+ε+(M-6-5*ε) by ring, Real.rpow_add hH0, Real.rpow_add hH0]
      field_simp [hσ₁.ne',hσ₂.ne',hy.ne',(hpow (1+ε)).ne']
    _ ≤ (C*H^(M-6-5*ε))/(H^ε * H^(M-6-5*ε)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsmall P₁ hP₁) hC) (by positivity)
    _ = _ := by field_simp



theorem eventually_gabdullin_pruning_concentration {ξ M K A ε : ℝ}
    (hξ : 1 < ξ) (hK : 0 < K) (hA : 1 ≤ A) (hε : 0 < ε) (hM : 6+5*ε < M) :
    ∃ C H₀ : ℝ, 0 < C ∧ 2 ≤ H₀ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (y H : ℝ) (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (Y : ℕ) (l : ℤ) (i : ℕ)
        [∀ p : P₁, NeZero (p:ℕ)] [∀ p : P₂, NeZero (p:ℕ)],
        x ≤ y → y ≤ x^2 → H₀ ≤ H → H^2*Real.log (Real.log x)^2 ≤ Real.log x →
        (i = 1 ∨ i = 3) →
        (∀ p ∈ P₁, p.Prime ∧ p ≤ ⌊H^M⌋₊) →
        (∀ p ∈ P₂, p.Prime ∧ ⌊H^M⌋₊ < p ∧ p ≤ ⌊(y/H)/ξ⌋₊) →
        ⌊y/H⌋₊ ≤ Y → (Y:ℝ) ≤ A*y →
        let Q := primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊
        let J := ⌊K*H⌋₊
        CoversStarts N Q J Y l → 0 < J → Q.Nonempty →
        let f := fun a₁ a₂ =>
          ((badAnchorsAfterPruning P₁ P₂ N Y Q l J (y/H^(1+ε))
            (anchorCenter P₂ Q J/H^(1+ε)) a₁ a₂).card:ℝ)
        mean₂ f ≤ C*sieveDensity P₂*y/H^(M-5-3*ε) ∧
        mean₂ (fun a₁ a₂ => if sieveDensity P₁*sieveDensity P₂*y/H^(1+ε) < f a₁ a₂
          then (1:ℝ) else 0) ≤ C/H^ε := by
  obtain ⟨C,H₁,hC,hH₁,hstep⟩ :=
    eventually_gabdullin_bad_prime_steps hξ (show 2 < M by linarith) hK hA hε.le
  obtain ⟨H₂,hprune⟩ := eventually_atTop.mp (eventually_pruning_failure_le hε hM)
  refine ⟨C,max H₁ H₂,hC,hH₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hstep,eventually_ge_atTop (1:ℝ)] with x hstep hx
  intro y H P₁ P₂ N Y l i _ _ hxy hy hH hcap hi hP₁ hP₂ hY hYA
  dsimp only
  intro hcover hJ hQ
  have hH₁' : H₁ ≤ H := (le_max_left _ _).trans hH
  have hH₂' : H₂ ≤ H := (le_max_right _ _).trans hH
  have hy' : 0 < y := by linarith
  have hH' : 0 < H := by linarith [hH₁.trans hH₁']
  have hprime₂ : ∀ p ∈ P₂, p.Prime := fun p hp => (hP₂ p hp).1
  have hm := (hstep y H P₁ P₂ Y l i hxy hy hH₁' hcap hi
    (fun p hp => (hP₁ p hp).1) hP₂ hY hYA).2
  have hcount := mean_badAnchorsAfterPruning_at_scale P₁ P₂ N Y _ _ l hprime₂ hcover hJ hQ hH' hm
  exact ⟨hcount,hprune H hH₂' P₁ P₂ y C hP₁ hprime₂ hy' hC.le _ (fun _ _ => by positivity) hcount⟩

end Goldbach.IsolatedLoggap
