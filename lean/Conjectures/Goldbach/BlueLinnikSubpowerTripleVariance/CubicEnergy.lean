import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.FiberTests
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrdersOfTwo
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.WheelCompare

/- FiberCombine -/
section

/-! Combine the periodic and incomplete shift bounds on one class. -/

namespace GBLin.Fiber
open Finset Filter
open scoped BigOperators ComplexConjugate
noncomputable section
open CP
variable {T d m : ℕ} [NeZero T]

theorem high_add (h : Fin d → Fin m → ZMod T) (f g : ZMod T → ℝ) :
    high h (f+g) ≤ 2 * high h f + 2 * high h g := by
  unfold high
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have he : coef (fun t => ((f+g) t:ℂ)) j =
      coef (fun t => (f t:ℂ)) j + coef (fun t => (g t:ℂ)) j := by
    simp only [coef, Pi.add_apply, Complex.ofReal_add, add_mul, expect_add_distrib]
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by
    nlinarith [sq_nonneg (‖coef (fun t => (f t:ℂ)) j‖ - ‖coef (fun t => (g t:ℂ)) j‖)])

theorem weight_add (h : Fin d → Fin m → ZMod T) {f g : ZMod T → ℝ} {u : ℝ}
    (hf : TwoWeight h f u) (hg : TwoWeight h g u) : TwoWeight h (f+g) (2*u) := by
  intro a b
  let X := back h b (back h a f)
  let Y := back h b (back h a g)
  have eq (a : Fin d) (p q : ZMod T → ℝ) : back h a (p+q) = back h a p + back h a q := by
    funext t
    simp only [back, Pi.add_apply, expect_add_distrib]
  rw [eq, eq]
  calc
    _ ≤ 2 * sqMean X + 2 * sqMean Y := by
      rw [sqMean, sqMean, sqMean, mul_expect, mul_expect, ← expect_add_distrib]
      refine expect_le_expect fun t _ => ?_
      change (X t + Y t)^2 ≤ _
      nlinarith [sq_nonneg (X t - Y t)]
    _ ≤ _ := by
      have hx : sqMean X ≤ u^2 := hf a b
      have hy : sqMean Y ≤ u^2 := hg a b
      linarith

theorem coef_zero (f : ZMod T → ℝ) :
    coef (fun t => (f t:ℂ)) 0 = ((𝔼 t, f t:ℝ):ℂ) := by
  simp [coef, phase_char, Complex.ofReal_expect]

theorem density_zero [NeZero d] [NeZero m] (h : Fin d → Fin m → ZMod T) :
    density phase h 0 = 1 := by
  simp [density, CP.sym, phase_char]

theorem high_mean [NeZero d] [NeZero m] (h : Fin d → Fin m → ZMod T) (w : ZMod T → ℝ) :
    (𝔼 t, w t)^2 ≤ high h w := by
  have he : (𝔼 t, w t)^2 = ‖coef (fun t => (w t:ℂ)) 0‖^2 := by
    rw [coef_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [he]
  exact single_le_sum (f := fun j => ‖coef (fun t => (w t:ℂ)) j‖^2)
    (fun _ _ => by positivity) (mem_filter.mpr ⟨mem_univ _, by rw [density_zero]; norm_num⟩)

theorem prime_ineq (M T r : ℕ) [NeZero T] (hr : r < M) (u : ℝ → ℝ)
    (h₀ : 0.28566 * Real.log ((M*T:ℕ):ℝ) ≤ ShiftSel.G u (cutoffR (M*T)) 2)
    (h₁ : ShiftSel.G u (cutoffR (M*T)) 2 ≤ ShiftSel.G u (cutoffR (M*T)) 1)
    (h₂ : 1 ≤ ShiftSel.G u (cutoffR (M*T)) 2) (t : ZMod T) :
    0 ≤ primeSite M T r t ∧ 0 ≤ selSite u M T r t ∧
      primeSite M T r t ≤ 3.501 * selSite u M T r t := by
  have hn : 0 ≤ normW M := by unfold normW; positivity
  have hx : 0 ≤ selSite u M T r t :=
    mul_nonneg hn (ShiftSel.F_nonneg _ _ _)
  refine ⟨?_, hx, ?_⟩
  · rw [primeSite, primeAt]
    exact ite_nonneg (mul_nonneg hn (pw_nonneg _)) le_rfl
  change primeAt M (M*T) (r+M*t.val) ≤ _
  rw [primeAt]
  split_ifs with h
  · rw [pw]
    split_ifs with hp
    · have hlt : r + M*t.val ≤ M*T := calc
        _ ≤ M * (t.val + 1) := by rw [mul_add, mul_one, add_comm]; omega
        _ ≤ _ := Nat.mul_le_mul_left M t.val_lt
      have hf := ShiftSel.prime_pointwise u h₀ h₁ h₂ hp h hlt
      rw [selSite, mul_left_comm]
      push_cast at hf ⊢
      exact mul_le_mul_of_nonneg_left hf hn
    · rw [mul_zero]; positivity
  · positivity

variable [NeZero d] [NeZero m]

theorem centered_mean {w : ZMod T → ℝ} (h : Fin d → Fin m → ZMod T) {u : ℝ}
    (hu : 0 ≤ u) (hw : high h (w-1) ≤ u^2) : (𝔼 t, w t) ≤ 1 + u := by
  have hle := (high_mean h _).trans hw
  simp only [Pi.sub_apply, Pi.one_apply, expect_sub_distrib, expect_const,
    univ_nonempty] at hle
  nlinarith

theorem weight_inputs (h : Fin d → Fin m → ZMod T)
    (s X f : ZMod T → ℝ) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1)
    (hs : high h (s-f) ≤ (u/8)^2)
    (hx : TwoWeight h (X-f) (u/8)) (hf : TwoWeight h (f-1) (u/8)) :
    (𝔼 t, s t) ≤ 1+u ∧ (𝔼 t, X t) ≤ 1+u ∧ TwoWeight h (X-1) u ∧
      high h (s-1) ≤ u := by
  have h₁ : high h (s-1) ≤ u^2 := by
    have hi := high_add h (s-f) (f-1)
    rw [sub_add_sub_cancel] at hi
    nlinarith [high_of_weight h hf]
  have h₂ := weight_add h hx hf
  rw [sub_add_sub_cancel] at h₂
  have h₃ : high h (X-1) ≤ u^2 := by nlinarith [high_of_weight h h₂]
  refine ⟨centered_mean h hu.le h₁, centered_mean h hu.le h₃, ?_, by nlinarith⟩
  intro a b
  exact (h₂ a b).trans (by nlinarith)


end
end GBLin.Fiber

end

/- FiberCore -/
section

/-! The two conditional translations and high-frequency cutoff bound the cubic mass. -/

namespace GBLin.Fiber
open Finset Filter
open scoped BigOperators ComplexConjugate
noncomputable section
open CP
variable {T d m : ℕ} [NeZero T]

def spectralMass (h : Fin d → Fin m → ZMod T) (w : ZMod T → ℂ) : ℝ :=
  ∑ j, ‖coef w j‖^2 * density phase h j ^ 3

private theorem scale_cancel (s : Finset (ZMod T)) (f : ZMod T → ℝ) :
    scaleMean (ZMod T) * (∑ i ∈ s, f i * T) = ∑ i ∈ s, f i := by
  rw [scaleMean, ZMod.card, ← sum_mul, mul_comm, mul_assoc,
    mul_one_div, div_self (show (T:ℝ) ≠ 0 by exact_mod_cast NeZero.ne T), mul_one]

theorem fiber_core {K ε : ℝ} (hK : 1 ≤ K) (he : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧
      ∀ (T d m : ℕ) [NeZero T] [NeZero d] [NeZero m]
        (h : Fin d → Fin m → ZMod T) (s X f : ZMod T → ℝ),
      (∀ t, 0 ≤ s t ∧ 0 ≤ X t ∧ s t ≤ 3.501 * X t) →
      high h (s-f) ≤ (v/8)^2 → TwoWeight h (X-f) (v/8) →
      TwoWeight h (f-1) (v/8) →
      let w := fun t => ((s t-1:ℝ):ℂ)
      TwoSignal phase h (coef w) K →
      ‖coef (fun t => (s t:ℂ)) 0‖ ≤ 1+ε ∧ spectralMass h w ≤ 0.920368 + ε := by
  obtain ⟨u,hu,hu',hc⟩ := density_bound K ε hK he
  let v := min u ε
  have hv : 0 < v := lt_min hu he
  have hle : v ≤ u := min_le_left _ _
  have hv' := hle.trans hu'
  refine ⟨v,hv,hv',?_⟩
  intro T d m _ _ _ h s X f hdom hi hw hm w hF
  obtain ⟨hs,hx,hW,hr⟩ := weight_inputs h s X f v hv hv' hi hw hm
  constructor
  · rw [coef_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (expect_nonneg fun t _ => (hdom t).1)]
    exact hs.trans (by gcongr; exact min_le_right _ _)
  · have h₁ : TwoWeight h (X-1) u :=
      fun a b => (hW a b).trans (pow_le_pow_left₀ hv.le hle _)
    have h₂ : ∀ t, (((s-1) t:ℝ):ℂ) = synth phase (coef w) t := by
      rw [synth_coef]
      exact fun _ => rfl
    have h₃ : scaleMean (ZMod T) *
        (∑ i with (5221:ℝ)/10000 < density phase h i, ‖coef w i‖^2 * T) ≤ u := by
      rw [scale_cancel _ (fun i => ‖coef w i‖^2)]
      exact hr.trans hle
    have hh := hc phase h (T:ℝ) (coef w) s X (by positivity) phase_waves phase_orth h₂
      (fun t => (hdom t).1) (fun t => (hdom t).2.1) (fun t => (hdom t).2.2)
      (hs.trans (by gcongr)) (hx.trans (by gcongr)) h₁ hF h₃
    rw [scale_cancel _ (fun i => ‖coef w i‖^2 * density phase h i^3),
      show (2.501:ℝ)*(368/1000) = 0.920368 by norm_num] at hh
    exact hh

end
end GBLin.Fiber

end

/- CycleWheel -/
section

/-! Choosing the even cycle modulus and its coprime auxiliary wheel.
The reciprocal-order estimate comes from OrderTailMain. The squarefree
divisibility argument follows the prime-factor step in TupleSieveEngine. -/

namespace GBLin.Fiber
open Finset

private theorem wheel_contains {Q P : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ max P 127 → p ∣ 2 * Q) :
    255 * 7 * 31 * 127 ∣ Q := by
  let S : Finset ℕ := {3, 5, 7, 17, 31, 127}
  have he : 255 * 7 * 31 * 127 = ∏ p ∈ S, p := by norm_num [S]
  have hp : ∀ p ∈ S, p.Prime ∧ p ≤ 127 ∧ p ≠ 2 := by
    unfold S
    decide +kernel
  rw [he]
  apply prod_primes_dvd Q (fun p h' => (hp p h').1.prime)
  intro p h'
  obtain ⟨hpr,hle,hne⟩ := hp p h'
  apply ((hpr.dvd_mul).mp (h p hpr (hle.trans (le_max_right _ _)))).resolve_left
  exact fun h₂ => hne ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h₂)

private theorem wheel_mod {Q d : ℕ} (ho : Odd Q) (hs : Squarefree Q)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ 2*Q → p ≠ 2 → p ∣ 2^d-1) :
    2^d ≡ 1 [MOD Q] := by
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' Nat.one_le_two_pow, ← Nat.prod_primeFactors_of_squarefree hs]
  refine prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  exact hdiv p (Nat.prime_of_mem_primeFactors hp) (hd.mul_left 2)
    (fun h₂ => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (h₂ ▸ hd)))

private theorem wheel_shift {Q d : ℕ} (h : 2^d ≡ 1 [MOD Q]) (m : ℕ) :
    shiftDiv d m (2*Q) := by
  intro a i
  have hi := h.pow i.val
  rw [← pow_mul, one_pow] at hi
  exact Nat.mul_dvd_mul (dvd_pow_self 2 (Nat.succ_ne_zero _))
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hi.symm)

theorem cycle_wheel (η : ℝ) (he : 0 < η) (P : ℕ) :
    ∃ d Q : ℕ, 0 < d ∧ 0 < Q ∧ Odd Q ∧ Squarefree Q ∧ Squarefree (2*Q) ∧
      255*7*31*127 ∣ Q ∧ 2^d ≡ 1 [MOD Q] ∧ (∀ m : ℕ, shiftDiv d m (2*Q)) ∧
      (∀ p : ℕ, p.Prime → p ≤ P → p ∣ 2*Q) ∧ TupleOrder d (2*Q) (3^24-1) (1+η) := by
  obtain ⟨d, M, hd, hM, hs, ⟨Q,rfl⟩, hp, hdiv, ht⟩ :=
    exists_tuple_order (3^24-1) η (by norm_num) he (max P 127)
  obtain ⟨hc,_,hsQ⟩ := Nat.squarefree_mul_iff.mp hs
  have ho := Nat.coprime_two_left.mp hc
  have h := wheel_mod ho hsQ hdiv
  exact ⟨d,Q,hd,by omega,ho,hsQ,hs,wheel_contains hp,h,wheel_shift h,
    (fun p hpr hle => hp p hpr (hle.trans (le_max_left _ _))),ht⟩

theorem extra_wheel (M Y : ℕ) (hM : 0 < M) :
    ∃ E : ℕ, 0 < E ∧ Squarefree E ∧ E.Coprime M ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ M*E := by
  let s := (range (Y+1)).filter fun p => p.Prime ∧ p ∉ M.primeFactors
  have hs (p : ℕ) (hp : p ∈ s) := (mem_filter.mp hp).2
  have hp (p : ℕ) (hp : p ∈ s) : p.Prime := (hs p hp).1
  refine ⟨∏ p ∈ s, p, prod_pos fun p h => (hp p h).pos, ?_, ?_, ?_⟩
  · have h := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
    rwa [Nat.primeFactors_prod hp] at h
  · refine Nat.Coprime.prod_left fun p h => (hp p h).coprime_iff_not_dvd.mpr ?_
    exact fun hd => (hs p h).2 (Nat.mem_primeFactors.mpr ⟨hp p h,hd,hM.ne'⟩)
  · intro p hpr hle
    by_cases h : p ∈ M.primeFactors
    · exact (Nat.dvd_of_mem_primeFactors h).mul_right _
    · have hm : p ∈ s := mem_filter.mpr ⟨mem_range_succ_iff.mpr hle,hpr,h⟩
      exact (dvd_prod_of_mem (fun p => p) hm).mul_left M

end GBLin.Fiber

end

/- FiberEstimate -/
section

/-! Choose the wheel after the uniform fourth-moment and covariance tolerances. -/

namespace GBLin.Fiber
open Finset Filter
open scoped BigOperators ComplexConjugate
noncomputable section

open LinnikK3Outside.SteppedVariance (model)
open scoped ContDiff

def HasRealWeight : Prop :=
  ∀ d : ℕ, 0 < d → ∀ u : ℝ → ℝ,
    ContDiff ℝ ∞ u → HasCompactSupport u →
    (∀ x, 0 ≤ u x ∧ u x ≤ 1) → (∀ x, 1 ≤ x → u x = 0) →
    (∀ x, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → u x = 1) → RealWeight u d

def MassBound (M T d m : ℕ) [NeZero T] (ε : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → r < M → r.Coprime M →
    ‖coef (fun t => (primeSite M T r t:ℂ)) 0‖ ≤ 1+ε ∧
    spectralMass (shifts T M d m) (diffSite M T r) ≤ 0.920368 + ε

theorem choose_fibers (hw : HasRealWeight) (ε : ℝ) (he : 0 < ε) :
    ∃ d Q : ℕ, 0 < d ∧ 0 < Q ∧ Odd Q ∧ Squarefree Q ∧ 255*7*31*127 ∣ Q ∧
      2^d ≡ 1 [MOD Q] ∧ (∀ m, shiftDiv d m (2*Q)) ∧
      ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m],
        aligned d m (2*Q) T → MassBound (2*Q) T d m ε := by
  obtain ⟨K,hK,signal⟩ := two_signal
  obtain ⟨v,hv,hv',hcore⟩ := fiber_core hK he
  let η := (v/8)^2/2
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := by unfold η; nlinarith
  have hroot : Real.sqrt (2 * η) = v/8 := by
    rw [show 2 * η = (v/8)^2 by unfold η; ring, Real.sqrt_sq (by positivity)]
  obtain ⟨d,Q,hd,hq,ho,hs,hS,hB,h₂,hdiv,_,hord⟩ := cycle_wheel η hη 1
  have : NeZero d := ⟨hd.ne'⟩
  let M := 2*Q
  have hM : 0 < M := by unfold M; positivity
  have : NeZero M := ⟨hM.ne'⟩
  have ht : 2 ∣ M := dvd_mul_right _ _
  obtain ⟨u,hu,hc,hx,hz,hp,hgain⟩ := ShiftSel.exists_level
  have habs (x : ℝ) : |u x| ≤ 1 := by rw [abs_of_nonneg (hx x).1]; exact (hx x).2
  obtain ⟨Y₁,_,hY₁⟩ := site_high M d hM (show 0 < (v/8)^2 by positivity)
  obtain ⟨Y₂,_,hY₂⟩ := wrap_bound u habs hz (hgain.mono fun _ h => h.2.2) M d hM hS
    (hw d hd u hu hc hx hz hp) (v/8) (by positivity)
  obtain ⟨E,hE,hsE,heM,hext⟩ := extra_wheel M (max Y₁ Y₂) hM
  have h₁ := hY₁ E hE heM (fun p hpr h => hext p hpr (le_max_of_le_left h))
  have h₂' := hY₂ E hE hsE heM (fun p hpr h => hext p hpr (le_max_of_le_right h))
  have h₃ := wheel_bound M d hM ht hη hord E hE hsE heM
  rw [hroot] at h₃
  have h₄ := signal d M hM ht η hη hη' hord
  refine ⟨d,Q,hd,hq,ho,hs,hB,h₂,hdiv,?_⟩
  filter_upwards [h₁, h₂', h₃, h₄, (Aligned.tendsto_mul M).eventually hgain]
    with T hpr hsw hwheel hsig hlev
  intro _ m _ hal r hr hr' hrm
  have hdv := hdiv m
  exact hcore T d m (shifts T M d m) (primeSite M T r) (selSite u M T r)
    (fun t => model E (r+M*t.val))
    (prime_ineq M T r hr' u hlev.1 hlev.2.1 hlev.2.2)
    (hpr m r hr hr' hrm hdv hal) (hsw m r hr hr' hrm hal hdv)
    (hwheel m r hdv hal.1 hal.2) (hsig m r hr' hdv hal)


end
end GBLin.Fiber

end
