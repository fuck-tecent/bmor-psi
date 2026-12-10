import Mathlib
import Conjectures.Goldbach.KcOmegaFundamentalSieve
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Basic
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Crt
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.MertensUp
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Classes

/-! Block (d), KTd: the upper-bound sieve count for the pair `(q, N - a q)` from the
fundamental lemma `Conjectures.Goldbach.KcOmegaFundamentalSieve` (on main), and the reduction
of `R_a([x,y])` to this count. -/

namespace KcSec10.SievePair

open Finset KcSec10.SieveMertens

/-- The good shifts: `q = t + u` and `N - a q` are primes above `Z`. -/
noncomputable def good (N a u M Z : ℕ) : Finset ℕ :=
  (Finset.range M).filter (fun t => (t + u).Prime ∧ Z < t + u ∧ a * (t + u) ≤ N ∧
    (N - a * (t + u)).Prime ∧ Z < N - a * (t + u))

lemma pair_sieve : ∃ CF : ℝ, 0 < CF ∧ ∀ (N a u M Z : ℕ) (ys : ℝ), Adm N a → Even N →
    N ≠ 0 → 2 ≤ Z → (Z : ℝ) < ys →
    ((good N a u M Z).card : ℝ) ≤
      (1 + CF) * (M : ℝ) * ((∏ l ∈ primesUpTo (Z : ℝ), gTwo l) *
        (KcThm114.Sa N a / (2 * KcThm114.twinConst))) + CF * (ys * Real.log ys) := by
  classical
  obtain ⟨CF, hCF, hFS⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  refine ⟨CF, hCF, ?_⟩
  intro N a u M Z ys hA hN hN0 hZ hZy
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hys1 : 1 ≤ ys := by linarith
  have hylog : 0 ≤ ys * Real.log ys := mul_nonneg (by linarith) (Real.log_nonneg hys1)
  have hflo : Nat.floor (Z : ℝ) = Z := Nat.floor_natCast Z
  -- the density
  set V : ℝ := ∏ l ∈ primesUpTo (Z : ℝ), (1 - (rho N a u l : ℝ) / l) with hV
  have hprimes : ∀ l ∈ primesUpTo (Z : ℝ), l.Prime := fun l hl => (Finset.mem_filter.mp hl).2
  have hV0 : 0 ≤ V := Finset.prod_nonneg (fun l hl => local_nonneg hA hN (hprimes l hl))
  have hVle : V ≤ (∏ l ∈ primesUpTo (Z : ℝ), gTwo l) *
      (KcThm114.Sa N a / (2 * KcThm114.twinConst)) := V_le N a u hA hN hN0 (Z : ℝ)
  have hbound : ∀ T : ℝ, 0 ≤ T → T ≤ (M : ℝ) * V + CF * ((M : ℝ) * V + ys * Real.log ys) →
      T ≤ (1 + CF) * (M : ℝ) * ((∏ l ∈ primesUpTo (Z : ℝ), gTwo l) *
        (KcThm114.Sa N a / (2 * KcThm114.twinConst))) + CF * (ys * Real.log ys) := by
    intro T _ hT
    have hMV : (M : ℝ) * V ≤ (M : ℝ) * ((∏ l ∈ primesUpTo (Z : ℝ), gTwo l) *
        (KcThm114.Sa N a / (2 * KcThm114.twinConst))) :=
      mul_le_mul_of_nonneg_left hVle (Nat.cast_nonneg M)
    have h1 : (M : ℝ) * V + CF * ((M : ℝ) * V + ys * Real.log ys) ≤
        (M : ℝ) * ((∏ l ∈ primesUpTo (Z : ℝ), gTwo l) *
          (KcThm114.Sa N a / (2 * KcThm114.twinConst))) +
        CF * ((M : ℝ) * ((∏ l ∈ primesUpTo (Z : ℝ), gTwo l) *
          (KcThm114.Sa N a / (2 * KcThm114.twinConst))) + ys * Real.log ys) := add_le_add hMV (mul_le_mul_of_nonneg_left (add_le_add hMV le_rfl) hCF.le)
    calc T ≤ _ := hT
      _ ≤ _ := h1
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos M with hM | hM
  · have : good N a u M Z = ∅ := by
      subst hM; simp [good]
    rw [this, Finset.card_empty, Nat.cast_zero]
    apply hbound 0 le_rfl
    rw [hM]; simp only [Nat.cast_zero, zero_mul, zero_add]
    exact mul_nonneg hCF.le hylog
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hres := hFS (Z : ℝ) ys (rho N a u) (Cls N a u) (Finset.Ico (0 : ℤ) (M : ℤ)) (M : ℝ)
    hZ2 hZy hMpos
    (fun l hl _ => ⟨rfl, le_min (rho_le_two hA hl) (rho_le_pred hA hN hl),
      fun c hc => cls_lt hc⟩)
    (fun d hd _ _ => KcSec10.SieveCrt.ico_sieve_level M d hd (Cls N a u) (rho N a u)
      (fun p _ => ⟨rfl, fun c hc => cls_lt hc⟩))
  simp only at hres
  set S := (Finset.Ico (0 : ℤ) (M : ℤ)).filter (fun m => ∀ l ∈ (Finset.range
    (Nat.floor (Z : ℝ) + 1)).filter Nat.Prime, Int.toNat (m % (l : ℤ)) ∉ Cls N a u l) with hS
  have hs0 : 0 ≤ Real.log ys / Real.log (Z : ℝ) :=
    div_nonneg (Real.log_nonneg hys1) (Real.log_nonneg (by linarith))
  have hexp : Real.exp (-(Real.log ys / Real.log (Z : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hSle : (S.card : ℝ) ≤ (M : ℝ) * V + CF * ((M : ℝ) * V + ys * Real.log ys) := by
    have h1 : (S.card : ℝ) - (M : ℝ) * V ≤ CF * ((M : ℝ) * V *
        Real.exp (-(Real.log ys / Real.log (Z : ℝ))) + ys * Real.log ys) := (abs_le.mp hres).2
    have hMV0 : 0 ≤ (M : ℝ) * V := mul_nonneg hMpos.le hV0
    have h2 : (M : ℝ) * V * Real.exp (-(Real.log ys / Real.log (Z : ℝ))) ≤ (M : ℝ) * V :=
      mul_le_of_le_one_right hMV0 hexp
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (ys * Real.log ys))) hCF.le
    linarith
  -- injection of the good shifts into the sifted set
  have hinj : (good N a u M Z).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun t : ℕ => (t : ℤ))
    · intro t ht
      try simp only [Finset.mem_coe] at ht ⊢
      rw [good, Finset.mem_filter, Finset.mem_range] at ht
      obtain ⟨htM, hq, hqZ, haq, hr, hrZ⟩ := ht
      simp only [hS, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by positivity, by exact_mod_cast htM⟩, ?_⟩
      intro l hl
      have hlp := hl.2
      have hlZ : l ≤ Z := by
        have := Finset.mem_range.mp hl.1
        rw [hflo] at this; omega
      have hmod : Int.toNat ((t : ℤ) % (l : ℤ)) = t % l := by norm_cast
      rw [hmod]
      exact not_mem_cls hlp hlZ hq hqZ haq hr hrZ
    · intro t₁ _ t₂ _ h
      simpa using h
  have hfinal : ((good N a u M Z).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hinj
  exact hbound _ (Nat.cast_nonneg _) (le_trans hfinal hSle)

end KcSec10.SievePair
