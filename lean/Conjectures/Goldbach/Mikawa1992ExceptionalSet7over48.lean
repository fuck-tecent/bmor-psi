import Mathlib
import Conjectures.Goldbach.ShortWindowPowerExceptions

/- Same argument as the verified proof of the Perelli-Pintz 7/36 statement
(Conjectures.Goldbach.PerelliPintz1993ExceptionalSet7over36, by ustc-major), which rests on
Conjectures.Goldbach.ShortWindowPowerExceptions: the window exponent 2/15 used there is
also below 7/48, so only the exponent comparison changes. -/

theorem Conjectures.Goldbach.Mikawa1992ExceptionalSet7over48 : (letI := Classical.propDecidable;
∀ (A ε : ℝ), 0 < A → 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (X H : ℕ),
      4 ≤ X → ((X : ℝ) ^ (((7 : ℝ) / 48) + ε)) ≤ (H : ℝ) → H ≤ X →
      (((Finset.Ioc X (X + H)).filter (fun k : ℕ =>
          2 ∣ k ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)).card : ℝ) ≤
        C * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := by
  classical
  intro A ε hA hε
  obtain ⟨δ,C,hδ,_,hC,N,hs⟩ := Conjectures.Goldbach.ShortWindowPowerExceptions (1/120) (by norm_num)
  have he := (isLittleO_log_rpow_rpow_atTop A (show 0 < δ/10 by linarith)).bound (show (0:ℝ) < 1 by norm_num)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 he
  let B := max (N:ℝ) (max 4 K)
  let D := max C (B^A)
  have hB : 4 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨D, hC.trans_le (le_max_left _ _), ?_⟩
  intro X H hX hlen hHX
  have hx : (4:ℝ) ≤ X := by exact_mod_cast hX
  have hX1 : (1:ℝ) < X := by linarith
  have hlog := Real.log_pos hX1
  have hh : (0:ℝ) < H := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hlen
  let E := (Finset.Ioc X (X+H)).filter (fun k : ℕ => 2 ∣ k ∧ ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=k)
  suffices bound : (E.card : ℝ) ≤ D*(H:ℝ)*Real.log (X:ℝ)^(-A) by
    convert bound using 1 <;> congr 2 <;> ext n <;> simp [E]
  rw [Real.rpow_neg hlog.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlog A)]
  by_cases large : max (N:ℝ) K ≤ X
  · have hn : N ≤ X := by exact_mod_cast (le_trans (le_max_left _ _) large : (N:ℝ) ≤ X)
    have hshift : ((X+H:ℕ):ℝ) ≤ (X:ℝ)^2 := by
      push_cast
      have hHX' : (H:ℝ) ≤ X := by exact_mod_cast hHX
      nlinarith [mul_nonneg (show 0 ≤ (X:ℝ)-2 by linarith) (show 0 ≤ (X:ℝ) by positivity)]
    have hlength : ((X+H:ℕ):ℝ) ^ ((7:ℝ)/120 + 1/120) < H := by
      calc
        _ ≤ ((X:ℝ)^2)^((7:ℝ)/120+1/120) := Real.rpow_le_rpow (by positivity) hshift (by norm_num)
        _ = (X:ℝ) ^ (2*((7:ℝ)/120+1/120)) := (Real.rpow_natCast_mul (by positivity) 2 _).symm
        _ < (X:ℝ) ^ (7/48+ε) := Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
        _ ≤ _ := hlen
    have hpow := hs (X+H) H (by omega) (by omega) hlength
    have hsub : E ⊆ (Finset.Icc (X+H-H) (X+H)).filter (fun n => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬(Nat.Prime p ∧ Nat.Prime (n-p))) := by
      intro n hn'
      obtain ⟨hnI,hn2,hnp⟩ := Finset.mem_filter.mp hn'
      obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hnI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hhi⟩,by omega,even_iff_two_dvd.mpr hn2,?_⟩
      intro p hp hpairs
      have hp' := Finset.mem_range.mp hp
      exact hnp ⟨p,n-p,hpairs.1,hpairs.2,by omega⟩
    have hc : (E.card:ℝ) ≤ C*(H:ℝ)^(1-δ) := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hpow
    have hl : Real.log (X:ℝ)^A ≤ (X:ℝ)^(δ/10) := by
      have h := hK (X:ℝ) (le_trans (le_max_right _ _) large)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog.le A), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) (δ/10)), one_mul] using h
    have hsm : Real.log (X:ℝ)^A ≤ (H:ℝ)^δ := hl.trans <| by
      rw [show δ/10 = (1/10:ℝ)*δ by ring, Real.rpow_mul (Nat.cast_nonneg X)]
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      exact (Real.rpow_le_rpow_of_exponent_le hX1.le (show (1/10:ℝ) ≤ 7/48+ε by linarith)).trans hlen
    calc
      _ ≤ (C*(H:ℝ)^(1-δ))*(H:ℝ)^δ := mul_le_mul hc hsm (Real.rpow_nonneg hlog.le _) (by positivity)
      _ = C * H := by rw [mul_assoc, ← Real.rpow_add hh]; ring_nf; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le
  · have hshort : (X:ℝ) ≤ B := by
      have hxlt : (X:ℝ) ≤ max (N:ℝ) K := le_of_not_ge large
      exact hxlt.trans (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
    have hc : E.card ≤ H := by
      have h := Finset.card_le_card (Finset.filter_subset (fun k : ℕ => 2 ∣ k ∧ ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=k) (Finset.Ioc X (X+H)))
      simpa [E, Nat.card_Ioc] using h
    have hl := Real.rpow_le_rpow hlog.le ((Real.log_le_self (by positivity : 0 ≤ (X:ℝ))).trans hshort) hA.le
    calc
      _ ≤ (H:ℝ)*B^A := mul_le_mul (by exact_mod_cast hc) hl (Real.rpow_nonneg hlog.le _) hh.le
      _ ≤ D * H := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le
