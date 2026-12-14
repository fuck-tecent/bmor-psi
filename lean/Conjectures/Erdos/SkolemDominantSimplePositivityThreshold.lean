import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Separation.Basic

namespace SkolemThreshold

theorem magnitude {D : ℝ} {q : ℕ} {Cp dK C G η ε r Fval : ℝ} {n : ℕ}
    (_hD : 1 ≤ D) (_hq : 1 ≤ q) (hCp : 1 ≤ Cp) (_hdK : 0 ≤ dK)
    (_hC : 0 ≤ C) (_hG : 0 ≤ G) (_hη : 0 < η) (_hε : 0 < ε)
    (hprod : (q : ℝ) * D * ε * G ≤ η) (hr : 0 < r) (_hr1 : r ≤ 1)
    (_hF : 0 ≤ Fval)
    (hlog : -Real.log r ≤ D * (dK + C + ε * (n : ℝ) * G))
    (hrpow : r ^ q ≤ Cp * Fval) :
    Cp⁻¹ * Real.exp (-(q : ℝ) * D * (dK + C)) * Real.exp (-η * (n : ℝ)) ≤ Fval := by
  have hqlog : -(q : ℝ) * (D * (dK + C + ε * (n : ℝ) * G)) ≤
      (q : ℝ) * Real.log r := by
    have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) q)
    linarith
  have hscale := mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (α := ℝ) n)
  have hpow : Real.exp (-(q : ℝ) * D * (dK + C)) * Real.exp (-η * (n : ℝ)) ≤ r ^ q := by
    rw [← Real.exp_add, ← Real.exp_log hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(q : ℝ) * (D * (dK + C + ε * (n : ℝ) * G)) := by
        calc
          _ ≤ -(q : ℝ) * D * (dK + C) - ((q : ℝ) * D * ε * G) * (n : ℝ) := by linarith
          _ = _ := by ring
      _ ≤ _ := hqlog
  have hc : 0 < Cp := by linarith
  calc
    _ = Cp⁻¹ * (Real.exp (-(q : ℝ) * D * (dK + C)) * Real.exp (-η * (n : ℝ))) := mul_assoc _ _ _
    _ ≤ Cp⁻¹ * (Cp * Fval) := mul_le_mul_of_nonneg_left (hpow.trans hrpow) (inv_nonneg.mpr hc.le)
    _ = Fval := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem cutoff (Fmain R : ℕ → ℝ) (E : Finset ℕ) (c η : ℝ) (n₀ : ℕ)
    (hc : 0 < c) (hη : 0 < η) (_hFmain : ∀ n, 0 ≤ Fmain n)
    (hR : ∀ n ≥ n₀, |R n| ≤ Real.exp (-2 * η * (n : ℝ)))
    (hmain : ∀ n ∉ E, c * Real.exp (-η * (n : ℝ)) ≤ Fmain n) :
    let Npos := max n₀ (Nat.ceil (max 0 (-Real.log c / η)) + 1)
    (∀ n ≥ Npos, n ∉ E → 0 < Fmain n + R n) ∧
    (∀ n ≥ max Npos (E.sup id + 1), 0 < Fmain n + R n) ∧
    ((∀ n : ℕ, 0 ≤ Fmain n + R n) ↔ (∀ n ≤ max Npos (E.sup id), 0 ≤ Fmain n + R n)) := by
  let Npos := max n₀ (Nat.ceil (max 0 (-Real.log c / η)) + 1)
  change (∀ n ≥ Npos, n ∉ E → 0 < Fmain n + R n) ∧
    (∀ n ≥ max Npos (E.sup id + 1), 0 < Fmain n + R n) ∧
    ((∀ n : ℕ, 0 ≤ Fmain n + R n) ↔ (∀ n ≤ max Npos (E.sup id), 0 ≤ Fmain n + R n))
  have hpos : ∀ n ≥ Npos, n ∉ E → 0 < Fmain n + R n := by
    intro n hn he
    have hh : Nat.ceil (max 0 (-Real.log c / η)) + 1 ≤ n := (le_max_right _ _).trans hn
    have ht : ((Nat.ceil (max 0 (-Real.log c / η)) : ℕ) : ℝ) < (n : ℝ) := by
      exact_mod_cast (Nat.lt_of_succ_le hh)
    have hu : -Real.log c / η < (n : ℝ) :=
      ((le_max_right 0 _).trans (Nat.le_ceil _)).trans_lt ht
    have hv := (div_lt_iff₀ hη).mp hu
    have hec : Real.exp (-η * (n : ℝ)) < c := by
      rw [← Real.exp_log hc]
      apply Real.exp_lt_exp.mpr
      linarith
    have hz := mul_lt_mul_of_pos_right hec (Real.exp_pos (-η * (n : ℝ)))
    rw [← Real.exp_add, show -η * (n : ℝ) + -η * (n : ℝ) = -2 * η * (n : ℝ) by ring] at hz
    have herr := hR n ((le_max_left _ _).trans hn)
    have hneg := neg_abs_le (R n)
    have hb := hmain n he
    linarith
  have hne : ∀ n > E.sup id, n ∉ E := by
    intro n hn hm
    exact (not_le_of_gt hn) (Finset.le_sup (f := id) hm)
  refine ⟨hpos, ?_, ?_⟩
  · intro n hn
    exact hpos n ((le_max_left _ _).trans hn) (hne n (Nat.lt_of_succ_le ((le_max_right _ _).trans hn)))
  · constructor
    · intro h n _
      exact h n
    · intro h n
      by_cases hb : n ≤ max Npos (E.sup id)
      · exact h n hb
      · have hb' := Nat.lt_of_not_ge hb
        exact (hpos n (le_of_lt ((le_max_left _ _).trans_lt hb'))
          (hne n ((le_max_right _ _).trans_lt hb'))).le

end SkolemThreshold

open Filter Set in
theorem SkolemThreshold.dense_tail : (∀ (X : Type) [TopologicalSpace X] [T1Space X] (F : X → ℝ) (φ : ℕ → X) (R : ℕ → ℝ),
  (∀ x : X, ¬ IsOpen ({x} : Set X)) → Continuous F → DenseRange φ →
  Filter.Tendsto R Filter.atTop (nhds 0) → (∃ x : X, F x < 0) →
  ∀ N : ℕ, ∃ n ≥ N, F (φ n) + R n < 0) := by
  intro X instTop instT F φ R hno hf hd hr hn N
  obtain ⟨x,hx⟩ := hn
  have hε : 0 < -(F x / 2) := by linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hε))
  let A := φ '' (Set.Iio (max N M))
  have hA : A.Finite := (Set.finite_Iio _).image _
  let U := {y : X | F y < F x / 2}
  have hu : IsOpen U := isOpen_lt hf continuous_const
  have hnu : (U \ A).Nonempty := by
    by_contra h
    have hsub : U ⊆ A := by
      intro y hy
      by_contra hne
      exact h ⟨y,hy,hne⟩
    have he : U \ (A \ {x}) = {x} := by
      ext y
      constructor
      · rintro ⟨hy,hn'⟩
        by_contra hneq
        exact hn' ⟨hsub hy,hneq⟩
      · rintro (rfl : y = x)
        exact ⟨show F y < F y / 2 by linarith, fun hh => hh.2 rfl⟩
    apply hno x
    rw [← he]
    exact hu.sdiff (hA.sdiff).isClosed
  obtain ⟨n,hnU,hnA⟩ := hd.exists_mem_open (hu.sdiff hA.isClosed) hnu
  have hn' : max N M ≤ n := by
    by_contra! h
    exact hnA ⟨n,h,rfl⟩
  refine ⟨n,(le_max_left _ _).trans hn',?_⟩
  have hR : R n < -(F x / 2) := hM n ((le_max_right _ _).trans hn')
  change F (φ n) < F x / 2 at hnU
  linarith

theorem Conjectures.Erdos.SkolemDominantSimplePositivityThreshold : ((∀ (D : ℝ) (q : ℕ) (C' dK C Γ η ε r Fval : ℝ) (n : ℕ),
  1 ≤ D → 1 ≤ q → 1 ≤ C' → 0 ≤ dK → 0 ≤ C → 0 ≤ Γ → 0 < η → 0 < ε →
  (q : ℝ) * D * ε * Γ ≤ η → 0 < r → r ≤ 1 → 0 ≤ Fval →
  -Real.log r ≤ D * (dK + C + ε * (n : ℝ) * Γ) → r ^ q ≤ C' * Fval →
  C'⁻¹ * Real.exp (-(q : ℝ) * D * (dK + C)) * Real.exp (-η * (n : ℝ)) ≤ Fval) ∧
(∀ (Fmain R : ℕ → ℝ) (E : Finset ℕ) (c η : ℝ) (n₀ : ℕ),
  0 < c → 0 < η → (∀ n, 0 ≤ Fmain n) →
  (∀ n ≥ n₀, |R n| ≤ Real.exp (-2 * η * (n : ℝ))) →
  (∀ n ∉ E, c * Real.exp (-η * (n : ℝ)) ≤ Fmain n) →
  let Npos := max n₀ (Nat.ceil (max 0 (-Real.log c / η)) + 1)
  (∀ n ≥ Npos, n ∉ E → 0 < Fmain n + R n) ∧
  (∀ n ≥ max Npos (E.sup id + 1), 0 < Fmain n + R n) ∧
  ((∀ n : ℕ, 0 ≤ Fmain n + R n) ↔ (∀ n ≤ max Npos (E.sup id), 0 ≤ Fmain n + R n))) ∧
(∀ (X : Type) [TopologicalSpace X] [T1Space X] (F : X → ℝ) (φ : ℕ → X) (R : ℕ → ℝ),
  (∀ x : X, ¬ IsOpen ({x} : Set X)) → Continuous F → DenseRange φ →
  Filter.Tendsto R Filter.atTop (nhds 0) → (∃ x : X, F x < 0) →
  ∀ N : ℕ, ∃ n ≥ N, F (φ n) + R n < 0)) := by
  refine ⟨?_, SkolemThreshold.cutoff, SkolemThreshold.dense_tail⟩
  intro D q Cp dK C G η ε r Fval n hD hq hCp hdK hC hG hη hε hprod hr hr1 hF hlog hrpow
  exact SkolemThreshold.magnitude hD hq hCp hdK hC hG hη hε hprod hr hr1 hF hlog hrpow
