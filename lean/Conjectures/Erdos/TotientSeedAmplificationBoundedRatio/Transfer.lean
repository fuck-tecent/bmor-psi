import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

namespace SeedTransfer

theorem transfer (source : (by
  classical
  exact
    let isTotient := fun v : ℕ => ∃ n : ℕ, 0 < n ∧ n.totient = v
    let ell := fun v : ℕ => if h : isTotient v then Nat.find h else 0
    let V := fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter isTotient).card : ℝ)
    let N := fun (k : ℕ) (x : ℝ) => (((Finset.Icc 1 ⌊x⌋₊).filter fun v =>
      isTotient v ∧ (k : ℝ) * x < ell v ∧ (ell v : ℝ) ≤ (k + 1 : ℝ) * x).card : ℝ)
    let a := fun j : ℕ => (j + 1 : ℝ) * Real.log (j + 1) - j * Real.log j - 1
    let rho := sInf {z : ℝ | 0 < z ∧ z < 1 ∧ (tsum (fun j : ℕ => a (j + 1) * z ^ (j + 1))) = 1}
    let B := fun x : ℝ => Real.log (Real.log x)
    let psi := fun x : ℝ => (Real.log (B x) - Real.log (Real.log (B x))) / Real.log (1 / rho)
    let m := fun x : ℝ => Nat.floor (psi x)
    let theta := fun x : ℝ => psi x - m x
    ∃ g : ℕ → ℝ, g 0 = 1 ∧
      (∀ n : ℕ, g (n + 1) = Finset.sum (Finset.range (n + 1)) (fun d => a (d + 1) * g (n - d))) ∧
      let scale := fun x : ℝ => x / Real.log x *
        (B x ^ m x / (((m x).factorial : ℝ) * Finset.prod (Finset.Icc 1 (m x)) g))
      ∃ A₀ : ℝ → ℝ,
        (∃ cMinus cPlus : ℝ, 0 < cMinus ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1,
          cMinus ≤ A₀ s ∧ A₀ s ≤ cPlus) ∧
        Filter.Tendsto (fun x : ℝ => V x / (scale x * A₀ (theta x))) Filter.atTop (nhds 1) ∧
        (∀ c : ℝ, 0 < c →
          Filter.Tendsto (fun x : ℝ => V (c * x) / V x) Filter.atTop (nhds c)) ∧
        ∀ k : ℕ, 1 ≤ k → ∃ Aₖ : ℝ → ℝ,
          Filter.Tendsto (fun x : ℝ => N k x / scale x - Aₖ (theta x)) Filter.atTop (nhds 0) ∧
          ((∃ d : ℕ, isTotient d ∧ k * d < ell d) →
            ∃ cMinus cPlus : ℝ, 0 < cMinus ∧ 0 < cPlus ∧
              (∀ s ∈ Set.Ico (0 : ℝ) 1, cMinus ≤ Aₖ s ∧ Aₖ s ≤ cPlus) ∧
              Filter.Tendsto (fun x : ℝ => N k x / (scale x * Aₖ (theta x))) Filter.atTop (nhds 1) ∧
              Filter.Eventually (fun x : ℝ => (cMinus / cPlus) * V x ≤ N k x ∧ N k x ≤ V x) Filter.atTop) ∧
          ((¬ ∃ d : ℕ, isTotient d ∧ k * d < ell d) →
            (∀ x : ℝ, 0 < x → N k x = 0) ∧ (∀ s ∈ Set.Ico (0 : ℝ) 1, Aₖ s = 0)))) :
    (by
  classical
  exact
    let tot := fun v : ℕ => ∃ n : ℕ, 0 < n ∧ Nat.totient n=v
    let ell := fun v : ℕ => if h : tot v then Nat.find h else 0
    let V := fun x : ℝ => (Finset.Icc 1 ⌊x⌋₊).filter tot

    ∀ k : ℕ, 1 ≤ k →
      (∃ d : ℕ, tot d ∧ k*d < ell d) →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℝ, ∀ x ≥ X₀,
        δ*(V x).card ≤ (((V x).filter fun (v : ℕ) =>
          δ*x < (v:ℝ) ∧ k*v < ell v ∧ δ*(ell v:ℝ) ≤ ((k:ℝ)+1)*(v:ℝ)).card:ℝ)) := by
  classical
  intro tot ell V k hk hseed
  obtain ⟨g,_,_,A,_,_,hr,hm⟩ := source
  obtain ⟨Ak,_,hyes,_⟩ := hm k hk
  obtain ⟨a,b,ha,hb,_,_,hcount⟩ := hyes hseed
  let δ := min (1/2 : ℝ) (a/b/3)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ₂ : 3*δ ≤ a/b := by linarith [show δ ≤ a/b/3 from min_le_right _ _]
  have hsmall := (hr δ hδ).eventually (gt_mem_nhds (show δ < 2*δ by linarith))
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.1 (hcount.and hsmall)
  refine ⟨δ,hδ,hδ₁,max X 1,?_⟩
  intro x hx
  obtain ⟨hxX,hx1⟩ := max_le_iff.mp hx
  obtain ⟨⟨hN,_⟩,hsm⟩ := hX x hxX
  let B := (Finset.Icc 1 ⌊x⌋₊).filter fun v =>
      tot v ∧ (k : ℝ) * x < (ell v : ℝ) ∧ (ell v : ℝ) ≤ (k + 1 : ℝ) * x
  let T := (V x).filter fun (v : ℕ) =>
      δ*x < (v:ℝ) ∧ k*v < ell v ∧ δ*(ell v:ℝ) ≤ ((k:ℝ)+1)*(v:ℝ)
  change δ*((V x).card:ℝ) ≤ (T.card:ℝ)
  change a/b*((V x).card:ℝ) ≤ (B.card:ℝ) at hN
  change ((V (δ*x)).card:ℝ) / ((V x).card:ℝ) < 2*δ at hsm
  have hV : 0 < ((V x).card:ℝ) := by
    have hone : 1 ∈ V x := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa)⟩,1,by decide,?_⟩
      exact Nat.totient_one
    exact_mod_cast Finset.card_pos.mpr ⟨1,hone⟩
  have hs : B ⊆ T ∪ V (δ*x) := by
    intro v hv
    obtain ⟨hi,ht,hl,hu⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv1,hvx⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_union.mpr
    rcases lt_or_ge (δ*x) (v:ℝ) with h|h
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,ht⟩,h,?_,?_⟩
      · have hh : (v:ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hvx
        have hh' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k)) hl
        exact_mod_cast hh'
      · calc
          _ ≤ δ * (((k:ℝ)+1)*x) := mul_le_mul_of_nonneg_left hu hδ.le
          _ = ((k:ℝ)+1)*(δ*x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by positivity)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv1,Nat.le_floor h⟩,ht⟩)
  have hc : (B.card:ℝ) ≤ (T.card:ℝ) + ((V (δ*x)).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have he := (div_lt_iff₀ hV).mp hsm
  linarith only [he,hc,hN,mul_le_mul_of_nonneg_right hδ₂ hV.le]

end SeedTransfer
