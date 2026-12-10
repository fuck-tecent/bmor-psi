import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Marks
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Common

/-! Elementary facts for the minor-arc reduction of Proposition 10.3(i): size thresholds on
`L = log N`, properties of `A_Y`, and passing from the intervals of `Ranges103` to the
rough coprime subsets `I_M` and `I_N`.

Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2 (Minor/Red/Facts.lean). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm16.MinRed

open KcThm16

lemma rpow_gap {a b K L : ℝ} (hab : a < b) (hK : 0 < K) (hL1 : 1 ≤ L)
    (hL : K ^ (1 / (b - a)) ≤ L) : K * L ^ a ≤ L ^ b := by
  have hLpos : 0 < L := by linarith
  have hba : 0 < b - a := by linarith
  have h1 : K ≤ L ^ (b - a) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hL hba.le
    rwa [← Real.rpow_mul hK.le, one_div_mul_cancel hba.ne', Real.rpow_one] at this
  calc K * L ^ a ≤ L ^ (b - a) * L ^ a :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le _)
    _ = L ^ b := by rw [← Real.rpow_add hLpos]; congr 1; ring

/-- All the size conditions on `L = log N` used by the sharp minor-arc reduction. -/
lemma L_large {θ₂ ζ ι δ : ℝ} {k : ℕ} (hθ : 0 < θ₂) (hθ1 : θ₂ < 1) (hθζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hθι : θ₂ + ι < 1) (hδ : 0 < δ) (hk : 1 ≤ k) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      Real.exp 20 ≤ L ∧ 2 ≤ L ^ θ₂ ∧ 4 * (k : ℝ) * L ^ θ₂ ≤ L ^ ζ ∧
      6 * (k : ℝ) / δ * L ^ θ₂ ≤ L ∧ 2 / δ * L ^ ζ ≤ L ∧
      18 * (k : ℝ) * L ^ (θ₂ + ι) ≤ L ∧
      (6 : ℝ) ^ (2 * k) ≤ L ∧ 31334400 * (k : ℝ) ≤ L := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set T2 : ℝ := (2 : ℝ) ^ (1 / (θ₂ - 0))
  set T3 : ℝ := (4 * (k : ℝ)) ^ (1 / (ζ - θ₂))
  set T4 : ℝ := (6 * (k : ℝ) / δ) ^ (1 / (1 - θ₂))
  set T4z : ℝ := (2 / δ) ^ (1 / (1 - ζ))
  set T5 : ℝ := (18 * (k : ℝ)) ^ (1 / (1 - (θ₂ + ι)))
  refine ⟨max (max (max (Real.exp 20) T2) (max T3 T4))
    (max (max T4z T5) (max ((6 : ℝ) ^ (2 * k)) (max (31334400 * (k : ℝ)) 1))), ?_, fun L hL => ?_⟩
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _)))
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h4z, h5⟩, h6, h8, h9⟩ := hL
  have hL1 : 1 ≤ L := h9
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, h6, h8⟩
  · have := rpow_gap (a := 0) (b := θ₂) (K := 2) hθ (by norm_num) hL1 h2
    rwa [Real.rpow_zero, mul_one] at this
  · exact rpow_gap hθζ (by positivity) hL1 h3
  · have := rpow_gap (a := θ₂) (b := 1) (K := 6 * (k : ℝ) / δ) hθ1 (by positivity) hL1 h4
    rwa [Real.rpow_one] at this
  · have := rpow_gap (a := ζ) (b := 1) (K := 2 / δ) hζ1 (by positivity) hL1 h4z
    rwa [Real.rpow_one] at this
  · have := rpow_gap (a := θ₂ + ι) (b := 1) (K := 18 * (k : ℝ)) hθι (by positivity) hL1 h5
    rwa [Real.rpow_one] at this

/-- Elements of `A_Y`. -/
lemma AY_mem_facts {N k Y a : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j))
    (ha : a ∈ AY N k lam Y) :
    (Y ≤ a ∧ a ≤ 4 * Y) ∧ Nat.Coprime a N ∧ a.primeFactors.card = k ∧
      (∀ p : ℕ, p.Prime → p ∣ a → ∃ i : Fin k, p ∈ markSet N k lam i) ∧
      (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) := by
  classical
  unfold AY at ha
  obtain ⟨haI, hA⟩ := Finset.mem_filter.mp ha
  have hcard : a.primeFactors.card = k := hA.2.1
  obtain ⟨f, hf, heq⟩ := (inA_iff_prod hdisj a).mp hA
  have hmem : ∀ p : ℕ, p.Prime → p ∣ a → ∃ i : Fin k, p ∈ markSet N k lam i := by
    intro p hp hpa
    rw [heq] at hpa
    obtain ⟨i, _, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpa
    have hfi := mem_markSet.mp (hf i)
    have : p = f i := (Nat.prime_dvd_prime_iff_eq hp hfi.2.1).mp hpi
    exact ⟨i, this ▸ hf i⟩
  have hcop : Nat.Coprime a N := by
    apply Nat.coprime_of_dvd
    intro p hp hpa
    obtain ⟨i, hi⟩ := hmem p hp hpa
    exact (mem_markSet.mp hi).2.2.1
  refine ⟨Finset.mem_Icc.mp haI, hcop, hcard, hmem, ?_⟩
  rw [heq, Nat.cast_prod]
  have hbd : ∀ i : Fin k, ((f i : ℕ) : ℝ) ≤ Real.exp (2 * Real.log (N : ℝ) ^ θ₂) := by
    intro i
    have hfi := mem_markSet.mp (hf i)
    have hlk : lam ((i : ℕ) + 1) ≤ lam k :=
      lam_mono hF hB hN ((i : ℕ) + 1) k (by omega) (by omega) le_rfl
    have hk2 : lam k ≤ Real.log (N : ℝ) ^ θ₂ := hF.2.1
    exact hfi.2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))
  calc ∏ i, ((f i : ℕ) : ℝ) ≤ ∏ _i : Fin k, Real.exp (2 * Real.log (N : ℝ) ^ θ₂) :=
        prod_le_prod_nonneg (fun i _ => Nat.cast_nonneg _) fun i _ => hbd i
    _ = Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; ring_nf

/-- Marks lie in `(exp λ₁, exp(2 L^θ₂)]`. -/
lemma mark_bounds {N k p : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) {i : Fin k} (hp : p ∈ markSet N k lam i) :
    Real.exp (lam 1) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Real.log (N : ℝ) ^ θ₂) := by
  have hfi := mem_markSet.mp hp
  have h1 : lam 1 ≤ lam ((i : ℕ) + 1) := lam_one_le hF hB hN ((i : ℕ) + 1) (by omega) (by omega)
  have hlk : lam ((i : ℕ) + 1) ≤ lam k :=
    lam_mono hF hB hN ((i : ℕ) + 1) k (by omega) (by omega) le_rfl
  have hk2 : lam k ≤ Real.log (N : ℝ) ^ θ₂ := hF.2.1
  exact ⟨lt_of_le_of_lt (Real.exp_le_exp.mpr h1) hfi.2.2.2.1,
    hfi.2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩

/-- A nonempty `A_Y` forces `exp(λ₁) < 4Y`. -/
lemma AY_lower {N k Y : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) (hk : 1 ≤ k)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j))
    (hA : (AY N k lam Y).Nonempty) : Real.exp (lam 1) < 4 * (Y : ℝ) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨⟨_, ha4⟩, _, hcard, hmem, _⟩ := AY_mem_facts hF hB hN hdisj ha
  have hne : a.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpp, hpa, ha0⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨i, hi⟩ := hmem p hpp hpa
  have h1 := (mark_bounds hF hB hN hi).1
  have h2 : (p : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hpa
  have h3 : (a : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast ha4
  linarith

/-- Summing over an interval or over its rough coprime part is the same for terms that vanish with `α`. -/
lemma sum_Ioc_eq_filter {a b N : ℕ} {z : ℝ} {α : ℕ → ℂ}
    (hα : ∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0)
    (F : ℕ → ℂ) (hF : ∀ m, α m = 0 → F m = 0) :
    ∑ m ∈ Finset.Ioc a b, F m =
      ∑ m ∈ (Finset.Ioc a b).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N),
        F m := by
  classical
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => hF m (hα m ?_)
  rintro ⟨h1, h2, h3⟩
  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, h3⟩)

lemma QpmY_filter {N k Y a b c₂ d₂ : ℕ} {lam : ℕ → ℝ} {η : ℝ → ℝ} {z : ℝ}
    {α β : ℕ → ℂ}
    (hα : ∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0)
    (hβ : ∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n N) → β n = 0) :
    QpmY N k lam η (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y =
      QpmY N k lam η
        ((Finset.Ioc a b).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N))
        ((Finset.Ioc c₂ d₂).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n N))
        α β Y := by
  classical
  unfold QpmY SYZ
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [sum_Ioc_eq_filter hα _ fun m hm => by simp [hm]]
  refine Finset.sum_congr rfl fun m _ => ?_
  symm
  refine Finset.sum_subset
    (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) fun n hn hnot => ?_
  have hnI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
  have hcond := (Finset.mem_filter.mp hn).2
  have hβ0 : β n = 0 := hβ n fun h =>
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, hcond⟩)
  simp [hβ0]

lemma QmajY_filter {N k Y a b c₂ d₂ : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ z : ℝ}
    {α β : ℕ → ℂ}
    (hα : ∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0)
    (hβ : ∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n N) → β n = 0) :
    QmajY N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y =
      QmajY N k lam η ψ A₀
        ((Finset.Ioc a b).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N))
        ((Finset.Ioc c₂ d₂).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n N))
        α β Y := by
  classical
  unfold QmajY
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [sum_Ioc_eq_filter hα _ fun m hm => by simp [hm]]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sum_Ioc_eq_filter hα _ fun r hr => by simp [hr]]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_Ioc_eq_filter hβ _ fun n hn => by simp [hn]]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact sum_Ioc_eq_filter hβ _ fun s hs => by simp [hs]

end KcThm16.MinRed
