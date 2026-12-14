import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Conjectures.Erdos.P805.Sampling

-- Improved bounds for locally Ramsey graphs. Apache License 2.0, see LICENSE.
-- Formalization by Abhishek Methuku. Modified and regrouped for 4.36.0.
-- https://github.com/methuku-git-hub/locally-ramsey-lean/tree/c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9

-- LocallyRamsey.Lower.EqualMarginals
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
private theorem event_true_coin {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (FiniteLaw.bernoulli p hp₀ hp₁).event (fun b => b = true) = p := by
  let μ := FiniteLaw.bernoulli p hp₀ hp₁
  change μ.event _ = _
  rw [← μ.mean_indicator]
  simp [FiniteLaw.mean, μ, FiniteLaw.bernoulli_prob_true]
theorem exists_equal_marginal_sample (G : SimpleGraph V) (μ : FiniteLaw Ω) (A : Ω → Finset V)
    (W : Finset V) {p β : ℝ} (hp : 0 < p)
    (hmin : ∀ x ∈ W, p ≤ μ.event (fun ω => x ∈ A ω))
    (hfrac : ∀ x ∈ W, β * μ.event (fun ω => x ∈ A ω) ≤ p) :
    ∃ (ν : FiniteLaw (Ω × (V → Bool))) (S : Ω × (V → Bool) → Finset V),
      (∀ z, S z ⊆ A z.1 ∩ W) ∧
      (∀ x ∈ W, ν.event (fun z => x ∈ S z) = p) ∧
      ∀ P : Finset V, P ⊆ W →
        β * μ.mean (fun ω => (independenceOrder G (A ω ∩ P) : ℝ)) ≤
          ν.mean (fun z => (independenceOrder G (S z ∩ P) : ℝ)) := by
  classical
  let t (x : V) := if x ∈ W then p / μ.event (fun ω => x ∈ A ω) else 0
  have ht₀ (x : V) : 0 ≤ t x := by
    by_cases hx : x ∈ W
    · simp only [t, hx, ite_true]
      exact div_nonneg hp.le ((hmin x hx).trans' hp.le)
    · simp [t, hx]
  have ht₁ (x : V) : t x ≤ 1 := by
    by_cases hx : x ∈ W
    · simp only [t, hx, ite_true]
      exact (div_le_one (hp.trans_le (hmin x hx))).mpr (hmin x hx)
    · simp [t, hx]
  let coins (x : V) := FiniteLaw.bernoulli (t x) (ht₀ x) (ht₁ x)
  let τ := FiniteLaw.product coins
  let ν := μ.staged (fun _ => τ)
  let keep (z : Ω × (V → Bool)) := (A z.1 ∩ W).filter (fun x => z.2 x = true)
  have hcoin (x : V) : τ.event (fun f => f x = true) = t x :=
    (FiniteLaw.event_coordinate coins x (fun b => b = true)).trans (event_true_coin _ _)
  refine ⟨ν, keep, fun z => Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    change (μ.staged fun _ => τ).event (fun z => x ∈ keep z) = p
    rw [μ.staged_event]
    have hevent (ω : Ω) : τ.event (fun f => x ∈ keep (ω, f)) =
        t x * (if x ∈ A ω then 1 else 0) := by
      by_cases ha : x ∈ A ω
      · simpa [keep, hx, ha] using hcoin x
      · rw [← τ.mean_indicator]
        simp [keep, ha, FiniteLaw.mean_const]
    simp_rw [hevent]
    rw [μ.mean_mul_const, μ.mean_indicator]
    simp only [t, hx, ite_true]
    field_simp [(hp.trans_le (hmin x hx)).ne']
  · intro P hPW
    change _ ≤ (μ.staged fun _ => τ).mean _
    rw [μ.staged_mean, ← μ.mean_mul_const]
    apply μ.mean_mono
    intro ω
    obtain ⟨Q, hQ, hQc⟩ := exists_independenceOrder G (A ω ∩ P)
    let aux (f : V → Bool) := Q.filter (fun x => f x = true)
    have hsub (f : V → Bool) : aux f ⊆ keep (ω, f) ∩ P := by
      intro x hx
      obtain ⟨hax, hfx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxA, hxP⟩ := Finset.mem_inter.mp (hQ hax)
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxA, hPW hxP⟩, hfx⟩, hxP⟩
    have hQind (f : V → Bool) : Gᶜ.IsClique (aux f : Set V) :=
      fun x hx y hy hxy => hQc.isClique ((Finset.mem_filter.mp hx).1) ((Finset.mem_filter.mp hy).1) hxy
    have heq (f : V → Bool) : ((aux f).card : ℝ) = ∑ x ∈ Q, if f x = true then 1 else 0 := by
      simp [aux]
    calc
      _ = ∑ _x ∈ Q, β := by simp [hQc.card_eq, mul_comm]
      _ ≤ ∑ x ∈ Q, t x := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxW := hPW (Finset.mem_inter.mp (hQ hx)).2
        simp only [t, hxW, ite_true]
        exact (le_div_iff₀ (hp.trans_le (hmin x hxW))).mpr (hfrac x hxW)
      _ = τ.mean (fun f => ((aux f).card : ℝ)) := by
        simp_rw [heq, τ.mean_sum, τ.mean_indicator, hcoin]
      _ ≤ _ := τ.mean_mono (fun f => by exact_mod_cast card_le_independenceOrder (hsub f) (hQind f))
theorem card_low_marginals_lt (G : SimpleGraph V)
    (μ : FiniteLaw Ω) (S : Ω → Finset V) (W : Finset V)
    {b K cutoff : ℕ} (hb : 0 < b) (hK : 0 < K) {α : ℝ} (hα : 0 < α)
    (family : Finset V → Prop)
    (hFamily : ∀ A : Finset V, A ⊆ W → cutoff ≤ A.card →
      ∃ C : Finset V, C ⊆ A ∧ C.card = b ∧ family C)
    (hSample : ∀ C : Fin K → Finset V, (∀ j, C j ⊆ W ∧ (C j).card = b ∧ family (C j)) →
      (Pairwise fun i j => Disjoint (C i) (C j)) →
      α * K ≤ μ.mean (fun s => (independenceOrder G (S s ∩ Finset.univ.biUnion C) : ℝ))) :
    (W.filter (fun x => μ.event (fun s => x ∈ S s) < α / (2 * (b : ℝ)))).card <
      cutoff + K * b := by
  classical
  let A := W.filter (fun x => μ.event (fun s => x ∈ S s) < α / (2 * (b : ℝ)))
  have hAW : A ⊆ W := Finset.filter_subset _ _
  change A.card < _
  by_contra! hA
  obtain ⟨pack, hPack, hDisjoint, hLeft⟩ :=
    exists_packing (U := A) (d := cutoff) hb family (fun U hU => hFamily U (hU.trans hAW))
  let cover := pack.biUnion id
  have hCover : cover ⊆ A := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
    exact (hPack C hC).1 hxC
  have hCard : cover.card = pack.card * b := by
    change (pack.biUnion (fun C => C)).card = _
    rw [Finset.card_biUnion hDisjoint]
    trans ∑ _C ∈ pack, b
    · exact Finset.sum_congr rfl (fun C hC => (hPack C hC).2.1)
    · simp
  have hSmall : K * b ≤ pack.card * b := by
    have he := Finset.card_sdiff_of_subset hCover
    rw [he, hCard] at hLeft
    have hLe := Finset.card_le_card hCover
    rw [hCard] at hLe
    omega
  obtain ⟨P, hP, hPsize⟩ := Finset.exists_subset_card_eq (Nat.le_of_mul_le_mul_right hSmall hb)
  let e := (Finset.equivFinOfCardEq hPsize).symm
  let C (j : Fin K) := (e j).val
  have hCA (j : Fin K) : C j ⊆ A := (hPack _ (hP (e j).property)).1
  have hCb (j : Fin K) : (C j).card = b := (hPack _ (hP (e j).property)).2.1
  have hCD : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    exact hDisjoint (hP (e i).property) (hP (e j).property)
      (fun h => hij (e.injective (Subtype.ext h)))
  have hTest := hSample C (fun j => ⟨(hCA j).trans hAW, hCb j, (hPack _ (hP (e j).property)).2.2⟩) hCD
  let U := Finset.univ.biUnion C
  have hUA : U ⊆ A := by
    intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact hCA j hxj
  have hUb : U.card = K * b := by
    rw [Finset.card_biUnion (fun i _ j _ h => hCD h)]
    simp [hCb]
  have hCount : μ.mean (fun s => ((S s ∩ U).card : ℝ)) ≤ α * K / 2 := by
    have he (s : Ω) : ((S s ∩ U).card : ℝ) = ∑ x ∈ U, if x ∈ S s then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
      simp
    simp_rw [he, μ.mean_sum, μ.mean_indicator]
    calc
      _ ≤ ∑ _x ∈ U, α / (2 * (b : ℝ)) := Finset.sum_le_sum (fun x hx =>
        (Finset.mem_filter.mp (hUA hx)).2.le)
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, hUb, Nat.cast_mul]
        have hB : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
        field_simp
  have hLe : μ.mean (fun s => (independenceOrder G (S s ∩ U) : ℝ)) ≤
      μ.mean (fun s => ((S s ∩ U).card : ℝ)) :=
    μ.mean_mono (fun s => by exact_mod_cast independenceOrder_le_card G (S s ∩ U))
  change α * K ≤ μ.mean (fun s => (independenceOrder G (S s ∩ U) : ℝ)) at hTest
  have hpos : 0 < α * (K : ℝ) := by positivity
  linarith only [hLe, hTest, hCount, hpos]
private theorem exists_doubling_interval {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) {m : ℕ}
    (h : x ≤ 2 ^ m * a) : ∃ k ≤ m, 2 ^ k * a ≤ x ∧ x < 2 ^ (k + 1) * a := by
  induction m with
  | zero =>
    have h' : x = a := le_antisymm (by simpa using h) hx
    exact ⟨0, le_rfl, by simp [h'], by simp [h']; linarith⟩
  | succ m ih =>
    by_cases hk : x ≤ 2 ^ m * a
    · obtain ⟨k, hkm, h₁, h₂⟩ := ih hk
      exact ⟨k, hkm.trans (Nat.le_succ m), h₁, h₂⟩
    · by_cases hl : x < 2 ^ (m + 1) * a
      · exact ⟨m, Nat.le_succ _, (le_of_not_ge hk), hl⟩
      · refine ⟨m + 1, le_rfl, le_of_not_gt hl, ?_⟩
        exact h.trans_lt (by rw [pow_succ' (2 : ℝ) (m + 1)]; nlinarith only [
          show 0 < (2 : ℝ) ^ (m + 1) * a by positivity])
theorem exists_balanced_sample_on_large_class (G : SimpleGraph V)
    (μ : FiniteLaw Ω) (S : Ω → Finset V) (W : Finset V)
    {pmin pmax : ℝ} (hmin : 0 < pmin) {m size : ℕ}
    (hR : pmax ≤ 2 ^ m * pmin)
    (hBounds : ∀ x ∈ W, pmin ≤ μ.event (fun s => x ∈ S s) ∧ μ.event (fun s => x ∈ S s) ≤ pmax)
    (hSize : (m + 1) * size ≤ W.card) (hSizePos : 0 < size) :
    ∃ (W' : Finset V) (ν : FiniteLaw (Ω × (V → Bool))) (S' : Ω × (V → Bool) → Finset V) (p : ℝ),
      W' ⊆ W ∧ size ≤ W'.card ∧ pmin ≤ p ∧ p ≤ pmax ∧
      (∀ z, S' z ⊆ S z.1 ∩ W') ∧ (∀ x ∈ W', ν.event (fun z => x ∈ S' z) = p) ∧
      ∀ P : Finset V, P ⊆ W' →
        (1 / 2 : ℝ) * μ.mean (fun s => (independenceOrder G (S s ∩ P) : ℝ)) ≤
          ν.mean (fun z => (independenceOrder G (S' z ∩ P) : ℝ)) := by
  classical
  let ρ (x : V) := μ.event (fun s => x ∈ S s)
  have hBin (x : V) (hx : x ∈ W) := exists_doubling_interval hmin
    (hBounds x hx).1 ((hBounds x hx).2.trans hR)
  let bin (x : V) := if hx : x ∈ W then Classical.choose (hBin x hx) else 0
  have hbin (x : V) (hx : x ∈ W) :
      bin x ≤ m ∧ 2 ^ bin x * pmin ≤ ρ x ∧ ρ x < 2 ^ (bin x + 1) * pmin := by
    simpa only [bin, dite_eq_left hx] using Classical.choose_spec (hBin x hx)
  obtain ⟨j, _, hj⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := W) (t := Finset.range (m + 1)) (f := bin)
    (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (hbin x hx).1))
    (Finset.nonempty_range_add_one) (by simpa only [Finset.card_range] using hSize)
  let W' := W.filter (fun x => bin x = j)
  let p := 2 ^ j * pmin
  have hPmin : pmin ≤ p := by
    simpa only [p, one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)) hmin.le
  have hlow (x : V) (hx : x ∈ W') : p ≤ ρ x := by
    obtain ⟨hxW, hxj⟩ := Finset.mem_filter.mp hx
    simpa only [hxj] using (hbin x hxW).2.1
  have hfrac (x : V) (hx : x ∈ W') : (1 / 2 : ℝ) * ρ x ≤ p := by
    obtain ⟨hxW, hxj⟩ := Finset.mem_filter.mp hx
    have h := (hbin x hxW).2.2
    rw [hxj, pow_succ] at h
    dsimp [p]
    linarith only [h]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (hSizePos.trans_le hj)
  have hPmax := (hlow x hx).trans (hBounds x (Finset.filter_subset _ _ hx)).2
  obtain ⟨ν, S', hSub, hMarg, hPay⟩ := exists_equal_marginal_sample G μ S W'
    (hmin.trans_le hPmin) hlow hfrac
  exact ⟨W', ν, S', p, Finset.filter_subset _ _, hj, hPmin, hPmax, hSub, hMarg, hPay⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.InitialConstruction
noncomputable section
open Filter
namespace LocallyRamsey
theorem initial_signature_count_le {n r m : ℕ} (hn : 0 < n)
    (hr : 100 ≤ r) (hu : 10000 ≤ Real.log (r : ℝ))
    (hrn : (r : ℝ) / 4 ≤ Real.log (n : ℝ))
    (hm : (m : ℝ) ≤ (r : ℝ) ^ 2 / (Real.log (r : ℝ)) ^ 4) :
    let density := 100 * Real.log (r : ℝ) / r
    let d := ⌊2 * density * (m : ℝ)⌋₊
    (((m + 1) ^ d : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
  intro density d
  let R : ℝ := r
  let u := Real.log R
  have hr' : (100 : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hr
  have hr0 : 0 < R := by linarith
  have hu0 : 0 < u := by dsimp [u]; linarith only [hu]
  have hu1 : 1 ≤ u := by dsimp [u]; linarith only [hu]
  have hm2 : (m : ℝ) ≤ R ^ 2 := hm.trans (div_le_self (by positivity) (one_le_pow₀ hu1))
  have hlog : Real.log ((m : ℝ) + 1) ≤ 3 * u := by
    have hlo : (m : ℝ) + 1 ≤ R ^ 3 := by
      have hR := mul_le_mul_of_nonneg_right (show 2 ≤ R by linarith) (show 0 ≤ R ^ 2 by positivity)
      nlinarith only [hR, hm2, hr']
    have h := Real.log_le_log (show 0 < (m : ℝ) + 1 by positivity) hlo
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hd : (d : ℝ) ≤ 200 * R / u ^ 3 := by
    have h := Nat.floor_le (show 0 ≤ 2 * density * (m : ℝ) by dsimp [density]; positivity)
    calc
      _ ≤ 2 * density * (m : ℝ) := h
      _ ≤ 2 * density * (R ^ 2 / u ^ 4) :=
        mul_le_mul_of_nonneg_left hm (by dsimp [density]; positivity)
      _ = _ := by change 2 * (100 * u / R) * (R ^ 2 / u ^ 4) = _; field_simp; ring
  have hexp : (d : ℝ) * Real.log ((m : ℝ) + 1) ≤ (1 / 1000 : ℝ) * Real.log (n : ℝ) := by
    have hm0 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have h := mul_le_mul hd hlog (Real.log_nonneg hm0) (by positivity : 0 ≤ 200 * R / u ^ 3)
    have hflat : 200 * R / u ^ 3 * (3 * u) = 600 * R / u ^ 2 := by field_simp; ring
    rw [hflat] at h
    have h2 : 600 * R / u ^ 2 ≤ R / 4000 := by
      have hu2 : (2400000 : ℝ) ≤ u ^ 2 := by
        change 10000 ≤ u at hu
        nlinarith only [hu, sq_nonneg (u - 10000)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4000)]
      nlinarith only [mul_le_mul_of_nonneg_left hu2 hr0.le]
    exact h.trans (h2.trans (by linarith only [hrn]))
  push_cast
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (show 0 < (m : ℝ) + 1 by positivity),
    Real.rpow_def_of_pos (by exact_mod_cast hn)]
  exact Real.exp_le_exp.mpr (by linarith only [hexp])
theorem eventually_initial_signature_budgets :
    ∀ᶠ n : ℕ in atTop, ∀ (v b K m : ℕ),
      (n : ℝ) / (target n : ℝ) ^ 50 ≤ v →
      (b : ℝ) ≤ (target n : ℝ) ^ 2 → (K : ℝ) ≤ (target n : ℝ) →
      (m : ℝ) ≤ (target n : ℝ) ^ 2 / (Real.log (target n : ℝ)) ^ 4 →
      let large := ⌈(n : ℝ) ^ (1 / 60 : ℝ)⌉₊
      let cutoff := ⌈(n : ℝ) ^ (1 / 40 : ℝ)⌉₊
      let density := 100 * Real.log (target n : ℝ) / target n
      let d := ⌊2 * density * (m : ℝ)⌋₊
      8 * ((m + 1) ^ d * large + K * b) ≤ 3 * v ∧ (m + 1) ^ d * large < cutoff := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrT : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40 - (1 / 60 + 1 / 1000))).comp
    hcast).eventually_ge_atTop 3
  have h2 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4 - 1 / 40)).comp
    hcast).eventually_ge_atTop 16
  filter_upwards [eventually_gt_atTop (0 : ℕ), target_tendsto_atTop.eventually_ge_atTop 100,
    (Real.tendsto_log_atTop.comp hrT).eventually_ge_atTop 10000,
    eventually_target_pow_le_graph_rpow 50 (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_target_pow_le_graph_rpow 3 (by norm_num : (0 : ℝ) < 1 / 40), h1, h2]
    with n hn hr hu h50 h3 hsmall hbig
  intro v b K m hv hb hK hm
  let r := target n
  let R : ℝ := r
  let u := Real.log R
  let N : ℝ := n
  let large := ⌈N ^ (1 / 60 : ℝ)⌉₊
  let cutoff := ⌈N ^ (1 / 40 : ℝ)⌉₊
  let density := 100 * u / R
  let d := ⌊2 * density * (m : ℝ)⌋₊
  have hr' : (100 : ℝ) ≤ R := by dsimp [R, r]; exact_mod_cast hr
  have hRpos : 0 < R := by linarith
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.one_le_of_lt hn
  have hLog : R / 4 ≤ Real.log N := by
    have hs := target_log_relation hn
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (show 0 ≤ R - 1 by linarith)
    change (R - 1) * Real.log 2 ≤ Real.log N at hs
    linarith only [hs, hh, hr']
  have hcount : (((m + 1) ^ d : ℕ) : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    initial_signature_count_le hn hr hu hLog hm
  have hlarge : (large : ℝ) ≤ 2 * N ^ (1 / 60 : ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ N ^ (1 / 60 : ℝ) by positivity)
    have hp : 1 ≤ N ^ (1 / 60 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    linarith only [h, hp]
  have hmul : (((m + 1) ^ d * large : ℕ) : ℝ) < N ^ (1 / 40 : ℝ) := by
    have h := mul_le_mul hcount hlarge (Nat.cast_nonneg large) (by positivity : 0 ≤ N ^ (1 / 1000 : ℝ))
    rw [Nat.cast_mul]
    refine h.trans_lt ?_
    change (3 : ℝ) ≤ N ^ (1 / 40 - (1 / 60 + 1 / 1000) : ℝ) at hsmall
    have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ N ^ (1 / 60 + 1 / 1000 : ℝ) by positivity)
    rw [← Real.rpow_add hNpos] at hh
    have hs : (1 / 40 - (1 / 60 + 1 / 1000) + (1 / 60 + 1 / 1000) : ℝ) = 1 / 40 := by ring
    rw [hs] at hh
    have he : N ^ (1 / 1000 : ℝ) * (2 * N ^ (1 / 60 : ℝ)) =
        2 * N ^ (1 / 60 + 1 / 1000 : ℝ) := by rw [Real.rpow_add hNpos]; ring
    rw [he]
    linarith only [hh, show 0 < N ^ (1 / 60 + 1 / 1000 : ℝ) by positivity]
  have hvlarge : N ^ (3 / 4 : ℝ) ≤ (v : ℝ) := by
    refine (show N ^ (3 / 4 : ℝ) = N / N ^ (1 / 4 : ℝ) from ?_).le.trans ?_
    · calc
        _ = N ^ (1 - 1 / 4 : ℝ) := by norm_num
        _ = _ := by rw [Real.rpow_sub hNpos, Real.rpow_one]
    · exact (div_le_div_of_nonneg_left hNpos.le (by positivity) h50).trans hv
  change 8 * ((m + 1) ^ d * large + K * b) ≤ 3 * v ∧ (m + 1) ^ d * large < cutoff
  constructor
  · have hprod : (K : ℝ) * b ≤ R ^ 3 :=
      (mul_le_mul hK hb (by positivity) hRpos.le).trans_eq (by ring)
    change (16 : ℝ) ≤ N ^ (3 / 4 - 1 / 40 : ℝ) at hbig
    have hh := mul_le_mul_of_nonneg_right hbig (show 0 ≤ N ^ (1 / 40 : ℝ) by positivity)
    rw [← Real.rpow_add hNpos, sub_add_cancel] at hh
    have hNum : (8 : ℝ) * ((((m + 1) ^ d * large : ℕ) : ℝ) + (K : ℝ) * b) ≤ 3 * v :=
      by linarith only [hmul, hprod.trans h3, hh, hvlarge, show 0 ≤ (v : ℝ) by positivity]
    exact_mod_cast hNum
  · exact_mod_cast hmul.trans_le (Nat.le_ceil (N ^ (1 / 40 : ℝ)))
open Classical in
theorem initial_sampling_rule :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      let r := target n
      let a := samplingRatio r
      let b := largeCliqueOrder r
      let u := Real.log (r : ℝ)
      let cutoff := ⌈(n : ℝ) ^ (1 / 40 : ℝ)⌉₊
      IsLocallyRamsey G (lowerTestSize r) r →
      ∃ (V' : Finset (Fin n)) (family : Finset (Fin n) → Prop)
        (μ : FiniteLaw (Finset (Fin n))) (K : ℕ),
        (0 < K ∧ (r : ℝ) / (2 * u ^ 10) ≤ (K : ℝ) ∧ (K : ℝ) ≤ (r : ℝ) / u ^ 10) ∧
        (n : ℝ) ^ (1 / 2 : ℝ) ≤ V'.card ∧
        (∀ A : Finset (Fin n), A ⊆ V' → cutoff ≤ A.card →
          ∃ C : Finset (Fin n), C ⊆ A ∧ C.card = b ∧ family C) ∧
        (∀ C, family C → G.IsClique (C : Set (Fin n))) ∧
        (∀ S, 0 < μ.prob S → S ⊆ V') ∧
        (∀ x ∈ V', μ.event (fun S => x ∈ S) ≤ 16 * u ^ 6 / (r : ℝ) ^ 2) ∧
        ∀ C : Fin K → Finset (Fin n), (∀ j, C j ⊆ V' ∧ (C j).card = b ∧ family (C j)) →
          (Pairwise fun i j => Disjoint (C i) (C j)) →
          (1 / (20 * a)) * K ≤ μ.mean (fun S =>
            (independenceOrder G (S ∩ Finset.univ.biUnion C) : ℝ)) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrT : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  have huT := Real.tendsto_log_atTop.comp hrT
  have hlogPow := (isLittleO_log_rpow_rpow_atTop 12 (by norm_num : (0 : ℝ) < 1 / 2)).eventuallyLE
  have hN1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hcast
  filter_upwards [lower_parameter_bounds, lower_clique_supply, lower_degree_supply,
    sampling_ratio_bounds, eventually_initial_signature_budgets,
    huT.eventually_ge_atTop 10000, (Real.tendsto_log_atTop.comp huT).eventually_ge_atTop 10000,
    hrT.eventually hlogPow, eventually_target_pow_le_graph_rpow 50 (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_target_pow_le_graph_rpow 60 (by norm_num : (0 : ℝ) < 1),
    hN1.eventually_ge_atTop 4]
    with n hp hclique hdegree hratio hbudget hu hlogu hpow hn50 hn60 hn1
  intro G r a b u cutoff hG
  obtain ⟨hn, hr, _, _, _, _⟩ := hp
  let N : ℝ := n
  let R : ℝ := r
  let large := ⌈N ^ (1 / 60 : ℝ)⌉₊
  have hnP : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hnOne : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.one_le_of_lt hn
  have hrP : 0 < R := by dsimp [R, r]; exact_mod_cast (show 0 < target n by omega)
  have huP : 0 < u := by change 10000 ≤ u at hu; linarith
  have hu1 : 1 ≤ u := by change 10000 ≤ u at hu; linarith
  have haP : 0 < a := zero_lt_one.trans_le hratio.1
  have hb : 0 < b := by
    by_contra! h
    have h0 : b = 0 := by omega
    have h' : (1 : ℝ) ≤ (lowerTestSize r : ℝ) / (R * (b : ℝ)) := hratio.1
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (by simpa only [h0, Nat.cast_zero, mul_zero, div_zero] using h')
  have hBu : (b : ℝ) ≤ R ^ 2 := by
    have h : (b : ℝ) ≤ R ^ 2 / (24000 * u) := Nat.floor_le (by positivity)
    refine h.trans (div_le_self (by positivity) ?_)
    linarith only [hu1]
  have hAu : a ≤ Real.sqrt R := by
    have ha2 : a ^ 2 ≤ R / u ^ 45 := hratio.2
    have h := ha2.trans (div_le_self hrP.le (one_le_pow₀ hu1))
    have he := Real.sq_sqrt hrP.le
    nlinarith only [h, he, Real.sqrt_nonneg R, haP]
  have huR : u ^ 12 ≤ Real.sqrt R := by
    change ‖u ^ (12 : ℝ)‖ ≤ ‖R ^ (1 / 2 : ℝ)‖ at hpow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg huP.le _), Real.norm_of_nonneg (Real.rpow_nonneg hrP.le _),
      show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    rwa [Real.sqrt_eq_rpow]
  have hAll : N ^ (1 / 8 : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num)).trans_eq (Real.rpow_one N)
  obtain ⟨U, _, hUsize, hDeg⟩ :=
    hdegree G hG (Finset.univ : Finset (Fin n)) hAll
  have hUs : N / R ^ 50 ≤ (U.card : ℝ) := by simpa using hUsize
  have hUpos : (0 : ℝ) < U.card := (by positivity : (0 : ℝ) < N / R ^ 50).trans_le hUs
  have hUne : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast hUpos)
  have hU10 : R ^ 10 ≤ (U.card : ℝ) := by
    refine (le_div_iff₀ (by positivity : 0 < R ^ 50)).mpr ?_ |>.trans hUs
    rw [← pow_add]
    exact hn60.trans_eq (Real.rpow_one _)
  let c := initial_scales_of_bounds (M := lowerTestSize r) hr hb hBu hU10 hu hlogu huR
    hratio.1 hAu
  have hKu : (c.K : ℝ) ≤ R := c.K_upper.trans (div_le_self hrP.le (one_le_pow₀ hu1))
  obtain ⟨hPack, hCut⟩ := hbudget U.card b c.K c.listLength hUs hBu hKu c.list_upper
  have hSupply (A : Finset (Fin n)) (_ : A ⊆ U) (ha : large ≤ A.card) :
      ∃ C : Finset (Fin n), C ⊆ A ∧ C.card = b ∧ G.IsClique (C : Set (Fin n)) := by
    have h := (Nat.le_ceil (N ^ (1 / 60 : ℝ))).trans (show (large : ℝ) ≤ A.card by exact_mod_cast ha)
    obtain ⟨C, hc⟩ := (hclique G hG A h).1
    obtain ⟨hCA, hCard, hCl⟩ := mem_cliquesIn.mp hc
    exact ⟨C, hCA, hCard, hCl⟩
  have hRamsey (A : Finset (Fin n)) (_ : A ⊆ U) (hA : lowerTestSize r ≤ A.card) :
      ∃ Q : Finset (Fin n), Q ⊆ A ∧ Q.card = r ∧ Gᶜ.IsClique (Q : Set (Fin n)) := by
    obtain ⟨T, hTA, hCard⟩ := Finset.exists_subset_card_eq hA
    obtain ⟨Q, hQT, hQ⟩ := (hG T hCard).2
    exact ⟨Q, hQT.trans hTA, hQ.card_eq, hQ.isClique⟩
  have hDeg' (y : Fin n) (hy : y ∈ U) :
      ((U.filter (Gᶜ.Adj y)).card : ℝ) ≤ (100 * u / R) * U.card := by
    simpa only [neighborsIn] using hDeg y hy
  obtain ⟨V', family, μ, _, hSize, hSupp, hFam, hSupport, hMarg, hPay⟩ :=
    exists_initial_sample_in_dense_region G U hUne c.list_pos c.K_pos hb
      (show 0 < r by dsimp [r]; omega)
      (show 0 < 100 * u / R by positivity) c.payoff_pos (show 0 < 16 * u ^ 6 / R ^ 2 by positivity)
      hDeg' hSupply hRamsey c.covers c.small_collision c.small_common hPack hCut c.region_budget c.error
  have hVlarge : N ^ (1 / 2 : ℝ) ≤ (V'.card : ℝ) := by
    have hN3 : N ^ (3 / 4 : ℝ) ≤ (U.card : ℝ) := by
      calc
        _ = N / N ^ (1 / 4 : ℝ) := by
          rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.rpow_sub hnP, Real.rpow_one]
        _ ≤ _ := (div_le_div_of_nonneg_left hnP.le (by positivity) hn50).trans hUs
    have hh := mul_le_mul_of_nonneg_right hn1 (by positivity : 0 ≤ N ^ (1 / 2 : ℝ))
    change 4 * N ^ (1 / 2 : ℝ) ≤ N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) at hh
    rw [← Real.rpow_add hnP, show (1 / 4 + 1 / 2 : ℝ) = 3 / 4 by norm_num] at hh
    linarith only [hh, hN3, hSize]
  refine ⟨V', family, μ, c.K, ⟨c.K_pos, c.K_lower, c.K_upper⟩, hVlarge, hSupp, hFam, hSupport,
    hMarg, fun C hC hDis => ?_⟩
  refine (?_ : _ ≤ (c.K : ℝ) * c.payoff / 2).trans (hPay C hC hDis)
  have h := mul_le_mul_of_nonneg_left c.payoff_lower (Nat.cast_nonneg c.K)
  change (c.K : ℝ) * (1 / (10 * a)) ≤ (c.K : ℝ) * c.payoff at h
  rw [show (1 : ℝ) / (20 * a) = (1 / (10 * a)) / 2 by ring]
  linarith only [h]
open Classical in
theorem balanced_initial_rule :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      let r := target n
      let a := samplingRatio r
      let b := largeCliqueOrder r
      let u := Real.log (r : ℝ)
      let cutoff := ⌈(n : ℝ) ^ (1 / 40 : ℝ)⌉₊
      IsLocallyRamsey G (lowerTestSize r) r →
      ∃ (V₀ : Finset (Fin n)) (family : Finset (Fin n) → Prop)
        (μ : FiniteLaw (Finset (Fin n))) (K : ℕ) (p : ℝ),
        (0 < K ∧ (r : ℝ) / (2 * u ^ 10) ≤ (K : ℝ) ∧ (K : ℝ) ≤ (r : ℝ) / u ^ 10) ∧
        (n : ℝ) ^ (1 / 3 : ℝ) ≤ V₀.card ∧
        (∀ A : Finset (Fin n), A ⊆ V₀ → cutoff ≤ A.card →
          ∃ C : Finset (Fin n), C ⊆ A ∧ C.card = b ∧ family C) ∧
        (∀ C, family C → G.IsClique (C : Set (Fin n))) ∧
        (∀ S, 0 < μ.prob S → S ⊆ V₀) ∧
        ((1 : ℝ) / (r : ℝ) ^ 3 ≤ p ∧ p ≤ 16 * u ^ 6 / (r : ℝ) ^ 2) ∧
        (∀ x ∈ V₀, μ.event (fun S => x ∈ S) = p) ∧
        ∀ C : Fin K → Finset (Fin n), (∀ j, C j ⊆ V₀ ∧ (C j).card = b ∧ family (C j)) →
          (Pairwise fun i j => Disjoint (C i) (C j)) →
          (1 / (40 * a)) * K ≤ μ.mean (fun S =>
            (independenceOrder G (S ∩ Finset.univ.biUnion C) : ℝ)) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrT : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  have huT := Real.tendsto_log_atTop.comp hrT
  have hlogPow := (isLittleO_log_rpow_rpow_atTop 12 (by norm_num : (0 : ℝ) < 1 / 2)).eventuallyLE
  have hN1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp hcast
  have hN2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 40)).comp hcast
  filter_upwards [initial_sampling_rule, lower_parameter_bounds, sampling_ratio_bounds,
    huT.eventually_ge_atTop 10000, hrT.eventually hlogPow,
    eventually_target_pow_le_graph_rpow 3 (by norm_num : (0 : ℝ) < 1 / 40),
    eventually_target_pow_le_graph_rpow 1 (by norm_num : (0 : ℝ) < 1 / 12),
    hN1.eventually_ge_atTop 4, hN2.eventually_ge_atTop 6] with n hInitial hp hratio hu hpow hN3 hN4 hn1 hn2
  intro G r a b u cutoff hG
  obtain ⟨hn, hr, _, _, hru, _⟩ := hp
  let N : ℝ := n
  let R : ℝ := r
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hN1' : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.one_le_of_lt hn
  have hRpos : 0 < R := by dsimp [R, r]; exact_mod_cast (show 0 < target n by omega)
  have hUpos : 0 < u := by change 10000 ≤ u at hu; linarith
  have hU1 : 1 ≤ u := by change 10000 ≤ u at hu; linarith
  have haP : 0 < a := zero_lt_one.trans_le hratio.1
  have hb : 0 < b := by
    by_contra! h
    have h0 : b = 0 := by omega
    have h' : (1 : ℝ) ≤ (lowerTestSize r : ℝ) / (R * (b : ℝ)) := hratio.1
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (by simpa only [h0, Nat.cast_zero, mul_zero, div_zero] using h')
  have hbP : (0 : ℝ) < b := by exact_mod_cast hb
  have hBu : (b : ℝ) ≤ R ^ 2 := by
    have h : (b : ℝ) ≤ R ^ 2 / (24000 * u) := Nat.floor_le (by positivity)
    refine h.trans (div_le_self (by positivity) ?_)
    linarith only [hU1]
  have hAu : a ≤ Real.sqrt R := by
    have ha2 : a ^ 2 ≤ R / u ^ 45 := hratio.2
    have h := ha2.trans (div_le_self hRpos.le (one_le_pow₀ hU1))
    have he := Real.sq_sqrt hRpos.le
    nlinarith only [h, he, Real.sqrt_nonneg R, haP]
  have huR : u ^ 12 ≤ Real.sqrt R := by
    change ‖u ^ (12 : ℝ)‖ ≤ ‖R ^ (1 / 2 : ℝ)‖ at hpow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hUpos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _),
      show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    rwa [Real.sqrt_eq_rpow]
  obtain ⟨V', family, μ, K, ⟨hK, hKlo, hKhi⟩, hSize, hSupply, hFam, _, hUpper, hSample⟩ := hInitial G hG
  let α := 1 / (20 * a)
  let pmin := α / (2 * (b : ℝ))
  let pmax := 16 * u ^ 6 / R ^ 2
  let A := V'.filter (fun x => pmin ≤ μ.event (fun S => x ∈ S))
  let bad := V'.filter (fun x => μ.event (fun S => x ∈ S) < pmin)
  have hα : 0 < α := by dsimp [α]; positivity
  have hpmin : 0 < pmin := by dsimp [pmin]; positivity
  have hA : A ⊆ V' := Finset.filter_subset _ _
  have hbad : bad.card < cutoff + K * b :=
    card_low_marginals_lt G μ id V' hb hK hα family hSupply hSample
  have hGoodSize : N ^ (1 / 2 : ℝ) / 2 ≤ (A.card : ℝ) := by
    have hcut : (cutoff : ℝ) ≤ 2 * N ^ (1 / 40 : ℝ) := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ N ^ (1 / 40 : ℝ) by positivity)
      linarith only [h, Real.one_le_rpow hN1' (by norm_num : (0 : ℝ) ≤ 1 / 40)]
    have hKB : (K : ℝ) * b ≤ N ^ (1 / 40 : ℝ) := by
      have hk : (K : ℝ) ≤ R := hKhi.trans (div_le_self hRpos.le (one_le_pow₀ hU1))
      exact (mul_le_mul hk hBu hbP.le hRpos.le).trans_eq (by ring) |>.trans hN3
    have hkbad : (bad.card : ℝ) ≤ 3 * N ^ (1 / 40 : ℝ) := by
      have h : (bad.card : ℝ) ≤ cutoff + (K : ℝ) * b := by exact_mod_cast hbad.le
      linarith only [h, hcut, hKB]
    have hSplit : (A.card : ℝ) + bad.card = V'.card := by
      have he : bad = V'.filter (fun x => ¬ (pmin ≤ μ.event (fun S => x ∈ S))) := by
        ext x
        simp [bad]
      rw [he]
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := V') (fun x => pmin ≤ μ.event (fun S => x ∈ S))
    change (6 : ℝ) ≤ N ^ (1 / 2 - 1 / 40 : ℝ) at hn2
    have hh := mul_le_mul_of_nonneg_right hn2 (by positivity : 0 ≤ N ^ (1 / 40 : ℝ))
    rw [← Real.rpow_add hNpos, sub_add_cancel] at hh
    linarith only [hSize, hSplit, hkbad, hh]
  have hPow : pmax ≤ R ^ 2 * pmin := by
    have hR2 : (640 : ℝ) * u ^ 6 ≤ Real.sqrt R := by
      refine (show 640 * u ^ 6 ≤ u ^ 12 from ?_).trans huR
      rw [show u ^ 12 = u ^ 6 * u ^ 6 by ring]
      have h6 : 640 ≤ u ^ 6 := by
        have h := pow_le_pow_right₀ hU1 (show 1 ≤ 6 by decide)
        simp only [pow_one] at h
        change 10000 ≤ u at hu
        linarith only [h, hu]
      nlinarith only [mul_le_mul_of_nonneg_left h6 (show 0 ≤ u ^ 6 by positivity)]
    have heu : 640 * u ^ 6 * a ≤ R := by
      have h := mul_le_mul hR2 hAu haP.le (Real.sqrt_nonneg R)
      rwa [← pow_two (Real.sqrt R), Real.sq_sqrt hRpos.le] at h
    have hA' : 640 * u ^ 6 * a * b ≤ R ^ 3 :=
      (mul_le_mul heu hBu hbP.le (by positivity)).trans_eq (by ring)
    have hR1 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ (by
      have h : (100 : ℝ) ≤ R := by dsimp [R, r]; exact_mod_cast hr
      linarith) (by decide)
    dsimp [pmax, pmin, α]
    field_simp
    nlinarith only [hA', hR1]
  let m := ⌈4 * u⌉₊
  let size := ⌈N ^ (1 / 3 : ℝ)⌉₊
  have hm : (m + 1 : ℕ) ≤ r := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4 * u by positivity)
    change (m : ℝ) < 4 * u + 1 at h
    change 8000 * u ≤ R at hru
    have hh : (m : ℝ) + 1 ≤ R := by linarith only [h, hru, hU1]
    dsimp [R] at hh
    exact_mod_cast hh
  have hRpow : R ^ 2 ≤ (2 : ℝ) ^ m := by
    have he : (R : ℝ) ^ 2 = Real.exp (2 * u) := by
      change R ^ 2 = Real.exp ((2 : ℕ) * Real.log R)
      rw [Real.exp_nat_mul, Real.exp_log hRpos]
    have hm' : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [he, hm', Real.exp_le_exp]
    have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hM : 4 * u ≤ (m : ℝ) := Nat.le_ceil _
    nlinarith only [hM, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)]
  have hrange : pmax ≤ (2 : ℝ) ^ m * pmin :=
    hPow.trans (mul_le_mul_of_nonneg_right hRpow hpmin.le)
  have hsz : (m + 1) * size ≤ A.card := by
    have hsize : (size : ℝ) ≤ 2 * N ^ (1 / 3 : ℝ) := by
      have ht := Nat.ceil_lt_add_one (show 0 ≤ N ^ (1 / 3 : ℝ) by positivity)
      linarith only [ht, Real.one_le_rpow hN1' (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hmr : (m : ℝ) + 1 ≤ N ^ (1 / 12 : ℝ) := by
      refine (show (m : ℝ) + 1 ≤ R from ?_).trans ?_
      · dsimp [R]; exact_mod_cast hm
      · simpa only [pow_one] using hN4
    have h := mul_le_mul hmr hsize (Nat.cast_nonneg size) (by positivity : 0 ≤ N ^ (1 / 12 : ℝ))
    have he : N ^ (1 / 12 : ℝ) * (2 * N ^ (1 / 3 : ℝ)) = 2 * N ^ (5 / 12 : ℝ) := by
      rw [show (5 / 12 : ℝ) = 1 / 12 + 1 / 3 by ring, Real.rpow_add hNpos]
      ring
    rw [he] at h
    change 4 ≤ N ^ (1 / 12 : ℝ) at hn1
    have h' := mul_le_mul_of_nonneg_right hn1 (by positivity : 0 ≤ N ^ (5 / 12 : ℝ))
    rw [← Real.rpow_add hNpos, show (1 / 12 + 5 / 12 : ℝ) = 1 / 2 by ring] at h'
    have h'' : ((m : ℝ) + 1) * size ≤ A.card := by linarith only [h, h', hGoodSize]
    exact_mod_cast h''
  have hsizePos : 0 < size := by
    have ht := (show 0 < N ^ (1 / 3 : ℝ) by positivity).trans_le (Nat.le_ceil _)
    exact_mod_cast (show (0 : ℝ) < size from ht)
  obtain ⟨V₀, ν, T, p, hV, hVsize, hPmin, hPmax, hSubset, hMarg, hPay⟩ :=
    exists_balanced_sample_on_large_class G μ id A hpmin hrange (fun x hx =>
      ⟨(Finset.mem_filter.mp hx).2, hUpper x (hA hx)⟩) hsz hsizePos
  have hV' : V₀ ⊆ V' := hV.trans hA
  have hInv : 1 / R ^ 3 ≤ pmin := by
    have hR : 40 ≤ Real.sqrt R := by
      have h12 := pow_le_pow_right₀ hU1 (show 1 ≤ 12 by decide)
      simp only [pow_one] at h12
      change 10000 ≤ u at hu
      linarith only [huR, h12, hu]
    have h := mul_le_mul hR hAu haP.le (Real.sqrt_nonneg R)
    rw [← pow_two (Real.sqrt R), Real.sq_sqrt hRpos.le] at h
    have h2 := mul_le_mul h hBu hbP.le hRpos.le
    dsimp [pmin, α]
    field_simp
    nlinarith only [h2]
  have hV₀ : N ^ (1 / 3 : ℝ) ≤ V₀.card := (Nat.le_ceil _).trans (by exact_mod_cast hVsize)
  refine ⟨V₀, family, ν.map T, K, p, ⟨hK, hKlo, hKhi⟩, hV₀,
    (fun A hA' hsize => hSupply A (hA'.trans hV') hsize), hFam, ?_,
    ⟨hInv.trans hPmin, hPmax⟩, ?_, ?_⟩
  · intro S hS
    by_contra h
    have hn (x : Finset (Fin n) × (Fin n → Bool)) : T x ≠ S :=
      fun he => h (he ▸ (hSubset x).trans Finset.inter_subset_right)
    simp [FiniteLaw.map, hn] at hS
  · intro x hx
    rw [ν.event_map]
    exact hMarg x hx
  · intro C hC hDis
    have hc : Finset.univ.biUnion C ⊆ V₀ := by
      intro x hx
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      exact (hC j).1 hxj
    rw [ν.mean_map]
    refine (?_ : _ ≤ (1 / 2 : ℝ) * μ.mean (fun s => (independenceOrder G
      (s ∩ Finset.univ.biUnion C) : ℝ))).trans (hPay _ hc)
    have h := hSample C (fun j => ⟨(hC j).1.trans hV', (hC j).2⟩) hDis
    change (1 / (20 * a)) * K ≤ _ at h
    rw [show (1 : ℝ) / (40 * a) * K = (1 / 2 : ℝ) * ((1 / (20 * a)) * K) by ring]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
end LocallyRamsey
end

-- LocallyRamsey.DensityComparison
noncomputable section
namespace LocallyRamsey
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω]
noncomputable def rootDistance (μ : FiniteLaw Ω) (a b : Ω → ℝ) : ℝ :=
  μ.mean (fun ω => (Real.sqrt (a ω) - Real.sqrt (b ω)) ^ 2)
def FiniteLaw.withDensity (μ : FiniteLaw Ω) (a : Ω → ℝ)
    (ha : ∀ ω, 0 ≤ a ω) (hsum : μ.mean a = 1) : FiniteLaw Ω where
  prob ω := μ.prob ω * a ω
  nonneg ω := mul_nonneg (μ.nonneg ω) (ha ω)
  total := hsum
theorem event_density_gt_four_le (μ : FiniteLaw Ω) (a b : Ω → ℝ)
    (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω) (hsum : μ.mean a = 1) :
    (μ.withDensity a ha hsum).event (fun ω => 4 * b ω < a ω) ≤
      4 * rootDistance μ a b := by
  classical
  let P := fun ω => 4 * b ω < a ω
  have hpoint (ω : Ω) :
      a ω * (if P ω then (1 : ℝ) else 0) ≤
        4 * (Real.sqrt (a ω) - Real.sqrt (b ω)) ^ 2 := by
    by_cases h : P ω
    · have h' : 4 * b ω < a ω := h
      have hs₁ := Real.sqrt_nonneg (a ω)
      have hs₂ := Real.sqrt_nonneg (b ω)
      have ha_sq := Real.sq_sqrt (ha ω)
      have hb_sq := Real.sq_sqrt (hb ω)
      have hsep : 2 * Real.sqrt (b ω) ≤ Real.sqrt (a ω) := by
        by_contra! hh
        have hp := mul_pos (sub_pos.mpr hh)
          (show 0 < 2 * Real.sqrt (b ω) + Real.sqrt (a ω) by linarith)
        nlinarith only [hp, h', ha_sq, hb_sq]
      have hsq := mul_nonneg (show 0 ≤ Real.sqrt (a ω) - 2 * Real.sqrt (b ω) by linarith)
        (show 0 ≤ 3 * Real.sqrt (a ω) - 2 * Real.sqrt (b ω) by linarith)
      simp only [ite_eq_left h, mul_one]
      nlinarith only [hsq, ha_sq]
    · rw [ite_eq_right h, mul_zero]
      positivity
  have hle := μ.mean_mono hpoint
  rw [μ.mean_mul_const] at hle
  change (μ.withDensity a ha hsum).event P ≤ 4 * rootDistance μ a b
  rw [← FiniteLaw.mean_indicator _ P]
  simpa only [FiniteLaw.mean, FiniteLaw.withDensity, mul_assoc, rootDistance] using hle
theorem event_le_two_add_distance (μ : FiniteLaw Ω) (a b : Ω → ℝ)
    (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω) (hsa : μ.mean a = 1)
    (hsb : μ.mean b = 1) (P : Ω → Prop) :
    (μ.withDensity a ha hsa).event P ≤
      2 * (μ.withDensity b hb hsb).event P + 2 * rootDistance μ a b := by
  classical
  let indicator := fun ω => if P ω then (1 : ℝ) else 0
  have hpoint (ω : Ω) : a ω * indicator ω ≤
      2 * (b ω * indicator ω) + 2 * (Real.sqrt (a ω) - Real.sqrt (b ω)) ^ 2 := by
    by_cases h : P ω
    · simp [indicator, h]
      nlinarith only [Real.sq_sqrt (ha ω), Real.sq_sqrt (hb ω),
        sq_nonneg (Real.sqrt (a ω) - 2 * Real.sqrt (b ω))]
    · simp [indicator, h]
      positivity
  have h := μ.mean_mono hpoint
  rw [μ.mean_add, μ.mean_mul_const, μ.mean_mul_const] at h
  rw [← FiniteLaw.mean_indicator _ P, ← FiniteLaw.mean_indicator _ P]
  simpa only [FiniteLaw.mean, FiniteLaw.withDensity, rootDistance, mul_assoc, indicator] using h
end LocallyRamsey
end

-- LocallyRamsey.Lower.Affinity
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {Ω : Type*} [Fintype Ω]
noncomputable def affinity (P Q : FiniteLaw Ω) : ℝ :=
  ∑ z, Real.sqrt (P.prob z) * Real.sqrt (Q.prob z)
theorem affinity_symm (P Q : FiniteLaw Ω) : affinity P Q = affinity Q P := by
  simp only [affinity, mul_comm]
def FiniteLaw.firstMarginal {B : Type*} [Fintype B] (P : FiniteLaw (Ω × B)) :
    FiniteLaw Ω where
  prob x := ∑ y, P.prob (x, y)
  nonneg x := Finset.sum_nonneg fun y _ => P.nonneg (x, y)
  total := by rw [← Fintype.sum_prod_type]; exact P.total
theorem affinity_le_affinity_firstMarginal {B : Type*} [Fintype B]
    (P Q : FiniteLaw (Ω × B)) : affinity P Q ≤ affinity P.firstMarginal Q.firstMarginal := by
  unfold affinity
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum (fun x _ => Real.sum_sqrt_mul_sqrt_le Finset.univ
    (fun y => P.nonneg (x, y)) (fun y => Q.nonneg (x, y)))
theorem affinity_eq_mean_ratio (P Q : FiniteLaw Ω) :
    affinity P Q = P.mean (fun z => Real.sqrt (Q.prob z / P.prob z)) := by
  classical
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : P.prob z = 0
  · simp [h]
  · change Real.sqrt (P.prob z) * Real.sqrt (Q.prob z) =
      P.prob z * Real.sqrt (Q.prob z / P.prob z)
    rw [Real.sqrt_div (Q.nonneg z)]
    have hpos := lt_of_le_of_ne (P.nonneg z) (fun h' => h h'.symm)
    have hs := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    rw [Real.sq_sqrt (P.nonneg z), mul_comm]
theorem affinity_eq_one_sub_rootDistance (μ : FiniteLaw Ω) (a b : Ω → ℝ)
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z) (hsa : μ.mean a = 1) (hsb : μ.mean b = 1) :
    affinity (μ.withDensity a ha hsa) (μ.withDensity b hb hsb) =
      1 - rootDistance μ a b / 2 := by
  have haff : affinity (μ.withDensity a ha hsa) (μ.withDensity b hb hsb) =
      μ.mean (fun z => Real.sqrt (a z) * Real.sqrt (b z)) := by
    apply Finset.sum_congr rfl
    intro z _
    change Real.sqrt (μ.prob z * a z) * Real.sqrt (μ.prob z * b z) =
      μ.prob z * (Real.sqrt (a z) * Real.sqrt (b z))
    rw [Real.sqrt_mul (μ.nonneg z), Real.sqrt_mul (μ.nonneg z),
      mul_mul_mul_comm, Real.mul_self_sqrt (μ.nonneg z)]
  have hid : rootDistance μ a b =
      μ.mean a + μ.mean b + (-2) * μ.mean (fun z => Real.sqrt (a z) * Real.sqrt (b z)) := by
    have hFun : (fun z => (Real.sqrt (a z) - Real.sqrt (b z)) ^ 2) =
        fun z => (a z + b z) + (-2) * (Real.sqrt (a z) * Real.sqrt (b z)) := by
      funext z
      nlinarith only [Real.sq_sqrt (ha z), Real.sq_sqrt (hb z)]
    unfold rootDistance
    rw [hFun, μ.mean_add, μ.mean_add, μ.mean_mul_const]
  linarith only [haff, hid, hsa, hsb]
theorem event_product_likelihood_le (R P Q : FiniteLaw Ω)
    (hSupport : ∀ z, 0 < R.prob z → 0 < P.prob z) (k : ℕ) {a : ℝ}
    (hmean : R.mean (fun z => Real.sqrt (Q.prob z / P.prob z)) ≤ a) :
    (FiniteLaw.product (fun _ : Fin k => R)).event (fun z =>
      (∏ i, P.prob (z i)) ≤ ∏ i, Q.prob (z i)) ≤ a ^ k := by
  classical
  let ν := FiniteLaw.product (fun _ : Fin k => R)
  let X := fun z => Real.sqrt (Q.prob z / P.prob z)
  let bad (z : Fin k → Ω) := ∏ i, P.prob (z i) ≤ ∏ i, Q.prob (z i)
  have hnonneg : 0 ≤ R.mean X := R.mean_nonneg fun _ => Real.sqrt_nonneg _
  have hpoint (z : Fin k → Ω) :
      ν.prob z * (if bad z then 1 else 0) ≤ ν.prob z * ∏ i, X (z i) := by
    by_cases hz : ν.prob z = 0
    · simp [hz]
    · refine mul_le_mul_of_nonneg_left ?_ (ν.nonneg z)
      by_cases hb : bad z
      · have hR (i : Fin k) : 0 < R.prob (z i) := by
          refine lt_of_le_of_ne (R.nonneg _) ?_
          intro heq
          exact hz (Finset.prod_eq_zero (Finset.mem_univ i) heq.symm)
        have hP : (0 : ℝ) < ∏ i, P.prob (z i) := Finset.prod_pos (fun i _ => hSupport _ (hR i))
        have hone : 1 ≤ (∏ i, Q.prob (z i)) / ∏ i, P.prob (z i) :=
          (one_le_div hP).mpr hb
        have hprod : (∏ i, X (z i)) = Real.sqrt ((∏ i, Q.prob (z i)) / ∏ i, P.prob (z i)) := by
          rw [← Finset.prod_div_distrib]
          exact (Real.sqrt_prod _ (fun i _ => div_nonneg (Q.nonneg _) (P.nonneg _))).symm
        simp only [hb, ite_true, hprod]
        simpa using Real.sqrt_le_sqrt hone
      · simp only [hb, ite_false]
        exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hE : ν.event bad ≤ ν.mean (fun z => ∏ i, X (z i)) := by
    rw [← ν.mean_indicator]
    exact Finset.sum_le_sum (fun z _ => hpoint z)
  refine hE.trans ?_
  rw [FiniteLaw.mean_product (fun _ : Fin k => R) (fun _ => X)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ hnonneg hmean k
end LocallyRamsey
end

-- LocallyRamsey.Lower.AffinityStabilization
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω : Type*} [DecidableEq V] [Fintype Ω]
noncomputable def vertexMixture (R : V → FiniteLaw Ω) (U : Finset V) (hU : U.Nonempty) :
    FiniteLaw Ω where
  prob z := (∑ x ∈ U, (R x).prob z) / U.card
  nonneg z := div_nonneg (Finset.sum_nonneg fun x _ => (R x).nonneg z) (by positivity)
  total := by
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [(R _).total, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast Finset.card_ne_zero.mpr hU)
omit [DecidableEq V] in
theorem vertexMixture_mean (R : V → FiniteLaw Ω) (U : Finset V) (hU : U.Nonempty)
    (f : Ω → ℝ) :
    (vertexMixture R U hU).mean f = (∑ x ∈ U, (R x).mean f) / U.card := by
  simp only [FiniteLaw.mean, vertexMixture, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
omit [DecidableEq V] in
theorem vertexMixture_pos (R : V → FiniteLaw Ω) (U : Finset V) (hU : U.Nonempty)
    {x : V} (hx : x ∈ U) {z : Ω} (hz : 0 < (R x).prob z) :
    0 < (vertexMixture R U hU).prob z := by
  have hcard : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  exact div_pos (hz.trans_le (Finset.single_le_sum (fun y _ => (R y).nonneg z) hx)) hcard
theorem affinity_separates_mixtures (R : V → FiniteLaw Ω)
    (U T : Finset V) (hU : U.Nonempty) (hT : T.Nonempty)
    {ε : ℝ} (hε : 0 < ε)
    (hsep : affinity (vertexMixture R U hU) (vertexMixture R T hT) < 1 - ε)
    (k : ℕ) :
    ∃ U' : Finset V, U' ⊆ U ∧ (ε / 2) * U.card ≤ U'.card ∧
      ∀ x ∈ U', (FiniteLaw.product (fun _ : Fin k => R x)).event (fun z =>
        (∏ i, (vertexMixture R U hU).prob (z i)) ≤
          ∏ i, (vertexMixture R T hT).prob (z i)) ≤ (1 - ε / 2) ^ k := by
  classical
  let P := vertexMixture R U hU
  let Q := vertexMixture R T hT
  let f := fun z => Real.sqrt (Q.prob z / P.prob z)
  let a := fun x => (R x).mean f
  let U' := U.filter (fun x => a x ≤ 1 - ε / 2)
  have ha (x : V) : 0 ≤ a x := (R x).mean_nonneg (fun _ => Real.sqrt_nonneg _)
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  change affinity P Q < 1 - ε at hsep
  rw [affinity_eq_mean_ratio, vertexMixture_mean] at hsep
  have hsmall : (∑ x ∈ U, a x) < (1 - ε) * U.card := (div_lt_iff₀ hUc).mp hsep
  have hlo : (1 - ε / 2) * ((U.card : ℝ) - U'.card) ≤ ∑ x ∈ U, a x := by
    have hsub : U' ⊆ U := Finset.filter_subset _ _
    have hcard : ((U \ U').card : ℝ) = (U.card : ℝ) - U'.card := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [← hcard, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    have hOutside : (∑ _x ∈ U \ U', (1 - ε / 2)) ≤ ∑ x ∈ U \ U', a x := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hxU, hxnot⟩ := Finset.mem_sdiff.mp hx
      exact le_of_not_ge fun h => hxnot (Finset.mem_filter.mpr ⟨hxU, h⟩)
    exact hOutside.trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => ha x))
  have hcount : (ε / 2) * U.card ≤ U'.card := by
    have := mul_nonneg hε.le (show 0 ≤ (U'.card : ℝ) by positivity)
    nlinarith only [hlo, hsmall, this]
  refine ⟨U', Finset.filter_subset _ _, hcount, ?_⟩
  intro x hx
  obtain ⟨hxU, hxgood⟩ := Finset.mem_filter.mp hx
  exact event_product_likelihood_le (R x) P Q (fun _ hz => vertexMixture_pos R U hU hxU hz) k hxgood
theorem exists_affinity_stable_set (A : Finset V) (hA : A.Nonempty)
    (μ : FiniteLaw Ω) (R : V → FiniteLaw Ω)
    {ε α L : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hα : 0 < α) (hα' : α ≤ 1) (hL : 0 ≤ L)
    (hdom : ∀ x ∈ A, ∀ z, (R x).prob z ≤ L * μ.prob z)
    (k steps : ℕ)
    (hstop : L ^ k * (1 / 2 : ℝ) ^ steps < 1 - (steps : ℝ) * (1 - ε / 2) ^ k) :
    ∃ B : Finset V, B ⊆ A ∧ (ε / 2 * α) ^ steps * (A.card : ℝ) ≤ B.card ∧
      ∀ U T : Finset V, U ⊆ B → T ⊆ B → α * B.card ≤ U.card → α * B.card ≤ T.card →
        ∀ (hU : U.Nonempty) (hT : T.Nonempty),
          1 - ε ≤ affinity (vertexMixture R U hU) (vertexMixture R T hT) := by
  classical
  let stable (B : Finset V) := ∀ U T : Finset V, U ⊆ B → T ⊆ B →
    α * (B.card : ℝ) ≤ U.card → α * (B.card : ℝ) ≤ T.card →
    ∀ (hU : U.Nonempty) (hT : T.Nonempty),
      1 - ε ≤ affinity (vertexMixture R U hU) (vertexMixture R T hT)
  refine exists_stable_set_of_separating_tests A hA (FiniteLaw.product (fun _ : Fin k => μ))
    (fun x => FiniteLaw.product (fun _ : Fin k => R x)) (c := ε / 2 * α)
    (δ := (1 - ε / 2) ^ k) (L := L ^ k) (by positivity)
    (by nlinarith only [hε', hα', mul_le_mul_of_nonneg_right hε' hα.le])
    (pow_nonneg (by linarith) _) (pow_nonneg hL _) ?_ stable ?_ steps hstop
  · intro x hx z
    change (∏ i, (R x).prob (z i)) ≤
      L ^ k * ∏ i, μ.prob (z i)
    have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => (R x).nonneg (z i)) (fun i _ => hdom x hx (z i))
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
  · intro B _ _ hbad
    dsimp [stable] at hbad
    push Not at hbad
    obtain ⟨U, T, hUB, hTB, hUcard, hTcard, hU, hT, hsep⟩ := hbad
    obtain ⟨U', hU'U, hu, huTest⟩ := affinity_separates_mixtures R U T hU hT hε hsep k
    obtain ⟨T', hT'T, ht, htTest⟩ := affinity_separates_mixtures R T U hT hU hε
      (by rw [affinity_symm]; exact hsep) k
    let p := fun z : Fin k → Ω => ∏ i, (vertexMixture R U hU).prob (z i)
    let q := fun z : Fin k → Ω => ∏ i, (vertexMixture R T hT).prob (z i)
    refine ⟨U', T', fun z => q z < p z, fun z => p z < q z, hU'U.trans hUB, hT'T.trans hTB,
      ?_, ?_, fun z h => lt_asymm h.1 h.2, ?_, ?_⟩
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hUcard (by positivity)).trans hu
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hTcard (by positivity)).trans ht
    · intro x hx
      simpa only [not_lt, p, q] using huTest x hx
    · intro x hx
      simpa only [not_lt, p, q] using htTest x hx
end LocallyRamsey
end

-- LocallyRamsey.Sampling
noncomputable section
namespace LocallyRamsey
open scoped BigOperators
variable {V Ω : Type*}
noncomputable def sampleDensity (W : Finset V) (contains : Ω → V → Prop)
    [∀ ω, DecidablePred (contains ω)] (ω : Ω) : ℝ :=
  (∑ x ∈ W, if contains ω x then (1 : ℝ) else 0) / W.card
noncomputable def sampleWeight (W : Finset V) (contains : Ω → V → Prop)
    [∀ ω, DecidablePred (contains ω)] (ω : Ω) (x : V) : ℝ :=
  (if contains ω x then 1 else 0) / sampleDensity W contains ω
theorem sampleDensity_nonneg (W : Finset V) (contains : Ω → V → Prop)
    [∀ ω, DecidablePred (contains ω)] (ω : Ω) : 0 ≤ sampleDensity W contains ω := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun x _ => by split <;> positivity
theorem sampleDensity_pos {W : Finset V} {contains : Ω → V → Prop}
    [∀ ω, DecidablePred (contains ω)] {ω : Ω} {x : V}
    (hx : x ∈ W) (h : contains ω x) : 0 < sampleDensity W contains ω := by
  have hsum : 1 ≤ ∑ z ∈ W, if contains ω z then (1 : ℝ) else 0 := by
    have hsingle := Finset.single_le_sum (f := fun z => if contains ω z then (1 : ℝ) else 0)
      (fun z _ => by split <;> positivity) hx
    simpa [h] using hsingle
  exact div_pos (by linarith) (by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩)
variable [Fintype Ω]
theorem mean_sampleDensity (W : Finset V) (hW : W.Nonempty) (μ : FiniteLaw Ω)
    (contains : Ω → V → Prop) [∀ ω, DecidablePred (contains ω)]
    (p : ℝ) (hp : ∀ x ∈ W, μ.event (fun ω => contains ω x) = p) :
    μ.mean (sampleDensity W contains) = p := by
  classical
  have hcard : (W.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hW).ne'
  calc
    _ = (W.card : ℝ)⁻¹ * ∑ x ∈ W, μ.event (fun ω => contains ω x) := by
      have hd : sampleDensity W contains =
          fun ω => (W.card : ℝ)⁻¹ * ∑ x ∈ W, if contains ω x then (1 : ℝ) else 0 := by
        funext ω
        simp only [sampleDensity, div_eq_inv_mul]
      rw [hd, μ.mean_mul_const, μ.mean_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      exact μ.mean_indicator _
    _ = p := by
      rw [Finset.sum_congr rfl hp]
      simp [hcard]
noncomputable def biasedLaw (W : Finset V) (hW : W.Nonempty) (μ : FiniteLaw Ω)
    (contains : Ω → V → Prop) [∀ ω, DecidablePred (contains ω)]
    (p : ℝ) (hp : 0 < p) (huniform : ∀ x ∈ W, μ.event (fun ω => contains ω x) = p) :
    FiniteLaw Ω where
  prob ω := μ.prob ω * sampleDensity W contains ω / p
  nonneg ω := div_nonneg (mul_nonneg (μ.nonneg ω) (sampleDensity_nonneg W contains ω)) hp.le
  total := by
    rw [← Finset.sum_div]
    change μ.mean (sampleDensity W contains) / p = 1
    rw [mean_sampleDensity W hW μ contains p huniform, div_self hp.ne']
theorem biasedLaw_mean_weight (W : Finset V) (hW : W.Nonempty) (μ : FiniteLaw Ω)
    (contains : Ω → V → Prop) [∀ ω, DecidablePred (contains ω)]
    (p : ℝ) (hp : 0 < p) (huniform : ∀ x ∈ W, μ.event (fun ω => contains ω x) = p)
    {x : V} (hx : x ∈ W) :
    (biasedLaw W hW μ contains p hp huniform).mean (fun ω => sampleWeight W contains ω x) = 1 := by
  classical
  have hid (ω : Ω) : (biasedLaw W hW μ contains p hp huniform).prob ω *
      sampleWeight W contains ω x = p⁻¹ * (μ.prob ω * if contains ω x then 1 else 0) := by
    change μ.prob ω * sampleDensity W contains ω / p *
      ((if contains ω x then 1 else 0) / sampleDensity W contains ω) = _
    by_cases h : contains ω x
    · simp only [ite_eq_left h, mul_one]
      field_simp [(sampleDensity_pos hx h).ne', hp.ne']
    · simp [h]
  calc
    _ = p⁻¹ * μ.mean (fun ω => if contains ω x then 1 else 0) := by
      simp only [FiniteLaw.mean, hid, Finset.mul_sum]
    _ = 1 := by rw [μ.mean_indicator, huniform x hx, inv_mul_cancel₀ hp.ne']
end LocallyRamsey
end

-- LocallyRamsey.Lower.Variance
noncomputable section
open scoped BigOperators
namespace LocallyRamsey.FiniteLaw
variable {Ω : Type*} [Fintype Ω]
def variance (μ : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  μ.mean (fun z => f z ^ 2) - μ.mean f ^ 2
theorem variance_le_sq_distance (μ : FiniteLaw Ω) (f : Ω → ℝ) (a : ℝ) :
    μ.variance f ≤ μ.mean (fun z => (f z - a) ^ 2) := by
  have heq : (fun z => (f z - a) ^ 2) = fun z => (f z ^ 2 + (-2 * a) * f z) + a ^ 2 := by
    funext z
    ring
  rw [heq, μ.mean_add, μ.mean_add, μ.mean_mul_const, μ.mean_const, variance]
  nlinarith only [sq_nonneg (μ.mean f - a)]
theorem mean_sub (μ : FiniteLaw Ω) (f g : Ω → ℝ) :
    μ.mean (fun z => f z - g z) = μ.mean f - μ.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]
theorem variance_staged {B : Type*} [Fintype B]
    (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw B) (f : Ω × B → ℝ) :
    (μ.staged ν).variance f = μ.mean (fun x => (ν x).variance (fun y => f (x, y))) +
      μ.variance (fun x => (ν x).mean (fun y => f (x, y))) := by
  simp only [variance, staged_mean, mean_sub]
  ring
theorem mean_split_first (μ : FiniteLaw Ω) {n : ℕ} (f : (Fin (n + 1) → Ω) → ℝ) :
    (product (fun _ : Fin (n + 1) => μ)).mean f =
      μ.mean (fun x => (product (fun _ : Fin n => μ)).mean (fun y => f (Fin.cons x y))) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Ω)
  rw [← staged_mean (X := fun (z : Ω × (Fin n → Ω)) => f (Fin.cons z.1 z.2))]
  simp only [mean]
  apply Fintype.sum_equiv e.symm
  intro x
  congr 1
  · change (∏ i : Fin (n + 1), μ.prob (x i)) =
      μ.prob (x 0) * ∏ i : Fin n, μ.prob (x i.succ)
    exact Fin.prod_univ_succ _
  · exact congrArg f (e.apply_symm_apply x).symm
theorem variance_product_le (μ : FiniteLaw Ω) (n : ℕ) (f : (Fin n → Ω) → ℝ)
    (g : Fin n → (Fin n → Ω) → ℝ)
    (hskip : ∀ i x y, (∀ j, j ≠ i → x j = y j) → g i x = g i y) :
    let ν := product (fun _ : Fin n => μ)
    ν.variance f ≤ ∑ i, ν.mean (fun z => (f z - g i z) ^ 2) := by
  classical
  induction n with
  | zero =>
    intro ν
    have hf : f = fun _ => f Fin.elim0 := by
      funext z
      congr 1
      exact funext fun j => Fin.elim0 j
    rw [hf, variance]
    simp [mean_const]
  | succ n ih =>
    intro ν
    let τ := product (fun _ : Fin n => μ)
    let f' (x : Ω) (z : Fin n → Ω) := f (Fin.cons x z)
    let g' (x : Ω) (j : Fin n) (z : Fin n → Ω) := g j.succ (Fin.cons x z)
    have htail (x : Ω) : τ.variance (f' x) ≤
        ∑ j, τ.mean (fun z => (f' x z - g' x j z) ^ 2) := by
      refine ih (f' x) (g' x) ?_
      intro i z t heq
      apply hskip
      intro j hj
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        exact heq j (fun hj' => hj (congrArg Fin.succ hj'))
    have hvar : ν.variance f = μ.mean (fun x => τ.variance (f' x)) +
        μ.variance (fun x => τ.mean (f' x)) := by
      have h := variance_staged μ (fun _ => τ) (fun s => f' s.1 s.2)
      have h' : (μ.staged (fun _ => τ)).variance (fun s => f' s.1 s.2) = ν.variance f := by
        change (μ.staged (fun _ => τ)).mean (fun s => f' s.1 s.2 ^ 2) -
          (μ.staged (fun _ => τ)).mean (fun s => f' s.1 s.2) ^ 2 = _
        rw [staged_mean, staged_mean]
        change μ.mean (fun x => τ.mean (fun z => f (Fin.cons x z) ^ 2)) -
          μ.mean (fun x => τ.mean (fun z => f (Fin.cons x z))) ^ 2 = _
        rw [← mean_split_first μ (fun w => f w ^ 2), ← mean_split_first μ f]
        rfl
      rw [← h']
      exact h
    have hrest : μ.mean (fun x => τ.variance (f' x)) ≤
        ∑ j : Fin n, ν.mean (fun z => (f z - g j.succ z) ^ 2) := by
      refine (μ.mean_mono htail).trans_eq ?_
      rw [μ.mean_sum]
      exact Finset.sum_congr rfl (fun j _ => (mean_split_first μ (fun z => (f z - g j.succ z) ^ 2)).symm)
    have hfirst : μ.variance (fun x => τ.mean (f' x)) ≤
        ν.mean (fun z => (f z - g 0 z) ^ 2) := by
      classical
      have hΩ : Nonempty Ω := by
        by_contra! h
        let _ : IsEmpty Ω := h
        simpa using μ.total
      let x₀ := Classical.choice hΩ
      let G₀ := fun z : Fin n → Ω => g 0 (Fin.cons x₀ z)
      have h₀ (x : Ω) (z : Fin n → Ω) : g 0 (Fin.cons x z) = G₀ z := by
        apply hskip
        intro j hj
        cases j using Fin.cases with
        | zero => contradiction
        | succ j => rfl
      refine (variance_le_sq_distance μ (fun x => τ.mean (f' x)) (τ.mean G₀)).trans ?_
      change _ ≤ (product (fun _ : Fin (n + 1) => μ)).mean _
      rw [mean_split_first]
      apply μ.mean_mono
      intro x
      rw [← τ.mean_sub]
      refine (τ.sq_mean_le_mean_sq _).trans_eq ?_
      simp only [f', h₀]
      rfl
    rw [hvar, Fin.sum_univ_succ]
    exact (add_le_add hrest hfirst).trans_eq (add_comm _ _)
theorem event_density_outside_le (μ : FiniteLaw Ω) (Y : Ω → ℝ)
    (hY : ∀ z, 0 ≤ Y z) (hm : μ.mean Y = 1) :
    μ.event (fun z => Y z < 1 / 2 ∨ 2 < Y z) ≤
      32 * μ.variance (fun z => Real.sqrt (Y z)) := by
  let f := fun z => Real.sqrt (Y z)
  have hf : (fun z => f z ^ 2) = Y := funext fun z => Real.sq_sqrt (hY z)
  have h0 : 0 ≤ μ.mean f := μ.mean_nonneg fun _ => Real.sqrt_nonneg _
  have hs := μ.sq_mean_le_mean_sq f
  rw [hf, hm] at hs
  have h1 : μ.mean f ≤ 1 := by
    by_contra! h
    nlinarith only [hs, mul_pos (sub_pos.mpr h) (by linarith : 0 < μ.mean f + 1)]
  have hdev : μ.mean (fun z => (f z - 1) ^ 2) ≤ 2 * μ.variance f := by
    have heq : (fun z => (f z - 1) ^ 2) = fun z => (f z ^ 2 + (-2 : ℝ) * f z) + 1 := by
      funext z
      ring
    rw [heq, μ.mean_add, μ.mean_add, μ.mean_mul_const, μ.mean_const, variance, hf, hm]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) h0]
  have htail (z : Ω) (h : Y z < 1 / 2 ∨ 2 < Y z) : 1 / 16 ≤ (f z - 1) ^ 2 := by
    have hz := congrFun hf z
    have hf₀ : 0 ≤ f z := Real.sqrt_nonneg _
    rcases h with h | h
    · have hf' := Real.sqrt_le_sqrt (show Y z ≤ (3 / 4 : ℝ) ^ 2 by linarith)
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)] at hf'
      nlinarith only [mul_nonneg (show 0 ≤ 3 / 4 - f z from sub_nonneg.mpr hf')
        (show 0 ≤ 5 / 4 - f z by linarith)]
    · have hf' := Real.sqrt_le_sqrt (show (5 / 4 : ℝ) ^ 2 ≤ Y z by linarith)
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)] at hf'
      nlinarith only [mul_nonneg (show 0 ≤ f z - 5 / 4 from sub_nonneg.mpr hf')
        (show 0 ≤ f z - 3 / 4 by linarith)]
  exact (μ.event_mono htail).trans ((μ.event_ge_le (fun z => sq_nonneg (f z - 1))
    (by norm_num : (0 : ℝ) < 1 / 16)).trans (by linarith only [hdev]))
theorem event_bad_intersection_group_le (μ : FiniteLaw Ω) (q : ℕ)
    (Y : (Fin q → Ω) → ℝ) (Yomit : Fin q → (Fin q → Ω) → ℝ)
    (hskip : ∀ i x y, (∀ j, j ≠ i → x j = y j) → Yomit i x = Yomit i y)
    (hY : ∀ z, 0 ≤ Y z) (hm : (product (fun _ : Fin q => μ)).mean Y = 1)
    (badSample : Ω → Prop) {δ ε : ℝ} (hbad : μ.event badSample ≤ δ)
    (herr : ∀ i, (product (fun _ : Fin q => μ)).mean (fun z =>
      (Real.sqrt (Y z) - Real.sqrt (Yomit i z)) ^ 2) ≤ ε) :
    (product (fun _ : Fin q => μ)).event (fun z => Y z < 1 / 2 ∨ 2 < Y z ∨
      ∃ i, badSample (z i)) ≤ (q : ℝ) * (32 * ε + δ) := by
  classical
  let ν := product (fun _ : Fin q => μ)
  let badY := fun z => Y z < 1 / 2 ∨ 2 < Y z
  let badZ := fun z : Fin q → Ω => ∃ i, badSample (z i)
  have hvar : ν.variance (fun z => Real.sqrt (Y z)) ≤ (q : ℝ) * ε := by
    have h := variance_product_le μ q (fun z => Real.sqrt (Y z)) (fun i z => Real.sqrt (Yomit i z))
      (fun i x y hxy => congrArg Real.sqrt (hskip i x y hxy))
    refine h.trans ((Finset.sum_le_sum fun i _ => herr i).trans_eq ?_)
    simp
  have hYprob : ν.event badY ≤ 32 * ((q : ℝ) * ε) :=
    (event_density_outside_le ν Y hY hm).trans (mul_le_mul_of_nonneg_left hvar (by norm_num))
  have hZprob : ν.event badZ ≤ (q : ℝ) * δ := by
    refine (ν.event_exists_le_sum (fun i z => badSample (z i))).trans ?_
    have hZ (i : Fin q) : ν.event (fun z => badSample (z i)) ≤ δ :=
      (event_coordinate (fun _ : Fin q => μ) i badSample).trans_le hbad
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hZ i)
  refine (ν.event_mono (fun z hz => ?_)).trans ((ν.event_union_le badY badZ).trans ?_)
  · exact hz.elim (fun h => Or.inl (Or.inl h)) (fun h => h.elim (fun h' => Or.inl (Or.inr h')) Or.inr)
  · nlinarith only [hYprob, hZprob]
end LocallyRamsey.FiniteLaw
end

-- LocallyRamsey.Lower.RepeatedPositions
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω : Type*} [DecidableEq V] [Fintype Ω]
theorem biasedLaw_prob_mul_weight (W : Finset V) (hW : W.Nonempty)
    (μ : FiniteLaw Ω) (contains : Ω → V → Prop) [∀ ω, DecidablePred (contains ω)]
    {p : ℝ} (hp : 0 < p) (hprob : ∀ x ∈ W, μ.event (fun ω => contains ω x) = p)
    {x : V} (hx : x ∈ W) (ω : Ω) :
    (biasedLaw W hW μ contains p hp hprob).prob ω * sampleWeight W contains ω x =
      μ.prob ω * (if contains ω x then 1 else 0) / p := by
  simp only [biasedLaw, sampleWeight]
  by_cases h : contains ω x
  · simp only [h, ite_true, mul_one]
    field_simp [(sampleDensity_pos hx h).ne', hp.ne']
  · simp [h]
theorem at_vertex_retention (W : Finset V) (hW : W.Nonempty)
    (μ : FiniteLaw Ω) (contains : Ω → V → Prop) [∀ ω, DecidablePred (contains ω)]
    {p : ℝ} (hp : 0 < p) (hprob : ∀ x ∈ W, μ.event (fun ω => contains ω x) = p)
    {x : V} (hx : x ∈ W) (keep : Ω → Prop) [DecidablePred keep] (hkeep : ∀ ω, keep ω → contains ω x) :
    (biasedLaw W hW μ contains p hp hprob).mean
        (fun ω => sampleWeight W contains ω x * (if keep ω then 1 else 0)) =
      μ.event keep / p := by
  classical
  rw [← μ.mean_indicator keep, FiniteLaw.mean, FiniteLaw.mean, Finset.sum_div]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [← mul_assoc, biasedLaw_prob_mul_weight W hW μ contains hp hprob hx]
  by_cases h : keep ω
  · simp [h, hkeep ω h]
  · simp [h]
theorem mean_weighted_product (μ : FiniteLaw Ω) (L : Ω → ℝ)
    (hL : ∀ ω, 0 ≤ L ω) (hmean : μ.mean L = 1) {q : ℕ}
    (f : (Fin q → Ω) → ℝ) :
    (FiniteLaw.product (fun _ : Fin q => μ)).mean
        (fun ω => (∏ i, L (ω i)) * f ω) =
      (FiniteLaw.product (fun _ : Fin q => μ.withDensity L hL hmean)).mean f := by
  simp only [FiniteLaw.mean, FiniteLaw.product, FiniteLaw.withDensity,
    Finset.prod_mul_distrib, mul_assoc]
theorem mean_weight_too_few_retained_le (μ : FiniteLaw Ω) {q : ℕ}
    (B E : Finset V) (hE : E ⊆ B) (L : Ω → V → ℝ)
    (hL : ∀ s x, 0 ≤ L s x) (hmean : ∀ x ∈ B, μ.mean (fun s => L s x) = 1)
    (F : Ω → Finset V) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsurvive : ∀ x ∈ B, x ∉ E →
      γ / 2 ≤ μ.mean (fun s => L s x * (if x ∈ F s then 1 else 0))) :
    (FiniteLaw.product (fun _ : Fin q => μ)).mean (fun ω =>
      (∑ x ∈ B, (∏ i, L (ω i) x) *
        (if ((Finset.univ.filter (fun i => x ∈ F (ω i))).card : ℝ) < γ * q / 4
         then 1 else 0)) / B.card) ≤
      ((E.card : ℝ) / B.card) + Real.exp (-(γ * q) / 16) := by
  classical
  let τ := FiniteLaw.product (fun _ : Fin q => μ)
  let bad (x : V) (ω : Fin q → Ω) :=
    ((Finset.univ.filter (fun i => x ∈ F (ω i))).card : ℝ) < γ * q / 4
  have hper (x : V) (hx : x ∈ B) : τ.mean (fun ω =>
      (∏ i, L (ω i) x) * (if bad x ω then 1 else 0)) ≤
      if x ∈ E then 1 else Real.exp (-(γ * q) / 16) := by
    let P := μ.withDensity (fun s => L s x) (fun s => hL s x) (hmean x hx)
    let ν := FiniteLaw.product (fun _ : Fin q => P)
    let X : Fin q → Ω → ℝ := fun _ s => if x ∈ F s then 1 else 0
    rw [mean_weighted_product μ _ (fun s => hL s x) (hmean x hx)]
    change ν.mean (fun ω => if bad x ω then 1 else 0) ≤ _
    rw [ν.mean_indicator]
    by_cases he : x ∈ E
    · rw [ite_eq_left he]
      rw [← ν.mean_indicator]
      have hle := ν.mean_mono (X := fun ω => if bad x ω then 1 else 0)
        (Y := fun _ => 1) (fun ω => by split <;> norm_num)
      exact hle.trans_eq (ν.mean_const 1)
    · rw [ite_eq_right he]
      have hm0 : γ * q / 2 ≤ ∑ i, P.mean (X i) := by
        simp only [X, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change γ * q / 2 ≤ q * P.mean (fun s => if x ∈ F s then 1 else 0)
        have hv : γ / 2 ≤ P.mean (fun s => if x ∈ F s then 1 else 0) := by
          simpa only [P, FiniteLaw.withDensity, FiniteLaw.mean, mul_assoc] using hsurvive x hx he
        linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg q)]
      have hb (ω : Fin q → Ω) : bad x ω →
          ∑ i, X i (ω i) ≤ (∑ i, P.mean (X i)) / 2 := by
        intro h
        have hcard : (∑ i, X i (ω i)) =
            ((Finset.univ.filter (fun i => x ∈ F (ω i))).card : ℝ) := by
          simp [X]
        rw [hcard]
        change ((Finset.univ.filter (fun i => x ∈ F (ω i))).card : ℝ) < γ * q / 4 at h
        linarith only [h, hm0]
      refine (ν.event_mono hb).trans ((FiniteLaw.prob_sum_le_half_mean (fun _ => P) X
        (fun i s => by dsimp [X]; split <;> norm_num)).trans ?_)
      exact Real.exp_le_exp.mpr (by linarith only [hm0])
  have hsum : (∑ x ∈ B, τ.mean (fun ω => (∏ i, L (ω i) x) *
      (if bad x ω then 1 else 0))) ≤ (E.card : ℝ) + B.card * Real.exp (-(γ * q) / 16) := by
    refine (Finset.sum_le_sum (fun x hx => hper x hx)).trans ?_
    have hpt (x : V) : (if x ∈ E then 1 else Real.exp (-(γ * q) / 16)) ≤
        (if x ∈ E then 1 else (0 : ℝ)) + Real.exp (-(γ * q) / 16) := by
      by_cases h : x ∈ E <;> simp [h, (Real.exp_pos _).le]
    refine (Finset.sum_le_sum (fun x _ => hpt x)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE]
    simp
  change τ.mean (fun ω => (∑ x ∈ B, (∏ i, L (ω i) x) *
    (if bad x ω then 1 else 0)) / B.card) ≤ _
  simp_rw [div_eq_inv_mul]
  rw [τ.mean_mul_const, τ.mean_sum]
  by_cases hB : B.card = 0
  · simp [hB, (Real.exp_pos _).le]
  · have hBr : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hBr, one_mul]
    simp only [div_eq_inv_mul]
end LocallyRamsey
end

-- LocallyRamsey.Lower.IntersectionDensity
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω : Type*} [DecidableEq V] [Fintype Ω]
noncomputable def intersectionDensity (L : Ω → V → ℝ)
    (B : Finset V) {q : ℕ} (ω : Fin q → Ω) : ℝ :=
  (∑ x ∈ B, ∏ i, L (ω i) x) / B.card
omit [DecidableEq V] [Fintype Ω] in
theorem intersectionDensity_nonneg (L : Ω → V → ℝ) (hL : ∀ s x, 0 ≤ L s x)
    (B : Finset V) {q : ℕ} (ω : Fin q → Ω) :
    0 ≤ intersectionDensity L B ω :=
  div_nonneg (Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun i _ => hL (ω i) x)
    (Nat.cast_nonneg _)
omit [DecidableEq V] in
theorem mean_intersectionDensity (μ : FiniteLaw Ω) (L : Ω → V → ℝ)
    (B : Finset V) (hB : B.Nonempty) (hL : ∀ x ∈ B, μ.mean (fun ω => L ω x) = 1) (q : ℕ) :
    (FiniteLaw.product (fun _ : Fin q => μ)).mean (intersectionDensity L B) = 1 := by
  let ν := FiniteLaw.product (fun _ : Fin q => μ)
  have hB0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
  change ν.mean (fun ω => (∑ x ∈ B, ∏ i, L (ω i) x) / B.card) = 1
  simp only [div_eq_inv_mul]
  rw [ν.mean_mul_const, ν.mean_sum]
  have hp (x : V) (hx : x ∈ B) : ν.mean (fun ω => ∏ i, L (ω i) x) = 1 := by
    rw [FiniteLaw.mean_product (fun _ => μ) (fun _ ω => L ω x)]
    simp [hL x hx]
  simp only [Finset.sum_congr rfl hp, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hB0]
theorem intersectionDensity_prob (μ : FiniteLaw Ω) (L : Ω → V → ℝ)
    (hL0 : ∀ s x, 0 ≤ L s x) (W B : Finset V) (hB : B.Nonempty) (hBW : B ⊆ W)
    (hL1 : ∀ x ∈ W, μ.mean (fun s => L s x) = 1)
    (q : ℕ) (ω : Fin q → Ω) :
    let R (x : V) := if hx : x ∈ W then
      FiniteLaw.product (fun _ : Fin q => μ.withDensity (fun s => L s x) (fun s => hL0 s x) (hL1 x hx))
      else FiniteLaw.product (fun _ : Fin q => μ)
    (vertexMixture R B hB).prob ω =
      (FiniteLaw.product (fun _ : Fin q => μ)).prob ω * intersectionDensity L B ω := by
  classical
  intro R
  change (∑ x ∈ B, (R x).prob ω) / B.card = _
  rw [intersectionDensity, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [R, dite_eq_left (hBW hx), FiniteLaw.product, FiniteLaw.withDensity, Finset.prod_mul_distrib]
theorem intersectionDensity_cons_of_constant (L : Ω → V → ℝ)
    (B F : Finset V) (hFB : F ⊆ B) (s : Ω) {c : ℝ}
    (hrow : ∀ x ∈ B, L s x = if x ∈ F then c else 0) {q : ℕ} (ω : Fin q → Ω) :
    intersectionDensity L B (Fin.cons (α := fun _ => Ω) s ω) =
      (F.card * c / B.card) * intersectionDensity L F ω := by
  classical
  rw [intersectionDensity, intersectionDensity]
  have heq (x : V) (hx : x ∈ B) : (∏ i : Fin (q + 1), L ((Fin.cons (α := fun _ => Ω) s ω) i) x) =
      if x ∈ F then c * ∏ i, L (ω i) x else 0 := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hrow x hx, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl heq, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hFB, ← Finset.mul_sum]
  by_cases hF : F.Nonempty
  · have hc : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_ne_zero
    by_cases hB : (B.card : ℝ) = 0
    · simp [hB]
    · field_simp
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [he]
end LocallyRamsey
end

-- LocallyRamsey.Lower.SaturatingMixture
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V R : Type*} [DecidableEq V] [Fintype R] [DecidableEq R]
def mixtureWeight (f : R → V → ℝ) (a : R → ℝ) (x : V) : ℝ :=
  ∑ r, a r * f r x
theorem exists_saturating_coefficient (A : Finset V) (w f : V → ℝ) {t : ℝ}
    (hw : ∀ x ∈ A, w x < t) (hf : ∀ x ∈ A, 0 ≤ f x)
    (hsum : 0 < mass f A) :
    ∃ c : ℝ, 0 < c ∧ (∀ x ∈ A, w x + c * f x ≤ t) ∧
      ∃ x ∈ A, w x + c * f x = t := by
  classical
  let D := A.filter (fun x => 0 < f x)
  have hD : D.Nonempty := by
    by_contra h
    have hzero (x : V) (hx : x ∈ A) : f x = 0 :=
      le_antisymm (le_of_not_gt fun hp => h ⟨x, Finset.mem_filter.mpr ⟨hx, hp⟩⟩) (hf x hx)
    have hz : mass f A = 0 := by
      rw [mass, Finset.sum_congr rfl hzero]
      simp
    linarith only [hsum, hz]
  let ratio (x : V) := (t - w x) / f x
  let E := D.image ratio
  let c := E.min' (hD.image ratio)
  have hc : c ∈ E := E.min'_mem _
  obtain ⟨x, hx, hxval⟩ := Finset.mem_image.mp hc
  obtain ⟨hxA, hxf⟩ := Finset.mem_filter.mp hx
  refine ⟨c, hxval ▸ div_pos (sub_pos.mpr (hw x hxA)) hxf, ?_, ⟨x, hxA, ?_⟩⟩
  · intro y hyA
    by_cases hy : 0 < f y
    · have hmin : c ≤ ratio y := E.min'_le _ (Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨hyA, hy⟩, rfl⟩)
      have hm := (le_div_iff₀ hy).mp hmin
      linarith only [hm]
    · have hzero : f y = 0 := le_antisymm (le_of_not_gt hy) (hf y hyA)
      simpa [hzero] using (hw y hyA).le
  · have hEq := (div_eq_iff hxf.ne').mp hxval
    linarith only [hEq]
theorem saturate_stage (B : Finset V) (f : R → V → ℝ)
    (hf : ∀ r x, 0 ≤ f r x) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (cutoff : ℕ)
    (available : ∀ A : Finset V, A ⊆ B → cutoff < A.card →
      ∃ r, (∀ x ∈ B, x ∉ A → f r x = 0) ∧ d * A.card ≤ mass (f r) A)
    (a : R → ℝ) (ha : ∀ r, 0 ≤ a r) (hacap : ∀ x ∈ B, mixtureWeight f a x ≤ t) :
    ∃ a' : R → ℝ, (∀ r, a r ≤ a' r) ∧ (∀ x ∈ B, mixtureWeight f a' x ≤ t) ∧
      (∑ r, a' r) ≤ (∑ r, a r) + 2 * t / d ∧
      (B.filter (fun x => mixtureWeight f a' x < t)).card ≤
        max cutoff ((B.filter (fun x => mixtureWeight f a x < t)).card / 2) := by
  classical
  let active (p : R → ℝ) := B.filter (fun x => mixtureWeight f p x < t)
  let A₀ := active a
  let k := A₀.card
  let stop := max cutoff (k / 2)
  let rate := d * (k : ℝ) / 2
  have hmono {a₁ a₂ : R → ℝ} (h : ∀ r, a₁ r ≤ a₂ r) (x : V) :
      mixtureWeight f a₁ x ≤ mixtureWeight f a₂ x := by
    exact Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (h r) (hf r x))
  have hactive {a₁ a₂ : R → ℝ} (h : ∀ r, a₁ r ≤ a₂ r) : active a₂ ⊆ active a₁ := by
    intro x hx
    obtain ⟨hxB, hlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxB, (hmono h x).trans_lt hlt⟩
  have hrec (m : ℕ) (a₁ : R → ℝ) (hm : (active a₁).card = m)
      (hmon : ∀ r, a r ≤ a₁ r) (hcap : ∀ x ∈ B, mixtureWeight f a₁ x ≤ t) :
      ∃ a₂ : R → ℝ, (∀ r, a₁ r ≤ a₂ r) ∧ (∀ x ∈ B, mixtureWeight f a₂ x ≤ t) ∧
        (active a₂).card ≤ stop ∧
        rate * ((∑ r, a₂ r) - ∑ r, a₁ r) ≤
          mass (mixtureWeight f a₂) A₀ - mass (mixtureWeight f a₁) A₀ := by
    induction m using Nat.strong_induction_on generalizing a₁ with
    | ind m ih =>
      by_cases hmStop : (active a₁).card ≤ stop
      · exact ⟨a₁, fun _ => le_rfl, hcap, hmStop, by simp⟩
      · let A := active a₁
        have hAB : A ⊆ B := Finset.filter_subset _ _
        have hA0 : A ⊆ A₀ := hactive hmon
        have hcut : cutoff < A.card := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hmStop)
        have hhalf : (k : ℝ) / 2 ≤ A.card := by
          have hh : k ≤ 2 * A.card := by
            have hh := lt_of_le_of_lt (le_max_right cutoff (k / 2)) (lt_of_not_ge hmStop)
            change k / 2 < A.card at hh
            omega
          have hh' : (k : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hh
          linarith only [hh']
        obtain ⟨r, hsupport, hmean⟩ := available A hAB hcut
        have hsum : 0 < mass (f r) A := (mul_pos hd (by
          exact_mod_cast (Nat.zero_le cutoff).trans_lt hcut)).trans_le hmean
        obtain ⟨c, hc, hle, x, hx, hxeq⟩ := exists_saturating_coefficient A (mixtureWeight f a₁)
          (f r) (fun y hy => (Finset.mem_filter.mp hy).2) (fun y _ => hf r y) hsum
        let next (u : R) := a₁ u + if u = r then c else 0
        have hnext_mono (u : R) : a₁ u ≤ next u := by
          dsimp [next]
          split <;> linarith
        have hnext_w (y : V) : mixtureWeight f next y = mixtureWeight f a₁ y + c * f r y := by
          simp only [mixtureWeight, next, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hnext_sum : (∑ u, next u) = (∑ u, a₁ u) + c := by simp [next, Finset.sum_add_distrib]
        have hnext_cap (y : V) (hy : y ∈ B) : mixtureWeight f next y ≤ t := by
          rw [hnext_w]
          by_cases hyA : y ∈ A
          · exact hle y hyA
          · rw [hsupport y hy hyA, mul_zero, add_zero]
            exact hcap y hy
        have hnext_lt : (active next).card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hactive hnext_mono, fun he => ?_⟩
          have hb : x ∈ active next := he ▸ hx
          have hlt := (Finset.mem_filter.mp hb).2
          rw [hnext_w, hxeq] at hlt
          exact (lt_irrefl t) hlt
        obtain ⟨a₂, ha₂, ha₂cap, ha₂stop, ha₂budget⟩ :=
          ih _ hnext_lt next rfl (fun u => (hmon u).trans (hnext_mono u)) hnext_cap
        refine ⟨a₂, fun u => (hnext_mono u).trans (ha₂ u), ha₂cap, ha₂stop, ?_⟩
        have hstep : rate * c ≤ mass (mixtureWeight f next) A₀ - mass (mixtureWeight f a₁) A₀ := by
          have hEq : mass (mixtureWeight f next) A₀ =
              mass (mixtureWeight f a₁) A₀ + c * mass (f r) A₀ := by
            simp only [mass, hnext_w, Finset.sum_add_distrib, Finset.mul_sum]
          rw [hEq, add_sub_cancel_left]
          refine mul_le_mul_of_nonneg_right ?_ hc.le
            |>.trans_eq (mul_comm _ _)
          change d * ↑k / 2 ≤ _
          have hp := mul_le_mul_of_nonneg_left hhalf hd.le
          exact (show d * ↑k / 2 ≤ d * ↑A.card by linarith only [hp]).trans
            (hmean.trans (mass_mono (hf r) hA0))
        rw [hnext_sum] at ha₂budget
        nlinarith only [hstep, ha₂budget]
  by_cases hk : k = 0
  · refine ⟨a, fun _ => le_rfl, hacap, ?_, ?_⟩
    · linarith only [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht) hd.le]
    · change k ≤ stop
      omega
  obtain ⟨a', ha'ge, ha'cap, ha'stop, ha'cost⟩ := hrec _ a rfl (fun _ => le_rfl) hacap
  refine ⟨a', ha'ge, ha'cap, ?_, ha'stop⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk)
  have hup : mass (mixtureWeight f a') A₀ ≤ k * t := by
    refine (Finset.sum_le_sum (s := A₀) (fun x hx => ha'cap x (Finset.mem_filter.mp hx).1)).trans_eq ?_
    simp [k]
  have hlo : 0 ≤ mass (mixtureWeight f a) A₀ :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun r _ => mul_nonneg (ha r) (hf r x)))
  have hd' : d * k / 2 > 0 := by positivity
  have hProd := ha'cost.trans (sub_le_self _ hlo) |>.trans hup
  have hdiv : ((∑ r, a' r) - ∑ r, a r) ≤ (k * t) / (d * k / 2) :=
    (le_div_iff₀ hd').mpr (by rw [mul_comm]; exact hProd)
  have hcancel : (k * t) / (d * k / 2) = 2 * t / d := by field_simp
  linarith only [hdiv, hcancel]
theorem exists_capped_mixture (B : Finset V) (f : R → V → ℝ)
    (hf : ∀ r x, 0 ≤ f r x) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (cutoff stages : ℕ)
    (available : ∀ A : Finset V, A ⊆ B → cutoff < A.card →
      ∃ r, (∀ x ∈ B, x ∉ A → f r x = 0) ∧ d * A.card ≤ mass (f r) A)
    (hcut : B.card / 2 ^ stages ≤ cutoff) (hcost : stages * (2 * t / d) ≤ 1) :
    ∃ a : R → ℝ, (∀ r, 0 ≤ a r) ∧ (∑ r, a r) ≤ 1 ∧
      (∀ x ∈ B, mixtureWeight f a x ≤ t) ∧
      (B.filter (fun x => mixtureWeight f a x < t)).card ≤ cutoff := by
  classical
  have stage (k : ℕ) : ∃ a : R → ℝ, (∀ r, 0 ≤ a r) ∧
      (∀ x ∈ B, mixtureWeight f a x ≤ t) ∧
      (∑ r, a r) ≤ k * (2 * t / d) ∧
      (B.filter (fun x => mixtureWeight f a x < t)).card ≤ max cutoff (B.card / 2 ^ k) := by
    induction k with
    | zero =>
      refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => ?_, ?_, ?_⟩
      · simpa [mixtureWeight] using ht
      · simp
      · exact (Finset.card_filter_le _ _).trans (by simp)
    | succ k ih =>
      obtain ⟨a, ha, hacap, haCost, haSize⟩ := ih
      obtain ⟨a', ha'ge, ha'cap, ha'cost, ha'stop⟩ :=
        saturate_stage B f hf ht hd cutoff available a ha hacap
      refine ⟨a', fun r => (ha r).trans (ha'ge r), ha'cap, ?_, ?_⟩
      · have hh := ha'cost.trans (add_le_add_left haCost _)
        push_cast
        linarith only [hh]
      · have hdiv := Nat.div_le_div_right (c := 2) haSize
        refine ha'stop.trans ((max_le_max_left _ hdiv).trans ?_)
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        by_cases h : cutoff ≤ B.card / 2 ^ k
        · rw [max_eq_right h]
        · rw [max_eq_left (le_of_not_ge h)]
          exact max_le (le_max_left _ _) ((Nat.div_le_self _ _).trans (le_max_left _ _))
  obtain ⟨a, ha, hcap, hsum, hactive⟩ := stage stages
  exact ⟨a, ha, hsum.trans hcost, hcap, hactive.trans (max_le le_rfl hcut)⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.RetentionRule
noncomputable section
open scoped BigOperators
namespace LocallyRamsey.FiniteLaw
variable {I Ω : Type*} [Fintype I] [Fintype Ω]
def mix (σ : FiniteLaw I) (ν : I → FiniteLaw Ω) : FiniteLaw Ω where
  prob s := ∑ i, σ.prob i * (ν i).prob s
  nonneg s := Finset.sum_nonneg fun i _ => mul_nonneg (σ.nonneg i) ((ν i).nonneg s)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun i => (ν i).total, mul_one, σ.total]
theorem mix_mean (σ : FiniteLaw I) (ν : I → FiniteLaw Ω) (X : Ω → ℝ) :
    (σ.mix ν).mean X = σ.mean (fun i => (ν i).mean X) := by
  simp only [mix, mean, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
theorem mix_event (σ : FiniteLaw I) (ν : I → FiniteLaw Ω) (P : Ω → Prop) :
    (σ.mix ν).event P = σ.mean (fun i => (ν i).event P) := by
  classical
  simp_rw [← mean_indicator]
  exact mix_mean σ ν _
def single [DecidableEq Ω] (x : Ω) : FiniteLaw Ω where
  prob y := if x = y then 1 else 0
  nonneg y := by split <;> norm_num
  total := by simp
theorem single_mean [DecidableEq Ω] (x : Ω) (X : Ω → ℝ) :
    (single x).mean X = X x := by
  simp [single, mean, ite_mul]
theorem single_event [DecidableEq Ω] (x : Ω) (P : Ω → Prop) [DecidablePred P] :
    (single x).event P = if P x then 1 else 0 := by
  rw [← mean_indicator, single_mean]
end LocallyRamsey.FiniteLaw
namespace LocallyRamsey
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
theorem exists_capped_retention (μ : FiniteLaw Ω) (B : Finset V)
    (valid : Ω → Finset V → Prop) (hEmpty : ∀ ω, valid ω ∅)
    {t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d) (cutoff stages : ℕ)
    (hcut : B.card / 2 ^ stages ≤ cutoff) (hcost : stages * (2 * t / d) ≤ 1)
    (available : ∀ A : Finset V, A ⊆ B → cutoff < A.card →
      ∃ ν : Ω → FiniteLaw (Finset V),
        (∀ ω F, 0 < (ν ω).prob F → F ⊆ A ∧ valid ω F) ∧
        d * A.card ≤ (μ.staged ν).mean (fun p => (p.2.card : ℝ))) :
    ∃ ν : Ω → FiniteLaw (Finset V),
      (∀ ω F, 0 < (ν ω).prob F → F ⊆ B ∧ valid ω F) ∧
      (∀ x ∈ B, (μ.staged ν).event (fun p => x ∈ p.2) ≤ t) ∧
      (B.filter (fun x => (μ.staged ν).event (fun p => x ∈ p.2) < t)).card ≤ cutoff := by
  classical
  let ok (A : Finset V) := A ⊆ B ∧ cutoff < A.card
  let ν (A : Finset V) : Ω → FiniteLaw (Finset V) :=
    if h : ok A then Classical.choose (available A h.1 h.2) else fun _ => FiniteLaw.single ∅
  have hs (A : Finset V) (h : ok A) :
      (∀ ω F, 0 < (ν A ω).prob F → F ⊆ A ∧ valid ω F) ∧
        d * A.card ≤ (μ.staged (ν A)).mean (fun p => (p.2.card : ℝ)) := by
    simpa only [ν, dite_eq_left h] using Classical.choose_spec (available A h.1 h.2)
  let f (A : Finset V) (x : V) := (μ.staged (ν A)).event (fun p => x ∈ p.2)
  have hf0 (A : Finset V) (x : V) : 0 ≤ f A x := FiniteLaw.event_nonneg _ _
  have havail (A : Finset V) (hAB : A ⊆ B) (hA : cutoff < A.card) :
      ∃ r, (∀ x ∈ B, x ∉ A → f r x = 0) ∧ d * A.card ≤ mass (f r) A := by
    have hs' := hs A ⟨hAB, hA⟩
    refine ⟨A, ?_, hs'.2.trans_eq ?_⟩
    · intro x _ hx
      dsimp [f]
      rw [← FiniteLaw.mean_indicator, FiniteLaw.mean]
      apply Finset.sum_eq_zero
      intro p _
      by_cases hp : (μ.staged (ν A)).prob p = 0
      · simp [hp]
      · have hνp : 0 < (ν A p.1).prob p.2 := by
          by_contra! h
          exact hp (by simp only [FiniteLaw.staged, le_antisymm h ((ν A p.1).nonneg p.2), mul_zero])
        have hxp : x ∉ p.2 := fun h => hx ((hs'.1 p.1 p.2 hνp).1 h)
        simp [hxp]
    · have hsum : mass (f A) A = (μ.staged (ν A)).mean (fun p =>
          (∑ x ∈ A, if x ∈ p.2 then (1 : ℝ) else 0)) := by
        simp only [mass, f, FiniteLaw.mean_sum, FiniteLaw.mean_indicator]
      rw [hsum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : (μ.staged (ν A)).prob p = 0
      · simp [FiniteLaw.mean, hp]
      · have hνp : 0 < (ν A p.1).prob p.2 := by
          by_contra! h
          exact hp (by simp only [FiniteLaw.staged, le_antisymm h ((ν A p.1).nonneg p.2), mul_zero])
        have hsub := (hs'.1 p.1 p.2 hνp).1
        simp [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  obtain ⟨a, ha, hmass, hcap, hactive⟩ :=
    exists_capped_mixture B f hf0 ht hd cutoff stages havail hcut hcost
  let α : FiniteLaw (Option (Finset V)) := {
    prob := fun r => r.elim (1 - ∑ A, a A) a
    nonneg := fun r => by cases r with
      | none => exact sub_nonneg.mpr hmass
      | some A => exact ha A
    total := by simp [Fintype.sum_option] }
  let rules (ω : Ω) (r : Option (Finset V)) :=
    r.elim (FiniteLaw.single ∅) (fun A => ν A ω)
  let final (ω : Ω) := α.mix (rules ω)
  have hevents (x : V) : (μ.staged final).event (fun p => x ∈ p.2) = mixtureWeight f a x := by
    rw [FiniteLaw.staged_event]
    simp_rw [final, FiniteLaw.mix_event]
    have hComm : μ.mean (fun ω => α.mean (fun r => (rules ω r).event (fun F => x ∈ F))) =
        α.mean (fun r => μ.mean (fun ω => (rules ω r).event (fun F => x ∈ F))) := by
      simp only [FiniteLaw.mean, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    rw [hComm, mixtureWeight]
    simp [FiniteLaw.mean, α, rules, Fintype.sum_option, FiniteLaw.single_event, f, FiniteLaw.staged_event]
  refine ⟨final, ?_, fun x hx => (hevents x).trans_le (hcap x hx), ?_⟩
  · intro ω F hF
    have he (r : Option (Finset V)) : 0 < (rules ω r).prob F → F ⊆ B ∧ valid ω F := by
      cases r with
      | none =>
        intro hp
        have hEq : F = ∅ := by
          by_contra h
          have h' := Ne.symm h
          simp [rules, FiniteLaw.single, h'] at hp
        subst F
        exact ⟨Finset.empty_subset _, hEmpty ω⟩
      | some A =>
        by_cases h : ok A
        · intro hp
          obtain ⟨hsub, hv⟩ := (hs A h).1 ω F hp
          exact ⟨hsub.trans h.1, hv⟩
        · intro hp
          have hEq : F = ∅ := by
            by_contra hh
            have hh' := Ne.symm hh
            simp [rules, ν, h, FiniteLaw.single, hh'] at hp
          subst F
          exact ⟨Finset.empty_subset _, hEmpty ω⟩
    by_contra h
    have hz (r : Option (Finset V)) : (rules ω r).prob F = 0 :=
      le_antisymm (le_of_not_gt (fun hp => h (he r hp))) ((rules ω r).nonneg F)
    simp [final, FiniteLaw.mix, hz] at hF
  · simpa only [hevents] using hactive
end LocallyRamsey
end

-- LocallyRamsey.Lower.OverlapAssembly
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V : Type*} [DecidableEq V]
theorem mean_retained_positions_ge {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (q : ℕ) (hq : 0 < q) (w : Ω → V → ℝ) (hw : ∀ z x, 0 ≤ w z x)
    (C : Finset V) (bad : Ω → Finset V) (kept : Ω → Fin q → Finset V)
    {p : ℝ} (hp : 0 ≤ p)
    (hsurvive : ∀ z, ∀ x ∈ C, x ∉ bad z →
      p * (q : ℝ) ≤ ((Finset.univ.filter (fun i => x ∈ kept z i)).card : ℝ)) :
    p * (μ.mean (fun z => mass (w z) C) - μ.mean (fun z => mass (w z) (bad z))) ≤
      μ.mean (fun z => (∑ i, mass (w z) (C ∩ kept z i)) / q) := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpoint (z : Ω) : p * (mass (w z) C - mass (w z) (bad z)) ≤
      (∑ i, mass (w z) (C ∩ kept z i)) / q := by
    have heq : (∑ i, mass (w z) (C ∩ kept z i)) =
        ∑ x ∈ C, ((Finset.univ.filter (fun i => x ∈ kept z i)).card : ℝ) * w z x := by
      have hrow (i : Fin q) : mass (w z) (C ∩ kept z i) =
          ∑ x ∈ C, if x ∈ kept z i then w z x else 0 := by
        rw [mass, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
      simp only [hrow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsum : (p * q) * mass (w z) (C \ bad z) ≤
        ∑ x ∈ C, ((Finset.univ.filter (fun i => x ∈ kept z i)).card : ℝ) * w z x := by
      rw [mass, Finset.mul_sum]
      refine (Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right
        (hsurvive z x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2) (hw z x))).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (hw z x))
    have hsplit : mass (w z) (C \ bad z) + mass (w z) (C ∩ bad z) = mass (w z) C := by
      simp only [mass]
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun x hx hx' =>
         (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hx').2))]
      congr 1
      ext x
      by_cases h : x ∈ bad z <;> simp [h]
    rw [le_div_iff₀ hq', heq]
    have hmono : mass (w z) (C ∩ bad z) ≤ mass (w z) (bad z) :=
      mass_mono (hw z) Finset.inter_subset_right
    have hdiff : mass (w z) C - mass (w z) (bad z) ≤ mass (w z) (C \ bad z) := by
      linarith only [hsplit, hmono]
    exact (show p * (mass (w z) C - mass (w z) (bad z)) * q ≤
      (p * q) * mass (w z) (C \ bad z) by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left hdiff (by positivity)).trans hsum
  have hh := μ.mean_mono hpoint
  rwa [μ.mean_mul_const, μ.mean_sub] at hh
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem mean_overlap_positions_le {I Ω : Type*} [Fintype I] [Fintype Ω]
    (π : FiniteLaw I) (μ : I → FiniteLaw Ω) (w : I → Ω → V → ℝ)
    (B C : Finset V) (hCB : C ⊆ B) (hw : ∀ i z x, 0 ≤ w i z x)
    (hB : ∀ i z, mass (w i z) B ≤ 1)
    {γ δ v D A : ℝ} (ell : I → ℝ) (hell : ∀ i, 0 < ell i)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hδγ : δ ≤ γ) (hv : 0 ≤ v)
    (hD : 0 < D) (hA : 0 ≤ A)
    (hbase : π.mean ell ≤ A * γ)
    (hmarked : ∀ i, (μ i).mean (fun z => mass (w i z) (marked G (w i z) B γ)) ≤ δ ^ 2)
    (hnonadj : ∀ i, (μ i).mean (fun z => ∑ x ∈ C, w i z x *
      mass (w i z) (nonNeighbors G C x)) ≤
      (δ + 4 * v / (D * ell i)) * (μ i).mean (fun z => mass (w i z) C)) :
    π.mean (fun i => ell i * (μ i).mean (fun z => mass (w i z) C)) ≤
      4 * v / D + 3 * A * γ ^ 2 := by
  have hi (i : I) := mean_position_mass_le G (μ i) (w i) B C hCB (hw i) (hB i)
    hγ hδ hv hD (hell i) (hmarked i) (hnonadj i)
  have hm : (γ + 2 * δ) * π.mean ell ≤ 3 * A * γ ^ 2 := by
    calc
      _ ≤ (γ + 2 * δ) * (A * γ) := mul_le_mul_of_nonneg_left hbase (by positivity)
      _ ≤ (3 * γ) * (A * γ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  refine (π.mean_mono hi).trans ?_
  rw [π.mean_add, π.mean_const, π.mean_mul_const]
  linarith only [hm]
end LocallyRamsey
end

-- LocallyRamsey.Lower.CliqueOverlap
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V : Type*} [DecidableEq V]
theorem kept_draw_hit_le {J Ω : Type*} [Fintype J] [Fintype Ω]
    (π : FiniteLaw J) (μ : J → FiniteLaw Ω) (S : J → Ω → Finset V)
    (w : J → V → ℝ) {K : ℝ} (C : Finset V)
    (hmarginal : ∀ j x, x ∈ C → (μ j).event (fun ω => x ∈ S j ω) ≤ K * w j x) :
    (π.staged μ).event (fun p => ¬ Disjoint C (S p.1 p.2)) ≤
      K * π.mean (fun j => mass (w j) C) := by
  classical
  rw [FiniteLaw.staged_event, ← π.mean_mul_const]
  apply π.mean_mono
  intro j
  have hsub : ∀ ω, ¬Disjoint C (S j ω) → ∃ x : ↥C, x.val ∈ S j ω := by
    intro ω h
    obtain ⟨x, hxC, hxS⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨⟨x, hxC⟩, hxS⟩
  refine ((μ j).event_mono hsub).trans (((μ j).event_exists_le_sum (fun (x : ↥C) ω =>
    x.val ∈ S j ω)).trans ?_)
  calc
    _ ≤ ∑ x : ↥C, K * w j x.val := Finset.sum_le_sum (fun x _ => hmarginal j x.val x.property)
    _ = _ := by rw [Finset.sum_coe_sort C (fun x : V => K * w j x), ← Finset.mul_sum, mass]
theorem event_low_mass_description_le {J Ω : Type*} [Fintype J] [Fintype Ω]
    (μ : FiniteLaw Ω) (l : ℕ) (A : J → Finset (Fin l))
    (C : (j : J) → ({i // i ∈ A j} → Ω) → Finset V)
    (w : (j : J) → ({i // i ∈ A j} → Ω) → V → ℝ)
    (valid : (j : J) → ({i // i ∈ A j} → Ω) → Prop)
    (draw : (j : J) → ({i // i ∈ A j} → Ω) → Ω → Finset V)
    {K g target : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hhit : ∀ j e, valid j e →
      μ.event (fun d => ¬ Disjoint (C j e) (draw j e d)) ≤ K * mass (w j e) (C j e)) :
    (FiniteLaw.product (fun _ : Fin l => μ)).event (fun ω =>
      ∃ j, valid j (fun i => ω i.val) ∧
        mass (w j (fun i => ω i.val)) (C j (fun i => ω i.val)) < g ∧
        target ≤ ∑ i : {i // i ∉ A j}, (if ¬Disjoint (C j (fun k => ω k.val))
          (draw j (fun k => ω k.val) (ω i.val)) then (1 : ℝ) else 0)) ≤
      (Fintype.card J : ℝ) * Real.exp ((l : ℝ) * (K * g) - Real.log 2 * target) := by
  classical
  let enabled (j : J) (e : {i // i ∈ A j} → Ω) :=
    valid j e ∧ mass (w j e) (C j e) < g
  let X (j : J) (e : {i // i ∈ A j} → Ω) (_ : {i // i ∉ A j}) (s : Ω) : ℝ :=
    if ¬Disjoint (C j e) (draw j e s) then 1 else 0
  refine (FiniteLaw.product (fun _ : Fin l => μ)).event_mono (fun ω h => ?_) |>.trans
    (FiniteLaw.event_exists_deferred_test_le (fun _ : Fin l => μ) A enabled X
      (fun j e i s => by dsimp [X]; split <;> norm_num) ((l : ℝ) * (K * g)) target ?_)
  · obtain ⟨j, hv, hmass, hcount⟩ := h
    exact ⟨j, ⟨hv, hmass⟩, hcount⟩
  · intro j e hj
    have hterm (i : {i // i ∉ A j}) : μ.mean (X j e i) ≤ K * g := by
      change μ.mean (fun d => if ¬Disjoint (C j e) (draw j e d) then 1 else 0) ≤ _
      rw [μ.mean_indicator]
      exact (hhit j e hj.1).trans (mul_le_mul_of_nonneg_left hj.2.le hK)
    have hcard : (Fintype.card {i // i ∉ A j} : ℝ) ≤ l := by
      exact_mod_cast (Fintype.card_le_of_injective (fun i : {i // i ∉ A j} => i.val)
        Subtype.val_injective).trans_eq (Fintype.card_fin l)
    calc
      _ ≤ ∑ _i : {i // i ∉ A j}, K * g := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (Fintype.card {i // i ∉ A j} : ℝ) * (K * g) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (mul_nonneg hK hg)
theorem exists_recorded_clique_overlap {Ω : Type*} [Fintype Ω] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (μ : FiniteLaw Ω) (q : ℕ) (hq : 0 < q)
    (B Q : Finset V) (hQB : Q ⊆ B) (hQ : G.IsClique (Q : Set V))
    (w : Ω → V → ℝ) (hw : ∀ ω x, 0 ≤ w ω x)
    (weightCap γ g η D : ℝ) (hη : 0 < η) (hD : 1 < D) (hγ : 0 ≤ γ)
    (hγg : 9 * γ ≤ g) (hηg : η * weightCap ≤ g)
    (hB : μ.mean (fun ω => mass (w ω) B) ≤ weightCap)
    (bad : Ω → Finset V) (retained : Ω → Fin q → Finset V)
    (hbad : μ.mean (fun ω => mass (w ω) (bad ω)) ≤ γ)
    (hpositions : ∀ ω x, x ∈ B → x ∉ bad ω →
      γ / 8 * (q : ℝ) ≤ ((Finset.univ.filter (fun i => x ∈ retained ω i)).card : ℝ))
    (hrecord_mass : ∀ R : Finset V, R ⊆ Q →
      R.card ≤ ⌈D * Real.log (1 + 1 / η)⌉₊ →
      let vtx := fun x => μ.mean (fun ω => w ω x)
      let C := R ∪ recordRemainder Gᶜ (chooseHeavy Gᶜ vtx (η * weightCap) D) R B.card B
      Q ⊆ C → C ⊆ B → g ≤ mass vtx C) :
    ∃ C : Finset V, Q ⊆ C ∧ C ⊆ B ∧
      let v := μ.mean (fun ω => mass (w ω) C)
      g ≤ v ∧
      (∀ x ∈ C, μ.mean (fun ω => mass (w ω) (nonNeighbors G C x)) ≤ 2 * v / D) ∧
      γ * v / 9 ≤ μ.mean (fun ω => (∑ i, mass (w ω) (C ∩ retained ω i)) / q) := by
  classical
  let t (x : V) := μ.mean (fun ω => w ω x)
  have ht (x : V) : 0 ≤ t x := μ.mean_nonneg (fun ω => hw ω x)
  have hmean (U : Finset V) : μ.mean (fun ω => mass (w ω) U) = mass t U := by
    simp only [mass, μ.mean_sum, t]
  obtain ⟨R, hRQ, hRcard, hcontain, hsub, hdeg⟩ :=
    weighted_recording Gᶜ t ht B Q hQB (by simpa using hQ)
      D η weightCap hD hη (by simpa only [hmean B] using hB)
  let C := R ∪ recordRemainder Gᶜ (chooseHeavy Gᶜ t (η * weightCap) D) R B.card B
  let v := mass t C
  have hv : g ≤ v := hrecord_mass R hRQ hRcard hcontain hsub
  refine ⟨C, hcontain, hsub, ?_⟩
  simp only [hmean]
  refine ⟨hv, ?_, ?_⟩
  · intro x hx
    have heq : nonNeighbors G C x = neighborsIn Gᶜ C x := by
      ext y
      simp only [nonNeighbors, neighborsIn, Finset.mem_filter, SimpleGraph.compl_adj, not_or]
    rw [heq]
    have hh : v + η * weightCap ≤ 2 * v := by linarith only [hηg, hv]
    exact (hdeg x hx).trans (div_le_div_of_nonneg_right hh (by linarith))
  · have hl := mean_retained_positions_ge μ q hq w hw C bad retained
      (div_nonneg hγ (by norm_num : (0 : ℝ) ≤ 8))
      (fun ω x hx hx' => hpositions ω x (hsub hx) hx')
    rw [hmean] at hl
    have hfactor : v / 9 ≤ (v - μ.mean (fun ω => mass (w ω) (bad ω))) / 8 := by
      linarith only [hγg, hv, hbad]
    have hγmul := mul_le_mul_of_nonneg_left hfactor hγ
    exact (show γ * v / 9 ≤ γ / 8 * (v - μ.mean (fun ω => mass (w ω) (bad ω))) by
      linarith only [hγmul]).trans hl
end LocallyRamsey
end

-- LocallyRamsey.Lower.NamedRecords
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
abbrev RecordDescription (l b H : ℕ) := Fin H → Option (Fin l × Fin b)
variable {l b H : ℕ}
def namedDraws (d : RecordDescription l b H) : Finset (Fin l) :=
  Finset.univ.biUnion (fun j => ((d j).map Prod.fst).toFinset)
theorem namedDraws_card_le (d : RecordDescription l b H) : (namedDraws d).card ≤ H := by
  refine (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin H)))).trans ?_
  calc
    _ ≤ ∑ _j : Fin H, 1 := Finset.sum_le_sum (fun j _ => by cases h : d j <;> simp [h])
    _ = _ := by simp
theorem mem_namedDraws_of_record {d : RecordDescription l b H} {j : Fin H}
    {i : Fin l} {k : Fin b} (h : d j = some (i, k)) : i ∈ namedDraws d :=
  Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [h]⟩
variable {Ω V : Type*} [DecidableEq V]
noncomputable def decodeRecordDescription (d : RecordDescription l b H)
    (enumerate : Ω → Fin b → V) (draw : {i // i ∈ namedDraws d} → Ω) : Finset V :=
  (namedDraws d).attach.biUnion (fun i =>
    (Finset.univ.filter (fun k => ∃ j, d j = some (i.val, k))).image (enumerate (draw i)))
theorem mem_decodeRecordDescription (d : RecordDescription l b H) (enumerate : Ω → Fin b → V)
    (ω : Fin l → Ω) {x : V} :
    x ∈ decodeRecordDescription d enumerate (fun i => ω i.val) ↔
      ∃ (j : Fin H) (i : Fin l) (k : Fin b), d j = some (i, k) ∧ x = enumerate (ω i) k := by
  classical
  constructor
  · intro hx
    obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hk).2
    exact ⟨j, i.val, k, hj, he.symm⟩
  · rintro ⟨j, i, k, h, rfl⟩
    let a : {i // i ∈ namedDraws d} := ⟨i, mem_namedDraws_of_record h⟩
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_attach _ _, Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨j, h⟩⟩, rfl⟩⟩
theorem exists_recordDescription (R : Finset V) (hR : R.card ≤ H)
    (enumerate : Ω → Fin b → V) (ω : Fin l → Ω)
    (hValues : ∀ x ∈ R, ∃ (i : Fin l) (k : Fin b), enumerate (ω i) k = x) :
    ∃ d : RecordDescription l b H,
      decodeRecordDescription d enumerate (fun i => ω i.val) = R := by
  classical
  let e := R.equivFin
  let pair (x : ↥R) : Fin l × Fin b :=
    let i := Classical.choose (hValues x.val x.property)
    (i, Classical.choose (Classical.choose_spec (hValues x.val x.property)))
  have hpair (x : ↥R) : enumerate (ω (pair x).1) (pair x).2 = x.val :=
    Classical.choose_spec (Classical.choose_spec (hValues x.val x.property))
  let d (j : Fin H) :=
    if h : j.val < R.card then some (pair (e.symm ⟨j.val, h⟩)) else none
  refine ⟨d, ?_⟩
  ext x
  rw [mem_decodeRecordDescription]
  constructor
  · rintro ⟨j, i, k, hij, rfl⟩
    by_cases hj : j.val < R.card
    · have hh : pair (e.symm ⟨j.val, hj⟩) = (i, k) := by
        simpa only [d, dite_eq_left hj, Option.some.injEq] using hij
      rw [← show (pair (e.symm ⟨j.val, hj⟩)).1 = i from congrArg Prod.fst hh,
        ← show (pair (e.symm ⟨j.val, hj⟩)).2 = k from congrArg Prod.snd hh, hpair]
      exact (e.symm ⟨j.val, hj⟩).property
    · simp [d, hj] at hij
  · intro hx
    let j := Fin.castLE hR (e ⟨x, hx⟩)
    have hj : j.val < R.card := (e ⟨x, hx⟩).isLt
    have hj' : e.symm ⟨j.val, hj⟩ = ⟨x, hx⟩ := e.symm_apply_apply ⟨x, hx⟩
    exact ⟨j, (pair ⟨x, hx⟩).1, (pair ⟨x, hx⟩).2,
      by simp only [d, dite_eq_left hj, hj'], (hpair ⟨x, hx⟩).symm⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.RecordedOverlap
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V : Type*} [DecidableEq V]
theorem card_clique_le_named_add_hits {l : ℕ} (G : SimpleGraph V) (A : Finset (Fin l))
    (draw : Fin l → Finset V) (hdraw : ∀ i, Gᶜ.IsClique (draw i : Set V))
    (Q C : Finset V) (hQ : G.IsClique (Q : Set V)) (hQC : Q ⊆ C)
    (hcover : ∀ x ∈ Q, ∃ i, x ∈ draw i) :
    (Q.card : ℝ) ≤ A.card +
      ∑ i : {i // i ∉ A}, (if ¬Disjoint C (draw i.val) then (1 : ℝ) else 0) := by
  classical
  let fresh := (Finset.univ : Finset {i // i ∉ A}).filter (fun i => ¬Disjoint C (draw i.val))
  let assign (x : ↥Q) := Classical.choose (hcover x.val x.property)
  have has (x : ↥Q) : x.val ∈ draw (assign x) := Classical.choose_spec (hcover x.val x.property)
  have hinj : Function.Injective assign := by
    intro x y h
    apply Subtype.ext
    by_contra hxy
    have hcl := hQ x.property y.property hxy
    have hind := hdraw (assign x) (has x) (h ▸ has y) hxy
    exact ((SimpleGraph.compl_adj G x.val y.val).mp hind).2 hcl
  let f (x : ↥Q) : ↥A ⊕ ↥fresh :=
    if h : assign x ∈ A then Sum.inl ⟨assign x, h⟩
    else Sum.inr ⟨⟨assign x, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hd =>
      Finset.disjoint_left.mp hd (hQC x.property) (has x)⟩⟩
  let π (a : ↥A ⊕ ↥fresh) : Fin l := a.elim Subtype.val (fun i => i.val.val)
  have hπ (x : ↥Q) : π (f x) = assign x := by
    unfold f
    split <;> rfl
  have hfinj : Function.Injective f := by
    intro x y h
    exact hinj ((hπ x).symm.trans ((congrArg π h).trans (hπ y)))
  have hcard := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hcard
  have hfresh : (fresh.card : ℝ) =
      ∑ i : {i // i ∉ A}, (if ¬Disjoint C (draw i.val) then (1 : ℝ) else 0) := by
    rw [← Finset.sum_filter]
    simp only [fresh, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hfresh]
  exact_mod_cast hcard
variable [LinearOrder V]
structure CliqueOverlapData (V J Ω : Type*) (q : ℕ) where
  region : Finset V
  groupWeight : J → V → ℝ
  badVertices : J → Finset V
  retained : J → Fin q → Finset V
  keptDraw : Ω → Finset V
theorem event_no_lower_overlap_after_location_le {J Ω D₀ : Type*}
    [Fintype J] [Fintype Ω] [Fintype D₀]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (π : FiniteLaw J) (μ : FiniteLaw Ω) {q l b H s r : ℕ} (hq : 0 < q)
    (A₀ : D₀ → Finset (Fin l)) (hA₀ : ∀ a, (A₀ a).card ≤ s)
    (data : (a : D₀) → ({i // i ∈ A₀ a} → Ω) → CliqueOverlapData V J Ω q)
    (valid : (a : D₀) → ({i // i ∈ A₀ a} → Ω) → Prop)
    (enumerate : Ω → Fin b → V)
    (γ g η D K cap : ℝ) (hη : 0 < η) (hD : 1 < D)
    (hγ : 0 ≤ γ) (hg : 0 ≤ g) (hK : 0 ≤ K) (hγg : 9 * γ ≤ g)
    (hηg : η * cap ≤ g) (hH : ⌈D * Real.log (1 + 1 / η)⌉₊ ≤ H)
    (hdata : ∀ a e, valid a e →
      let u := data a e
      (∀ j x, 0 ≤ u.groupWeight j x) ∧
      π.mean (fun j => mass (u.groupWeight j) u.region) ≤ cap ∧
      π.mean (fun j => mass (u.groupWeight j) (u.badVertices j)) ≤ γ ∧
      (∀ j x, x ∈ u.region → x ∉ u.badVertices j →
        γ / 8 * (q : ℝ) ≤ ((Finset.univ.filter (fun i => x ∈ u.retained j i)).card : ℝ)) ∧
      (∀ ω, Gᶜ.IsClique (u.keptDraw ω : Set V)) ∧
      (∀ ω x, x ∈ u.keptDraw ω → ∃ k, enumerate ω k = x) ∧
      (∀ C : Finset V, C ⊆ u.region →
        μ.event (fun ω => ¬Disjoint C (u.keptDraw ω)) ≤
          K * π.mean (fun j => mass (u.groupWeight j) C))) :
    (FiniteLaw.product (fun _ : Fin l => μ)).event (fun ω =>
      ∃ a, valid a (fun i => ω i.val) ∧
        let u := data a (fun i => ω i.val)
        (∃ Q : Finset V, Q ⊆ u.region ∧ G.IsClique (Q : Set V) ∧ r ≤ Q.card ∧
          ∀ x ∈ Q, ∃ i, x ∈ u.keptDraw (ω i)) ∧
        ¬ ∃ C : Finset V, C ⊆ u.region ∧
          let v := π.mean (fun j => mass (u.groupWeight j) C)
          g ≤ v ∧ (∀ x ∈ C, π.mean (fun j => mass (u.groupWeight j) (nonNeighbors G C x)) ≤ 2 * v / D) ∧
          γ * v / 9 ≤ π.mean (fun j => (∑ i, mass (u.groupWeight j) (C ∩ u.retained j i)) / q)) ≤
      ((Fintype.card D₀ : ℝ) * ((l * b : ℕ) + 1 : ℕ) ^ H) *
        Real.exp ((l : ℝ) * (K * g) - Real.log 2 * ((r : ℝ) - s - H)) := by
  classical
  let J' := D₀ × RecordDescription l b H
  let A (j : J') := A₀ j.1 ∪ namedDraws j.2
  let first (j : J') (e : {i // i ∈ A j} → Ω) (i : {i // i ∈ A₀ j.1}) :=
    e ⟨i.val, Finset.mem_union_left _ i.property⟩
  let u (j : J') (e : {i // i ∈ A j} → Ω) := data j.1 (first j e)
  let t (j : J') (e : {i // i ∈ A j} → Ω) (x : V) :=
    π.mean (fun a => (u j e).groupWeight a x)
  let R (j : J') (e : {i // i ∈ A j} → Ω) :=
    decodeRecordDescription j.2 enumerate (fun i => e ⟨i.val, Finset.mem_union_right _ i.property⟩)
  let C (j : J') (e : {i // i ∈ A j} → Ω) :=
    R j e ∪ recordRemainder Gᶜ (chooseHeavy Gᶜ (t j e) (η * cap) D) (R j e)
      (u j e).region.card (u j e).region
  let enabled (j : J') (e : {i // i ∈ A j} → Ω) :=
    valid j.1 (first j e) ∧ C j e ⊆ (u j e).region
  have hmean (j : J') (e : {i // i ∈ A j} → Ω) (F : Finset V) :
      π.mean (fun i => mass ((u j e).groupWeight i) F) = mass (t j e) F := by
    simp only [mass, FiniteLaw.mean_sum, t]
  have hh (j : J') (e : {i // i ∈ A j} → Ω) (h : enabled j e) :
      μ.event (fun ω => ¬Disjoint (C j e) ((u j e).keptDraw ω)) ≤ K * mass (t j e) (C j e) := by
    rw [← hmean]
    exact (hdata j.1 (first j e) h.1).2.2.2.2.2.2 _ h.2
  have hP := event_low_mass_description_le μ l A C t enabled (fun j e => (u j e).keptDraw)
    (target := (r : ℝ) - s - H) hK hg hh
  have hCard : (Fintype.card J' : ℝ) = (Fintype.card D₀ : ℝ) * ((l * b : ℕ) + 1 : ℕ) ^ H := by
    norm_num [J', Fintype.card_prod, Fintype.card_fun, Fintype.card_option, add_comm]
  rw [hCard] at hP
  refine ((FiniteLaw.product (fun _ : Fin l => μ)).event_mono ?_).trans hP
  rintro ω ⟨a, hva, ⟨Q, hQW, hQcl, hQr, hQcover⟩, hbad⟩
  let ua := data a (fun i => ω i.val)
  obtain ⟨hw, hcap, hbadMass, hcount, hdraw, hEnum, _⟩ := hdata a (fun i => ω i.val) hva
  by_contra hnone
  have hrecord (R₀ : Finset V) (hRQ : R₀ ⊆ Q)
      (hRC : R₀.card ≤ ⌈D * Real.log (1 + 1 / η)⌉₊) :
      let t₀ := fun x => π.mean (fun j => ua.groupWeight j x)
      let C₀ := R₀ ∪ recordRemainder Gᶜ (chooseHeavy Gᶜ t₀ (η * cap) D) R₀ ua.region.card ua.region
      Q ⊆ C₀ → C₀ ⊆ ua.region → g ≤ mass t₀ C₀ := by
    intro t₀ C₀ hQsub hCsub
    by_contra! hsmall
    have hVals (x : V) (hx : x ∈ R₀) : ∃ (i : Fin l) (k : Fin b), enumerate (ω i) k = x := by
      obtain ⟨i, hi⟩ := hQcover x (hRQ hx)
      obtain ⟨k, hk⟩ := hEnum (ω i) x hi
      exact ⟨i, k, hk⟩
    obtain ⟨d, hd⟩ := exists_recordDescription R₀ (hRC.trans hH) enumerate ω hVals
    let j : J' := (a, d)
    let e : {i // i ∈ A j} → Ω := fun i => ω i.val
    have hR : R j e = R₀ := hd
    have hC : C j e = C₀ := by dsimp [C, C₀, t₀, t, u, ua, first, j, e]; rw [hR]
    have hCe : C j e ⊆ (u j e).region := hC.symm ▸ hCsub
    have hhit := card_clique_le_named_add_hits G (A j) (fun i => ua.keptDraw (ω i))
      (fun i => hdraw (ω i)) Q C₀ hQcl hQsub hQcover
    have ha : (A j).card ≤ s + H := by
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hA₀ a) (namedDraws_card_le d))
    have ha' : ((A j).card : ℝ) ≤ s + H := by exact_mod_cast ha
    have hQr' : (r : ℝ) ≤ Q.card := by exact_mod_cast hQr
    have hcount' : (r : ℝ) - s - H ≤ ∑ i : {i // i ∉ A j},
        (if ¬Disjoint (C j e) ((u j e).keptDraw (ω i.val)) then (1 : ℝ) else 0) := by
      rw [hC]
      change _ ≤ ∑ i : {i // i ∉ A j},
        (if ¬Disjoint C₀ (ua.keptDraw (ω i.val)) then (1 : ℝ) else 0)
      linarith only [hhit, ha', hQr']
    exact hnone ⟨j, ⟨hva, hCe⟩, by rw [hC]; exact hsmall, hcount'⟩
  obtain ⟨C₀, _, hsub, hOV⟩ := exists_recorded_clique_overlap G π q hq ua.region Q hQW hQcl
    ua.groupWeight hw cap γ g η D hη hD hγ hγg hηg hcap ua.badVertices ua.retained
    hbadMass hcount hrecord
  exact hbad ⟨C₀, hsub, hOV⟩
end LocallyRamsey
end
