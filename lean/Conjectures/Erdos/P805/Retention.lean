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
import Conjectures.Erdos.P805.Cliques

-- Improved bounds for locally Ramsey graphs. Apache License 2.0, see LICENSE.
-- Formalization by Abhishek Methuku. Modified and regrouped for 4.36.0.
-- https://github.com/methuku-git-hub/locally-ramsey-lean/tree/c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9

-- LocallyRamsey.Lower.PrescribedRetention
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω J : Type*} [Fintype Ω] [Fintype J] [LinearOrder V]
theorem exists_prescribed_retention (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : FiniteLaw Ω) (ν : FiniteLaw J) (S : Ω → Finset V)
    (A B : Finset V) (hAB : A ⊆ B)
    (P : J → Finset V) (hPcl : ∀ j, G.IsClique (P j : Set V))
    {K b H : ℕ} (enumerate : J → Fin b → V)
    (hEnum : ∀ j x, x ∈ P j → ∃ k, enumerate j k = x)
    {u : ℝ} (hu : 0 ≤ u)
    (hMarginal : ∀ x, ν.event (fun j => x ∈ P j) ≤ u)
    (Q : Ω → (Fin K → J) → Finset V)
    (hQind : ∀ s ξ, Gᶜ.IsClique (Q s ξ : Set V))
    (hQsub : ∀ s ξ, Q s ξ ⊆ S s ∩ A)
    (hQcover : ∀ s ξ x, x ∈ Q s ξ → ∃ i, x ∈ P (ξ i))
    {α η D z : ℝ} (hD : 1 < D) (hη : 0 < η) (hz : 0 ≤ z)
    (hH : ⌈D * Real.log (1 + 1 / η)⌉₊ ≤ H)
    (hExpected : α ≤ (μ.staged (fun _ => FiniteLaw.product (fun _ : Fin K => ν))).mean
      (fun p => ((Q p.1 p.2).card : ℝ))) :
    ∃ F : Ω → Finset V,
      (∀ s, F s ⊆ S s ∩ A ∧ ∀ x ∈ F s,
        ((neighborsIn G (F s) x).card : ℝ) ≤ ((F s).card + η * (S s ∩ B).card) / D) ∧
      α ≤ (H : ℝ) + 2 * K * u * μ.mean (fun s => ((F s).card : ℝ)) + z +
        K * ((K * b + 1 : ℕ) : ℝ) ^ H * Real.exp (-(Real.log 2 * z)) := by
  classical
  let admissible (s : Ω) (T : Finset V) : Prop :=
    T ⊆ S s ∩ A ∧ ∀ x ∈ T, ((neighborsIn G T x).card : ℝ) ≤
      (T.card + η * (S s ∩ B).card) / D
  let candidates (s : Ω) := (S s ∩ A).powerset.filter (admissible s)
  have hne (s : Ω) : (candidates s).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [admissible]⟩⟩
  have hmax (s : Ω) : ∃ T ∈ candidates s, ∀ T' ∈ candidates s, T'.card ≤ T.card := by
    obtain ⟨T, hT, hEq⟩ := Finset.exists_mem_eq_sup _ (hne s) Finset.card
    exact ⟨T, hT, fun T' hT' => hEq ▸ Finset.le_sup (f := Finset.card) hT'⟩
  let F (s : Ω) := Classical.choose (hmax s)
  have hF (s : Ω) : admissible s (F s) := (Finset.mem_filter.mp (Classical.choose_spec (hmax s)).1).2
  have hFmax (s : Ω) (T : Finset V) (hT : admissible s T) : T.card ≤ (F s).card :=
    (Classical.choose_spec (hmax s)).2 T
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT.1, hT⟩)
  refine ⟨F, hF, ?_⟩
  let tau := FiniteLaw.product (fun _ : Fin K => ν)
  let eps := ((K * b + 1 : ℕ) : ℝ) ^ H * Real.exp (-(Real.log 2 * z))
  have hsBound (s : Ω) :
      tau.mean (fun ξ => ((Q s ξ).card : ℝ)) ≤
        H + 2 * K * u * (F s).card + z + K * eps := by
    let m := (K : ℝ) * u * (F s).card
    let decode (a : RecordDescription K b H) (e : {i // i ∈ namedDraws a} → J) :=
      let R := decodeRecordDescription a enumerate e
      R ∪ recordRemainder G (chooseHeavy G (fun _ => 1) (η * (S s ∩ B).card) D) R
        (S s ∩ A).card (S s ∩ A)
    let enabled (a : RecordDescription K b H) (e : {i // i ∈ namedDraws a} → J) :=
      admissible s (decode a e)
    let bad (ξ : Fin K → J) :=
      ∃ a, enabled a (fun i => ξ i.val) ∧
        2 * m + z ≤ ∑ i : {i // i ∉ namedDraws a},
          if ¬Disjoint (decode a (fun j => ξ j.val)) (P (ξ i.val)) then (1 : ℝ) else 0
    let X (a : RecordDescription K b H) (e : {i // i ∈ namedDraws a} → J)
      (_ : {i // i ∉ namedDraws a}) (j : J) : ℝ :=
      if ¬Disjoint (decode a e) (P j) then 1 else 0
    have hit (T : Finset V) : ν.event (fun j => ¬Disjoint T (P j)) ≤ u * T.card := by
      have sub : ∀ j, ¬Disjoint T (P j) → ∃ x : ↥T, x.val ∈ P j := by
        intro j hj
        obtain ⟨x, hxT, hxP⟩ := Finset.not_disjoint_iff.mp hj
        exact ⟨⟨x, hxT⟩, hxP⟩
      refine ((ν.event_mono sub).trans (ν.event_exists_le_sum (fun (x : ↥T) j => x.val ∈ P j))).trans ?_
      calc
        _ ≤ ∑ _x : ↥T, u := Finset.sum_le_sum (fun x _ => hMarginal x.val)
        _ = _ := by simp [mul_comm]
    have hexp (a : RecordDescription K b H) (e : {i // i ∈ namedDraws a} → J)
        (ha : enabled a e) :
        ∑ i : {i // i ∉ namedDraws a}, ν.mean (X a e i) ≤ m := by
      have hX (i : {i // i ∉ namedDraws a}) : ν.mean (X a e i) ≤ u * (F s).card := by
        change ν.mean (fun j => if ¬Disjoint (decode a e) (P j) then 1 else 0) ≤ _
        rw [ν.mean_indicator]
        exact (hit _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hFmax s (decode a e) ha) hu)
      have hc : (Fintype.card {i // i ∉ namedDraws a} : ℝ) ≤ K := by
        exact_mod_cast (Fintype.card_le_of_injective
          (fun i : {i // i ∉ namedDraws a} => i.val) Subtype.val_injective).trans_eq (Fintype.card_fin K)
      calc
        _ ≤ ∑ _i : {i // i ∉ namedDraws a}, u * (F s).card := Finset.sum_le_sum (fun i _ => hX i)
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m, mul_assoc]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hbad : tau.event bad ≤ eps := by
      have h := FiniteLaw.event_exists_deferred_test_le (fun _ : Fin K => ν) namedDraws enabled X
        (fun a e i j => by dsimp [X]; split <;> norm_num) m (2 * m + z) hexp
      change tau.event bad ≤ _ at h
      refine h.trans ?_
      have hc : (Fintype.card (RecordDescription K b H) : ℝ) = ((K * b + 1 : ℕ) : ℝ) ^ H := by
        norm_num [Fintype.card_fun, Fintype.card_option, Fintype.card_prod]
      rw [hc]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hlog : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ m by dsimp [m]; positivity)]
    have hQsize (ξ : Fin K → J) : (Q s ξ).card ≤ K := by
      have hcover : Q s ξ ⊆ Finset.univ.biUnion (fun i => P (ξ i)) := by
        intro x hx
        obtain ⟨i, hi⟩ := hQcover s ξ x hx
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
      simpa using card_independent_le_clique_cover (Finset.univ : Finset (Fin K)) (fun i => P (ξ i))
        (fun i _ => hPcl (ξ i)) (Q s ξ) (hQind s ξ) hcover
    have hsm (ξ : Fin K → J) (hξ : ¬ bad ξ) : ((Q s ξ).card : ℝ) ≤ H + 2 * m + z := by
      let B₀ := S s ∩ A
      let cap : ℝ := (S s ∩ B).card
      have hsubset : B₀ ⊆ S s ∩ B := by
        intro x hx
        obtain ⟨hxS, hxA⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨hxS, hAB hxA⟩
      have hmass : mass (fun (_ : V) => (1 : ℝ)) B₀ ≤ cap := by
        simp only [mass, Finset.sum_const, nsmul_eq_mul, mul_one]
        change (B₀.card : ℝ) ≤ ((S s ∩ B).card : ℝ)
        exact_mod_cast Finset.card_le_card hsubset
      obtain ⟨R, hRQ, hRcard, hQF, hFA, hDegree⟩ := weighted_recording G (fun _ => 1)
        (fun _ => zero_le_one) B₀ (Q s ξ) (hQsub s ξ) (hQind s ξ) D η cap hD hη hmass
      let T := R ∪ recordRemainder G (chooseHeavy G (fun _ => 1) (η * cap) D) R B₀.card B₀
      have hAdm : admissible s T := by
        refine ⟨hFA, fun x hx => ?_⟩
        simpa only [mass, Finset.sum_const, nsmul_eq_mul, mul_one] using hDegree x hx
      obtain ⟨a, ha⟩ := exists_recordDescription R (hRcard.trans hH) enumerate ξ (fun x hx => by
        obtain ⟨i, hi⟩ := hQcover s ξ x (hRQ hx)
        obtain ⟨k, hk⟩ := hEnum (ξ i) x hi
        exact ⟨i, k, hk⟩)
      have heq : decode a (fun i => ξ i.val) = T := by dsimp only [decode]; rw [ha]
      have hcount := card_clique_le_named_add_hits Gᶜ (namedDraws a) (fun i => P (ξ i))
        (fun i => by simpa using hPcl (ξ i)) (Q s ξ) T (hQind s ξ) hQF (hQcover s ξ)
      have hsmall : (∑ i : {i // i ∉ namedDraws a},
          if ¬Disjoint T (P (ξ i.val)) then (1 : ℝ) else 0) < 2 * m + z := by
        by_contra! hLarge
        exact hξ ⟨a, by unfold enabled; rw [heq]; exact hAdm, by simpa only [heq] using hLarge⟩
      have hNames : ((namedDraws a).card : ℝ) ≤ H := by exact_mod_cast namedDraws_card_le a
      linarith only [hcount, hNames, hsmall]
    have hpoint (ξ : Fin K → J) : ((Q s ξ).card : ℝ) ≤
        (H + 2 * m + z) + K * (if bad ξ then 1 else 0) := by
      by_cases hc : bad ξ
      · have hk : ((Q s ξ).card : ℝ) ≤ K := by exact_mod_cast hQsize ξ
        simpa [hc] using hk.trans (le_add_of_nonneg_left (by dsimp [m]; positivity))
      · simpa [hc] using hsm ξ hc
    have hh := tau.mean_mono hpoint
    rw [tau.mean_add, tau.mean_const, tau.mean_mul_const, tau.mean_indicator] at hh
    have hb := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg K)
    dsimp [m] at hh ⊢
    nlinarith only [hh, hb]
  have hp : (μ.staged (fun _ => tau)).mean (fun p => ((Q p.1 p.2).card : ℝ)) ≤
      μ.mean (fun s => (H : ℝ) + 2 * K * u * (F s).card + z + K * eps) := by
    rw [FiniteLaw.staged_mean]
    exact μ.mean_mono hsBound
  refine hExpected.trans (hp.trans_eq ?_)
  simp only [μ.mean_add, μ.mean_const, μ.mean_mul_const, eps]
  ring
theorem exists_prescribed_retention_from_sampler (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : FiniteLaw Ω) (ν : FiniteLaw J) (S : Ω → Finset V)
    (A B : Finset V) (hAB : A ⊆ B)
    (P : J → Finset V) (hPA : ∀ j, P j ⊆ A)
    (hPcl : ∀ j, G.IsClique (P j : Set V)) {K b H : ℕ}
    (hPcard : ∀ j, (P j).card ≤ b)
    (enumerate : J → Fin b → V)
    (hEnum : ∀ j x, x ∈ P j → ∃ k, enumerate j k = x)
    {u α η D z : ℝ} (hu : 0 ≤ u) (hα : 0 ≤ α) (hD : 1 < D)
    (hη : 0 < η) (hz : 0 ≤ z) (hH : ⌈D * Real.log (1 + 1 / η)⌉₊ ≤ H)
    (hMarginal : ∀ x, ν.event (fun j => x ∈ P j) ≤ u)
    (hSample : ∀ τ : Fin K → J, (Pairwise fun i j => Disjoint (P (τ i)) (P (τ j))) →
      α ≤ μ.mean (fun s => (independenceOrder G
        (S s ∩ Finset.univ.biUnion (fun i => P (τ i))) : ℝ))) :
    ∃ F : Ω → Finset V,
      (∀ s, F s ⊆ S s ∩ A ∧ ∀ x ∈ F s,
        ((neighborsIn G (F s) x).card : ℝ) ≤ ((F s).card + η * (S s ∩ B).card) / D) ∧
      α * (1 - (K : ℝ) ^ 2 * (b * u)) ≤ (H : ℝ) + 2 * K * u * μ.mean
        (fun s => ((F s).card : ℝ)) + z +
        K * ((K * b + 1 : ℕ) : ℝ) ^ H * Real.exp (-(Real.log 2 * z)) := by
  classical
  let U (τ : Fin K → J) := Finset.univ.biUnion (fun i => P (τ i))
  have hUA (τ : Fin K → J) : U τ ⊆ A := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact hPA (τ i) hi
  choose Q hQ hCard using fun (s : Ω) τ => exists_independenceOrder G (S s ∩ U τ)
  have hQsub (s : Ω) (τ : Fin K → J) : Q s τ ⊆ S s ∩ A := by
    intro x hx
    obtain ⟨hxS, hxU⟩ := Finset.mem_inter.mp (hQ s τ hx)
    exact Finset.mem_inter.mpr ⟨hxS, hUA τ hxU⟩
  have hQcover (s : Ω) (τ : Fin K → J) (x : V) (hx : x ∈ Q s τ) : ∃ i, x ∈ P (τ i) := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp (hQ s τ hx)).2
    exact ⟨i, hi⟩
  let ξ := FiniteLaw.product (fun _ : Fin K => ν)
  let bad (τ : Fin K → J) := ∃ i j, i ≠ j ∧ ¬Disjoint (P (τ i)) (P (τ j))
  have hBad : ξ.event bad ≤ (K : ℝ) ^ 2 * (b * u) :=
    event_intersecting_draws_le ν P K b hu hPcard hMarginal
  have hExpected : α * (1 - (K : ℝ) ^ 2 * (b * u)) ≤
      (μ.staged (fun _ => ξ)).mean (fun x => ((Q x.1 x.2).card : ℝ)) := by
    have hswap : (μ.staged (fun _ => ξ)).mean (fun x => ((Q x.1 x.2).card : ℝ)) =
        ξ.mean (fun τ => μ.mean (fun s => ((Q s τ).card : ℝ))) := by
      rw [μ.staged_mean]
      simp only [FiniteLaw.mean, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_left_comm]
    have ht (τ : Fin K → J) :
        α * (if ¬bad τ then (1 : ℝ) else 0) ≤ μ.mean (fun s => ((Q s τ).card : ℝ)) := by
      by_cases h : bad τ
      · simp only [h, not_true_eq_false, ite_false, mul_zero]
        exact μ.mean_nonneg (fun _ => Nat.cast_nonneg _)
      · have hb : Pairwise fun i j => Disjoint (P (τ i)) (P (τ j)) := fun i j hne =>
          by_contra (fun hn => h ⟨i, j, hne, hn⟩)
        simp only [h, not_false_eq_true, ite_true, mul_one]
        calc
          α ≤ μ.mean (fun s => (independenceOrder G (S s ∩ U τ) : ℝ)) := hSample τ hb
          _ = _ := congrArg μ.mean (funext (fun s =>
            congrArg (fun k : ℕ => (k : ℝ)) (hCard s τ).card_eq.symm))
    rw [hswap]
    calc
      _ ≤ α * (1 - ξ.event bad) := mul_le_mul_of_nonneg_left (sub_le_sub_left hBad 1) hα
      _ = ξ.mean (fun τ => α * (if ¬bad τ then (1 : ℝ) else 0)) := by
        rw [ξ.mean_mul_const, ξ.mean_indicator, ξ.event_not]
      _ ≤ _ := ξ.mean_mono ht
  exact exists_prescribed_retention G μ ν S A B hAB P hPcl enumerate hEnum hu hMarginal Q
    (fun s τ => (hCard s τ).isClique) hQsub hQcover hD hη hz hH hExpected
end LocallyRamsey
end

-- LocallyRamsey.Lower.RepeatedSelection
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω : Type*} [DecidableEq V] [Fintype Ω]
theorem exists_small_exception_for_trimmed_rule
    (μ : FiniteLaw Ω) (L : Ω → V → ℝ) (hL : ∀ s x, 0 ≤ L s x)
    (B E : Finset V) (hE : E ⊆ B) (F : Ω → Finset V)
    (badSample : Ω → Prop) [DecidablePred badSample]
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hkeep : ∀ x ∈ B, x ∉ E → γ ≤
      μ.mean (fun s => L s x * (if x ∈ F s then (1 : ℝ) else 0)))
    (hstable : ∀ A : Finset V, A ⊆ B → δ ≤ A.card →
      (∑ x ∈ A, μ.mean (fun s => L s x * (if badSample s then (1 : ℝ) else 0))) / A.card ≤ γ / 2) :
    ∃ E' : Finset V, E' ⊆ B ∧ (E'.card : ℝ) < E.card + δ ∧
      ∀ x ∈ B, x ∉ E' → γ / 2 ≤ μ.mean (fun s =>
        L s x * (if x ∈ (if badSample s then ∅ else F s) then (1 : ℝ) else 0)) := by
  classical
  let loss (x : V) := μ.mean (fun s => L s x * (if badSample s then (1 : ℝ) else 0))
  let exceptions := B.filter (fun x => γ / 2 < loss x)
  have hOver : (exceptions.card : ℝ) < δ := by
    by_contra! h
    have hpos : (0 : ℝ) < exceptions.card := hδ.trans_le h
    have hne : exceptions.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
    have hx : ∀ x ∈ exceptions, γ / 2 < loss x := fun x hx => (Finset.mem_filter.mp hx).2
    have hlt : (exceptions.card : ℝ) * (γ / 2) < ∑ x ∈ exceptions, loss x := by
      simpa using Finset.sum_lt_sum_of_nonempty hne hx
    have hle := (div_le_iff₀ hpos).mp (hstable exceptions (Finset.filter_subset _ _) h)
    linarith only [hlt, hle]
  refine ⟨E ∪ exceptions, Finset.union_subset hE (Finset.filter_subset _ _), ?_, ?_⟩
  · have hcard : ((E ∪ exceptions).card : ℝ) ≤ (E.card : ℝ) + exceptions.card := by
      exact_mod_cast Finset.card_union_le E exceptions
    linarith only [hcard, hOver]
  · intro x hx hnot
    have hxE : x ∉ E := fun h => hnot (Finset.mem_union_left _ h)
    have hxOver : x ∉ exceptions := fun h => hnot (Finset.mem_union_right _ h)
    have hLoss : loss x ≤ γ / 2 :=
      le_of_not_gt fun hh => hxOver (Finset.mem_filter.mpr ⟨hx, hh⟩)
    have hPoint (s : Ω) :
        L s x * (if x ∈ F s then (1 : ℝ) else 0) ≤
          L s x * (if x ∈ (if badSample s then ∅ else F s) then (1 : ℝ) else 0) +
            L s x * (if badSample s then 1 else 0) := by
      by_cases hb : badSample s <;> by_cases hF : x ∈ F s <;> simp [hb, hF, hL s x]
    have hMean := μ.mean_mono hPoint
    rw [μ.mean_add] at hMean
    exact (show γ / 2 ≤ _ by
      linarith only [hkeep x hx hxE, hMean, hLoss])
theorem trimmed_selection_repeated_le
    (μ : FiniteLaw Ω) (L : Ω → V → ℝ) (hL : ∀ s x, 0 ≤ L s x)
    (B E : Finset V) (hE : E ⊆ B) (F : Ω → Finset V)
    (badSample : Ω → Prop) [DecidablePred badSample] {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hm : ∀ x ∈ B, μ.mean (fun s => L s x) = 1)
    (hkeep : ∀ x ∈ B, x ∉ E → γ ≤ μ.mean (fun s => L s x * (if x ∈ F s then (1 : ℝ) else 0)))
    (hstable : ∀ A : Finset V, A ⊆ B → δ ≤ A.card →
      (∑ x ∈ A, μ.mean (fun s => L s x * (if badSample s then (1 : ℝ) else 0))) / A.card ≤ γ / 2)
    (q : ℕ) :
    let retained (s : Ω) := if badSample s then ∅ else F s
    (FiniteLaw.product (fun _ : Fin q => μ)).mean (fun ω =>
      (∑ x ∈ B, (∏ i, L (ω i) x) *
        (if ((Finset.univ.filter (fun i => x ∈ retained (ω i))).card : ℝ) < γ * q / 4
         then 1 else 0)) / B.card) ≤
      ((E.card : ℝ) + δ) / B.card + Real.exp (-(γ * q) / 16) := by
  intro retained
  obtain ⟨E', hE', hEcard, hFreq⟩ := exists_small_exception_for_trimmed_rule μ L hL B E hE F
    badSample hγ hδ hkeep hstable
  apply (mean_weight_too_few_retained_le μ B E' hE' L hL hm retained hγ hFreq).trans
  exact add_le_add_left (div_le_div_of_nonneg_right hEcard.le (Nat.cast_nonneg _)) _
end LocallyRamsey
end

-- LocallyRamsey.Lower.PositionRetention
noncomputable section
open scoped BigOperators Classical
namespace LocallyRamsey
section Biased
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
theorem biased_staged_mean_retaining (W : Finset V) (hW : W.Nonempty)
    (μ : FiniteLaw Ω) (contains : Ω → V → Prop) [∀ ω, DecidablePred (contains ω)]
    {p : ℝ} (hp : 0 < p) (huniform : ∀ x ∈ W, μ.event (fun ω => contains ω x) = p)
    (ν : Ω → FiniteLaw (Finset V)) {x : V} (hx : x ∈ W)
    (keep : Ω × Finset V → Prop) [DecidablePred keep]
    (hkeep : ∀ z, keep z → contains z.1 x) :
    ((biasedLaw W hW μ contains p hp huniform).staged ν).mean
      (fun z => sampleWeight W contains z.1 x * (if keep z then 1 else 0)) =
      (μ.staged ν).event keep / p := by
  let π := biasedLaw W hW μ contains p hp huniform
  rw [← (μ.staged ν).mean_indicator, FiniteLaw.mean, FiniteLaw.mean, Finset.sum_div]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  change π.prob z.1 * (ν z.1).prob z.2 *
    (sampleWeight W contains z.1 x * (if keep z then 1 else 0)) =
    (μ.prob z.1 * (ν z.1).prob z.2 * (if keep z then 1 else 0)) / p
  by_cases hz : keep z
  · simp only [hz, ite_true, mul_one]
    rw [mul_right_comm, biasedLaw_prob_mul_weight W hW μ contains hp huniform hx]
    simp only [hkeep z hz, ite_true, mul_one, div_mul_eq_mul_div]
  · simp [hz]
theorem mean_retained_position_weight_le (W B : Finset V) (hW : W.Nonempty) (hBW : B ⊆ W)
    (μ : FiniteLaw Ω) (contains : Ω → V → Prop) [∀ ω, DecidablePred (contains ω)]
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 ≤ γ)
    (huniform : ∀ x ∈ W, μ.event (fun ω => contains ω x) = p)
    (ν : Ω → FiniteLaw (Finset V)) (F : Ω × Finset V → Finset V)
    (hF : ∀ z x, x ∈ F z → contains z.1 x)
    (hMarginal : ∀ x ∈ B, (μ.staged ν).event (fun z => x ∈ F z) ≤ γ * p)
    (ok : Ω × Finset V → Prop) [DecidablePred ok] :
    let π := (biasedLaw W hW μ contains p hp huniform).staged ν
    let w (z : Ω × Finset V) (x : V) := sampleWeight W contains z.1 x / B.card
    π.mean (fun z => if ok z then mass (w z) (B ∩ F z) else 0) ≤ γ := by
  intro π w
  have hW0 (z : Ω × Finset V) (x : V) : 0 ≤ w z x := by
    dsimp [w, sampleWeight]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply div_nonneg _ (sampleDensity_nonneg _ _ _)
    split <;> norm_num
  have he (z : Ω × Finset V) : mass (w z) (B ∩ F z) =
      (∑ x ∈ B, sampleWeight W contains z.1 x * (if x ∈ F z then 1 else 0)) / B.card := by
    rw [mass, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    simp only [w, Finset.sum_div, mul_ite, mul_one, mul_zero]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp_all
  by_cases hB : B.Nonempty
  · refine (π.mean_mono (Y := fun z => mass (w z) (B ∩ F z)) (fun z => by
      split
      · rfl
      · exact Finset.sum_nonneg fun x _ => hW0 z x)).trans ?_
    simp_rw [he, div_eq_inv_mul, π.mean_mul_const, π.mean_sum]
    have hx (x : V) (hxB : x ∈ B) : π.mean (fun z =>
        sampleWeight W contains z.1 x * (if x ∈ F z then 1 else 0)) ≤ γ := by
      rw [biased_staged_mean_retaining W hW μ contains hp huniform ν (hBW hxB)
        (fun z => x ∈ F z) (fun z hz => hF z x hz)]
      exact (div_le_iff₀ hp).mpr (hMarginal x hxB)
    have hBc : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hx) (by positivity)).trans_eq ?_
    simp [← mul_assoc, hBc]
  · have hnil : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    simp [hnil, mass, π.mean_const, hγ]
theorem weighted_retention_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (S B F : Finset V) (hFS : F ⊆ S ∩ B) {c D η γ : ℝ} (hc : 0 ≤ c)
    (hD : 0 < D) (hη : 0 ≤ η) (hγ : 2 * η ≤ γ)
    (hρ : c * (S ∩ B).card ≤ 2)
    (hdeg : ∀ x ∈ F, ((neighborsIn G F x).card : ℝ) ≤
      (F.card + η * (S ∩ B).card) / D) :
    ∀ x ∈ F, mass (fun _ => c) (neighborsIn G F x) ≤
      (mass (fun _ => c) F + γ) / D := by
  intro x hx
  have h := mul_le_mul_of_nonneg_left (hdeg x hx) hc
  have hm : c * (η * ((S ∩ B).card : ℝ)) ≤ γ := by
    calc
      _ = η * (c * ((S ∩ B).card : ℝ)) := by ring
      _ ≤ η * 2 := mul_le_mul_of_nonneg_left hρ hη
      _ ≤ _ := by linarith only [hγ]
  simp only [mass, Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm ((neighborsIn G F x).card : ℝ) c, mul_comm (F.card : ℝ) c]
  refine h.trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hD.le
  rw [mul_add]
  exact add_le_add_right hm _
end Biased
variable {V Ω : Type*} [Fintype V] [Fintype Ω]
theorem exists_retention_rule_from_sampler [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : FiniteLaw Ω) (S : Ω → Finset V) (B : Finset V)
    {b K H cutoff stages : ℕ} (hb : 0 < b) (hK : 0 < K)
    (family : Finset V → Prop)
    (hClique : ∀ C, family C → G.IsClique (C : Set V))
    (hPack : ∀ A : Finset V, A ⊆ B → cutoff < A.card →
      ∃ pack : Finset (Finset V),
        (∀ C ∈ pack, C ⊆ A ∧ C.card = b ∧ family C) ∧
        (pack : Set (Finset V)).Pairwise Disjoint ∧
        (A.card : ℝ) / 2 ≤ (pack.card : ℝ) * b)
    {α t rate D η z : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) (hrate : 0 < rate)
    (hD : 1 < D) (hη : 0 < η) (hz : 0 ≤ z)
    (hH : ⌈D * Real.log (1 + 1 / η)⌉₊ ≤ H)
    (hSample : ∀ C : Fin K → Finset V,
      (∀ j, C j ⊆ B ∧ (C j).card = b ∧ family (C j)) →
      (Pairwise fun i j => Disjoint (C i) (C j)) →
      α ≤ μ.mean (fun s => (independenceOrder G (S s ∩ Finset.univ.biUnion C) : ℝ)))
    (hErr : (H : ℝ) + z + K * ((K * b + 1 : ℕ) : ℝ) ^ H * Real.exp (-(Real.log 2 * z)) +
      4 * K * b * rate ≤ α * (1 - (K : ℝ) ^ 2 * (b * (2 * b / (cutoff + 1)))))
    (hCut : B.card / 2 ^ stages ≤ cutoff)
    (hCost : stages * (2 * t / rate) ≤ 1) :
    ∃ ν : Ω → FiniteLaw (Finset V),
      (∀ ω F, 0 < (ν ω).prob F → F ⊆ B ∧ F ⊆ S ω ∧
        ∀ x ∈ F, ((neighborsIn G F x).card : ℝ) ≤
          (F.card + η * (S ω ∩ B).card) / D) ∧
      (∀ x ∈ B, (μ.staged ν).event (fun p => x ∈ p.2) ≤ t) ∧
      (B.filter (fun x => (μ.staged ν).event (fun p => x ∈ p.2) < t)).card ≤ cutoff := by
  let valid (ω : Ω) (F : Finset V) :=
    F ⊆ S ω ∧ ∀ x ∈ F, ((neighborsIn G F x).card : ℝ) ≤ (F.card + η * (S ω ∩ B).card) / D
  refine exists_capped_retention μ B valid (fun _ => by simp [valid]) ht hrate cutoff stages hCut hCost ?_
  intro A hAB hA
  obtain ⟨pack, hP, hDisjoint, hCollect⟩ := hPack A hAB hA
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast (Nat.zero_lt_of_lt hA)
  have hPne : pack.Nonempty := by
    apply Finset.card_pos.mp
    have hp := (show (0 : ℝ) < A.card / 2 by positivity).trans_le hCollect
    exact_mod_cast (pos_of_mul_pos_left hp (Nat.cast_nonneg _))
  let _ : Nonempty ↥pack := hPne.to_subtype
  let law := FiniteLaw.uniform ↥pack
  let u := 2 * (b : ℝ) / A.card
  let enum (P : ↥pack) (i : Fin b) : V :=
    ((Finset.equivFinOfCardEq (hP P.val P.property).2.1).symm i).val
  have hen (P : ↥pack) (x : V) (hx : x ∈ P.val) : ∃ k, enum P k = x := by
    let e := Finset.equivFinOfCardEq (hP P.val P.property).2.1
    exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  have hMarg (x : V) : law.event (fun P => x ∈ P.val) ≤ u := by
    refine (uniform_packing_marginal_le pack hPne hDisjoint x).trans ?_
    have hp : (0 : ℝ) < pack.card := by exact_mod_cast hPne.card_pos
    dsimp [u]
    rw [div_le_div_iff₀ hp hApos, one_mul]
    nlinarith only [hCollect]
  obtain ⟨F, hF, hSize⟩ :=
    exists_prescribed_retention_from_sampler G μ law S A B hAB Subtype.val
      (fun P => (hP P.val P.property).1) (fun P => hClique _ (hP P.val P.property).2.2)
      (fun P => (hP P.val P.property).2.1.le) enum hen (by dsimp [u]; positivity)
      hα hD hη hz hH hMarg (fun τ hτ => hSample (fun j => (τ j).val) (fun j =>
        ⟨(hP _ (τ j).property).1.trans hAB, (hP _ (τ j).property).2⟩) hτ)
  have hLess : u ≤ 2 * (b : ℝ) / (cutoff + 1) := by
    dsimp [u]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.succ_le_of_lt hA
  have hColl : α * (1 - (K : ℝ) ^ 2 * (b * (2 * b / (cutoff + 1)))) ≤
      α * (1 - (K : ℝ) ^ 2 * (b * u)) := by gcongr
  have Hsize := hErr.trans (hColl.trans hSize)
  let ν (ω : Ω) := FiniteLaw.single (F ω)
  refine ⟨ν, ?_, ?_⟩
  · intro ω A' hν
    have he : A' = F ω := by
      by_contra hno
      simp [ν, FiniteLaw.single, Ne.symm hno] at hν
    subst A'
    exact ⟨Finset.inter_subset_right.trans' (hF ω).1,
      (hF ω).1.trans Finset.inter_subset_left, (hF ω).2⟩
  · rw [FiniteLaw.staged_mean]
    simp_rw [ν, FiniteLaw.single_mean]
    have hprod : 4 * (K : ℝ) * b * rate ≤
        2 * K * u * μ.mean (fun ω => ((F ω).card : ℝ)) := by linarith only [Hsize]
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [show 2 * (K : ℝ) * u = (4 * K * b) / A.card by dsimp [u]; ring,
      div_mul_eq_mul_div] at hprod
    have hh := (le_div_iff₀ hApos).1 hprod
    apply (mul_le_mul_iff_of_pos_left (show (0 : ℝ) < 4 * K * b by positivity)).1
    simpa only [mul_assoc] using hh
end LocallyRamsey
end

-- LocallyRamsey.Lower.RetentionScales
noncomputable section
namespace LocallyRamsey
structure RetentionScales (r a u p α : ℝ) (K b B : ℕ) where
  H : ℕ
  stages : ℕ
  cutoff : ℕ
  cutoff_eq : cutoff = ⌊(B : ℝ) * r⁻¹ ^ 4⌋₊
  hH : ⌈(a * u ^ 18) * Real.log (1 + 1 / (r⁻¹ ^ 3))⌉₊ ≤ H
  cost : (stages : ℝ) * (2 * ((1 / (a * u ^ 8)) * p) / (1 / (500 * a * b))) ≤ 1
  reduction : B / 2 ^ stages ≤ cutoff
  error : (H : ℝ) + α / 10 +
    K * ((K * b + 1 : ℕ) : ℝ) ^ H * Real.exp (-(Real.log 2 * (α / 10))) +
      4 * K * b * (1 / (500 * a * b)) ≤
        α * (1 - (K : ℝ) ^ 2 * (b * (2 * b / (cutoff + 1))))
noncomputable def retention_scales_of_bounds {r a p : ℝ} {K b B : ℕ}
    (hr : 200000 ≤ r) (hu : 10000 ≤ Real.log r)
    (ha : 1 ≤ a) (ha2 : a ^ 2 ≤ r / (Real.log r) ^ 45)
    (hPow : (Real.log r) ^ 12 ≤ Real.sqrt r)
    (hKlo : r / (2 * (Real.log r) ^ 10) ≤ (K : ℝ))
    (hKhi : (K : ℝ) ≤ r / (Real.log r) ^ 10)
    (hb : 0 < b) (hBu : (b : ℝ) ≤ r ^ 2 / (24000 * Real.log r))
    (hp : 0 < p) (hpHi : p ≤ 16 * (Real.log r) ^ 6 / r ^ 2)
    (hB : r ^ 13 ≤ (B : ℝ)) :
    RetentionScales r a (Real.log r) p ((K : ℝ) / (40 * a)) K b B := by
  let u := Real.log r
  let α := (K : ℝ) / (40 * a)
  let D := a * u ^ 18
  let γ := 1 / (a * u ^ 8)
  let η := r⁻¹ ^ 3
  let rate := 1 / (500 * a * (b : ℝ))
  let H := ⌈D * Real.log (1 + 1 / η)⌉₊
  let stages := ⌈10 * u⌉₊
  let cutoff := ⌊(B : ℝ) * r⁻¹ ^ 4⌋₊
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hu0 : 0 < u := by change 10000 ≤ u at hu; linarith
  have hu1 : 1 ≤ u := by change 10000 ≤ u at hu; linarith
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hK0 : (0 : ℝ) < K := (by positivity : 0 < r / (2 * u ^ 10)).trans_le hKlo
  have hK : (K : ℝ) ≤ r := hKhi.trans (div_le_self hr0.le (one_le_pow₀ hu1))
  have hB' : (b : ℝ) ≤ r ^ 2 := hBu.trans (div_le_self (by positivity) (by linarith only [hu1]))
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hαr : r / (80 * a * u ^ 10) ≤ α := by
    have h := div_le_div_of_nonneg_right hKlo (by positivity : 0 ≤ 40 * a)
    refine (show r / (80 * a * u ^ 10) = (r / (2 * u ^ 10)) / (40 * a) by field_simp; norm_num).le.trans h
  have hαlo : u ^ 2 / 80 ≤ α := by
    have haS : a ≤ Real.sqrt r := by
      have h := ha2.trans (div_le_self hr0.le (one_le_pow₀ hu1))
      nlinarith only [h, Real.sq_sqrt hr0.le, Real.sqrt_nonneg r, ha0]
    refine (show u ^ 2 / 80 ≤ r / (80 * a * u ^ 10) from ?_).trans hαr
    rw [le_div_iff₀ (by positivity : 0 < 80 * a * u ^ 10)]
    have h := mul_le_mul haS hPow (by positivity : 0 ≤ u ^ 12) (Real.sqrt_nonneg r)
    rw [← pow_two (Real.sqrt r), Real.sq_sqrt hr0.le] at h
    nlinarith only [h]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hHhi : (H : ℝ) ≤ 5 * a * u ^ 19 := by
    have hlog : Real.log (1 + 1 / η) ≤ 4 * u := by
      have he : 1 + 1 / η = 1 + r ^ 3 := by dsimp [η]; rw [one_div, inv_pow, inv_inv]
      rw [he]
      have hle : 1 + r ^ 3 ≤ r ^ 4 := by
        have h := mul_le_mul_of_nonneg_right (show 2 ≤ r by linarith) (show 0 ≤ r ^ 3 by positivity)
        nlinarith only [h, one_le_pow₀ hr1 (n := 3)]
      have h := Real.log_le_log (by positivity : 0 < 1 + r ^ 3) hle
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    have hη : 0 < η := by dsimp [η]; positivity
    have hlog0 : 0 ≤ Real.log (1 + 1 / η) := Real.log_nonneg (by linarith [
      (show 0 ≤ 1 / η by positivity)])
    have hh := Nat.ceil_lt_add_one (mul_nonneg (show 0 ≤ D by dsimp [D]; positivity) hlog0)
    have hM := mul_le_mul_of_nonneg_left hlog (show 0 ≤ D by dsimp [D]; positivity)
    have hu19 := one_le_pow₀ hu1 (n := 19)
    have haU := one_le_mul_of_one_le_of_one_le ha hu19
    change (H : ℝ) < D * Real.log (1 + 1 / η) + 1 at hh
    dsimp only [D] at hM
    nlinarith only [hh, hM, haU]
  have hHu : (H : ℝ) * (4 * u) ≤ α / 100 := by
    have hp := mul_le_mul_of_nonneg_right hHhi (show 0 ≤ 4 * u by positivity)
    have h20 : (H : ℝ) * (4 * u) ≤ 20 * a * u ^ 20 := hp.trans_eq (by ring)
    refine h20.trans ?_
    refine (?_ : 20 * a * u ^ 20 ≤ (r / (80 * a * u ^ 10)) / 100).trans
      (div_le_div_of_nonneg_right hαr (by norm_num))
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100),
      le_div_iff₀ (by positivity : 0 < 80 * a * u ^ 10)]
    have h := mul_le_mul_of_nonneg_right ha2 (show 0 ≤ 160000 * u ^ 30 by positivity)
    change a ^ 2 * (160000 * u ^ 30) ≤ r / u ^ 45 * (160000 * u ^ 30) at h
    rw [show r / u ^ 45 * (160000 * u ^ 30) = 160000 * r / u ^ 15 by field_simp] at h
    have h15 : (160000 : ℝ) ≤ u ^ 15 := by
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10000) (show 10000 ≤ u from hu) 2
      have h15 := pow_le_pow_right₀ hu1 (show 2 ≤ 15 by decide)
      norm_num at h2
      linarith only [h2, h15]
    have hfinal : 160000 * r / u ^ 15 ≤ r := by
      rw [div_le_iff₀ (by positivity : 0 < u ^ 15)]
      exact mul_le_mul_of_nonneg_right h15 hr0.le |>.trans_eq (by ring)
    nlinarith only [h, hfinal]
  have hHsmall : (H : ℝ) ≤ α / 100 := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 4 * u by linarith only [hu1]) (Nat.cast_nonneg H)
    nlinarith only [h, hHu]
  have hTail : (K : ℝ) * ((K * b + 1 : ℕ) : ℝ) ^ H *
      Real.exp (-(Real.log 2 * (α / 10))) ≤ α / 10 := by
    have hlog : Real.log ((K * b + 1 : ℕ) : ℝ) ≤ 4 * u := by
      have hKb := mul_le_mul hK hB' (by positivity : 0 ≤ (b : ℝ)) hr0.le
      have h : ((K * b + 1 : ℕ) : ℝ) ≤ r ^ 4 := by
        push_cast
        have hr3 := mul_le_mul_of_nonneg_right (show 2 ≤ r by linarith) (show 0 ≤ r ^ 3 by positivity)
        nlinarith only [hKb, hr3, one_le_pow₀ hr1 (n := 3)]
      have h' := Real.log_le_log (by positivity : 0 < ((K * b + 1 : ℕ) : ℝ)) h
      simpa only [Real.log_pow, Nat.cast_ofNat] using h'
    have hP : ((K * b + 1 : ℕ) : ℝ) ^ H * Real.exp (-(Real.log 2 * (α / 10))) ≤
        Real.exp (-α / 25) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp]
      have hl := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg H)
      have h2 := mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ α / 10 by positivity)
      nlinarith only [hl, h2, hHu]
    have huu : 50 * u ≤ α := by
      have hh := mul_le_mul_of_nonneg_right (show 4000 ≤ u by
        change 10000 ≤ u at hu; linarith only [hu]) hu0.le
      nlinarith only [hh, hαlo]
    have he : Real.exp (-(2 * u)) = 1 / r ^ 2 := by
      change Real.exp (-((2 : ℕ) * Real.log r)) = _
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr0, one_div]
    have hsmall := Real.exp_le_exp.mpr (show -α / 25 ≤ -(2 * u) by linarith only [huu])
    rw [he] at hsmall
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hP.trans hsmall) hK0.le).trans ?_
    refine (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ 1 / r ^ 2)).trans ?_
    rw [show r * (1 / r ^ 2) = 1 / r by field_simp]
    have hr' : 1 / r ≤ (1 : ℝ) := by rw [div_le_iff₀ hr0]; linarith
    linarith only [hr', huu, hu1]
  have hcut : r ^ 9 ≤ (cutoff : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one ((B : ℝ) * r⁻¹ ^ 4)
    change (B : ℝ) * r⁻¹ ^ 4 < (cutoff : ℝ) + 1 at h
    have h' := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ r⁻¹ ^ 4)
    rw [show r ^ 13 * r⁻¹ ^ 4 = r ^ 9 by rw [inv_pow]; field_simp] at h'
    exact h'.trans h.le
  have hLoss : (K : ℝ) ^ 2 * (b * (2 * b / ((cutoff : ℝ) + 1))) ≤ 1 / 4 := by
    have hb2 := pow_le_pow_left₀ hb0.le hB' 2
    have hK2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK 2
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h := mul_le_mul hK2 hb2 (by positivity : 0 ≤ (b : ℝ) ^ 2) (by positivity : 0 ≤ r ^ 2)
    have hr6 : 8 * r ^ 6 ≤ r ^ 9 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (show 2 ≤ r by linarith) 3
      have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ r ^ 6 by positivity)
      norm_num at h
      nlinarith only [h]
    nlinarith only [h, hr6, hcut]
  have hrRate : (4 : ℝ) * K * b * rate = (8 / 25 : ℝ) * α := by
    dsimp [rate, α]
    field_simp
    ring
  have hErr : (H : ℝ) + α / 10 +
      K * ((K * b + 1 : ℕ) : ℝ) ^ H * Real.exp (-(Real.log 2 * (α / 10))) +
      4 * K * b * rate ≤ α * (1 - (K : ℝ) ^ 2 * (b * (2 * b / (cutoff + 1)))) := by
    rw [hrRate]
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hLoss 1) hα0.le
    linarith only [hHsmall, hTail, h, hα0.le]
  have hReduction : B / 2 ^ stages ≤ cutoff := by
    apply Nat.le_floor
    have h := Nat.cast_div_le (α := ℝ) (m := B) (n := 2 ^ stages)
    have hLo : r ^ 4 ≤ (2 : ℝ) ^ stages := by
      have hT : 10 * u ≤ (stages : ℝ) := Nat.le_ceil _
      have he : r ^ 4 = Real.exp (4 * u) := by
        change r ^ 4 = Real.exp ((4 : ℕ) * Real.log r)
        rw [Real.exp_nat_mul, Real.exp_log hr0]
      have hs : (2 : ℝ) ^ stages = Real.exp ((stages : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [he, hs, Real.exp_le_exp]
      nlinarith only [hT, hu0, mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg stages)]
    have he : (B : ℝ) / r ^ 4 = (B : ℝ) * r⁻¹ ^ 4 := by rw [inv_pow, div_eq_mul_inv]
    rw [← he]
    push_cast at h
    exact h.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hLo)
  have hCost : (stages : ℝ) * (2 * (γ * p) / rate) ≤ 1 := by
    have hst := Nat.ceil_lt_add_one (show 0 ≤ 10 * u by positivity)
    have hst' : (stages : ℝ) ≤ 11 * u := by linarith only [hst, hu1]
    have hPb : p * b ≤ u ^ 5 / 1500 := by
      refine (mul_le_mul hpHi hBu hb0.le (by positivity)).trans_eq ?_
      change (16 * u ^ 6 / r ^ 2) * (r ^ 2 / (24000 * u)) = _
      field_simp
      ring
    have he : 2 * (γ * p) / rate = 1000 * (p * b) / u ^ 8 := by
      dsimp [γ, rate]
      field_simp
      ring
    have h : 2 * (γ * p) / rate ≤ 1 / u ^ 3 := by
      rw [he]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPb (by norm_num))
        (by positivity)).trans ?_
      rw [div_le_div_iff₀ (by positivity : 0 < u ^ 8) (by positivity : 0 < u ^ 3)]
      nlinarith only [show 0 ≤ u ^ 8 by positivity]
    refine (mul_le_mul hst' h (by positivity) (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_one (by positivity : 0 < u ^ 3)]
    have ht : 11 ≤ u ^ 2 := by change 10000 ≤ u at hu; nlinarith only [hu]
    nlinarith only [mul_le_mul_of_nonneg_left ht hu0.le]
  exact ⟨H, stages, cutoff, rfl, le_rfl, hCost, hReduction, hErr⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.PreparedRetention
noncomputable section
open Filter
open scoped BigOperators Classical
namespace LocallyRamsey
theorem prepared_capped_retention :
    ∀ᶠ n : ℕ in atTop,
      let r := target n
      let R : ℝ := r
      let a := samplingRatio r
      let b := largeCliqueOrder r
      let u := Real.log R
      let limit := ⌈(n : ℝ) ^ (1 / 40 : ℝ)⌉₊
      let γ := overlapQuota r
      let D := overlapDegree r
      ∀ (G : SimpleGraph (Fin n)) (V₀ : Finset (Fin n)) (family : Finset (Fin n) → Prop)
        (μ : FiniteLaw (Finset (Fin n))) (K : ℕ) (p : ℝ),
        R / (2 * u ^ 10) ≤ (K : ℝ) → (K : ℝ) ≤ R / u ^ 10 →
        0 < p → p ≤ 16 * u ^ 6 / R ^ 2 →
        (∀ A : Finset (Fin n), A ⊆ V₀ → limit ≤ A.card →
          ∃ C : Finset (Fin n), C ⊆ A ∧ C.card = b ∧ family C) →
        (∀ C, family C → G.IsClique (C : Set (Fin n))) →
        (∀ C : Fin K → Finset (Fin n), (∀ j, C j ⊆ V₀ ∧ (C j).card = b ∧ family (C j)) →
          (Pairwise fun i j => Disjoint (C i) (C j)) →
          (1 / (40 * a)) * K ≤ μ.mean (fun S =>
            (independenceOrder G (S ∩ Finset.univ.biUnion C) : ℝ))) →
        ∀ B : Finset (Fin n), B ⊆ V₀ → (n : ℝ) ^ (1 / 7 : ℝ) ≤ B.card →
        ∃ ν : Finset (Fin n) → FiniteLaw (Finset (Fin n)),
          (∀ S F, 0 < (ν S).prob F → F ⊆ B ∧ F ⊆ S ∧
            ∀ x ∈ F, ((neighborsIn G F x).card : ℝ) ≤
              (F.card + R⁻¹ ^ 3 * (S ∩ B).card) / D) ∧
          (∀ x ∈ B, (μ.staged ν).event (fun z => x ∈ z.2) ≤ γ * p) ∧
          (B.filter (fun x => (μ.staged ν).event (fun z => x ∈ z.2) < γ * p)).card ≤
            ⌊(B.card : ℝ) * R⁻¹ ^ 4⌋₊ := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrT : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  have hLog := (isLittleO_log_rpow_rpow_atTop 12 (by norm_num : (0 : ℝ) < 1 / 2)).eventuallyLE
  have h12 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7 - 1 / 20 - 1 / 40)).comp hN
  filter_upwards [eventually_gt_atTop (0 : ℕ), target_tendsto_atTop.eventually_ge_atTop 200000,
    (Real.tendsto_log_atTop.comp hrT).eventually_ge_atTop 10000, sampling_ratio_bounds,
    overlap_sampling_parameter_bounds, hrT.eventually hLog,
    eventually_target_pow_le_graph_rpow 13 (by norm_num : (0 : ℝ) < 1 / 7),
    eventually_target_pow_le_graph_rpow 4 (by norm_num : (0 : ℝ) < 1 / 20),
    h12.eventually_ge_atTop 4] with n hn hr hu hratio hOverlap hPow h13 h4 hN12
  intro r R a b u limit γ D G V₀ family μ K p hKlo hKhi hp hpHi hSupply hClique hSample B hBV hB
  let N : ℝ := n
  have hn0 : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hn1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.one_le_of_lt hn
  have hr' : (200000 : ℝ) ≤ R := by dsimp [R, r]; exact_mod_cast hr
  have hr0 : 0 < R := by linarith
  have hu0 : 0 < u := by change 10000 ≤ u at hu; linarith
  have ha0 : 0 < a := zero_lt_one.trans_le hratio.1
  have hb : 0 < b := by
    by_contra! hb
    have hz : b = 0 := by omega
    have h' : (1 : ℝ) ≤ (lowerTestSize r : ℝ) / (R * (b : ℝ)) := hratio.1
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (by simpa only [hz, Nat.cast_zero, mul_zero, div_zero] using h')
  have hBu : (b : ℝ) ≤ R ^ 2 / (24000 * u) := Nat.floor_le (by positivity)
  have hK : 0 < K := by
    exact_mod_cast (show (0 : ℝ) < K from (by positivity : 0 < R / (2 * u ^ 10)).trans_le hKlo)
  have hPow' : u ^ 12 ≤ Real.sqrt R := by
    change ‖u ^ (12 : ℝ)‖ ≤ ‖R ^ (1 / 2 : ℝ)‖ at hPow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _),
      show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hPow
    rwa [Real.sqrt_eq_rpow]
  let sc := retention_scales_of_bounds hr' hu hratio.1 hratio.2 hPow' hKlo hKhi hb hBu hp hpHi (h13.trans hB)
  have hSc : 2 * (limit : ℝ) ≤ (B.card : ℝ) * R⁻¹ ^ 4 := by
    have hT : N ^ (1 / 7 - 1 / 20 : ℝ) ≤ (B.card : ℝ) * R⁻¹ ^ 4 := by
      rw [Real.rpow_sub hn0, inv_pow, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ N ^ (1 / 7 : ℝ))
        (by positivity : 0 < R ^ 4) h4).trans (div_le_div_of_nonneg_right hB (by positivity))
    have hL : (limit : ℝ) ≤ 2 * N ^ (1 / 40 : ℝ) := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ N ^ (1 / 40 : ℝ) by positivity)
      linarith only [h, Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 40)]
    change (4 : ℝ) ≤ N ^ (1 / 7 - 1 / 20 - 1 / 40 : ℝ) at hN12
    have hh := mul_le_mul_of_nonneg_right hN12 (show 0 ≤ N ^ (1 / 40 : ℝ) by positivity)
    rw [← Real.rpow_add hn0, sub_add_cancel] at hh
    linarith only [hT, hL, hh]
  have hPack (A : Finset (Fin n)) (hAB : A ⊆ B) (hA : sc.cutoff < A.card) :
      ∃ pack : Finset (Finset (Fin n)),
        (∀ C ∈ pack, C ⊆ A ∧ C.card = b ∧ family C) ∧
        (pack : Set (Finset (Fin n))).Pairwise Disjoint ∧
        (A.card : ℝ) / 2 ≤ (pack.card : ℝ) * b := by
    have hA' : 2 * limit ≤ A.card := by
      have hT : (B.card : ℝ) * R⁻¹ ^ 4 < (sc.cutoff : ℝ) + 1 := by
        rw [sc.cutoff_eq]
        exact Nat.lt_floor_add_one _
      have hC : (sc.cutoff : ℝ) + 1 ≤ A.card := by exact_mod_cast Nat.succ_le_of_lt hA
      have h : 2 * (limit : ℝ) ≤ A.card := (hSc.trans hT.le).trans hC
      exact_mod_cast h
    obtain ⟨pack, hF, hDis, hLeft⟩ :=
      exists_packing (U := A) (d := limit) hb family (fun X hX => hSupply X (hX.trans (hAB.trans hBV)))
    let covered := pack.biUnion id
    have hCover : covered ⊆ A := by
      intro x hx
      obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
      exact (hF P hP).1 hxP
    have hCard : (covered.card : ℝ) = (pack.card : ℝ) * b := by
      have he : covered.card = pack.card * b := by
        change (pack.biUnion (fun P => P)).card = _
        rw [Finset.card_biUnion hDis]
        trans ∑ _P ∈ pack, b
        · exact Finset.sum_congr rfl (fun P hP => (hF P hP).2.1)
        · simp
      exact_mod_cast he
    have hSub : ((A \ covered).card : ℝ) + covered.card = A.card := by
      rw [Finset.card_sdiff_of_subset hCover]
      exact_mod_cast Nat.sub_add_cancel (Finset.card_le_card hCover)
    have hLeft' : ((A \ covered).card : ℝ) < limit := by exact_mod_cast hLeft
    have hA'' : 2 * (limit : ℝ) ≤ A.card := by exact_mod_cast hA'
    exact ⟨pack, hF, hDis, by linarith only [hCard, hSub, hLeft', hA'']⟩
  have hD : 1 < D := hOverlap.1
  have hγ : 0 < γ := hOverlap.2.1
  obtain ⟨ν, hSup, hProb, hExc⟩ := exists_retention_rule_from_sampler G μ id B hb hK
    family hClique hPack (by positivity : 0 ≤ (K : ℝ) / (40 * a)) (mul_nonneg hγ.le hp.le)
    (by positivity : 0 < 1 / (500 * a * (b : ℝ))) hD
    (by positivity : 0 < R⁻¹ ^ 3) (by positivity : 0 ≤ (K : ℝ) / (40 * a) / 10)
    sc.hH (fun C hC hDis => by
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, id_eq] using
        hSample C (fun j => ⟨(hC j).1.trans hBV, (hC j).2⟩) hDis) sc.error sc.reduction sc.cost
  exact ⟨ν, hSup, hProb, hExc.trans_eq sc.cutoff_eq⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.CompanionGroups
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {J : Type*} [DecidableEq J]
theorem card_groups_meeting_le (U F : Finset J) (hFU : F ⊆ U) {k : ℕ} (hk : 0 < k) :
    (((U.powersetCard k).filter (fun I => ¬Disjoint I F)).card) * U.card ≤
      F.card * k * (U.powersetCard k).card := by
  classical
  let through (x : J) := (U.powersetCard k).filter (fun I => x ∈ I)
  have hsub : (U.powersetCard k).filter (fun I => ¬Disjoint I F) ⊆ F.biUnion through := by
    intro I hI
    obtain ⟨hIU, hIF⟩ := Finset.mem_filter.mp hI
    obtain ⟨x, hxI, hxF⟩ := Finset.not_disjoint_iff.mp hIF
    exact Finset.mem_biUnion.mpr ⟨x, hxF, Finset.mem_filter.mpr ⟨hIU, hxI⟩⟩
  have hcount : ((U.powersetCard k).filter (fun I => ¬Disjoint I F)).card ≤
      F.card * (U.card - 1).choose (k - 1) := by
    refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq ?_
    calc
      _ = ∑ _x ∈ F, (U.card - 1).choose (k - 1) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hsingleton : ({x} : Finset J) ⊆ U := Finset.singleton_subset_iff.mpr (hFU hx)
        change ((U.powersetCard k).filter (fun I => x ∈ I)).card = _
        simpa only [Finset.singleton_subset_iff, Finset.card_singleton] using
          Finset.card_filter_powersetCard_subset {x} U k hsingleton (by simp; omega)
      _ = _ := by simp
  have h := Nat.choose_mul (n := U.card) (k := k) (s := 1) (by omega)
  rw [Nat.choose_one_right, Nat.choose_one_right] at h
  calc
    _ ≤ (F.card * (U.card - 1).choose (k - 1)) * U.card := Nat.mul_le_mul_right _ hcount
    _ = F.card * (U.card * (U.card - 1).choose (k - 1)) := by ring
    _ = _ := by rw [← h, Finset.card_powersetCard]; ring
theorem card_groups_avoiding_ge (U F : Finset J) (hFU : F ⊆ U) {k : ℕ} (hk : 0 < k)
    (hs : 2 * F.card * k ≤ U.card) :
    (U.powersetCard k).card ≤ 2 * ((U.powersetCard k).filter (fun I => Disjoint I F)).card := by
  classical
  by_cases hU : U = ∅
  · simp [hU, Nat.choose_eq_zero_of_lt hk]
  have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
  let Z := U.powersetCard k
  let bad := Z.filter (fun I => ¬Disjoint I F)
  let good := Z.filter (fun I => Disjoint I F)
  have hpart : good.card + bad.card = Z.card := Finset.card_filter_add_card_filter_not _
  have hbad : 2 * bad.card ≤ Z.card := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ = 2 * (bad.card * U.card) := by ring
      _ ≤ 2 * (F.card * k * Z.card) := Nat.mul_le_mul_left _ (card_groups_meeting_le U F hFU hk)
      _ = (2 * F.card * k) * Z.card := by ring
      _ ≤ U.card * Z.card := Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  change Z.card ≤ 2 * good.card
  omega
theorem mean_groups_through_avoiding_le (U F : Finset J) {i : J} (hi : i ∈ U)
    (hF : F ⊆ U.erase i) {q : ℕ} (hq : 2 ≤ q) (hqU : q ≤ U.card)
    (hs : 2 * F.card * (q - 1) ≤ (U.erase i).card)
    (f : Finset J → ℝ) (hf : ∀ I, 0 ≤ f I) :
    let all := U.powersetCard q
    let allowed := all.filter (fun I => i ∈ I ∧ Disjoint I F)
    (∑ I ∈ allowed, f I) / allowed.card ≤
      (2 * (U.card : ℝ) / q) * ((∑ I ∈ all, f I) / all.card) := by
  classical
  intro all allowed
  let reduced := ((U.erase i).powersetCard (q - 1)).filter (fun I => Disjoint I F)
  have hiF : i ∉ F := fun h => (Finset.mem_erase.mp (hF h)).1 rfl
  have hImage : allowed = reduced.image (insert i) := by
    ext I
    simp only [allowed, all, reduced, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hIU, hIq⟩, hii, hIF⟩
      refine ⟨I.erase i, ⟨⟨?_, ?_⟩, hIF.mono_left (Finset.erase_subset _ _)⟩,
        Finset.insert_erase hii⟩
      · exact fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hIU (Finset.mem_erase.mp hx).2⟩
      · rw [Finset.card_erase_of_mem hii, hIq]
    · rintro ⟨I, ⟨⟨hI, hIc⟩, hd⟩, rfl⟩
      have hiI : i ∉ I := fun h => (Finset.mem_erase.mp (hI h)).1 rfl
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hi, hI.trans (Finset.erase_subset _ _)⟩, ?_⟩,
        Finset.mem_insert_self _ _, ?_⟩
      · rw [Finset.card_insert_of_notMem hiI, hIc]
        omega
      · exact Finset.disjoint_insert_left.mpr ⟨hiF, hd⟩
  have hInj : Set.InjOn (insert i) (reduced : Set (Finset J)) := by
    intro A hA B hB hab
    have hno (C : Finset J) (hC : C ∈ reduced) : i ∉ C := fun hx =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ((Finset.mem_filter.mp hC).1)).1 hx)).1 rfl
    have h := congrArg (fun I : Finset J => I.erase i) hab
    simpa [Finset.erase_insert, hno A hA, hno B hB] using h
  have hcard := card_groups_avoiding_ge (U.erase i) F hF (by omega : 0 < q - 1) hs
  have hcardEq : allowed.card = reduced.card := by rw [hImage, Finset.card_image_of_injOn hInj]
  rw [hcardEq]
  have hcoef : (all.card : ℝ) * q ≤ 2 * (U.card : ℝ) * reduced.card := by
    have hMul := Nat.choose_mul (n := U.card) (k := q) (s := 1) (by omega)
    rw [Nat.choose_one_right, Nat.choose_one_right, ← Finset.card_powersetCard, ← Finset.card_erase_of_mem hi,
      ← Finset.card_powersetCard] at hMul
    have hR : all.card * q ≤ 2 * U.card * reduced.card :=
      hMul.le.trans (Nat.mul_le_mul_left _ hcard) |>.trans_eq (by ring)
    exact_mod_cast hR
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hallpos : (0 : ℝ) < all.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr hqU)
  have hredpos : (0 : ℝ) < reduced.card := by
    have hn : 0 < (U.erase i).card.choose (q - 1) := Nat.choose_pos (by
      rw [Finset.card_erase_of_mem hi]; omega)
    rw [Finset.card_powersetCard] at hcard
    change (U.erase i).card.choose (q - 1) ≤ 2 * reduced.card at hcard
    exact_mod_cast (show 0 < reduced.card by omega)
  have hsum : ∑ I ∈ allowed, f I ≤ ∑ I ∈ all, f I :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun I _ _ => hf I)
  have hnonneg : 0 ≤ ∑ I ∈ all, f I := Finset.sum_nonneg fun I _ => hf I
  calc
    _ ≤ (∑ I ∈ all, f I) / reduced.card := div_le_div_of_nonneg_right hsum hredpos.le
    _ = ((all.card : ℝ) / reduced.card) * ((∑ I ∈ all, f I) / all.card) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hredpos hqpos).mpr hcoef)
      (div_nonneg hnonneg hallpos.le)
end LocallyRamsey
end

-- LocallyRamsey.Lower.GroupCollisions
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
private theorem choose_ratio_le (n q k : ℕ) (hqn : q ≤ n) (hkn : k ≤ q)
    (hn : 0 < n) :
    (q.choose k : ℝ) ≤ (n.choose k : ℝ) * ((q : ℝ) / n) ^ k := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hkq : k ≤ q := by omega
    have hkn' : k ≤ n := hkq.trans hqn
    have hqn' : (q : ℝ) ≤ n := by exact_mod_cast hqn
    have h : ((q - k : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) * ((q : ℝ) / n) := by
      rw [Nat.cast_sub hkq, Nat.cast_sub hkn', ← mul_div_assoc, le_div_iff₀ hn']
      nlinarith only [mul_le_mul_of_nonneg_right hqn' (Nat.cast_nonneg k)]
    have hchoose (a : ℕ) : (a.choose (k + 1) : ℝ) * (k + 1) = a.choose k * (a - k : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq a k
    apply (mul_le_mul_iff_of_pos_right (show (0 : ℝ) < k + 1 by positivity)).mp
    rw [hchoose q]
    calc
      _ ≤ ((n.choose k : ℝ) * ((q : ℝ) / n) ^ k) * (q - k : ℕ) :=
        mul_le_mul_of_nonneg_right (ih hkq) (by positivity)
      _ ≤ ((n.choose k : ℝ) * ((q : ℝ) / n) ^ k) * ((n - k : ℕ) * ((q : ℝ) / n)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = ((n.choose k : ℝ) * (n - k : ℕ)) * ((q : ℝ) / n) ^ (k + 1) := by rw [pow_succ]; ring
      _ = _ := by rw [← hchoose n]; ring
variable {I : Type*} [DecidableEq I]
theorem event_uniform_group_contains_le (U A : Finset I) (hU : U.Nonempty)
    (hAU : A ⊆ U) {q : ℕ} (hq : q ≤ U.card)
    [Nonempty ↥(U.powersetCard q)] :
    (FiniteLaw.uniform ↥(U.powersetCard q)).event (fun J => A ⊆ J.val) ≤
      ((q : ℝ) / U.card) ^ A.card := by
  classical
  rw [uniform_vertex_event (U.powersetCard q) (Finset.powersetCard_nonempty.mpr hq)]
  by_cases ha : A.card ≤ q
  · rw [Finset.card_filter_powersetCard_subset A U q hAU ha, Finset.card_powersetCard]
    have h1 := Nat.choose_mul (n := U.card) (k := q) (s := A.card) ha
    have h2 : ((U.card.choose q : ℕ) : ℝ) * q.choose A.card =
        (U.card.choose A.card : ℝ) * (U.card - A.card).choose (q - A.card) := by
      exact_mod_cast h1
    have h0 : (0 : ℝ) < U.card.choose q := by exact_mod_cast Nat.choose_pos hq
    have hA0 : (0 : ℝ) < U.card.choose A.card := by exact_mod_cast Nat.choose_pos (ha.trans hq)
    have he : ((U.card - A.card).choose (q - A.card) : ℝ) / U.card.choose q =
        (q.choose A.card : ℝ) / U.card.choose A.card := by
      exact (div_eq_div_iff h0.ne' hA0.ne').mpr (by linarith only [h2])
    rw [he, div_le_iff₀ hA0, mul_comm]
    exact choose_ratio_le U.card q A.card hq ha hU.card_pos
  · have he : ((U.powersetCard q).filter (fun J => A ⊆ J)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro J hj
      obtain ⟨hJ, hAJ⟩ := Finset.mem_filter.mp hj
      have hc := Finset.card_le_card hAJ
      rw [(Finset.mem_powersetCard.mp hJ).2] at hc
      exact ha hc
    rw [he, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
theorem mean_exp_uniform_group_le (U : Finset I) (hU : U.Nonempty) {q : ℕ} (hq : q ≤ U.card)
    [Nonempty ↥(U.powersetCard q)] (X : I → ℝ)
    (hX : ∀ i ∈ U, X i ∈ Set.Icc (0 : ℝ) 1) :
    (FiniteLaw.uniform ↥(U.powersetCard q)).mean (fun J => Real.exp (∑ x ∈ J.val, X x)) ≤
      Real.exp ((Real.exp 1 - 1) * ((q : ℝ) / U.card) * ∑ x ∈ U, X x) := by
  classical
  let μ := FiniteLaw.uniform ↥(U.powersetCard q)
  let p := (q : ℝ) / U.card
  let a (x : I) := Real.exp (X x) - 1
  have ha (i : I) (hi : i ∈ U) : 0 ≤ a i := by
    simpa only [a, sub_nonneg, ← Real.exp_zero] using Real.exp_le_exp.mpr (hX i hi).1
  have he (J : ↥(U.powersetCard q)) :
      Real.exp (∑ x ∈ J.val, X x) =
        ∑ A ∈ U.powerset, (if A ⊆ J.val then ∏ x ∈ A, a x else 0) := by
    rw [Real.exp_sum, ← Finset.sum_filter]
    have hJ := (Finset.mem_powersetCard.mp J.property).1
    have hEq : U.powerset.filter (fun A => A ⊆ J.val) = J.val.powerset := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨And.right, fun h => ⟨h.trans hJ, h⟩⟩
    rw [hEq, ← Finset.prod_one_add]
    exact Finset.prod_congr rfl (fun x _ => by dsimp [a]; ring)
  simp_rw [he]
  rw [μ.mean_sum]
  have hterm (A : Finset I) (hA : A ∈ U.powerset) :
      μ.mean (fun J => if A ⊆ J.val then ∏ x ∈ A, a x else 0) ≤
        ∏ x ∈ A, (p * a x) := by
    have hAU := Finset.mem_powerset.mp hA
    have hfun : (fun J : ↥(U.powersetCard q) => if A ⊆ J.val then ∏ x ∈ A, a x else 0) =
        fun J => (∏ x ∈ A, a x) * (if A ⊆ J.val then 1 else 0) := by
      ext J
      split <;> simp_all
    rw [hfun, μ.mean_mul_const, μ.mean_indicator, Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
    exact mul_le_mul_of_nonneg_right (event_uniform_group_contains_le U A hU hAU hq)
      (Finset.prod_nonneg fun x hx => ha x (hAU hx))
  calc
    _ ≤ ∑ A ∈ U.powerset, ∏ x ∈ A, (p * a x) := Finset.sum_le_sum hterm
    _ = ∏ x ∈ U, (1 + p * a x) := (Finset.prod_one_add _).symm
    _ ≤ ∏ x ∈ U, Real.exp (p * a x) :=
      Finset.prod_le_prod₀ (fun x hx => by
        have hh : 0 ≤ p * a x := mul_nonneg (by dsimp [p]; positivity) (ha x hx)
        linarith only [hh]) (fun x _ => by linarith [Real.add_one_le_exp (p * a x)])
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      apply Real.exp_le_exp.mpr
      have hp : 0 ≤ p := by dsimp [p]; positivity
      rw [mul_comm (Real.exp 1 - 1) p, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun x hx => by
        have hb := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1)
          (sub_nonneg.mpr (hX x hx).2) (hX x hx).1 (by ring : 1 - X x + X x = 1)
        norm_num [smul_eq_mul] at hb
        dsimp [a]
        linarith only [hb])
def cappedCollisionScore (d : ℕ) {Ω : Type*} (draw : Ω → Finset I) :
    (n : ℕ) → (I → ℕ) → (Fin n → Ω) → ℝ
  | 0, _, _ => 0
  | n + 1, count, ω => (∑ x ∈ draw (ω 0), (min d (count x) : ℝ)) +
      cappedCollisionScore d draw n
        (fun x => count x + if x ∈ draw (ω 0) then 1 else 0) (fun i => ω i.succ)
theorem event_capped_collisions_ge_le (U : Finset I) (hU : U.Nonempty) {q : ℕ}
    (hq : q ≤ U.card) [Nonempty ↥(U.powersetCard q)] (r d : ℕ) (hd : 0 < d)
    (T : ℝ) :
    let μ := FiniteLaw.uniform ↥(U.powersetCard q)
    (FiniteLaw.product (fun _ : Fin r => μ)).event (fun ω =>
      T ≤ cappedCollisionScore d Subtype.val r (fun _ => 0) ω) ≤
      Real.exp ((Real.exp 1 - 1) * ((q : ℝ) / U.card) * ((r : ℝ) * q / d) * r - T / d) := by
  classical
  intro μ
  let p := (q : ℝ) / U.card
  let c := (Real.exp 1 - 1) * p * ((r : ℝ) * q / d)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hmoment (n : ℕ) (count : I → ℕ)
      (hcount : (∑ x ∈ U, count x) + n * q ≤ r * q) :
      (FiniteLaw.product (fun _ : Fin n => μ)).mean (fun ω =>
        Real.exp (cappedCollisionScore d Subtype.val n count ω / d)) ≤ Real.exp (c * n) := by
    induction n generalizing count with
    | zero => simp [cappedCollisionScore, FiniteLaw.mean_const]
    | succ n ih =>
      rw [FiniteLaw.mean_split_first]
      let more (J : ↥(U.powersetCard q)) := fun x : I => count x + if x ∈ J.val then 1 else 0
      let X (x : I) := (min d (count x) : ℝ) / d
      have hrange (x : I) (_ : x ∈ U) : X x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp [X]; positivity, (div_le_one hd').mpr (by exact_mod_cast min_le_left d (count x))⟩
      have hn (J : ↥(U.powersetCard q)) : (∑ x ∈ U, more J x) + n * q ≤ r * q := by
        have hJ := (Finset.mem_powersetCard.mp J.property)
        have hsum : (∑ x ∈ U, if x ∈ J.val then 1 else 0) = q := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hJ.1]
          simp [hJ.2]
        simp only [more, Finset.sum_add_distrib, hsum]
        rw [Nat.succ_mul] at hcount
        omega
      have hx : ∑ x ∈ U, X x ≤ (r : ℝ) * q / d := by
        simp only [X, ← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ hd'.le
        have hreal : (∑ x ∈ U, (count x : ℝ)) ≤ (r : ℝ) * q := by
          exact_mod_cast (show (∑ x ∈ U, count x) ≤ r * q by omega)
        exact (Finset.sum_le_sum fun x _ => by exact_mod_cast min_le_right d (count x)).trans hreal
      have hrow : μ.mean (fun J => Real.exp (∑ x ∈ J.val, X x)) ≤ Real.exp c := by
        refine (mean_exp_uniform_group_le U hU hq X hrange).trans (Real.exp_le_exp.mpr ?_)
        have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
        exact mul_le_mul_of_nonneg_left hx (mul_nonneg he hp)
      have hpoint (J : ↥(U.powersetCard q)) :
          (FiniteLaw.product (fun _ : Fin n => μ)).mean (fun ω =>
            Real.exp (cappedCollisionScore d Subtype.val (n + 1) count (Fin.cons J ω) / d)) ≤
          Real.exp (c * n) * Real.exp (∑ x ∈ J.val, X x) := by
        simp only [cappedCollisionScore, Fin.cons_zero, Fin.cons_succ, add_div, Real.exp_add, Finset.sum_div]
        rw [FiniteLaw.mean_mul_const, mul_comm]
        exact mul_le_mul_of_nonneg_right (ih (more J) (hn J)) (Real.exp_pos _).le
      refine (μ.mean_mono hpoint).trans ?_
      rw [μ.mean_mul_const, Nat.cast_succ, mul_add, mul_one, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le
  let ν := FiniteLaw.product (fun _ : Fin r => μ)
  let F (ω : Fin r → ↥(U.powersetCard q)) :=
    Real.exp (cappedCollisionScore d Subtype.val r (fun _ => 0) ω / d)
  refine (ν.event_mono (Q := fun ω => Real.exp (T / d) ≤ F ω) (fun ω hω =>
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hω hd'.le))).trans ?_
  refine (ν.event_ge_le (fun ω => (Real.exp_pos _).le) (Real.exp_pos (T / d))).trans ?_
  refine (div_le_div_of_nonneg_right (hmoment r (fun _ => 0) (by simp))
    (Real.exp_pos (T / d)).le).trans_eq ?_
  rw [← Real.exp_sub]
def groupOccurrences {Ω : Type*} {n : ℕ} (draw : Ω → Finset I)
    (ω : Fin n → Ω) (x : I) : ℕ :=
  ∑ i, if x ∈ draw (ω i) then 1 else 0
def groupCollisionCount {Ω : Type*} {n : ℕ} (draw : Ω → Finset I)
    (ω : Fin n → Ω) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else ((draw (ω i) ∩ draw (ω j)).card : ℝ)
private theorem sum_indicator_mem (A B : Finset I) :
    (∑ x ∈ A, if x ∈ B then (1 : ℝ) else 0) = ((A ∩ B).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  simp
theorem twice_cappedCollisionScore_eq {Ω : Type*} (draw : Ω → Finset I) (d n : ℕ)
    (ω : Fin n → Ω) (count : I → ℕ)
    (hcap : ∀ x, count x + groupOccurrences draw ω x ≤ d) :
    2 * cappedCollisionScore d draw n count ω =
      groupCollisionCount draw ω + 2 * ∑ i, ∑ x ∈ draw (ω i), (count x : ℝ) := by
  induction n generalizing count with
  | zero => simp [cappedCollisionScore, groupCollisionCount]
  | succ n ih =>
    let tail (i : Fin n) := ω i.succ
    let more (x : I) := count x + if x ∈ draw (ω 0) then 1 else 0
    have hocc (x : I) : groupOccurrences draw ω x =
        (if x ∈ draw (ω 0) then 1 else 0) + groupOccurrences draw tail x := by
      simp only [groupOccurrences, Fin.sum_univ_succ, tail]
    have htail (x : I) : more x + groupOccurrences draw tail x ≤ d := by
      have hc := hcap x
      rwa [hocc, ← add_assoc] at hc
    have hd (x : I) : min (d : ℝ) (count x : ℝ) = (count x : ℝ) := by
      apply min_eq_right
      exact_mod_cast (Nat.le_add_right _ _).trans (hcap x)
    have hp : groupCollisionCount draw ω =
        groupCollisionCount draw tail + 2 * ∑ j : Fin n, ((draw (tail j) ∩ draw (ω 0)).card : ℝ) := by
      unfold groupCollisionCount
      rw [Fin.sum_univ_succ]
      simp only [Fin.sum_univ_succ, Fin.succ_ne_zero, fun i => Ne.symm (Fin.succ_ne_zero i),
        Fin.succ_inj, ite_false, ite_true, eq_self]
      rw [Finset.sum_add_distrib]
      simp_rw [Finset.inter_comm (draw (ω 0))]
      simp only [tail, zero_add]
      ring
    have hb : (∑ i : Fin n, ∑ x ∈ draw (tail i), (more x : ℝ)) =
        (∑ i : Fin n, ∑ x ∈ draw (tail i), (count x : ℝ)) +
          ∑ i : Fin n, ((draw (tail i) ∩ draw (ω 0)).card : ℝ) := by
      simp only [more, Nat.cast_add, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact sum_indicator_mem _ _
    change 2 * ((∑ x ∈ draw (ω 0), (min d (count x) : ℝ)) +
      cappedCollisionScore d draw n more tail) = _
    simp only [hd]
    rw [mul_add, ih tail more htail, hp, hb, Fin.sum_univ_succ]
    change _ = _ + 2 * ((∑ x ∈ draw (ω 0), (count x : ℝ)) +
      (∑ i : Fin n, ∑ x ∈ draw (tail i), (count x : ℝ)))
    ring
namespace FiniteLaw
private theorem event_eq_outcome {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (x : Ω) :
    μ.event (fun y => y = x) = μ.prob x := by
  classical
  rw [← μ.mean_indicator]
  simp [mean, mul_ite, Finset.sum_ite_eq']
theorem map_product_injective {Ω J K : Type*} [Fintype Ω] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] (μ : FiniteLaw Ω) (f : K → J) (hf : Function.Injective f) :
    (product (fun _ : J => μ)).map (fun ω => ω ∘ f) =
      product (fun _ : K => μ) := by
  classical
  let ν := product (fun _ : J => μ)
  let τ := product (fun _ : K => μ)
  let proj (ω : J → Ω) := ω ∘ f
  have heq (w : K → Ω) : (ν.map proj).prob w = τ.prob w := by
    rw [← event_eq_outcome (ν.map proj), ν.event_map]
    let P (j : J) (x : Ω) := ∀ k, f k = j → x = w k
    have hP : (fun ω => (proj ω = w)) = fun ω => ∀ k, P (f k) (ω (f k)) := by
      ext ω
      constructor
      · intro hw k l hl
        have h : k = l := (hf hl).symm
        subst l
        exact congrFun hw k
      · exact fun h => funext (fun k => h k k rfl)
    change ν.event (fun ω => proj ω = w) = _
    rw [hP, event_all_at_injective (fun _ : J => μ) f hf P]
    change (∏ k, μ.event (P (f k))) = ∏ k, μ.prob (w k)
    refine Finset.prod_congr rfl (fun k _ => ?_)
    have hp : P (f k) = fun y => y = w k := by
      ext y
      exact ⟨fun h => h k rfl, fun h l hl => hf hl ▸ h⟩
    rw [hp, event_eq_outcome]
  change ν.map proj = τ
  have extLaw (a b : FiniteLaw (K → Ω)) (hp : a.prob = b.prob) : a = b := by
    cases a
    cases b
    congr
  exact extLaw _ _ (funext heq)
theorem event_injective_projection {Ω J K : Type*} [Fintype Ω] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] (μ : FiniteLaw Ω) (f : K → J) (hf : Function.Injective f)
    (E : (K → Ω) → Prop) :
    (product (fun _ : J => μ)).event (fun ω => E (ω ∘ f)) =
      (product (fun _ : K => μ)).event E := by
  rw [← map_product_injective μ f hf, event_map]
  rfl
theorem mean_injective_projection {Ω J K : Type*} [Fintype Ω] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] (μ : FiniteLaw Ω) (f : K → J) (hf : Function.Injective f)
    (X : (K → Ω) → ℝ) :
    (product (fun _ : J => μ)).mean (fun ω => X (ω ∘ f)) =
      (product (fun _ : K => μ)).mean X := by
  rw [← map_product_injective μ f hf, mean_map]
  rfl
end FiniteLaw
theorem event_many_shared_positions {I : Type*} [DecidableEq I]
    (U : Finset I) (hU : U.Nonempty) {q : ℕ} (hq : q ≤ U.card)
    [Nonempty ↥(U.powersetCard q)] (N r d : ℕ) (hd : 0 < d) (T : ℝ) :
    let μ := FiniteLaw.uniform ↥(U.powersetCard q)
    (FiniteLaw.product (fun _ : Fin N => μ)).event (fun ω =>
      ∃ f : Fin r → Fin N, Function.Injective f ∧
        2 * T ≤ groupCollisionCount Subtype.val (ω ∘ f)) ≤
      U.card * Real.exp ((N : ℝ) * ((q : ℝ) / U.card) - Real.log 2 * d) +
        (N : ℝ) ^ r * Real.exp ((Real.exp 1 - 1) * ((q : ℝ) / U.card) *
          ((r : ℝ) * q / d) * r - T / d) := by
  classical
  intro μ
  let ν := FiniteLaw.product (fun _ : Fin N => μ)
  let tooOften (x : ↥U) (ω : Fin N → ↥(U.powersetCard q)) :=
    d < groupOccurrences Subtype.val ω x.val
  let heavy (ω : Fin N → ↥(U.powersetCard q)) := ∃ x, tooOften x ω
  let tooMany (f : Fin r → Fin N) (ω : Fin N → ↥(U.powersetCard q)) :=
    Function.Injective f ∧ T ≤ cappedCollisionScore d Subtype.val r (fun _ => 0) (ω ∘ f)
  have hcap (x : ↥U) : ν.event (tooOften x) ≤
      Real.exp ((N : ℝ) * ((q : ℝ) / U.card) - Real.log 2 * d) := by
    let X (_ : Fin N) (J : ↥(U.powersetCard q)) := if x.val ∈ J.val then (1 : ℝ) else 0
    have hx (i : Fin N) : μ.mean (X i) ≤ ((q : ℝ) / U.card) := by
      simp only [X, μ.mean_indicator]
      have ha := event_uniform_group_contains_le U {x.val} hU
        (Finset.singleton_subset_iff.mpr x.property) hq
      simpa only [Finset.singleton_subset_iff, Finset.card_singleton, pow_one] using ha
    refine (ν.event_mono (Q := fun ω => (d : ℝ) ≤ ∑ i, X i (ω i)) ?_).trans ?_
    · intro ω hw
      have hn : d ≤ groupOccurrences Subtype.val ω x.val := (Nat.le_of_lt hw)
      simpa only [groupOccurrences, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one] using
        (show (d : ℝ) ≤ (groupOccurrences Subtype.val ω x.val : ℝ) by exact_mod_cast hn)
    · refine (FiniteLaw.prob_sum_ge_le (fun _ : Fin N => μ) X (fun i J => by
          dsimp [X]; split <;> norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2)) d).trans ?_
      rw [Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
      exact (Finset.sum_le_sum (fun i _ => hx i)).trans_eq (by simp)
  have hHeavy : ν.event heavy ≤ U.card * Real.exp ((N : ℝ) * ((q : ℝ) / U.card) - Real.log 2 * d) := by
    refine (ν.event_exists_le_sum tooOften).trans ?_
    exact (Finset.sum_le_sum (fun x _ => hcap x)).trans_eq (by simp)
  have hMany (f : Fin r → Fin N) : ν.event (tooMany f) ≤
      Real.exp ((Real.exp 1 - 1) * ((q : ℝ) / U.card) * ((r : ℝ) * q / d) * r - T / d) := by
    by_cases hf : Function.Injective f
    · simp only [tooMany, hf, true_and, ν]
      rw [FiniteLaw.event_injective_projection μ f hf
        (fun ω => T ≤ cappedCollisionScore d Subtype.val r (fun _ => 0) ω)]
      exact event_capped_collisions_ge_le U hU hq r d hd T
    · rw [← ν.mean_indicator]
      simp only [tooMany, hf, false_and, ite_false, ν.mean_const]
      exact (Real.exp_pos _).le
  have hsub (ω : Fin N → ↥(U.powersetCard q))
      (hw : ∃ f : Fin r → Fin N, Function.Injective f ∧
        2 * T ≤ groupCollisionCount Subtype.val (ω ∘ f)) : heavy ω ∨ ∃ f, tooMany f ω := by
    by_cases hh : heavy ω
    · exact Or.inl hh
    · obtain ⟨f, hf, hTf⟩ := hw
      have htotal (x : I) : groupOccurrences Subtype.val ω x ≤ d := by
        by_cases hx : x ∈ U
        · exact le_of_not_gt (fun h => hh ⟨⟨x, hx⟩, h⟩)
        · have hn (i : Fin N) : x ∉ (ω i).val :=
            fun hi => hx ((Finset.mem_powersetCard.mp (ω i).property).1 hi)
          simp [groupOccurrences, hn]
      have hsmall (x : I) :
          (fun _ : I => (0 : ℕ)) x + groupOccurrences Subtype.val (ω ∘ f) x ≤ d := by
        simp only [zero_add, groupOccurrences, Function.comp_apply]
        refine (?_ : _ ≤ groupOccurrences Subtype.val ω x).trans (htotal x)
        unfold groupOccurrences
        calc
          _ = ∑ i ∈ (Finset.univ : Finset (Fin r)).image f, (if x ∈ (ω i).val then 1 else 0) :=
            (Finset.sum_image (fun i _ j _ hij => hf hij)).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
      have hEq := twice_cappedCollisionScore_eq Subtype.val d r (ω ∘ f) (fun _ => 0) hsmall
      simp at hEq
      exact Or.inr ⟨f, hf, by linarith only [hEq, hTf]⟩
  refine ((ν.event_mono hsub).trans (ν.event_union_le heavy (fun ω => ∃ f, tooMany f ω))).trans ?_
  refine add_le_add hHeavy ((ν.event_exists_le_sum tooMany).trans ?_)
  exact (Finset.sum_le_sum (fun f _ => hMany f)).trans_eq
    (by simp [Nat.cast_pow])
end LocallyRamsey
end

-- LocallyRamsey.Lower.StableSampling
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V Ω : Type*} [DecidableEq V] [Fintype Ω]
noncomputable def lawContaining (μ : FiniteLaw Ω) (contains : Ω → Prop)
    [DecidablePred contains] {p : ℝ} (hp : 0 < p) (h : μ.event contains = p) : FiniteLaw Ω := by
  let X (ω : Ω) := (if contains ω then 1 else 0) / p
  have hmean : μ.mean X = 1 := by
    simp only [X, div_eq_inv_mul, μ.mean_mul_const, μ.mean_indicator, h, inv_mul_cancel₀ hp.ne']
  exact μ.withDensity X (fun ω => by dsimp [X]; split <;> positivity) hmean
theorem exists_stable_vertex_domain (V₀ : Finset V) (hV₀ : V₀.Nonempty)
    (μ : FiniteLaw Ω) (contains : Ω → V → Prop) [∀ ω, DecidablePred (contains ω)]
    [∀ x, DecidablePred (fun ω => contains ω x)]
    {p ε α : ℝ} (hp : 0 < p) (hu : ∀ x ∈ V₀, μ.event (fun ω => contains ω x) = p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (q k steps : ℕ)
    (hstop : ((p⁻¹) ^ q) ^ k * (1 / 2 : ℝ) ^ steps < 1 - (steps : ℝ) * (1 - ε / 2) ^ k) :
    let R (x : V) := if hx : x ∈ V₀ then lawContaining μ (fun ω => contains ω x) hp (hu x hx) else μ
    let productAt (x : V) := FiniteLaw.product (fun _ : Fin q => R x)
    ∃ Z : Finset V, Z ⊆ V₀ ∧ (ε / 2 * α) ^ steps * (V₀.card : ℝ) ≤ Z.card ∧
      ∀ U T : Finset V, U ⊆ Z → T ⊆ Z → α * Z.card ≤ U.card → α * Z.card ≤ T.card →
        ∀ (hU : U.Nonempty) (hT : T.Nonempty),
          1 - ε ≤ affinity (vertexMixture productAt U hU) (vertexMixture productAt T hT) := by
  classical
  intro R productAt
  let π := FiniteLaw.product (fun _ : Fin q => μ)
  have hAt (x : V) (hx : x ∈ V₀) (ω : Ω) : (R x).prob ω ≤ p⁻¹ * μ.prob ω := by
    simp only [R, dite_eq_left hx, lawContaining, FiniteLaw.withDensity]
    split
    · rw [one_div, mul_comm]
    · rw [zero_div, mul_zero]
      exact mul_nonneg (by positivity) (μ.nonneg ω)
  have hProd (x : V) (hx : x ∈ V₀) (z : Fin q → Ω) :
      (productAt x).prob z ≤ (p⁻¹) ^ q * π.prob z := by
    have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin q)))
      (fun i _ => (R x).nonneg (z i)) (fun i _ => hAt x hx (z i))
    simpa only [productAt, π, FiniteLaw.product, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using h
  exact exists_affinity_stable_set V₀ hV₀ π productAt hε hε1 hα hα1 (by positivity) hProd k steps hstop
theorem affinity_le_affinity_map {J : Type*} [Fintype J] (μ ν : FiniteLaw Ω) (f : Ω → J) :
    affinity μ ν ≤ affinity (μ.map f) (ν.map f) := by
  classical
  let fiber (y : J) := (Finset.univ : Finset Ω).filter (fun x => f x = y)
  have hEq (σ : FiniteLaw Ω) (y : J) :
      (σ.map f).prob y = ∑ x ∈ fiber y, σ.prob x := by
    simp only [FiniteLaw.map, fiber, Finset.sum_filter]
  unfold affinity
  have hSum : (∑ y : J, ∑ x ∈ fiber y, Real.sqrt (μ.prob x) * Real.sqrt (ν.prob x)) =
      ∑ x, Real.sqrt (μ.prob x) * Real.sqrt (ν.prob x) := by
    simp only [fiber, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  rw [← hSum]
  simp only [hEq]
  exact Finset.sum_le_sum (fun y _ =>
    Real.sum_sqrt_mul_sqrt_le (fiber y) μ.nonneg ν.nonneg)
theorem map_vertexMixture {J : Type*} [Fintype J] (R : V → FiniteLaw Ω)
    (U : Finset V) (hU : U.Nonempty) (f : Ω → J) :
    (vertexMixture R U hU).map f = vertexMixture (fun x => (R x).map f) U hU := by
  classical
  suffices hp : ∀ y, ((vertexMixture R U hU).map f).prob y =
      (vertexMixture (fun x => (R x).map f) U hU).prob y by
    have extLaw (a b : FiniteLaw J) (hp : a.prob = b.prob) : a = b := by
      cases a
      cases b
      congr
    exact extLaw _ _ (funext hp)
  intro y
  simp only [FiniteLaw.map, vertexMixture, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split <;> simp_all
theorem affinity_vertex_product_mono (R : V → FiniteLaw Ω)
    (U T : Finset V) (hU : U.Nonempty) (hT : T.Nonempty)
    {j q : ℕ} (hj : j ≤ q) :
    affinity (vertexMixture (fun x => FiniteLaw.product (fun _ : Fin q => R x)) U hU)
      (vertexMixture (fun x => FiniteLaw.product (fun _ : Fin q => R x)) T hT) ≤
    affinity (vertexMixture (fun x => FiniteLaw.product (fun _ : Fin j => R x)) U hU)
      (vertexMixture (fun x => FiniteLaw.product (fun _ : Fin j => R x)) T hT) := by
  let f (z : Fin q → Ω) := z ∘ Fin.castLE hj
  have hm (x : V) : (FiniteLaw.product (fun _ : Fin q => R x)).map f =
      FiniteLaw.product (fun _ : Fin j => R x) :=
    FiniteLaw.map_product_injective (R x) (Fin.castLE hj) (Fin.castLE_injective hj)
  have h := affinity_le_affinity_map
    (vertexMixture (fun x => FiniteLaw.product (fun _ : Fin q => R x)) U hU)
    (vertexMixture (fun x => FiniteLaw.product (fun _ : Fin q => R x)) T hT) f
  simpa only [map_vertexMixture, hm] using h
theorem rootDistance_intersections_of_affinity
    (V₀ W U T : Finset V) (hWV₀ : W ⊆ V₀) (hUW : U ⊆ W) (hTW : T ⊆ W)
    (hW : W.Nonempty) (hU : U.Nonempty) (hT : T.Nonempty)
    (μ : FiniteLaw Ω) (contains : Ω → V → Prop) [∀ ω, DecidablePred (contains ω)]
    [∀ x, DecidablePred (fun ω => contains ω x)]
    {p ε : ℝ} (hp : 0 < p) (hu : ∀ x ∈ V₀, μ.event (fun ω => contains ω x) = p)
    (q : ℕ)
    (hAff : let R (x : V) := if hx : x ∈ V₀ then lawContaining μ (fun ω => contains ω x) hp (hu x hx) else μ
      let productAt (x : V) := FiniteLaw.product (fun _ : Fin q => R x)
      1 - ε ≤ affinity (vertexMixture productAt U hU) (vertexMixture productAt T hT)) :
    let π := biasedLaw W hW μ contains p hp (fun x hx => hu x (hWV₀ hx))
    let L := sampleWeight W contains
    rootDistance (FiniteLaw.product (fun _ : Fin q => π))
      (intersectionDensity L U) (intersectionDensity L T) ≤ 2 * ε := by
  classical
  intro π L
  let R (x : V) := if hx : x ∈ V₀ then lawContaining μ (fun ω => contains ω x) hp (hu x hx) else μ
  let productAt (x : V) := FiniteLaw.product (fun _ : Fin q => R x)
  let ν := FiniteLaw.product (fun _ : Fin q => π)
  have hL0 (s : Ω) (x : V) : 0 ≤ L s x := by
    change 0 ≤ (if contains s x then 1 else 0) / sampleDensity W contains s
    apply div_nonneg _ (sampleDensity_nonneg W contains s)
    split <;> norm_num
  have hL1 (x : V) (hx : x ∈ W) : π.mean (fun s => L s x) = 1 :=
    biasedLaw_mean_weight W hW μ contains p hp (fun x hx => hu x (hWV₀ hx)) hx
  have hfactor (x : V) (hx : x ∈ W) (s : Ω) :
      (R x).prob s = π.prob s * L s x := by
    rw [biasedLaw_prob_mul_weight W hW μ contains hp (fun x hx => hu x (hWV₀ hx)) hx s]
    simp only [R, dite_eq_left (hWV₀ hx), lawContaining, FiniteLaw.withDensity, mul_div_assoc]
  have hm (B : Finset V) (hB : B.Nonempty) (hBW : B ⊆ W) :
      vertexMixture productAt B hB =
        ν.withDensity (intersectionDensity L B) (intersectionDensity_nonneg L hL0 B)
          (mean_intersectionDensity π L B hB (fun x hx => hL1 x (hBW hx)) q) := by
    have he (z : Fin q → Ω) : (vertexMixture productAt B hB).prob z =
        ν.prob z * intersectionDensity L B z := by
      change (∑ x ∈ B, (productAt x).prob z) / B.card = _
      rw [intersectionDensity, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun x hx => ?_)
      simp only [productAt, ν, FiniteLaw.product, hfactor x (hBW hx), Finset.prod_mul_distrib]
    have extLaw (a b : FiniteLaw (Fin q → Ω)) (hp : a.prob = b.prob) : a = b := by
      cases a
      cases b
      congr
    exact extLaw _ _ (funext he)
  change 1 - ε ≤ affinity (vertexMixture productAt U hU) (vertexMixture productAt T hT) at hAff
  rw [hm U hU hUW, hm T hT hTW, affinity_eq_one_sub_rootDistance] at hAff
  change rootDistance ν (intersectionDensity L U) (intersectionDensity L T) ≤ 2 * ε
  linarith only [hAff]
theorem biasedLaw_event_small_density_le (W : Finset V) (hW : W.Nonempty)
    (μ : FiniteLaw Ω) (contains : Ω → V → Prop) [∀ ω, DecidablePred (contains ω)]
    {p τ : ℝ} (hp : 0 < p) (hτ : 0 ≤ τ)
    (hu : ∀ x ∈ W, μ.event (fun ω => contains ω x) = p) :
    (biasedLaw W hW μ contains p hp hu).event (fun ω => sampleDensity W contains ω < τ) ≤ τ / p := by
  classical
  let π := biasedLaw W hW μ contains p hp hu
  rw [← π.mean_indicator]
  have hpoint (ω : Ω) : π.prob ω * (if sampleDensity W contains ω < τ then (1 : ℝ) else 0) ≤
      μ.prob ω * (τ / p) := by
    by_cases h : sampleDensity W contains ω < τ
    · simp only [h, ite_true, mul_one, π, biasedLaw]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h.le hp.le) (μ.nonneg ω)
    · simp only [h, ite_false, mul_zero]
      exact mul_nonneg (μ.nonneg ω) (div_nonneg hτ hp.le)
  calc
    _ ≤ μ.mean (fun _ => τ / p) := Finset.sum_le_sum (fun ω _ => hpoint ω)
    _ = _ := μ.mean_const _
theorem event_density_gt_two_le (μ : FiniteLaw Ω) (Y : Ω → ℝ)
    (hY : ∀ s, 0 ≤ Y s) :
    μ.event (fun s => 2 < Y s) ≤ 8 * rootDistance μ Y (fun _ => 1) := by
  classical
  let X := fun s => (Real.sqrt (Y s) - 1) ^ 2
  have hp (s : Ω) (hs : 2 < Y s) : (1 : ℝ) / 8 ≤ X s := by
    have h := Real.sqrt_le_sqrt hs.le
    have h' : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have h1 : (2 / 5 : ℝ) ≤ Real.sqrt (Y s) - 1 := by linarith only [h, h']
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 5) h1 2
    norm_num at h2
    exact (by norm_num : (1 : ℝ) / 8 ≤ (4 : ℝ) / 25).trans h2
  refine ((μ.event_mono hp).trans
    (μ.event_ge_le (X := X) (fun _ => sq_nonneg _) (by norm_num : (0 : ℝ) < 1 / 8))).trans_eq ?_
  have hEq : μ.mean X = rootDistance μ Y (fun _ => 1) := by
    simp only [rootDistance, X, Real.sqrt_one]
  rw [hEq]
  ring
theorem rootDistance_single_intersection (μ : FiniteLaw Ω) (L : Ω → V → ℝ)
    (A B : Finset V) :
    rootDistance (FiniteLaw.product (fun _ : Fin 1 => μ))
      (intersectionDensity L A) (intersectionDensity L B) =
    rootDistance μ (fun s => (∑ x ∈ A, L s x) / A.card) (fun s => (∑ x ∈ B, L s x) / B.card) := by
  unfold rootDistance
  have he (S : Fin 1 → Ω) (C : Finset V) : intersectionDensity L C S =
      (∑ x ∈ C, L (S 0) x) / C.card := by
    simp only [intersectionDensity, Fin.prod_univ_one]
  simp_rw [he]
  exact FiniteLaw.mean_coordinate (fun _ : Fin 1 => μ) 0
    (fun s => (Real.sqrt ((∑ x ∈ A, L s x) / A.card) -
      Real.sqrt ((∑ x ∈ B, L s x) / B.card)) ^ 2)
theorem biasedLaw_avg_weight_eq_one
    (W : Finset V) (hW : W.Nonempty) (μ : FiniteLaw Ω)
    (contains : Ω → V → Prop) [∀ s, DecidablePred (contains s)]
    {p : ℝ} (hp : 0 < p) (hu : ∀ x ∈ W, μ.event (fun s => contains s x) = p)
    (s : Ω) (hs : 0 < (biasedLaw W hW μ contains p hp hu).prob s) :
    (∑ x ∈ W, sampleWeight W contains s x) / W.card = 1 := by
  have hρ : 0 < sampleDensity W contains s := by
    by_contra! h
    have hz := le_antisymm h (sampleDensity_nonneg W contains s)
    simp [biasedLaw, hz] at hs
  have hw : (W.card : ℝ) ≠ 0 := by exact_mod_cast hW.card_ne_zero
  have hsum : (∑ x ∈ W, if contains s x then (1 : ℝ) else 0) =
      sampleDensity W contains s * W.card := by
    unfold sampleDensity
    field_simp
  simp only [sampleWeight, ← Finset.sum_div]
  rw [hsum]
  field_simp
theorem mean_weight_of_large_density_le (π : FiniteLaw Ω) (L : Ω → V → ℝ)
    (W A B : Finset V) (hA : A.Nonempty)
    (hL : ∀ s x, 0 ≤ L s x)
    (hmean : ∀ x ∈ A, π.mean (fun s => L s x) = 1)
    (hW : ∀ s, 0 < π.prob s → (∑ x ∈ W, L s x) / W.card = 1)
    {ε : ℝ}
    (hAB : rootDistance π (fun s => (∑ x ∈ A, L s x) / A.card)
      (fun s => (∑ x ∈ W, L s x) / W.card) ≤ 2 * ε)
    (hB : rootDistance π (fun s => (∑ x ∈ B, L s x) / B.card)
      (fun s => (∑ x ∈ W, L s x) / W.card) ≤ 2 * ε) :
    (∑ x ∈ A, π.mean (fun s => L s x *
      (if 2 < (∑ y ∈ B, L s y) / B.card then (1 : ℝ) else 0))) / A.card ≤ 36 * ε := by
  classical
  let Y (C : Finset V) (s : Ω) := (∑ x ∈ C, L s x) / C.card
  let bad (s : Ω) := 2 < Y B s
  have hY0 (C : Finset V) (s : Ω) : 0 ≤ Y C s :=
    div_nonneg (Finset.sum_nonneg fun x _ => hL s x) (Nat.cast_nonneg C.card)
  have heq (C : Finset V) : rootDistance π (Y C) (Y W) = rootDistance π (Y C) (fun _ => 1) := by
    simp only [rootDistance, FiniteLaw.mean]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases hs : 0 < π.prob s
    · change π.prob s * (Real.sqrt (Y C s) - Real.sqrt (Y W s)) ^ 2 =
        π.prob s * (Real.sqrt (Y C s) - Real.sqrt 1) ^ 2
      have h : Y W s = 1 := hW s hs
      rw [h]
    · simp only [le_antisymm (le_of_not_gt hs) (π.nonneg s), zero_mul]
  have hYa : π.mean (Y A) = 1 := by
    have ha0 : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
    simp only [Y, div_eq_inv_mul, π.mean_mul_const, π.mean_sum,
      Finset.sum_congr rfl (fun x hx => hmean x hx), Finset.sum_const, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ ha0]
  have hX : π.event bad ≤ 16 * ε := by
    refine (event_density_gt_two_le π (Y B) (hY0 B)).trans ?_
    have h : rootDistance π (Y B) (Y W) ≤ 2 * ε := hB
    rw [heq] at h
    linarith only [h]
  have hP := event_le_two_add_distance π (Y A) (fun _ => 1) (hY0 A) (fun _ => zero_le_one)
    hYa (π.mean_const 1) bad
  have hd : rootDistance π (Y A) (fun _ => 1) ≤ 2 * ε := by
    rw [← heq]
    exact hAB
  have hbase : (π.withDensity (fun _ => 1) (fun _ => zero_le_one) (π.mean_const 1)).event bad =
      π.event bad := by
    rw [← FiniteLaw.mean_indicator, ← π.mean_indicator]
    simp only [FiniteLaw.mean, FiniteLaw.withDensity, mul_one]
  rw [hbase] at hP
  have ht : (π.withDensity (Y A) (hY0 A) hYa).event bad =
      (∑ x ∈ A, π.mean (fun s => L s x * (if bad s then 1 else 0))) / A.card := by
    rw [← FiniteLaw.mean_indicator]
    simp only [FiniteLaw.mean, FiniteLaw.withDensity, Y, div_eq_inv_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => ?_))
    ring
  rw [ht] at hP
  linarith only [hP, hX, hd]
end LocallyRamsey
end

-- LocallyRamsey.Lower.ParallelGroups
noncomputable section
open scoped BigOperators
namespace LocallyRamsey.FiniteLaw
variable {I J P : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype P] {S : I → Type*} [∀ i, Fintype (S i)]
theorem event_group_average_gt_le
    (μ : ∀ i, FiniteLaw (S i)) (π : FiniteLaw P) (label : P → I → J)
    (X : (p : P) → (j : J) → Block (label p) j S → ℝ)
    (hX : ∀ p j s, X p j s ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : 0 ≤ z)
    (hmean : ∀ p j, (product (fun i : {i // label p i = j} => μ i.val)).mean (X p j) ≤ z / 4) :
    (product μ).event (fun ω =>
      (Fintype.card J : ℝ) * z < π.mean (fun p => ∑ j, X p j (fun i => ω i.val))) ≤
      Real.exp (-((Fintype.card J : ℝ) * z) / 2) := by
  classical
  let ν := product μ
  let h : ℝ := Fintype.card J
  let total (ω : (i : I) → S i) (p : P) := ∑ j, X p j (fun i => ω i.val)
  let avg (ω : (i : I) → S i) := π.mean (total ω)
  have hjensen (ω : (i : I) → S i) :
      Real.exp (avg ω) ≤ π.mean (fun p => Real.exp (total ω p)) := by
    simpa only [avg, mean, smul_eq_mul] using
      (convexOn_exp.map_sum_le (t := Finset.univ) (w := π.prob) (p := total ω)
        (fun p _ => π.nonneg p) π.total (fun _ _ => Set.mem_univ _))
  have hmoment (p : P) : ν.mean (fun ω => Real.exp (total ω p)) ≤
      Real.exp ((Real.exp 1 - 1) * (h * z / 4)) := by
    let μp (j : J) : FiniteLaw (Block (label p) j S) :=
      product (fun i : {i // label p i = j} => μ i.val)
    change (product μ).mean (fun ω => Real.exp (∑ j, X p j (fun i => ω i.val))) ≤ _
    rw [mean_on_blocks μ (label p) (fun s => Real.exp (∑ j, X p j (s j)))]
    have hp := mean_exp_sum_le μp (X p) (hX p) 1
    simp only [one_mul] at hp
    refine hp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by
      linarith [Real.add_one_le_exp (1 : ℝ)])))
    calc
      _ ≤ ∑ _j : J, z / 4 := Finset.sum_le_sum (fun j _ => hmean p j)
      _ = _ := by simp [h]; ring
  have hcomm : ν.mean (fun ω => π.mean (fun p => Real.exp (total ω p))) =
      π.mean (fun p => ν.mean (fun ω => Real.exp (total ω p))) := by
    simp only [mean, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hB : ν.mean (fun ω => Real.exp (avg ω)) ≤ Real.exp ((Real.exp 1 - 1) * (h * z / 4)) := by
    refine (ν.mean_mono hjensen).trans ?_
    rw [hcomm]
    exact (π.mean_mono hmoment).trans_eq (π.mean_const _)
  have he : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have ht : 0 ≤ h * z / 4 := by dsimp [h]; positivity
  calc
    _ ≤ ν.event (fun ω => Real.exp (h * z) ≤ Real.exp (avg ω)) :=
      ν.event_mono (fun _ hω => (Real.exp_le_exp.mpr hω.le))
    _ ≤ _ := ν.event_ge_le (fun _ => (Real.exp_pos _).le) (Real.exp_pos (h * z))
    _ ≤ Real.exp ((Real.exp 1 - 1) * (h * z / 4)) / Real.exp (h * z) :=
      div_le_div_of_nonneg_right hB (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      exact (sub_le_sub_right (mul_le_mul_of_nonneg_right he ht) (h * z)).trans_eq (by ring)
end LocallyRamsey.FiniteLaw
end

-- LocallyRamsey.Lower.GroupIncidence
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {I : Type*} [DecidableEq I]
theorem mean_group_position_eq_mean_position_group
    (U : Finset I) (q : ℕ) (hq : 0 < q) (hqU : q ≤ U.card) (f : I → Finset I → ℝ) :
    let groups := U.powersetCard q
    let through (i : I) := groups.filter (fun J => i ∈ J)
    (∑ J ∈ groups, (∑ i ∈ J, f i J) / q) / groups.card =
      (∑ i ∈ U, (∑ J ∈ through i, f i J) / (through i).card) / U.card := by
  classical
  intro groups through
  let k := (U.card - 1).choose (q - 1)
  have hc (i : I) (hi : i ∈ U) : (through i).card = k := by
    have hsub : ({i} : Finset I) ⊆ U := Finset.singleton_subset_iff.mpr hi
    have hs : ({i} : Finset I).card ≤ q := by simpa using (Nat.succ_le_of_lt hq)
    simpa only [through, groups, k, Finset.singleton_subset_iff, Finset.card_singleton] using
      Finset.card_filter_powersetCard_subset {i} U q hsub hs
  have hcount : groups.card * q = U.card * k := by
    have h := Nat.choose_mul (n := U.card) (k := q) (s := 1) (Nat.succ_le_of_lt hq)
    change (U.powersetCard q).card * q = _
    rw [Finset.card_powersetCard]
    simpa only [Nat.choose_one_right, k] using h
  have hcountR : (groups.card : ℝ) * q = (U.card : ℝ) * k := by exact_mod_cast hcount
  have hsum :
      (∑ J ∈ groups, ∑ i ∈ J, f i J) = ∑ i ∈ U, ∑ J ∈ through i, f i J := by
    have hrow (J : Finset I) (hJ : J ∈ groups) :
        ∑ i ∈ J, f i J = ∑ i ∈ U, if i ∈ J then f i J else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hJ).1]
    refine (Finset.sum_congr rfl hrow).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]
  have hrhs :
      (∑ i ∈ U, (∑ J ∈ through i, f i J) / (through i).card) / U.card =
        ((∑ i ∈ U, ∑ J ∈ through i, f i J) / k) / U.card := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [hc i hi])]
    congr 1
    exact (Finset.sum_div _ _ _).symm
  rw [hrhs, ← Finset.sum_div, hsum, div_div, div_div, mul_comm (q : ℝ), mul_comm (k : ℝ), hcountR]
theorem fraction_groups_through (U : Finset I) {i : I} (hi : i ∈ U)
    (q : ℕ) (hq : 0 < q) (hqU : q ≤ U.card) :
    let groups := U.powersetCard q
    let through := groups.filter (fun J => i ∈ J)
    (through.card : ℝ) / groups.card = (q : ℝ) / U.card := by
  classical
  intro groups through
  have hc : through.card = (U.card - 1).choose (q - 1) := by
    have hsub : ({i} : Finset I) ⊆ U := Finset.singleton_subset_iff.mpr hi
    have hs : ({i} : Finset I).card ≤ q := by simpa using (Nat.succ_le_of_lt hq)
    simpa only [through, groups, Finset.singleton_subset_iff, Finset.card_singleton] using
      Finset.card_filter_powersetCard_subset {i} U q hsub hs
  have hcount : groups.card * q = U.card * through.card := by
    have h := Nat.choose_mul (n := U.card) (k := q) (s := 1) (Nat.succ_le_of_lt hq)
    rw [hc]
    change (U.powersetCard q).card * q = _
    simpa only [Nat.choose_one_right, Finset.card_powersetCard] using h
  have hU0 : (U.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩).ne'
  have hgroups0 : (groups.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr hqU)).ne'
  apply (div_eq_div_iff hgroups0 hU0).mpr
  have hcountR : (groups.card : ℝ) * q = (U.card : ℝ) * through.card := by exact_mod_cast hcount
  linarith only [hcountR]
end LocallyRamsey
end

-- LocallyRamsey.Lower.PermutedGroups
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem exists_perm_map_disjoint_blocks (A B C D : Finset I)
    (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hAC : A.card = C.card) (hBD : B.card = D.card) :
    ∃ τ : Equiv.Perm I, A.map τ.toEmbedding = C ∧ B.map τ.toEmbedding = D := by
  classical
  let e₁ : ↥A ≃ ↥C := Fintype.equivOfCardEq (by simpa using hAC)
  let e₂ : ↥B ≃ ↥D := Fintype.equivOfCardEq (by simpa using hBD)
  let e : ↥(A ∪ B) ≃ ↥(C ∪ D) :=
    (Equiv.Finset.union A B hAB).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Finset.union C D hCD))
  let τ : Equiv.Perm I := e.extendSubtype
  have hl (x : ↥A) : τ x.val = (e₁ x).val := by
    rw [show τ x.val = (e ⟨x.val, Finset.mem_union_left _ x.property⟩).val from
      e.extendSubtype_apply_of_mem _ (Finset.mem_union_left _ x.property)]
    simp [e, Equiv.Finset.union_symm_left, x.property]
  have hr (x : ↥B) : τ x.val = (e₂ x).val := by
    rw [show τ x.val = (e ⟨x.val, Finset.mem_union_right _ x.property⟩).val from
      e.extendSubtype_apply_of_mem _ (Finset.mem_union_right _ x.property)]
    simp [e, Equiv.Finset.union_symm_right, x.property]
  refine ⟨τ, ?_, ?_⟩
  · ext z
    constructor
    · rintro hz
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hz
      simpa only [Equiv.toEmbedding_apply, hl ⟨x, hxA⟩] using (e₁ ⟨x, hxA⟩).property
    · intro hz
      let x := e₁.symm ⟨z, hz⟩
      exact Finset.mem_map.mpr ⟨x.val, x.property, (hl x).trans (congrArg Subtype.val
        (e₁.apply_symm_apply ⟨z, hz⟩))⟩
  · ext z
    constructor
    · rintro hz
      obtain ⟨x, hxB, rfl⟩ := Finset.mem_map.mp hz
      simpa only [Equiv.toEmbedding_apply, hr ⟨x, hxB⟩] using (e₂ ⟨x, hxB⟩).property
    · intro hz
      let x := e₂.symm ⟨z, hz⟩
      exact Finset.mem_map.mpr ⟨x.val, x.property, (hr x).trans (congrArg Subtype.val
        (e₂.apply_symm_apply ⟨z, hz⟩))⟩
theorem uniform_perm_block_pair_event_eq (A B C D C' D' : Finset I)
    (hCD : Disjoint C D) (hCD' : Disjoint C' D')
    (hC : C.card = C'.card) (hD : D.card = D'.card) :
    (FiniteLaw.uniform (Equiv.Perm I)).event
      (fun p => A.map p.toEmbedding = C ∧ B.map p.toEmbedding = D) =
      (FiniteLaw.uniform (Equiv.Perm I)).event
        (fun p => A.map p.toEmbedding = C' ∧ B.map p.toEmbedding = D') := by
  classical
  obtain ⟨τ, hτC, hτD⟩ := exists_perm_map_disjoint_blocks C D C' D' hCD hCD' hC hD
  let e : Equiv.Perm I ≃ Equiv.Perm I := {
    toFun := fun p => p.trans τ
    invFun := fun p => p.trans τ.symm
    left_inv := fun p => by ext x; simp
    right_inv := fun p => by ext x; simp }
  rw [← FiniteLaw.mean_indicator, ← FiniteLaw.mean_indicator]
  simp only [FiniteLaw.mean, FiniteLaw.uniform]
  apply Fintype.sum_equiv e
  intro p
  have hmap (Q S T : Finset I) (hST : S.map τ.toEmbedding = T) :
      Q.map p.toEmbedding = S ↔ Q.map (e p).toEmbedding = T := by
    change Q.map p.toEmbedding = S ↔ Q.map (p.trans τ).toEmbedding = T
    have hemb : (p.trans τ).toEmbedding = p.toEmbedding.trans τ.toEmbedding := rfl
    rw [← hST, hemb, ← Finset.map_map]
    exact (Finset.map_injective τ.toEmbedding).eq_iff.symm
  have hab := and_congr (hmap A C C' hτC) (hmap B D D' hτD)
  by_cases hp : A.map p.toEmbedding = C ∧ B.map p.toEmbedding = D
  · simp [hp, hab.mp hp]
  · have hp' := mt hab.mpr hp
    simp [hp, hp']
theorem uniform_perm_block_event_eq (A C D : Finset I) (h : C.card = D.card) :
    (FiniteLaw.uniform (Equiv.Perm I)).event (fun p => A.map p.toEmbedding = C) =
      (FiniteLaw.uniform (Equiv.Perm I)).event (fun p => A.map p.toEmbedding = D) := by
  simpa using uniform_perm_block_pair_event_eq A ∅ C ∅ D ∅ (by simp) (by simp) h rfl
theorem mean_weighted_uniform_companion_le {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] (μ : FiniteLaw Ω) (first : Ω → A) (second : Ω → B)
    (M : Finset A) (N : A → Finset B)
    (hfirst : ∀ ω, first ω ∈ M) (hsecond : ∀ ω, second ω ∈ N (first ω))
    (hequal : ∀ a ∈ M, ∀ b ∈ N a, ∀ b' ∈ N a,
      μ.event (fun ω => first ω = a ∧ second ω = b) =
        μ.event (fun ω => first ω = a ∧ second ω = b'))
    (f : A → ℝ) (g : B → ℝ) {K : ℝ} (hf : ∀ a ∈ M, 0 ≤ f a)
    (hg : ∀ a ∈ M, (∑ b ∈ N a, g b) ≤ K * (N a).card) :
    μ.mean (fun ω => f (first ω) * g (second ω)) ≤ K * μ.mean (fun ω => f (first ω)) := by
  classical
  let P (a : A) (b : B) (ω : Ω) := first ω = a ∧ second ω = b
  have expand (u : A → B → ℝ) : μ.mean (fun ω => u (first ω) (second ω)) =
      ∑ a ∈ M, ∑ b ∈ N a, u a b * μ.event (P a b) := by
    have hsum (ω : Ω) : u (first ω) (second ω) =
        ∑ a ∈ M, ∑ b ∈ N a, u a b * (if P a b ω then 1 else 0) := by
      have htt (a : A) (b : B) :
          u a b * (if P a b ω then 1 else 0) =
          if first ω = a then (if second ω = b then u a b else 0) else 0 := by
        by_cases ha : first ω = a <;> by_cases hb : second ω = b <;> simp [P, ha, hb]
      simp only [htt]
      symm
      rw [Finset.sum_eq_single (first ω)]
      · simp only [if_true]
        rw [Finset.sum_eq_single (second ω)]
        · simp only [if_true]
        · intro j _ hj
          rw [if_neg (Ne.symm hj)]
        · exact fun h => (h (hsecond ω)).elim
      · intro a ha hne
        simp only [if_neg (Ne.symm hne), Finset.sum_const_zero]
      · exact fun h => (h (hfirst ω)).elim
    calc
      _ = μ.mean (fun ω => ∑ a ∈ M, ∑ b ∈ N a, u a b * (if P a b ω then 1 else 0)) :=
        congrArg μ.mean (funext hsum)
      _ = _ := by
        rw [μ.mean_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [μ.mean_sum]
        exact Finset.sum_congr rfl (fun b _ => by rw [μ.mean_mul_const, μ.mean_indicator])
  have hrow (a : A) (ha : a ∈ M) :
      (∑ b ∈ N a, (f a * g b) * μ.event (P a b)) ≤
        ∑ b ∈ N a, (K * f a) * μ.event (P a b) := by
    by_cases hn : (N a).Nonempty
    · obtain ⟨b₀, hb₀⟩ := hn
      let p := μ.event (P a b₀)
      have hp : 0 ≤ p := μ.event_nonneg _
      have hp' (b : B) (hb : b ∈ N a) : μ.event (P a b) = p := hequal a ha b hb b₀ hb₀
      have heLeft : (∑ b ∈ N a, (f a * g b) * μ.event (P a b)) =
          ∑ b ∈ N a, (f a * g b) * p :=
        Finset.sum_congr rfl (fun b hb => by rw [hp' b hb])
      have heRight : (∑ b ∈ N a, (K * f a) * μ.event (P a b)) =
          ∑ _b ∈ N a, (K * f a) * p :=
        Finset.sum_congr rfl (fun b hb => by rw [hp' b hb])
      rw [heLeft, heRight]
      have heL : (∑ b ∈ N a, f a * g b * p) = f a * (∑ b ∈ N a, g b) * p := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [heL]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg a ha) (hf a ha)) hp
      nlinarith only [hbound]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  rw [← μ.mean_mul_const, expand (fun a b => f a * g b), expand (fun a _ => K * f a)]
  exact Finset.sum_le_sum hrow
theorem mean_perm_disjoint_companion_le (A B : Finset I) (hAB : Disjoint A B)
    (f g : Finset I → ℝ) {K : ℝ}
    (hf : ∀ C, C.card = A.card → 0 ≤ f C)
    (hg : ∀ C, C.card = A.card →
      let allowed := ((Finset.univ : Finset I).powersetCard B.card).filter (fun D => Disjoint C D)
      (∑ D ∈ allowed, g D) ≤ K * allowed.card) :
    (FiniteLaw.uniform (Equiv.Perm I)).mean
        (fun p => f (A.map p.toEmbedding) * g (B.map p.toEmbedding)) ≤
      K * (FiniteLaw.uniform (Equiv.Perm I)).mean (fun p => f (A.map p.toEmbedding)) := by
  classical
  let M := (Finset.univ : Finset I).powersetCard A.card
  let N (C : Finset I) := ((Finset.univ : Finset I).powersetCard B.card).filter (fun D => Disjoint C D)
  refine mean_weighted_uniform_companion_le (FiniteLaw.uniform _) (fun p : Equiv.Perm I => A.map p.toEmbedding)
    (fun p => B.map p.toEmbedding) M N (fun p => ?_) (fun p => ?_) ?_ f g
    (fun C hC => hf C (Finset.mem_powersetCard.mp hC).2)
    (fun C hC => hg C (Finset.mem_powersetCard.mp hC).2)
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_map _⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_map _⟩,
      ?_⟩
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyA, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z, hzB, hz⟩ := Finset.mem_map.mp hy
    have heq := p.injective hz
    exact Finset.disjoint_left.mp hAB (heq ▸ hyA : z ∈ A) hzB
  · intro C _ D hD D' hD'
    obtain ⟨hsize, hdisj⟩ := Finset.mem_filter.mp hD
    obtain ⟨hsize', hdisj'⟩ := Finset.mem_filter.mp hD'
    exact uniform_perm_block_pair_event_eq A B C D C D' hdisj hdisj' rfl
      ((Finset.mem_powersetCard.mp hsize).2.trans (Finset.mem_powersetCard.mp hsize').2.symm)
theorem mean_uniform_perm_block (A : Finset I) (f : Finset I → ℝ) :
    (FiniteLaw.uniform (Equiv.Perm I)).mean (fun p => f (A.map p.toEmbedding)) =
      (∑ T ∈ (Finset.univ : Finset I).powersetCard A.card, f T) /
        ((Finset.univ : Finset I).powersetCard A.card).card := by
  classical
  let μ := FiniteLaw.uniform (Equiv.Perm I)
  let Y (p : Equiv.Perm I) := A.map p.toEmbedding
  let N := (Finset.univ : Finset I).powersetCard A.card
  let c := μ.event (fun p => Y p = A)
  have hmem (p : Equiv.Perm I) : Y p ∈ N :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_map _⟩
  have hc (T : Finset I) (ht : T ∈ N) : μ.event (fun p => Y p = T) = c :=
    uniform_perm_block_event_eq A T A (Finset.mem_powersetCard.mp ht).2
  have hexp (g : Finset I → ℝ) : μ.mean (fun p => g (Y p)) =
      (∑ T ∈ N, g T) * c := by
    have hsplit (p : Equiv.Perm I) :
        g (Y p) = ∑ T ∈ N, g T * (if Y p = T then 1 else 0) := by
      symm
      rw [Finset.sum_eq_single (Y p)]
      · simp
      · intro T hT hne
        simp [Ne.symm hne]
      · exact fun h => (h (hmem p)).elim
    rw [funext hsplit, μ.mean_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    rw [μ.mean_mul_const, μ.mean_indicator, hc T hT]
  have hN : (N.card : ℝ) * c = 1 := by
    simpa [μ.mean_const] using (hexp (fun _ => 1)).symm
  change μ.mean (fun p => f (Y p)) = (∑ T ∈ N, f T) / N.card
  rw [hexp]
  have hN0 : (N.card : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hN
    norm_num at hN
  apply (eq_div_iff hN0).mpr
  calc
    _ = (∑ T ∈ N, f T) * ((N.card : ℝ) * c) := by ring
    _ = _ := by rw [hN, mul_one]
end LocallyRamsey
end

-- LocallyRamsey.Lower.GroupConcentration
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
theorem event_average_groups_gt_le (μ : FiniteLaw Ω) {q h : ℕ}
    (hh : 0 < h) (hsize : Fintype.card I = q * h)
    (X : Finset I → (I → Ω) → ℝ)
    (hlocal : ∀ J (u v : I → Ω), (∀ i ∈ J, u i = v i) → X J u = X J v)
    (hX : ∀ J u, J.card = q → X J u ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : 0 ≤ z)
    (hmean : ∀ J, J.card = q → (FiniteLaw.product (fun _ : I => μ)).mean (X J) ≤ z / 4) :
    let groups := (Finset.univ : Finset I).powersetCard q
    (FiniteLaw.product (fun _ : I => μ)).event (fun u =>
      z < (∑ J ∈ groups, X J u) / groups.card) ≤ Real.exp (-((h : ℝ) * z) / 2) := by
  classical
  intro groups
  have hΩ : Nonempty Ω := by
    by_contra! h
    let _ : IsEmpty Ω := h
    simpa using μ.total
  let default := Classical.choice hΩ
  let e : Fin h × Fin q ≃ I := Fintype.equivOfCardEq (by simp [hsize, mul_comm])
  let block (j : Fin h) : Finset I := Finset.univ.map
    (⟨fun t => e (j, t), fun _ _ heq => congrArg Prod.snd (e.injective heq)⟩ : Fin q ↪ I)
  let σ := FiniteLaw.uniform (Equiv.Perm I)
  let label (p : Equiv.Perm I) (i : I) := (e.symm (p.symm i)).1
  let ordered (p : Equiv.Perm I) (j : Fin h) := (block j).map p.toEmbedding
  have hlabel (p : Equiv.Perm I) (j : Fin h) (i : I) :
      i ∈ ordered p j ↔ label p i = j := by
    constructor
    · intro hi
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hr
      change (e.symm (p.symm (p (e (j, t))))).1 = j
      simp
    · intro hi
      let t := (e.symm (p.symm i)).2
      have he : e (j, t) = p.symm i := by
        apply e.symm.injective
        simp only [e.symm_apply_apply]
        exact Prod.ext hi.symm rfl
      exact Finset.mem_map.mpr ⟨e (j, t), Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩,
        by change p (e (j, t)) = i; rw [he, p.apply_symm_apply]⟩
  have hblock (j : Fin h) : (block j).card = q := by simp [block]
  have horder (p : Equiv.Perm I) (j : Fin h) : (ordered p j).card = q := by simp [ordered, hblock]
  let fill (p : Equiv.Perm I) (j : Fin h)
      (s : FiniteLaw.Block (label p) j (fun _ => Ω)) (i : I) :=
    if hi : label p i = j then s ⟨i, hi⟩ else default
  let score (p : Equiv.Perm I) (j : Fin h) (s : FiniteLaw.Block (label p) j (fun _ => Ω)) :=
    X (ordered p j) (fill p j s)
  have hscoreActual (p : Equiv.Perm I) (j : Fin h) (ω : I → Ω) :
      score p j (fun i => ω i.val) = X (ordered p j) ω := by
    apply hlocal
    intro i hi
    simp only [fill, dite_eq_left ((hlabel p j i).mp hi)]
  have hExp (p : Equiv.Perm I) (j : Fin h) :
      (FiniteLaw.product (fun _ : {i // label p i = j} => μ)).mean (score p j) ≤ z / 4 := by
    let laws := fun j : Fin h => FiniteLaw.product (fun _ : {i // label p i = j} => μ)
    have he := FiniteLaw.mean_on_blocks (fun _ : I => μ) (label p) (fun s => score p j (s j))
    rw [FiniteLaw.mean_coordinate laws j (score p j)] at he
    rw [← he]
    simpa only [hscoreActual] using hmean (ordered p j) (horder p j)
  have hAvg (ω : I → Ω) :
      σ.mean (fun p => ∑ j, score p j (fun i => ω i.val)) =
        h * ((∑ J ∈ groups, X J ω) / groups.card) := by
    rw [σ.mean_sum]
    have hAvg' (j : Fin h) :
        σ.mean (fun p => score p j (fun i => ω i.val)) =
          (∑ J ∈ groups, X J ω) / groups.card := by
      simp only [hscoreActual, ordered, σ]
      simpa only [hblock] using mean_uniform_perm_block (block j) (fun J => X J ω)
    rw [Finset.sum_congr rfl (fun j _ => hAvg' j)]
    simp
  have hp := FiniteLaw.event_group_average_gt_le (fun _ : I => μ) σ label score
    (fun p j s => hX (ordered p j) _ (horder p j)) hz hExp
  simp only [Fintype.card_fin] at hp
  refine ((FiniteLaw.product (fun _ : I => μ)).event_mono (fun ω hω => ?_)).trans hp
  rw [hAvg]
  exact mul_lt_mul_of_pos_left hω (by exact_mod_cast hh)
end LocallyRamsey
end

-- LocallyRamsey.Lower.RetentionLoss
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V : Type*} [DecidableEq V]
theorem mean_density_restriction_le {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (a b : Ω → ℝ) (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω)
    (hmean : μ.mean a = 1) (P : Ω → Prop) [DecidablePred P]
    (hP : ∀ ω, P ω → 4 * b ω < a ω) :
    μ.mean (fun ω => if P ω then a ω else 0) ≤ 4 * rootDistance μ a b := by
  have heq : μ.mean (fun ω => if P ω then a ω else 0) =
      (μ.withDensity a ha hmean).event P := by
    rw [← (μ.withDensity a ha hmean).mean_indicator]
    simp only [FiniteLaw.mean, FiniteLaw.withDensity]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases h : P ω <;> simp [h]
  rw [heq]
  exact ((μ.withDensity a ha hmean).event_mono hP).trans
    (event_density_gt_four_le μ a b ha hb hmean)
theorem mean_discarded_position_le {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (a b : Ω → ℝ) (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω)
    (hmean : μ.mean a = 1) (good : Ω → Prop) [DecidablePred good]
    (hgood : ∀ ω, good ω → b ω ≤ 2) {z τ ε : ℝ}
    (hz : 0 ≤ z) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hsmall_or_close : z ≤ τ ∨ rootDistance μ a b ≤ 2 * ε) :
    μ.mean (fun ω => if good ω ∧ 16 * z < z * a ω then z * a ω else 0) ≤
      τ + 8 * ε * z := by
  rcases hsmall_or_close with hsmall | hclose
  · calc
      _ ≤ μ.mean (fun ω => z * a ω) := μ.mean_mono fun ω => by
        split
        · exact le_rfl
        · exact mul_nonneg hz (ha ω)
      _ = z := by rw [μ.mean_mul_const, hmean, mul_one]
      _ ≤ _ := by linarith only [hsmall, mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (8 : ℝ)) hε) hz]
  · by_cases hz' : z = 0
    · simp only [hz', mul_zero, zero_mul, lt_self_iff_false, and_false, ite_false, FiniteLaw.mean_const,
        (add_zero)]
      exact hτ
    have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz')
    let P := fun ω => good ω ∧ 16 * z < z * a ω
    have hrel (ω : Ω) (h : P ω) : 4 * b ω < a ω := by
      have hd : 16 < a ω := (mul_lt_mul_iff_right₀ hzpos).mp (by simpa [mul_comm] using h.2)
      linarith only [hgood ω h.1, hd]
    have heq : (fun ω => if P ω then z * a ω else 0) =
        (fun ω => z * (if P ω then a ω else 0)) := by
      ext ω
      split <;> simp_all
    change μ.mean (fun ω => if P ω then z * a ω else 0) ≤ _
    rw [heq, μ.mean_mul_const]
    have hh := mul_le_mul_of_nonneg_left (mean_density_restriction_le μ a b ha hb hmean P hrel) hz
    have hd := mul_le_mul_of_nonneg_left hclose (show 0 ≤ 4 * z by positivity)
    nlinarith only [hh, hd, hτ]
theorem mass_after_discarding_positions_le {q : ℕ}
    (B : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (F : Fin q → Finset V) (counted : Finset (Fin q)) {t : ℝ} (ht : 0 < t) :
    let initialBad := B.filter (fun x =>
      ((Finset.univ.filter (fun i => x ∈ F i)).card : ℝ) < 2 * t)
    let finalBad := B.filter (fun x =>
      ((counted.filter (fun i => x ∈ F i)).card : ℝ) < t)
    mass w finalBad ≤ mass w initialBad +
      (∑ i ∈ Finset.univ \ counted, mass w (B ∩ F i)) / t := by
  classical
  intro initialBad finalBad
  let loss (x : V) := ((Finset.univ \ counted).filter (fun i => x ∈ F i)).card
  have hs (x : V) : (Finset.univ.filter (fun i => x ∈ F i)).card =
      (counted.filter (fun i => x ∈ F i)).card + loss x := by
    have h : (counted.filter (fun i => x ∈ F i)) ∪ ((Finset.univ \ counted).filter (fun i => x ∈ F i)) =
        Finset.univ.filter (fun i => x ∈ F i) := by
      ext i
      by_cases hi : i ∈ counted <;> simp [hi]
    rw [← h, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2
      (Finset.mem_filter.mp hi).1)
  have hmass :
      (∑ i ∈ Finset.univ \ counted, mass w (B ∩ F i)) = ∑ x ∈ B, (loss x : ℝ) * w x := by
    have hr (i : Fin q) : mass w (B ∩ F i) = ∑ x ∈ B, if x ∈ F i then w x else 0 := by
      rw [mass, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    simp only [hr]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, loss])
  have hB : finalBad ⊆ B := Finset.filter_subset _ _
  have hineq : t * mass w (finalBad \ initialBad) ≤ ∑ x ∈ B, (loss x : ℝ) * w x := by
    rw [mass, Finset.mul_sum]
    refine (Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right ?_ (hw x))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset.trans hB) (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (hw x)))
    obtain ⟨hf, hn⟩ := Finset.mem_sdiff.mp hx
    have hcut : (((counted.filter (fun i => x ∈ F i)).card) : ℝ) < t := (Finset.mem_filter.mp hf).2
    have htotal : 2 * t ≤ ((Finset.univ.filter (fun i => x ∈ F i)).card : ℝ) :=
      le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hB hf, h⟩)
    rw [hs, Nat.cast_add] at htotal
    linarith only [hcut, htotal]
  have hsplit : mass w finalBad ≤ mass w initialBad + mass w (finalBad \ initialBad) := by
    have hsub : finalBad ⊆ initialBad ∪ (finalBad \ initialBad) := by
      intro x hx
      by_cases hx' : x ∈ initialBad <;> simp [hx, hx']
    refine (mass_mono hw hsub).trans_eq ?_
    unfold mass
    rw [Finset.sum_union (Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_sdiff.mp hx').2 hx))]
  rw [hmass]
  have hdiv : mass w (finalBad \ initialBad) ≤ (∑ x ∈ B, (loss x : ℝ) * w x) / t :=
    (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hineq)
  linarith only [hsplit, hdiv]
theorem mean_weight_after_position_tests_le {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) {q : ℕ} (B : Finset V) (w : Ω → V → ℝ)
    (hw : ∀ ω x, 0 ≤ w ω x) (F : Ω → Fin q → Finset V)
    (kept : Ω → Prop) [DecidablePred kept] (counted : Ω → Finset (Fin q))
    {t a b : ℝ} (ht : 0 < t)
    (hinitial : μ.mean (fun ω => mass (w ω) (B.filter fun x =>
      ((Finset.univ.filter (fun i => x ∈ F ω i)).card : ℝ) < 2 * t)) ≤ a)
    (hloss : ∀ i, μ.mean (fun ω => if kept ω ∧ i ∉ counted ω then mass (w ω) (B ∩ F ω i)
      else 0) ≤ b) :
    μ.mean (fun ω => if kept ω then mass (w ω) (B.filter fun x =>
      (((counted ω).filter (fun i => x ∈ F ω i)).card : ℝ) < t) else 0) ≤
      a + (q : ℝ) * b / t := by
  classical
  let loss (i : Fin q) (ω : Ω) :=
    if kept ω ∧ i ∉ counted ω then mass (w ω) (B ∩ F ω i) else 0
  let init (ω : Ω) := mass (w ω) (B.filter fun x =>
    ((Finset.univ.filter (fun i => x ∈ F ω i)).card : ℝ) < 2 * t)
  let final (ω : Ω) := if kept ω then mass (w ω) (B.filter fun x =>
    (((counted ω).filter (fun i => x ∈ F ω i)).card : ℝ) < t) else 0
  have hpoint (ω : Ω) : final ω ≤ init ω + (∑ i, loss i ω) / t := by
    by_cases hk : kept ω
    · have hsum : ∑ i, loss i ω =
          ∑ i ∈ Finset.univ \ counted ω, mass (w ω) (B ∩ F ω i) := by
        have hfilter : ((Finset.univ : Finset (Fin q)).filter (fun i => i ∉ counted ω)) =
            Finset.univ \ counted ω := by ext i; simp
        simp only [loss, hk, true_and, ← Finset.sum_filter, hfilter]
      simp only [final, ite_eq_left hk, hsum]
      exact mass_after_discarding_positions_le B (w ω) (hw ω) (F ω) (counted ω) ht
    · have hi : 0 ≤ init ω := Finset.sum_nonneg (fun x _ => hw ω x)
      simpa [final, hk, loss] using hi
  have hsum : μ.mean (fun ω => (∑ i, loss i ω) / t) ≤ q * b / t := by
    have heq : μ.mean (fun ω => (∑ i, loss i ω) / t) =
        (∑ i, μ.mean (loss i)) / t := by
      simp only [div_eq_inv_mul, μ.mean_mul_const, μ.mean_sum]
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ ht.le
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun i _ => hloss i)
  have h := μ.mean_mono hpoint
  rw [μ.mean_add] at h
  exact h.trans (add_le_add hinitial hsum)
end LocallyRamsey
end
