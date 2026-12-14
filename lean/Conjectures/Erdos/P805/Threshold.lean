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

-- Improved bounds for locally Ramsey graphs. Apache License 2.0, see LICENSE.
-- Formalization by Abhishek Methuku. Modified and regrouped for 4.36.0.
-- https://github.com/methuku-git-hub/locally-ramsey-lean/tree/c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9

-- LocallyRamsey.Definitions
noncomputable section
namespace LocallyRamsey
def IsLocallyRamsey {V : Type*} (G : SimpleGraph V) (m r : ℕ) : Prop :=
  ∀ A : Finset V, A.card = m →
    (∃ K : Finset V, K ⊆ A ∧ G.IsNClique r K) ∧
    (∃ I : Finset V, I ⊆ A ∧ Gᶜ.IsNClique r I)
noncomputable def threshold (n r : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin n), IsLocallyRamsey G m r}
noncomputable def target (n : ℕ) : ℕ :=
  ⌈Real.logb 2 (n : ℝ)⌉₊
end LocallyRamsey
end

-- LocallyRamsey.Threshold
noncomputable section
namespace LocallyRamsey
theorem IsLocallyRamsey.mono {V : Type*} {G : SimpleGraph V} {m m' r : ℕ}
    (h : IsLocallyRamsey G m r) (hm : m ≤ m') : IsLocallyRamsey G m' r := by
  intro A hA
  obtain ⟨A₀, hsub, hcard⟩ := Finset.exists_subset_card_eq (s := A) (hA ▸ hm)
  obtain ⟨⟨K, hK, hclique⟩, ⟨I, hI, hindependent⟩⟩ := h A₀ hcard
  exact ⟨⟨K, hK.trans hsub, hclique⟩, ⟨I, hI.trans hsub, hindependent⟩⟩
theorem exists_graph_at_threshold (n r : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsLocallyRamsey G (threshold n r) r := by
  change sInf {m : ℕ | ∃ G : SimpleGraph (Fin n), IsLocallyRamsey G m r} ∈
    {m : ℕ | ∃ G : SimpleGraph (Fin n), IsLocallyRamsey G m r}
  apply Nat.sInf_mem
  refine ⟨n + 1, (⊥ : SimpleGraph (Fin n)), ?_⟩
  intro A hA
  have hcard := Finset.card_le_univ A
  simp only [Fintype.card_fin, hA] at hcard
  omega
theorem threshold_le_iff {n m r : ℕ} :
    threshold n r ≤ m ↔ ∃ G : SimpleGraph (Fin n), IsLocallyRamsey G m r := by
  constructor
  · intro hm
    obtain ⟨G, hG⟩ := exists_graph_at_threshold n r
    exact ⟨G, hG.mono hm⟩
  · intro hm
    exact Nat.sInf_le hm
theorem comap_complement {V W : Type*} (f : V ↪ W) (G : SimpleGraph W) :
    (G.comap f)ᶜ = Gᶜ.comap f := by
  ext x y
  simp [SimpleGraph.compl_adj, f.injective.ne_iff]
theorem clique_preimage_of_embedding {V W : Type*} (f : V ↪ W) {G : SimpleGraph W}
    {X : Finset V} {K : Finset W} {r : ℕ} (hK : K ⊆ X.map f) (hcl : G.IsNClique r K) :
    ∃ K' : Finset V, K' ⊆ X ∧ (G.comap f).IsNClique r K' := by
  classical
  let K' := K.preimage f f.injective.injOn
  have heq : K'.map f = K := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_preimage.mp hx
    · intro hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (hK hy)
      exact Finset.mem_map.mpr ⟨x, Finset.mem_preimage.mpr hy, rfl⟩
  refine ⟨K', Finset.preimage_subset hK, ⟨?_, ?_⟩⟩
  · intro x hx y hy hxy
    exact hcl.isClique (Finset.mem_preimage.mp hx) (Finset.mem_preimage.mp hy) (f.injective.ne hxy)
  · rw [← Finset.card_map (s := K') f, heq, hcl.card_eq]
theorem IsLocallyRamsey.comap {V W : Type*} (f : V ↪ W) {G : SimpleGraph W}
    {m r : ℕ} (h : IsLocallyRamsey G m r) : IsLocallyRamsey (G.comap f) m r := by
  intro X hx
  obtain ⟨⟨K, hK, hcl⟩, ⟨I, hI, hind⟩⟩ := h (X.map f) (by simpa using hx)
  exact ⟨clique_preimage_of_embedding f hK hcl,
    (comap_complement f G).symm ▸ clique_preimage_of_embedding f hI hind⟩
theorem threshold_mono_vertices {n N r : ℕ} (hn : n ≤ N) : threshold n r ≤ threshold N r := by
  obtain ⟨G, hG⟩ := exists_graph_at_threshold N r
  let f : Fin n ↪ Fin N := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
  exact threshold_le_iff.mpr ⟨G.comap f, hG.comap f⟩
theorem lt_threshold_iff {n r : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    a < (threshold n r : ℝ) ↔
      ∀ G : SimpleGraph (Fin n), ¬ IsLocallyRamsey G ⌊a⌋₊ r := by
  rw [← Nat.floor_lt ha, ← not_le, threshold_le_iff]
  exact not_exists
theorem target_eq_clog (n : ℕ) : target n = Nat.clog 2 n := by
  simpa [target] using Real.natCeil_logb_natCast 2 n
theorem lower_bound_of_integer_target
    (h : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ((target n : ℝ) ^ (7 / 2 : ℝ)) / (Real.log (target n : ℝ)) ^ 24
        < (threshold n (target n) : ℝ)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (Real.logb 2 (n : ℝ)) ^ (7 / 2 : ℝ) / (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 24
        < (threshold n (target n) : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := h
  refine ⟨max n₀ 256, fun n hn => ?_⟩
  let x := Real.logb 2 (n : ℝ)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast (le_max_right n₀ 256).trans hn
  have hx : 8 ≤ x := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < (n : ℝ))).2
    norm_num [Real.rpow_natCast]
    exact (le_max_right n₀ 256).trans hn
  have hxt : x ≤ (target n : ℝ) := Nat.le_ceil _
  have ht : (target n : ℝ) ≤ 2 * x := by
    have hround : (target n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    linarith
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₂' : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hlogx : 3 * Real.log 2 ≤ Real.log x := by
    have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ x := by norm_num; exact hx
    simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (3 : ℕ)) h8
  have hlogs : Real.log (target n : ℝ) ≤ Real.logb 2 x := by
    have hlogt := Real.log_le_log (show 0 < (target n : ℝ) by linarith) ht
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : x ≠ 0)] at hlogt
    rw [Real.logb, le_div_iff₀ hlog₂]
    nlinarith [mul_nonneg (show 0 ≤ 3 / 4 - Real.log 2 by linarith)
      (show 0 ≤ Real.log x + Real.log 2 by linarith)]
  have hlogt : 0 < Real.log (target n : ℝ) := Real.log_pos (by linarith)
  have hcomp : x ^ (7 / 2 : ℝ) / (Real.logb 2 x) ^ 24 ≤
      ((target n : ℝ) ^ (7 / 2 : ℝ)) / (Real.log (target n : ℝ)) ^ 24 := by
    gcongr
  exact hcomp.trans_lt (hn₀ n ((le_max_left n₀ 256).trans hn))
end LocallyRamsey
end

-- LocallyRamsey.FiniteProbability
noncomputable section
namespace LocallyRamsey
open scoped BigOperators
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  total : ∑ ω, prob ω = 1
namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω]
def mean (μ : FiniteLaw Ω) (X : Ω → ℝ) : ℝ := ∑ ω, μ.prob ω * X ω
theorem mean_mono (μ : FiniteLaw Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    μ.mean X ≤ μ.mean Y := by
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)
theorem mean_nonneg (μ : FiniteLaw Ω) {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) :
    0 ≤ μ.mean X := Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (h ω)
theorem mean_add (μ : FiniteLaw Ω) (X Y : Ω → ℝ) :
    μ.mean (fun ω => X ω + Y ω) = μ.mean X + μ.mean Y := by
  simp [mean, mul_add, Finset.sum_add_distrib]
theorem mean_mul_const (μ : FiniteLaw Ω) (a : ℝ) (X : Ω → ℝ) :
    μ.mean (fun ω => a * X ω) = a * μ.mean X := by
  simp [mean, Finset.mul_sum, mul_left_comm]
theorem mean_sum {κ : Type*} (μ : FiniteLaw Ω) (A : Finset κ) (X : κ → Ω → ℝ) :
    μ.mean (fun ω => ∑ x ∈ A, X x ω) = ∑ x ∈ A, μ.mean (X x) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
noncomputable def event (μ : FiniteLaw Ω) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω ∈ Finset.univ.filter P, μ.prob ω
theorem event_mono (μ : FiniteLaw Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    μ.event P ≤ μ.event Q := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => μ.nonneg ω)
  intro ω hω
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h ω (Finset.mem_filter.mp hω).2⟩
theorem mean_indicator (μ : FiniteLaw Ω) (P : Ω → Prop) [DecidablePred P] :
    μ.mean (fun ω => if P ω then 1 else 0) = μ.event P := by
  classical
  simp only [mean, event, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : P ω <;> simp [h]
theorem mean_const (μ : FiniteLaw Ω) (a : ℝ) : μ.mean (fun _ => a) = a := by
  rw [mean, ← Finset.sum_mul, μ.total, one_mul]
theorem sq_mean_le_mean_sq (μ : FiniteLaw Ω) (X : Ω → ℝ) :
    μ.mean X ^ 2 ≤ μ.mean (fun ω => X ω ^ 2) := by
  let m := μ.mean X
  have h := μ.mean_nonneg (X := fun ω => (X ω - m) ^ 2) (fun ω => sq_nonneg _)
  have hid : (fun ω => (X ω - m) ^ 2) =
      fun ω => (X ω ^ 2 + (-2 * m) * X ω) + m ^ 2 := by
    funext ω
    ring
  rw [hid, μ.mean_add, μ.mean_add, μ.mean_mul_const, μ.mean_const] at h
  change m ^ 2 ≤ _
  nlinarith only [h]
theorem prob_ge_le (μ : FiniteLaw Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    {a : ℝ} (ha : 0 < a) :
    (∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), μ.prob ω) ≤ μ.mean X / a := by
  classical
  rw [le_div_iff₀ ha, Finset.sum_mul]
  calc
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), μ.prob ω * X ω :=
      Finset.sum_le_sum fun ω hω =>
        mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (μ.nonneg ω)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ω _ _ => mul_nonneg (μ.nonneg ω) (hX ω)
theorem mean_exp_le (μ : FiniteLaw Ω) (X : Ω → ℝ)
    (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    μ.mean (fun ω => Real.exp (t * X ω)) ≤
      Real.exp ((Real.exp t - 1) * μ.mean X) := by
  have hchord (ω : Ω) : Real.exp (t * X ω) ≤
      1 + (Real.exp t - 1) * X ω := by
    have hx : 0 ≤ X ω ∧ X ω ≤ 1 := hX ω
    have hweights : 1 - X ω + X ω = 1 := sub_add_cancel _ _
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (sub_nonneg.mpr hx.2) hx.1 hweights
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rw [mul_comm t]
    linarith
  calc
    _ ≤ μ.mean (fun ω => 1 + (Real.exp t - 1) * X ω) := μ.mean_mono hchord
    _ = ((Real.exp t - 1) * μ.mean X) + 1 := by
      rw [μ.mean_add, μ.mean_const, μ.mean_mul_const, add_comm]
    _ ≤ _ := Real.add_one_le_exp _
theorem event_ge_le (μ : FiniteLaw Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    {a : ℝ} (ha : 0 < a) : μ.event (fun ω => a ≤ X ω) ≤ μ.mean X / a := by
  classical
  exact μ.prob_ge_le hX ha
theorem event_exists_le_sum {κ : Type*} [Fintype κ]
    (μ : FiniteLaw Ω) (P : κ → Ω → Prop) :
    μ.event (fun ω => ∃ k, P k ω) ≤ ∑ k, μ.event (P k) := by
  classical
  simp_rw [← μ.mean_indicator]
  rw [← μ.mean_sum]
  apply μ.mean_mono
  intro ω
  by_cases hex : ∃ k, P k ω
  · obtain ⟨k, hk⟩ := hex
    rw [ite_eq_left ⟨k, hk⟩]
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => if P j ω then (1 : ℝ) else 0)
      (fun j _ => by split <;> positivity) (Finset.mem_univ k)
    simpa [hk] using h
  · rw [ite_eq_right hex]
    exact Finset.sum_nonneg fun k _ => by split <;> positivity
def staged {Ω' : Type*} [Fintype Ω'] (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') :
    FiniteLaw (Ω × Ω') where
  prob s := μ.prob s.1 * (ν s.1).prob s.2
  nonneg s := mul_nonneg (μ.nonneg s.1) ((ν s.1).nonneg s.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, fun ω => (ν ω).total, mul_one, μ.total]
theorem staged_mean {Ω' : Type*} [Fintype Ω'] (μ : FiniteLaw Ω)
    (ν : Ω → FiniteLaw Ω') (X : Ω × Ω' → ℝ) :
    (μ.staged ν).mean X = μ.mean (fun ω => (ν ω).mean (fun ω' => X (ω, ω'))) := by
  simp only [mean, staged, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
theorem staged_conditional_mass {Ω' : Type*} [Fintype Ω']
    (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') (ω : Ω) (hω : 0 < μ.prob ω)
    (ω' : Ω') :
    (μ.staged ν).prob (ω, ω') / (μ.staged ν).event (fun s => s.1 = ω) =
      (ν ω).prob ω' := by
  classical
  have hfirst : (μ.staged ν).event (fun s => s.1 = ω) = μ.prob ω := by
    rw [← mean_indicator, staged_mean]
    have hmean (a : Ω) :
        (ν a).mean (fun _ => if a = ω then (1 : ℝ) else 0) = if a = ω then 1 else 0 :=
      (ν a).mean_const _
    simp_rw [hmean]
    simp [mean, mul_ite, Finset.sum_ite_eq']
  rw [hfirst]
  change (μ.prob ω * (ν ω).prob ω') / μ.prob ω = _
  field_simp
theorem event_nonneg (μ : FiniteLaw Ω) (P : Ω → Prop) : 0 ≤ μ.event P := by
  classical
  exact Finset.sum_nonneg fun ω _ => μ.nonneg ω
theorem event_not (μ : FiniteLaw Ω) (P : Ω → Prop) :
    μ.event (fun ω => ¬ P ω) = 1 - μ.event P := by
  classical
  rw [← mean_indicator, ← mean_indicator, eq_sub_iff_add_eq, ← mean_add]
  have hone : (fun ω => (if ¬ P ω then (1 : ℝ) else 0) + (if P ω then 1 else 0)) =
      fun _ => 1 := by
    funext ω
    by_cases h : P ω <;> simp [h]
  rw [hone, mean_const]
theorem staged_event {Ω' : Type*} [Fintype Ω']
    (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') (P : Ω × Ω' → Prop) :
    (μ.staged ν).event P = μ.mean (fun ω => (ν ω).event (fun ω' => P (ω, ω'))) := by
  classical
  rw [← mean_indicator, staged_mean]
  simp_rw [mean_indicator]
theorem event_lt_one_exists_not (μ : FiniteLaw Ω) {P : Ω → Prop}
    (h : μ.event P < 1) : ∃ ω, ¬ P ω := by
  classical
  by_contra! he
  unfold event at h
  simp [he, μ.total] at h
theorem bad_inner_mean_le {Ω' κ : Type*} [Fintype Ω'] [Fintype κ]
    (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') (X : κ → Ω × Ω' → ℝ)
    {bound limit : ℝ} (hlimit : 0 < limit) (hX : ∀ k s, 0 ≤ X k s)
    (hmean : ∀ k, (μ.staged ν).mean (X k) ≤ bound) :
    μ.event (fun ω => ∃ k, limit < (ν ω).mean (fun ω' => X k (ω, ω'))) ≤
      (Fintype.card κ : ℝ) * (bound / limit) := by
  classical
  let Y := fun k ω => (ν ω).mean (fun ω' => X k (ω, ω'))
  calc
    _ ≤ ∑ k, μ.event (fun ω => limit < Y k ω) :=
      μ.event_exists_le_sum _
    _ ≤ ∑ _k : κ, bound / limit := by
      apply Finset.sum_le_sum
      intro k _
      have hnonneg (ω : Ω) : 0 ≤ Y k ω := (ν ω).mean_nonneg fun ω' => hX k (ω, ω')
      calc
        _ ≤ μ.event (fun ω => limit ≤ Y k ω) := μ.event_mono fun _ h => h.le
        _ ≤ μ.mean (Y k) / limit := μ.event_ge_le hnonneg hlimit
        _ ≤ _ := by
          rw [← μ.staged_mean ν (X k)]
          exact div_le_div_of_nonneg_right (hmean k) hlimit.le
    _ = _ := by simp
section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
def product (μ : ∀ i, FiniteLaw (S i)) : FiniteLaw ((i : ι) → S i) where
  prob ω := ∏ i, (μ i).prob (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (μ i).nonneg (ω i)
  total := by
    classical
    rw [← Fintype.prod_sum]
    simp [(μ _).total]
theorem mean_product (μ : ∀ i, FiniteLaw (S i)) (X : ∀ i, S i → ℝ) :
    (product μ).mean (fun ω => ∏ i, X i (ω i)) = ∏ i, (μ i).mean (X i) := by
  classical
  simp only [mean, product, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i ω => (μ i).prob ω * X i ω)).symm
theorem mean_exp_sum_le (μ : ∀ i, FiniteLaw (S i)) (X : ∀ i, S i → ℝ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (product μ).mean (fun ω => Real.exp (t * ∑ i, X i (ω i))) ≤
      Real.exp ((Real.exp t - 1) * ∑ i, (μ i).mean (X i)) := by
  have heq : (fun ω : (i : ι) → S i => Real.exp (t * ∑ i, X i (ω i))) =
      fun ω => ∏ i, Real.exp (t * X i (ω i)) := by
    funext ω
    rw [Finset.mul_sum, Real.exp_sum]
  rw [heq, mean_product μ (fun i ω => Real.exp (t * X i ω)), Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀
    (fun i _ => (μ i).mean_nonneg (fun _ => (Real.exp_pos _).le))
    (fun i _ => (μ i).mean_exp_le _ (hX i) t)
theorem prob_sum_ge_le (μ : ∀ i, FiniteLaw (S i)) (X : ∀ i, S i → ℝ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (product μ).event (fun ω => a ≤ ∑ i, X i (ω i)) ≤
      Real.exp ((Real.exp t - 1) * (∑ i, (μ i).mean (X i)) - t * a) := by
  classical
  let Y : ((i : ι) → S i) → ℝ := fun ω => Real.exp (t * ∑ i, X i (ω i))
  have hevent (ω : (i : ι) → S i) : Real.exp (t * a) ≤ Y ω ↔ a ≤ ∑ i, X i (ω i) := by
    dsimp [Y]
    rw [Real.exp_le_exp, mul_le_mul_iff_right₀ ht]
  have h := (product μ).prob_ge_le (X := Y) (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos (t * a))
  simp only [hevent] at h
  unfold event
  refine h.trans ?_
  rw [Real.exp_sub]
  exact div_le_div_of_nonneg_right (mean_exp_sum_le μ X hX t) (Real.exp_pos _).le
theorem prob_sum_le_half_mean (μ : ∀ i, FiniteLaw (S i)) (X : ∀ i, S i → ℝ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    (product μ).event (fun ω => ∑ i, X i (ω i) ≤ (∑ i, (μ i).mean (X i)) / 2) ≤
      Real.exp (-(∑ i, (μ i).mean (X i)) / 8) := by
  let m := ∑ i, (μ i).mean (X i)
  let Y : ((i : ι) → S i) → ℝ := fun ω => Real.exp (-(Real.log 2) * ∑ i, X i (ω i))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ =>
    (μ i).mean_nonneg fun ω => (show 0 ≤ X i ω ∧ X i ω ≤ 1 from hX i ω).1
  have hmarkov := (product μ).event_ge_le (X := Y) (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos (-(Real.log 2) * (m / 2)))
  have hmoment := mean_exp_sum_le μ X hX (-(Real.log 2))
  have heq : Real.exp (-(Real.log 2)) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [heq, show (1 : ℝ) / 2 - 1 = -1 / 2 by norm_num] at hmoment
  calc
    _ ≤ (product μ).event (fun ω => Real.exp (-(Real.log 2) * (m / 2)) ≤ Y ω) :=
      (product μ).event_mono fun ω hω =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω (neg_nonpos.mpr hlog.le))
    _ ≤ _ := hmarkov
    _ ≤ Real.exp ((-1 / 2) * m) / Real.exp (-(Real.log 2) * (m / 2)) :=
      div_le_div_of_nonneg_right hmoment (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have hlog' : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlog'.le) hm]
end Product
end FiniteLaw
end LocallyRamsey
end

-- LocallyRamsey.Overlap
noncomputable section
namespace LocallyRamsey
open scoped BigOperators
variable {V : Type*}
def mass (w : V → ℝ) (A : Finset V) : ℝ := ∑ x ∈ A, w x
theorem mass_mono {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {A B : Finset V} (hAB : A ⊆ B) : mass w A ≤ mass w B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB (fun x _ _ => hw x)
variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def closedNeighbors (B : Finset V) (x : V) : Finset V :=
  B.filter (fun y => x = y ∨ G.Adj x y)
def nonNeighbors (B : Finset V) (x : V) : Finset V :=
  B.filter (fun y => ¬(x = y ∨ G.Adj x y))
noncomputable def marked (w : V → ℝ) (B : Finset V) (γ : ℝ) : Finset V :=
  B.filter (fun x => γ < mass w (closedNeighbors G B x))
theorem mem_marked {w : V → ℝ} {B : Finset V} {γ : ℝ} {x : V} :
    x ∈ marked G w B γ ↔ x ∈ B ∧ γ < mass w (closedNeighbors G B x) := by
  classical
  simp [marked]
def adjacentPairMass (w : V → ℝ) (C : Finset V) : ℝ :=
  ∑ x ∈ C, w x * mass w (closedNeighbors G C x)
theorem adjacentPairMass_le {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {B : Finset V} (hB : mass w B ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ C : Finset V, C ⊆ B →
      adjacentPairMass G w C ≤ γ * mass w C + mass w (marked G w B γ) := by
  intro C hCB
  classical
  calc
    adjacentPairMass G w C ≤
        ∑ x ∈ C, (γ * w x + if x ∈ marked G w B γ then w x else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hmarked : x ∈ marked G w B γ
      · have hsub : closedNeighbors G C x ⊆ B :=
          (Finset.filter_subset _ _).trans hCB
        have h := mul_le_mul_of_nonneg_left ((mass_mono hw hsub).trans hB) (hw x)
        simp only [hmarked, ite_true, mul_one] at h ⊢
        linarith [mul_nonneg hγ (hw x)]
      · have hcut : mass w (closedNeighbors G B x) ≤ γ := by
          by_contra! hlarge
          exact hmarked (Finset.mem_filter.mpr ⟨hCB hx, hlarge⟩)
        have hsub : closedNeighbors G C x ⊆ closedNeighbors G B x :=
          Finset.filter_subset_filter _ hCB
        simpa [hmarked, mul_comm] using
          mul_le_mul_of_nonneg_left ((mass_mono hw hsub).trans hcut) (hw x)
    _ = γ * mass w C + mass w (C ∩ marked G w B γ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      simp [mass, Finset.filter_mem_eq_inter]
    _ ≤ _ := add_le_add_right (mass_mono hw Finset.inter_subset_right) _
theorem mean_adjacentPairMass_le {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (w : Ω → V → ℝ) (B : Finset V)
    (hw : ∀ ω x, 0 ≤ w ω x) (hB : ∀ ω, mass (w ω) B ≤ 1)
    {γ error : ℝ} (hγ : 0 ≤ γ)
    (herror : μ.mean (fun ω => mass (w ω) (marked G (w ω) B γ)) ≤ error) :
    ∀ C : Finset V, C ⊆ B →
      μ.mean (fun ω => adjacentPairMass G (w ω) C) ≤
        γ * μ.mean (fun ω => mass (w ω) C) + error := by
  intro C hCB
  calc
    _ ≤ μ.mean (fun ω => γ * mass (w ω) C + mass (w ω) (marked G (w ω) B γ)) :=
      μ.mean_mono fun ω => adjacentPairMass_le G (hw ω) (hB ω) hγ C hCB
    _ ≤ _ := by
      rw [μ.mean_add, μ.mean_mul_const]
      exact add_le_add_right herror _
omit [DecidableEq V] in
theorem mean_companion_mass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] (μ : ∀ i, FiniteLaw (S i))
    (base : V → ℝ) (L : V → (i : ι) → S i → ℝ)
    (A : Finset V) (hone : ∀ x ∈ A, ∀ i, (μ i).mean (L x i) = 1) (w : ((i : ι) → S i) → V → ℝ)
    (htest : ∀ ω x, w ω x ≤ base x * ∏ i, L x i (ω i)) :
    (FiniteLaw.product μ).mean (fun ω => mass (w ω) A) ≤ mass base A := by
  let ν := FiniteLaw.product μ
  calc
    _ ≤ ν.mean (fun ω => ∑ x ∈ A, base x * ∏ i, L x i (ω i)) :=
      ν.mean_mono fun ω => Finset.sum_le_sum fun x _ => htest ω x
    _ = _ := by
      rw [ν.mean_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [ν.mean_mul_const, FiniteLaw.mean_product μ (L x)]
      simp [hone x hx]
theorem mean_marked_endpoint_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] (μ : ∀ i, FiniteLaw (S i))
    (B : Finset V) (endpoint : V → ℝ) (hendpoint : ∀ x, 0 ≤ endpoint x)
    (htotal : mass endpoint B ≤ 1)
    (X : V → (i : ι) → S i → ℝ)
    (hX : ∀ x ∈ B, ∀ i ω, X x i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ x ∈ B, 0 < endpoint x → ∑ i, (μ i).mean (X x i) ≤ 1 / 8)
    (H : ((i : ι) → S i) → Finset V)
    (hH : ∀ ω, H ω ⊆ B) (cutoff : ℝ)
    (hmark : ∀ ω x, x ∈ H ω → cutoff - 1 ≤ ∑ i, X x i (ω i)) :
    (FiniteLaw.product μ).mean (fun ω => mass endpoint (H ω)) ≤
      Real.exp (1 / 8 - Real.log 2 * (cutoff - 1)) := by
  classical
  let ν := FiniteLaw.product μ
  let bound := Real.exp (1 / 8 - Real.log 2 * (cutoff - 1))
  have hhit (x : V) (hx : x ∈ B) (hpos : 0 < endpoint x) :
      ν.event (fun ω => x ∈ H ω) ≤ bound := by
    have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ ν.event (fun ω => cutoff - 1 ≤ ∑ i, X x i (ω i)) :=
        ν.event_mono (fun ω => hmark ω x)
      _ ≤ Real.exp ((Real.exp (Real.log 2) - 1) * (∑ i, (μ i).mean (X x i)) -
          Real.log 2 * (cutoff - 1)) := by
        exact FiniteLaw.prob_sum_ge_le μ (X x) (hX x hx) ht _
      _ ≤ bound := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        linarith [hmean x hx hpos]
  have hmass (ω : (i : ι) → S i) :
      mass endpoint (H ω) = ∑ x ∈ B, endpoint x * (if x ∈ H ω then 1 else 0) := by
    have heq : B.filter (fun x => x ∈ H ω) = H ω := by
      ext x
      exact Finset.mem_filter.trans ⟨And.right, fun hx => ⟨hH ω hx, hx⟩⟩
    simp only [mass, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, heq]
  calc
    _ = ∑ x ∈ B, endpoint x * ν.event (fun ω => x ∈ H ω) := by
      change ν.mean (fun ω => mass endpoint (H ω)) = _
      rw [funext hmass, ν.mean_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [ν.mean_mul_const, ν.mean_indicator]
    _ ≤ ∑ x ∈ B, endpoint x * bound :=
      Finset.sum_le_sum fun x hx => by
        by_cases hpos : 0 < endpoint x
        · exact mul_le_mul_of_nonneg_left (hhit x hx hpos) (hendpoint x)
        · rw [le_antisymm (le_of_not_gt hpos) (hendpoint x), zero_mul, zero_mul]
    _ = mass endpoint B * bound := by rw [← Finset.sum_mul, mass]
    _ ≤ bound := by
      simpa using mul_le_mul_of_nonneg_right htotal (Real.exp_pos _).le
theorem event_exists_bad_overlap_le {Ω Ω' κ : Type*}
    [Fintype Ω] [Fintype Ω'] [Fintype κ]
    (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω')
    (B : κ → Ω → Finset V) (w : κ → Ω × Ω' → V → ℝ)
    (hw : ∀ k s x, 0 ≤ w k s x) (hB : ∀ k ω ω', mass (w k (ω, ω')) (B k ω) ≤ 1)
    {γ bound limit : ℝ} (hγ : 0 ≤ γ) (hlimit : 0 < limit)
    (hmark : ∀ k, (μ.staged ν).mean (fun s => mass (w k s) (marked G (w k s) (B k s.1) γ)) ≤ bound) :
    μ.event (fun ω => ∃ k C, C ⊆ B k ω ∧
      γ * (ν ω).mean (fun ω' => mass (w k (ω, ω')) C) + limit <
        (ν ω).mean (fun ω' => adjacentPairMass G (w k (ω, ω')) C)) ≤
      (Fintype.card κ : ℝ) * (bound / limit) := by
  let X := fun k (s : Ω × Ω') => mass (w k s) (marked G (w k s) (B k s.1) γ)
  refine (μ.event_mono ?_).trans (μ.bad_inner_mean_le ν X hlimit ?_ hmark)
  · rintro ω ⟨k, C, hCB, hbad⟩
    refine ⟨k, lt_of_not_ge fun hmarkAvg => ?_⟩
    have hgood := mean_adjacentPairMass_le G (ν ω) (fun ω' => w k (ω, ω'))
      (B k ω) (fun ω' x => hw k (ω, ω') x) (hB k ω) hγ hmarkAvg C hCB
    exact (not_lt_of_ge hgood) hbad
  · intro k s
    exact Finset.sum_nonneg fun x _ => hw k s x
theorem pairMass_split (w : V → ℝ) (C : Finset V) :
    mass w C ^ 2 = adjacentPairMass G w C +
      ∑ x ∈ C, w x * mass w (nonNeighbors G C x) := by
  rw [pow_two]
  simp only [mass, adjacentPairMass, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← mul_add]
  congr 1
  exact (Finset.sum_filter_add_sum_filter_not C (fun y => x = y ∨ G.Adj x y) w).symm
theorem position_mass_le {T γ δ v D ell : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hv : 0 ≤ v)
    (hD : 0 < D) (hell : 0 < ell)
    (h : T ^ 2 ≤ (γ + δ + 4 * v / (D * ell)) * T + δ ^ 2) :
    ell * T ≤ 4 * v / D + (γ + 2 * δ) * ell := by
  have hmul : 4 * v / (D * ell) * ell = 4 * v / D := by
    field_simp
  by_cases hsmall : T ≤ δ
  · have hv' : 0 ≤ 4 * v / D := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hsmall hell.le,
      mul_nonneg hγ hell.le, mul_nonneg hδ hell.le, hv']
  · have hbig : δ < T := lt_of_not_ge hsmall
    have hδsq : δ ^ 2 ≤ δ * T := by nlinarith only [mul_le_mul_of_nonneg_left hbig.le hδ]
    have hT' : T ≤ γ + 2 * δ + 4 * v / (D * ell) := by
      by_contra! hbad
      nlinarith only [h, hδsq, mul_pos (sub_pos.mpr hbad) (hδ.trans_lt hbig)]
    have hp := mul_le_mul_of_nonneg_right hT' hell.le
    rw [add_mul, hmul] at hp
    simpa only [mul_comm T ell, add_comm (_ * ell)] using hp
theorem mean_position_mass_le {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (w : Ω → V → ℝ) (B C : Finset V) (hCB : C ⊆ B)
    (hw : ∀ ω x, 0 ≤ w ω x) (hB : ∀ ω, mass (w ω) B ≤ 1)
    {γ δ v D ell : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hv : 0 ≤ v) (hD : 0 < D) (hell : 0 < ell)
    (hmarked : μ.mean (fun ω => mass (w ω) (marked G (w ω) B γ)) ≤ δ ^ 2)
    (hnonadj : μ.mean (fun ω => ∑ x ∈ C, w ω x * mass (w ω) (nonNeighbors G C x)) ≤
      (δ + 4 * v / (D * ell)) * μ.mean (fun ω => mass (w ω) C)) :
    ell * μ.mean (fun ω => mass (w ω) C) ≤ 4 * v / D + (γ + 2 * δ) * ell := by
  apply position_mass_le hγ hδ hv hD hell
  calc
    _ ≤ μ.mean (fun ω => mass (w ω) C ^ 2) := μ.sq_mean_le_mean_sq _
    _ = μ.mean (fun ω => adjacentPairMass G (w ω) C) +
        μ.mean (fun ω => ∑ x ∈ C, w ω x * mass (w ω) (nonNeighbors G C x)) := by
      simp_rw [pairMass_split G, μ.mean_add]
    _ ≤ _ := by
      have hadj := mean_adjacentPairMass_le G μ w B hw hB hγ hmarked C hCB
      linarith
theorem overlap_bounds_incompatible {m v g γ D A : ℝ}
    (hg : 0 < g) (hgv : g ≤ v) (hγ : 0 < γ) (hD : 0 < D) (hA : 0 ≤ A)
    (hsmall : 4 / (D * γ) + A * γ / g < 1 / 9)
    (hlower : γ * v / 9 ≤ m) (hupper : m ≤ 4 * v / D + A * γ ^ 2) : False := by
  have hv : 0 < v := hg.trans_le hgv
  have hratio : (1 : ℝ) / 9 ≤ 4 / (D * γ) + A * γ / v := by
    have h := (div_le_div_iff_of_pos_right (mul_pos hγ hv)).2 (hlower.trans hupper)
    have hleft : (γ * v / 9) / (γ * v) = 1 / 9 := by field_simp
    have hright : (4 * v / D + A * γ ^ 2) / (γ * v) = 4 / (D * γ) + A * γ / v := by
      field_simp
    rw [hleft, hright] at h
    exact h
  have hdenom := div_le_div_of_nonneg_left (mul_nonneg hA hγ.le) hg hgv
  linarith
end LocallyRamsey
end

-- LocallyRamsey.Lower.Recording
noncomputable section
namespace LocallyRamsey
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def neighborsIn (X : Finset V) (x : V) : Finset V :=
  X.filter fun y => G.Adj x y
def recordRemainder (choose : Finset V → Option V) (R : Finset V) :
    ℕ → Finset V → Finset V
  | 0, X => X
  | n + 1, X => match choose X with
    | none => X
    | some x => recordRemainder choose R n
        (if x ∈ R then nonNeighbors G X x else X.erase x)
theorem recording_core (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (c D : ℝ) (hD : 1 < D) (Q : Finset V)
    (hQ : Gᶜ.IsClique (Q : Set V))
    (choose : Finset V → Option V)
    (hnone : ∀ X, choose X = none →
      ∀ x ∈ X, mass w (neighborsIn G X x) ≤ (mass w X + c) / D)
    (hsome : ∀ X x, choose X = some x →
      x ∈ X ∧ (mass w X + c) / D < mass w (neighborsIn G X x))
    (n : ℕ) (X : Finset V) (hcard : X.card ≤ n) :
    ∃ R Y : Finset V,
      R ⊆ Q ∩ X ∧ Y ⊆ X ∧ Disjoint R Y ∧
      Q ∩ X ⊆ R ∪ Y ∧
      (∀ x ∈ R, ∀ y ∈ Y, ¬ G.Adj x y) ∧
      (∀ y ∈ Y, mass w (neighborsIn G Y y) ≤ (mass w Y + c) / D) ∧
      mass w Y + c ≤ (1 - 1 / D) ^ R.card * (mass w X + c) ∧
      ∀ R' : Finset V, Disjoint R' X → recordRemainder G choose (R ∪ R') n X = Y := by
  have hfactor : 0 ≤ 1 - 1 / D := sub_nonneg.mpr (div_le_one (by linarith) |>.mpr hD.le)
  induction n generalizing X with
  | zero =>
    have hX : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst X
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp [mass], by simp [recordRemainder]⟩
  | succ n ih =>
    cases hchoice : choose X with
    | none =>
      exact ⟨∅, X, by simp, fun _ hx => hx, by simp, by simp, by simp,
        hnone X hchoice, by simp, by simp [recordRemainder, hchoice]⟩
    | some x =>
      obtain ⟨hx, hhigh⟩ := hsome X x hchoice
      by_cases hxQ : x ∈ Q
      · let A := nonNeighbors G X x
        have hAsub : A ⊆ X := Finset.filter_subset _ _
        have hxA : x ∉ A := by simp [A, nonNeighbors]
        have hAcard : A.card ≤ n := by
          have h := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hAsub, fun h => hxA (h ▸ hx)⟩)
          omega
        obtain ⟨R, Y, hR, hY, hdisj, hcover, hcross, hdeg, hpot, hrec⟩ := ih A hAcard
        have hxR : x ∉ R := fun h => hxA (Finset.mem_inter.mp (hR h)).2
        have hxY : x ∉ Y := fun h => hxA (hY h)
        have hneg (y : V) (hy : y ∈ A) : ¬ G.Adj x y := by
          exact fun hadj => (Finset.mem_filter.mp hy).2 (Or.inr hadj)
        have hpartition : Disjoint A (neighborsIn G X x) :=
          Finset.disjoint_left.mpr fun y hy hy' => hneg y hy (Finset.mem_filter.mp hy').2
        have hsum : mass w A + mass w (neighborsIn G X x) ≤ mass w X := by
          simp only [mass]
          rw [← Finset.sum_union hpartition]
          exact mass_mono hw (Finset.union_subset hAsub (Finset.filter_subset _ _))
        have hstep : mass w A + c ≤ (1 - 1 / D) * (mass w X + c) := by
          rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
          linarith
        refine ⟨insert x R, Y, ?_, hY.trans hAsub, ?_, ?_, ?_, hdeg, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_inter.mpr ⟨hxQ, hx⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hR hy)).1,
              hAsub ((Finset.mem_inter.mp (hR hy)).2)⟩
        · exact Finset.disjoint_left.mpr fun y hy hyY => by
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact hxY hyY
            · exact Finset.disjoint_left.mp hdisj hy hyY
        · intro y hy
          obtain ⟨hyQ, hyX⟩ := Finset.mem_inter.mp hy
          by_cases hyx : y = x
          · simp [hyx]
          · have hyA : y ∈ A := by
              refine Finset.mem_filter.mpr ⟨hyX, ?_⟩
              have hc := hQ hxQ hyQ (Ne.symm hyx)
              exact fun h => h.elim (Ne.symm hyx) ((SimpleGraph.compl_adj G x y).mp hc).2
            have hh := hcover (Finset.mem_inter.mpr ⟨hyQ, hyA⟩)
            rcases Finset.mem_union.mp hh with hh | hh
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hh)
            · exact Finset.mem_union_right _ hh
        · intro y hy z hz
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hneg z (hY hz)
          · exact hcross y hy z hz
        · rw [Finset.card_insert_of_notMem hxR, pow_succ, mul_assoc]
          exact hpot.trans (mul_le_mul_of_nonneg_left hstep (pow_nonneg hfactor _))
        · intro R' hR'
          have hR'A : Disjoint (insert x R') A :=
            Finset.disjoint_left.mpr fun y hy hyA => by
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact hxA hyA
              · exact Finset.disjoint_left.mp hR' hy (hAsub hyA)
          have hrearrange : (insert x R) ∪ R' = R ∪ insert x R' := by
            ext z
            simp only [Finset.mem_union, Finset.mem_insert]
            tauto
          rw [recordRemainder, hchoice]
          simp only [Finset.mem_union, Finset.mem_insert_self, true_or, ite_true]
          rw [hrearrange]
          exact hrec _ hR'A
      · let A := X.erase x
        have hAsub : A ⊆ X := Finset.erase_subset _ _
        have hAcard : A.card ≤ n := by
          have hlt := Finset.card_erase_lt_of_mem hx
          dsimp [A]
          omega
        obtain ⟨R, Y, hR, hY, hdisj, hcover, hcross, hdeg, hpot, hrec⟩ := ih A hAcard
        have hRsub : R ⊆ Q ∩ X := by
          intro y hy
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hR hy)).1,
            hAsub ((Finset.mem_inter.mp (hR hy)).2)⟩
        refine ⟨R, Y, hRsub, hY.trans hAsub, hdisj, ?_, hcross, hdeg, ?_, ?_⟩
        · intro y hy
          obtain ⟨hyQ, hyX⟩ := Finset.mem_inter.mp hy
          exact hcover (Finset.mem_inter.mpr ⟨hyQ, Finset.mem_erase.mpr
            ⟨fun heq => hxQ (heq ▸ hyQ), hyX⟩⟩)
        · exact hpot.trans (mul_le_mul_of_nonneg_left
            (add_le_add_left (mass_mono hw hAsub) c) (pow_nonneg hfactor _))
        · intro R' hR'
          have hxRR' : x ∉ R ∪ R' := by
            simp only [Finset.mem_union, not_or]
            exact ⟨fun h => hxQ (Finset.mem_inter.mp (hR h)).1,
              fun h => Finset.disjoint_left.mp hR' h hx⟩
          simp only [recordRemainder, hchoice, ite_eq_right hxRR']
          exact hrec _ (hR'.mono_right hAsub)
section FixedOrder
variable [LinearOrder V]
noncomputable def chooseHeavy (w : V → ℝ) (c D : ℝ) (X : Finset V) : Option V := by
  classical
  let bad := X.filter fun x => (mass w X + c) / D < mass w (neighborsIn G X x)
  exact if h : bad.Nonempty then some (bad.min' h) else none
omit [DecidableEq V] in
theorem chooseHeavy_none (w : V → ℝ) (c D : ℝ) (X : Finset V)
    (hnone : chooseHeavy G w c D X = none) :
    ∀ x ∈ X, mass w (neighborsIn G X x) ≤ (mass w X + c) / D := by
  classical
  intro x hx
  by_contra! hbad
  unfold chooseHeavy at hnone
  dsimp only at hnone
  split at hnone
  · contradiction
  · rename_i hn
    exact hn (⟨x, Finset.mem_filter.mpr ⟨hx, hbad⟩⟩)
omit [DecidableEq V] in
theorem chooseHeavy_some (w : V → ℝ) (c D : ℝ) (X : Finset V) (x : V)
    (hsome : chooseHeavy G w c D X = some x) :
    x ∈ X ∧ (mass w X + c) / D < mass w (neighborsIn G X x) := by
  classical
  unfold chooseHeavy at hsome
  dsimp only at hsome
  split at hsome
  · rename_i hbad
    injection hsome with hmin
    rw [← hmin]
    exact Finset.mem_filter.mp (Finset.min'_mem _ hbad)
  · contradiction
theorem records_le_of_potential {D η W M Y : ℝ} {k : ℕ}
    (hD : 1 < D) (hη : 0 < η) (hW : 0 < W) (hM : M ≤ W) (hY : 0 ≤ Y)
    (hpot : Y + η * W ≤ (1 - 1 / D) ^ k * (M + η * W)) :
    k ≤ ⌈D * Real.log (1 + 1 / η)⌉₊ := by
  have hDpos : 0 < D := by linarith
  have hfactor : 0 ≤ 1 - 1 / D := sub_nonneg.mpr ((div_le_one hDpos).mpr hD.le)
  have hexp : 1 - 1 / D ≤ Real.exp (-(1 / D)) := by
    linarith [Real.add_one_le_exp (-(1 / D))]
  have hcap : (1 - 1 / D) ^ k * (M + η * W) ≤
      Real.exp (-((k : ℝ) / D)) * ((1 + η) * W) := by
    have hp := pow_le_pow_left₀ hfactor hexp k
    rw [← Real.exp_nat_mul] at hp
    rw [show (k : ℝ) * -(1 / D) = -((k : ℝ) / D) by ring] at hp
    calc
      _ ≤ (1 - 1 / D) ^ k * ((1 + η) * W) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hfactor _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  have hc : η * W ≤ Real.exp (-((k : ℝ) / D)) * ((1 + η) * W) :=
    (le_add_of_nonneg_left hY).trans (hpot.trans hcap)
  have hr := mul_le_mul_of_nonneg_left hc (Real.exp_pos ((k : ℝ) / D)).le
  have hinv : Real.exp ((k : ℝ) / D) * Real.exp (-((k : ℝ) / D)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_assoc (Real.exp ((k : ℝ) / D)) (Real.exp (-((k : ℝ) / D))),
    hinv, one_mul] at hr
  have he : Real.exp ((k : ℝ) / D) ≤ 1 + 1 / η := by
    have hh := (le_div_iff₀ (mul_pos hη hW)).mpr (by simpa [mul_assoc] using hr)
    have heq : ((1 + η) * W) / (η * W) = 1 + 1 / η := by
      field_simp
      ring
    simpa only [heq] using hh
  have hlog := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hlog
  have hreal := (div_le_iff₀ hDpos).mp hlog
  rw [mul_comm D]
  exact_mod_cast hreal.trans (Nat.le_ceil _)
theorem weighted_recording (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (A Q : Finset V) (hQA : Q ⊆ A) (hQ : Gᶜ.IsClique (Q : Set V))
    (D η W : ℝ) (hD : 1 < D) (hη : 0 < η) (hW : mass w A ≤ W) :
    ∃ R : Finset V, R ⊆ Q ∧ R.card ≤ ⌈D * Real.log (1 + 1 / η)⌉₊ ∧
      let F := R ∪ recordRemainder G (chooseHeavy G w (η * W) D) R A.card A
      Q ⊆ F ∧ F ⊆ A ∧
        ∀ x ∈ F, mass w (neighborsIn G F x) ≤ (mass w F + η * W) / D := by
  classical
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun x _ => hw x).trans hW
  by_cases hWzero : W = 0
  · have hgood (x : V) (hx : x ∈ A) :
        mass w (neighborsIn G A x) ≤ (mass w A + η * W) / D := by
      have hzero : mass w A = 0 := le_antisymm (hW.trans_eq hWzero)
        (Finset.sum_nonneg fun x _ => hw x)
      simp only [hzero, hWzero, mul_zero, zero_add, zero_div]
      exact (mass_mono hw (Finset.filter_subset _ _)).trans_eq hzero
    have hchoose : chooseHeavy G w (η * W) D A = none := by
      cases hc : chooseHeavy G w (η * W) D A with
      | none => rfl
      | some x =>
        have hh := chooseHeavy_some G w (η * W) D A x hc
        exact (not_lt_of_ge (hgood x hh.1) hh.2).elim
    have hrem : recordRemainder G (chooseHeavy G w (η * W) D) ∅ A.card A = A := by
      cases hc : A.card with
      | zero => rfl
      | succ n => simp [recordRemainder, hchoose]
    refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
    simpa [hrem] using And.intro hQA (And.intro (Finset.Subset.refl A) hgood)
  · obtain ⟨R, Y, hR, hY, hdisj, hcover, hcross, hdeg, hpot, hrec⟩ :=
      recording_core G w hw (η * W) D hD Q hQ (chooseHeavy G w (η * W) D)
        (chooseHeavy_none G w (η * W) D) (chooseHeavy_some G w (η * W) D) A.card A le_rfl
    have hrestore : recordRemainder G (chooseHeavy G w (η * W) D) R A.card A = Y := by
      simpa using hrec ∅ (by simp : Disjoint (∅ : Finset V) A)
    refine ⟨R, hR.trans Finset.inter_subset_left, ?_, ?_⟩
    · exact records_le_of_potential hD hη (lt_of_le_of_ne hW0 (Ne.symm hWzero)) hW
        (Finset.sum_nonneg fun x _ => hw x) hpot
    · rw [hrestore]
      refine ⟨by simpa [Finset.inter_eq_left.mpr hQA] using hcover,
        Finset.union_subset (hR.trans Finset.inter_subset_right) hY, ?_⟩
      intro x hx
      have hcross' (u : V) (hu : u ∈ R) (v : V) (hv : v ∈ R ∪ Y) : ¬ G.Adj u v := by
        rcases Finset.mem_union.mp hv with hv | hv
        · by_cases h : u = v
          · subst v
            exact G.irrefl
          · exact ((SimpleGraph.compl_adj G u v).mp
              (hQ (Finset.mem_inter.mp (hR hu)).1 (Finset.mem_inter.mp (hR hv)).1 h)).2
        · exact hcross _ hu _ hv
      rcases Finset.mem_union.mp hx with hxR | hxY
      · have hempty : neighborsIn G (R ∪ Y) x = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro y hy
          exact hcross' x hxR y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
        rw [hempty, mass, Finset.sum_empty]
        exact div_nonneg (add_nonneg (Finset.sum_nonneg fun y _ => hw y)
          (mul_nonneg hη.le hW0)) (by linarith)
      · have hsubset : neighborsIn G (R ∪ Y) x ⊆ neighborsIn G Y x := by
          intro y hy
          obtain ⟨hy, hadj⟩ := Finset.mem_filter.mp hy
          rcases Finset.mem_union.mp hy with hy | hy
          · exact (hcross y hy x hxY hadj.symm).elim
          · exact Finset.mem_filter.mpr ⟨hy, hadj⟩
        exact (mass_mono hw hsubset).trans ((hdeg x hxY).trans (div_le_div_of_nonneg_right
          (add_le_add_left (mass_mono hw Finset.subset_union_right) _) (by linarith)))
end FixedOrder
end LocallyRamsey
end

-- LocallyRamsey.Lower.CliqueSupply
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V : Type*} [DecidableEq V]
noncomputable def cliquesIn (G : SimpleGraph V) (A : Finset V) (r : ℕ) : Finset (Finset V) := by
  classical
  exact (A.powersetCard r).filter fun K => G.IsClique (K : Set V)
theorem mem_cliquesIn {G : SimpleGraph V} {A K : Finset V} {r : ℕ} :
    K ∈ cliquesIn G A r ↔ K ⊆ A ∧ K.card = r ∧ G.IsClique (K : Set V) := by
  classical
  simp [cliquesIn, and_assoc]
theorem choose_le_cliquesIn_mul_choose {G : SimpleGraph V} {A : Finset V} {M r : ℕ}
    (hG : IsLocallyRamsey G M r) (hrM : r ≤ M) (hMA : M ≤ A.card) :
    A.card.choose r ≤ (cliquesIn G A r).card * M.choose r := by
  classical
  let cover := fun K : Finset V => (A.powersetCard M).filter (K ⊆ ·)
  have hsub : A.powersetCard M ⊆ (cliquesIn G A r).biUnion cover := by
    intro X hX
    obtain ⟨hXA, hXcard⟩ := Finset.mem_powersetCard.mp hX
    obtain ⟨K, hKX, hK⟩ := (hG X hXcard).1
    exact Finset.mem_biUnion.mpr ⟨K,
      mem_cliquesIn.mpr ⟨hKX.trans hXA, hK.card_eq, hK.isClique⟩,
      Finset.mem_filter.mpr ⟨hX, hKX⟩⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.card_powersetCard] at h
  have hbound : A.card.choose M ≤ (cliquesIn G A r).card * (A.card - r).choose (M - r) := by
    refine h.trans_eq ?_
    calc
      _ = ∑ _K ∈ cliquesIn G A r, (A.card - r).choose (M - r) := by
        refine Finset.sum_congr rfl (fun K hK => ?_)
        obtain ⟨hKA, hKcard, _⟩ := mem_cliquesIn.mp hK
        dsimp [cover]
        rw [Finset.card_filter_powersetCard_subset K A M hKA (hKcard ▸ hrM), hKcard]
      _ = _ := by simp [Finset.sum_const]
  have hpos : 0 < (A.card - r).choose (M - r) := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← Nat.choose_mul hrM, mul_assoc, mul_comm (M.choose r), ← mul_assoc]
  exact Nat.mul_le_mul_right _ hbound
theorem cliquesIn_lower {G : SimpleGraph V} {A : Finset V} {M r : ℕ}
    (hG : IsLocallyRamsey G M r) (hr : 2 ≤ r) (hrM : r ≤ M)
    (hMA : M ≤ A.card) (hlarge : 2 * r ≤ A.card) (hM : M ≤ r ^ 6) :
    ((A.card : ℝ) / (r : ℝ) ^ 7) ^ r ≤ (cliquesIn G A r).card := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hrM' : (M : ℝ) ≤ (r : ℝ) ^ 6 := by exact_mod_cast hM
  have hhalf : (A.card : ℝ) / 2 ≤ (A.card + 1 - r : ℕ) := by
    have hcast : (↑(A.card + 1 - r) : ℝ) = (A.card : ℝ) + 1 - r := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have hlarge' : 2 * (r : ℝ) ≤ A.card := by exact_mod_cast hlarge
    linarith
  have hchoose1 := Nat.pow_le_choose (α := ℝ) r A.card
  have hchoose2 := Nat.choose_le_pow_div (α := ℝ) r M
  have hcount : (A.card.choose r : ℝ) ≤
      (cliquesIn G A r).card * (M.choose r : ℝ) := by
    exact_mod_cast choose_le_cliquesIn_mul_choose hG hrM hMA
  have hf : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hhalfPow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ A.card / 2) hhalf r
  have h := (div_le_div_of_nonneg_right hhalfPow hf.le).trans
    (hchoose1.trans (hcount.trans (mul_le_mul_of_nonneg_left hchoose2 (by positivity))))
  rw [← mul_div_assoc] at h
  have hp := (div_le_div_iff_of_pos_right hf).mp h
  have hbase : (A.card : ℝ) / (r : ℝ) ^ 7 ≤ A.card / (2 * (M : ℝ)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hrM' (show (0 : ℝ) ≤ 2 by norm_num),
      mul_le_mul_of_nonneg_left hr2 (show (0 : ℝ) ≤ (r : ℝ) ^ 6 by positivity)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (A.card : ℝ) / (r : ℝ) ^ 7) hbase r
  rw [← div_div, div_pow ((A.card : ℝ) / 2)] at hpow
  exact hpow.trans ((div_le_iff₀ (by positivity : 0 < (M : ℝ) ^ r)).mpr hp)
noncomputable def commonNeighborsIn (G : SimpleGraph V) (A K : Finset V) : Finset V := by
  classical
  exact A.filter fun y => ∀ x ∈ K, G.Adj x y
omit [DecidableEq V] in
theorem mem_commonNeighborsIn {G : SimpleGraph V} {A K : Finset V} {y : V} :
    y ∈ commonNeighborsIn G A K ↔ y ∈ A ∧ ∀ x ∈ K, G.Adj x y := by
  classical
  simp [commonNeighborsIn]
theorem cliquesIn_upper_common {G : SimpleGraph V} {A : Finset V} {r g : ℕ} {B : ℝ}
    (hgr : g ≤ r) (hB : 0 ≤ B)
    (hcommon : ∀ K ∈ cliquesIn G A g, ((commonNeighborsIn G A K).card : ℝ) ≤ B) :
    ((cliquesIn G A r).card : ℝ) ≤ (A.card : ℝ) ^ g * B ^ (r - g) := by
  classical
  let desc := fun K : Finset V => ((commonNeighborsIn G A K).powersetCard (r - g)).image (K ∪ ·)
  have hsub : cliquesIn G A r ⊆ (cliquesIn G A g).biUnion desc := by
    intro Q hQ
    obtain ⟨hQA, hQcard, hQc⟩ := mem_cliquesIn.mp hQ
    obtain ⟨K, hKQ, hKcard⟩ := Finset.exists_subset_card_eq (hQcard ▸ hgr)
    refine Finset.mem_biUnion.mpr ⟨K,
      mem_cliquesIn.mpr ⟨hKQ.trans hQA, hKcard, fun x hx y hy hxy => hQc (hKQ hx) (hKQ hy) hxy⟩,
      Finset.mem_image.mpr ⟨Q \ K, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · intro y hy
      obtain ⟨hyQ, hyK⟩ := Finset.mem_sdiff.mp hy
      exact mem_commonNeighborsIn.mpr ⟨hQA hyQ, fun x hx =>
        hQc (hKQ hx) hyQ (fun heq => hyK (heq ▸ hx))⟩
    · rw [Finset.card_sdiff_of_subset hKQ, hQcard, hKcard]
    · rw [Finset.union_comm, Finset.sdiff_union_of_subset hKQ]
  have hall (K : Finset V) (hK : K ∈ cliquesIn G A g) :
      ((desc K).card : ℝ) ≤ B ^ (r - g) := by
    have hcard := (Finset.card_image_le (f := (K ∪ ·))).trans (le_of_eq
      (Finset.card_powersetCard (r - g) (commonNeighborsIn G A K)))
    have hnat := hcard.trans (Nat.choose_le_pow _ _)
    exact (show ((desc K).card : ℝ) ≤ ((commonNeighborsIn G A K).card : ℝ) ^ (r - g)
      by exact_mod_cast hnat).trans (pow_le_pow_left₀ (by positivity) (hcommon K hK) _)
  have hnum : ((cliquesIn G A g).card : ℝ) ≤ (A.card : ℝ) ^ g := by
    have h := Finset.card_filter_le (s := A.powersetCard g) (fun K => G.IsClique (K : Set V))
    rw [Finset.card_powersetCard] at h
    exact_mod_cast h.trans (Nat.choose_le_pow _ _)
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ K ∈ cliquesIn G A g, ((desc K).card : ℝ) := by exact_mod_cast h
    _ ≤ ∑ _K ∈ cliquesIn G A g, B ^ (r - g) := Finset.sum_le_sum hall
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hnum (pow_nonneg hB _)
theorem exists_clique_with_commonNeighbors {G : SimpleGraph V} {A : Finset V} {M r g : ℕ}
    (hG : IsLocallyRamsey G M r) (hr : 2 ≤ r) (hrM : r ≤ M)
    (hMA : M ≤ A.card) (hlarge : 2 * r ≤ A.card) (hM : M ≤ r ^ 6)
    (hgr : g ≤ r) (hg : 7 * r < 16 * (r - g)) :
    ∃ K ∈ cliquesIn G A g, (A.card : ℝ) / (r : ℝ) ^ 16 ≤ (commonNeighborsIn G A K).card := by
  have hr2 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  by_contra! h
  have hlo := cliquesIn_lower hG hr hrM hMA hlarge hM
  have hhi := cliquesIn_upper_common hgr (by positivity) (fun K hK => (h K hK).le)
  have hden := pow_lt_pow_right₀ hr2 hg
  have hlt : (A.card : ℝ) ^ g * ((A.card : ℝ) / (r : ℝ) ^ 16) ^ (r - g) <
      ((A.card : ℝ) / (r : ℝ) ^ 7) ^ r := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← mul_div_assoc, ← pow_add,
      Nat.add_sub_of_le hgr]
    exact div_lt_div_of_pos_left (pow_pos hA _) (by positivity) hden
  exact (not_lt_of_ge (hlo.trans hhi)) hlt
theorem exists_clique_from_repeated_extraction {G : SimpleGraph V} {A : Finset V} {M r g l : ℕ}
    (hG : IsLocallyRamsey G M r) (hr : 2 ≤ r) (hrM : r ≤ M) (hM : M ≤ r ^ 6)
    (hgr : g ≤ r) (hg : 7 * r < 16 * (r - g))
    (hsize : ((max M (2 * r) : ℕ) : ℝ) * ((r : ℝ) ^ 16) ^ l ≤ A.card) :
    ∃ K, K ∈ cliquesIn G A (g * l) := by
  classical
  have hbase : 1 ≤ (r : ℝ) ^ 16 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega))
  induction l generalizing A with
  | zero => exact ⟨∅, mem_cliquesIn.mpr ⟨by simp, by simp, by simp⟩⟩
  | succ l ih =>
    have hmax : (max M (2 * r) : ℕ) ≤ A.card := by
      have hp := mul_le_mul_of_nonneg_left (one_le_pow₀ hbase (n := l + 1))
        (show (0 : ℝ) ≤ (max M (2 * r) : ℕ) by positivity)
      rw [mul_one] at hp
      exact_mod_cast hp.trans hsize
    obtain ⟨K, hK, hN⟩ := exists_clique_with_commonNeighbors hG hr hrM
      ((le_max_left _ _).trans hmax) ((le_max_right _ _).trans hmax) hM hgr hg
    let N := commonNeighborsIn G A K
    have hNsize : ((max M (2 * r) : ℕ) : ℝ) * ((r : ℝ) ^ 16) ^ l ≤ N.card := by
      refine (le_div_iff₀ (by positivity : 0 < (r : ℝ) ^ 16)).mpr ?_ |>.trans hN
      rw [mul_assoc, ← pow_succ]
      exact hsize
    obtain ⟨J, hJ⟩ := ih hNsize
    obtain ⟨hJA, hJcard, hJcl⟩ := mem_cliquesIn.mp hJ
    obtain ⟨hKA, hKcard, hKcl⟩ := mem_cliquesIn.mp hK
    have hNJ (z : V) (hz : z ∈ J) : z ∈ A ∧ ∀ y ∈ K, G.Adj y z :=
      mem_commonNeighborsIn.mp (hJA hz)
    have hdisj : Disjoint K J := Finset.disjoint_left.mpr fun y hyK hyJ =>
      G.irrefl ((hNJ y hyJ).2 y hyK)
    refine ⟨K ∪ J, mem_cliquesIn.mpr ⟨Finset.union_subset hKA (fun z hz => (hNJ z hz).1),
      ?_, ?_⟩⟩
    · rw [Finset.card_union_of_disjoint hdisj, hKcard, hJcard, Nat.mul_succ, add_comm]
    · intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxK | hxJ <;>
        rcases Finset.mem_union.mp hy with hyK | hyJ
      · exact hKcl hxK hyK hxy
      · exact (hNJ y hyJ).2 x hxK
      · exact ((hNJ x hxJ).2 y hyK).symm
      · exact hJcl hxJ hyJ hxy
theorem cliquesIn_upper_recorded {G : SimpleGraph V} {A : Finset V} {r g : ℕ} {B : ℝ}
    (Y : Finset V → Finset V) (hB : 0 ≤ B)
    (hrecord : ∀ Q ∈ cliquesIn G A r, ∃ R : Finset V, R ⊆ Q ∧ R.card ≤ g ∧
      Q \ R ⊆ Y R ∧ ((Y R).card : ℝ) ≤ B) :
    ((cliquesIn G A r).card : ℝ) ≤
      ∑ j ∈ Finset.range (g + 1), (A.card : ℝ) ^ j * B ^ (r - j) := by
  classical
  let desc (R : Finset V) :=
    if ((Y R).card : ℝ) ≤ B then ((Y R).powersetCard (r - R.card)).image (R ∪ ·) else ∅
  let bySize (j : ℕ) := (A.powersetCard j).biUnion desc
  have hsub : cliquesIn G A r ⊆ (Finset.range (g + 1)).biUnion bySize := by
    intro Q hQ
    obtain ⟨hQA, hQcard, _⟩ := mem_cliquesIn.mp hQ
    obtain ⟨R, hR, hRcard, hsub, hbound⟩ := hrecord Q hQ
    refine Finset.mem_biUnion.mpr ⟨R.card, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨R, Finset.mem_powersetCard.mpr ⟨hR.trans hQA, rfl⟩, ?_⟩
    simp only [desc, ite_eq_left hbound]
    refine Finset.mem_image.mpr ⟨Q \ R, Finset.mem_powersetCard.mpr ⟨hsub, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hR, hQcard]
    · rw [Finset.union_comm, Finset.sdiff_union_of_subset hR]
  have hdesc (j : ℕ) (R : Finset V) (hR : R ∈ A.powersetCard j) :
      ((desc R).card : ℝ) ≤ B ^ (r - j) := by
    have hc := (Finset.mem_powersetCard.mp hR).2
    by_cases h : ((Y R).card : ℝ) ≤ B
    · have hnat := (Finset.card_image_le (f := (R ∪ ·))).trans (le_of_eq
          (Finset.card_powersetCard (r - R.card) (Y R)))
      have hpow := hnat.trans (Nat.choose_le_pow _ _)
      have hh : (((Finset.powersetCard (r - R.card) (Y R)).image (R ∪ ·)).card : ℝ) ≤
          ((Y R).card : ℝ) ^ (r - R.card) := by exact_mod_cast hpow
      simp only [desc, ite_eq_left h, ← hc]
      exact hh.trans (pow_le_pow_left₀ (by positivity) h _)
    · simp only [desc, ite_eq_right h, Finset.card_empty, Nat.cast_zero]
      exact pow_nonneg hB _
  have hsize (j : ℕ) : ((bySize j).card : ℝ) ≤ (A.card : ℝ) ^ j * B ^ (r - j) := by
    have hcard : ((A.powersetCard j).card : ℝ) ≤ (A.card : ℝ) ^ j := by
      rw [Finset.card_powersetCard]
      exact_mod_cast Nat.choose_le_pow A.card j
    calc
      _ ≤ ∑ R ∈ A.powersetCard j, ((desc R).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : (bySize j).card ≤ _)
      _ ≤ ∑ _R ∈ A.powersetCard j, B ^ (r - j) := Finset.sum_le_sum (hdesc j)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hB _)
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact (show ((cliquesIn G A r).card : ℝ) ≤
    ∑ j ∈ Finset.range (g + 1), ((bySize j).card : ℝ) by exact_mod_cast h).trans
      (Finset.sum_le_sum fun j _ => hsize j)
end LocallyRamsey
end

-- LocallyRamsey.Lower.SmallDegrees
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V : Type*} [LinearOrder V]
theorem exists_large_low_degree_complement
    (G : SimpleGraph V) [DecidableRel Gᶜ.Adj] (A : Finset V) {M r g : ℕ}
    (hG : IsLocallyRamsey G M r) (hr : 2 ≤ r) (hrM : r ≤ M)
    (hMA : M ≤ A.card) (hlarge : 2 * r ≤ A.card) (hM : M ≤ r ^ 6)
    {δ η D L : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η) (hD : 1 < D)
    (hL : δ + η ≤ L * D * δ)
    (hg : g ≤ r) (hbudget : ⌈D * Real.log (1 + 1 / η)⌉₊ ≤ g)
    (hcount : ((g + 1 : ℕ) : ℝ) * δ ^ (r - g) < (1 / (r : ℝ) ^ 7) ^ r) :
    ∃ X : Finset V, X ⊆ A ∧ δ * A.card ≤ X.card ∧
      ∀ x ∈ X, ((neighborsIn Gᶜ X x).card : ℝ) ≤ L * X.card := by
  classical
  by_contra! hbad
  let w : V → ℝ := fun _ => 1
  let a : ℝ := A.card
  let Y := fun R : Finset V =>
    recordRemainder Gᶜ (chooseHeavy Gᶜ w (η * a) D) R A.card A
  have ha : 0 < a := by
    change (0 : ℝ) < A.card
    exact_mod_cast (show 0 < A.card by omega)
  have hone : 1 ≤ L * D := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_right h hδ, hL, hη]
  have hdesc (Q : Finset V) (hQ : Q ∈ cliquesIn G A r) :
      ∃ R : Finset V, R ⊆ Q ∧ R.card ≤ g ∧ Q \ R ⊆ Y R ∧ ((Y R).card : ℝ) ≤ δ * a := by
    obtain ⟨hQA, _, hQc⟩ := mem_cliquesIn.mp hQ
    have hQc' : Gᶜᶜ.IsClique (Q : Set V) := by simpa using hQc
    obtain ⟨R, hRQ, hRcard, hQF, hFA, hdeg⟩ :=
      weighted_recording Gᶜ w (by simp [w]) A Q hQA hQc' D η a hD hη (by simp [mass, w, a])
    let F := R ∪ Y R
    change Q ⊆ F at hQF
    change F ⊆ A at hFA
    change ∀ x ∈ F, mass w (neighborsIn Gᶜ F x) ≤ (mass w F + η * a) / D at hdeg
    have hsmall : (F.card : ℝ) < δ * a := by
      by_contra! hf
      obtain ⟨x, hxF, hx⟩ := hbad F hFA hf
      have hdx : ((neighborsIn Gᶜ F x).card : ℝ) ≤ ((F.card : ℝ) + η * a) / D := by
        simpa [mass, w] using hdeg x hxF
      have hscale : ((F.card : ℝ) + η * a) / D ≤ L * F.card := by
        apply (div_le_iff₀ (by linarith : 0 < D)).mpr
        have h₁ := mul_le_mul_of_nonneg_right hL ha.le
        have h₂ := mul_le_mul_of_nonneg_left hf (show 0 ≤ L * D - 1 by linarith)
        nlinarith only [h₁, h₂]
      exact (not_lt_of_ge (hdx.trans hscale)) hx
    have hYr : Y R ⊆ F := Finset.subset_union_right
    refine ⟨R, hRQ, hRcard.trans hbudget, ?_, (le_trans ?_ hsmall.le)⟩
    · intro z hz
      obtain ⟨hzQ, hzR⟩ := Finset.mem_sdiff.mp hz
      exact (Finset.mem_union.mp (hQF hzQ)).resolve_left hzR
    · exact_mod_cast Finset.card_le_card hYr
  have hlo := cliquesIn_lower hG hr hrM hMA hlarge hM
  have hhi := cliquesIn_upper_recorded Y (mul_nonneg hδ.le ha.le) hdesc
  have hp (j : ℕ) (hj : j ∈ Finset.range (g + 1)) :
      a ^ j * (δ * a) ^ (r - j) ≤ a ^ r * δ ^ (r - g) := by
    have hjg : j ≤ g := by have := Finset.mem_range.mp hj; omega
    rw [mul_pow, mul_left_comm, ← pow_add, Nat.add_sub_of_le (hjg.trans hg), mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le hδone (by omega)) (pow_nonneg ha.le _)
  have hhi' : ((cliquesIn G A r).card : ℝ) ≤ (g + 1 : ℕ) * (a ^ r * δ ^ (r - g)) := by
    refine hhi.trans ?_
    change ∑ j ∈ Finset.range (g + 1), a ^ j * (δ * a) ^ (r - j) ≤ _
    calc
      _ ≤ ∑ _j ∈ Finset.range (g + 1), a ^ r * δ ^ (r - g) := Finset.sum_le_sum hp
      _ = _ := by simp
  have hlt' : ((g + 1 : ℕ) : ℝ) * (a ^ r * δ ^ (r - g)) < (a / (r : ℝ) ^ 7) ^ r := by
    calc
      _ = a ^ r * (((g + 1 : ℕ) : ℝ) * δ ^ (r - g)) := by ring
      _ < a ^ r * (1 / (r : ℝ) ^ 7) ^ r := mul_lt_mul_of_pos_left hcount (pow_pos ha r)
      _ = _ := by rw [← mul_pow, mul_one_div]
  exact (not_lt_of_ge (hlo.trans hhi')) hlt'
end LocallyRamsey
end

-- LocallyRamsey.Lower.SupplyParameters
noncomputable section
namespace LocallyRamsey
variable {V : Type*} [LinearOrder V]
noncomputable def largeCliqueOrder (r : ℕ) : ℕ :=
  ⌊(r : ℝ) ^ 2 / (24000 * Real.log (r : ℝ))⌋₊
theorem exists_large_clique
    {G : SimpleGraph V} {A : Finset V} {n M r : ℕ}
    (hG : IsLocallyRamsey G M r) (hr : 100 ≤ r) (hrM : r ≤ M) (hM : M ≤ r ^ 6)
    (hn : 0 < n) (hln : ((r : ℝ) - 1) * Real.log 2 ≤ Real.log (n : ℝ))
    (hu : 8000 * Real.log (r : ℝ) ≤ r)
    (hA : (n : ℝ) ^ (1 / 60 : ℝ) ≤ A.card) :
    ∃ K ∈ cliquesIn G A (largeCliqueOrder r), K.card = largeCliqueOrder r := by
  let u := Real.log (r : ℝ)
  let g := r / 2
  let l := ⌊(r : ℝ) / (4000 * u)⌋₊
  have hr100 : (100 : ℝ) ≤ r := by exact_mod_cast hr
  have hrr : 1 < (r : ℝ) := by linarith
  have hu0 : 0 < u := Real.log_pos hrr
  have hg : g ≤ r := Nat.div_le_self _ _
  have hg' : 7 * r < 16 * (r - g) := by dsimp [g]; omega
  have hmax : ((max M (2 * r) : ℕ) : ℝ) ≤ (r : ℝ) ^ 6 := by
    have htwo : 2 * r ≤ r ^ 6 := by
      have ht : 2 * r ≤ r ^ 2 := by nlinarith only [Nat.mul_le_mul_right r (show 2 ≤ r by omega)]
      exact ht.trans (Nat.pow_le_pow_right (by omega) (by decide))
    exact_mod_cast max_le hM htwo
  have hsize : ((max M (2 * r) : ℕ) : ℝ) * ((r : ℝ) ^ 16) ^ l ≤ A.card := by
    have hl := Nat.floor_le (show 0 ≤ (r : ℝ) / (4000 * u) by positivity)
    change (l : ℝ) ≤ (r : ℝ) / (4000 * u) at hl
    have hl' := (le_div_iff₀ (by positivity : 0 < 4000 * u)).mp hl
    have hlog : Real.log (n : ℝ) / 60 ≥ (6 + (l : ℝ) * 16) * u := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hprod := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (r : ℝ) - 1 by linarith)
      change 8000 * u ≤ r at hu
      nlinarith only [hl', hu, hprod, hln, hr100]
    calc
      _ ≤ (r : ℝ) ^ (6 : ℕ) * ((r : ℝ) ^ (16 : ℕ)) ^ l :=
        mul_le_mul_of_nonneg_right hmax (by positivity)
      _ = Real.exp ((6 + (l : ℝ) * 16) * u) := by
        rw [add_mul, Real.exp_add, mul_assoc, Real.exp_nat_mul]
        have he6 : Real.exp (6 * u) = (r : ℝ) ^ (6 : ℕ) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by rfl, Real.exp_nat_mul, Real.exp_log (by positivity : 0 < (r : ℝ))]
        have he16 : Real.exp (16 * u) = (r : ℝ) ^ (16 : ℕ) := by
          rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by rfl, Real.exp_nat_mul, Real.exp_log (by positivity : 0 < (r : ℝ))]
        rw [he6, he16]
      _ ≤ Real.exp (Real.log (n : ℝ) / 60) := Real.exp_le_exp.mpr hlog
      _ = (n : ℝ) ^ (1 / 60 : ℝ) := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast hn)]
        congr 1
        ring
      _ ≤ _ := hA
  obtain ⟨Q, hQ⟩ := exists_clique_from_repeated_extraction hG (by omega) hrM hM hg hg' hsize
  obtain ⟨hQA, hQcard, hQc⟩ := mem_cliquesIn.mp hQ
  have hgle : (r : ℝ) / 3 ≤ g := by
    have h := (show r ≤ 3 * g by dsimp [g]; omega)
    have h' : (r : ℝ) ≤ 3 * (g : ℝ) := by exact_mod_cast h
    linarith
  have hll : (r : ℝ) / (8000 * u) ≤ l := by
    have hlf := Nat.lt_floor_add_one ((r : ℝ) / (4000 * u))
    change (r : ℝ) / (4000 * u) < (l : ℝ) + 1 at hlf
    have htwo : (2 : ℝ) ≤ (r : ℝ) / (4000 * u) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have heq : (r : ℝ) / (4000 * u) = 2 * ((r : ℝ) / (8000 * u)) := by field_simp; ring
    linarith only [hlf, htwo, heq]
  have horder : largeCliqueOrder r ≤ g * l := by
    apply Nat.floor_le_of_le
    push_cast
    convert mul_le_mul hgle hll (by positivity : 0 ≤ (r : ℝ) / (8000 * u)) (by positivity) using 1
    dsimp [u]
    ring
  obtain ⟨K, hKQ, hKcard⟩ := Finset.exists_subset_card_eq (hQcard ▸ horder)
  exact ⟨K, mem_cliquesIn.mpr ⟨hKQ.trans hQA, hKcard,
    fun x hx y hy hxy => hQc (hKQ hx) (hKQ hy) hxy⟩, hKcard⟩
theorem exists_large_low_degree_at_parameters
    (G : SimpleGraph V) [DecidableRel Gᶜ.Adj] (A : Finset V) {M r : ℕ}
    (hG : IsLocallyRamsey G M r) (hr : 100 ≤ r) (hrM : r ≤ M)
    (hMA : M ≤ A.card) (hA : 2 * r ≤ A.card) (hM : M ≤ r ^ 6)
    (hu : 8000 * Real.log (r : ℝ) ≤ r) :
    ∃ X : Finset V, X ⊆ A ∧ (A.card : ℝ) / (r : ℝ) ^ 50 ≤ X.card ∧
      ∀ x ∈ X, ((neighborsIn Gᶜ X x).card : ℝ) ≤ (100 * Real.log (r : ℝ) / r) * X.card := by
  let u := Real.log (r : ℝ)
  let δ := 1 / (r : ℝ) ^ 50
  let η := δ / 4
  let D := (r : ℝ) / (80 * u)
  let L := 100 * u / r
  let g := (3 * r) / 4
  have hr100 : (100 : ℝ) ≤ r := by exact_mod_cast hr
  have hrr : 1 < (r : ℝ) := by linarith
  have hr0 : 0 < (r : ℝ) := by linarith
  have hu0 : 0 < u := Real.log_pos hrr
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hrr.le)
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : 1 < D := by
    apply (lt_div_iff₀ (by positivity : 0 < 80 * u)).mpr
    change 8000 * u ≤ r at hu
    linarith
  have hL : δ + η ≤ L * D * δ := by
    have heq : L * D = 5 / 4 := by dsimp [L, D]; field_simp; ring
    rw [heq]
    dsimp [η]
    linarith
  have hg : g ≤ r := by dsimp [g]; omega
  have hbudget : ⌈D * Real.log (1 + 1 / η)⌉₊ ≤ g := by
    apply Nat.ceil_le.mpr
    have heη : 1 / η = 4 * (r : ℝ) ^ 50 := by dsimp [η, δ]; field_simp
    have hp : 1 + 1 / η ≤ (r : ℝ) ^ 51 := by
      rw [heη, pow_succ]
      have hp50 : 1 ≤ (r : ℝ) ^ 50 := one_le_pow₀ hrr.le
      nlinarith only [hp50, mul_le_mul_of_nonneg_left hr100 (by positivity : 0 ≤ (r : ℝ) ^ 50)]
    have hlog := Real.log_le_log (by positivity : 0 < 1 + 1 / η) hp
    rw [Real.log_pow] at hlog
    change Real.log (1 + 1 / η) ≤ (51 : ℝ) * u at hlog
    have heq : D * (51 * u) = (51 / 80 : ℝ) * r := by dsimp [D]; field_simp
    have hgl : 3 * r ≤ 4 * g + 3 := by dsimp [g]; omega
    have hgl' : 3 * (r : ℝ) ≤ 4 * (g : ℝ) + 3 := by exact_mod_cast hgl
    exact (mul_le_mul_of_nonneg_left hlog (by linarith)).trans
      (by rw [heq]; linarith only [hgl', hr100])
  have hcount : ((g + 1 : ℕ) : ℝ) * δ ^ (r - g) < (1 / (r : ℝ) ^ 7) ^ r := by
    have hgs : g + 1 ≤ r := by dsimp [g]; omega
    have hgs' : ((g + 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ r := by
      have hl : ((g + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hgs
      exact hl.trans (by simpa only [pow_one] using pow_le_pow_right₀ hrr.le (by omega : 1 ≤ r))
    have hex : 8 * r + r < 50 * (r - g) := by dsimp [g]; omega
    have hden : (r : ℝ) ^ (7 * r) * (r : ℝ) ^ r < (r : ℝ) ^ (50 * (r - g)) := by
      rw [← pow_add]
      exact pow_lt_pow_right₀ hrr (by omega)
    dsimp [δ]
    simp only [one_div, inv_pow, ← pow_mul]
    rw [← one_div ((r : ℝ) ^ (7 * r)), lt_div_iff₀ (by positivity)]
    rw [mul_comm _ ((r : ℝ) ^ (7 * r)), ← mul_assoc]
    have hm := mul_le_mul_of_nonneg_left hgs' (by positivity : 0 ≤ (r : ℝ) ^ (7 * r))
    calc
      _ ≤ ((r : ℝ) ^ (7 * r) * (r : ℝ) ^ r) * ((r : ℝ) ^ (50 * (r - g)))⁻¹ :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]
        exact hden
  obtain ⟨X, hXA, hsize, hdegree⟩ := exists_large_low_degree_complement G A hG
    (by omega) hrM hMA hA hM hδ hδ' hη hD hL hg hbudget hcount
  refine ⟨X, hXA, ?_, hdegree⟩
  simpa [δ, div_eq_mul_inv, mul_comm] using hsize
end LocallyRamsey
end

-- LocallyRamsey.Lower.ThresholdParameters
noncomputable section
open Filter
namespace LocallyRamsey
noncomputable def lowerScale (r : ℕ) : ℝ :=
  (r : ℝ) ^ (7 / 2 : ℝ) / (Real.log (r : ℝ)) ^ 24
noncomputable def lowerTestSize (r : ℕ) : ℕ := ⌊lowerScale r⌋₊
theorem target_tendsto_atTop : Tendsto target atTop atTop := by
  refine tendsto_atTop.mpr (fun a => ?_)
  have hLog : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop (a : ℝ)] with n hn
  have h : (a : ℝ) ≤ (target n : ℝ) := hn.trans (Nat.le_ceil (Real.logb 2 (n : ℝ)))
  exact_mod_cast h
theorem target_log_relation {n : ℕ} (hn : 0 < n) :
    ((target n : ℝ) - 1) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn')
  change (target n : ℝ) < Real.logb 2 (n : ℝ) + 1 at h
  rw [Real.logb] at h
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (le_div_iff₀ h₂).mp (by linarith)
private theorem testSize_bounds_of_log {r : ℕ}
    (hu₁ : 1 ≤ Real.log (r : ℝ))
    (hlogpow : (Real.log (r : ℝ)) ^ 24 ≤ (r : ℝ) ^ (5 / 2 : ℝ)) :
    r ≤ lowerTestSize r ∧ lowerTestSize r ≤ r ^ 6 := by
  have hu : 0 < Real.log (r : ℝ) := by linarith
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hr : 1 ≤ (r : ℝ) := by
    by_contra! h
    exact (not_le_of_gt hu) (Real.log_nonpos hr0 h.le)
  constructor
  · apply Nat.le_floor
    dsimp [lowerScale]
    apply (le_div_iff₀ (by positivity : 0 < Real.log (r : ℝ) ^ 24)).mpr
    refine (mul_le_mul_of_nonneg_left hlogpow hr0).trans_eq ?_
    conv_lhs => lhs; rw [← Real.rpow_one (r : ℝ)]
    rw [← Real.rpow_add (by positivity : 0 < (r : ℝ)), show (1 : ℝ) + 5 / 2 = 7 / 2 by norm_num]
  · have hpow : (r : ℝ) ^ (7 / 2 : ℝ) ≤ (r : ℝ) ^ 6 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    apply Nat.floor_le_of_le
    push_cast
    exact (div_le_self (by positivity)
      (one_le_pow₀ hu₁)).trans hpow
theorem lower_parameter_bounds :
    ∀ᶠ n : ℕ in atTop,
      let r := target n
      0 < n ∧ 100 ≤ r ∧ r ≤ lowerTestSize r ∧ lowerTestSize r ≤ r ^ 6 ∧
      8000 * Real.log (r : ℝ) ≤ r ∧ (r : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hcast : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  have hLog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  have hPow := (isLittleO_log_rpow_rpow_atTop 24 (by norm_num : (0 : ℝ) < 5 / 2)).eventuallyLE
  have hlin := (Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 8000))
  filter_upwards [eventually_gt_atTop (0 : ℕ), target_tendsto_atTop.eventually_ge_atTop 100,
    hLog, hcast.eventually hPow, hcast.eventually hlin] with n hn hr hu₁ hPowN hlinN
  let r := target n
  have hu : 0 < Real.log (r : ℝ) := by exact lt_of_lt_of_le (by norm_num) hu₁
  have hR : 100 ≤ (r : ℝ) := by exact_mod_cast hr
  have hlogpow : (Real.log (r : ℝ)) ^ 24 ≤ (r : ℝ) ^ (5 / 2 : ℝ) := by
    change ‖Real.log (r : ℝ) ^ (24 : ℝ)‖ ≤ ‖(r : ℝ) ^ (5 / 2 : ℝ)‖ at hPowN
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (r : ℝ)) _),
      show (24 : ℝ) = ((24 : ℕ) : ℝ) by rfl, Real.rpow_natCast] at hPowN
    exact hPowN
  have hul : 8000 * Real.log (r : ℝ) ≤ r := by
    change ‖Real.log (r : ℝ)‖ ≤ (1 / 8000 : ℝ) * ‖(r : ℝ)‖ at hlinN
    rw [Real.norm_of_nonneg hu.le, Real.norm_of_nonneg (by positivity)] at hlinN
    linarith
  refine ⟨hn, hr, (testSize_bounds_of_log hu₁ hlogpow).1, (testSize_bounds_of_log hu₁ hlogpow).2,
    hul, ?_⟩
  have hs := target_log_relation hn
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hh := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (r : ℝ) - 1 by linarith)
  have hlogs : (6 : ℝ) * Real.log (r : ℝ) ≤ Real.log (n : ℝ) * (1 / 8 : ℝ) :=
    by nlinarith only [hh, hs, hul, hR]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < (r : ℝ)),
    Real.rpow_def_of_pos (by exact_mod_cast hn : 0 < (n : ℝ))]
  exact Real.exp_le_exp.mpr (by linarith only [hlogs])
theorem lower_clique_supply :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      IsLocallyRamsey G (lowerTestSize (target n)) (target n) →
      ∀ A : Finset (Fin n), (n : ℝ) ^ (1 / 60 : ℝ) ≤ A.card →
        (∃ K, K ∈ cliquesIn G A (largeCliqueOrder (target n))) ∧
        (∃ I, I ∈ cliquesIn Gᶜ A (largeCliqueOrder (target n))) := by
  filter_upwards [lower_parameter_bounds] with n hn
  obtain ⟨hn, hr, hrM, hM, hu, _⟩ := hn
  intro G hG A hA
  have hGc : IsLocallyRamsey Gᶜ (lowerTestSize (target n)) (target n) := by
    intro X hx
    obtain ⟨hk, hi⟩ := hG X hx
    exact ⟨hi, by simpa using hk⟩
  obtain ⟨K, hK, _⟩ := exists_large_clique hG hr hrM hM hn (target_log_relation hn) hu hA
  obtain ⟨I, hI, _⟩ := exists_large_clique hGc hr hrM hM hn (target_log_relation hn) hu hA
  exact ⟨⟨K, hK⟩, ⟨I, hI⟩⟩
theorem lower_degree_supply :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel Gᶜ.Adj],
      IsLocallyRamsey G (lowerTestSize (target n)) (target n) →
      ∀ A : Finset (Fin n), (n : ℝ) ^ (1 / 8 : ℝ) ≤ A.card →
        ∃ X : Finset (Fin n), X ⊆ A ∧ (A.card : ℝ) / (target n : ℝ) ^ 50 ≤ X.card ∧
          ∀ x ∈ X, ((neighborsIn Gᶜ X x).card : ℝ) ≤
            (100 * Real.log (target n : ℝ) / target n) * X.card := by
  filter_upwards [lower_parameter_bounds] with n hn
  obtain ⟨_, hr, hrM, hM, hu, hpower⟩ := hn
  intro G inst hG A hA
  have hp : target n ^ 6 ≤ A.card := by exact_mod_cast hpower.trans hA
  have htwo : 2 * target n ≤ target n ^ 6 := by
    calc
      _ ≤ target n ^ 2 := by
        nlinarith only [Nat.mul_le_mul_right (target n) (show 2 ≤ target n by omega)]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact exists_large_low_degree_at_parameters G A hG hr hrM (hM.trans hp) (htwo.trans hp) hM hu
end LocallyRamsey
end

-- LocallyRamsey.Lower.SamplingParameters
noncomputable section
open Filter
namespace LocallyRamsey
noncomputable def samplingRatio (r : ℕ) : ℝ :=
  (lowerTestSize r : ℝ) / ((r : ℝ) * largeCliqueOrder r)
theorem sampling_ratio_bounds :
    ∀ᶠ n : ℕ in atTop,
      let r := target n
      1 ≤ samplingRatio r ∧ samplingRatio r ^ 2 ≤ (r : ℝ) / Real.log (r : ℝ) ^ 45 := by
  have hcast : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  have hLog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop
    ((48000 : ℝ) ^ 2)
  have hLogPow := (isLittleO_log_rpow_rpow_atTop 23 (by norm_num : (0 : ℝ) < 1 / 2)).eventuallyLE
  filter_upwards [lower_parameter_bounds, hLog, hcast.eventually hLogPow] with n hn huBig hLogPow
  obtain ⟨_, hr, hrM, _, huR, _⟩ := hn
  let r := target n
  let u := Real.log (r : ℝ)
  let b := largeCliqueOrder r
  let M := lowerTestSize r
  have hr' : (100 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hu0 : 0 < u := by change (48000 : ℝ) ^ 2 ≤ u at huBig; linarith
  have huL : u ^ 23 ≤ Real.sqrt (r : ℝ) := by
    change ‖u ^ (23 : ℝ)‖ ≤ ‖(r : ℝ) ^ (1 / 2 : ℝ)‖ at hLogPow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _),
      show (23 : ℝ) = ((23 : ℕ) : ℝ) by rfl, Real.rpow_natCast] at hLogPow
    rwa [Real.sqrt_eq_rpow]
  have hbhi : (b : ℝ) ≤ (r : ℝ) ^ 2 / (24000 * u) :=
    Nat.floor_le (show 0 ≤ (r : ℝ) ^ 2 / (24000 * u) by positivity)
  have hblo : (r : ℝ) ^ 2 / (48000 * u) ≤ b := by
    have hbig : (2 : ℝ) ≤ (r : ℝ) ^ 2 / (24000 * u) := by
      apply (le_div_iff₀ (by positivity)).mpr
      change 8000 * u ≤ r at huR
      nlinarith only [huR, mul_le_mul_of_nonneg_right hr' hr0.le]
    have hbround := Nat.lt_floor_add_one ((r : ℝ) ^ 2 / (24000 * u))
    change (r : ℝ) ^ 2 / (24000 * u) < (b : ℝ) + 1 at hbround
    have heq : (r : ℝ) ^ 2 / (24000 * u) = 2 * ((r : ℝ) ^ 2 / (48000 * u)) := by field_simp; ring
    linarith only [hbig, hbround, heq]
  have hb0 : 0 < (b : ℝ) := (by positivity : 0 < (r : ℝ) ^ 2 / (48000 * u)).trans_le hblo
  have hMhi : (M : ℝ) ≤ lowerScale r := Nat.floor_le (by dsimp [lowerScale]; positivity)
  have hMlo : lowerScale r / 2 ≤ M := by
    have hround := Nat.lt_floor_add_one (lowerScale r)
    have hMr : (r : ℝ) ≤ M := by exact_mod_cast hrM
    change (lowerScale r : ℝ) < (M : ℝ) + 1 at hround
    linarith only [hround, hMr, hr']
  have hpow : (r : ℝ) ^ (7 / 2 : ℝ) = (r : ℝ) ^ 3 * Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hr0]
    norm_num
  have hUpper : samplingRatio r ≤ 48000 * Real.sqrt r / u ^ 23 := by
    change (M : ℝ) / ((r : ℝ) * b) ≤ _
    have h₁ := div_le_div_of_nonneg_right hMhi (by positivity : 0 ≤ (r : ℝ) * b)
    have h₂ := div_le_div_of_nonneg_left (by dsimp [lowerScale]; positivity : 0 ≤ lowerScale r)
      (by positivity : 0 < (r : ℝ) * ((r : ℝ) ^ 2 / (48000 * u)))
      (mul_le_mul_of_nonneg_left hblo hr0.le)
    refine h₁.trans (h₂.trans_eq ?_)
    change (r : ℝ) ^ (7 / 2 : ℝ) / u ^ 24 / ((r : ℝ) * ((r : ℝ) ^ 2 / (48000 * u))) = _
    rw [hpow]
    field_simp
  have hLower : 1 ≤ samplingRatio r := by
    have h₁ := div_le_div_of_nonneg_right hMlo (by positivity : 0 ≤ (r : ℝ) * b)
    have h₂ := div_le_div_of_nonneg_left (by dsimp [lowerScale]; positivity : 0 ≤ lowerScale r / 2)
      (by positivity : 0 < (r : ℝ) * b) (mul_le_mul_of_nonneg_left hbhi hr0.le)
    change 1 ≤ (M : ℝ) / ((r : ℝ) * b)
    refine (show 1 ≤ lowerScale r / 2 / ((r : ℝ) * ((r : ℝ) ^ 2 / (24000 * u))) from ?_).trans
      (h₂.trans h₁)
    have heq : lowerScale r / 2 / ((r : ℝ) * ((r : ℝ) ^ 2 / (24000 * u))) =
        12000 * Real.sqrt r / u ^ 23 := by
      change (r : ℝ) ^ (7 / 2 : ℝ) / u ^ 24 / 2 / ((r : ℝ) * ((r : ℝ) ^ 2 / (24000 * u))) = _
      rw [hpow]
      field_simp
      norm_num
    rw [heq, le_div_iff₀ (by positivity), one_mul]
    linarith only [huL, Real.sqrt_nonneg (r : ℝ)]
  refine ⟨hLower, ?_⟩
  have hpos : 0 ≤ samplingRatio r := zero_le_one.trans hLower
  calc
    _ ≤ (48000 * Real.sqrt r / u ^ 23) ^ 2 := pow_le_pow_left₀ hpos hUpper 2
    _ = (48000 : ℝ) ^ 2 * r / u ^ 46 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hr0.le, ← pow_mul]
    _ ≤ _ := by
      change (48000 : ℝ) ^ 2 * r / u ^ 46 ≤ (r : ℝ) / u ^ 45
      change (48000 : ℝ) ^ 2 ≤ u at huBig
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right huBig hr0.le)
        (by positivity : 0 ≤ u ^ 46)).trans_eq ?_
      rw [pow_succ u 45]
      field_simp
noncomputable def overlapDegree (r : ℕ) : ℝ :=
  samplingRatio r * Real.log (r : ℝ) ^ 18
noncomputable def overlapQuota (r : ℕ) : ℝ :=
  1 / (samplingRatio r * Real.log (r : ℝ) ^ 8)
noncomputable def overlapGroupSize (r : ℕ) : ℕ :=
  ⌈samplingRatio r * Real.log (r : ℝ) ^ 12⌉₊
noncomputable def overlapBlockCount (r : ℕ) : ℕ := ⌈overlapDegree r⌉₊
theorem overlap_sampling_parameter_bounds :
    ∀ᶠ n : ℕ in atTop, let r := target n
      let u := Real.log (r : ℝ)
      let D := overlapDegree r
      let γ := overlapQuota r
      let q := overlapGroupSize r
      let h := overlapBlockCount r
      1 < D ∧ 0 < γ ∧ 2 ≤ q ∧ 0 < h ∧
      (h : ℝ) - 1 ≤ D ∧ (h : ℝ)⁻¹ ≤ γ ∧
      u ^ 4 ≤ (q : ℝ) * γ ∧ u ^ 10 ≤ (h : ℝ) * γ ∧
      D / γ ≤ (r : ℝ) ∧ (q : ℝ) / h ≤ 2 / u ^ 6 := by
  have ht : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  filter_upwards [sampling_ratio_bounds, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 2] with n hn hu
  let r := target n
  let u := Real.log (r : ℝ)
  let a := samplingRatio r
  let D := overlapDegree r
  let γ := overlapQuota r
  let q := overlapGroupSize r
  let h := overlapBlockCount r
  change 1 ≤ a ∧ a ^ 2 ≤ (r : ℝ) / u ^ 45 at hn
  change 2 ≤ u at hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have ha0 : 0 < a := zero_lt_one.trans_le hn.1
  have hu18 : (2 : ℝ) ≤ u ^ 18 := by
    exact hu.trans (by simpa using pow_le_pow_right₀ hu1 (show (1 : ℕ) ≤ 18 by decide))
  have hu12 : (2 : ℝ) ≤ u ^ 12 := by
    exact hu.trans (by simpa using pow_le_pow_right₀ hu1 (show (1 : ℕ) ≤ 12 by decide))
  have hD : 1 < D := by
    change 1 < a * u ^ 18
    have h := mul_le_mul_of_nonneg_right hn.1 (by positivity : 0 ≤ u ^ 18)
    linarith only [h, hu18]
  have hγ : 0 < γ := by change 0 < 1 / (a * u ^ 8); positivity
  have hqfrac : a * u ^ 12 ≤ q := Nat.le_ceil _
  have hqceil : (q : ℝ) < a * u ^ 12 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq2 : 2 ≤ q := by
    have hp := mul_le_mul_of_nonneg_right hn.1 (show (0 : ℝ) ≤ u ^ 12 by positivity)
    have hqr : (2 : ℝ) ≤ q := by linarith only [hqfrac, hp, hu12]
    exact_mod_cast hqr
  have hhceil : D ≤ h := Nat.le_ceil _
  have hh : 0 < h := by
    have hh' : (0 : ℝ) < h := (zero_lt_one.trans hD).trans_le hhceil
    exact_mod_cast hh'
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hhround : (h : ℝ) < D + 1 := Nat.ceil_lt_add_one (by linarith)
  have hqγ : u ^ 4 ≤ (q : ℝ) * γ := by
    refine (show u ^ 4 = (a * u ^ 12) * γ from ?_).trans_le
      (mul_le_mul_of_nonneg_right hqfrac hγ.le)
    change u ^ 4 = (a * u ^ 12) * (1 / (a * u ^ 8))
    field_simp
  have hDγ : u ^ 10 = D * γ := by
    change u ^ 10 = (a * u ^ 18) * (1 / (a * u ^ 8))
    field_simp
  have hhγ : u ^ 10 ≤ (h : ℝ) * γ := hDγ.trans_le (mul_le_mul_of_nonneg_right hhceil hγ.le)
  have hinv : (h : ℝ)⁻¹ ≤ γ := by
    rw [← one_div, div_le_iff₀ hhr, mul_comm]
    exact (one_le_pow₀ hu1).trans hhγ
  have hDquot : D / γ ≤ r := by
    change (a * u ^ 18) / (1 / (a * u ^ 8)) ≤ _
    rw [div_eq_mul_inv, one_div, inv_inv]
    have he : (a * u ^ 18) * (a * u ^ 8) = a ^ 2 * u ^ 26 := by ring
    rw [he]
    have hp := mul_le_mul_of_nonneg_right hn.2 (show 0 ≤ u ^ 26 by positivity)
    have hfrac : (r : ℝ) / u ^ 45 * u ^ 26 = (r : ℝ) / u ^ 19 := by field_simp
    rw [hfrac] at hp
    exact hp.trans (div_le_self (by positivity) (one_le_pow₀ hu1))
  have hqRatio : (q : ℝ) / h ≤ 2 / u ^ 6 := by
    have hqbound : (q : ℝ) ≤ 2 * (a * u ^ 12) := by
      have hp := mul_le_mul_of_nonneg_right hn.1 (show (0 : ℝ) ≤ u ^ 12 by positivity)
      linarith only [hqceil, hp, hu12]
    refine (div_le_div_of_nonneg_right hqbound hhr.le).trans ?_
    have hDb : 0 < D := zero_lt_one.trans hD
    refine (div_le_div_of_nonneg_left (by positivity) hDb hhceil).trans_eq ?_
    change 2 * (a * u ^ 12) / (a * u ^ 18) = 2 / u ^ 6
    field_simp
  exact ⟨hD, hγ, hq2, hh, by linarith, hinv, hqγ, hhγ, hDquot, hqRatio⟩
theorem overlap_group_size_products :
    ∀ᶠ n : ℕ in atTop, let r := target n
      let u := Real.log (r : ℝ)
      let a := samplingRatio r
      let q := overlapGroupSize r
      let h := overlapBlockCount r
      (q : ℝ) ≤ 2 * a * u ^ 12 ∧ (h : ℝ) ≤ 2 * a * u ^ 18 ∧
      (q : ℝ) ^ 2 ≤ 4 * (r : ℝ) / u ^ 21 ∧
      (q : ℝ) * h ≤ r ∧ (q : ℝ) * u ≤ (r : ℝ) / 10000 := by
  have hrT : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  filter_upwards [sampling_ratio_bounds, hrT.eventually_ge_atTop 200000,
    (Real.tendsto_log_atTop.comp hrT).eventually_ge_atTop 10000] with n hn hr hu
  let r := target n
  let u := Real.log (r : ℝ)
  let a := samplingRatio r
  let q := overlapGroupSize r
  let h := overlapBlockCount r
  have ha : 0 < a := zero_lt_one.trans_le hn.1
  have hu0 : 0 < u := by change 10000 ≤ u at hu; linarith
  have hu1 : 1 ≤ u := by change 10000 ≤ u at hu; linarith
  have hr0 : (0 : ℝ) < r := by change (200000 : ℝ) ≤ r at hr; linarith
  have hceil (k : ℕ) : (⌈a * u ^ k⌉₊ : ℝ) ≤ 2 * a * u ^ k := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ a * u ^ k by positivity)
    have h1 : 1 ≤ a * u ^ k := one_le_mul_of_one_le_of_one_le hn.1 (one_le_pow₀ hu1)
    linarith only [h, h1]
  have hq : (q : ℝ) ≤ 2 * a * u ^ 12 := hceil 12
  have hh : (h : ℝ) ≤ 2 * a * u ^ 18 := hceil 18
  have hqa : (q : ℝ) ^ 2 ≤ 4 * (r : ℝ) / u ^ 21 := by
    have hq2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq 2
    have h2 := mul_le_mul_of_nonneg_right hn.2 (show 0 ≤ 4 * u ^ 24 by positivity)
    rw [show (r : ℝ) / u ^ 45 * (4 * u ^ 24) = 4 * r / u ^ 21 by field_simp] at h2
    nlinarith only [hq2, h2]
  have hqh : (q : ℝ) * h ≤ r := by
    have hq' := mul_le_mul hq hh (Nat.cast_nonneg h) (show 0 ≤ 2 * a * u ^ 12 by positivity)
    have he : 2 * a * u ^ 12 * (2 * a * u ^ 18) = a ^ 2 * (4 * u ^ 30) := by ring
    rw [he] at hq'
    have hu15 : (4 : ℝ) ≤ u ^ 15 := by
      have h := pow_le_pow_right₀ hu1 (show 1 ≤ 15 by decide)
      simp only [pow_one] at h
      change 10000 ≤ u at hu
      linarith only [h, hu]
    have h2 := mul_le_mul_of_nonneg_right hn.2 (show 0 ≤ 4 * u ^ 30 by positivity)
    rw [show (r : ℝ) / u ^ 45 * (4 * u ^ 30) = 4 * r / u ^ 15 by field_simp] at h2
    refine hq'.trans (h2.trans ?_)
    apply (div_le_iff₀ (show 0 < u ^ 15 by positivity)).mpr
    exact mul_le_mul_of_nonneg_right hu15 hr0.le |>.trans_eq (by ring)
  have hqu : (q : ℝ) * u ≤ (r : ℝ) / 10000 := by
    have h := mul_le_mul_of_nonneg_right hqa (show 0 ≤ u ^ 2 by positivity)
    rw [← mul_pow, show 4 * (r : ℝ) / u ^ 21 * u ^ 2 = 4 * r / u ^ 19 by field_simp] at h
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity : (0 : ℝ) ≤ (r : ℝ) / 10000)
    refine h.trans ?_
    apply (div_le_iff₀ (show 0 < u ^ 19 by positivity)).mpr
    have hu19 : (400000000 : ℝ) ≤ u ^ 19 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10000) (show 10000 ≤ u from hu) 3
      norm_num at h
      exact (by linarith only [h] : (400000000 : ℝ) ≤ u ^ 3).trans
        (pow_le_pow_right₀ hu1 (show 3 ≤ 19 by decide))
    have h2 := mul_le_mul_of_nonneg_right hu19 (show 0 ≤ (r : ℝ) ^ 2 / 100000000 by positivity)
    change (200000 : ℝ) ≤ r at hr
    nlinarith only [h2, mul_le_mul_of_nonneg_right hr hr0.le]
  exact ⟨hq, hh, hqa, hqh, hqu⟩
end LocallyRamsey
end

-- LocallyRamsey.Lower.OverlapScales
noncomputable section
open Filter
namespace LocallyRamsey
theorem eventually_target_pow_le_graph_rpow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, (target n : ℝ) ^ k ≤ (n : ℝ) ^ t := by
  have hrT : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  have hSmall := Real.isLittleO_log_id_atTop.bound (show 0 < t / (4 * (k + 1)) by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hrT.eventually_ge_atTop 2, hrT.eventually hSmall]
    with n hn hr hsmall
  let r := target n
  have hrpos : (0 : ℝ) < r := by change (2 : ℝ) ≤ r at hr; linarith
  have hu : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by change (2 : ℝ) ≤ r at hr; linarith)
  have huSmall : Real.log (r : ℝ) ≤ t / (4 * (k + 1)) * r := by
    change ‖Real.log (r : ℝ)‖ ≤ t / (4 * (k + 1)) * ‖id (r : ℝ)‖ at hsmall
    simpa only [id_eq, Real.norm_of_nonneg hu, Real.norm_of_nonneg hrpos.le] using hsmall
  have hk : (k : ℝ) * Real.log r ≤ t * r / 4 := by
    have h := mul_le_mul_of_nonneg_left huSmall (show 0 ≤ (k : ℝ) + 1 by positivity)
    have hh : ((k : ℝ) + 1) * (t / (4 * (k + 1)) * r) = t * r / 4 := by
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hh] at h
    linarith only [h, hu]
  have hnLog : (r : ℝ) / 4 ≤ Real.log (n : ℝ) := by
    have h1 := target_log_relation hn
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (show 0 ≤ (r : ℝ) - 1 by
        change (2 : ℝ) ≤ r at hr
        linarith)
    change (2 : ℝ) ≤ r at hr
    linarith only [h1, h2, hr]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hrpos, Real.rpow_def_of_pos (by exact_mod_cast hn)]
  apply Real.exp_le_exp.mpr
  rw [mul_comm (Real.log (r : ℝ)), mul_comm (Real.log (n : ℝ))]
  exact hk.trans (by linarith only [mul_le_mul_of_nonneg_left hnLog ht.le])
theorem overlap_mass_scale_le {r a u b N p₀ : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hu : 0 < u) (hb : 0 < b) (hN : 0 < N) (hp : 0 < p₀)
    (hB : b ≤ r ^ 2 / u) (hDraw : N ≤ 5 * r * a) (hRegion : p₀ ≤ 2 * u ^ 6 / r ^ 2) :
    1 / (1000 * a * u ^ 5) ≤ r / (100 * b * N * p₀) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ 100 * (r ^ 2 / u) * (5 * r * a) * (2 * u ^ 6 / r ^ 2) := by gcongr
    _ = _ := by field_simp; ring
theorem eventually_overlap_gap {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, let r := target n
      let u := Real.log (r : ℝ)
      let γ := overlapQuota r
      let D := overlapDegree r
      ∀ g : ℝ, 1 / (1000 * samplingRatio r * u ^ 5) ≤ g →
        0 < g ∧ 4 / (D * γ) + 3 * A * γ / g < 1 / 9 := by
  have hrT : Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp target_tendsto_atTop
  filter_upwards [sampling_ratio_bounds,
    (Real.tendsto_log_atTop.comp hrT).eventually_ge_atTop (2 + 9 * (4 + 3000 * A))] with n hratio hu
  let r := target n
  let u := Real.log (r : ℝ)
  let a := samplingRatio r
  let γ := overlapQuota r
  let D := overlapDegree r
  change 2 + 9 * (4 + 3000 * A) ≤ u at hu
  have ha : 0 < a := zero_lt_one.trans_le hratio.1
  have hu₁ : 1 ≤ u := by linarith only [hu, hA]
  have hu0 : 0 < u := zero_lt_one.trans_le hu₁
  change ∀ g : ℝ, 1 / (1000 * a * u ^ 5) ≤ g →
    0 < g ∧ 4 / (D * γ) + 3 * A * γ / g < 1 / 9
  intro g hg
  let g₀ := 1 / (1000 * a * u ^ 5)
  have hg₀ : 0 < g₀ := by dsimp [g₀]; positivity
  have hgpos : 0 < g := hg₀.trans_le hg
  have hγ : 0 < γ := by dsimp [γ, overlapQuota, a, u]; positivity
  have hγD : D * γ = u ^ 10 := by
    change (a * u ^ 18) * (1 / (a * u ^ 8)) = _
    field_simp
  have hγg : 3 * A * γ / g₀ = 3000 * A / u ^ 3 := by
    change 3 * A * (1 / (a * u ^ 8)) / (1 / (1000 * a * u ^ 5)) = _
    field_simp
    ring
  refine ⟨hgpos, ?_⟩
  rw [hγD]
  calc
    _ ≤ 4 / u ^ 10 + 3 * A * γ / g₀ :=
      (add_le_add_right) (div_le_div_of_nonneg_left (by positivity) hg₀ hg) _
    _ ≤ (4 + 3000 * A) / u := by
      rw [hγg, add_div]
      apply add_le_add
      · exact div_le_div_of_nonneg_left (by norm_num) hu0
          (by simpa only [pow_one] using pow_le_pow_right₀ hu₁ (show (1 : ℕ) ≤ 10 by decide))
      · exact div_le_div_of_nonneg_left (by positivity) hu0
          (by simpa only [pow_one] using pow_le_pow_right₀ hu₁ (show (1 : ℕ) ≤ 3 by decide))
    _ < _ := (div_lt_iff₀ hu0).mpr (by linarith only [hu])
end LocallyRamsey
end

-- LocallyRamsey.Lower.InitialScales
noncomputable section
namespace LocallyRamsey
theorem initial_sampling_error_lt_one {r u v b K l m s cap limit : ℝ}
    (hu : 10000 ≤ u) (hr : 100 ≤ r) (hlogr : Real.log r = u)
    (hv : r ^ 10 ≤ v) (hb : 0 < b) (hK : 0 < K) (hl : 0 < l) (hm : 0 < m)
    (hs : 0 ≤ s) (hsc : s ≤ u / 5000)
    (hM : r ^ 2 / (2 * u ^ 4) ≤ m) (hMu : m ≤ r ^ 2)
    (hB : K * b ≤ r ^ 3) (hL : l ≤ r) (hLKb : 1 ≤ l * (K * b))
    (hcap : u ^ 6 / 2 ≤ cap / K)
    (hRatio : u ^ 10 ≤ r / K) (hsK : s * K ≤ r / 4)
    (hDegree : 8 * l * (100 * u / r) ≤ 1)
    (hLimit : u ^ 6 / r ^ 2 ≤ limit / v) :
    let p := 8 * (K * b) / v
    let payoff := r / (4 * l * K)
    (l * (K * b)) ^ s *
        Real.exp (l * payoff - Real.log 2 * ((r - s * K) / K)) +
      (l ^ 2 * ((K * b) * p) +
       m * Real.exp (l * ((100 * u / r * v) * p / (b * K)) - Real.log 2 * (cap / K)) +
       Real.exp (-(limit / v * m) / 8) * (l * (v * p)) ^ s) < 1 := by
  let p := 8 * (K * b) / v
  let payoff := r / (4 * l * K)
  change (l * (K * b)) ^ s *
        Real.exp (l * payoff - Real.log 2 * ((r - s * K) / K)) +
      (l ^ 2 * ((K * b) * p) +
       m * Real.exp (l * ((100 * u / r * v) * p / (b * K)) - Real.log 2 * (cap / K)) +
       Real.exp (-(limit / v * m) / 8) * (l * (v * p)) ^ s) < 1
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hv0 : 0 < v := (by positivity : 0 < r ^ 10).trans_le hv
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2nonneg : 0 ≤ Real.log 2 := by linarith
  have hPow (k : ℕ) (hk : 2 ≤ k) : u ^ 2 ≤ u ^ k := pow_le_pow_right₀ hu1 hk
  have hPowU (k : ℕ) (hk : 1 ≤ k) : u ≤ u ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ hu1 hk
  have hexp : Real.exp 4 ≥ 4 := by linarith [Real.add_one_le_exp 4]
  have hfour : Real.exp (-4) ≤ (1 : ℝ) / 4 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff_of_pos_left (by norm_num) (Real.exp_pos _) (by norm_num)]
    exact hexp
  have hBase4 : l * (K * b) ≤ r ^ 4 :=
    (mul_le_mul hL hB (by positivity) hr0.le).trans_eq (by ring)
  have hBase8 : l * (v * p) ≤ r ^ 8 := by
    have he : l * (v * p) = 8 * (l * (K * b)) := by dsimp [p]; field_simp
    rw [he]
    have hr4 : (8 : ℝ) ≤ r ^ 4 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 100 by norm_num) hr 4
      norm_num at h
      linarith
    calc
      _ ≤ 8 * r ^ 4 := mul_le_mul_of_nonneg_left hBase4 (by norm_num)
      _ ≤ r ^ 4 * r ^ 4 := mul_le_mul_of_nonneg_right hr4 (by positivity)
      _ = _ := by ring
  have hsPow (base : ℝ) (hbase : 0 < base) (k : ℕ) (h : base ≤ r ^ k) :
      base ^ s ≤ Real.exp (s * k * u) := by
    rw [Real.rpow_def_of_pos hbase]
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_le_log hbase h
    rw [Real.log_pow, hlogr] at hlog
    nlinarith only [mul_le_mul_of_nonneg_right hlog hs]
  have hFirst : (l * (K * b)) ^ s *
        Real.exp (l * payoff - Real.log 2 * ((r - s * K) / K)) ≤ 1 / 4 := by
    calc
      _ ≤ Real.exp (s * (4 : ℕ) * u) *
          Real.exp (l * payoff - Real.log 2 * ((r - s * K) / K)) :=
        mul_le_mul_of_nonneg_right (hsPow _ (by positivity) 4 hBase4) (Real.exp_pos _).le
      _ ≤ Real.exp (-4) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hpay : l * payoff = (r / K) / 4 := by dsimp [payoff]; field_simp
        have hsk : 3 * (r / K) / 4 ≤ (r - s * K) / K := by
          rw [show 3 * (r / K) / 4 = (3 * r / 4) / K by ring]
          exact div_le_div_of_nonneg_right (by linarith only [hsK]) hK.le
        have hn : 0 ≤ (r - s * K) / K := (by positivity : 0 ≤ 3 * (r / K) / 4).trans hsk
        have he : 3 * (r / K) / 8 ≤ Real.log 2 * ((r - s * K) / K) := by
          have h1 := mul_le_mul_of_nonneg_right hlog2 hn
          linarith only [h1, hsk]
        have hs' := mul_le_mul_of_nonneg_right hsc hu0.le
        norm_num
        rw [hpay]
        nlinarith only [he, hRatio, hs', hPow 10 (by decide), hu]
      _ ≤ _ := hfour
  have hSecond : l ^ 2 * ((K * b) * p) < 1 / 4 := by
    dsimp [p]
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hv0]
    have hp : l ^ 2 * ((K * b) * (8 * (K * b))) ≤ 8 * r ^ 8 := by
      have hlB := pow_le_pow_left₀ (show 0 ≤ l * (K * b) by positivity) hBase4 2
      ring_nf at hlB ⊢
      nlinarith only [hlB]
    refine hp.trans_lt ?_
    have hr2 : (32 : ℝ) < r ^ 2 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 100 by norm_num) hr 2
      norm_num at h
      linarith
    have h := mul_lt_mul_of_pos_right hr2 (show 0 < r ^ 8 by positivity)
    rw [show r ^ 2 * r ^ 8 = r ^ 10 by ring] at h
    linarith only [h, hv]
  have hThird : m * Real.exp (l * ((100 * u / r * v) * p / (b * K)) -
      Real.log 2 * (cap / K)) ≤ 1 / 4 := by
    have he : l * ((100 * u / r * v) * p / (b * K)) = 8 * l * (100 * u / r) := by
      dsimp [p]
      field_simp
    have hd : (0 : ℝ) ≤ cap / K := (by positivity : 0 ≤ u ^ 6 / 2).trans hcap
    calc
      _ ≤ r ^ 2 * Real.exp (l * ((100 * u / r * v) * p / (b * K)) -
        Real.log 2 * (cap / K)) := mul_le_mul_of_nonneg_right hMu (Real.exp_pos _).le
      _ ≤ Real.exp (-4) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0, hlogr, ← Real.exp_add, he]
        have h1 := mul_le_mul_of_nonneg_right hlog2 hd
        have h2 : Real.log 2 * (cap / K) ≥ u ^ 6 / 4 := by linarith only [h1, hcap]
        apply Real.exp_le_exp.mpr
        norm_num
        nlinarith only [hDegree, h2, hPow 6 (by decide), hu]
      _ ≤ _ := hfour
  have hFourth : Real.exp (-(limit / v * m) / 8) * (l * (v * p)) ^ s ≤ 1 / 4 := by
    calc
      _ ≤ Real.exp (-(limit / v * m) / 8) * Real.exp (s * (8 : ℕ) * u) :=
        mul_le_mul_of_nonneg_left (hsPow _ (by dsimp [p]; positivity) 8 hBase8) (Real.exp_pos _).le
      _ ≤ Real.exp (-4) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h : u ^ 2 / 2 ≤ limit / v * m := by
          calc
            _ = (u ^ 6 / r ^ 2) * (r ^ 2 / (2 * u ^ 4)) := by field_simp
            _ ≤ _ := mul_le_mul hLimit hM (by positivity) ((by positivity : 0 ≤ u ^ 6 / r ^ 2).trans hLimit)
        have k := mul_le_mul_of_nonneg_right hsc hu0.le
        norm_num
        nlinarith only [h, k, hu]
      _ ≤ _ := hfour
  linarith only [hFirst, hSecond, hThird, hFourth]
structure InitialSamplingScales (r b M v : ℕ) where
  K : ℕ
  draws : ℕ
  listLength : ℕ
  records : ℕ
  degreeCap : ℕ
  regionLimit : ℕ
  K_pos : 0 < K
  list_pos : 0 < listLength
  list_upper : (listLength : ℝ) ≤ (r : ℝ) ^ 2 / (Real.log (r : ℝ)) ^ 4
  list_lower : (r : ℝ) ^ 2 / (2 * (Real.log (r : ℝ)) ^ 4) ≤ (listLength : ℝ)
  records_eq : records = ⌈Real.log (r : ℝ) / 10000⌉₊
  cap_eq : degreeCap = ⌊(r : ℝ) / (Real.log (r : ℝ)) ^ 4⌋₊
  region_eq : regionLimit = ⌈(Real.log (r : ℝ)) ^ 6 * (v : ℝ) / (r : ℝ) ^ 2⌉₊
  draws_le_target : draws ≤ r
  covers : M ≤ draws * (K * b)
  small_collision : (records : ℝ) ^ 2 * ((K : ℝ) / r) ≤ 1 / 2
  small_common : let u := Real.log (r : ℝ)
    (listLength : ℝ) * ((degreeCap : ℝ) / r) ^ records <
      ((regionLimit : ℝ) / v) * listLength / 4
  region_budget : let u := Real.log (r : ℝ)
    (regionLimit : ℝ) ≤ (16 * u ^ 6 / (r : ℝ) ^ 2) * v / 8
  payoff : ℝ
  payoff_pos : 0 < payoff
  payoff_lower : let a := (M : ℝ) / ((r : ℝ) * b)
    (1 / (10 * a)) ≤ payoff
  K_upper : (K : ℝ) ≤ (r : ℝ) / (Real.log (r : ℝ)) ^ 10
  K_lower : (r : ℝ) / (2 * (Real.log (r : ℝ)) ^ 10) ≤ (K : ℝ)
  error : let u := Real.log (r : ℝ)
    let p := 8 * ((K * b : ℕ) : ℝ) / v
    ((draws * (K * b) : ℕ) : ℝ) ^ records *
      Real.exp ((draws : ℝ) * payoff - Real.log 2 * (((r : ℝ) - records * K) / K)) +
    ((draws : ℝ) ^ 2 * ((K * b : ℕ) * p) +
     listLength * Real.exp ((draws : ℝ) * ((100 * u / r * v) * p / (b * K)) -
       Real.log 2 * (degreeCap / K)) +
     Real.exp (-(((regionLimit : ℝ) / v) * listLength) / 8) *
       ((draws : ℝ) * (v * p)) ^ records) < 1
private theorem floor_at_least_half {x : ℝ} (h : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  linarith only [Nat.lt_floor_add_one x, h]
noncomputable def initial_scales_of_bounds {r b M v : ℕ}
    (hr : 100 ≤ r) (hb : 0 < b) (hB : (b : ℝ) ≤ (r : ℝ) ^ 2)
    (hv : (r : ℝ) ^ 10 ≤ v)
    (hu : 10000 ≤ Real.log (r : ℝ)) (hlogu : 10000 ≤ Real.log (Real.log (r : ℝ)))
    (hpow : (Real.log (r : ℝ)) ^ 12 ≤ Real.sqrt r)
    (ha : 1 ≤ (M : ℝ) / ((r : ℝ) * b))
    (haUpper : (M : ℝ) / ((r : ℝ) * b) ≤ Real.sqrt r) :
    InitialSamplingScales r b M v := by
  let R : ℝ := r
  let u := Real.log R
  let a := (M : ℝ) / (R * b)
  have hr' : 100 ≤ R := by dsimp [R]; exact_mod_cast hr
  have hR0 : 0 < R := by linarith
  have hU0 : 0 < u := by dsimp [u]; linarith
  have hU1 : 1 ≤ u := by dsimp [u]; linarith
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hv0 : 0 < (v : ℝ) := (by positivity : 0 < R ^ 10).trans_le hv
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hsq : u ^ 12 * u ^ 12 ≤ R := by
    have h := mul_le_mul hpow hpow (show 0 ≤ u ^ 12 by positivity) (Real.sqrt_nonneg _)
    change u ^ 12 * u ^ 12 ≤ Real.sqrt R * Real.sqrt R at h
    rwa [← pow_two (Real.sqrt R), Real.sq_sqrt hR0.le] at h
  have hu_le {j : ℕ} (hj : j ≤ 12) : u ^ j ≤ u ^ 12 := pow_le_pow_right₀ hU1 hj
  have hbase : 2 ≤ R / u ^ 10 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h1 := mul_le_mul (hu_le (show 10 ≤ 12 by decide)) (show 2 ≤ u ^ 12 by
      have h := hu_le (show 1 ≤ 12 by decide)
      simp only [pow_one] at h
      dsimp [u] at *
      linarith only [hu, h]) (show (0 : ℝ) ≤ 2 by norm_num) (show 0 ≤ u ^ 12 by positivity)
    nlinarith only [h1, hsq]
  have hbase4 : 2 ≤ R / u ^ 4 := by
    have h : u ^ 4 ≤ u ^ 10 := pow_le_pow_right₀ hU1 (by decide)
    exact hbase.trans (div_le_div_of_nonneg_left hR0.le (by positivity) h)
  let K := ⌊R / u ^ 10⌋₊
  let cap := ⌊R / u ^ 4⌋₊
  let m := ⌊R ^ 2 / u ^ 4⌋₊
  let s := ⌈u / 10000⌉₊
  let limit := ⌈u ^ 6 * v / R ^ 2⌉₊
  let l := ⌈2 * (M : ℝ) / (K * b)⌉₊
  have hKlo : R / (2 * u ^ 10) ≤ (K : ℝ) := by
    rw [show R / (2 * u ^ 10) = (R / u ^ 10) / 2 by ring]
    exact floor_at_least_half hbase
  have hKhi : (K : ℝ) ≤ R / u ^ 10 := Nat.floor_le (by positivity)
  have hK0 : (0 : ℝ) < K := (by positivity : 0 < R / (2 * u ^ 10)).trans_le hKlo
  have hKn : 0 < K := by exact_mod_cast hK0
  have hcaplo : R / (2 * u ^ 4) ≤ (cap : ℝ) := by
    rw [show R / (2 * u ^ 4) = (R / u ^ 4) / 2 by ring]
    exact floor_at_least_half hbase4
  have hcaphi : (cap : ℝ) ≤ R / u ^ 4 := Nat.floor_le (by positivity)
  have hmlo : R ^ 2 / (2 * u ^ 4) ≤ (m : ℝ) := by
    rw [show R ^ 2 / (2 * u ^ 4) = (R ^ 2 / u ^ 4) / 2 by ring]
    apply floor_at_least_half
    exact hbase4.trans (div_le_div_of_nonneg_right (by nlinarith only [hr']) (by positivity))
  have hmhi : (m : ℝ) ≤ R ^ 2 := (Nat.floor_le (by positivity)).trans
    (div_le_self (by positivity) (one_le_pow₀ hU1))
  have hm0 : (0 : ℝ) < m := (by positivity : 0 < R ^ 2 / (2 * u ^ 4)).trans_le hmlo
  have hslo : u / 10000 ≤ (s : ℝ) := Nat.le_ceil _
  have hshi : (s : ℝ) ≤ u / 5000 := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ u / 10000 by positivity)
    change u / 10000 ≤ (s : ℝ) at hslo
    change (s : ℝ) < u / 10000 + 1 at ht
    dsimp [u] at *
    linarith only [ht, hu]
  have hM : (M : ℝ) = a * (R * b) := by
    dsimp [a]
    symm
    exact div_mul_cancel₀ _ (show R * (b : ℝ) ≠ 0 by positivity)
  have hM0 : (0 : ℝ) < M := by rw [hM]; positivity
  have hln1 : 1 ≤ l := by
    have hl := Nat.le_ceil (2 * (M : ℝ) / (K * b))
    have h0 : (0 : ℝ) < l := (by positivity : 0 < 2 * (M : ℝ) / (K * b)).trans_le hl
    exact_mod_cast h0
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlhi : (l : ℝ) ≤ 5 * a * u ^ 10 := by
    have hround := Nat.ceil_lt_add_one (show 0 ≤ 2 * (M : ℝ) / (K * b) by positivity)
    change (l : ℝ) < 2 * (M : ℝ) / (K * b) + 1 at hround
    have h := div_le_div_of_nonneg_left (show 0 ≤ 2 * (M : ℝ) by positivity)
      (show 0 < (R / (2 * u ^ 10)) * b by positivity)
      (mul_le_mul_of_nonneg_right hKlo hb'.le)
    have he : 2 * (M : ℝ) / ((R / (2 * u ^ 10)) * b) = 4 * a * u ^ 10 := by rw [hM]; field_simp; ring
    rw [he] at h
    have ha10 := mul_le_mul ha (one_le_pow₀ hU1 (n := 10)) (by norm_num : 0 ≤ (1 : ℝ)) ha'.le
    norm_num at ha10
    linarith only [hround, h, ha10]
  have hlR : (l : ℝ) ≤ R := by
    have h5 : 5 * u ^ 10 ≤ u ^ 12 := by
      rw [show u ^ 12 = u ^ 10 * u ^ 2 by ring]
      have hu2 : 5 ≤ u ^ 2 := by dsimp [u] at *; nlinarith only [hu]
      nlinarith only [mul_le_mul_of_nonneg_left hu2 (show 0 ≤ u ^ 10 by positivity)]
    refine hlhi.trans ?_
    have hh := mul_le_mul haUpper h5 (show 0 ≤ 5 * u ^ 10 by positivity) (Real.sqrt_nonneg R)
    have hp := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg R)
    change u ^ 12 ≤ Real.sqrt R at hpow
    rw [← pow_two, Real.sq_sqrt hR0.le] at hp
    nlinarith only [hh, hp]
  have hKratio : u ^ 10 ≤ R / K := by
    rw [le_div_iff₀ hK0]
    have h := (le_div_iff₀ (show 0 < u ^ 10 by positivity)).1 hKhi
    rwa [mul_comm] at h
  have hcapratio : u ^ 6 / 2 ≤ (cap : ℝ) / K := by
    refine (show u ^ 6 / 2 = (R / (2 * u ^ 4)) / (R / u ^ 10) by field_simp).le.trans ?_
    exact (div_le_div_of_nonneg_left (by positivity) hK0 hKhi).trans
      (div_le_div_of_nonneg_right hcaplo hK0.le)
  have hsp : (s : ℝ) ≤ u := hshi.trans (by linarith only [hU0])
  have hsK : (s : ℝ) * K ≤ R / 4 := by
    have he : u * (R / u ^ 10) ≤ R / 4 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (show 0 < u ^ 10 by positivity) (by norm_num : (0 : ℝ) < 4)]
      have hu9 : (4 : ℝ) ≤ u ^ 9 := by
        have hh := pow_le_pow_right₀ hU1 (show 1 ≤ 9 by decide)
        simp only [pow_one] at hh
        dsimp [u] at *
        linarith only [hu, hh]
      have hh := mul_le_mul_of_nonneg_left hu9 (show 0 ≤ R * u by positivity)
      rw [show R * u * u ^ 9 = R * u ^ 10 by ring] at hh
      nlinarith only [hh]
    exact (mul_le_mul hsp hKhi hK0.le hU0.le).trans he
  have hCollision : (s : ℝ) ^ 2 * ((K : ℝ) / R) ≤ 1 / 2 := by
    have hp : (s : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hsp 2
    have hk : (K : ℝ) / R ≤ 1 / u ^ 10 :=
      (div_le_div_of_nonneg_right hKhi hR0.le).trans_eq (by field_simp)
    have hu8 : (2 : ℝ) ≤ u ^ 8 := by
      have hh := pow_le_pow_right₀ hU1 (show 1 ≤ 8 by decide)
      simp only [pow_one] at hh
      dsimp [u] at *
      linarith only [hu, hh]
    refine (mul_le_mul hp hk (by positivity) (by positivity)).trans ?_
    rw [show u ^ 2 * (1 / u ^ 10) = 1 / u ^ 8 by field_simp]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hu8
  have hLimit0 : u ^ 6 / R ^ 2 ≤ (limit : ℝ) / v := by
    apply (le_div_iff₀ hv0).mpr
    exact (show u ^ 6 / R ^ 2 * v = u ^ 6 * v / R ^ 2 by ring).le.trans (Nat.le_ceil _)
  have hLimit2 : (limit : ℝ) ≤ 2 * (u ^ 6 * v / R ^ 2) := by
    have hm := Nat.ceil_lt_add_one (show 0 ≤ u ^ 6 * v / R ^ 2 by positivity)
    have h2 : 1 ≤ u ^ 6 * v / R ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      have hvr : R ^ 2 ≤ v := (pow_le_pow_right₀ (by linarith : 1 ≤ R) (show 2 ≤ 10 by decide)).trans hv
      exact hvr.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hU1) hv0.le)
    linarith only [hm, h2]
  have hSmall : (m : ℝ) * ((cap : ℝ) / R) ^ s < ((limit : ℝ) / v) * m / 4 := by
    have hlog : Real.log ((cap : ℝ) / R) ≤ -4 * Real.log u := by
      have hle : (cap : ℝ) / R ≤ 1 / u ^ 4 :=
        (div_le_div_of_nonneg_right hcaphi hR0.le).trans_eq (by field_simp)
      have hpos : 0 < (cap : ℝ) / R :=
        div_pos ((by positivity : 0 < R / (2 * u ^ 4)).trans_le hcaplo) hR0
      have hh := Real.log_le_log hpos hle
      rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by positivity), Real.log_one, Real.log_pow, zero_sub] at hh
      linarith only [hh]
    have hEq : ((cap : ℝ) / R) ^ s ≤ Real.exp (-4 * u) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos
        (div_pos ((by positivity : 0 < R / (2 * u ^ 4)).trans_le hcaplo) hR0)]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg s)
      have h := mul_le_mul hlogu hslo (show 0 ≤ u / 10000 by positivity) (by positivity : 0 ≤ Real.log u)
      nlinarith only [hh, h]
    have hExp : Real.exp (-4 * u) = 1 / R ^ 4 := by
      rw [show -4 * u = -(4 * u) by ring, Real.exp_neg, ← one_div, show 4 * u = (4 : ℕ) * u by norm_num,
        Real.exp_nat_mul, Real.exp_log hR0]
    have hcomp : 1 / R ^ 4 < (u ^ 6 / R ^ 2) / 4 := by
      rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      have hR2 : 4 < R ^ 2 := by nlinarith only [hr', sq_nonneg (R - 100)]
      have hu6 := one_le_pow₀ hU1 (n := 6)
      have hh := mul_lt_mul_of_pos_left hR2 (show 0 < R ^ 2 by positivity)
      nlinarith only [hh, mul_le_mul_of_nonneg_right hu6 (show 0 ≤ R ^ 4 by positivity)]
    have hout := (hEq.trans_eq hExp).trans_lt
      (hcomp.trans_le (div_le_div_of_nonneg_right hLimit0 (by norm_num)))
    nlinarith only [mul_lt_mul_of_pos_right hout hm0]
  have hKle : (K : ℝ) ≤ R := hKhi.trans (div_le_self hR0.le (one_le_pow₀ hU1))
  have hDegree : 8 * (l : ℝ) * (100 * u / R) ≤ 1 := by
    have hAu : a * u ^ 12 ≤ R := by
      have hh := mul_le_mul haUpper hpow (show 0 ≤ u ^ 12 by positivity) (Real.sqrt_nonneg R)
      rwa [← pow_two, Real.sq_sqrt hR0.le] at hh
    have hU : 4000 * (a * u ^ 11) ≤ R := by
      have hh := mul_le_mul_of_nonneg_right (by dsimp [u]; linarith only [hu] : 4000 ≤ u)
        (show 0 ≤ a * u ^ 11 by positivity)
      nlinarith only [hh, hAu]
    have hh := mul_le_mul_of_nonneg_right hlhi (show 0 ≤ 8 * (100 * u / R) by positivity)
    have he : (5 * a * u ^ 10) * (8 * (100 * u / R)) = 4000 * (a * u ^ 11) / R := by ring
    rw [he] at hh
    nlinarith only [hh, (div_le_one hR0).mpr hU]
  let payoff := R / (4 * l * K)
  have hPay : 1 / (10 * a) ≤ payoff := by
    have hh := mul_le_mul hlhi hKhi hK0.le (by positivity : 0 ≤ 5 * a * u ^ 10)
    have he : (5 * a * u ^ 10) * (R / u ^ 10) = 5 * a * R := by field_simp
    rw [he] at hh
    have hround := Nat.ceil_lt_add_one (show 0 ≤ 2 * (M : ℝ) / (K * b) by positivity)
    change (l : ℝ) < 2 * (M : ℝ) / (K * b) + 1 at hround
    have hp := mul_lt_mul_of_pos_right hround hK0
    have hp' : (2 * (M : ℝ) / (K * b) + 1) * K = 2 * R * a + K := by
      rw [hM]
      field_simp
    rw [hp'] at hp
    have hKsmall : (K : ℝ) ≤ R * a / 2 := by
      have hU : (2 : ℝ) ≤ u ^ 10 := by
        have h := pow_le_pow_right₀ hU1 (show 1 ≤ 10 by decide)
        simp only [pow_one] at h
        dsimp [u] at *
        linarith only [hu, h]
      have hhK := hKhi.trans (div_le_div_of_nonneg_left hR0.le (by norm_num) hU)
      have haR := mul_le_mul_of_nonneg_left ha hR0.le
      linarith only [hhK, haR]
    dsimp [payoff]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith only [hp, hKsmall]
  have hCovers : M ≤ l * (K * b) := by
    have h := (div_le_iff₀ (show 0 < (K : ℝ) * b by positivity)).1
      (Nat.le_ceil (2 * (M : ℝ) / (K * b)))
    have hh : (M : ℝ) ≤ (l : ℝ) * (K * b) := by linarith only [h, hM0]
    exact_mod_cast hh
  have hKB : (K : ℝ) * b ≤ R ^ 3 :=
    (mul_le_mul hKle hB hb'.le hR0.le).trans_eq (by ring)
  have hFirst : 1 ≤ (l : ℝ) * ((K : ℝ) * b) := by
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast hln1
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast hKn
    have hbb : (1 : ℝ) ≤ b := by exact_mod_cast hb
    exact one_le_mul_of_one_le_of_one_le hl (one_le_mul_of_one_le_of_one_le hk hbb)
  refine ⟨K, l, m, s, cap, limit, hKn, (by exact_mod_cast hm0), Nat.floor_le (by positivity),
    hmlo, rfl, rfl, rfl, (by dsimp [R] at hlR; exact_mod_cast hlR), hCovers, hCollision, hSmall, ?_, payoff,
    (by dsimp [payoff]; positivity), hPay, hKhi, hKlo, ?_⟩
  · refine hLimit2.trans_eq ?_
    ring
  · have he := initial_sampling_error_lt_one hu hr' rfl hv hb' hK0 hl0 hm0 (Nat.cast_nonneg s) hshi hmlo
      hmhi hKB hlR hFirst hcapratio hKratio hsK hDegree hLimit0
    simpa only [Nat.cast_mul, Real.rpow_natCast] using he
end LocallyRamsey
end

-- LocallyRamsey.Lower.IndependentOrder
noncomputable section
open scoped BigOperators
namespace LocallyRamsey
variable {V : Type*} [DecidableEq V]
noncomputable def independentSubsets (G : SimpleGraph V) (A : Finset V) : Finset (Finset V) := by
  classical
  exact A.powerset.filter fun Q => Gᶜ.IsClique (Q : Set V)
theorem mem_independentSubsets {G : SimpleGraph V} {A Q : Finset V} :
    Q ∈ independentSubsets G A ↔ Q ⊆ A ∧ Gᶜ.IsClique (Q : Set V) := by
  classical
  simp [independentSubsets]
noncomputable def independenceOrder (G : SimpleGraph V) (A : Finset V) : ℕ :=
  (independentSubsets G A).sup Finset.card
theorem card_le_independenceOrder {G : SimpleGraph V} {A Q : Finset V} (hQ : Q ⊆ A)
    (hQc : Gᶜ.IsClique (Q : Set V)) : Q.card ≤ independenceOrder G A :=
  Finset.le_sup (f := Finset.card) (mem_independentSubsets.mpr ⟨hQ, hQc⟩)
theorem exists_independenceOrder (G : SimpleGraph V) (A : Finset V) :
    ∃ Q : Finset V, Q ⊆ A ∧ Gᶜ.IsNClique (independenceOrder G A) Q := by
  have h : (independentSubsets G A).Nonempty :=
    ⟨∅, mem_independentSubsets.mpr ⟨Finset.empty_subset _, by simp⟩⟩
  obtain ⟨Q, hQ, hEq⟩ := Finset.exists_mem_eq_sup _ h Finset.card
  obtain ⟨hQA, hQc⟩ := mem_independentSubsets.mp hQ
  exact ⟨Q, hQA, hQc, hEq.symm⟩
theorem independenceOrder_mono {G : SimpleGraph V} {A B : Finset V}
    (hAB : A ⊆ B) : independenceOrder G A ≤ independenceOrder G B := by
  obtain ⟨Q, hQA, hQc⟩ := exists_independenceOrder G A
  rw [← hQc.card_eq]
  exact card_le_independenceOrder (hQA.trans hAB) hQc.isClique
theorem independenceOrder_le_card (G : SimpleGraph V) (A : Finset V) :
    independenceOrder G A ≤ A.card := by
  obtain ⟨Q, hQA, hQc⟩ := exists_independenceOrder G A
  rw [← hQc.card_eq]
  exact Finset.card_le_card hQA
@[simp] theorem independenceOrder_empty (G : SimpleGraph V) : independenceOrder G ∅ = 0 :=
  Nat.eq_zero_of_le_zero (independenceOrder_le_card G ∅)
theorem card_inter_le_one_of_cliques {G : SimpleGraph V} {P Q : Finset V}
    (hP : G.IsClique (P : Set V)) (hQ : Gᶜ.IsClique (Q : Set V)) :
    (P ∩ Q).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxP, hxQ⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyP, hyQ⟩ := Finset.mem_inter.mp hy
  exact ((SimpleGraph.compl_adj G x y).mp (hQ hxQ hyQ hxy)).2 (hP hxP hyP hxy)
theorem card_independent_le_clique_cover {G : SimpleGraph V} {J : Type*}
    (T : Finset J) (P : J → Finset V) (hP : ∀ j ∈ T, G.IsClique (P j : Set V))
    (Q : Finset V) (hQ : Gᶜ.IsClique (Q : Set V)) (hcovered : Q ⊆ T.biUnion P) :
    Q.card ≤ T.card := by
  classical
  have hsub : Q ⊆ T.biUnion (fun j => P j ∩ Q) := by
    intro x hx
    obtain ⟨j, hj, hxP⟩ := Finset.mem_biUnion.mp (hcovered hx)
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hxP, hx⟩⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _j ∈ T, 1 := Finset.sum_le_sum (fun j hj => card_inter_le_one_of_cliques (hP j hj) hQ)
    _ = _ := by simp
theorem independenceOrder_le_sum_cover {G : SimpleGraph V} {J : Type*}
    (T : Finset J) (P : J → Finset V) {A : Finset V} (hcovered : A ⊆ T.biUnion P) :
    independenceOrder G A ≤ ∑ j ∈ T, independenceOrder G (P j) := by
  classical
  obtain ⟨Q, hQA, hQc⟩ := exists_independenceOrder G A
  have hsub : Q ⊆ T.biUnion (fun j => P j ∩ Q) := by
    intro x hx
    obtain ⟨j, hj, hxP⟩ := Finset.mem_biUnion.mp (hcovered (hQA hx))
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hxP, hx⟩⟩
  rw [← hQc.card_eq]
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  exact Finset.sum_le_sum (fun j _ => card_le_independenceOrder Finset.inter_subset_left
    (fun x hx y hy hxy => hQc.isClique (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hxy))
end LocallyRamsey
end
