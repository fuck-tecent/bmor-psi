import Conjectures.Cuts.Refutea0da54954f07e8f1e6590d50.Part052
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Order.Compact

/-
Erdős 782. No fixed width gives arbitrarily long quasi-progressions of squares.
This disproves the first conjunct of the frozen Erdős problem.

Planar walk argument and the final block reduction adapted from K. Kitamura
https://github.com/KitaKen1/erdos782-square-quasiprogressions/tree/35347ced7bf1513acec9044e4ebf4b540c66ce38
https://github.com/KitaKen1/erdos782-square-quasiprogressions/blob/35347ced7bf1513acec9044e4ebf4b540c66ce38/LICENSE
The geometric argument uses Gerver and Ramsey, Pacific Journal of Mathematics, 1979.
Formulation from The Formal Conjectures Authors.

The arithmetic and linear forms theorem are from OpenAI math
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
with shared arithmetic modules adapted from the 4.36.0 port at
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/4c30c74f242f249bc362662202547678ec81e5d3/lean/Conjectures/Goldbach/OaiDec12B01AbcVariantsLtConstantMul
The local one-step observation also appears in FourArithmetic by Max Guillabert, CRX
https://github.com/max-otc/crx-erdos-324/tree/88814f819446d016ece51f2f0fff2574a54f7877
Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS basis, without warranties or conditions of any kind.

This version gives a direct arithmetic proof for six shifted values with a
common multiplier making all six squares. Ratios give a two-step gap.
At each place the constant coordinate and one shifted coordinate suffice
up to a total loss controlled by the offsets. A nonzero binary homogeneous
exception accounts for finitely many ratios. The resulting bound is
applied to the final block of the planar walk.
-/

-- Walk definitions
noncomputable section
namespace Erdos782Reduction
def PlanarWalkTheorem : Prop :=
  ∀ C : ℕ, ∃ N : ℕ, ∀ e : ℕ → ℕ,
    (∀ i < N, e i ≤ e (i + 1) ∧ e (i + 1) ≤ e i + C) →
    ∃ (b : ℕ) (h : Fin 6 → Fin (N + 1)) (a : ℚ),
      b ≤ N ∧ Function.Injective h ∧ 0 ≤ a ∧ a ≤ C ∧
      ∀ j, b + (h j).val ≤ N ∧
        (e (b + (h j).val) : ℚ) = e b + a * (h j).val
def SquareBlock (C k : ℕ) : Prop :=
  ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < k, ∃ r : ℕ, x i = r * r) ∧
    ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C
theorem squareBlock_iff_fc (C k : ℕ) : SquareBlock C k ↔
    ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧
      (∀ i < k, x i ∈ {n : ℕ | IsSquare n}) ∧
      ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C := by
  rfl
end Erdos782Reduction
end

-- Gerver Ramsey
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace Erdos782Walk
private def drift (e : ℕ → ℕ) (p q : ℤ) (n : ℕ) : ℤ :=
  q * (e n : ℤ) - p * (n : ℤ)
private def SmallFibers (e : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ (p q z : ℤ), 0 < q →
    ((Finset.range (N + 1)).filter fun n => drift e p q n = z).card ≤ 5
private theorem fiber_card_le (e : ℕ → ℕ) (h : ∀ N, SmallFibers e N)
    (s : Finset ℕ) (p q z : ℤ) (hq : 0 < q) :
    (s.filter fun n => drift e p q n = z).card ≤ 5 := by
  refine (Finset.card_le_card (t := (Finset.range (s.sup id + 1)).filter
      fun n => drift e p q n = z) ?_).trans (h _ p q z hq)
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn.1)), hn.2⟩
private theorem eventually_outside (e : ℕ → ℕ) (h : ∀ N, SmallFibers e N)
    (p q B : ℤ) (hq : 0 < q) :
    ∀ᶠ n in atTop, ¬ (drift e p q n ∈ Finset.Icc (-B) B) := by
  classical
  have hf (z : ℤ) : {n : ℕ | drift e p q n = z}.Finite := by
    by_contra hi
    have inf : {n : ℕ | drift e p q n = z}.Infinite := hi
    obtain ⟨s, hs, hc⟩ := inf.exists_subset_card_eq 6
    have hall : s.filter (fun n => drift e p q n = z) = s :=
      Finset.filter_true_of_mem fun n hn => hs hn
    have hh := fiber_card_le e h s p q z hq
    rw [hall, hc] at hh
    omega
  have hbounded : {n : ℕ | drift e p q n ∈ Finset.Icc (-B) B}.Finite := by
    refine (Set.Finite.biUnion (Finset.Icc (-B) B).finite_toSet (fun z _ => hf z)).subset ?_
    intro n hn
    exact Set.mem_iUnion₂.mpr ⟨drift e p q n, hn, rfl⟩
  obtain ⟨M, hM⟩ := hbounded.bddAbove
  filter_upwards [eventually_ge_atTop (M + 1)] with n hn hmem
  have : n ≤ M := hM hmem
  omega
private theorem eventual_sign (e : ℕ → ℕ) (C : ℕ) (h : ∀ N, SmallFibers e N)
    (step : ∀ n, e n ≤ e (n + 1) ∧ e (n + 1) ≤ e n + C)
    (p q : ℤ) (hq : 0 < q) :
    (∀ᶠ n in atTop, 0 < drift e p q n) ∨ (∀ᶠ n in atTop, drift e p q n < 0) := by
  let B : ℤ := q * C + |p|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hstep (n : ℕ) : |drift e p q (n + 1) - drift e p q n| ≤ B := by
    have h₁ : (e n : ℤ) ≤ e (n + 1) := by exact_mod_cast (step n).1
    have h₂ : (e (n + 1) : ℤ) ≤ e n + C := by exact_mod_cast (step n).2
    have hdiff : |(e (n + 1) : ℤ) - e n| ≤ C := abs_le.mpr (by constructor <;> omega)
    have hid : drift e p q (n + 1) - drift e p q n =
        q * ((e (n + 1) : ℤ) - e n) + (-p) := by
      simp only [drift, Nat.cast_add, Nat.cast_one]
      ring
    calc
      _ = _ := congrArg abs hid
      _ ≤ |q * ((e (n + 1) : ℤ) - e n)| + |(-p)| := abs_add_le _ _
      _ ≤ B := by
        rw [abs_mul, abs_of_pos hq, abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left hdiff hq.le) le_rfl
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_outside e h p q B hq)
  have hfar (n : ℕ) (hn : M ≤ n) : drift e p q n < -B ∨ B < drift e p q n := by
    have hh := hM n hn
    rw [Finset.mem_Icc] at hh
    omega
  rcases hfar M le_rfl with hm | hm
  · right
    refine eventually_atTop.2 ⟨M, fun n hn => ?_⟩
    suffices drift e p q n < -B by omega
    induction n, hn using Nat.le_induction with
    | base => exact hm
    | succ n hn ih =>
        rcases hfar (n + 1) (by omega) with hnext | hnext
        · exact hnext
        · have hs := (abs_le.mp (hstep n)).2
          omega
  · left
    refine eventually_atTop.2 ⟨M, fun n hn => ?_⟩
    suffices B < drift e p q n by omega
    induction n, hn using Nat.le_induction with
    | base => exact hm
    | succ n hn ih =>
        rcases hfar (n + 1) (by omega) with hnext | hnext
        · have hs := (abs_le.mp (hstep n)).1
          omega
        · exact hnext
private theorem slope_comparison (e : ℕ → ℕ) (C : ℕ) (h : ∀ N, SmallFibers e N)
    (step : ∀ n, e n ≤ e (n + 1) ∧ e (n + 1) ≤ e n + C) (r : ℚ) :
    (∀ᶠ n : ℕ in atTop, (r : ℝ) < (e n : ℝ) / n) ∨
    (∀ᶠ n : ℕ in atTop, (e n : ℝ) / n < (r : ℝ)) := by
  have hq : 0 < (r.den : ℤ) := by exact_mod_cast r.den_pos
  have hqr : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  rcases eventual_sign e C h step r.num r.den hq with hpos | hneg
  · left
    filter_upwards [hpos, eventually_ge_atTop (1 : ℕ)] with n hp hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp' : (0 : ℝ) < (r.den : ℝ) * e n - (r.num : ℝ) * n := by
      exact_mod_cast hp
    rw [Rat.cast_def]
    apply (lt_div_iff₀ hnr).2
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hqr).2
    calc
      (r.num : ℝ) * n < r.den * (e n : ℝ) := by linarith
      _ = (e n : ℝ) * r.den := mul_comm _ _
  · right
    filter_upwards [hneg, eventually_ge_atTop (1 : ℕ)] with n hp hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp' : (r.den : ℝ) * e n - (r.num : ℝ) * n < 0 := by
      exact_mod_cast hp
    rw [Rat.cast_def]
    apply (div_lt_iff₀ hnr).2
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ hqr).2
    calc
      (e n : ℝ) * r.den = r.den * (e n : ℝ) := mul_comm _ _
      _ < (r.num : ℝ) * n := by linarith
private theorem slope_tendsto (e : ℕ → ℕ) (C : ℕ) (h : ∀ N, SmallFibers e N)
    (he : e 0 = 0) (step : ∀ n, e n ≤ e (n + 1) ∧ e (n + 1) ≤ e n + C) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => (e n : ℝ) / n) atTop (𝓝 a) := by
  let f : ℕ → ℝ := fun n => (e n : ℝ) / n
  let L : Set ℝ := {r | ∀ᶠ n in atTop, r ≤ f n}
  have hnon : L.Nonempty := ⟨0, Eventually.of_forall fun n => by dsimp [f]; positivity⟩
  have hbound (n : ℕ) : e n ≤ C * n := by
    induction n with
    | zero => simp [he]
    | succ n ih => simpa [Nat.mul_succ] using (step n).2.trans (Nat.add_le_add_right ih C)
  have hb : BddAbove L := by
    refine ⟨C, fun r hr => ?_⟩
    have hevent : ∀ᶠ n in atTop, r ≤ f n := hr
    obtain ⟨n, hn, hpos⟩ := (hevent.and (eventually_ge_atTop (1 : ℕ))).exists
    refine hn.trans ((div_le_iff₀ ?_).2 ?_)
    · exact_mod_cast (show 0 < n by omega)
    · exact_mod_cast hbound n
  let a := sSup L
  refine ⟨a, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb'
    obtain ⟨r, hr, hrr⟩ := exists_lt_of_lt_csSup hnon hb'
    have hevent : ∀ᶠ n in atTop, r ≤ f n := hr
    exact hevent.mono fun _ hn => hrr.trans_le hn
  · intro b hb'
    obtain ⟨r, hleft, hright⟩ := exists_rat_btwn hb'
    rcases slope_comparison e C h step r with hr | hr
    · have hm : (r : ℝ) ∈ L := hr.mono fun _ hn => hn.le
      exact False.elim ((not_lt_of_ge (le_csSup hb hm)) hleft)
    · exact hr.mono fun _ hn => hn.trans hright
private theorem no_infinite_small_fibers (e : ℕ → ℕ) (C : ℕ) (he : e 0 = 0)
    (step : ∀ n, e n ≤ e (n + 1) ∧ e (n + 1) ≤ e n + C) :
    ¬ ∀ N, SmallFibers e N := by
  intro h
  obtain ⟨a, ha⟩ := slope_tendsto e C h he step
  obtain ⟨p, q, hq, _, happ⟩ := Real.exists_int_int_abs_mul_sub_le a (n := 39) (by decide)
  have happ' : |(q : ℝ) * a - p| ≤ 1 / 40 := by norm_num at happ ⊢; exact happ
  have hlim : Tendsto (fun n : ℕ => (q : ℝ) * ((e n : ℝ) / n) - p) atTop
      (𝓝 ((q : ℝ) * a - p)) := (tendsto_const_nhds.mul ha).sub tendsto_const_nhds
  have hsmall : ∀ᶠ n : ℕ in atTop, |(q : ℝ) * ((e n : ℝ) / n) - p| < 1 / 20 :=
    (tendsto_order.1 hlim.abs).2 _ (happ'.trans_lt (by norm_num))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hsmall
  let n := 20 * (M + 1)
  let s := Finset.Icc (M + 1) n
  let t := Finset.Icc (-(M + 1 : ℤ)) (M + 1 : ℤ)
  have hmap : ∀ i ∈ s, drift e p q i ∈ t := by
    intro i hi
    have ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hsub := hM i (by omega)
    have hdiv : (q : ℝ) * ((e i : ℝ) / i) - p =
        ((q : ℝ) * e i - (p : ℝ) * i) / i := by
      rw [← mul_div_assoc, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hip)]
    rw [hdiv, abs_div, abs_of_pos hip, div_lt_iff₀ hip] at hsub
    have hi₂' : (i : ℝ) ≤ 20 * ((M : ℝ) + 1) := by
      exact_mod_cast hi₂
    have ht' : |(q : ℝ) * e i - (p : ℝ) * i| ≤ (M : ℝ) + 1 := by linarith
    have ht : |drift e p q i| ≤ (M + 1 : ℤ) := by
      exact_mod_cast ht'
    exact Finset.mem_Icc.mpr (abs_le.mp ht)
  have hc := Finset.card_le_mul_card_image_of_maps_to hmap 5 (fun z _ =>
    fiber_card_le e h s p q z hq)
  simp only [s, t, Nat.card_Icc, Int.card_Icc] at hc
  dsimp [n] at hc
  omega
private def path {C : ℕ} (a : ℕ → Fin (C + 1)) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (a i : ℕ)
private theorem smallFibers_congr {e f : ℕ → ℕ} {N : ℕ}
    (h : ∀ n ≤ N, e n = f n) : SmallFibers e N ↔ SmallFibers f N := by
  have eq (p q z : ℤ) :
      ((Finset.range (N + 1)).filter fun n => drift e p q n = z) =
      ((Finset.range (N + 1)).filter fun n => drift f p q n = z) := by
    apply Finset.filter_congr
    intro n hn
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [drift, drift, h n hn']
  constructor
  · intro he p q z hq
    rw [← eq]
    exact he p q z hq
  · intro hf p q z hq
    rw [eq]
    exact hf p q z hq
private theorem finite_walk (C : ℕ) :
    ∃ N, ∀ e : ℕ → ℕ, (∀ i < N, e i ≤ e (i + 1) ∧ e (i + 1) ≤ e i + C) →
      ¬ SmallFibers e N := by
  by_contra hn
  let A (N : ℕ) : Set (ℕ → Fin (C + 1)) := {a | SmallFibers (path a) N}
  have hclosed (N : ℕ) : IsClosed (A N) := by
    let slice (a : ℕ → Fin (C + 1)) (i : Fin (N + 1)) : ℕ := path a i
    have hc : Continuous slice := by
      apply continuous_pi
      intro i
      refine continuous_finsetSum (Finset.range (i : ℕ)) fun m _ => ?_
      exact (continuous_of_discreteTopology (f := fun b : Fin (C + 1) => (b : ℕ))).comp
        (continuous_apply m)
    let B : Set (Fin (N + 1) → ℕ) :=
      {r | SmallFibers (fun n => if h : n < N + 1 then r ⟨n, h⟩ else 0) N}
    have heq : A N = slice ⁻¹' B := by
      ext a
      apply smallFibers_congr
      intro n hn'
      dsimp [slice]
      rw [ite_eq_left (Nat.lt_succ_of_le hn')]
    rw [heq]
    exact (isClosed_discrete B).preimage hc
  have hdir : Directed (fun s t : Set (ℕ → Fin (C + 1)) => s ⊇ t) A := by
    have hm : ∀ i j, i ≤ j → A j ⊆ A i := by
      intro i j hij a hj p q z hq
      exact (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_mono (by omega)))).trans (hj p q z hq)
    intro i j
    exact ⟨max i j, hm _ _ (le_max_left _ _), hm _ _ (le_max_right _ _)⟩
  have hnon (N : ℕ) : (A N).Nonempty := by
    have hb : ∃ e : ℕ → ℕ, (∀ i < N, e i ≤ e (i + 1) ∧ e (i + 1) ≤ e i + C) ∧
        SmallFibers e N := by
      by_contra! h
      exact hn ⟨N, h⟩
    obtain ⟨e, he, he'⟩ := hb
    let a (n : ℕ) : Fin (C + 1) := ⟨min C (e (n + 1) - e n), by omega⟩
    have hpath (i : ℕ) (hi : i ≤ N) : path a i + e 0 = e i := by
      induction i with
      | zero => simp [path]
      | succ i ih =>
          have hi' : i < N := by omega
          have ⟨hl, hu⟩ := he i hi'
          have hd : e (i + 1) - e i ≤ C := by omega
          have ih' := ih (by omega)
          simp only [path, Finset.sum_range_succ] at ih' ⊢
          change (∑ j ∈ Finset.range i, (a j : ℕ)) +
            min C (e (i + 1) - e i) + e 0 = e (i + 1)
          rw [min_eq_right hd]
          omega
    refine ⟨a, fun p q z hq => ?_⟩
    refine (Finset.card_le_card (t := (Finset.range (N + 1)).filter
        fun n => drift e p q n = z + q * (e 0 : ℤ)) ?_).trans (he' p q _ hq)
    intro n hmem
    rw [Finset.mem_filter] at hmem ⊢
    refine ⟨hmem.1, ?_⟩
    have hn' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    have hp : (path a n : ℤ) + e 0 = e n := by exact_mod_cast hpath n hn'
    unfold drift at hmem ⊢
    rw [← hp, mul_add]
    omega
  obtain ⟨a, ha⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      A hdir hnon (fun N => (hclosed N).isCompact) hclosed
  refine no_infinite_small_fibers (path a) C (by simp [path]) (fun i => ?_)
    (fun N => Set.mem_iInter.mp ha N)
  rw [path, path, Finset.sum_range_succ]
  have hle : (a i : ℕ) ≤ C := by omega
  constructor <;> omega
theorem planarWalk : Erdos782Reduction.PlanarWalkTheorem := by
  intro C
  obtain ⟨N, hN⟩ := finite_walk C
  refine ⟨N, fun e he => ?_⟩
  have notSmall := hN e he
  unfold SmallFibers at notSmall
  push Not at notSmall
  obtain ⟨p, q, z, hq, hcard⟩ := notSmall
  let s := (Finset.range (N + 1)).filter fun n => drift e p q n = z
  have hc : 6 ≤ s.card := Nat.succ_le_of_lt hcard
  let j : Fin 6 → ℕ := fun v => s.orderEmbOfFin rfl (Fin.castLE hc v)
  have hinj : Function.Injective j :=
    (s.orderEmbOfFin rfl).injective.comp (Fin.castLEEmb hc).injective
  have hj (v : Fin 6) : j v ∈ s := by
    exact Finset.orderEmbOfFin_mem _ _ _
  have nonempty : s.Nonempty := ⟨j 0, hj 0⟩
  let b := s.min' nonempty
  have hb : b ∈ s := Finset.min'_mem _ _
  have hl (n : ℕ) (hn : n ∈ s) : b ≤ n := Finset.min'_le _ _ hn
  have hu (n : ℕ) (hn : n ∈ s) : n ≤ N := by
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  have hz (n : ℕ) (hn : n ∈ s) : drift e p q n = z := (Finset.mem_filter.mp hn).2
  let a : ℚ := (p : ℚ) / q
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  let h (v : Fin 6) : Fin (N + 1) := ⟨j v - b, by have := hu _ (hj v); omega⟩
  have ho (v : Fin 6) : b + (h v).val = j v := by
    have := hl _ (hj v)
    dsimp [h]
    omega
  have hline (v : Fin 6) : (e (j v) : ℚ) = e b + a * (h v).val := by
    have hez : (q : ℚ) * e (j v) - (p : ℚ) * (j v : ℚ) =
        (q : ℚ) * e b - (p : ℚ) * (b : ℚ) := by
      exact_mod_cast (hz _ (hj v)).trans (hz _ hb).symm
    dsimp [a, h]
    rw [Nat.cast_sub (hl _ (hj v))]
    field_simp [hq'.ne']
    linear_combination hez
  have hdiff (i n : ℕ) (hin : i ≤ n) (hn : n ≤ N) :
      e i ≤ e n ∧ e n ≤ e i + C * (n - i) := by
    induction n, hin using Nat.le_induction with
    | base => simp
    | succ n hin ih =>
        have ih' := ih (by omega)
        have hs := he n (by omega)
        have hsub : n + 1 - i = (n - i) + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
        omega
  have hpositive : ∃ v, 0 < (h v).val := by
    by_contra! hy
    have h0 := ho 0
    have h1 := ho 1
    have hv0 := hy 0
    have hv1 := hy 1
    have hcontra : (0 : Fin 6) = 1 := hinj (by omega)
    exact (by decide : (0 : Fin 6) ≠ 1) hcontra
  obtain ⟨v, hv⟩ := hpositive
  have hp : (0 : ℚ) < (h v).val := by exact_mod_cast hv
  have ⟨hd₁, hd₂⟩ := hdiff b (j v) (hl _ (hj v)) (hu _ (hj v))
  have hd₁' : (e b : ℚ) ≤ e (j v) := by exact_mod_cast hd₁
  have hd₂' : (e (j v) : ℚ) ≤ e b + (C : ℚ) * (h v).val := by exact_mod_cast hd₂
  rw [hline] at hd₁' hd₂'
  have ha₁ : 0 ≤ a := by
    by_contra! han
    have := mul_neg_of_neg_of_pos han hp
    linarith
  have ha₂ : a ≤ C := by
    by_contra! han
    have := mul_lt_mul_of_pos_right han hp
    linarith
  refine ⟨b, h, a, hu _ hb, ?_, ha₁, ha₂, fun w => ?_⟩
  · intro y w hEq
    apply hinj
    rw [← ho y, ← ho w, hEq]
  · rw [ho]
    exact ⟨hu _ (hj w), hline w⟩
end Erdos782Walk
end

-- Each pair of coordinates used in the estimate consists of the constant and one shifted value.
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open Real
open scoped Classical
namespace SquareLine

abbrev Index := Option (Fin 6)

def vec (h : Fin 6 → ℕ) (t : ℚ) : Index → ℚ
  | none => 1
  | some i => t + h i

def pair (b : Fin 6) : Fin 2 → Index := ![none, some b]

private def shear (z : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; z, 1]

private theorem shear_cancel (z : ℤ) : shear z * shear (-z) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private def unitShear (z : ℤ) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ where
  val := shear z
  inv := shear (-z)
  val_inv := shear_cancel z
  inv_val := by simpa only [neg_neg] using shear_cancel (-z)

def frame (h : Fin 6 → ℕ) (b : Fin 6) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  unitShear ((h 0 : ℤ) - h b)

lemma relation (h : Fin 6 → ℕ) (t : ℚ) (b : Fin 6) :
    ((frame h b).val.map (Int.castRingHom ℚ)).mulVec (vec h t ∘ pair b) = vec h t ∘ pair 0 := by
  funext i
  fin_cases i <;> simp [frame, unitShear, shear, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, pair, vec] <;> ring

lemma ne (h : Fin 6 → ℕ) {t : ℚ} (ht : 1 ≤ t) : ∀ i, vec h t i ≠ 0 := by
  have hpos := zero_lt_one.trans_le ht
  rintro (_|i)
  · exact one_ne_zero
  · exact ne_of_gt (show 0 < t + h i by positivity)

lemma factor_eq : factor (Fin 2) Index 10000 = 57/25 := by
  norm_num [factor, Index, Fintype.card_option]

end SquareLine
end

-- Ratios of the six nonconstant coordinates are squares.
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open Real
open scoped Classical
namespace SquareLine

open OAI.NumberTheory.Vojta.Geometry

-- The one-step estimate used in the CRX four-term argument.
private lemma gap_step {v : Place ℚ} {x y : ℚ}
    (hx : x ≠ 0) (h : v.abv x < v.abv y) :
    log (v.abv x) + step v ≤ log (v.abv y) := by
  have hx' := v.abv.pos hx
  cases v with
  | inf v => exact (add_zero _).trans_le (Real.log_le_log hx' h.le)
  | fin v =>
    simp only [Place.abv_fin] at hx' h ⊢
    have hdiv : v.step ≤ v.abv (y / x) := by
      rw [← not_lt, v.abv_lt_step_iff, not_le, map_div₀, one_lt_div hx']
      exact h
    rw [map_div₀, le_div_iff₀' hx'] at hdiv
    rw [ArithmeticJacobian.step_eq_log, ← Real.log_mul hx'.ne' v.step_pos.ne']
    exact Real.log_le_log (mul_pos hx' v.step_pos) hdiv

variable {a : Index → ℚ} {q : ℚ} {r : Fin 6 → ℚ}

private lemma doubleGap (ha : ∀ i, a i ≠ 0) (hq : q ≠ 0)
    (hr : ∀ i, r i ^ 2 = q * a (some i))
    (v : Place ℚ) (i j : Fin 6)
    (h : v.abv (a (some i)) < v.abv (a (some j))) :
    2 * step v ≤ lam a v (some i) := by
  have nr (k : Fin 6) : r k ≠ 0 := by
    intro he
    exact mul_ne_zero hq (ha (some k)) (by rw [← hr, he]; norm_num)
  have val (k : Fin 6) : (v.abv (r k))^2 = v.abv q * v.abv (a (some k)) := by
    rw [← map_pow, hr, map_mul]
  have logs (k : Fin 6) :
      2 * log (v.abv (r k)) = log (v.abv q) + log (v.abv (a (some k))) := by
    have ht := congrArg Real.log (val k)
    rw [Real.log_pow, Real.log_mul (v.abv.pos hq).ne' (v.abv.pos (ha _)).ne'] at ht
    simpa using ht
  have hsmall : v.abv (r i) < v.abv (r j) := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (v.abv.nonneg _) hn 2
    rw [val, val] at hh
    exact (mul_lt_mul_of_pos_left h (v.abv.pos hq)).not_ge hh
  have hj := Real.log_le_log (v.abv.pos (ha (some j))) (v.le_abvMax (Set.finite_range a) _)
  unfold lam
  linarith only [logs i, logs j, hj, gap_step (nr i) hsmall]

private lemma localBound (ha : ∀ i, a i ≠ 0) (hq : q ≠ 0)
    (hr : ∀ i, r i ^ 2 = q * a (some i)) (v : Place ℚ) :
    2 * localRad a v ≤ (∑ i, lam a v i) + lam a v none := by
  have nn := lam_nonneg ha v
  have full : ∀ i, lam a v i ≤ ∑ j, lam a v j :=
    fun i => Finset.single_le_sum (f := lam a v) (fun j _ => nn j) (Finset.mem_univ i)
  have single (i j : Index) (h : v.abv (a i) < v.abv (a j)) : step v ≤ lam a v i := by
    unfold lam
    have hm := Real.log_le_log (v.abv.pos (ha j)) (v.le_abvMax (Set.finite_range a) j)
    linarith only [hm, gap_step (ha i) h]
  by_cases all : ∀ i j, v.abv (a i) = v.abv (a j)
  · rw [localRad_eq_zero all, mul_zero]
    exact add_nonneg ((nn none).trans (full none)) (nn none)
  rw [localRad_eq_step all]
  by_cases same : ∀ i j : Fin 6, v.abv (a (some i)) = v.abv (a (some j))
  · have different : v.abv (a none) ≠ v.abv (a (some 0)) := by
      intro he
      apply all
      have eq (i : Index) : v.abv (a i) = v.abv (a (some 0)) := by
        cases i with
        | none => exact he
        | some j => exact same j 0
      exact fun i j => (eq i).trans (eq j).symm
    rcases different.lt_or_gt with lt | gt
    · linarith only [single _ _ lt, full none]
    · have hs : (6 : ℝ) * step v ≤ ∑ i : Fin 6, lam a v (some i) := by
        have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
          single (some i) none ((same i 0).trans_lt gt))
        simpa using H
      rw [Fintype.sum_option]
      linarith only [hs, nn none, ArithmeticJacobian.step_nonneg v]
  push Not at same
  obtain ⟨i,j,ij⟩ := same
  have htwo (k l : Fin 6) (hlt : v.abv (a (some k)) < v.abv (a (some l))) :
      2 * step v ≤ (∑ i, lam a v i) + lam a v none :=
    (doubleGap ha hq hr v k l hlt).trans
      ((full _).trans (le_add_of_nonneg_right (nn none)))
  exact ij.lt_or_gt.elim (htwo i j) (htwo j i)

lemma radicalBound (ha : ∀ i, a i ≠ 0) (hq : q ≠ 0)
    (hr : ∀ i, r i ^ 2 = q * a (some i)) :
    radical a ≤ 4 * projectiveHeight a := by
  have hm : Gauge.HasMean (localRad a) (radical a) :=
    ⟨localRad_fin ha, (radical_eq_mean a).symm⟩
  have h := (hm.const_mul 2).le ((hasMean_sum_lam a).add (hasMean_lam a none))
    (localBound ha hq hr)
  norm_num [Index, Fintype.card_option] at h
  linarith only [h]
end SquareLine
end

-- At finite places two close shifted values have difference dividing N factorial.
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open Real NumberField
open scoped Classical
namespace SquareLine


def loss (N : ℕ) (v : Place ℚ) : ℝ :=
  Gauge.arch v (log ((N : ℝ) + 1) + log N.factorial) - log (v.abv (N.factorial : ℚ))

lemma meanLoss (N : ℕ) : Gauge.HasMean (loss N) (log ((N : ℝ) + 1) + log N.factorial) := by
  have h := (Gauge.hasMean_arch (P := Place ℚ) (log ((N : ℝ) + 1) + log N.factorial)).sub
    (Gauge.hasMean_log (N.factorial : ℚ))
  rw [sub_zero] at h
  exact h

lemma atInfinity (w : NumberField.InfinitePlace ℚ) {x : ℚ} (hx : 0 ≤ x) :
    w.val x = (x : ℝ) := by
  have h : w.val x = ‖x‖ := by
    simpa only [Rat.cast_id, NumberField.InfinitePlace.coe_apply] using w.map_ratCast x
  rw [h, ← Rat.norm_cast_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast hx)]

lemma finiteNat (w : FinPlace ℚ) (m : ℕ) : w.abv (m : ℚ) ≤ 1 := by
  simpa using w.abv_le_one (m : 𝓞 ℚ)

lemma lossInf (w : NumberField.InfinitePlace ℚ) (N : ℕ) :
    loss N (Place.inf w) = log ((N : ℝ) + 1) := by
  have hh : w.val (N.factorial : ℚ) = N.factorial := w.map_natCast _
  simp [loss, Gauge.arch, hh]

lemma lossFin (w : FinPlace ℚ) (N : ℕ) :
    loss N (Place.fin w) = -log (w.abv (N.factorial : ℚ)) := by
  simp [loss, Gauge.arch]

lemma lossNonneg (N : ℕ) (v : Place ℚ) : 0 ≤ loss N v := by
  cases v with
  | inf w => rw [lossInf]; exact log_nonneg (by simp)
  | fin w =>
    rw [lossFin]
    exact neg_nonneg.mpr (log_nonpos (w.abv.nonneg _) (finiteNat w _))

private lemma finiteDifference (w : FinPlace ℚ) {N m n : ℕ} (hm : m ≤ N)
    (hn : n ≤ N) (he : m ≠ n) :
    w.abv (N.factorial : ℚ) ≤ w.abv ((m : ℚ) - n) := by
  have div (k : ℕ) (hk : 0 < k) (hl : k ≤ N) : w.abv (N.factorial : ℚ) ≤ w.abv (k : ℚ) := by
    obtain ⟨d, hd⟩ := Nat.dvd_factorial hk hl
    rw [hd, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (w.abv.nonneg _) (finiteNat w d)
  rcases he.lt_or_gt with h|h
  · rw [← AbsoluteValue.map_neg w.abv ((m : ℚ) - n), neg_sub, ← Nat.cast_sub h.le]
    exact div _ (Nat.sub_pos_of_lt h) ((Nat.sub_le ..).trans hn)
  · rw [← Nat.cast_sub h.le]
    exact div _ (Nat.sub_pos_of_lt h) ((Nat.sub_le ..).trans hm)

variable {h : Fin 6 → ℕ} {N : ℕ} {t : ℚ}

private lemma finiteLoss (hi : Function.Injective h) (hb : ∀ j, h j ≤ N)
    (ht : 1 ≤ t) (w : FinPlace ℚ) {i j : Fin 6} (hne : i ≠ j)
    (hle : w.abv (vec h t (some i)) ≤ w.abv (vec h t (some j))) :
    lam (vec h t) (Place.fin w) (some j) ≤ loss N (Place.fin w) := by
  let a := vec h t
  have ha : ∀ i, a i ≠ 0 := ne h ht
  have sub (x y : ℚ) : w.abv (x-y) ≤ max (w.abv x) (w.abv y) := by
    simpa only [sub_eq_add_neg, AbsoluteValue.map_neg] using w.isNonarchimedean x (-y)
  have d : w.abv (N.factorial : ℚ) ≤ w.abv (a (some j)) := by
    have e : (h i : ℚ) - h j = a (some i) - a (some j) := by simp [a, vec]
    have f := finiteDifference w (hb i) (hb j) (hi.ne hne)
    rw [e] at f
    exact f.trans ((sub _ _).trans (max_le hle le_rfl))
  have hm : (Place.fin w).abvMax a ≤ max 1 (w.abv (a (some j))) := by
    refine (Place.fin w).abvMax_le (zero_le_one.trans (le_max_left ..)) ?_
    rintro (_|k)
    · simp [a, vec]
    rw [Place.abv_fin]
    have e : a (some k) = a (some j) + ((h k : ℚ) - h j) := by simp [a, vec]
    rw [e]
    exact (w.isNonarchimedean _ _).trans (max_le (le_max_right ..)
      (((sub _ _).trans (max_le (finiteNat w _) (finiteNat w _))).trans (le_max_left ..)))
  have hmul : (Place.fin w).abvMax a * w.abv (N.factorial : ℚ) ≤ w.abv (a (some j)) := by
    refine (mul_le_mul_of_nonneg_right hm (w.abv.nonneg _)).trans ?_
    rcases le_total (w.abv (a (some j))) 1 with h1|h1
    · rwa [max_eq_left h1, one_mul]
    · rw [max_eq_right h1]
      exact mul_le_of_le_one_right (w.abv.nonneg _) (finiteNat w _)
  have hmpos := ((Place.fin w).abv.pos (ha none)).trans_le
    ((Place.fin w).le_abvMax (Set.finite_range a) none)
  have hnpos := w.abv.pos (show (N.factorial : ℚ) ≠ 0 by positivity)
  have hl := Real.log_le_log (mul_pos hmpos hnpos) hmul
  rw [Real.log_mul hmpos.ne' hnpos.ne'] at hl
  rw [lossFin]
  change log ((Place.fin w).abvMax a) - log (w.abv (a (some j))) ≤ _
  linarith only [hl]

private lemma infiniteLoss (hb : ∀ j, h j ≤ N) (ht : 1 ≤ t)
    (w : NumberField.InfinitePlace ℚ) (j : Fin 6) :
    lam (vec h t) (Place.inf w) (some j) ≤ loss N (Place.inf w) := by
  let a := vec h t
  have ha : ∀ i, a i ≠ 0 := ne h ht
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hv (k : Fin 6) : w.val (a (some k)) = (t : ℝ) + h k := by
    change w.val (t + h k) = _
    rw [atInfinity _ (by have := zero_lt_one.trans_le ht; positivity)]
    push_cast
    rfl
  have hm : (Place.inf w).abvMax a ≤ ((N : ℝ)+1) * w.val (a (some j)) := by
    rw [hv]
    have ht0 := zero_lt_one.trans_le ht'
    refine (Place.inf w).abvMax_le (by positivity) ?_
    rintro (_|k)
    · have hu : (Place.inf w).abv (a none) = 1 := map_one _
      rw [hu]
      exact one_le_mul_of_one_le_of_one_le (by simp) (ht'.trans (le_add_of_nonneg_right (by positivity)))
    rw [Place.abv_inf, hv]
    have hk : (h k : ℝ) ≤ N := by exact_mod_cast hb k
    have hNt := le_mul_of_one_le_right (Nat.cast_nonneg N) ht'
    nlinarith only [hNt, hk, Nat.cast_nonneg (α := ℝ) (h j), mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
      (Nat.cast_nonneg (α := ℝ) (h j))]
  have hpos := w.val.pos (ha (some j))
  have hl := Real.log_le_log (((Place.inf w).abv.pos (ha none)).trans_le
    ((Place.inf w).le_abvMax (Set.finite_range a) none)) hm
  rw [Real.log_mul (by positivity) hpos.ne'] at hl
  rw [lossInf]
  change log ((Place.inf w).abvMax a) - log (w.val (a (some j))) ≤ _
  linarith only [hl]
end SquareLine
end

-- A smallest coordinate at each place retains all but a controlled amount of the total loss.
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open Real
open scoped Classical
namespace SquareLine


variable {h : Fin 6 → ℕ} {N : ℕ} {t : ℚ}

private lemma dominated (hi : Function.Injective h) (hb : ∀ j, h j ≤ N)
    (ht : 1 ≤ t) (v : Place ℚ) {i j : Fin 6} (hne : i ≠ j)
    (hle : v.abv (vec h t (some i)) ≤ v.abv (vec h t (some j))) :
    lam (vec h t) v (some j) ≤ loss N v := by
  cases v with
  | inf w => exact infiniteLoss hb ht w j
  | fin w => exact finiteLoss hi hb ht w hne hle

lemma retain (hi : Function.Injective h) (hb : ∀ j, h j ≤ N)
    (ht : 1 ≤ t) (v : Place ℚ) :
    ∃ i : Fin 6, (∑ j, lam (vec h t) v j) ≤
      (∑ k, lam (vec h t) v (pair i k)) + 6 * loss N v := by
  let f (i : Fin 6) := v.abv (vec h t (some i))
  obtain ⟨i, _, he⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨i, ?_⟩
  let g (j : Fin 6) := lam (vec h t) v (some j)
  have hs : ∑ j, g j ≤ g i + 6 * loss N v := by
    calc
      _ ≤ ∑ j : Fin 6, ((if j = i then g i else 0) + loss N v) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases heq : j = i
        · subst j
          rw [if_pos rfl]
          exact le_add_of_nonneg_right (lossNonneg N v)
        · rw [if_neg heq, zero_add]
          exact dominated hi hb ht v (Ne.symm heq) (he j (Finset.mem_univ _))
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [Fintype.sum_option, Fin.sum_univ_two, add_assoc]
  exact add_le_add le_rfl hs

lemma meanRetained (hi : Function.Injective h) (hb : ∀ j, h j ≤ N)
    (ht : 1 ≤ t) :
    ∃ sel : Place ℚ → Fin 6, 7 * projectiveHeight (vec h t) ≤
      Gauge.mean (fun v => ∑ i, lam (vec h t) v (pair (sel v) i)) +
        6 * (log ((N : ℝ) + 1) + log N.factorial) := by
  choose sel hs using retain hi hb ht
  refine ⟨sel, ?_⟩
  have hm := (hasMean_sum_lam (vec h t)).le
    ((light_sum_lam (vec h t) (fun v => pair (sel v))).hasMean.add
      ((meanLoss N).const_mul 6)) hs
  norm_num only [Index, Fintype.card_option, Fintype.card_fin, Nat.reduceAdd, Nat.cast_ofNat] at hm
  exact hm

lemma log_le_height (h : Fin 6 → ℕ) (ht : 1 ≤ t) :
    log (t : ℝ) ≤ projectiveHeight (vec h t) := by
  have ht0 := zero_lt_one.trans_le ht
  refine (Gauge.hasMean_arch (P := Place ℚ) (log (t : ℝ))).le
    (hasMean_lam (vec h t) none) ?_
  intro v
  cases v with
  | fin w =>
    rw [Gauge.arch_eq_zero (by simp)]
    exact lam_nonneg (ne h ht) _ _
  | inf w =>
    rw [Gauge.arch_eq (by simp), lam]
    have hone : (Place.inf w).abv (vec h t none) = 1 := map_one _
    rw [hone, log_one, sub_zero]
    apply Real.log_le_log (by positivity)
    refine le_trans ?_ ((Place.inf w).le_abvMax (Set.finite_range (vec h t)) (some 0))
    change (t : ℝ) ≤ w.val (t + h 0)
    rw [atInfinity _ (by positivity)]
    push_cast
    exact le_add_of_nonneg_right (by positivity)
end SquareLine
end

-- A binary homogeneous exception gives just finitely many exceptional ratios.
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open Real
open scoped Classical
namespace SquareLine

section Chart
open MvPolynomial
private def dehom (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial Unit ℚ :=
  bind₁ ![1, X ()] P

private lemma eval_dehom (P : MvPolynomial (Fin 2) ℚ) (r : ℚ) :
    aeval (fun _ : Unit => r) (dehom P) = aeval ![1,r] P := by
  rw [dehom, aeval_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma finiteException {P : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hP : P ≠ 0) (hd : P.IsHomogeneous d) :
    {r : ℚ | aeval ![1,r] P = 0}.Finite := by
  have hne : dehom P ≠ 0 := by
    intro hz
    apply mul_ne_zero hP (X_ne_zero 0)
    apply (hd.mul (isHomogeneous_X _ _)).eq_zero_of_forall_eval_eq_zero
    intro x
    rw [map_mul, eval_X, ← aeval_eq_eval]
    by_cases h : x 0 = 0
    · rw [h, mul_zero]
    have hx : x 0 • ![(1:ℚ), x 1 / x 0] = x := by
      funext i
      fin_cases i <;> simp [mul_div_cancel₀ _ h]
    nth_rw 1 [← hx]
    rw [OAI.NumberTheory.ABC.Curve.aeval_smul hd, ← eval_dehom, hz, map_zero, mul_zero, zero_mul]
  by_contra hinf
  apply hne
  rw [MvPolynomial.funext_set_iff (fun _ => {r : ℚ | aeval ![1,r] P = 0}) (fun _ => hinf)]
  intro x hx
  rw [map_zero, ← aeval_eq_eval, show x = (fun _ : Unit => x ()) from funext (by rintro ⟨⟩; rfl),
    eval_dehom]
  exact hx () trivial
end Chart

-- The same multiplier makes all six shifted values squares.
theorem bound {N : ℕ} {h : Fin 6 → ℕ}
    (hi : Function.Injective h) (hb : ∀ j, h j ≤ N) :
    ∃ T : ℕ, ∀ t q : ℚ, 0 < q → ∀ r : Fin 6 → ℚ,
      (∀ j, r j ^ 2 = q * (t + h j)) → t ≤ T := by
  obtain ⟨_, forms⟩ := uniformFormsBound (Fin 2) (Fin 6)
  obtain ⟨P, hp, hd, upper⟩ := forms Index pair 0 (frame h) 10000 (by simp)
  obtain ⟨C, hC⟩ := upper 1 zero_lt_one
  obtain ⟨B,hB⟩ := (finiteException hp hd).bddAbove
  let R := log ((N : ℝ)+1) + log N.factorial
  obtain ⟨L,hL⟩ := exists_nat_gt (exp (2 * (C * cost 1 ℚ + 6 * R)))
  obtain ⟨M,hM⟩ := exists_nat_gt B
  let T := max (max 1 L) M
  have ht1 : (1 : ℚ) ≤ T := by exact_mod_cast (show 1 ≤ T by unfold T; omega)
  refine ⟨T, ?_⟩
  intro t q hq r hr
  by_cases ht : 1 ≤ t
  swap
  · exact (le_of_not_ge ht).trans ht1
  let a := vec h t
  have he : a ∘ pair 0 = ![1, t + h 0] := by
    funext i
    fin_cases i <;> rfl
  by_cases hzero : MvPolynomial.aeval (a ∘ pair 0) P = 0
  · rw [he] at hzero
    have htb : t + (h 0 : ℚ) ≤ B := hB (show t + (h 0 : ℚ) ∈
      {x : ℚ | MvPolynomial.aeval ![1,x] P = 0} from hzero)
    have hmt : (M : ℚ) ≤ T := by exact_mod_cast (show M ≤ T from le_max_right ..)
    exact (le_add_of_nonneg_right (Nat.cast_nonneg (h 0))).trans
      (htb.trans (hM.le.trans hmt))
  have ha : ∀ i, a i ≠ 0 := ne h ht
  have rad := radicalBound (a := a) (r := r) ha hq.ne' hr
  obtain ⟨sel, hsel⟩ := meanRetained hi hb ht
  have form := hC ℚ a hzero ha (relation h t) sel
  rw [factor_eq] at form
  have total := hsel.trans (add_le_add form le_rfl)
  have hh : projectiveHeight a ≤ 2 * (C * cost 1 ℚ + 6 * R) := by
    change 7 * projectiveHeight a ≤ _ + 6 * R at total
    linarith only [total, rad, projectiveHeight_nonneg a]
  have ht0 : (0 : ℝ) < t := by exact_mod_cast zero_lt_one.trans_le ht
  have hl := (log_le_height h ht).trans hh
  have hlt : (t : ℝ) < L := ((Real.log_le_iff_le_exp ht0).mp hl).trans_lt hL
  have hlt' : t ≤ (L : ℚ) := by exact_mod_cast hlt.le
  exact hlt'.trans (by exact_mod_cast (show L ≤ T by unfold T; omega))

theorem uniformBound (N : ℕ) :
    ∃ T : ℕ, ∀ h : Fin 6 → Fin (N+1), Function.Injective h →
      ∀ t q : ℚ, 0 < q → ∀ r : Fin 6 → ℚ,
        (∀ j, r j ^ 2 = q * (t + ((h j).val : ℚ))) → t ≤ T := by
  have all (h : Fin 6 → Fin (N+1)) : ∃ T : ℕ, Function.Injective h →
      ∀ t q : ℚ, 0 < q → ∀ r : Fin 6 → ℚ,
        (∀ j, r j ^ 2 = q * (t + ((h j).val : ℚ))) → t ≤ T := by
    by_cases hi : Function.Injective h
    · obtain ⟨T,hT⟩ := bound (h := fun i => (h i).val) (N := N)
        (fun _ _ hxy => hi (Fin.ext hxy)) (fun i => Nat.le_of_lt_succ (h i).isLt)
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun he => (hi he).elim⟩
  choose T hT using all
  refine ⟨Finset.univ.sup T, fun h hi t q hq r hr => ?_⟩
  exact (hT h hi t q hq r hr).trans (Nat.cast_le.mpr (Finset.le_sup (f := T)
    (Finset.mem_univ h)))
end SquareLine
end

-- Final interval
noncomputable section
namespace Erdos782Reduction
theorem noArbitrarilyLong (walk : PlanarWalkTheorem) :
    ∀ C : ℕ, ∃ k : ℕ, ¬ SquareBlock C k := by
  intro C
  obtain ⟨N, hN⟩ := walk C
  obtain ⟨T, hT⟩ := SquareLine.uniformBound N
  let m := T * (C + 1) + 1
  refine ⟨m + N + 1, ?_⟩
  rintro ⟨x, d, hd, squares, gaps⟩
  have growth (i : ℕ) (hi : i ≤ m + N) : i * d ≤ x i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hg := (gaps i (by omega)).1
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih (by omega)) d).trans hg
  let e (i : ℕ) := x (m + i) - (m + i) * d
  have decomp (i : ℕ) (hi : i ≤ N) :
      x (m + i) = (m + i) * d + e i := by
    have := growth (m + i) (by omega)
    dsimp [e]
    omega
  have ew (i : ℕ) (hi : i < N) : e i ≤ e (i + 1) ∧ e (i + 1) ≤ e i + C := by
    have hx := gaps (m + i) (by omega)
    have h0 := decomp i (by omega)
    have h1 := decomp (i + 1) (by omega)
    rw [← Nat.add_assoc, Nat.add_one_mul] at h1
    omega
  obtain ⟨b, h, a, hb, hinj, ha, hC, line⟩ := hN e ew
  let q : ℚ := d + a
  have hq : 0 < q := by dsimp [q]; positivity
  let X : ℕ := x (m + b)
  let t : ℚ := X / q
  have identityAt (j : Fin 6) : (x (m + (b + (h j).val)) : ℚ) =
      q * (t + ((h j).val : ℚ)) := by
    have base : (X : ℚ) = (m + b : ℕ) * (d : ℚ) + (e b : ℚ) := by
      exact_mod_cast decomp b hb
    have hs : (x (m + (b + (h j).val)) : ℚ) =
        (m + (b + (h j).val) : ℕ) * (d : ℚ) + (e (b + (h j).val) : ℚ) := by
      exact_mod_cast decomp _ (line j).1
    rw [hs, (line j).2]
    simp only [Nat.cast_add] at base ⊢
    dsimp only [t]
    have hcancel : q * ((X : ℚ) / q) = X := by field_simp
    rw [mul_add, hcancel, base]
    dsimp [q]
    ring
  choose r hr using fun j : Fin 6 =>
    squares (m + (b + (h j).val)) (by have := (line j).1; omega)
  have hr' (j : Fin 6) : (r j : ℚ)^2 = q * (t + ((h j).val : ℚ)) := by
    rw [← identityAt j, hr j, Nat.cast_mul, pow_two]
  have ht := hT h hinj t q hq (fun j => (r j : ℚ)) hr'
  have hxq : (X : ℚ) ≤ T * q := (div_le_iff₀ hq).mp ht
  have hqd : q ≤ (C + 1 : ℕ) * (d : ℚ) := by
    dsimp [q]
    push_cast
    have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ C by positivity) (sub_nonneg.mpr hd1)]
  have upper : (X : ℚ) ≤ (T * (C + 1) : ℕ) * (d : ℚ) := by
    push_cast
    calc
      _ ≤ T * q := hxq
      _ ≤ T * ((C + 1 : ℕ) * (d : ℚ)) := by gcongr
      _ = _ := by push_cast; ring
  have upperNat : X ≤ T * (C + 1) * d := by exact_mod_cast upper
  have lower := growth (m + b) (by omega)
  change (m + b) * d ≤ X at lower
  have hm : T * (C + 1) < m + b := by dsimp [m]; omega
  exact (Nat.mul_lt_mul_of_pos_right hm hd).not_ge (lower.trans upperNat)
theorem not_exists_width (walk : PlanarWalkTheorem) :
    ¬ ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, SquareBlock C k := by
  rintro ⟨C, _, allLengths⟩
  obtain ⟨k, impossible⟩ := noArbitrarilyLong walk C
  exact impossible (allLengths k)
end Erdos782Reduction
end

-- Frozen refutation
theorem Conjectures.Cuts.Refutea0da54954f07e8f1e6590d50 :
¬ (
(
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let ContainsQuasiProgression (S : Set ℕ) (C k : ℕ) : Prop :=
  ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < k, x i ∈ S) ∧
    ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C;
let hilbertCube {d : ℕ} (a : ℤ) (b : Fin d → ℤ) : Set ℤ :=
  {x | ∃ S : Finset (Fin d), x = a + ∑ i ∈ S, b i};
(∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k) ∧
(∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n})
)
) := by
  classical
  intro contra
  exact Erdos782Reduction.not_exists_width Erdos782Walk.planarWalk contra.1
