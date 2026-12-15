import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C003Entropy

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Entropy.RowModel
/-! # Conditioning a finite family of rows

A model records the messages, residue readouts and the overlap kernel. The
overlap kernel has zero diagonal and is symmetric. Its mean in one uniform
residue is at most three. These are the only geometric hypotheses.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

/-- Data of a row experiment. The message alphabets can differ between rows. -/
structure Model (Ω I : Type*) (M B : I → Type*) where
  p : Ω → ℝ
  w : I → ℝ
  Y : ∀ i, Ω → M i
  b : ∀ i, M i → B i
  d : ∀ i, B i → M i
  L : ∀ i j, B i → B j → ℝ
  m : ℝ
  A : ℝ
  D : ℝ
  χ : ℝ
  C : ℝ

variable {Ω I R : Type*} {M B : I → Type*}

namespace Model

variable (F : Model Ω I M B)

/-- Residue coordinate observed at row `i`. -/
def X (i : I) : Ω → B i := F.b i ∘ F.Y i

/-- The error parameter and the second moment bound used below. -/
def ε : ℝ := rowError F.m F.A F.D F.χ

def H : ℝ := 2 * (9 + F.C * 3)

/-- Overlap as a function of a pair of messages. -/
def K (i j : I) (z : M i × M j) : ℝ := F.L i j (F.b i z.1) (F.b j z.2)

variable [Fintype I]

/-- Total incident overlap evaluated at the original sample. -/
def incident (i : I) (x : Ω) : ℝ := degree F.w F.L i (fun j => F.X j x)

variable [Fintype Ω] [DecidableEq R] [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]

/-- The entropy minimizer is fixed before any test is chosen. -/
abbrev Min (G : Ω → R) : Prop := IsMinLabel F.p F.Y F.w (rowPenalty F.m F.A) G

/-- The actual conditional law of a row message. -/
def law (G : Ω → R) (i : I) (x : Ω) : M i → ℝ := prob F.p G (F.Y i) x

/-- The actual conditional law of a residue. -/
def residue (G : Ω → R) (i : I) (x : Ω) : B i → ℝ := prob F.p G (F.X i) x

/-- Resample a uniform residue, then the actual conditional word. -/
def aux (G : Ω → R) (i : I) (x : Ω) : M i → ℝ :=
  replaceLaw (F.law G i x) (F.b i) (F.d i) (uniformLaw (B i))

/-- The conditional joint law for two rows. -/
def actual (G : Ω → R) (i j : I) (x : Ω) : M i × M j → ℝ :=
  prob F.p G (joint (F.Y i) (F.Y j)) x

/-- The product of two independently resampled row laws. -/
def independent (G : Ω → R) (i j : I) (x : Ω) : M i × M j → ℝ :=
  productLaw (F.aux G i x) (F.aux G j x)

/-- Unhalved ℓ¹ cost of the residue replacement. -/
def resCost (G : Ω → R) (i : I) (x : Ω) : ℝ :=
  ∑ t, |F.residue G i x t - uniformLaw (B i) t|

/-- Fractional loss at the sampled residue. -/
def removed (G : Ω → R) (i : I) (x : Ω) : ℝ :=
  loss (F.residue G i x (F.X i x)) (uniformLaw (B i) (F.X i x))

/-- The discrepancy up to the intermediate product of conditional marginals. -/
def delta (G : Ω → R) : ℝ :=
  avg F.w fun j => avg F.w fun i => pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j)

/-- Weighted discrepancy between the original pair law and the auxiliary law. -/
def pairCost (G : Ω → R) : ℝ :=
  avg F.w fun j => avg F.w fun i => avg F.p fun x =>
    weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x)

variable [DecidableEq I]

/-- Assumptions on probabilities, entropy, and overlap in Appendix A.4. -/
structure Hyp : Prop where
  hp : ∀ x, 0 ≤ F.p x
  hp1 : ∑ x, F.p x = 1
  hw : ∀ i, 0 ≤ F.w i
  hw1 : ∑ i, F.w i = 1
  hwC : ∀ i, F.w i ≤ F.C / F.m
  hm : 1 ≤ F.m
  hA : 1 ≤ F.A
  hD : 1 ≤ F.D
  hχ : 0 ≤ F.χ
  hC : 0 ≤ F.C
  he : F.ε ≤ 1
  hY : ∀ i, entropy F.p (F.Y i) ≤ F.D
  hc : ∀ b, atom F.p (fun x i => F.X i x) b ≤ (1 + F.χ) / Fintype.card (∀ i, B i)
  hd : ∀ i t, F.b i (F.d i t) = t
  hdiag : ∀ i a b, F.L i i a b = 0
  hsymm : ∀ i j a b, F.L i j a b = F.L j i b a
  hL : ∀ i j a b, 0 ≤ F.L i j a b
  hLA : ∀ i j a b, F.L i j a b ≤ F.A
  hmean : ∀ i j a, avg (uniformLaw (B j)) (F.L i j a) ≤ 3

variable {F} {G : Ω → R}

omit [∀ i, Fintype (M i)]

namespace Hyp

lemma nonempty (h : F.Hyp) (i : I) : Nonempty (B i) := by
  by_contra! h₀
  have : IsEmpty Ω := ⟨fun x => h₀.false (F.X i x)⟩
  have h₁ := h.hp1
  simp [sum_of_isEmpty] at h₁

lemma ε_nonneg (h : F.Hyp) : 0 ≤ F.ε :=
  (add_nonneg) (mul_nonneg (zero_le_one.trans h.hD) (Real.sqrt_nonneg _)) h.hχ

lemma H_nonneg (h : F.Hyp) : 0 ≤ F.H := by
  have := h.hC
  unfold H
  positivity

lemma incident_nonneg (h : F.Hyp) (i : I) (x : Ω) : 0 ≤ F.incident i x :=
  avg_nonneg h.hw fun j => h.hL i j _ _

lemma second (h : F.Hyp) :
    avg F.w (fun i => avg F.p (fun x => F.incident i x ^ 2)) ≤ F.H := by
  let : ∀ i, Nonempty (B i) := h.nonempty
  exact (degree_second h.hw h.hw1 h.hwC h.hdiag h.hL (zero_le_one.trans h.hA)
    h.hLA (by norm_num : (0 : ℝ) ≤ 3) h.hmean (by linarith [h.hχ]) h.hc).trans
      (second_constant h.hm h.hA h.hD h.hχ h.hC h.he)

lemma first (h : F.Hyp) :
    avg F.w (fun i => avg F.p (F.incident i)) ≤ Real.sqrt F.H :=
  Real.le_sqrt_of_sq_le ((avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 F.incident).trans h.second)

lemma resCost_sq (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.resCost G i x ^ 2)) ≤ 2 * (F.C * F.ε) :=
  hG.row_uniform_bound h.hp h.hp1 h.hw h.hw1 h.hwC h.hm h.hA h.hχ h.hC h.hY h.hc

lemma resCost_mean (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (F.resCost G i)) ≤ Real.sqrt (2 * (F.C * F.ε)) :=
  Real.le_sqrt_of_sq_le
    ((avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 (F.resCost G)).trans (h.resCost_sq hG))

lemma removed_sq (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.removed G i x ^ 2)) ≤ 2 * (F.C * F.ε) := by
  have hb := hG.row_deficit_bound h.hp h.hp1 h.hw h.hw1 h.hwC h.hm h.hA h.hχ h.hC h.hY h.hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
  change _ ≤ 2 * avg F.w (fun i => deficit F.p G (F.X i))
  rw [← mul_avg]
  refine avg_mono h.hw fun i => ?_
  let := h.nonempty i
  let f := fun x t => loss (F.residue G i x t) (uniformLaw (B i) t) ^ 2
  have hf : ∀ x y, G x = G y → f x = f y := by
    intro x y hxy
    unfold f residue
    rw [prob_eq_of_eq (p := F.p) (A := F.X i) hxy]
  change avg F.p (fun x => f x (F.X i x)) ≤ _
  rw [← avg_prob h.hp hf, deficit_eq_sum_kl h.hp, mul_sum]
  unfold avg
  refine sum_le_sum fun x _ => ?_
  rcases (h.hp x).eq_or_lt with hx | hx
  · simp [← hx]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (loss_sq_le_kl (prob_nonneg h.hp x) uniformLaw_nonneg
    (sum_prob_eq_one h.hp hx) (sum_uniformLaw _) (fun i _ => uniformLaw_pos i)) hx.le

lemma incident_removed (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.incident i x * F.removed G i x)) ≤
      Real.sqrt (F.H * (2 * (F.C * F.ε))) := by
  apply Real.le_sqrt_of_sq_le
  refine (avg_avg_mul_le h.hw h.hp F.incident (F.removed G)).trans ?_
  exact mul_le_mul h.second (h.removed_sq hG)
    (avg_nonneg h.hw fun _ => avg_nonneg h.hp fun _ => sq_nonneg _) h.H_nonneg

end Hyp
end Model
end Chowla.Entropy.Row
end
end

-- Chowla.Entropy.RowCompare
/-! # Comparison with an independent test and with the conditional product law -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row.Model

variable {Ω I R S : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)] {F : Model Ω I M B} {G : Ω → R}

section Test

variable [Fintype S] [DecidableEq S]

/-- Mean ℓ¹ cost of replacing the joint row and test distribution by an
independent uniform-residue row and the conditional test marginal. -/
def testCost (F : Model Ω I M B) (G : Ω → R) (Z : Ω → S) : ℝ :=
  avg F.w fun i => avg F.p fun x => ∑ z, |prob F.p G (joint (F.Y i) Z) x z -
    productLaw (F.aux G i x) (prob F.p G Z x) z|

lemma Hyp.test_bound (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D) :
    F.testCost G Z ≤ Real.sqrt (2 * F.ε) + Real.sqrt (2 * (F.C * F.ε)) := by
  let f := fun i x => ∑ z, |prob F.p G (joint (F.Y i) Z) x z -
    productLaw (F.law G i x) (prob F.p G Z x) z|
  have hf : avg F.w (fun i => avg F.p (f i)) ≤ Real.sqrt (2 * F.ε) := by
    apply Real.le_sqrt_of_sq_le
    exact (avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 f).trans
      (hG.row_test_bound h.hp h.hw h.hm h.hA (zero_le_one.trans h.hD) h.hχ hZ)
  refine le_trans ?_ (add_le_add hf (h.resCost_mean hG))
  rw [← avg_add]
  refine avg_mono h.hw fun i => ?_
  rw [← avg_add]
  refine sum_le_sum fun x _ => ?_
  rcases (h.hp x).eq_or_lt with hx | hx
  · simp [← hx]
  apply mul_le_mul_of_nonneg_left _ hx.le
  calc
    _ ≤ ∑ z, (|prob F.p G (joint (F.Y i) Z) x z -
            productLaw (F.law G i x) (prob F.p G Z x) z| +
          |productLaw (F.law G i x) (prob F.p G Z x) z -
            productLaw (F.aux G i x) (prob F.p G Z x) z|) :=
      sum_le_sum fun _ _ => abs_sub_le ..
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [productLaw, ← sub_mul, abs_mul, abs_of_nonneg (prob_nonneg h.hp x _),
        ← mul_sum, sum_prob_eq_one h.hp hx, mul_one]
      unfold aux law
      rw [replaceLaw_cost (prob_nonneg h.hp x) (h.hd i), atom_prob]
      rfl

end Test

/-- Bound the first moment term in weighted Pinsker by its actual marginal
and the same discrepancy we seek to bound. -/
lemma Hyp.mass_bound (h : F.Hyp) (G : Ω → R) :
    avg F.w (fun j => avg F.w (fun i =>
      pairMass F.p G (F.Y i) (F.Y j) (fun _ => F.K i j))) ≤
      2 * Real.sqrt F.H + F.delta G := by
  have hpair (i j : I) :
      pairMass F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) ≤
        2 * avg F.p (fun x => F.L j i (F.X j x) (F.X i x)) +
          pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) := by
    have hactual :
        avg F.p (fun x => avg (F.actual G i j x) (F.K i j)) =
          avg F.p (fun x => F.L j i (F.X j x) (F.X i x)) := by
      unfold actual
      rw [avg_prob (F := fun _ => F.K i j) h.hp (fun _ _ _ => rfl)]
      exact avg_congr fun x => h.hsymm i j _ _
    rw [← hactual, ← mul_avg]
    unfold pairMass pairDiff
    simp only [avg, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (law_mass_le (K := F.K i j) (fun z => h.hL i j _ _)) (h.hp x)
  refine le_trans (avg_mono h.hw fun j => avg_mono h.hw fun i => hpair i j) ?_
  simp only [avg_add, mul_avg, delta]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
  refine le_trans (le_of_eq ?_) h.first
  exact avg_congr fun j => avg_swap F.w F.p (fun i x => F.L j i (F.X j x) (F.X i x))

/-- Total variation with the full overlap weight, without excluding any residues. -/
lemma Hyp.delta_bound (h : F.Hyp) (hG : F.Min G) :
    F.delta G ≤ 2 * F.ε + 2 * Real.sqrt (Real.sqrt F.H * F.ε) := by
  refine discrepancy_le (Real.sqrt_nonneg _) h.ε_nonneg ?_
  have hb := hG.row_overlap_bound (K := fun i j _ => F.K i j) h.hp h.hw h.hw1
    h.hm h.hA h.hχ h.hY (fun i j _ _ => h.hL i j _ _) (fun i j _ _ => h.hLA i j _ _)
  exact hb.trans (mul_le_mul_of_nonneg_right (h.mass_bound G)
    (mul_nonneg (by norm_num) h.ε_nonneg))

end Chowla.Entropy.Row.Model
end
end

-- Chowla.Entropy.PairLoss
/-! # Comparing a pair of rows under residue resampling -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row.Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R}

/-- Fraction of an actual message's mass removed on switching its residue law. -/
def outLoss (F : Model Ω I M B) (G : Ω → R) (i : I) (x : Ω) (y : M i) : ℝ :=
  loss (F.residue G i x (F.b i y)) (uniformLaw (B i) (F.b i y))

/-- Fraction of an auxiliary message's mass newly added in the switch. -/
def inLoss (F : Model Ω I M B) (G : Ω → R) (i : I) (x : Ω) (y : M i) : ℝ :=
  loss (uniformLaw (B i) (F.b i y)) (F.residue G i x (F.b i y))

/-- Contribution to the loss in row `i` from its overlap with row `j`. -/
def incidentLoss (F : Model Ω I M B) (G : Ω → R) (i j : I) : ℝ :=
  avg F.p fun x => F.L i j (F.X i x) (F.X j x) * F.removed G i x

namespace Hyp

lemma retain_aux (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    F.law G i x y * (1 - F.outLoss G i x y) ≤ F.aux G i x y := by
  have ht := retain_replaceLaw (b := F.b i) (d := F.d i)
    (prob_nonneg (A := F.Y i) (G := G) h.hp x) uniformLaw_nonneg y
  rw [atom_prob] at ht
  exact ht

lemma retain_law (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    F.aux G i x y * (1 - F.inLoss G i x y) ≤ F.law G i x y := by
  have ht := retain_replaceLaw_rev (b := F.b i) (d := F.d i)
    (prob_nonneg (A := F.Y i) (G := G) h.hp x) uniformLaw_nonneg y
  rw [atom_prob] at ht
  exact ht

lemma aux_nonneg (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    0 ≤ F.aux G i x y := replaceLaw_nonneg (prob_nonneg h.hp x) uniformLaw_nonneg y

lemma aux_sum (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) : (∑ y, F.aux G i x y) = 1 := by
  let := h.nonempty i
  rw [aux, sum_replaceLaw (h.hd i), sum_uniformLaw]

lemma pair_point (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) (z : M i × M j) :
    |F.actual G i j x z - F.independent G i j x z| ≤
      |F.actual G i j x z - productLaw (F.law G i x) (F.law G j x) z| +
      F.actual G i j x z * (F.outLoss G i x z.1 + F.outLoss G j x z.2) +
      F.independent G i j x z * (F.inLoss G i x z.1 + F.inLoss G j x z.2) := by
  have hv (k : I) (y : M k) : 0 ≤ F.residue G k x (F.b k y) := prob_nonneg h.hp x _
  exact abs_sub_product_le_loss (prob_nonneg h.hp x z) (prob_nonneg h.hp x z.1)
    (prob_nonneg h.hp x z.2) (h.aux_nonneg G i x z.1) (h.aux_nonneg G j x z.2)
    (loss_nonneg (hv i z.1) _) (loss_le_one (hv i z.1) (uniformLaw_nonneg _))
    (loss_nonneg (hv j z.2) _) (loss_le_one (hv j z.2) (uniformLaw_nonneg _))
    (loss_nonneg (uniformLaw_nonneg _) _) (loss_le_one (uniformLaw_nonneg _) (hv i z.1))
    (loss_nonneg (uniformLaw_nonneg _) _) (loss_le_one (uniformLaw_nonneg _) (hv j z.2))
    (h.retain_aux G i x z.1) (h.retain_aux G j x z.2)
    (h.retain_law G i x z.1) (h.retain_law G j x z.2)

lemma pair_weighted (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x) ≤
      weightedDiff (F.K i j) (F.actual G i j x) (productLaw (F.law G i x) (F.law G j x)) +
      (avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G i x z.1) +
       avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G j x z.2)) +
      (avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G i x z.1) +
       avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G j x z.2)) := by
  simp only [weightedDiff, avg, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hk : 0 ≤ F.K i j z := h.hL i j _ _
  linarith only [mul_le_mul_of_nonneg_left (h.pair_point G i j x z) hk]

lemma aux_mean (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) (y : M i) :
    avg (F.aux G j x) (fun z => F.K i j (y,z)) ≤ 3 := by
  unfold K aux
  rw [avg_replaceLaw (h.hd j) _ _ (F.L i j (F.b i y))]
  exact h.hmean i j _

lemma inLoss_mean (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) :
    avg (F.aux G i x) (F.inLoss G i x) ≤ F.resCost G i x := by
  unfold aux inLoss
  rw [avg_replaceLaw (h.hd i) _ _
    (fun t => loss (uniformLaw (B i) t) (F.residue G i x t))]
  refine sum_le_sum fun t _ => ?_
  rw [abs_sub_comm]
  exact mul_loss_le_abs (uniformLaw_nonneg _) (prob_nonneg h.hp x _)

lemma aux_loss_first (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G i x z.1) ≤
      3 * F.resCost G i x := by
  unfold independent
  rw [avg_productLaw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.inLoss_mean G i x) (by norm_num : (0 : ℝ) ≤ 3))
  rw [← mul_avg]
  refine avg_mono (h.aux_nonneg G i x) fun y => ?_
  rw [avg_mul _ (fun z => F.K i j (y,z)) (F.inLoss G i x y)]
  exact mul_le_mul_of_nonneg_right (h.aux_mean G i j x y) (loss_nonneg (uniformLaw_nonneg _) _)

lemma aux_loss_second (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G j x z.2) ≤
      3 * F.resCost G j x := by
  refine le_trans (le_of_eq ?_) (h.aux_loss_first G j i x)
  unfold independent
  rw [avg_productLaw, avg_productLaw, avg_swap]
  exact avg_congr fun y => avg_congr fun z =>
    congrArg (· * F.inLoss G j x y) (h.hsymm i j _ _)

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (M i)] [∀ i, Fintype (M i)] in
lemma outLoss_eq (G : Ω → R) (i : I) {x y : Ω} (hxy : G x = G y) :
    F.outLoss G i x = F.outLoss G i y := by
  unfold outLoss residue
  rw [prob_eq_of_eq (p := F.p) (A := F.X i) hxy]

lemma actual_loss_first (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G i x z.1)) =
      F.incidentLoss G i j := by
  unfold actual
  rw [avg_prob h.hp]
  · rfl
  intro x y hxy
  rw [outLoss_eq G i hxy]

lemma actual_loss_second (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G j x z.2)) =
      F.incidentLoss G j i := by
  unfold actual
  rw [avg_prob h.hp]
  · exact avg_congr fun x => congrArg (· * F.removed G j x) (h.hsymm i j _ _)
  intro x y hxy
  rw [outLoss_eq G j hxy]

/-- Cost of one pair under the two marginal changes. -/
lemma pair_bound (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x)) ≤
      pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) +
      (F.incidentLoss G i j + F.incidentLoss G j i) +
      (3 * avg F.p (F.resCost G i) + 3 * avg F.p (F.resCost G j)) := by
  refine (avg_mono h.hp (h.pair_weighted G i j)).trans ?_
  simp only [avg_add, h.actual_loss_first, h.actual_loss_second]
  refine add_le_add le_rfl ?_
  rw [← mul_avg, ← mul_avg]
  exact add_le_add (avg_mono h.hp (h.aux_loss_first G i j)) (avg_mono h.hp (h.aux_loss_second G i j))

end Hyp
end Chowla.Entropy.Row.Model
end
end

-- Chowla.Entropy.PairLaw
/-! # Simultaneous finite row comparisons

The full weighted ℓ¹ error of the off-diagonal pair law is bounded by a
constant times the square root of the row error. The constant depends only
on the bound for the weights. The same partition works for any test word
of bounded conditional entropy.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

/-- Constant for the comparison with one test. -/
def testFactor (C : ℝ) : ℝ := Real.sqrt 2 + Real.sqrt (2 * C)

/-- Constant for the comparison of pairs, where the second moment bound
for the total overlap of a row is `2 * (9 + C * 3)`. -/
def pairFactor (C : ℝ) : ℝ :=
  2 + 2 * Real.sqrt (Real.sqrt (2 * (9 + C * 3))) +
  2 * Real.sqrt (2 * (9 + C * 3) * (2 * C)) + 6 * Real.sqrt (2 * C)

namespace Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R}

omit [DecidableEq I] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
lemma incidentLoss_sum (F : Model Ω I M B) (G : Ω → R) :
    avg F.w (fun i => avg F.w (F.incidentLoss G i)) =
      avg F.w (fun i => avg F.p (fun x => F.incident i x * F.removed G i x)) := by
  exact avg_congr fun i => avg_swap_weight F.w F.p (F.removed G i)
    (fun j x => F.L i j (F.X i x) (F.X j x))

namespace Hyp

lemma testCost_le {S : Type*} [Fintype S] [DecidableEq S]
    (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D) :
    F.testCost G Z ≤ testFactor F.C * Real.sqrt F.ε := by
  refine (h.test_bound hG hZ).trans_eq ?_
  rw [testFactor, add_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.hC), mul_assoc]

lemma pairCost_raw (h : F.Hyp) (hG : F.Min G) :
    F.pairCost G ≤ 2 * F.ε + 2 * Real.sqrt (Real.sqrt F.H * F.ε) +
      2 * Real.sqrt (F.H * (2 * (F.C * F.ε))) + 6 * Real.sqrt (2 * (F.C * F.ε)) := by
  have hb := avg_mono h.hw fun j => avg_mono h.hw fun i => h.pair_bound G i j
  have h₁ := h.incident_removed hG
  rw [← incidentLoss_sum] at h₁
  have h₂ := h₁
  rw [avg_swap] at h₂
  refine hb.trans ?_
  simp only [avg_add, mul_avg, avg_const h.hw1]
  have hδ := h.delta_bound hG
  unfold delta at hδ
  linarith only [hδ, h₁, h₂, h.resCost_mean hG]

lemma pairCost_le (h : F.Hyp) (hG : F.Min G) :
    F.pairCost G ≤ pairFactor F.C * Real.sqrt F.ε := by
  have hε : F.ε ≤ Real.sqrt F.ε :=
    Real.le_sqrt_of_sq_le (by nlinarith [h.ε_nonneg, h.he])
  have hc : 0 ≤ 2 * F.C := mul_nonneg (by norm_num) h.hC
  have hv : Real.sqrt (2 * (F.C * F.ε)) = Real.sqrt (2 * F.C) * Real.sqrt F.ε :=
    by rw [← mul_assoc, Real.sqrt_mul hc]
  have hu : Real.sqrt (F.H * (2 * (F.C * F.ε))) =
      Real.sqrt (F.H * (2 * F.C)) * Real.sqrt F.ε := by
    rw [← mul_assoc 2, ← mul_assoc, Real.sqrt_mul (mul_nonneg h.H_nonneg hc)]
  refine (h.pairCost_raw hG).trans ?_
  rw [hv, hu, Real.sqrt_mul (Real.sqrt_nonneg _)]
  change _ ≤ (2 + 2 * Real.sqrt (Real.sqrt F.H) + 2 * Real.sqrt (F.H * (2 * F.C)) +
    6 * Real.sqrt (2 * F.C)) * Real.sqrt F.ε
  linarith only [hε]

/-- The same deterministic finite partition controls both replacements,
uniformly in any finite test alphabet chosen afterwards. -/
theorem exists_comparison (h : F.Hyp) :
    ∃ G : Ω → Label Ω, F.Min G ∧
      F.pairCost G ≤ pairFactor F.C * Real.sqrt F.ε ∧
      ∀ {S : Type*} [Fintype S] [DecidableEq S] (Z : Ω → S), ent F.p G Z ≤ F.D →
        F.testCost G Z ≤ testFactor F.C * Real.sqrt F.ε := by
  obtain ⟨G, hG⟩ := exists_minLabel F.p F.Y F.w (rowPenalty F.m F.A)
  exact ⟨G, hG, h.pairCost_le hG, fun _ => h.testCost_le hG⟩

end Hyp
end Model
end Chowla.Entropy.Row
end
end

-- Chowla.Entropy.RowGeometry
/-! # Arithmetic overlap of prime rows on a finite block -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

section Counting

variable {N d q r : ℕ}

/-- A residue class in the first `N` integers meets at most `N / d + 1` blocks. -/
lemma class_card_le (s : Finset (Fin N))
    (h : ∀ x ∈ s, ∀ y ∈ s, x.val ≡ y.val [MOD d]) : s.card * d ≤ N + d := by
  have hc : s.card ≤ (range (N / d + 1)).card := by
    refine card_le_card_of_injOn (fun x => x.val / d) ?_ ?_
    · exact fun x _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le))
    intro x hx y hy hxy
    apply Fin.ext
    change x.val / d = y.val / d at hxy
    have hm : x.val % d = y.val % d := h x hx y hy
    exact (Nat.mod_add_div x.val d).symm.trans (by rw [hm, hxy, Nat.mod_add_div])
  rw [card_range] at hc
  refine (Nat.mul_le_mul_right d hc).trans ?_
  rw [add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self N d) _

lemma class_mean_le (hN : 0 < N) (s : Fin N → Prop) [DecidablePred s]
    (h : ∀ x, s x → ∀ y, s y → x.val ≡ y.val [MOD d]) :
    avg (uniformLaw (Fin N)) (fun x => if s x then (d : ℝ) else 0) ≤
      1 + (d : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := class_card_le (d := d) (univ.filter s) fun x hx y hy =>
    h x (mem_filter.mp hx).2 y (mem_filter.mp hy).2
  simp only [avg, uniformLaw, Fintype.card_fin, ← mul_sum, ← sum_filter,
    sum_const, nsmul_eq_mul]
  rw [inv_mul_eq_div, div_le_iff₀ hN', add_mul, one_mul, div_mul_cancel₀ _ hN'.ne']
  exact_mod_cast hc

/-- The normalized indicator of the residue class `b`. -/
def spike (b : Fin q) (x : Fin N) : ℝ :=
  if x.val % q = b.val then (q : ℝ) else 0

lemma spike_nonneg (b : Fin q) (x : Fin N) : 0 ≤ spike b x := by
  unfold spike
  split <;> positivity

lemma uniform_spike (hq : 0 < q) (x : Fin N) :
    avg (uniformLaw (Fin q)) (fun b => spike b x) = 1 := by
  let t : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
  have he (b : Fin q) : x.val % q = b.val ↔ t = b := by exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [avg, spike, he, uniformLaw, mul_ite, hq']

lemma spike_mean_le (hN : 0 < N) (hq : q ≤ 2 * N) (b : Fin q) :
    avg (uniformLaw (Fin N)) (spike b) ≤ 3 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (q : ℝ) / N ≤ 2 := (div_le_iff₀ hN').mpr (by exact_mod_cast hq)
  refine (class_mean_le (d := q) hN (fun x => x.val % q = b.val)
    (fun _ hx _ hy => hx.trans hy.symm)).trans ?_
  linarith

/-- Normalized overlap of two specified residues. -/
def overlap (N : ℕ) (b : Fin q) (c : Fin r) : ℝ :=
  avg (uniformLaw (Fin N)) (fun x => spike b x * spike c x)

lemma overlap_comm (N : ℕ) (b : Fin q) (c : Fin r) : overlap N b c = overlap N c b :=
  avg_congr fun _ => mul_comm ..

lemma overlap_nonneg (N : ℕ) (b : Fin q) (c : Fin r) : 0 ≤ overlap N b c :=
  avg_nonneg uniformLaw_nonneg fun x => mul_nonneg (spike_nonneg b x) (spike_nonneg c x)

lemma overlap_mean_le (hN : 0 < N) (hq : q ≤ 2 * N) (hr : 0 < r) (b : Fin q) :
    avg (uniformLaw (Fin r)) (overlap N b) ≤ 3 := by
  unfold overlap
  rw [avg_swap]
  simp only [mul_avg, uniform_spike hr, mul_one]
  exact spike_mean_le hN hq b

lemma overlap_le (hN : 0 < N) (hcop : Nat.Coprime q r) (b : Fin q) (c : Fin r) :
    overlap N b c ≤ 1 + (q * r : ℝ) / N := by
  have he : ∀ x : Fin N, spike b x * spike c x =
      if x.val % q = b.val ∧ x.val % r = c.val then ((q * r : ℕ) : ℝ) else 0 := by
    intro x
    by_cases hb : x.val % q = b.val <;> by_cases hc : x.val % r = c.val <;> simp [spike, hb, hc]
  unfold overlap
  simp_rw [he]
  rw [← Nat.cast_mul]
  exact class_mean_le hN _ fun x hx y hy => (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨hx.1.trans hy.1.symm, hx.2.trans hy.2.symm⟩

end Counting

/-- Pairwise coprime moduli up to `2P` on a block of length `N ≥ P`. -/
structure Geometry {I : Type*} (N P : ℕ) (q : I → ℕ) : Prop where
  hN : 0 < N
  hPN : P ≤ N
  hq : ∀ i, 0 < q i
  hqP : ∀ i, q i ≤ 2 * P
  hcop : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j)

/-- Cap on the off-diagonal overlap. -/
def overlapCap (N P : ℕ) : ℝ := 1 + 4 * (P : ℝ)^2 / N

lemma one_le_overlapCap (N P : ℕ) : 1 ≤ overlapCap N P :=
  le_add_of_nonneg_right (by positivity)

variable {I : Type*} {N P : ℕ} {q : I → ℕ}

lemma Geometry.of_primes (hP : 2 ≤ P) (hPN : P ≤ N) (hq : ∀ i, (q i).Prime)
    (hqP : ∀ i, q i < 2 * P) (hinj : Function.Injective q) : Geometry N P q := by
  refine ⟨by omega, hPN, fun i => (hq i).pos, fun i => (hqP i).le, ?_⟩
  intro i j hij
  exact (hq i).coprime_iff_not_dvd.mpr fun h =>
    hij (hinj ((Nat.prime_dvd_prime_iff_eq (hq i) (hq j)).mp h))

lemma Geometry.small (h : Geometry N P q) (i : I) : q i ≤ 2 * N :=
  (h.hqP i).trans (Nat.mul_le_mul_left _ h.hPN)

variable [DecidableEq I]

/-- Off-diagonal overlap, set to zero on coincident indices. -/
def rowOverlap (N : ℕ) (q : I → ℕ) (i j : I) (b : Fin (q i)) (c : Fin (q j)) : ℝ :=
  if i = j then 0 else overlap N b c

lemma rowOverlap_diag (N : ℕ) (q : I → ℕ) (i : I) (b c : Fin (q i)) :
    rowOverlap N q i i b c = 0 := by simp [rowOverlap]

lemma rowOverlap_symm (N : ℕ) (q : I → ℕ) (i j : I) (b : Fin (q i)) (c : Fin (q j)) :
    rowOverlap N q i j b c = rowOverlap N q j i c b := by
  unfold rowOverlap
  by_cases h : i = j
  · simp [h]
  simp [h, Ne.symm h, overlap_comm N b c]

lemma rowOverlap_nonneg (N : ℕ) (q : I → ℕ) (i j : I) (b : Fin (q i)) (c : Fin (q j)) :
    0 ≤ rowOverlap N q i j b c := ite_nonneg le_rfl (overlap_nonneg ..)

lemma Geometry.bound (h : Geometry N P q) (i j : I) (b : Fin (q i)) (c : Fin (q j)) :
    rowOverlap N q i j b c ≤ overlapCap N P := by
  unfold rowOverlap
  split
  · exact zero_le_one.trans (one_le_overlapCap N P)
  rename_i hij
  refine (overlap_le h.hN (h.hcop i j hij) b c).trans ?_
  unfold overlapCap
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  have hu : (q i : ℝ) * q j ≤ 2 * (P : ℝ) * (2 * P) := by
    exact_mod_cast Nat.mul_le_mul (h.hqP i) (h.hqP j)
  linarith

lemma Geometry.mean (h : Geometry N P q) (i j : I) (b : Fin (q i)) :
    avg (uniformLaw (Fin (q j))) (rowOverlap N q i j b) ≤ 3 := by
  refine le_trans ?_ (overlap_mean_le h.hN (h.small i) (h.hq j) b)
  refine avg_mono uniformLaw_nonneg fun c => ?_
  unfold rowOverlap
  split
  · exact overlap_nonneg ..
  exact le_rfl

end Chowla.Entropy.Row
end
end

-- Chowla.Entropy.Weighted
/-! # Finite weighted estimates for message selection

All weights are real and may vanish. The posterior is zero at a position
with zero total incidence weight.
-/

noncomputable section
noncomputable section

open Finset
namespace Chowla.Entropy

variable {D : Type*} [Fintype D]

/-- Minimize a nonnegative potential with a linear penalty for retaining rows.
One subset controls the total cost and the sum of one-row improvements. -/
theorem select_rows [DecidableEq D] (Φ : Finset D → ℝ) (c : D → ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hc : ∀ d, 0 ≤ c d) (hΦ : ∀ G, 0 ≤ Φ G)
    (hzero : (∑ d, c d) = 0 → Φ ∅ = 0) :
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ θ * ∑ d, c d ∧
      θ * (∑ d, (Φ G - Φ (insert d G))) ≤ Φ ∅ := by
  by_cases h : Φ ∅ = 0
  · refine ⟨∅, ?_, ?_⟩
    · rw [sum_empty]
      exact mul_nonneg hθ.le (sum_nonneg fun d _ => hc d)
    · rw [h]
      exact mul_nonpos_of_nonneg_of_nonpos hθ.le (sum_nonpos fun d _ => sub_nonpos.mpr (hΦ _))
  have h0 : 0 < Φ ∅ := lt_of_le_of_ne (hΦ _) (Ne.symm h)
  have hK : 0 < ∑ d, c d := lt_of_le_of_ne (sum_nonneg fun d _ => hc d)
    (Ne.symm fun hz => h (hzero hz))
  let F (G : Finset D) := θ * (∑ d, c d) * Φ G + Φ ∅ * ∑ d ∈ G, c d
  obtain ⟨G, _, hmin⟩ := exists_min_image univ F univ_nonempty
  have hmin' : ∀ T, F G ≤ F T := fun T => hmin T (mem_univ T)
  refine ⟨G, ?_, ?_⟩
  · have he := hmin' ∅
    simp only [F, sum_empty, mul_zero, add_zero] at he
    apply le_of_mul_le_mul_left _ h0
    rw [mul_comm (Φ ∅) (θ * _)]
    exact le_trans (le_add_of_nonneg_left (mul_nonneg (mul_pos hθ hK).le (hΦ G))) he
  · have hstep (d : D) :
        θ * (∑ j, c j) * (Φ G - Φ (insert d G)) ≤ Φ ∅ * c d := by
      by_cases hd : d ∈ G
      · rw [insert_eq_of_mem hd, sub_self, mul_zero]
        exact mul_nonneg h0.le (hc d)
      have hi := hmin' (insert d G)
      simp only [F, sum_insert hd, mul_add] at hi
      rw [mul_sub]
      linarith only [hi]
    have hs := sum_le_sum (s := univ) (fun d _ => hstep d)
    rw [← mul_sum, ← mul_sum] at hs
    apply le_of_mul_le_mul_right _ hK
    rw [mul_right_comm]
    exact hs

/-- Total incidence mass at one position. -/
def rowMass (w : D → ℝ) : ℝ := ∑ d, w d

/-- Row posterior at one position. -/
def post (w : D → ℝ) (d : D) : ℝ := w d / rowMass w

/-- Average of the predictions at a position. -/
def blend (w a : D → ℝ) : ℝ := ∑ d, post w d * a d

variable {w : D → ℝ}

theorem rowMass_nonneg (hw : ∀ d, 0 ≤ w d) : 0 ≤ rowMass w :=
  sum_nonneg fun d _ => hw d

theorem post_nonneg (hw : ∀ d, 0 ≤ w d) (d : D) : 0 ≤ post w d :=
  div_nonneg (hw d) (rowMass_nonneg hw)

theorem rowMass_mul_post (hw : ∀ d, 0 ≤ w d) (d : D) :
    rowMass w * post w d = w d := by
  unfold post
  by_cases h : rowMass w = 0
  · have hd := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hw i)).mp h d (mem_univ _)
    rw [h, zero_mul, hd]
  · exact mul_div_cancel₀ _ h

theorem sum_post_le_one (w : D → ℝ) : (∑ d, post w d) ≤ 1 := by
  unfold post
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  change rowMass w / rowMass w ≤ 1
  by_cases h : rowMass w = 0
  · simp [h]
  · rw [div_self h]

theorem rowMass_mul_blend (hw : ∀ d, 0 ≤ w d) (a : D → ℝ) :
    rowMass w * blend w a = ∑ d, w d * a d := by
  simp only [blend, mul_sum, ← mul_assoc, rowMass_mul_post hw]

theorem abs_blend_le_one (hw : ∀ d, 0 ≤ w d) {a : D → ℝ} (ha : ∀ d, |a d| ≤ 1) :
    |blend w a| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := post w) ?_).trans (sum_post_le_one w))
  intro d _
  rw [abs_mul, abs_of_nonneg (post_nonneg hw d)]
  exact mul_le_of_le_one_right (post_nonneg hw d) (ha d)

theorem rowMass_mul_blend_sq_le (hw : ∀ d, 0 ≤ w d) (a : D → ℝ) (y : ℝ) :
    rowMass w * (y - blend w a)^2 ≤ ∑ d, w d * (y - a d)^2 := by
  let z := blend w a
  have hz : (∑ d, w d * (z - a d)) = 0 := by
    rw [show (∑ d, w d * (z - a d)) = (∑ d, w d) * z - ∑ d, w d * a d by
      simp only [mul_sub, sum_sub_distrib, sum_mul]]
    exact sub_eq_zero.mpr (rowMass_mul_blend hw a)
  calc
    _ = ∑ d, (w d * (y - z)^2 + 2 * (y - z) * (w d * (z - a d))) := by
      rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, ← sum_mul]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun d _ => ?_
      linarith only [mul_nonneg (hw d) (sq_nonneg (z - a d))]

/-- Pair expansion with a single power of the position mass. -/
theorem rowMass_mul_blend_sub_sq (hw : ∀ d, 0 ≤ w d) (a b : D → ℝ) :
    rowMass w * (blend w a - blend w b)^2 =
      ∑ d, ∑ d', w d * post w d' * ((a d - b d) * (a d' - b d')) := by
  have hs : blend w a - blend w b = blend w (fun d => a d - b d) := by
    simp only [blend, mul_sub, sum_sub_distrib]
  rw [hs, sq, ← mul_assoc, rowMass_mul_blend hw, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [blend, mul_sum]
  exact sum_congr rfl fun d' _ => by ring

/-- Weighted Euclidean triangle inequality with no loss on either input. -/
theorem sqrt_weighted_triangle {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (x y z : ι → ℝ) :
    √(∑ i, p i * (x i - z i)^2) ≤
      √(∑ i, p i * (x i - y i)^2) + √(∑ i, p i * (y i - z i)^2) := by
  let f i := p i * (x i - y i)^2
  let g i := p i * (y i - z i)^2
  let r i := p i * ((x i - y i) * (y i - z i))
  have hf : ∀ i ∈ (univ : Finset ι), 0 ≤ f i := fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hg : ∀ i ∈ (univ : Finset ι), 0 ≤ g i := fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := r) hf hg
    (fun i _ => le_of_eq (by unfold r f g; ring))
  have h := Real.le_sqrt_of_sq_le hs
  rw [Real.sqrt_mul (sum_nonneg hf)] at h
  change _ ≤ √(∑ i, f i) + √(∑ i, g i)
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (sum_nonneg hf),
    Real.sq_sqrt (sum_nonneg hg)]
  calc
    _ = (∑ i, f i) + 2 * (∑ i, r i) + ∑ i, g i := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold f r g
      ring
    _ ≤ _ := by linarith only [h]

end Chowla.Entropy
end
end

-- Chowla.Entropy.Variance
/-! # Summing the information estimates over incidences

We prove the quadratic estimate by testing against a nonnegative scalar.
This gives the square root in the off-diagonal bound even for zero total
information, without dividing by any conditional probability.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Entropy

variable {B D V Ω : Type*} [Fintype D] [Fintype Ω] [Fintype V] [Fintype B]

/-- Weighted mass of all incidences. Public labels have unnormalized
conditional weights, so their probability is the sum over their fibre. -/
def totalWeight (p : B → Ω → ℝ) (w : B → V → D → ℝ) : ℝ :=
  ∑ b, ∑ v, rowMass (w b v) * ∑ i, p b i

/-- Integrated squared error of a single prediction per position. -/
def mse (p : B → Ω → ℝ) (w : B → V → D → ℝ) (x y : B → V → Ω → ℝ) : ℝ :=
  ∑ b, ∑ v, ∑ i, p b i * rowMass (w b v) * (x b v i - y b v i)^2

/-- Integrated squared error before averaging the predictions of incident rows. -/
def rowMse (p : B → Ω → ℝ) (w : B → V → D → ℝ) (x : B → V → Ω → ℝ)
    (a : B → V → D → Ω → ℝ) : ℝ :=
  ∑ b, ∑ v, ∑ i, p b i * ∑ d, w b v d * (x b v i - a b v d i)^2

/-- Posterior average, at each public label, position and sample. -/
def predict (w : B → V → D → ℝ) (a : B → V → D → Ω → ℝ) (b : B) (v : V) (i : Ω) : ℝ :=
  blend (w b v) fun d => a b v d i

variable {p : B → Ω → ℝ} {w : B → V → D → ℝ}

theorem mse_triangle (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (x y z : B → V → Ω → ℝ) :
    √(mse p w x z) ≤ √(mse p w x y) + √(mse p w y z) := by
  let u (s : B × V × Ω) := p s.1 s.2.2 * rowMass (w s.1 s.2.1)
  have hu (s : B × V × Ω) : 0 ≤ u s := mul_nonneg (hp _ _) (rowMass_nonneg (hw _ _))
  simpa only [u, Fintype.sum_prod_type, mse] using
    (sqrt_weighted_triangle hu (fun s => x s.1 s.2.1 s.2.2) (fun s => y s.1 s.2.1 s.2.2)
      (fun s => z s.1 s.2.1 s.2.2))

theorem mse_predict_le (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (x : B → V → Ω → ℝ) (a : B → V → D → Ω → ℝ) :
    mse p w x (predict w a) ≤ rowMse p w x a := by
  refine sum_le_sum fun b _ => sum_le_sum fun v _ => sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (rowMass_mul_blend_sq_le (hw b v) (fun d => a b v d i) (x b v i)) (hp b i)

omit [Fintype B] [Fintype V] in
private theorem row_product_expansion (p : Ω → ℝ) {w : D → ℝ}
    (hw : ∀ d, 0 ≤ w d) (a c : D → Ω → ℝ) (t : ℝ) :
    2*t * (∑ i, p i * rowMass w *
         (blend w (fun d => a d i) - blend w (fun d => c d i))^2) =
      ∑ d, ∑ e, w d * post w e * (2*t * ∑ i, p i * (a d i - c d i) * (a e i - c e i)) := by
  calc
    _ = ∑ i, ∑ d, ∑ e, w d * post w e *
        (2*t * (p i * (a d i - c d i) * (a e i - c e i))) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc (p i), rowMass_mul_blend_sub_sq hw]
      simp only [mul_sum]
      exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      simp only [mul_sum]

omit [Fintype B] [Fintype V] [Fintype Ω] in
theorem sum_pair_mass {w : D → ℝ} (hw : ∀ d, 0 ≤ w d) :
    (∑ d, ∑ e, w d * post w e) = rowMass w := by
  rw [sum_comm]
  simp_rw [← sum_mul]
  change (∑ e, rowMass w * post w e) = _
  simp only [rowMass_mul_post hw]
  rfl

/-- One ordered pair of rows. Only a distinct pair incurs an information
loss, and only a coincident pair incurs a posterior loss. -/
private theorem pair_bound [DecidableEq D] {w : V → D → ℝ} {β μ I σ τ : ℝ}
    (d e : D) (u : V → ℝ)
    (hw : ∀ v j, 0 ≤ w v j) (hβ : ∀ v, post (w v) e ≤ β)
    (hμ : 0 ≤ μ) (hover : d ≠ e → (∑ v, w v d * post (w v) e) ≤ μ)
    (hI : 0 ≤ I) (hτ : 0 ≤ τ)
    (hdiag : d = e → ∀ v, u v ≤ σ + τ)
    (hoff : d ≠ e → ∀ v, u v ≤ σ + 2*I) :
    (∑ v, w v d * post (w v) e * u v) ≤
      2 * (μ * I) + (if e = d then β*τ * ∑ v, w v d else 0) +
        σ * (∑ v, w v d * post (w v) e) := by
  let W := ∑ v, w v d * post (w v) e
  have hbound (s : ℝ) (hs : ∀ v, u v ≤ σ + s) :
      (∑ v, w v d * post (w v) e * u v) ≤ (σ + s) * W := by
    unfold W
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_comm (σ+s)]
    exact mul_le_mul_of_nonneg_left (hs v) (mul_nonneg (hw _ _) (post_nonneg (hw _) _))
  by_cases h : d = e
  · rw [ite_eq_left h.symm]
    have hW : W ≤ β * ∑ v, w v d := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [mul_comm β]
      exact mul_le_mul_of_nonneg_left (hβ v) (hw v d)
    apply le_trans (hbound τ (hdiag h))
    unfold W at *
    linarith only [mul_le_mul_of_nonneg_left hW hτ, mul_nonneg hμ hI]
  · rw [ite_eq_right (Ne.symm h), add_zero]
    apply le_trans (hbound (2*I) (hoff h))
    unfold W
    linarith only [mul_le_mul_of_nonneg_right (hover h) hI]

private theorem sum_pairs_bound {w : V → D → ℝ} {μ : D → ℝ} {I : D → D → ℝ}
    {β σ τ : ℝ} (u : V → D → D → ℝ)
    (hw : ∀ v j, 0 ≤ w v j) (hβ : ∀ v e, post (w v) e ≤ β)
    (hμ : ∀ d, 0 ≤ μ d)
    (hover : ∀ d e, d ≠ e → (∑ v, w v d * post (w v) e) ≤ μ d)
    (hI : ∀ d e, 0 ≤ I d e) (hτ : 0 ≤ τ)
    (hdiag : ∀ v d, u v d d ≤ σ + τ)
    (hoff : ∀ d e, d ≠ e → ∀ v, u v d e ≤ σ + 2*I d e) :
    (∑ v, ∑ d, ∑ e, w v d * post (w v) e * u v d e) ≤
      2 * (∑ d, ∑ e, μ d * I d e) + (σ + β*τ) * (∑ v, rowMass (w v)) := by
  classical
  have hs (d e : D) := pair_bound d e (fun v => u v d e)
    hw (fun v => hβ v e) (hμ d) (hover d e) (hI d e) hτ
    (fun h v => by subst e; exact hdiag v d) (hoff d e)
  have hswap (f : V → D → D → ℝ) :
      (∑ v, ∑ d, ∑ e, f v d e) = ∑ d, ∑ e, ∑ v, f v d e := by
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_comm
  have hM : (∑ d, ∑ e, ∑ v, w v d * post (w v) e) = ∑ v, rowMass (w v) := by
    rw [← hswap (fun v d e => w v d * post (w v) e)]
    exact sum_congr rfl fun v _ => sum_pair_mass (hw v)
  have hW : (∑ d, ∑ v, w v d) = ∑ v, rowMass (w v) := sum_comm
  rw [hswap (fun v d e => w v d * post (w v) e * u v d e)]
  refine le_trans (sum_le_sum fun d _ => sum_le_sum fun e _ => hs d e) ?_
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
  rw [hM, hW]
  exact le_of_eq (by ring)

private theorem local_bound {p : Ω → ℝ} {w : V → D → ℝ} {a c : V → D → Ω → ℝ}
    {μ : D → ℝ} {I : D → D → ℝ} {β t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ v j, 0 ≤ w v j) (hβ : ∀ v e, post (w v) e ≤ β)
    (hμ : ∀ d, 0 ≤ μ d)
    (hover : ∀ d e, d ≠ e → (∑ v, w v d * post (w v) e) ≤ μ d)
    (hI : ∀ d e, 0 ≤ I d e) (ht : 0 ≤ t)
    (hdiag : ∀ v d i, |a v d i - c v d i| ≤ 2)
    (hoff : ∀ d e, d ≠ e → ∀ v,
      2*t * (∑ i, p i * (a v d i - c v d i) * (a v e i - c v e i)) ≤
        4*t^2 * (∑ i, p i) + 2*I d e) :
    2*t * (∑ v, ∑ i, p i * rowMass (w v) *
      (blend (w v) (fun d => a v d i) - blend (w v) (fun d => c v d i))^2) ≤
        2 * (∑ d, ∑ e, μ d * I d e) +
          (4*t^2 + 8*t*β) * (∑ v, rowMass (w v) * ∑ i, p i) := by
  let u (v : V) (d e : D) := 2*t * ∑ i, p i * (a v d i - c v d i) * (a v e i - c v e i)
  have hm : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => hp i
  have hD (v : V) (d : D) : u v d d ≤ 4*t^2 * (∑ i, p i) + 8*t * ∑ i, p i := by
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) hm))
    unfold u
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hs : (a v d i - c v d i)^2 ≤ 2^2 :=
      by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdiag v d i) 2
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ht (hp i))]
  rw [mul_sum]
  calc
    _ = ∑ v, ∑ d, ∑ e, w v d * post (w v) e * u v d e :=
      sum_congr rfl fun v _ => row_product_expansion p (hw v) (a v) (c v) t
    _ ≤ _ := by
      refine le_trans (sum_pairs_bound u hw hβ hμ hover hI
        (mul_nonneg (by positivity) hm) hD hoff) ?_
      rw [← sum_mul]
      exact le_of_eq (by ring)

/-- Optimizing the auxiliary scalar yields a variance bound with a
square-root information term. Taking one more root gives the error bound. -/
private theorem sqrt_variance_bound {E β J : ℝ} (hβ : 0 ≤ β)
    (h : ∀ t : ℝ, 0 ≤ t → 2*t * E ≤ 2*J + (4*t^2 + 8*t*β)) :
    √E ≤ 2 * √β + √(√(8*J)) := by
  have hvar : E ≤ 4*β + √(8*J) := by
    by_cases hm : E ≤ 4*β
    · exact hm.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have ht := h ((E - 4*β) / 4) (div_nonneg (sub_nonneg.mpr (le_of_not_ge hm)) (by norm_num))
    have hs : (E - 4*β)^2 ≤ 8*J := by linarith only [ht]
    linarith only [Real.le_sqrt_of_sq_le hs]
  rw [Real.sqrt_le_left (by positivity), add_sq, mul_pow, Real.sq_sqrt hβ,
    Real.sq_sqrt (Real.sqrt_nonneg _)]
  linarith only [hvar, mul_nonneg (Real.sqrt_nonneg β) (Real.sqrt_nonneg (√(8*J)))]

/-- A contraction from the conditional covariance bounds. No independence of the
messages or of the target is required. -/
theorem contraction_of_pairs {x : B → V → Ω → ℝ} {a c : B → V → D → Ω → ℝ}
    {μ : B → D → ℝ} {I : B → D → D → ℝ} {β J : ℝ}
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : totalWeight p w ≤ 1) (hb : 0 ≤ β)
    (hβ : ∀ b v e, post (w b v) e ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hI : ∀ b d e, 0 ≤ I b d e)
    (hJ : (∑ b, ∑ d, ∑ e, μ b d * I b d e) ≤ J)
    (hdiag : ∀ b v d i, |a b v d i - c b v d i| ≤ 2)
    (hoff : ∀ b d e, d ≠ e → ∀ v t, 0 ≤ t →
        2*t * (∑ i, p b i * (a b v d i - c b v d i) * (a b v e i - c b v e i)) ≤
          4*t^2 * (∑ i, p b i) + 2*I b d e) :
    √(mse p w x (predict w c)) ≤ √(rowMse p w x a) + 2*√β + √(√(8*J)) := by
  rw [add_assoc]
  refine le_trans (mse_triangle hp hw x (predict w a) (predict w c))
    (add_le_add (Real.sqrt_le_sqrt (mse_predict_le hp hw x a)) (sqrt_variance_bound hb ?_))
  intro t ht
  unfold mse predict
  rw [mul_sum]
  have hl (b : B) := local_bound (hp b) (hw b) (hβ b) (hμ b) (hover b) (hI b) ht
    (hdiag b) (fun d e h v => hoff b d e h v t ht)
  refine le_trans (sum_le_sum fun b _ => hl b) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hJ (by norm_num))
    (mul_le_of_le_one_right (by positivity) hmass)

end Chowla.Entropy
end
end

-- Chowla.Entropy.Rows
/-! # Selecting a small set of conditional row messages

The public labels form a finite type B. A table p b i gives the joint masses
of labels and samples. It is allowed to have null fibres. The alphabet of
each row can depend on its public label. The final decoder uses only that
label and the messages indexed by a single retained set.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Entropy

section Conditioning

variable {Ω R R' M : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq R']
  [Fintype M] [DecidableEq M]
  {p : Ω → ℝ} {G : Ω → R} {G' : Ω → R'} {a z : Ω → ℝ} {A : Ω → M}

/-- Conditional mean as a decoder on the full label alphabet. The value
is zero if the label has zero mass, including unattained labels. -/
def meanAt (p : Ω → ℝ) (G : Ω → R) (a : Ω → ℝ) (r : R) : ℝ :=
  (∑ i ∈ univ.filter (fun i => G i = r), p i * a i) /
    (∑ i ∈ univ.filter (fun i => G i = r), p i)

theorem meanAt_apply (i : Ω) : meanAt p G a (G i) = cond p G a i := rfl

theorem meanAt_abs_le_one (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, |a i| ≤ 1) (r : R) :
    |meanAt p G a r| ≤ 1 := by
  by_cases h : ∃ i, G i = r
  · obtain ⟨i, rfl⟩ := h
    exact cond_abs_le_one hp ha i
  · have hem : univ.filter (fun i => G i = r) = ∅ := by
      ext i
      simp [show G i ≠ r from fun hi => h ⟨i, hi⟩]
    simp [meanAt, hem]

/-- Replace a centered message by the change in its conditional mean,
then use Pinsker on that message. The test z is visible after refinement. -/
theorem covariance_le_drop {f : M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) (hf : ∀ m, |f m| ≤ 1)
    (hz : ∀ i j, G' i = G' j → z i = z j) (hz' : ∀ i, |z i| ≤ 2) (t : ℝ) :
    2*t * (∑ i, p i * ((f ∘ A) i - cond p G (f ∘ A) i) * z i) ≤
      4*t^2 * (∑ i, p i) + 2 * (ent p G A - ent p G' A) := by
  let a := f ∘ A
  have hproj : (∑ i, p i * (a i - cond p G a i) * z i) =
      ∑ i, p i * (cond p G' a i - cond p G a i) * z i := by
    simp only [mul_sub, sub_mul, sum_sub_distrib]
    rw [sum_mul_cond (a := a) hp hz]
  rw [hproj]
  refine le_trans ?_ (add_le_add le_rfl (cond_sq_le_ent_sub (A := A) hp href hf))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have his : (z i)^2 ≤ 2^2 :=
    by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hz' i) 2
  have h1 := mul_le_mul_of_nonneg_left his (mul_nonneg (hp i) (sq_nonneg t))
  have h2 := mul_nonneg (hp i) (sq_nonneg ((cond p G' a i - cond p G a i) - t*z i))
  unfold a at *
  linarith only [h1, h2]

end Conditioning

section Labels

variable {D Ω : Type*} {M : D → Type*}

/-- The retained messages, indexed by the actual finite set of retained rows. -/
def selected (A : ∀ d, Ω → M d) (S : Finset D) (i : Ω) (d : S) : M d := A d i

theorem selected_refines [DecidableEq D] (A : ∀ d, Ω → M d) (S : Finset D) (e : D) :
    ∀ i j, selected A (insert e S) i = selected A (insert e S) j →
      selected A S i = selected A S j := by
  intro i j h
  funext d
  exact congrFun h ⟨d, mem_insert_of_mem d.property⟩

theorem selected_insert_eq [DecidableEq D] (A : ∀ d, Ω → M d) (S : Finset D) (e : D)
    (i j : Ω) (h : selected A (insert e S) i = selected A (insert e S) j) :
    A e i = A e j :=
  congrFun h ⟨e, mem_insert_self _ _⟩

end Labels

section Selection

variable {B D Ω V : Type*} [Fintype B] [Fintype D] [Fintype Ω] [Fintype V]
  [DecidableEq D] {M : B → D → Type*}
  [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]

/-- Weighted information budget. The public label probability is already
included in p, so it appears exactly once. -/
def charge (p : B → Ω → ℝ) (μ : B → D → ℝ) (c : D → ℝ) (θ : ℝ) : ℝ :=
  (∑ b, (∑ i, p b i) * ∑ d, μ b d * c d) / θ

/-- Conditional entropy of one message at fixed public data, multiplied
by the mass of that public label. -/
def rowEnt (p : B → Ω → ℝ) (A : ∀ b d, Ω → M b d) (S : Finset D) (b : B) (d : D) : ℝ :=
  ent (p b) (selected (A b) S) (A b d)

/-- Weighted sum of row entropies after revealing the selected messages. -/
def potential (p : B → Ω → ℝ) (μ : B → D → ℝ) (A : ∀ b d, Ω → M b d)
    (S : Finset D) : ℝ :=
  ∑ b, ∑ d, μ b d * rowEnt p A S b d

/-- Conditional information between two rows at a fixed public label. -/
def rowInfo (p : B → Ω → ℝ) (A : ∀ b d, Ω → M b d) (S : Finset D)
    (b : B) (d e : D) : ℝ :=
  rowEnt p A S b d - rowEnt p A (insert e S) b d

variable {p : B → Ω → ℝ} {μ : B → D → ℝ}
  {A : ∀ b d, Ω → M b d} {c : D → ℝ} {β θ : ℝ}

omit [Fintype B] [Fintype D] in
theorem rowInfo_nonneg (hp : ∀ b i, 0 ≤ p b i) (A : ∀ b d, Ω → M b d)
    (S : Finset D) (b : B) (d e : D) : 0 ≤ rowInfo p A S b d e :=
  sub_nonneg.mpr (ent_le_of_refines (hp b) (selected_refines (A b) S e))

omit [∀ b d, Fintype (M b d)] in
theorem sum_rowInfo (p : B → Ω → ℝ) (μ : B → D → ℝ) (A : ∀ b d, Ω → M b d)
    (S : Finset D) :
    (∑ b, ∑ d, ∑ e, μ b d * rowInfo p A S b d e) =
      ∑ e, (potential p μ A S - potential p μ A (insert e S)) := by
  calc
    _ = ∑ b, ∑ e, ∑ d, μ b d * rowInfo p A S b d e := sum_congr rfl fun b _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      simp only [potential, rowInfo, mul_sub, sum_sub_distrib]

/-- The deterministic retained set. The public data are averaged inside the
potential before minimization. -/
theorem select_messages (hp : ∀ b i, 0 ≤ p b i) (hμ : ∀ b d, 0 ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ) (A : ∀ b d, Ω → M b d)
    (hcard : ∀ b d, Real.log (Fintype.card (M b d)) ≤ c d) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∑ b, ∑ d, ∑ e, μ b d * rowInfo p A S b d e) ≤ charge p μ c θ := by
  have hn (S : Finset D) : 0 ≤ potential p μ A S :=
    sum_nonneg fun b _ => sum_nonneg fun d _ =>
      mul_nonneg (hμ b d) (ent_nonneg (hp b))
  have hbound : potential p μ A ∅ ≤ ∑ b, (∑ i, p b i) * ∑ d, μ b d * c d := by
    refine sum_le_sum fun b _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [mul_left_comm (∑ i, p b i)]
    exact mul_le_mul_of_nonneg_left
      ((ent_le_card (hp b)).trans
        (mul_le_mul_of_nonneg_left (hcard b d) (sum_nonneg fun i _ => hp b i))) (hμ b d)
  have hz (h : (∑ d, c d) = 0) : potential p μ A ∅ = 0 := by
    have hz' (d : D) := (sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp h d (mem_univ _)
    exact le_antisymm (by simpa only [hz', mul_zero, sum_const_zero] using hbound) (hn _)
  obtain ⟨S, hcost, hdrops⟩ := select_rows (potential p μ A) c hθ hc hn hz
  refine ⟨S, hcost, ?_⟩
  rw [sum_rowInfo, charge, le_div_iff₀ hθ, mul_comm]
  exact hdrops.trans hbound

/-- Original row readings. -/
def readRows (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (b : B) (v : V) (d : D) : Ω → ℝ :=
  f b v d ∘ A b d

/-- Conditional means of all readings given only the selected rows. -/
def projectRows (p : B → Ω → ℝ) (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (S : Finset D) (b : B) (v : V) (d : D) : Ω → ℝ :=
  cond (p b) (selected (A b) S) (readRows A f b v d)

/-- The decoder is defined even on tuples of retained messages that have
zero probability. It is a function of the public data and retained letters. -/
def decodeRows (p : B → Ω → ℝ) (w : B → V → D → ℝ) (A : ∀ b d, Ω → M b d)
    (f : ∀ b, V → ∀ d, M b d → ℝ) (S : Finset D)
    (b : B) (r : ∀ d : S, M b d) (v : V) : ℝ :=
  blend (w b v) fun d => meanAt (p b) (selected (A b) S) (readRows A f b v d) r

variable {w : B → V → D → ℝ} {f : ∀ b, V → ∀ d, M b d → ℝ}

omit [Fintype B] [Fintype V] [DecidableEq D] [∀ b d, Fintype (M b d)] in
theorem decodeRows_abs_le_one (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (A : ∀ b d, Ω → M b d) (hf : ∀ b v d x, |f b v d x| ≤ 1)
    (S : Finset D) (b : B) (r : ∀ d : S, M b d) (v : V) :
    |decodeRows p w A f S b r v| ≤ 1 :=
  abs_blend_le_one (hw b v) fun d =>
    meanAt_abs_le_one (hp b) (fun i => hf b v d (A b d i)) r

omit [Fintype B] [Fintype V] [Fintype D] [DecidableEq D] [∀ b d, Fintype (M b d)] in
theorem abs_residual_le (hp : ∀ b i, 0 ≤ p b i) (A : ∀ b d, Ω → M b d)
    (hf : ∀ b v d x, |f b v d x| ≤ 1) (S : Finset D) (b : B) (v : V) (d : D) (i : Ω) :
    |readRows A f b v d i - projectRows p A f S b v d i| ≤ 2 := by
  have h (j : Ω) : |readRows A f b v d j| ≤ 1 := hf b v d _
  refine (abs_sub _ _).trans ?_
  have hc : |projectRows p A f S b v d i| ≤ 1 := cond_abs_le_one (hp b) h i
  linarith only [h i, hc]

omit [Fintype B] [Fintype D] [Fintype V] in
theorem row_covariance (hp : ∀ b i, 0 ≤ p b i) (A : ∀ b d, Ω → M b d)
    (hf : ∀ b v d x, |f b v d x| ≤ 1) (S : Finset D) (b : B) (d e : D) (v : V) (t : ℝ) :
    2*t * (∑ i, p b i * (readRows A f b v d i - projectRows p A f S b v d i) *
                           (readRows A f b v e i - projectRows p A f S b v e i)) ≤
      4*t^2 * (∑ i, p b i) + 2 * rowInfo p A S b d e := by
  refine covariance_le_drop (A := A b d) (hp b) (selected_refines (A b) S e)
    (hf b v d) ?_ (abs_residual_le hp A hf S b v e) t
  intro i j h
  refine congrArg₂ (· - ·) ?_ (cond_eq_of_eq (selected_refines (A b) S e i j h))
  exact congrArg (f b v e) (selected_insert_eq (A b) S e i j h)

/-- Decoder evaluated at the actual retained messages. -/
def decoded (p : B → Ω → ℝ) (w : B → V → D → ℝ) (A : ∀ b d, Ω → M b d)
    (f : ∀ b, V → ∀ d, M b d → ℝ) (S : Finset D) (b : B) (v : V) (i : Ω) : ℝ :=
  decodeRows p w A f S b (selected (A b) S i) v

/-- Lemma 10 with arbitrary upper bounds for the off-diagonal overlaps.
The same decoder works simultaneously for every target. -/
theorem contraction_with_overlap_bound
    (p : B → Ω → ℝ) (w : B → V → D → ℝ) (μ : B → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d) (hmass : totalWeight p w ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v e, post (w b v) e ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, Real.log (Fintype.card (M b d)) ≤ c d)
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows p w A f S b r v| ≤ 1) ∧
      ∀ x : B → V → Ω → ℝ, √(mse p w x (decoded p w A f S)) ≤
        √(rowMse p w x (readRows A f)) + 2*√β + √(√(8*charge p μ c θ)) := by
  obtain ⟨S, hcost, hJ⟩ := select_messages hp hμ hc hθ A hcard
  refine ⟨S, hcost, decodeRows_abs_le_one hp hw A hf S, fun x => ?_⟩
  exact contraction_of_pairs (x := x) (a := readRows A f) (c := projectRows p A f S)
    hp hw hmass hb hβ hμ hover (rowInfo_nonneg hp A S) hJ
    (abs_residual_le hp A hf S) (fun b d e _ v t _ => row_covariance hp A hf S b d e v t)

/-- Maximum overlap with a different row, with the maximum over no rows
defined as zero. -/
def overlap (w : B → V → D → ℝ) (b : B) (d : D) : ℝ :=
  if h : (univ.erase d).Nonempty then
    (univ.erase d).sup' h (fun e => ∑ v, w b v d * post (w b v) e)
  else 0

omit [Fintype B] in
theorem overlap_nonneg (hw : ∀ b v d, 0 ≤ w b v d) (b : B) (d : D) :
    0 ≤ overlap w b d := by
  unfold overlap
  split
  · rename_i h
    exact le_sup'_of_le _ h.choose_spec
      (sum_nonneg fun v _ => mul_nonneg (hw b v d) (post_nonneg (hw b v) _))
  · exact le_rfl

omit [Fintype B] in
theorem le_overlap (w : B → V → D → ℝ) (b : B) (d e : D) (h : d ≠ e) :
    (∑ v, w b v d * post (w b v) e) ≤ overlap w b d := by
  have he : e ∈ (univ.erase d) := mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩
  unfold overlap
  rw [dite_eq_left (show (univ.erase d).Nonempty from ⟨e, he⟩)]
  exact le_sup' (fun e => ∑ v, w b v d * post (w b v) e) he

/-- Finite conditional row entropy contraction, Lemma 10. Public labels and
messages may be arbitrarily dependent. Only the total incidence mass is
normalized. The fourth root is written as two successive square roots. -/
theorem row_entropy_contraction
    (p : B → Ω → ℝ) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d) (hmass : totalWeight p w ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v e, post (w b v) e ≤ β)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows p w A f S b r v| ≤ 1) ∧
      ∀ x : B → V → Ω → ℝ, √(mse p w x (decoded p w A f S)) ≤
        √(rowMse p w x (readRows A f)) + 2*√β + √(√(8*charge p (overlap w) c θ)) := by
  refine contraction_with_overlap_bound p w (overlap w) A f c θ β hp hw hmass hb hβ
    (overlap_nonneg hw) (le_overlap w) hc hθ ?_ hf
  intro b d
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (M b d))).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact hc d
  · exact (Real.log_le_iff_le_exp h).mpr (hcard b d)

end Selection
end Chowla.Entropy
end
end

-- Chowla.Entropy.Dictionary
/-! # Counting the output words of a selected set

A public value and one letter for each retained row suffice to specify the
entire output word. This bound does not depend on the number of samples.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Entropy

variable {B D Ω V : Type*} [Fintype B] [Fintype D] [Fintype Ω] [Fintype V]
  [DecidableEq D] {M : B → D → Type*}
  [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]

/-- A record consists of a public label and the messages in S. -/
abbrev Record (M : B → D → Type*) (S : Finset D) := Σ b, ∀ d : S, M b d

omit [Fintype D] in
theorem record_card_le (M : B → D → Type*) [∀ b d, Fintype (M b d)]
    (c : D → ℝ) (S : Finset D)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d)) :
    (Fintype.card (Record M S) : ℝ) ≤ Fintype.card B * Real.exp (∑ d ∈ S, c d) := by
  classical
  unfold Record
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _b : B, Real.exp (∑ d ∈ S, c d) := by
      refine sum_le_sum fun b _ => ?_
      rw [Fintype.card_pi, Nat.cast_prod, Real.exp_sum]
      have he : (∏ d : S, Real.exp (c d)) = ∏ d ∈ S, Real.exp (c d) :=
        prod_attach S (fun d => Real.exp (c d))
      rw [← he]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun d _ => hcard b d)
    _ = _ := by simp

/-- A deterministic finite dictionary for the output words. -/
def dictionary (p : B → Ω → ℝ) (w : B → V → D → ℝ) (A : ∀ b d, Ω → M b d)
    (f : ∀ b, V → ∀ d, M b d → ℝ) (S : Finset D) : Finset (V → ℝ) := by
  classical
  exact univ.image (fun r : Record M S => decodeRows p w A f S r.1 r.2)

variable {p : B → Ω → ℝ} {w : B → V → D → ℝ}
  {A : ∀ b d, Ω → M b d} {f : ∀ b, V → ∀ d, M b d → ℝ}

theorem decoded_mem_dictionary (p : B → Ω → ℝ) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (S : Finset D) (b : B) (i : Ω) :
    (fun v => decoded p w A f S b v i) ∈ dictionary p w A f S := by
  classical
  exact mem_image.mpr ⟨⟨b, selected (A b) S i⟩, mem_univ _, rfl⟩

theorem abs_le_one_of_mem_dictionary (hp : ∀ b i, 0 ≤ p b i)
    (hw : ∀ b v d, 0 ≤ w b v d) (hf : ∀ b v d x, |f b v d x| ≤ 1)
    {S : Finset D} {a : V → ℝ} (ha : a ∈ dictionary p w A f S) (v : V) : |a v| ≤ 1 := by
  classical
  obtain ⟨r, _, rfl⟩ := mem_image.mp ha
  exact decodeRows_abs_le_one hp hw A hf S r.1 r.2 v

theorem dictionary_card_le {c : D → ℝ} {θ : ℝ} {S : Finset D}
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hcost : (∑ d ∈ S, c d) ≤ θ * ∑ d, c d) :
    ((dictionary p w A f S).card : ℝ) ≤ Fintype.card B * Real.exp (θ * ∑ d, c d) := by
  classical
  have h : (dictionary p w A f S).card ≤ Fintype.card (Record M S) := by
    unfold dictionary
    exact card_image_le.trans_eq card_univ
  exact (Nat.cast_le.mpr h).trans ((record_card_le M c S hcard).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) (Nat.cast_nonneg _)))

end Chowla.Entropy
end
end

-- Chowla.Entropy.Sparse
/-! # Geometric inputs to the contraction for divisor rows

The bound on the posterior comes from pairs with equal weight in each
slot. A different step has a large factor coprime to the original step,
so two distinct rows meet at most once.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Entropy

section Slots

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : ι → Type*} [∀ i, Fintype (R i)]

/-- Every positive summand has a distinct partner with equal weight. -/
theorem double_le_sum_of_partners {T : Type*} [Fintype T] {g : T → ℝ}
    (hg : ∀ r, 0 ≤ g r)
    (hpair : ∀ r, g r ≠ 0 → ∃ s, s ≠ r ∧ g s = g r) (r : T) :
    2 * g r ≤ ∑ s, g s := by
  classical
  by_cases hr : g r = 0
  · rw [hr, mul_zero]
    exact sum_nonneg fun s _ => hg s
  obtain ⟨s, hsr, hs⟩ := hpair r hr
  have h := sum_le_sum_of_subset_of_nonneg (f := g)
    (show ({s,r} : Finset T) ⊆ univ from subset_univ _) (fun j _ _ => hg j)
  simpa only [sum_pair hsr, hs, two_mul] using h

/-- A nonnegative product of paired slot weights has no posterior atom
larger than two to the negative number of slots. -/
theorem post_le_of_doubled_slots (w : (∀ i, R i) → ℝ)
    (a : ℝ) (g : ∀ i, R i → ℝ) (ha : 0 ≤ a)
    (hg : ∀ i r, 0 ≤ g i r)
    (hpair : ∀ i r, 2 * g i r ≤ ∑ s, g i s)
    (hw : ∀ d, w d = a * ∏ i, g i (d i)) (d : ∀ i, R i) :
    post w d ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  have hmass : rowMass w = a * ∏ i, ∑ r, g i r := by
    simp only [rowMass, hw, ← mul_sum, Fintype.prod_sum]
  have hd : 2 ^ Fintype.card ι * w d ≤ rowMass w := by
    rw [hw d, hmass, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ha
    have h := prod_le_prod₀ (s := univ)
      (f := fun i => 2 * g i (d i)) (g := fun i => ∑ r, g i r)
      (fun i _ => mul_nonneg (by norm_num) (hg _ _))
      (fun i _ => hpair i (d i))
    simpa only [prod_mul_distrib, prod_const, card_univ] using h
  have hm : 0 ≤ rowMass w := by
    rw [hmass]
    exact mul_nonneg ha (prod_nonneg fun i _ => sum_nonneg fun r _ => hg i r)
  unfold post
  rcases hm.eq_or_lt with h | h
  · rw [← h, div_zero]
    positivity
  rw [div_le_iff₀ h, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  rwa [mul_comm]

/-- In particular, equal-weight partners in each slot suffice. -/
theorem post_le_of_paired_slots (w : (∀ i, R i) → ℝ)
    (a : ℝ) (g : ∀ i, R i → ℝ) (ha : 0 ≤ a)
    (hg : ∀ i r, 0 ≤ g i r)
    (hpair : ∀ i r, g i r ≠ 0 → ∃ s, s ≠ r ∧ g i s = g i r)
    (hw : ∀ d, w d = a * ∏ i, g i (d i)) (d : ∀ i, R i) :
    post w d ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ :=
  post_le_of_doubled_slots w a g ha hg
    (fun i => double_le_sum_of_partners (hg i) (hpair i)) hw d

end Slots

/-- At each public label a pair of distinct rows can share at most one
position of positive weight. -/
def SingleIntersections {B V D : Type*} (w : B → V → D → ℝ) : Prop :=
  ∀ b d e, d ≠ e → ∀ v v', w b v d ≠ 0 → w b v e ≠ 0 →
    w b v' d ≠ 0 → w b v' e ≠ 0 → v = v'

variable {B V D : Type*} {N H : ℕ}

/-- Arithmetic sufficient condition for the incidence bound. We only need
the extra factor to be coprime to the first step and at least H. -/
theorem singleIntersections_of_steps {w : B → Fin N → D → ℝ}
    (step : D → ℕ) (start : B → D → ℕ)
    (hsize : ∀ d, N ≤ step d * H)
    (hsep : ∀ d e, d ≠ e → ∃ r, r ∣ step e ∧ (step d).Coprime r ∧ H ≤ r)
    (hhit : ∀ b v d, w b v d ≠ 0 → (v : ℕ) ≡ start b d [MOD step d]) :
    SingleIntersections w := by
  intro b d e hde v v' h₁ h₂ h₃ h₄
  obtain ⟨r, hr, hcop, hHr⟩ := hsep d e hde
  have hd : (v : ℕ) ≡ (v' : ℕ) [MOD step d] :=
    (hhit b v d h₁).trans (hhit b v' d h₃).symm
  have he : (v : ℕ) ≡ (v' : ℕ) [MOD step e] :=
    (hhit b v e h₂).trans (hhit b v' e h₄).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hd, he.of_dvd hr⟩
  have hlen : N ≤ step d * r := (hsize d).trans (Nat.mul_le_mul_left _ hHr)
  exact Fin.ext (hboth.eq_of_lt_of_lt (v.isLt.trans_le hlen) (v'.isLt.trans_le hlen))

theorem SingleIntersections.overlap_le [Fintype V] [Fintype D] {w : B → V → D → ℝ}
    (hs : SingleIntersections w) {κ : D → ℝ} {β : ℝ}
    (hκ : ∀ d, 0 ≤ κ d) (hcap : ∀ b v d, w b v d ≤ κ d)
    (hw : ∀ b v d, 0 ≤ w b v d) (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (b : B) (d e : D) (hde : d ≠ e) :
    (∑ v, w b v d * post (w b v) e) ≤ κ d * β := by
  classical
  by_cases h : ∃ v, w b v d ≠ 0 ∧ w b v e ≠ 0
  · obtain ⟨v, hd, he⟩ := h
    rw [sum_eq_single_of_mem v (mem_univ _)]
    · exact mul_le_mul (hcap b v d) (hβ b v e) (post_nonneg (hw b v) e) (hκ d)
    intro j _ hj
    by_cases hd' : w b j d = 0
    · rw [hd', zero_mul]
    have he' : w b j e = 0 := by
      by_contra he'
      exact hj (hs b d e hde j v hd' he' hd he)
    simp [post, he']
  · have hzero (v : V) : w b v d * post (w b v) e = 0 := by
      by_cases hd : w b v d = 0
      · rw [hd, zero_mul]
      have he : w b v e = 0 := by
        by_contra he
        exact h ⟨v, hd, he⟩
      simp [post, he]
    simp only [hzero, sum_const_zero]
    exact mul_nonneg (hκ d) hb

end Chowla.Entropy
end
end

-- Chowla.Entropy.Paired
/-! # Paired incidences in disjoint prime slots

The doubling bound only uses nonnegativity and symmetry. Thus it also
applies to arbitrary nonnegative exclusion factors in the bins.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Entropy

section OneSlot

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The extra mark from a second letter in the same bin, with exclusion
factors on all other letters. -/
def extraMark (K E : T → ℝ) (r : T) : ℝ :=
  ((Fintype.card T : ℝ) - 1)⁻¹ *
    ∑ s ∈ univ.erase r, K s * ∏ t ∈ (univ.erase r).erase s, E t

omit [DecidableEq T] in
private theorem coeff_nonneg (r : T) : 0 ≤ ((Fintype.card T : ℝ) - 1)⁻¹ := by
  have h : 1 ≤ Fintype.card T := Fintype.card_pos_iff.mpr ⟨r⟩
  exact inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast h))

theorem extraMark_nonneg {K E : T → ℝ} (hK : ∀ r, 0 ≤ K r) (hE : ∀ r, 0 ≤ E r)
    (r : T) : 0 ≤ extraMark K E r :=
  mul_nonneg (coeff_nonneg r) <| sum_nonneg fun s _ =>
    mul_nonneg (hK s) (prod_nonneg fun t _ => hE t)

/-- Each term with ordered pair (r,s) also occurs with the two letters
reversed. This bounds one letter by half of the mass of the whole bin. -/
theorem two_mul_mark_le_sum {K E : T → ℝ} (hK : ∀ r, 0 ≤ K r) (hE : ∀ r, 0 ≤ E r)
    (r : T) : 2 * (K r * extraMark K E r) ≤ ∑ s, K s * extraMark K E s := by
  let p (x y : T) := K x * (((Fintype.card T : ℝ) - 1)⁻¹ *
    (K y * ∏ t ∈ (univ.erase x).erase y, E t))
  have hs (x : T) : K x * extraMark K E x = ∑ y ∈ univ.erase x, p x y := by
    simp only [extraMark, p, mul_sum]
  have hsym (x y : T) : p x y = p y x := by
    unfold p
    rw [Finset.erase_right_comm]
    ring
  have hn (x y : T) : 0 ≤ p x y :=
    mul_nonneg (hK x) (mul_nonneg (coeff_nonneg x) (mul_nonneg (hK y)
      (prod_nonneg fun t _ => hE t)))
  rw [← sum_erase_add _ (fun s => K s * extraMark K E s) (mem_univ r), two_mul]
  refine add_le_add_left ?_ _
  rw [hs]
  refine sum_le_sum fun s hsr => ?_
  rw [hsym, hs]
  exact single_le_sum (fun y _ => hn s y)
    (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hsr).1, mem_univ _⟩)

end OneSlot

section ManySlots

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]

/-- Posterior bound for the actual product of a mark and its extra mark. -/
theorem paired_posterior [∀ i, DecidableEq (R i)] {K E : ∀ i, R i → ℝ}
    {w : (∀ i, R i) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hK : ∀ i r, 0 ≤ K i r) (hE : ∀ i r, 0 ≤ E i r)
    (hw : ∀ d, w d = a * ∏ i, (K i (d i) * extraMark (K i) (E i) (d i)))
    (d : ∀ i, R i) : post w d ≤ ((2 : ℝ)^Fintype.card ι)⁻¹ :=
  post_le_of_doubled_slots w a (fun i r => K i r * extraMark (K i) (E i) r) ha
    (fun i r => mul_nonneg (hK i r) (extraMark_nonneg (hK i) (hE i) r))
    (fun i => two_mul_mark_le_sum (hK i) (hE i)) hw d

omit [DecidableEq ι] [∀ i, Fintype (R i)] in
/-- Distinct tuples drawn from disjoint prime slots supply the large
coprime factor needed in the row intersection estimate. -/
theorem prime_slot_separation {H : ℕ} (r : ∀ i, R i → ℕ)
    (hp : ∀ i t, (r i t).Prime) (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsep : ∀ i j t u, r i t = r j u → i = j)
    (d e : ∀ i, R i) (hne : d ≠ e) :
    ∃ q, q ∣ (∏ i, r i (e i)) ∧ (∏ i, r i (d i)).Coprime q ∧ H ≤ q := by
  have hdiff : ∃ i, d i ≠ e i := by
    by_contra hn
    exact hne (funext fun i => by by_contra h; exact hn ⟨i,h⟩)
  obtain ⟨i, hi⟩ := hdiff
  refine ⟨r i (e i), dvd_prod_of_mem _ (mem_univ i), ?_, hH _ _⟩
  refine Nat.Coprime.prod_left fun j _ => (Nat.coprime_primes (hp j (d j)) (hp i (e i))).mpr ?_
  intro he
  have hij := hsep j i (d j) (e i) he
  subst j
  exact hi (hinj i he)

end ManySlots
end Chowla.Entropy
end
end

-- Chowla.Entropy.Residual
/-! # Root mean square bounds with an unresolved conditional variance -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Entropy

/-- The same nonnegative variance on both sides can only reduce a positive
difference of root mean square errors. -/
theorem sqrt_add_residual {a b r δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hδ : 0 ≤ δ) (h : √a ≤ √b + δ) : √(a + r) ≤ √(b + r) + δ := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt ha, add_sq, Real.sq_sqrt hb] at hs
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (add_nonneg hb hr)]
  have hsr := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := b) hr)
  linarith only [hs, mul_le_mul_of_nonneg_right hsr hδ]

variable {B D V Ω : Type*} [Fintype B] [Fintype D] [Fintype V] [Fintype Ω]

/-- If a target varies on the fibres of the message label, adding its
within-fibre variance preserves the estimate with coefficient one. -/
theorem transfer_residual_bound {p : B → Ω → ℝ} {w : B → V → D → ℝ}
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    {a : B → V → D → Ω → ℝ} {z : B → V → Ω → ℝ} {δ r : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (h : ∀ y, √(mse p w y z) ≤ √(rowMse p w y a) + δ) (y : B → V → Ω → ℝ) :
    √(mse p w y z + r) ≤ √(rowMse p w y a + r) + δ := by
  refine sqrt_add_residual ?_ ?_ hr hδ (h y)
  · exact sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hp b i) (rowMass_nonneg (hw b v))) (sq_nonneg _)
  · exact sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
      mul_nonneg (hp b i) (sum_nonneg fun d _ => mul_nonneg (hw b v d) (sq_nonneg _))

end Chowla.Entropy
end
end
