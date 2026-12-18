import Conjectures.PaperProblems.ImperfectGraphEnergyGap.Cover
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- IGGram -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}


/- The Gram certificates and the pivot are inspired by Kumar and Pragada
   (arXiv:2607.19817), Mojallal (arXiv:2608.04367), and J. J. Gebendorfer,
   Uniform energy–independence separation for imperfect graphs (2026).
   We use a minimum diagonal pivot and analyze just its one child. -/

def arc (G : SimpleGraph V) (i j : V) : ℝ := if G.Adj i j then 1 else 0

lemma arc_one {i j : V} (h : G.Adj i j) : arc G i j = 1 := by simp [arc,h]

lemma arc_zero {i j : V} (h : ¬ G.Adj i j) : arc G i j = 0 := by simp [arc,h]

lemma arc_comm (G : SimpleGraph V) (i j : V) : arc G i j = arc G j i := by
  simp only [arc, G.adj_comm (u := i)]

lemma arc_self (G : SimpleGraph V) (i : V) : arc G i i = 0 := by simp [arc]

lemma arc_sq (G : SimpleGraph V) (i j : V) : arc G i j ^ 2 = arc G i j := by
  by_cases h : G.Adj i j <;> simp [arc, h]

def amt (G : SimpleGraph V) (T : Finset V) (p : V → E) : ℝ :=
  (∑ i ∈ T, ‖p i‖ ^ 2) - T.card + alpha G T

structure Gram (G : SimpleGraph V) (T : Finset V) (p q : V → E) : Prop where
  eqn : ∀ ⦃i⦄, i ∈ T → ∀ ⦃j⦄, j ∈ T → ⟪p i, p j⟫ - ⟪q i, q j⟫ = arc G i j

lemma ilow (u v : E) : -(‖u‖ * ‖v‖) ≤ ⟪u,v⟫ :=
  (abs_le.mp (abs_real_inner_le_norm u v)).1

lemma isq (u v : E) : ⟪u,v⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) _

lemma imean (u v : E) : 2 * |⟪u,v⟫| ≤ ‖u‖^2 + ‖v‖^2 := by
  nlinarith [abs_real_inner_le_norm u v, sq_nonneg (‖u‖ - ‖v‖)]

lemma iapprox {u v w : E} {e : ℝ} (h : ‖u-v‖ ≤ e) (hw : ‖w‖ ≤ 2) :
    |⟪u,w⟫ - ⟪v,w⟫| ≤ 2*e := by
  rw [← inner_sub_left, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul h hw (norm_nonneg _) ((norm_nonneg _).trans h))

omit [InnerProductSpace ℝ E] in
lemma ibound {u : E} {r : ℝ} (hr : 0 ≤ r) (h : ‖u‖ ^ 2 ≤ r ^ 2) : ‖u‖ ≤ r :=
  (sq_le_sq₀ (norm_nonneg _) hr).mp h

namespace Gram

variable {p q : V → E} {i j : V}

lemma mono (g : Gram G T p q) {U : Finset V} (h : U ⊆ T) : Gram G U p q :=
  ⟨fun _ hi _ hj => g.eqn (h hi) (h hj)⟩

lemma diag (g : Gram G T p q) (hi : i ∈ T) : ‖q i‖ ^ 2 = ‖p i‖ ^ 2 := by
  have h := g.eqn hi hi
  rw [arc_self, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sub_eq_zero.mp h).symm

lemma norm (g : Gram G T p q) (hi : i ∈ T) : ‖q i‖ = ‖p i‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (g.diag hi)

lemma edge (g : Gram G T p q) (hi : i ∈ T) (hj : j ∈ T) (h : G.Adj i j) :
    ⟪p i, p j⟫ - ⟪q i, q j⟫ = 1 := (g.eqn hi hj).trans (arc_one h)

lemma miss (g : Gram G T p q) (hi : i ∈ T) (hj : j ∈ T) (h : ¬ G.Adj i j) :
    ⟪p i, p j⟫ = ⟪q i, q j⟫ := sub_eq_zero.mp ((g.eqn hi hj).trans (arc_zero h))

lemma dists (g : Gram G T p q) (hi : i ∈ T) (hj : j ∈ T) :
    ‖q i - q j‖^2 = ‖p i - p j‖^2 + 2 * arc G i j := by
  rw [norm_sub_sq_real, norm_sub_sq_real, g.diag hi, g.diag hj]
  linarith [g.eqn hi hj]

lemma nedge (g : Gram G T p q) (hi : i ∈ T) (hj : j ∈ T)
    (hd : ‖q i - q j‖ ≤ 1) : ¬ G.Adj i j := by
  intro h
  have a := g.dists hi hj
  rw [arc_one h] at a
  nlinarith [sq_nonneg ‖p i - p j‖, norm_nonneg (q i - q j)]

lemma dmiss (g : Gram G T p q) (hi : i ∈ T) (hj : j ∈ T) (h : ¬ G.Adj i j) :
    ‖q i - q j‖ = ‖p i - p j‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [g.dists hi hj, arc_zero h]
  ring

lemma twin (g : Gram G T p q) (hi : i ∈ T) (hj : j ∈ T)
    (h : ¬ G.Adj i j) (hd : ‖p i - p j‖ ≤ 1/8)
    {z : V} (hz : z ∈ T) (hb : ‖p z‖ ≤ 2) :
    G.Adj i z ↔ G.Adj j z := by
  have h1 := abs_le.mp (iapprox hd hb)
  have h2 := abs_le.mp (iapprox ((g.dmiss hi hj h).trans_le hd) ((g.norm hz).trans_le hb))
  constructor
  · intro h3
    by_contra h4
    linarith [g.edge hi hz h3, g.miss hj hz h4]
  · intro h3
    by_contra h4
    linarith [g.edge hj hz h3, g.miss hi hz h4]

end Gram

end IGE
end


/- IGFrame -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}


variable {p q : V → E}

def near (p : V → E) (i j : V) : Prop := ‖p i - p j‖ ≤ 1/10

structure Sharp (G : SimpleGraph V) (T : Finset V) (p q : V → E)
    : Prop extends Gram G T p q where
  bound : ∀ ⦃i⦄, i ∈ T → ‖p i‖ ≤ 2
  apart : ∀ ⦃i⦄, i ∈ T → ∀ ⦃j⦄, j ∈ T → ‖p i - p j‖ ≤ 1/4 → near p i j
  opp : ∀ ⦃i⦄, i ∈ T → ∀ ⦃j⦄, j ∈ T → G.Adj i j → ¬ near p i j → ‖q i + q j‖ ≤ 1/10

omit [InnerProductSpace ℝ E] in
lemma near.symm {i j : V} (h : near p i j) : near p j i := by
  unfold near at *
  rwa [norm_sub_rev]

namespace Sharp

variable {i j k : V}

lemma trans (h : Sharp G T p q) (hi : i ∈ T) (_hj : j ∈ T) (hk : k ∈ T)
    (a : near p i j) (b : near p j k) : near p i k := by
  apply h.apart hi hk
  unfold near at *
  linarith [norm_sub_le_norm_sub_add_norm_sub (p i) (p j) (p k)]

lemma twins (h : Sharp G T p q) (hi : i ∈ T) (hj : j ∈ T)
    (a : near p i j) (b : ¬ G.Adj i j) (hk : k ∈ T) : G.Adj i k ↔ G.Adj j k :=
  h.twin hi hj b (a.trans (by norm_num)) hk (h.bound hk)

def same (G : SimpleGraph V) (p : V → E) (i j : V) : Prop :=
  (near p i j ∧ ¬ G.Adj i j) ∨ (¬ near p i j ∧ G.Adj i j)

lemma same_qq (h : Sharp G T p q) (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
    (a : ¬ near p i j) (b : G.Adj i j) (c : ¬ near p j k) (d : G.Adj j k) :
    near p i k ∧ ¬ G.Adj i k := by
  have h1 := h.opp hi hj b a
  have h2 := h.opp hj hk d c
  rw [add_comm] at h2
  have h3 : ‖q i - q k‖ ≤ 1/4 := by
    rw [← add_sub_add_right_eq_sub (q i) (q k) (q j)]
    linarith [norm_sub_le (q i + q j) (q k + q j)]
  have h4 := h.nedge hi hk (h3.trans (by norm_num))
  exact ⟨h.apart hi hk ((h.dmiss hi hk h4).symm.trans_le h3), h4⟩

def frame (h : Sharp G T p q) : Frame G T where
  row := near p
  col := same G p
  row_refl := fun _ _ => by simp [near]
  row_symm := fun _ _ _ _ a => a.symm
  row_trans := fun _ hi _ hj _ hk => h.trans hi hj hk
  col_refl := fun _ _ => Or.inl ⟨by simp [near], by simp⟩
  col_symm := by
    rintro i _ j _ (⟨a, b⟩|⟨a, b⟩)
    · exact Or.inl ⟨a.symm, fun e => b e.symm⟩
    · exact Or.inr ⟨fun e => a e.symm, b.symm⟩
  col_trans := by
    rintro i hi j hj k hk (⟨a, b⟩|⟨a, b⟩) (⟨c, d⟩|⟨c, d⟩)
    · exact Or.inl ⟨h.trans hi hj hk a c, fun e => d ((h.twins hi hj a b hk).mp e)⟩
    · exact Or.inr ⟨fun e => c (h.trans hj hi hk a.symm e), (h.twins hi hj a b hk).mpr d⟩
    · exact Or.inr ⟨fun e => a (h.trans hi hk hj e c.symm),
        ((h.twins hj hk c d hi).mp b.symm).symm⟩
    · exact Or.inl (h.same_qq hi hj hk a b c d)
  adj := by
    intro i _ j _
    unfold same
    tauto
  two := by
    rintro i hi j hj k hk (⟨a, b⟩|⟨a, b⟩) (⟨c, d⟩|⟨c, d⟩)
    · exact Or.inl a
    · exact Or.inl a
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr (h.same_qq hi hj hk a b c d).1)

end Sharp

end IGE
end


/- IGCenter -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}


def avV (p : V → E) (C : Finset V) : E :=
  (C.card : ℝ)⁻¹ • ∑ i ∈ C, p i

def width (C : Finset V) : ℝ := (C.card : ℝ)⁻¹

def clique (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i = j ∨ G.Adj i j

def extra (p : V → E) (C : Finset V) : ℝ :=
  (∑ i ∈ C, ‖p i‖^2) - ((C.card : ℝ) - 1)

variable {p q : V → E} {C D : Finset V}

lemma avV_sum (p : V → E) (C : Finset V) (u : E) :
    ⟪u,avV p C⟫ = (C.card:ℝ)⁻¹ * ∑ i ∈ C, ⟪u,p i⟫ := by
  rw [avV, real_inner_smul_right, inner_sum]

lemma avV_const (hC : C.Nonempty) (z : ℝ) :
    (C.card:ℝ)⁻¹ * (∑ _i ∈ C, z) = z := by
  have hc : (C.card:ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc]

lemma avV_le (hC : C.Nonempty) (f : V → ℝ) (z : ℝ) (h : ∀ i ∈ C, f i ≤ z) :
    (C.card:ℝ)⁻¹ * (∑ i ∈ C, f i) ≤ z := by
  calc
    _ ≤ (C.card:ℝ)⁻¹ * (∑ _i ∈ C, z) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
    _ = z := avV_const hC _

lemma avV_err (hC : C.Nonempty) (f : V → ℝ) {z e : ℝ} (h : ∀ i ∈ C, |f i - z| ≤ e) :
    |(C.card:ℝ)⁻¹ * (∑ i ∈ C, f i) - z| ≤ e := by
  rw [← avV_const hC z, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (C.card:ℝ)⁻¹)]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
  exact avV_le hC _ _ h

lemma avV_clique (g : Gram G T p q) (hT : C ⊆ T) (hC : C.Nonempty) (hc : clique G C) :
    ‖avV p C‖^2 - ‖avV q C‖^2 = 1 - width C := by
  have h1 (i : V) (hi : i ∈ C) :
      ⟪avV p C,p i⟫ - ⟪avV q C,q i⟫ = 1 - width C := by
    rw [real_inner_comm, real_inner_comm (q i), avV_sum, avV_sum, ← mul_sub, ← sum_sub_distrib]
    have hrow : (∑ j ∈ C, (⟪p i,p j⟫ - ⟪q i,q j⟫)) = (C.card:ℝ)-1 := by
      calc
        _ = ∑ j ∈ C, ((1:ℝ) - if i = j then 1 else 0) := by
          refine sum_congr rfl fun j hj => ?_
          rw [g.eqn (hT hi) (hT hj)]
          by_cases he : i = j
          · subst j
            simp [arc_self]
          · simp [he, arc_one ((hc i hi j hj).resolve_left he)]
        _ = _ := by simp [sum_sub_distrib, hi]
    have hn : (C.card:ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
    rw [hrow, mul_sub, inv_mul_cancel₀ hn, mul_one, width]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, avV_sum, avV_sum,
    ← mul_sub, ← sum_sub_distrib, sum_congr rfl h1, avV_const hC]

lemma extra_eq (g : Gram G T p q) (hT : C ⊆ T) (hC : C.Nonempty) (hc : clique G C) :
    extra p C = (∑ i ∈ C, ‖p i - avV p C‖^2) + C.card*‖avV q C‖^2 := by
  have hn : (C.card:ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have h1 : (∑ i ∈ C, ⟪p i,avV p C⟫) = C.card*‖avV p C‖^2 := by
    have ht : (C.card:ℝ) • avV p C = ∑ i ∈ C, p i := by
      rw [avV, smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [← sum_inner, ← ht, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp_rw [norm_sub_sq_real]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, sum_const, nsmul_eq_mul]
  have hm := congrArg (fun r : ℝ => C.card * r) (avV_clique g hT hC hc)
  dsimp only [width] at hm
  rw [mul_sub, mul_sub, mul_inv_cancel₀ hn] at hm
  unfold extra
  linarith

lemma extra_nn (g : Gram G T p q) (hT : C ⊆ T) (hC : C.Nonempty) (hc : clique G C) :
    0 ≤ extra p C := by
  rw [extra_eq g hT hC hc]
  positivity

lemma extra_point (g : Gram G T p q) (hT : C ⊆ T) (hC : C.Nonempty) (hc : clique G C)
    {i : V} (hi : i ∈ C) : ‖p i - avV p C‖^2 + ‖avV q C‖^2 ≤ extra p C := by
  rw [extra_eq g hT hC hc]
  refine add_le_add (single_le_sum (f := fun j => ‖p j - avV p C‖^2)
    (fun _ _ => sq_nonneg _) hi) ?_
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hC.card_pos)

end IGE
end


/- IGCell -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}


structure Cell (G : SimpleGraph V) (T : Finset V) (p : V → E) (C : Finset V) : Prop where
  sub : C ⊆ T
  ne : C.Nonempty
  cl : clique G C
  sm : extra p C ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

variable {p q : V → E} {C D : Finset V} {x y : V}

lemma makeCell (g : Gram G T p q) (hc : cover G T) (hd : amt G T p ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (x : V) (hx : x ∈ T) : ∃ C, Cell G T p C ∧ x ∈ C := by
  obtain ⟨f,hf,hf'⟩ := hc
  let c := fun j => T.filter (fun i => f i = j)
  have hcl (j : ℕ) : clique G (c j) := by
    intro i hi k hk
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨d,e⟩ := mem_filter.mp hk
    exact hf' i a k d (b.trans e.symm)
  have hnn (j : ℕ) : 0 ≤ extra p (c j) := by
    rcases (c j).eq_empty_or_nonempty with h|h
    · simp [h, extra]
    · exact extra_nn g (filter_subset _ _) h (hcl j)
  have hsum (a : V → ℝ) : ∑ j ∈ range (alpha G T), ∑ i ∈ c j, a i = ∑ i ∈ T, a i := by
    dsimp [c]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp [hf i hi]
  refine ⟨c (f x), ⟨filter_subset _ _, ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩,hcl _,?_⟩,
    mem_filter.mpr ⟨hx, rfl⟩⟩
  apply le_trans (single_le_sum (f := fun j => extra p (c j)) (fun j _ => hnn j)
    (mem_range.mpr (hf x hx)))
  have h1 := hsum (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  unfold extra
  rw [sum_sub_distrib, sum_sub_distrib, hsum, h1, sum_const, card_range, nsmul_eq_mul]
  unfold amt at hd
  linarith

lemma width_pos (h : C.Nonempty) : 0 < width C := by
  have : (0:ℝ) < C.card := by exact_mod_cast h.card_pos
  exact inv_pos.mpr this

lemma width_le {n : ℕ} (hn : 0 < n) (h : n ≤ C.card) : width C ≤ (n:ℝ)⁻¹ :=
  inv_anti₀ (by exact_mod_cast hn) (by exact_mod_cast h)

lemma width_ge {n : ℕ} (hC : C.Nonempty) (h : C.card ≤ n) : (n:ℝ)⁻¹ ≤ width C :=
  inv_anti₀ (by exact_mod_cast hC.card_pos) (by exact_mod_cast h)

lemma width_gap (hC : C.Nonempty) (h : C.card < D.card) (hk : C.card ≤ 10000000000000000000000000000000000000000) :
    width D + (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000) ≤ width C := by
  have h1 := width_le (by omega : 0 < C.card+1) h
  have ha : (0:ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hb : (C.card:ℝ) ≤ 10000000000000000000000000000000000000000 := by exact_mod_cast hk
  push_cast at h1
  refine le_trans (add_le_add_left h1 _) ?_
  unfold width
  have h2 : (0:ℝ) < C.card+1 := by positivity
  field_simp
  nlinarith [mul_self_le_mul_self (le_of_lt ha) hb]

namespace Cell

lemma small (h : Cell G T p C) (g : Gram G T p q) (hx : x ∈ C) :
    ‖p x - avV p C‖ ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ∧ ‖avV q C‖ ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have h1 := (extra_point g h.sub h.ne h.cl hx).trans h.sm
  constructor <;> apply ibound (by norm_num) <;>
    linarith [sq_nonneg ‖avV q C‖, sq_nonneg ‖p x - avV p C‖]

lemma pbound (h : Cell G T p C) (g : Gram G T p q) (hx : x ∈ C) : ‖p x‖ ≤ 2 := by
  obtain ⟨h1,h2⟩ := h.small g hx
  have h3 := avV_clique g h.sub h.ne h.cl
  have h4 : ‖avV p C‖ ≤ 3/2 := by
    apply ibound (by norm_num)
    nlinarith [norm_nonneg (avV q C), width_pos h.ne]
  linarith [norm_le_norm_sub_add (p x) (avV p C)]

lemma sameP (h : Cell G T p C) (g : Gram G T p q) (hx : x ∈ C) (hy : y ∈ C) :
    ‖p x - p y‖ ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have h1 := (h.small g hx).1
  have h2 := (h.small g hy).1
  rw [norm_sub_rev] at h2
  linarith [norm_sub_le_norm_sub_add_norm_sub (p x) (avV p C) (p y)]

lemma pv (h : Cell G T p C) (g : Gram G T p q) (hx : x ∈ C) (hy : y ∈ C) :
    |⟪p x,p y⟫ - (1 - width C)| ≤ (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  obtain ⟨h1,h2⟩ := h.small g hx
  have h3 := avV_clique g h.sub h.ne h.cl
  have h4 : ‖avV p C‖ ≤ 2 := by
    apply ibound (by norm_num)
    nlinarith [norm_nonneg (avV q C), width_pos h.ne]
  have ha := abs_le.mp (iapprox h1 (h.pbound g hy))
  have hb := abs_le.mp (iapprox (h.small g hy).1 h4)
  rw [real_inner_comm (avV p C) (p y), real_inner_self_eq_norm_sq] at hb
  have hh : ‖avV q C‖^2 ≤ ((1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) h2 _
  rw [abs_le]
  constructor <;> linarith [sq_nonneg ‖avV q C‖]

lemma size (h : Cell G T p C) (g : Gram G T p q) (hx : x ∈ C) :
    |‖p x‖^2 - (1 - width C)| ≤ (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  simpa only [real_inner_self_eq_norm_sq] using h.pv g hx hx

lemma ratio (h : Cell G T p C) (g : Gram G T p q) (hx : x ∈ C) (hy : y ∈ T)
    (hby : ‖p y‖ ≤ 2) :
    |⟪p y,p x⟫ - (C.card:ℝ)⁻¹ * (∑ z ∈ C, arc G y z)| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have h1 := iapprox (h.small g hx).1 hby
  have h2 := abs_real_inner_le_norm (avV q C) (q y)
  have h3 := mul_le_mul (h.small g hx).2 ((g.norm hy).trans_le hby)
    (norm_nonneg _) (by norm_num)
  have he : (∑ z ∈ C, arc G y z) = ∑ z ∈ C, (⟪p y,p z⟫ - ⟪q y,q z⟫) :=
    sum_congr rfl fun z hz => (g.eqn hy (h.sub hz)).symm
  rw [he, sum_sub_distrib, mul_sub, ← avV_sum, ← avV_sum, real_inner_comm (p x),
    real_inner_comm (avV p C), real_inner_comm (avV q C)]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end Cell

end IGE
end


/- IGSlope -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}


variable {p q : V → E} {C D : Finset V} {x y : V}

lemma clique.mono (h : clique G C) (a : D ⊆ C) : clique G D :=
  fun i hi j hj => h i (a hi) j (a hj)

lemma avV_sq (p : V → E) (hD : D.Nonempty) {a b : ℝ}
    (h : ∀ i ∈ D, ∀ j ∈ D, |⟪p i,p j⟫ - a| ≤ b) :
    |‖avV p D‖^2 - a| ≤ b := by
  rw [← real_inner_self_eq_norm_sq, avV_sum]
  refine avV_err hD _ fun i hi => ?_
  rw [real_inner_comm, avV_sum]
  exact avV_err hD _ (h i hi)

lemma Cell.contact (h : Cell G T p C) (g : Gram G T p q)
    (hx : x ∈ C) (hy : y ∈ T) (hb : ‖p y‖ ≤ 2)
    (hs : D ⊆ C) (hne : D.Nonempty) {a : ℝ} (ha : ∀ z ∈ D, arc G y z = a) :
    (⟪p y,p x⟫ - a)^2 ≤ ‖p y‖^2 * (width D - width C) + (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have hp := avV_sq p hne (fun i hi j hj => h.pv g (hs hi) (hs hj))
  have hn := avV_clique g (hs.trans h.sub) hne (h.cl.mono hs)
  have ht : |⟪q y,avV q D⟫ - (⟪p y,p x⟫ - a)| ≤ (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    rw [avV_sum]
    refine avV_err hne _ fun i hi => ?_
    have h1 := g.eqn hy (h.sub (hs hi))
    rw [ha i hi] at h1
    have h2 := iapprox (h.sameP g (hs hi) hx) hb
    rw [real_inner_comm (p y) (p i), real_inner_comm (p y) (p x), abs_le] at h2
    rw [abs_le]
    constructor <;> linarith
  have h1 := isq (q y) (avV q D)
  rw [g.diag hy] at h1
  have h2 : ‖avV q D‖^2 ≤ width D - width C + (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by linarith [(abs_le.mp hp).2]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖p y‖)
  have hw : width D ≤ 1 := by
    simpa using width_le (by decide : 0 < 1) hne.card_pos
  have h4 : ‖p y‖^2 ≤ 4 := by nlinarith [norm_nonneg (p y)]
  have h5 : ‖avV q D‖^2 ≤ 2 := by linarith [width_pos h.ne]
  have h6 : |⟪q y,avV q D⟫| ≤ 3 := by
    nlinarith [mul_le_mul h4 h5 (sq_nonneg _) (by norm_num), sq_abs ⟪q y,avV q D⟫]
  let r := ⟪q y,avV q D⟫
  let t := ⟪p y,p x⟫ - a
  have h7 : |r+t| ≤ 7 := by
    have h8 := abs_le.mp ht
    have h9 := abs_le.mp h6
    dsimp [r,t]
    rw [abs_le]
    constructor <;> linarith
  have h10 := abs_le.mp (show |(r-t)*(r+t)| ≤ (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) * 7 by
    rw [abs_mul]
    exact mul_le_mul ht h7 (abs_nonneg _) (by norm_num))
  dsimp [r,t] at h10
  linarith

def hit (G : SimpleGraph V) (C : Finset V) (y : V) := C.filter (G.Adj y)
def skip (G : SimpleGraph V) (C : Finset V) (y : V) := C.filter (fun x => ¬ G.Adj y x)

lemma arc_sum (G : SimpleGraph V) (C : Finset V) (y : V) :
    (∑ x ∈ C, arc G y x) = ((hit G C y).card:ℝ) := by
  simp [arc, hit, sum_boole]

lemma hit_skip (G : SimpleGraph V) (C : Finset V) (y : V) :
    (hit G C y).card + (skip G C y).card = C.card :=
  card_filter_add_card_filter_not _

lemma Cell.hitbound (h : Cell G T p C) (g : Gram G T p q) (hx : x ∈ C)
    (hy : y ∈ T) (hb : ‖p y‖ ≤ 2) :
    |(1 - ⟪p y,p x⟫) - (1 - width C * (hit G C y).card)| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have ht := h.ratio g hx hy hb
  rw [arc_sum] at ht
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact ht

lemma Cell.skipbound (h : Cell G T p C) (g : Gram G T p q) (hx : x ∈ C)
    (hy : y ∈ T) (hb : ‖p y‖ ≤ 2) :
    |⟪p y,p x⟫ - (1 - width C * (skip G C y).card)| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have ht := h.ratio g hx hy hb
  rw [arc_sum] at ht
  have hc : (C.card:ℝ) ≠ 0 := by exact_mod_cast h.ne.card_pos.ne'
  have hh : ((hit G C y).card:ℝ) + (skip G C y).card = C.card := by
    exact_mod_cast hit_skip G C y
  have he := congrArg (fun z => (C.card:ℝ)⁻¹*z) hh
  rw [mul_add, inv_mul_cancel₀ hc] at he
  unfold width
  rw [← eq_sub_of_add_eq he]
  exact ht

end IGE
end


/- IGMinor -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}


lemma minor_one {k : ℕ} {w m z : ℝ} (h0 : 0 < k) (hp : 0 < w)
    (hm : 0 ≤ m) (hm' : m ≤ 1-w + (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (hs : 1/2 ≤ z) (ht : |z - (1-w*(k:ℝ))| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (ha : z^2 ≤ m * ((k:ℝ)⁻¹-w) + (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) : k = 1 ∧ 1-w ≤ m + (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have he := abs_le.mp ht
  have hu : z ≤ 2 := by linarith [show 0 ≤ w*(k:ℝ) by positivity]
  have hm2 : m ≤ 2 := by linarith
  have hk : 0 < (k:ℝ) := by exact_mod_cast h0
  have hlow : (k:ℝ)⁻¹-w ≥ 0 := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm h.le]
  have hmul (n : ℕ) (hn : n ≤ k) :
      (n:ℝ) * z ≤ m + (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    have hh : (n:ℝ)*((k:ℝ)⁻¹-w) ≤ z + (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
      refine le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ k) hlow) ?_
      rw [mul_sub, mul_inv_cancel₀ hk.ne']
      linarith
    have h1 := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)
    have h2 := mul_le_mul_of_nonneg_left hh hm
    by_cases h3 : n ≤ 3
    · have h4 : (n:ℝ) ≤ 3 := by exact_mod_cast h3
      by_contra! hc
      have h5 := mul_le_mul_of_nonneg_right hc.le (by linarith : 0 ≤ z)
      linarith
    · have h4 : 3 ≤ (n:ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      have hv : 3 * ((k:ℝ)⁻¹-w) ≤ z + (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) :=
        le_trans (mul_le_mul_of_nonneg_right h4 hlow) hh
      have ht1 := mul_le_mul_of_nonneg_left hv hm
      nlinarith [mul_le_mul_of_nonneg_right hm' (by linarith : 0 ≤ z + (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))]
  have h3 := hmul 1 h0
  norm_num at h3
  have hk2 : k ≤ 2 := by
    by_contra! h
    have h4 := hmul 3 h
    norm_num at h4
    linarith
  have hk1 : k = 1 := by
    by_contra h
    have heq : k = 2 := by omega
    have h4 := hmul 2 (le_of_eq heq.symm)
    norm_num [heq] at h4 he
    linarith
  refine ⟨hk1,?_⟩
  simp only [hk1,Nat.cast_one] at he
  linarith

variable {p q : V → E} {C D : Finset V} {x y : V}

lemma Cell.split (h : Cell G T p C) (g : Gram G T p q) (hx : x ∈ C)
    (hy : y ∈ T) (hb : ‖p y‖ ≤ 2) (hm : ‖p y‖^2 ≤ 1-width C + (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) :
    (hit G C y = ∅ ∧ |⟪p y,p x⟫| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) ∨
    (1-width C ≤ ‖p y‖^2 + (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ∧
      (((hit G C y).card = 1 ∧ |⟪p y,p x⟫ - width C| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) ∨
       ((skip G C y).card ≤ 1 ∧ |⟪p y,p x⟫ - (1-width C)| ≤ (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) := by
  rcases (hit G C y).eq_empty_or_nonempty with he|he
  · left
    refine ⟨he,?_⟩
    have ht := h.ratio g hx hy hb
    simpa [arc_sum, he] using ht
  right
  rcases le_total ⟪p y,p x⟫ (1/2) with hp|hp
  · have ha := h.contact g hx hy hb (show hit G C y ⊆ C from filter_subset _ _) he
      (fun _ hz => arc_one (mem_filter.mp hz).2)
    rw [← neg_sub, neg_sq] at ha
    obtain ⟨a,b⟩ := minor_one he.card_pos (width_pos h.ne) (sq_nonneg _) hm
      (show 1/2 ≤ 1-⟪p y,p x⟫ by linarith) (h.hitbound g hx hy hb) ha
    have ht := h.ratio g hx hy hb
    rw [arc_sum,a,Nat.cast_one,mul_one] at ht
    exact ⟨b,Or.inl ⟨a,ht⟩⟩
  · have hb' := h.skipbound g hx hy hb
    rcases (skip G C y).eq_empty_or_nonempty with hn|hne
    · rw [hn,card_empty,Nat.cast_zero,mul_zero] at hb'
      have hu := (abs_le.mp (h.size g hx)).2
      have hq := imean (p y) (p x)
      have h2 := (le_abs_self ⟪p y,p x⟫)
      have hw := width_pos h.ne
      have hg := abs_le.mp hb'
      refine ⟨by linarith,Or.inr ⟨by simp [hn],?_⟩⟩
      rw [abs_le]
      constructor <;> linarith
    have ha := h.contact g hx hy hb (show skip G C y ⊆ C from filter_subset _ _) hne
      (fun _ hz => arc_zero (mem_filter.mp hz).2)
    rw [sub_zero] at ha
    obtain ⟨a,b⟩ := minor_one hne.card_pos (width_pos h.ne) (sq_nonneg _) hm hp hb' ha
    rw [a,Nat.cast_one,mul_one] at hb'
    exact ⟨b,Or.inr ⟨a.le,hb'.trans (by norm_num)⟩⟩

end IGE
end


/- IGContact -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}


variable {p q : V → E} {C D : Finset V} {x y z : V}

lemma width_antitone (hC : C.Nonempty) (h : C.card ≤ D.card) : width D ≤ width C :=
  width_le hC.card_pos h

lemma Cell.blocks (h : Cell G T p C) (h' : Cell G T p D) (g : Gram G T p q)
    (hh : C.card ≤ D.card) (hx : x ∈ C) (hy : y ∈ D) :
    (hit G D x = ∅ ∧ |⟪p x,p y⟫| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) ∨
    (1-width D ≤ ‖p x‖^2 + (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ∧
      (((hit G D x).card = 1 ∧ |⟪p x,p y⟫ - width D| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) ∨
       ((skip G D x).card ≤ 1 ∧ |⟪p x,p y⟫ - (1-width D)| ≤ (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) :=
  h'.split g hy (h.sub hx) (h.pbound g hx)
    (by linarith [(abs_le.mp (h.size g hx)).2, width_antitone h.ne hh])

lemma hit_nonempty (hy : y ∈ D) (he : G.Adj x y) : (hit G D x).Nonempty :=
  ⟨y, mem_filter.mpr ⟨hy,he⟩⟩

lemma Cell.no_larger (h : Cell G T p C) (h' : Cell G T p D) (g : Gram G T p q)
    (hk : C.card ≤ 10^40) (hx : x ∈ C) (hy : y ∈ D) (he : G.Adj x y) :
    D.card ≤ C.card := by
  by_contra! hlt
  rcases h.blocks h' g hlt.le hx hy with hh|hh
  · exact (hit_nonempty hy he).ne_empty hh.1
  · linarith [(abs_le.mp (h.size g hx)).2, hh.1, width_gap h.ne hlt hk]

theorem Cell.contact_size (h : Cell G T p C) (h' : Cell G T p D) (g : Gram G T p q)
    (hk : C.card ≤ 10^40) (hx : x ∈ C) (hy : y ∈ D) (he : G.Adj x y) :
    C.card = D.card := by
  have hd := h.no_larger h' g hk hx hy he
  exact le_antisymm (h'.no_larger h g (hd.trans hk) hy hx he.symm) hd

lemma Cell.sides (h : Cell G T p C) (h' : Cell G T p D) (g : Gram G T p q)
    (hk : C.card ≤ 10^40) (hx : x ∈ C) (hy : y ∈ D) (he : G.Adj x y) :
    (1/100000000000000000000000000000000000000000) ≤ ⟪p x,p y⟫ ∧ ⟪p x,p y⟫ ≤ 1-(1/100000000000000000000000000000000000000000) := by
  have heq := h.contact_size h' g hk hx hy he
  have hw := width_ge h'.ne (heq ▸ hk : D.card ≤ 10^40)
  norm_num at hw
  have hr := h'.ratio g hy (h.sub hx) (h.pbound g hx)
  rw [arc_sum] at hr
  have hm := le_mul_of_one_le_right (width_pos h'.ne).le
    (show (1:ℝ) ≤ (hit G D x).card by exact_mod_cast (hit_nonempty hy he).card_pos)
  have hu := imean (p x) (p y)
  have hv := (abs_le.mp (h.size g hx)).2
  have hq := (abs_le.mp (h'.size g hy)).2
  rw [show width C = width D from by simp [width,heq]] at hv
  change |⟪p x,p y⟫ - width D * _| ≤ _ at hr
  unfold width at hm hr hv hq hw
  constructor <;> linarith [(abs_le.mp hr).1, le_abs_self ⟪p x,p y⟫]

theorem Cell.contacts (h : Cell G T p C) (h' : Cell G T p D) (g : Gram G T p q)
    (hk : C.card ≤ 10^40) (hx : x ∈ C) (hy : y ∈ D) (he : G.Adj x y) (hz : z ∈ D) :
    (∑ i ∈ C, arc G z i) = 1 ∨ (∑ i ∈ C, arc G z i) = (C.card:ℝ)-1 := by
  have heq := h.contact_size h' g hk hx hy he
  have h1 := h.sides h' g hk hx hy he
  have h2 := abs_le.mp (iapprox (h'.sameP g hz hy) (h.pbound g hx))
  rw [real_inner_comm (p x) (p y)] at h2
  rw [arc_sum]
  rcases h'.blocks h g heq.ge hz hx with hh|⟨_,⟨hu,_⟩|⟨hu,_⟩⟩
  · linarith [(abs_le.mp hh.2).2]
  · exact Or.inl (by exact_mod_cast hu)
  · right
    have hc := hit_skip G C z
    have hk' : (skip G C z).card = 1 := by
      by_contra hn
      have h0 : (skip G C z).card = 0 := by omega
      have hh := h.skipbound g hx (h'.sub hz) (h'.pbound g hz)
      rw [h0,Nat.cast_zero,mul_zero] at hh
      linarith [(abs_le.mp hh).1]
    rw [hk'] at hc
    exact eq_sub_of_add_eq (by exact_mod_cast hc)

end IGE
end


/- IGLink -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE
namespace Pack

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T S C D B : Finset V} {p q : V → E} {x y z : V}

def Link (G : SimpleGraph V) (C D : Finset V) : Prop :=
  ∃ x ∈ C, ∃ y ∈ D, G.Adj x y

lemma Link.symm (h : Link G C D) : Link G D C := by
  obtain ⟨x,hx,y,hy,h⟩ := h
  exact ⟨y,hy,x,hx,h.symm⟩

lemma Link.size (h : Link G C D) (g : Gram G T p q) (hc : Cell G T p C)
    (hd : Cell G T p D) (hk : C.card ≤ 10000000000000000000000000000000000000000) : C.card = D.card := by
  obtain ⟨_,hx,_,hy,he⟩ := h
  exact hc.contact_size hd g hk hx hy he

lemma orthog (g : Gram G T p q) (hc : Cell G T p C) (hd : Cell G T p D)
    (hn : ¬ Link G C D) (hx : x ∈ C) (hy : y ∈ D) :
    |⟪p x,p y⟫| ≤ 1 / (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) ∧ |⟪q x,q y⟫| ≤ 1 / (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := by
  have h0 : (∑ i ∈ C, arc G y i) = 0 :=
    sum_eq_zero fun i hi => arc_zero (fun he => hn ⟨i,hi,y,hy,he.symm⟩)
  have h := hc.ratio g hx (hd.sub hy) (hd.pbound g hy)
  rw [h0, mul_zero, sub_zero, real_inner_comm] at h
  rw [← g.miss (hc.sub hx) (hd.sub hy) (fun he => hn ⟨x,hx,y,hy,he⟩)]
  exact ⟨h.trans (by norm_num), h.trans (by norm_num)⟩

def aligns (u v : E) : Prop := ‖u-v‖ ≤ 1/100 ∨ ‖u+v‖ ≤ 1/100

omit [InnerProductSpace ℝ E] in
private lemma chain {u v w : E} (h : aligns u v) (h' : aligns v w) :
    ‖u-w‖ ≤ 1/50 ∨ ‖u+w‖ ≤ 1/50 := by
  rcases h with h|h <;> rcases h' with h'|h'
  · left
    linarith [norm_sub_le_norm_sub_add_norm_sub u v w]
  · right
    have := norm_sub_le_norm_sub_add_norm_sub u v (-w)
    rw [sub_neg_eq_add, sub_neg_eq_add] at this
    linarith
  · right
    have := norm_sub_le_norm_sub_add_norm_sub u (-v) (-w)
    rw [sub_neg_eq_add, sub_neg_eq_add, neg_sub_neg, norm_sub_rev w v] at this
    linarith
  · left
    have := norm_sub_le_norm_sub_add_norm_sub u (-v) w
    rw [sub_neg_eq_add, norm_sub_rev (-v) w, sub_neg_eq_add, add_comm w v] at this
    linarith

lemma Link.align (h : Link G C D) (g : Gram G T p q) (hc : Cell G T p C)
    (hd : Cell G T p D) (hk : C.card ≤ 10000000000000000000000000000000000000000) (hz : z ∈ D) :
    ∃ i ∈ C, aligns (q z) (q i) := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  have hs := hc.contact_size hd g hk hx hy he
  have hw : width D = width C := by rw [width,width,hs]
  have hz' := abs_le.mp (hd.size g hz)
  rw [hw] at hz'
  rcases hc.contacts hd g hk hx hy he hz with hdg|hdg
  · have hex : ∃ i ∈ C, G.Adj z i := by
      by_contra! hn
      have h0 : (∑ i ∈ C, arc G z i) = 0 := sum_eq_zero fun i hi => arc_zero (hn i hi)
      linarith
    obtain ⟨i,hi,ha⟩ := hex
    have h1 := abs_le.mp (hc.ratio g hi (hd.sub hz) (hd.pbound g hz))
    have h2 := abs_le.mp (hc.size g hi)
    rw [hdg,mul_one] at h1
    refine ⟨i,hi,Or.inr (ibound (by norm_num) ?_)⟩
    rw [norm_add_sq_real,g.diag (hd.sub hz),g.diag (hc.sub hi)]
    unfold width at *
    linarith [g.edge (hd.sub hz) (hc.sub hi) ha]
  · have hex : ∃ i ∈ C, ¬ G.Adj z i := by
      by_contra! hn
      have h0 : (∑ i ∈ C, arc G z i) = (C.card:ℝ) := by
        rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => arc_one (hn i hi))]
        simp
      linarith
    obtain ⟨i,hi,ha⟩ := hex
    have h1 := abs_le.mp (hc.ratio g hi (hd.sub hz) (hd.pbound g hz))
    have h2 := abs_le.mp (hc.size g hi)
    have hp : 0 < (C.card : ℝ) := by exact_mod_cast hc.ne.card_pos
    rw [hdg,mul_sub,inv_mul_cancel₀ hp.ne',mul_one] at h1
    refine ⟨i,hi,Or.inl (ibound (by norm_num) ?_)⟩
    rw [g.dmiss (hd.sub hz) (hc.sub hi) ha,norm_sub_sq_real]
    unfold width at *
    linarith

lemma Link.trans (h : Link G C D) (h' : Link G D B) (g : Gram G T p q)
    (hc : Cell G T p C) (hd : Cell G T p D) (hb : Cell G T p B)
    (hk : C.card ≤ 10000000000000000000000000000000000000000) (hl : 2 ≤ C.card) : Link G C B := by
  have he := h.size g hc hd hk
  obtain ⟨z,hz⟩ := hb.ne
  obtain ⟨y,hy,h1⟩ := h'.align g hd hb (he ▸ hk) hz
  obtain ⟨x,hx,h2⟩ := h.align g hc hd hk hy
  by_contra hn
  have h3 := abs_le.mp (orthog g hc hb hn hx hz).2
  have h4 := abs_le.mp (hc.size g hx)
  have h5 := width_le (by decide : 0 < 2) hl
  rw [real_inner_comm (q z)] at h3
  norm_num at h5
  rcases chain h1 h2 with hu|hu
  · have hu' := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [norm_sub_sq_real,g.diag (hc.sub hx)] at hu'
    linarith [sq_nonneg ‖q z‖]
  · have hu' := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [norm_add_sq_real,g.diag (hc.sub hx)] at hu'
    linarith [sq_nonneg ‖q z‖]

end Pack
end IGE
end


/- IGPack -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE
namespace Pack

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T S C D B : Finset V} {p q : V → E} {x y z : V}

lemma peak_size {u : E} {a : ℝ} (ha : 0 < a) (hu : ‖u‖ ≤ 2) (hp : ∀ i ∈ S, ‖p i‖ ≤ 2)
    (hw : ∀ i ∈ S, a ≤ ⟪u,p i⟫)
    (hn : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪p i,p j⟫ ≤ a^2 / 8) :
    (S.card:ℝ) * a^2 ≤ 32 := by
  let v := ∑ i ∈ S, p i
  have hlow : (S.card:ℝ) * a ≤ ⟪u,v⟫ := by
    unfold v
    rw [inner_sum]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hw
  have hi (i : V) (h : i ∈ S) : ⟪p i,v⟫ ≤ 4 + (S.card:ℝ) * (a^2 / 8) := by
    unfold v
    rw [inner_sum]
    calc
      _ ≤ ∑ j ∈ S, ((if i = j then (4:ℝ) else 0) + a^2 / 8) := by
        apply sum_le_sum
        intro j hj
        by_cases he : i = j
        · subst j
          simp only [↓reduceIte, real_inner_self_eq_norm_sq]
          nlinarith [hp i h, norm_nonneg (p i)]
        · simp only [he, ↓reduceIte, zero_add]
          exact hn i h j hj he
      _ = _ := by simp [sum_add_distrib, h]
  have hv : ‖v‖ ^ 2 ≤ (S.card:ℝ) * (4 + (S.card:ℝ) * (a^2 / 8)) := by
    have h : (∑ i ∈ S, ⟪p i,v⟫) ≤ _ := sum_le_sum hi
    rw [← sum_inner, show (∑ i ∈ S, p i) = v from rfl, real_inner_self_eq_norm_sq] at h
    simpa only [sum_const, nsmul_eq_mul] using h
  have hs := (pow_le_pow_left₀ (by positivity) hlow 2).trans (isq u v)
  have hu2 : ‖u‖^2 ≤ 4 := by nlinarith [norm_nonneg u]
  have hfinal := hs.trans (mul_le_mul hu2 hv (sq_nonneg _) (by norm_num))
  by_contra! hh
  have hpos : (0:ℝ) < S.card := by
    by_contra! hcard
    exact (lt_of_lt_of_le (show (0:ℝ) < 32 by norm_num) hh.le).not_ge
      (mul_nonpos_of_nonpos_of_nonneg hcard (sq_nonneg a))
  linarith only [hfinal, mul_pos hpos (sub_pos.mpr hh)]

lemma abs_peak_size {u : E} (hu : ‖u‖ ≤ 2) (hp : ∀ i ∈ S, ‖p i‖ ≤ 2)
    (hw : ∀ i ∈ S, 1 / (1000000000000000000000000000000000000000000000:ℝ) ≤ |⟪u,p i⟫|)
    (hn : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |⟪p i,p j⟫| ≤ 1 / (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)) :
    S.card ≤ 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  let f := fun i => if 0 ≤ ⟪u,p i⟫ then p i else -p i
  have hb : (S.card : ℝ) * (1 / 1000000000000000000000000000000000000000000000)^2 ≤ 32 := by
    refine peak_size (p := f) (by norm_num) hu ?_ ?_ ?_
    · intro i hi
      unfold f
      split <;> simpa using hp i hi
    · intro i hi
      unfold f
      split
      · rename_i h
        simpa only [abs_of_nonneg h] using hw i hi
      · rename_i h
        simpa only [abs_of_neg (lt_of_not_ge h), inner_neg_right] using hw i hi
    · intro i hi j hj he
      have h := abs_le.mp (hn i hi j hj he)
      unfold f
      split <;> split <;> (try simp only [inner_neg_left, inner_neg_right]) <;> linarith
  have hcard : (S.card:ℝ) ≤ 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by linarith only [hb]
  exact_mod_cast hcard

end Pack
end IGE
end


/- IGPeaks -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE
namespace Pack

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T S C D B : Finset V} {p q : V → E} {x y z : V}

private theorem maximal_spread (S : Finset V) (L : V → V → Prop)
    (hr : ∀ x ∈ S, L x x) (hs : ∀ x y, L x y → L y x) :
    ∃ P ⊆ S, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ L x y) ∧ ∀ x ∈ S, ∃ y ∈ P, L x y := by
  let R := fun P : Finset V => ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ L x y
  let W := S.powerset.filter R
  have hw : W.Nonempty := ⟨∅, by simp [W,R]⟩
  obtain ⟨P,hp,hmax⟩ := exists_max_image W Finset.card hw
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  have hsub := mem_powerset.mp h1
  refine ⟨P, hsub, h2, ?_⟩
  intro x hx
  by_contra! hn
  have hxp : x ∉ P := fun h => hn x h (hr x hx)
  have hnew : insert x P ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hsub),?_⟩
    intro i hi0 j hj0 he h
    rcases mem_insert.mp hi0 with rfl|hi
    · exact hn j ((mem_insert.mp hj0).resolve_left he.symm) h
    rcases mem_insert.mp hj0 with rfl|hj
    · exact hn i hi (hs _ _ h)
    exact h2 i hi j hj he h
  have h3 := hmax _ hnew
  rw [card_insert_of_notMem hxp] at h3
  omega

omit [InnerProductSpace ℝ E] in
lemma self_link (hc : Cell G T p C) (hl : 2 ≤ C.card) : Link G C C := by
  obtain ⟨x,y,hx,hy,hn⟩ := one_lt_card_iff.mp hl
  exact ⟨x,hx,y,hy,(hc.cl x hx y hy).resolve_left hn⟩

structure Patch (G : SimpleGraph V) (T : Finset V) (p q : V → E) (c : V → Finset V) :
    Prop where
  gram : Gram G T p q
  cell : ∀ i ∈ T, Cell G T p (c i)
  mem : ∀ i ∈ T, i ∈ c i
  small : ∀ i ∈ T, (c i).card ≤ 10000000000000000000000000000000000000000

variable {c : V → Finset V}

lemma Patch.bound (h : Patch G T p q c) (i : V) (hi : i ∈ T) : ‖p i‖ ≤ 2 :=
  (h.cell i hi).pbound h.gram (h.mem i hi)

lemma Patch.component (h : Patch G T p q c) (hx : x ∈ T) (hl : 2 ≤ (c x).card)
    (u : E) (hh : ∀ A ⊆ T, (∀ i ∈ A, ∀ j ∈ T, G.Adj i j → j ∈ A) →
      (∃ i ∈ A, ∃ j ∈ A, G.Adj i j) → ∃ z ∈ A, 1 / (1000000000000000000000000000000000000000000000:ℝ) ≤ |⟪u,p z⟫|) :
    ∃ z ∈ T, Link G (c x) (c z) ∧ 2 ≤ (c z).card ∧
       1 / (1000000000000000000000000000000000000000000000:ℝ) ≤ |⟪u,p z⟫| := by
  let A := T.filter fun i => Link G (c x) (c i)
  have hc := h.cell x hx
  have hxa : x ∈ A := mem_filter.mpr ⟨hx, self_link hc hl⟩
  have hclosed : ∀ i ∈ A, ∀ j ∈ T, G.Adj i j → j ∈ A := by
    intro i hi j hj he
    obtain ⟨hit,hil⟩ := mem_filter.mp hi
    have h' : Link G (c i) (c j) := ⟨i,h.mem i hit,j,h.mem j hj,he⟩
    exact mem_filter.mpr ⟨hj,hil.trans h' h.gram hc (h.cell i hit) (h.cell j hj)
      (h.small x hx) hl⟩
  obtain ⟨y,hy,hne⟩ := exists_mem_ne hl x
  have he := (hc.cl x (h.mem x hx) y hy).resolve_left hne.symm
  obtain ⟨z,hz,hz'⟩ := hh A (filter_subset _ _) hclosed
    ⟨x,hxa,y,hclosed x hxa y (hc.sub hy) he,he⟩
  obtain ⟨hzt,hzl⟩ := mem_filter.mp hz
  have heq := hzl.size h.gram hc (h.cell z hzt) (h.small x hx)
  exact ⟨z,hzt,hzl,heq ▸ hl,hz'⟩

theorem Patch.centers (h : Patch G T p q c) (u : E) (hu : ‖u‖ ≤ 2)
    (hh : ∀ A ⊆ T, (∀ i ∈ A, ∀ j ∈ T, G.Adj i j → j ∈ A) →
      (∃ i ∈ A, ∃ j ∈ A, G.Adj i j) → ∃ z ∈ A, 1 / (1000000000000000000000000000000000000000000000:ℝ) ≤ |⟪u,p z⟫|) :
    ∃ P ⊆ T, P.card ≤ 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧
      ∀ i ∈ T, 2 ≤ (c i).card → ∃ j ∈ P, Link G (c i) (c j) := by
  let S := T.filter (fun i => 2 ≤ (c i).card ∧ 1 / (1000000000000000000000000000000000000000000000:ℝ) ≤ |⟪u,p i⟫|)
  let L := fun i j => Link G (c i) (c j)
  have hr : ∀ i ∈ S, L i i := by
    intro i hi
    obtain ⟨ht,hc,_⟩ := mem_filter.mp hi
    exact self_link (h.cell i ht) hc
  obtain ⟨P,hp,hd,hcover⟩ := maximal_spread S L hr (fun _ _ h => h.symm)
  have hpt : P ⊆ T := hp.trans (filter_subset _ _)
  refine ⟨P,hpt,?_,?_⟩
  · apply abs_peak_size (p := p) hu (fun i hi => h.bound i (hpt hi))
    · exact fun i hi => (mem_filter.mp (hp hi)).2.2
    · intro i hi j hj he
      exact (orthog h.gram (h.cell i (hpt hi)) (h.cell j (hpt hj)) (hd i hi j hj he)
        (h.mem i (hpt hi)) (h.mem j (hpt hj))).1
  · intro i hi hl
    obtain ⟨z,hz,hiz,hlz,hu'⟩ := h.component hi hl u hh
    obtain ⟨j,hj,hzj⟩ := hcover z (mem_filter.mpr ⟨hz,hlz,hu'⟩)
    exact ⟨j,hj,hiz.trans hzj h.gram (h.cell i hi) (h.cell z hz)
      (h.cell j (hpt hj)) (h.small i hi) hl⟩

end Pack
end IGE
end


/- IGBound -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE
namespace Pack

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T S C D B : Finset V} {p q : V → E} {x y z : V}

variable {c : V → Finset V}

private lemma sole (h : Patch G T p q c) (hx : x ∈ T) (hl : ¬2 ≤ (c x).card) :
    ‖q x‖ ≤ 1/100 := by
  have hp := (h.cell x hx).ne.card_pos
  have he : (c x).card = 1 := by omega
  have hs := abs_le.mp ((h.cell x hx).size h.gram (h.mem x hx))
  rw [width,he] at hs
  norm_num at hs
  apply ibound (by norm_num)
  rw [h.gram.diag hx]
  linarith

private def center (q : V → E) : Option (V × Bool) → E
  | none => 0
  | some (i,b) => if b then q i else -q i

theorem Patch.keys (h : Patch G T p q c) {P : Finset V} (hp : P ⊆ T)
    (hc : P.card ≤ 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (he : ∀ i ∈ T, 2 ≤ (c i).card → ∃ j ∈ P, Link G (c i) (c j)) :
    BoundedTwins (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) G T := by
  let J := P.biUnion c
  have hj : J.card ≤ 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    have hf : (∑ i ∈ P, (c i).card) ≤ ∑ _i ∈ P, (10000000000000000000000000000000000000000:ℕ) :=
      sum_le_sum fun i hi => h.small i (hp hi)
    rw [sum_const,nsmul_eq_mul] at hf
    exact card_biUnion_le.trans (hf.trans ((Nat.mul_le_mul_right _ hc).trans (by decide)))
  let K : Finset (Option (V × Bool)) := insert none ((J ×ˢ univ).image some)
  have hk : K.card ≤ 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans ?_)
    rw [card_product,card_univ,Fintype.card_bool]
    omega
  let R := fun i k => ‖q i - center q k‖ ≤ 1/100
  have hr : ∀ i ∈ T, ∃ k ∈ K, R i k := by
    intro i hi
    by_cases hl : 2 ≤ (c i).card
    · obtain ⟨j,hj,hij⟩ := he i hi hl
      obtain ⟨a,ha,ha'⟩ := hij.symm.align h.gram (h.cell j (hp hj)) (h.cell i hi)
        (h.small j (hp hj)) (h.mem i hi)
      have hh (b : Bool) : some (a,b) ∈ K := mem_insert_of_mem (mem_image_of_mem _
        (mem_product.mpr ⟨mem_biUnion.mpr ⟨j,hj,ha⟩,mem_univ _⟩))
      rcases ha' with h1|h1
      · exact ⟨_, hh true, by simpa [R,center] using h1⟩
      · exact ⟨_, hh false, by simpa [R,center] using h1⟩
    · exact ⟨none, mem_insert_self _ _, by simpa [R,center] using sole h hi hl⟩
  have ht : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ K, R i k → R j k →
      ∀ z ∈ T, G.Adj i z ↔ G.Adj j z := by
    intro i hi j hj k _ h1 h2 z hz
    unfold R at h1 h2
    rw [norm_sub_rev] at h2
    have hd : ‖q i - q j‖ ≤ 1/8 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (q i) (center q k) (q j)]
    have hh := h.gram.nedge hi hj (hd.trans (by norm_num))
    rw [h.gram.dmiss hi hj hh] at hd
    exact h.gram.twin hi hj hh hd hz (h.bound z hz)
  obtain ⟨U,hu,hu',hw⟩ := twin_keys K R hr ht
  exact ⟨U,hu,hu'.trans hk,hw⟩

end Pack

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V} {p q : V → E}

theorem small_cells_bound (g : Gram G T p q)
    (hc : ∀ i ∈ T, ∃ C, Cell G T p C ∧ i ∈ C ∧ C.card ≤ 10000000000000000000000000000000000000000)
    (u : E) (hu : ‖u‖ ≤ 2)
    (hh : ∀ A ⊆ T, (∀ i ∈ A, ∀ j ∈ T, G.Adj i j → j ∈ A) →
      (∃ i ∈ A, ∃ j ∈ A, G.Adj i j) → ∃ x ∈ A, 1/(1000000000000000000000000000000000000000000000:ℝ) ≤ |⟪u,p x⟫|) :
    BoundedTwins (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) G T := by
  choose! c h1 h2 h3 using hc
  have h : Pack.Patch G T p q c := ⟨g,h1,h2,h3⟩
  obtain ⟨P,hp,hp',he⟩ := h.centers u hu hh
  exact h.keys hp hp' he

end IGE
end


/- IGTrunk -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}


structure Trunk (G : SimpleGraph V) (T : Finset V) (p q : V → E)
    (v : V) (H : Finset V) (r s : V → E) (c : V → ℝ) : Prop where
  mi : Minimal G T
  gr : Gram G T p q
  cap : ∀ i ∈ T, ‖p i‖^2 ≤ 1 + (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  root : v ∈ T
  pos : 0 < ‖p v‖^2
  low : ∀ i ∈ T, ‖p v‖^2 ≤ ‖p i‖^2
  tight : ∀ i ∈ T, G.Adj v i → ‖p i‖^2 ≤ ‖p v‖^2 + (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ∧
    (‖p i - p v‖ ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ∨ ‖q i + q v‖ ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
  child : ∀ i, i ∈ H ↔ i ∈ T ∧ ¬ G.Adj v i ∧ i ≠ v
  res : Gram G H r s
  cv : cover G H
  small : amt G H r ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  pdec : ∀ i ∈ H, p i = r i + c i • p v
  qdec : ∀ i ∈ H, q i = s i + c i • q v
  porth : ∀ i ∈ H, ⟪p v,r i⟫ = 0
  qorth : ∀ i ∈ H, ⟪q v,s i⟫ = 0

end IGE
end
