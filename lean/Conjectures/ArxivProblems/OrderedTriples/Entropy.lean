import Mathlib
-- Adapted from Aydin Heugh, 2026-12-06, lts/LohLTS.lean.
-- https://doi.org/10.5281/zenodo.24913374 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/)
-- Port to version 4.36.0, omit TWY corollaries and specialize to the finite list inequality.

-- ===== Basic =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

/-- A forward order on the chronology `Fin N`: a transitive relation contained in `<`. -/
structure FwdOrder (N : ℕ) where
  rel : Fin N → Fin N → Prop
  fwd : ∀ i j, rel i j → i < j
  trans : ∀ i j k, rel i j → rel j k → rel i k

/-- The complement of a forward relation: the forward pairs outside it. -/
def compl (R : Fin N → Fin N → Prop) : Fin N → Fin N → Prop := fun i j => i < j ∧ ¬ R i j

/-- The complement of `Q` is transitive (so it is again a forward order). -/
def HasOrderCompl (Q : FwdOrder N) : Prop :=
  ∀ i j k, compl Q.rel i j → compl Q.rel j k → compl Q.rel i k

/-- The complement as a forward order. -/
def complOrder (Q : FwdOrder N) (h : HasOrderCompl Q) : FwdOrder N where
  rel := compl Q.rel
  fwd := fun _ _ hij => hij.1
  trans := h

/-- `s` is a chain of `R`: any two of its members, in chronological order, are related. -/
def IsQChain (R : Fin N → Fin N → Prop) (s : Finset (Fin N)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → R i j

/-- Masses on the chronology. -/
abbrev Mass (N : ℕ) := Fin N → ℝ

/-- Total mass `P`. -/
def total (p : Mass N) : ℝ := ∑ i, p i

/-- Unnormalised Shannon entropy `H(p) = P log P − Σ p log p` (natural log; `Real.log 0 = 0`). -/
def H (p : Mass N) : ℝ := total p * Real.log (total p) - ∑ i, p i * Real.log (p i)

/-- Feasible durations for `R` with respect to the masses `p`: nonnegative, positive on the support
of `p`, and of total at most one on every `R`-chain (§2). -/
def Feasible (R : Fin N → Fin N → Prop) (p : Mass N) (d : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ d i) ∧ (∀ i, 0 < p i → 0 < d i) ∧ ∀ s, IsQChain R s → ∑ i ∈ s, d i ≤ 1

/-- The objective `−Σ p_i log d_i`. -/
def obj (p : Mass N) (d : Fin N → ℝ) : ℝ := ∑ i, -(p i * Real.log (d i))

/-- `E_R(p)`: the minimum of the objective over feasible durations (§2). -/
def E (R : Fin N → Fin N → Prop) (p : Mass N) : ℝ := sInf (obj p '' {d | Feasible R p d})

/-- `d` attains `E_R(p)`. -/
def IsOptimizer (R : Fin N → Fin N → Prop) (p : Mass N) (d : Fin N → ℝ) : Prop :=
  Feasible R p d ∧ obj p d = E R p

/-- `i` is in the support and minimal there in both `A` and `B`. -/
def IsCommonMin (A B : Fin N → Fin N → Prop) (p : Mass N) (i : Fin N) : Prop :=
  0 < p i ∧ ∀ j, 0 < p j → ¬ A j i ∧ ¬ B j i

/-- The two orders are disjoint. -/
def Disjoint2 (A B : FwdOrder N) : Prop := ∀ i j, ¬ (A.rel i j ∧ B.rel i j)

/-- **Statement (3)** (Proposition 3): the common-minimum inequality. This is the interface:
pieces M2–M4 prove it, pieces M1, M5, M6 use it. -/
def CommonMinIneq (N : ℕ) : Prop :=
  ∀ (A B : FwdOrder N), Disjoint2 A B → HasOrderCompl A → HasOrderCompl B →
  ∀ (p : Mass N) (u v : Fin N → ℝ), (∀ i, 0 ≤ p i) → 0 < total p →
    IsOptimizer A.rel p u → IsOptimizer B.rel p v →
    ∑ i ∈ univ.filter (fun i => IsCommonMin A.rel B.rel p i), p i / (u i * v i) ≤ total p

/-- **Named hypothesis (CKLMS 1990).** Entropy splitting for a forward order and its complement
(Lemma 2, equation (2)): `E_Q(p) + E_{Q̄}(p) = H(p)`. Csiszár–Körner–Lovász–Marton–Simonyi,
*Combinatorica* 10 (1990) 27–40, applied to comparability graphs. Piece M1 proves it; the first,
conditional version of the main theorem takes it as a hypothesis. -/
def CKLMS (N : ℕ) : Prop :=
  ∀ (Q : FwdOrder N), HasOrderCompl Q → ∀ p : Mass N, (∀ i, 0 ≤ p i) →
    E Q.rel p + E (compl Q.rel) p = H p



/-- A list of triples, indexed by the chronology. -/
abbrev Seq3 (N : ℕ) := Fin N → ℕ × ℕ × ℕ

/-- Coordinates. -/
def cx (t : ℕ × ℕ × ℕ) : ℕ := t.1
def cy (t : ℕ × ℕ × ℕ) : ℕ := t.2.1
def cz (t : ℕ × ℕ × ℕ) : ℕ := t.2.2

/-- 2-increasing: every later triple is strictly larger in at least two coordinates. -/
def TwoInc (S : Seq3 N) : Prop :=
  ∀ i j, i < j →
    (cx (S i) < cx (S j) ∧ cy (S i) < cy (S j)) ∨
    (cx (S i) < cx (S j) ∧ cz (S i) < cz (S j)) ∨
    (cy (S i) < cy (S j) ∧ cz (S i) < cz (S j))

/-- The order `A`: `i ≺ j` iff `i < j` and `x_j ≤ x_i` (§6). -/
def ordA (S : Seq3 N) : FwdOrder N where
  rel i j := i < j ∧ cx (S j) ≤ cx (S i)
  fwd := fun _ _ h => h.1
  trans := fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- The order `B`: `i ≺ j` iff `i < j` and `y_j ≤ y_i` (§6). -/
def ordB (S : Seq3 N) : FwdOrder N where
  rel i j := i < j ∧ cy (S j) ≤ cy (S i)
  fwd := fun _ _ h => h.1
  trans := fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Entropy of the pushforward of `p` along `f` (a coordinate). -/
def margH (p : Mass N) (f : Fin N → ℕ) : ℝ :=
  -∑ v ∈ univ.image f,
    (∑ i ∈ univ.filter (fun i => f i = v), p i) * Real.log (∑ i ∈ univ.filter (fun i => f i = v), p i)

/-- Number of values a coordinate takes. -/
def nvals (f : Fin N → ℕ) : ℕ := (univ.image f).card

end LohBlueprint

-- Coordinate entropy and value counts
namespace LohBlueprint

variable {N : ℕ}

/-- Pointwise Gibbs bound: `−q log q − q log m ≤ 1/m − q` for `q ≥ 0`, `m > 0`. -/
lemma neg_mul_log_le (q m : ℝ) (hq : 0 ≤ q) (hm : 0 < m) :
    -(q * Real.log q) - q * Real.log m ≤ 1 / m - q := by
  rcases hq.eq_or_lt with h | h
  · subst h
    have : (0 : ℝ) ≤ 1 / m := by positivity
    simpa using this
  · have h1 := Real.one_sub_inv_le_log_of_pos (mul_pos h hm)
    rw [Real.log_mul h.ne' hm.ne'] at h1
    have h2 : q * (1 - (q * m)⁻¹) ≤ q * (Real.log q + Real.log m) :=
      mul_le_mul_of_nonneg_left h1 h.le
    have h3 : q * (1 - (q * m)⁻¹) = q - 1 / m := by
      rw [mul_sub, mul_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, one_div]
    rw [h3, mul_add] at h2
    linarith

/-- Entropy of a probability vector on a finite set is at most the log of its size. -/
lemma ent_le_log_card (T : Finset ℕ) (q : ℕ → ℝ) (hq : ∀ v ∈ T, 0 ≤ q v)
    (h1 : ∑ v ∈ T, q v = 1) :
    -∑ v ∈ T, q v * Real.log (q v) ≤ Real.log T.card := by
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at h1
  have hT : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
  have key : ∑ v ∈ T, (-(q v * Real.log (q v)) - q v * Real.log T.card) ≤
      ∑ v ∈ T, (1 / (T.card : ℝ) - q v) :=
    Finset.sum_le_sum fun v hv => neg_mul_log_le (q v) _ (hq v hv) hT
  have e1 : ∑ v ∈ T, (-(q v * Real.log (q v)) - q v * Real.log T.card) =
      -∑ v ∈ T, q v * Real.log (q v) - Real.log T.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, h1, one_mul]
  have e2 : ∑ v ∈ T, (1 / (T.card : ℝ) - q v) = 1 - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h1, mul_one_div_cancel hT.ne']
  rw [e1, e2] at key
  linarith

/-- **M6 `margH_le_log`, proved.** `H(f) ≤ log(number of values of f)` for a probability law. -/
theorem margH_le_log_nvals (p : Mass N) (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) (f : Fin N → ℕ) :
    margH p f ≤ Real.log (nvals f) := by
  unfold margH nvals
  refine ent_le_log_card _ (fun v => ∑ i ∈ univ.filter (fun i => f i = v), p i) ?_ ?_
  · intro v _
    exact Finset.sum_nonneg fun i _ => hp i
  · rw [← h1, total]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i)) p

lemma nvals_le (f : Fin N → ℕ) (n : ℕ) (hf : ∀ i, f i ∈ Finset.Icc 1 n) : nvals f ≤ n := by
  unfold nvals
  calc (univ.image f).card ≤ (Finset.Icc 1 n).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hf i)
    _ = n := by simp

end LohBlueprint

-- ===== M1Duality =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

/-- A feasible vector exists (all durations `1/N` when `N > 0`).
Informal: a chain has at most `N` members, so the constant `1/N` sums to at most one on every chain. -/
theorem feasible_nonempty (R : Fin N → Fin N → Prop) (p : Mass N) : ∃ d, Feasible R p d := by
  refine ⟨fun _ => 1 / (N : ℝ), ?_⟩
  unfold Feasible
  refine ⟨fun _ => ?_, fun i _ => ?_, fun s _ => ?_⟩
  · show (0 : ℝ) ≤ 1 / N
    positivity
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (fun h => by subst h; exact i.elim0)
    show (0 : ℝ) < 1 / N
    positivity
  · rw [Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hs : (s.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
      rw [mul_one_div]
      exact (div_le_one hNr).mpr hs

/-- Feasible durations are at most one (singletons are chains), so every objective term is ≥ 0. -/
theorem obj_nonneg (R : Fin N → Fin N → Prop) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (d : Fin N → ℝ)
    (hd : Feasible R p d) : 0 ≤ obj p d := by
  obtain ⟨h0, -, hch⟩ := hd
  unfold obj
  refine Finset.sum_nonneg fun i _ => ?_
  have hd1 : d i ≤ 1 := by
    have h := hch {i} (by
      intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      subst ha
      subst hb
      exact absurd hab (lt_irrefl _))
    simpa using h
  have hlog : Real.log (d i) ≤ 0 := Real.log_nonpos (h0 i) hd1
  nlinarith [hp i, hlog, mul_nonneg (hp i) (neg_nonneg.mpr hlog)]

/-- `E` is a lower bound of every feasible objective value.
Informal: `sInf` of a set bounded below by `0` (`obj_nonneg`). -/
theorem E_le_obj (R : Fin N → Fin N → Prop) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (d : Fin N → ℝ)
    (hd : Feasible R p d) : E R p ≤ obj p d := by
  unfold E
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem (obj p) hd)
  rintro _ ⟨d', hd', rfl⟩
  exact obj_nonneg R p hp d' hd'

/-- **Existence of an optimiser** (§2, Appendix A.1).
Informal: restrict to objective ≤ (value at the constant `1/N`) + 1. On the support each
`d_i ≥ exp(−M/c)` with `c = min p_i`, so the candidates lie in a compact box bounded away from 0 where the
objective is continuous; take a minimiser. Off the support set `d_i = 0`. -/
theorem exists_optimizer (R : Fin N → Fin N → Prop) (p : Mass N) (hp : ∀ i, 0 ≤ p i) :
    ∃ d, IsOptimizer R p d := by
  obtain ⟨d0, hd0⟩ := feasible_nonempty R p
  -- feasible durations are at most one (singletons are chains)
  have hle1 : ∀ d, Feasible R p d → ∀ i, d i ≤ 1 := fun d hd i => by
    have h := hd.2.2 {i} (by
      intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb] at hab
      exact absurd hab (lt_irrefl _))
    rwa [Finset.sum_singleton] at h
  -- it suffices to find a feasible `d` whose objective is below every feasible objective
  suffices h : ∃ d, Feasible R p d ∧ ∀ d', Feasible R p d' → obj p d ≤ obj p d' by
    obtain ⟨d, hd, hmin⟩ := h
    refine ⟨d, hd, le_antisymm ?_ (E_le_obj R p hp d hd)⟩
    unfold E
    exact le_csInf ⟨obj p d0, Set.mem_image_of_mem _ hd0⟩ (by
      rintro _ ⟨d', hd', rfl⟩
      exact hmin d' hd')
  rcases (univ.filter (fun i => 0 < p i)).eq_empty_or_nonempty with hT | hT
  · -- all masses zero: every objective is zero
    have hz : ∀ i, p i = 0 := fun i => by
      by_contra h
      have hi : i ∈ univ.filter (fun i => 0 < p i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (hp i) (Ne.symm h)⟩
      rw [hT] at hi
      simp at hi
    have h0 : ∀ d, obj p d = 0 := fun d => by
      unfold obj
      simp [hz]
    exact ⟨d0, hd0, fun d' _ => by rw [h0, h0]⟩
  -- the smallest positive mass `c` and the floor `δ = exp(−M/c)`
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ p hT
  obtain ⟨c, hc⟩ : ∃ c, c = p i0 := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact (Finset.mem_filter.mp hi0).2
  have hcle : ∀ i, 0 < p i → c ≤ p i := fun i hi => by
    rw [hc]
    exact hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  obtain ⟨M, hM⟩ : ∃ M, M = obj p d0 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp (-(M / c)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    exact Real.exp_pos _
  -- a feasible vector with objective at most `M` is at least `δ` on the support
  have hlow : ∀ d, Feasible R p d → obj p d ≤ M → ∀ i, 0 < p i → δ ≤ d i := by
    intro d hd hobj i hi
    have hdi : 0 < d i := hd.2.1 i hi
    have hterm : ∀ j, 0 ≤ -(p j * Real.log (d j)) := fun j => by
      have hlog : Real.log (d j) ≤ 0 := Real.log_nonpos (hd.1 j) (hle1 d hd j)
      nlinarith [hp j]
    have h1 : -(p i * Real.log (d i)) ≤ obj p d :=
      Finset.single_le_sum (f := fun j => -(p j * Real.log (d j))) (fun j _ => hterm j)
        (Finset.mem_univ i)
    have h3 : 0 ≤ -Real.log (d i) := by
      have := Real.log_nonpos (hd.1 i) (hle1 d hd i)
      linarith
    have h2 : -Real.log (d i) ≤ M / c := by
      rw [le_div_iff₀ hcpos]
      linarith [h1, hobj, mul_le_mul_of_nonneg_left (hcle i hi) h3]
    rw [hδ, ← Real.exp_log hdi]
    exact Real.exp_le_exp.mpr (by linarith)
  -- the compact set of candidates
  obtain ⟨K, hK⟩ : ∃ K : Set (Fin N → ℝ), K = Set.Icc 0 1 ∩
      {d | (∀ i, 0 < p i → δ ≤ d i) ∧ ∀ s, IsQChain R s → ∑ i ∈ s, d i ≤ 1} := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]
    refine isCompact_Icc.inter_right ?_
    have e : {d : Fin N → ℝ | (∀ i, 0 < p i → δ ≤ d i) ∧ ∀ s, IsQChain R s → ∑ i ∈ s, d i ≤ 1} =
        (⋂ (i : Fin N) (_ : 0 < p i), {d : Fin N → ℝ | δ ≤ d i}) ∩
          ⋂ (s : Finset (Fin N)) (_ : IsQChain R s), {d : Fin N → ℝ | ∑ i ∈ s, d i ≤ 1} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    exact IsClosed.inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i))
      (isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_le (continuous_finsetSum s fun i _ => continuous_apply i) continuous_const)
  have memK : ∀ d, Feasible R p d → obj p d ≤ M → d ∈ K := fun d hd hobj => by
    rw [hK]
    exact Set.mem_inter ⟨fun i => hd.1 i, fun i => hle1 d hd i⟩ ⟨hlow d hd hobj, hd.2.2⟩
  have hcont : ContinuousOn (obj p) K := by
    have e : obj p = fun d => ∑ i, -(p i * Real.log (d i)) := rfl
    rw [e]
    refine continuousOn_finsetSum _ fun i _ => ?_
    by_cases hi : 0 < p i
    · have hmaps : Set.MapsTo (fun d : Fin N → ℝ => d i) K {0}ᶜ := by
        intro d hd
        rw [hK] at hd
        have h5 := hd.2.1 i hi
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (lt_of_lt_of_le hδpos h5).ne'
      have hlog : ContinuousOn (fun d : Fin N → ℝ => Real.log (d i)) K :=
        Real.continuousOn_log.comp (continuous_apply i).continuousOn hmaps
      exact (continuousOn_const.mul hlog).neg
    · have h0 : p i = 0 := le_antisymm (not_lt.mp hi) (hp i)
      have e2 : (fun d : Fin N → ℝ => -(p i * Real.log (d i))) = fun _ => 0 := by
        funext d
        rw [h0]
        ring
      rw [e2]
      exact continuousOn_const
  have hd0K : d0 ∈ K := memK d0 hd0 (le_of_eq hM.symm)
  obtain ⟨d, hdK, hdmin⟩ := hKc.exists_isMinOn ⟨d0, hd0K⟩ hcont
  have hdF : Feasible R p d := by
    rw [hK] at hdK
    obtain ⟨⟨h0, -⟩, hlowd, hch⟩ := hdK
    exact ⟨fun i => h0 i, fun i hi => lt_of_lt_of_le hδpos (hlowd i hi), hch⟩
  refine ⟨d, hdF, fun d' hd' => ?_⟩
  by_cases hle : obj p d' ≤ M
  · exact hdmin (memK d' hd' hle)
  · have h5 : obj p d ≤ obj p d0 := hdmin hd0K
    push Not at hle
    linarith

/-- Moving a duration `d ∈ (0,1]` towards `1`: `log((1−t)d + t) − log d ≥ t a − t² a²` with `a = 1/d − 1`. -/
lemma log_step_in {d t : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1 / 2) :
    t * (1 / d - 1) - t ^ 2 * (1 / d - 1) ^ 2 ≤ Real.log ((1 - t) * d + t) - Real.log d := by
  have ha : 0 ≤ 1 / d - 1 := by
    have h := one_le_one_div hd hd1
    linarith
  have hta : 0 ≤ t * (1 / d - 1) := mul_nonneg ht.le ha
  have hdd : d * (1 / d) = 1 := by field_simp
  have hy : (1 - t) * d + t = d * (1 + t * (1 / d - 1)) := by linear_combination (-t) * hdd
  have hpos : 0 < 1 + t * (1 / d - 1) := by linarith
  rw [hy, Real.log_mul hd.ne' hpos.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 + t * (1 / d - 1))⁻¹ ≤ 1 - t * (1 / d - 1) + (t * (1 / d - 1)) ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hta hta) hta]
  nlinarith [h1, h2]

/-- Shrinking a duration by `1 − t`: `log((1−t)d) − log d ≥ −t − 2t²` for `t ≤ 1/2`. -/
lemma log_step_out {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ht1 : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ Real.log ((1 - t) * d) - Real.log d := by
  have hpos : 0 < 1 - t := by linarith
  rw [Real.log_mul hpos.ne' hd.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg ht.le ht.le) (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  linarith

/-- **Stationarity** (§2, proof of Lemma 2, first paragraph).
Informal: for a complement chain `S`, `1_S` is `Q`-feasible (a `Q`-chain meets `S` at most once). Along
`d(t) = (1−t)d + t·1_S` the right derivative of the objective at `t = 0` is `P − Σ_{i∈S} p_i/d_i ≥ 0`.
So `q_i = p_i/(P d_i)` sums to at most one on `S`. -/
theorem stationarity (Q : FwdOrder N) (_hQ : HasOrderCompl Q) (p : Mass N) (hp : ∀ i, 0 ≤ p i)
    (hP : 0 < total p) (d : Fin N → ℝ) (hd : IsOptimizer Q.rel p d) :
    Feasible (compl Q.rel) p (fun i => if 0 < p i then p i / (total p * d i) else 0) := by
  obtain ⟨⟨hd0, hdpos, hdch⟩, hdE⟩ := hd
  have hd1 : ∀ i, d i ≤ 1 := fun i => by
    have h := hdch {i} (by
      intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb] at hab
      exact absurd hab (lt_irrefl _))
    rwa [Finset.sum_singleton] at h
  refine ⟨fun i => ?_, fun i hi => ?_, fun S hS => ?_⟩
  · show 0 ≤ (if 0 < p i then p i / (total p * d i) else 0)
    split_ifs with h
    · exact div_nonneg (hp i) (mul_pos hP (hdpos i h)).le
    · exact le_refl 0
  · show 0 < (if 0 < p i then p i / (total p * d i) else 0)
    rw [if_pos hi]
    exact div_pos hi (mul_pos hP (hdpos i hi))
  -- a `Q`-chain meets the complement chain `S` at most once
  have hmeet : ∀ C, IsQChain Q.rel C → (C.filter (fun i => i ∈ S)).card ≤ 1 := by
    intro C hC
    rw [Finset.card_le_one]
    intro a ha a' ha'
    have h1 := Finset.mem_filter.mp ha
    have h2 := Finset.mem_filter.mp ha'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hS a h1.2 a' h2.2 h).2 (hC a h1.1 a' h2.1 h)
    · exact (hS a' h2.2 a h1.2 h).2 (hC a' h2.1 a h1.1 h)
  -- the perturbed durations are `Q`-feasible
  have hfeas : ∀ t : ℝ, 0 < t → t < 1 →
      Feasible Q.rel p (fun i => (1 - t) * d i + t * (if i ∈ S then 1 else 0)) := by
    intro t ht ht1
    have h1t : 0 < 1 - t := by linarith
    refine ⟨fun i => ?_, fun i hi => ?_, fun C hC => ?_⟩
    · have : (0 : ℝ) ≤ (if i ∈ S then 1 else 0) := by split_ifs <;> norm_num
      exact add_nonneg (mul_nonneg h1t.le (hd0 i)) (mul_nonneg ht.le this)
    · have : (0 : ℝ) ≤ (if i ∈ S then 1 else 0) := by split_ifs <;> norm_num
      exact add_pos_of_pos_of_nonneg (mul_pos h1t (hdpos i hi)) (mul_nonneg ht.le this)
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : ((C.filter (fun i => i ∈ S)).card : ℝ) ≤ 1 := by exact_mod_cast hmeet C hC
      have hdC := hdch C hC
      nlinarith [mul_le_mul_of_nonneg_left hdC h1t.le, mul_le_mul_of_nonneg_left hc ht.le]
  -- optimality of `d` against the perturbation
  have hopt : ∀ t : ℝ, 0 < t → t < 1 →
      ∑ i, p i * (Real.log ((1 - t) * d i + t * (if i ∈ S then 1 else 0)) - Real.log (d i)) ≤ 0 := by
    intro t ht ht1
    have h := E_le_obj Q.rel p hp _ (hfeas t ht ht1)
    rw [← hdE] at h
    unfold obj at h
    have e : ∑ i, p i * (Real.log ((1 - t) * d i + t * (if i ∈ S then 1 else 0)) - Real.log (d i)) =
        ∑ i, -(p i * Real.log (d i)) -
          ∑ i, -(p i * Real.log ((1 - t) * d i + t * (if i ∈ S then 1 else 0))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith
  -- first and second order coefficients
  obtain ⟨α, hα⟩ : ∃ α : Fin N → ℝ, α = fun i => if i ∈ S then p i * (1 / d i - 1) else -p i := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin N → ℝ, β = fun i => if i ∈ S then p i * (1 / d i - 1) ^ 2 else 2 * p i :=
    ⟨_, rfl⟩
  have hterm : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ i, t * α i - t ^ 2 * β i ≤
      p i * (Real.log ((1 - t) * d i + t * (if i ∈ S then 1 else 0)) - Real.log (d i)) := by
    intro t ht ht1 i
    rw [hα, hβ]
    dsimp only
    rcases (hp i).eq_or_lt with h0 | hpi
    · rw [← h0]
      split_ifs <;> simp
    · split_ifs with hiS
      · rw [mul_one]
        have h := mul_le_mul_of_nonneg_left (log_step_in (hdpos i hpi) (hd1 i) ht ht1) hpi.le
        linarith
      · rw [mul_zero, add_zero]
        have h := mul_le_mul_of_nonneg_left (log_step_out (hdpos i hpi) ht ht1) hpi.le
        linarith
  have hβ0 : 0 ≤ ∑ i, β i := Finset.sum_nonneg fun i _ => by
    rw [hβ]
    dsimp only
    split_ifs
    · exact mul_nonneg (hp i) (sq_nonneg _)
    · linarith [hp i]
  have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∑ i, α i ≤ t * ∑ i, β i := by
    intro t ht ht1
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => hterm t ht ht1 i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := hopt t ht (by linarith)
    have h3 : t * ∑ i, α i ≤ t * (t * ∑ i, β i) := by nlinarith
    exact le_of_mul_le_mul_left h3 ht
  have hα0 : ∑ i, α i ≤ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨u, hu⟩ : ∃ u, u = (∑ i, α i) / (2 * (∑ i, β i + 1)) := ⟨_, rfl⟩
    have hden : 0 < 2 * (∑ i, β i + 1) := by linarith
    have hupos : 0 < u := by
      rw [hu]
      exact div_pos hc hden
    have hu2 : u * (2 * (∑ i, β i + 1)) = ∑ i, α i := by
      rw [hu]
      exact div_mul_cancel₀ _ hden.ne'
    have h1 := hbound (min (1 / 2) u) (lt_min (by norm_num) hupos) (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) u) hβ0
    nlinarith
  -- `Σ α = Σ_{i∈S} p_i/d_i − P`
  have hαsum : ∑ i, α i = ∑ i ∈ S, p i / d i - total p := by
    unfold total
    rw [← Finset.univ_inter S, ← Finset.sum_ite_mem, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hα]
    dsimp only
    split_ifs <;> ring
  have hq : ∑ i ∈ S, (if 0 < p i then p i / (total p * d i) else 0) = (∑ i ∈ S, p i / d i) / total p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [div_div, mul_comm (d i)]
    · have h0 : p i = 0 := le_antisymm (not_lt.mp h) (hp i)
      rw [h0]
      simp
  show ∑ i ∈ S, (if 0 < p i then p i / (total p * d i) else 0) ≤ 1
  rw [hq, div_le_one hP]
  linarith

/-- **Interval packing** (§2, proof of Lemma 2, second paragraph): `Σ d_i b_i ≤ 1` for feasible
`d` (for `Q`) and `b` (for `Q̄`).
Informal: put interval `[s_i, s_i + d_i)` with `s_i` the largest `d`-sum of a chain of strict
`Q`-predecessors. `Q`-comparable intervals are disjoint, so at each height the active labels form a
`Q`-antichain, which is a `Q̄`-chain, so their `b` sum to at most one. Integrate over the height; as a finite
statement, subdivide `[0,1]` at all interval endpoints and sum. -/
lemma packing_aux (Q : FwdOrder N) (b : Fin N → ℝ) (_hb0 : ∀ i, 0 ≤ b i)
    (hb : ∀ s, IsQChain (compl Q.rel) s → ∑ i ∈ s, b i ≤ 1) (n : ℕ) :
    ∀ (d : Fin N → ℝ) (c : ℝ), (univ.filter (fun i => 0 < d i)).card ≤ n → (∀ i, 0 ≤ d i) →
      (∀ s, IsQChain Q.rel s → ∑ i ∈ s, d i ≤ c) → ∑ i, d i * b i ≤ c := by
  have hempty : IsQChain Q.rel (∅ : Finset (Fin N)) := by
    intro i hi
    simp at hi
  have triv : ∀ (d : Fin N → ℝ) (c : ℝ), (∀ i, 0 ≤ d i) → (∀ s, IsQChain Q.rel s → ∑ i ∈ s, d i ≤ c) →
      univ.filter (fun i => 0 < d i) = ∅ → ∑ i, d i * b i ≤ c := by
    intro d c hd0 hd hT
    have hz : ∀ i, d i = 0 := fun i => by
      by_contra h
      have hi : i ∈ univ.filter (fun i => 0 < d i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (hd0 i) (Ne.symm h)⟩
      rw [hT] at hi
      simp at hi
    have hc : 0 ≤ c := by
      have h := hd ∅ hempty
      rwa [Finset.sum_empty] at h
    simp only [hz, zero_mul, Finset.sum_const_zero]
    exact hc
  induction n with
  | zero =>
    intro d c hcard hd0 hd
    exact triv d c hd0 hd (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
  | succ n ih =>
    intro d c hcard hd0 hd
    rcases (univ.filter (fun i => 0 < d i)).eq_empty_or_nonempty with hTe | hTne
    · exact triv d c hd0 hd hTe
    obtain ⟨T, hT⟩ : ∃ T, T = univ.filter (fun i => 0 < d i) := ⟨_, rfl⟩
    rw [← hT] at hcard hTne
    have memT : ∀ i, i ∈ T ↔ 0 < d i := fun i => by
      rw [hT, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
    -- the `Q`-minimal elements of the support
    obtain ⟨M, hM⟩ : ∃ M, M = T.filter (fun i => ∀ j ∈ T, ¬ Q.rel j i) := ⟨_, rfl⟩
    have memM : ∀ i, i ∈ M ↔ i ∈ T ∧ ∀ j ∈ T, ¬ Q.rel j i := fun i => by
      rw [hM, Finset.mem_filter]
    have hbelow : ∀ x ∈ T, ∃ m ∈ M, m = x ∨ Q.rel m x := by
      intro x hx
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (T.filter (fun j => j = x ∨ Q.rel j x)) id
        ⟨x, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
      have hm' := Finset.mem_filter.mp hm
      refine ⟨m, (memM m).mpr ⟨hm'.1, fun j hj hjm => ?_⟩, hm'.2⟩
      have hjx : j = x ∨ Q.rel j x := by
        rcases hm'.2 with h | h
        · right
          rw [← h]
          exact hjm
        · exact Or.inr (Q.trans j m x hjm h)
      have hmj : m ≤ j := hmin j (Finset.mem_filter.mpr ⟨hj, hjx⟩)
      exact absurd hmj (not_le.mpr (Q.fwd j m hjm))
    obtain ⟨x0, hx0⟩ := hTne
    obtain ⟨m1, hm1, -⟩ := hbelow x0 hx0
    obtain ⟨m0, hm0, hmin0⟩ := Finset.exists_min_image M d ⟨m1, hm1⟩
    have hm0T := ((memM m0).mp hm0).1
    have hδ : 0 < d m0 := (memT m0).mp hm0T
    -- `M` is an antichain of `Q`, so a chain of the complement
    have hMch : IsQChain (compl Q.rel) M := by
      intro i hi j hj hij
      exact ⟨hij, ((memM j).mp hj).2 i ((memM i).mp hi).1⟩
    have hMb := hb M hMch
    -- peel `d m0` off the minimal elements
    set d' : Fin N → ℝ := fun i => if i ∈ M then d i - d m0 else d i with hd'
    have hd'0 : ∀ i, 0 ≤ d' i := fun i => by
      rw [hd']
      dsimp only
      split_ifs with h
      · linarith [hmin0 i h]
      · exact hd0 i
    have hsupp' : univ.filter (fun i => 0 < d' i) ⊆ T.erase m0 := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [hd'] at hi'
      dsimp only at hi'
      rw [Finset.mem_erase]
      constructor
      · intro him
        rw [him, if_pos hm0, sub_self] at hi'
        exact lt_irrefl 0 hi'
      · rw [memT]
        split_ifs at hi' with h
        · linarith
        · exact hi'
    have hcard' : (univ.filter (fun i => 0 < d' i)).card ≤ n := by
      have h1 := Finset.card_le_card hsupp'
      rw [Finset.card_erase_of_mem hm0T] at h1
      omega
    have hdc' : ∀ s, IsQChain Q.rel s → ∑ i ∈ s, d' i ≤ c - d m0 := by
      intro s hs
      have hsplit : ∑ i ∈ s, d' i = ∑ i ∈ s, d i - d m0 * ((s.filter (fun i => i ∈ M)).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hd']
        dsimp only
        split_ifs <;> simp
      have hcardM : (s.filter (fun i => i ∈ M)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha a' ha'
        have h1 := Finset.mem_filter.mp ha
        have h2 := Finset.mem_filter.mp ha'
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact ((memM a').mp h2.2).2 a ((memM a).mp h1.2).1 (hs a h1.1 a' h2.1 h)
        · exact ((memM a).mp h1.2).2 a' ((memM a').mp h2.2).1 (hs a' h2.1 a h1.1 h)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcardM with h0 | h1
      · rw [hsplit, h0, Nat.cast_zero, mul_zero, sub_zero]
        have hsM : ∀ i ∈ s, i ∉ M := fun i hi hiM => by
          have h5 : i ∈ s.filter (fun i => i ∈ M) := Finset.mem_filter.mpr ⟨hi, hiM⟩
          rw [Finset.card_eq_zero.mp h0] at h5
          simp at h5
        have hsT : ∑ i ∈ s, d i = ∑ i ∈ s.filter (fun i => i ∈ T), d i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with h
          · rfl
          · have h5 : ¬ 0 < d i := fun h' => h ((memT i).mpr h')
            linarith [hd0 i]
        rw [hsT]
        rcases (s.filter (fun i => i ∈ T)).eq_empty_or_nonempty with hE | hNE
        · rw [hE, Finset.sum_empty]
          have hsing : IsQChain Q.rel {m0} := by
            intro i hi j hj hij
            rw [Finset.mem_singleton] at hi hj
            rw [hi, hj] at hij
            exact absurd hij (lt_irrefl _)
          have h5 := hd {m0} hsing
          rw [Finset.sum_singleton] at h5
          linarith
        · obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image (s.filter (fun i => i ∈ T)) id hNE
          have hxle : ∀ j ∈ s.filter (fun i => i ∈ T), x ≤ j := fun j hj => hxmin j hj
          have hx' := Finset.mem_filter.mp hx
          obtain ⟨m, hmM, hmx⟩ := hbelow x hx'.2
          have hQmx : Q.rel m x := by
            rcases hmx with h | h
            · rw [h] at hmM
              exact absurd hmM (hsM x hx'.1)
            · exact h
          have hmnot : m ∉ s.filter (fun i => i ∈ T) := fun h => hsM m (Finset.mem_filter.mp h).1 hmM
          have hch : IsQChain Q.rel (insert m (s.filter (fun i => i ∈ T))) := by
            intro i hi j hj hij
            rw [Finset.mem_insert] at hi hj
            rcases hi with hi | hi <;> rcases hj with hj | hj
            · rw [hi, hj] at hij
              exact absurd hij (lt_irrefl _)
            · rw [hi]
              by_cases hjx : j = x
              · rw [hjx]
                exact hQmx
              · have hxj : x < j := lt_of_le_of_ne (hxle j hj) (Ne.symm hjx)
                exact Q.trans m x j hQmx (hs x hx'.1 j (Finset.mem_filter.mp hj).1 hxj)
            · rw [hj] at hij
              have h5 : m < i := lt_of_lt_of_le (Q.fwd m x hQmx) (hxle i hi)
              exact absurd (lt_trans hij h5) (lt_irrefl _)
            · exact hs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
          have h5 := hd _ hch
          rw [Finset.sum_insert hmnot] at h5
          have h6 := hmin0 m hmM
          linarith
      · rw [hsplit, h1, Nat.cast_one, mul_one]
        have h5 := hd s hs
        linarith
    have hIH := ih d' (c - d m0) hcard' hd'0 hdc'
    have hsum : ∑ i, d i * b i = ∑ i, d' i * b i + d m0 * ∑ i ∈ M, b i := by
      rw [Finset.mul_sum, ← Finset.univ_inter M, ← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd']
      dsimp only
      split_ifs <;> ring
    have hδM := mul_le_mul_of_nonneg_left hMb hδ.le
    linarith

theorem packing (Q : FwdOrder N) (_hQ : HasOrderCompl Q) (d b : Fin N → ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hb0 : ∀ i, 0 ≤ b i)
    (hd : ∀ s, IsQChain Q.rel s → ∑ i ∈ s, d i ≤ 1)
    (hb : ∀ s, IsQChain (compl Q.rel) s → ∑ i ∈ s, b i ≤ 1) :
    ∑ i, d i * b i ≤ 1 :=
  packing_aux Q b hb0 hb _ d 1 (le_refl _) hd0 hd

/-- **Jensen step**: `obj p d + obj p b ≥ H p − P log(Σ_{supp} d_i b_i)`.
Informal: with weights `p_i/P`, concavity of `log` gives `Σ (p_i/P) log(d_i b_i P/p_i) ≤ log Σ d_i b_i`. -/
theorem jensen_lower (p : Mass N) (hp : ∀ i, 0 ≤ p i) (hP : 0 < total p) (d b : Fin N → ℝ)
    (hd : ∀ i, 0 < p i → 0 < d i) (hb : ∀ i, 0 < p i → 0 < b i) :
    H p - total p * Real.log (∑ i ∈ univ.filter (fun i => 0 < p i), d i * b i) ≤ obj p d + obj p b := by
  set F := univ.filter (fun i => 0 < p i)
  set W := ∑ i ∈ F, d i * b i
  have hPne := hP.ne'
  have sumF : ∀ f : Fin N → ℝ, (∀ i, f i ≠ 0 → 0 < p i) → ∑ i ∈ F, f i = ∑ i, f i := fun f hf =>
    Finset.sum_filter_of_ne fun i _ h => hf i h
  have pos_of_ne : ∀ i, p i ≠ 0 → 0 < p i := fun i h => lt_of_le_of_ne (hp i) (Ne.symm h)
  have hSp : ∑ i ∈ F, p i = total p := sumF p pos_of_ne
  have hmulne : ∀ (f : Fin N → ℝ) i, p i * f i ≠ 0 → 0 < p i := fun f i h =>
    pos_of_ne i (fun h0 => h (by rw [h0, zero_mul]))
  -- W > 0 (the support is nonempty since P > 0)
  have hne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : total p = 0 := by rw [← hSp, h, Finset.sum_empty]
    exact hPne this
  have hW : 0 < W := Finset.sum_pos (fun i hi => mul_pos (hd i (Finset.mem_filter.mp hi).2)
    (hb i (Finset.mem_filter.mp hi).2)) hne
  have hWne := hW.ne'
  -- pointwise: p log(d b P / (p W)) ≤ d b P / W - p
  have hpt : ∀ i ∈ F, p i * Real.log (d i) + p i * Real.log (b i) + p i * Real.log (total p) -
      p i * Real.log (p i) - p i * Real.log W ≤ d i * b i * total p / W - p i := by
    intro i hi
    have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
    have hdi := hd i hpi
    have hbi := hb i hpi
    have hx : 0 < d i * b i * total p / (p i * W) :=
      div_pos (mul_pos (mul_pos hdi hbi) hP) (mul_pos hpi hW)
    have h1 := Real.log_le_sub_one_of_pos hx
    have e1 : Real.log (d i * b i * total p / (p i * W)) =
        Real.log (d i) + Real.log (b i) + Real.log (total p) - Real.log (p i) - Real.log W := by
      rw [Real.log_div (mul_pos (mul_pos hdi hbi) hP).ne' (mul_pos hpi hW).ne',
        Real.log_mul (mul_pos hdi hbi).ne' hPne, Real.log_mul hdi.ne' hbi.ne',
        Real.log_mul hpi.ne' hWne]
      ring
    have hpne := hpi.ne'
    have e2 : p i * (d i * b i * total p / (p i * W) - 1) = d i * b i * total p / W - p i := by
      field_simp
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
    rw [e2] at h2
    nlinarith [h2]
  have hsum := Finset.sum_le_sum hpt
  have hR : ∑ i ∈ F, (d i * b i * total p / W - p i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hSp]
    show W * total p / W - total p = 0
    field_simp
    ring
  -- rewrite the left side of hsum
  have hL : ∑ i ∈ F, (p i * Real.log (d i) + p i * Real.log (b i) + p i * Real.log (total p) -
      p i * Real.log (p i) - p i * Real.log W) =
      ∑ i, p i * Real.log (d i) + ∑ i, p i * Real.log (b i) + total p * Real.log (total p) -
      ∑ i, p i * Real.log (p i) - total p * Real.log W := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hSp, sumF _ (hmulne _), sumF _ (hmulne _),
      sumF _ (hmulne _)]
  rw [hL, hR] at hsum
  unfold H obj
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  linarith

/-- The optimiser and its stationarity vector together have objective exactly `H p`
(`d_i q_i = p_i/P` on the support). -/
lemma obj_stationary_sum (p : Mass N) (hp : ∀ i, 0 ≤ p i) (hP : 0 < total p) (d : Fin N → ℝ)
    (hdpos : ∀ i, 0 < p i → 0 < d i) :
    obj p d + obj p (fun i => if 0 < p i then p i / (total p * d i) else 0) = H p := by
  have hS : obj p d + obj p (fun i => if 0 < p i then p i / (total p * d i) else 0) =
      ∑ i, (p i * Real.log (total p) - p i * Real.log (p i)) := by
    unfold obj
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hp i).eq_or_lt with h0 | hpi
    · rw [← h0]
      ring
    · simp only [if_pos hpi]
      rw [Real.log_div hpi.ne' (mul_pos hP (hdpos i hpi)).ne', Real.log_mul hP.ne' (hdpos i hpi).ne']
      ring
  rw [hS, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold H
  rfl

/-- **Lemma 2 / equation (2)**: CKLMS entropy splitting, proved.
Informal: `≥` from `packing` and `jensen_lower`; `≤` because the optimiser `d` and the vector from
`stationarity` satisfy `d_i q_i = p_i/P`, which gives equality in Jensen. Zero total mass: both sides are
zero. -/
theorem cklms : CKLMS N := by
  intro Q hQ p hp
  rcases (Finset.sum_nonneg (fun i _ => hp i) : 0 ≤ total p).eq_or_lt with hP0 | hP
  · have hz : ∀ i, p i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp hP0.symm i (Finset.mem_univ i)
    have hobj0 : ∀ d, obj p d = 0 := fun d => by
      unfold obj
      simp [hz]
    have hE0 : ∀ R : Fin N → Fin N → Prop, E R p = 0 := fun R => by
      obtain ⟨d, hd⟩ := feasible_nonempty R p
      apply le_antisymm
      · have h1 := E_le_obj R p hp d hd
        rw [hobj0] at h1
        exact h1
      · unfold E
        apply le_csInf ⟨obj p d, Set.mem_image_of_mem _ hd⟩
        rintro _ ⟨d', hd', rfl⟩
        exact obj_nonneg R p hp d' hd'
    have hH0 : H p = 0 := by
      have ht : total p = 0 := hP0.symm
      unfold H
      rw [ht]
      simp [hz]
    simp [hE0, hH0]
  · replace hP : 0 < total p := hP
    obtain ⟨d, hdopt⟩ := exists_optimizer Q.rel p hp
    obtain ⟨b, hbopt⟩ := exists_optimizer (compl Q.rel) p hp
    obtain ⟨⟨hd0, hdpos, hdch⟩, hdE⟩ := id hdopt
    obtain ⟨⟨hb0, hbpos, hbch⟩, hbE⟩ := id hbopt
    apply le_antisymm
    · have hst := stationarity Q hQ p hp hP d hdopt
      have h1 := E_le_obj (compl Q.rel) p hp _ hst
      have hk := obj_stationary_sum p hp hP d hdpos
      rw [← hdE]
      linarith
    · have hpack := packing Q hQ d b hd0 hb0 hdch hbch
      have hj := jensen_lower p hp hP d b hdpos hbpos
      have hex : ∃ i, 0 < p i := by
        by_contra h
        push Not at h
        have h2 : total p ≤ 0 := Finset.sum_nonpos fun i _ => h i
        linarith
      obtain ⟨i0, hi0⟩ := hex
      have hWpos : 0 < ∑ i ∈ univ.filter (fun i => 0 < p i), d i * b i :=
        Finset.sum_pos (fun i hi => mul_pos (hdpos i (Finset.mem_filter.mp hi).2)
          (hbpos i (Finset.mem_filter.mp hi).2)) ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
      have hW1 : ∑ i ∈ univ.filter (fun i => 0 < p i), d i * b i ≤ 1 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (hd0 i) (hb0 i))) hpack
      have hlog := Real.log_nonpos hWpos.le hW1
      have hm : total p * Real.log (∑ i ∈ univ.filter (fun i => 0 < p i), d i * b i) ≤ 0 := by
        nlinarith [hP, hlog]
      rw [← hdE, ← hbE]
      linarith

/-- The complement's optimiser is `q_i = p_i/(P d_i)` (used to build the tilings in M2). -/
theorem optimizer_compl (Q : FwdOrder N) (hQ : HasOrderCompl Q) (p : Mass N) (hp : ∀ i, 0 ≤ p i)
    (hP : 0 < total p) (d : Fin N → ℝ) (hd : IsOptimizer Q.rel p d) :
    IsOptimizer (compl Q.rel) p (fun i => if 0 < p i then p i / (total p * d i) else 0) := by
  obtain ⟨⟨_, hdpos, _⟩, hdE⟩ := id hd
  have hc := cklms Q hQ p hp
  have hk := obj_stationary_sum p hp hP d hdpos
  unfold IsOptimizer
  refine ⟨stationarity Q hQ p hp hP d hd, ?_⟩
  linarith

end LohBlueprint

-- ===== Grid =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

/-- A finite weighted grid. -/
structure Grid where
  R : ℕ
  C : ℕ
  dx : Fin R → ℝ
  dy : Fin C → ℝ
  a : Fin R → Fin C → ℝ
  dx_pos : ∀ i, 0 < dx i
  dy_pos : ∀ j, 0 < dy j
  a_nonneg : ∀ i j, 0 ≤ a i j

namespace Grid

variable (G : Grid)

/-- Occupied cell. -/
def Occ (c : Fin G.R × Fin G.C) : Prop := 0 < G.a c.1 c.2

/-- Both conditional margins equal one: row `i` carries mass `dx i`, column `j` mass `dy j`. -/
def Margins1 : Prop := (∀ i, ∑ j, G.a i j = G.dx i) ∧ (∀ j, ∑ i, G.a i j = G.dy j)

/-- Side length `m` (equal on both axes under `Margins1`). -/
def side : ℝ := ∑ i, G.dx i

/-- Inverse density of a cell: area / mass. -/
def invDensity (c : Fin G.R × Fin G.C) : ℝ := G.dx c.1 * G.dy c.2 / G.a c.1 c.2

/-- Cumulative mass of the cells with row index `< i` and column index `< j` (vertex function `F`). -/
def cum (i j : ℕ) : ℝ := ∑ r : Fin G.R, ∑ c : Fin G.C, if r.val < i ∧ c.val < j then G.a r c else 0

/-- Vertex coordinates. -/
def X (i : ℕ) : ℝ := ∑ r : Fin G.R, if r.val < i then G.dx r else 0
def Y (j : ℕ) : ℝ := ∑ c : Fin G.C, if c.val < j then G.dy c else 0

end Grid

/-- A processing order of a grid: an injective rank on cells. -/
structure Processing (G : Grid) where
  rank : Fin G.R × Fin G.C → ℕ
  inj : Function.Injective rank

namespace Processing

variable {G : Grid} (π : Processing G)

/-- **Coordinatewise precedence**: a cell weakly before another in both indices is processed earlier. -/
def Precedence : Prop :=
  ∀ c c', G.Occ c → G.Occ c' → c ≠ c' → c.1 ≤ c'.1 → c.2 ≤ c'.2 → π.rank c < π.rank c'

/-- Mass of row `i` processed strictly before time `t`. -/
def rowDone (t : ℕ) (i : Fin G.R) : ℝ := ∑ j, if π.rank (i, j) < t then G.a i j else 0
/-- Mass of column `j` processed strictly before time `t`. -/
def colDone (t : ℕ) (j : Fin G.C) : ℝ := ∑ i, if π.rank (i, j) < t then G.a i j else 0

/-- **Monotone conditional progress**: at every time, the processed conditional masses are
nonincreasing in the row index and in the column index. -/
def Progress : Prop :=
  ∀ t, (∀ i i' : Fin G.R, i ≤ i' → π.rowDone t i' / G.dx i' ≤ π.rowDone t i / G.dx i) ∧
       (∀ j j' : Fin G.C, j ≤ j' → π.colDone t j' / G.dy j' ≤ π.colDone t j / G.dy j)

/-- A **birth**: an occupied cell processed first in its row and first in its column. -/
def IsBirth (c : Fin G.R × Fin G.C) : Prop :=
  G.Occ c ∧ (∀ j, G.Occ (c.1, j) → π.rank c ≤ π.rank (c.1, j)) ∧
            (∀ i, G.Occ (i, c.2) → π.rank c ≤ π.rank (i, c.2))

/-- Sum of inverse densities over all births. -/
def birthSum : ℝ := ∑ c ∈ univ.filter (fun c => π.IsBirth c), G.invDensity c

end Processing

end LohBlueprint
