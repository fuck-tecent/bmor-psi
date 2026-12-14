import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part001IntegerHeight
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part053Minimum

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Slopes
section

/-! # Discrete convex polygons

A discrete maximum principle and slope calculus for the lower
polygon. `IsLowerPolygon.maximal` verifies that the polygon predicate
indeed means lower convex envelope.
Positive-part sum as support function. Some consequences
for box spans.

Also bounds for sums over index sets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Finset

variable {γ β : ℕ → ℝ} {n k : ℕ} {s : ℝ}

/-! ## Ordinates -/

@[simp] lemma ordinate_zero (γ : ℕ → ℝ) : ordinate γ 0 = 0 := by simp [ordinate]

lemma ordinate_succ (γ : ℕ → ℝ) (i : ℕ) :
    ordinate γ (i+1) = ordinate γ i + γ i :=
  sum_range_succ _ _

lemma ordinate_eq_fin (γ : ℕ → ℝ) (k : ℕ) :
    ordinate γ k = ∑ i : Fin k, γ i :=
  (Fin.sum_univ_eq_sum_range γ k).symm

lemma ordinate_injective {n : ℕ}
    (h : ∀ k ≤ n, ordinate γ k = ordinate β k) {i : ℕ} (hi : i < n) : γ i = β i := by
  have hx := h (i+1) hi
  rwa [ordinate_succ, ordinate_succ, h i hi.le, add_right_inj] at hx

/-- The maximum vertical difference with a convex comparison
function occurs at a vertex. -/
lemma exists_vertex_max (γ : ℕ → ℝ) {f : ℕ → ℝ}
    (hf : MonotoneOn (fun i => f (i+1) - f i) (Set.Iio n)) :
    ∃ k, IsVertex n γ k ∧ ∀ i ≤ n, f i - ordinate γ i ≤ f k - ordinate γ k := by
  let g i := f i - ordinate γ i
  obtain ⟨j,hj,hmax⟩ := (range (n+1)).exists_max_image g ⟨0,by simp⟩
  let S := (range (n+1)).filter fun i => g i = g j
  have hS : S.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  let k := S.min' hS
  have hk : k ∈ S := min'_mem S hS
  obtain ⟨hkr,hg⟩ := mem_filter.mp hk
  have hle := mem_range.mp hkr
  have hmg (i) (hi : i ≤ n) : g i ≤ g k :=
    (hmax i (mem_range.mpr (by omega))).trans hg.ge
  refine ⟨k, ⟨by omega, ?_⟩, hmg⟩
  by_cases hz : k = 0
  · exact .inl hz
  right
  by_cases hn : k = n
  · exact .inl hn
  right
  have h0 : g (k-1) < g k := by
    refine lt_of_le_of_ne (hmg _ (by omega)) fun he => ?_
    have hm : k-1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),he.trans hg⟩
    have : k ≤ k-1 := S.min'_le _ hm
    omega
  have h1 := hmg (k+1) (by omega)
  have h2 : f (k-1+1) - f (k-1) ≤ f (k+1) - f k :=
    hf (show k-1 < n by omega) (show k < n by omega) (by omega)
  unfold g at h0 h1
  have hh := ordinate_succ γ (k-1)
  rw [show k-1+1 = k by omega] at hh h2
  rw [ordinate_succ] at h1
  linarith only [h0,h1,h2,hh]

lemma ordinate_le (hb : MonotoneOn β (Set.Iio n))
    (h : ∀ k, IsVertex n γ k → ordinate β k ≤ ordinate γ k) {i} (hi : i ≤ n) :
    ordinate β i ≤ ordinate γ i := by
  obtain ⟨k,hk,hm⟩ := exists_vertex_max γ (n := n) (f := ordinate β) (by
    simpa [ordinate_succ] using hb)
  exact sub_nonpos.mp ((hm i hi).trans (sub_nonpos.mpr (h k hk)))

lemma IsLowerPolygon.maximal {K d : Type} [Field K] [Fintype d]
    {c : Submodule K (d → K) → ℝ} (h : IsLowerPolygon c γ)
    {f : ℕ → ℝ}
    (hf : MonotoneOn (fun i => f (i+1) - f i) (Set.Iio (Fintype.card d)))
    (hle : ∀ W : Submodule K (d → K), f (Module.finrank K W) ≤ c W) {k} (hk : k ≤ Fintype.card d) :
    f k ≤ ordinate γ k := by
  obtain ⟨j,hj,hm⟩ := exists_vertex_max γ hf
  obtain ⟨W,hW,e⟩ := h.attains hj
  exact sub_nonpos.mp ((hm k hk).trans (sub_nonpos.mpr (by rw [← e, ← hW]; exact hle W)))

/-! ## Slope thresholds -/

lemma numSlopesLE_le (n) (γ) (s) : numSlopesLE n γ s ≤ n := by
  unfold numSlopesLE
  exact (card_filter_le ..).trans (card_range _).le

lemma lt_numSlopesLE (h : MonotoneOn γ (Set.Iio n)) {i} :
    i < numSlopesLE n γ s ↔ i < n ∧ γ i ≤ s := by
  let S := (range n).filter (γ · ≤ s)
  constructor
  · intro hi
    have hi' := hi.trans_le (numSlopesLE_le ..)
    refine ⟨hi', le_of_not_gt (fun hgt => ?_)⟩
    have : S ⊆ range i := by
      intro j hj
      obtain ⟨hn,hj⟩ := mem_filter.mp hj
      exact mem_range.mpr (lt_of_not_ge fun hji =>
        hgt.not_ge ((h hi' (mem_range.mp hn) hji).trans hj))
    exact hi.not_ge ((card_le_card this).trans (card_range _).le)
  · rintro ⟨hi,hγ⟩
    have : range (i+1) ⊆ S := by
      intro j hj
      have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hn := hji.trans_lt hi
      exact mem_filter.mpr ⟨mem_range.mpr hn, (h hn hi hji).trans hγ⟩
    exact (card_range _).ge.trans (card_le_card this)

lemma numSlopesLE_eq_iff (h : MonotoneOn γ (Set.Iio n)) (hk : k ≤ n) :
    numSlopesLE n γ s = k ↔ (∀ i < n, γ i ≤ s ↔ i < k) := by
  constructor
  · rintro rfl i hi
    rw [lt_numSlopesLE h, and_iff_right hi]
  · intro hi
    have he : (range n).filter (γ · ≤ s) = range k := by
      ext i
      simp only [mem_filter, mem_range]
      by_cases h' : i < n
      · exact (and_iff_right h').trans (hi i h')
      · exact iff_of_false (fun h'' => h' h''.1) (fun h'' => h' (h''.trans_le hk))
    rw [numSlopesLE, he, card_range]

lemma numSlopesLE_vertex (h : MonotoneOn γ (Set.Iio n)) (s) :
    IsVertex n γ (numSlopesLE n γ s) := by
  have hk := numSlopesLE_le n γ s
  refine ⟨hk, ?_⟩
  by_cases hz : numSlopesLE n γ s = 0
  · exact .inl hz
  right
  rcases hk.eq_or_lt with he | hn
  · exact .inl he
  right
  exact lt_of_le_of_lt ((lt_numSlopesLE (s := s) h).mp (by omega)).2
    (lt_of_not_ge fun h' => lt_irrefl _ ((lt_numSlopesLE h).mpr ⟨hn,h'⟩))

lemma IsVertex.exists_cut (h : IsVertex n γ k) (hm : MonotoneOn γ (Set.Iio n)) :
    ∃ s, numSlopesLE n γ s = k := by
  obtain ⟨hk,hv⟩ := h
  by_cases hz : k = 0
  · subst k
    obtain ⟨s,hs⟩ := exists_lt (γ 0)
    exact ⟨s,(numSlopesLE_eq_iff hm hk).mpr fun i hi =>
      iff_of_false (hs.trans_le (hm ((Nat.zero_le i).trans_lt hi) hi (Nat.zero_le _))).not_ge
        (Nat.not_lt_zero _)⟩
  have hpos : k - 1 < n := by omega
  refine ⟨γ (k - 1),(numSlopesLE_eq_iff hm hk).mpr fun i hi => ?_⟩
  constructor
  · intro hi'
    by_contra! hk'
    have hkn := hk'.trans_lt hi
    exact ((hv.resolve_left hz).resolve_left hkn.ne).not_ge ((hm hkn hi hk').trans hi')
  · exact fun _ => hm hi hpos (by omega)

/-- Gap on the right of a threshold (including thresholds hitting slopes). -/
lemma gap_after (γ : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    ∃ u, s < u ∧ ∀ i < n, s < γ i → u ≤ γ i := by
  let S := (range n).filter (fun i => s < γ i)
  by_cases h : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := S.exists_min_image γ h
    exact ⟨γ j,(mem_filter.mp hj).2, fun i hi hi' =>
      hmin i (mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩)⟩
  · obtain ⟨u,hu⟩ := exists_gt s
    exact ⟨u,hu,fun i hi hi' => False.elim (h ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩)⟩

/-! ## Support function -/

def posSum (γ : ℕ → ℝ) (n : ℕ) (s : ℝ) := ∑ i ∈ range n, max (s - γ i) 0

private lemma threshold_sum (γ : ℕ → ℝ) (s : ℝ) (hk : k ≤ n) :
    s * k - ordinate γ k =
      ∑ i ∈ range n, if i < k then s - γ i else 0 := by
  have : (range n).filter (· < k) = range k := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [← sum_filter, this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm]
  rfl

private lemma threshold_le (γ : ℕ → ℝ) (s : ℝ) (i k : ℕ) :
    (if i < k then s - γ i else 0) ≤ max (s - γ i) 0 := by
  split
  · exact le_max_left ..
  · exact le_max_right ..

lemma le_posSum (γ : ℕ → ℝ) (s : ℝ) (hk : k ≤ n) :
    s * k - ordinate γ k ≤ posSum γ n s := by
  rw [threshold_sum _ _ hk]
  exact sum_le_sum fun i _ => threshold_le ..

lemma eq_posSum_iff (hk : k ≤ n) :
    s * k - ordinate γ k = posSum γ n s ↔
      ∀ i < n, if i < k then γ i ≤ s else s ≤ γ i := by
  rw [threshold_sum _ _ hk, posSum, sum_eq_sum_iff_of_le (fun i _ => threshold_le ..)]
  simp only [mem_range]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  split <;> rw [eq_comm] <;> simp

lemma posSum_eq (h : MonotoneOn γ (Set.Iio n)) (s : ℝ) :
    posSum γ n s = s * numSlopesLE n γ s - ordinate γ (numSlopesLE n γ s) := by
  symm
  rw [eq_posSum_iff (numSlopesLE_le ..)]
  intro i hi
  split
  · exact ((lt_numSlopesLE h).mp ‹_›).2
  · exact le_of_not_ge fun hs => (by assumption : ¬ _) ((lt_numSlopesLE h).mpr ⟨hi,hs⟩)

section
open Module

variable {K d : Type} [Field K] [Fintype d] {c : Submodule K (d → K) → ℝ}
  {W U : Submodule K (d → K)}

lemma dim_le (W : Submodule K (d → K)) : finrank K W ≤ Fintype.card d :=
  W.finrank_le.trans (finrank_fintype_fun_eq_card K).le

omit [Fintype d] in
lemma IsLargest.unique (h : IsLargest c s W) (h' : IsLargest c s U) : W = U :=
  let e := le_antisymm (h'.le W) (h.le U)
  le_antisymm (h'.greatest e) (h.greatest e.symm)

lemma score_le_posSum (h : ordinate γ (finrank K W) ≤ c W) (s : ℝ) :
    score c s W ≤ posSum γ (Fintype.card d) s :=
  le_trans (sub_le_sub_left h _) (le_posSum _ _ (dim_le W))

lemma of_score_eq_posSum (h : ordinate γ (finrank K W) ≤ c W)
    (he : score c s W = posSum γ (Fintype.card d) s) :
    c W = ordinate γ (finrank K W) ∧
    (∀ i < finrank K W, γ i ≤ s) ∧
    (∀ i < Fintype.card d, finrank K W ≤ i → s ≤ γ i) := by
  have heq : c W = ordinate γ (finrank K W) := by
    unfold score at he
    linarith [le_posSum γ s (dim_le W)]
  rw [score, heq, eq_posSum_iff (dim_le W)] at he
  exact ⟨heq, fun i hi => by simpa [hi] using he i (hi.trans_le (dim_le W)),
    fun i hi hle => by simpa [hle.not_gt] using he i hi⟩

lemma IsLowerPolygon.score_max (h : IsLowerPolygon c γ) (s : ℝ) :
    IsGreatest (Set.range (score c s)) (posSum γ (Fintype.card d) s) := by
  constructor
  · obtain ⟨W,hW,hc⟩ := h.attains (numSlopesLE_vertex h.mono s)
    exact ⟨W, by rw [score, hW, hc, posSum_eq h.mono]⟩
  · rintro _ ⟨U,rfl⟩
    exact score_le_posSum (h.le U) s

/-- A unique maximizer means s is off all slopes. -/
lemma IsLowerPolygon.slope_ne_of_unique (h : IsLowerPolygon c γ)
    (hu : ∀ U, W ≠ U → score c s U < score c s W)
    (i : ℕ) (hi : i < Fintype.card d) : γ i ≠ s := by
  intro he
  -- right endpoint gives dim W > i. enforce left endpoint by perturbing s down.
  have hdim (r : ℝ) (hr : r ≤ s)
      (hg : ∀ j < Fintype.card d, γ j < s → γ j ≤ r) :
      finrank K W = numSlopesLE (Fintype.card d) γ r := by
    obtain ⟨U,hU,hc⟩ := h.attains (numSlopesLE_vertex h.mono r)
    have hscore : score c s U = posSum γ (Fintype.card d) s := by
      rw [score, hc, hU, eq_posSum_iff (numSlopesLE_le ..)]
      intro j hj
      split
      · exact ((lt_numSlopesLE h.mono).mp ‹_›).2.trans hr
      · rename_i hk
        exact le_of_not_gt fun hlt => hk ((lt_numSlopesLE h.mono).mpr ⟨hj,hg _ hj hlt⟩)
    have : W = U := by
      by_contra hne
      exact (hu U hne).not_ge ((score_le_posSum (h.le W) s).trans hscore.ge)
    rwa [this]
  have hlt : i < finrank K W := by
    rw [hdim s le_rfl (fun _ _ hl => hl.le)]
    exact (lt_numSlopesLE h.mono).mpr ⟨hi,he.le⟩
  obtain ⟨u, hs, hg⟩ := gap_after (fun i => -γ i) (Fintype.card d) (-s)
  have hr : -u < s := by linarith
  rw [hdim (-u) hr.le (fun j hj hl => by linarith [hg j hj (neg_lt_neg hl)]),
    lt_numSlopesLE h.mono, he] at hlt
  exact hr.not_ge hlt.2

end

open Filter

namespace BoxData.Conclusions

variable {S : Finset Nat.Primes} {d : Type} [Fintype d] {B : BoxData S d}
  {W : Submodule ℚ (d → ℚ)}

/-- Every maximizing space is within the span from slightly expanded
infinity bounds (even after a small tightening of all bounds). -/
lemma span_of_max (h : B.Conclusions) (hw : ∀ U, score B.cost s U ≤ score B.cost s W)
    {r : ℝ} (hr : s < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, W ≤ Submodule.span ℚ (cast '' B.box H r (-δ)) := by
  obtain ⟨_, _, hf, _⟩ := h.polygon
  obtain ⟨U,hU⟩ := hf s
  have hle := hU.greatest (le_antisymm (hU.le W) (hw U))
  obtain ⟨δ,hδ,he⟩ := hU.lower r (fun _ _ hi => hi.trans_lt hr)
  exact ⟨δ,hδ,he.mono fun _ hx => hle.trans hx⟩

/-- At a unique maximizer no expansion is necessary. -/
lemma span_of_unique (h : B.Conclusions) (hw : ∀ U, U ≠ W → score B.cost s U < score B.cost s W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, W ≤ Submodule.span ℚ (cast '' B.box H s (-δ)) := by
  obtain ⟨γ,hp,hf,_⟩ := h.polygon
  obtain ⟨U,hU⟩ := hf s
  have : U = W := by_contra fun hne => (hw U hne).not_ge (hU.le W)
  subst U
  exact hU.lower s (fun i hi hle =>
    hle.lt_of_ne (hp.slope_ne_of_unique (fun U hne => hw U (Ne.symm hne)) i hi))

end BoxData.Conclusions

/-! ## Sums over index sets -/

variable {d : Type} [Fintype d]

/-- Initial segment of d w.r.t. numbering e. -/
def initialFinset (e : d ≃ Fin n) (k : ℕ) : Finset d :=
  univ.filter (fun i => (e i).val < k)

@[simp] lemma mem_initialFinset {e : d ≃ Fin n} {i : d} :
    i ∈ initialFinset e k ↔ (e i).val < k := by simp [initialFinset]

lemma sum_initialFinset (e : d ≃ Fin n) (γ : ℕ → ℝ) (hk : k ≤ n) :
    ∑ i ∈ initialFinset e k, γ (e i) = ordinate γ k := by
  unfold ordinate
  refine sum_bij (fun i _ => (e i).val)
    (fun _ hi => mem_range.mpr (mem_initialFinset.mp hi))
    (fun _ _ _ _ hij => e.injective (Fin.ext hij)) ?_ (fun _ _ => rfl)
  intro j hj
  have hj := mem_range.mp hj
  exact ⟨e.symm ⟨j,hj.trans_le hk⟩, by simpa, by simp⟩

lemma card_initialFinset (e : d ≃ Fin n) (hk : k ≤ n) :
    (initialFinset e k).card = k := by
  simpa [ordinate] using sum_initialFinset e (fun _ => 1) hk

lemma sum_gap_of_ne_initial (h : MonotoneOn γ (Set.Iio n)) (e : d ≃ Fin n)
    {I : Finset d} (hI : I.card = k) (hne : I ≠ initialFinset e k) :
    k < n ∧ ordinate γ k + (γ k - γ (k-1)) ≤ ∑ i ∈ I, γ (e i) := by
  classical
  let J := initialFinset e k
  have hk : k ≤ n := by simpa [hI, Fintype.card_congr e] using I.card_le_univ
  have he : I.card = J.card := hI.trans (card_initialFinset e hk).symm
  have hd : (I \ J).Nonempty := sdiff_nonempty.mpr fun hsub =>
    hne (eq_of_subset_of_card_le hsub he.ge)
  have hn : k < n := by
    obtain ⟨i,hi⟩ := hd
    exact lt_of_le_of_lt (not_lt.mp (mt mem_initialFinset.mpr (mem_sdiff.mp hi).2)) (e i).isLt
  have hp := Nat.sub_le k 1
  have hlo : ∑ _i ∈ I \ J, γ k ≤ ∑ i ∈ I \ J, γ (e i) :=
    sum_le_sum fun i hi => h hn (e i).isLt
      (not_lt.mp (mt mem_initialFinset.mpr (mem_sdiff.mp hi).2))
  have hhi : ∑ i ∈ J \ I, γ (e i) ≤ ∑ _i ∈ J \ I, γ (k-1) :=
    sum_le_sum fun i hi => h (e i).isLt (hp.trans_lt hn)
      (by have := mem_initialFinset.mp (mem_sdiff.mp hi).1; omega)
  refine ⟨hn, ?_⟩
  rw [← le_sub_iff_add_le', ← sum_initialFinset e γ hk, ← sum_sdiff_sub_sum_sdiff]
  refine le_trans ?_ (sub_le_sub hlo hhi)
  rw [sum_const, sum_const, ← card_sdiff_comm he, ← smul_sub, nsmul_eq_mul]
  have hc : 1 ≤ ((I \ J).card : ℝ) := by exact_mod_cast card_pos.mpr hd
  exact le_mul_of_one_le_left (sub_nonneg.mpr (h (hp.trans_lt hn) hn hp)) hc

lemma ordinate_le_sum (h : MonotoneOn γ (Set.Iio n)) (e : d ≃ Fin n)
    {I : Finset d} (hI : I.card = k) :
    ordinate γ k ≤ ∑ i ∈ I, γ (e i) := by
  by_cases he : I = initialFinset e k
  · have hk : k ≤ n := by simpa [hI, Fintype.card_congr e] using I.card_le_univ
    rw [he, sum_initialFinset _ _ hk]
  · obtain ⟨hk,hl⟩ := sum_gap_of_ne_initial h e hI he
    exact le_trans (le_add_of_nonneg_right
      (sub_nonneg.mpr (h ((Nat.sub_le k 1).trans_lt hk) hk (Nat.sub_le k 1)))) hl

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Polygon
section

/-! # Convergence, polygons and subspaces

We study possible limits of normalized minima (profiles) and their
relation to subspace costs. In particular:

* Profile ordinates give lower bounds on costs.
* Stable hulls determine profile dimensions at cuts; existence
  of stable hulls at all cuts is equivalent to convergence.
* Convergence gives polygon and face space conclusions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

/-! ## Passing estimates to slopes -/

section
variable {X : Type*} {l : Filter X} {t : X → ℝ} {f g : X → ℝ} {a b : ℝ}

lemma slope_lt_eventually (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a)) (h : a < b) :
    ∀ᶠ x in l, f x < b * t x := by
  filter_upwards [hf.eventually (gt_mem_nhds h), ht.eventually (eventually_gt_atTop 0)]
    with x h hx
  exact (div_lt_iff₀ hx).mp h

lemma lt_slope_eventually (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a)) (h : b < a) :
    ∀ᶠ x in l, b * t x < f x := by
  filter_upwards [hf.eventually (lt_mem_nhds h), ht.eventually (eventually_gt_atTop 0)]
    with x h hx
  exact (lt_div_iff₀ hx).mp h

lemma slope_le [l.NeBot] (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a))
    (hg : Tendsto (fun x => g x / t x) l (𝓝 b))
    (C : ℝ) (h : ∀ᶠ x in l, f x ≤ g x + C) : a ≤ b := by
  have hu := hg.add (ht.const_div_atTop C)
  rw [add_zero] at hu
  refine le_of_tendsto_of_tendsto hf hu ?_
  filter_upwards [h, ht.eventually (eventually_ge_atTop 0)] with x h hx
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hx

lemma slope_congr (ht : Tendsto t l atTop)
    (hg : Tendsto (fun x => g x / t x) l (𝓝 b))
    (C : ℝ) (h : ∀ᶠ x in l, |f x - g x| ≤ C) :
    Tendsto (fun x => f x / t x) l (𝓝 b) := by
  have hs : Tendsto (fun x => f x / t x - g x / t x) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (ht.const_div_atTop C)
    filter_upwards [h, ht.eventually (eventually_ge_atTop 0)] with x h hx
    rw [norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg hx]
    exact div_le_div_of_nonneg_right h hx
  simpa only [sub_add_cancel, zero_add] using hs.add hg

lemma slope_linear (ht : Tendsto t l atTop) (b : ℝ) :
    Tendsto (fun x => b * t x / t x) l (𝓝 b) :=
  tendsto_const_nhds.congr'
    ((ht.eventually (eventually_gt_atTop 0)).mono
      fun _ hx => (mul_div_cancel_right₀ b hx.ne').symm)
lemma slope_ordinate {f : X → ℕ → ℝ} {α : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, Tendsto (fun x => f x i / t x) l (𝓝 (α i))) :
    Tendsto (fun x => ordinate (f x) k / t x) l (𝓝 (ordinate α k)) := by
  simp_rw [ordinate, Finset.sum_div]
  exact tendsto_finsetSum _ (fun i hi => h i (Finset.mem_range.mp hi))

end

namespace TestSystem

variable [Fintype d] {A : TestSystem S d} {t u : ℕ → ℝ} {α β γ : ℕ → ℝ}

lemma Profile.ordinate_limit (h : A.Profile t α) {k : ℕ} (hk : k ≤ Fintype.card d) :
    Tendsto (fun n => ordinate (A.minimum (t n)) k / t n) atTop (𝓝 (ordinate α k)) :=
  slope_ordinate fun i hi => h.tendsto i (hi.trans_le hk)

lemma Profile.comp (h : A.Profile t α) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    A.Profile (t ∘ φ) α :=
  ⟨h.times.comp hφ, fun i hi => (h.tendsto i hi).comp hφ, h.mono, h.sum⟩

variable [Gauge.MinkowskiLaws.{0,0}]

lemma profile_of_limits (ht : Tendsto t atTop atTop)
    (h : ∀ i < Fintype.card d, Tendsto (fun n => A.minimum (t n) i / t n) atTop (𝓝 (α i))) :
    A.Profile t α where
  times := ht
  tendsto := h
  mono := by
    intro i hi j hj hij
    refine le_of_tendsto_of_tendsto (h i hi) (h j hj) ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (A.minimum_mono (t n) hi hj hij) hn
  sum := by
    obtain ⟨C,hC⟩ := A.minsum
    refine tendsto_nhds_unique (slope_ordinate h) (slope_congr ht (slope_linear ht _) C ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact hC _ hn

lemma profile (A : TestSystem S d) (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α, A.Profile (t ∘ φ) α := by
  obtain ⟨C,_,hC⟩ := A.minimum_linear
  let f (n : ℕ) (i : Fin (Fintype.card d)) := A.minimum (t n) i.val / t n
  have hbd : ∀ᶠ n in atTop, f n ∈ Set.Icc (fun _ => -C) (fun _ => C) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
    have hp : 0 < t n := zero_lt_one.trans_le hn
    have hi (i) : |f n i| ≤ C := by
      unfold f
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      exact hC _ hn _ i.isLt
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
  obtain ⟨α,_,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq' hbd.frequently
  refine ⟨φ,hφ,fun i => if hi : i < Fintype.card d then α ⟨i,hi⟩ else 0,
    profile_of_limits (ht.comp hφ.tendsto_atTop) (fun i hi => ?_)⟩
  rw [dite_eq_left hi]
  exact tendsto_pi_nhds.mp h ⟨i,hi⟩

lemma exists_profile (A : TestSystem S d) : ∃ t α, A.Profile t α := by
  obtain ⟨_,_,α,h⟩ := A.profile tendsto_natCast_atTop_atTop
  exact ⟨_,α,h⟩

lemma HasLimits.profile (h : A.HasLimits γ) (ht : Tendsto t atTop atTop) :
    A.Profile t γ :=
  profile_of_limits ht fun i hi => (h i hi).comp ht

lemma HasLimits.mono (h : A.HasLimits γ) :
    MonotoneOn γ (Set.Iio (Fintype.card d)) :=
  (h.profile tendsto_natCast_atTop_atTop).mono

lemma limit_of_profiles {a : ℝ} {i} (hi : i < Fintype.card d)
    (h : ∀ t α, A.Profile t α → α i = a) :
    Tendsto (fun t => A.minimum t i / t) atTop (𝓝 a) := by
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨φ,_,α,hα⟩ := A.profile ht
  rw [← h _ _ hα]
  exact ⟨φ,hα.tendsto i hi⟩

lemma converges_of_profile_le
    (h : ∀ t u α β, A.Profile t α → A.Profile u β →
      ∀ i < Fintype.card d, α i ≤ β i) :
    A.Converges := by
  obtain ⟨t,α,hα⟩ := A.exists_profile
  exact ⟨α,fun i hi => limit_of_profiles hi fun _ _ hβ =>
    le_antisymm (h _ _ _ _ hβ hα i hi) (h _ _ _ _ hα hβ i hi)⟩

lemma divergence (A : TestSystem S d) (h : ¬ A.Converges) :
    ∃ (t u : ℕ → ℝ) (α β : ℕ → ℝ) (k : ℕ),
      A.Profile t α ∧ A.Profile u β ∧
      0 < k ∧ k < Fintype.card d ∧ α (k - 1) < α k ∧ ordinate α k < ordinate β k := by
  by_contra hc
  apply h
  have hle {t u α β} (hp : A.Profile t α) (hq : A.Profile u β)
      {i} (hi : i ≤ Fintype.card d) : ordinate β i ≤ ordinate α i := by
    refine ordinate_le hq.mono (fun k hv => ?_) hi
    by_cases hz : k = 0
    · simp [hz]
    by_cases hn : k = Fintype.card d
    · rw [hn, hp.sum, hq.sum]
    exact le_of_not_gt fun hlt => hc ⟨t,u,α,β,k,hp,hq,Nat.pos_of_ne_zero hz,
      lt_of_le_of_ne hv.1 hn, (hv.2.resolve_left hz).resolve_left hn, hlt⟩
  exact converges_of_profile_le fun _ _ _ _ hp hq _ hi =>
    (ordinate_injective (fun k hk => le_antisymm (hle hq hp hk) (hle hp hq hk)) hi).le

/-! ## Data points -/

variable {U : Submodule K (d → K)}

lemma Profile.le_restrict (h : A.Profile t α)
    (hr : (A.restrict U).Profile t β) {i} (hi : i < finrank K U) :
    α i ≤ β i := by
  obtain ⟨C,hC⟩ := A.minimum_le_restrict U
  refine slope_le h.times (h.tendsto i (hi.trans_le (dim_le U)))
    (hr.tendsto i (by rwa [Fintype.card_fin])) C ?_
  filter_upwards [h.times.eventually (eventually_ge_atTop 0)] with n hn
  exact hC _ hn i hi

lemma Profile.le_cost (h : A.Profile t α) (U : Submodule K (d → K)) :
    ordinate α (finrank K U) ≤ A.cost U := by
  obtain ⟨φ,hφ,β,hr⟩ := (A.restrict U).profile h.times
  rw [← cost_restrict, ← hr.sum, Fintype.card_fin]
  exact Finset.sum_le_sum fun _ hi =>
    (h.comp hφ.tendsto_atTop).le_restrict hr (Finset.mem_range.mp hi)

lemma Profile.first_bound (h : A.Profile t α) (U : Submodule K (d → K))
    (hu : 0 < finrank K U) :
    α 0 ≤ A.cost U / finrank K U := by
  rw [le_div_iff₀' (by exact_mod_cast hu : (0:ℝ) < finrank K U)]
  have he : (∑ _i ∈ Finset.range (finrank K U), α 0) =
      (finrank K U : ℝ) * α 0 := by simp
  rw [← he]
  refine le_trans ?_ (h.le_cost U)
  refine Finset.sum_le_sum fun i hi => h.mono (show 0 < _ from hu.trans_le (dim_le U))
    (show i < _ from (Finset.mem_range.mp hi).trans_le (dim_le U)) (Nat.zero_le i)

lemma HasLimits.le_cost (h : A.HasLimits γ) (U : Submodule K (d → K)) :
    ordinate γ (finrank K U) ≤ A.cost U :=
  (h.profile tendsto_natCast_atTop_atTop).le_cost U

lemma HasLimits.restrict (h : A.HasLimits γ)
    (hu : A.cost U = ordinate γ (finrank K U)) :
    (A.restrict U).HasLimits γ := by
  intro i hi
  refine limit_of_profiles hi fun t β hr => ?_
  have he : ordinate γ (finrank K U) = ordinate β (finrank K U) := by
    rw [← hu, ← cost_restrict, ← hr.sum, Fintype.card_fin]
  apply Eq.symm
  rw [Fintype.card_fin] at hi
  exact (Finset.sum_eq_sum_iff_of_le
    (fun j hj => (h.profile hr.times).le_restrict hr (Finset.mem_range.mp hj))).mp
    he i (Finset.mem_range.mpr hi)

end TestSystem

lemma room_before {n : ℕ} {γ : ℕ → ℝ} {s : ℝ} (h : ∀ i < n, γ i < s) :
    ∃ a < s, ∀ i < n, γ i < a := by
  obtain ⟨u,hu,hu'⟩ := gap_after (fun i => -γ i) n (-s)
  obtain ⟨b,hb,hbu⟩ := exists_between hu
  exact ⟨-b, neg_lt.mp hb, fun i hi =>
    lt_neg.mpr (hbu.trans_le (hu' i hi (neg_lt_neg (h i hi))))⟩

lemma eventually_below_nat {X : Type*} {l : Filter X} {p : X → ℕ → Prop} {n : ℕ}
    (h : ∀ i < n, ∀ᶠ x in l, p x i) :
    ∀ᶠ x in l, ∀ i < n, p x i :=
  (eventually_all_finite (p := fun i x => p x i) (Set.finite_Iio n)).mpr h

namespace TestSystem

variable [Fintype d] {A : TestSystem S d} {t : ℕ → ℝ} {α γ : ℕ → ℝ}
  {U : Submodule K (d → K)} {s : ℝ}
  [Gauge.MinkowskiLaws.{0,0}]

lemma HasLimits.full (h : A.HasLimits γ) (hs : ∀ i < Fintype.card d, γ i < s) :
    ∀ᶠ t in atTop, A.low t (s * t) = ⊤ := by
  have : ∀ᶠ t in atTop, ∀ i < Fintype.card d, A.minimum t i < s * t :=
    eventually_below_nat fun i hi => slope_lt_eventually tendsto_id (h i hi) (hs i hi)
  exact this.mono fun t ht => A.low_top t (fun i hi => (ht i hi).le)

lemma HasLimits.le_low (h : A.HasLimits γ)
    (hu : A.cost U = ordinate γ (finrank K U)) (hs : ∀ i < finrank K U, γ i < s) :
    ∀ᶠ t in atTop, U ≤ A.low t (s * t) := by
  obtain ⟨a,ha,hlt⟩ := room_before hs
  have hf := (h.restrict hu).full (s := a) (by rwa [Fintype.card_fin])
  filter_upwards [hf, (A.pulls_incl U).eventually_map_low ha] with t he hm
  rwa [he, Submodule.map_top, range_incl] at hm

/-! ## Dimensions for stable hulls -/

lemma StableHull.profile_cut (hu : A.StableHull s U)
    (h : A.Profile t α) {i} (hi : i < Fintype.card d) :
    α i ≤ s ↔ i < finrank K U := by
  constructor
  · intro hs
    obtain ⟨δ,hδ,he⟩ := hu.upper
    have hlt := hs.trans_lt (lt_add_of_pos_right _ hδ)
    obtain ⟨n,hn,hn'⟩ :=
      ((slope_lt_eventually h.times (h.tendsto i hi) hlt).and
        (h.times.eventually he)).exists
    exact ((A.minimum_le_iff _ hi).mp hn.le).trans_le (Submodule.finrank_mono hn')
  · intro hiu
    by_contra! hc
    obtain ⟨a,hsa,hlt⟩ := exists_between hc
    obtain ⟨n,hn,hn'⟩ :=
      ((lt_slope_eventually h.times (h.tendsto i hi) hlt).and
        (h.times.eventually (hu.lower a hsa))).exists
    exact hn.not_ge (A.minimum_le _ (hiu.trans_le (Submodule.finrank_mono hn')))

lemma converges_of_stable (h : ∀ s, ∃ U, A.StableHull s U) : A.Converges := by
  refine converges_of_profile_le fun _ _ _ β hp hq i hi => ?_
  obtain ⟨U,hu⟩ := h (β i)
  exact (hu.profile_cut hp hi).mpr ((hu.profile_cut hq hi).mp le_rfl)

lemma StableHull.cut (hu : A.StableHull s U)
    (h : A.HasLimits γ) {i} (hi : i < Fintype.card d) :
    γ i ≤ s ↔ i < finrank K U :=
  hu.profile_cut (h.profile tendsto_natCast_atTop_atTop) hi

lemma StableHull.dim (hu : A.StableHull s U) (h : A.HasLimits γ) :
    finrank K U = numSlopesLE (Fintype.card d) γ s :=
  ((numSlopesLE_eq_iff h.mono (dim_le U)).mpr (fun _ hi => hu.cut h hi)).symm

lemma StableHull.cost (hu : A.StableHull s U) (h : A.HasLimits γ) :
    A.cost U = ordinate γ (finrank K U) := by
  refine le_antisymm ?_ (h.le_cost U)
  obtain ⟨t,β,hr⟩ := (A.restrict U).exists_profile
  obtain ⟨δ,hδ,he⟩ := hu.upper
  obtain ⟨C,hC⟩ := A.restrict_minimum_le U
  rw [← cost_restrict, ← hr.sum, Fintype.card_fin]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hid := hi.trans_le (dim_le U)
  refine slope_le hr.times (hr.tendsto i (by rwa [Fintype.card_fin]))
    ((h.profile hr.times).tendsto i hid) C ?_
  have hlt := ((hu.cut h hid).mpr hi).trans_lt (lt_add_of_pos_right s hδ)
  apply hr.times.eventually (p := fun t => (A.restrict U).minimum t i ≤ A.minimum t i + C)
  filter_upwards [he, slope_lt_eventually tendsto_id (h i hid) hlt] with r he hlt
  exact hC r i hid ((A.low_mono r hlt.le).trans he)

lemma StableHull.score_eq (hu : A.StableHull s U) (h : A.HasLimits γ) :
    score A.cost s U = posSum γ (Fintype.card d) s := by
  rw [score, hu.cost h, hu.dim h, posSum_eq h.mono]

lemma StableHull.face (hu : A.StableHull s U) (h : A.HasLimits γ) :
    HasFace A.cost γ s U where
  dim_eq := hu.dim h
  score_eq := hu.score_eq h
  le W := (score_le_posSum (h.le_cost W) s).trans_eq (hu.score_eq h).symm
  greatest {W} he := by
    obtain ⟨hc,hγ,_⟩ := of_score_eq_posSum (h.le_cost W) (he.trans (hu.score_eq h))
    obtain ⟨δ,hδ,hup⟩ := hu.upper
    have hlo := h.le_low hc (fun i hi => (hγ i hi).trans_lt (lt_add_of_pos_right _ hδ))
    obtain ⟨_,hl,hr⟩ := (hlo.and hup).exists
    exact hl.trans hr

/-! ## Eventual constancy -/

omit [Gauge.MinkowskiLaws.{0,0}] in
private lemma constant_chain {X : Type*} (F : ℝ → X) {T : ℝ}
    (step : ∀ u v, T ≤ u → u ≤ v → v ≤ u + 1 → F v = F u) :
    ∀ᶠ t in atTop, F t = F T := by
  have he (n : ℕ) : F (T + n) = F T := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (step _ _ (le_add_of_nonneg_right (Nat.cast_nonneg n))
        (le_add_of_nonneg_right zero_le_one) le_rfl).trans ih
  filter_upwards [eventually_ge_atTop T] with t ht
  let n := ⌊t - T⌋₊
  refine (step (T + n) t (le_add_of_nonneg_right (Nat.cast_nonneg n)) ?_ ?_).trans (he n)
  · rw [← le_sub_iff_add_le']
    exact Nat.floor_le (sub_nonneg.mpr ht)
  · rw [add_assoc, ← sub_le_iff_le_add']
    exact (Nat.lt_floor_add_one _).le

omit [Gauge.MinkowskiLaws.{0,0}] in
lemma low_constant (A : TestSystem S d) {a b : ℝ} {g : ℕ} (hab : a < b)
    (ha : ∀ᶠ t in atTop, finrank K (A.low t (a*t)) = g)
    (hb : ∀ᶠ t in atTop, finrank K (A.low t (b*t)) = g) :
    ∃ U, ∀ᶠ t in atTop, A.low t (a*t) = U := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (ha.and (hb.and (eventually_add_lt_slope hab (|a| + C))))
  have eq (u v) (hu : T ≤ u) (huv : u ≤ v) (hv : v ≤ u + 1) :
      A.low v (a*v) = A.low u (b*u) := by
    refine Submodule.eq_of_le_of_finrank_eq (low_le fun x _ hx => mem_low ?_)
      ((hT v (hu.trans huv)).1.trans (hT u hu).2.1.symm)
    have huv' : |u - v| ≤ 1 := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]; linarith
    have hv' : a*v ≤ a*u + |a| := by
      rw [← sub_le_iff_le_add', ← mul_sub]
      exact (mul_le_mul_of_nonneg_right (le_abs_self a) (sub_nonneg.mpr huv)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (by linarith))
    apply (h u v x).trans
    refine (add_le_add (hx.trans hv') (mul_le_of_le_one_right hC huv')).trans ?_
    rw [add_assoc]
    exact (hT u hu).2.2.le
  refine ⟨_, constant_chain (fun t => A.low t (a*t)) (T := T) (fun u v hu huv hv => ?_)⟩
  exact (eq u v hu huv hv).trans
    (eq u u hu le_rfl (le_add_of_nonneg_right zero_le_one)).symm
lemma HasLimits.cut_dim (h : A.HasLimits γ) {a} (ha : s < a)
    (hgap : ∀ i < Fintype.card d, s < γ i → a < γ i) :
    ∀ᶠ t in atTop, finrank K (A.low t (a*t)) = numSlopesLE (Fintype.card d) γ s := by
  have he : ∀ᶠ t in atTop, ∀ i < Fintype.card d, A.minimum t i ≤ a*t ↔ γ i ≤ s := by
    refine eventually_below_nat fun i hi => ?_
    rcases le_or_gt (γ i) s with hle|hgt
    · filter_upwards [slope_lt_eventually tendsto_id (h i hi) (hle.trans_lt ha)] with t ht
      exact iff_of_true ht.le hle
    · filter_upwards [lt_slope_eventually tendsto_id (h i hi) (hgap i hi hgt)] with t ht
      exact iff_of_false ht.not_ge hgt.not_ge
  filter_upwards [he] with t ht
  exact ((numSlopesLE_eq_iff h.mono (dim_le _)).mpr fun i hi =>
    (ht i hi).symm.trans (A.minimum_le_iff t hi)).symm

lemma HasLimits.stable (h : A.HasLimits γ) (s : ℝ) : ∃ U, A.StableHull s U := by
  obtain ⟨u,hsu,hgap⟩ := gap_after γ (Fintype.card d) s
  obtain ⟨b,hsb,hbu⟩ := exists_between hsu
  obtain ⟨a,hsa,hab⟩ := exists_between hsb
  have hd (c : ℝ) (hc : s < c) (hcu : c < u) :=
    h.cut_dim hc (fun i hi hlt => hcu.trans_le (hgap i hi hlt))
  have ha := hd a hsa (hab.trans hbu)
  obtain ⟨U,hu⟩ := A.low_constant hab ha (hd b hsb hbu)
  refine ⟨U,stableHull_of_agrees hsa fun c hc => ?_⟩
  filter_upwards [hu, ha, hd c hc.1 (hc.2.trans_lt (hab.trans hbu)),
    eventually_ge_atTop (0:ℝ)] with t hu ha hc' ht
  exact (Submodule.eq_of_le_of_finrank_eq
    (A.low_mono t (mul_le_mul_of_nonneg_right hc.2 ht)) (hc'.trans ha.symm)).trans hu

lemma converges_iff_stable (A : TestSystem S d) :
    A.Converges ↔ ∀ s, ∃ U, A.StableHull s U :=
  ⟨fun ⟨_,h⟩ => h.stable, converges_of_stable⟩

lemma Converges.stableHull (h : A.Converges) (s : ℝ) :
    ∃ U, IsLargest A.cost s U ∧ A.StableHull s U := by
  obtain ⟨γ,h⟩ := h
  obtain ⟨U,hu⟩ := h.stable s
  exact ⟨U,(hu.face h).toIsLargest,hu⟩

lemma Converges.retract [Fintype e] {B : TestSystem S e}
    (h : B.Converges)
    (f : (d → K) →ₗ[K] (e → K)) (g : (e → K) →ₗ[K] (d → K))
    (hr : g.comp f = LinearMap.id) (hf : A.Pulls B f) (hg : B.Pulls A g) :
    A.Converges := by
  refine converges_of_stable fun s => ?_
  obtain ⟨U,hu⟩ := B.converges_iff_stable.mp h s
  exact ⟨_,hu.retract f g hr hf hg⟩

/-! ## The polygon conclusions -/

lemma StableHull.span (hu : A.StableHull s U) :
    ∀ᶠ t in atTop, ∀ b, A.Realizes t b →
      Submodule.span K (b '' {i | i.val < finrank K U}) = U := by
  obtain ⟨a,ha,h⟩ := hu.agrees
  filter_upwards [h a ⟨ha,le_rfl⟩] with t ht b hb
  rw [← ht]
  refine Eq.trans ?_ (hb.low (a*t)).symm
  have he : {i : Fin (Fintype.card d) | i.val < finrank K (A.low t (a*t))} =
      {i | A.minimum t i.val ≤ a*t} :=
    Set.ext fun i => (A.minimum_le_iff t i.isLt).symm
  rw [he]

lemma StableHull.unique_cost (hu : A.StableHull s U) (h : A.HasLimits γ)
    (W : Submodule K (d → K)) (hd : finrank K W = finrank K U)
    (hc : A.cost W = ordinate γ (finrank K U)) :
    W = U := by
  refine Submodule.eq_of_le_of_finrank_eq ((hu.face h).greatest ?_) hd
  rw [score, score, hd, hc, hu.cost h]

lemma HasLimits.polygon (h : A.HasLimits γ) : A.PolygonConclusions γ where
  mono := h.mono
  le := h.le_cost
  attains hv := by
    obtain ⟨s,hs⟩ := hv.exists_cut h.mono
    obtain ⟨U,hu⟩ := h.stable s
    rw [← hs, ← hu.dim h]
    exact ⟨U,rfl,hu.cost h⟩
  vertex hv := by
    obtain ⟨s,hs⟩ := hv.exists_cut h.mono
    obtain ⟨U,hu⟩ := h.stable s
    rw [← hs, ← hu.dim h]
    exact ⟨U,rfl,hu.cost h,hu.unique_cost h,hu.span⟩

lemma Converges.generic (h : A.Converges) : A.Generic := by
  intro t ht x hx hesc s hs
  have hdim : 0 < Fintype.card d := by
    obtain ⟨n,hn⟩ := hx.exists
    contrapose! hn
    exact funext fun i => False.elim (hn.not_gt (Fintype.card_pos_iff.mpr ⟨i⟩))
  obtain ⟨U,hu,hull⟩ := h.stableHull s
  have hproper : U ≠ ⊤ := by
    intro he
    have hle := hu.le ⊥
    rw [he, score, finrank_bot, cost_bot, score, finrank_top,
      finrank_fintype_fun_eq_card, Nat.cast_zero, mul_zero, sub_zero, sub_nonneg] at hle
    rw [lt_div_iff₀ (by exact_mod_cast hdim : (0:ℝ) < Fintype.card d)] at hs
    exact hs.not_ge hle
  obtain ⟨δ,hδ,hup⟩ := hull.upper
  filter_upwards [ht.eventually hup, ht.eventually (eventually_gt_atTop 0),
    hesc U hproper] with n hup ht' hn
  rw [le_div_iff₀ ht']
  exact le_of_not_gt fun hlt => hn (hup (mem_low (hlt.le.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) ht'.le))))

end TestSystem
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.BoxCount
section

/-! # Boxes from convergence

Adelic counts, containment, spanning, and box minima under the hypothesis
of convergence of the system. We apply Arith bounds to the boxes,
using shifted systems to allow for row perturbations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type}

open Gauge

variable [Fintype d]

namespace TestSystem

variable (A : TestSystem S d)

def shift (e : ℝ) : TestSystem S d :=
  A.perturb (fun _ _ => e)

omit [Fintype d] in
lemma mag_shift (e t : ℝ) :
    (A.shift e).mag t = fun v x =>
      exp (S.fill (fun _ => -(e*t)) v) * A.mag t v x := by
  ext v x
  by_cases hv : v ∈ S
  · rw [mag_eq_test _ _ hv, A.mag_eq_test _ hv, Marks.fill, dite_eq_left hv,
      Tests.mag_iSup, Tests.mag_iSup, Real.mul_iSup_of_nonneg (exp_pos _).le]
    refine iSup_congr fun i => ?_
    rw [← mul_assoc, ← exp_add, neg_add_eq_sub, ← sub_mul]
    rfl
  · rw [mag_unmarked _ _ hv, A.mag_unmarked _ hv, S.fill_zero _ hv, exp_zero, one_mul]

lemma ht_shift (e t : ℝ) {x} (hx : x ≠ 0) :
    (A.shift e).ht t x = A.ht t x - S.mass * e * t := by
  change height ((A.shift e).mag t) _ = height (A.mag t) _ - _
  rw [mag_shift, (A.good t).height_scale (S.light_fill _) hx, S.mean_fill_const,
    mul_neg, ← mul_assoc, sub_eq_add_neg]

omit [Fintype d] in
lemma box_exp (t s e : ℝ) :
    A.box (exp t) s e = ball ((A.shift e).mag t) (s * t) := by
  ext x
  rw [box, Set.mem_ofPred, log_exp, mag_shift, mem_ball]
  refine forall_congr' fun v => ?_
  by_cases hv : v ∈ S
  · rw [Marks.fill, dite_eq_left hv, exp_neg, inv_mul_le_iff₀ (exp_pos _), ← exp_add]
    by_cases ha : v.IsInf
    · rw [ite_eq_left ha, arch_eq (show IsArch v from ha), ← exp_mul, ← add_mul]
      ring_nf
    · rw [ite_eq_right ha, ite_eq_left hv, arch_eq_zero (show ¬ IsArch v from ha), add_zero, ← exp_mul,
        mul_comm t e]
  · have ha : ¬ v.IsInf := fun h => hv (S.mem_of_isInf h)
    rw [ite_eq_right ha, ite_eq_right hv, S.fill_zero _ hv, exp_zero, one_mul,
      arch_eq_zero (show ¬ IsArch v from ha), exp_zero]

lemma box_exp_nonempty (t s e : ℝ) : (A.box (exp t) s e).Nonempty := by
  rw [box_exp]
  refine ⟨0,fun v => ?_⟩
  rw [mag_zero]
  exact (exp_pos _).le
variable [MinkowskiLaws.{0,0}]

lemma minimum_shift (e t : ℝ) {i} (hi : i < Fintype.card d) :
    (A.shift e).minimum t i = A.minimum t i - S.mass * e * t := by
  apply le_antisymm
  · rw [sub_eq_add_neg]
    exact minimum_le_add (fun x hx => (ht_shift A e t hx).le) hi
  · rw [sub_le_iff_le_add]
    exact minimum_le_add (fun x hx => by rw [ht_shift A e t hx, sub_add_cancel]) hi

lemma box_exp_finite (t s e : ℝ) : (A.box (exp t) s e).Finite := by
  rw [box_exp]
  exact MinkowskiLaws.finite ((A.shift e).good t) _

lemma box_upper (t s e : ℝ) :
    Submodule.span K (A.box (exp t) s e) ≤ A.low t ((s + S.mass * e) * t) := by
  rw [box_exp, Submodule.span_le]
  intro x hx
  by_cases hx0 : x = 0
  · subst x; exact Submodule.zero_mem _
  have hle : (A.shift e).ht t x ≤ s * t :=
    MinkowskiLaws.height_le ((A.shift e).good t) hx hx0
  rw [ht_shift A e t hx0, sub_le_iff_le_add, ← add_mul] at hle
  exact mem_low hle

lemma box_lower : ∃ C : ℝ, ∀ t s e,
    A.low t ((s + S.mass * e) * t - C) ≤ Submodule.span K (A.box (exp t) s e) := by
  obtain ⟨C,hC⟩ := uniform_representative S d
  refine ⟨C,fun t s e => low_le fun x hx hle => ?_⟩
  obtain ⟨c,hc,hm⟩ := hC (A.shift e) t x
  rw [box_exp]
  rw [add_mul] at hle
  have hle' : (A.shift e).ht t x + C ≤ s * t := by
    rw [ht_shift A e t hx]
    linarith
  refine (Submodule.smul_mem_iff _ hc).mp (Submodule.subset_span ?_)
  exact fun v => (hm v).trans (exp_le_exp.mpr (arch_mono v hle'))

lemma eventually_box_upper {s b δ : ℝ} (h : s + S.mass * δ ≤ b) :
    ∀ᶠ t in atTop, Submodule.span K (A.box (exp t) s δ) ≤ A.low t (b * t) :=
  (eventually_ge_atTop (0:ℝ)).mono fun t ht =>
    (A.box_upper t s δ).trans (A.low_mono t (mul_le_mul_of_nonneg_right h ht))

lemma eventually_box_lower {a s δ : ℝ} (h : a + S.mass * δ < s) :
    ∀ᶠ t in atTop, A.low t (a * t) ≤ Submodule.span K (A.box (exp t) s (-δ)) := by
  obtain ⟨C,hC⟩ := A.box_lower
  rw [← lt_sub_iff_add_lt, sub_eq_add_neg, ← mul_neg] at h
  exact (eventually_add_lt_slope h C).mono fun t ht =>
    (A.low_mono t (le_sub_iff_add_le.mpr ht.le)).trans (hC t s _)

/-! ## Counts -/

lemma log_box_estimate :
    ∃ C : ℝ, ∀ t s e,
      |log (A.box (exp t) s e).ncard / finrank ℚ K -
        posSum (A.minimum t) (Fintype.card d) ((s + S.mass * e) * t)| ≤ C := by
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨(Fintype.card d : ℝ) * loss (Fintype.card d) E, fun t s e => ?_⟩
  have h := MinkowskiLaws.log_count ((A.shift e).good t) (hE _ t) (s * t)
  rw [← box_exp, finrank_fintype_fun_eq_card, minHeight_eq] at h
  convert h using 3
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [A.minimum_shift e t (Finset.mem_range.mp hi), max_comm, sub_sub_eq_add_sub, ← add_mul]

variable {A} {γ : ℕ → ℝ}

omit [MinkowskiLaws.{0,0}] in
lemma HasLimits.pos_sum (h : A.HasLimits γ) (s : ℝ) :
    Tendsto (fun t => posSum (A.minimum t) (Fintype.card d) (s * t) / t)
      atTop (𝓝 (posSum γ (Fintype.card d) s)) := by
  simp_rw [posSum, Finset.sum_div]
  refine tendsto_finsetSum _ fun i hi => ?_
  refine (((slope_linear tendsto_id s).sub (h i (Finset.mem_range.mp hi))).max
    (tendsto_const_nhds (x := (0:ℝ)))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  dsimp
  rw [← max_div_div_right ht, sub_div, zero_div]

lemma HasLimits.log_box (h : A.HasLimits γ) (s e : ℝ) :
    Tendsto (fun t => log (A.box (exp t) s e).ncard / t)
      atTop (𝓝 (finrank ℚ K * posSum γ (Fintype.card d) (s + S.mass * e))) := by
  obtain ⟨C,hC⟩ := A.log_box_estimate
  have hl := slope_congr tendsto_id (h.pos_sum (s + S.mass * e)) C
    (Eventually.of_forall (fun t => hC t s e))
  refine (hl.const_mul (finrank ℚ K : ℝ)).congr fun t => ?_
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  rw [← mul_div_assoc, mul_div_cancel₀ _ hn, id_eq]
lemma HasLimits.box_count (h : A.HasLimits γ) (s : ℝ) :
    HasCount (fun H => A.box H s) (finrank ℚ K * posSum γ (Fintype.card d) s) := by
  intro ε hε
  let a := (finrank ℚ K : ℝ) * posSum γ (Fintype.card d) s
  let f (e : ℝ) := (finrank ℚ K : ℝ) * posSum γ (Fintype.card d) (s + S.mass * e)
  have hc : Continuous f := by unfold f posSum; fun_prop
  have hf : f 0 = a := by simp [a,f]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 a) := by rw [← hf]; exact hc.continuousWithinAt
  have ht' : Tendsto (fun e => f (-e)) (𝓝[>] 0) (𝓝 a) := by
    rw [← (show f (-0) = a from (neg_zero (G := ℝ)).symm ▸ hf)]
    exact (hc.comp continuous_neg).continuousWithinAt
  obtain ⟨δ,hδ,hl,hr⟩ : ∃ δ : ℝ, 0 < δ ∧ a - ε < f (-δ) ∧ f δ < a + ε :=
    ((eventually_mem_nhdsWithin).and ((ht'.eventually (lt_mem_nhds (sub_lt_self a hε))).and
      (ht.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))))).exists
  refine ⟨δ,hδ,?_⟩
  rw [← map_exp_atTop, eventually_map]
  filter_upwards [lt_slope_eventually tendsto_id (h.log_box s _) hl,
    slope_lt_eventually tendsto_id (h.log_box s _) hr] with t hlo hup T hsub hsup
  have hT := (A.box_exp_finite t s δ).subset hsup
  have hp (e : ℝ) : 0 < ((A.box (exp t) s e).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (A.box_exp_finite t s e)).mpr (A.box_exp_nonempty t s e)
  refine ⟨hT,le_trans ?_ (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hT)),
    le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsup (A.box_exp_finite ..))) ?_⟩
  · rw [← exp_mul, mul_comm t, ← le_log_iff_exp_le (hp _)]
    exact hlo.le
  · rw [← exp_mul, mul_comm t, ← log_le_iff_le_exp (hp _)]
    exact hup.le

/-! ## Spans and conclusions -/

lemma StableHull.boxFace {U : Submodule K (d → K)} {s : ℝ}
    (hu : A.StableHull s U) (h : A.HasLimits γ) :
    HasBoxFace id A.box (finrank ℚ K) A.cost γ s U where
  toHasFace := hu.face h
  count := by
    rw [hu.score_eq h]
    exact h.box_count s
  upper := by
    obtain ⟨ε,hε,he⟩ := hu.upper
    obtain ⟨δ,hδ,hsl⟩ := S.exists_slack (lt_add_of_pos_right s hε)
    refine ⟨δ,hδ,?_⟩
    rw [← map_exp_atTop, eventually_map]
    have hle : s + S.mass * δ ≤ s + ε := by linarith
    filter_upwards [he, A.eventually_box_upper hle] with t he hle
    rw [Set.image_id]
    exact hle.trans he
  lower r hr := by
    have hlt (i) (hi : i < finrank K U) : γ i < r := by
      have hid := hi.trans_le (dim_le U)
      exact hr i hid ((hu.cut h hid).mpr hi)
    obtain ⟨a,ha,hlt'⟩ := room_before hlt
    obtain ⟨δ,hδ,hsl⟩ := S.exists_slack ha
    refine ⟨δ,hδ,?_⟩
    rw [← map_exp_atTop, eventually_map]
    have hsl' : a + S.mass * δ < r := by linarith
    filter_upwards [h.le_low (hu.cost h) hlt', A.eventually_box_lower hsl'] with t hl hr
    rw [Set.image_id]
    exact hl.trans hr

lemma HasLimits.faces (h : A.HasLimits γ) (s) : ∃ U, A.FaceConclusions γ s U := by
  obtain ⟨U,hu⟩ := h.stable s
  exact ⟨U,hu.boxFace h,hu⟩

lemma HasLimits.boxMinima (h : A.HasLimits γ) : HasBoxMinima id A.box γ where
  past i hi ε hε := by
    obtain ⟨δ,hδ,hsl⟩ := S.exists_slack (lt_add_of_pos_right (γ i) hε)
    have hsl' : γ i - ε + S.mass * δ ≤ γ i - δ := by linarith
    refine ⟨δ,hδ,?_⟩
    rw [← map_exp_atTop, eventually_map]
    filter_upwards [A.eventually_box_lower hsl, A.eventually_box_upper hsl',
      slope_lt_eventually tendsto_id (h i hi) (lt_add_of_pos_right _ hδ),
      lt_slope_eventually tendsto_id (h i hi) (sub_lt_self _ hδ)]
      with t hlow hupp hlt hgt
    rw [Set.image_id, Set.image_id]
    constructor
    · exact ((A.minimum_le_iff t hi).mp hlt.le).trans_le (Submodule.finrank_mono hlow)
    · exact (Submodule.finrank_mono hupp).trans
        (not_lt.mp fun hc => hgt.not_ge (A.minimum_le _ hc))

end TestSystem

theorem AdelicBoxTheorem.assemblyStep [Gauge.MinkowskiLaws.{0,0}] (p : PolygonTheorem) :
    AdelicBoxTheorem := by
  intro K _ _ S E hj d _ A hA
  obtain ⟨γ,h⟩ := ((p.equivs E).2.mp ((p.equivs E).1.mp hj)) d A hA
  exact ⟨γ,h,h.polygon,h.faces,h.boxMinima⟩

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end
