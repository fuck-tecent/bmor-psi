import Conjectures.Erdos.P838.TreeBits

noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree.Plan
open Poset

variable {X : State} (P : Plan X) {C : Finset Cell} {c d : Cell}

def lo := Poset.left P.cells cellOrder P.a

def center (c : Cell) := 2 * (P.lo c + P.a c / 2) - 1

def sign (c d : Cell) : ℝ :=
  (if cellOrder d c then 1 else 0) - (if cellOrder c d then 1 else 0)

lemma sign_skew (c d : Cell) : sign c d = -sign d c := by
  unfold sign
  ring

lemma sign_neg (h : cellOrder c d) : sign c d = -1 := by
  have hn : ¬cellOrder d c := fun he => h.1.not_gt he.1
  simp [sign,hn,h]

lemma lo_bound (hc : c ∈ P.cells) : 0 ≤ P.lo c ∧ P.lo c + P.a c ≤ 1 :=
  ⟨left_nonneg c, right_le_one (cellOrder_strict _) P.opt.feasible hc⟩

lemma lo_sep (hc : c ∈ P.cells) (hd : d ∈ P.cells) (h : cellOrder c d) :
    P.lo c + P.a c ≤ P.lo d :=
  right_le_left (cellOrder_strict _) hc hd h

lemma chain_pack (hC : C ∈ P.paths) {l r : ℝ} (hl : l ≤ r)
    (h : ∀ i ∈ C, l ≤ P.lo i ∧ P.lo i + P.a i ≤ r) : ∑ i ∈ C, P.a i ≤ r - l := by
  have hm : C ⊆ P.cells := (mem_chains.mp hC).1
  apply (packed_intervals (a := P.a) (l := P.lo) (fun i hi => P.positive (hm hi)) _ hl h).1
  intro i hi j hj hij
  exact ((mem_chains.mp hC).2 hi hj hij).imp
    (P.lo_sep (hm hi) (hm hj)) (P.lo_sep (hm hj) (hm hi))

lemma sign_mean (hC : C ∈ P.paths) (hq : 0 < P.q C) (hc : c ∈ C) :
    (∑ d ∈ C, P.a d * sign c d) = P.center c := by
  have hm : C ⊆ P.cells := (mem_chains.mp hC).1
  let A := C.filter (fun d => cellOrder d c)
  let B := C.filter (fun d => cellOrder c d)
  have hA : (∑ d ∈ A, P.a d) ≤ P.lo c - 0 := by
    apply P.chain_pack (mem_chains_of_subset hC (filter_subset _ _)) (P.lo_bound (hm hc)).1
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact ⟨(P.lo_bound (hm hd)).1,P.lo_sep (hm hd) (hm hc) h⟩
  have hB : (∑ d ∈ B, P.a d) ≤ 1 - (P.lo c + P.a c) := by
    apply P.chain_pack (mem_chains_of_subset hC (filter_subset _ _)) (P.lo_bound (hm hc)).2
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact ⟨P.lo_sep (hm hc) (hm hd) h,(P.lo_bound (hm hd)).2⟩
  have hAB : A ∪ B = C.erase c := by
    ext d
    simp only [A,B,mem_union,mem_filter,mem_erase]
    constructor
    · rintro (⟨hd,h⟩|⟨hd,h⟩)
      · exact ⟨fun he => h.1.ne (congrArg Prod.fst he),hd⟩
      · exact ⟨fun he => h.1.ne (congrArg Prod.fst he.symm),hd⟩
    · rintro ⟨he,hd⟩
      exact ((mem_chains.mp hC).2 hd hc he).imp (fun h => ⟨hd,h⟩) (fun h => ⟨hd,h⟩)
  have hdis : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    (mem_filter.mp ha).2.1.not_gt (mem_filter.mp hb).2.1
  have he : (∑ d ∈ A, P.a d) + (∑ d ∈ B, P.a d) + P.a c = 1 := by
    rw [←sum_union hdis,hAB,sum_erase_add _ _ hc,P.opt.tight C hC hq]
  simp only [sign,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,←sum_filter,center]
  change (∑ d ∈ A, P.a d) - (∑ d ∈ B, P.a d) = _
  linarith

lemma directed_mean {b : Pt → ℝ} (h : P.directed b) (hc : c ∈ P.cells)
    (hd : d ∈ P.cells) (hcd : cellOrder c d) : P.av c b ≤ P.av d b := by
  rw [←P.av_const hc (P.av d b)]
  apply P.av_mono hc
  intro i hi he
  rw [←P.av_const hd (b i)]
  exact P.av_mono hd (fun j hj he' => h i hi j hj (by rw [he,he']; exact hcd))

lemma sign_abs {b : Pt → ℝ} (h : P.directed b) (hC : C ∈ P.paths)
    (hc : c ∈ C) (hd : d ∈ C) :
    |P.av c b - P.av d b| = sign c d * (P.av c b - P.av d b) := by
  have hm : C ⊆ P.cells := (mem_chains.mp hC).1
  by_cases he : c = d
  · simp [he]
  rcases (mem_chains.mp hC).2 hc hd he with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr (P.directed_mean h (hm hc) (hm hd) he)),sign_neg he,
      neg_one_mul]
  · rw [abs_of_nonneg (sub_nonneg.mpr (P.directed_mean h (hm hd) (hm hc) he)),
      sign_skew,sign_neg he,neg_neg,one_mul]

lemma variation_center {b : Pt → ℝ} (h : P.directed b) (hC : C ∈ P.paths) (hq : 0 < P.q C) :
    P.variation (fun c => P.av c b) C =
    2 * ∑ c ∈ C, P.a c * (P.av c b * P.center c) := by
  let k := fun c d => P.a c * P.av c b * (P.a d * sign c d)
  calc
    _ = ∑ c ∈ C, ∑ d ∈ C, (k c d + k d c) := by
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro d hd
      rw [P.sign_abs h hC hc hd]
      unfold k
      rw [sign_skew c d]
      ring
    _ = 2 * ∑ c ∈ C, ∑ d ∈ C, k c d := by
      simp_rw [sum_add_distrib]
      rw [two_mul, sum_comm (f := fun (c d : Cell) => k d c)]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro c hc
      unfold k
      rw [←mul_sum,P.sign_mean hC hq hc,mul_assoc]

lemma directed_cost {b : Pt → ℝ} (h : P.directed b) :
    P.bitCost b = 2 * X.avg (fun i => b i * P.center (P.f i)) := by
  rw [← P.by_cells b P.center,P.via_paths,mul_sum]
  apply sum_congr rfl
  intro C hC
  rw [mul_left_comm]
  rcases (P.opt.nonneg C hC).eq_or_lt with hq|hq
  · simp [←hq]
  rw [P.variation_center h hC hq]

end Erdos838.Tree.Plan
