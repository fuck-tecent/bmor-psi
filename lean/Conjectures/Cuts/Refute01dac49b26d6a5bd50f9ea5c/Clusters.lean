import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

-- Section ClusterBudget
section
/- The numerical inequalities in the projective configuration argument.
   The two budgets are respectively for arbitrary profiles and for identical
   binary profiles. Normalizations use ordered samples, with missing samples
   assigned contribution zero. -/

noncomputable section
namespace RationalDistance

def d2 (m : ℝ) := m * (m-1)
def d3 (m : ℝ) := d2 m * (10000-m)
def d4 (m : ℝ) := 2 * d3 m * (9999-m)
def costH (m : ℝ) := d2 m / 1000000000000
def costT (m : ℝ) := d3 m / 1000000000000
def costW (m : ℝ) := d4 m / 10000000000000000
def deficit (m : ℝ) := m - 1 - d2 m / 10000

private lemma hBounds {m : ℝ} (lo : 2 ≤ m) (hi : m ≤ 9999) :
    0 ≤ costH m ∧ costH m ≤ 1/10000 ∧ 9998/10000 ≤ deficit m := by
  unfold costH deficit d2
  have u : 0 ≤ (m-2)*(9999-m) := mul_nonneg (by linarith) (by linarith)
  have v : 0 ≤ (9999-m)*(9998+m) := mul_nonneg (by linarith) (by linarith)
  have w : 0 ≤ m*(m-1) := mul_nonneg (by linarith) (by linarith)
  constructor
  · linarith only [w]
  constructor
  · linarith only [v]
  · linarith only [u]

private lemma factorFormula (m : ℝ) :
    deficit m - 400 * costT m - 11000 * costW m =
      deficit m * (1 - 400 * m / 100000000 - 11/5 * m * (9999-m) / 100000000) := by
  unfold deficit costT costW d4 d3 d2
  ring

theorem layerBudget {m : ℝ} (lo : 2 ≤ m) (hi : m ≤ 9999) :
    2/3 + costH m + 400 * costT m + 11000 * costW m ≤ deficit m := by
  obtain ⟨_,h,g⟩ := hBounds lo hi
  let d : ℝ := 1 - 400 * m / 100000000 - 11/5 * m * (9999-m) / 100000000
  have he : deficit m - 400 * costT m - 11000 * costW m = deficit m * d :=
    factorFormula m
  have floor : 2/5 ≤ d := by
    dsimp [d]
    nlinarith only [sq_nonneg (2*m-9999), hi]
  have lim : 7/10 ≤ deficit m * d := by
    by_cases mid : 6 ≤ m ∧ m ≤ 9995
    · have z : 0 ≤ (m-6)*(9995-m) :=
        mul_nonneg (sub_nonneg.mpr mid.1) (sub_nonneg.mpr mid.2)
      have ge : 4 ≤ deficit m := by unfold deficit d2; linarith only [z]
      linarith only [mul_le_mul ge floor (by norm_num) (by linarith only [ge])]
    · have z : (m-6)*(9995-m) ≤ 0 := by
        rcases lt_or_ge m 6 with p|p
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by
            linarith only [not_le.mp (fun q => mid ⟨p,q⟩)])
      have ge : 9/10 ≤ d := by dsimp [d]; linarith only [z,hi,lo]
      linarith only [mul_le_mul g ge (by norm_num) (by linarith only [g])]
  linarith only [lim,he,h]

theorem commonBudget {m : ℝ} (lo : 2 ≤ m) (hi : m ≤ 9999) :
    2 + 2 * costH m ≤ 2 * deficit m + 100 * costT m + 11000 * costW m := by
  obtain ⟨h₀,h,g⟩ := hBounds lo hi
  have eT : costT m = costH m * (10000-m) := by unfold costT costH d3; ring
  have eW : costW m = 2 * costT m * (9999-m) / 10000 := by unfold costW costT d4; ring
  have t₀ : 0 ≤ costT m := eT.symm ▸ mul_nonneg h₀ (by linarith : 0 ≤ 10000-m)
  have w₀ : 0 ≤ costW m := by
    rw [eW]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  rcases le_or_gt m 3 with p|p
  · have h' : costH m ≤ 6/1000000000000 := by
      unfold costH d2
      nlinarith only [mul_nonneg (sub_nonneg.mpr p) (by linarith : 0 ≤ m+2)]
    have h'' : 2/1000000000000 ≤ costH m := by unfold costH d2; nlinarith only [lo]
    have t : 2/1000000000000 * 9997 ≤ costT m := eT.symm ▸
      mul_le_mul h'' (by linarith : 9997 ≤ 10000-m) (by norm_num) h₀
    have w : 2 * (2/1000000000000 * 9997) * 9996 / 10000 ≤ costW m := by
      rw [eW]
      exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith)
        (by norm_num) (by linarith)) (by norm_num)
    linarith only [g,h',w,t₀]
  rcases le_or_gt m 9998 with q|q
  · have z : 0 ≤ (m-3)*(9998-m) := mul_nonneg (by linarith) (by linarith)
    have ge : 3/2 ≤ deficit m := by unfold deficit d2; linarith only [z]
    linarith only [ge,h,t₀,w₀]
  · have h' : 1/20000 ≤ costH m := by
      unfold costH d2
      nlinarith only [q]
    have t : 1/20000 * 1 ≤ costT m := eT.symm ▸
      mul_le_mul h' (by linarith : 1 ≤ 10000-m) (by norm_num) h₀
    linarith only [g,h,t,w₀]

end RationalDistance
end
end

-- Section ClusterLayer
section
/- Single-level costs for one partition of the labelled vertices.
   Directed sums avoid choices of orientations on sets of triangles. -/
noncomputable section
namespace RationalDistance
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

def Dist3 (i j k : ι) := i ≠ j ∧ i ≠ k ∧ j ≠ k
def Dist4 (i j k l : ι) := Dist3 i j k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l
instance (i j k : ι) : Decidable (Dist3 i j k) := by unfold Dist3; infer_instance
instance (i j k l : ι) : Decidable (Dist4 i j k l) := by unfold Dist4; infer_instance

abbrev Weights (ι : Type) := ι → ι → ℝ

def tri (a : Weights ι) (i j k : ι) : ℝ :=
  if Dist3 i j k then max (a i j - a i k) 0 else 0
def quad (a : Weights ι) (i j k l : ι) : ℝ :=
  if Dist4 i j k l then max (a i j + a k l - (a i k + a j l)) 0 else 0

def s2 (a : Weights ι) : ℝ := ∑ i, ∑ j, a i j
def s3 (a : Weights ι) : ℝ := ∑ i, ∑ j, ∑ k, tri a i j k
def s4 (a : Weights ι) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, quad a i j k l

def block (f : ι → ι) (v : ι) : Finset ι := univ.filter (fun j => f j = v)
def labels (f : ι → ι) : Finset ι := univ.image f
def clique (f : ι → ι) : Weights ι := fun i j => if i ≠ j ∧ f i = f j then 1 else 0
def parent (p : ι → ι) (a : Weights ι) := ∑ i, a i (p i)
def Chooses (p : ι → ι) (a : Weights ι) : Prop :=
  ∀ i, p i ≤ i ∧ ∀ j, j ≤ i → a i j ≤ a i (p i)

lemma belongs (f : ι → ι) (i v : ι) : i ∈ block f v ↔ f i = v := by simp [block]
lemma sumBlocks (f : ι → ι) (g : ι → ℝ) :
    (∑ i, g i) = ∑ v ∈ labels f, ∑ i ∈ block f v, g i :=
  (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) g).symm

lemma firstCut (f : ι → ι) (i j k : ι) :
    tri (clique f) i j k =
      if j ∈ (block f (f i)).erase i ∧ k ∉ block f (f i) then (1:ℝ) else 0 := by
  by_cases h : Dist3 i j k
  · rw [tri,if_pos h]
    obtain ⟨h₁,h₂,h₃⟩ := h
    simp only [clique,mem_erase,belongs,ne_eq]
    split_ifs <;> first | norm_num | grind
    all_goals grind
  · rw [tri,if_neg h,if_neg]
    rintro ⟨hj,hk⟩
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact h ⟨ne.symm, fun e => hk (e ▸ (belongs f i _).mpr rfl), fun e => hk (e ▸ mem)⟩

def row (f : ι → ι) (i j k l : ι) : ℝ :=
  if j ∈ (block f (f i)).erase i ∧ k ∉ block f (f i) ∧ l ∉ block f (f i) ∧ k ≠ l then 1 else 0

private lemma rowZero (f : ι → ι) {i j k l : ι} (h : ¬ Dist4 i j k l) :
    row f i j k l = 0 := by
  rw [row,if_neg]
  rintro ⟨hj,hk,hl,hkl⟩
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  have hi := (belongs f i _).mpr rfl
  exact h ⟨⟨ne.symm, fun e => hk (e ▸ hi), fun e => hk (e ▸ mem)⟩,
    fun e => hl (e ▸ hi),fun e => hl (e ▸ mem),hkl⟩

set_option maxHeartbeats 450000 in
lemma secondCut (f : ι → ι) (i j k l : ι) :
    quad (clique f) i j k l = row f i j k l + row f k l i j := by
  by_cases h : Dist4 i j k l
  · rw [quad,if_pos h]
    obtain ⟨⟨hij,hik,hjk⟩,hil,hjl,hkl⟩ := h
    have hji := hij.symm
    have hlk := hkl.symm
    simp only [ne_eq] at hji hlk hij hkl hik hjl
    simp only [row,clique,mem_erase,belongs,ne_eq,hij,hkl,hik,hjl,hji,hlk,true_and,and_true]
    split_ifs <;> norm_num <;> grind
  · rw [quad,if_neg h,rowZero f h,rowZero f (i:=k) (j:=l) (k:=i) (l:=j),zero_add]
    rintro ⟨⟨a,b,c⟩,d,e,g⟩
    exact h ⟨⟨g,b.symm,d.symm⟩,c.symm,e.symm,a⟩

lemma fourRows (f : ι → ι) :
    s4 (clique f) = 2 * (∑ i, ∑ j, ∑ k, ∑ l, row f i j k l) := by
  simp only [s4,secondCut,sum_add_distrib,two_mul]
  congr 1
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext j; rw [sum_comm]
    arg 2; ext k; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]

end RationalDistance
end
end

-- Section ClusterCount
section
noncomputable section
namespace RationalDistance
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

lemma blockCount (f : ι → ι) {v : ι} (hv : v ∈ labels f) :
    (block f v).Nonempty := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨i,(belongs f i _).mpr rfl⟩

lemma oneLess {S : Finset ι} {i : ι} (hi : i ∈ S) :
    ((S.erase i).card : ℝ) = S.card - 1 := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast card_erase_add_one hi

lemma parentCount (f p : ι → ι) (hp : Chooses p (clique f)) :
    parent p (clique f) = ∑ v ∈ labels f, (((block f v).card : ℝ)-1) := by
  unfold parent
  rw [sumBlocks f (fun i => clique f i (p i))]
  apply sum_congr rfl
  intro v hv
  let S := block f v
  let t := S.min' (blockCount f hv)
  have ht : t ∈ S := min'_mem _ _
  have he : clique f t (p t) = 0 := by
    rw [clique,if_neg]
    rintro ⟨ne,eq⟩
    have mem : p t ∈ S := (belongs f _ _).mpr (eq.symm.trans ((belongs f _ _).mp ht))
    exact ne (le_antisymm (min'_le _ _ mem) (hp _).1)
  have hj (i) (hi : i ∈ S.erase t) : clique f i (p i) = 1 := by
    obtain ⟨ne,h⟩ := mem_erase.mp hi
    have same := ((belongs f i _).mp h).trans ((belongs f t _).mp ht).symm
    have f1 : clique f i t = 1 := if_pos ⟨ne,same⟩
    have pos := (hp i).2 t (min'_le _ _ h)
    rw [f1] at pos
    apply le_antisymm _ pos
    unfold clique
    split <;> norm_num
  rw [← add_sum_erase S _ ht,he,zero_add,sum_congr rfl hj,sum_const,nsmul_eq_mul,mul_one]
  exact oneLess ht

lemma countIte (S : Finset ι) :
    (S.card : ℝ) = ∑ i, if i ∈ S then (1:ℝ) else 0 := by
  rw [sum_boole]
  simp

lemma rowCounts (f : ι → ι) (i : ι) :
    (∑ j, ∑ k, ∑ l, row f i j k l) =
      (((block f (f i)).card : ℝ)-1) * (Fintype.card ι - ((block f (f i)).card : ℝ))
        * (Fintype.card ι - ((block f (f i)).card : ℝ) - 1) := by
  let S := block f (f i)
  let U := Sᶜ
  have hi : i ∈ S := (belongs f _ _).mpr rfl
  have hk (j : ι) (hj : j ∈ S.erase i) (k : ι) (h : k ∈ U) :
      (∑ l, row f i j k l) = U.card - (1:ℝ) := by
    rw [← oneLess h,countIte (U.erase k)]
    refine sum_congr rfl fun l _ => ?_
    simp only [row,show ¬ k ∈ block f (f i) from mem_compl.mp h,
      show j ∈ (block f (f i)).erase i from hj,true_and,U,S,mem_erase,mem_compl,
      ne_comm (a:=k) (b:=l),and_comm,not_false_eq_true]
  have hj (j : ι) (h : j ∈ S.erase i) :
      (∑ k, ∑ l, row f i j k l) = (U.card : ℝ) * (U.card - 1:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const,← sum_congr rfl (hk j h)]
    symm
    apply sum_subset (subset_univ _)
    intro k _ hnk
    apply sum_eq_zero
    intro l _
    exact if_neg fun ha => hnk (mem_compl.mpr ha.2.1)
  have hc : (U.card : ℝ) = (Fintype.card ι : ℝ) - S.card := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_compl_add_card S
  rw [mul_assoc,← oneLess hi,← hc,← nsmul_eq_mul,← sum_const,← sum_congr rfl hj]
  symm
  apply sum_subset (subset_univ _)
  intro j _ h
  apply sum_eq_zero
  intro k _
  apply sum_eq_zero
  intro l _
  exact if_neg (fun hj => h hj.1)


lemma layerTwo (f : ι → ι) :
    s2 (clique f) = ∑ v ∈ labels f, d2 (block f v).card := by
  rw [s2,sumBlocks f (fun i => ∑ j, clique f i j)]
  refine sum_congr rfl fun v hv => ?_
  let S := block f v
  have one (i : ι) (hi : i ∈ S) : (∑ j, clique f i j) = (S.card:ℝ) - 1 := by
    rw [← oneLess hi,countIte (S.erase i)]
    refine sum_congr rfl fun j _ => ?_
    have eq : f i = v := (belongs f i v).mp hi
    simp only [S,clique,mem_erase,belongs,eq,ne_comm (a:=j) (b:=i),eq_comm (a:=v) (b:=f j)]
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul]
  rfl

lemma layerThree (hn : Fintype.card ι = 10000) (f : ι → ι) :
    s3 (clique f) = ∑ v ∈ labels f, d3 (block f v).card := by
  rw [s3,sumBlocks f (fun i => ∑ j, ∑ k, tri (clique f) i j k)]
  refine sum_congr rfl fun v hv => ?_
  let S := block f v
  let U := Sᶜ
  have hc : (U.card : ℝ) = 10000 - S.card := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (card_compl_add_card S).trans hn
  have one (i : ι) (hi : i ∈ S) :
      (∑ j, ∑ k, tri (clique f) i j k) = ((S.card:ℝ)-1)*(10000-S.card) := by
    have t (j) (hj : j ∈ S.erase i) :
        (∑ k, tri (clique f) i j k) = (U.card:ℝ) := by
      rw [countIte U]
      refine sum_congr rfl fun k _ => ?_
      have eq : f i = v := (belongs f i v).mp hi
      simp only [firstCut,eq,U,mem_compl,S]
      rw [if_congr (and_iff_right hj) rfl rfl]
    rw [← oneLess hi,← hc,← nsmul_eq_mul,← sum_const,← sum_congr rfl t]
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    apply sum_eq_zero
    intro k _
    rw [firstCut,(belongs f i v).mp hi]
    exact if_neg fun h => hj h.1
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul,← mul_assoc]
  rfl

lemma layerFour (hn : Fintype.card ι = 10000) (f : ι → ι) :
    s4 (clique f) = ∑ v ∈ labels f, d4 (block f v).card := by
  rw [fourRows,sumBlocks f (fun i => ∑ j, ∑ k, ∑ l, row f i j k l),mul_sum]
  refine sum_congr rfl fun v hv => ?_
  let S := block f v
  have one (i : ι) (hi : i ∈ S) :
      (∑ j, ∑ k, ∑ l, row f i j k l) =
        ((S.card:ℝ)-1)*(10000-S.card)*(10000-(S.card:ℝ)-1) := by
    rw [rowCounts,(belongs f i v).mp hi,hn]
    push_cast
    rfl
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul]
  change 2 * ((S.card:ℝ) * _) = d4 (S.card:ℝ)
  unfold d4 d3 d2
  ring

def branchCost (a : Weights ι) :=
  s2 a / 10000 + s2 a / 1000000000000 + 400 * s3 a / 1000000000000 +
    11000 * s4 a / 10000000000000000

def sharedCost (a : Weights ι) :=
  2 * (s2 a / 10000 + s2 a / 1000000000000) - 100 * s3 a / 1000000000000 -
    11000 * s4 a / 10000000000000000

lemma layerTotal (hn : Fintype.card ι = 10000) (f p : ι → ι)
    (hp : Chooses p (clique f)) (hsmall : ∃ i j, f i ≠ f j)
    (hbig : ∃ i j, i ≠ j ∧ f i = f j) :
    2/3 + branchCost (clique f) ≤ parent p (clique f) ∧
    2 + sharedCost (clique f) ≤ 2 * parent p (clique f) := by
  obtain ⟨x,y,hxy⟩ := hsmall
  obtain ⟨i,j,hij,heq⟩ := hbig
  let u := f i
  have hu : u ∈ labels f := mem_image_of_mem f (mem_univ _)
  have hi : i ∈ block f u := (belongs f _ _).mpr rfl
  have hj : j ∈ block f u := (belongs f _ _).mpr heq.symm
  have two : 2 ≤ (block f u).card := by
    have h := card_le_card (show ({i,j} : Finset ι) ⊆ block f u by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hi
      · exact hj)
    simpa [hij] using h
  have small (v : ι) : (block f v).card < 10000 := by
    rw [← hn,← card_univ]
    apply card_lt_card
    refine ⟨subset_univ _, fun all => ?_⟩
    exact hxy (((belongs f x _).mp (all (mem_univ x))).trans
      ((belongs f y _).mp (all (mem_univ y))).symm)
  let ordinary (v : ι) := deficit (block f v).card - 400 * costT (block f v).card -
      11000 * costW (block f v).card - costH (block f v).card
  let aligned (v : ι) := 2 * deficit (block f v).card + 100 * costT (block f v).card +
      11000 * costW (block f v).card - 2 * costH (block f v).card
  have cost (v : ι) (h : 2 ≤ (block f v).card) : 2/3 ≤ ordinary v ∧ 2 ≤ aligned v := by
    have h' : (2:ℝ) ≤ (block f v).card := by exact_mod_cast h
    have ub : ((block f v).card:ℝ) ≤ 9999 := by
      exact_mod_cast (show (block f v).card ≤ 9999 from Nat.le_of_lt_succ (small v))
    constructor
    · unfold ordinary; linarith only [layerBudget h' ub]
    · unfold aligned; linarith only [commonBudget h' ub]
  have pos (v : ι) (hv : v ∈ labels f) : 0 ≤ ordinary v ∧ 0 ≤ aligned v := by
    have hnz := card_pos.mpr (blockCount f hv)
    by_cases h1 : (block f v).card = 1
    · simp [ordinary,aligned,deficit,costT,costW,costH,d2,d3,d4,h1]
    have c := cost v (by omega)
    exact ⟨le_trans (by norm_num) c.1, le_trans (by norm_num) c.2⟩
  have q1 : 2/3 ≤ ∑ v ∈ labels f, ordinary v :=
    (cost u two).1.trans (single_le_sum (fun v hv => (pos v hv).1) hu)
  have q2 : 2 ≤ ∑ v ∈ labels f, aligned v :=
    (cost u two).2.trans (single_le_sum (fun v hv => (pos v hv).2) hu)
  simp only [ordinary,aligned,deficit,costT,costW,costH,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,← sum_div] at q1 q2
  rw [branchCost,sharedCost,layerTwo,layerThree hn,layerFour hn,parentCount f p hp,sum_sub_distrib]
  constructor
  · linarith only [q1]
  · linarith only [q2]

end RationalDistance
end
end

-- Section Profile
section
noncomputable section
namespace RationalDistance
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

structure Profile (a : Weights ι) (δ : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ a i j
  symm : ∀ i j, a i j = a j i
  diag : ∀ i, a i i = 0
  zero : ∃ i j, i ≠ j ∧ a i j = 0
  triangle : ∀ i j k, i ≠ k → min (a i j) (a j k) ≤ a i k + δ

def active (a : Weights ι) : Finset (ι × ι) := univ.filter fun ij => 0 < a ij.1 ij.2
def trim (a : Weights ι) (t : ℝ) : Weights ι := fun i j => max (a i j-t) 0

lemma Profile.trim_eq {a : Weights ι} {δ : ℝ} (ha : Profile a δ)
    (hδ : 0 ≤ δ) {t : ℝ} (ht : 0 < t) : Profile (trim a t) δ := by
  obtain ⟨u,v,huv,e⟩ := ha.zero
  refine ⟨fun _ _ => le_max_right _ _,fun i j => by simp only [trim,ha.symm i j],
    fun i => by simp [trim,ha.diag,ht.le],⟨u,v,huv,by simp [trim,e,ht.le]⟩,?_⟩
  intro i j k h
  have tri := ha.triangle i j k h
  unfold trim
  rw [← max_min_distrib_right]
  apply max_le
  · rw [min_sub_sub_right]
    exact (sub_le_sub_right tri t).trans (by
      have lb := le_max_left (a i k-t) 0
      linarith)
  · exact add_nonneg (le_max_right _ _) hδ

lemma Chooses.trim_eq {a : Weights ι} {p : ι → ι} (hp : Chooses p a) (t : ℝ) :
    Chooses p (trim a t) := by
  intro i
  exact ⟨(hp i).1,fun j hj => max_le_max (sub_le_sub_right ((hp i).2 j hj) t) le_rfl⟩

lemma trim_smaller {a : Weights ι} {u v : ι} (huv : 0 < a u v) :
    (active (trim a (a u v))).card < (active a).card := by
  apply card_lt_card
  have h : active (trim a (a u v)) ⊆ active a := by
    intro x hx
    obtain ⟨i,j⟩ := x
    have pos : 0 < max (a i j-a u v) 0 := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,huv.trans (sub_pos.mp
      ((lt_max_iff.mp pos).resolve_right (lt_irrefl _)))⟩
  refine (ssubset_iff_of_subset h).mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,?_⟩
  simp [active,trim]

lemma Profile.cluster {a : Weights ι} {δ : ℝ} (ha : Profile a δ) {p : ι → ι}
    (hp : Chooses p a) {t : ℝ} (ht : δ < t) (ht' : 0 < t)
    (hlo : ∀ i j, 0 < a i j → t ≤ a i j) (hne : (active a).Nonempty) :
    ∃ f : ι → ι, (∀ i j, clique f i j = if 0 < a i j then 1 else 0) ∧
      Chooses p (clique f) ∧ (∃ i j, f i ≠ f j) ∧ (∃ i j, i ≠ j ∧ f i = f j) := by
  let r (i j : ι) := i = j ∨ 0 < a i j
  have rt {i j k : ι} (x : r i j) (y : r j k) : r i k := by
    rcases x with rfl | x
    · exact y
    rcases y with rfl | y
    · exact Or.inr x
    by_cases e : i = k
    · exact Or.inl e
    have h := (le_min (hlo _ _ x) (hlo _ _ y)).trans (ha.triangle i j k e)
    exact Or.inr (by linarith)
  have rs {i j : ι} (x : r i j) : r j i := by
    rcases x with rfl | x
    · exact Or.inl rfl
    · exact Or.inr ((ha.symm i j) ▸ x)
  let c (i : ι) := univ.filter (r i)
  have nc (i : ι) : (c i).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
  let f (i : ι) := (c i).min' (nc i)
  have e (i j : ι) : f i = f j ↔ r i j := by
    constructor
    · intro h
      have h1 : r i (f i) := (mem_filter.mp (min'_mem (c i) (nc i))).2
      have h2 : r j (f j) := (mem_filter.mp (min'_mem (c j) (nc j))).2
      rw [h] at h1
      exact rt h1 (rs h2)
    · intro hij
      have eq : c i = c j := by
        ext k
        simp only [c,mem_filter,mem_univ,true_and]
        exact ⟨rt (rs hij),rt hij⟩
      unfold f
      congr
  have eq (i j : ι) : clique f i j = if 0 < a i j then 1 else 0 := by
    by_cases he : i = j
    · subst j; simp [clique,ha.diag]
    simp [clique,e,r,he]
  obtain ⟨u,v,h,h₀⟩ := ha.zero
  obtain ⟨⟨i,j⟩,hij⟩ := hne
  have hn : 0 < a i j := (mem_filter.mp hij).2
  refine ⟨f,eq,?_,⟨u,v,fun q => ?_⟩,i,j,?_,(e i j).mpr (Or.inr hn)⟩
  · intro x
    refine ⟨(hp x).1,fun y hy => ?_⟩
    rw [eq,eq]
    have p := (hp x).2 y hy
    split_ifs <;> first | norm_num | linarith
    all_goals linarith
  · exact (lt_irrefl (0:ℝ)) (h₀ ▸ ((e u v).mp q).resolve_left h)
  · rintro rfl; simp [ha.diag] at hn

lemma sumScale {a b c : Weights ι} {p : ι → ι} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i j, a i j = b i j + t * c i j) :
    parent p a = parent p b + t * parent p c ∧
    s2 a = s2 b + t * s2 c ∧
    s3 a ≤ s3 b + t * s3 c ∧
    s4 a ≤ s4 b + t * s4 c := by
  have mx (x y : ℝ) : max (x + t*y) 0 ≤ max x 0 + t * max y 0 :=
    max_le (add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_left (le_max_left ..) ht))
      (add_nonneg (le_max_right ..) (mul_nonneg ht (le_max_right ..)))
  refine ⟨by simp only [parent,h,sum_add_distrib,← mul_sum],
    by simp only [s2,h,sum_add_distrib,← mul_sum],?_,?_⟩
  · simp only [s3,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    unfold tri
    split
    · simp only [h]
      rw [show b i j + t * c i j - (b i k + t * c i k) =
        b i j - b i k + t * (c i j-c i k) by ring]
      exact mx _ _
    simp
  · simp only [s4,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
      sum_le_sum fun l _ => ?_
    unfold quad
    split
    · simp only [h]
      rw [show b i j + t * c i j + (b k l + t * c k l) -
        (b i k + t * c i k + (b j l + t * c j l)) =
        b i j + b k l - (b i k + b j l) + t * (c i j+c k l - (c i k+c j l)) by ring]
      exact mx _ _
    simp

end RationalDistance
end
end

-- Section Weighted
section
noncomputable section
namespace RationalDistance
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

def binary (a : Weights ι) : Weights ι := fun i j => if 0 < a i j then 1 else 0

private lemma binaryBound (a : Weights ι) (i j : ι) :
    0 ≤ binary a i j ∧ binary a i j ≤ 1 := by unfold binary; split <;> norm_num

lemma costBound (hn : Fintype.card ι = 10000) (a : Weights ι) (p : ι → ι) :
    branchCost (binary a) ≤ 40000 + parent p (binary a) := by
  let b := binary a
  have pm : 0 ≤ parent p b := sum_nonneg fun i _ => (binaryBound a i (p i)).1
  have h2 : s2 b ≤ ∑ _i : ι, ∑ _j : ι, (1:ℝ) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => (binaryBound a i j).2
  have h3 : s3 b ≤ ∑ _i : ι, ∑ _j : ι, ∑ _k : ι, (1:ℝ) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    unfold tri
    split
    · exact max_le (sub_le_self _ (binaryBound a i k).1 |>.trans (binaryBound a i j).2) zero_le_one
    · exact zero_le_one
  have h4 : s4 b ≤ ∑ _i : ι, ∑ _j : ι, ∑ _k : ι, ∑ _l : ι, (2:ℝ) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
      sum_le_sum fun l _ => ?_
    unfold quad
    split
    · refine max_le ?_ (by norm_num)
      change binary a i j + binary a k l - (binary a i k + binary a j l) ≤ 2
      linarith only [(binaryBound a i j).2,(binaryBound a k l).2,
        (binaryBound a i k).1,(binaryBound a j l).1]
    · norm_num
  simp only [sum_const,card_univ,nsmul_eq_mul,hn,Nat.cast_ofNat] at h2 h3 h4
  change branchCost b ≤ 40000 + parent p b
  unfold branchCost
  linarith only [h2,h3,h4,pm]

lemma Profile.weighted (hn : Fintype.card ι = 10000) {a : Weights ι} {p : ι → ι}
    {δ : ℝ} (ha : Profile a δ) (hp : Chooses p a) (hδ : 0 ≤ δ) (x y : ι) :
    branchCost a + 2/3 * a x y ≤ parent p a + 40001 * (active a).card * δ := by
  suffices ∀ n : ℕ, (active a).card ≤ n →
      branchCost a + 2/3 * a x y ≤ parent p a + 40001 * n * δ from this _ le_rfl
  intro n
  induction n generalizing a with
  | zero =>
    intro le
    have z : a = fun _ _ => 0 := by
      funext i j
      apply le_antisymm _ (ha.nonneg i j)
      by_contra! h
      have h' : (active a).Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩
      exact (card_pos.mpr h').not_ge le
    rw [z]; simp [branchCost,s2,s3,s4,tri,quad,parent]
  | succ n ih =>
    intro le
    by_cases h : (active a).Nonempty
    · obtain ⟨⟨u,v⟩,hmem,minimal⟩ := exists_min_image (active a) (fun e => a e.1 e.2) h
      let t := a u v
      have ht : 0 < t := (mem_filter.mp hmem).2
      have minpos : ∀ i j, 0 < a i j → t ≤ a i j := fun i j hij =>
        minimal (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩)
      let b := trim a t
      have dec : (active b).card ≤ n :=
        Nat.le_of_lt_succ ((trim_smaller ht).trans_le le)
      have recb := ih (ha.trim_eq hδ ht) (hp.trim_eq t) dec
      let c := binary a
      have splitw (i j : ι) : a i j = b i j + t * c i j := by
        by_cases h' : 0 < a i j
        · simp [b,c,trim,binary,h',max_eq_left (sub_nonneg.mpr (minpos _ _ h'))]
        have e := le_antisymm (not_lt.mp h') (ha.nonneg i j)
        simp [b,c,trim,binary,e,ht.le]
      obtain ⟨ep,e₂,e₃,e₄⟩ := sumScale (p:=p) ht.le splitw
      have cb : branchCost a ≤ branchCost b + t * branchCost c := by
        unfold branchCost
        linarith only [e₂,e₃,e₄]
      have pay : branchCost c + 2/3 ≤ parent p c + 40001 * δ / t := by
        rcases lt_or_ge δ t with good|bad
        · obtain ⟨f,e,ch,q,r⟩ := ha.cluster hp good ht minpos h
          have ec : clique f = c := funext fun i => funext (e i)
          have cost := (layerTotal hn f p ch q r).1
          rw [ec] at cost
          linarith only [cost,show 0 ≤ 40001 * δ / t by positivity]
        · have v' : 40001 ≤ 40001 * δ / t := (le_div_iff₀ ht).mpr
            (mul_le_mul_of_nonneg_left bad (by norm_num))
          have k : branchCost c ≤ 40000 + parent p c := costBound hn a p
          linarith only [k,v']
      have pay' := mul_le_mul_of_nonneg_left pay ht.le
      rw [mul_add,mul_add t (parent p c),mul_div_cancel₀ _ ht.ne'] at pay'
      have xy : a x y ≤ b x y + t := sub_le_iff_le_add.mp (le_max_left _ _)
      push_cast
      linarith only [recb,cb,ep,pay',xy]
    · have q := ih ha hp (by rw [not_nonempty_iff_eq_empty.mp h,card_empty]; omega)
      push_cast
      linarith only [q,hδ]

lemma scaledCosts {a b : Weights ι} (p : ι → ι) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i j, a i j = t * b i j) :
    parent p a = t * parent p b ∧ sharedCost a = t * sharedCost b := by
  have e₂ : s2 a = t * s2 b := by simp only [s2,h,mul_sum]
  have e₃ : s3 a = t * s3 b := by
    simp only [s3,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    unfold tri
    split
    · rw [h,h,mul_max_of_nonneg _ _ ht,mul_zero,mul_sub]
    · rw [mul_zero]
  have e₄ : s4 a = t * s4 b := by
    simp only [s4,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    unfold quad
    split
    · simp only [h,mul_max_of_nonneg _ _ ht,mul_zero,mul_sub,mul_add]
    · rw [mul_zero]
  constructor
  · simp only [parent,h,mul_sum]
  unfold sharedCost
  rw [e₂,e₃,e₄]
  ring

lemma Profile.aligned (hn : Fintype.card ι = 10000) {a : Weights ι} {p : ι → ι}
    (ha : Profile a 0) (hp : Chooses p a) {t : ℝ} (ht : 0 < t)
    (h : ∀ i j, 0 < a i j → a i j = t) (ne : (active a).Nonempty) :
    2*t + sharedCost a ≤ 2 * parent p a := by
  obtain ⟨f,e,ch,q,r⟩ := ha.cluster hp ht ht (fun i j h' => (h i j h').ge) ne
  have splitw (i j : ι) : a i j = t * clique f i j := by
    rw [e]
    split
    · rename_i hij; rw [h i j hij,mul_one]
    · rename_i hij; rw [mul_zero]; exact (ha.nonneg i j).antisymm' (not_lt.mp hij)
  obtain ⟨ep,ec⟩ := scaledCosts p ht.le splitw
  rw [ep,ec]
  linarith only [mul_le_mul_of_nonneg_left (layerTotal hn f p ch q r).2 ht.le]

end RationalDistance
end
end

-- Section Correction
section
noncomputable section
namespace RationalDistance
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

abbrev T3 (ι : Type) := ι → ι → ι → ℝ
abbrev T4 (ι : Type) := ι → ι → ι → ι → ℝ

def m4 (a : Weights ι) (i j k l : ι) := a i j + a k l
def corr3 (a b : Weights ι) (D : T3 ι) (i j k : ι) :=
  if Dist3 i j k then D i j k - a i j - b i j else 0
def corr4 (a b : Weights ι) (D : T4 ι) (i j k l : ι) :=
  if Dist4 i j k l then D i j k l - m4 a i j k l - m4 b i j k l else 0
def C3 (a b : Weights ι) (D : T3 ι) := ∑ i, ∑ j, ∑ k, corr3 a b D i j k
def C4 (a b : Weights ι) (D : T4 ι) := ∑ i, ∑ j, ∑ k, ∑ l, corr4 a b D i j k l

structure Bounds (a b : Weights ι) (D : T3 ι) (Q : T4 ι) (τ : ℝ) : Prop where
  triA : ∀ i j k, Dist3 i j k →
    min (a i j + b i k) (a i k + b i j) ≤ D i j k + τ
  triB : ∀ i j k, Dist3 i j k →
    min (a i j + b j k) (a j k + b i j) ≤ D i j k + τ
  quadA : ∀ i j k l, Dist4 i j k l →
    min (m4 a i j k l + m4 b i k j l) (m4 a i k j l + m4 b i j k l) ≤ Q i j k l + τ
  quadB : ∀ i j k l, Dist4 i j k l →
    min (m4 a i j k l + m4 b i l k j) (m4 a i l k j + m4 b i j k l) ≤ Q i j k l + τ

private lemma cost_general {x y x' y' L : ℝ}
    (h : min (x+y') (x'+y) ≤ L) :
    0 ≤ L - x - y + max (x-x') 0 + max (y-y') 0 := by
  rcases min_le_iff.mp h with h|h
  · linarith only [h,le_max_right (x-x') 0,le_max_left (y-y') 0]
  · linarith only [h,le_max_left (x-x') 0,le_max_right (y-y') 0]

private lemma cost_aligned {x y z L : ℝ} (h : min (x+y) (y+x) ≤ L)
    (h' : min (x+z) (z+x) ≤ L) :
    max (y-z) 0 + z - x ≤ L - x - x := by
  rw [add_comm y x,min_self] at h
  rw [add_comm z x,min_self] at h'
  rw [sub_le_iff_le_add,← le_sub_iff_add_le]
  exact max_le (by linarith only [h]) (by linarith only [h'])

private lemma rot (f : T3 ι) :
    (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f i j k := by
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]

private lemma rot' (f : T3 ι) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k :=
  (rot (fun i j k => f j k i)).symm

variable {a b : Weights ι} {D : T3 ι} {Q : T4 ι} {τ : ℝ}

lemma Bounds.general (h : Bounds a b D Q τ) (hn : Fintype.card ι = 10000) (hτ : 0 ≤ τ) :
    0 ≤ C3 a b D + s3 a + s3 b + 1000000000000*τ ∧
    0 ≤ C4 a b Q + s4 a + s4 b + 10000000000000000*τ := by
  have h3 (i j k) : 0 ≤ corr3 a b D i j k + tri a i j k + tri b i j k + τ := by
    unfold corr3 tri
    split
    · rename_i d; linarith only [cost_general (h.triA i j k d)]
    · simpa using hτ
  have h4 (i j k l) : 0 ≤ corr4 a b Q i j k l + quad a i j k l + quad b i j k l + τ := by
    unfold corr4 quad
    split
    · rename_i d
      have r := cost_general (h.quadA i j k l d)
      unfold m4 at r ⊢
      linarith only [r]
    · simpa using hτ
  have r3 := sum_nonneg (s:=univ) fun i _ => sum_nonneg (s:=univ) fun j _ =>
    sum_nonneg (s:=univ) fun k _ => h3 i j k
  have r4 := sum_nonneg (s:=univ) fun i _ => sum_nonneg (s:=univ) fun j _ =>
    sum_nonneg (s:=univ) fun k _ => sum_nonneg (s:=univ) fun l _ => h4 i j k l
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hn,Nat.cast_ofNat] at r3 r4
  constructor
  · unfold C3 s3; linarith only [r3]
  · unfold C4 s4; linarith only [r4]

private def edge3 (a : Weights ι) (i j k : ι) := if Dist3 i j k then a i j else 0
private def edge4 (a : Weights ι) (i j k l : ι) := if Dist4 i j k l then m4 a i j k l else 0

lemma Bounds.aligned3 (h : Bounds a a D Q 0) (hs : ∀ i j, a i j = a j i) :
    s3 a ≤ C3 a a D := by
  have one (i j k : ι) :
      tri a k i j + edge3 a j k i - edge3 a i j k ≤ corr3 a a D i j k := by
    by_cases d : Dist3 i j k
    · have d' : Dist3 k i j := by unfold Dist3 at *; grind
      have d'' : Dist3 j k i := by unfold Dist3 at *; grind
      simp only [tri,edge3,corr3,d,d',d'',if_true,hs k i,hs k j]
      exact cost_aligned (by simpa using h.triA i j k d) (by simpa using h.triB i j k d)
    · have d' : ¬ Dist3 k i j := by unfold Dist3 at *; grind
      have d'' : ¬ Dist3 j k i := by unfold Dist3 at *; grind
      simp [tri,edge3,corr3,d,d',d'']
  have r := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun k _ => one i j k
  simp only [sum_add_distrib,sum_sub_distrib] at r
  rw [rot (tri a),rot' (edge3 a),add_sub_cancel_right] at r
  exact r

lemma Bounds.aligned4 (h : Bounds a a D Q 0) (hs : ∀ i j, a i j = a j i) :
    s4 a ≤ C4 a a Q := by
  have one (i j k l : ι) :
      quad a i k l j + edge4 a i l j k - edge4 a i j k l ≤ corr4 a a Q i j k l := by
    by_cases d : Dist4 i j k l
    · have d' : Dist4 i k l j := by unfold Dist4 Dist3 at *; grind
      have d'' : Dist4 i l j k := by unfold Dist4 Dist3 at *; grind
      simp only [quad,edge4,corr4,d,d',d'',if_true,m4,hs l j,hs k j]
      have u := h.quadA i j k l d
      have v := h.quadB i j k l d
      simp only [m4,hs k j,add_zero] at u v
      exact cost_aligned u v
    · have d' : ¬ Dist4 i k l j := by unfold Dist4 Dist3 at *; grind
      have d'' : ¬ Dist4 i l j k := by unfold Dist4 Dist3 at *; grind
      simp [quad,edge4,corr4,d,d',d'']
  apply sum_le_sum (s:=univ)
  intro i _
  have r := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun k _ =>
    sum_le_sum (s:=univ) fun l _ => one i j k l
  simp only [sum_add_distrib,sum_sub_distrib] at r
  rw [rot' (quad a i),rot (edge4 a i),add_sub_cancel_right] at r
  exact r

end RationalDistance
end
end

-- Section LocalInequality
section
noncomputable section
namespace RationalDistance
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

def price (a : Weights ι) :=
  s2 a / 10000 + s2 a / 1000000000000 + 100 * s3 a / 1000000000000

def correction (a b : Weights ι) (D : T3 ι) (Q : T4 ι) :=
  300 * C3 a b D / 1000000000000 + 11000 * C4 a b Q / 10000000000000000

def Pays (a b : Weights ι) (D : T3 ι) (Q : T4 ι)
    (p q : ι → ι) (r s τ : ℝ) : Prop :=
  price a + price b + r + s ≤ parent p a + parent q b +
    correction a b D Q + 10000000000000 * τ

variable {a b : Weights ι} {D : T3 ι} {Q : T4 ι} {τ t r s : ℝ} {p q : ι → ι}

lemma Profile.relaxed (hn : Fintype.card ι = 10000)
    (ha : Profile a τ) (hp : Chooses p a) (hτ : 0 ≤ τ) (i j : ι) :
    branchCost a + 2/3 * a i j ≤ parent p a + 4500000000000 * τ := by
  have bound : ((active a).card:ℝ) ≤ 100000000 := by
    have h := card_le_univ (active a)
    rw [Fintype.card_prod,hn] at h
    exact_mod_cast h
  linarith only [ha.weighted hn hp hτ i j,
    mul_le_mul_of_nonneg_right bound hτ,hτ]

lemma paidBySpreads (hn : Fintype.card ι = 10000)
    (ha : Profile a τ) (hb : Profile b τ) (hp : Chooses p a) (hq : Chooses q b)
    (hτ : 0 ≤ τ) (h : Bounds a b D Q τ) {i j k l : ι}
    (pay : r+s ≤ 2/3 * (a i j+b k l)) : Pays a b D Q p q r s τ := by
  obtain ⟨c₃,c₄⟩ := h.general hn hτ
  have ap := ha.relaxed hn hp hτ i j
  have bp := hb.relaxed hn hq hτ k l
  unfold branchCost at ap bp
  unfold Pays price correction
  linarith only [c₃,c₄,ap,bp,pay,hτ]

lemma paidAtInfinity (hn : Fintype.card ι = 10000)
    (ha : Profile a τ) (hb : Profile b τ) (hp : Chooses p a) (hq : Chooses q b)
    (hτ : 0 ≤ τ) (h : Bounds a b D Q τ) : Pays a b D Q p q 0 0 τ := by
  obtain ⟨i,j,_,_⟩ := ha.zero
  exact paidBySpreads hn ha hb hp hq hτ h (i:=i) (j:=j) (k:=i) (l:=j)
    (by linarith only [ha.nonneg i j,hb.nonneg i j])

structure Levels (a : Weights ι) (r t : ℝ) : Prop where
  cap : r ≤ t
  discrete : ∀ i j, 0 < a i j → a i j = t ∨ 2*t ≤ a i j
  present : 0 < r → (active a).Nonempty

lemma Levels.exists_ge (h : Levels a r t) (ha : Profile a 0) (ht : 0 < t) :
    ∃ i j, r ≤ a i j := by
  rcases lt_or_ge 0 r with hr|hr
  · obtain ⟨⟨i,j⟩,hij⟩ := h.present hr
    refine ⟨i,j,h.cap.trans ?_⟩
    rcases h.discrete _ _ ((mem_filter.mp hij).2) with h'|h' <;> linarith
  · obtain ⟨i,j,_,_⟩ := ha.zero
    exact ⟨i,j,hr.trans (ha.nonneg i j)⟩

lemma paidAtFinite (hn : Fintype.card ι = 10000)
    (ha : Profile a 0) (hb : Profile b 0) (hp : Chooses p a) (hq : Chooses q b)
    (ht : 0 < t) (h : Bounds a b D Q 0) (la : Levels a r t) (lb : Levels b s t)
    (parity : ∀ i j, a i j ≤ t → b i j ≤ t → a i j = b i j) :
    Pays a b D Q p q r s 0 := by
  obtain ⟨i,j,ar⟩ := la.exists_ge ha ht
  obtain ⟨k,l,bs⟩ := lb.exists_ge hb ht
  by_cases bigA : ∃ x y, 2*t ≤ a x y
  · obtain ⟨x,y,hxy⟩ := bigA
    exact paidBySpreads hn ha hb hp hq le_rfl h (i:=x) (j:=y) (k:=k) (l:=l)
      (by linarith only [hxy,bs,la.cap,lb.cap])
  by_cases bigB : ∃ x y, 2*t ≤ b x y
  · obtain ⟨x,y,hxy⟩ := bigB
    exact paidBySpreads hn ha hb hp hq le_rfl h (i:=i) (j:=j) (k:=x) (l:=y)
      (by linarith only [hxy,ar,la.cap,lb.cap])
  have va (x y) (pos : 0 < a x y) : a x y = t :=
    (la.discrete x y pos).resolve_right (fun e => bigA ⟨x,y,e⟩)
  have vb (x y) (pos : 0 < b x y) : b x y = t :=
    (lb.discrete x y pos).resolve_right (fun e => bigB ⟨x,y,e⟩)
  have eq : a = b := by
    ext x y
    exact parity x y (by rcases lt_or_ge 0 (a x y) with p'|p'
                         · exact (va x y p').le
                         · exact p'.trans ht.le)
                     (by rcases lt_or_ge 0 (b x y) with p'|p'
                         · exact (vb x y p').le
                         · exact p'.trans ht.le)
  subst b
  by_cases ne : (active a).Nonempty
  · have left := ha.aligned hn hp ht va ne
    have right := ha.aligned hn hq ht va ne
    have cc₃ := h.aligned3 ha.symm
    have cc₄ := h.aligned4 ha.symm
    unfold sharedCost at left right
    unfold Pays price correction
    linarith only [left,right,cc₃,cc₄,la.cap,lb.cap]
  · exact paidBySpreads hn ha hb hp hq le_rfl h (i:=i) (j:=j) (k:=k) (l:=l)
      (by linarith only [le_of_not_gt (fun pr => ne (la.present pr)),
        le_of_not_gt (fun ps => ne (lb.present ps)),ha.nonneg i j,ha.nonneg k l])

end RationalDistance
end
end

-- Section LogPairs
section
/- A paired configuration and a single local logarithm.
All local inequalities are invariant under rescaling either projection separately. -/
noncomputable section
namespace RationalDistance
open Finset
variable {ι K : Type} [Fintype ι] [LinearOrder ι] [Field K]

structure LogPlace (L : K → ℝ) (τ : ℝ) : Prop where
  neg : ∀ x, L (-x) = L x
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → L (x*y) = L x + L y
  triangle : ∀ {x y}, x ≠ 0 → y ≠ 0 → x-y ≠ 0 → L (x-y) ≤ max (L x) (L y) + τ

def diff (z : ι → K) (i j : ι) := z i - z j
def loss (L : K → ℝ) (z : ι → K) (α : ℝ) : Weights ι :=
  fun i j => if i = j then 0 else α - L (diff z i j)

structure Radius (L : K → ℝ) (z : ι → K) (α : ℝ) : Prop where
  bounds : ∀ i j, i ≠ j → L (diff z i j) ≤ α
  attains : ∃ i j, i ≠ j ∧ L (diff z i j) = α

def area (z w : ι → K) (i j k : ι) :=
  diff z i j * diff w i k - diff z i k * diff w i j
def paired (z : ι → K) (i j k l : ι) := diff z i j * diff z k l
def circle (z w : ι → K) (i j k l : ι) :=
  paired z i j k l * paired w i k j l - paired z i k j l * paired w i j k l

structure Regular (z w : ι → K) : Prop where
  left : Function.Injective z
  right : Function.Injective w
  straight : ∀ i j k, Dist3 i j k → area z w i j k ≠ 0
  round : ∀ i j k l, Dist4 i j k l → circle z w i j k l ≠ 0
  square : ∀ i j, i ≠ j → ∃ r : K, r ≠ 0 ∧ diff z i j * diff w i j = r*r

def loss3 (L : K → ℝ) (z w : ι → K) (α β : ℝ) : T3 ι :=
  fun i j k => α+β-L (area z w i j k)
def loss4 (L : K → ℝ) (z w : ι → K) (α β : ℝ) : T4 ι :=
  fun i j k l => 2*α+2*β-L (circle z w i j k l)

variable {z w : ι → K} {L : K → ℝ} {α β τ : ℝ} {i j k l : ι}

lemma diff_ne (hz : Function.Injective z) (hij : i ≠ j) : diff z i j ≠ 0 :=
  sub_ne_zero.mpr (hz.ne hij)

lemma paired_ne (hz : Function.Injective z) (hij : i ≠ j) (hkl : k ≠ l) :
    paired z i j k l ≠ 0 :=
  mul_ne_zero (diff_ne hz hij) (diff_ne hz hkl)

lemma loss_of_ne (L : K → ℝ) (z : ι → K) (α : ℝ) (h : i ≠ j) :
    loss L z α i j = α - L (diff z i j) := ite_eq_right h

lemma Radius.profile (r : Radius L z α) (h : LogPlace L τ) (ht : 0 ≤ τ)
    (hz : Function.Injective z) : Profile (loss L z α) τ := by
  obtain ⟨u,v,huv,he⟩ := r.attains
  have nn (i j : ι) : 0 ≤ loss L z α i j := by
    by_cases e : i = j
    · simp [loss,e]
    rw [loss_of_ne _ _ _ e]
    exact sub_nonneg.mpr (r.bounds i j e)
  refine ⟨nn,?_,fun i => by simp [loss],⟨u,v,huv,by rw [loss_of_ne _ _ _ huv,he,sub_self]⟩,?_⟩
  · intro i j
    by_cases hij : i = j
    · rw [hij]
    rw [loss_of_ne _ _ _ hij,loss_of_ne _ _ _ (Ne.symm hij)]
    unfold diff
    rw [← neg_sub (z j) (z i),h.neg]
  · intro i j k hik
    by_cases hij : i = j
    · subst j
      exact (min_le_right _ _).trans (le_add_of_nonneg_right ht)
    by_cases hjk : j = k
    · subst j
      exact (min_le_left _ _).trans (le_add_of_nonneg_right ht)
    have heq : diff z i j - diff z k j = diff z i k := by unfold diff; ring
    have e := h.triangle (diff_ne hz hij) (diff_ne hz (Ne.symm hjk)) (by rw [heq]; exact diff_ne hz hik)
    rw [heq,show diff z k j = -diff z j k from (neg_sub _ _).symm,h.neg] at e
    rw [loss_of_ne _ _ _ hij,loss_of_ne _ _ _ hjk,loss_of_ne _ _ _ hik,min_le_iff]
    rcases le_total (L (diff z i j)) (L (diff z j k)) with a|a
    · rw [max_eq_right a] at e
      exact Or.inr (by linarith only [e])
    · rw [max_eq_left a] at e
      exact Or.inl (by linarith only [e])

lemma LogPlace.detCost (h : LogPlace L τ) {X Y U V : K}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (ne : X*V-Y*U ≠ 0) (α β : ℝ) :
    min ((α-L X)+(β-L V)) ((α-L Y)+(β-L U)) ≤ α+β-L (X*V-Y*U)+τ := by
  have e := h.triangle (mul_ne_zero hX hV) (mul_ne_zero hY hU) ne
  rw [h.mul hX hV,h.mul hY hU] at e
  rw [min_le_iff]
  rcases le_total (L X + L V) (L Y + L U) with a|a
  · rw [max_eq_right a] at e
    exact Or.inr (by linarith only [e])
  · rw [max_eq_left a] at e
    exact Or.inl (by linarith only [e])

lemma LogPlace.pairedCost (h : LogPlace L τ) (hz : Function.Injective z)
    (α : ℝ) (hij : i ≠ j) (hkl : k ≠ l) :
    m4 (loss L z α) i j k l = 2*α-L (paired z i j k l) := by
  rw [m4,loss_of_ne _ _ _ hij,loss_of_ne _ _ _ hkl,paired,h.mul (diff_ne hz hij) (diff_ne hz hkl)]
  ring

lemma LogPlace.detBounds (h : LogPlace L τ) (g : Regular z w) (α β : ℝ) :
    Bounds (loss L z α) (loss L w β) (loss3 L z w α β) (loss4 L z w α β) τ := by
  constructor
  · intro i j k hij
    rw [loss_of_ne _ _ _ hij.1,loss_of_ne _ _ _ hij.2.1,
      loss_of_ne _ _ _ hij.2.1,loss_of_ne _ _ _ hij.1]
    exact h.detCost (diff_ne g.left hij.1) (diff_ne g.left hij.2.1)
      (diff_ne g.right hij.1) (diff_ne g.right hij.2.1) (g.straight i j k hij) α β
  · intro i j k hij
    have e : area z w i j k = diff z i j * diff w j k - diff z j k * diff w i j := by
      unfold area diff; ring
    rw [loss_of_ne _ _ _ hij.1,loss_of_ne _ _ _ hij.2.2,
      loss_of_ne _ _ _ hij.2.2,loss_of_ne _ _ _ hij.1,loss3,e]
    exact h.detCost (diff_ne g.left hij.1) (diff_ne g.left hij.2.2)
      (diff_ne g.right hij.1) (diff_ne g.right hij.2.2) (e ▸ g.straight i j k hij) α β
  · intro i j k l hij
    rw [h.pairedCost g.left α hij.1.1 hij.2.2.2,h.pairedCost g.right β hij.1.2.1 hij.2.2.1,
      h.pairedCost g.left α hij.1.2.1 hij.2.2.1,h.pairedCost g.right β hij.1.1 hij.2.2.2]
    exact h.detCost (paired_ne g.left hij.1.1 hij.2.2.2) (paired_ne g.left hij.1.2.1 hij.2.2.1)
      (paired_ne g.right hij.1.1 hij.2.2.2) (paired_ne g.right hij.1.2.1 hij.2.2.1)
      (g.round i j k l hij) (2*α) (2*β)
  · intro i j k l hij
    have e : -circle z w i j k l =
        paired z i j k l * paired w i l k j - paired z i l k j * paired w i j k l := by
      unfold circle paired diff; ring
    have ne := neg_ne_zero.mpr (g.round i j k l hij)
    rw [e] at ne
    rw [h.pairedCost g.left α hij.1.1 hij.2.2.2,h.pairedCost g.right β hij.2.1 hij.1.2.2.symm,
      h.pairedCost g.left α hij.2.1 hij.1.2.2.symm,h.pairedCost g.right β hij.1.1 hij.2.2.2,
      loss4,← h.neg (circle z w i j k l),e]
    exact h.detCost (paired_ne g.left hij.1.1 hij.2.2.2) (paired_ne g.left hij.2.1 hij.1.2.2.symm)
      (paired_ne g.right hij.1.1 hij.2.2.2) (paired_ne g.right hij.2.1 hij.1.2.2.symm)
      ne (2*α) (2*β)

end RationalDistance
end
end

-- Section PlaceLevels
section
/- Discreteness and square products synchronize the two one-level partitions.
The configuration can vary from point to point and so can the valued field. -/
noncomputable section
namespace RationalDistance
open Finset
variable {ι K : Type} [Fintype ι] [LinearOrder ι] [Field K]
variable {a b : Weights ι} {τ t α β : ℝ}

lemma Profile.chooseParents (ha : Profile a τ) :
    ∃ p : ι → ι, Chooses p a ∧ ∀ i, (∃ j, j < i) → p i < i := by
  have f (i : ι) : ∃ x, (x ≤ i ∧ ∀ j, j ≤ i → a i j ≤ a i x) ∧ ((∃ j, j < i) → x < i) := by
    by_cases h : ∃ j, j < i
    · let s := univ.filter (fun j => j < i)
      have ne : s.Nonempty := by
        obtain ⟨j,hj⟩ := h
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      obtain ⟨x,hx,hmax⟩ := exists_max_image s (a i) ne
      have hi := (mem_filter.mp hx).2
      refine ⟨x,⟨hi.le,?_⟩,fun _ => hi⟩
      intro j hj
      rcases hj.eq_or_lt with rfl|hlt
      · rw [ha.diag]; exact ha.nonneg _ _
      · exact hmax j (mem_filter.mpr ⟨mem_univ _,hlt⟩)
    · refine ⟨i,⟨le_rfl,?_⟩,fun e => False.elim (h e)⟩
      intro j hj
      rw [hj.eq_or_lt.resolve_right (fun e => h ⟨j,e⟩)]
  choose p hp using f
  exact ⟨p,fun i => (hp i).1,fun i => (hp i).2⟩

lemma Profile.incident (ha : Profile a 0) (x : ι) :
    ∃ y, x ≠ y ∧ a x y = 0 := by
  obtain ⟨u,v,huv,e⟩ := ha.zero
  by_cases hx : x = u
  · subst x; exact ⟨v,huv,e⟩
  by_cases hy : x = v
  · subst x; exact ⟨u,huv.symm,(ha.symm _ _).trans e⟩
  have h := ha.triangle u x v huv
  rw [e,zero_add,ha.symm u x,min_le_iff] at h
  rcases h with h|h
  · exact ⟨u,hx,le_antisymm h (ha.nonneg _ _)⟩
  · exact ⟨v,hy,le_antisymm h (ha.nonneg _ _)⟩

lemma Profile.shared (ha : Profile a 0) (hb : Profile b 0) :
    ∃ i j, i ≠ j ∧ a i j = 0 ∧ b i j = 0 := by
  obtain ⟨i,j,hij,u⟩ := ha.zero
  obtain ⟨k,hik,v⟩ := hb.incident i
  have x := ha.triangle i k j hij
  have y := hb.triangle i j k hik
  rw [u,zero_add,ha.symm k j,min_le_iff] at x
  rw [v,zero_add,min_le_iff] at y
  rcases x with x|x
  · exact ⟨i,k,hik,le_antisymm x (ha.nonneg _ _),v⟩
  rcases y with y|y
  · exact ⟨i,j,hij,u,le_antisymm y (hb.nonneg _ _)⟩
  by_cases eq : j = k
  · subst k; exact ⟨i,j,hij,u,v⟩
  exact ⟨j,k,eq,le_antisymm x (ha.nonneg _ _),le_antisymm y (hb.nonneg _ _)⟩

structure DiscreteLog (L : K → ℝ) (t : ℝ) : Prop extends LogPlace L 0 where
  pos : 0 < t
  lattice : ∀ {x}, x ≠ 0 → ∃ m : ℤ, L x = (m:ℝ)*t

variable {L : K → ℝ} {z w : ι → K}

lemma DiscreteLog.steps (h : DiscreteLog L t) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (pos : 0 < L x - L y) : L x - L y = t ∨ 2*t ≤ L x - L y := by
  obtain ⟨m,hm⟩ := h.lattice hx
  obtain ⟨n,hn⟩ := h.lattice hy
  have e : L x - L y = ((m-n:ℤ):ℝ)*t := by rw [hm,hn,Int.cast_sub,sub_mul]
  rw [e] at pos ⊢
  have hp : 0 < m-n := by exact_mod_cast (pos_of_mul_pos_left pos h.pos.le)
  rcases (show 1 ≤ m-n from hp).eq_or_lt with eq|lt
  · left; rw [← eq,Int.cast_one,one_mul]
  · right
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ m-n from lt)) h.pos.le

lemma DiscreteLog.levels (h : DiscreteLog L t) (hz : Function.Injective z)
    (rz : Radius L z α) {r : ℝ} (cap : r ≤ t)
    (pr : 0 < r → (active (loss L z α)).Nonempty) : Levels (loss L z α) r t := by
  obtain ⟨u,v,huv,eq⟩ := rz.attains
  refine ⟨cap,?_,pr⟩
  intro i j hij
  by_cases e : i = j
  · simp [loss,e] at hij
  rw [loss_of_ne _ _ _ e,← eq] at hij ⊢
  exact h.steps (diff_ne hz huv) (diff_ne hz e) hij

lemma DiscreteLog.parity (h : DiscreteLog L t) (g : Regular z w)
    (rz : Radius L z α) (rw' : Radius L w β) (i j : ι)
    (az : loss L z α i j ≤ t) (bw : loss L w β i j ≤ t) :
    loss L z α i j = loss L w β i j := by
  have a := rz.profile h.toLogPlace le_rfl g.left
  have b := rw'.profile h.toLogPlace le_rfl g.right
  by_cases eq : i = j
  · subst j; rw [a.diag,b.diag]
  obtain ⟨u,v,huv,hu,hv⟩ := a.shared b
  obtain ⟨r,hr,er⟩ := g.square u v huv
  obtain ⟨s,hs,es⟩ := g.square i j eq
  have sr := congrArg L er
  have ss := congrArg L es
  rw [h.mul (diff_ne g.left huv) (diff_ne g.right huv),h.mul hr hr] at sr
  rw [h.mul (diff_ne g.left eq) (diff_ne g.right eq),h.mul hs hs] at ss
  rw [loss_of_ne _ _ _ huv] at hu hv
  have sum : loss L z α i j + loss L w β i j = 2*(L r - L s) := by
    rw [loss_of_ne _ _ _ eq,loss_of_ne _ _ _ eq]
    linarith only [hu,hv,sr,ss]
  rcases lt_or_ge 0 (L r - L s) with pos|neg
  · have low : t ≤ L r - L s := by
      rcases h.steps hr hs pos with l|l <;> linarith only [l,h.pos]
    linarith only [low,az,bw,sum]
  · linarith only [a.nonneg i j,b.nonneg i j,neg,sum]

end RationalDistance
end
end

-- Section WeighPlaces
section
/- A positive summation law lets us isolate the use of the number-field
   product formula from both the combinatorial proof and the arithmetic data. -/
noncomputable section
namespace RationalDistance
open Finset
variable {ι K P : Type} [Fintype ι] [LinearOrder ι] [Field K]

structure Summation (R : (P → ℝ) → ℝ → Prop) : Prop where
  zero : R (fun _ => 0) 0
  add : ∀ {f g x y}, R f x → R g y → R (fun v => f v + g v) (x+y)
  sub : ∀ {f g x y}, R f x → R g y → R (fun v => f v - g v) (x-y)
  scale : ∀ (c : ℝ) {f x}, R f x → R (fun v => c*f v) (c*x)
  mono : ∀ {f g x y}, R f x → R g y → (∀ v, f v ≤ g v) → x ≤ y

variable {R : (P → ℝ) → ℝ → Prop} {z w : ι → K} {α β : P → ℝ} {L : P → K → ℝ}
  {A B : ℝ}

lemma Summation.sum (m : Summation R) {f : ι → P → ℝ} {c : ι → ℝ}
    (h : ∀ i, R (f i) (c i)) : R (fun v => ∑ i, f i v) (∑ i, c i) := by
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using m.zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact m.add (h i) ih

lemma Summation.div (m : Summation R) (c : ℝ) {f x} (h : R f x) :
    R (fun v => f v/c) (x/c) := by
  simpa only [div_eq_mul_inv,mul_comm c⁻¹] using m.scale c⁻¹ h

lemma countTwo (hn : Fintype.card ι = 10000) (H : ℝ) :
    (∑ i : ι, ∑ j : ι, if i = j then (0:ℝ) else H) = 99990000*H := by
  have one (i : ι) : (∑ j : ι, if i = j then (0:ℝ) else H) = 9999*H := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have sm : ∀ j ∈ (univ : Finset ι).erase i, (if i = j then (0:ℝ) else H) = H := by
      intro j hj
      exact ite_eq_right (Ne.symm (mem_erase.mp hj).1)
    rw [sum_congr rfl sm,sum_const,nsmul_eq_mul,oneLess (mem_univ i),card_univ,hn,
      if_pos rfl,add_zero]
    norm_num
  simp only [one,sum_const,card_univ,hn,nsmul_eq_mul]
  norm_num
  ring

lemma countThree (hn : Fintype.card ι = 10000) (H : ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, if Dist3 i j k then H else 0) = 999700020000*H := by
  have two (i j : ι) : (∑ k : ι, if Dist3 i j k then H else 0) =
      if i = j then 0 else 9998*H := by
    by_cases h : i = j
    · simp [h,Dist3]
    rw [if_neg h,← sum_erase_add _ _ (mem_univ i)]
    have hj : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩
    rw [← sum_erase_add _ _ hj]
    have sm : ∀ k ∈ ((univ : Finset ι).erase i).erase j,
        (if Dist3 i j k then H else 0) = H := by
      intro k hk
      obtain ⟨h1,h2⟩ := mem_erase.mp hk
      exact if_pos ⟨h,Ne.symm (mem_erase.mp h2).1,Ne.symm h1⟩
    rw [sum_congr rfl sm,sum_const,nsmul_eq_mul,oneLess hj,oneLess (mem_univ i),card_univ,hn]
    norm_num [Dist3]
  simp only [two]
  rw [countTwo hn]; ring

lemma Summation.edge (m : Summation R) (pl : ∀ x : K, R (fun v => L v x) 0)
    (ha : R α A) (z : ι → K) (i j : ι) :
    R (fun v => loss (L v) z (α v) i j) (if i = j then 0 else A) := by
  by_cases e : i = j
  · simpa only [loss,if_pos e] using (show R (fun _ => 0) 0 from m.zero)
  simp only [loss,if_neg e]
  simpa only [sub_zero] using m.sub ha (pl (diff z i j))

lemma Summation.allEdges (m : Summation R) (hn : Fintype.card ι = 10000)
    (pl : ∀ x : K, R (fun v => L v x) 0) (ha : R α A) (z : ι → K) :
    R (fun v => s2 (loss (L v) z (α v))) (99990000*A) := by
  rw [← countTwo hn]
  exact m.sum (fun i => m.sum (fun j => m.edge pl ha z i j))

lemma Summation.costs (m : Summation R)
    (pl : ∀ x : K, R (fun v => L v x) 0) (ha : R α A) (hb : R β B) (z w : ι → K) :
    R (fun v => correction (loss (L v) z (α v)) (loss (L v) w (β v))
      (loss3 (L v) z w (α v) (β v)) (loss4 (L v) z w (α v) (β v))) 0 := by
  let a (v : P) := loss (L v) z (α v)
  let b (v : P) := loss (L v) w (β v)
  let D (v : P) := loss3 (L v) z w (α v) (β v)
  let Q (v : P) := loss4 (L v) z w (α v) (β v)
  have t (i j k : ι) : R (fun v => corr3 (a v) (b v) (D v) i j k) 0 := by
    by_cases h : Dist3 i j k
    · have x := m.sub (m.sub (m.sub (m.add ha hb) (pl (area z w i j k)))
        (m.edge pl ha z i j)) (m.edge pl hb w i j)
      simpa only [corr3,if_pos h,if_neg h.1,a,b,D,loss3,sub_zero,add_sub_cancel_left,sub_self] using x
    · simpa only [corr3,if_neg h] using m.zero
  have q (i j k l : ι) : R (fun v => corr4 (a v) (b v) (Q v) i j k l) 0 := by
    by_cases h : Dist4 i j k l
    · have x := m.sub (m.sub (m.sub (m.add (m.scale 2 ha) (m.scale 2 hb))
        (pl (circle z w i j k l))) (m.add (m.edge pl ha z i j) (m.edge pl ha z k l)))
        (m.add (m.edge pl hb w i j) (m.edge pl hb w k l))
      simp only [if_neg h.1.1,if_neg h.2.2.2,sub_zero,← two_mul,add_sub_cancel_left,sub_self] at x
      simp only [corr4,if_pos h]
      exact x
    · simpa only [corr4,if_neg h] using m.zero
  have et := m.sum (fun i => m.sum (fun j => m.sum (fun k => t i j k)))
  have eq := m.sum (fun i => m.sum (fun j => m.sum (fun k => m.sum (fun l => q i j k l))))
  have r := m.add (m.div 1000000000000 (m.scale 300 et)) (m.div 10000000000000000 (m.scale 11000 eq))
  simp only [sum_const_zero,mul_zero,zero_div,add_zero] at r
  exact r
end RationalDistance
end
end

-- Section BudgetEnd
section
/- The discriminant cost is paid by averaging over ordered triangles. -/
noncomputable section
namespace RationalDistance
open Finset
variable {ι K P : Type} [Fintype ι] [LinearOrder ι] [Field K]

lemma triangleNN (a : Weights ι) (i j k : ι) : 0 ≤ tri a i j k := by
  by_cases h : Dist3 i j k
  · rw [tri,if_pos h]; exact le_max_right _ _
  · rw [tri,if_neg h]

lemma Summation.spread {R : (P → ℝ) → ℝ → Prop} (m : Summation R)
    (hn : Fintype.card ι = 10000) {a b : P → Weights ι} {D c : ℝ}
    (bound : ∀ i j k, Dist3 i j k → ∃ T : ℝ,
      R (fun v => tri (a v) i j k + tri (b v) i j k) T ∧ D ≤ 4*c+8*T) :
    ∃ S : ℝ, R (fun v => s3 (a v) + s3 (b v)) S ∧
      999700020000*(D-4*c) ≤ 8*S ∧ 0 ≤ S := by
  have all (i j k : ι) : ∃ T : ℝ,
      R (fun v => tri (a v) i j k + tri (b v) i j k) T ∧
      (if Dist3 i j k then D-4*c else 0) ≤ 8*T := by
    by_cases h : Dist3 i j k
    · obtain ⟨T,ht,d⟩ := bound i j k h
      exact ⟨T,ht,by rw [if_pos h]; linarith only [d]⟩
    · exact ⟨0,by simpa only [tri,if_neg h,add_zero] using m.zero,by simp [h]⟩
  choose T ht hD using all
  have av := m.sum (fun i => m.sum (fun j => m.sum (fun k => ht i j k)))
  have hp : 0 ≤ ∑ i, ∑ j, ∑ k, T i j k := m.mono m.zero av (by
    intro v
    exact sum_nonneg (fun i _ => sum_nonneg (fun j _ => sum_nonneg
      (fun k _ => add_nonneg (triangleNN _ i j k) (triangleNN _ i j k)))))
  simp only [sum_add_distrib] at av
  refine ⟨_,av,?_,hp⟩
  rw [← countThree hn]
  simp only [mul_sum]
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => sum_le_sum (fun k _ => hD i j k)))

def excess (a : Weights ι) (p : ι → ι) (α r : ℝ) := parent p a - 9999*α - r

theorem heightBudget {R : (P → ℝ) → ℝ → Prop} (m : Summation R)
    (hn : Fintype.card ι = 10000) {z w : ι → K} {L : P → K → ℝ}
    {α β r s τ : P → ℝ} {A B D U V c : ℝ} {p q : P → ι → ι}
    (pl : ∀ x : K, R (fun v => L v x) 0)
    (ha : R α A) (hb : R β B) (ht : R τ c) (hc : 0 ≤ c)
    (hu : R (fun v => excess (loss (L v) z (α v)) (p v) (α v) (r v)) U)
    (hv : R (fun v => excess (loss (L v) w (β v)) (q v) (β v) (s v)) V)
    (up : U + V ≤ 2*D + (A+B)/500000)
    (bound : ∀ i j k, Dist3 i j k → ∃ T : ℝ, R (fun v =>
        tri (loss (L v) z (α v)) i j k + tri (loss (L v) w (β v)) i j k) T ∧ D ≤ 4*c+8*T)
    (localPay : ∀ v, Pays (loss (L v) z (α v)) (loss (L v) w (β v))
      (loss3 (L v) z w (α v) (β v)) (loss4 (L v) z w (α v) (β v))
      (p v) (q v) (r v) (s v) (τ v)) : A+B ≤ 1000000000000000000*c := by
  let a (v : P) := loss (L v) z (α v)
  let b (v : P) := loss (L v) w (β v)
  obtain ⟨S,hS,hD,hpos⟩ := m.spread hn (a:=a) (b:=b) bound
  have edge := m.add (m.allEdges hn pl ha z) (m.allEdges hn pl hb w)
  have lhs := m.add (m.add (m.div 10000 edge) (m.div 1000000000000 edge))
    (m.div 1000000000000 (m.scale 100 hS))
  have rhs := m.add (m.add (m.add (m.add hu hv) (m.scale 9999 (m.add ha hb)))
    (m.costs pl ha hb z w)) (m.scale 10000000000000 ht)
  have low := m.mono lhs rhs (by
    intro v
    have u := localPay v
    unfold Pays price at u
    unfold excess
    dsimp [a,b]
    linarith only [u])
  linarith only [up,hD,hpos,hc,low]

end RationalDistance
end
end

-- Section Frames
section
noncomputable section
namespace RationalDistance
open Finset
variable {n : ℕ} {K : Type} [Field K]

abbrev Label (n : ℕ) := Fin (n+2)
abbrev Frame (n : ℕ) :=
  {p : Label n → Label n // p 0 = 0 ∧ ∀ i : Fin (n+1), p i.succ < i.succ}

instance frameExists (n : ℕ) : Nonempty (Frame n) :=
  ⟨⟨fun _ => 0,rfl,fun _ => Fin.succ_pos _⟩⟩

def full (z : Fin n → K) : Label n → K := Fin.cases 0 (Fin.cases 1 z)
@[simp] lemma full_zero (z : Fin n → K) : full z 0 = 0 := rfl
@[simp] lemma full_one (z : Fin n → K) : full z (Fin.succ (0 : Fin (n+1))) = 1 := rfl
@[simp] lemma full_var (z : Fin n → K) (i : Fin n) : full z i.succ.succ = z i := rfl

def frameEntry (z : Fin n → K) (p : Frame n) (i : Fin n) :=
  diff (full z) i.succ.succ (p.val i.succ.succ)
def jac (z : Fin n → K) (p : Frame n) := ∏ i, (frameEntry z p i)⁻¹

lemma frame_ne {z : Fin n → K} (hz : Function.Injective (full z))
    (p : Frame n) (i : Fin n) : frameEntry z p i ≠ 0 :=
  diff_ne hz (p.property.2 i.succ).ne'

lemma jac_ne {z : Fin n → K} (hz : Function.Injective (full z))
    (p : Frame n) : jac z p ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (frame_ne hz p i))

lemma frame_selection {a : Weights (Label n)} {τ : ℝ} (ha : Profile a τ) :
    ∃ p : Frame n, Chooses p.val a := by
  obtain ⟨p,h,s⟩ := ha.chooseParents
  have e : p 0 = 0 := le_antisymm (h _).1 (Fin.zero_le _)
  exact ⟨⟨p,e,fun i => s i.succ ⟨0,Fin.succ_pos _⟩⟩,h⟩

variable {z w : Fin n → K} {L : K → ℝ} {t τ α β : ℝ}

lemma LogPlace.one (h : LogPlace L τ) : L 1 = 0 := by
  have a := h.mul one_ne_zero one_ne_zero
  rw [one_mul] at a
  linarith only [a]

lemma LogPlace.inv (h : LogPlace L τ) {x : K} (hx : x ≠ 0) : L x⁻¹ = -L x := by
  have a := h.mul (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx,h.one] at a
  linarith only [a]

lemma LogPlace.product (h : LogPlace L τ) (f : Fin n → K) (hf : ∀ i, f i ≠ 0)
    (s : Finset (Fin n)) : L (∏ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,h.one]
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,h.mul (hf i) (prod_ne_zero_iff.mpr (fun j _ => hf j)),ih]

lemma LogPlace.excess_jac (h : LogPlace L τ) (hn : n+2 = 10000)
    (hz : Function.Injective (full z)) (p : Frame n) (α r : ℝ) :
    excess (loss L (full z) α) p.val α r = L (jac z p) - r := by
  have first : p.val (Fin.succ (0 : Fin (n+1))) = 0 :=
    Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (p.property.2 0)))
  have sm (i : Fin n) : loss L (full z) α i.succ.succ (p.val i.succ.succ) =
      α + L (frameEntry z p i)⁻¹ := by
    rw [loss_of_ne _ _ _ (p.property.2 _).ne',h.inv (frame_ne hz p i)]
    rfl
  have hn' : (n:ℝ) = 9998 := by exact_mod_cast (show n = 9998 by omega)
  rw [excess,parent,Fin.sum_univ_succ,Fin.sum_univ_succ,p.property.1,first,
    loss_of_ne _ _ _ (Fin.succ_pos _).ne',show loss L (full z) α 0 0 = 0 by simp [loss],
    diff,full_zero,full_one,sub_zero,h.one,jac,
    h.product (fun i => (frameEntry z p i)⁻¹) (fun i => inv_ne_zero (frame_ne hz p i))]
  simp only [sm,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hn']
  ring

lemma DiscreteLog.penalty_levels (h : DiscreteLog L t) (hz : Function.Injective (full z))
    (rz : Radius L (full z) α) (p : Frame n) {r : ℝ}
    (cap : r ≤ t) (off : (∀ i, L (frameEntry z p i) = 0) → r = 0) :
    Levels (loss L (full z) α) r t := by
  refine h.levels hz rz cap ?_
  intro hr
  by_contra hn
  have e (i j : Label n) (hij : i ≠ j) : L (diff (full z) i j) = α := by
    refine le_antisymm (rz.bounds i j hij) (le_of_not_gt ?_)
    intro hlt
    exact hn ⟨(i,j),mem_filter.mpr ⟨mem_univ _,show 0 < loss L (full z) α i j by
      rw [loss_of_ne _ _ _ hij]; exact sub_pos.mpr hlt⟩⟩
  have first := e _ _ (Fin.succ_pos (0 : Fin (n+1))).ne'
  rw [diff,full_one,full_zero,sub_zero,h.one] at first
  exact hr.ne' (off (fun i => (e _ _ (p.property.2 i.succ).ne').trans first.symm))

lemma LogPlace.pay (h : LogPlace L τ) (hn : n+2 = 10000) (ht : 0 ≤ τ)
    (g : Regular (full z) (full w)) (rz : Radius L (full z) α) (rw' : Radius L (full w) β)
    {p q : Frame n} (hp : Chooses p.val (loss L (full z) α))
    (hq : Chooses q.val (loss L (full w) β))
    {r s : ℝ} (cases : (r = 0 ∧ s = 0) ∨ (τ = 0 ∧ ∃ d, DiscreteLog L d ∧
      r ≤ d ∧ s ≤ d ∧ ((∀ i, L (frameEntry z p i) = 0) → r = 0) ∧
      ((∀ i, L (frameEntry w q i) = 0) → s = 0))) :
    Pays (loss L (full z) α) (loss L (full w) β)
      (loss3 L (full z) (full w) α β) (loss4 L (full z) (full w) α β)
      p.val q.val r s τ := by
  have card : Fintype.card (Label n) = 10000 := (Fintype.card_fin _).trans hn
  have a := rz.profile h ht g.left
  have b := rw'.profile h ht g.right
  have c := h.detBounds g α β
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,t',u,rc,sc,ro,so⟩
  · exact paidAtInfinity card a b hp hq ht c
  exact paidAtFinite card a b hp hq u.pos c (u.penalty_levels g.left rz p rc ro)
    (u.penalty_levels g.right rw' q sc so) (u.parity g rz rw')

end RationalDistance
end
end
