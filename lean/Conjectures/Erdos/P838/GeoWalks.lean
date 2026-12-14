import Conjectures.Erdos.P838.GeoSlope

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

section VertexOrder
def vertexLe (a b : Pt) : Prop := toLex (x a, y a) ≤ toLex (x b, y b)

local instance : IsTrans Pt vertexLe where
  trans _ _ _ h₁ h₂ := le_trans h₁ h₂

local instance : Std.Antisymm vertexLe where
  antisymm a b h₁ h₂ := by
    have h : toLex (x a, y a) = toLex (x b, y b) := le_antisymm h₁ h₂
    exact point_ext (congrArg (fun z => (ofLex z).1) h) (congrArg (fun z => (ofLex z).2) h)

local instance : Std.Total vertexLe where
  total a b := le_total (toLex (x a, y a)) (toLex (x b, y b))

def sortedVertices (S : Finset Pt) : List Pt := S.sort vertexLe

@[simp] theorem mem_sortedVertices {S : Finset Pt} {a : Pt} :
    a ∈ sortedVertices S ↔ a ∈ S := mem_sort _

@[simp] theorem length_sortedVertices (S : Finset Pt) : (sortedVertices S).length = S.card :=
  length_sort _

theorem sortedVertices_injective : Function.Injective sortedVertices := by
  intro S T h
  ext a
  rw [← mem_sortedVertices, h, mem_sortedVertices]

theorem sortedVertices_pairwise {S : Finset Pt} (hinj : Set.InjOn x (S : Set Pt)) :
    (sortedVertices S).Pairwise (fun a b => x a < x b) := by
  have hp : (sortedVertices S).Pairwise (fun a b => x a ≤ x b) := by
    apply (Finset.pairwise_sort S vertexLe).imp
    intro a b h
    change toLex (x a, y a) ≤ toLex (x b, y b) at h
    exact (Prod.Lex.le_iff.mp h).elim (fun h => h.le) (fun h => h.1.le)
  have hn : (sortedVertices S).Nodup := Finset.sort_nodup _ _
  have hmem : ∀ a ∈ sortedVertices S, a ∈ S := fun _ ha => mem_sortedVertices.mp ha
  generalize sortedVertices S = l at hp hn hmem ⊢
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons] at hp ⊢
    rw [List.nodup_cons] at hn
    exact ⟨fun b hb => lt_of_le_of_ne (hp.1 b hb)
      (hinj.ne (hmem a (by simp)) (hmem b (List.mem_cons_of_mem a hb))
        (fun h => hn.1 (h.symm ▸ hb))), ih hp.2 hn.2 (fun b hb => hmem b (List.mem_cons_of_mem a hb))⟩

end VertexOrder

def walkCost (d : Pt → Pt → ℝ) : List Pt → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => d a b + walkCost d (b :: l)

theorem walkCost_eq_sum_range (d : Pt → Pt → ℝ) (l : List Pt) :
    walkCost d l = ∑ i ∈ range (l.length - 1), d (l.getD i 0) (l.getD (i + 1) 0) := by
  induction l with
  | nil => simp [walkCost]
  | cons a l ih =>
    cases l with
    | nil => simp [walkCost]
    | cons b l =>
      rw [walkCost, ih]
      simp only [List.length_cons, Nat.add_one_sub_one]
      rw [sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact add_comm _ _

def successors (T : Finset Pt) (a : Pt) : Finset Pt := T.filter fun b => x a < x b

def consEmbedding (a : Pt) : List Pt ↪ List Pt :=
  ⟨List.cons a, fun _ _ h => (List.cons.inj h).2⟩

theorem disjoint_lists_by_head (S : Finset Pt) (A : Pt → Finset (List Pt)) :
    (S : Set Pt).PairwiseDisjoint (fun a => (A a).map (consEmbedding a)) := by
  intro a _ b _ hab
  apply disjoint_left.mpr
  intro l h₁ h₂
  obtain ⟨u, _, hu⟩ := mem_map.mp h₁
  obtain ⟨v, _, hv⟩ := mem_map.mp h₂
  exact hab (List.cons.inj (hu.trans hv.symm)).1

def walksFrom (T : Finset Pt) (a : Pt) : ℕ → Finset (List Pt)
  | 0 => {[]}
  | n + 1 => insert [] ((successors T a).biUnion (fun b => (walksFrom T b n).map (consEmbedding b)))

theorem mem_walksFrom {T : Finset Pt} {a : Pt} {l : List Pt} {n : ℕ}
    (hs : (a :: l).Pairwise (fun a b => x a < x b)) (hm : ∀ b ∈ l, b ∈ T) (hn : l.length ≤ n) :
    l ∈ walksFrom T a n := by
  induction n generalizing a l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    simp [walksFrom]
  | succ n ih =>
    cases l with
    | nil => simp [walksFrom]
    | cons b l =>
      have hbT := hm b (by simp)
      have hab := (List.pairwise_cons.mp hs).1 b (by simp)
      have hrec := ih (List.pairwise_cons.mp hs).2 (fun c hc => hm c (List.mem_cons_of_mem b hc))
        (Nat.le_of_succ_le_succ hn)
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbT, hab⟩,
        mem_map.mpr ⟨l, hrec, rfl⟩⟩)

def walks (T : Finset Pt) (n : ℕ) : Finset (List Pt) :=
  T.biUnion (fun a => (walksFrom T a n).map (consEmbedding a))

theorem sortedVertices_mem_walks {T S : Finset Pt} (hs : S ⊆ T) (hn : S.Nonempty)
    (hinj : Set.InjOn x (T : Set Pt)) : sortedVertices S ∈ walks T T.card := by
  have hsort := sortedVertices_pairwise (hinj.mono hs)
  have hmem : ∀ b ∈ sortedVertices S, b ∈ T := fun b hb => hs (mem_sortedVertices.mp hb)
  have hcard : (sortedVertices S).length ≤ T.card := by simpa using card_le_card hs
  match he : sortedVertices S with
  | [] =>
    obtain ⟨a, ha⟩ := hn
    have hp := mem_sortedVertices.mpr ha
    rw [he] at hp
    exact False.elim (List.not_mem_nil hp)
  | a :: l =>
    refine mem_biUnion.mpr ⟨a, hmem a (by simp [he]), mem_map.mpr ⟨l, ?_, rfl⟩⟩
    rw [he] at hsort hmem hcard
    exact mem_walksFrom hsort (fun b hb => hmem b (List.mem_cons_of_mem a hb))
      ((Nat.le_succ _).trans hcard)

def walkWeight (d : Pt → Pt → ℝ) (rate : ℝ) (l : List Pt) : ℝ :=
  Real.exp (-rate * walkCost d l)

theorem walkWeight_cons_cons (d : Pt → Pt → ℝ) (rate : ℝ) (a b : Pt) (l : List Pt) :
    walkWeight d rate (a :: b :: l) = Real.exp (-rate * d a b) * walkWeight d rate (b :: l) := by
  simp only [walkWeight, walkCost, mul_add, Real.exp_add]

theorem weighted_walksFrom_le {T : Finset Pt} {d : Pt → Pt → ℝ} {rate : ℝ}
    (hrow : ∀ a ∈ T, ∑ b ∈ successors T a, Real.exp (-rate * d a b) ≤ 1 / 2) :
    ∀ n : ℕ, ∀ a ∈ T, ∑ l ∈ walksFrom T a n, walkWeight d rate (a :: l) ≤ 2 := by
  intro n
  induction n with
  | zero => intro a _; simp [walksFrom, walkWeight, walkCost]
  | succ n ih =>
    intro a ha
    have hnil : [] ∉ (successors T a).biUnion (fun b => (walksFrom T b n).map (consEmbedding b)) := by
      intro h
      obtain ⟨b, _, hb⟩ := mem_biUnion.mp h
      obtain ⟨l, _, hl⟩ := mem_map.mp hb
      exact List.cons_ne_nil b l hl
    rw [walksFrom, sum_insert hnil, sum_biUnion (disjoint_lists_by_head _ _)]
    simp only [sum_map]
    have hstep (b : Pt) (hb : b ∈ successors T a) :
        ∑ l ∈ walksFrom T b n, walkWeight d rate (a :: consEmbedding b l) ≤ Real.exp (-rate * d a b) * 2 := by
      change ∑ l ∈ walksFrom T b n, walkWeight d rate (a :: b :: l) ≤ _
      simp only [walkWeight_cons_cons, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (ih b (mem_filter.mp hb).1) (Real.exp_pos _).le
    have hh := sum_le_sum hstep
    rw [← sum_mul] at hh
    have hr := mul_le_mul_of_nonneg_right (hrow a ha) (show 0 ≤ (2 : ℝ) by norm_num)
    have h1 : walkWeight d rate [a] = 1 := by simp [walkWeight, walkCost]
    rw [h1]
    linarith only [hh, hr]

theorem weighted_walks_le {T : Finset Pt} {d : Pt → Pt → ℝ} {rate : ℝ} (n : ℕ)
    (hrow : ∀ a ∈ T, ∑ b ∈ successors T a, Real.exp (-rate * d a b) ≤ 1 / 2) :
    ∑ l ∈ walks T n, walkWeight d rate l ≤ 2 * T.card := by
  rw [walks, sum_biUnion (disjoint_lists_by_head _ _)]
  simp only [sum_map]
  calc
    _ ≤ ∑ _a ∈ T, (2 : ℝ) := sum_le_sum (fun a ha => weighted_walksFrom_le hrow n a ha)
    _ = _ := by simp [mul_comm]

theorem chain_count_of_row_le {cap : Bool} {T : Finset Pt} {d : Pt → Pt → ℝ} {rate U : ℝ}
    (hinj : Set.InjOn x (T : Set Pt)) (hrate : 0 ≤ rate)
    (hrow : ∀ a ∈ T, ∑ b ∈ successors T a, Real.exp (-rate * d a b) ≤ 1 / 2)
    (hbudget : ∀ S ∈ chains cap T, walkCost d (sortedVertices S) ≤ U) :
    ((chains cap T).card : ℝ) ≤ (2 * T.card) * Real.exp (rate * U) := by
  let A := (chains cap T).image sortedVertices
  have hcard : A.card = (chains cap T).card :=
    card_image_of_injective _ sortedVertices_injective
  have hsub : A ⊆ walks T T.card := by
    intro l hl
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hl
    obtain ⟨hsub, hn, _⟩ := mem_filter.mp hS
    exact sortedVertices_mem_walks (mem_powerset.mp hsub) hn hinj
  have hweight (l : List Pt) (hl : l ∈ A) : Real.exp (-rate * U) ≤ walkWeight d rate l := by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hl
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hbudget S hS) (neg_nonpos.mpr hrate))
  have hh : ((chains cap T).card : ℝ) * Real.exp (-rate * U) ≤ 2 * T.card := by
    calc
      _ = ∑ _l ∈ A, Real.exp (-rate * U) := by simp [hcard]
      _ ≤ ∑ l ∈ A, walkWeight d rate l := sum_le_sum hweight
      _ ≤ ∑ l ∈ walks T T.card, walkWeight d rate l :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ _ := weighted_walks_le T.card hrow
  have he : Real.exp (-rate * U) * Real.exp (rate * U) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right hh (Real.exp_pos (rate * U)).le
  rwa [mul_assoc, he, mul_one] at hmul

end Erdos838
