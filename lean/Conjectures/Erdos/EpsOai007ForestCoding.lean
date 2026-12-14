import Mathlib
import Conjectures.Erdos.EpsOai007WordwiseTrace.ForestEncoding


section

namespace ForestBlockAdapter
open Finset
variable {B : ℕ}
abbrev Piece (B : ℕ) := ((ℕ × ℕ) × Fin B) ⊕ ℕ
def entries : Piece B → List (ℕ × Bool)
  | .inl ((s,l),_) => (List.range l).map (fun i => (s+i,true))
  | .inr s => [(s,false)]
def colors (cs : List (Piece B)) : List (Fin B) :=
  cs.filterMap (Sum.elim (fun p => some p.2) fun _ => none)
def good (n : ℕ) (P : ℕ → Fin B → Prop) : Piece B → Prop
  | .inl ((s,l),b) => 0 < l ∧ s+l ≤ n ∧ ∀ i, s ≤ i → i < s+l → P i b
  | .inr s => s < n ∧ ∀ b, ¬P s b

theorem scan (P : ℕ → Fin B → Prop)
    (conv : ∀ i j k b, i ≤ j → j ≤ k → P i b → P k b → P j b)
    (n : ℕ) :
    ∀ m s : ℕ, s+m = n →
      ∃ cs : List (Piece B),
        (∀ c ∈ cs, good n P c) ∧
        (cs.flatMap entries = (List.range m).map (fun i => (s+i, @decide (∃ b, P (s+i) b) (Classical.propDecidable _)))) ∧
        (colors cs).Nodup ∧
        (∀ b ∈ colors cs, ∃ i, s ≤ i ∧ i < n ∧ P i b) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hs
    by_cases hm : m = 0
    · subst m
      exact ⟨[], by simp [colors]⟩
    by_cases hp : ∃ b, P s b
    · obtain ⟨b,hb⟩ := hp
      let T := (Ico s n).filter (fun i => P i b)
      have hTs : s ∈ T := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩,hb⟩
      let j := T.max' ⟨s,hTs⟩
      have hj : j ∈ T := max'_mem ..
      obtain ⟨hji,hjb⟩ := mem_filter.mp hj
      obtain ⟨hsj,hjn⟩ := mem_Ico.mp hji
      have hmax : ∀ i, s ≤ i → i < n → P i b → i ≤ j := fun i hi hn hp =>
        le_max' T i (mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,hn⟩,hp⟩)
      let l := j+1-s
      let m' := n-(j+1)
      have hll : 0 < l := by omega
      have hls : s+l = j+1 := by omega
      have hmm : l+m' = m := by omega
      obtain ⟨cs,hg,he,hd,hc⟩ := ih m' (by omega) (j+1) (by omega)
      refine ⟨.inl ((s,l),b) :: cs, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact ⟨hll, by omega, fun i hi hii => conv s i j b hi (by omega) hb hjb⟩
        · exact hg u hu
      · simp only [List.flatMap_cons, entries, he]
        rw [← hmm, List.range_add, List.map_append, List.map_map]
        congr 1
        · apply List.map_congr_left
          intro i hi
          have hi' := List.mem_range.mp hi
          have H : ∃ c, P (s+i) c := ⟨b, conv s (s+i) j b (by omega) (by omega) hb hjb⟩
          simp [H]
        · congr 1
          funext i
          have E : s+(l+i) = j+1+i := by omega
          simp [E]
      · change (b :: colors cs).Nodup
        refine List.nodup_cons.mpr ⟨?_,hd⟩
        intro hb'
        obtain ⟨i,hi,hi',hib⟩ := hc b hb'
        exact (Nat.not_succ_le_self j) (hi.trans (hmax i (by omega) hi' hib))
      · intro c hc'
        change c ∈ b :: colors cs at hc'
        rcases List.mem_cons.mp hc' with rfl|hc'
        · exact ⟨s,le_rfl,by omega,hb⟩
        · obtain ⟨i,hi,hi',hip⟩ := hc c hc'
          exact ⟨i,by omega,hi',hip⟩
    · obtain ⟨cs,hg,he,hd,hc⟩ := ih (m-1) (by omega) (s+1) (by omega)
      refine ⟨.inr s :: cs, ?_, ?_, hd, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact ⟨by omega, fun b hb => hp ⟨b,hb⟩⟩
        · exact hg u hu
      · simp only [List.flatMap_cons, entries, he, List.singleton_append]
        have H : m = (m-1)+1 := by omega
        rw [H,List.range_succ_eq_map,List.map_cons,List.map_map]
        simp only [Nat.add_zero, hp, decide_false, List.cons.injEq, true_and]
        congr 1
        funext i
        have E : s+i.succ = s+1+i := by omega
        simp [E]
      · intro b hb
        obtain ⟨i,hi,hi',hip⟩ := hc b hb
        exact ⟨i,by omega,hi',hip⟩

def ranges (cs : List (Piece B)) : List (ℕ × ℕ) :=
  cs.filterMap (Sum.elim (fun p => some p.1) fun _ => none)

def chunks {α : Type*} (L : ℕ → α) (cs : List (Piece B)) : List (List α ⊕ α) :=
  cs.map (Sum.elim (fun p => .inl ((List.range p.1.2).map (fun i => L (p.1.1+i))))
    (fun s => .inr (L s)))

def chunkEntries {α : Type*} (xs : List (List α ⊕ α)) : List (α × Bool) :=
  xs.flatMap (Sum.elim (fun l => l.map (fun a => (a,true))) (fun a => [(a,false)]))

theorem chunks_flatten {α : Type*} (L : ℕ → α) (cs : List (Piece B)) :
    chunkEntries (chunks L cs) = (cs.flatMap entries).map (fun p => (L p.1,p.2)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | inl p =>
      rcases p with ⟨⟨s,l⟩,b⟩
      simp [chunkEntries, chunks, entries, List.map_map, ← ih, Function.comp_def]
    | inr s =>
      simpa [chunkEntries, chunks, entries] using ih

theorem chunks_regular {α : Type*} (L : ℕ → α) (cs : List (Piece B)) :
    (chunks L cs).filterMap (Sum.elim some (fun _ => none)) =
      (ranges cs).map (fun p => (List.range p.2).map (fun i => L (p.1+i))) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | inl p =>
      change _ :: (chunks L cs).filterMap _ = _ :: (ranges cs).map _
      rw [ih]
    | inr s =>
      change (chunks L cs).filterMap _ = (ranges cs).map _
      exact ih

lemma lengths (cs : List (Piece B)) : (ranges cs).length = (colors cs).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [ranges,colors] at ih ⊢ <;> exact ih

lemma summed (cs : List (Piece B)) :
    ((ranges cs).map Prod.snd).sum ≤ (cs.flatMap entries).length := by
  induction cs with
  | nil => simp [ranges]
  | cons c cs ih =>
    cases c with
    | inl p => rcases p with ⟨⟨s,l⟩,b⟩; simpa [ranges, entries] using Nat.add_le_add_left ih l
    | inr s => exact ih.trans (by simp [entries])

theorem split {n B : ℕ} (perfect : Finset (Fin n)) (blk : Fin n → Fin B)
    (conv : ∀ i j k : Fin n, i ∈ perfect → k ∈ perfect → i ≤ j → j ≤ k →
      blk i = blk k → j ∈ perfect ∧ blk j = blk i) :
    ∃ cs : List (Piece B),
      (∀ p ∈ ranges cs, 0 < p.2 ∧ p.1 + p.2 ≤ n ∧
        ∃ b : Fin B, ∀ (i : Fin n), p.1 ≤ i.val → i.val < p.1+p.2 → i ∈ perfect ∧ blk i = b) ∧
      (ranges cs).length ≤ B ∧ ((ranges cs).map Prod.snd).sum ≤ n ∧
      cs.flatMap entries = (List.ofFn (fun i : Fin n => (i.val, decide (i ∈ perfect)))) := by
  classical
  let P : ℕ → Fin B → Prop := fun i b => ∃ h : i < n, (⟨i,h⟩ : Fin n) ∈ perfect ∧ blk ⟨i,h⟩ = b
  have hconv : ∀ i j k b, i ≤ j → j ≤ k → P i b → P k b → P j b := by
    intro i j k b hij hjk hi hk
    obtain ⟨hin,hip,hib⟩ := hi
    obtain ⟨hkn,hkp,hkb⟩ := hk
    have hjn : j < n := hjk.trans_lt hkn
    exact ⟨hjn, conv ⟨i,hin⟩ ⟨j,hjn⟩ ⟨k,hkn⟩ hip hkp hij hjk (hib.trans hkb.symm) |>.imp_right (·.trans hib)⟩
  obtain ⟨cs,hg,hf,hd,_⟩ := scan P hconv n n 0 (by simp)
  have hf' : cs.flatMap entries = List.ofFn (fun i : Fin n => (i.val, decide (i ∈ perfect))) := by
    rw [hf]
    have hmap (f : ℕ → ℕ × Bool) : (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
      simpa using (List.ofFn_getElem_eq_map (List.range n) f).symm
    simp only [hmap, Nat.zero_add]
    congr 1
    funext i
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [P, i.isLt]
  refine ⟨cs, ?_, ?_, ?_, hf'⟩
  · intro p hp
    obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hp
    cases c with
    | inr => simp at he
    | inl q =>
      simp only [Sum.elim_inl, Option.some.injEq] at he
      subst p
      rcases q with ⟨⟨s,l⟩,b⟩
      obtain ⟨hl,hu,hh⟩ := hg _ hc
      exact ⟨hl,hu,b,fun i hi hi' => by
        obtain ⟨h,hp,hb⟩ := hh i.val hi hi'
        simpa using And.intro hp hb⟩
  · rw [lengths]
    simpa using hd.length_le_card
  · simpa [hf'] using summed cs

end ForestBlockAdapter

end

section

open Finset DyadicChowlaOai007.TwoPointCorrelations

namespace ForestBlockAdapter

theorem split_canonical {α : Type*} {n B : ℕ}
    (label : Fin n → α) (hn : 0 < n)
    (perfect : Finset (Fin n)) (blk : Fin n → Fin B)
    (conv : ∀ i j k : Fin n, i ∈ perfect → k ∈ perfect → i ≤ j → j ≤ k →
      blk i = blk k → j ∈ perfect ∧ blk j = blk i) :
    ∃ (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ)),
      columnChunkEntries chunks =
        (columnPositionEntries perfect).map (fun p => (label p.1,p.2)) ∧
      chunks.filterMap (Sum.elim some (fun _ => none)) =
        blocks.map (fun b => blockLabelList (columnNatLabel label hn) b.1 b.2) ∧
      blocks.length ≤ B ∧ (blocks.map Prod.snd).sum ≤ n ∧
      (∀ p ∈ blocks, 0 < p.2 ∧ p.1 + p.2 ≤ n ∧
        ∃ b : Fin B, ∀ (i : Fin n), p.1 ≤ i.val → i.val < p.1+p.2 → i ∈ perfect ∧ blk i = b) := by
  obtain ⟨cs,hg,hc,hs,hf⟩ := split perfect blk conv
  refine ⟨chunks (columnNatLabel label hn) cs, ranges cs, ?_, ?_, hc, hs, hg⟩
  · change chunkEntries (chunks (columnNatLabel label hn) cs) = _
    rw [chunks_flatten, hf]
    simp only [columnPositionEntries, List.map_ofFn, Function.comp_def, columnNatLabel_fin]
  · exact chunks_regular (columnNatLabel label hn) cs

end ForestBlockAdapter

end

noncomputable section

open Finset
open scoped BigOperators

namespace Dot.ForestHomogenize

variable {n B : ℕ} {α : Type*} [DecidableEq α]
  (P : Finset (Fin n)) (label : Fin n → α) (blk : Fin n → Fin B)

def run (b : Fin B) (a : α) : Finset (Fin n) :=
  P.filter (fun j => blk j = b ∧ label j = a)

def smooth (t : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j ∈ P then
    (∑ u ∈ run P label blk (blk j) (label j), t u) /
      ((run P label blk (blk j) (label j)).card : ℝ)
  else t j

lemma smooth_run_value (t : Fin n → ℝ) {j : Fin n} {b : Fin B} {a : α}
    (hj : j ∈ run P label blk b a) :
    smooth P label blk t j =
      (∑ u ∈ run P label blk b a, t u) / ((run P label blk b a).card : ℝ) := by
  obtain ⟨hP, hb, ha⟩ := mem_filter.mp hj
  simp [smooth, hP, hb, ha]

theorem smooth_sum_on_run (t : Fin n → ℝ) (b : Fin B) (a : α) :
    ∑ j ∈ run P label blk b a, smooth P label blk t j =
    ∑ j ∈ run P label blk b a, t j := by
  by_cases he : (run P label blk b a).Nonempty
  · have hc : ((run P label blk b a).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr he)
    calc
      _ = ∑ _j ∈ run P label blk b a,
          ((∑ u ∈ run P label blk b a, t u) / ((run P label blk b a).card : ℝ)) :=
        sum_congr rfl (fun _ hj => smooth_run_value P label blk t hj)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp

theorem smooth_subsum_ne_zero (t : Fin n → ℝ) (b : Fin B) (a : α)
    (S : Finset (Fin n)) (hS : S ⊆ run P label blk b a) (hs : S.Nonempty)
    (ht : ∑ j ∈ run P label blk b a, t j ≠ 0) :
    ∑ j ∈ S, smooth P label blk t j ≠ 0 := by
  have hn : (run P label blk b a).Nonempty := hs.mono hS
  have hc : ((run P label blk b a).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hn)
  have hcs : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hs)
  calc
    _ = ∑ _j ∈ S, ((∑ u ∈ run P label blk b a, t u) / ((run P label blk b a).card : ℝ)) :=
      sum_congr rfl (fun _ hj => smooth_run_value P label blk t (hS hj))
    _ ≠ 0 := by rw [sum_const, nsmul_eq_mul]; exact mul_ne_zero hcs (div_ne_zero ht hc)

def RunsConvex : Prop :=
  ∀ ⦃i j k : Fin n⦄, i ∈ P → k ∈ P → i ≤ j → j ≤ k →
    blk i = blk k → label i = label k → j ∈ P ∧ blk j = blk i ∧ label j = label i

theorem filter_prefix_whole
    (hconv : RunsConvex P label blk) {i : Fin n} {a : α} (hai : a ≠ label i)
    (b : Fin B) (h : ((run P label blk b a).filter (· < i)).Nonempty) :
    (run P label blk b a).filter (· < i) = run P label blk b a := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨huR, hui⟩ := mem_filter.mp hu
  ext v
  rw [mem_filter]
  constructor
  · exact And.left
  · intro hv
    refine ⟨hv, ?_⟩
    by_contra! hiv
    obtain ⟨huP, hub, hua⟩ := mem_filter.mp huR
    obtain ⟨hvP, hvb, hva⟩ := mem_filter.mp hv
    exact hai (hua.symm.trans ((hconv huP hvP hui.le hiv (hub.trans hvb.symm)
      (hua.trans hva.symm)).2.2).symm)

variable [Fintype α]

def departure (t : Fin n → ℝ) (i : Fin n) : α → ℝ :=
  ∑ j ∈ univ.filter (· < i), t j • Pi.basisFun ℝ α (label j)

theorem smooth_departure_off_label
    (hconv : RunsConvex P label blk) (t : Fin n → ℝ) {i : Fin n} {a : α}
    (hai : a ≠ label i) :
    departure label (smooth P label blk t) i a = departure label t i a := by
  let T : Finset (Fin n) := univ.filter (· < i)
  let delta (j : Fin n) := smooth P label blk t j - t j
  have hsum : ∑ j ∈ T.filter (fun j => j ∈ P ∧ label j = a), delta j = 0 := by
    rw [← Finset.sum_fiberwise _ blk]
    apply sum_eq_zero
    intro b _
    have heq : ((T.filter (fun j => j ∈ P ∧ label j = a)).filter (fun j => blk j = b)) =
        (run P label blk b a).filter (· < i) := by
      ext j
      simp only [T, run, mem_filter, mem_univ, true_and]
      tauto
    rw [heq]
    by_cases hne : ((run P label blk b a).filter (· < i)).Nonempty
    · rw [filter_prefix_whole P label blk hconv hai b hne]
      change ∑ j ∈ run P label blk b a, (smooth P label blk t j - t j) = 0
      rw [sum_sub_distrib, smooth_sum_on_run, sub_self]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]
  apply sub_eq_zero.mp
  simp only [departure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_sub_distrib]
  have heq : ∀ j : Fin n,
    (if a = label j then smooth P label blk t j else 0) -
      (if a = label j then t j else 0) =
    if j ∈ P ∧ label j = a then delta j else 0 := by
    intro j
    by_cases hj : j ∈ P <;> by_cases hja : label j = a <;>
      simp [hj, hja, Ne.symm, delta, smooth]
  change (∑ j ∈ T, ((if a = label j then smooth P label blk t j else 0) -
      (if a = label j then t j else 0))) = 0
  simp_rw [heq, ← Finset.sum_filter]
  exact hsum

theorem smooth_departure_shift
    (hconv : RunsConvex P label blk) (t : Fin n → ℝ) (i : Fin n) :
    ∃ c : ℝ, departure label (smooth P label blk t) i =
      departure label t i + c • Pi.basisFun ℝ α (label i) := by
  refine ⟨departure label (smooth P label blk t) i (label i) -
    departure label t i (label i), ?_⟩
  funext a
  by_cases hai : a = label i
  · subst a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply,
      Pi.single_eq_same, mul_one]
    ring
  · rw [smooth_departure_off_label P label blk hconv t hai]
    simp [Pi.basisFun_apply, Pi.single_eq_of_ne hai]


omit [DecidableEq α] in
theorem departure_eq_nat_prefix (t : Fin n → ℝ) (i : Fin n) (L : ℕ → α) (T : ℕ → ℝ)
    (hL : ∀ j : Fin n, L j.val = label j) (hT : ∀ j : Fin n, T j.val = t j) :
    departure label t i =
      ∑ j ∈ Finset.range i.val, T j • Pi.basisFun ℝ α (L j) := by
  have hmap : (univ.filter (· < i)).map Fin.valEmbedding = Finset.range i.val := by
    ext j
    rw [mem_map, mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (mem_filter.mp ha).2
    · intro hj
      exact ⟨⟨j, hj.trans i.isLt⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
  rw [← hmap, sum_map]
  unfold departure
  refine sum_congr rfl (fun j _ => ?_)
  change t j • Pi.basisFun ℝ α (label j) = T j.val • Pi.basisFun ℝ α (L j.val)
  rw [hL, hT]

def smoothNat (t : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then smooth P label blk t ⟨j, hj⟩ else 0

omit [Fintype α] in
theorem smoothNat_fin (t : Fin n → ℝ) (j : Fin n) :
    smoothNat P label blk t j.val = smooth P label blk t j := by
  simp [smoothNat, j.isLt]

theorem smooth_nat_prefix_shift
    (hconv : RunsConvex P label blk) (t : Fin n → ℝ) (i : Fin n)
    (L : ℕ → α) (T : ℕ → ℝ)
    (hL : ∀ j : Fin n, L j.val = label j) (hT : ∀ j : Fin n, T j.val = t j) :
    ∃ c : ℝ,
      (∑ j ∈ Finset.range i.val, smoothNat P label blk t j • Pi.basisFun ℝ α (L j)) =
      (∑ j ∈ Finset.range i.val, T j • Pi.basisFun ℝ α (L j)) +
        c • Pi.basisFun ℝ α (label i) := by
  obtain ⟨c, hc⟩ := smooth_departure_shift P label blk hconv t i
  refine ⟨c, ?_⟩
  rw [← departure_eq_nat_prefix label (smooth P label blk t) i L _ hL
    (smoothNat_fin P label blk t), ← departure_eq_nat_prefix label t i L T hL hT]
  exact hc

theorem smooth_nat_Ico_ne_zero (t : Fin n → ℝ) {l u : ℕ} (hlu : l < u) (hun : u ≤ n)
    (b : Fin B) (a : α)
    (hclass : ∀ j : Fin n, l ≤ j.val → j.val < u → j ∈ run P label blk b a)
    (ht : ∑ j ∈ run P label blk b a, t j ≠ 0) :
    ∑ j ∈ Ico l u, smoothNat P label blk t j ≠ 0 := by
  let S := (univ : Finset (Fin n)).filter (fun j => l ≤ j.val ∧ j.val < u)
  have hmap : S.map Fin.valEmbedding = Ico l u := by
    ext j
    rw [mem_map, mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (mem_filter.mp ha).2
    · intro hj
      exact ⟨⟨j,hj.2.trans_le hun⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
  have hs : S.Nonempty :=
    ⟨⟨l,hlu.trans_le hun⟩, mem_filter.mpr ⟨mem_univ _, le_rfl, hlu⟩⟩
  have hS : S ⊆ run P label blk b a := fun j hj =>
    hclass j (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
  rw [← hmap, sum_map]
  simpa only [Fin.valEmbedding_apply, smoothNat_fin] using
    smooth_subsum_ne_zero P label blk t b a S hS hs ht

end Dot.ForestHomogenize
end

section

namespace Dot.ForestCount

open Finset

theorem parameter_budget {r B I s o i : ℕ}
    (hs : s ≤ (2*r+1)*B) (ho : o ≤ (2*r)*B) (hi : i ≤ I) :
    2*s + o + i ≤ 6*((r+1)*B+I) := by
  have h₁ := Nat.mul_le_mul_left 2 hs
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, one_mul] at h₁ ho ⊢
  omega

/-- Count distinct outputs of a finite code family, regardless of any duplicate
codes. The code width may be fixed anywhere at or below twice the input length. -/
theorem output_card_le {E : Type*} [DecidableEq E]
    {k r B I N : ℕ} (hN : N ≤ 4*k) (F : Finset E)
    (Code : ℕ → ℕ → ℕ → Type*) [∀ s o i, Fintype (Code s o i)]
    (decode : ∀ s o i, Code s o i → E)
    (hsize : ∀ s o i, Fintype.card (Code s o i) ≤ 2^(6*N+1)*N^(2*s+o+i))
    (hcover : ∀ p ∈ F,
      ∃ s o i : ℕ, s ≤ 2*k ∧ o ≤ 2*k ∧ i ≤ 2*k ∧
        s ≤ (2*r+1)*B ∧ o ≤ (2*r)*B ∧ i ≤ I ∧
        ∃ c : Code s o i, decode s o i c = p) :
    F.card ≤ (2*k+1)^3 * (2^(24*k+1)*(4*k+2)^(6*((r+1)*B+I))) := by
  classical
  let S := min (2*k) ((2*r+1)*B)
  let O := min (2*k) ((2*r)*B)
  let J := min (2*k) I
  let Family := Σ s : Fin (S+1), Σ o : Fin (O+1), Σ i : Fin (J+1), Code s.val o.val i.val
  let d (u : Family) : E := decode u.1.val u.2.1.val u.2.2.1.val u.2.2.2
  let D := 2^(24*k+1)*(4*k+2)^(6*((r+1)*B+I))
  have hsubset : F ⊆ (Finset.univ : Finset Family).image d := by
    intro p hp
    obtain ⟨s, o, i, hsn, hon, hin, hs, ho, hi, c, hc⟩ := hcover p hp
    exact Finset.mem_image.mpr ⟨⟨⟨s, Nat.lt_succ_of_le (le_min hsn hs)⟩,
      ⟨o, Nat.lt_succ_of_le (le_min hon ho)⟩, ⟨i, Nat.lt_succ_of_le (le_min hin hi)⟩, c⟩,
      Finset.mem_univ _, hc⟩
  have hcard : F.card ≤ Fintype.card Family :=
    (Finset.card_le_card hsubset).trans
      (Finset.card_image_le.trans (le_of_eq Finset.card_univ))
  have heach (s : Fin (S+1)) (o : Fin (O+1)) (i : Fin (J+1)) :
      Fintype.card (Code s.val o.val i.val) ≤ D := by
    have hs : s.val ≤ (2*r+1)*B := (Nat.le_of_lt_succ s.isLt).trans (min_le_right ..)
    have ho : o.val ≤ (2*r)*B := (Nat.le_of_lt_succ o.isLt).trans (min_le_right ..)
    have hi : i.val ≤ I := (Nat.le_of_lt_succ i.isLt).trans (min_le_right ..)
    refine (hsize _ _ _).trans (Nat.mul_le_mul ?_ ?_)
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact (Nat.pow_le_pow_left (by omega : N ≤ 4*k+2) _).trans
        (Nat.pow_le_pow_right (by omega) (parameter_budget hs ho hi))
  refine hcard.trans ?_
  calc
    Fintype.card Family = ∑ s : Fin (S+1), ∑ o : Fin (O+1),
        ∑ i : Fin (J+1), Fintype.card (Code s.val o.val i.val) := by
          simp only [Family, Fintype.card_sigma]
    _ ≤ ∑ _s : Fin (S+1), ∑ _o : Fin (O+1), ∑ _i : Fin (J+1), D :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun o _ =>
        Finset.sum_le_sum fun i _ => heach s o i
    _ = ((S+1)*(O+1)*(J+1))*D := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, Nat.mul_assoc]
    _ ≤ (2*k+1)^3*D := by
      apply Nat.mul_le_mul_right
      simp only [pow_succ, pow_zero, one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ (min_le_left ..))
        (Nat.succ_le_succ (min_le_left ..))) (Nat.succ_le_succ (min_le_left ..))

theorem numerical_bound {k b : ℕ} (hk : 1 ≤ k) :
    (((2*k+1)^3 * (2^(24*k+1)*(4*k+2)^(6*b)) : ℕ) : ℝ) ≤
      Real.exp (40*(k:ℝ)) * ((4*k+2 : ℕ) : ℝ) ^ (40*(b:ℝ)) := by
  let x : ℝ := k
  let y : ℝ := (4*k+2 : ℕ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hk
  have hy : 1 ≤ y := by dsimp [y]; exact_mod_cast (by omega : 1 ≤ 4*k+2)
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ)^(24*k+1) ≤ Real.exp (24*x+1) := calc
    _ ≤ (Real.exp 1)^(24*k+1) := pow_le_pow_left₀ (by norm_num) h₂ _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; push_cast; ring
  have h₃ : (2*x+1)^3 ≤ Real.exp (6*x) := calc
    _ ≤ (Real.exp (2*x))^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2*x)]) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have hc : (2*x+1)^3*(2:ℝ)^(24*k+1) ≤ Real.exp (40*x) := calc
    _ ≤ Real.exp (6*x)*Real.exp (24*x+1) := mul_le_mul_of_nonneg h₃ hp (by positivity) (by positivity)
    _ = Real.exp (6*x+(24*x+1)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hb : y^(6*b) ≤ y^(40*(b:ℝ)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hy
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  calc
    _ = ((2*x+1)^3*(2:ℝ)^(24*k+1))*y^(6*b) := by
      dsimp [x, y]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg hc hb (by positivity) (by positivity)

theorem output_card_real {E : Type*} [DecidableEq E]
    {k r B I N : ℕ} (hk : 1 ≤ k) (hN : N ≤ 4*k) (F : Finset E)
    (Code : ℕ → ℕ → ℕ → Type*) [∀ s o i, Fintype (Code s o i)]
    (decode : ∀ s o i, Code s o i → E)
    (hsize : ∀ s o i, Fintype.card (Code s o i) ≤ 2^(6*N+1)*N^(2*s+o+i))
    (hcover : ∀ p ∈ F,
      ∃ s o i : ℕ, s ≤ 2*k ∧ o ≤ 2*k ∧ i ≤ 2*k ∧
        s ≤ (2*r+1)*B ∧ o ≤ (2*r)*B ∧ i ≤ I ∧
        ∃ c : Code s o i, decode s o i c = p) :
    (F.card : ℝ) ≤ Real.exp (40*(k:ℝ)) * ((4*k+2 : ℕ) : ℝ) ^ (40*(((r+1)*B+I : ℕ):ℝ)) := by
  refine le_trans ?_ (numerical_bound (b := (r+1)*B+I) hk)
  exact_mod_cast output_card_le hN F Code decode hsize hcover


end Dot.ForestCount

end

section

open scoped BigOperators

namespace Dot.ForestCoding

open Finset

def labels {n : ℕ} (z : Fin n → ℕ) : Finset ℕ := univ.image z

def finiteLabel {n : ℕ} (z : Fin n → ℕ) (i : Fin n) : labels z :=
  ⟨z i, mem_image_of_mem _ (mem_univ _)⟩

def restrict (P : Finset ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun w i := w i.val
  map_add' _f _g := rfl
  map_smul' _c _f := rfl

noncomputable def finitePrefix {n : ℕ} (z : Fin n → ℕ) (u : Fin n → ℝ) (i : Fin n) :
    labels z → ℝ :=
  ∑ j ∈ univ.filter (fun j => j < i), u j • Pi.basisFun ℝ (labels z) (finiteLabel z j)

noncomputable def originalPrefix {n : ℕ} (z : Fin n → ℕ) (u : Fin n → ℝ) (i : Fin n) : ℕ →₀ ℝ :=
  ∑ j ∈ univ.filter (fun j => j < i), Finsupp.single (z j) (u j)

theorem restrict_single_label {n : ℕ} (z : Fin n → ℕ) (i : Fin n) (w : ℝ) :
    restrict (labels z) (Finsupp.single (z i) w) =
      w • Pi.basisFun ℝ (labels z) (finiteLabel z i) := by
  classical
  funext a
  change (Finsupp.single (z i) w) a.val =
    w * Pi.basisFun ℝ (labels z) (finiteLabel z i) a
  have he : a = finiteLabel z i ↔ a.val = z i := Subtype.ext_iff
  simp [Finsupp.single_apply,Pi.basisFun_apply,Pi.single_apply,he]
  by_cases hh : a.val = z i <;> simp [hh,eq_comm]

theorem restrict_originalPrefix {n : ℕ} (z : Fin n → ℕ) (u : Fin n → ℝ) (i : Fin n) :
    restrict (labels z) (originalPrefix z u i) = finitePrefix z u i := by
  simp only [originalPrefix,finitePrefix,map_sum,restrict_single_label]

-- For the archived quotient geometry, an initial segment over Fin n is a sum over range i.val.
theorem prefix_range {n : ℕ} {G : Type*} [AddCommMonoid G]
    (f : Fin n → G) (g : ℕ → G) (h : ∀ j : Fin n, f j = g j.val) (i : Fin n) :
    ∑ j ∈ univ.filter (fun j => j < i), f j = ∑ j ∈ range i.val, g j := by
  classical
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_range.mpr (mem_filter.mp hj).2
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro j hj
    have hj' := mem_range.mp hj
    let a : Fin n := ⟨j,hj'.trans i.isLt⟩
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,hj'⟩,rfl⟩
  · intro j _
    exact h j

end Dot.ForestCoding

end

section

open scoped BigOperators

namespace Dot.ForestCoding

open Finset DyadicChowlaOai007.TwoPointCorrelations

def NoOriginalPairs {n : ℕ} (z : Fin n → ℕ) (P : Finset (Fin n)) (u : Fin n → ℝ)
    (r : ℕ) : Prop :=
  ¬ ∃ (idx₁ idx₂ : Fin r → Fin n),
    (∀ j : Fin r, idx₁ j ∈ P ∧ idx₂ j ∈ P ∧ z (idx₁ j) = z (idx₂ j)) ∧
    LinearIndependent ℝ (Sum.elim
      (fun j : Fin r => Finsupp.single (z (idx₁ j)) (1 : ℝ))
      (fun j : Fin r => originalPrefix z u (idx₁ j) - originalPrefix z u (idx₂ j)))

theorem no_projected_pairs {n : ℕ} (z : Fin n → ℕ) (P : Finset (Fin n))
    (u : Fin n → ℝ) (r : ℕ) (hn : NoOriginalPairs z P u r) :
    ∀ S : Finset (EqualLabelPairs (fun i : P => finiteLabel z i.val)), S.card = r →
      ¬ LinearIndependent ℝ (pairFamily (labelPairVectors (fun i : P => finiteLabel z i.val)
        (fun i => finitePrefix z u i.val)) S) := by
  classical
  intro S hcard hi
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hcard)).symm
  let i₁ (j : Fin r) : Fin n := (e j).val.val.2.1.val
  let i₂ (j : Fin r) : Fin n := (e j).val.val.2.2.val
  let pack : Fin r ⊕ Fin r → S × Fin 2 :=
    Sum.elim (fun j => (e j,1)) (fun j => (e j,0))
  have hinj : Function.Injective pack := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        exact congrArg Sum.inl (e.injective (congrArg Prod.fst h))
      | inr b =>
        have h' : (1:Fin 2) = 0 := congrArg Prod.snd h
        exact False.elim (by omega)
    | inr a =>
      cases b with
      | inl b =>
        have h' : (0:Fin 2) = 1 := congrArg Prod.snd h
        exact False.elim (by omega)
      | inr b =>
        exact congrArg Sum.inr (e.injective (congrArg Prod.fst h))
  let F : Fin r ⊕ Fin r → (ℕ →₀ ℝ) :=
    Sum.elim (fun j => Finsupp.single (z (i₁ j)) (1 : ℝ))
      (fun j => originalPrefix z u (i₁ j) - originalPrefix z u (i₂ j))
  have hmatch :
      restrict (labels z) ∘ F =
        pairFamily (labelPairVectors (fun i : P => finiteLabel z i.val)
          (fun i => finitePrefix z u i.val)) S ∘ pack := by
    funext w
    cases w with
    | inl j =>
      change restrict (labels z) (Finsupp.single (z (i₁ j)) (1:ℝ)) =
        labelPairVectors (fun i : P => finiteLabel z i.val)
          (fun i => finitePrefix z u i.val) (e j).val 1
      have he : finiteLabel z (i₁ j) = (e j).val.val.1 := (e j).val.property.1
      simp only [restrict_single_label,one_smul,he,labelPairVectors,Matrix.cons_val_one,
        Matrix.cons_val_zero]
    | inr j =>
      change restrict (labels z) (originalPrefix z u (i₁ j) - originalPrefix z u (i₂ j)) =
        labelPairVectors (fun i : P => finiteLabel z i.val)
          (fun i => finitePrefix z u i.val) (e j).val 0
      simp only [map_sub,restrict_originalPrefix,labelPairVectors,Matrix.cons_val_zero]
      rfl
  have hli : LinearIndependent ℝ F :=
    LinearIndependent.of_comp (restrict (labels z)) (by rw [hmatch]; exact hi.comp pack hinj)
  apply hn
  refine ⟨i₁,i₂,?_,hli⟩
  intro j
  have he1 : finiteLabel z (i₁ j) = (e j).val.val.1 := (e j).val.property.1
  have he2 : finiteLabel z (i₂ j) = (e j).val.val.1 := (e j).val.property.2
  exact ⟨(e j).val.val.2.1.property, (e j).val.val.2.2.property,
    congrArg Subtype.val (he1.trans he2.symm)⟩

end Dot.ForestCoding

end

section

open scoped BigOperators

namespace Dot.ForestCoding

open Finset DyadicChowlaOai007.TwoPointCorrelations

theorem pattern_code {n r B I : ℕ} (hn : 0 < n) (z : Fin n → ℕ)
    (P : Finset (Fin n)) (blk : Fin n → Fin B) (t : Fin n → ℝ)
    (hP : Pᶜ.card ≤ I)
    (hblock : ∀ i j k : Fin n, i ∈ P → k ∈ P → i ≤ j → j ≤ k →
      blk i = blk k → j ∈ P ∧ blk j = blk i)
    (hlabel : ∀ i j k : Fin n, i ∈ P → j ∈ P → k ∈ P → i ≤ j → j ≤ k →
      blk i = blk k → z i = z k → z j = z i)
    (hsum : ∀ (b : Fin B) (l : ℕ),
      let R := (univ : Finset (Fin n)).filter (fun a => a ∈ P ∧ blk a = b ∧ z a = l)
      R.Nonempty → ∑ j ∈ R, t j ≠ 0)
    (hrank : NoOriginalPairs z P t r) :
    ∃ s o i : ℕ, s ≤ n ∧ o ≤ n ∧ i ≤ n ∧
      s ≤ (2*r+1)*B ∧ o ≤ (2*r)*B ∧ i ≤ I ∧
      ∃ c : ColumnDecoderCode (2*n) s o i,
        decodeColumnPrefixPattern (by omega : n ≤ 2*n) c =
          fun a b => decide (z a = z b) := by
  classical
  let α := labels z
  let label : Fin n → α := finiteLabel z
  let L := columnNatLabel label hn
  let T : ℕ → ℝ := fun j => if hj : j < n then t ⟨j,hj⟩ else 0
  let coeff := Dot.ForestHomogenize.smoothNat P label blk t
  have hLabel (i j : Fin n) : label i = label j ↔ z i = z j := Subtype.ext_iff
  have hL (j : Fin n) : L j.val = label j := columnNatLabel_fin label hn j
  have hT (j : Fin n) : T j.val = t j := by simp [T,j.isLt]
  have hprefix (j : Fin n) : finitePrefix z t j = formalDeparture L T j.val := by
    apply prefix_range
    intro i
    rw [hL,hT]
  have hconv : Dot.ForestHomogenize.RunsConvex P label blk := by
    intro i j k hi hk hij hjk hb hz
    obtain ⟨hj,hb'⟩ := hblock i j k hi hk hij hjk hb
    exact ⟨hj,hb',(hLabel j i).mpr (hlabel i j k hi hj hk hij hjk hb ((hLabel i k).mp hz))⟩
  obtain ⟨chunks,blocks,hentries,hblocks,hcount,hlength,hvalid⟩ :=
    ForestBlockAdapter.split_canonical label hn P blk hblock
  obtain ⟨D,R,anchor,hsmall,hind,hanchor⟩ := exists_regular_line_anchors
    (fun i : P => label i.val) (fun i : P => finitePrefix z t i.val) r
    (no_projected_pairs z P t r hrank)
  have hline : ∀ b ∈ blocks, ∀ v ∈ Ico b.1 (b.1+b.2), ∀ hv : L v ∈ R,
      ∃ c : ℝ, D.mkQ (formalDeparture L coeff v) =
        anchor ⟨L v,hv⟩ + c • D.mkQ (Pi.basisFun ℝ α (L v)) := by
    intro b hb v hv hr
    obtain ⟨hv₁,hv₂⟩ := mem_Ico.mp hv
    obtain ⟨_,hbEnd,bb,hbb⟩ := hvalid b hb
    let j : Fin n := ⟨v,hv₂.trans_le hbEnd⟩
    have hj : j ∈ P := (hbb j hv₁ hv₂).1
    obtain ⟨c,hc⟩ := hanchor ⟨L v,hr⟩ ⟨j,hj⟩ ((hL j).symm)
    obtain ⟨d,hd⟩ := Dot.ForestHomogenize.smooth_nat_prefix_shift P label blk hconv t j L T hL hT
    change formalDeparture L coeff v = formalDeparture L T v +
      d • Pi.basisFun ℝ α (label j) at hd
    change D.mkQ (finitePrefix z t j) =
      anchor ⟨L v,hr⟩ + c • D.mkQ (Pi.basisFun ℝ α (L v)) at hc
    rw [hprefix] at hc
    refine ⟨c+d,?_⟩
    rw [hd,map_add,map_smul,hc,← hL j,add_smul,add_assoc]
  have hnonzero : ∀ b ∈ blocks, ∀ a e l, b.1 ≤ a → a < e → e ≤ b.1+b.2 →
      (∀ v ∈ Ico a e, L v = l) → (∑ v ∈ Ico a e, coeff v) ≠ 0 := by
    intro b hb a e l ha hae he hlabels
    obtain ⟨_,hbEnd,bb,hbb⟩ := hvalid b hb
    have hen := he.trans hbEnd
    have hc : ∀ j : Fin n, a ≤ j.val → j.val < e →
        j ∈ Dot.ForestHomogenize.run P label blk bb l := by
      intro j hja hje
      obtain ⟨hjP,hjb⟩ := hbb j (ha.trans hja) (hje.trans_le he)
      have hjl : label j = l := (hL j).symm.trans (hlabels j.val (mem_Ico.mpr ⟨hja,hje⟩))
      simp [Dot.ForestHomogenize.run,hjP,hjb,hjl]
    have heq : Dot.ForestHomogenize.run P label blk bb l =
        (univ : Finset (Fin n)).filter (fun j => j ∈ P ∧ blk j = bb ∧ z j = l.val) := by
      ext j
      simp only [Dot.ForestHomogenize.run,mem_filter,mem_univ,true_and]
      exact and_congr_right fun _ => and_congr_right fun _ => Subtype.ext_iff
    have hnemp : (Dot.ForestHomogenize.run P label blk bb l).Nonempty :=
      ⟨⟨a,hae.trans_le hen⟩,hc ⟨a,hae.trans_le hen⟩ le_rfl hae⟩
    apply Dot.ForestHomogenize.smooth_nat_Ico_ne_zero P label blk t hae hen bb l hc
    rw [heq] at hnemp ⊢
    exact hsum bb l.val hnemp
  have hinterval : ∀ l, Sum.inl l ∈ chunks → ∀ i j k : Fin l.length,
      i ≤ j → j ≤ k → l.get i = l.get k → l.get j = l.get i := by
    intro l hl
    have hm : l ∈ chunks.filterMap (Sum.elim some (fun _ => none)) :=
      List.mem_filterMap.mpr ⟨.inl l,hl,rfl⟩
    change l ∈ chunks.filterMap (Sum.elim some (fun _ => none)) at hm
    change chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList L b.1 b.2) at hblocks
    rw [hblocks] at hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    obtain ⟨_,hbEnd,bb,hbb⟩ := hvalid b hb
    have len : (blockLabelList L b.1 b.2).length = b.2 := by simp [blockLabelList]
    let idx (i : Fin (blockLabelList L b.1 b.2).length) : Fin n :=
      ⟨b.1+i.val, by have hh : i.val < (blockLabelList L b.1 b.2).length := i.isLt; omega⟩
    have hidx (i) : idx i ∈ P ∧ blk (idx i) = bb := by
      apply hbb
      · change b.1 ≤ b.1+i.val
        omega
      · change b.1+i.val < b.1+b.2
        have hh := i.isLt
        omega
    have hval (i : Fin (blockLabelList L b.1 b.2).length) :
        (blockLabelList L b.1 b.2).get i = label (idx i) := by
      rw [← hL (idx i)]
      change (blockLabelList L b.1 b.2)[i.val] = _
      simp [blockLabelList,idx]
    intro i j k hij hjk hsame
    rw [hval,hval] at hsame ⊢
    apply (hLabel (idx j) (idx i)).mpr
    apply hlabel (idx i) (idx j) (idx k) (hidx i).1 (hidx j).1 (hidx k).1
    · exact Nat.add_le_add_left (show i.val ≤ j.val from hij) b.1
    · exact Nat.add_le_add_left (show j.val ≤ k.val from hjk) b.1
    · exact (hidx i).2.trans (hidx k).2.symm
    · exact (hLabel (idx i) (idx k)).mp hsame
  have ho := columnChunk_piece_budgets chunks Rᶜ hinterval
  let pieces := columnChunkPieces (fun a => decide (a ∉ R)) chunks
  let S := (indexedRegularSegments L (fun a => decide (a ∉ R)) blocks).length
  let O := omittedPieceCount pieces
  let J := imperfectColumnCount P
  have hp : (indexedRegularSegments L (fun a => decide (a ∉ R)) blocks).map
      (List.map Prod.snd) = pieces.filterMap (Sum.elim some (fun _ => none)) :=
    indexedRegularSegments_eq_regular_pieces L _ chunks blocks hblocks
  have hS : S = regularPieceCount pieces := by
    have he := congrArg List.length hp
    simpa only [List.length_map,regularPieceCount] using he
  have hB : perfectChunkCount chunks = blocks.length := by
    change (chunks.filterMap (Sum.elim some (fun _ => none))).length = blocks.length
    rw [hblocks,List.length_map]
  have hO : O ≤ Rᶜ.card * blocks.length := by
    simpa only [pieces,mem_compl,hB] using ho.1
  have hSbound : S ≤ (Rᶜ.card+1) * blocks.length := by
    rw [hS]
    simpa only [pieces,mem_compl,hB] using ho.2
  have hpieces : pieces.length ≤ n := (columnChunkPieces_length_le _ chunks).trans (by
    rw [hentries]
    simp only [List.length_map,columnPositionEntries,List.length_ofFn]
    exact le_rfl)
  have hSn : S ≤ n := by
    rw [hS]
    exact (List.length_filterMap_le _ _).trans hpieces
  have hOn : O ≤ n := (List.length_filterMap_le _ _).trans hpieces
  have hJn : J ≤ n := imperfectColumnCount_le P
  have hJI : J ≤ I := (imperfectColumnCount_eq_card_compl P).le.trans hP
  obtain ⟨code,hcode⟩ := column_code_from_quotient_geometry (by omega : 0 < 2*n)
    (by omega : n ≤ 2*n) label P R L coeff chunks blocks hentries hblocks
    D anchor hind hline hnonzero (Nat.mul_le_mul_left 2 hlength)
    (show O ≤ O from le_rfl) (show J ≤ J from le_rfl)
  refine ⟨S,O,J,hSn,hOn,hJn,hSbound.trans (Nat.mul_le_mul (by omega) hcount),
    hO.trans (Nat.mul_le_mul hsmall.le hcount),hJI,code,hcode.trans ?_⟩
  funext a b
  simp only [hLabel]

end Dot.ForestCoding

end

section

open scoped BigOperators
open DyadicChowlaOai007.TwoPointCorrelations

theorem Conjectures.Erdos.EpsOai007ForestCoding : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧ ∀ (k r B I : ℕ), 1 ≤ k → 1 ≤ r → 1 ≤ B →
  let Admissible : (Fin (2 * k) → Fin (2 * k) → Bool) → Prop := fun eqv =>
    ∃ (z : Fin (2 * k) → ℕ) (Imp : Finset (Fin (2 * k)))
      (blk : Fin (2 * k) → Fin B) (t : Fin (2 * k) → ℝ),
      (∀ a b : Fin (2 * k), eqv a b = decide (z a = z b)) ∧
      Imp.card ≤ I ∧
      (∀ a₁ a₂ a₃ : Fin (2 * k), a₁ ∉ Imp → a₃ ∉ Imp → a₁ ≤ a₂ → a₂ ≤ a₃ →
        blk a₁ = blk a₃ → a₂ ∉ Imp ∧ blk a₂ = blk a₁) ∧
      (∀ a₁ a₂ a₃ : Fin (2 * k), a₁ ∉ Imp → a₂ ∉ Imp → a₃ ∉ Imp → a₁ ≤ a₂ → a₂ ≤ a₃ →
        blk a₁ = blk a₃ → z a₁ = z a₃ → z a₂ = z a₁) ∧
      (∀ (b : Fin B) (ℓ : ℕ),
        let R : Finset (Fin (2 * k)) :=
          Finset.univ.filter (fun a : Fin (2 * k) => a ∉ Imp ∧ blk a = b ∧ z a = ℓ);
        R.Nonempty → Finset.sum R t ≠ 0) ∧
      (let v : Fin (2 * k) → (ℕ →₀ ℝ) := fun i =>
          Finset.sum (Finset.univ.filter (fun a : Fin (2 * k) => a < i))
            (fun a => Finsupp.single (z a) (t a));
        ¬∃ (idx₁ idx₂ : Fin r → Fin (2 * k)),
          (∀ j : Fin r, idx₁ j ∉ Imp ∧ idx₂ j ∉ Imp ∧ z (idx₁ j) = z (idx₂ j)) ∧
          LinearIndependent ℝ (Sum.elim
            (fun j : Fin r => Finsupp.single (z (idx₁ j)) (1 : ℝ))
            (fun j : Fin r => v (idx₁ j) - v (idx₂ j))));
  (((Finset.univ : Finset (Fin (2 * k) → Fin (2 * k) → Bool)).filter Admissible).card : ℝ) ≤
    Real.exp (C * (k : ℝ)) * ((4 * k + 2 : ℕ) : ℝ) ^ (C * (((r + 1) * B + I : ℕ) : ℝ))) := by
  classical
  refine ⟨40, by norm_num, ?_⟩
  intro k r B I hk _hr _hB
  dsimp only
  have hN : 2*(2*k) ≤ 4*k := by omega
  have hn : 2*k ≤ 2*(2*k) := by omega
  refine Dot.ForestCount.output_card_real (r:=r) (B:=B) (I:=I) hk hN _
    (ColumnDecoderCode (2*(2*k))) (fun _ _ _ => decodeColumnPrefixPattern hn)
    (card_columnDecoderCode_le _) ?_
  intro p hp
  obtain ⟨z,Imp,blk,t,hEq,hI,hblock,hlabel,hsum,hrank⟩ := (Finset.mem_filter.mp hp).2
  let P := Impᶜ
  have hP : Pᶜ.card ≤ I := by simpa [P] using hI
  have hblock' : ∀ i j k : Fin (2*k), i ∈ P → k ∈ P → i ≤ j → j ≤ k →
      blk i = blk k → j ∈ P ∧ blk j = blk i := by
    simpa only [P,Finset.mem_compl] using hblock
  have hlabel' : ∀ i j k : Fin (2*k), i ∈ P → j ∈ P → k ∈ P → i ≤ j → j ≤ k →
      blk i = blk k → z i = z k → z j = z i := by
    simpa only [P,Finset.mem_compl] using hlabel
  have hsum' : ∀ (b : Fin B) (l : ℕ),
      let R := (Finset.univ : Finset (Fin (2*k))).filter
        (fun a => a ∈ P ∧ blk a = b ∧ z a = l)
      R.Nonempty → ∑ j ∈ R, t j ≠ 0 := by
    intro b l
    have eqR :
        (Finset.univ.filter (fun a : Fin (2*k) => a ∈ P ∧ blk a = b ∧ z a = l)) =
        @Finset.filter (Fin (2*k)) (fun a => a ∉ Imp ∧ blk a = b ∧ z a = l)
          (fun a => Classical.propDecidable _) Finset.univ := by
      ext a
      simp [P]
    rw [eqR]
    exact hsum b l
  have hrank' : Dot.ForestCoding.NoOriginalPairs z P t r := by
    rintro ⟨i₁,i₂,hi,hind⟩
    apply hrank
    refine ⟨i₁,i₂,?_,?_⟩
    · simpa only [P,Finset.mem_compl] using hi
    · have hPrefix (j : Fin (2*k)) : Dot.ForestCoding.originalPrefix z t j =
          (@Finset.filter (Fin (2*k)) (fun a => a < j)
            (fun a => Classical.propDecidable _) Finset.univ).sum
            (fun a => Finsupp.single (z a) (t a)) := by
        unfold Dot.ForestCoding.originalPrefix
        apply congrArg (fun F : Finset (Fin (2*k)) =>
          F.sum (fun a => Finsupp.single (z a) (t a)))
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [hPrefix] using hind
  obtain ⟨s,o,i,hs,ho,hi,hsB,hoB,hiI,c,hc⟩ :=
    Dot.ForestCoding.pattern_code (by omega : 0 < 2*k) z P blk t hP hblock' hlabel' hsum' hrank'
  refine ⟨s,o,i,hs,ho,hi,hsB,hoB,hiI,c,hc.trans ?_⟩
  funext a b
  rw [hEq a b]
  exact congrArg (fun d : Decidable (z a = z b) => @decide (z a = z b) d) (Subsingleton.elim _ _)

end
