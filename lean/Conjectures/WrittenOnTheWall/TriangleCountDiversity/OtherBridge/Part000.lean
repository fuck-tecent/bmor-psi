import Conjectures.WrittenOnTheWall.TriangleCountDiversity.JointCert
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.EvenCycle
import Mathlib.Data.Finset.Sort

namespace WrittenOnTheWallII.GraphConjecture384b.OtherBridge
open SimpleGraph Finset UniformCert JointCert

 
def chooseF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem chooseF_eq (n k : ℕ) : chooseF n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

 
def pickF (n r : ℕ) : ℕ :=
  chooseF n r - chooseF (n - 3) r - (if r = 0 then 0 else 3 * chooseF (n - 3) (r - 1))

 
def covF (n r k b : ℕ) : ℕ :=
  if 2 ≤ b then chooseF (n - 1) r
  else if b = 1 then chooseF (n - 1) r - chooseF (n - 1 - k) r
  else chooseF (n - 1) r - chooseF (n - 1 - k) r -
    (if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1))

 


def outsideScoreF (n r k a b c tag : ℕ) : ℕ :=
  if a = 0 ∧ b = 0 ∧ c = 0 ∧ tag = 0 then covF n r k 0
  else
    let loss0 := chooseF (n - 1 - k) r
    let one0 := if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1)
    let loss1 := if tag = 1 then (if r = 0 then 0 else chooseF (n - 2 - k) (r - 1)) else loss0
    let one1 :=
      if tag = 1 ∨ tag = 3 then 0
      else if tag = 2 then (if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
      else one0
    let one2 :=
      if 0 < c then 0
      else if 0 < b then min one1 (if r < 2 then 0 else chooseF (n - 2 - k) (r - 2))
      else if 0 < a then min one1 (if r < 3 then 0 else k * chooseF (n - 3 - k) (r - 3))
      else one1
    let sure := b + c + (if tag = 1 ∨ tag = 3 then 1 else 0)
    let loss2 :=
      if 2 ≤ sure then 0
      else if 1 ≤ sure ∧ 0 < a then min loss1 (if r < 2 then 0 else chooseF (n - 3 - k) (r - 2))
      else loss1
    chooseF (n - 1) r - loss2 - one2

 
def singleCapF (d : ℕ) : ℕ := if d = 4 then 4 else chooseF d 2

 
structure OtherSpec where
  h : ℕ
   
  mode : ℕ
  pivots : List ℕ
  adjacent : Bool
  r : ℕ

 
structure OtherCert where
   
  prices : List ℤ
   
  ranks : List Rank

def OtherSpec.slots (s : OtherSpec) : List ℕ :=
  let base : List ℕ := s.pivots.foldl (fun acc cnt =>
    if s.adjacent && cnt ≤ 2 then acc
    else
      let inc := if cnt = 1 then [1, 2, 0] else if cnt = 2 then [0, 2, 1] else [0, 0, 3]
      [acc.getD 0 0 + inc.getD 0 0, acc.getD 1 0 + inc.getD 1 0, acc.getD 2 0 + inc.getD 2 0]) [0, 0, 0]
  if s.adjacent then base ++ [1, 1, 1] else base ++ [0, 0, 0]

def OtherSpec.bonus (s : OtherSpec) : ℤ :=
  let pet := s.mode == 2
  let m := s.h - 1 - (if pet then 1 else 0)
  let n := m - s.pivots.length
  let den := chooseF n s.r
  let petB := if pet then (if s.r = 0 then 0 else chooseF (n - 1) (s.r - 1)) else 0
  let indCount := (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).length
  let indB := indCount * pickF n s.r
  let adjB := if s.adjacent then
    den - chooseF (n - 3) s.r + (if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3)) else 0
  Int.ofNat (petB + indB + adjB) - Int.ofNat (den * (s.h / 2))

def OtherSpec.goal (s : OtherSpec) : List ℤ :=
  (s.slots.map Int.ofNat) ++ [if s.mode == 2 then 1 else 0]

def otherFlowVal (ps : List ℤ) (a b c tag root : ℕ) : ℤ :=
  ps.getD 0 0 * a + ps.getD 1 0 * b + ps.getD 2 0 * c +
  ps.getD 3 0 * (if tag = 1 then 1 else 0) +
  ps.getD 4 0 * (if tag = 2 then 1 else 0) +
  ps.getD 5 0 * (if tag = 3 then 1 else 0) +
  ps.getD 6 0 * root

def natAll : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | k + 1, f => f (k + 1) && natAll k f

theorem natAll_iff (n : ℕ) (f : ℕ → Bool) :
    natAll n f = true ↔ ∀ k ≤ n, f k = true := by
  induction n with
  | zero => simp [natAll]
  | succ n ih =>
    simp only [natAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h1
      · exact h2 k (Nat.lt_succ_iff.mp hlt)
    · intro h
      exact ⟨h (n + 1) le_rfl, fun k hk => h k (Nat.le_succ_of_le hk)⟩

 
def expectedRanks (lo n : ℕ) (excl : List ℕ) : List ℕ :=
  (((List.range (n + excl.length)).map (· + lo)).filter fun t => !excl.contains t).take n

 
def checkOtherDualFrom (high : Bool) (s : OtherSpec) (cert : OtherCert) : Bool :=
  let pet := s.mode == 2
  let stub := s.mode == 1
  let m := s.h - 1 - (if pet then 1 else 0)
  let n := m - s.pivots.length
  let lo := if pet || (high && s.mode == 0) then 2 else 1
  let sl := s.slots
  let s0 := min 1 (sl.getD 0 0)
  let s1 := min 2 (sl.getD 1 0)
  let s2 := min 2 (sl.getD 2 0)
  let pinRank := if stub then 1 else 0
  let okOpts :=
    natAll s0 fun a =>
    natAll s1 fun b =>
    natAll s2 fun c =>
      if a + b + c > 3 then true
      else natAll 3 fun tag =>
        if (tag = 1 ∧ sl.getD 3 0 = 0) ∨ (tag = 2 ∧ sl.getD 4 0 = 0) ∨ (tag = 3 ∧ sl.getD 5 0 = 0) then true
        else
          let j := a + b + c + (if tag = 1 then 2 else if tag = 0 then 0 else 1)
          let inc := b + 2 * c + (if tag = 1 then 2 else if tag = 3 then 1 else 0)
          natAll (if pet then 1 else 0) fun root =>
          natAll (if stub then 1 else 0) fun leaf =>
            if root = 1 ∧ leaf = 1 then true
            else natAll (n - 1) fun k =>
              let d := k + j
              if d > m - 1 then true
              else if root = 0 ∧ leaf = 0 ∧ d < 4 then true
              else if leaf = 1 ∧ d ≠ 2 then true
              else if root = 1 ∧ d < 1 then true
              else if (0 < b ∧ (1 > k ∨ 1 > n - 1 - k)) ∨
                      (0 < c ∧ 2 > k) ∨
                      (0 < a ∧ 2 > n - 1 - k) then true
              else
                let cap0 := chooseF k 2 + inc + root
                let cap :=
                  if leaf = 1 then 1
                  else if root = 1 then cap0
                  else
                    let c1 := min cap0 (if j = 0 then 3 * (d - 1) / 2 else singleCapF d)
                    if j = 1 ∧ c = 1 then min c1 (chooseF k 2 + 2 - (d - 4)) else c1
                let val :=
                  if root = 1 then chooseF (n - 1) s.r
                  else if leaf = 1 then (if 0 < j then chooseF (n - 1) s.r else covF n s.r 2 1)
                  else outsideScoreF n s.r k a b c tag
                let v : ℤ := Int.ofNat val + otherFlowVal cert.prices a b c tag root
                let ep := leaf == 1
                cert.ranks.all fun rk =>
                  !(decide (rk.number ≤ cap) && (pinRank == 0 || rk.number != pinRank || ep)) ||
                  decide (rk.bound ≤ v)
  let g := s.goal
  let chargeSum := (List.range 7).foldl (fun acc i => acc + cert.prices.getD i 0 * g.getD i 0) 0
  let rankSum := (cert.ranks.map Rank.bound).sum
  decide (1 ≤ s.r ∧ s.r < n) &&
  (cert.ranks.map Rank.number == expectedRanks lo n s.pivots) &&
  okOpts &&
  decide (0 < s.bonus - chargeSum + rankSum)

def checkOtherDual := checkOtherDualFrom false

section Soundness

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

omit [Fintype α] in
 
theorem card_powersetCard_inter_subset {U S T : Finset α} (hS : S ⊆ U) (hT : T ⊆ U)
    (hdis : Disjoint S T) (r : ℕ) :
    ((U.powersetCard r).filter fun D => Disjoint S D ∧ T ⊆ D).card =
      if r < T.card then 0 else (U.card - S.card - T.card).choose (r - T.card) := by
  by_cases hr : r < T.card
  · rw [ite_eq_left hr, card_eq_zero, filter_eq_empty_iff]
    intro D hD ⟨_, hTD⟩
    have := card_le_card hTD
    rw [(mem_powersetCard.mp hD).2] at this
    omega
  · rw [ite_eq_right hr]
    let R := U \ (S ∪ T)
    have hST : S ∪ T ⊆ U := union_subset hS hT
    have hRcard : R.card = U.card - S.card - T.card := by
      rw [card_sdiff_of_subset hST, card_union_of_disjoint hdis]; omega
    rw [← hRcard, ← card_powersetCard]
    apply card_bij (fun D _ => D \ T)
    · intro D hD
      obtain ⟨hDp, hSD, hTD⟩ := mem_filter.mp hD
      obtain ⟨hDU, hDr⟩ := mem_powersetCard.mp hDp
      refine mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨hxD, hxT⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hDU hxD, fun h => (mem_union.mp h).elim
          (fun hs => Finset.disjoint_left.mp hSD hs hxD) hxT⟩
      · rw [card_sdiff_of_subset hTD, hDr]
    · intro D₁ hD₁ D₂ hD₂ heq
      have h1 := (mem_filter.mp hD₁).2.2
      have h2 := (mem_filter.mp hD₂).2.2
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
    · intro E hE
      obtain ⟨hER, hEr⟩ := mem_powersetCard.mp hE
      have hET : Disjoint E T := Finset.disjoint_left.mpr fun x hxE hxT =>
        (mem_sdiff.mp (hER hxE)).2 (mem_union_right _ hxT)
      refine ⟨E ∪ T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hER.trans sdiff_subset) hT, ?_⟩,
        ?_, subset_union_right⟩, ?_⟩
      · rw [card_union_of_disjoint hET, hEr]; omega
      · rw [Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_right.mpr fun x hxE hxS => (mem_sdiff.mp (hER hxE)).2 (mem_union_left _ hxS), hdis⟩
      · rw [union_sdiff_cancel_right hET]

omit [Fintype α] in
 

theorem card_powersetCard_one_hit {U N S T : Finset α} (hN : N ⊆ U) (hS : S ⊆ U) (hT : T ⊆ U)
    (hNS : Disjoint N S) (hNT : Disjoint N T) (hST : Disjoint S T) (r : ℕ) :
    ((U.powersetCard r).filter fun D => (N ∩ D).card = 1 ∧ Disjoint S D ∧ T ⊆ D).card =
      if r < T.card + 1 then 0 else N.card * (U.card - N.card - S.card - T.card).choose (r - T.card - 1) := by
  by_cases hr : r < T.card + 1
  · rw [ite_eq_left hr, card_eq_zero, filter_eq_empty_iff]
    intro D hD ⟨h1, _, hTD⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    have hxN : x ∈ N := (mem_inter.mp (hx ▸ mem_singleton_self x)).1
    have hxD : x ∈ D := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
    have hxT : x ∉ T := Finset.disjoint_left.mp hNT hxN
    have hsub : insert x T ⊆ D := insert_subset hxD hTD
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hxT, (mem_powersetCard.mp hD).2] at hle
    omega
  · rw [ite_eq_right hr]
    let R := U \ (N ∪ S ∪ T)
    have hRcard : R.card = U.card - N.card - S.card - T.card := by
      have h1 : N ∪ S ∪ T ⊆ U := union_subset (union_subset hN hS) hT
      have h2 : Disjoint (N ∪ S) T := disjoint_union_left.mpr ⟨hNT, hST⟩
      rw [card_sdiff_of_subset h1, card_union_of_disjoint h2, card_union_of_disjoint hNS]; omega
    rw [← hRcard, ← card_powersetCard, ← card_product]
    symm
    apply card_bij (fun p _ => insert p.1 (p.2 ∪ T))
    · rintro ⟨x, E⟩ hp
      obtain ⟨hxN, hEp⟩ := mem_product.mp hp
      obtain ⟨hER, hEr⟩ := mem_powersetCard.mp hEp
      have hxT : x ∉ T := Finset.disjoint_left.mp hNT hxN
      have hxE : x ∉ E := fun h => (mem_sdiff.mp (hER h)).2 (mem_union_left _ (mem_union_left _ hxN))
      have hET : Disjoint E T := Finset.disjoint_left.mpr fun z hzE hzT =>
        (mem_sdiff.mp (hER hzE)).2 (mem_union_right _ hzT)
      have hEN : Disjoint E N := Finset.disjoint_left.mpr fun z hzE hzN =>
        (mem_sdiff.mp (hER hzE)).2 (mem_union_left _ (mem_union_left _ hzN))
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (hN hxN) (union_subset (hER.trans sdiff_subset) hT), ?_⟩,
        ?_, ?_, subset_union_right.trans (subset_insert ..)⟩
      · rw [card_insert_of_notMem (by simp [hxE, hxT]), card_union_of_disjoint hET, hEr]; omega
      · have hinter : N ∩ insert x (E ∪ T) = {x} := by
          ext z; simp only [mem_inter, mem_insert, mem_union, mem_singleton]
          constructor
          · rintro ⟨hzN, rfl | hzE | hzT⟩
            · rfl
            · exact (Finset.disjoint_left.mp hEN hzE hzN).elim
            · exact (Finset.disjoint_left.mp hNT hzN hzT).elim
          · rintro rfl; exact ⟨hxN, Or.inl rfl⟩
        rw [hinter, card_singleton]
      · rw [Finset.disjoint_insert_right, Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_left.mp hNS hxN,
          Finset.disjoint_right.mpr fun z hzE hzS => (mem_sdiff.mp (hER hzE)).2 (mem_union_left _ (mem_union_right _ hzS)), hST⟩
    · rintro ⟨x₁, E₁⟩ hp₁ ⟨x₂, E₂⟩ hp₂ heq
      obtain ⟨hx₁N, hE₁p⟩ := mem_product.mp hp₁
      obtain ⟨hx₂N, hE₂p⟩ := mem_product.mp hp₂
      have hE₁R := (mem_powersetCard.mp hE₁p).1
      have hE₂R := (mem_powersetCard.mp hE₂p).1
      change insert x₁ (E₁ ∪ T) = insert x₂ (E₂ ∪ T) at heq
      have hx₁_in : x₁ ∈ insert x₂ (E₂ ∪ T) := heq ▸ mem_insert_self ..
      have hx₁₂ : x₁ = x₂ := by
        simp only [mem_insert, mem_union] at hx₁_in
        rcases hx₁_in with rfl | h | h
        · rfl
        · exact ((mem_sdiff.mp (hE₂R h)).2 (mem_union_left _ (mem_union_left _ hx₁N))).elim
        · exact (Finset.disjoint_left.mp hNT hx₁N h).elim
      subst x₂
      have hE₁E₂ : E₁ = E₂ := by
        ext z
        have hz := Finset.ext_iff.mp heq z
        simp only [mem_insert, mem_union] at hz
        constructor
        · intro hz₁
          have hzr := (mem_sdiff.mp (hE₁R hz₁)).2
          have hzx : z ≠ x₁ := fun e => hzr (mem_union_left _ (mem_union_left _ (e ▸ hx₁N)))
          have hzT : z ∉ T := fun e => hzr (mem_union_right _ e)
          rcases hz.mp (Or.inr (Or.inl hz₁)) with rfl | h | h
          · exact (hzx rfl).elim
          · exact h
          · exact (hzT h).elim
        · intro hz₂
          have hzr := (mem_sdiff.mp (hE₂R hz₂)).2
          have hzx : z ≠ x₁ := fun e => hzr (mem_union_left _ (mem_union_left _ (e ▸ hx₁N)))
          have hzT : z ∉ T := fun e => hzr (mem_union_right _ e)
          rcases hz.mpr (Or.inr (Or.inl hz₂)) with rfl | h | h
          · exact (hzx rfl).elim
          · exact h
          · exact (hzT h).elim
      exact Prod.ext rfl hE₁E₂
    · intro D hD
      obtain ⟨hDp, h1, hSD, hTD⟩ := mem_filter.mp hD
      obtain ⟨hDU, hDr⟩ := mem_powersetCard.mp hDp
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have hxN : x ∈ N := (mem_inter.mp (hx ▸ mem_singleton_self x)).1
      have hxD : x ∈ D := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
      have hxT : x ∉ T := Finset.disjoint_left.mp hNT hxN
      let E := (D.erase x) \ T
      have hER : E ⊆ R := fun z hz => by
        obtain ⟨hz1, hzT⟩ := mem_sdiff.mp hz
        obtain ⟨hzx, hzD⟩ := mem_erase.mp hz1
        refine mem_sdiff.mpr ⟨hDU hzD, fun h => ?_⟩
        rcases mem_union.mp h with h1 | hzT'
        · rcases mem_union.mp h1 with hzN | hzS
          · exact hzx (mem_singleton.mp (hx ▸ mem_inter.mpr ⟨hzN, hzD⟩ : z ∈ ({x} : Finset α)))
          · exact Finset.disjoint_left.mp hSD hzS hzD
        · exact hzT hzT'
      have hEr : E.card = r - T.card - 1 := by
        have hTsub : T ⊆ D.erase x := fun z hz => mem_erase.mpr ⟨fun e => hxT (e ▸ hz), hTD hz⟩
        rw [card_sdiff_of_subset hTsub, card_erase_of_mem hxD, hDr]; omega
      refine ⟨(x, E), mem_product.mpr ⟨hxN, mem_powersetCard.mpr ⟨hER, hEr⟩⟩, ?_⟩
      ext z; simp only [E, mem_insert, mem_union, mem_sdiff, mem_erase]
      by_cases hzx : z = x
      · subst z; simp [hxD]
      · by_cases hzT : z ∈ T
        · simp [hzx, hzT, hTD hzT]
        · simp [hzx, hzT]

 


theorem adj_pivot_pair_shape (hinj : Set.InjOn G.numTrianglesAtVertex (core G))
    (hpos : ∀ v ∈ core G, 1 ≤ G.numTrianglesAtVertex v) {p₁ p₂ : α}
    (hp₁ : p₁ ∈ pivots G) (hp₂ : p₂ ∈ pivots G) (hadj : G.Adj p₁ p₂)
    (ht1 : G.numTrianglesAtVertex p₁ = 1) (ht2 : G.numTrianglesAtVertex p₂ = 2) :
    ∃ w y z, w ∈ core G \ pivots G ∧ y ∈ core G \ pivots G ∧ z ∈ core G \ pivots G ∧
      w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
      G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
      ¬ G.Adj w y ∧ G.Adj w z := by
  classical
  obtain ⟨hp₁c, hd₁, hN₁⟩ := (mem_pivots G).mp hp₁
  obtain ⟨hp₂c, hd₂, hN₂⟩ := (mem_pivots G).mp hp₂
  have h12_ne : p₁ ≠ p₂ := hadj.ne
  
  have hno_other_piv : ∀ q ∈ pivots G, q ≠ p₁ → q ≠ p₂ → ¬ G.Adj p₁ q ∧ ¬ G.Adj p₂ q := by
    intro q hq hq1 hq2
    have hqc := ((mem_pivots G).mp hq).1
    have hqt_pos := hpos q hqc
    have hqt_le := pivot_triangles_le_three G hq
    have hq_ne1 : G.numTrianglesAtVertex q ≠ 1 := fun e => hq1 (hinj hqc hp₁c (e.trans ht1.symm))
    have hq_ne2 : G.numTrianglesAtVertex q ≠ 2 := fun e => hq2 (hinj hqc hp₂c (e.trans ht2.symm))
    have hqt3 : G.numTrianglesAtVertex q = 3 := by omega
    exact ⟨fun h => pivot_count_three_not_adj_pivot G hinj hq hp₁ hqt3 h.symm,
      fun h => pivot_count_three_not_adj_pivot G hinj hq hp₂ hqt3 h.symm⟩
  
  have hN₁_U : ∀ u ∈ (G.neighborFinset p₁).erase p₂, u ∈ core G \ pivots G := fun u hu => by
    obtain ⟨hup2, huN⟩ := mem_erase.mp hu
    have huc : u ∈ core G := (mem_filter.mp (hN₁ ▸ huN)).1
    have hup1 : u ≠ p₁ := ((G.mem_neighborFinset ..).mp huN).ne.symm
    exact mem_sdiff.mpr ⟨huc, fun hp => (hno_other_piv u hp hup1 hup2).1 ((G.mem_neighborFinset ..).mp huN)⟩
  have hN₂_U : ∀ u ∈ (G.neighborFinset p₂).erase p₁, u ∈ core G \ pivots G := fun u hu => by
    obtain ⟨hup1, huN⟩ := mem_erase.mp hu
    have huc : u ∈ core G := (mem_filter.mp (hN₂ ▸ huN)).1
    have hup2 : u ≠ p₂ := ((G.mem_neighborFinset ..).mp huN).ne.symm
    exact mem_sdiff.mpr ⟨huc, fun hp => (hno_other_piv u hp hup1 hup2).2 ((G.mem_neighborFinset ..).mp huN)⟩
  have hc1 : ((G.neighborFinset p₁).erase p₂).card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hadj), G.card_neighborFinset_eq_degree, hd₁]
  have hc2 : ((G.neighborFinset p₂).erase p₁).card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hadj.symm), G.card_neighborFinset_eq_degree, hd₂]
  obtain ⟨a, b, hab, h1_eq⟩ := card_eq_two.mp hc1
  obtain ⟨c, d, hcd, h2_eq⟩ := card_eq_two.mp hc2
  have hN₁_eq : G.neighborFinset p₁ = {p₂, a, b} := by
    rw [← insert_erase ((G.mem_neighborFinset ..).mpr hadj), h1_eq]
  have hN₂_eq : G.neighborFinset p₂ = {p₁, c, d} := by
    rw [← insert_erase ((G.mem_neighborFinset ..).mpr hadj.symm), h2_eq]
  
  
  have tri_deg3 (v x y z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hNv : G.neighborFinset v = {x, y, z}) :
      G.numTrianglesAtVertex v =
        (if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
    have hvx : G.Adj v x := (G.mem_neighborFinset ..).mp (hNv ▸ by simp)
    have hvy : G.Adj v y := (G.mem_neighborFinset ..).mp (hNv ▸ by simp)
    have hvz : G.Adj v z := (G.mem_neighborFinset ..).mp (hNv ▸ by simp)
    have himg : (trianglesThrough G v).image (fun s => s.erase v) =
        (({({x, y} : Finset α), {x, z}, {y, z}} : Finset (Finset α)).filter fun e =>
          (e = {x, y} ∧ G.Adj x y) ∨ (e = {x, z} ∧ G.Adj x z) ∨ (e = {y, z} ∧ G.Adj y z)) := by
      ext e; simp only [mem_image, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp ht
        have h2 : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.card_eq]
        obtain ⟨u₁, u₂, hu12, hte⟩ := card_eq_two.mp h2
        have hu1e : u₁ ∈ t.erase v := by rw [hte]; simp
        have hu2e : u₂ ∈ t.erase v := by rw [hte]; simp
        have hu1t : u₁ ∈ t := mem_of_mem_erase hu1e
        have hu2t : u₂ ∈ t := mem_of_mem_erase hu2e
        have hv1 : G.Adj v u₁ := hcl.isClique hvt hu1t (ne_of_mem_erase hu1e).symm
        have hv2 : G.Adj v u₂ := hcl.isClique hvt hu2t (ne_of_mem_erase hu2e).symm
        have h12 : G.Adj u₁ u₂ := hcl.isClique hu1t hu2t hu12
        have h1m : u₁ ∈ ({x, y, z} : Finset α) := hNv ▸ (G.mem_neighborFinset ..).mpr hv1
        have h2m : u₂ ∈ ({x, y, z} : Finset α) := hNv ▸ (G.mem_neighborFinset ..).mpr hv2
        simp only [mem_insert, mem_singleton] at h1m h2m
        rw [hte]
        rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2 <;> subst u₁ <;> subst u₂
        · exact (hu12 rfl).elim
        · exact ⟨Or.inl rfl, Or.inl ⟨rfl, h12⟩⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, h12⟩)⟩
        · exact ⟨Or.inl (pair_comm y x), Or.inl ⟨pair_comm y x, h12.symm⟩⟩
        · exact (hu12 rfl).elim
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr ⟨rfl, h12⟩)⟩
        · exact ⟨Or.inr (Or.inl (pair_comm z x)), Or.inr (Or.inl ⟨pair_comm z x, h12.symm⟩)⟩
        · exact ⟨Or.inr (Or.inr (pair_comm z y)), Or.inr (Or.inr ⟨pair_comm z y, h12.symm⟩)⟩
        · exact (hu12 rfl).elim
      · rintro ⟨_, (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)⟩
        · exact ⟨{v, x, y}, triangle_mem G hvx hvy h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hvx.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hvy.ne.symm, Or.inr (Or.inr rfl)⟩⟩
        · exact ⟨{v, x, z}, triangle_mem G hvx hvz h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hvx.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hvz.ne.symm, Or.inr (Or.inr rfl)⟩⟩
        · exact ⟨{v, y, z}, triangle_mem G hvy hvz h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hvy.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hvz.ne.symm, Or.inr (Or.inr rfl)⟩⟩
    have hinj : Set.InjOn (fun s : Finset α => s.erase v) ↑(trianglesThrough G v) := by
      intro s₁ hs₁ s₂ hs₂ heq
      change s₁.erase v = s₂.erase v at heq
      have hv1 := ((mem_trianglesThrough G).mp hs₁).2
      have hv2 := ((mem_trianglesThrough G).mp hs₂).2
      rw [← insert_erase hv1, ← insert_erase hv2, heq]
    have hcard_eq : G.numTrianglesAtVertex v = ((trianglesThrough G v).image (fun s => s.erase v)).card := by
      change (trianglesThrough G v).card = _
      exact (card_image_of_injOn hinj).symm
    rw [hcard_eq, himg]
    have hp12 : ({x, y} : Finset α) ≠ {x, z} := fun e => by
      have : y ∈ ({x, z} : Finset α) := e ▸ by simp
      simp [hxy.symm, hyz] at this
    have hp13 : ({x, y} : Finset α) ≠ {y, z} := fun e => by
      have : x ∈ ({y, z} : Finset α) := e ▸ by simp
      simp [hxy, hxz] at this
    have hp23 : ({x, z} : Finset α) ≠ {y, z} := fun e => by
      have : x ∈ ({y, z} : Finset α) := e ▸ by simp
      simp [hxy, hxz] at this
    rw [filter_insert, filter_insert, filter_singleton]
    have h1 : ({x, y} : Finset α) ∉ ({({x, z} : Finset α), {y, z}} : Finset (Finset α)) := by simp [hp12, hp13]
    have h2 : ({x, z} : Finset α) ∉ ({{y, z}} : Finset (Finset α)) := by simp [hp23]
    by_cases hxyA : G.Adj x y <;> by_cases hxzA : G.Adj x z <;> by_cases hyzA : G.Adj y z <;>
      simp [hxyA, hxzA, hyzA, hp12, hp13, hp23, hp12.symm, hp13.symm, hp23.symm]
  have ha_er : a ∈ (G.neighborFinset p₁).erase p₂ := h1_eq ▸ by simp
  have hb_er : b ∈ (G.neighborFinset p₁).erase p₂ := h1_eq ▸ by simp
  have hc_er : c ∈ (G.neighborFinset p₂).erase p₁ := h2_eq ▸ by simp
  have hd_er : d ∈ (G.neighborFinset p₂).erase p₁ := h2_eq ▸ by simp
  have ht1_eq := tri_deg3 p₁ p₂ a b (ne_of_mem_erase ha_er).symm (ne_of_mem_erase hb_er).symm hab hN₁_eq
  have ht2_eq := tri_deg3 p₂ p₁ c d (ne_of_mem_erase hc_er).symm (ne_of_mem_erase hd_er).symm hcd hN₂_eq
  rw [ht1] at ht1_eq
  rw [ht2] at ht2_eq
  
  have hex_cd : G.Adj p₁ c ∨ G.Adj p₁ d := by
    by_contra h; push Not at h; by_cases hcdA : G.Adj c d <;> simp [h.1, h.2, hcdA] at ht2_eq
  
  have finish (w y z : α) (hw1 : w ∈ (G.neighborFinset p₁).erase p₂) (hy1 : y ∈ (G.neighborFinset p₁).erase p₂)
      (hz2 : z ∈ (G.neighborFinset p₂).erase p₁) (hwy : w ≠ y) (hwz : w ≠ z)
      (hN1' : G.neighborFinset p₁ = {p₂, w, y}) (hN2' : G.neighborFinset p₂ = {p₁, w, z}) :
      ∃ w y z, w ∈ core G \ pivots G ∧ y ∈ core G \ pivots G ∧ z ∈ core G \ pivots G ∧
        w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
        G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
        ¬ G.Adj w y ∧ G.Adj w z := by
    have hp2w : G.Adj p₂ w := (G.mem_neighborFinset ..).mp (hN2' ▸ by simp)
    have hp1w : G.Adj p₁ w := (G.mem_neighborFinset ..).mp (hN1' ▸ by simp)
    have ht1' := tri_deg3 p₁ p₂ w y (ne_of_mem_erase hw1).symm (ne_of_mem_erase hy1).symm hwy hN1'
    have ht2' := tri_deg3 p₂ p₁ w z hp1w.ne (ne_of_mem_erase hz2).symm hwz hN2'
    rw [ht1, ite_eq_left hp2w] at ht1'
    have hnot_p2y : ¬ G.Adj p₂ y := fun h => by rw [ite_eq_left h] at ht1'; split_ifs at ht1' <;> omega
    have hnot_wy : ¬ G.Adj w y := fun h => by rw [ite_eq_left h, ite_eq_right hnot_p2y] at ht1'; omega
    have hyz : y ≠ z := fun e => hnot_p2y (e ▸ (G.mem_neighborFinset ..).mp (hN2' ▸ by simp))
    have hnot_p1z : ¬ G.Adj p₁ z := fun h => by
      have hz_in : z ∈ ({p₂, w, y} : Finset α) := hN1' ▸ (G.mem_neighborFinset ..).mpr h
      simp only [mem_insert, mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · exact ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hz2)).ne rfl
      · exact hwz rfl
      · exact hyz rfl
    rw [ht2, ite_eq_left hp1w, ite_eq_right hnot_p1z] at ht2'
    have hwz_adj : G.Adj w z := by by_contra h; simp [h] at ht2'
    exact ⟨w, y, z, hN₁_U w hw1, hN₁_U y hy1, hN₂_U z hz2, hwy, hwz, hyz, hN1', hN2', hnot_wy, hwz_adj⟩
  rcases hex_cd with hp1c | hp1d
  · have hc_in : c ∈ ({p₂, a, b} : Finset α) := hN₁_eq ▸ (G.mem_neighborFinset ..).mpr hp1c
    simp only [mem_insert, mem_singleton] at hc_in
    rcases hc_in with rfl | rfl | rfl
    · exact (((G.mem_neighborFinset ..).mp (mem_of_mem_erase hc_er)).ne rfl).elim
    · exact finish c b d ha_er hb_er hd_er hab hcd hN₁_eq hN₂_eq
    · exact finish c a d hb_er ha_er hd_er hab.symm hcd
        (by rw [hN₁_eq]; ext u; simp; tauto) hN₂_eq
  · have hd_in : d ∈ ({p₂, a, b} : Finset α) := hN₁_eq ▸ (G.mem_neighborFinset ..).mpr hp1d
    simp only [mem_insert, mem_singleton] at hd_in
    rcases hd_in with rfl | rfl | rfl
    · exact (((G.mem_neighborFinset ..).mp (mem_of_mem_erase hd_er)).ne rfl).elim
    · exact finish d b c ha_er hb_er hc_er hab hcd.symm hN₁_eq
        (by rw [hN₂_eq]; ext u; simp; tauto)
    · exact finish d a c hb_er ha_er hc_er hab.symm hcd.symm
        (by rw [hN₁_eq]; ext u; simp; tauto) (by rw [hN₂_eq]; ext u; simp; tauto)

omit [Fintype α] [DecidableRel G.Adj] in
 



theorem exists_rank_matching {U : Finset α} {f : α → ℕ} (hinj : Set.InjOn f U)
    {rs : List ℕ} (hlen : rs.length = U.card)
    (hcover : ∀ i (hi : i < rs.length), ∀ t : ℕ, t ∈ U.image f → t < rs[i] →
      ∃ (j : ℕ) (hj : j < i), t = rs[j]'(lt_trans hj hi))
    {lo : ℕ} (hlo : ∀ v ∈ U, lo ≤ f v) (hr_lo : ∀ r ∈ rs, lo ≤ r) (hstrict : rs.Pairwise (· < ·)) :
    ∃ vs : List α, vs.Nodup ∧ vs.toFinset = U ∧
      List.Forall₂ (fun r v => r ≤ f v ∧ (r = lo → lo ∈ U.image f → f v = lo)) rs vs := by
  let ts := (U.image f).sort (· ≤ ·)
  have hts_len : ts.length = U.card := by
    rw [Finset.length_sort, card_image_of_injOn hinj]
  have hts_strict : ts.Pairwise (· < ·) := ((U.image f).sortedLT_sort).pairwise
  
  have hle : ∀ i (hi : i < rs.length), rs[i] ≤ ts[i]'(by omega) := by
    intro i hi
    by_contra! hlt
    have hsub : ((range (i + 1)).image fun k => if hk : k < ts.length then ts[k] else 0) ⊆
        (range i).image fun j => if hj : j < rs.length then rs[j] else 0 := by
      intro t ht
      obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
      have hk_lt : k < i + 1 := mem_range.mp hk
      have hk_ts : k < ts.length := by omega
      simp only [hk_ts, ↓reduceDIte]
      have ht_mem : ts[k] ∈ U.image f := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hk_ts)
      have ht_le : ts[k] ≤ ts[i]'(by omega) := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk_lt) with rfl | hki
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hts_strict) k i hk_ts (by omega) hki)
      obtain ⟨j, hji, htj⟩ := hcover i hi ts[k] ht_mem (lt_of_le_of_lt ht_le hlt)
      refine mem_image.mpr ⟨j, mem_range.mpr hji, ?_⟩
      have hj_rs : j < rs.length := by omega
      simp [hj_rs, htj]
    have hc1 : ((range (i + 1)).image fun k => if hk : k < ts.length then ts[k] else 0).card = i + 1 := by
      rw [card_image_of_injOn, card_range]
      intro a ha b hb heq
      have ha' : a < ts.length := by have := mem_range.mp ha; omega
      have hb' : b < ts.length := by have := mem_range.mp hb; omega
      simp only [ha', hb', ↓reduceDIte] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (ne_of_lt ((List.pairwise_iff_getElem.mp hts_strict) a b ha' hb' h)) heq
      · exact (ne_of_gt ((List.pairwise_iff_getElem.mp hts_strict) b a hb' ha' h)) heq
    have hc2 : ((range i).image fun j => if hj : j < rs.length then rs[j] else 0).card ≤ i :=
      card_image_le.trans (by simp)
    have := card_le_card hsub
    omega
  
  classical
  let vs : List α := ts.attach.map fun ⟨t, ht⟩ =>
    (mem_image.mp ((Finset.mem_sort (r := (· ≤ ·))).mp ht)).choose
  have hvs_len : vs.length = U.card := by simp [vs, hts_len]
  have hvs_mem : ∀ (i : ℕ) (hi : i < vs.length),
      vs[i] ∈ U ∧ f vs[i] = ts[i]'(by omega) := by
    intro i hi
    have hi_ts : i < ts.length := by omega
    have hget : vs[i] = (mem_image.mp ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hi_ts))).choose := by
      simp [vs]
    rw [hget]
    exact (mem_image.mp ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hi_ts))).choose_spec
  have hvs_nd : vs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    dsimp only at heq
    have h1 := (hvs_mem i.val i.isLt).2
    have h2 := (hvs_mem j.val j.isLt).2
    have hts_eq : ts[i.val]'(by have := i.isLt; omega) = ts[j.val]'(by have := j.isLt; omega) := by
      rw [← h1, ← h2, heq]
    have hts_nd : ts.Nodup := (U.image f).sort_nodup (· ≤ ·)
    have hval := (List.nodup_iff_injective_getElem.mp hts_nd)
      (a₁ := ⟨i.val, by have := i.isLt; omega⟩) (a₂ := ⟨j.val, by have := j.isLt; omega⟩) hts_eq
    exact Fin.ext (congrArg (Fin.val (n := ts.length)) hval)
  have hvs_set : vs.toFinset = U := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
      exact (hvs_mem i hi).1
    · rw [List.toFinset_card_of_nodup hvs_nd, hvs_len]
  refine ⟨vs, hvs_nd, hvs_set, ?_⟩
  have forall2_of_get : ∀ (l₁ : List ℕ) (l₂ : List α), l₁.length = l₂.length →
      (∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
        l₁[i] ≤ f l₂[i] ∧ (l₁[i] = lo → lo ∈ U.image f → f l₂[i] = lo)) →
      List.Forall₂ (fun r v => r ≤ f v ∧ (r = lo → lo ∈ U.image f → f v = lo)) l₁ l₂ := by
    intro l₁; induction l₁ with
    | nil =>
      intro l₂ hl _; cases l₂ with
      | nil => exact List.Forall₂.nil
      | cons _ _ => simp at hl
    | cons a l₁ ih =>
      intro l₂ hl hget; cases l₂ with
      | nil => simp at hl
      | cons b l₂ =>
        refine List.Forall₂.cons (hget 0 (by simp) (by simp)) (ih l₂ (by simpa using hl) ?_)
        intro i h1 h2
        exact hget (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
  refine forall2_of_get rs vs (by omega) fun i hi1 hi2 => ?_
  rw [(hvs_mem i hi2).2]
  refine ⟨hle i hi1, fun hreq hlo_mem => ?_⟩
  have hts0_le : ts[0]'(by omega) ≤ lo := by
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (r := (· ≤ ·))).mpr hlo_mem)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hjeq.le
    · exact (le_of_lt ((List.pairwise_iff_getElem.mp hts_strict) 0 j (by omega) hj hjpos)).trans hjeq.le
  have hi0 : i = 0 := by
    by_contra hne
    have h0i : 0 < i := Nat.pos_of_ne_zero hne
    have hlt := (List.pairwise_iff_getElem.mp hstrict) 0 i (by omega) hi1 h0i
    have h0lo := hr_lo rs[0] (List.getElem_mem (by omega))
    omega
  subst hi0
  have h0ts : 0 < ts.length := by omega
  have hv0 : ts[0]'h0ts ∈ U.image f := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem h0ts)
  obtain ⟨v0, hv0U, hv0eq⟩ := mem_image.mp hv0
  have := hlo v0 hv0U
  omega

 


theorem ind_pivot_overlap_slots {U : Finset α} {p : α}
    (hp : p ∈ pivots G) (hNU : G.neighborFinset p ⊆ U)
    (ht_pos : 1 ≤ G.numTrianglesAtVertex p) :
    let Np := G.neighborFinset p
    let ov (v : α) := ((G.neighborFinset v ∩ U) ∩ Np).card
    ((Np.filter fun v => ov v = 0).card,
     (Np.filter fun v => ov v = 1).card,
     (Np.filter fun v => ov v = 2).card) =
      if G.numTrianglesAtVertex p = 1 then (1, 2, 0)
      else if G.numTrianglesAtVertex p = 2 then (0, 2, 1)
      else (0, 0, 3) := by
  classical
  dsimp only
  obtain ⟨hpc, hd3, _⟩ := (mem_pivots G).mp hp
  have hcard3 : (G.neighborFinset p).card = 3 := by rw [G.card_neighborFinset_eq_degree, hd3]
  obtain ⟨x, y, z, hxy, hxz, hyz, hNp⟩ := card_eq_three.mp hcard3
  have hxU : x ∈ U := hNU (hNp ▸ by simp)
  have hyU : y ∈ U := hNU (hNp ▸ by simp)
  have hzU : z ∈ U := hNU (hNp ▸ by simp)
  
  have ov_eq (u a b : α) (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b)
      (hNp' : G.neighborFinset p = {u, a, b}) (haU : a ∈ U) (hbU : b ∈ U) :
      ((G.neighborFinset u ∩ U) ∩ G.neighborFinset p).card =
        (if G.Adj u a then 1 else 0) + (if G.Adj u b then 1 else 0) := by
    have hset : (G.neighborFinset u ∩ U) ∩ G.neighborFinset p =
        ({a, b} : Finset α).filter (G.Adj u) := by
      ext w; simp only [hNp', mem_inter, mem_filter, G.mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨huw, _⟩, rfl | rfl | rfl⟩
        · exact (huw.ne rfl).elim
        · exact ⟨Or.inl rfl, huw⟩
        · exact ⟨Or.inr rfl, huw⟩
      · rintro ⟨rfl | rfl, huw⟩
        · exact ⟨⟨huw, haU⟩, Or.inr (Or.inl rfl)⟩
        · exact ⟨⟨huw, hbU⟩, Or.inr (Or.inr rfl)⟩
    rw [hset, filter_insert, filter_singleton]
    by_cases h1 : G.Adj u a <;> by_cases h2 : G.Adj u b <;> simp [h1, h2, hab]
  have ov_x := ov_eq x y z hxy hxz hyz hNp hyU hzU
  have ov_y := ov_eq y x z hxy.symm hyz hxz (by rw [hNp]; ext w; simp; tauto) hxU hzU
  have ov_z := ov_eq z x y hxz.symm hyz.symm hxy (by rw [hNp]; ext w; simp; tauto) hxU hyU
  
  have ht_eq : G.numTrianglesAtVertex p =
      (if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
    have hpx : G.Adj p x := (G.mem_neighborFinset ..).mp (hNp ▸ by simp)
    have hpy : G.Adj p y := (G.mem_neighborFinset ..).mp (hNp ▸ by simp)
    have hpz : G.Adj p z := (G.mem_neighborFinset ..).mp (hNp ▸ by simp)
    have himg : (trianglesThrough G p).image (fun s => s.erase p) =
        (({({x, y} : Finset α), {x, z}, {y, z}} : Finset (Finset α)).filter fun e =>
          (e = {x, y} ∧ G.Adj x y) ∨ (e = {x, z} ∧ G.Adj x z) ∨ (e = {y, z} ∧ G.Adj y z)) := by
      ext e; simp only [mem_image, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨hcl, hpt⟩ := (mem_trianglesThrough G).mp ht
        have h2 : (t.erase p).card = 2 := by rw [card_erase_of_mem hpt, hcl.card_eq]
        obtain ⟨u₁, u₂, hu12, hte⟩ := card_eq_two.mp h2
        have hu1e : u₁ ∈ t.erase p := by rw [hte]; simp
        have hu2e : u₂ ∈ t.erase p := by rw [hte]; simp
        have hu1t := mem_of_mem_erase hu1e; have hu2t := mem_of_mem_erase hu2e
        have h12 : G.Adj u₁ u₂ := hcl.isClique hu1t hu2t hu12
        have h1m : u₁ ∈ ({x, y, z} : Finset α) :=
          hNp ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hpt hu1t (ne_of_mem_erase hu1e).symm)
        have h2m : u₂ ∈ ({x, y, z} : Finset α) :=
          hNp ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hpt hu2t (ne_of_mem_erase hu2e).symm)
        simp only [mem_insert, mem_singleton] at h1m h2m; rw [hte]
        rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2 <;> subst u₁ <;> subst u₂
        · exact (hu12 rfl).elim
        · exact ⟨Or.inl rfl, Or.inl ⟨rfl, h12⟩⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, h12⟩)⟩
        · exact ⟨Or.inl (pair_comm y x), Or.inl ⟨pair_comm y x, h12.symm⟩⟩
        · exact (hu12 rfl).elim
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr ⟨rfl, h12⟩)⟩
        · exact ⟨Or.inr (Or.inl (pair_comm z x)), Or.inr (Or.inl ⟨pair_comm z x, h12.symm⟩)⟩
        · exact ⟨Or.inr (Or.inr (pair_comm z y)), Or.inr (Or.inr ⟨pair_comm z y, h12.symm⟩)⟩
        · exact (hu12 rfl).elim
      · rintro ⟨_, (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)⟩
        · exact ⟨{p, x, y}, triangle_mem G hpx hpy h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hpx.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hpy.ne.symm, Or.inr (Or.inr rfl)⟩⟩
        · exact ⟨{p, x, z}, triangle_mem G hpx hpz h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hpx.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hpz.ne.symm, Or.inr (Or.inr rfl)⟩⟩
        · exact ⟨{p, y, z}, triangle_mem G hpy hpz h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hpy.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hpz.ne.symm, Or.inr (Or.inr rfl)⟩⟩
    have hinj : Set.InjOn (fun s : Finset α => s.erase p) ↑(trianglesThrough G p) := fun s₁ hs₁ s₂ hs₂ heq => by
      change s₁.erase p = s₂.erase p at heq
      rw [← insert_erase ((mem_trianglesThrough G).mp hs₁).2, ← insert_erase ((mem_trianglesThrough G).mp hs₂).2, heq]
    have hc_eq : G.numTrianglesAtVertex p = ((trianglesThrough G p).image (fun s => s.erase p)).card := by
      change (trianglesThrough G p).card = _; exact (card_image_of_injOn hinj).symm
    have hp12 : ({x, y} : Finset α) ≠ {x, z} := fun e => by
      have : y ∈ ({x, z} : Finset α) := e ▸ by simp
      simp [hxy.symm, hyz] at this
    have hp13 : ({x, y} : Finset α) ≠ {y, z} := fun e => by
      have : x ∈ ({y, z} : Finset α) := e ▸ by simp
      simp [hxy, hxz] at this
    have hp23 : ({x, z} : Finset α) ≠ {y, z} := fun e => by
      have : x ∈ ({y, z} : Finset α) := e ▸ by simp
      simp [hxy, hxz] at this
    rw [hc_eq, himg, filter_insert, filter_insert, filter_singleton]
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;> by_cases h3 : G.Adj y z <;>
      simp [h1, h2, h3, hp12, hp13, hp23, hp12.symm, hp13.symm, hp23.symm]
  
  have hfilt (P : α → Prop) [DecidablePred P] :
      ((G.neighborFinset p).filter P).card =
        (if P x then 1 else 0) + (if P y then 1 else 0) + (if P z then 1 else 0) := by
    rw [hNp, filter_insert, filter_insert, filter_singleton]
    by_cases hx : P x <;> by_cases hy : P y <;> by_cases hz : P z <;>
      simp [hx, hy, hz, hxy, hxz, hyz]
  rw [hfilt, hfilt, hfilt]
  simp only [ov_x, ov_y, ov_z]
  rw [ht_eq] at ht_pos ⊢
  have hsym1 : G.Adj y x ↔ G.Adj x y := G.adj_comm y x
  have hsym2 : G.Adj z x ↔ G.Adj x z := G.adj_comm z x
  have hsym3 : G.Adj z y ↔ G.Adj y z := G.adj_comm z y
  simp only [hsym1, hsym2, hsym3]
  by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;> by_cases h3 : G.Adj y z <;>
    simp [h1, h2, h3] at ht_pos ⊢

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem split_OtherBridge_outsideScoreF_le_of_bounds {n r k a b c tag av kpt f0 f1 : ℕ}
    (hav : av = chooseF (n - 1) r)
    (hmaster : av ≤ kpt + f0 + f1)
    (hf0_0 : f0 ≤ chooseF (n - 1 - k) r)
    (hf0_t1 : tag = 1 → f0 ≤ if r = 0 then 0 else chooseF (n - 2 - k) (r - 1))
    (hf0_s2 : 2 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0) → f0 = 0)
    (hf0_s1 : 1 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0) → 0 < a →
      f0 ≤ if r < 2 then 0 else chooseF (n - 3 - k) (r - 2))
    (hf1_0 : f1 ≤ if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1))
    (hf1_t13 : tag = 1 ∨ tag = 3 → f1 = 0)
    (hf1_t2 : tag = 2 → f1 ≤ if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
    (hf1_c : 0 < c → f1 = 0)
    (hf1_b : 0 < b → f1 ≤ if r < 2 then 0 else chooseF (n - 2 - k) (r - 2))
    (hf1_a : 0 < a → f1 ≤ if r < 3 then 0 else k * chooseF (n - 3 - k) (r - 3)) :
    outsideScoreF n r k a b c tag ≤ kpt := by
  have hsub : ∀ {l o : ℕ}, f0 ≤ l → f1 ≤ o → av - l - o ≤ kpt := by intro l o hl ho; omega
  unfold outsideScoreF
  by_cases hzero : a = 0 ∧ b = 0 ∧ c = 0 ∧ tag = 0
  · rw [ite_eq_left hzero]; unfold covF
    simp only [Nat.not_le.mpr (show 0 < 2 by decide), ↓reduceIte, zero_ne_one]
    rw [← hav]; exact hsub hf0_0 hf1_0
  · rw [ite_eq_right hzero]; dsimp only
    rw [← hav]
    have hl1 : f0 ≤ if tag = 1 then (if r = 0 then 0 else chooseF (n - 2 - k) (r - 1)) else chooseF (n - 1 - k) r := by
      by_cases ht1 : tag = 1
      · rw [ite_eq_left ht1]; exact hf0_t1 ht1
      · rw [ite_eq_right ht1]; exact hf0_0
    have hl2 : f0 ≤ if 2 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0) then 0
        else if 1 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0) ∧ 0 < a then
          min (if tag = 1 then (if r = 0 then 0 else chooseF (n - 2 - k) (r - 1)) else chooseF (n - 1 - k) r)
            (if r < 2 then 0 else chooseF (n - 3 - k) (r - 2))
        else if tag = 1 then (if r = 0 then 0 else chooseF (n - 2 - k) (r - 1)) else chooseF (n - 1 - k) r := by
      by_cases hs2 : 2 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0)
      · rw [ite_eq_left hs2]; exact (hf0_s2 hs2).le
      · rw [ite_eq_right hs2]
        by_cases hs1 : 1 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0) ∧ 0 < a
        · rw [ite_eq_left hs1]; exact le_min hl1 (hf0_s1 hs1.1 hs1.2)
        · rw [ite_eq_right hs1]; exact hl1
    have ho1 : f1 ≤ if tag = 1 ∨ tag = 3 then 0
        else if tag = 2 then (if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
        else if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1) := by
      by_cases ht13 : tag = 1 ∨ tag = 3
      · rw [ite_eq_left ht13]; exact (hf1_t13 ht13).le
      · rw [ite_eq_right ht13]
        by_cases ht2 : tag = 2
        · rw [ite_eq_left ht2]; exact hf1_t2 ht2
        · rw [ite_eq_right ht2]; exact hf1_0
    have ho2 : f1 ≤ if 0 < c then 0
        else if 0 < b then min (if tag = 1 ∨ tag = 3 then 0
            else if tag = 2 then (if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
            else if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1))
          (if r < 2 then 0 else chooseF (n - 2 - k) (r - 2))
        else if 0 < a then min (if tag = 1 ∨ tag = 3 then 0
            else if tag = 2 then (if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
            else if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1))
          (if r < 3 then 0 else k * chooseF (n - 3 - k) (r - 3))
        else if tag = 1 ∨ tag = 3 then 0
          else if tag = 2 then (if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
          else if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1) := by
      by_cases hc : 0 < c
      · rw [ite_eq_left hc]; exact (hf1_c hc).le
      · rw [ite_eq_right hc]
        by_cases hb : 0 < b
        · rw [ite_eq_left hb]; exact le_min ho1 (hf1_b hb)
        · rw [ite_eq_right hb]
          by_cases ha : 0 < a
          · rw [ite_eq_left ha]; exact le_min ho1 (hf1_a ha)
          · rw [ite_eq_right ha]; exact ho1
    exact hsub hl2 ho2

 

theorem outsideScore_le_kept {U P_ind : Finset α} {v : α} {r : ℕ}
    (hvU : v ∈ U) (hUP : Disjoint U P_ind)
    (hP_deg : ∀ q ∈ P_ind, G.degree q = 3 ∧ G.neighborFinset q ⊆ U)
    (adj : Bool) (p₁ p₂ w y z : α)
    (hadj_hyp : adj = true →
      p₁ ∉ U ∧ p₂ ∉ U ∧ p₁ ∉ P_ind ∧ p₂ ∉ P_ind ∧ p₁ ≠ p₂ ∧
      w ∈ U ∧ y ∈ U ∧ z ∈ U ∧ w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
      G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
      ¬ G.Adj w y ∧ G.Adj w z)
    (prop : Finset α → Finset α)
    (hprop_U : ∀ D ∈ U.powersetCard r, prop D ∩ U = U \ D)
    (hprop_P : ∀ D ∈ U.powersetCard r, prop D ∩ P_ind =
      P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card)
    (hprop_adj : adj = true → ∀ D ∈ U.powersetCard r,
      prop D ∩ {p₁, p₂} =
        if w ∈ D ∧ y ∈ D ∧ z ∈ D then {p₁, p₂}
        else if y ∈ D then {p₁}
        else if z ∈ D then {p₂}
        else if w ∈ D then {p₁}
        else ∅) :
    let N_U := G.neighborFinset v ∩ U
    let P_v := P_ind.filter (G.Adj v)
    let a := (P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 0).card
    let b := (P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 1).card
    let c := (P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 2).card
    let tag := if adj ∧ v = w then 1 else if adj ∧ v = y then 2 else if adj ∧ v = z then 3 else 0
    outsideScoreF U.card r N_U.card a b c tag ≤
      ((U.powersetCard r).filter fun D => v ∈ kept G (prop D)).card := by
  dsimp only
  set A := U.powersetCard r
  set N_U := G.neighborFinset v ∩ U
  set P_v := P_ind.filter (G.Adj v)
  set P0 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 0
  set P1 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 1
  set P2 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 2
  set a := P0.card
  set b := P1.card
  set c := P2.card
  set tag := if adj ∧ v = w then 1 else if adj ∧ v = y then 2 else if adj ∧ v = z then 3 else 0
  set Av := A.filter fun D => v ∉ D
  set Av0 := Av.filter fun D => (N_U ∩ D).card = 0
  set Av1 := Av.filter fun D => (N_U ∩ D).card = 1
  set fail0 := Av0.filter fun D => v ∉ kept G (prop D)
  set fail1 := Av1.filter fun D => v ∉ kept G (prop D)
  have hv_notNU : v ∉ N_U := fun h => ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1).ne rfl
  have hNU_sub : N_U ⊆ U := inter_subset_right
  
  have hAv_card : Av.card = (U.card - 1).choose r := by
    have h1 := card_powersetCard_inter_subset (U := U) (S := {v}) (T := ∅)
      (singleton_subset_iff.mpr hvU) (empty_subset _) (disjoint_empty_right _) r
    simp only [card_singleton, card_empty, Nat.sub_zero, Nat.not_lt_zero, ↓reduceIte,
      disjoint_singleton_left, empty_subset, and_true] at h1
    exact h1
  have hAv0_card : Av0.card = (U.card - 1 - N_U.card).choose r := by
    have h1 := card_powersetCard_inter_subset (U := U) (S := insert v N_U) (T := ∅)
      (insert_subset hvU hNU_sub) (empty_subset _) (disjoint_empty_right _) r
    have hcard : (insert v N_U).card = N_U.card + 1 := card_insert_of_notMem hv_notNU
    have heq : Av0 = A.filter fun D => Disjoint (insert v N_U) D ∧ ∅ ⊆ D := by
      ext D; simp only [Av0, Av, mem_filter, disjoint_insert_left, empty_subset, and_true,
        card_eq_zero, ← disjoint_iff_inter_eq_empty]
      tauto
    rw [heq, h1, hcard]
    simp only [card_empty, Nat.sub_zero, Nat.not_lt_zero, ↓reduceIte, show U.card - (N_U.card + 1) = U.card - 1 - N_U.card by omega]
  have hAv1_card : Av1.card = if r = 0 then 0 else N_U.card * (U.card - 1 - N_U.card).choose (r - 1) := by
    have h1 := card_powersetCard_one_hit (U := U) (N := N_U) (S := {v}) (T := ∅)
      hNU_sub (singleton_subset_iff.mpr hvU) (empty_subset _)
      (disjoint_singleton_right.mpr hv_notNU) (disjoint_empty_right _) (disjoint_empty_right _) r
    have heq : Av1 = A.filter fun D => (N_U ∩ D).card = 1 ∧ Disjoint ({v} : Finset α) D ∧ ∅ ⊆ D := by
      ext D; simp only [Av1, Av, mem_filter, disjoint_singleton_left, empty_subset, and_true]; tauto
    rw [heq, h1]
    simp only [card_singleton, card_empty, Nat.zero_add, Nat.sub_zero, show r < 1 ↔ r = 0 by omega,
      show U.card - N_U.card - 1 = U.card - 1 - N_U.card by omega]
  
  have hkept_of_two : ∀ D ∈ Av, 2 ≤ (N_U ∩ D).card → v ∈ kept G (prop D) := by
    intro D hD h2
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hD
    have hv_in : v ∈ prop D := by
      have hU := hprop_U D hDA
      have hvUD : v ∈ U \ D := mem_sdiff.mpr ⟨hvU, hvD⟩
      exact (mem_inter.mp (hU.symm ▸ hvUD)).1
    refine mem_filter.mpr ⟨hv_in, h2.trans (card_le_card fun u hu => ?_)⟩
    obtain ⟨huN, huD⟩ := mem_inter.mp hu
    refine mem_sdiff.mpr ⟨(mem_inter.mp huN).1, fun hup => ?_⟩
    have : u ∈ U \ D := hprop_U D hDA ▸ mem_inter.mpr ⟨hup, (mem_inter.mp huN).2⟩
    exact (mem_sdiff.mp this).2 huD
  
  have hmaster : Av.card ≤ (A.filter fun D => v ∈ kept G (prop D)).card + fail0.card + fail1.card := by
    have hsplit := card_filter_add_card_filter_not (s := Av) (fun D => v ∈ kept G (prop D))
    have hsub_keep : Av.filter (fun D => v ∈ kept G (prop D)) ⊆ A.filter (fun D => v ∈ kept G (prop D)) :=
      filter_subset_filter _ (filter_subset ..)
    have hsub_fail : Av.filter (fun D => v ∉ kept G (prop D)) ⊆ fail0 ∪ fail1 := by
      intro D hD
      obtain ⟨hDAv, hnotk⟩ := mem_filter.mp hD
      have hlt2 : (N_U ∩ D).card < 2 := by
        by_contra! hge2; exact hnotk (hkept_of_two D hDAv hge2)
      rcases (show (N_U ∩ D).card = 0 ∨ (N_U ∩ D).card = 1 by omega) with h0 | h1
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hDAv, h0⟩, hnotk⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hDAv, h1⟩, hnotk⟩)
    have h1 := card_le_card hsub_keep
    have h2 := (card_le_card hsub_fail).trans (card_union_le ..)
    omega
  
  have kept_of_out {D : Finset α} (hDA : D ∈ A) (hvD : v ∉ D) (O : Finset α)
      (hO : O ⊆ G.neighborFinset v \ prop D) (h2 : 2 ≤ O.card) : v ∈ kept G (prop D) := by
    have hv_in : v ∈ prop D := (mem_inter.mp ((hprop_U D hDA).symm ▸ mem_sdiff.mpr ⟨hvU, hvD⟩)).1
    exact mem_filter.mpr ⟨hv_in, h2.trans (card_le_card hO)⟩
  
  have piv_out {D : Finset α} (hDA : D ∈ A) {q : α} (hqPv : q ∈ P_v)
      (hle1 : (G.neighborFinset q ∩ D).card ≤ 1) : q ∈ G.neighborFinset v \ prop D := by
    obtain ⟨hqP, hvq⟩ := mem_filter.mp hqPv
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hvq, fun hqp => ?_⟩
    have hmem : q ∈ prop D ∩ P_ind := mem_inter.mpr ⟨hqp, hqP⟩
    rw [hprop_P D hDA] at hmem
    have := (mem_filter.mp hmem).2; omega
  
  have piv_ge1_out_Av0 {D : Finset α} (hD0 : D ∈ Av0) {q : α} (hq : q ∈ P1 ∪ P2) :
      q ∈ G.neighborFinset v \ prop D := by
    obtain ⟨hDAv, h0⟩ := mem_filter.mp hD0
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    have hqPv : q ∈ P_v := (mem_union.mp hq).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    have hqP : q ∈ P_ind := (mem_filter.mp hqPv).1
    have hvq : G.Adj v q := (mem_filter.mp hqPv).2
    have hov_pos : 0 < (N_U ∩ G.neighborFinset q).card := by
      rcases mem_union.mp hq with h1 | h2
      · rw [(mem_filter.mp h1).2]; decide
      · rw [(mem_filter.mp h2).2]; decide
    obtain ⟨u, hu⟩ := card_pos.mp hov_pos
    obtain ⟨huNU, huNq⟩ := mem_inter.mp hu
    have huD : u ∉ D := fun h => by
      have := card_pos.mpr ⟨u, mem_inter.mpr ⟨huNU, h⟩⟩; omega
    have huv : u ≠ v := fun e => hv_notNU (e ▸ huNU)
    have hsub : G.neighborFinset q ∩ D ⊆ ((G.neighborFinset q).erase v).erase u := fun x hx => by
      obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun e => huD (e ▸ hxD), mem_erase.mpr ⟨fun e => hvD (e ▸ hxD), hxq⟩⟩
    have hle1 : (G.neighborFinset q ∩ D).card ≤ 1 := by
      have h1 := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv, huNq⟩),
        card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm),
        G.card_neighborFinset_eq_degree, (hP_deg q hqP).1] at h1
      exact h1
    exact piv_out hDA hqPv hle1
  
  have tag_w_p2_out_Av0 {D : Finset α} (hD0 : D ∈ Av0) (htag : tag = 1) :
      p₂ ∈ G.neighborFinset v \ prop D ∧ (y ∉ D → p₁ ∈ G.neighborFinset v \ prop D) ∧
      (adj = true ∧ v = w) := by
    have h1 : adj = true ∧ v = w := by
      dsimp [tag] at htag; split_ifs at htag with h1 h2 h3
      · exact h1
      all_goals omega
    obtain ⟨hadj, hvw⟩ := h1
    obtain ⟨hp1U, hp2U, _, _, hp12, hwU, hyU, hzU, hwy, hwz, hyz, hNp1, hNp2, _, hwz_adj⟩ := hadj_hyp hadj
    obtain ⟨hDAv, h0⟩ := mem_filter.mp hD0
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    have hwD : w ∉ D := hvw ▸ hvD
    have hzNU : z ∈ N_U := mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (hvw ▸ hwz_adj), hzU⟩
    have hzD : z ∉ D := fun h => by have := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzNU, h⟩⟩; omega
    have hpa := hprop_adj hadj D hDA
    have hwp2 : G.Adj w p₂ := ((G.mem_neighborFinset ..).mp (hNp2 ▸ by simp)).symm
    have hwp1 : G.Adj w p₁ := ((G.mem_neighborFinset ..).mp (hNp1 ▸ by simp)).symm
    refine ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvw.symm ▸ hwp2), fun h => ?_⟩, fun hyD => ?_, hadj, hvw⟩
    · have hm : p₂ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
      rw [hpa] at hm; simp [hwD, hzD] at hm
      split_ifs at hm <;> simp [hp12.symm] at hm
    · refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvw.symm ▸ hwp1), fun h => ?_⟩
      have hm : p₁ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
      rw [hpa] at hm; simp [hwD, hzD, hyD] at hm
  have tag_z_p2_out_Av {D : Finset α} (hDAv : D ∈ Av) (htag : tag = 3) :
      p₂ ∈ G.neighborFinset v \ prop D ∧ (adj = true ∧ v = z) := by
    have h3 : adj = true ∧ v = z := by
      dsimp [tag] at htag; split_ifs at htag with h1 h2 h3 <;> first | exact h3 | omega
    obtain ⟨hadj, hvz⟩ := h3
    obtain ⟨_, _, _, _, hp12, _, _, _, _, _, _, _, hNp2, _, _⟩ := hadj_hyp hadj
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    have hzD : z ∉ D := hvz ▸ hvD
    have hpa := hprop_adj hadj D hDA
    have hzp2 : G.Adj z p₂ := ((G.mem_neighborFinset ..).mp (hNp2 ▸ by simp)).symm
    refine ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvz.symm ▸ hzp2), fun h => ?_⟩, hadj, hvz⟩
    have hm : p₂ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
    rw [hpa] at hm; simp [hzD] at hm
    split_ifs at hm <;> simp [hp12.symm] at hm
  
  have hfail0_le0 : fail0.card ≤ chooseF (U.card - 1 - N_U.card) r := by
    rw [chooseF_eq, ← hAv0_card]; exact card_le_card (filter_subset ..)
  have hfail0_le_tag1 (htag : tag = 1) : fail0.card ≤ if r = 0 then 0 else chooseF (U.card - 2 - N_U.card) (r - 1) := by
    have h1 : adj = true ∧ v = w := by
      dsimp [tag] at htag; split_ifs at htag with h1 h2 h3
      · exact h1
      all_goals omega
    obtain ⟨hadj, hvw⟩ := h1
    obtain ⟨_, _, _, _, hp12, hwU, hyU, _, hwy, _, _, _, _, hnwy, _⟩ := hadj_hyp hadj
    have hy_not : y ∉ insert v N_U := by
      simp only [mem_insert, not_or]
      exact ⟨by rw [hvw]; exact hwy.symm, fun h => hnwy (hvw ▸ (G.mem_neighborFinset ..).mp (mem_inter.mp h).1)⟩
    have hsub : fail0 ⊆ A.filter fun D => Disjoint (insert v N_U) D ∧ {y} ⊆ D := by
      intro D hD
      obtain ⟨hD0, hnotk⟩ := mem_filter.mp hD
      obtain ⟨hDAv, h0⟩ := mem_filter.mp hD0
      obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
      obtain ⟨hp2_out, hp1_out, _⟩ := tag_w_p2_out_Av0 hD0 htag
      have hyD : y ∈ D := by
        by_contra hny
        apply hnotk (kept_of_out hDA hvD {p₁, p₂} (insert_subset (hp1_out hny) (singleton_subset_iff.mpr hp2_out))
          (by rw [card_pair hp12]))
      refine mem_filter.mpr ⟨hDA, disjoint_insert_left.mpr ⟨hvD, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)⟩,
        singleton_subset_iff.mpr hyD⟩
    have hc := card_powersetCard_inter_subset (U := U) (S := insert v N_U) (T := {y})
      (insert_subset hvU hNU_sub) (singleton_subset_iff.mpr hyU) (disjoint_singleton_right.mpr hy_not) r
    have hle := (card_le_card hsub).trans hc.le
    rw [card_insert_of_notMem hv_notNU, card_singleton] at hle
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, show (0 : ℕ) < 1 by decide] at hle ⊢; exact hle
    · simp only [hr0, ↓reduceIte, show ¬ r < 1 by omega, chooseF_eq] at hle ⊢
      rwa [show U.card - (N_U.card + 1) - 1 = U.card - 2 - N_U.card by omega] at hle
  have hfail0_sure2 (hsure : 2 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0)) : fail0.card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro D hD0 hnotk
    obtain ⟨hDAv, _⟩ := mem_filter.mp hD0
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    have hdis12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun q h1 h2 => by
      have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; omega
    by_cases ht13 : tag = 1 ∨ tag = 3
    · have hp2_out : p₂ ∈ G.neighborFinset v \ prop D :=
        ht13.elim (fun h => (tag_w_p2_out_Av0 hD0 h).1) (fun h => (tag_z_p2_out_Av hDAv h).1)
      have hp2_notP : p₂ ∉ P1 ∪ P2 := fun hm => by
        have hadj : adj = true := ht13.elim (fun h => (tag_w_p2_out_Av0 hD0 h).2.2.1) (fun h => (tag_z_p2_out_Av hDAv h).2.1)
        have hqP : p₂ ∈ P_ind := (mem_filter.mp ((mem_union.mp hm).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1))).1
        exact (hadj_hyp hadj).2.2.2.1 hqP
      apply hnotk (kept_of_out hDA hvD (insert p₂ (P1 ∪ P2))
        (insert_subset hp2_out fun q hq => piv_ge1_out_Av0 hD0 hq) ?_)
      rw [card_insert_of_notMem hp2_notP, card_union_of_disjoint hdis12]
      simp only [ht13, ↓reduceIte] at hsure; omega
    · apply hnotk (kept_of_out hDA hvD (P1 ∪ P2) (fun q hq => piv_ge1_out_Av0 hD0 hq) ?_)
      rw [card_union_of_disjoint hdis12]
      simp only [ht13, ↓reduceIte] at hsure; omega
  have hfail0_sure1_a (hsure : 1 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0)) (ha : 0 < a) :
      fail0.card ≤ if r < 2 then 0 else chooseF (U.card - 3 - N_U.card) (r - 2) := by
    obtain ⟨q, hq0⟩ := card_pos.mp ha
    obtain ⟨hqPv, hq_ov0⟩ := mem_filter.mp hq0
    obtain ⟨hqP, hvq⟩ := mem_filter.mp hqPv
    have hq_deg := (hP_deg q hqP).1; have hq_subU := (hP_deg q hqP).2
    have hc2 : ((G.neighborFinset q).erase v).card = 2 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm), G.card_neighborFinset_eq_degree, hq_deg]
    obtain ⟨e₁, e₂, he12, heq_er⟩ := card_eq_two.mp hc2
    let T : Finset α := {e₁, e₂}
    have hT_eq : T = (G.neighborFinset q).erase v := heq_er.symm
    have hT_subU : T ⊆ U := hT_eq ▸ (erase_subset ..).trans hq_subU
    have hT_disj : Disjoint (insert v N_U) T := by
      rw [Finset.disjoint_left]; intro x hxS hxT
      rw [hT_eq] at hxT
      obtain ⟨hxv, hxq⟩ := mem_erase.mp hxT
      rcases mem_insert.mp hxS with rfl | hxNU
      · exact hxv rfl
      · have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxNU, hxq⟩⟩; omega
    have hsub : fail0 ⊆ A.filter fun D => Disjoint (insert v N_U) D ∧ T ⊆ D := by
      intro D hD
      obtain ⟨hD0, hnotk⟩ := mem_filter.mp hD
      obtain ⟨hDAv, h0⟩ := mem_filter.mp hD0
      obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
      
      have hex_sure : ∃ u_sure ∈ G.neighborFinset v \ prop D, u_sure ≠ q := by
        by_cases h12 : 0 < (P1 ∪ P2).card
        · obtain ⟨q', hq'⟩ := card_pos.mp h12
          refine ⟨q', piv_ge1_out_Av0 hD0 hq', fun e => ?_⟩
          subst q'; rcases mem_union.mp hq' with h1 | h2
          · have := (mem_filter.mp h1).2; omega
          · have := (mem_filter.mp h2).2; omega
        · have ht13 : tag = 1 ∨ tag = 3 := by
            have hdis12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
              have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; omega
            rw [card_union_of_disjoint hdis12] at h12
            by_contra hn; simp [hn] at hsure; omega
          have hp2_out := ht13.elim (fun h => (tag_w_p2_out_Av0 hD0 h).1) (fun h => (tag_z_p2_out_Av hDAv h).1)
          have hadj := ht13.elim (fun h => (tag_w_p2_out_Av0 hD0 h).2.2.1) (fun h => (tag_z_p2_out_Av hDAv h).2.1)
          exact ⟨p₂, hp2_out, fun e => (hadj_hyp hadj).2.2.2.1 (e ▸ hqP)⟩
      obtain ⟨u_sure, hu_out, hu_neq⟩ := hex_sure
      
      have hq_ge2 : 2 ≤ (G.neighborFinset q ∩ D).card := by
        by_contra! hlt2
        exact hnotk (kept_of_out hDA hvD {u_sure, q}
          (insert_subset hu_out (singleton_subset_iff.mpr (piv_out hDA hqPv (by omega))))
          (by rw [card_pair hu_neq]))
      have hTD : T ⊆ D := by
        have hsubT : G.neighborFinset q ∩ D ⊆ T := fun x hx => by
          obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
          rw [hT_eq]; exact mem_erase.mpr ⟨fun e => hvD (e ▸ hxD), hxq⟩
        have heq_sub : G.neighborFinset q ∩ D = T :=
          eq_of_subset_of_card_le hsubT (by rw [hT_eq, hc2]; exact hq_ge2)
        exact heq_sub ▸ inter_subset_right
      exact mem_filter.mpr ⟨hDA, disjoint_insert_left.mpr ⟨hvD, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)⟩, hTD⟩
    have hc := card_powersetCard_inter_subset (U := U) (S := insert v N_U) (T := T)
      (insert_subset hvU hNU_sub) hT_subU hT_disj r
    have hle := (card_le_card hsub).trans hc.le
    rw [card_insert_of_notMem hv_notNU, hT_eq, hc2] at hle
    by_cases hr2 : r < 2
    · simp only [hr2, ↓reduceIte] at hle ⊢; exact hle
    · simp only [hr2, ↓reduceIte, chooseF_eq] at hle ⊢
      rwa [show U.card - (N_U.card + 1) - 2 = U.card - 3 - N_U.card by omega] at hle
  
  
  have kept_Av1_of_out {D : Finset α} (hD1 : D ∈ Av1) {p : α}
      (hp_out : p ∈ G.neighborFinset v \ prop D) (hpU : p ∉ U) : v ∈ kept G (prop D) := by
    obtain ⟨hDAv, h1⟩ := mem_filter.mp hD1
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have hu_mem : u ∈ N_U ∩ D := hu ▸ mem_singleton_self u
    have huNU := (mem_inter.mp hu_mem).1; have huD := (mem_inter.mp hu_mem).2
    have hu_out : u ∈ G.neighborFinset v \ prop D :=
      mem_sdiff.mpr ⟨(mem_inter.mp huNU).1, fun hup =>
        (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨hup, (mem_inter.mp huNU).2⟩)).2 huD⟩
    have hpu : p ≠ u := fun e => hpU (e ▸ (mem_inter.mp huNU).2)
    exact kept_of_out hDA hvD {p, u} (insert_subset hp_out (singleton_subset_iff.mpr hu_out)) (by rw [card_pair hpu])
  have hfail1_le0 : fail1.card ≤ if r = 0 then 0 else N_U.card * chooseF (U.card - 1 - N_U.card) (r - 1) := by
    have hle := card_le_card (filter_subset (fun D => v ∉ kept G (prop D)) Av1)
    rw [hAv1_card] at hle
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte] at hle ⊢; exact hle
    · simp only [hr0, ↓reduceIte, chooseF_eq] at hle ⊢; exact hle
  have hfail1_tag13 (ht13 : tag = 1 ∨ tag = 3) : fail1.card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro D hD1 hnotk
    obtain ⟨hDAv, _⟩ := mem_filter.mp hD1
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    rcases ht13 with ht1 | ht3
    · have h1 : adj = true ∧ v = w := by
        dsimp [tag] at ht1; split_ifs at ht1 with h1 h2 h3
        · exact h1
        all_goals omega
      obtain ⟨hadj, hvw⟩ := h1
      obtain ⟨hp1U, hp2U, _, _, hp12, _, _, _, _, _, _, hNp1, hNp2, _, _⟩ := hadj_hyp hadj
      have hpa := hprop_adj hadj D hDA
      have hwD : w ∉ D := hvw ▸ hvD
      have hwp1 : G.Adj w p₁ := ((G.mem_neighborFinset ..).mp (hNp1 ▸ by simp)).symm
      have hwp2 : G.Adj w p₂ := ((G.mem_neighborFinset ..).mp (hNp2 ▸ by simp)).symm
      by_cases hp1_in : p₁ ∈ prop D
      · have hp2_not : p₂ ∉ prop D := fun hp2_in => by
          have hm1 : p₁ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨hp1_in, by simp⟩
          have hm2 : p₂ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨hp2_in, by simp⟩
          rw [hpa] at hm1 hm2; simp [hwD] at hm1 hm2
          split_ifs at hm1 hm2 <;> simp [hp12, hp12.symm] at hm1 hm2
        exact hnotk (kept_Av1_of_out hD1 (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvw.symm ▸ hwp2), hp2_not⟩) hp2U)
      · exact hnotk (kept_Av1_of_out hD1 (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvw.symm ▸ hwp1), hp1_in⟩) hp1U)
    · obtain ⟨hp2_out, hadj, _⟩ := tag_z_p2_out_Av hDAv ht3
      exact hnotk (kept_Av1_of_out hD1 hp2_out (hadj_hyp hadj).2.1)
  have hfail1_tag2 (ht2 : tag = 2) : fail1.card ≤ if r < 2 then 0 else N_U.card * chooseF (U.card - 2 - N_U.card) (r - 2) := by
    have h2 : adj = true ∧ v = y := by
      dsimp [tag] at ht2; split_ifs at ht2 with h1 h2 h3
      · omega
      · exact h2
      all_goals omega
    obtain ⟨hadj, hvy⟩ := h2
    obtain ⟨hp1U, _, _, _, hp12, hwU, hyU, _, hwy, _, _, hNp1, _, hnwy, _⟩ := hadj_hyp hadj
    have hw_notNU : w ∉ N_U := fun h => hnwy ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1 |> fun ha => (hvy ▸ ha).symm)
    have hsub : fail1 ⊆ A.filter fun D => (N_U ∩ D).card = 1 ∧ Disjoint ({v} : Finset α) D ∧ {w} ⊆ D := by
      intro D hD
      obtain ⟨hD1, hnotk⟩ := mem_filter.mp hD
      obtain ⟨hDAv, h1⟩ := mem_filter.mp hD1
      obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
      have hyD : y ∉ D := hvy ▸ hvD
      have hyp1 : G.Adj y p₁ := ((G.mem_neighborFinset ..).mp (hNp1 ▸ by simp)).symm
      have hp1_in : p₁ ∈ prop D := by
        by_contra hn; exact hnotk (kept_Av1_of_out hD1 (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvy.symm ▸ hyp1), hn⟩) hp1U)
      have hm1 : p₁ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨hp1_in, by simp⟩
      rw [hprop_adj hadj D hDA] at hm1
      have hwD : w ∈ D := by
        by_contra hnw; simp [hyD, hnw] at hm1; split_ifs at hm1 <;> simp [hp12] at hm1
      exact mem_filter.mpr ⟨hDA, h1, disjoint_singleton_left.mpr hvD, singleton_subset_iff.mpr hwD⟩
    have hc := card_powersetCard_one_hit (U := U) (N := N_U) (S := {v}) (T := {w})
      hNU_sub (singleton_subset_iff.mpr hvU) (singleton_subset_iff.mpr hwU)
      (disjoint_singleton_right.mpr hv_notNU) (disjoint_singleton_right.mpr hw_notNU)
      (disjoint_singleton.mpr (by rw [hvy]; exact hwy.symm)) r
    have hle := (card_le_card hsub).trans hc.le
    rw [card_singleton, card_singleton] at hle
    by_cases hr2 : r < 2
    · simp only [hr2, ↓reduceIte] at hle ⊢; exact hle
    · simp only [hr2, ↓reduceIte, chooseF_eq] at hle ⊢
      rwa [show U.card - N_U.card - 1 - 1 = U.card - 2 - N_U.card by omega, show r - 1 - 1 = r - 2 by omega] at hle
  have hfail1_c (hc_pos : 0 < c) : fail1.card = 0 := by
    obtain ⟨q, hq2⟩ := card_pos.mp hc_pos
    obtain ⟨hqPv, hq_ov2⟩ := mem_filter.mp hq2
    obtain ⟨hqP, hvq⟩ := mem_filter.mp hqPv
    rw [card_eq_zero, filter_eq_empty_iff]
    intro D hD1 hnotk
    obtain ⟨hDAv, h1⟩ := mem_filter.mp hD1
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    have hNq_sub : G.neighborFinset q ⊆ insert v N_U := by
      have hsub1 : insert v (N_U ∩ G.neighborFinset q) ⊆ G.neighborFinset q :=
        insert_subset ((G.mem_neighborFinset ..).mpr hvq.symm) inter_subset_right
      have hcard1 : (insert v (N_U ∩ G.neighborFinset q)).card = 3 := by
        rw [card_insert_of_notMem (fun h => hv_notNU (mem_inter.mp h).1), hq_ov2]
      have heq : insert v (N_U ∩ G.neighborFinset q) = G.neighborFinset q :=
        eq_of_subset_of_card_le hsub1 (by rw [G.card_neighborFinset_eq_degree, (hP_deg q hqP).1, hcard1])
      rw [← heq]; exact insert_subset_insert v inter_subset_left
    have hle1 : (G.neighborFinset q ∩ D).card ≤ 1 := by
      have hsub : G.neighborFinset q ∩ D ⊆ N_U ∩ D := fun x hx => by
        obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
        rcases mem_insert.mp (hNq_sub hxq) with rfl | hxNU
        · exact (hvD hxD).elim
        · exact mem_inter.mpr ⟨hxNU, hxD⟩
      exact (card_le_card hsub).trans h1.le
    exact hnotk (kept_Av1_of_out hD1 (piv_out hDA hqPv hle1) (Finset.disjoint_right.mp hUP hqP))
  have hfail1_b (hb_pos : 0 < b) : fail1.card ≤ if r < 2 then 0 else chooseF (U.card - 2 - N_U.card) (r - 2) := by
    obtain ⟨q, hq1⟩ := card_pos.mp hb_pos
    obtain ⟨hqPv, hq_ov1⟩ := mem_filter.mp hq1
    obtain ⟨hqP, hvq⟩ := mem_filter.mp hqPv
    obtain ⟨s, hs_eq⟩ := card_eq_one.mp hq_ov1
    have hs_in : s ∈ N_U ∩ G.neighborFinset q := hs_eq ▸ mem_singleton_self s
    have hsNU := (mem_inter.mp hs_in).1; have hsNq := (mem_inter.mp hs_in).2
    have hsv : s ≠ v := fun e => hv_notNU (e ▸ hsNU)
    have hc1 : (((G.neighborFinset q).erase v).erase s).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hsv, hsNq⟩),
        card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm),
        G.card_neighborFinset_eq_degree, (hP_deg q hqP).1]
    obtain ⟨e, he_eq⟩ := card_eq_one.mp hc1
    have he_er : e ∈ ((G.neighborFinset q).erase v).erase s := he_eq ▸ mem_singleton_self e
    have hes : e ≠ s := ne_of_mem_erase he_er
    have hev : e ≠ v := ne_of_mem_erase (mem_of_mem_erase he_er)
    have heNq : e ∈ G.neighborFinset q := mem_of_mem_erase (mem_of_mem_erase he_er)
    have heU : e ∈ U := (hP_deg q hqP).2 heNq
    have he_notNU : e ∉ N_U := fun h => hes (mem_singleton.mp (hs_eq ▸ mem_inter.mpr ⟨h, heNq⟩ : e ∈ ({s} : Finset α)))
    have hNq_eq : G.neighborFinset q = {v, s, e} := by
      rw [← insert_erase ((G.mem_neighborFinset ..).mpr hvq.symm),
        ← insert_erase (mem_erase.mpr ⟨hsv, hsNq⟩), he_eq]
    have hsub : fail1 ⊆ A.filter fun D => Disjoint (insert v (N_U.erase s)) D ∧ {s, e} ⊆ D := by
      intro D hD
      obtain ⟨hD1, hnotk⟩ := mem_filter.mp hD
      obtain ⟨hDAv, h1⟩ := mem_filter.mp hD1
      obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
      have hq_ge2 : 2 ≤ (G.neighborFinset q ∩ D).card := by
        by_contra! hlt2
        exact hnotk (kept_Av1_of_out hD1 (piv_out hDA hqPv (by omega)) (Finset.disjoint_right.mp hUP hqP))
      have hseD : ({s, e} : Finset α) ⊆ D := by
        have hsub' : G.neighborFinset q ∩ D ⊆ {s, e} := fun x hx => by
          obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
          rw [hNq_eq] at hxq; simp only [mem_insert, mem_singleton] at hxq
          rcases hxq with rfl | rfl | rfl
          · exact (hvD hxD).elim
          · simp
          · simp
        have heq' : G.neighborFinset q ∩ D = {s, e} :=
          eq_of_subset_of_card_le hsub' (by rw [card_pair hes.symm]; exact hq_ge2)
        exact heq' ▸ inter_subset_right
      have hdis : Disjoint (insert v (N_U.erase s)) D := by
        rw [disjoint_insert_left]
        refine ⟨hvD, Finset.disjoint_left.mpr fun x hx hxD => ?_⟩
        obtain ⟨hxs, hxNU⟩ := mem_erase.mp hx
        have hsD : s ∈ D := hseD (by simp)
        have hpair : ({s, x} : Finset α) ⊆ N_U ∩ D :=
          insert_subset (mem_inter.mpr ⟨hsNU, hsD⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxNU, hxD⟩))
        have := card_le_card hpair; rw [card_pair hxs.symm, h1] at this; omega
      exact mem_filter.mpr ⟨hDA, hdis, hseD⟩
    have hc := card_powersetCard_inter_subset (U := U) (S := insert v (N_U.erase s)) (T := {s, e})
      (insert_subset hvU ((erase_subset ..).trans hNU_sub))
      (insert_subset (hNU_sub hsNU) (singleton_subset_iff.mpr heU))
      (Finset.disjoint_left.mpr fun x hxS hxT => by
        simp only [mem_insert, mem_singleton, mem_erase] at hxS hxT
        rcases hxT with rfl | rfl
        · rcases hxS with h | ⟨h, _⟩; exact hsv h; exact h rfl
        · rcases hxS with h | ⟨_, h⟩; exact hev h; exact he_notNU h) r
    have hle := (card_le_card hsub).trans hc.le
    rw [card_insert_of_notMem (fun h => hv_notNU (mem_of_mem_erase h)), card_erase_of_mem hsNU,
      card_pair hes.symm] at hle
    have hNpos : 1 ≤ N_U.card := card_pos.mpr ⟨s, hsNU⟩
    by_cases hr2 : r < 2
    · simp only [hr2, ↓reduceIte] at hle ⊢; exact hle
    · simp only [hr2, ↓reduceIte, chooseF_eq] at hle ⊢
      rwa [show U.card - (N_U.card - 1 + 1) - 2 = U.card - 2 - N_U.card by omega] at hle
  have hfail1_a (ha_pos : 0 < a) : fail1.card ≤ if r < 3 then 0 else N_U.card * chooseF (U.card - 3 - N_U.card) (r - 3) := by
    obtain ⟨q, hq0⟩ := card_pos.mp ha_pos
    obtain ⟨hqPv, hq_ov0⟩ := mem_filter.mp hq0
    obtain ⟨hqP, hvq⟩ := mem_filter.mp hqPv
    have hc2 : ((G.neighborFinset q).erase v).card = 2 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm), G.card_neighborFinset_eq_degree, (hP_deg q hqP).1]
    obtain ⟨e₁, e₂, he12, heq_er⟩ := card_eq_two.mp hc2
    let T : Finset α := {e₁, e₂}
    have hT_eq : T = (G.neighborFinset q).erase v := heq_er.symm
    have hT_subU : T ⊆ U := hT_eq ▸ (erase_subset ..).trans (hP_deg q hqP).2
    have hT_disj_NU : Disjoint N_U T := Finset.disjoint_left.mpr fun x hxNU hxT => by
      rw [hT_eq] at hxT
      have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxNU, mem_of_mem_erase hxT⟩⟩; omega
    have hT_disj_v : Disjoint ({v} : Finset α) T := disjoint_singleton_left.mpr (by rw [hT_eq]; simp)
    have hsub : fail1 ⊆ A.filter fun D => (N_U ∩ D).card = 1 ∧ Disjoint ({v} : Finset α) D ∧ T ⊆ D := by
      intro D hD
      obtain ⟨hD1, hnotk⟩ := mem_filter.mp hD
      obtain ⟨hDAv, h1⟩ := mem_filter.mp hD1
      obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
      have hq_ge2 : 2 ≤ (G.neighborFinset q ∩ D).card := by
        by_contra! hlt2
        exact hnotk (kept_Av1_of_out hD1 (piv_out hDA hqPv (by omega)) (Finset.disjoint_right.mp hUP hqP))
      have hTD : T ⊆ D := by
        have hsub' : G.neighborFinset q ∩ D ⊆ T := fun x hx => by
          obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
          rw [hT_eq]; exact mem_erase.mpr ⟨fun e => hvD (e ▸ hxD), hxq⟩
        exact (eq_of_subset_of_card_le hsub' (by rw [hT_eq, hc2]; exact hq_ge2)) ▸ inter_subset_right
      exact mem_filter.mpr ⟨hDA, h1, disjoint_singleton_left.mpr hvD, hTD⟩
    have hc := card_powersetCard_one_hit (U := U) (N := N_U) (S := {v}) (T := T)
      hNU_sub (singleton_subset_iff.mpr hvU) hT_subU
      (disjoint_singleton_right.mpr hv_notNU) hT_disj_NU hT_disj_v r
    have hle := (card_le_card hsub).trans hc.le
    rw [card_singleton, hT_eq, hc2] at hle
    by_cases hr3 : r < 3
    · simp only [hr3, ↓reduceIte] at hle ⊢; exact hle
    · simp only [hr3, ↓reduceIte, chooseF_eq] at hle ⊢
      rwa [show U.card - N_U.card - 1 - 2 = U.card - 3 - N_U.card by omega, show r - 2 - 1 = r - 3 by omega] at hle
  exact split_OtherBridge_outsideScoreF_le_of_bounds (by rw [hAv_card, chooseF_eq]) hmaster
    hfail0_le0 hfail0_le_tag1 hfail0_sure2 hfail0_sure1_a
    hfail1_le0 hfail1_tag13 hfail1_tag2 hfail1_c hfail1_b hfail1_a

omit [Fintype α] [DecidableRel G.Adj] in
 


theorem expectedRanks_matching {U : Finset α} {f : α → ℕ} {lo n : ℕ} {excl : List ℕ}
    (hinj : Set.InjOn f U) (hcard : U.card = n)
    (hlo : ∀ v ∈ U, lo ≤ f v) (hexcl : ∀ v ∈ U, f v ∉ excl) :
    ∃ vs : List α, vs.Nodup ∧ vs.toFinset = U ∧
      List.Forall₂ (fun r v => r ≤ f v ∧ (r = lo → lo ∈ U.image f → f v = lo))
        (expectedRanks lo n excl) vs := by
  let L := ((List.range (n + excl.length)).map (· + lo)).filter fun t => !excl.contains t
  have hL_strict : L.Pairwise (· < ·) := by
    apply List.Pairwise.filter
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)
  have hL_nd : L.Nodup := hL_strict.imp fun h => ne_of_lt h
  have hL_ge : n ≤ L.length := by
    let S : Finset ℕ := (range (n + excl.length)).image (· + lo)
    have hScard : S.card = n + excl.length := by
      rw [card_image_of_injective _ (fun a b h => by omega), card_range]
    have hLset : L.toFinset = S \ excl.toFinset := by
      ext t; simp [L, S]
    have hle := card_sdiff_add_card_inter S excl.toFinset
    have hinter : (S ∩ excl.toFinset).card ≤ excl.length :=
      (card_le_card inter_subset_right).trans excl.toFinset_card_le
    rw [← List.toFinset_card_of_nodup hL_nd, hLset]
    omega
  have hrs_len : (expectedRanks lo n excl).length = U.card := by
    change (L.take n).length = U.card
    rw [List.length_take, hcard]; omega
  have hr_lo : ∀ r ∈ expectedRanks lo n excl, lo ≤ r := fun r hr => by
    have hrL : r ∈ L := List.mem_of_mem_take hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hrL).1
    omega
  refine exists_rank_matching hinj hrs_len ?_ hlo hr_lo hL_strict.take
  intro i hi t ht hlt
  obtain ⟨v, hvU, rfl⟩ := mem_image.mp ht
  have hvlo := hlo v hvU
  have hvex := hexcl v hvU
  have hi_L : i < L.length := by rw [hrs_len, hcard] at hi; omega
  have hget_eq : (expectedRanks lo n excl)[i] = L[i] := List.getElem_take
  have hLi_mem : L[i] ∈ ((List.range (n + excl.length)).map (· + lo)) :=
    (List.mem_filter.mp (List.getElem_mem hi_L)).1
  obtain ⟨k, hk, hkeq⟩ := List.mem_map.mp hLi_mem
  have hk_lt : k < n + excl.length := List.mem_range.mp hk
  have hfv_in : f v ∈ L := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨f v - lo, List.mem_range.mpr ?_, by omega⟩, ?_⟩
    · rw [hget_eq] at hlt; omega
    · simp [hvex]
  obtain ⟨j, hjL, hjeq⟩ := List.mem_iff_getElem.mp hfv_in
  have hji : j < i := by
    by_contra! hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt'
    · rw [hget_eq, hjeq] at hlt; exact lt_irrefl _ hlt
    · have := (List.pairwise_iff_getElem.mp hL_strict) i j hi_L hjL hlt'
      rw [hget_eq] at hlt; omega
  refine ⟨j, hji, ?_⟩
  rw [← hjeq]; exact List.getElem_take.symm

 
theorem split_OtherBridge_tri_cap_other {U P_ind : Finset α} {v : α}
    (hvU : v ∈ U) (_hUP : Disjoint U P_ind)
    (hP_ind : ∀ q ∈ P_ind, G.neighborFinset q ⊆ U)
    (hP_ov : ∀ q ∈ P_ind, G.Adj v q → ((G.neighborFinset v ∩ U) ∩ G.neighborFinset q).card ≤ 2)
    (adj : Bool) (p₁ p₂ w y z : α)
    (hadj_hyp : adj = true →
      p₁ ∉ U ∧ p₂ ∉ U ∧ p₁ ∉ P_ind ∧ p₂ ∉ P_ind ∧ p₁ ≠ p₂ ∧
      w ∈ U ∧ y ∈ U ∧ z ∈ U ∧ w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
      G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
      ¬ G.Adj w y ∧ G.Adj w z)
    (extCap : ℕ)
    (hcore_part : core G = U ∪ P_ind ∪ (if adj then {p₁, p₂} else ∅))
    (hext : ((trianglesThrough G v).filter fun t => ¬ t ⊆ core G).card ≤ extCap) :
    let N_U := G.neighborFinset v ∩ U
    let P_v := P_ind.filter (G.Adj v)
    let b := (P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 1).card
    let c := (P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 2).card
    let tag := if adj ∧ v = w then 1 else if adj ∧ v = y then 2 else if adj ∧ v = z then 3 else 0
    G.numTrianglesAtVertex v ≤ chooseF N_U.card 2 + b + 2 * c +
      (if tag = 1 then 2 else if tag = 3 then 1 else 0) + extCap := by
  dsimp only
  set N_U := G.neighborFinset v ∩ U
  set P_v := P_ind.filter (G.Adj v)
  set P0 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 0
  set P1 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 1
  set P2 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 2
  set tag := if adj ∧ v = w then 1 else if adj ∧ v = y then 2 else if adj ∧ v = z then 3 else 0
  set T := trianglesThrough G v
  set T_ext := T.filter fun t => ¬ t ⊆ core G
  set T_core := T.filter fun t => t ⊆ core G
  have hT_split : T.card = T_core.card + T_ext.card :=
    (card_filter_add_card_filter_not (s := T) (fun t => t ⊆ core G)).symm
  
  set T_UU := T_core.filter fun t => t.erase v ⊆ N_U
  set T_P := T_core.filter fun t => ∃ q ∈ P_v, q ∈ t
  set T_adj := T_core.filter fun t => adj = true ∧ (p₁ ∈ t ∨ p₂ ∈ t)
  have hTcore_sub : T_core ⊆ T_UU ∪ T_P ∪ T_adj := by
    intro t ht
    obtain ⟨htT, htC⟩ := mem_filter.mp ht
    obtain ⟨u₁, u₂, hvu1, hvu2, hu12, rfl⟩ := triangle_shape G htT
    have hu1C : u₁ ∈ core G := htC (by simp)
    have hu2C : u₂ ∈ core G := htC (by simp)
    rw [hcore_part] at hu1C hu2C
    by_cases h1 : u₁ ∈ U ∧ u₂ ∈ U
    · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, fun x hx => ?_⟩))
      obtain ⟨hxv, hxt⟩ := mem_erase.mp hx
      simp only [mem_insert, mem_singleton] at hxt
      rcases hxt with rfl | rfl | rfl
      · exact (hxv rfl).elim
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvu1, h1.1⟩
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvu2, h1.2⟩
    · simp only [mem_union] at hu1C hu2C
      by_cases hp : u₁ ∈ P_ind ∨ u₂ ∈ P_ind
      · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, ?_⟩))
        rcases hp with h | h
        · exact ⟨u₁, mem_filter.mpr ⟨h, hvu1⟩, by simp⟩
        · exact ⟨u₂, mem_filter.mpr ⟨h, hvu2⟩, by simp⟩
      · push Not at hp h1
        refine mem_union_right _ (mem_filter.mpr ⟨ht, ?_⟩)
        have ha : adj = true := by
          by_contra hna; simp [hna] at hu1C hu2C
          rcases hu1C with h | h; exact h1 (by tauto) (by tauto); exact hp.1 h
        refine ⟨ha, ?_⟩
        simp only [ha, ↓reduceIte, mem_insert, mem_singleton] at hu1C hu2C
        by_cases h1U : u₁ ∈ U
        · have h2nU : u₂ ∉ U := h1 h1U
          rcases hu2C with (h | h) | (rfl | rfl)
          · exact (h2nU h).elim
          · exact (hp.2 h).elim
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
        · rcases hu1C with (h | h) | (rfl | rfl)
          · exact (h1U h).elim
          · exact (hp.1 h).elim
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
  
  have hTUU_le : T_UU.card ≤ chooseF N_U.card 2 := by
    rw [chooseF_eq, ← card_powersetCard]
    have hinj : Set.InjOn (fun t : Finset α => t.erase v) ↑T_UU := fun t₁ h₁ t₂ h₂ heq => by
      change t₁.erase v = t₂.erase v at heq
      rw [← insert_erase ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp h₁).1).1).2,
        ← insert_erase ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp h₂).1).1).2, heq]
    rw [← card_image_of_injOn hinj]
    apply card_le_card
    intro e he
    obtain ⟨t, ht, rfl⟩ := mem_image.mp he
    obtain ⟨htc, hsub⟩ := mem_filter.mp ht
    obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp htc).1
    exact mem_powersetCard.mpr ⟨hsub, by rw [card_erase_of_mem hvt, hcl.card_eq]⟩
  
  have hTP_le : T_P.card ≤ P1.card + 2 * P2.card := by
    have hsub : T_P ⊆ P_v.biUnion fun q => (N_U ∩ G.neighborFinset q).image fun u => ({v, q, u} : Finset α) := by
      intro t ht
      obtain ⟨htc, q, hqPv, hqt⟩ := mem_filter.mp ht
      obtain ⟨htT, _⟩ := mem_filter.mp htc
      obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp htT
      have hqP := (mem_filter.mp hqPv).1
      have hvq := (mem_filter.mp hqPv).2
      have hc1 : ((t.erase v).erase q).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hvq.ne.symm, hqt⟩), card_erase_of_mem hvt, hcl.card_eq]
      obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
      have huer : u ∈ (t.erase v).erase q := hu_eq ▸ mem_singleton_self u
      have huq : u ≠ q := ne_of_mem_erase huer
      have huv : u ≠ v := ne_of_mem_erase (mem_of_mem_erase huer)
      have hut : u ∈ t := mem_of_mem_erase (mem_of_mem_erase huer)
      have hqu : G.Adj q u := hcl.isClique hqt hut huq.symm
      have hvu : G.Adj v u := hcl.isClique hvt hut huv.symm
      have huU : u ∈ U := hP_ind q hqP ((G.mem_neighborFinset ..).mpr hqu)
      refine mem_biUnion.mpr ⟨q, hqPv, mem_image.mpr ⟨u, mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvu, huU⟩,
        (G.mem_neighborFinset ..).mpr hqu⟩, ?_⟩⟩
      rw [← insert_erase hvt, ← insert_erase (mem_erase.mpr ⟨hvq.ne.symm, hqt⟩), hu_eq]
    calc T_P.card ≤ (P_v.biUnion fun q => (N_U ∩ G.neighborFinset q).image fun u => ({v, q, u} : Finset α)).card :=
          card_le_card hsub
      _ ≤ ∑ q ∈ P_v, ((N_U ∩ G.neighborFinset q).image fun u => ({v, q, u} : Finset α)).card := card_biUnion_le
      _ ≤ ∑ q ∈ P_v, (N_U ∩ G.neighborFinset q).card := sum_le_sum fun _ _ => card_image_le
      _ = P1.card + 2 * P2.card := by
        have hpart : P_v = P0 ∪ P1 ∪ P2 := by
          ext q; simp only [P0, P1, P2, mem_union, mem_filter]
          constructor
          · intro hq
            have hle := hP_ov q (mem_filter.mp hq).1 (mem_filter.mp hq).2
            have h3 : (N_U ∩ G.neighborFinset q).card = 0 ∨ (N_U ∩ G.neighborFinset q).card = 1 ∨
                (N_U ∩ G.neighborFinset q).card = 2 := by omega
            rcases h3 with h | h | h
            · exact Or.inl (Or.inl ⟨hq, h⟩)
            · exact Or.inl (Or.inr ⟨hq, h⟩)
            · exact Or.inr ⟨hq, h⟩
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        have hd01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun q h0 h1 => by
          have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
        have hd012 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_left.mpr fun q h01 h2 => by
          have := (mem_filter.mp h2).2
          rcases mem_union.mp h01 with h0 | h1
          · have := (mem_filter.mp h0).2; omega
          · have := (mem_filter.mp h1).2; omega
        rw [hpart, sum_union hd012, sum_union hd01]
        have s0 : ∑ q ∈ P0, (N_U ∩ G.neighborFinset q).card = 0 :=
          sum_eq_zero fun q hq => (mem_filter.mp hq).2
        have s1 : ∑ q ∈ P1, (N_U ∩ G.neighborFinset q).card = P1.card := by
          rw [sum_congr rfl fun q hq => (mem_filter.mp hq).2, sum_const, smul_eq_mul, mul_one]
        have s2 : ∑ q ∈ P2, (N_U ∩ G.neighborFinset q).card = 2 * P2.card := by
          rw [sum_congr rfl fun q hq => (mem_filter.mp hq).2, sum_const, smul_eq_mul, mul_comm]
        omega
  
  have hTadj_le : T_adj.card ≤ if tag = 1 then 2 else if tag = 3 then 1 else 0 := by
    by_cases hadj : adj = true
    · obtain ⟨hp1U, hp2U, _, _, hp12, hwU, hyU, hzU, hwy, hwz, hyz, hNp1, hNp2, hnwy, hwz_adj⟩ := hadj_hyp hadj
      by_cases hvw : v = w
      · have htag : tag = 1 := by simp [tag, hadj, hvw]
        rw [ite_eq_left htag]
        have hsub : T_adj ⊆ ({({v, p₁, p₂} : Finset α), {v, p₂, z}} : Finset (Finset α)) := by
          intro t ht
          obtain ⟨htc, _, hp12t⟩ := mem_filter.mp ht
          obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp htc).1
          rcases hp12t with hp1t | hp2t
          · have hp1v : p₁ ≠ v := fun e => hp1U (e ▸ hvU)
            have hc1 : ((t.erase v).erase p₁).card = 1 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hp1v, hp1t⟩), card_erase_of_mem hvt, hcl.card_eq]
            obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
            have huer : u ∈ (t.erase v).erase p₁ := hu_eq ▸ mem_singleton_self u
            have hup1 := ne_of_mem_erase huer; have huv := ne_of_mem_erase (mem_of_mem_erase huer)
            have hut := mem_of_mem_erase (mem_of_mem_erase huer)
            have hp1u : G.Adj p₁ u := hcl.isClique hp1t hut hup1.symm
            have hvu : G.Adj v u := hcl.isClique hvt hut huv.symm
            have hu_in : u ∈ ({p₂, w, y} : Finset α) := hNp1 ▸ (G.mem_neighborFinset ..).mpr hp1u
            simp only [mem_insert, mem_singleton] at hu_in
            have ht_eq : t = {v, p₁, u} := by
              rw [← insert_erase hvt, ← insert_erase (mem_erase.mpr ⟨hp1v, hp1t⟩), hu_eq]
            rcases hu_in with hu | hu | hu
            · subst u; rw [ht_eq]; simp
            · exact (huv (hu.trans hvw.symm)).elim
            · subst u; exact (hnwy (hvw ▸ hvu)).elim
          · have hp2v : p₂ ≠ v := fun e => hp2U (e ▸ hvU)
            have hc1 : ((t.erase v).erase p₂).card = 1 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hp2v, hp2t⟩), card_erase_of_mem hvt, hcl.card_eq]
            obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
            have huer : u ∈ (t.erase v).erase p₂ := hu_eq ▸ mem_singleton_self u
            have hup2 := ne_of_mem_erase huer; have huv := ne_of_mem_erase (mem_of_mem_erase huer)
            have hut := mem_of_mem_erase (mem_of_mem_erase huer)
            have hp2u : G.Adj p₂ u := hcl.isClique hp2t hut hup2.symm
            have hu_in : u ∈ ({p₁, w, z} : Finset α) := hNp2 ▸ (G.mem_neighborFinset ..).mpr hp2u
            simp only [mem_insert, mem_singleton] at hu_in
            have ht_eq : t = {v, p₂, u} := by
              rw [← insert_erase hvt, ← insert_erase (mem_erase.mpr ⟨hp2v, hp2t⟩), hu_eq]
            rcases hu_in with hu | hu | hu
            · subst u; rw [ht_eq]; simp only [mem_insert, mem_singleton]; left; ext x; simp; tauto
            · exact (huv (hu.trans hvw.symm)).elim
            · subst u; rw [ht_eq]; simp
        exact (card_le_card hsub).trans (card_le_two)
      · by_cases hvz : v = z
        · have htag : tag = 3 := by simp [tag, hadj, hvz, hwz.symm, hyz.symm]
          rw [ite_eq_right (by omega), ite_eq_left htag]
          have hsub : T_adj ⊆ {({v, p₂, w} : Finset α)} := by
            intro t ht
            obtain ⟨htc, _, hp12t⟩ := mem_filter.mp ht
            obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp htc).1
            rcases hp12t with hp1t | hp2t
            · have hv_in : v ∈ ({p₂, w, y} : Finset α) :=
                hNp1 ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hp1t hvt (fun e => hp1U (e ▸ hvU)))
              simp only [mem_insert, mem_singleton] at hv_in
              rcases hv_in with rfl | h | h
              · exact (hp2U hvU).elim
              · exact (hvw h).elim
              · exact (hyz (h.symm.trans hvz)).elim
            · have hp2v : p₂ ≠ v := fun e => hp2U (e ▸ hvU)
              have hc1 : ((t.erase v).erase p₂).card = 1 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hp2v, hp2t⟩), card_erase_of_mem hvt, hcl.card_eq]
              obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
              have huer : u ∈ (t.erase v).erase p₂ := hu_eq ▸ mem_singleton_self u
              have hup2 := ne_of_mem_erase huer; have huv := ne_of_mem_erase (mem_of_mem_erase huer)
              have hut := mem_of_mem_erase (mem_of_mem_erase huer)
              have hp2u : G.Adj p₂ u := hcl.isClique hp2t hut hup2.symm
              have hvu : G.Adj v u := hcl.isClique hvt hut huv.symm
              have hu_in : u ∈ ({p₁, w, z} : Finset α) := hNp2 ▸ (G.mem_neighborFinset ..).mpr hp2u
              simp only [mem_insert, mem_singleton] at hu_in
              have ht_eq : t = {v, p₂, u} := by
                rw [← insert_erase hvt, ← insert_erase (mem_erase.mpr ⟨hp2v, hp2t⟩), hu_eq]
              rcases hu_in with hu | hu | hu
              · subst u
                have hv_in : v ∈ ({p₂, w, y} : Finset α) :=
                  hNp1 ▸ (G.mem_neighborFinset ..).mpr hvu.symm
                simp only [mem_insert, mem_singleton] at hv_in
                rcases hv_in with rfl | h | h
                · exact (hp2U hvU).elim
                · exact (hvw h).elim
                · exact (hyz (h.symm.trans hvz)).elim
              · subst u; rw [ht_eq]; simp
              · exact (huv (hu.trans hvz.symm)).elim
          exact (card_le_card hsub).trans (by simp)
        · have hzero : T_adj = ∅ := by
            rw [filter_eq_empty_iff]; intro t htc ⟨_, hp12t⟩
            obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp htc).1
            rcases hp12t with hp1t | hp2t
            · have hv_in : v ∈ ({p₂, w, y} : Finset α) :=
                hNp1 ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hp1t hvt (fun e => hp1U (e ▸ hvU)))
              simp only [mem_insert, mem_singleton] at hv_in
              rcases hv_in with rfl | h | hvy
              · exact hp2U hvU
              · exact hvw h
              · 
                have hp1v : p₁ ≠ v := fun e => hp1U (e ▸ hvU)
                have hc1 : ((t.erase v).erase p₁).card = 1 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hp1v, hp1t⟩), card_erase_of_mem hvt, hcl.card_eq]
                obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
                have huer : u ∈ (t.erase v).erase p₁ := hu_eq ▸ mem_singleton_self u
                have hup1 := ne_of_mem_erase huer; have huv := ne_of_mem_erase (mem_of_mem_erase huer)
                have hut := mem_of_mem_erase (mem_of_mem_erase huer)
                have hu_in : u ∈ ({p₂, w, y} : Finset α) :=
                  hNp1 ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hp1t hut hup1.symm)
                have hvu : G.Adj v u := hcl.isClique hvt hut huv.symm
                simp only [mem_insert, mem_singleton] at hu_in
                rcases hu_in with rfl | rfl | rfl
                · have hv2 : v ∈ ({p₁, w, z} : Finset α) := hNp2 ▸ (G.mem_neighborFinset ..).mpr hvu.symm
                  simp only [mem_insert, mem_singleton] at hv2
                  rcases hv2 with rfl | h | h
                  · exact hp1U hvU
                  · exact hvw h
                  · exact hvz h
                · exact hnwy (hvy ▸ hvu).symm
                · exact huv hvy.symm
            · have hv_in : v ∈ ({p₁, w, z} : Finset α) :=
                hNp2 ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hp2t hvt (fun e => hp2U (e ▸ hvU)))
              simp only [mem_insert, mem_singleton] at hv_in
              rcases hv_in with rfl | h | h
              · exact hp1U hvU
              · exact hvw h
              · exact hvz h
          rw [hzero, card_empty]; exact Nat.zero_le _
    · have hzero : T_adj = ∅ := by rw [filter_eq_empty_iff]; intro t _ h; exact hadj h.1
      rw [hzero, card_empty]; exact Nat.zero_le _
  have hTcore_le : T_core.card ≤ T_UU.card + T_P.card + T_adj.card :=
    (card_le_card hTcore_sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  change T.card ≤ _
  omega


end Soundness
end WrittenOnTheWallII.GraphConjecture384b.OtherBridge
