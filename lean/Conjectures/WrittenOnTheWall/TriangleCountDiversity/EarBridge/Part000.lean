import Conjectures.WrittenOnTheWall.TriangleCountDiversity.OtherBridge
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.EarPinCap

namespace WrittenOnTheWallII.GraphConjecture384b.EarBridge
open SimpleGraph Finset UniformCert JointCert OtherBridge

 

 
structure EarSpec where
  h : ℕ
  many : Bool
  pivots : List ℕ
  q : ℕ
  low : Bool
  r : ℕ

 
structure EarCert where
   
  prices : List ℤ
   
  ranks : List Rank

 
def delayedF (n r k j : ℕ) (weak : Bool) : ℕ :=
  if j = 0 then covF n r k 0
  else if j = 1 then
    chooseF (n - 1) r - chooseF (n - 1 - k) r -
      (if weak && 2 ≤ r then chooseF (n - 2 - k) (r - 2) else 0)
  else chooseF (n - 1) r

 
def earSwapGain0 (n r k u : ℕ) : ℕ :=
  if u = 0 then 0
  else if u = 1 then (if r < 2 then 0 else (k - 1) * chooseF (n - 2 - k) (r - 2))
  else (if r = 0 then 0 else 2 * chooseF (n - 1 - k) (r - 1))

def EarSpec.bonus (s : EarSpec) : ℤ :=
  let m := s.h - 2
  let p := s.pivots.length
  let n := m - p
  let den := chooseF n s.r
  let e2 := if s.r < 2 then 0 else chooseF (n - 2) (s.r - 2)
  Int.ofNat (p * pickF n s.r + (if s.many then 2 else 1) * e2) - Int.ofNat (den * (s.h / 2))

def EarSpec.goal (s : EarSpec) : List ℤ :=
  [0, Int.ofNat (3 * s.pivots.length), if s.pivots.contains 2 then 2 else 0,
   2, if s.many then 1 else 0, 0, if s.q ≤ 2 then Int.ofNat s.q else 0]

def earFlowVal (ps : List ℤ) (aF j w ep extra exc c : ℤ) : ℤ :=
  ps.getD 0 0 * aF + ps.getD 1 0 * j + ps.getD 2 0 * w + ps.getD 3 0 * ep +
  ps.getD 4 0 * extra + ps.getD 5 0 * exc + ps.getD 6 0 * c

def earChargeSum (ps g : List ℤ) : ℤ :=
  (List.range 7).foldl (fun acc i => acc + ps.getD i 0 * g.getD i 0) 0

def checkEarOpt (ranks : List Rank) (low : Bool) (cap : ℕ) (isEp : Bool) (val : ℤ) : Bool :=
  ranks.all fun rk =>
    !(decide (rk.number ≤ cap) && (!low || rk.number != 2 || isEp)) ||
    decide (rk.bound ≤ val)

 
def checkEarDual (s : EarSpec) (cert : EarCert) : Bool :=
  let m := s.h - 2
  let p := s.pivots.length
  let n := m - p
  let has2 := s.pivots.contains 2
  let useExc := s.q == 0 && !s.low
  let p2 := cert.prices.getD 2 0
  let p4 := cert.prices.getD 4 0
  let p5 := cert.prices.getD 5 0
  let p6 := cert.prices.getD 6 0
  let okSigns :=
    decide (0 ≤ p2) &&
    decide (p4 ≤ 0) &&
    (if useExc then decide (0 ≤ p5) else p5 == 0) &&
    (if s.q ≤ 2 then decide (0 ≤ p6) else p6 == 0)
  let okUnsup :=
    natAll p fun j =>
    natAll (n - 1) fun k =>
      let d := k + j
      if k = 0 ∨ d < 4 ∨ d > m - 1 then true
      else
        let baseCap := min (chooseF d 2) (chooseF k 2 + 2 * j)
        natAll (if 0 < s.q then 2 else 1) fun u =>
          if k < u ∨ n - 3 < k - u then true
          else
            let cVal : ℤ := if u = 2 then 1 else 0
            if j = 0 then
              let val : ℕ := delayedF n s.r k 0 false + earSwapGain0 n s.r k u
              if u = 1 && useExc then
                let capNE := min baseCap (3 * (d - 1) / 2)
                let capEX := min baseCap (chooseF (d - 1) 2 + 1)
                let vNE := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 0 cVal
                let vEX := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 1 cVal
                checkEarOpt cert.ranks s.low capNE false vNE &&
                checkEarOpt cert.ranks s.low capEX false vEX
              else
                let cap := min baseCap (pinCap d u s.q s.low)
                let v := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 0 cVal
                checkEarOpt cert.ranks s.low cap false v
            else if j = 1 then
              let g1 := if u = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0
              let valS := delayedF n s.r k 1 false + g1
              let vS := Int.ofNat valS + earFlowVal cert.prices (-Int.ofNat u) 1 0 0 0 0 cVal
              let okS := checkEarOpt cert.ranks s.low baseCap false vS
              if has2 && k + 1 ≤ n - 1 then
                let capW := min baseCap (chooseF k 2 + 1)
                let valW := delayedF n s.r k 1 true + g1
                let vW := Int.ofNat valW + earFlowVal cert.prices (-Int.ofNat u) 1 1 0 0 0 cVal
                okS && checkEarOpt cert.ranks s.low capW false vW
              else okS
            else
              let val := delayedF n s.r k j false
              let v := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) (Int.ofNat j) 0 0 0 0 cVal
              checkEarOpt cert.ranks s.low baseCap false v
  let okSup :=
    natAll p fun j =>
    natAll (m - 1) fun a =>
      if a < 2 ∨ a < j ∨ a - j ≥ n then true
      else
        let k := a - j
        let bOpts : List ℕ := if s.many then [1, a] else [1]
        bOpts.all fun b =>
          let capSup := chooseF k 2 + 2 * j + b
          let valSup := if 0 < j ∨ 2 ≤ b then chooseF (n - 1) s.r else covF n s.r a 1
          let okEp :=
            if k = 0 then true
            else
              let capEp := if s.q = 3 then capSup else min capSup (chooseF (a - 1) 2 + s.q + b)
              let v0 := Int.ofNat valSup + earFlowVal cert.prices (Int.ofNat (k - 1)) (Int.ofNat j) 0 1 0 0 0
              let ok0 := checkEarOpt cert.ranks s.low capEp true v0
              if useExc && b = 1 && 3 ≤ a then
                let v1 := Int.ofNat valSup + earFlowVal cert.prices (Int.ofNat (k - 1)) (Int.ofNat j) 0 1 0 (-1) 0
                ok0 && checkEarOpt cert.ranks s.low (min capEp (a - 1)) true v1
              else ok0
          let okExtra :=
            if !s.many then true
            else natAll (if 0 < s.q then 2 else 1) fun u =>
              if k < u ∨ n - 3 < k - u then true
              else
                let gE := if u = 1 && j = 0 && b = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0
                let vE := Int.ofNat (valSup + gE) +
                  earFlowVal cert.prices (-Int.ofNat u) (Int.ofNat j) 0 0 1 0 (if u = 2 then 1 else 0)
                checkEarOpt cert.ranks s.low capSup false vE
          okEp && okExtra
  let okRanks := (cert.ranks.map Rank.number) == expectedRanks 2 n s.pivots
  let sumB := cert.ranks.foldl (fun acc rk => acc + rk.bound) (0 : ℤ)
  let pDotG := earChargeSum cert.prices s.goal
  okSigns && okRanks && okUnsup && okSup && decide (0 < s.bonus + sumB - pDotG)

 

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

 
def isExcFor (a v : α) : Prop :=
  G.Adj v a ∧ ((lowTri G).filter (G.Adj a)).card = 1 ∧ ∀ t ∈ coreTri G a, v ∈ t

 

theorem ear_q0_exc_endpoint (hE : EarCore G) {a b : α}
    (ha : a ∈ core G) (hb : b ∈ core G) (hab : G.Adj a b)
    (hq0 : coreNeighbors G a ∩ coreNeighbors G b = ∅)
    (hnot_low : ¬ (G.numTrianglesAtVertex a = 2 ∧ ((lowTri G).filter (G.Adj a)).card = 1))
    {S : Finset α} (hS : ∀ v ∈ S, v ∈ core G ∧ v ≠ a ∧ v ≠ b ∧ isExcFor G a v) :
    S.card ≤ if ((lowTri G).filter (G.Adj a)).card = 1 ∧
        G.numTrianglesAtVertex a + 1 ≤ (coreNeighbors G a).card then 1 else 0 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨v₀, hv₀S⟩ := hne
    obtain ⟨_, hv₀a, hv₀b, hv₀_adj, hba1, hall⟩ := hS v₀ hv₀S
    have hta := (earCore_counts_and_ears G hE ha).1
    have hta2 := hE.ge_two a ha
    have hta3 : 3 ≤ G.numTrianglesAtVertex a := by
      by_contra! hlt; exact hnot_low ⟨by omega, hba1⟩
    have hct2 : 2 ≤ (coreTri G a).card := by omega
    
    
    have hex_w : ∀ t ∈ coreTri G a, ∃ w ∈ (coreNeighbors G a) \ {b, v₀}, t = {a, v₀, w} := by
      intro t ht
      obtain ⟨ht_th, hsubc⟩ := mem_filter.mp ht
      obtain ⟨hcl, hat⟩ := (mem_trianglesThrough G).mp ht_th
      have hv₀t : v₀ ∈ t := hall t ht
      have hv₀er : v₀ ∈ t.erase a := mem_erase.mpr ⟨hv₀a, hv₀t⟩
      have hcard1 : ((t.erase a).erase v₀).card = 1 := by
        rw [card_erase_of_mem hv₀er, card_erase_of_mem hat, hcl.card_eq]
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp hcard1
      have hwm : w ∈ (t.erase a).erase v₀ := hw_eq.symm ▸ mem_singleton_self _
      have hwv₀ : w ≠ v₀ := ne_of_mem_erase hwm
      have hwa : w ≠ a := ne_of_mem_erase (mem_of_mem_erase hwm)
      have hwt : w ∈ t := mem_of_mem_erase (mem_of_mem_erase hwm)
      have haw : G.Adj a w := hcl.isClique hat hwt hwa.symm
      have hv₀w : G.Adj v₀ w := hcl.isClique hv₀t hwt hwv₀.symm
      have hwb : w ≠ b := by
        intro h
        subst w
        have hmem : v₀ ∈ coreNeighbors G a ∩ coreNeighbors G b :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨(hS v₀ hv₀S).1, hv₀_adj.symm⟩,
            mem_filter.mpr ⟨(hS v₀ hv₀S).1, hv₀w.symm⟩⟩
        rw [hq0] at hmem; exact notMem_empty _ hmem
      refine ⟨w, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hsubc hwt, haw⟩, by simp [hwb, hwv₀]⟩, ?_⟩
      rw [← insert_erase hat, ← insert_erase hv₀er, hw_eq]
    have hdeg_ge : G.numTrianglesAtVertex a + 1 ≤ (coreNeighbors G a).card := by
      let _ : Nonempty α := ⟨a⟩
      choose! f hf hfeq using hex_w
      have hinj : (coreTri G a).card ≤ ((coreNeighbors G a) \ {b, v₀}).card := by
        apply card_le_card_of_injOn f (fun t ht => hf t ht)
        intro t₁ ht₁ t₂ ht₂ heq
        rw [hfeq t₁ ht₁, hfeq t₂ ht₂, heq]
      have hsub2 : ({b, v₀} : Finset α) ⊆ coreNeighbors G a := by
        simp only [insert_subset_iff, singleton_subset_iff, coreNeighbors, mem_filter]
        exact ⟨⟨hb, hab⟩, ⟨(hS v₀ hv₀S).1, hv₀_adj.symm⟩⟩
      rw [card_sdiff_of_subset hsub2, card_pair hv₀b.symm] at hinj
      omega
    rw [ite_eq_left ⟨hba1, hdeg_ge⟩]
    
    
    obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := one_lt_card.mp (show 1 < (coreTri G a).card by omega)
    have hsub1 : S ⊆ {v₀} := by
      intro v hvS
      rw [mem_singleton]
      by_contra hvv₀
      obtain ⟨_, hva, _, _, _, hvall⟩ := hS v hvS
      have h1 : ({a, v₀, v} : Finset α) ⊆ t₁ := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨((mem_trianglesThrough G).mp (mem_filter.mp ht₁).1).2, hall t₁ ht₁, hvall t₁ ht₁⟩
      have h2 : ({a, v₀, v} : Finset α) ⊆ t₂ := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨((mem_trianglesThrough G).mp (mem_filter.mp ht₂).1).2, hall t₂ ht₂, hvall t₂ ht₂⟩
      have hcard3 : ({a, v₀, v} : Finset α).card = 3 := by
        rw [card_insert_of_notMem (by simp [hv₀a.symm, hva.symm]), card_pair (Ne.symm hvv₀)]
      have heq1 : ({a, v₀, v} : Finset α) = t₁ :=
        eq_of_subset_of_card_le h1 (by rw [hcard3, ((mem_trianglesThrough G).mp (mem_filter.mp ht₁).1).1.card_eq])
      have heq2 : ({a, v₀, v} : Finset α) = t₂ :=
        eq_of_subset_of_card_le h2 (by rw [hcard3, ((mem_trianglesThrough G).mp (mem_filter.mp ht₂).1).1.card_eq])
      exact ht12 (heq1.symm.trans heq2)
    exact (card_le_card hsub1).trans (by simp)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _

 
theorem ear_q0_not_exc_cap (hE : EarCore G) {e a b v : α}
    (heL : e ∈ lowTri G) (ha : a ∈ core G) (hb : b ∈ core G) (hv : v ∈ core G)
    (hva : v ≠ a) (hvb : v ≠ b)
    (hea : G.Adj e a) (heb : G.Adj e b) (hab : G.Adj a b)
    (heN : G.neighborFinset e = {a, b})
    (hva_adj : G.Adj v a) (hvb_nadj : ¬ G.Adj v b)
    (_hq0 : coreNeighbors G a ∩ coreNeighbors G b = ∅)
    (hnot_low : ¬ (G.numTrianglesAtVertex b = 2 ∧ ((lowTri G).filter (G.Adj b)).card = 1))
    (hnot_exc : ¬ isExcFor G a v)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    (coreTri G v).card ≤ 3 * ((coreNeighbors G v).card - 1) / 2 := by
  classical
  have he : e ∉ core G := ((mem_lowTri G).mp heL).1
  have extra_of_b2 (r : α) (her : G.Adj e r) (hb2 : 2 ≤ ((lowTri G).filter (G.Adj r)).card) :
      ∃ e' ∉ core G, e' ≠ e ∧ G.Adj r e' := by
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp (show 1 < ((lowTri G).filter (G.Adj r)).card by omega)
    by_cases h1 : e₁ = e
    · subst e₁
      obtain ⟨he₂L, hre₂⟩ := mem_filter.mp he₂
      exact ⟨e₂, ((mem_lowTri G).mp he₂L).1, hne.symm, hre₂⟩
    · obtain ⟨he₁L, hre₁⟩ := mem_filter.mp he₁
      exact ⟨e₁, ((mem_lowTri G).mp he₁L).1, h1, hre₁⟩
  have tri_to_pair (r : α) (t : Finset α) (ht : t ∈ coreTri G r) (hvt : v ∉ t) :
      ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj r u₁ ∧ G.Adj r u₂ ∧ G.Adj u₁ u₂ := by
    obtain ⟨ht_th, hsubc⟩ := mem_filter.mp ht
    obtain ⟨hcl, hrt⟩ := (mem_trianglesThrough G).mp ht_th
    have hcard2 : (t.erase r).card = 2 := by rw [card_erase_of_mem hrt, hcl.card_eq]
    obtain ⟨u₁, u₂, hne, her_eq⟩ := card_eq_two.mp hcard2
    have h1 : u₁ ∈ t.erase r := her_eq ▸ by simp
    have h2 : u₂ ∈ t.erase r := her_eq ▸ by simp
    exact ⟨u₁, u₂, mem_erase.mpr ⟨fun h => hvt (h ▸ mem_of_mem_erase h1), hsubc (mem_of_mem_erase h1)⟩,
      mem_erase.mpr ⟨fun h => hvt (h ▸ mem_of_mem_erase h2), hsubc (mem_of_mem_erase h2)⟩,
      hcl.isClique hrt (mem_of_mem_erase h1) (ne_of_mem_erase h1).symm,
      hcl.isClique hrt (mem_of_mem_erase h2) (ne_of_mem_erase h2).symm,
      hcl.isClique (mem_of_mem_erase h1) (mem_of_mem_erase h2) hne⟩
  have v_not_mem_tri_b {t : Finset α} (ht : t ∈ coreTri G b) : v ∉ t := fun hvt => by
    obtain ⟨hcl, hbt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp ht).1
    exact hvb_nadj (hcl.isClique hvt hbt hvb)
  have hba_pos : 1 ≤ ((lowTri G).filter (G.Adj a)).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, hea.symm⟩⟩
  have hbb_pos : 1 ≤ ((lowTri G).filter (G.Adj b)).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, heb.symm⟩⟩
  have hta := (earCore_counts_and_ears G hE ha).1
  have htb := (earCore_counts_and_ears G hE hb).1
  have hta2 := hE.ge_two a ha
  have htb2 := hE.ge_two b hb
  have ha_surv : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj a e') ∨
      ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj a u₁ ∧ G.Adj a u₂ ∧ G.Adj u₁ u₂ := by
    by_cases hba2 : 2 ≤ ((lowTri G).filter (G.Adj a)).card
    · exact Or.inl (extra_of_b2 a hea hba2)
    · have hba1 : ((lowTri G).filter (G.Adj a)).card = 1 := by omega
      have hnot_all : ¬ ∀ t ∈ coreTri G a, v ∈ t := fun h => hnot_exc ⟨hva_adj, hba1, h⟩
      push Not at hnot_all
      obtain ⟨t, ht, hvt⟩ := hnot_all
      exact Or.inr (tri_to_pair a t ht hvt)
  have hb_surv : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj b e') ∨
      ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj b u₁ ∧ G.Adj b u₂ ∧ G.Adj u₁ u₂ := by
    by_cases hbb2 : 2 ≤ ((lowTri G).filter (G.Adj b)).card
    · exact Or.inl (extra_of_b2 b heb hbb2)
    · obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (coreTri G b).card by omega)
      exact Or.inr (tri_to_pair b t ht (v_not_mem_tri_b ht))
  have hb_two : 2 ≤ ((lowTri G).filter (G.Adj b)).card ∨ 2 ≤ (coreTri G b).card := by
    by_contra! hlt
    exact hnot_low ⟨by omega, by omega⟩
  refine ear_shortest_even_cycle_cap G he ha hb hv hva hvb hea heb hab heN hvb_nadj hnopiv hno ?_ ?_
  · intro _
    rcases hb_two with hbb2 | hct2
    · exact Or.inl (extra_of_b2 b heb hbb2)
    · right; right
      rw [filter_true_of_mem (fun _ ht => v_not_mem_tri_b ht)]
      exact hct2
  · intro _
    exact ⟨ha_surv, hb_surv, fun h => absurd hva_adj h⟩

omit [Fintype α] [DecidableRel G.Adj] in
 
theorem card_powersetCard_one_hit_with_mem {A B : Finset α} {r : ℕ} {x : α}
    (hBA : B ⊆ A) (hxA : x ∈ A) (hxB : x ∉ B) :
    ((A.powersetCard r).filter fun D => (B ∩ D).card = 1 ∧ x ∈ D).card =
      if r < 2 then 0 else B.card * ((A \ B).erase x).card.choose (r - 2) := by
  by_cases hr : r < 2
  · rw [ite_eq_left hr]
    apply card_eq_zero.mpr; rw [filter_eq_empty_iff]; intro D hD ⟨h1, hxD⟩
    obtain ⟨hDA, hDr⟩ := mem_powersetCard.mp hD
    obtain ⟨w, hw⟩ := card_eq_one.mp h1
    have hwm : w ∈ B ∩ D := hw ▸ mem_singleton_self w
    have hwx : w ≠ x := fun h => hxB (h ▸ (mem_inter.mp hwm).1)
    have h2 : 2 ≤ D.card := one_lt_card.mpr ⟨w, (mem_inter.mp hwm).2, x, hxD, hwx⟩
    omega
  · rw [ite_eq_right hr]
    let f : α × Finset α → Finset α := fun p => insert p.1 (insert x p.2)
    have hcard_prod : (B ×ˢ ((A \ B).erase x).powersetCard (r - 2)).card =
        B.card * ((A \ B).erase x).card.choose (r - 2) := by
      rw [card_product, card_powersetCard]
    rw [← hcard_prod]
    symm
    apply Finset.card_bij (fun p _ => f p)
    · intro ⟨w, E⟩ hp
      obtain ⟨hwB, hEp⟩ := mem_product.mp hp
      obtain ⟨hEsub, hEcard⟩ := mem_powersetCard.mp hEp
      have hwx : w ≠ x := fun h => hxB (h ▸ hwB)
      have hxE : x ∉ E := fun h => (mem_erase.mp (hEsub h)).1 rfl
      have hwE : w ∉ E := fun h => (mem_sdiff.mp (mem_of_mem_erase (hEsub h))).2 hwB
      have hsubA : insert w (insert x E) ⊆ A := by
        intro z hz; simp only [mem_insert] at hz
        rcases hz with rfl | rfl | hzE
        · exact hBA hwB
        · exact hxA
        · exact (mem_sdiff.mp (mem_of_mem_erase (hEsub hzE))).1
      have hcardD : (insert w (insert x E)).card = r := by
        rw [card_insert_of_notMem (by simp [hwx, hwE]), card_insert_of_notMem hxE, hEcard]; omega
      have hinter : B ∩ insert w (insert x E) = {w} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hzB, rfl | rfl | hzE⟩
          · rfl
          · exact (hxB hzB).elim
          · exact ((mem_sdiff.mp (mem_of_mem_erase (hEsub hzE))).2 hzB).elim
        · rintro rfl; exact ⟨hwB, Or.inl rfl⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsubA, hcardD⟩, by rw [hinter, card_singleton],
        by simp [f]⟩
    · intro ⟨w₁, E₁⟩ hp₁ ⟨w₂, E₂⟩ hp₂ heq
      obtain ⟨hw₁B, hE₁p⟩ := mem_product.mp hp₁
      obtain ⟨hw₂B, hE₂p⟩ := mem_product.mp hp₂
      have hE₁sub := (mem_powersetCard.mp hE₁p).1
      have hE₂sub := (mem_powersetCard.mp hE₂p).1
      have hw12 : w₁ = w₂ := by
        change insert w₁ (insert x E₁) = insert w₂ (insert x E₂) at heq
        have h1 : w₁ ∈ insert w₂ (insert x E₂) := heq ▸ by simp
        simp only [mem_insert] at h1
        rcases h1 with rfl | rfl | h1E
        · rfl
        · exact (hxB hw₁B).elim
        · exact ((mem_sdiff.mp (mem_of_mem_erase (hE₂sub h1E))).2 hw₁B).elim
      subst hw12
      have hE12 : E₁ = E₂ := by
        ext z
        have hz_iff : z ∈ insert w₁ (insert x E₁) ↔ z ∈ insert w₁ (insert x E₂) := by
          change z ∈ f (w₁, E₁) ↔ z ∈ f (w₁, E₂); rw [heq]
        simp only [mem_insert] at hz_iff
        constructor
        · intro hz1
          have hzw : z ≠ w₁ := fun h => (mem_sdiff.mp (mem_of_mem_erase (hE₁sub hz1))).2 (h ▸ hw₁B)
          have hzx : z ≠ x := (mem_erase.mp (hE₁sub hz1)).1
          exact ((hz_iff.mp (Or.inr (Or.inr hz1))).resolve_left hzw).resolve_left hzx
        · intro hz2
          have hzw : z ≠ w₁ := fun h => (mem_sdiff.mp (mem_of_mem_erase (hE₂sub hz2))).2 (h ▸ hw₁B)
          have hzx : z ≠ x := (mem_erase.mp (hE₂sub hz2)).1
          exact ((hz_iff.mpr (Or.inr (Or.inr hz2))).resolve_left hzw).resolve_left hzx
      exact Prod.ext rfl hE12
    · intro D hD
      obtain ⟨hDp, h1, hxD⟩ := mem_filter.mp hD
      obtain ⟨hDA, hDr⟩ := mem_powersetCard.mp hDp
      obtain ⟨w, hw⟩ := card_eq_one.mp h1
      have hwm : w ∈ B ∩ D := hw ▸ mem_singleton_self w
      have hwB : w ∈ B := (mem_inter.mp hwm).1
      have hwD : w ∈ D := (mem_inter.mp hwm).2
      have hwx : w ≠ x := fun h => hxB (h ▸ hwB)
      let E := (D.erase w).erase x
      refine ⟨(w, E), mem_product.mpr ⟨hwB, mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩
      · intro z hzE
        have hzx : z ≠ x := ne_of_mem_erase hzE
        have hzw : z ≠ w := ne_of_mem_erase (mem_of_mem_erase hzE)
        have hzD : z ∈ D := mem_of_mem_erase (mem_of_mem_erase hzE)
        have hzB : z ∉ B := fun hzB => hzw (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hzB, hzD⟩))
        exact mem_erase.mpr ⟨hzx, mem_sdiff.mpr ⟨hDA hzD, hzB⟩⟩
      · have hxDw : x ∈ D.erase w := mem_erase.mpr ⟨hwx.symm, hxD⟩
        rw [card_erase_of_mem hxDw, card_erase_of_mem hwD, hDr]; omega
      · dsimp only [f, E]
        have hxDw : x ∈ D.erase w := mem_erase.mpr ⟨hwx.symm, hxD⟩
        rw [insert_erase hxDw, insert_erase hwD]

omit [Fintype α] [DecidableRel G.Adj] in
 
theorem card_powersetCard_inter_eq_singleton {A B : Finset α} {r : ℕ} {w : α}
    (hBA : B ⊆ A) (hwB : w ∈ B) :
    ((A.powersetCard r).filter fun D => B ∩ D = {w}).card =
      if r = 0 then 0 else (A \ B).card.choose (r - 1) := by
  by_cases hr : r = 0
  · subst hr; rw [ite_eq_left rfl]
    apply card_eq_zero.mpr; rw [filter_eq_empty_iff]; intro D hD h1
    have hD0 : D = ∅ := card_eq_zero.mp (mem_powersetCard.mp hD).2
    subst hD0; simp at h1
  · rw [ite_eq_right hr, ← card_powersetCard]
    symm
    apply Finset.card_bij (fun E _ => insert w E)
    · intro E hE
      obtain ⟨hEsub, hEcard⟩ := mem_powersetCard.mp hE
      have hwE : w ∉ E := fun h => (mem_sdiff.mp (hEsub h)).2 hwB
      have hsubA : insert w E ⊆ A := insert_subset (hBA hwB) (hEsub.trans sdiff_subset)
      have hinter : B ∩ insert w E = {w} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hzB, h⟩ => h.elim id (fun hzE => ((mem_sdiff.mp (hEsub hzE)).2 hzB).elim),
          fun h => by subst h; exact ⟨hwB, Or.inl rfl⟩⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsubA, by rw [card_insert_of_notMem hwE, hEcard]; omega⟩,
        hinter⟩
    · intro E₁ hE₁ E₂ hE₂ heq
      have hw1 : w ∉ E₁ := fun h => (mem_sdiff.mp ((mem_powersetCard.mp hE₁).1 h)).2 hwB
      have hw2 : w ∉ E₂ := fun h => (mem_sdiff.mp ((mem_powersetCard.mp hE₂).1 h)).2 hwB
      have := congrArg (fun S => S.erase w) heq
      simpa [erase_insert hw1, erase_insert hw2] using this
    · intro D hD
      obtain ⟨hDp, hinter⟩ := mem_filter.mp hD
      obtain ⟨hDA, hDr⟩ := mem_powersetCard.mp hDp
      have hwD : w ∈ D := (mem_inter.mp (hinter ▸ mem_singleton_self w)).2
      refine ⟨D.erase w, mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hwD, hDr]⟩,
        insert_erase hwD⟩
      intro z hz
      have hzw := ne_of_mem_erase hz; have hzD := mem_of_mem_erase hz
      exact mem_sdiff.mpr ⟨hDA hzD, fun hzB => hzw (mem_singleton.mp (hinter ▸ mem_inter.mpr ⟨hzB, hzD⟩))⟩

omit [Fintype α] [DecidableRel G.Adj] in
 
theorem card_powersetCard_pair_mem {A : Finset α} {r : ℕ} {x y : α}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x ≠ y) :
    ((A.powersetCard r).filter fun D => x ∈ D ∧ y ∈ D).card =
      if r < 2 then 0 else (A.card - 2).choose (r - 2) := by
  by_cases hr : r < 2
  · rw [ite_eq_left hr]
    apply card_eq_zero.mpr; rw [filter_eq_empty_iff]; intro D hD ⟨hxD, hyD⟩
    have hDr := (mem_powersetCard.mp hD).2
    have h2 : 2 ≤ D.card := one_lt_card.mpr ⟨x, hxD, y, hyD, hxy⟩
    omega
  · rw [ite_eq_right hr]
    have hcard : ((A.erase x).erase y).card = A.card - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyA⟩), card_erase_of_mem hxA]; omega
    rw [← hcard, ← card_powersetCard]
    symm
    apply Finset.card_bij (fun E _ => insert x (insert y E))
    · intro E hE
      obtain ⟨hEsub, hEcard⟩ := mem_powersetCard.mp hE
      have hyE : y ∉ E := fun h => (mem_erase.mp (hEsub h)).1 rfl
      have hxE : x ∉ E := fun h => (mem_erase.mp (mem_of_mem_erase (hEsub h))).1 rfl
      have hsubA : insert x (insert y E) ⊆ A :=
        insert_subset hxA (insert_subset hyA (hEsub.trans ((erase_subset ..).trans (erase_subset ..))))
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsubA, by
        rw [card_insert_of_notMem (by simp [hxy, hxE]), card_insert_of_notMem hyE, hEcard]; omega⟩,
        by simp, by simp⟩
    · intro E₁ hE₁ E₂ hE₂ heq
      have hy1 : y ∉ E₁ := fun h => (mem_erase.mp ((mem_powersetCard.mp hE₁).1 h)).1 rfl
      have hx1 : x ∉ E₁ := fun h => (mem_erase.mp (mem_of_mem_erase ((mem_powersetCard.mp hE₁).1 h))).1 rfl
      have hy2 : y ∉ E₂ := fun h => (mem_erase.mp ((mem_powersetCard.mp hE₂).1 h)).1 rfl
      have hx2 : x ∉ E₂ := fun h => (mem_erase.mp (mem_of_mem_erase ((mem_powersetCard.mp hE₂).1 h))).1 rfl
      have h1 := congrArg (fun S => (S.erase x).erase y) heq
      simpa [erase_insert (by simp [hxy, hx1] : x ∉ insert y E₁),
             erase_insert (by simp [hxy, hx2] : x ∉ insert y E₂),
             erase_insert hy1, erase_insert hy2] using h1
    · intro D hD
      obtain ⟨hDp, hxD, hyD⟩ := mem_filter.mp hD
      obtain ⟨hDA, hDr⟩ := mem_powersetCard.mp hDp
      have hyDx : y ∈ D.erase x := mem_erase.mpr ⟨hxy.symm, hyD⟩
      refine ⟨(D.erase x).erase y, mem_powersetCard.mpr ⟨?_, by
        rw [card_erase_of_mem hyDx, card_erase_of_mem hxD, hDr]; omega⟩,
        by rw [insert_erase hyDx, insert_erase hxD]⟩
      intro z hz
      exact mem_erase.mpr ⟨ne_of_mem_erase hz,
        mem_erase.mpr ⟨ne_of_mem_erase (mem_of_mem_erase hz),
          hDA (mem_of_mem_erase (mem_of_mem_erase hz))⟩⟩

omit [Fintype α] [DecidableRel G.Adj] in
theorem split_EarBridge_card_powersetCard_disj {A B : Finset α} {r : ℕ} (hBA : B ⊆ A) :
    ((A.powersetCard r).filter fun D => B ∩ D = ∅).card = (A \ B).card.choose r := by
  have h := card_powersetCard_inter_subset hBA (empty_subset A) (disjoint_empty_right B) r
  simp only [card_empty, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, empty_subset, and_true,
    Finset.disjoint_iff_inter_eq_empty] at h
  rwa [card_sdiff_of_subset hBA]

omit [Fintype α] [DecidableRel G.Adj] in
theorem split_EarBridge_card_powersetCard_one {A B : Finset α} {r : ℕ} (hBA : B ⊆ A) :
    ((A.powersetCard r).filter fun D => (B ∩ D).card = 1).card =
      if r = 0 then 0 else B.card * (A \ B).card.choose (r - 1) := by
  have h := card_powersetCard_one_hit hBA (empty_subset A) (empty_subset A)
    (disjoint_empty_right B) (disjoint_empty_right B) (disjoint_empty_right ∅) r
  simp only [card_empty, zero_add, Nat.sub_zero, empty_subset, disjoint_empty_left, and_true] at h
  rw [card_sdiff_of_subset hBA]
  by_cases hr0 : r = 0
  · subst hr0; simp at h ⊢
  · rw [ite_eq_right hr0]; rwa [ite_eq_right (by omega : ¬ r < 1)] at h

 

theorem split_EarBridge_choose_two_step_le {N m r : ℕ} (hm : m + 2 ≤ N) (hr : 2 ≤ r) :
    m.choose r + (m - 1).choose (r - 2) ≤ N.choose r := by
  have h1 : (m + 2).choose r ≤ N.choose r := Nat.choose_le_choose r hm
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
  have e1 : (m + 2).choose (t + 2) = (m + 1).choose (t + 1) + (m + 1).choose (t + 2) :=
    Nat.choose_succ_succ _ _
  have e2 : (m + 1).choose (t + 2) = m.choose (t + 1) + m.choose (t + 2) := Nat.choose_succ_succ _ _
  have e3 : (m + 1).choose (t + 1) = m.choose t + m.choose (t + 1) := Nat.choose_succ_succ _ _
  have h4 : (m - 1).choose t ≤ m.choose t := Nat.choose_le_choose t (Nat.sub_le m 1)
  rw [Nat.add_sub_cancel]
  omega


end Helpers
end WrittenOnTheWallII.GraphConjecture384b.EarBridge
