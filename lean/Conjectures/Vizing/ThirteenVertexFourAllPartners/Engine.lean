import Conjectures.Vizing.ThirteenVertexFourAllPartners.FastFilters
import Conjectures.Vizing.ThirteenVertexFourAllPartners.SpecialAll

section

open Finset
open scoped Classical

namespace Vizing13

/-! # Fast zero-Array row expansion on GDeck (M13) -/

private def writeEdgeF (D : GDeck) (r c value : ℕ) : GDeck :=
  { width := D.width
    cells :=
      let m1 := ones D.width
      m13set (m13map (fun x => if x = 0 then 0 else fsL x m1) D.cells) r c value }

private def forkEdgeF (D : GDeck) (r c : ℕ) : GDeck :=
  gdJoin (writeEdgeF D r c 0) (writeEdgeF D r c (ones D.width))

private def expandPrefixF (r : ℕ) (D : GDeck) : ℕ → GDeck
  | 0 => D
  | n + 1 => forkEdgeF (expandPrefixF r D n) r (r + 1 + n)

def expandRowF (r : ℕ) (D : GDeck) : GDeck :=
  expandPrefixF r D (11 - r)

private theorem writeEdgeF_width (D : GDeck) (r c v : ℕ) :
    (writeEdgeF D r c v).width = D.width := by
  unfold writeEdgeF; dsimp only

private theorem writeEdgeF_get (D : GDeck) {r c : ℕ} (hr : r < 12) (hc : c < 12) (v : ℕ)
    {i j : ℕ} (hi : i < 12) (hj : j < 12) :
    m13get (writeEdgeF D r c v).cells i j =
      if i = r ∧ j = c then v
      else if m13get D.cells i j = 0 then 0 else fsL (m13get D.cells i j) (ones D.width) := by
  unfold writeEdgeF; dsimp only
  rw [m13get_set _ (by omega) (by omega) (by omega) (by omega), m13get_map]

private theorem forkEdgeF_width (D : GDeck) (r c : ℕ) :
    (forkEdgeF D r c).width = D.width + D.width := by
  unfold forkEdgeF
  rw [gdJoin_width, writeEdgeF_width, writeEdgeF_width]

private theorem forkEdgeF_left (D : GDeck) {h : ℕ} (hh : h < D.width) {r c : ℕ} (hr : r < 12) (hc : c < 12)
    {i j : ℕ} (hi : i < 12) (hj : j < 12) :
    (m13get (forkEdgeF D r c).cells i j).testBit h =
      if i = r ∧ j = c then false else (m13get D.cells i j).testBit h := by
  have hh0 : h < (writeEdgeF D r c 0).width := by rw [writeEdgeF_width]; exact hh
  unfold forkEdgeF
  rw [gdJoin_left (writeEdgeF D r c 0) (writeEdgeF D r c (ones D.width)) hh0]
  rw [writeEdgeF_get D hr hc 0 hi hj]
  by_cases hij : i = r ∧ j = c
  · simp [hij]
  · simp only [hij, ite_false]
    by_cases hz : m13get D.cells i j = 0
    · rw [ite_eq_left hz, hz]
    · rw [ite_eq_right hz]; simp [ones_bit.mpr hh]

private theorem forkEdgeF_right (D : GDeck) {h : ℕ} (hh : h < D.width) {r c : ℕ} (hr : r < 12) (hc : c < 12)
    {i j : ℕ} (hi : i < 12) (hj : j < 12) :
    (m13get (forkEdgeF D r c).cells i j).testBit (D.width + h) =
      if i = r ∧ j = c then true else (m13get D.cells i j).testBit h := by
  have h2 : h < (writeEdgeF D r c (ones D.width)).width := by rw [writeEdgeF_width]; exact hh
  have hjoin := gdJoin_right (writeEdgeF D r c 0) (writeEdgeF D r c (ones D.width)) h2 i j
  rw [writeEdgeF_width] at hjoin
  unfold forkEdgeF
  rw [hjoin, writeEdgeF_get D hr hc (ones D.width) hi hj]
  by_cases hij : i = r ∧ j = c
  · simp [hij, ones_bit.mpr hh]
  · simp only [hij, ite_false]
    by_cases hz : m13get D.cells i j = 0
    · rw [ite_eq_left hz, hz]
    · rw [ite_eq_right hz]; simp [ones_bit.mpr hh]

private theorem expandPrefixF_width (r : ℕ) (D : GDeck) (n : ℕ) :
    (expandPrefixF r D n).width = D.width * 2 ^ n := by
  induction n with
  | zero => simp [expandPrefixF]
  | succ n ih => rw [expandPrefixF, forkEdgeF_width, ih, pow_succ, Nat.mul_two, Nat.mul_add]

private theorem can_extendF (G : SimpleGraph V) (r : ℕ) (D : GDeck) {h : ℕ}
    (hh : h < D.width) (hc : CarriesG G r D.cells h) (n : ℕ) (hn : r + n ≤ 11) :
    ∃ k < 2 ^ n, ∀ i j : V, i < j → j.val < 12 →
      (i.val < r ∨ (i.val = r ∧ j.val < r + 1 + n)) →
      ((m13get (expandPrefixF r D n).cells i.val j.val).testBit (k * D.width + h) = true ↔ Cvr G i j) := by
  induction n with
  | zero =>
    refine ⟨0, Nat.zero_lt_one, fun i j hij hj hor => ?_⟩
    simp only [Nat.zero_mul, Nat.zero_add, expandPrefixF]
    rcases hor with hi | ⟨hir, hjlt⟩
    · exact hc i j hij hi hj
    · exfalso; have : i.val < j.val := hij; omega
  | succ n ih =>
    obtain ⟨k, hk, hprev⟩ := ih (by omega)
    let w := (expandPrefixF r D n).width
    have hw : w = D.width * 2 ^ n := expandPrefixF_width r D n
    have hpos : k * D.width + h < w := by
      rw [hw]
      calc k * D.width + h < k * D.width + D.width := Nat.add_lt_add_left hh _
        _ = (k + 1) * D.width := by rw [Nat.succ_mul]
        _ ≤ 2 ^ n * D.width := Nat.mul_le_mul_right D.width hk
        _ = D.width * 2 ^ n := Nat.mul_comm _ _
    have hr12 : r < 12 := by omega
    have hc12 : r + 1 + n < 12 := by omega
    let vr : V := ⟨r, by omega⟩
    let vc : V := ⟨r + 1 + n, by omega⟩
    by_cases hcv : Cvr G vr vc
    · refine ⟨2 ^ n + k, by rw [pow_succ, Nat.mul_two]; omega, fun i j hij hj hor => ?_⟩
      have hi12 : i.val < 12 := (show i.val < j.val from hij).trans hj
      have hidx : (2 ^ n + k) * D.width + h = w + (k * D.width + h) := by
        rw [hw, Nat.add_mul, Nat.mul_comm (2 ^ n) D.width, Nat.add_assoc]
      rw [expandPrefixF, hidx, forkEdgeF_right _ hpos hr12 hc12 hi12 hj]
      by_cases hrc : i.val = r ∧ j.val = r + 1 + n
      · rw [ite_eq_left hrc]
        have hi_eq : i = vr := Fin.ext hrc.1
        have hj_eq : j = vc := Fin.ext hrc.2
        subst hi_eq; subst hj_eq
        simp [hcv]
      · rw [ite_eq_right hrc]
        apply hprev i j hij hj
        rcases hor with hi | ⟨hir, hjlt⟩
        · exact Or.inl hi
        · right; exact ⟨hir, by omega⟩
    · refine ⟨k, hk.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)), fun i j hij hj hor => ?_⟩
      have hi12 : i.val < 12 := (show i.val < j.val from hij).trans hj
      rw [expandPrefixF, forkEdgeF_left _ hpos hr12 hc12 hi12 hj]
      by_cases hrc : i.val = r ∧ j.val = r + 1 + n
      · rw [ite_eq_left hrc]
        have hi_eq : i = vr := Fin.ext hrc.1
        have hj_eq : j = vc := Fin.ext hrc.2
        subst hi_eq; subst hj_eq
        simp [hcv]
      · rw [ite_eq_right hrc]
        apply hprev i j hij hj
        rcases hor with hi | ⟨hir, hjlt⟩
        · exact Or.inl hi
        · right; exact ⟨hir, by omega⟩

theorem expandRowF_present {G : SimpleGraph V} {r : ℕ} {D : GDeck}
    (hr : r < 11) (hp : PresentG G r D) :
    PresentG G (r + 1) (expandRowF r D) := by
  obtain ⟨h, hh, hc⟩ := hp
  obtain ⟨k, hk, hext⟩ := can_extendF G r D hh hc (11 - r) (by omega)
  refine ⟨k * D.width + h, ?_, fun i j hij hi hj => ?_⟩
  · rw [expandRowF, expandPrefixF_width]
    calc k * D.width + h < k * D.width + D.width := Nat.add_lt_add_left hh _
      _ = (k + 1) * D.width := by rw [Nat.succ_mul]
      _ ≤ 2 ^ (11 - r) * D.width := Nat.mul_le_mul_right D.width hk
      _ = D.width * 2 ^ (11 - r) := Nat.mul_comm _ _
  · exact hext i j hij hj (by omega)

def quickFront (m a : ℕ) (D : CDeck) : CDeck × Bool :=
  if D.width = 0 then (CDeck.empty, true)
  else
    let full := ones D.width
    let act := fsL (fastDegA full m a D.cells)
      (fsL (noPairCoverA full m D.cells)
        (fsL (noTriFrontM8 full m a D.cells) (fastRootSmart full m a D.cells)))
    narrowCols full D.width act D.cells

theorem quickFront_present {G : SimpleGraph V} {m a : ℕ} {D : CDeck}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hn : Normal G m) (ha : KnownA G m a)
    (hp : PresentCols G m D) (hv : (quickFront m a D).2 = true) :
    PresentCols G m (quickFront m a D).1 := by
  obtain ⟨h, hh, hc⟩ := hp
  have hne : D.width ≠ 0 := by omega
  unfold quickFront at hv ⊢
  rw [ite_eq_right hne] at hv ⊢
  dsimp only at hv ⊢
  have hf : (ones D.width).testBit h = true := ones_bit.mpr hh
  have hact : (fsL (fastDegA (ones D.width) m a D.cells)
      (fsL (noPairCoverA (ones D.width) m D.cells)
        (fsL (noTriFrontM8 (ones D.width) m a D.cells) (fastRootSmart (ones D.width) m a D.cells)))).testBit h = true :=
    natLand_bit.mpr ⟨fastDegA_bit hf hhi hn ha hc,
      natLand_bit.mpr ⟨noPairCoverA_bit hf hhi hg hn hc,
        natLand_bit.mpr ⟨noTriFrontM8_bit hf hhi hg.1 hn ha hc,
          fastRootSmart_bit hf hlo hhi hg hn ha hc⟩⟩⟩
  exact narrowCols_presentCols hact hc hv

def midScreen (m a : ℕ) (auts : List (List ℕ)) (D : CDeck) : GDeck × Bool :=
  if D.width = 0 then (GDeck.empty, true)
  else
    let full := ones D.width
    let GD := colsToGraphDeck m a D
    let U := highM13 m m full GD.cells
    let act1 := fsL (autAsortBPass full m auts D.cells)
      (fsL (noPackF full (m13get U))
        (fastBTransposePass full m m (m13get GD.cells)))
    let (GD1, ok1) := narrowGraph full GD.width act1 GD.cells
    if !ok1 || GD1.width == 0 then (GD1, ok1)
    else
      let full1 := ones GD1.width
      let L1 := lowM13 m m full1 GD1.cells
      let U1 := highM13 m m full1 GD1.cells
      let act2 := edgeTestFast full1 (m13get L1) (m13get U1)
      let (GD2, ok2) := narrowGraph full1 GD1.width act2 GD1.cells
      if !ok2 || GD2.width == 0 then (GD2, ok1 && ok2)
      else
        let full2 := ones GD2.width
        let L2 := lowM13 m m full2 GD2.cells
        let U2 := highM13 m m full2 GD2.cells
        let F2 := refineHighM13 full2 m m (m13get L2) (m13get U2)
        let act3 := fsL (noPackF full2 (m13get F2)) (edgeTestFast full2 (m13get L2) (m13get F2))
        let (GD3, ok3) := narrowGraph full2 GD2.width act3 GD2.cells
        (GD3, ok1 && ok2 && ok3)

theorem midScreen_present {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {D : CDeck}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hn : Normal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (hp : PresentCols G m D) (hv : (midScreen m a auts D).2 = true) :
    PresentG G m (midScreen m a auts D).1 := by
  obtain ⟨h, hh, hc⟩ := hp
  have hne : D.width ≠ 0 := by omega
  unfold midScreen at hv ⊢
  rw [ite_eq_right hne] at hv ⊢
  dsimp only at hv ⊢
  set full := ones D.width
  set GD := colsToGraphDeck m a D
  have hGDw : GD.width = D.width := by unfold GD colsToGraphDeck; rw [ite_eq_right hne]
  have hf : full.testBit h = true := ones_bit.mpr hh
  have hGDc : CarriesG G m GD.cells h := by
    intro i j hij hi hj
    have hget : m13get GD.cells i.val j.val =
        if j.val < m then (if aCell a i.val j.val then ones D.width else 0)
        else m8get D.cells i.val (j.val - m) := by
      unfold GD colsToGraphDeck
      rw [ite_eq_right hne]; dsimp only
      rw [m13get_ofFn _ i.isLt j.isLt]
      have h1 : i.val < j.val ∧ j.val < 12 := ⟨hij, hj⟩
      rw [ite_eq_left h1]
      by_cases hjm : j.val < m
      · rw [ite_eq_left hjm, ite_eq_left hjm]
      · rw [ite_eq_right hjm, ite_eq_right hjm, ite_eq_left hi]
    rw [hget]
    by_cases hjm : j.val < m
    · rw [ite_eq_left hjm]
      cases hcell : aCell a i.val j.val
      · simp only [Bool.false_eq_true, ite_false, Nat.zero_testBit, false_iff]
        intro hcv
        have ht := (ha.aCell_iff hi hjm).mpr hcv
        rw [hcell] at ht; exact Bool.false_ne_true ht
      · simp only [ite_true, ones_bit.mpr hh, true_iff]
        exact (ha.aCell_iff hi hjm).mp hcell
    · rw [ite_eq_right hjm]
      exact hc i j hi (le_of_not_gt hjm) hj
  set act1 := fsL (autAsortBPass full m auts D.cells)
    (fsL (noPackF full (m13get (highM13 m m full GD.cells)))
      (fastBTransposePass full m m (m13get GD.cells)))
  have hact1 : act1.testBit h = true := by
    have hsw := lowM13_highM13_sandwich hf hn hGDc
    exact natLand_bit.mpr ⟨autAsortBPass_bit hf hlo hhi hn ha hauts hc,
      natLand_bit.mpr ⟨noPackF_bit hf hsw hg.2.2,
        fastBTransposePass_bit hf hlo hhi hn hGDc⟩⟩
  set res1 := narrowGraph full GD.width act1 GD.cells
  set GD1 := res1.1
  set ok1 := res1.2
  by_cases hstop1 : (!ok1 || GD1.width == 0) = true
  · rw [ite_eq_left hstop1] at hv ⊢
    dsimp only at hv
    have hp1 : PresentG G m GD1 := narrowGraph_presentG hact1 hGDc hv
    obtain ⟨h1, hh1, _⟩ := hp1
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hstop1
    rcases hstop1 with hno | hz
    · rw [hv] at hno; cases hno
    · omega
  · rw [ite_eq_right hstop1] at hv ⊢
    have hok1 : ok1 = true := by
      cases h : ok1
      · exfalso; apply hstop1; simp [h]
      · rfl
    have hp1 : PresentG G m GD1 := narrowGraph_presentG hact1 hGDc hok1
    obtain ⟨h1, hh1, hc1⟩ := hp1
    have hf1 : (ones GD1.width).testBit h1 = true := ones_bit.mpr hh1
    have hactE1 : (edgeTestFast (ones GD1.width) (m13get (lowM13 m m (ones GD1.width) GD1.cells))
        (m13get (highM13 m m (ones GD1.width) GD1.cells))).testBit h1 = true :=
      edgeTestFast_bit hf1 (lowM13_highM13_sandwich hf1 hn hc1) hg
    set res2 := narrowGraph (ones GD1.width) GD1.width
      (edgeTestFast (ones GD1.width) (m13get (lowM13 m m (ones GD1.width) GD1.cells))
        (m13get (highM13 m m (ones GD1.width) GD1.cells))) GD1.cells
    set GD2 := res2.1
    set ok2 := res2.2
    by_cases hstop2 : (!ok2 || GD2.width == 0) = true
    · rw [ite_eq_left hstop2] at hv ⊢
      dsimp only at hv
      rw [Bool.and_eq_true] at hv
      have hp2 : PresentG G m GD2 := narrowGraph_presentG hactE1 hc1 hv.2
      obtain ⟨h2, hh2, _⟩ := hp2
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hstop2
      rcases hstop2 with hno | hz
      · rw [hv.2] at hno; cases hno
      · omega
    · rw [ite_eq_right hstop2] at hv ⊢
      have hok2 : ok2 = true := by
        cases h : ok2
        · exfalso; apply hstop2; simp [h]
        · rfl
      have hp2 : PresentG G m GD2 := narrowGraph_presentG hactE1 hc1 hok2
      obtain ⟨h2, hh2, hc2⟩ := hp2
      have hf2 : (ones GD2.width).testBit h2 = true := ones_bit.mpr hh2
      have hsw2 := lowM13_highM13_sandwich hf2 hn hc2
      have href2 := refineHighM13_sound (r := m) hf2 hsw2 hg.1 hn
      have hactE2 : (fsL (noPackF (ones GD2.width) (m13get (refineHighM13 (ones GD2.width) m m
          (m13get (lowM13 m m (ones GD2.width) GD2.cells))
          (m13get (highM13 m m (ones GD2.width) GD2.cells)))))
          (edgeTestFast (ones GD2.width) (m13get (lowM13 m m (ones GD2.width) GD2.cells))
            (m13get (refineHighM13 (ones GD2.width) m m
              (m13get (lowM13 m m (ones GD2.width) GD2.cells))
              (m13get (highM13 m m (ones GD2.width) GD2.cells)))))).testBit h2 = true :=
        natLand_bit.mpr ⟨noPackF_bit hf2 href2 hg.2.2, edgeTestFast_bit hf2 href2 hg⟩
      simp only [Bool.and_eq_true] at hv
      exact narrowGraph_presentG hactE2 hc2 hv.2

def pruneRowF (m r : ℕ) (D : GDeck) : GDeck × Bool :=
  if D.width = 0 then (GDeck.empty, true)
  else
    let full := ones D.width
    let L := lowM13 m r full D.cells
    let U := highM13 m r full D.cells
    let cheap := fsL (fastDegreePass full m (m13get L))
      (fsL (noTriF full (m13get L))
        (fsL (noPackF full (m13get U)) (fastBTransposePass full m r (m13get D.cells))))
    let (D1, ok1) := narrowGraph full D.width cheap D.cells
    if !ok1 || D1.width == 0 then (D1, ok1)
    else
      let full1 := ones D1.width
      let L1 := lowM13 m r full1 D1.cells
      let U1 := highM13 m r full1 D1.cells
      let act :=
        if 11 ≤ r then edgeTestFast full1 (m13get L1) (m13get U1)
        else
          let F1 := refineHighM13 full1 m r (m13get L1) (m13get U1)
          fsL (noPackF full1 (m13get F1)) (edgeTestFast full1 (m13get L1) (m13get F1))
      let (D2, ok2) := narrowGraph full1 D1.width act D1.cells
      (D2, ok1 && ok2)

theorem pruneRowF_present {G : SimpleGraph V} {m r : ℕ} {D : GDeck}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hn : Normal G m)
    (hp : PresentG G r D) (hv : (pruneRowF m r D).2 = true) :
    PresentG G r (pruneRowF m r D).1 := by
  obtain ⟨h, hh, hc⟩ := hp
  have hne : D.width ≠ 0 := by omega
  unfold pruneRowF at hv ⊢
  rw [ite_eq_right hne] at hv ⊢
  dsimp only at hv ⊢
  have hf : (ones D.width).testBit h = true := ones_bit.mpr hh
  have hsw := lowM13_highM13_sandwich hf hn hc
  have hcheap : (fsL (fastDegreePass (ones D.width) m (m13get (lowM13 m r (ones D.width) D.cells)))
      (fsL (noTriF (ones D.width) (m13get (lowM13 m r (ones D.width) D.cells)))
        (fsL (noPackF (ones D.width) (m13get (highM13 m r (ones D.width) D.cells)))
          (fastBTransposePass (ones D.width) m r (m13get D.cells))))).testBit h = true :=
    natLand_bit.mpr ⟨fastDegreePass_bit hf (by omega) hsw hn,
      natLand_bit.mpr ⟨noTriF_bit hf hsw hg.1,
        natLand_bit.mpr ⟨noPackF_bit hf hsw hg.2.2,
          fastBTransposePass_bit hf hlo hhi hn hc⟩⟩⟩
  set res1 := narrowGraph (ones D.width) D.width _ D.cells
  by_cases hstop : (!res1.2 || res1.1.width == 0) = true
  · rw [ite_eq_left hstop] at hv ⊢
    have hp1 : PresentG G r res1.1 := narrowGraph_presentG hcheap hc hv
    obtain ⟨h1, hh1, _⟩ := hp1
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hstop
    rcases hstop with hno | hz
    · rw [hv] at hno; cases hno
    · omega
  · rw [ite_eq_right hstop] at hv ⊢
    have hok1 : res1.2 = true := by
      cases h1 : res1.2
      · exfalso; apply hstop; simp [h1]
      · rfl
    have hp1 : PresentG G r res1.1 := narrowGraph_presentG hcheap hc hok1
    obtain ⟨h1, hh1, hc1⟩ := hp1
    have hf1 : (ones res1.1.width).testBit h1 = true := ones_bit.mpr hh1
    have hsw1 := lowM13_highM13_sandwich hf1 hn hc1
    simp only [Bool.and_eq_true] at hv
    by_cases hr11 : 11 ≤ r
    · simp only [hr11, ↓reduceIte] at hv ⊢
      exact narrowGraph_presentG (edgeTestFast_bit hf1 hsw1 hg) hc1 hv.2
    · simp only [hr11, ↓reduceIte] at hv ⊢
      have href1 := refineHighM13_sound (r := r) hf1 hsw1 hg.1 hn
      have hact : (fsL (noPackF (ones res1.1.width) (m13get (refineHighM13 (ones res1.1.width) m r
          (m13get (lowM13 m r (ones res1.1.width) res1.1.cells))
          (m13get (highM13 m r (ones res1.1.width) res1.1.cells)))))
          (edgeTestFast (ones res1.1.width) (m13get (lowM13 m r (ones res1.1.width) res1.1.cells))
            (m13get (refineHighM13 (ones res1.1.width) m r
              (m13get (lowM13 m r (ones res1.1.width) res1.1.cells))
              (m13get (highM13 m r (ones res1.1.width) res1.1.cells)))))).testBit h1 = true :=
        natLand_bit.mpr ⟨noPackF_bit hf1 href1 hg.2.2, edgeTestFast_bit hf1 href1 hg⟩
      exact narrowGraph_presentG hact hc1 hv.2

def fastFinish (m : ℕ) : ℕ → ℕ → GDeck → GDeck × Bool
  | 0, _, D => (D, true)
  | n + 1, r, D =>
    if D.width = 0 then (D, true)
    else
      let (D1, ok1) := pruneRowF m (r + 1) (expandRowF r D)
      if !ok1 || D1.width == 0 then (D1, ok1)
      else
        let (D2, ok2) := fastFinish m n (r + 1) D1
        (D2, ok1 && ok2)

theorem fastFinish_present {G : SimpleGraph V} {m : ℕ} (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hg : Good G) (hn : Normal G m) :
    ∀ (n r : ℕ) (D : GDeck), r + n = 11 →
      PresentG G r D → (fastFinish m n r D).2 = true →
      PresentG G 11 (fastFinish m n r D).1
  | 0, r, D, hrn, hp, _ => by
    have hr : r = 11 := by omega
    subst hr; exact hp
  | n + 1, r, D, hrn, hp, hv => by
    obtain ⟨h, hh, hc⟩ := hp
    have hne : D.width ≠ 0 := by omega
    unfold fastFinish at hv ⊢
    rw [ite_eq_right hne] at hv ⊢
    dsimp only at hv ⊢
    have hexp := expandRowF_present (by omega : r < 11) ⟨h, hh, hc⟩
    set res1 := pruneRowF m (r + 1) (expandRowF r D)
    by_cases hstop : (!res1.2 || res1.1.width == 0) = true
    · rw [ite_eq_left hstop] at hv ⊢
      have hp1 : PresentG G (r + 1) res1.1 := pruneRowF_present hlo hhi hg hn hexp hv
      obtain ⟨h1, hh1, _⟩ := hp1
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hstop
      rcases hstop with hno | hz
      · rw [hv] at hno; cases hno
      · omega
    · rw [ite_eq_right hstop] at hv ⊢
      have hok1 : res1.2 = true := by
        cases h1 : res1.2
        · exfalso; apply hstop; simp [h1]
        · rfl
      have hp1 := pruneRowF_present hlo hhi hg hn hexp hok1
      have hok2 : (fastFinish m n (r + 1) res1.1).2 = true := by
        simp only [Bool.and_eq_true] at hv; exact hv.2
      exact fastFinish_present hlo hhi hg hn n (r + 1) res1.1 (by omega) hp1 hok2

def strongFilterCore (m : ℕ) (D : GDeck) : GDeck × Bool :=
  if D.width = 0 then (GDeck.empty, true)
  else
    let full := ones D.width
    let L := lowM13 m 11 full D.cells
    let act1 := fsL (fastBTransposePass full m 11 (m13get D.cells))
      (bpRootMaxPass full m (m13get L))
    narrowGraph full D.width act1 D.cells

theorem strongFilterCore_present {G : SimpleGraph V} {m : ℕ} {D : GDeck}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hs : StrongNormal G m)
    (hp : PresentG G 11 D) (hv : (strongFilterCore m D).2 = true) :
    PresentG G 11 (strongFilterCore m D).1 := by
  obtain ⟨h, hh, hc⟩ := hp
  have hne : D.width ≠ 0 := by omega
  unfold strongFilterCore at hv ⊢
  rw [ite_eq_right hne] at hv ⊢
  dsimp only at hv ⊢
  have hf : (ones D.width).testBit h = true := ones_bit.mpr hh
  have henc := lowM13_encodes hf hs.toNormal hc
  have hact1 : (fsL (fastBTransposePass (ones D.width) m 11 (m13get D.cells))
      (bpRootMaxPass (ones D.width) m (m13get (lowM13 m 11 (ones D.width) D.cells)))).testBit h = true :=
    natLand_bit.mpr ⟨fastBTransposePass_bit hf hlo hhi hs.toNormal hc,
      bpRootMaxPass_bit hf hlo hhi henc hs⟩
  exact narrowGraph_presentG hact1 hc hv

def extraFilter (m : ℕ) (D : GDeck) : GDeck × Bool :=
  if D.width = 0 then (GDeck.empty, true)
  else
    let full := ones D.width
    let act := extraPermPass full m (m13get D.cells)
    narrowGraph full D.width act D.cells

theorem extraFilter_present {G : SimpleGraph V} {m : ℕ} {D : GDeck}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hn : Normal G m)
    (hp : PresentG G 11 D) (hv : (extraFilter m D).2 = true) :
    PresentG G 11 (extraFilter m D).1 := by
  obtain ⟨h, hh, hc⟩ := hp
  have hne : D.width ≠ 0 := by omega
  unfold extraFilter at hv ⊢
  rw [ite_eq_right hne] at hv ⊢
  dsimp only at hv ⊢
  have hf : (ones D.width).testBit h = true := ones_bit.mpr hh
  have hact : (extraPermPass (ones D.width) m (m13get D.cells)).testBit h = true :=
    extraPermPass_bit hf hlo hhi hn hc
  exact narrowGraph_presentG hact hc hv

/-! # Tree-batched streaming accumulator over (c0, c1) with zero linear-join overhead -/

def finishCap : ℕ → ℕ
  | 4 => 4000
  | 5 => 1000
  | 6 => 12000
  | 7 => 30000
  | _ => 32000

def splitThresh : ℕ → ℕ
  | 4 => 20
  | 5 => 25
  | 6 => 22
  | 7 => 45
  | _ => 120

structure StreamState where
  qBuf : List CDeck
  qWidth : ℕ
  mBuf : List CDeck
  mWidth : ℕ
  fBuf : List GDeck
  fWidth : ℕ
  leaves : List GDeck
  ok : Bool

def StreamState.init : StreamState :=
  ⟨[], 0, [], 0, [], 0, [], true⟩

def StreamInv (G : SimpleGraph V) (m : ℕ) (st : StreamState) : Prop :=
  (∃ D ∈ st.qBuf, PresentCols G m D) ∨
  (∃ D ∈ st.mBuf, PresentCols G m D) ∨
  (∃ D ∈ st.fBuf, PresentG G m D) ∨
  (∃ D ∈ st.leaves, PresentG G 11 D)

def flushF (m : ℕ) (st : StreamState) : StreamState :=
  if !st.ok || st.fBuf.isEmpty then st
  else
    let joined := gdJoinTree st.fBuf.reverse
    let (fin, ok1) := fastFinish m (11 - m) m joined
    let (str, ok2) := if ok1 then strongFilterCore m fin else (GDeck.empty, false)
    let leaves' := if str.width == 0 then st.leaves else str :: st.leaves
    ⟨st.qBuf, st.qWidth, st.mBuf, st.mWidth, [], 0, leaves', st.ok && ok1 && ok2⟩

def flushM (m a : ℕ) (auts : List (List ℕ)) (doFin : Bool) (st : StreamState) : StreamState :=
  if !st.ok || st.mBuf.isEmpty then st
  else
    let joined := cdJoinTree st.mBuf.reverse
    let (mid, ok1) := midScreen m a auts joined
    let fBuf' := if mid.width == 0 then st.fBuf else mid :: st.fBuf
    let fW' := st.fWidth + mid.width
    let st1 : StreamState := ⟨st.qBuf, st.qWidth, [], 0, fBuf', fW', st.leaves, st.ok && ok1⟩
    if doFin && decide (finishCap m ≤ fW') then flushF m st1 else st1

def flushQ (m a : ℕ) (auts : List (List ℕ)) (doFin : Bool) (st : StreamState) : StreamState :=
  if !st.ok || st.qBuf.isEmpty then st
  else
    let joined := cdJoinTree st.qBuf.reverse
    let (qk, ok1) := quickFront m a joined
    let mBuf' := if qk.width == 0 then st.mBuf else qk :: st.mBuf
    let mW' := st.mWidth + qk.width
    let st1 : StreamState := ⟨[], 0, mBuf', mW', st.fBuf, st.fWidth, st.leaves, st.ok && ok1⟩
    if 400000 ≤ mW' then flushM m a auts doFin st1 else st1

def pushRaw (m a : ℕ) (auts : List (List ℕ)) (doFin : Bool) (st : StreamState) (chunk : CDeck) : StreamState :=
  if !st.ok || chunk.width == 0 then st
  else
    let qW' := st.qWidth + chunk.width
    let st1 : StreamState := ⟨chunk :: st.qBuf, qW', st.mBuf, st.mWidth, st.fBuf, st.fWidth, st.leaves, st.ok⟩
    if 4000000 ≤ qW' then flushQ m a auts doFin st1 else st1

def flushAll (m a : ℕ) (auts : List (List ℕ)) (useExtra : Bool) (st : StreamState) : GDeck × Bool :=
  let s1 := flushQ m a auts true st
  let s2 := flushM m a auts true s1
  let s3 := flushF m s2
  if !s3.ok then (GDeck.empty, false)
  else
    let allL := gdJoinTree s3.leaves.reverse
    if useExtra then extraFilter m allL else (allL, true)

def flushAllMid (m a : ℕ) (auts : List (List ℕ)) (st : StreamState) : GDeck × Bool :=
  let s1 := flushQ m a auts false st
  let s2 := flushM m a auts false s1
  if !s2.ok then (GDeck.empty, false)
  else (gdJoinTree s2.fBuf.reverse, true)

theorem flushF_ok_imp (m : ℕ) (st : StreamState) (h : (flushF m st).ok = true) : st.ok = true := by
  unfold flushF at h
  by_cases hs : (!st.ok || st.fBuf.isEmpty) = true
  · rw [ite_eq_left hs] at h; exact h
  · rw [ite_eq_right hs] at h
    exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1

theorem flushM_ok_imp (m a : ℕ) (auts : List (List ℕ)) (doFin : Bool) (st : StreamState)
    (h : (flushM m a auts doFin st).ok = true) : st.ok = true := by
  unfold flushM at h
  by_cases hs : (!st.ok || st.mBuf.isEmpty) = true
  · rw [ite_eq_left hs] at h; exact h
  · rw [ite_eq_right hs] at h; dsimp only at h
    by_cases hc : (doFin && decide (finishCap m ≤ st.fWidth + (midScreen m a auts (cdJoinTree st.mBuf.reverse)).1.width)) = true
    · rw [ite_eq_left hc] at h
      have h2 := flushF_ok_imp m _ h
      exact (Bool.and_eq_true _ _ |>.mp h2).1
    · rw [ite_eq_right hc] at h
      exact (Bool.and_eq_true _ _ |>.mp h).1

theorem flushQ_ok_imp (m a : ℕ) (auts : List (List ℕ)) (doFin : Bool) (st : StreamState)
    (h : (flushQ m a auts doFin st).ok = true) : st.ok = true := by
  unfold flushQ at h
  by_cases hs : (!st.ok || st.qBuf.isEmpty) = true
  · rw [ite_eq_left hs] at h; exact h
  · rw [ite_eq_right hs] at h; dsimp only at h
    by_cases hc : 400000 ≤ st.mWidth + (quickFront m a (cdJoinTree st.qBuf.reverse)).1.width
    · rw [ite_eq_left hc] at h
      have h2 := flushM_ok_imp m a auts doFin _ h
      exact (Bool.and_eq_true _ _ |>.mp h2).1
    · rw [ite_eq_right hc] at h
      exact (Bool.and_eq_true _ _ |>.mp h).1

theorem pushRaw_ok_imp (m a : ℕ) (auts : List (List ℕ)) (doFin : Bool) (st : StreamState) (chunk : CDeck)
    (h : (pushRaw m a auts doFin st chunk).ok = true) : st.ok = true := by
  unfold pushRaw at h
  by_cases hs : (!st.ok || chunk.width == 0) = true
  · rw [ite_eq_left hs] at h; exact h
  · rw [ite_eq_right hs] at h; dsimp only at h
    by_cases hc : 4000000 ≤ st.qWidth + chunk.width
    · rw [ite_eq_left hc] at h
      exact flushQ_ok_imp m a auts doFin ⟨chunk :: st.qBuf, st.qWidth + chunk.width, st.mBuf, st.mWidth, st.fBuf, st.fWidth, st.leaves, st.ok⟩ h
    · rw [ite_eq_right hc] at h; exact h

private theorem flushF_inv {G : SimpleGraph V} {m : ℕ} {st : StreamState}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m)
    (hinv : StreamInv G m st) (hok : (flushF m st).ok = true) :
    StreamInv G m (flushF m st) ∧ (flushF m st).fBuf = [] := by
  unfold flushF at hok ⊢
  by_cases hskip : (!st.ok || st.fBuf.isEmpty) = true
  · rw [ite_eq_left hskip] at hok ⊢
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hskip
    rcases hskip with hno | hnil
    · rw [hok] at hno; cases hno
    · exact ⟨hinv, hnil⟩
  · rw [ite_eq_right hskip] at hok ⊢
    dsimp only at hok ⊢
    have hok1 : (fastFinish m (11 - m) m (gdJoinTree st.fBuf.reverse)).2 = true :=
      (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hok).1).2
    have hok2 : (strongFilterCore m (fastFinish m (11 - m) m (gdJoinTree st.fBuf.reverse)).1).2 = true := by
      have h2 := (Bool.and_eq_true _ _ |>.mp hok).2
      rw [ite_eq_left hok1] at h2; exact h2
    refine ⟨?_, rfl⟩
    rcases hinv with hq | hm | ⟨D, hDmem, hDp⟩ | ⟨D, hDmem, hDp⟩
    · exact Or.inl hq
    · exact Or.inr (Or.inl hm)
    · right; right; right
      have hjoin : PresentG G m (gdJoinTree st.fBuf.reverse) :=
        PresentG.of_joinTree (List.mem_reverse.mpr hDmem) hDp
      have hfin := fastFinish_present hlo hhi hg hs.toNormal (11 - m) m _ (by omega) hjoin hok1
      have hstr := strongFilterCore_present hlo hhi hs hfin hok2
      have ⟨_, hw, _⟩ := hstr
      dsimp only
      rw [ite_eq_left hok1]
      have hne : ¬ ((strongFilterCore m (fastFinish m (11 - m) m (gdJoinTree st.fBuf.reverse)).1).1.width == 0) = true := by
        rw [beq_iff_eq]; omega
      rw [ite_eq_right hne]
      exact ⟨_, List.mem_cons_self, hstr⟩
    · right; right; right
      dsimp only
      rw [ite_eq_left hok1]
      by_cases hz : ((strongFilterCore m (fastFinish m (11 - m) m (gdJoinTree st.fBuf.reverse)).1).1.width == 0) = true
      · rw [ite_eq_left hz]; exact ⟨D, hDmem, hDp⟩
      · rw [ite_eq_right hz]; exact ⟨D, List.mem_cons_of_mem _ hDmem, hDp⟩

private theorem flushF_qBuf (m : ℕ) (st : StreamState) : (flushF m st).qBuf = st.qBuf := by
  unfold flushF; split <;> rfl

private theorem flushF_mBuf (m : ℕ) (st : StreamState) : (flushF m st).mBuf = st.mBuf := by
  unfold flushF; split <;> rfl

private theorem flushM_qBuf (m a : ℕ) (auts : List (List ℕ)) (doFin : Bool) (st : StreamState) :
    (flushM m a auts doFin st).qBuf = st.qBuf := by
  unfold flushM; split
  · rfl
  · dsimp only; split
    · exact flushF_qBuf m _
    · rfl

private theorem flushM_leaves_false (m a : ℕ) (auts : List (List ℕ)) (st : StreamState) :
    (flushM m a auts false st).leaves = st.leaves := by
  unfold flushM; split
  · rfl
  · dsimp only; simp

private theorem flushQ_leaves_false (m a : ℕ) (auts : List (List ℕ)) (st : StreamState) :
    (flushQ m a auts false st).leaves = st.leaves := by
  unfold flushQ; split
  · rfl
  · dsimp only; split
    · exact flushM_leaves_false m a auts _
    · rfl

private theorem flushM_inv {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {doFin : Bool} {st : StreamState}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (hinv : StreamInv G m st) (hok : (flushM m a auts doFin st).ok = true) :
    StreamInv G m (flushM m a auts doFin st) ∧ (flushM m a auts doFin st).mBuf = [] := by
  unfold flushM at hok ⊢
  by_cases hskip : (!st.ok || st.mBuf.isEmpty) = true
  · rw [ite_eq_left hskip] at hok ⊢
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hskip
    rcases hskip with hno | hnil
    · rw [hok] at hno; cases hno
    · exact ⟨hinv, hnil⟩
  · rw [ite_eq_right hskip] at hok ⊢
    dsimp only at hok ⊢
    set mid := midScreen m a auts (cdJoinTree st.mBuf.reverse)
    set fBuf' := if mid.1.width == 0 then st.fBuf else mid.1 :: st.fBuf
    set fW' := st.fWidth + mid.1.width
    set st1 : StreamState := ⟨st.qBuf, st.qWidth, [], 0, fBuf', fW', st.leaves, st.ok && mid.2⟩
    have hst1_ok : st1.ok = true := by
      by_cases hcap : (doFin && decide (finishCap m ≤ fW')) = true
      · rw [ite_eq_left hcap] at hok; exact flushF_ok_imp m st1 hok
      · rw [ite_eq_right hcap] at hok; exact hok
    have hmid_ok : mid.2 = true := (Bool.and_eq_true _ _ |>.mp hst1_ok).2
    have hinv1 : StreamInv G m st1 := by
      rcases hinv with hq | ⟨D, hDmem, hDp⟩ | ⟨D, hDmem, hDp⟩ | hl
      · exact Or.inl hq
      · right; right; left
        have hjoin := PresentCols.of_joinTree (List.mem_reverse.mpr hDmem) hDp
        have hmp : PresentG G m mid.1 := midScreen_present hlo hhi hg hs.toNormal ha hauts hjoin hmid_ok
        have ⟨_, hw, _⟩ := hmp
        have hne : ¬ (mid.1.width == 0) = true := by rw [beq_iff_eq]; omega
        change ∃ E ∈ fBuf', PresentG G m E
        rw [show fBuf' = mid.1 :: st.fBuf by simp only [fBuf', ite_eq_right hne]]
        exact ⟨mid.1, List.mem_cons_self, hmp⟩
      · right; right; left
        change ∃ E ∈ fBuf', PresentG G m E
        by_cases hz : (mid.1.width == 0) = true
        · rw [show fBuf' = st.fBuf by simp only [fBuf', ite_eq_left hz]]; exact ⟨D, hDmem, hDp⟩
        · rw [show fBuf' = mid.1 :: st.fBuf by simp only [fBuf', ite_eq_right hz]]; exact ⟨D, List.mem_cons_of_mem _ hDmem, hDp⟩
      · exact Or.inr (Or.inr (Or.inr hl))
    by_cases hcap : (doFin && decide (finishCap m ≤ fW')) = true
    · rw [ite_eq_left hcap] at hok ⊢
      have hfl := flushF_inv hlo hhi hg hs hinv1 hok
      exact ⟨hfl.1, flushF_mBuf m st1⟩
    · rw [ite_eq_right hcap] at hok ⊢
      exact ⟨hinv1, rfl⟩

private theorem flushQ_inv {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {doFin : Bool} {st : StreamState}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (hinv : StreamInv G m st) (hok : (flushQ m a auts doFin st).ok = true) :
    StreamInv G m (flushQ m a auts doFin st) ∧ (flushQ m a auts doFin st).qBuf = [] := by
  unfold flushQ at hok ⊢
  by_cases hskip : (!st.ok || st.qBuf.isEmpty) = true
  · rw [ite_eq_left hskip] at hok ⊢
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hskip
    rcases hskip with hno | hnil
    · rw [hok] at hno; cases hno
    · exact ⟨hinv, hnil⟩
  · rw [ite_eq_right hskip] at hok ⊢
    dsimp only at hok ⊢
    set qk := quickFront m a (cdJoinTree st.qBuf.reverse)
    set mBuf' := if qk.1.width == 0 then st.mBuf else qk.1 :: st.mBuf
    set mW' := st.mWidth + qk.1.width
    set st1 : StreamState := ⟨[], 0, mBuf', mW', st.fBuf, st.fWidth, st.leaves, st.ok && qk.2⟩
    have hst1_ok : st1.ok = true := by
      by_cases hcap : 400000 ≤ mW'
      · rw [ite_eq_left hcap] at hok; exact flushM_ok_imp m a auts doFin st1 hok
      · rw [ite_eq_right hcap] at hok; exact hok
    have hqk_ok : qk.2 = true := (Bool.and_eq_true _ _ |>.mp hst1_ok).2
    have hinv1 : StreamInv G m st1 := by
      rcases hinv with ⟨D, hDmem, hDp⟩ | ⟨D, hDmem, hDp⟩ | hf | hl
      · right; left
        have hjoin := PresentCols.of_joinTree (List.mem_reverse.mpr hDmem) hDp
        have hqp : PresentCols G m qk.1 := quickFront_present hlo hhi hg hs.toNormal ha hjoin hqk_ok
        have ⟨_, hw, _⟩ := hqp
        have hne : ¬ (qk.1.width == 0) = true := by rw [beq_iff_eq]; omega
        change ∃ E ∈ mBuf', PresentCols G m E
        rw [show mBuf' = qk.1 :: st.mBuf by simp only [mBuf', ite_eq_right hne]]
        exact ⟨qk.1, List.mem_cons_self, hqp⟩
      · right; left
        change ∃ E ∈ mBuf', PresentCols G m E
        by_cases hz : (qk.1.width == 0) = true
        · rw [show mBuf' = st.mBuf by simp only [mBuf', ite_eq_left hz]]; exact ⟨D, hDmem, hDp⟩
        · rw [show mBuf' = qk.1 :: st.mBuf by simp only [mBuf', ite_eq_right hz]]; exact ⟨D, List.mem_cons_of_mem _ hDmem, hDp⟩
      · exact Or.inr (Or.inr (Or.inl hf))
      · exact Or.inr (Or.inr (Or.inr hl))
    by_cases hcap : 400000 ≤ mW'
    · rw [ite_eq_left hcap] at hok ⊢
      have hfl := flushM_inv hlo hhi hg hs ha hauts hinv1 hok
      exact ⟨hfl.1, flushM_qBuf m a auts doFin st1⟩
    · rw [ite_eq_right hcap] at hok ⊢
      exact ⟨hinv1, rfl⟩

theorem pushRaw_inv {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {doFin : Bool} {st : StreamState} {chunk : CDeck}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (hpres : StreamInv G m st ∨ PresentCols G m chunk)
    (hok : (pushRaw m a auts doFin st chunk).ok = true) :
    StreamInv G m (pushRaw m a auts doFin st chunk) := by
  unfold pushRaw at hok ⊢
  by_cases hskip : (!st.ok || chunk.width == 0) = true
  · rw [ite_eq_left hskip] at hok ⊢
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hskip
    rcases hskip with hno | hz
    · rw [hok] at hno; cases hno
    · rcases hpres with hinv | ⟨_, hh, _⟩
      · exact hinv
      · omega
  · rw [ite_eq_right hskip] at hok ⊢
    dsimp only at hok ⊢
    set st1 : StreamState := ⟨chunk :: st.qBuf, st.qWidth + chunk.width, st.mBuf, st.mWidth, st.fBuf, st.fWidth, st.leaves, st.ok⟩
    have hinv1 : StreamInv G m st1 := by
      rcases hpres with (⟨D, hD, hp⟩ | hm | hf | hl) | hc
      · exact Or.inl ⟨D, List.mem_cons_of_mem _ hD, hp⟩
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inl hf))
      · exact Or.inr (Or.inr (Or.inr hl))
      · exact Or.inl ⟨chunk, List.mem_cons_self, hc⟩
    by_cases hcap : 4000000 ≤ st.qWidth + chunk.width
    · rw [ite_eq_left hcap] at hok ⊢
      exact (flushQ_inv hlo hhi hg hs ha hauts hinv1 hok).1
    · rw [ite_eq_right hcap] at hok ⊢
      exact hinv1

theorem flushAll_present {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {useExtra : Bool} {st : StreamState}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (hinv : StreamInv G m st) (hok : (flushAll m a auts useExtra st).2 = true) :
    PresentG G 11 (flushAll m a auts useExtra st).1 := by
  unfold flushAll at hok ⊢
  dsimp only at hok ⊢
  set s1 := flushQ m a auts true st
  set s2 := flushM m a auts true s1
  set s3 := flushF m s2
  have hs3_ok : s3.ok = true := by
    cases h : s3.ok
    · simp [h] at hok
    · rfl
  simp only [hs3_ok, Bool.not_true, Bool.false_eq_true, ite_false] at hok ⊢
  have hs2_ok : s2.ok = true := flushF_ok_imp m s2 hs3_ok
  have hs1_ok : s1.ok = true := flushM_ok_imp m a auts true s1 hs2_ok
  obtain ⟨hinv1, hq1⟩ := flushQ_inv hlo hhi hg hs ha hauts hinv hs1_ok
  obtain ⟨hinv2, hm2⟩ := flushM_inv hlo hhi hg hs ha hauts hinv1 hs2_ok
  obtain ⟨hinv3, hf3⟩ := flushF_inv hlo hhi hg hs hinv2 hs3_ok
  have hq2 : s2.qBuf = [] := (flushM_qBuf m a auts true s1).trans hq1
  have hq3 : s3.qBuf = [] := (flushF_qBuf m s2).trans hq2
  have hm3 : s3.mBuf = [] := (flushF_mBuf m s2).trans hm2
  have hl : ∃ D ∈ s3.leaves, PresentG G 11 D := by
    rcases hinv3 with ⟨D, hD, _⟩ | ⟨D, hD, _⟩ | ⟨D, hD, _⟩ | hl
    · change D ∈ s3.qBuf at hD; rw [hq3] at hD; exact (List.not_mem_nil hD).elim
    · change D ∈ s3.mBuf at hD; rw [hm3] at hD; exact (List.not_mem_nil hD).elim
    · change D ∈ s3.fBuf at hD; change s3.fBuf = [] at hf3; rw [hf3] at hD; exact (List.not_mem_nil hD).elim
    · exact hl
  obtain ⟨D, hD, hDp⟩ := hl
  have hjoin : PresentG G 11 (gdJoinTree s3.leaves.reverse) :=
    PresentG.of_joinTree (List.mem_reverse.mpr hD) hDp
  cases useExtra
  · exact hjoin
  · exact extraFilter_present hlo hhi hs.toNormal hjoin hok

theorem flushAllMid_present {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {st : StreamState}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (hinv : StreamInv G m st) (hnoL : st.leaves = []) (hok : (flushAllMid m a auts st).2 = true) :
    PresentG G m (flushAllMid m a auts st).1 := by
  unfold flushAllMid at hok ⊢
  dsimp only at hok ⊢
  set s1 := flushQ m a auts false st
  set s2 := flushM m a auts false s1
  have hs2_ok : s2.ok = true := by
    cases h : s2.ok
    · simp [h] at hok
    · rfl
  simp only [hs2_ok, Bool.not_true, Bool.false_eq_true, ite_false] at hok ⊢
  have hs1_ok : s1.ok = true := flushM_ok_imp m a auts false s1 hs2_ok
  obtain ⟨hinv1, hq1⟩ := flushQ_inv hlo hhi hg hs ha hauts hinv hs1_ok
  obtain ⟨hinv2, hm2⟩ := flushM_inv hlo hhi hg hs ha hauts hinv1 hs2_ok
  have hq2 : s2.qBuf = [] := (flushM_qBuf m a auts false s1).trans hq1
  have hl1 : s1.leaves = [] := (flushQ_leaves_false m a auts st).trans hnoL
  have hl2 : s2.leaves = [] := (flushM_leaves_false m a auts s1).trans hl1
  have hf : ∃ D ∈ s2.fBuf, PresentG G m D := by
    rcases hinv2 with ⟨D, hD, _⟩ | ⟨D, hD, _⟩ | hf | ⟨D, hD, _⟩
    · change D ∈ s2.qBuf at hD; rw [hq2] at hD; exact (List.not_mem_nil hD).elim
    · change D ∈ s2.mBuf at hD; change s2.mBuf = [] at hm2; rw [hm2] at hD; exact (List.not_mem_nil hD).elim
    · exact hf
    · change D ∈ s2.leaves at hD; rw [hl2] at hD; exact (List.not_mem_nil hD).elim
  obtain ⟨D, hD, hDp⟩ := hf
  exact PresentG.of_joinTree (List.mem_reverse.mpr hD) hDp

/-! # Incremental Aut(A) seed driver (c0 / c1 slicing with wordsDPFast) -/

def validC0sWith (m : ℕ) (cs : List ℕ) (auts : List (List ℕ)) : List ℕ :=
  cs.filter fun c0 => auts.all fun p => decide (permBits p m c0 ≤ c0)

def validC0s (m a : ℕ) (auts : List (List ℕ)) : List ℕ :=
  validC0sWith m (choicesFast m a) auts

def forbMask (m a c0 : ℕ) : ℕ :=
  let d := 12 - m
  (List.range m).foldl (fun acc v =>
    if d ≤ aDegree m a v + (c0.testBit v).toNat then fsO acc (fsSL 1 v) else acc) 0

def forbMask2 (m a c0 c1 : ℕ) : ℕ :=
  let d := 12 - m
  (List.range m).foldl (fun acc v =>
    if d ≤ aDegree m a v + (c0.testBit v).toNat + (c1.testBit v).toNat then fsO acc (fsSL 1 v) else acc) 0

def colsAfterC0 (m a c0 : ℕ) (auts : List (List ℕ)) : List ℕ :=
  let allA := (fsSL 1 m) - 1
  let f0 := forbMask m a c0
  (choices m a).filter fun c =>
    decide (c ≤ c0) && (fsL c f0 == 0) && (fsO c0 c != allA) &&
    auts.all fun p => decide (permBits p m c ≤ c0)

def colsAfterC1 (m a c0 c1 : ℕ) (stab0 : List (List ℕ)) (cols1 : List ℕ) : List ℕ :=
  let allA := (fsSL 1 m) - 1
  let f1 := forbMask2 m a c0 c1
  cols1.filter fun c =>
    decide (c ≤ c1) && (fsL c f1 == 0) && (fsO c1 c != allA) &&
    stab0.all fun p => decide (permBits p m c ≤ c1)

def processC0 (m a : ℕ) (auts : List (List ℕ)) (doFin : Bool) (st : StreamState) (c0 : ℕ) : StreamState :=
  if !st.ok then st
  else
    let b := 12 - m
    let cols1 := colsAfterC0 m a c0 auts
    if cols1.length ≤ splitThresh m then
      let chunk := cdPrependCol c0 (wordsDPFast cols1 (b - 1))
      pushRaw m a auts doFin st chunk
    else
      let stab0 := auts.filter fun p => permBits p m c0 == c0
      cols1.foldl (fun acc c1 =>
        if !acc.ok then acc
        else if stab0.all fun p => decide (permBits p m c1 ≤ c1) then
          let cols2 := colsAfterC1 m a c0 c1 stab0 cols1
          let chunk := cdPrependCol c0 (cdPrependCol c1 (wordsDPFast cols2 (b - 2)))
          pushRaw m a auts doFin acc chunk
        else acc) st

def forbMaskF (m : ℕ) (degs : R8) (c0 : ℕ) : ℕ :=
  let d := 12 - m
  (List.range m).foldl (fun acc v =>
    if d ≤ degs.get v + (c0.testBit v).toNat then fsO acc (fsSL 1 v) else acc) 0

def forbMask2F (m : ℕ) (degs : R8) (c0 c1 : ℕ) : ℕ :=
  let d := 12 - m
  (List.range m).foldl (fun acc v =>
    if d ≤ degs.get v + (c0.testBit v).toNat + (c1.testBit v).toNat then fsO acc (fsSL 1 v) else acc) 0

def colsAfterC0F (m : ℕ) (cs : List ℕ) (degs : R8) (c0 : ℕ) (auts : List (List ℕ)) : List ℕ :=
  let allA := (fsSL 1 m) - 1
  let f0 := forbMaskF m degs c0
  cs.filter fun c =>
    decide (c ≤ c0) && (fsL c f0 == 0) && (fsO c0 c != allA) &&
    auts.all fun p => decide (permBits p m c ≤ c0)

def colsAfterC1F (m : ℕ) (degs : R8) (c0 c1 : ℕ) (stab0 : List (List ℕ)) (cols1 : List ℕ) : List ℕ :=
  let allA := (fsSL 1 m) - 1
  let f1 := forbMask2F m degs c0 c1
  cols1.filter fun c =>
    decide (c ≤ c1) && (fsL c f1 == 0) && (fsO c1 c != allA) &&
    stab0.all fun p => decide (permBits p m c ≤ c1)

def processC0F (m a : ℕ) (cs : List ℕ) (degs : R8) (auts : List (List ℕ)) (doFin : Bool)
    (st : StreamState) (c0 : ℕ) : StreamState :=
  if !st.ok then st
  else
    let b := 12 - m
    let cols1 := colsAfterC0F m cs degs c0 auts
    if cols1.length ≤ splitThresh m then
      let chunk := cdPrependCol c0 (wordsDPFast cols1 (b - 1))
      pushRaw m a auts doFin st chunk
    else
      let stab0 := auts.filter fun p => permBits p m c0 == c0
      cols1.foldl (fun acc c1 =>
        if !acc.ok then acc
        else if stab0.all fun p => decide (permBits p m c1 ≤ c1) then
          let cols2 := colsAfterC1F m degs c0 c1 stab0 cols1
          let chunk := cdPrependCol c0 (cdPrependCol c1 (wordsDPFast cols2 (b - 2)))
          pushRaw m a auts doFin acc chunk
        else acc) st

theorem forbMaskF_eq {m a c0 : ℕ} (hm : m ≤ 8) :
    forbMaskF m (R8T.ofFn fun v => aDegF m a v) c0 = forbMask m a c0 := by
  unfold forbMaskF forbMask
  have hcongr : ∀ (l : List ℕ) (acc : ℕ), (∀ v ∈ l, v < m) →
      l.foldl (fun acc v => if 12 - m ≤ (R8T.ofFn fun u => aDegF m a u).get v + (c0.testBit v).toNat then fsO acc (fsSL 1 v) else acc) acc =
      l.foldl (fun acc v => if 12 - m ≤ aDegree m a v + (c0.testBit v).toNat then fsO acc (fsSL 1 v) else acc) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      have hx : x < m := hlt x List.mem_cons_self
      rw [R8T.get_ofFn _ (by omega), aDegF_eq hm]
      exact ih _ (fun v hv => hlt v (List.mem_cons_of_mem _ hv))
  exact hcongr (List.range m) 0 (fun v hv => List.mem_range.mp hv)

theorem forbMask2F_eq {m a c0 c1 : ℕ} (hm : m ≤ 8) :
    forbMask2F m (R8T.ofFn fun v => aDegF m a v) c0 c1 = forbMask2 m a c0 c1 := by
  unfold forbMask2F forbMask2
  have hcongr : ∀ (l : List ℕ) (acc : ℕ), (∀ v ∈ l, v < m) →
      l.foldl (fun acc v => if 12 - m ≤ (R8T.ofFn fun u => aDegF m a u).get v + (c0.testBit v).toNat + (c1.testBit v).toNat then fsO acc (fsSL 1 v) else acc) acc =
      l.foldl (fun acc v => if 12 - m ≤ aDegree m a v + (c0.testBit v).toNat + (c1.testBit v).toNat then fsO acc (fsSL 1 v) else acc) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      have hx : x < m := hlt x List.mem_cons_self
      rw [R8T.get_ofFn _ (by omega), aDegF_eq hm]
      exact ih _ (fun v hv => hlt v (List.mem_cons_of_mem _ hv))
  exact hcongr (List.range m) 0 (fun v hv => List.mem_range.mp hv)

private theorem processC0F_eq {m a : ℕ} (hm : m ≤ 8) (auts : List (List ℕ)) (doFin : Bool) :
    processC0F m a (choicesFast m a) (R8T.ofFn fun v => aDegF m a v) auts doFin =
      processC0 m a auts doFin := by
  funext st c0
  unfold processC0F processC0
  have h1 : colsAfterC0F m (choicesFast m a) (R8T.ofFn fun v => aDegF m a v) c0 auts =
      colsAfterC0 m a c0 auts := by
    unfold colsAfterC0F colsAfterC0; rw [choicesFast_eq hm, forbMaskF_eq hm]
  have h2 (c1 : ℕ) (stab0 : List (List ℕ)) (cols1 : List ℕ) :
      colsAfterC1F m (R8T.ofFn fun v => aDegF m a v) c0 c1 stab0 cols1 =
        colsAfterC1 m a c0 c1 stab0 cols1 := by
    unfold colsAfterC1F colsAfterC1; rw [forbMask2F_eq hm]
  simp only [h1, h2]

def runC0ListWith (m a : ℕ) (cs : List ℕ) (auts : List (List ℕ)) (useExtra : Bool) (c0s : List ℕ) : GDeck × Bool :=
  if !auts.all (autValid m a) then (GDeck.empty, false)
  else
    let degs : R8 := R8T.ofFn fun v => aDegF m a v
    let st := c0s.foldl (processC0F m a cs degs auts true) StreamState.init
    flushAll m a auts useExtra st

def runC0List (m a : ℕ) (auts : List (List ℕ)) (useExtra : Bool) (c0s : List ℕ) : GDeck × Bool :=
  runC0ListWith m a (choicesFast m a) auts useExtra c0s

def runC0Slice (m a : ℕ) (auts : List (List ℕ)) (useExtra : Bool) (lo hi : ℕ) : GDeck × Bool :=
  let cs := choicesFast m a
  runC0ListWith m a cs auts useExtra (((validC0sWith m cs auts).drop lo).take (hi - lo))

def collectMidC0ListWith (m a : ℕ) (cs : List ℕ) (auts : List (List ℕ)) (c0s : List ℕ) : GDeck × Bool :=
  if !auts.all (autValid m a) then (GDeck.empty, false)
  else
    let degs : R8 := R8T.ofFn fun v => aDegF m a v
    let st := c0s.foldl (processC0F m a cs degs auts false) StreamState.init
    flushAllMid m a auts st

def collectMidC0List (m a : ℕ) (auts : List (List ℕ)) (c0s : List ℕ) : GDeck × Bool :=
  collectMidC0ListWith m a (choicesFast m a) auts c0s

def collectMidSlice (m a : ℕ) (auts : List (List ℕ)) (lo hi : ℕ) : GDeck × Bool :=
  let cs := choicesFast m a
  collectMidC0ListWith m a cs auts (((validC0sWith m cs auts).drop lo).take (hi - lo))

private theorem foldl_forb_tb (P : ℕ → Bool) :
    ∀ (l : List ℕ) (acc v : ℕ),
      (l.foldl (fun a u => if P u then fsO a (fsSL 1 u) else a) acc).testBit v =
        (acc.testBit v || (l.contains v && P v))
  | [], acc, v => by simp
  | x :: xs, acc, v => by
    simp only [List.foldl_cons, List.contains_cons]
    rw [foldl_forb_tb P xs]
    by_cases hvx : v = x
    · subst hvx
      simp only [beq_self_eq_true, Bool.true_or]
      cases P v
      · simp
      · simp only [ite_true]; rw [natLor_tb, one_shl_tb]; simp
    · have hne : (v == x) = false := beq_eq_false_iff_ne.mpr hvx
      simp only [hne, Bool.false_or]
      cases P x
      · simp
      · simp only [ite_true]; rw [natLor_tb, one_shl_tb]; simp [hvx]

private theorem forbMask_tb (m a c0 v : ℕ) :
    (forbMask m a c0).testBit v = (decide (v < m) && decide (12 - m ≤ aDegree m a v + (c0.testBit v).toNat)) := by
  unfold forbMask
  have h := foldl_forb_tb (fun u => decide (12 - m ≤ aDegree m a u + (c0.testBit u).toNat)) (List.range m) 0 v
  simpa [List.contains_iff_mem] using h

private theorem forbMask2_tb (m a c0 c1 v : ℕ) :
    (forbMask2 m a c0 c1).testBit v =
      (decide (v < m) && decide (12 - m ≤ aDegree m a v + (c0.testBit v).toNat + (c1.testBit v).toNat)) := by
  unfold forbMask2
  have h := foldl_forb_tb (fun u => decide (12 - m ≤ aDegree m a u + (c0.testBit u).toNat + (c1.testBit u).toNat)) (List.range m) 0 v
  simpa [List.contains_iff_mem] using h

theorem graph_bCols {G : SimpleGraph V} {m a : ℕ}
    (hm : m ≤ 8) (hg : Good G) (hn : Normal G m) (ha : KnownA G m a) :
    ∃ f : ℕ → ℕ,
      (∀ j < 12 - m, f j ∈ choices m a) ∧
      (∀ j < 12 - m, f j < 2 ^ m) ∧
      (∀ i j, i < j → j < 12 - m → f j ≤ f i) ∧
      (∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
        (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩) := by
  let smallAdj' (x : V) : Finset (Fin m) := univ.filter fun i : Fin m => G.Adj x ⟨i.val, by omega⟩
  let f : ℕ → ℕ := fun j => if hj : j < 12 - m then maskFor (smallAdj' ⟨m + j, by omega⟩) else 0
  have he : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩ := by
    intro u hu j hj
    dsimp only [f]
    rw [dite_eq_left hj, ← mem_bitSet (n := m) (i := ⟨u, hu⟩), bitSet_maskFor, cvr_comm]
    simp only [smallAdj', mem_filter, mem_univ, true_and, Cvr]
    rw [or_iff_right (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
  have hmem : ∀ j < 12 - m, f j ∈ choices m a := by
    intro j hj
    let bV : V := ⟨m + j, by omega⟩
    dsimp only [f]
    rw [dite_eq_left hj, choices, List.mem_reverse, List.mem_filter, List.mem_range]
    refine ⟨maskFor_lt _, ?_⟩
    rw [choiceTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rw [maskCard, bitSet_maskFor]
      have hnb : G.Adj 12 bV := ((hn.root bV).mpr (by change m ≤ m + j; omega)).resolve_left
        (fun e => by have := congrArg Fin.val e; dsimp [bV] at this; omega)
      let eEmb : Fin m ↪ V := Fin.castLEEmb (by show m ≤ 13; omega)
      have hs : (smallAdj' bV).map eEmb ⊂ neighbors G bV := by
        constructor
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
          exact mem_neighbors.mpr (mem_filter.mp hi).2
        · intro hsub
          obtain ⟨i, _, hi12⟩ := mem_map.mp (hsub (mem_neighbors.mpr hnb.symm))
          have hv := congrArg Fin.val hi12; dsimp [eEmb] at hv; omega
      have hlt := card_lt_card hs
      rw [card_map] at hlt
      exact hlt.trans_le (hn.cap bV)
    · intro i hi
      have hmi := List.mem_range.mp hi
      let xV : V := ⟨i, by omega⟩
      rw [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true]
      constructor
      · by_cases hbit : (maskFor (smallAdj' bV)).testBit i = true
        · right
          have hmemS : (⟨i, hmi⟩ : Fin m) ∈ smallAdj' bV := by
            rw [← bitSet_maskFor (smallAdj' bV), mem_bitSet]; exact hbit
          have hadj : G.Adj xV bV := (mem_filter.mp hmemS).2.symm
          rw [decide_eq_true_eq]
          let SA : Finset V := (neighbors G xV).filter fun y => y.val < m
          have hcA : aDegree m a i = SA.card := by
            unfold aDegree
            refine Finset.card_bij (fun y _ => (⟨y.val, y.isLt.trans_le (by omega)⟩ : V)) ?_ ?_ ?_
            · intro y hy
              obtain ⟨hne, hcell⟩ := (mem_filter.mp hy).2
              let yV : V := ⟨y.val, y.isLt.trans_le (by omega)⟩
              have hcv : Cvr G xV yV := (ha.aCell_iff (x := xV) (y := yV) hmi y.isLt).mp hcell
              exact mem_filter.mpr ⟨mem_neighbors.mpr (hcv.resolve_left (fun e => hne (congrArg Fin.val e))), y.isLt⟩
            · intro y1 _ y2 _ heq; exact Fin.ext (congrArg (fun z : V => z.val) heq)
            · intro v hv
              obtain ⟨hvn, hvm⟩ := mem_filter.mp hv
              have hadj' : G.Adj xV v := mem_neighbors.mp hvn
              refine ⟨⟨v.val, hvm⟩, mem_filter.mpr ⟨mem_univ _, fun heq => hadj'.ne (Fin.ext heq), ?_⟩, Fin.ext rfl⟩
              exact (ha.aCell_iff (x := xV) (y := v) hmi hvm).mpr (Or.inr hadj')
          have hss : SA ⊂ neighbors G xV := by
            constructor
            · exact filter_subset _ _
            · intro hsub
              have hbA := (mem_filter.mp (hsub (mem_neighbors.mpr hadj))).2
              dsimp [bV] at hbA; omega
          rw [hcA]
          exact (card_lt_card hss).trans_le (hn.cap xV)
        · left; rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hbit
      · obtain ⟨t, ht12, htb, htx⟩ := hg.1 12 bV xV
        have htm : t.val < m := lt_of_not_ge fun hge => ht12 ((hn.root t).mpr hge)
        refine ⟨t.val, List.mem_range.mpr htm, ?_⟩
        have h1 : aCell a i t.val = false := Bool.eq_false_iff.mpr fun hc => htx ((ha.aCell_iff (x := xV) (y := t) hmi htm).mp hc)
        have h2 : (maskFor (smallAdj' bV)).testBit t.val = false := Bool.eq_false_iff.mpr fun hc => by
          have hmemS : (⟨t.val, htm⟩ : Fin m) ∈ smallAdj' bV := by
            rw [← bitSet_maskFor (smallAdj' bV), mem_bitSet]; exact hc
          exact htb (Or.inr (mem_filter.mp hmemS).2)
        simp only [h1, Bool.not_false, Bool.true_and, Bool.not_eq_true']
        exact h2
  have hlt : ∀ j < 12 - m, f j < 2 ^ m := fun j hj => by
    dsimp only [f]; rw [dite_eq_left hj]; exact maskFor_lt _
  exact ⟨f, hmem, hlt, matrixSorted_of_normal hn f he hlt, he⟩

theorem coversDP_to_presentCols {G : SimpleGraph V} {m : ℕ} {D : CDeck} {f : ℕ → ℕ}
    (hm : m ≤ 8) (hcov : CoversDP m (12 - m) D f)
    (hf : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩) :
    PresentCols G m D := by
  obtain ⟨h, hh, hc⟩ := hcov
  refine ⟨h, hh, fun i j hi hj hj' => ?_⟩
  rw [hc i.val hi (j.val - m) (by omega)]
  have h1 := hf i.val hi (j.val - m) (by omega)
  have hj_eq : (⟨m + (j.val - m), by omega⟩ : V) = j := Fin.ext (by change m + (j.val - m) = j.val; omega)
  rw [hj_eq] at h1
  exact h1

private theorem count_ge_two_of_bits (n : ℕ) (P : ℕ → Bool) {j1 j2 : ℕ}
    (h1 : j1 < n) (h2 : j2 < n) (hne : j1 ≠ j2) (hp1 : P j1 = true) (hp2 : P j2 = true) :
    2 ≤ ((List.range n).filter P).length := by
  have hnd : ((List.range n).filter P).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : ({j1, j2} : Finset ℕ) ⊆ ((List.range n).filter P).toFinset := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx2
    · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr h1, hp1⟩)
    · rw [mem_singleton.mp hx2]
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr h2, hp2⟩)
  have hle := card_le_card hsub
  rw [card_pair hne] at hle
  exact hle

private theorem count_ge_three_of_bits (n : ℕ) (P : ℕ → Bool) {j1 j2 j3 : ℕ}
    (h1 : j1 < n) (h2 : j2 < n) (h3 : j3 < n) (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (hp1 : P j1 = true) (hp2 : P j2 = true) (hp3 : P j3 = true) :
    3 ≤ ((List.range n).filter P).length := by
  have hnd : ((List.range n).filter P).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : ({j1, j2, j3} : Finset ℕ) ⊆ ((List.range n).filter P).toFinset := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx2
    · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr h1, hp1⟩)
    · rcases mem_insert.mp hx2 with rfl | hx3
      · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr h2, hp2⟩)
      · rw [mem_singleton.mp hx3]
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr h3, hp3⟩)
  have hle := card_le_card hsub
  have hc : ({j1, j2, j3} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  rw [hc] at hle
  exact hle

private theorem count_ge_one_of_bit (n : ℕ) (P : ℕ → Bool) {j1 : ℕ}
    (h1 : j1 < n) (hp1 : P j1 = true) :
    1 ≤ ((List.range n).filter P).length := by
  have hmem : j1 ∈ (List.range n).filter P := List.mem_filter.mpr ⟨List.mem_range.mpr h1, hp1⟩
  exact List.length_pos_of_mem hmem

theorem cols_mem_afterC0 {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {f : ℕ → ℕ}
    (hhi : m ≤ 8) (hg : Good G) (hn : Normal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (hmem : ∀ j < 12 - m, f j ∈ choices m a)
    (hflt : ∀ j < 12 - m, f j < 2 ^ m)
    (hord : ∀ i j, i < j → j < 12 - m → f j ≤ f i)
    (hfc : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩) :
    ∀ j, 1 ≤ j → j < 12 - m → f j ∈ colsAfterC0 m a (f 0) auts := by
  intro j hj1 hj
  rw [colsAfterC0, List.mem_filter]
  refine ⟨hmem j hj, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, List.all_eq_true]
  refine ⟨⟨⟨hord 0 j (by omega) hj, ?_⟩, pair_not_allA hhi hg hn f hfc (by omega) hj⟩, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro v
    rw [natLand_tb, Nat.zero_testBit, forbMask_tb]
    by_cases hvm : v < m
    · by_cases hbit : (f j).testBit v = true
      · simp only [hbit, hvm, decide_true, Bool.true_and]
        rw [decide_eq_false]
        have hbd := degA_bound hhi hn ha f hfc hvm
        cases h0 : (f 0).testBit v
        · have hge1 := count_ge_one_of_bit (12 - m) (fun t => (f t).testBit v) hj hbit
          simp only [Bool.toNat_false, Nat.add_zero]; omega
        · have hge2 := count_ge_two_of_bits (12 - m) (fun t => (f t).testBit v) (by omega) hj (by omega) h0 hbit
          simp only [Bool.toNat_true]; omega
      · have hbf : (f j).testBit v = false := Bool.eq_false_iff.mpr hbit
        simp [hbf]
    · simp [hvm]
  · intro p hp
    exact aut_col_le hhi hn ha (List.all_eq_true.mp hauts p hp) f hfc hflt j hj

theorem cols_mem_afterC1 {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {f : ℕ → ℕ}
    (hhi : m ≤ 8) (hg : Good G) (hn : Normal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (hmem : ∀ j < 12 - m, f j ∈ choices m a)
    (hflt : ∀ j < 12 - m, f j < 2 ^ m)
    (hord : ∀ i j, i < j → j < 12 - m → f j ≤ f i)
    (hfc : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩) :
    let cols1 := colsAfterC0 m a (f 0) auts
    let stab0 := auts.filter fun p => permBits p m (f 0) == f 0
    ∀ j, 2 ≤ j → j < 12 - m → f j ∈ colsAfterC1 m a (f 0) (f 1) stab0 cols1 := by
  intro cols1 stab0 j hj2 hj
  rw [colsAfterC1, List.mem_filter]
  refine ⟨cols_mem_afterC0 hhi hg hn ha hauts hmem hflt hord hfc j (by omega) hj, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, List.all_eq_true]
  refine ⟨⟨⟨hord 1 j (by omega) hj, ?_⟩, pair_not_allA hhi hg hn f hfc (by omega) hj⟩, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro v
    rw [natLand_tb, Nat.zero_testBit, forbMask2_tb]
    by_cases hvm : v < m
    · by_cases hbit : (f j).testBit v = true
      · simp only [hbit, hvm, decide_true, Bool.true_and]
        rw [decide_eq_false]
        have hbd := degA_bound hhi hn ha f hfc hvm
        cases h0 : (f 0).testBit v <;> cases h1 : (f 1).testBit v
        · have := count_ge_one_of_bit (12 - m) (fun t => (f t).testBit v) hj hbit
          simp only [Bool.toNat_false, Nat.add_zero]; omega
        · have := count_ge_two_of_bits (12 - m) (fun t => (f t).testBit v) (by omega) hj (by omega) h1 hbit
          simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]; omega
        · have := count_ge_two_of_bits (12 - m) (fun t => (f t).testBit v) (by omega) hj (by omega) h0 hbit
          simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]; omega
        · have := count_ge_three_of_bits (12 - m) (fun t => (f t).testBit v) (by omega) (by omega) hj (by decide) (by omega) (by omega) h0 h1 hbit
          simp only [Bool.toNat_true]; omega
      · have hbf : (f j).testBit v = false := Bool.eq_false_iff.mpr hbit
        simp [hbf]
    · simp [hvm]
  · intro p hp
    obtain ⟨hpA, hstab⟩ := List.mem_filter.mp hp
    rw [beq_iff_eq] at hstab
    exact stab_col_le hhi hn ha (List.all_eq_true.mp hauts p hpA) f hfc hflt hstab j (by omega) hj

private theorem processC0_ok_imp (m a : ℕ) (auts : List (List ℕ)) (doFin : Bool) (st : StreamState) (c0 : ℕ)
    (h : (processC0 m a auts doFin st c0).ok = true) : st.ok = true := by
  unfold processC0 at h
  by_cases hok : st.ok = true
  · exact hok
  · have hf : st.ok = false := Bool.eq_false_iff.mpr hok
    simp [hf] at h

theorem pushRaw_noLeaves (m a : ℕ) (auts : List (List ℕ)) (st : StreamState) (chunk : CDeck)
    (hnoL : st.leaves = []) : (pushRaw m a auts false st chunk).leaves = [] := by
  unfold pushRaw; split
  · exact hnoL
  · dsimp only; split
    · exact (flushQ_leaves_false m a auts _).trans hnoL
    · exact hnoL

private theorem processC0_noLeaves (m a : ℕ) (auts : List (List ℕ)) (st : StreamState) (c0 : ℕ)
    (hnoL : st.leaves = []) : (processC0 m a auts false st c0).leaves = [] := by
  unfold processC0; split
  · exact hnoL
  · dsimp only; split
    · exact pushRaw_noLeaves m a auts st _ hnoL
    · have hfold : ∀ (l : List ℕ) (acc : StreamState), acc.leaves = [] →
          (l.foldl (fun s c1 =>
            if !s.ok then s
            else if (auts.filter fun p => permBits p m c0 == c0).all fun p => decide (permBits p m c1 ≤ c1) then
              pushRaw m a auts false s (cdPrependCol c0 (cdPrependCol c1
                (wordsDPFast (colsAfterC1 m a c0 c1 (auts.filter fun p => permBits p m c0 == c0) (colsAfterC0 m a c0 auts)) (12 - m - 2))))
            else s) acc).leaves = [] := by
        intro l
        induction l with
        | nil => intro acc h; exact h
        | cons c1 rest ih =>
          intro acc h
          simp only [List.foldl_cons]
          apply ih
          split
          · exact h
          · split
            · exact pushRaw_noLeaves m a auts acc _ h
            · exact h
      exact hfold _ st hnoL

private theorem processC0_preserves {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {doFin : Bool}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (st : StreamState) (c0 : ℕ)
    (hinv : StreamInv G m st) (hok : (processC0 m a auts doFin st c0).ok = true) :
    StreamInv G m (processC0 m a auts doFin st c0) := by
  have hst : st.ok = true := processC0_ok_imp m a auts doFin st c0 hok
  unfold processC0 at hok ⊢
  simp only [hst, Bool.not_true, Bool.false_eq_true, ite_false] at hok ⊢
  by_cases hle : (colsAfterC0 m a c0 auts).length ≤ splitThresh m
  · rw [ite_eq_left hle] at hok ⊢
    exact pushRaw_inv hlo hhi hg hs ha hauts (Or.inl hinv) hok
  · rw [ite_eq_right hle] at hok ⊢
    set cols1 := colsAfterC0 m a c0 auts
    set stab0 := auts.filter fun p => permBits p m c0 == c0
    have hfold : ∀ (l : List ℕ) (acc : StreamState),
        StreamInv G m acc →
        (l.foldl (fun s c1 =>
          if !s.ok then s
          else if stab0.all fun p => decide (permBits p m c1 ≤ c1) then
            pushRaw m a auts doFin s (cdPrependCol c0 (cdPrependCol c1
              (wordsDPFast (colsAfterC1 m a c0 c1 stab0 cols1) (12 - m - 2))))
          else s) acc).ok = true →
        StreamInv G m (l.foldl (fun s c1 =>
          if !s.ok then s
          else if stab0.all fun p => decide (permBits p m c1 ≤ c1) then
            pushRaw m a auts doFin s (cdPrependCol c0 (cdPrependCol c1
              (wordsDPFast (colsAfterC1 m a c0 c1 stab0 cols1) (12 - m - 2))))
          else s) acc) := by
      intro l
      induction l with
      | nil => intro acc hi _; exact hi
      | cons c1 rest ih =>
        intro acc hi hfoldok
        simp only [List.foldl_cons] at hfoldok ⊢
        have hstep_ok : ∀ (s : StreamState),
            (rest.foldl (fun s c1 =>
              if !s.ok then s
              else if stab0.all fun p => decide (permBits p m c1 ≤ c1) then
                pushRaw m a auts doFin s (cdPrependCol c0 (cdPrependCol c1
                  (wordsDPFast (colsAfterC1 m a c0 c1 stab0 cols1) (12 - m - 2))))
              else s) s).ok = true → s.ok = true := by
          clear ih hi hfoldok acc c1
          induction rest with
          | nil => intro s hs; exact hs
          | cons y ys ihy =>
            intro s hs
            simp only [List.foldl_cons] at hs
            have h1 := ihy _ hs
            by_cases hsok : s.ok = true
            · exact hsok
            · have hsf : s.ok = false := Bool.eq_false_iff.mpr hsok
              simp [hsf] at h1
        have h1ok := hstep_ok _ hfoldok
        apply ih _ _ hfoldok
        by_cases haok : acc.ok = true
        · simp only [haok, Bool.not_true, Bool.false_eq_true, ite_false] at h1ok ⊢
          by_cases hst1 : (stab0.all fun p => decide (permBits p m c1 ≤ c1)) = true
          · rw [ite_eq_left hst1] at h1ok ⊢
            exact pushRaw_inv hlo hhi hg hs ha hauts (Or.inl hi) h1ok
          · rw [ite_eq_right hst1]; exact hi
        · have haf : acc.ok = false := Bool.eq_false_iff.mpr haok
          simp [haf] at h1ok
    exact hfold cols1 st hinv hok

private theorem processC0_hits {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {doFin : Bool}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (f : ℕ → ℕ)
    (hmem : ∀ j < 12 - m, f j ∈ choices m a)
    (hflt : ∀ j < 12 - m, f j < 2 ^ m)
    (hord : ∀ i j, i < j → j < 12 - m → f j ≤ f i)
    (hfc : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩)
    (st : StreamState) (hok : (processC0 m a auts doFin st (f 0)).ok = true) :
    StreamInv G m (processC0 m a auts doFin st (f 0)) := by
  have hst : st.ok = true := processC0_ok_imp m a auts doFin st (f 0) hok
  unfold processC0 at hok ⊢
  simp only [hst, Bool.not_true, Bool.false_eq_true, ite_false] at hok ⊢
  set cols1 := colsAfterC0 m a (f 0) auts
  have hcols1_sort : cols1.Pairwise (· > ·) := (choices_sorted m a).filter _
  have hcols1_mem := cols_mem_afterC0 hhi hg hs.toNormal ha hauts hmem hflt hord hfc
  by_cases hle : cols1.length ≤ splitThresh m
  · rw [ite_eq_left hle] at hok ⊢
    have hne1 : cols1 ≠ [] := fun h0 => by
      have hm1 : f 1 ∈ cols1 := hcols1_mem 1 (by decide) (by omega)
      rw [h0] at hm1; exact List.not_mem_nil hm1
    have hcov1 : CoversDP m (12 - m - 1) (wordsDPFast cols1 (12 - m - 1)) (fun j => f (j + 1)) :=
      wordsDPFast_covers hhi (by omega) hcols1_sort (fun j hj => hcols1_mem (j + 1) (by omega) (by omega))
        (fun i j hij hj => hord (i + 1) (j + 1) (by omega) (by omega)) hne1
    have hcov0 : CoversDP m (12 - m) (cdPrependCol (f 0) (wordsDPFast cols1 (12 - m - 1))) f :=
      CoversDP.prependCol hhi (by omega) rfl (by omega) hcov1
    exact pushRaw_inv hlo hhi hg hs ha hauts (Or.inr (coversDP_to_presentCols hhi hcov0 hfc)) hok
  · rw [ite_eq_right hle] at hok ⊢
    set stab0 := auts.filter fun p => permBits p m (f 0) == f 0
    have hf1_mem : f 1 ∈ cols1 := hcols1_mem 1 (by decide) (by omega)
    have hf1_stab : (stab0.all fun p => decide (permBits p m (f 1) ≤ f 1)) = true := by
      rw [List.all_eq_true]
      intro p hp
      obtain ⟨hpA, hst0⟩ := List.mem_filter.mp hp
      rw [beq_iff_eq] at hst0
      exact decide_eq_true (stab_col_le hhi hs.toNormal ha (List.all_eq_true.mp hauts p hpA) f hfc hflt hst0 1 le_rfl (by omega))
    have hcols2_sort : (colsAfterC1 m a (f 0) (f 1) stab0 cols1).Pairwise (· > ·) := hcols1_sort.filter _
    have hcols2_mem := cols_mem_afterC1 hhi hg hs.toNormal ha hauts hmem hflt hord hfc
    have hne2 : colsAfterC1 m a (f 0) (f 1) stab0 cols1 ≠ [] := fun h0 => by
      have hm2 := hcols2_mem 2 le_rfl (by omega)
      rw [h0] at hm2; exact List.not_mem_nil hm2
    have hcov2 : CoversDP m (12 - m - 2) (wordsDPFast (colsAfterC1 m a (f 0) (f 1) stab0 cols1) (12 - m - 2)) (fun j => f (j + 2)) :=
      wordsDPFast_covers hhi (by omega) hcols2_sort (fun j hj => hcols2_mem (j + 2) (by omega) (by omega))
        (fun i j hij hj => hord (i + 2) (j + 2) (by omega) (by omega)) hne2
    have hcov1 : CoversDP m (12 - m - 1) (cdPrependCol (f 1)
        (wordsDPFast (colsAfterC1 m a (f 0) (f 1) stab0 cols1) (12 - m - 2))) (fun j => f (j + 1)) :=
      CoversDP.prependCol hhi (by omega) rfl (by omega) (by simpa [show 12 - m - 1 - 1 = 12 - m - 2 by omega] using hcov2)
    have hcov0 : CoversDP m (12 - m) (cdPrependCol (f 0) (cdPrependCol (f 1)
        (wordsDPFast (colsAfterC1 m a (f 0) (f 1) stab0 cols1) (12 - m - 2)))) f :=
      CoversDP.prependCol hhi (by omega) rfl (by omega) hcov1
    have hpres_f1 : PresentCols G m (cdPrependCol (f 0) (cdPrependCol (f 1)
        (wordsDPFast (colsAfterC1 m a (f 0) (f 1) stab0 cols1) (12 - m - 2)))) :=
      coversDP_to_presentCols hhi hcov0 hfc
    let step (s : StreamState) (c1 : ℕ) : StreamState :=
      if !s.ok then s
      else if stab0.all fun p => decide (permBits p m c1 ≤ c1) then
        pushRaw m a auts doFin s (cdPrependCol (f 0) (cdPrependCol c1
          (wordsDPFast (colsAfterC1 m a (f 0) c1 stab0 cols1) (12 - m - 2))))
      else s
    have hstep_ok : ∀ (l : List ℕ) (s : StreamState), (l.foldl step s).ok = true → s.ok = true := by
      intro l
      induction l with
      | nil => intro s hs; exact hs
      | cons y ys ih =>
        intro s hs
        simp only [List.foldl_cons] at hs
        have h1 := ih _ hs
        by_cases h2 : s.ok = true
        · exact h2
        · have hf : s.ok = false := Bool.eq_false_iff.mpr h2
          simp [step, hf] at h1
    have hfold : ∀ (l : List ℕ) (acc : StreamState),
        (StreamInv G m acc ∨ f 1 ∈ l) →
        (l.foldl step acc).ok = true →
        StreamInv G m (l.foldl step acc) := by
      intro l
      induction l with
      | nil =>
        intro acc hor _
        exact hor.resolve_right List.not_mem_nil
      | cons c1 rest ih =>
        intro acc hor hfoldok
        simp only [List.foldl_cons] at hfoldok ⊢
        have h1ok := hstep_ok rest _ hfoldok
        have haok : acc.ok = true := by
          by_cases h : acc.ok = true
          · exact h
          · have hf : acc.ok = false := Bool.eq_false_iff.mpr h
            simp [step, hf] at h1ok
        apply ih _ _ hfoldok
        rcases hor with hinv | hmem1
        · left
          dsimp only [step] at h1ok ⊢
          simp only [haok, Bool.not_true, Bool.false_eq_true, ite_false] at h1ok ⊢
          by_cases hst1 : (stab0.all fun p => decide (permBits p m c1 ≤ c1)) = true
          · rw [ite_eq_left hst1] at h1ok ⊢
            exact pushRaw_inv hlo hhi hg hs ha hauts (Or.inl hinv) h1ok
          · rw [ite_eq_right hst1]; exact hinv
        · rcases List.mem_cons.mp hmem1 with rfl | hrest
          · left
            dsimp only [step] at h1ok ⊢
            simp only [haok, hf1_stab, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h1ok ⊢
            exact pushRaw_inv hlo hhi hg hs ha hauts (Or.inr hpres_f1) h1ok
          · right; exact hrest
    exact hfold cols1 st (Or.inr hf1_mem) hok

private theorem foldl_processC0_inv {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {doFin : Bool}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (f : ℕ → ℕ)
    (hmem : ∀ j < 12 - m, f j ∈ choices m a)
    (hflt : ∀ j < 12 - m, f j < 2 ^ m)
    (hord : ∀ i j, i < j → j < 12 - m → f j ≤ f i)
    (hfc : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩) :
    ∀ (l : List ℕ) (acc : StreamState),
      (StreamInv G m acc ∨ f 0 ∈ l) →
      (l.foldl (processC0 m a auts doFin) acc).ok = true →
      StreamInv G m (l.foldl (processC0 m a auts doFin) acc) := by
  have hfold_ok : ∀ (l : List ℕ) (s : StreamState),
      (l.foldl (processC0 m a auts doFin) s).ok = true → s.ok = true := by
    intro l
    induction l with
    | nil => intro s hs; exact hs
    | cons y ys ih =>
      intro s hs
      simp only [List.foldl_cons] at hs
      exact processC0_ok_imp m a auts doFin s y (ih _ hs)
  intro l
  induction l with
  | nil => intro acc hor _; exact hor.resolve_right List.not_mem_nil
  | cons c0 rest ih =>
    intro acc hor hok
    simp only [List.foldl_cons] at hok ⊢
    have h1ok := hfold_ok rest _ hok
    apply ih _ _ hok
    rcases hor with hinv | hmem0
    · left; exact processC0_preserves hlo hhi hg hs ha hauts acc c0 hinv h1ok
    · rcases List.mem_cons.mp hmem0 with rfl | hrest
      · left; exact processC0_hits hlo hhi hg hs ha hauts f hmem hflt hord hfc acc h1ok
      · right; exact hrest

theorem runC0List_present {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {useExtra : Bool} {c0s : List ℕ}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hinc : ∀ f : ℕ → ℕ,
      (∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
        (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩) →
      (∀ j < 12 - m, f j < 2 ^ m) → f 0 ∈ c0s)
    (hv : (runC0List m a auts useExtra c0s).2 = true) :
    PresentG G 11 (runC0List m a auts useExtra c0s).1 := by
  unfold runC0List runC0ListWith at hv ⊢
  dsimp only at hv ⊢
  rw [processC0F_eq hhi] at hv ⊢
  have hauts : auts.all (autValid m a) = true := by
    cases h : auts.all (autValid m a)
    · simp [h] at hv
    · rfl
  simp only [hauts, Bool.not_true, Bool.false_eq_true, ite_false] at hv ⊢
  obtain ⟨f, hmem, hflt, hord, hfc⟩ := graph_bCols hhi hg hs.toNormal ha
  have hf0 : f 0 ∈ c0s := hinc f hfc hflt
  have hst_ok : (c0s.foldl (processC0 m a auts true) StreamState.init).ok = true := by
    unfold flushAll at hv
    dsimp only at hv
    set s1 := flushQ m a auts true (c0s.foldl (processC0 m a auts true) StreamState.init)
    set s2 := flushM m a auts true s1
    set s3 := flushF m s2
    have hs3 : s3.ok = true := by
      cases h : s3.ok
      · simp [h] at hv
      · rfl
    exact flushQ_ok_imp m a auts true _ (flushM_ok_imp m a auts true s1 (flushF_ok_imp m s2 hs3))
  have hinv := foldl_processC0_inv hlo hhi hg hs ha hauts f hmem hflt hord hfc c0s StreamState.init (Or.inr hf0) hst_ok
  exact flushAll_present hlo hhi hg hs ha hauts hinv hv

theorem collectMidC0List_present {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {c0s : List ℕ}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hinc : ∀ f : ℕ → ℕ,
      (∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
        (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩) →
      (∀ j < 12 - m, f j < 2 ^ m) → f 0 ∈ c0s)
    (hv : (collectMidC0List m a auts c0s).2 = true) :
    PresentG G m (collectMidC0List m a auts c0s).1 := by
  unfold collectMidC0List collectMidC0ListWith at hv ⊢
  dsimp only at hv ⊢
  rw [processC0F_eq hhi] at hv ⊢
  have hauts : auts.all (autValid m a) = true := by
    cases h : auts.all (autValid m a)
    · simp [h] at hv
    · rfl
  simp only [hauts, Bool.not_true, Bool.false_eq_true, ite_false] at hv ⊢
  obtain ⟨f, hmem, hflt, hord, hfc⟩ := graph_bCols hhi hg hs.toNormal ha
  have hf0 : f 0 ∈ c0s := hinc f hfc hflt
  have hst_ok : (c0s.foldl (processC0 m a auts false) StreamState.init).ok = true := by
    unfold flushAllMid at hv
    dsimp only at hv
    set s1 := flushQ m a auts false (c0s.foldl (processC0 m a auts false) StreamState.init)
    set s2 := flushM m a auts false s1
    have hs2 : s2.ok = true := by
      cases h : s2.ok
      · simp [h] at hv
      · rfl
    exact flushQ_ok_imp m a auts false _ (flushM_ok_imp m a auts false s1 hs2)
  have hnoL : (c0s.foldl (processC0 m a auts false) StreamState.init).leaves = [] := by
    have hfold : ∀ (l : List ℕ) (acc : StreamState), acc.leaves = [] →
        (l.foldl (processC0 m a auts false) acc).leaves = [] := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons c0 rest ih =>
        intro acc h; simp only [List.foldl_cons]
        exact ih _ (processC0_noLeaves m a auts acc c0 h)
    exact hfold c0s StreamState.init rfl
  have hinv := foldl_processC0_inv hlo hhi hg hs ha hauts f hmem hflt hord hfc c0s StreamState.init (Or.inr hf0) hst_ok
  exact flushAllMid_present hlo hhi hg hs ha hauts hinv hnoL hv

theorem validC0_mem {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)}
    (hhi : m ≤ 8) (hg : Good G) (hn : Normal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (f : ℕ → ℕ)
    (hfc : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩)
    (hflt : ∀ j < 12 - m, f j < 2 ^ m) :
    f 0 ∈ validC0s m a auts := by
  obtain ⟨g, hgmem, hglt, _, hgfc⟩ := graph_bCols hhi hg hn ha
  have hfg : f 0 = g 0 := by
    apply Nat.eq_of_testBit_eq
    intro u
    by_cases hum : u < m
    · apply Bool.eq_iff_iff.mpr
      rw [hfc u hum 0 (by omega), hgfc u hum 0 (by omega)]
    · have h1 := Nat.testBit_eq_false_of_lt ((hflt 0 (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum)))
      have h2 := Nat.testBit_eq_false_of_lt ((hglt 0 (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum)))
      rw [h1, h2]
  rw [validC0s, validC0sWith, choicesFast_eq hhi, List.mem_filter]
  refine ⟨hfg ▸ hgmem 0 (by omega), ?_⟩
  rw [List.all_eq_true]
  intro p hp
  exact decide_eq_true (aut_col_le hhi hn ha (List.all_eq_true.mp hauts p hp) f hfc hflt 0 (by omega))

/-! # Pure-A root-witness elimination for dead m=8 seeds -/

def pureARootOKWith (m a : ℕ) (cs : List ℕ) : Bool :=
  let allA := (fsSL 1 m) - 1
  let aRows : R8 := R8T.ofFn fun i => aRowMask m a i
  !cs.isEmpty && (List.range m).all fun i =>
    let need := fsX allA (fsSL 1 i)
    let aa := (List.range m).any fun j =>
      !(aRows.get j).testBit i &&
      (List.range (j + 1)).any fun k =>
        !(aRows.get k).testBit i && (fsL (fsO (aRows.get j) (aRows.get k)) need == need)
    let ab := (List.range m).any fun k =>
      !(aRows.get k).testBit i &&
      let rem := fsL need (fsX allA (aRows.get k))
      cs.any fun c => !c.testBit i && (fsL c rem == rem)
    let bb := cs.any fun c1 =>
      !c1.testBit i && cs.any fun c2 =>
        !c2.testBit i && (fsL (fsO c1 c2) need == need)
    let rIn := (List.range m).any fun j =>
      (List.range (j + 1)).any fun k =>
        fsL (fsO (aRows.get i) (fsO (aRows.get j) (aRows.get k))) allA == allA
    aa || ab || bb || rIn

def pureARootOK (m a : ℕ) : Bool :=
  pureARootOKWith m a (choicesFast m a)

theorem pureARootOK_of_good {G : SimpleGraph V} {m a : ℕ}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hn : Normal G m) (ha : KnownA G m a) :
    pureARootOK m a = true := by
  obtain ⟨f, hmem, hflt, _, hfc⟩ := graph_bCols hhi hg hn ha
  unfold pureARootOK pureARootOKWith
  rw [choicesFast_eq hhi]
  dsimp only
  rw [Bool.and_eq_true]
  constructor
  · cases hcs : choices m a with
    | nil => exfalso; have h0 := hmem 0 (by omega); rw [hcs] at h0; cases h0
    | cons _ _ => rfl
  · rw [List.all_eq_true]
    intro i hi
    have him : i < m := List.mem_range.mp hi
    let vi : V := ⟨i, by omega⟩
    set allA := (fsSL 1 m) - 1
    set need := fsX allA (fsSL 1 i)
    set aRows : R8 := R8T.ofFn fun u => aRowMask m a u
    have haRow (u : ℕ) (hu : u < m) : aRows.get u = aRowMask m a u := R8T.get_ofFn _ (by omega)
    have haRow_cvr (u v : V) (hu : u.val < m) (hv : v.val < m) :
        (aRows.get u.val).testBit v.val = true ↔ Cvr G u v := by
      rw [haRow u.val hu, aRowMask_testBit, decide_eq_true hv, Bool.true_and]
      exact ha.aCell_iff hu hv
    have hallA_tb (x : ℕ) : allA.testBit x = decide (x < m) := by
      change (ones m).testBit x = decide (x < m)
      by_cases hx : x < m
      · rw [decide_eq_true hx]; exact ones_bit.mpr hx
      · rw [decide_eq_false hx]
        have hpow : ones m < 2 ^ m := by
          have := Nat.two_pow_pos m; unfold ones; rw [Nat.shiftLeft_eq, one_mul]; omega
        exact Nat.testBit_eq_false_of_lt (hpow.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hx)))
    have hneed_tb (x : ℕ) : need.testBit x = (decide (x < m) && decide (x ≠ i)) := by
      rw [show need = fsX allA (fsSL 1 i) from rfl, natXor_tb, hallA_tb, one_shl_tb]
      by_cases hxm : x < m <;> by_cases hxi : x = i
      · simp [hxi, him]
      · simp [hxm, hxi]
      · omega
      · simp [hxm, hxi]
    have hnot12 : ¬ Cvr G 12 vi := fun hc12 => (Nat.not_le_of_lt him) ((hn.root vi).mp hc12)
    rcases (edge_witness hg 12 vi).resolve_left hnot12 with ⟨j, k, hcov, hncov⟩ | ⟨j, k, hcov, hncov⟩
    · have hpair : ∃ u w : V, u.val < 12 ∧ w.val < 12 ∧ ¬ Cvr G u vi ∧ ¬ Cvr G w vi ∧
          ∀ x : V, x.val < m → x.val ≠ i → Cvr G u x ∨ Cvr G w x := by
        have hstep : ∀ x : V, x.val < m → x.val ≠ i → Cvr G j x ∨ Cvr G k x := fun x hxm hxi => by
          have hne : x ≠ vi := fun e => hxi (congrArg Fin.val e)
          have h12x : ¬ Cvr G 12 x := fun c => (Nat.not_le_of_lt hxm) ((hn.root x).mp c)
          exact (hcov x hne).resolve_left h12x
        have hnj : ¬ Cvr G j vi := fun c => hncov (Or.inr (Or.inl c))
        have hnk : ¬ Cvr G k vi := fun c => hncov (Or.inr (Or.inr c))
        by_cases hj12 : j.val < 12
        · by_cases hk12 : k.val < 12
          · exact ⟨j, k, hj12, hk12, hnj, hnk, hstep⟩
          · have hk_eq : k = 12 := Fin.ext (by omega); subst hk_eq
            refine ⟨j, j, hj12, hj12, hnj, hnj, fun x hxm hxi => ?_⟩
            have h12x : ¬ Cvr G 12 x := fun c => (Nat.not_le_of_lt hxm) ((hn.root x).mp c)
            exact (hstep x hxm hxi).elim Or.inl (fun h => (h12x h).elim)
        · have hj_eq : j = 12 := Fin.ext (by omega); subst hj_eq
          by_cases hk12 : k.val < 12
          · refine ⟨k, k, hk12, hk12, hnk, hnk, fun x hxm hxi => ?_⟩
            have h12x : ¬ Cvr G 12 x := fun c => (Nat.not_le_of_lt hxm) ((hn.root x).mp c)
            exact (hstep x hxm hxi).elim (fun h => (h12x h).elim) Or.inl
          · exfalso
            have hk_eq : k = 12 := Fin.ext (by omega); subst hk_eq
            let x0 : V := if i = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
            have hx0m : x0.val < m := by by_cases hi0 : i = 0 <;> simp [x0, hi0] <;> omega
            have hne : x0.val ≠ i := by by_cases hi0 : i = 0; simp [x0, hi0]; simp [x0, hi0]; omega
            have h12x : ¬ Cvr G 12 x0 := fun c => (Nat.not_le_of_lt hx0m) ((hn.root x0).mp c)
            rcases hstep x0 hx0m hne with h1 | h2 <;> exact h12x ‹_›
      obtain ⟨u, w, hu12, hw12, hnu, hnw, hux⟩ := hpair
      simp only [Bool.or_eq_true]
      by_cases huA : u.val < m
      · by_cases hwA : w.val < m
        · left; left; left
          have hcheck (p1 p2 : V) (hp1 : p1.val < m) (hp2 : p2.val < m) (hle : p2.val ≤ p1.val)
              (hn1 : ¬ Cvr G p1 vi) (hn2 : ¬ Cvr G p2 vi)
              (hcov12 : ∀ x : V, x.val < m → x.val ≠ i → Cvr G p1 x ∨ Cvr G p2 x) :
              ((List.range m).any fun jj => !(aRows.get jj).testBit i &&
                (List.range (jj + 1)).any fun kk => !(aRows.get kk).testBit i &&
                  (fsL (fsO (aRows.get jj) (aRows.get kk)) need == need)) = true := by
            rw [List.any_eq_true]
            refine ⟨p1.val, List.mem_range.mpr hp1, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
            · rw [Bool.eq_false_iff.mpr fun ht => hn1 ((haRow_cvr p1 vi hp1 him).mp ht)]; rfl
            · rw [List.any_eq_true]
              refine ⟨p2.val, List.mem_range.mpr (Nat.lt_succ_of_le hle), Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
              · rw [Bool.eq_false_iff.mpr fun ht => hn2 ((haRow_cvr p2 vi hp2 him).mp ht)]; rfl
              · rw [beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro x
                rw [natLand_tb, natLor_tb, hneed_tb]
                by_cases hxm : x < m
                · by_cases hxi : x = i
                  · simp [hxi]
                  · simp only [hxm, hxi, ne_eq, not_false_eq_true, decide_true, Bool.and_true]
                    rcases hcov12 ⟨x, by omega⟩ hxm hxi with c1 | c2
                    · rw [(haRow_cvr p1 ⟨x, by omega⟩ hp1 hxm).mpr c1]; rfl
                    · rw [(haRow_cvr p2 ⟨x, by omega⟩ hp2 hxm).mpr c2]; simp
                · simp [hxm]
          rcases le_total w.val u.val with hle | hle
          · exact hcheck u w huA hwA hle hnu hnw hux
          · exact hcheck w u hwA huA hle hnw hnu (fun x hxm hne => (hux x hxm hne).symm)
        · left; left; right
          rw [List.any_eq_true]
          refine ⟨u.val, List.mem_range.mpr huA, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
          · rw [Bool.eq_false_iff.mpr fun ht => hnu ((haRow_cvr u vi huA him).mp ht)]; rfl
          · rw [List.any_eq_true]
            let t := w.val - m
            have htb : t < 12 - m := by omega
            refine ⟨f t, hmem t htb, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
            · have hf0 : (f t).testBit i = false := Bool.eq_false_iff.mpr fun ht => by
                have hcv := (hfc i him t htb).mp ht
                have hweq : (⟨m + t, by omega⟩ : V) = w := Fin.ext (by change m + (w.val - m) = w.val; omega)
                rw [hweq] at hcv; exact hnw (cvr_comm.mp hcv)
              rw [hf0]; rfl
            · rw [beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro x
              rw [natLand_tb, natLand_tb, hneed_tb, natXor_tb, hallA_tb]
              by_cases hxm : x < m
              · by_cases hxi : x = i
                · simp [hxi]
                · by_cases hcu : Cvr G u ⟨x, by omega⟩
                  · rw [(haRow_cvr u ⟨x, by omega⟩ huA hxm).mpr hcu]; simp [hxm, hxi]
                  · have hf_u : (aRows.get u.val).testBit x = false :=
                      Bool.eq_false_iff.mpr fun ht => hcu ((haRow_cvr u ⟨x, by omega⟩ huA hxm).mp ht)
                    have hcw := (hux ⟨x, by omega⟩ hxm hxi).resolve_left hcu
                    have hweq : (⟨m + t, by omega⟩ : V) = w := Fin.ext (by change m + (w.val - m) = w.val; omega)
                    have hft : (f t).testBit x = true := (hfc x hxm t htb).mpr (hweq.symm ▸ cvr_comm.mp hcw)
                    simp [hxm, hxi, hft]
              · simp [hxm]
      · by_cases hwA : w.val < m
        · left; left; right
          rw [List.any_eq_true]
          refine ⟨w.val, List.mem_range.mpr hwA, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
          · rw [Bool.eq_false_iff.mpr fun ht => hnw ((haRow_cvr w vi hwA him).mp ht)]; rfl
          · rw [List.any_eq_true]
            let t := u.val - m
            have htb : t < 12 - m := by omega
            refine ⟨f t, hmem t htb, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
            · have hf0 : (f t).testBit i = false := Bool.eq_false_iff.mpr fun ht => by
                have hcv := (hfc i him t htb).mp ht
                have hueq : (⟨m + t, by omega⟩ : V) = u := Fin.ext (by change m + (u.val - m) = u.val; omega)
                rw [hueq] at hcv; exact hnu (cvr_comm.mp hcv)
              rw [hf0]; rfl
            · rw [beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro x
              rw [natLand_tb, natLand_tb, hneed_tb, natXor_tb, hallA_tb]
              by_cases hxm : x < m
              · by_cases hxi : x = i
                · simp [hxi]
                · by_cases hcw : Cvr G w ⟨x, by omega⟩
                  · rw [(haRow_cvr w ⟨x, by omega⟩ hwA hxm).mpr hcw]; simp [hxm, hxi]
                  · have hf_w : (aRows.get w.val).testBit x = false :=
                      Bool.eq_false_iff.mpr fun ht => hcw ((haRow_cvr w ⟨x, by omega⟩ hwA hxm).mp ht)
                    have hcu := (hux ⟨x, by omega⟩ hxm hxi).resolve_right hcw
                    have hueq : (⟨m + t, by omega⟩ : V) = u := Fin.ext (by change m + (u.val - m) = u.val; omega)
                    have hft : (f t).testBit x = true := (hfc x hxm t htb).mpr (hueq.symm ▸ cvr_comm.mp hcu)
                    simp [hxm, hxi, hft]
              · simp [hxm]
        · left; right
          rw [List.any_eq_true]
          let tu := u.val - m; let tw := w.val - m
          have htu : tu < 12 - m := by omega
          have htw : tw < 12 - m := by omega
          have hueq : (⟨m + tu, by omega⟩ : V) = u := Fin.ext (by change m + (u.val - m) = u.val; omega)
          have hweq : (⟨m + tw, by omega⟩ : V) = w := Fin.ext (by change m + (w.val - m) = w.val; omega)
          refine ⟨f tu, hmem tu htu, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
          · have hf0 : (f tu).testBit i = false := Bool.eq_false_iff.mpr fun ht =>
              hnu (cvr_comm.mp (hueq ▸ (hfc i him tu htu).mp ht))
            rw [hf0]; rfl
          · rw [List.any_eq_true]
            refine ⟨f tw, hmem tw htw, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
            · have hf1 : (f tw).testBit i = false := Bool.eq_false_iff.mpr fun ht =>
                hnw (cvr_comm.mp (hweq ▸ (hfc i him tw htw).mp ht))
              rw [hf1]; rfl
            · rw [beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro x
              rw [natLand_tb, natLor_tb, hneed_tb]
              by_cases hxm : x < m
              · by_cases hxi : x = i
                · simp [hxi]
                · simp only [hxm, hxi, ne_eq, not_false_eq_true, decide_true, Bool.and_true]
                  rcases hux ⟨x, by omega⟩ hxm hxi with c1 | c2
                  · rw [(hfc x hxm tu htu).mpr (hueq.symm ▸ cvr_comm.mp c1)]; rfl
                  · rw [(hfc x hxm tw htw).mpr (hweq.symm ▸ cvr_comm.mp c2)]; simp
              · simp [hxm]
    · simp only [Bool.or_eq_true]; right
      have hjA : j.val < m := lt_of_not_ge fun hge => hncov (Or.inr (Or.inl (cvr_comm.mp ((hn.root j).mpr hge))))
      have hkA : k.val < m := lt_of_not_ge fun hge => hncov (Or.inr (Or.inr (cvr_comm.mp ((hn.root k).mpr hge))))
      have hin (p1 p2 : V) (hp1 : p1.val < m) (hp2 : p2.val < m) (hle : p2.val ≤ p1.val)
          (hcov' : ∀ a : V, a ≠ 12 → Cvr G vi a ∨ Cvr G p1 a ∨ Cvr G p2 a) :
          ((List.range m).any fun jj => (List.range (jj + 1)).any fun kk =>
            fsL (fsO (aRows.get i) (fsO (aRows.get jj) (aRows.get kk))) allA == allA) = true := by
        rw [List.any_eq_true]
        refine ⟨p1.val, List.mem_range.mpr hp1, List.any_eq_true.mpr ⟨p2.val, List.mem_range.mpr (Nat.lt_succ_of_le hle), ?_⟩⟩
        rw [beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro x
        rw [natLand_tb, natLor_tb, natLor_tb, hallA_tb]
        by_cases hxm : x < m
        · simp only [hxm, decide_true, Bool.and_true]
          have hne12 : (⟨x, by omega⟩ : V) ≠ 12 := fun e => by have := congrArg Fin.val e; dsimp at this; omega
          rcases hcov' ⟨x, by omega⟩ hne12 with c1 | c2 | c3
          · rw [(haRow_cvr vi ⟨x, by omega⟩ him hxm).mpr c1]; rfl
          · rw [(haRow_cvr p1 ⟨x, by omega⟩ hp1 hxm).mpr c2]; simp
          · rw [(haRow_cvr p2 ⟨x, by omega⟩ hp2 hxm).mpr c3]; simp
        · simp [hxm]
      rcases le_total k.val j.val with hle | hle
      · exact hin j k hjA hkA hle hcov
      · exact hin k j hkA hjA hle (fun a ha => by specialize hcov a ha; tauto)

/-! # Zero-proof-cost zero-Array 70-bit anchor decoder and leaf verifier -/

def unpackAnchor70 (full : ℕ) (N : Matrix) (bits : Array ℕ) : Matrix :=
  let eq4 (c v : ℕ) : ℕ :=
    let b0 := bits.getD (c * 4 + 0) 0
    let b1 := bits.getD (c * 4 + 1) 0
    let b2 := bits.getD (c * 4 + 2) 0
    let b3 := bits.getD (c * 4 + 3) 0
    fsL (if v.testBit 0 then b0 else fsX full b0)
      (fsL (if v.testBit 1 then b1 else fsX full b1)
        (fsL (if v.testBit 2 then b2 else fsX full b2)
          (if v.testBit 3 then b3 else fsX full b3)))
  let isA0 : R13 := R13T.ofFn fun v => eq4 0 v
  let isA1 : R13 := R13T.ofFn fun v => eq4 1 v
  let isA2 : R13 := R13T.ofFn fun v => eq4 2 v
  let isA3 : R13 := R13T.ofFn fun v => eq4 3 v
  let isAny : R13 := R13T.ofFn fun v =>
    fsO (isA0.get v) (fsO (isA1.get v) (fsO (isA2.get v) (isA3.get v)))
  let stepCnt (prev : ℕ × ℕ × ℕ × ℕ × ℕ) (v : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
    let a := isAny.get v
    let na := fsX full a
    let (c0, c1, c2, c3, c4) := prev
    (fsL c0 na, fsO (fsL c1 na) (fsL c0 a), fsO (fsL c2 na) (fsL c1 a),
      fsO (fsL c3 na) (fsL c2 a), fsO (fsL c4 na) (fsL c3 a))
  let s0 := (full, 0, 0, 0, 0)
  let s1 := stepCnt s0 0
  let s2 := stepCnt s1 1
  let s3 := stepCnt s2 2
  let s4 := stepCnt s3 3
  let s5 := stepCnt s4 4
  let s6 := stepCnt s5 5
  let s7 := stepCnt s6 6
  let s8 := stepCnt s7 7
  let s9 := stepCnt s8 8
  let s10 := stepCnt s9 9
  let s11 := stepCnt s10 10
  let s12 := stepCnt s11 11
  let cnts : R13T (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩
  let pairBits (pIdx : ℕ) : R13 :=
    let base := 16 + pIdx * 9
    R13T.ofFn fun k => if k < 9 then bits.getD (base + k) 0 else 0
  let pb0 := pairBits 0
  let pb1 := pairBits 1
  let pb2 := pairBits 2
  let pb3 := pairBits 3
  let pb4 := pairBits 4
  let pb5 := pairBits 5
  let mkPairRow (pb : R13) (pm : ℕ) : R13 :=
    R13T.ofFn fun v =>
      let anc := fsO (if pm.testBit 0 then isA0.get v else 0)
        (fsO (if pm.testBit 1 then isA1.get v else 0)
          (fsO (if pm.testBit 2 then isA2.get v else 0)
            (if pm.testBit 3 then isA3.get v else 0)))
      let na := fsX full (isAny.get v)
      let (c0, c1, c2, c3, c4) := cnts.get v
      let t0 := if v < 9 then fsL c0 (pb.get v) else 0
      let t1 := if 1 ≤ v ∧ v - 1 < 9 then fsL c1 (pb.get (v - 1)) else 0
      let t2 := if 2 ≤ v ∧ v - 2 < 9 then fsL c2 (pb.get (v - 2)) else 0
      let t3 := if 3 ≤ v ∧ v - 3 < 9 then fsL c3 (pb.get (v - 3)) else 0
      let t4 := if 4 ≤ v ∧ v - 4 < 9 then fsL c4 (pb.get (v - 4)) else 0
      fsO anc (fsL na (fsO t0 (fsO t1 (fsO t2 (fsO t3 t4)))))
  let row1 : R13 := R13T.ofFn fun x => anyB (fun v => fsL (isA0.get v) (N v x)) 13
  let row2 : R13 := R13T.ofFn fun x => anyB (fun v => fsL (isA1.get v) (N v x)) 13
  let row4 : R13 := R13T.ofFn fun x => anyB (fun v => fsL (isA2.get v) (N v x)) 13
  let row8 : R13 := R13T.ofFn fun x => anyB (fun v => fsL (isA3.get v) (N v x)) 13
  let row14 : R13 := R13T.ofFn fun x => fsX full (isA0.get x)
  let row13 : R13 := R13T.ofFn fun x => fsX full (isA1.get x)
  let row11 : R13 := R13T.ofFn fun x => fsX full (isA2.get x)
  let row7 : R13 := R13T.ofFn fun x => fsX full (isA3.get x)
  let row3 := mkPairRow pb0 3
  let row5 := mkPairRow pb1 5
  let row6 := mkPairRow pb2 6
  let row9 := mkPairRow pb3 9
  let row10 := mkPairRow pb4 10
  let row12 := mkPairRow pb5 12
  let lo : R8T R13 := ⟨R13.zero, row1, row2, row3, row4, row5, row6, row7⟩
  let hi : R8T R13 := ⟨row8, row9, row10, row11, row12, row13, row14, R13.zero⟩
  fun B x => if B < 8 then (lo.get B).get x else (hi.get (B - 8)).get x

def unpackGen182 (bits : Array ℕ) : Matrix :=
  let row (B : ℕ) : R13 := R13T.ofFn fun x => bits.getD ((B - 1) * 13 + x) 0
  let lo : R8T R13 := ⟨R13.zero, row 1, row 2, row 3, row 4, row 5, row 6, row 7⟩
  let hi : R8T R13 := ⟨row 8, row 9, row 10, row 11, row 12, row 13, row 14, R13.zero⟩
  fun B x => if 1 ≤ B ∧ B ≤ 14 then (if B < 8 then (lo.get B).get x else (hi.get (B - 8)).get x) else 0

private def checkOneSpecial (NS : M13) (h : ℕ) (spec : ℕ × List ℕ) : Bool :=
  let idx := spec.1
  let p := spec.2
  decide (idx < 248) && permValid 13 p &&
  let srows := specialRows[idx]?.getD []
  (List.range 13).all fun i =>
    let r := srows[i]?.getD 0
    let pi := p.getD i 0
    (List.range 13).all fun j =>
      r.testBit j == (m13get NS pi (p.getD j 0)).testBit h

private def checkSpecialList (NS : M13) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | h, s :: rest => checkOneSpecial NS h s && checkSpecialList NS (h + 1) rest

private theorem checkSpecialList_get (NS : M13) :
    ∀ (base : ℕ) (l : List (ℕ × List ℕ)) (h : ℕ) (hh : h < l.length),
      checkSpecialList NS base l = true → checkOneSpecial NS (base + h) (l[h]'hh) = true
  | _, [], _, hh, _ => by simp at hh
  | base, s :: rest, 0, _, hchk => by
    simp only [checkSpecialList, Bool.and_eq_true] at hchk
    simpa using hchk.1
  | base, _ :: rest, h + 1, hh, hchk => by
    simp only [checkSpecialList, Bool.and_eq_true] at hchk
    have hsub := checkSpecialList_get NS (base + 1) rest h (by simpa using hh) hchk.2
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsub

def verifyLeafDeck (m : ℕ) (D : GDeck)
    (maskReg maskGen maskSpec : ℕ)
    (regBits genBits : Array ℕ)
    (specs : List (ℕ × List ℕ)) : Bool :=
  if D.width = 0 then true
  else
    let full := ones D.width
    let covOK := fsO maskReg (fsO maskGen maskSpec) == full
    let regOK :=
      if maskReg = 0 then true
      else
        let (DR, okR) := narrowGraph full D.width maskReg D.cells
        if !okR then false
        else
          let fullR := ones DR.width
          let NR := lowM13 m 11 fullR DR.cells
          let WR := unpackAnchor70 fullR (m13get NR) regBits
          allPass fullR (m13get NR) WR == fullR
    let genOK :=
      if maskGen = 0 then true
      else
        let (DG, okG) := narrowGraph full D.width maskGen D.cells
        if !okG then false
        else
          let fullG := ones DG.width
          let NG := lowM13 m 11 fullG DG.cells
          let WG := unpackGen182 genBits
          allPass fullG (m13get NG) WG == fullG
    let specOK :=
      if maskSpec = 0 then true
      else
        let (DS, okS) := narrowGraph full D.width maskSpec D.cells
        if !okS then false
        else
          let NS := lowM13 m 11 (ones DS.width) DS.cells
          (specs.length == DS.width) && checkSpecialList NS 0 specs
    covOK && regOK && genOK && specOK

theorem verifyLeafDeck_transfer {G : SimpleGraph V} {m : ℕ} {D : GDeck}
    {maskReg maskGen maskSpec : ℕ} {regBits genBits : Array ℕ} {specs : List (ℕ × List ℕ)}
    (hn : Normal G m) (hp : PresentG G 11 D)
    (hv : verifyLeafDeck m D maskReg maskGen maskSpec regBits genBits specs = true) :
    Transfer G := by
  obtain ⟨h, hh, hc⟩ := hp
  have hne : D.width ≠ 0 := by omega
  unfold verifyLeafDeck at hv
  rw [ite_eq_right hne] at hv
  dsimp only at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨hcov, hreg⟩, hgen⟩, hspec⟩ := hv
  have hf : (ones D.width).testBit h = true := ones_bit.mpr hh
  rw [← hcov, natLor_bit, natLor_bit] at hf
  rcases hf with hR | hG | hS
  · have hRne : maskReg ≠ 0 := fun h0 => by subst h0; simp at hR
    rw [ite_eq_right hRne] at hreg
    set resR := narrowGraph (ones D.width) D.width maskReg D.cells
    have hokR : resR.2 = true := by
      cases h1 : resR.2
      · simp [h1] at hreg
      · rfl
    simp only [hokR, Bool.not_true, Bool.false_eq_true, ite_false, beq_iff_eq] at hreg
    obtain ⟨h1, hh1, hc1⟩ := narrowGraph_presentG hR hc hokR
    have hf1 : (ones resR.1.width).testBit h1 = true := ones_bit.mpr hh1
    exact allPass_transfer (hreg.symm ▸ hf1) hf1 (lowM13_encodes hf1 hn hc1)
  · have hGne : maskGen ≠ 0 := fun h0 => by subst h0; simp at hG
    rw [ite_eq_right hGne] at hgen
    set resG := narrowGraph (ones D.width) D.width maskGen D.cells
    have hokG : resG.2 = true := by
      cases h1 : resG.2
      · simp [h1] at hgen
      · rfl
    simp only [hokG, Bool.not_true, Bool.false_eq_true, ite_false, beq_iff_eq] at hgen
    obtain ⟨h1, hh1, hc1⟩ := narrowGraph_presentG hG hc hokG
    have hf1 : (ones resG.1.width).testBit h1 = true := ones_bit.mpr hh1
    exact allPass_transfer (hgen.symm ▸ hf1) hf1 (lowM13_encodes hf1 hn hc1)
  · have hSne : maskSpec ≠ 0 := fun h0 => by subst h0; simp at hS
    rw [ite_eq_right hSne] at hspec
    set resS := narrowGraph (ones D.width) D.width maskSpec D.cells
    have hokS : resS.2 = true := by
      cases h1 : resS.2
      · simp [h1] at hspec
      · rfl
    simp only [hokS, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hspec
    obtain ⟨h1, hh1, hc1⟩ := narrowGraph_presentG hS hc hokS
    have h1lt : h1 < specs.length := hspec.1.symm ▸ hh1
    have hchk := checkSpecialList_get (lowM13 m 11 (ones resS.1.width) resS.1.cells) 0 specs h1 h1lt hspec.2
    simp only [Nat.zero_add] at hchk
    unfold checkOneSpecial at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨hidx, hpval⟩, hmat⟩ := hchk
    obtain ⟨e, he⟩ := permValid_equiv hpval
    have hf1 : (ones resS.1.width).testBit h1 = true := ones_bit.mpr hh1
    have henc := lowM13_encodes hf1 hn hc1
    have hER : EncodesRows (relabel G e) (fun i => (specialRows[(specs[h1]'h1lt).1]?.getD [])[i]?.getD 0) := by
      intro x y
      have hxy := hmat x.val (List.mem_range.mpr x.isLt) y.val (List.mem_range.mpr y.isLt)
      rw [hxy, ← he x, ← he y]
      rw [henc (e x) (e y), cvr_relabel e]
    exact transfer_relabel e (specialRows_transfer hidx hER)

/-! # Top-level slice verification entrypoints -/

def checkC0Slice (m a : ℕ) (auts : List (List ℕ)) (useExtra : Bool) (lo hi : ℕ)
    (maskReg maskGen maskSpec : ℕ) (regBits genBits : Array ℕ)
    (specs : List (ℕ × List ℕ)) : Bool :=
  let (D, ok) := runC0Slice m a auts useExtra lo hi
  ok && verifyLeafDeck m D maskReg maskGen maskSpec regBits genBits specs

def C0SliceCovered (m a : ℕ) (auts : List (List ℕ)) (lo hi : ℕ) : Prop :=
  ∀ G : SimpleGraph V, Good G → StrongNormal G m → KnownA G m a →
    ∀ f : ℕ → ℕ,
      (∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
        (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩) →
      (∀ j < 12 - m, f j < 2 ^ m) →
      f 0 ∈ ((validC0s m a auts).drop lo).take (hi - lo) → Transfer G

theorem checkC0Slice_sound {m a : ℕ} {auts : List (List ℕ)} {useExtra : Bool} {lo hi : ℕ}
    {maskReg maskGen maskSpec : ℕ} {regBits genBits : Array ℕ} {specs : List (ℕ × List ℕ)}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hchk : checkC0Slice m a auts useExtra lo hi maskReg maskGen maskSpec regBits genBits specs = true) :
    C0SliceCovered m a auts lo hi := by
  unfold checkC0Slice at hchk
  rw [Bool.and_eq_true] at hchk
  intro G hg hs ha f hfc hflt hmem
  have hp : PresentG G 11 (runC0Slice m a auts useExtra lo hi).1 := by
    apply runC0List_present hlo hhi hg hs ha _ hchk.1
    intro g hgfc hglt
    have hfg : g 0 = f 0 := by
      apply Nat.eq_of_testBit_eq; intro u
      by_cases hum : u < m
      · exact Bool.eq_iff_iff.mpr ((hgfc u hum 0 (by omega)).trans (hfc u hum 0 (by omega)).symm)
      · rw [Nat.testBit_eq_false_of_lt ((hglt 0 (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum))),
            Nat.testBit_eq_false_of_lt ((hflt 0 (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum)))]
    exact hfg ▸ hmem
  exact verifyLeafDeck_transfer hs.toNormal hp hchk.2

theorem C0SliceCovered.join {m a : ℕ} {auts : List (List ℕ)} {lo mid hi : ℕ}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (ha : C0SliceCovered m a auts lo mid) (hb : C0SliceCovered m a auts mid hi) :
    C0SliceCovered m a auts lo hi := by
  intro G hg hs hka f hfc hflt hmem
  have hsplit : ((validC0s m a auts).drop lo).take (hi - lo) =
      ((validC0s m a auts).drop lo).take (mid - lo) ++ ((validC0s m a auts).drop mid).take (hi - mid) := by
    have hlen : hi - lo = (mid - lo) + (hi - mid) := by omega
    rw [hlen, List.take_add, List.drop_drop]
    have hadd : lo + (mid - lo) = mid := by omega
    rw [hadd]
  rw [hsplit, List.mem_append] at hmem
  rcases hmem with hL | hR
  · exact ha G hg hs hka f hfc hflt hL
  · exact hb G hg hs hka f hfc hflt hR

theorem seedCovered_of_fullSlice {m a : ℕ} {auts : List (List ℕ)} {hi : ℕ}
    (hhi : m ≤ 8) (hauts : auts.all (autValid m a) = true)
    (hlen : (validC0s m a auts).length ≤ hi)
    (hcov : C0SliceCovered m a auts 0 hi) :
    ∀ G : SimpleGraph V, Good G → StrongNormal G m → KnownA G m a → Transfer G := by
  intro G hg hs hka
  obtain ⟨f, _, hflt, _, hfc⟩ := graph_bCols hhi hg hs.toNormal hka
  have hmem : f 0 ∈ validC0s m a auts := validC0_mem hhi hg hs.toNormal hka hauts f hfc hflt
  have hmem' : f 0 ∈ ((validC0s m a auts).drop 0).take (hi - 0) := by
    rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le hlen]
    exact hmem
  exact hcov G hg hs hka f hfc hflt hmem'

def checkSeedFull (m a : ℕ) (auts : List (List ℕ)) (useExtra : Bool)
    (maskReg maskGen maskSpec : ℕ) (regBits genBits : Array ℕ)
    (specs : List (ℕ × List ℕ)) : Bool :=
  let cs := choicesFast m a
  let c0s := validC0sWith m cs auts
  let (D, ok) := runC0ListWith m a cs auts useExtra c0s
  ok && verifyLeafDeck m D maskReg maskGen maskSpec regBits genBits specs

theorem checkSeedFull_sound {m a : ℕ} {auts : List (List ℕ)} {useExtra : Bool}
    {maskReg maskGen maskSpec : ℕ} {regBits genBits : Array ℕ} {specs : List (ℕ × List ℕ)}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hchk : checkSeedFull m a auts useExtra maskReg maskGen maskSpec regBits genBits specs = true) :
    ∀ G : SimpleGraph V, Good G → StrongNormal G m → KnownA G m a → Transfer G := by
  unfold checkSeedFull at hchk
  dsimp only at hchk
  rw [Bool.and_eq_true] at hchk
  have hauts : auts.all (autValid m a) = true := by
    unfold runC0ListWith at hchk
    cases h : auts.all (autValid m a)
    · simp [h] at hchk
    · rfl
  intro G hg hs ha
  have hp : PresentG G 11 (runC0List m a auts useExtra (validC0s m a auts)).1 :=
    runC0List_present hlo hhi hg hs ha (fun f hfc hflt => validC0_mem hhi hg hs.toNormal ha hauts f hfc hflt) hchk.1
  exact verifyLeafDeck_transfer hs.toNormal hp hchk.2

/-! # Mid-stage chunked verification (keeps m=4,5 peak RAM under 4 GB!) -/

def MidRangeCovered (m : ℕ) (D : GDeck) (lo hi : ℕ) : Prop :=
  ∀ G : SimpleGraph V, Good G → StrongNormal G m →
    ∀ h, lo ≤ h → h < hi → h < D.width → CarriesG G m D.cells h → Transfer G

def checkMidChunk (m : ℕ) (D : GDeck) (start len : ℕ) (useExtra : Bool)
    (maskReg maskGen maskSpec : ℕ) (regBits genBits : Array ℕ)
    (specs : List (ℕ × List ℕ)) : Bool :=
  let sub := D.slice start len
  let (fin, ok1) := fastFinish m (11 - m) m sub
  if !ok1 then false
  else
    let (str, ok2) := strongFilterCore m fin
    if !ok2 then false
    else
      let (out, ok3) := if useExtra then extraFilter m str else (str, true)
      ok3 && verifyLeafDeck m out maskReg maskGen maskSpec regBits genBits specs

theorem checkMidChunk_sound {m : ℕ} {D : GDeck} {start len : ℕ} {useExtra : Bool}
    {maskReg maskGen maskSpec : ℕ} {regBits genBits : Array ℕ} {specs : List (ℕ × List ℕ)}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hchk : checkMidChunk m D start len useExtra maskReg maskGen maskSpec regBits genBits specs = true) :
    MidRangeCovered m D start (start + len) := by
  unfold checkMidChunk at hchk
  dsimp only at hchk
  have hok1 : (fastFinish m (11 - m) m (D.slice start len)).2 = true := by
    cases h : (fastFinish m (11 - m) m (D.slice start len)).2
    · simp [h] at hchk
    · rfl
  simp only [hok1, Bool.not_true, Bool.false_eq_true, ite_false] at hchk
  have hok2 : (strongFilterCore m (fastFinish m (11 - m) m (D.slice start len)).1).2 = true := by
    cases h : (strongFilterCore m (fastFinish m (11 - m) m (D.slice start len)).1).2
    · simp [h] at hchk
    · rfl
  simp only [hok2, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hchk
  intro G hg hs h hlo_h hhi_h hw hc
  have hsub := PresentG.of_slice hlo_h hhi_h hw hc
  have hfin := fastFinish_present hlo hhi hg hs.toNormal (11 - m) m _ (by omega) hsub hok1
  have hstr := strongFilterCore_present hlo hhi hs hfin hok2
  cases useExtra
  · exact verifyLeafDeck_transfer hs.toNormal hstr hchk.2
  · have hex := extraFilter_present hlo hhi hs.toNormal hstr hchk.1
    exact verifyLeafDeck_transfer hs.toNormal hex hchk.2

theorem MidRangeCovered.join {m : ℕ} {D : GDeck} {lo mid hi : ℕ}
    (ha : MidRangeCovered m D lo mid) (hb : MidRangeCovered m D mid hi) :
    MidRangeCovered m D lo hi := by
  intro G hg hs h h1 h2 hw hc
  by_cases hm : h < mid
  · exact ha G hg hs h h1 hm hw hc
  · exact hb G hg hs h (le_of_not_gt hm) h2 hw hc

theorem seedCovered_of_midDeck {m a : ℕ} {auts : List (List ℕ)} {hi : ℕ}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hok : (collectMidC0List m a auts (validC0s m a auts)).2 = true)
    (hw : (collectMidC0List m a auts (validC0s m a auts)).1.width ≤ hi)
    (hcov : MidRangeCovered m (collectMidC0List m a auts (validC0s m a auts)).1 0 hi) :
    ∀ G : SimpleGraph V, Good G → StrongNormal G m → KnownA G m a → Transfer G := by
  have hauts : auts.all (autValid m a) = true := by
    unfold collectMidC0List collectMidC0ListWith at hok
    cases h : auts.all (autValid m a)
    · simp [h] at hok
    · rfl
  intro G hg hs ha
  obtain ⟨h, hh, hc⟩ := collectMidC0List_present hlo hhi hg hs ha
    (fun f hfc hflt => validC0_mem hhi hg hs.toNormal ha hauts f hfc hflt) hok
  exact hcov G hg hs h (Nat.zero_le h) (hh.trans_le hw) hh hc


theorem c0SliceCovered_of_midDeck {m a : ℕ} {auts : List (List ℕ)} {lo hi mhi : ℕ}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hok : (collectMidSlice m a auts lo hi).2 = true)
    (hw : (collectMidSlice m a auts lo hi).1.width ≤ mhi)
    (hcov : MidRangeCovered m (collectMidSlice m a auts lo hi).1 0 mhi) :
    C0SliceCovered m a auts lo hi := by
  have hcm : collectMidSlice m a auts lo hi =
      collectMidC0List m a auts (((validC0s m a auts).drop lo).take (hi - lo)) := rfl
  rw [hcm] at hok hw hcov
  intro G hg hs ha f hfc hflt hf0
  obtain ⟨h, hh, hc⟩ := collectMidC0List_present hlo hhi hg hs ha
    (fun g hgc hglt => by
      have heq : g 0 = f 0 := by
        apply Nat.eq_of_testBit_eq
        intro u
        by_cases hum : u < m
        · apply Bool.eq_iff_iff.mpr
          rw [hgc u hum 0 (by omega), hfc u hum 0 (by omega)]
        · have h1 := Nat.testBit_eq_false_of_lt ((hglt 0 (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum)))
          have h2 := Nat.testBit_eq_false_of_lt ((hflt 0 (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum)))
          rw [h1, h2]
      exact heq.symm ▸ hf0) hok
  exact hcov G hg hs h (Nat.zero_le h) (hh.trans_le hw) hh hc

theorem seedCovered_of_midLit {m a : ℕ} {auts : List (List ℕ)} {D : GDeck} {hi : ℕ}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (heq : collectMidC0List m a auts (validC0s m a auts) = (D, true))
    (hw : D.width ≤ hi)
    (hcov : MidRangeCovered m D 0 hi) :
    ∀ G : SimpleGraph V, Good G → StrongNormal G m → KnownA G m a → Transfer G := by
  have hok : (collectMidC0List m a auts (validC0s m a auts)).2 = true := by rw [heq]
  have hd : (collectMidC0List m a auts (validC0s m a auts)).1 = D := by rw [heq]
  exact seedCovered_of_midDeck hlo hhi hok (hd.symm ▸ hw) (hd.symm ▸ hcov)


def runSeedSingleDP (m a : ℕ) (cs : List ℕ) (auts : List (List ℕ)) (useExtra : Bool) : GDeck × Bool :=
  if !auts.all (autValid m a) then (GDeck.empty, false)
  else
    let raw := wordsDPFast cs (12 - m)
    let (qk, ok1) := quickFront m a raw
    if !ok1 || qk.width == 0 then (GDeck.empty, ok1)
    else
      let (md, ok2) := midScreen m a auts qk
      if !ok2 || md.width == 0 then (GDeck.empty, ok1 && ok2)
      else
        let (fin, ok3) := fastFinish m (11 - m) m md
        if !ok3 || fin.width == 0 then (GDeck.empty, ok1 && ok2 && ok3)
        else
          let (str, ok4) := strongFilterCore m fin
          if !ok4 || str.width == 0 then (GDeck.empty, ok1 && ok2 && ok3 && ok4)
          else if useExtra then
            let (ex, ok5) := extraFilter m str
            (ex, ok1 && ok2 && ok3 && ok4 && ok5)
          else (str, ok1 && ok2 && ok3 && ok4)

theorem runSeedSingleDP_present {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {useExtra : Bool}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hv : (runSeedSingleDP m a (choicesFast m a) auts useExtra).2 = true) :
    PresentG G 11 (runSeedSingleDP m a (choicesFast m a) auts useExtra).1 := by
  unfold runSeedSingleDP at hv ⊢
  have hauts : auts.all (autValid m a) = true := by
    cases h : auts.all (autValid m a)
    · simp [h] at hv
    · rfl
  simp only [hauts, Bool.not_true, Bool.false_eq_true, ite_false] at hv ⊢
  obtain ⟨f, hmem, _, hord, hfc⟩ := graph_bCols hhi hg hs.toNormal ha
  have hcs_eq : choicesFast m a = choices m a := choicesFast_eq hhi
  have hne : choicesFast m a ≠ [] := by
    intro h0; have hm0 := hmem 0 (by omega); rw [← hcs_eq, h0] at hm0; cases hm0
  have hcov : CoversDP m (12 - m) (wordsDPFast (choicesFast m a) (12 - m)) f :=
    wordsDPFast_covers hhi (by omega) (hcs_eq ▸ choices_sorted m a) (fun j hj => hcs_eq ▸ hmem j hj) hord hne
  have hpRaw : PresentCols G m (wordsDPFast (choicesFast m a) (12 - m)) := by
    obtain ⟨h, hw, hbit⟩ := hcov
    refine ⟨h, hw, fun i j hi hjm hj12 => ?_⟩
    rw [hbit i.val hi (j.val - m) (by omega)]
    have h1 := hfc i.val hi (j.val - m) (by omega)
    have hjv : (⟨m + (j.val - m), by omega⟩ : V) = j := Fin.ext (show m + (j.val - m) = j.val by omega)
    have hiv : (⟨i.val, by omega⟩ : V) = i := Fin.ext rfl
    rw [hiv, hjv] at h1
    exact h1
  set r1 := quickFront m a (wordsDPFast (choicesFast m a) (12 - m))
  have hok1 : r1.2 = true := by
    by_cases hs1 : (!r1.2 || r1.1.width == 0) = true
    · rw [ite_eq_left hs1] at hv; exact hv
    · cases h : r1.2
      · exfalso; apply hs1; simp [h]
      · rfl
  have hp1 : PresentCols G m r1.1 := quickFront_present hlo hhi hg hs.toNormal ha hpRaw hok1
  have hne1 : (!r1.2 || r1.1.width == 0) = false := by
    obtain ⟨_, hw, _⟩ := hp1; simp [hok1]; omega
  rw [ite_eq_right (by simp [hne1])] at hv ⊢
  set r2 := midScreen m a auts r1.1
  have hok2 : r2.2 = true := by
    by_cases hs2 : (!r2.2 || r2.1.width == 0) = true
    · rw [ite_eq_left hs2] at hv; simp [hok1] at hv; exact hv
    · cases h : r2.2
      · exfalso; apply hs2; simp [h]
      · rfl
  have hp2 : PresentG G m r2.1 := midScreen_present hlo hhi hg hs.toNormal ha hauts hp1 hok2
  have hne2 : (!r2.2 || r2.1.width == 0) = false := by
    obtain ⟨_, hw, _⟩ := hp2; simp [hok2]; omega
  rw [ite_eq_right (by simp [hne2])] at hv ⊢
  set r3 := fastFinish m (11 - m) m r2.1
  have hok3 : r3.2 = true := by
    by_cases hs3 : (!r3.2 || r3.1.width == 0) = true
    · rw [ite_eq_left hs3] at hv; simp [hok1, hok2] at hv; exact hv
    · cases h : r3.2
      · exfalso; apply hs3; simp [h]
      · rfl
  have hp3 : PresentG G 11 r3.1 := fastFinish_present hlo hhi hg hs.toNormal (11 - m) m r2.1 (by omega) hp2 hok3
  have hne3 : (!r3.2 || r3.1.width == 0) = false := by
    obtain ⟨_, hw, _⟩ := hp3; simp [hok3]; omega
  rw [ite_eq_right (by simp [hne3])] at hv ⊢
  set r4 := strongFilterCore m r3.1
  have hok4 : r4.2 = true := by
    by_cases hs4 : (!r4.2 || r4.1.width == 0) = true
    · rw [ite_eq_left hs4] at hv; simp [hok1, hok2, hok3] at hv; exact hv
    · cases h : r4.2
      · exfalso; apply hs4; simp [h]
      · rfl
  have hp4 : PresentG G 11 r4.1 := strongFilterCore_present hlo hhi hs hp3 hok4
  have hne4 : (!r4.2 || r4.1.width == 0) = false := by
    obtain ⟨_, hw, _⟩ := hp4; simp [hok4]; omega
  rw [ite_eq_right (by simp [hne4])] at hv ⊢
  cases useExtra
  · exact hp4
  · simp [hok1, hok2, hok3, hok4] at hv
    exact extraFilter_present hlo hhi hs.toNormal hp4 hv

def runSeedAuto (m a : ℕ) (cs : List ℕ) (auts : List (List ℕ)) (useExtra : Bool) : GDeck × Bool :=
  if m == 8 && decide (cs.length ≤ 65) then runSeedSingleDP m a cs auts useExtra
  else runC0ListWith m a cs auts useExtra (validC0sWith m cs auts)

theorem runSeedAuto_present {G : SimpleGraph V} {m a : ℕ} {auts : List (List ℕ)} {useExtra : Bool}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hv : (runSeedAuto m a (choicesFast m a) auts useExtra).2 = true) :
    PresentG G 11 (runSeedAuto m a (choicesFast m a) auts useExtra).1 := by
  unfold runSeedAuto at hv ⊢
  by_cases hcond : (m == 8 && decide ((choicesFast m a).length ≤ 65)) = true
  · rw [ite_eq_left hcond] at hv ⊢
    exact runSeedSingleDP_present hlo hhi hg hs ha hv
  · rw [ite_eq_right hcond] at hv ⊢
    have hauts : auts.all (autValid m a) = true := by
      unfold runC0ListWith at hv
      cases h : auts.all (autValid m a)
      · simp [h] at hv
      · rfl
    exact runC0List_present hlo hhi hg hs ha
      (fun f hfc hflt => validC0_mem hhi hg hs.toNormal ha hauts f hfc hflt) hv

def checkSeedBatch (m : ℕ) (seeds : List (ℕ × List (List ℕ))) (useExtra : Bool)
    (maskReg maskGen maskSpec : ℕ) (regBits genBits : Array ℕ)
    (specs : List (ℕ × List ℕ)) : Bool :=
  let res : List GDeck × Bool := seeds.foldl (fun (acc, ok) (a, auts) =>
    if !ok then (acc, false)
    else
      let cs := choicesFast m a
      if !pureARootOKWith m a cs then (acc, true)
      else
        let (D, ok1) := runSeedAuto m a cs auts useExtra
        (if D.width == 0 then acc else D :: acc, ok1)) ([], true)
  res.2 && verifyLeafDeck m (gdJoinTree res.1.reverse) maskReg maskGen maskSpec regBits genBits specs

theorem checkSeedBatch_sound {m : ℕ} {seeds : List (ℕ × List (List ℕ))} {useExtra : Bool}
    {maskReg maskGen maskSpec : ℕ} {regBits genBits : Array ℕ} {specs : List (ℕ × List ℕ)}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hchk : checkSeedBatch m seeds useExtra maskReg maskGen maskSpec regBits genBits specs = true) :
    ∀ p ∈ seeds, ∀ G : SimpleGraph V, Good G → StrongNormal G m → KnownA G m p.1 → Transfer G := by
  unfold checkSeedBatch at hchk
  dsimp only at hchk
  rw [Bool.and_eq_true] at hchk
  intro p hp G hg hs ha
  have hpure : pureARootOK m p.1 = true := pureARootOK_of_good hlo hhi hg hs.toNormal ha
  let step : List GDeck × Bool → ℕ × List (List ℕ) → List GDeck × Bool := fun (acc, ok) (a, auts) =>
    if !ok then (acc, false)
    else if !pureARootOK m a then (acc, true)
    else let (D, ok1) := runSeedAuto m a (choicesFast m a) auts useExtra
         (if D.width == 0 then acc else D :: acc, ok1)
  have hstep_ok : ∀ (l : List (ℕ × List (List ℕ))) (s : List GDeck × Bool), (l.foldl step s).2 = true → s.2 = true := by
    intro l
    induction l with
    | nil => intro s hs; exact hs
    | cons x xs ih =>
      intro s hs
      simp only [List.foldl_cons] at hs
      have h1 := ih _ hs
      by_cases h2 : s.2 = true
      · exact h2
      · have hf : s.2 = false := Bool.eq_false_iff.mpr h2
        simp [step, hf] at h1
  have hfold : ∀ (l : List (ℕ × List (List ℕ))) (acc : List GDeck × Bool),
      ((∃ D ∈ acc.1, PresentG G 11 D) ∨ p ∈ l) → (l.foldl step acc).2 = true →
      ∃ D ∈ (l.foldl step acc).1, PresentG G 11 D := by
    intro l
    induction l with
    | nil => intro acc hor _; exact hor.resolve_right List.not_mem_nil
    | cons q rest ih =>
      intro acc hor hok
      simp only [List.foldl_cons] at hok ⊢
      have h1ok := hstep_ok rest _ hok
      have haok : acc.2 = true := by
        by_cases h : acc.2 = true
        · exact h
        · have hf : acc.2 = false := Bool.eq_false_iff.mpr h
          simp [step, hf] at h1ok
      apply ih _ _ hok
      rcases hor with ⟨D, hD, hDp⟩ | hmem
      · left
        dsimp only [step]
        simp only [haok, Bool.not_true, Bool.false_eq_true, ite_false]
        by_cases hpr : pureARootOK m q.1 = true
        · simp only [hpr, Bool.not_true, Bool.false_eq_true, ite_false]
          by_cases hz : ((runSeedAuto m q.1 (choicesFast m q.1) q.2 useExtra).1.width == 0) = true
          · rw [ite_eq_left hz]; exact ⟨D, hD, hDp⟩
          · rw [ite_eq_right hz]; exact ⟨D, List.mem_cons_of_mem _ hD, hDp⟩
        · have hf : pureARootOK m q.1 = false := Bool.eq_false_iff.mpr hpr
          simp [hf]; exact ⟨D, hD, hDp⟩
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · left
          dsimp only [step] at h1ok ⊢
          simp only [haok, hpure, Bool.not_true, Bool.false_eq_true, ite_false] at h1ok ⊢
          have hp1 : PresentG G 11 (runSeedAuto m p.1 (choicesFast m p.1) p.2 useExtra).1 :=
            runSeedAuto_present hlo hhi hg hs ha h1ok
          have ⟨_, hw, _⟩ := hp1
          have hne : ¬ ((runSeedAuto m p.1 (choicesFast m p.1) p.2 useExtra).1.width == 0) = true := by
            rw [beq_iff_eq]; omega
          rw [ite_eq_right hne]
          exact ⟨_, List.mem_cons_self, hp1⟩
        · right; exact hrest
  obtain ⟨D, hD, hDp⟩ := hfold seeds ([], true) (Or.inr hp) hchk.1
  exact verifyLeafDeck_transfer hs.toNormal (PresentG.of_joinTree (List.mem_reverse.mpr hD) hDp) hchk.2


def checkMidSeedMeta (m a : ℕ) (auts : List (List ℕ)) (wMax : ℕ) : Bool :=
  let r := collectMidC0List m a auts (validC0s m a auts)
  r.2 && decide (r.1.width ≤ wMax)

theorem seedCovered_of_midMeta {m a wMax : ℕ} {auts : List (List ℕ)}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hmeta : checkMidSeedMeta m a auts wMax = true)
    (hr : MidRangeCovered m (collectMidC0List m a auts (validC0s m a auts)).1 0 wMax) :
    ∀ G : SimpleGraph V, Good G → StrongNormal G m → KnownA G m a → Transfer G := by
  unfold checkMidSeedMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  exact seedCovered_of_midDeck hlo hhi hmeta.1 hmeta.2 hr

def checkMidSliceMeta (m a : ℕ) (auts : List (List ℕ)) (lo hi wMax : ℕ) : Bool :=
  let r := collectMidSlice m a auts lo hi
  r.2 && decide (r.1.width ≤ wMax)

theorem c0SliceCovered_of_midMeta {m a lo hi wMax : ℕ} {auts : List (List ℕ)}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hmeta : checkMidSliceMeta m a auts lo hi wMax = true)
    (hr : MidRangeCovered m (collectMidSlice m a auts lo hi).1 0 wMax) :
    C0SliceCovered m a auts lo hi := by
  unfold checkMidSliceMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  exact c0SliceCovered_of_midDeck hlo hhi hmeta.1 hmeta.2 hr

def SeedCov (m a : ℕ) : Prop :=
  ∀ G : SimpleGraph V, Good G → StrongNormal G m → KnownA G m a → Transfer G

theorem list_cov_append {m : ℕ} {l1 l2 : List ℕ}
    (h1 : ∀ a ∈ l1, SeedCov m a) (h2 : ∀ a ∈ l2, SeedCov m a) :
    ∀ a ∈ l1 ++ l2, SeedCov m a := by
  intro a ha; rcases List.mem_append.mp ha with h | h
  · exact h1 a h
  · exact h2 a h

theorem list_cov_single {m a : ℕ} (h : SeedCov m a) : ∀ x ∈ [a], SeedCov m x := by
  intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h

theorem list_cov_batch {m : ℕ} {bs : List (ℕ × List (List ℕ))}
    (h : ∀ p ∈ bs, SeedCov m p.1) : ∀ a ∈ bs.map Prod.fst, SeedCov m a := by
  intro a ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact h p hp

end Vizing13

end
