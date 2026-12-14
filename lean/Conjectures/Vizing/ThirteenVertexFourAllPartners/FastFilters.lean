import Conjectures.Vizing.ThirteenVertexFourAllPartners.FastCore

section

open Finset
open scoped Classical

namespace Vizing13

/-! # Flat 13x13 Array-backed matrices and 12x12 graph decks -/


/-! # Zero-Array GDeck (M13) graph representation, lowM13/highM13, and colsToGraphDeck -/

def CarriesG (G : SimpleGraph V) (r : ℕ) (cells : M13) (h : ℕ) : Prop :=
  Carries G r (m13get cells) h

def PresentG (G : SimpleGraph V) (r : ℕ) (D : GDeck) : Prop :=
  ∃ h < D.width, CarriesG G r D.cells h

theorem PresentG.left {G : SimpleGraph V} {r : ℕ} {a : GDeck}
    (hp : PresentG G r a) (b : GDeck) : PresentG G r (gdJoin a b) := by
  obtain ⟨h, hh, hc⟩ := hp
  refine ⟨h, by rw [gdJoin_width]; omega, fun i j hij hi hj => ?_⟩
  rw [gdJoin_left a b hh]
  exact hc i j hij hi hj

theorem PresentG.right {G : SimpleGraph V} {r : ℕ} {b : GDeck}
    (hp : PresentG G r b) (a : GDeck) : PresentG G r (gdJoin a b) := by
  obtain ⟨h, hh, hc⟩ := hp
  refine ⟨a.width + h, by rw [gdJoin_width]; omega, fun i j hij hi hj => ?_⟩
  rw [gdJoin_right a b hh]
  exact hc i j hij hi hj

theorem narrowGraph_presentG {G : SimpleGraph V} {r full width active : ℕ} {cells : M13}
    {h : ℕ} (ha : active.testBit h = true) (hc : CarriesG G r cells h)
    (hv : (narrowGraph full width active cells).2 = true) :
    PresentG G r (narrowGraph full width active cells).1 := by
  have hne : active ≠ 0 := fun h0 => by subst h0; simp at ha
  have hm := narrowGraph_moves hv hne
  obtain ⟨h', hh', hkeep⟩ := hm.reach h ha
  dsimp only at hkeep
  refine ⟨h', ones_bit.mp hh', fun i j hij hi hj => ?_⟩
  rw [hkeep i.val j.val]
  exact hc i j hij hi hj

def lowM13 (m r full : ℕ) (cells : M13) : M13 :=
  m13ofFn fun i j =>
    if i = j then full
    else if i = 12 ∨ j = 12 then (if m ≤ i ∧ m ≤ j then full else 0)
    else
      let a := min i j
      let b := max i j
      if a < r then m13get cells a b else 0

def highM13 (m r full : ℕ) (cells : M13) : M13 :=
  m13ofFn fun i j =>
    if i = j then full
    else if i = 12 ∨ j = 12 then (if m ≤ i ∧ m ≤ j then full else 0)
    else
      let a := min i j
      let b := max i j
      if a < r then m13get cells a b else full

private theorem m13get_lowM13 {m r full : ℕ} (cells : M13) {x y : ℕ} (hx : x < 13) (hy : y < 13) :
    m13get (lowM13 m r full cells) x y = lowMatrix m r full (m13get cells) x y := by
  unfold lowM13 lowMatrix readEdge
  rw [m13get_ofFn _ hx hy]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hmn : min x y ≠ max x y := by omega
    simp only [hxy, hmn, ite_false]
    by_cases h12 : x = 12 ∨ y = 12
    · have hmax : max x y = 12 := by omega
      have hge12 : 12 ≤ max x y := by omega
      have hmin_le : (m ≤ min x y) ↔ (m ≤ x ∧ m ≤ y) := by omega
      rw [ite_eq_left h12, ite_eq_left hge12]
      by_cases hm : m ≤ x ∧ m ≤ y
      · rw [ite_eq_left hm, ite_eq_left (hmin_le.mpr hm)]
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmin_le.mp h))]
    · have hlt12 : ¬ (12 ≤ max x y) := by omega
      rw [ite_eq_right h12, ite_eq_right hlt12]

private theorem m13get_highM13 {m r full : ℕ} (cells : M13) {x y : ℕ} (hx : x < 13) (hy : y < 13) :
    m13get (highM13 m r full cells) x y = highMatrix m r full (m13get cells) x y := by
  unfold highM13 highMatrix readEdge
  rw [m13get_ofFn _ hx hy]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hmn : min x y ≠ max x y := by omega
    simp only [hxy, hmn, ite_false]
    by_cases h12 : x = 12 ∨ y = 12
    · have hge12 : 12 ≤ max x y := by omega
      have hmin_le : (m ≤ min x y) ↔ (m ≤ x ∧ m ≤ y) := by omega
      rw [ite_eq_left h12, ite_eq_left hge12]
      by_cases hm : m ≤ x ∧ m ≤ y
      · rw [ite_eq_left hm, ite_eq_left (hmin_le.mpr hm)]
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmin_le.mp h))]
    · have hlt12 : ¬ (12 ≤ max x y) := by omega
      rw [ite_eq_right h12, ite_eq_right hlt12]

theorem lowM13_highM13_sandwich {G : SimpleGraph V} {m r full h : ℕ} {cells : M13}
    (hf : full.testBit h = true) (hn : Normal G m) (hc : CarriesG G r cells h) :
    Sandwich G (m13get (lowM13 m r full cells)) (m13get (highM13 m r full cells)) h := by
  have hs := hc.sandwich hn hf
  refine ⟨fun x y hbit => ?_, fun x y hcv => ?_⟩
  · rw [m13get_lowM13 cells x.isLt y.isLt] at hbit
    exact hs.lower x y hbit
  · rw [m13get_highM13 cells x.isLt y.isLt]
    exact hs.upper x y hcv

theorem lowM13_encodes {G : SimpleGraph V} {m full h : ℕ} {cells : M13}
    (hf : full.testBit h = true) (hn : Normal G m) (hc : CarriesG G 11 cells h) :
    Encodes G (m13get (lowM13 m 11 full cells)) h := by
  have he := hc.encodes hn hf
  intro x y
  rw [m13get_lowM13 cells x.isLt y.isLt]
  exact he x y

def colsToGraphDeck (m a : ℕ) (D : CDeck) : GDeck :=
  if D.width = 0 then GDeck.empty
  else
    let full := ones D.width
    ⟨D.width, m13ofFn fun i j =>
      if i < j ∧ j < 12 then
        if j < m then (if aCell a i j then full else 0)
        else if i < m then m8get D.cells i (j - m)
        else 0
      else 0⟩

theorem colsToGraphDeck_present {G : SimpleGraph V} {m a : ℕ} {D : CDeck}
    (ha : KnownA G m a) (hp : PresentCols G m D) :
    PresentG G m (colsToGraphDeck m a D) := by
  obtain ⟨h, hh, hc⟩ := hp
  have hne : D.width ≠ 0 := by omega
  have hw : (colsToGraphDeck m a D).width = D.width := by
    unfold colsToGraphDeck; rw [ite_eq_right hne]
  refine ⟨h, hw.symm ▸ hh, fun i j hij hi hj => ?_⟩
  have hget : m13get (colsToGraphDeck m a D).cells i.val j.val =
      if j.val < m then (if aCell a i.val j.val then ones D.width else 0)
      else m8get D.cells i.val (j.val - m) := by
    unfold colsToGraphDeck
    rw [ite_eq_right hne]
    dsimp only
    rw [m13get_ofFn _ i.isLt j.isLt]
    have h1 : i.val < j.val ∧ j.val < 12 := ⟨hij, hj⟩
    rw [ite_eq_left h1]
    by_cases hjm : j.val < m
    · rw [ite_eq_left hjm, ite_eq_left hjm]
    · rw [ite_eq_right hjm, ite_eq_right hjm, ite_eq_left hi]
  change (m13get (colsToGraphDeck m a D).cells i.val j.val).testBit h = true ↔ Cvr G i j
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

def openRowF (L : Matrix) (s y : ℕ) : ℕ :=
  if y = s then 0 else L s y

def fastDegreePass (full m : ℕ) (L : Matrix) : ℕ :=
  allB full (fun s => fsX full (atLeastBitsF full 13 (openRowF L s) (13 - m))) 13

def atCapF (full m : ℕ) (L : Matrix) (s : ℕ) : ℕ :=
  atLeastBitsF full 13 (openRowF L s) (12 - m)

private theorem openRowF_count {G : SimpleGraph V} {L U : Matrix} {h : ℕ}
    (hh : Sandwich G L U h) (x : V) :
    ((List.range 13).filter fun y => (openRowF L x.val y).testBit h).length ≤ degree G x := by
  have hnd : ((List.range 13).filter fun y => (openRowF L x.val y).testBit h).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let S := ((List.range 13).filter fun y => (openRowF L x.val y).testBit h).toFinset
  have hle : S.card ≤ (neighbors G x).card := by
    refine Finset.card_le_card_of_injOn (fun y => if hy : y < 13 then (⟨y, hy⟩ : V) else 0) ?_ ?_
    · intro y hy
      obtain ⟨hyr, htb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hy)
      have hy13 : y < 13 := List.mem_range.mp hyr
      dsimp only
      rw [dite_eq_left hy13]
      by_cases hyx : y = x.val
      · simp [openRowF, hyx] at htb
      · rw [openRowF, ite_eq_right hyx] at htb
        have hcv := hh.lower x ⟨y, hy13⟩ htb
        exact mem_neighbors.mpr (hcv.resolve_left (fun e => hyx (congrArg Fin.val e).symm))
    · intro y1 hy1 y2 hy2 heq
      have h1 : y1 < 13 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hy1)).1
      have h2 : y2 < 13 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hy2)).1
      dsimp only at heq
      rw [dite_eq_left h1, dite_eq_left h2] at heq
      exact congrArg Fin.val heq
  exact hle

theorem fastDegreePass_bit {G : SimpleGraph V} {L U : Matrix} {h full m : ℕ}
    (hf : full.testBit h = true) (hm : m ≤ 12) (hh : Sandwich G L U h) (hn : Normal G m) :
    (fastDegreePass full m L).testBit h = true := by
  rw [fastDegreePass, allB_bit hf]
  intro s hs
  rw [natNeg_bit hf]
  intro hge
  rw [atLeastBitsF_bit hf] at hge
  have h1 := openRowF_count hh ⟨s, hs⟩
  dsimp only at h1
  have h2 := hn.cap ⟨s, hs⟩
  omega

theorem atCapF_forces {G : SimpleGraph V} {L U : Matrix} {h full m : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hn : Normal G m)
    {x y : V} (hc : (atCapF full m L x.val).testBit h = true) (hne : x ≠ y) (ha : Cvr G x y) :
    (L x.val y.val).testBit h = true := by
  rw [atCapF, atLeastBitsF_bit hf] at hc
  by_contra hnot
  have hnd : ((List.range 13).filter fun z => (openRowF L x.val z).testBit h).Nodup :=
    List.nodup_range.filter _
  let S := ((List.range 13).filter fun z => (openRowF L x.val z).testBit h).toFinset
  have hcard : S.card = ((List.range 13).filter fun z => (openRowF L x.val z).testBit h).length :=
    List.toFinset_card_of_nodup hnd
  let T : Finset V := S.image fun z => if hz : z < 13 then ⟨z, hz⟩ else 0
  have hTcard : T.card = S.card := by
    apply card_image_of_injOn
    intro z1 hz1 z2 hz2 heq
    have h1 : z1 < 13 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hz1)).1
    have h2 : z2 < 13 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hz2)).1
    dsimp only at heq
    rw [dite_eq_left h1, dite_eq_left h2] at heq
    exact congrArg Fin.val heq
  have hsub : insert y T ⊆ neighbors G x := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hvT
    · exact mem_neighbors.mpr (ha.resolve_left hne)
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hvT
      obtain ⟨hzr, htb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
      have hz13 : z < 13 := List.mem_range.mp hzr
      rw [dite_eq_left hz13]
      by_cases hzx : z = x.val
      · simp [openRowF, hzx] at htb
      · rw [openRowF, ite_eq_right hzx] at htb
        exact mem_neighbors.mpr ((hh.lower x ⟨z, hz13⟩ htb).resolve_left (fun e => hzx (congrArg Fin.val e).symm))
  have hynot : y ∉ T := by
    intro hyT
    obtain ⟨z, hz, heq⟩ := mem_image.mp hyT
    obtain ⟨hzr, htb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
    have hz13 : z < 13 := List.mem_range.mp hzr
    rw [dite_eq_left hz13] at heq
    have hzy : z = y.val := congrArg Fin.val heq
    subst hzy
    have hne' : y.val ≠ x.val := fun e => hne (Fin.ext e.symm)
    rw [openRowF, ite_eq_right hne'] at htb
    exact hnot htb
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hynot, hTcard, hcard] at hle
  have hcap := hn.cap x
  change (neighbors G x).card ≤ 12 - m at hcap
  omega

def triFullF (full : ℕ) (M : Matrix) (i j k : ℕ) : ℕ :=
  allB full (fun z => fsO (M i z) (fsO (M j z) (M k z))) 13

def noTriF (full : ℕ) (M : Matrix) : ℕ :=
  fsX full (anyB (fun i => anyB (fun j => anyB (fun k => triFullF full M i j k) j) i) 13)

theorem noTriF_bit {G : SimpleGraph V} {L U : Matrix} {h full : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hg : Robust G) :
    (noTriF full L).testBit h = true := by
  rw [noTriF, natNeg_bit hf]
  intro hbad
  rw [anyB_bit] at hbad
  obtain ⟨i, hi, hbad⟩ := hbad
  rw [anyB_bit] at hbad
  obtain ⟨j, hj, hbad⟩ := hbad
  rw [anyB_bit] at hbad
  obtain ⟨k, hk, htri⟩ := hbad
  rw [triFullF, allB_bit hf] at htri
  obtain ⟨z, hzi, hzj, hzk⟩ := hg ⟨i, hi⟩ ⟨j, by omega⟩ ⟨k, by omega⟩
  have hcov := htri z.val z.isLt
  rw [natLor_bit, natLor_bit] at hcov
  rcases hcov with h1 | h2 | h3
  · exact hzi (hh.lower _ _ h1)
  · exact hzj (hh.lower _ _ h2)
  · exact hzk (hh.lower _ _ h3)

def noTriFront (full m : ℕ) (M : Matrix) : ℕ :=
  let b := 12 - m
  let aab := anyB (fun i => anyB (fun j => anyB (fun t =>
    allB full (fun z => fsO (M i z) (fsO (M j z) (M (m + t) z))) 12) b) i) m
  let abb := anyB (fun i => anyB (fun t1 => anyB (fun t2 =>
    allB full (fun z => fsO (M i z) (fsO (M (m + t1) z) (M (m + t2) z))) 12) t1) b) m
  fsX full (fsO aab abb)

theorem noTriFront_bit {G : SimpleGraph V} {L U : Matrix} {h full m : ℕ}
    (hf : full.testBit h = true) (hm : m ≤ 8) (hh : Sandwich G L U h) (hg : Robust G) (hn : Normal G m) :
    (noTriFront full m L).testBit h = true := by
  rw [noTriFront, natNeg_bit hf]
  intro hbad
  rw [natLor_bit] at hbad
  rcases hbad with haab | habb
  · rw [anyB_bit] at haab; obtain ⟨i, hi, haab⟩ := haab
    rw [anyB_bit] at haab; obtain ⟨j, hj, haab⟩ := haab
    rw [anyB_bit] at haab; obtain ⟨t, ht, hcov⟩ := haab
    rw [allB_bit hf] at hcov
    obtain ⟨z, hzi, hzj, hzt⟩ := hg ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨m + t, by omega⟩
    by_cases hz12 : z.val < 12
    · have hc := hcov z.val hz12
      rw [natLor_bit, natLor_bit] at hc
      rcases hc with h1 | h2 | h3
      · exact hzi (hh.lower _ _ h1)
      · exact hzj (hh.lower _ _ h2)
      · exact hzt (hh.lower _ _ h3)
    · have hz_eq : z = 12 := Fin.ext (by omega)
      subst hz_eq
      exact hzt (cvr_comm.mp ((hn.root ⟨m + t, by omega⟩).mpr (by change m ≤ m + t; omega)))
  · rw [anyB_bit] at habb; obtain ⟨i, hi, habb⟩ := habb
    rw [anyB_bit] at habb; obtain ⟨t1, ht1, habb⟩ := habb
    rw [anyB_bit] at habb; obtain ⟨t2, ht2, hcov⟩ := habb
    rw [allB_bit hf] at hcov
    obtain ⟨z, hzi, hzt1, hzt2⟩ := hg ⟨i, by omega⟩ ⟨m + t1, by omega⟩ ⟨m + t2, by omega⟩
    by_cases hz12 : z.val < 12
    · have hc := hcov z.val hz12
      rw [natLor_bit, natLor_bit] at hc
      rcases hc with h1 | h2 | h3
      · exact hzi (hh.lower _ _ h1)
      · exact hzt1 (hh.lower _ _ h2)
      · exact hzt2 (hh.lower _ _ h3)
    · have hz_eq : z = 12 := Fin.ext (by omega)
      subst hz_eq
      exact hzt1 (cvr_comm.mp ((hn.root ⟨m + t1, by omega⟩).mpr (by change m ≤ m + t1; omega)))


def noPackF (full : ℕ) (M : Matrix) : ℕ :=
  let meet : M13 := m13ofFn fun i j =>
    if j < i then anyB (fun z => fsL (M i z) (M j z)) 13 else full
  fsX full (anyB (fun i =>
    anyB (fun j =>
      let noij := fsX full (m13get meet i j)
      anyB (fun k =>
        fsL noij (fsL (fsX full (m13get meet i k)) (fsX full (m13get meet j k)))) j) i) 13)

theorem noPackF_bit {G : SimpleGraph V} {L U : Matrix} {h full : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hp : SmallPack G) :
    (noPackF full U).testBit h = true := by
  unfold noPackF
  set meet : M13 := m13ofFn fun i j =>
    if j < i then anyB (fun z => fsL (U i z) (U j z)) 13 else full
  have hmeet (x y : V) (hyx : y < x) :
      Meet G x y → (m13get meet x.val y.val).testBit h = true := by
    rintro ⟨z, hxz, hyz⟩
    have hget : m13get meet x.val y.val = anyB (fun w => fsL (U x.val w) (U y.val w)) 13 := by
      dsimp only [meet]
      rw [m13get_ofFn _ x.isLt y.isLt, ite_eq_left (show y.val < x.val from hyx)]
    rw [hget, anyB_bit]
    exact ⟨z.val, z.isLt, natLand_bit.mpr ⟨hh.upper x z hxz, hh.upper y z hyz⟩⟩
  rw [natNeg_bit hf]
  intro hbad
  rw [anyB_bit] at hbad; obtain ⟨i, hi, hbad⟩ := hbad
  rw [anyB_bit] at hbad; obtain ⟨j, hj, hbad⟩ := hbad
  rw [anyB_bit] at hbad; obtain ⟨k, hk, h3⟩ := hbad
  rw [natLand_bit, natLand_bit, natNeg_bit hf, natNeg_bit hf, natNeg_bit hf] at h3
  let vx : V := ⟨i, hi⟩
  let vy : V := ⟨j, by omega⟩
  let vz : V := ⟨k, by omega⟩
  have hne1 : ¬ Meet G vx vy := fun hm => h3.1 (hmeet vx vy hj hm)
  have hne2 : ¬ Meet G vx vz := fun hm => h3.2.1 (hmeet vx vz (by change k < i; omega) hm)
  have hne3 : ¬ Meet G vy vz := fun hm => h3.2.2 (hmeet vy vz hk hm)
  rcases hp vx vy vz with h1 | h2 | h3
  · exact hne1 h1
  · exact hne2 h2
  · exact hne3 h3

private structure Row13 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ
  v8 : ℕ
  v9 : ℕ
  v10 : ℕ
  v11 : ℕ
  v12 : ℕ

private def Row13.get (r : Row13) : ℕ → ℕ
  | 0 => r.v0 | 1 => r.v1 | 2 => r.v2 | 3 => r.v3 | 4 => r.v4 | 5 => r.v5 | 6 => r.v6
  | 7 => r.v7 | 8 => r.v8 | 9 => r.v9 | 10 => r.v10 | 11 => r.v11 | _ => r.v12

private def goKStep (full : ℕ) (LM UM : Matrix) (i j k : ℕ) (r : Row13) : Row13 :=
  let u0 := fsO (UM i 0) (fsO (UM j 0) (UM k 0))
  let u1 := fsO (UM i 1) (fsO (UM j 1) (UM k 1))
  let u2 := fsO (UM i 2) (fsO (UM j 2) (UM k 2))
  let u3 := fsO (UM i 3) (fsO (UM j 3) (UM k 3))
  let u4 := fsO (UM i 4) (fsO (UM j 4) (UM k 4))
  let u5 := fsO (UM i 5) (fsO (UM j 5) (UM k 5))
  let u6 := fsO (UM i 6) (fsO (UM j 6) (UM k 6))
  let u7 := fsO (UM i 7) (fsO (UM j 7) (UM k 7))
  let u8 := fsO (UM i 8) (fsO (UM j 8) (UM k 8))
  let u9 := fsO (UM i 9) (fsO (UM j 9) (UM k 9))
  let u10 := fsO (UM i 10) (fsO (UM j 10) (UM k 10))
  let u11 := fsO (UM i 11) (fsO (UM j 11) (UM k 11))
  let u12 := fsO (UM i 12) (fsO (UM j 12) (UM k 12))
  let p1 := u0; let p2 := fsL p1 u1; let p3 := fsL p2 u2; let p4 := fsL p3 u3
  let p5 := fsL p4 u4; let p6 := fsL p5 u5; let p7 := fsL p6 u6; let p8 := fsL p7 u7
  let p9 := fsL p8 u8; let p10 := fsL p9 u9; let p11 := fsL p10 u10; let p12 := fsL p11 u11
  let s11 := u12; let s10 := fsL u11 s11; let s9 := fsL u10 s10; let s8 := fsL u9 s9
  let s7 := fsL u8 s8; let s6 := fsL u7 s7; let s5 := fsL u6 s6; let s4 := fsL u5 s5
  let s3 := fsL u4 s4; let s2 := fsL u3 s3; let s1 := fsL u2 s2; let s0 := fsL u1 s1
  ⟨fsO r.v0 (fsL s0 (fsX full (fsO (LM i 0) (fsO (LM j 0) (LM k 0))))),
   fsO r.v1 (fsL (fsL p1 s1) (fsX full (fsO (LM i 1) (fsO (LM j 1) (LM k 1))))),
   fsO r.v2 (fsL (fsL p2 s2) (fsX full (fsO (LM i 2) (fsO (LM j 2) (LM k 2))))),
   fsO r.v3 (fsL (fsL p3 s3) (fsX full (fsO (LM i 3) (fsO (LM j 3) (LM k 3))))),
   fsO r.v4 (fsL (fsL p4 s4) (fsX full (fsO (LM i 4) (fsO (LM j 4) (LM k 4))))),
   fsO r.v5 (fsL (fsL p5 s5) (fsX full (fsO (LM i 5) (fsO (LM j 5) (LM k 5))))),
   fsO r.v6 (fsL (fsL p6 s6) (fsX full (fsO (LM i 6) (fsO (LM j 6) (LM k 6))))),
   fsO r.v7 (fsL (fsL p7 s7) (fsX full (fsO (LM i 7) (fsO (LM j 7) (LM k 7))))),
   fsO r.v8 (fsL (fsL p8 s8) (fsX full (fsO (LM i 8) (fsO (LM j 8) (LM k 8))))),
   fsO r.v9 (fsL (fsL p9 s9) (fsX full (fsO (LM i 9) (fsO (LM j 9) (LM k 9))))),
   fsO r.v10 (fsL (fsL p10 s10) (fsX full (fsO (LM i 10) (fsO (LM j 10) (LM k 10))))),
   fsO r.v11 (fsL (fsL p11 s11) (fsX full (fsO (LM i 11) (fsO (LM j 11) (LM k 11))))),
   fsO r.v12 (fsL p12 (fsX full (fsO (LM i 12) (fsO (LM j 12) (LM k 12)))))⟩

private def goK (full : ℕ) (LM UM : Matrix) (i j : ℕ) : ℕ → Row13 → Row13
  | 0, r => r
  | k + 1, r => goK full LM UM i j k (goKStep full LM UM i j k r)

private def goJ (full : ℕ) (LM UM : Matrix) (i : ℕ) : ℕ → Row13 → Row13
  | 0, r => r
  | j + 1, r => goJ full LM UM i j (goK full LM UM i j (j + 1) r)

private def zeroRow13 : Row13 := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0⟩

private def initRow13 (M : Matrix) (i : ℕ) : Row13 :=
  ⟨M i 0, M i 1, M i 2, M i 3, M i 4, M i 5, M i 6, M i 7, M i 8, M i 9, M i 10, M i 11, M i 12⟩

private theorem initRow13_get (M : Matrix) (i y : ℕ) (hy : y < 13) :
    (initRow13 M i).get y = M i y := by
  interval_cases y <;> rfl

private theorem goKStep_bit {full h i j k y : ℕ} {LM UM : Matrix}
    (hf : full.testBit h = true) (hy : y < 13) (r : Row13) :
    ((goKStep full LM UM i j k r).get y).testBit h = true ↔
      (r.get y).testBit h = true ∨
      ((∀ x < 13, x ≠ y → (fsO (UM i x) (fsO (UM j x) (UM k x))).testBit h = true) ∧
       (fsO (LM i y) (fsO (LM j y) (LM k y))).testBit h ≠ true) := by
  set u := fun x => fsO (UM i x) (fsO (UM j x) (UM k x))
  set p1 := u 0
  set p2 := fsL p1 (u 1)
  set p3 := fsL p2 (u 2)
  set p4 := fsL p3 (u 3)
  set p5 := fsL p4 (u 4)
  set p6 := fsL p5 (u 5)
  set p7 := fsL p6 (u 6)
  set p8 := fsL p7 (u 7)
  set p9 := fsL p8 (u 8)
  set p10 := fsL p9 (u 9)
  set p11 := fsL p10 (u 10)
  set p12 := fsL p11 (u 11)
  set s11 := u 12
  set s10 := fsL (u 11) s11
  set s9 := fsL (u 10) s10
  set s8 := fsL (u 9) s9
  set s7 := fsL (u 8) s8
  set s6 := fsL (u 7) s7
  set s5 := fsL (u 6) s6
  set s4 := fsL (u 5) s5
  set s3 := fsL (u 4) s4
  set s2 := fsL (u 3) s3
  set s1 := fsL (u 2) s2
  set s0 := fsL (u 1) s1
  have hp1 : p1.testBit h = true ↔ ∀ x < 1, (u x).testBit h = true :=
    ⟨fun h1 x hx => (show x = 0 by omega) ▸ h1, fun hall => hall 0 (by decide)⟩
  have hpStep (a : ℕ) (n : ℕ) (ha : a.testBit h = true ↔ ∀ x < n, (u x).testBit h = true) :
      (fsL a (u n)).testBit h = true ↔ ∀ x < n + 1, (u x).testBit h = true := by
    rw [natLand_bit, ha]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
      · exact h1 x hlt
      · exact h2
    · intro hall; exact ⟨fun x hx => hall x (Nat.lt_succ_of_lt hx), hall n (Nat.lt_succ_self n)⟩
  have hp2 := hpStep p1 1 hp1
  have hp3 := hpStep p2 2 hp2
  have hp4 := hpStep p3 3 hp3
  have hp5 := hpStep p4 4 hp4
  have hp6 := hpStep p5 5 hp5
  have hp7 := hpStep p6 6 hp6
  have hp8 := hpStep p7 7 hp7
  have hp9 := hpStep p8 8 hp8
  have hp10 := hpStep p9 9 hp9
  have hp11 := hpStep p10 10 hp10
  have hp12 := hpStep p11 11 hp11
  have hs11 : s11.testBit h = true ↔ ∀ x, 11 < x → x < 13 → (u x).testBit h = true :=
    ⟨fun h1 x hlo hhi => (show x = 12 by omega) ▸ h1, fun hall => hall 12 (by decide) (by decide)⟩
  have hsStep (a : ℕ) (n : ℕ) (hn : n < 12) (ha : a.testBit h = true ↔ ∀ x, n + 1 < x → x < 13 → (u x).testBit h = true) :
      (fsL (u (n + 1)) a).testBit h = true ↔ ∀ x, n < x → x < 13 → (u x).testBit h = true := by
    rw [natLand_bit, ha]
    constructor
    · rintro ⟨h1, h2⟩ x hlo hhi
      by_cases heq : x = n + 1
      · subst heq; exact h1
      · exact h2 x (by omega) hhi
    · intro hall; exact ⟨hall (n + 1) (by omega) (by omega), fun x hlo hhi => hall x (by omega) hhi⟩
  have hs10 := hsStep s11 10 (by decide) hs11
  have hs9 := hsStep s10 9 (by decide) hs10
  have hs8 := hsStep s9 8 (by decide) hs9
  have hs7 := hsStep s8 7 (by decide) hs8
  have hs6 := hsStep s7 6 (by decide) hs7
  have hs5 := hsStep s6 5 (by decide) hs6
  have hs4 := hsStep s5 4 (by decide) hs5
  have hs3 := hsStep s4 3 (by decide) hs4
  have hs2 := hsStep s3 2 (by decide) hs3
  have hs1 := hsStep s2 1 (by decide) hs2
  have hs0 := hsStep s1 0 (by decide) hs1
  have hcombine (n : ℕ) (hn : n < 13) (p s : ℕ)
      (hp : p.testBit h = true ↔ ∀ x < n, (u x).testBit h = true)
      (hs : s.testBit h = true ↔ ∀ x, n < x → x < 13 → (u x).testBit h = true) :
      (fsL p s).testBit h = true ↔ ∀ x < 13, x ≠ n → (u x).testBit h = true := by
    rw [natLand_bit, hp, hs]
    constructor
    · rintro ⟨h1, h2⟩ x hx hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h1 x hlt
      · exact h2 x hgt hx
    · intro hall
      exact ⟨fun x hx => hall x (by omega) (by omega), fun x hlo hhi => hall x hhi (by omega)⟩
  interval_cases y
  · change (fsO r.v0 (fsL s0 (fsX full (fsO (LM i 0) (fsO (LM j 0) (LM k 0)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hs0, natNeg_bit hf]
    exact ⟨fun h1 => h1.imp id (fun ⟨ha, hb⟩ => ⟨fun x hx hne => ha x (by omega) hx, hb⟩),
           fun h1 => h1.imp id (fun ⟨ha, hb⟩ => ⟨fun x hlo hhi => ha x hhi (by omega), hb⟩)⟩
  · change (fsO r.v1 (fsL (fsL p1 s1) (fsX full (fsO (LM i 1) (fsO (LM j 1) (LM k 1)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 1 (by decide) p1 s1 hp1 hs1, natNeg_bit hf]; rfl
  · change (fsO r.v2 (fsL (fsL p2 s2) (fsX full (fsO (LM i 2) (fsO (LM j 2) (LM k 2)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 2 (by decide) p2 s2 hp2 hs2, natNeg_bit hf]; rfl
  · change (fsO r.v3 (fsL (fsL p3 s3) (fsX full (fsO (LM i 3) (fsO (LM j 3) (LM k 3)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 3 (by decide) p3 s3 hp3 hs3, natNeg_bit hf]; rfl
  · change (fsO r.v4 (fsL (fsL p4 s4) (fsX full (fsO (LM i 4) (fsO (LM j 4) (LM k 4)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 4 (by decide) p4 s4 hp4 hs4, natNeg_bit hf]; rfl
  · change (fsO r.v5 (fsL (fsL p5 s5) (fsX full (fsO (LM i 5) (fsO (LM j 5) (LM k 5)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 5 (by decide) p5 s5 hp5 hs5, natNeg_bit hf]; rfl
  · change (fsO r.v6 (fsL (fsL p6 s6) (fsX full (fsO (LM i 6) (fsO (LM j 6) (LM k 6)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 6 (by decide) p6 s6 hp6 hs6, natNeg_bit hf]; rfl
  · change (fsO r.v7 (fsL (fsL p7 s7) (fsX full (fsO (LM i 7) (fsO (LM j 7) (LM k 7)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 7 (by decide) p7 s7 hp7 hs7, natNeg_bit hf]; rfl
  · change (fsO r.v8 (fsL (fsL p8 s8) (fsX full (fsO (LM i 8) (fsO (LM j 8) (LM k 8)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 8 (by decide) p8 s8 hp8 hs8, natNeg_bit hf]; rfl
  · change (fsO r.v9 (fsL (fsL p9 s9) (fsX full (fsO (LM i 9) (fsO (LM j 9) (LM k 9)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 9 (by decide) p9 s9 hp9 hs9, natNeg_bit hf]; rfl
  · change (fsO r.v10 (fsL (fsL p10 s10) (fsX full (fsO (LM i 10) (fsO (LM j 10) (LM k 10)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 10 (by decide) p10 s10 hp10 hs10, natNeg_bit hf]; rfl
  · change (fsO r.v11 (fsL (fsL p11 s11) (fsX full (fsO (LM i 11) (fsO (LM j 11) (LM k 11)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hcombine 11 (by decide) p11 s11 hp11 hs11, natNeg_bit hf]; rfl
  · change (fsO r.v12 (fsL p12 (fsX full (fsO (LM i 12) (fsO (LM j 12) (LM k 12)))))).testBit h = true ↔ _
    rw [natLor_bit, natLand_bit, hp12, natNeg_bit hf]
    exact ⟨fun h1 => h1.imp id (fun ⟨ha, hb⟩ => ⟨fun x hx hne => ha x (by omega), hb⟩),
           fun h1 => h1.imp id (fun ⟨ha, hb⟩ => ⟨fun x hx => ha x (by omega) (by omega), hb⟩)⟩

private theorem goK_bit {full h i j y : ℕ} {LM UM : Matrix}
    (hf : full.testBit h = true) (hy : y < 13) :
    ∀ n (r : Row13),
      ((goK full LM UM i j n r).get y).testBit h = true ↔
        (r.get y).testBit h = true ∨
        ∃ k < n, (∀ x < 13, x ≠ y → (fsO (UM i x) (fsO (UM j x) (UM k x))).testBit h = true) ∧
          (fsO (LM i y) (fsO (LM j y) (LM k y))).testBit h ≠ true
  | 0, _ => by simp [goK]
  | n + 1, r => by
    rw [goK, goK_bit hf hy n, goKStep_bit hf hy]
    constructor
    · rintro ((hr | hhit) | ⟨k, hk, h1, h2⟩)
      · exact Or.inl hr
      · exact Or.inr ⟨n, Nat.lt_succ_self n, hhit⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · rintro (hr | ⟨k, hk, h1, h2⟩)
      · exact Or.inl (Or.inl hr)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inr ⟨k, hlt, h1, h2⟩
        · exact Or.inl (Or.inr ⟨h1, h2⟩)

private theorem goJ_bit {full h i y : ℕ} {LM UM : Matrix}
    (hf : full.testBit h = true) (hy : y < 13) :
    ∀ n (r : Row13),
      ((goJ full LM UM i n r).get y).testBit h = true ↔
        (r.get y).testBit h = true ∨
        ∃ j < n, ∃ k ≤ j, (∀ x < 13, x ≠ y → (fsO (UM i x) (fsO (UM j x) (UM k x))).testBit h = true) ∧
          (fsO (LM i y) (fsO (LM j y) (LM k y))).testBit h ≠ true
  | 0, _ => by simp [goJ]
  | n + 1, r => by
    rw [goJ, goJ_bit hf hy n, goK_bit hf hy (n + 1)]
    constructor
    · rintro ((hr | ⟨k, hk, h1, h2⟩) | ⟨j, hj, k, hkj, h1, h2⟩)
      · exact Or.inl hr
      · exact Or.inr ⟨n, Nat.lt_succ_self n, k, Nat.lt_succ_iff.mp hk, h1, h2⟩
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, k, hkj, h1, h2⟩
    · rintro (hr | ⟨j, hj, k, hkj, h1, h2⟩)
      · exact Or.inl (Or.inl hr)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inr ⟨j, hlt, k, hkj, h1, h2⟩
        · exact Or.inl (Or.inr ⟨k, Nat.lt_succ_of_le hkj, h1, h2⟩)


private def orRow13 (a b : Row13) : Row13 :=
  ⟨fsO a.v0 b.v0, fsO a.v1 b.v1, fsO a.v2 b.v2, fsO a.v3 b.v3,
   fsO a.v4 b.v4, fsO a.v5 b.v5, fsO a.v6 b.v6, fsO a.v7 b.v7,
   fsO a.v8 b.v8, fsO a.v9 b.v9, fsO a.v10 b.v10, fsO a.v11 b.v11, fsO a.v12 b.v12⟩

private theorem orRow13_get (a b : Row13) {y : ℕ} (hy : y < 13) :
    (orRow13 a b).get y = fsO (a.get y) (b.get y) := by
  interval_cases y <;> rfl

private def symStep (full : ℕ) (LM UM : Matrix) (i j k : ℕ) (w : R13T Row13) : R13T Row13 :=
  let c := goKStep full LM UM i j k zeroRow13
  let w1 := w.set i (orRow13 (w.get i) c)
  let w2 := w1.set j (orRow13 (w1.get j) c)
  w2.set k (orRow13 (w2.get k) c)

private theorem symStep_bit {full h i j k u y : ℕ} {LM UM : Matrix}
    (hf : full.testBit h = true) (hi : i < 13) (hj : j < 13) (hk : k < 13)
    (hu : u < 13) (hy : y < 13) (w : R13T Row13) :
    (((symStep full LM UM i j k w).get u).get y).testBit h = true ↔
      ((w.get u).get y).testBit h = true ∨
      ((u = i ∨ u = j ∨ u = k) ∧
        (∀ x < 13, x ≠ y → (fsO (UM i x) (fsO (UM j x) (UM k x))).testBit h = true) ∧
        (fsO (LM i y) (fsO (LM j y) (LM k y))).testBit h ≠ true) := by
  have hc_bit : ((goKStep full LM UM i j k zeroRow13).get y).testBit h = true ↔
      (∀ x < 13, x ≠ y → (fsO (UM i x) (fsO (UM j x) (UM k x))).testBit h = true) ∧
      (fsO (LM i y) (fsO (LM j y) (LM k y))).testBit h ≠ true := by
    rw [goKStep_bit hf hy]
    have hz : (zeroRow13.get y).testBit h = false := by interval_cases y <;> exact Nat.zero_testBit h
    simp [hz]
  unfold symStep
  set c := goKStep full LM UM i j k zeroRow13
  set w1 := w.set i (orRow13 (w.get i) c)
  set w2 := w1.set j (orRow13 (w1.get j) c)
  have hget3 : (w2.set k (orRow13 (w2.get k) c)).get u =
      if u = k then orRow13 (w2.get k) c else w2.get u := R13T.get_set w2 hk hu _
  have hget2 : w2.get u = if u = j then orRow13 (w1.get j) c else w1.get u := R13T.get_set w1 hj hu _
  have hget1 : w1.get u = if u = i then orRow13 (w.get i) c else w.get u := R13T.get_set w hi hu _
  have hor (a : Row13) : ((orRow13 a c).get y).testBit h = true ↔ (a.get y).testBit h = true ∨ (c.get y).testBit h = true := by
    rw [orRow13_get a c hy, natLor_bit]
  rw [hget3]
  by_cases huk : u = k
  · subst huk
    rw [ite_eq_left rfl, hor, hget2]
    by_cases huj : u = j
    · subst huj
      rw [ite_eq_left rfl, hor, hget1]
      by_cases hui : u = i
      · subst hui; rw [ite_eq_left rfl, hor, hc_bit]; tauto
      · rw [ite_eq_right hui, hc_bit]; tauto
    · rw [ite_eq_right huj, hget1]
      by_cases hui : u = i
      · subst hui; rw [ite_eq_left rfl, hor, hc_bit]; tauto
      · rw [ite_eq_right hui, hc_bit]; tauto
  · rw [ite_eq_right huk, hget2]
    by_cases huj : u = j
    · subst huj
      rw [ite_eq_left rfl, hor, hget1]
      by_cases hui : u = i
      · subst hui; rw [ite_eq_left rfl, hor, hc_bit]; tauto
      · rw [ite_eq_right hui, hc_bit]; tauto
    · rw [ite_eq_right huj, hget1]
      by_cases hui : u = i
      · subst hui; rw [ite_eq_left rfl, hor, hc_bit]; tauto
      · rw [ite_eq_right hui]; simp [hui, huj, huk]

private def symK (full : ℕ) (LM UM : Matrix) (i j : ℕ) : ℕ → R13T Row13 → R13T Row13
  | 0, w => w
  | k + 1, w => symK full LM UM i j k (symStep full LM UM i j k w)

private def symJ (full : ℕ) (LM UM : Matrix) (i : ℕ) : ℕ → R13T Row13 → R13T Row13
  | 0, w => w
  | j + 1, w => symJ full LM UM i j (symK full LM UM i j (j + 1) w)

private def symI (full : ℕ) (LM UM : Matrix) : ℕ → R13T Row13 → R13T Row13
  | 0, w => w
  | i + 1, w => symI full LM UM i (symJ full LM UM i (i + 1) w)

private theorem symK_mono {full h i j u y : ℕ} {LM UM : Matrix}
    (hf : full.testBit h = true) (hi : i < 13) (hj : j < 13) (hu : u < 13) (hy : y < 13) :
    ∀ n, n ≤ 13 → ∀ w : R13T Row13,
      ((w.get u).get y).testBit h = true → (((symK full LM UM i j n w).get u).get y).testBit h = true
  | 0, _, _, hw => hw
  | n + 1, hn, w, hw =>
    symK_mono hf hi hj hu hy n (by omega) _ ((symStep_bit hf hi hj (by omega) hu hy w).mpr (Or.inl hw))

private theorem symK_hit {full h i j k u y : ℕ} {LM UM : Matrix}
    (hf : full.testBit h = true) (hi : i < 13) (hj : j < 13) (hu : u < 13) (hy : y < 13)
    (h1 : u = i ∨ u = j ∨ u = k)
    (hcov : ∀ x < 13, x ≠ y → (fsO (UM i x) (fsO (UM j x) (UM k x))).testBit h = true)
    (hnc : (fsO (LM i y) (fsO (LM j y) (LM k y))).testBit h ≠ true) :
    ∀ n, n ≤ 13 → k < n → ∀ w : R13T Row13,
      (((symK full LM UM i j n w).get u).get y).testBit h = true
  | 0, _, hk, _ => (Nat.not_lt_zero _ hk).elim
  | n + 1, hn, hk, w => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
    · exact symK_hit hf hi hj hu hy h1 hcov hnc n (by omega) hlt _
    · subst hEq; exact symK_mono hf hi hj hu hy k (by omega) _
        ((symStep_bit hf hi hj (by omega) hu hy w).mpr (Or.inr ⟨h1, hcov, hnc⟩))

private theorem symJ_mono {full h i u y : ℕ} {LM UM : Matrix}
    (hf : full.testBit h = true) (hi : i < 13) (hu : u < 13) (hy : y < 13) :
    ∀ n, n ≤ 13 → ∀ w : R13T Row13,
      ((w.get u).get y).testBit h = true → (((symJ full LM UM i n w).get u).get y).testBit h = true
  | 0, _, _, hw => hw
  | n + 1, hn, w, hw =>
    symJ_mono hf hi hu hy n (by omega) _ (symK_mono hf hi (by omega) hu hy (n + 1) hn w hw)

private theorem symJ_hit {full h i j k u y : ℕ} {LM UM : Matrix}
    (hf : full.testBit h = true) (hi : i < 13) (hu : u < 13) (hy : y < 13)
    (hkj : k ≤ j) (h1 : u = i ∨ u = j ∨ u = k)
    (hcov : ∀ x < 13, x ≠ y → (fsO (UM i x) (fsO (UM j x) (UM k x))).testBit h = true)
    (hnc : (fsO (LM i y) (fsO (LM j y) (LM k y))).testBit h ≠ true) :
    ∀ n, n ≤ 13 → j < n → ∀ w : R13T Row13,
      (((symJ full LM UM i n w).get u).get y).testBit h = true
  | 0, _, hj, _ => (Nat.not_lt_zero _ hj).elim
  | n + 1, hn, hj, w => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hEq
    · exact symJ_hit hf hi hu hy hkj h1 hcov hnc n (by omega) hlt _
    · subst hEq
      exact symJ_mono hf hi hu hy j (by omega) _
        (symK_hit hf hi (by omega) hu hy h1 hcov hnc (j + 1) hn (Nat.lt_succ_of_le hkj) w)

private theorem symI_mono {full h u y : ℕ} {LM UM : Matrix}
    (hf : full.testBit h = true) (hu : u < 13) (hy : y < 13) :
    ∀ n, n ≤ 13 → ∀ w : R13T Row13,
      ((w.get u).get y).testBit h = true → (((symI full LM UM n w).get u).get y).testBit h = true
  | 0, _, _, hw => hw
  | n + 1, hn, w, hw =>
    symI_mono hf hu hy n (by omega) _ (symJ_mono hf (by omega) hu hy (n + 1) hn w hw)

private theorem symI_hit {full h i j k u y : ℕ} {LM UM : Matrix}
    (hf : full.testBit h = true) (hu : u < 13) (hy : y < 13)
    (hji : j ≤ i) (hkj : k ≤ j) (h1 : u = i ∨ u = j ∨ u = k)
    (hcov : ∀ x < 13, x ≠ y → (fsO (UM i x) (fsO (UM j x) (UM k x))).testBit h = true)
    (hnc : (fsO (LM i y) (fsO (LM j y) (LM k y))).testBit h ≠ true) :
    ∀ n, n ≤ 13 → i < n → ∀ w : R13T Row13,
      (((symI full LM UM n w).get u).get y).testBit h = true
  | 0, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | n + 1, hn, hi, w => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
    · exact symI_hit hf hu hy hji hkj h1 hcov hnc n (by omega) hlt _
    · subst hEq
      exact symI_mono hf hu hy i (by omega) _
        (symJ_hit hf (by omega) hu hy hkj h1 hcov hnc (i + 1) hn (Nat.lt_succ_of_le hji) w)

def edgeTestFast (full : ℕ) (LM UM : Matrix) : ℕ :=
  let init : R13T Row13 := R13T.ofFn fun i => initRow13 UM i
  let wit : R13T Row13 := symI full LM UM 13 init
  allB full (fun x =>
    allB full (fun y =>
      fsO ((wit.get x).get y) ((wit.get y).get x)) x) 13

theorem edgeTestFast_bit {G : SimpleGraph V} {LM UM : Matrix} {h full : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G LM UM h) (hg : Good G) :
    (edgeTestFast full LM UM).testBit h = true := by
  unfold edgeTestFast
  set init : R13T Row13 := R13T.ofFn fun i => initRow13 UM i
  set wit : R13T Row13 := symI full LM UM 13 init
  rw [allB_bit hf]
  intro x hx
  rw [allB_bit hf]
  intro y hy
  rw [natLor_bit]
  let vx : V := ⟨x, hx⟩
  let vy : V := ⟨y, by omega⟩
  have hcov_sorted (u v a b c : V) (hba : b.val ≤ a.val) (hcb : c.val ≤ b.val)
      (hmem : u = a ∨ u = b ∨ u = c)
      (hcov : ∀ z : V, z ≠ v → Cvr G a z ∨ Cvr G b z ∨ Cvr G c z)
      (hncov : ¬ (Cvr G a v ∨ Cvr G b v ∨ Cvr G c v)) :
      ((wit.get u.val).get v.val).testBit h = true := by
    apply symI_hit hf u.isLt v.isLt hba hcb (by rcases hmem with rfl | rfl | rfl <;> simp) ?_ ?_ 13 le_rfl a.isLt init
    · intro z hz hne
      let vz : V := ⟨z, hz⟩
      have hne' : vz ≠ v := fun e => hne (congrArg Fin.val e)
      rw [natLor_bit, natLor_bit]
      rcases hcov vz hne' with c1 | c2 | c3
      · exact Or.inl (hh.upper a vz c1)
      · exact Or.inr (Or.inl (hh.upper b vz c2))
      · exact Or.inr (Or.inr (hh.upper c vz c3))
    · intro hor
      rw [natLor_bit, natLor_bit] at hor
      rcases hor with c1 | c2 | c3
      · exact hncov (Or.inl (hh.lower a v c1))
      · exact hncov (Or.inr (Or.inl (hh.lower b v c2)))
      · exact hncov (Or.inr (Or.inr (hh.lower c v c3)))
  have hcov_any (u v j k : V)
      (hcov : ∀ z : V, z ≠ v → Cvr G u z ∨ Cvr G j z ∨ Cvr G k z)
      (hncov : ¬ (Cvr G u v ∨ Cvr G j v ∨ Cvr G k v)) :
      ((wit.get u.val).get v.val).testBit h = true := by
    by_cases h1 : j.val ≤ u.val <;> by_cases h2 : k.val ≤ j.val <;> by_cases h3 : k.val ≤ u.val
    · exact hcov_sorted u v u j k h1 h2 (Or.inl rfl) hcov hncov
    · omega
    · exact hcov_sorted u v u k j h3 (by omega) (Or.inl rfl) (fun z hz => by specialize hcov z hz; tauto) (by tauto)
    · exact hcov_sorted u v k u j (by omega) h1 (Or.inr (Or.inl rfl)) (fun z hz => by specialize hcov z hz; tauto) (by tauto)
    · exact hcov_sorted u v j u k (by omega) h3 (Or.inr (Or.inl rfl)) (fun z hz => by specialize hcov z hz; tauto) (by tauto)
    · exact hcov_sorted u v j k u h2 (by omega) (Or.inr (Or.inr rfl)) (fun z hz => by specialize hcov z hz; tauto) (by tauto)
    · omega
    · exact hcov_sorted u v k j u (by omega) (by omega) (Or.inr (Or.inr rfl)) (fun z hz => by specialize hcov z hz; tauto) (by tauto)
  rcases edge_witness hg vx vy with hcv | ⟨j, k, hcov, hncov⟩ | ⟨j, k, hcov, hncov⟩
  · left
    apply symI_mono hf vx.isLt vy.isLt 13 le_rfl init
    rw [R13T.get_ofFn _ vx.isLt, initRow13_get UM vx.val vy.val vy.isLt]
    exact hh.upper vx vy hcv
  · left; exact hcov_any vx vy j k hcov hncov
  · right; exact hcov_any vy vx j k hcov hncov

private def zeroWit13 : R13T Row13 :=
  R13T.ofFn fun _ => zeroRow13

private theorem symI_zero_bit {full h u y : ℕ} {LM : Matrix}
    (hf : full.testBit h = true) (hu : u < 13) (hy : y < 13) :
    (((symI full LM LM 13 zeroWit13).get u).get y).testBit h = true →
      ∃ j < 13, ∃ k ≤ j,
        (∀ x < 13, x ≠ y → (fsO (LM u x) (fsO (LM j x) (LM k x))).testBit h = true) ∧
        (fsO (LM u y) (fsO (LM j y) (LM k y))).testBit h ≠ true := by
  have step_inv (i j k : ℕ) (hi : i < 13) (hj : j < 13) (hk : k < 13) (w : R13T Row13)
      (hw : ((w.get u).get y).testBit h = true →
        ∃ a < 13, ∃ b < 13,
          (∀ x < 13, x ≠ y → (fsO (LM u x) (fsO (LM a x) (LM b x))).testBit h = true) ∧
          (fsO (LM u y) (fsO (LM a y) (LM b y))).testBit h ≠ true)
      (hnext : (((symStep full LM LM i j k w).get u).get y).testBit h = true) :
      ∃ a < 13, ∃ b < 13,
        (∀ x < 13, x ≠ y → (fsO (LM u x) (fsO (LM a x) (LM b x))).testBit h = true) ∧
        (fsO (LM u y) (fsO (LM a y) (LM b y))).testBit h ≠ true := by
    rcases (symStep_bit hf hi hj hk hu hy w).mp hnext with hprev | ⟨hmem, hcov, hnc⟩
    · exact hw hprev
    · rcases hmem with rfl | rfl | rfl
      · exact ⟨j, hj, k, hk, hcov, hnc⟩
      · refine ⟨i, hi, k, hk, fun x hx hne => ?_, fun hor => hnc ?_⟩
        · have := hcov x hx hne; simp only [natLor_bit] at this ⊢; tauto
        · simp only [natLor_bit] at hor ⊢; tauto
      · refine ⟨i, hi, j, hj, fun x hx hne => ?_, fun hor => hnc ?_⟩
        · have := hcov x hx hne; simp only [natLor_bit] at this ⊢; tauto
        · simp only [natLor_bit] at hor ⊢; tauto
  have hK : ∀ i < 13, ∀ j < 13, ∀ n, n ≤ 13 → ∀ w : R13T Row13,
      (((w.get u).get y).testBit h = true →
        ∃ a < 13, ∃ b < 13,
          (∀ x < 13, x ≠ y → (fsO (LM u x) (fsO (LM a x) (LM b x))).testBit h = true) ∧
          (fsO (LM u y) (fsO (LM a y) (LM b y))).testBit h ≠ true) →
      (((symK full LM LM i j n w).get u).get y).testBit h = true →
        ∃ a < 13, ∃ b < 13,
          (∀ x < 13, x ≠ y → (fsO (LM u x) (fsO (LM a x) (LM b x))).testBit h = true) ∧
          (fsO (LM u y) (fsO (LM a y) (LM b y))).testBit h ≠ true := by
    intro i hi j hj n
    induction n with
    | zero => intro _ w hw hres; exact hw hres
    | succ n ih => intro hn w hw hres; exact ih (by omega) _ (step_inv i j n hi hj (by omega) w hw) hres
  have hJ : ∀ i < 13, ∀ n, n ≤ 13 → ∀ w : R13T Row13,
      (((w.get u).get y).testBit h = true →
        ∃ a < 13, ∃ b < 13,
          (∀ x < 13, x ≠ y → (fsO (LM u x) (fsO (LM a x) (LM b x))).testBit h = true) ∧
          (fsO (LM u y) (fsO (LM a y) (LM b y))).testBit h ≠ true) →
      (((symJ full LM LM i n w).get u).get y).testBit h = true →
        ∃ a < 13, ∃ b < 13,
          (∀ x < 13, x ≠ y → (fsO (LM u x) (fsO (LM a x) (LM b x))).testBit h = true) ∧
          (fsO (LM u y) (fsO (LM a y) (LM b y))).testBit h ≠ true := by
    intro i hi n
    induction n with
    | zero => intro _ w hw hres; exact hw hres
    | succ n ih => intro hn w hw hres; exact ih (by omega) _ (hK i hi n (by omega) (n + 1) hn w hw) hres
  have hI : ∀ n, n ≤ 13 → ∀ w : R13T Row13,
      (((w.get u).get y).testBit h = true →
        ∃ a < 13, ∃ b < 13,
          (∀ x < 13, x ≠ y → (fsO (LM u x) (fsO (LM a x) (LM b x))).testBit h = true) ∧
          (fsO (LM u y) (fsO (LM a y) (LM b y))).testBit h ≠ true) →
      (((symI full LM LM n w).get u).get y).testBit h = true →
        ∃ a < 13, ∃ b < 13,
          (∀ x < 13, x ≠ y → (fsO (LM u x) (fsO (LM a x) (LM b x))).testBit h = true) ∧
          (fsO (LM u y) (fsO (LM a y) (LM b y))).testBit h ≠ true := by
    intro n
    induction n with
    | zero => intro _ w hw hres; exact hw hres
    | succ n ih => intro hn w hw hres; exact ih (by omega) _ (hJ n (by omega) (n + 1) hn w hw) hres
  intro hres
  have h0 : ((zeroWit13.get u).get y).testBit h = true →
      ∃ a < 13, ∃ b < 13,
        (∀ x < 13, x ≠ y → (fsO (LM u x) (fsO (LM a x) (LM b x))).testBit h = true) ∧
        (fsO (LM u y) (fsO (LM a y) (LM b y))).testBit h ≠ true := by
    rw [zeroWit13, R13T.get_ofFn _ hu]
    have hz : (zeroRow13.get y).testBit h = false := by interval_cases y <;> exact Nat.zero_testBit h
    simp [hz]
  obtain ⟨a, ha, b, hb, hcov, hnc⟩ := hI 13 le_rfl zeroWit13 h0 hres
  rcases le_total b a with hba | hab
  · exact ⟨a, ha, b, hba, hcov, hnc⟩
  · refine ⟨b, hb, a, hab, fun x hx hne => ?_, fun hor => hnc ?_⟩
    · have := hcov x hx hne; simp only [natLor_bit] at this ⊢; tauto
    · simp only [natLor_bit] at hor ⊢; tauto

def refineHighM13 (full m r : ℕ) (LM UM : Matrix) : M13 :=
  if 11 ≤ r then m13ofFn UM
  else
    let caps : R13 := R13T.ofFn fun i =>
      if r ≤ i ∧ i < 12 then atCapF full m LM i else 0
    let wits : R13T Row13 :=
      if r ≤ 7 then symI full LM LM 13 zeroWit13
      else R13T.ofFn fun i => if r ≤ i ∧ i < 12 then goJ full LM LM i 13 zeroRow13 else zeroRow13
    m13ofFn fun i j =>
      if i < r ∨ j < r ∨ 12 ≤ i ∨ 12 ≤ j ∨ i = j then UM i j
      else
        let bad := fsO (caps.get i) (fsO (caps.get j)
          (fsO ((wits.get i).get j) ((wits.get j).get i)))
        fsO (fsO (LM i j) (LM j i)) (fsL (UM i j) (fsX full bad))

theorem refineHighM13_sound {G : SimpleGraph V} {LM UM : Matrix} {h full m r : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G LM UM h) (hg : Robust G) (hn : Normal G m) :
    Sandwich G LM (m13get (refineHighM13 full m r LM UM)) h := by
  refine ⟨hh.lower, fun x y hxy => ?_⟩
  unfold refineHighM13
  by_cases hr11 : 11 ≤ r
  · rw [ite_eq_left hr11, m13get_ofFn _ x.isLt y.isLt]
    exact hh.upper x y hxy
  · rw [ite_eq_right hr11]
    dsimp only
    rw [m13get_ofFn _ x.isLt y.isLt]
    by_cases hskip : x.val < r ∨ y.val < r ∨ 12 ≤ x.val ∨ 12 ≤ y.val ∨ x.val = y.val
    · rw [ite_eq_left hskip]
      exact hh.upper x y hxy
    · rw [ite_eq_right hskip]
      have hxr : r ≤ x.val := by omega
      have hyr : r ≤ y.val := by omega
      have hx12 : x.val < 12 := by omega
      have hy12 : y.val < 12 := by omega
      have hne : x ≠ y := fun e => hskip (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Fin.val e)))))
      rw [natLor_bit, natLor_bit, natLand_bit, natNeg_bit hf]
      by_cases hl : (LM x.val y.val).testBit h = true ∨ (LM y.val x.val).testBit h = true
      · exact Or.inl hl
      · right
        refine ⟨hh.upper x y hxy, ?_⟩
        intro hbad
        rw [natLor_bit, natLor_bit, natLor_bit] at hbad
        have hcapX : (R13T.ofFn fun i => if r ≤ i ∧ i < 12 then atCapF full m LM i else 0).get x.val = atCapF full m LM x.val := by
          rw [R13T.get_ofFn _ x.isLt, ite_eq_left ⟨hxr, hx12⟩]
        have hcapY : (R13T.ofFn fun i => if r ≤ i ∧ i < 12 then atCapF full m LM i else 0).get y.val = atCapF full m LM y.val := by
          rw [R13T.get_ofFn _ y.isLt, ite_eq_left ⟨hyr, hy12⟩]
        have hexcl_cov (u v : V) (huv : Cvr G u v)
            (hjk : ∃ j < 13, ∃ k ≤ j, ∀ a < 13, a ≠ v.val → (fsO (LM u.val a) (fsO (LM j a) (LM k a))).testBit h = true) :
            False := by
          obtain ⟨j, hj, k, hkj, hcov⟩ := hjk
          obtain ⟨a, ha1, ha2, ha3⟩ := hg u ⟨j, hj⟩ ⟨k, by omega⟩
          have hne_av : a.val ≠ v.val := fun e => ha1 ((Fin.ext e).symm ▸ huv)
          have hca := hcov a.val a.isLt hne_av
          rw [natLor_bit, natLor_bit] at hca
          rcases hca with c1 | c2 | c3
          · exact ha1 (hh.lower u a c1)
          · exact ha2 (hh.lower ⟨j, hj⟩ a c2)
          · exact ha3 (hh.lower ⟨k, by omega⟩ a c3)
        have hexcl_w (u v : V) (hur : r ≤ u.val) (hu12 : u.val < 12) (huv : Cvr G u v)
            (hhit : (((if r ≤ 7 then symI full LM LM 13 zeroWit13
              else R13T.ofFn fun i => if r ≤ i ∧ i < 12 then goJ full LM LM i 13 zeroRow13 else zeroRow13).get u.val).get v.val).testBit h = true) :
            False := by
          by_cases hr7 : r ≤ 7
          · rw [ite_eq_left hr7] at hhit
            obtain ⟨j, hj, k, hkj, hcov, _⟩ := symI_zero_bit hf u.isLt v.isLt hhit
            exact hexcl_cov u v huv ⟨j, hj, k, hkj, hcov⟩
          · rw [ite_eq_right hr7, R13T.get_ofFn _ u.isLt, ite_eq_left ⟨hur, hu12⟩, goJ_bit hf v.isLt] at hhit
            rcases hhit with hz | ⟨j, hj, k, hkj, hcov, _⟩
            · have hz0 : zeroRow13.get v.val = 0 := by have := v.isLt; interval_cases v.val <;> rfl
              rw [hz0] at hz; simp at hz
            · exact hexcl_cov u v huv ⟨j, hj, k, hkj, hcov⟩
        rcases hbad with h1 | h2 | h3 | h4
        · rw [hcapX] at h1
          exact hl (Or.inl (atCapF_forces hf hh hn h1 hne hxy))
        · rw [hcapY] at h2
          exact hl (Or.inr (atCapF_forces hf hh hn h2 hne.symm (cvr_comm.mp hxy)))
        · exact hexcl_w x y hxr hx12 hxy h3
        · exact hexcl_w y x hyr hy12 (cvr_comm.mp hxy) h4

def perm12Valid (m : ℕ) (p : List ℕ) : Bool :=
  permValid 12 p && (List.range 12).all fun i => decide (p.getD i 0 < m) == decide (i < m)

private noncomputable def perm12ToV {m : ℕ} (_hm : m ≤ 12) (p : List ℕ) (hp : perm12Valid m p = true) :
    { e : Equiv.Perm V // e 12 = 12 ∧ (∀ x : V, (e x).val < m ↔ x.val < m) ∧
      ∀ x : V, x.val < 12 → (e x).val = p.getD x.val 0 } := by
  have hp' := Bool.and_eq_true _ _ |>.mp hp
  have hex := permValid_equiv hp'.1
  let σ : Equiv.Perm (Fin 12) := Classical.choose hex
  have hσ : ∀ i : Fin 12, (σ i).val = p.getD i.val 0 := Classical.choose_spec hex
  let f : V → V := fun x => if hx : x.val < 12 then ⟨(σ ⟨x.val, hx⟩).val, (σ ⟨x.val, hx⟩).isLt.trans (by decide)⟩ else 12
  let g : V → V := fun x => if hx : x.val < 12 then ⟨(σ.symm ⟨x.val, hx⟩).val, (σ.symm ⟨x.val, hx⟩).isLt.trans (by decide)⟩ else 12
  let e : Equiv.Perm V := ⟨f, g, by
    intro x; dsimp only [f, g]
    by_cases hx : x.val < 12
    · simp [hx, (σ ⟨x.val, hx⟩).isLt]
    · have : x = 12 := Fin.ext (by omega); subst this; simp
  , by
    intro x; dsimp only [f, g]
    by_cases hx : x.val < 12
    · simp [hx, (σ.symm ⟨x.val, hx⟩).isLt]
    · have : x = 12 := Fin.ext (by omega); subst this; simp⟩
  refine ⟨e, by simp [e, f], ?_, ?_⟩
  · intro x
    by_cases hx : x.val < 12
    · have hexval : (e x).val = p.getD x.val 0 := by
        simp only [e, f, Equiv.coe_fn_mk, dite_eq_left hx]; exact hσ ⟨x.val, hx⟩
      rw [hexval]
      have hcut := List.all_eq_true.mp hp'.2 x.val (List.mem_range.mpr hx)
      rw [beq_iff_eq] at hcut
      constructor <;> intro h
      · exact of_decide_eq_true (hcut.symm.trans (decide_eq_true h))
      · exact of_decide_eq_true (hcut.trans (decide_eq_true h))
    · have hx12 : x = 12 := Fin.ext (by omega)
      subst hx12
      simp only [show e 12 = 12 by simp [e, f]]
  · intro x hx
    simp only [e, f, Equiv.coe_fn_mk, dite_eq_left hx]
    exact hσ ⟨x.val, hx⟩

private def lexBitsF (full : ℕ) (K : ℕ → ℕ → Bool) (N : Matrix) (pR : R13) : List (ℕ × ℕ) → ℕ
  | [] => full
  | (a, b) :: rest =>
    if K a b then
      let pa := pR.get a
      let pb := pR.get b
      let old := N a b
      let nw := N (min pa pb) (max pa pb)
      fsO (fsL old (fsX full nw)) (fsL (fsX full (fsX old nw)) (lexBitsF full K N pR rest))
    else full

private theorem lexBitsF_fail {full h : ℕ} (hf : full.testBit h = true)
    (K : ℕ → ℕ → Bool) (N : Matrix) (pR : R13) (m : ℕ) :
    ∀ xs : List (ℕ × ℕ),
      xs.Pairwise (fun x y => wt m y.1 y.2 < wt m x.1 x.2) →
      (lexBitsF full K N pR xs).testBit h ≠ true →
      ∃ ab ∈ xs, K ab.1 ab.2 = true ∧
        (N ab.1 ab.2).testBit h = false ∧
        (N (min (pR.get ab.1) (pR.get ab.2)) (max (pR.get ab.1) (pR.get ab.2))).testBit h = true ∧
        ∀ cd ∈ xs, cd ≠ ab → wt m ab.1 ab.2 ≤ wt m cd.1 cd.2 →
          K cd.1 cd.2 = true ∧
          (N cd.1 cd.2).testBit h =
            (N (min (pR.get cd.1) (pR.get cd.2)) (max (pR.get cd.1) (pR.get cd.2))).testBit h
  | [], _, hn => (hn hf).elim
  | (a, b) :: xs, hs, hn => by
    have hK : K a b = true := by
      by_contra hno
      have hfK : K a b = false := Bool.eq_false_iff.mpr hno
      apply hn; simp [lexBitsF, hfK, hf]
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    rw [lexBitsF, ite_eq_left hK] at hn
    dsimp only at hn
    rw [ne_eq, natLor_bit, natLand_bit, natLand_bit, natNeg_bit hf, natNeg_bit hf] at hn
    set pa := pR.get a
    set pb := pR.get b
    have hbo : (N a b).testBit h = true ∨ (N a b).testBit h = false := by
      cases (N a b).testBit h; exact Or.inr rfl; exact Or.inl rfl
    have hbn : (N (min pa pb) (max pa pb)).testBit h = true ∨ (N (min pa pb) (max pa pb)).testBit h = false := by
      cases (N (min pa pb) (max pa pb)).testBit h; exact Or.inr rfl; exact Or.inl rfl
    rcases hbo with ho | ho <;> rcases hbn with hnw | hnw
    · have hrec : (lexBitsF full K N pR xs).testBit h ≠ true := by
        intro hok; apply hn; right; refine ⟨?_, hok⟩
        rw [natXor_tb, ho, hnw]; decide
      obtain ⟨cd, hcd, hcdK, hcdO, hcdN, hprev⟩ := lexBitsF_fail hf K N pR m xs ht hrec
      refine ⟨cd, List.mem_cons_of_mem _ hcd, hcdK, hcdO, hcdN, fun ef hef hne hw => ?_⟩
      rcases List.mem_cons.mp hef with rfl | hef'
      · exact ⟨hK, ho.trans hnw.symm⟩
      · exact hprev ef hef' hne hw
    · exfalso; apply hn; left; refine ⟨ho, ?_⟩; rw [hnw]; decide
    · refine ⟨(a, b), List.mem_cons_self, hK, ho, hnw, fun ef hef hne hw => ?_⟩
      rcases List.mem_cons.mp hef with rfl | hef'
      · exact (hne rfl).elim
      · exact (not_le_of_gt (hh ef hef') hw).elim
    · have hrec : (lexBitsF full K N pR xs).testBit h ≠ true := by
        intro hok; apply hn; right; refine ⟨?_, hok⟩
        rw [natXor_tb, ho, hnw]; decide
      obtain ⟨cd, hcd, hcdK, hcdO, hcdN, hprev⟩ := lexBitsF_fail hf K N pR m xs ht hrec
      refine ⟨cd, List.mem_cons_of_mem _ hcd, hcdK, hcdO, hcdN, fun ef hef hne hw => ?_⟩
      rcases List.mem_cons.mp hef with rfl | hef'
      · exact ⟨hK, ho.trans hnw.symm⟩
      · exact hprev ef hef' hne hw

def edgesDesc (m : ℕ) : List (ℕ × ℕ) :=
  let aa := (List.range m).flatMap fun i =>
    (List.range m).filterMap fun j => if i < j then some (i, j) else none
  let ab := (List.range (12 - m)).flatMap fun t =>
    (List.range m).reverse.map fun i => (i, m + t)
  let bb := (List.range (12 - m)).flatMap fun s =>
    (List.range (12 - m)).filterMap fun t => if s < t then some (m + s, m + t) else none
  aa ++ ab ++ bb

def scanPermF (full : ℕ) (edges : List (ℕ × ℕ)) (K : ℕ → ℕ → Bool) (N : Matrix) (p : List ℕ) : ℕ :=
  let pR : R13 := R13T.ofFn fun i => p.getD i 0
  let moved := edges.filter fun ab =>
    let pa := pR.get ab.1
    let pb := pR.get ab.2
    (min pa pb != ab.1) || (max pa pb != ab.2)
  lexBitsF full K N pR moved

theorem scanPermF_bit {G : SimpleGraph V} {m r full h : ℕ} {edges : List (ℕ × ℕ)}
    {K : ℕ → ℕ → Bool} {N : Matrix} {p : List ℕ}
    (hf : full.testBit h = true) (hm : m ≤ 12) (hn : Normal G m) (hc : Carries G r N h)
    (hp : perm12Valid m p = true)
    (hsort : edges.Pairwise (fun x y => wt m y.1 y.2 < wt m x.1 x.2))
    (hmem : ∀ a b : ℕ, a < b → b < 12 → (a, b) ∈ edges)
    (hK : ∀ a b : ℕ, K a b = true → a < b ∧ b < 12 ∧ a < r ∧ min (p.getD a 0) (p.getD b 0) < r) :
    (scanPermF full edges K N p).testBit h = true := by
  by_contra hfail
  unfold scanPermF at hfail
  set pR : R13 := R13T.ofFn fun i => p.getD i 0
  have hpR (u : ℕ) (hu : u < 12) : pR.get u = p.getD u 0 := R13T.get_ofFn _ (by omega)
  set moved := edges.filter fun ab =>
    let pa := pR.get ab.1
    let pb := pR.get ab.2
    (min pa pb != ab.1) || (max pa pb != ab.2)
  dsimp only at hfail
  have hmsort : moved.Pairwise (fun x y => wt m y.1 y.2 < wt m x.1 x.2) := hsort.filter _
  obtain ⟨⟨a, b⟩, habM, habK, habO, habN, hprev⟩ := lexBitsF_fail hf K N pR m moved hmsort hfail
  dsimp only at habK habO habN hprev
  obtain ⟨hab, hb12, har, hpar⟩ := hK a b habK
  obtain ⟨e, he12, hecut, heval⟩ := perm12ToV hm p hp
  let va : V := ⟨a, by omega⟩
  let vb : V := ⟨b, by omega⟩
  have hnotOld : ¬ Cvr G va vb := fun c => by
    have ht := (hc va vb hab har hb12).mpr c
    rw [habO] at ht; exact Bool.false_ne_true ht
  have heva : (e va).val = p.getD a 0 := heval va (by change a < 12; omega)
  have hevb : (e vb).val = p.getD b 0 := heval vb hb12
  have hne_e : e va ≠ e vb := fun eq => (Nat.ne_of_lt hab) (congrArg Fin.val (e.injective eq))
  have hlt12_ea : (e va).val < 12 := by
    by_contra hge
    have h1 : e va = 12 := Fin.ext (by omega)
    have h2 : va = 12 := e.injective (h1.trans he12.symm)
    have h3 : va.val = 12 := congrArg Fin.val h2
    dsimp [va] at h3; omega
  have hlt12_eb : (e vb).val < 12 := by
    by_contra hge
    have h1 : e vb = 12 := Fin.ext (by omega)
    have h2 : vb = 12 := e.injective (h1.trans he12.symm)
    have h3 : vb.val = 12 := congrArg Fin.val h2
    dsimp [vb] at h3; omega
  rw [hpR a (by omega), hpR b hb12] at habN
  have hyesNew : Cvr G (e va) (e vb) := by
    rcases lt_or_gt_of_ne (fun eq => hne_e (Fin.ext eq)) with h1 | h1
    · have hmin : min (p.getD a 0) (p.getD b 0) = (e va).val := by rw [← heva, ← hevb, min_eq_left h1.le]
      have hmax : max (p.getD a 0) (p.getD b 0) = (e vb).val := by rw [← heva, ← hevb, max_eq_right h1.le]
      rw [hmin, hmax] at habN
      exact (hc (e va) (e vb) h1 (hmin ▸ hpar) hlt12_eb).mp habN
    · have hmin : min (p.getD a 0) (p.getD b 0) = (e vb).val := by rw [← heva, ← hevb, min_eq_right h1.le]
      have hmax : max (p.getD a 0) (p.getD b 0) = (e va).val := by rw [← heva, ← hevb, max_eq_left h1.le]
      rw [hmin, hmax] at habN
      exact cvr_comm.mp ((hc (e vb) (e va) h1 (hmin ▸ hpar) hlt12_ea).mp habN)
  obtain ⟨c, d, hcd, hwt, hGcd, hnotEcd⟩ := hn.order e he12 hecut va vb hab hnotOld hyesNew
  by_cases hd12 : d.val < 12
  · have hc12 : c.val < 12 := (show c.val < d.val from hcd).trans hd12
    have hec : (e c).val = p.getD c.val 0 := heval c hc12
    have hed : (e d).val = p.getD d.val 0 := heval d hd12
    have hcdMoved : (c.val, d.val) ∈ moved := by
      apply List.mem_filter.mpr
      refine ⟨hmem c.val d.val hcd hd12, ?_⟩
      by_contra hfix
      have hboth : min (p.getD c.val 0) (p.getD d.val 0) = c.val ∧
          max (p.getD c.val 0) (p.getD d.val 0) = d.val := by
        dsimp only at hfix; rw [hpR c.val hc12, hpR d.val hd12] at hfix
        simp only [Bool.or_eq_true, bne_iff_ne] at hfix
        push Not at hfix
        exact hfix
      have hpair : (e c = c ∧ e d = d) ∨ (e c = d ∧ e d = c) := by
        rcases le_total (e c).val (e d).val with hle | hle
        · left
          rw [← hec, ← hed, min_eq_left hle, max_eq_right hle] at hboth
          exact ⟨Fin.ext hboth.1, Fin.ext hboth.2⟩
        · right
          rw [← hec, ← hed, min_eq_right hle, max_eq_left hle] at hboth
          exact ⟨Fin.ext hboth.2, Fin.ext hboth.1⟩
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hnotEcd; exact hnotEcd hGcd
      · rw [h1, h2] at hnotEcd; exact hnotEcd (cvr_comm.mp hGcd)
    have hne_pair : (c.val, d.val) ≠ (a, b) := by
      intro heq
      have h1 : c = va := Fin.ext (congrArg Prod.fst heq)
      have h2 : d = vb := Fin.ext (congrArg Prod.snd heq)
      subst h1; subst h2; exact hnotOld hGcd
    obtain ⟨hcdK, hcdEq⟩ := hprev (c.val, d.val) hcdMoved hne_pair hwt
    dsimp only at hcdK hcdEq
    rw [hpR c.val hc12, hpR d.val hd12] at hcdEq
    obtain ⟨_, _, hcr, hpcr⟩ := hK c.val d.val hcdK
    have holdT : (N c.val d.val).testBit h = true := (hc c d hcd hcr hd12).mpr hGcd
    rw [holdT] at hcdEq
    have hnewT : (N (min (p.getD c.val 0) (p.getD d.val 0)) (max (p.getD c.val 0) (p.getD d.val 0))).testBit h = true :=
      hcdEq.symm
    have hlt12_ec : (e c).val < 12 := by
      by_contra hge
      have : e c = 12 := Fin.ext (by omega)
      have : c = 12 := e.injective (this.trans he12.symm)
      have : c.val = 12 := congrArg Fin.val this
      omega
    have hlt12_ed : (e d).val < 12 := by
      by_contra hge
      have : e d = 12 := Fin.ext (by omega)
      have : d = 12 := e.injective (this.trans he12.symm)
      have : d.val = 12 := congrArg Fin.val this
      omega
    have hne_ecd : e c ≠ e d := fun eq => (Nat.ne_of_lt hcd) (congrArg Fin.val (e.injective eq))
    rcases lt_or_gt_of_ne (fun eq => hne_ecd (Fin.ext eq)) with h1 | h1
    · have hmin : min (p.getD c.val 0) (p.getD d.val 0) = (e c).val := by rw [← hec, ← hed, min_eq_left h1.le]
      have hmax : max (p.getD c.val 0) (p.getD d.val 0) = (e d).val := by rw [← hec, ← hed, max_eq_right h1.le]
      rw [hmin, hmax] at hnewT
      exact hnotEcd ((hc (e c) (e d) h1 (hmin ▸ hpcr) hlt12_ed).mp hnewT)
    · have hmin : min (p.getD c.val 0) (p.getD d.val 0) = (e d).val := by rw [← hec, ← hed, min_eq_right h1.le]
      have hmax : max (p.getD c.val 0) (p.getD d.val 0) = (e c).val := by rw [← hec, ← hed, max_eq_left h1.le]
      rw [hmin, hmax] at hnewT
      exact hnotEcd (cvr_comm.mp ((hc (e d) (e c) h1 (hmin ▸ hpcr) hlt12_ec).mp hnewT))
  · have hd_eq : d = 12 := Fin.ext (by omega)
    subst hd_eq
    apply hnotEcd
    rw [he12, cvr_comm]
    have hcm : m ≤ c.val := (hn.root c).mp (cvr_comm.mp hGcd)
    have hecm : m ≤ (e c).val := le_of_not_gt (fun hlt => (not_lt_of_ge hcm) ((hecut c).mp hlt))
    exact (hn.root (e c)).mpr hecm

private def mkSwap12 (u v : ℕ) : List ℕ :=
  (List.range 12).map fun i => if i = u then v else if i = v then u else i

private def mkSwap2 (ua va ub vb : ℕ) : List ℕ :=
  (List.range 12).map fun i =>
    if i = ua then va else if i = va then ua
    else if i = ub then vb else if i = vb then ub else i

private def mkCycle3 (i j k : ℕ) : List ℕ :=
  (List.range 12).map fun x =>
    if x = i then j else if x = j then k else if x = k then i else x

def transposePerms (m : ℕ) : List (List ℕ) :=
  (List.range 12).flatMap fun v =>
    (List.range v).filterMap fun u =>
      if decide (u < m) == decide (v < m) then some (mkSwap12 u v) else none

def extraPermsList (m : ℕ) : List (List ℕ) :=
  let b := 12 - m
  let cycs := (List.range b).flatMap fun k =>
    (List.range k).flatMap fun j =>
      (List.range j).flatMap fun i =>
        [mkCycle3 (m + i) (m + j) (m + k), mkCycle3 (m + i) (m + k) (m + j)]
  let dbl := (List.range m).flatMap fun va =>
    (List.range va).flatMap fun ua =>
      (List.range b).flatMap fun vb =>
        (List.range vb).map fun ub =>
          mkSwap2 ua va (m + ub) (m + vb)
  cycs ++ dbl

def transposePassF (full m r : ℕ) (N : Matrix) : ℕ :=
  let edges := edgesDesc m
  (transposePerms m).foldl (fun acc p =>
    let K (a b : ℕ) : Bool := decide (a < b ∧ b < 12 ∧ a < r ∧ min (p.getD a 0) (p.getD b 0) < r)
    fsL acc (scanPermF full edges K N p)) full

def extraPermPass (full m : ℕ) (N : Matrix) : ℕ :=
  let edges := edgesDesc m
  (extraPermsList m).foldl (fun acc p =>
    let K (a b : ℕ) : Bool := decide (a < b ∧ b < 12)
    fsL acc (scanPermF full edges K N p)) full

private def checkEdgesDesc (m : ℕ) : Bool :=
  let es := edgesDesc m
  let sorted := (List.range (es.length - 1)).all fun i =>
    let x := es[i]?.getD (0, 0)
    let y := es[i + 1]?.getD (0, 0)
    decide (wt m y.1 y.2 < wt m x.1 x.2)
  let mem := (List.range 12).all fun a =>
    (List.range 12).all fun b => !(decide (a < b)) || es.contains (a, b)
  sorted && mem

private theorem checkEdgesDesc_ok (m : ℕ) (hm : 4 ≤ m) (hmx : m ≤ 8) :
    checkEdgesDesc m = true := by
  interval_cases m <;> decide +kernel

private theorem transposePerms_ok (m : ℕ) (hm : 4 ≤ m) (hmx : m ≤ 8) :
    (transposePerms m).all (perm12Valid m) = true := by
  interval_cases m <;> decide +kernel

set_option maxRecDepth 2000 in
private theorem extraPermsList_ok (m : ℕ) (hm : 4 ≤ m) (hmx : m ≤ 8) :
    (extraPermsList m).all (perm12Valid m) = true := by
  interval_cases m <;> decide +kernel

private theorem pairwise_of_adj {α : Type} (R : α → α → Prop)
    (htrans : ∀ a b c, R a b → R b c → R a c) (l : List α)
    (hadj : ∀ i (hi : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'hi)) :
    l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    apply List.pairwise_cons.mpr
    have hih : xs.Pairwise R := ih fun i hi => hadj (i + 1) (by simpa using hi)
    refine ⟨?_, hih⟩
    cases xs with
    | nil => intro _ hm; cases hm
    | cons y ys =>
      intro z hz
      have hxy : R x y := hadj 0 (by simp)
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact htrans x y z hxy ((List.pairwise_cons.mp hih).1 z hzy)

private theorem edgesDesc_spec (m : ℕ) (hm : 4 ≤ m) (hmx : m ≤ 8) :
    (edgesDesc m).Pairwise (fun x y => wt m y.1 y.2 < wt m x.1 x.2) ∧
    (∀ a b : ℕ, a < b → b < 12 → (a, b) ∈ edgesDesc m) := by
  have hchk := checkEdgesDesc_ok m hm hmx
  rw [checkEdgesDesc, Bool.and_eq_true] at hchk
  constructor
  · apply pairwise_of_adj _ (fun _ _ _ h1 h2 => h2.trans h1)
    intro i hi
    have hi' : i < (edgesDesc m).length - 1 := by omega
    have hstep := List.all_eq_true.mp hchk.1 i (List.mem_range.mpr hi')
    have h1 : (edgesDesc m)[i]?.getD (0, 0) = (edgesDesc m)[i]'(by omega) := by
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    have h2 : (edgesDesc m)[i + 1]?.getD (0, 0) = (edgesDesc m)[i + 1]'hi := by
      rw [List.getElem?_eq_getElem hi]; rfl
    rw [h1, h2, decide_eq_true_eq] at hstep
    exact hstep
  · intro a b hab hb12
    have ha12 : a < 12 := hab.trans hb12
    have hstep := List.all_eq_true.mp (List.all_eq_true.mp hchk.2 a (List.mem_range.mpr ha12)) b (List.mem_range.mpr hb12)
    simp only [decide_eq_true hab, Bool.not_true, Bool.false_or] at hstep
    exact List.contains_iff_mem.mp hstep

theorem transposePassF_bit {G : SimpleGraph V} {m r full h : ℕ} {N : Matrix}
    (hf : full.testBit h = true) (hm : 4 ≤ m) (hmx : m ≤ 8) (hn : Normal G m) (hc : Carries G r N h) :
    (transposePassF full m r N).testBit h = true := by
  unfold transposePassF
  obtain ⟨hsort, hmem⟩ := edgesDesc_spec m hm hmx
  have hval := transposePerms_ok m hm hmx
  have hfold : ∀ (l : List (List ℕ)) (acc : ℕ),
      acc.testBit h = true → l.all (perm12Valid m) = true →
      (l.foldl (fun a p =>
        let K (x y : ℕ) : Bool := decide (x < y ∧ y < 12 ∧ x < r ∧ min (p.getD x 0) (p.getD y 0) < r)
        fsL a (scanPermF full (edgesDesc m) K N p)) acc).testBit h = true := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons p ps ih =>
      intro acc hacc hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [List.foldl_cons]
      apply ih _ _ hall.2
      apply natLand_bit.mpr
      refine ⟨hacc, scanPermF_bit hf (by omega) hn hc hall.1 hsort hmem ?_⟩
      intro a b hK
      exact decide_eq_true_eq.mp hK
  exact hfold (transposePerms m) full hf hval

theorem extraPermPass_bit {G : SimpleGraph V} {m full h : ℕ} {N : Matrix}
    (hf : full.testBit h = true) (hm : 4 ≤ m) (hmx : m ≤ 8) (hn : Normal G m) (hc : Carries G 11 N h) :
    (extraPermPass full m N).testBit h = true := by
  unfold extraPermPass
  obtain ⟨hsort, hmem⟩ := edgesDesc_spec m hm hmx
  have hval := extraPermsList_ok m hm hmx
  have hfold : ∀ (l : List (List ℕ)) (acc : ℕ),
      acc.testBit h = true → l.all (perm12Valid m) = true →
      (l.foldl (fun a p =>
        let K (x y : ℕ) : Bool := decide (x < y ∧ y < 12)
        fsL a (scanPermF full (edgesDesc m) K N p)) acc).testBit h = true := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons p ps ih =>
      intro acc hacc hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [List.foldl_cons]
      apply ih _ _ hall.2
      apply natLand_bit.mpr
      refine ⟨hacc, scanPermF_bit hf (by omega) hn hc hall.1 hsort hmem ?_⟩
      intro a b hK
      obtain ⟨hab, hb12⟩ := decide_eq_true_eq.mp hK
      obtain ⟨σ, hσ⟩ := permValid_equiv (Bool.and_eq_true _ _ |>.mp hall.1).1
      have hpa : p.getD a 0 < 12 := by rw [← hσ ⟨a, hab.trans hb12⟩]; exact (σ _).isLt
      have hpb : p.getD b 0 < 12 := by rw [← hσ ⟨b, hb12⟩]; exact (σ _).isLt
      have hne : p.getD a 0 ≠ p.getD b 0 := by
        intro heq
        rw [← hσ ⟨a, hab.trans hb12⟩, ← hσ ⟨b, hb12⟩] at heq
        have hfin : (⟨a, hab.trans hb12⟩ : Fin 12) = ⟨b, hb12⟩ := σ.injective (Fin.ext heq)
        have : a = b := congrArg Fin.val hfin
        omega
      refine ⟨hab, hb12, by omega, by omega⟩
  exact hfold (extraPermsList m) full hf hval

/-! # Tree-join and slice preservation on GDeck, plus zero-filter precomputed B-transposition pass -/

private theorem gdPairJoin_present {G : SimpleGraph V} {r : ℕ} :
    ∀ (xs : List GDeck) (D : GDeck), D ∈ xs → PresentG G r D →
      ∃ E ∈ gdPairJoin xs, PresentG G r E
  | [], _, hmem, _ => by simp at hmem
  | [x], D, hmem, hp => by
    simp only [List.mem_singleton] at hmem; subst hmem
    exact ⟨D, List.mem_singleton.mpr rfl, hp⟩
  | a :: b :: rest, D, hmem, hp => by
    rcases List.mem_cons.mp hmem with rfl | hmem1
    · exact ⟨gdJoin D b, List.mem_cons_self, hp.left b⟩
    · rcases List.mem_cons.mp hmem1 with rfl | hmem2
      · exact ⟨gdJoin a D, List.mem_cons_self, hp.right a⟩
      · obtain ⟨E, hE, hpE⟩ := gdPairJoin_present rest D hmem2 hp
        exact ⟨E, List.mem_cons_of_mem _ hE, hpE⟩

private theorem gdFoldl_present {G : SimpleGraph V} {r : ℕ} :
    ∀ (xs : List GDeck) (acc : GDeck),
      (PresentG G r acc ∨ ∃ D ∈ xs, PresentG G r D) →
      PresentG G r (xs.foldl gdJoin acc)
  | [], acc, h => h.resolve_right (by rintro ⟨_, hm, _⟩; simp at hm)
  | x :: xs, acc, h => by
    simp only [List.foldl_cons]
    apply gdFoldl_present xs (gdJoin acc x)
    rcases h with ha | ⟨D, hmem, hp⟩
    · exact Or.inl (ha.left x)
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inl (hp.right acc)
      · exact Or.inr ⟨D, hrest, hp⟩

private theorem gdJoinTreeGo_present {G : SimpleGraph V} {r : ℕ} :
    ∀ (k : ℕ) (xs : List GDeck) (D : GDeck), D ∈ xs → PresentG G r D →
      PresentG G r (gdJoinTreeGo k xs)
  | 0, xs, D, hmem, hp => gdFoldl_present xs GDeck.empty (Or.inr ⟨D, hmem, hp⟩)
  | k + 1, xs, D, hmem, hp => by
    cases xs with
    | nil => simp at hmem
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at hmem; subst hmem; exact hp
      | cons b rest' =>
        obtain ⟨E, hE, hpE⟩ := gdPairJoin_present (a :: b :: rest') D hmem hp
        exact gdJoinTreeGo_present k _ E hE hpE

theorem PresentG.of_joinTree {G : SimpleGraph V} {r : ℕ} {xs : List GDeck} {D : GDeck}
    (hmem : D ∈ xs) (hp : PresentG G r D) : PresentG G r (gdJoinTree xs) :=
  gdJoinTreeGo_present 14 xs D hmem hp

theorem PresentG.of_slice {G : SimpleGraph V} {r : ℕ} {D : GDeck} {start len h : ℕ}
    (hh : start ≤ h) (hlt : h < start + len) (hw : h < D.width)
    (hc : CarriesG G r D.cells h) : PresentG G r (D.slice start len) := by
  have hsub : h - start < min len (D.width - start) := by omega
  refine ⟨h - start, by rw [gdSlice_width]; exact hsub, fun i j hij hi hj => ?_⟩
  rw [gdSlice_bit D start len hsub]
  have heq : start + (h - start) = h := by omega
  rw [heq]
  exact hc i j hij hi hj

private def bSwapPerms (m : ℕ) : List (List ℕ) :=
  (List.range (12 - m)).flatMap fun s =>
    (List.range (12 - m)).filterMap fun t => if s < t then some (mkSwap12 (m + s) (m + t)) else none

private def movedForPerm (edges : List (ℕ × ℕ)) (p : List ℕ) : List (ℕ × ℕ) :=
  let pR : R13 := R13T.ofFn fun i => p.getD i 0
  edges.filter fun ab =>
    let pa := pR.get ab.1; let pb := pR.get ab.2
    (min pa pb != ab.1) || (max pa pb != ab.2)

private def bSwapR4 : List (R13 × List (ℕ × ℕ)) := [
  (⟨0,1,2,3,5,4,6,7,8,9,10,11,0⟩, [(3,4),(2,4),(1,4),(0,4),(3,5),(2,5),(1,5),(0,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11)]),
  (⟨0,1,2,3,6,5,4,7,8,9,10,11,0⟩, [(3,4),(2,4),(1,4),(0,4),(3,6),(2,6),(1,6),(0,6),(4,5),(4,7),(4,8),(4,9),(4,10),(4,11),(5,6),(6,7),(6,8),(6,9),(6,10),(6,11)]),
  (⟨0,1,2,3,7,5,6,4,8,9,10,11,0⟩, [(3,4),(2,4),(1,4),(0,4),(3,7),(2,7),(1,7),(0,7),(4,5),(4,6),(4,8),(4,9),(4,10),(4,11),(5,7),(6,7),(7,8),(7,9),(7,10),(7,11)]),
  (⟨0,1,2,3,8,5,6,7,4,9,10,11,0⟩, [(3,4),(2,4),(1,4),(0,4),(3,8),(2,8),(1,8),(0,8),(4,5),(4,6),(4,7),(4,9),(4,10),(4,11),(5,8),(6,8),(7,8),(8,9),(8,10),(8,11)]),
  (⟨0,1,2,3,9,5,6,7,8,4,10,11,0⟩, [(3,4),(2,4),(1,4),(0,4),(3,9),(2,9),(1,9),(0,9),(4,5),(4,6),(4,7),(4,8),(4,10),(4,11),(5,9),(6,9),(7,9),(8,9),(9,10),(9,11)]),
  (⟨0,1,2,3,10,5,6,7,8,9,4,11,0⟩, [(3,4),(2,4),(1,4),(0,4),(3,10),(2,10),(1,10),(0,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,11),(5,10),(6,10),(7,10),(8,10),(9,10),(10,11)]),
  (⟨0,1,2,3,11,5,6,7,8,9,10,4,0⟩, [(3,4),(2,4),(1,4),(0,4),(3,11),(2,11),(1,11),(0,11),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,11),(6,11),(7,11),(8,11),(9,11),(10,11)]),
  (⟨0,1,2,3,4,6,5,7,8,9,10,11,0⟩, [(3,5),(2,5),(1,5),(0,5),(3,6),(2,6),(1,6),(0,6),(4,5),(4,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,7),(6,8),(6,9),(6,10),(6,11)]),
  (⟨0,1,2,3,4,7,6,5,8,9,10,11,0⟩, [(3,5),(2,5),(1,5),(0,5),(3,7),(2,7),(1,7),(0,7),(4,5),(4,7),(5,6),(5,8),(5,9),(5,10),(5,11),(6,7),(7,8),(7,9),(7,10),(7,11)]),
  (⟨0,1,2,3,4,8,6,7,5,9,10,11,0⟩, [(3,5),(2,5),(1,5),(0,5),(3,8),(2,8),(1,8),(0,8),(4,5),(4,8),(5,6),(5,7),(5,9),(5,10),(5,11),(6,8),(7,8),(8,9),(8,10),(8,11)]),
  (⟨0,1,2,3,4,9,6,7,8,5,10,11,0⟩, [(3,5),(2,5),(1,5),(0,5),(3,9),(2,9),(1,9),(0,9),(4,5),(4,9),(5,6),(5,7),(5,8),(5,10),(5,11),(6,9),(7,9),(8,9),(9,10),(9,11)]),
  (⟨0,1,2,3,4,10,6,7,8,9,5,11,0⟩, [(3,5),(2,5),(1,5),(0,5),(3,10),(2,10),(1,10),(0,10),(4,5),(4,10),(5,6),(5,7),(5,8),(5,9),(5,11),(6,10),(7,10),(8,10),(9,10),(10,11)]),
  (⟨0,1,2,3,4,11,6,7,8,9,10,5,0⟩, [(3,5),(2,5),(1,5),(0,5),(3,11),(2,11),(1,11),(0,11),(4,5),(4,11),(5,6),(5,7),(5,8),(5,9),(5,10),(6,11),(7,11),(8,11),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,7,6,8,9,10,11,0⟩, [(3,6),(2,6),(1,6),(0,6),(3,7),(2,7),(1,7),(0,7),(4,6),(4,7),(5,6),(5,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11)]),
  (⟨0,1,2,3,4,5,8,7,6,9,10,11,0⟩, [(3,6),(2,6),(1,6),(0,6),(3,8),(2,8),(1,8),(0,8),(4,6),(4,8),(5,6),(5,8),(6,7),(6,9),(6,10),(6,11),(7,8),(8,9),(8,10),(8,11)]),
  (⟨0,1,2,3,4,5,9,7,8,6,10,11,0⟩, [(3,6),(2,6),(1,6),(0,6),(3,9),(2,9),(1,9),(0,9),(4,6),(4,9),(5,6),(5,9),(6,7),(6,8),(6,10),(6,11),(7,9),(8,9),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,10,7,8,9,6,11,0⟩, [(3,6),(2,6),(1,6),(0,6),(3,10),(2,10),(1,10),(0,10),(4,6),(4,10),(5,6),(5,10),(6,7),(6,8),(6,9),(6,11),(7,10),(8,10),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,11,7,8,9,10,6,0⟩, [(3,6),(2,6),(1,6),(0,6),(3,11),(2,11),(1,11),(0,11),(4,6),(4,11),(5,6),(5,11),(6,7),(6,8),(6,9),(6,10),(7,11),(8,11),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,8,7,9,10,11,0⟩, [(3,7),(2,7),(1,7),(0,7),(3,8),(2,8),(1,8),(0,8),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11)]),
  (⟨0,1,2,3,4,5,6,9,8,7,10,11,0⟩, [(3,7),(2,7),(1,7),(0,7),(3,9),(2,9),(1,9),(0,9),(4,7),(4,9),(5,7),(5,9),(6,7),(6,9),(7,8),(7,10),(7,11),(8,9),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,6,10,8,9,7,11,0⟩, [(3,7),(2,7),(1,7),(0,7),(3,10),(2,10),(1,10),(0,10),(4,7),(4,10),(5,7),(5,10),(6,7),(6,10),(7,8),(7,9),(7,11),(8,10),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,11,8,9,10,7,0⟩, [(3,7),(2,7),(1,7),(0,7),(3,11),(2,11),(1,11),(0,11),(4,7),(4,11),(5,7),(5,11),(6,7),(6,11),(7,8),(7,9),(7,10),(8,11),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,9,8,10,11,0⟩, [(3,8),(2,8),(1,8),(0,8),(3,9),(2,9),(1,9),(0,9),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(8,10),(8,11),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,6,7,10,9,8,11,0⟩, [(3,8),(2,8),(1,8),(0,8),(3,10),(2,10),(1,10),(0,10),(4,8),(4,10),(5,8),(5,10),(6,8),(6,10),(7,8),(7,10),(8,9),(8,11),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,11,9,10,8,0⟩, [(3,8),(2,8),(1,8),(0,8),(3,11),(2,11),(1,11),(0,11),(4,8),(4,11),(5,8),(5,11),(6,8),(6,11),(7,8),(7,11),(8,9),(8,10),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,10,9,11,0⟩, [(3,9),(2,9),(1,9),(0,9),(3,10),(2,10),(1,10),(0,10),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,9),(8,10),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,11,10,9,0⟩, [(3,9),(2,9),(1,9),(0,9),(3,11),(2,11),(1,11),(0,11),(4,9),(4,11),(5,9),(5,11),(6,9),(6,11),(7,9),(7,11),(8,9),(8,11),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,9,11,10,0⟩, [(3,10),(2,10),(1,10),(0,10),(3,11),(2,11),(1,11),(0,11),(4,10),(4,11),(5,10),(5,11),(6,10),(6,11),(7,10),(7,11),(8,10),(8,11),(9,10),(9,11)])
]

private def bSwapR5 : List (R13 × List (ℕ × ℕ)) := [
  (⟨0,1,2,3,4,6,5,7,8,9,10,11,0⟩, [(4,5),(3,5),(2,5),(1,5),(0,5),(4,6),(3,6),(2,6),(1,6),(0,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,7),(6,8),(6,9),(6,10),(6,11)]),
  (⟨0,1,2,3,4,7,6,5,8,9,10,11,0⟩, [(4,5),(3,5),(2,5),(1,5),(0,5),(4,7),(3,7),(2,7),(1,7),(0,7),(5,6),(5,8),(5,9),(5,10),(5,11),(6,7),(7,8),(7,9),(7,10),(7,11)]),
  (⟨0,1,2,3,4,8,6,7,5,9,10,11,0⟩, [(4,5),(3,5),(2,5),(1,5),(0,5),(4,8),(3,8),(2,8),(1,8),(0,8),(5,6),(5,7),(5,9),(5,10),(5,11),(6,8),(7,8),(8,9),(8,10),(8,11)]),
  (⟨0,1,2,3,4,9,6,7,8,5,10,11,0⟩, [(4,5),(3,5),(2,5),(1,5),(0,5),(4,9),(3,9),(2,9),(1,9),(0,9),(5,6),(5,7),(5,8),(5,10),(5,11),(6,9),(7,9),(8,9),(9,10),(9,11)]),
  (⟨0,1,2,3,4,10,6,7,8,9,5,11,0⟩, [(4,5),(3,5),(2,5),(1,5),(0,5),(4,10),(3,10),(2,10),(1,10),(0,10),(5,6),(5,7),(5,8),(5,9),(5,11),(6,10),(7,10),(8,10),(9,10),(10,11)]),
  (⟨0,1,2,3,4,11,6,7,8,9,10,5,0⟩, [(4,5),(3,5),(2,5),(1,5),(0,5),(4,11),(3,11),(2,11),(1,11),(0,11),(5,6),(5,7),(5,8),(5,9),(5,10),(6,11),(7,11),(8,11),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,7,6,8,9,10,11,0⟩, [(4,6),(3,6),(2,6),(1,6),(0,6),(4,7),(3,7),(2,7),(1,7),(0,7),(5,6),(5,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11)]),
  (⟨0,1,2,3,4,5,8,7,6,9,10,11,0⟩, [(4,6),(3,6),(2,6),(1,6),(0,6),(4,8),(3,8),(2,8),(1,8),(0,8),(5,6),(5,8),(6,7),(6,9),(6,10),(6,11),(7,8),(8,9),(8,10),(8,11)]),
  (⟨0,1,2,3,4,5,9,7,8,6,10,11,0⟩, [(4,6),(3,6),(2,6),(1,6),(0,6),(4,9),(3,9),(2,9),(1,9),(0,9),(5,6),(5,9),(6,7),(6,8),(6,10),(6,11),(7,9),(8,9),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,10,7,8,9,6,11,0⟩, [(4,6),(3,6),(2,6),(1,6),(0,6),(4,10),(3,10),(2,10),(1,10),(0,10),(5,6),(5,10),(6,7),(6,8),(6,9),(6,11),(7,10),(8,10),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,11,7,8,9,10,6,0⟩, [(4,6),(3,6),(2,6),(1,6),(0,6),(4,11),(3,11),(2,11),(1,11),(0,11),(5,6),(5,11),(6,7),(6,8),(6,9),(6,10),(7,11),(8,11),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,8,7,9,10,11,0⟩, [(4,7),(3,7),(2,7),(1,7),(0,7),(4,8),(3,8),(2,8),(1,8),(0,8),(5,7),(5,8),(6,7),(6,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11)]),
  (⟨0,1,2,3,4,5,6,9,8,7,10,11,0⟩, [(4,7),(3,7),(2,7),(1,7),(0,7),(4,9),(3,9),(2,9),(1,9),(0,9),(5,7),(5,9),(6,7),(6,9),(7,8),(7,10),(7,11),(8,9),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,6,10,8,9,7,11,0⟩, [(4,7),(3,7),(2,7),(1,7),(0,7),(4,10),(3,10),(2,10),(1,10),(0,10),(5,7),(5,10),(6,7),(6,10),(7,8),(7,9),(7,11),(8,10),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,11,8,9,10,7,0⟩, [(4,7),(3,7),(2,7),(1,7),(0,7),(4,11),(3,11),(2,11),(1,11),(0,11),(5,7),(5,11),(6,7),(6,11),(7,8),(7,9),(7,10),(8,11),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,9,8,10,11,0⟩, [(4,8),(3,8),(2,8),(1,8),(0,8),(4,9),(3,9),(2,9),(1,9),(0,9),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(8,10),(8,11),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,6,7,10,9,8,11,0⟩, [(4,8),(3,8),(2,8),(1,8),(0,8),(4,10),(3,10),(2,10),(1,10),(0,10),(5,8),(5,10),(6,8),(6,10),(7,8),(7,10),(8,9),(8,11),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,11,9,10,8,0⟩, [(4,8),(3,8),(2,8),(1,8),(0,8),(4,11),(3,11),(2,11),(1,11),(0,11),(5,8),(5,11),(6,8),(6,11),(7,8),(7,11),(8,9),(8,10),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,10,9,11,0⟩, [(4,9),(3,9),(2,9),(1,9),(0,9),(4,10),(3,10),(2,10),(1,10),(0,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,9),(8,10),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,11,10,9,0⟩, [(4,9),(3,9),(2,9),(1,9),(0,9),(4,11),(3,11),(2,11),(1,11),(0,11),(5,9),(5,11),(6,9),(6,11),(7,9),(7,11),(8,9),(8,11),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,9,11,10,0⟩, [(4,10),(3,10),(2,10),(1,10),(0,10),(4,11),(3,11),(2,11),(1,11),(0,11),(5,10),(5,11),(6,10),(6,11),(7,10),(7,11),(8,10),(8,11),(9,10),(9,11)])
]

private def bSwapR6 : List (R13 × List (ℕ × ℕ)) := [
  (⟨0,1,2,3,4,5,7,6,8,9,10,11,0⟩, [(5,6),(4,6),(3,6),(2,6),(1,6),(0,6),(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11)]),
  (⟨0,1,2,3,4,5,8,7,6,9,10,11,0⟩, [(5,6),(4,6),(3,6),(2,6),(1,6),(0,6),(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(6,7),(6,9),(6,10),(6,11),(7,8),(8,9),(8,10),(8,11)]),
  (⟨0,1,2,3,4,5,9,7,8,6,10,11,0⟩, [(5,6),(4,6),(3,6),(2,6),(1,6),(0,6),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(6,7),(6,8),(6,10),(6,11),(7,9),(8,9),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,10,7,8,9,6,11,0⟩, [(5,6),(4,6),(3,6),(2,6),(1,6),(0,6),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(6,7),(6,8),(6,9),(6,11),(7,10),(8,10),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,11,7,8,9,10,6,0⟩, [(5,6),(4,6),(3,6),(2,6),(1,6),(0,6),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(6,7),(6,8),(6,9),(6,10),(7,11),(8,11),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,8,7,9,10,11,0⟩, [(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(6,7),(6,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11)]),
  (⟨0,1,2,3,4,5,6,9,8,7,10,11,0⟩, [(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(6,7),(6,9),(7,8),(7,10),(7,11),(8,9),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,6,10,8,9,7,11,0⟩, [(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(6,7),(6,10),(7,8),(7,9),(7,11),(8,10),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,11,8,9,10,7,0⟩, [(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(6,7),(6,11),(7,8),(7,9),(7,10),(8,11),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,9,8,10,11,0⟩, [(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(6,8),(6,9),(7,8),(7,9),(8,10),(8,11),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,6,7,10,9,8,11,0⟩, [(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(6,8),(6,10),(7,8),(7,10),(8,9),(8,11),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,11,9,10,8,0⟩, [(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(6,8),(6,11),(7,8),(7,11),(8,9),(8,10),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,10,9,11,0⟩, [(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(6,9),(6,10),(7,9),(7,10),(8,9),(8,10),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,11,10,9,0⟩, [(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(6,9),(6,11),(7,9),(7,11),(8,9),(8,11),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,9,11,10,0⟩, [(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(6,10),(6,11),(7,10),(7,11),(8,10),(8,11),(9,10),(9,11)])
]

private def bSwapR7 : List (R13 × List (ℕ × ℕ)) := [
  (⟨0,1,2,3,4,5,6,8,7,9,10,11,0⟩, [(6,7),(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(6,8),(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11)]),
  (⟨0,1,2,3,4,5,6,9,8,7,10,11,0⟩, [(6,7),(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(6,9),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(7,8),(7,10),(7,11),(8,9),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,6,10,8,9,7,11,0⟩, [(6,7),(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(6,10),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(7,8),(7,9),(7,11),(8,10),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,11,8,9,10,7,0⟩, [(6,7),(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(6,11),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(7,8),(7,9),(7,10),(8,11),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,9,8,10,11,0⟩, [(6,8),(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(6,9),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(7,8),(7,9),(8,10),(8,11),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,6,7,10,9,8,11,0⟩, [(6,8),(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(6,10),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(7,8),(7,10),(8,9),(8,11),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,11,9,10,8,0⟩, [(6,8),(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(6,11),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(7,8),(7,11),(8,9),(8,10),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,10,9,11,0⟩, [(6,9),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(6,10),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(7,9),(7,10),(8,9),(8,10),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,11,10,9,0⟩, [(6,9),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(6,11),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(7,9),(7,11),(8,9),(8,11),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,9,11,10,0⟩, [(6,10),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(6,11),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(7,10),(7,11),(8,10),(8,11),(9,10),(9,11)])
]

private def bSwapR8 : List (R13 × List (ℕ × ℕ)) := [
  (⟨0,1,2,3,4,5,6,7,9,8,10,11,0⟩, [(7,8),(6,8),(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(7,9),(6,9),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(8,10),(8,11),(9,10),(9,11)]),
  (⟨0,1,2,3,4,5,6,7,10,9,8,11,0⟩, [(7,8),(6,8),(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(7,10),(6,10),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(8,9),(8,11),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,11,9,10,8,0⟩, [(7,8),(6,8),(5,8),(4,8),(3,8),(2,8),(1,8),(0,8),(7,11),(6,11),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(8,9),(8,10),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,10,9,11,0⟩, [(7,9),(6,9),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(7,10),(6,10),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(8,9),(8,10),(9,11),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,11,10,9,0⟩, [(7,9),(6,9),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9),(7,11),(6,11),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(8,9),(8,11),(9,10),(10,11)]),
  (⟨0,1,2,3,4,5,6,7,8,9,11,10,0⟩, [(7,10),(6,10),(5,10),(4,10),(3,10),(2,10),(1,10),(0,10),(7,11),(6,11),(5,11),(4,11),(3,11),(2,11),(1,11),(0,11),(8,10),(8,11),(9,10),(9,11)])
]

private def bSwapR : ℕ → List (R13 × List (ℕ × ℕ))
  | 4 => bSwapR4
  | 5 => bSwapR5
  | 6 => bSwapR6
  | 7 => bSwapR7
  | _ => bSwapR8

private theorem bSwapR_eq (m : ℕ) (hm : 4 ≤ m) (hmx : m ≤ 8) :
    bSwapR m = (bSwapPerms m).map (fun p => (R13T.ofFn (fun i => p.getD i 0), movedForPerm (edgesDesc m) p)) := by
  interval_cases m <;> rfl

private theorem bSwapPerms_ok (m : ℕ) (hm : 4 ≤ m) (hmx : m ≤ 8) :
    (bSwapPerms m).all (perm12Valid m) = true := by
  interval_cases m <;> decide +kernel

def fastBTransposePass (full m r : ℕ) (N : Matrix) : ℕ :=
  (bSwapR m).foldl (fun acc entry =>
    let pR := entry.1
    let K (x y : ℕ) : Bool := decide (x < y ∧ y < 12 ∧ x < r ∧ min (pR.get x) (pR.get y) < r)
    fsL acc (lexBitsF full K N pR entry.2)) full

theorem fastBTransposePass_bit {G : SimpleGraph V} {m r full h : ℕ} {N : Matrix}
    (hf : full.testBit h = true) (hm : 4 ≤ m) (hmx : m ≤ 8) (hn : Normal G m) (hc : Carries G r N h) :
    (fastBTransposePass full m r N).testBit h = true := by
  unfold fastBTransposePass
  rw [bSwapR_eq m hm hmx]
  obtain ⟨hsort, hmem⟩ := edgesDesc_spec m hm hmx
  have hval := bSwapPerms_ok m hm hmx
  have hfold : ∀ (l : List (List ℕ)) (acc : ℕ),
      acc.testBit h = true → l.all (perm12Valid m) = true →
      ((l.map fun p => (R13T.ofFn (fun i => p.getD i 0), movedForPerm (edgesDesc m) p)).foldl (fun acc entry =>
        let pR := entry.1
        let K (x y : ℕ) : Bool := decide (x < y ∧ y < 12 ∧ x < r ∧ min (pR.get x) (pR.get y) < r)
        fsL acc (lexBitsF full K N pR entry.2)) acc).testBit h = true := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons p ps ih =>
      intro acc hacc hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [List.map_cons, List.foldl_cons]
      apply ih _ _ hall.2
      apply natLand_bit.mpr
      refine ⟨hacc, ?_⟩
      set pR : R13 := R13T.ofFn fun i => p.getD i 0
      have hscan := scanPermF_bit (m := m) (r := r) (edges := edgesDesc m)
        (K := fun x y => decide (x < y ∧ y < 12 ∧ x < r ∧ min (pR.get x) (pR.get y) < r))
        hf (by omega) hn hc hall.1 hsort hmem (fun a b hK => by
          obtain ⟨hab, hb12, har, hpr⟩ := decide_eq_true_eq.mp hK
          have ha12 : a < 12 := hab.trans hb12
          have hpa : pR.get a = p.getD a 0 := R13T.get_ofFn _ (by omega)
          have hpb : pR.get b = p.getD b 0 := R13T.get_ofFn _ (by omega)
          rw [hpa, hpb] at hpr
          exact ⟨hab, hb12, har, hpr⟩)
      exact hscan
  exact hfold (bSwapPerms m) full hf hval

end Vizing13

end
