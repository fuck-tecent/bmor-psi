import Conjectures.LonelyRunner.ElevenOpenFaceReduction.CutsArc

namespace EFace
open Finset

private def leftCut (q m : ℕ) (y : ℚ) (n : ℕ) :=
  min q (⌈(q:ℚ)*((n:ℚ)-y)/m⌉ : ℤ).toNat

private def rightCut (q m : ℕ) (y : ℚ) (n : ℕ) :=
  min q (⌊(q:ℚ)*((n:ℚ)+1/10-y)/m⌋ + 1 : ℤ).toNat

private def localCuts (q : ℕ) (s : ℤ) (x : ℚ) : Finset ℕ :=
  (range (s.natAbs+1)).biUnion (fun n =>
    {leftCut q s.natAbs (phase0 s x) n,rightCut q s.natAbs (phase0 s x) n})

private lemma localBound (q : ℕ) (s : ℤ) (x : ℚ) :
    (localCuts q s x).card ≤ (s.natAbs+1)*2 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ range (s.natAbs+1), (2:ℕ) := sum_le_sum fun _ _ => card_le_two
    _ = _ := by simp

private lemma stable {q l v : ℕ} {s : ℤ} {x : ℚ}
    (hm : 0 < s.natAbs) (hl : l ≤ v) (hv : v < q)
    (hs : ∀ k ∈ localCuts q s x, k ≤ v → k ≤ l) :
    cutGood (x + (s:ℚ)*l/q) ↔ cutGood (x + (s:ℚ)*v/q) := by
  have hy : 0 ≤ phase0 s x := Int.fract_nonneg _
  have hu : phase0 s x < 1 := Int.fract_lt_one _
  rw [mul_div_assoc,mul_div_assoc (s:ℚ) (v:ℚ),cutGood_rot,cutGood_rot,
    cutGood_interval hm (lt_of_le_of_lt hl hv) _ hy hu,
    cutGood_interval hm hv _ hy hu]
  apply not_congr
  have h (n : ℕ) (hn : n ∈ range (s.natAbs+1)) :
      leftCut q s.natAbs (phase0 s x) n ≤ v → leftCut q s.natAbs (phase0 s x) n ≤ l :=
    hs _ (mem_biUnion.mpr ⟨n,hn,mem_insert_self _ _⟩)
  have g (n : ℕ) (hn : n ∈ range (s.natAbs+1)) :
      rightCut q s.natAbs (phase0 s x) n ≤ v → rightCut q s.natAbs (phase0 s x) n ≤ l :=
    hs _ (mem_biUnion.mpr ⟨n,hn,mem_insert_of_mem (mem_singleton_self _)⟩)
  constructor
  · rintro ⟨n,hn,a,b⟩
    exact ⟨n,hn,a.trans hl,lt_of_not_ge (fun e => (not_le.mpr b) (g n hn e))⟩
  · rintro ⟨n,hn,a,b⟩
    exact ⟨n,hn,h n hn a,lt_of_le_of_lt hl b⟩

private lemma enclose {q v : ℕ} {S : Finset ℕ} (hz : 0 ∈ S) (hq : q ∈ S) (hv : v < q) :
    ∃ l r, l ∈ S ∧ r ∈ S ∧ l ≤ v ∧ v < r ∧ r ≤ q ∧
      ∀ m ∈ S, l < m → r ≤ m := by
  let A := S.filter (· ≤ v)
  let B := S.filter (v < ·)
  have ha : A.Nonempty := ⟨0,mem_filter.mpr ⟨hz,Nat.zero_le _⟩⟩
  have hb : B.Nonempty := ⟨q,mem_filter.mpr ⟨hq,hv⟩⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp (A.max'_mem ha)
  obtain ⟨h3,h4⟩ := mem_filter.mp (B.min'_mem hb)
  refine ⟨A.max' ha,B.min' hb,h1,h3,h2,h4,B.min'_le _ (mem_filter.mpr ⟨hq,hv⟩),?_⟩
  intro m hm h
  apply B.min'_le
  exact mem_filter.mpr ⟨hm,lt_of_not_ge (fun e => h.not_ge (A.le_max' m (mem_filter.mpr ⟨hm,e⟩)))⟩

theorem cells : (by
  classical
  exact ∀ (col : Fin 11 → Fin 2) (s : Fin 11 → ℤ) (q : Fin 2 → ℕ)
    (cap : ℕ) (x : Fin 11 → ℕ → ℚ),
    (∀ i, 0 < (s i).natAbs ∧ (s i).natAbs ≤ cap) → (∀ t, 0 < q t) →
    let cuts : ℕ → Fin 2 → Finset ℕ := fun z t =>
      insert 0 (insert (q t)
        ((Finset.univ.filter (fun i => col i = t)).biUnion (fun i =>
          let m := (s i).natAbs
          let y := Int.fract ((if s i < 0 then -x i z else x i z) + 1 / 20)
          (Finset.range (m + 1)).biUnion (fun n =>
            let l := ⌈(q t : ℚ) * ((n : ℚ) - y) / (m : ℚ)⌉
            let r := ⌊(q t : ℚ) * ((n : ℚ) + 1 / 10 - y) / (m : ℚ)⌋ + 1
            {min (q t) l.toNat, min (q t) r.toNat}))))
    let cell : ℕ → Fin 2 → ℕ → ℕ → Prop := fun z t l r =>
      l ∈ cuts z t ∧ r ∈ cuts z t ∧ l < r ∧ r ≤ q t ∧
      (∀ m ∈ cuts z t, l < m → r ≤ m) ∧
      ∀ i, col i = t →
        let y := Int.fract (x i z + (s i : ℚ) * (l : ℚ) / (q t : ℚ))
        (1 : ℚ) / 20 < y ∧ y < (19 : ℚ) / 20
    (∀ z t, (cuts z t).card ≤ 2 + 22 * (cap + 1)) ∧
    ∀ z t (v : ℕ), v < q t →
      ((∀ i, col i = t →
        let y := Int.fract (x i z + (s i : ℚ) * (v : ℚ) / (q t : ℚ))
        (1 : ℚ) / 20 < y ∧ y < (19 : ℚ) / 20) ↔
      ∃ l r, cell z t l r ∧ l ≤ v ∧ v < r)) := by
  intro col s q cap x hs _ cuts cell
  have eq (z t) : cuts z t = insert 0 (insert (q t)
        ((univ.filter (fun i => col i = t)).biUnion fun i => localCuts (q t) (s i) (x i z))) := rfl
  constructor
  · intro z t
    let I := univ.filter (fun i => col i = t)
    let f := fun i => localCuts (q t) (s i) (x i z)
    have hI : I.card ≤ 11 := by
      simpa using (card_le_card (subset_univ I))
    have hb : (I.biUnion f).card ≤ 11*((cap+1)*2) := by
      calc
        _ ≤ ∑ i ∈ I, (f i).card := card_biUnion_le
        _ ≤ ∑ _ ∈ I, (cap+1)*2 := sum_le_sum fun i _ =>
          (localBound _ _ _).trans (Nat.mul_le_mul_right 2 (Nat.succ_le_succ (hs i).2))
        _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hI
    rw [eq]
    apply (card_insert_le _ _).trans
    exact (Nat.add_le_add_right (card_insert_le _ _) _).trans (by change (I.biUnion f).card+1+1 ≤ _; omega)
  · intro z t v hv
    have sh {l r : ℕ} (hl : l ≤ v) (hr : v < r)
        (gap : ∀ m ∈ cuts z t, l < m → r ≤ m) (i : Fin 11) (hi : col i = t) :
        cutGood (x i z + (s i:ℚ)*l/q t) ↔ cutGood (x i z + (s i:ℚ)*v/q t) := by
      apply stable (hs i).1 hl hv
      intro k hk hkv
      have m : k ∈ cuts z t := by
        rw [eq]
        exact mem_insert_of_mem (mem_insert_of_mem
          (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hk⟩))
      exact le_of_not_gt fun h => (not_le.mpr hr) ((gap k m h).trans hkv)
    constructor
    · intro h
      obtain ⟨l,r,hl,hr,lv,vr,rq,gap⟩ := enclose (S := cuts z t)
        (by rw [eq]; exact mem_insert_self _ _)
        (by rw [eq]; exact mem_insert_of_mem (mem_insert_self _ _)) hv
      exact ⟨l,r,⟨hl,hr,lv.trans_lt vr,rq,gap,fun i hi => (sh lv vr gap i hi).mpr (h i hi)⟩,lv,vr⟩
    · rintro ⟨l,r,⟨_,_,_,_,gap,h⟩,lv,vr⟩ i hi
      exact (sh lv vr gap i hi).mp (h i hi)

end EFace
