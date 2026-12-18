import Conjectures.MolsTen.UuTargetKleinFour.Model
import Conjectures.MolsTen.UuTargetKleinFour.IsoFormula

namespace KTen
namespace Far

set_option maxRecDepth 8000 in
set_option maxHeartbeats 50000000 in
theorem certify : allMaps.map datum = axes.map entry := by decide +kernel


def Good (f : Labelling) : Prop :=
  ∀ p, ∃ q, p ≠ q ∧ f p = f q ∧ row p ≠ row q ∧ column p ≠ column q ∧
    ∀ r, f p = f r → r = p ∨ r = q

def Full (f : Labelling) (xs : List Place) : Prop :=
  ∀ p ∈ xs, ∀ q, f p = f q → q ∈ xs

theorem legal_good {f : FMap} (hf : Legal f) (a : Ax) : Good (f a) := by
  intro p
  obtain ⟨x,y,hxy,hs⟩ := Finset.card_eq_two.mp (hf.1 a (f a p))
  have mem : ∀ r, f a p = f a r ↔ r = x ∨ r = y := by
    intro r
    have e : r ∈ (Finset.univ.filter (fun z => f a z = f a p)) ↔ r = x ∨ r = y := by
      rw [hs]
      simp
    simpa [eq_comm] using e
  have hx : f a p = f a x := (mem x).mpr (.inl rfl)
  have hy : f a p = f a y := (mem y).mpr (.inr rfl)
  rcases (mem p).mp rfl with hp|hp
  · subst x
    exact ⟨y,hxy,hy,(hf.2.1 a _ _ hxy hy).1,(hf.2.1 a _ _ hxy hy).2,fun r h => (mem r).mp h⟩
  · subst y
    exact ⟨x,hxy.symm,hx,(hf.2.1 a _ _ hxy.symm hx).1,(hf.2.1 a _ _ hxy.symm hx).2,
      fun r h => ((mem r).mp h).symm⟩

theorem spin_inj : ∀ (j : Mark) (p q : Place),
    Nat.repeat spin j.val p = Nat.repeat spin j.val q → p = q := by decide +kernel

theorem spin_sep : ∀ (j : Mark) (p q : Place),
    row (Nat.repeat spin j.val p) ≠ row (Nat.repeat spin j.val q) →
    column (Nat.repeat spin j.val p) ≠ column (Nat.repeat spin j.val q) →
    row p ≠ row q ∧ column p ≠ column q := by decide +kernel

theorem spin_add : ∀ (j k : Mark) (p : Place),
    Nat.repeat spin j.val (Nat.repeat spin k.val p) = Nat.repeat spin (j+k).val p := by
  decide +kernel

theorem Good.rotate {f : Labelling} (hf : Good f) (j : Mark) : Good (rot j f) := by
  let s := Nat.repeat spin j.val
  have inj : Function.Injective s := fun _ _ => spin_inj j _ _
  have surj : Function.Surjective s := Finite.injective_iff_surjective.mp inj
  intro p
  obtain ⟨b,hb,he,hr,hc,hu⟩ := hf (s p)
  obtain ⟨q,rfl⟩ := surj b
  have hn : p ≠ q := fun h => hb (congrArg s h)
  obtain ⟨h1,h2⟩ := spin_sep j p q hr hc
  exact ⟨q,hn,he,h1,h2,fun r h => (hu (s r) h).imp (fun hp => inj hp) (fun hq => inj hq)⟩

theorem build_complete {f : Labelling} (hf : Good f) (k : Nat) (xs : List Place)
    (hk : k ≤ 6) (hl : xs.length = 2*k) (hn : xs.Nodup) (hc : Full f xs) :
    ∃ u ∈ build k xs, ∃ σ : Equiv.Perm Un, ∀ p ∈ xs, u p = σ (f p) ∧ 6-k ≤ (u p).val := by
  induction k generalizing xs with
  | zero =>
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst xs
    exact ⟨fun _ => 0, by simp [build], Equiv.refl _, by simp⟩
  | succ k ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨y,hxy,he,hr,hc',hu⟩ := hf x
      have hy : y ∈ xs := by
        rcases List.mem_cons.mp (hc x (by simp) y he) with hy|hy
        · exact (hxy hy.symm).elim
        · exact hy
      have nd := (List.nodup_cons.mp hn).2
      have hnxy : ∀ p ∈ xs.erase y, f x ≠ f p := by
        intro p hp h
        obtain ⟨hpy,hpx⟩ := nd.mem_erase_iff.mp hp
        rcases hu p h with h|h
        · exact hn.notMem (h ▸ hpx)
        · exact hpy h
      have hcl : Full f (xs.erase y) := by
        intro p hp q hpq
        have hne : f x ≠ f q := fun h => hnxy p hp (h.trans hpq.symm)
        have hqx : q ≠ x := by intro h; subst q; exact hne rfl
        have hqy : q ≠ y := by intro h; subst q; exact hne he
        have hpx := (nd.mem_erase_iff.mp hp).2
        have hq := hc p (List.mem_cons_of_mem _ hpx) q hpq
        exact nd.mem_erase_iff.mpr ⟨hqy,(List.mem_cons.mp hq).resolve_left hqx⟩
      have hlen : (xs.erase y).length = 2*k := by
        rw [List.length_erase_of_mem hy]
        simp only [List.length_cons] at hl
        omega
      obtain ⟨u,hu',σ,hσ⟩ := ih _ (by omega) hlen (nd.erase y) hcl
      let d := Fin.ofNat 6 (5-k)
      have hd : d.val = 5-k := Nat.mod_eq_of_lt (by omega)
      let τ := Equiv.swap (σ (f x)) d
      refine ⟨assign x y k u, List.mem_flatMap.mpr ⟨y,hy,?_⟩, σ.trans τ, ?_⟩
      · rw [ite_eq_left ⟨hr,hc'⟩]
        exact List.mem_map.mpr ⟨u,hu',rfl⟩
      · intro p hp
        change assign x y k u p = τ (σ (f p)) ∧ _
        by_cases h : p = x ∨ p = y
        · have hp' : f p = f x := h.elim (by rintro rfl; rfl) (by rintro rfl; exact he.symm)
          unfold assign
          rw [ite_eq_left h,hp']
          exact ⟨(Equiv.swap_apply_left _ _).symm,show 6-(k+1) ≤ d.val by omega⟩
        · have hpx : p ≠ x := fun e => h (.inl e)
          have hpy : p ≠ y := fun e => h (.inr e)
          have hp' := nd.mem_erase_iff.mpr ⟨hpy,(List.mem_cons.mp hp).resolve_left hpx⟩
          obtain ⟨h1,h2⟩ := hσ p hp'
          have ne : u p ≠ σ (f x) := by
            rw [h1]
            exact σ.injective.ne (hnxy p hp').symm
          have ne' : u p ≠ d := fun e => by rw [e] at h2; omega
          unfold assign
          rw [ite_eq_right h,← h1]
          exact ⟨(Equiv.swap_apply_of_ne_of_ne ne ne').symm, by omega⟩

theorem maps_complete {f : Labelling} (hf : Good f) :
    ∃ u ∈ allMaps, ∃ σ : Equiv.Perm Un, u = σ ∘ f := by
  have hc : Full f places := fun _ _ q _ => List.mem_finRange q
  obtain ⟨u,hu,σ,hσ⟩ := build_complete hf 6 places (by decide) (by decide)
    (List.nodup_finRange 12) hc
  exact ⟨u,hu,σ,funext (fun p => (hσ p (List.mem_finRange p)).1)⟩


theorem bit_iff {α : Type} (f : α → Nat) (xs : List α) (i : Nat) :
    (bits f xs).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [bits]
  | cons a xs ih =>
    change ((f a) ||| (bits f xs)).testBit i = true ↔ _
    simp [Nat.testBit_or,ih]

theorem digit_at (f : Labelling) (p : Place) :
    Nat.land (Nat.shiftRight (digits f) (3*p.val)) 7 = (f p).val := by
  change ((digits f) >>> (3*p.val)) &&& (2^3-1) = (f p).val
  rw [Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  have bound (q : Place) (j : Nat) (hj : 3 ≤ j) : (f q).val.testBit j = false := by
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le (show (f q).val < 2^3 by omega) (Nat.pow_le_pow_right (by decide) hj)
  by_cases hi : i < 3
  · simp only [hi,decide_true,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [digits,bit_iff]
    constructor
    · rintro ⟨q,_,h⟩
      change ((f q).val <<< (3*q.val)).testBit (3*p.val+i) = true at h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      have hu : 3*p.val+i-3*q.val < 3 := by
        by_contra! hu
        have := bound q _ hu
        simp [this] at h
      have hp : p = q := Fin.ext (by omega)
      subst q
      simpa using h.2
    · intro h
      refine ⟨p,List.mem_finRange p,?_⟩
      change ((f p).val <<< (3*p.val)).testBit (3*p.val+i) = true
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,by simpa using h⟩
  · simp [hi,bound p i (by omega)]

theorem mark_exists {f : Labelling} {i : Nat} (h : (mask f).testBit i = true) :
    ∃ p q : Place, p.val < q.val ∧ f p = f q ∧ 12*p.val+q.val = i := by
  obtain ⟨p,_,hp⟩ := (bit_iff _ _ _).mp h
  obtain ⟨q,_,hq⟩ := (bit_iff _ _ _).mp hp
  unfold mark at hq
  split at hq
  next h =>
    refine ⟨p,q,h.1,h.2,?_⟩
    simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using hq
  next => simp at hq

theorem mask_disjoint {f g : Labelling} (h : Function.Injective (fun p => (f p,g p))) :
    Nat.land (mask f) (mask g) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((mask f) &&& (mask g)).testBit i = _
  rw [Nat.testBit_and]
  by_cases hf : (mask f).testBit i = true
  · by_cases hg : (mask g).testBit i = true
    · obtain ⟨p,q,hpq,hf',hn⟩ := mark_exists hf
      obtain ⟨r,s,_,hg',hn'⟩ := mark_exists hg
      have hp : p = r := Fin.ext (by omega)
      have hq : q = s := Fin.ext (by omega)
      subst r s
      have e : p = q := h (Prod.ext hf' hg')
      rw [e] at hpq
      exact (Nat.lt_irrefl _ hpq).elim
    · simp [hg]
  · simp [hf]

theorem mask_comp (σ : Equiv.Perm Un) (f : Labelling) : mask (σ ∘ f) = mask f := by
  have he : mark (σ ∘ f) = mark f := by
    funext p q
    simp [mark]
  simp [mask,he]

theorem rank_comp (σ : Equiv.Perm Un) (f : Labelling) : rank (σ ∘ f) = rank f := by
  have he : rot 2 (σ ∘ f) = σ ∘ rot 2 f := rfl
  unfold rank
  rw [he,mask_comp,mask_comp]

theorem low_comp (σ : Equiv.Perm Un) (f : Labelling) : low (σ ∘ f) = low f := by
  unfold low
  have he (j : Mark) : rot j (σ ∘ f) = σ ∘ rot j f := rfl
  simp only [he,rank_comp]

theorem choose_first (f : FMap) :
    ∃ a j, ∀ b, rank (rot j (f a)) ≤ low (rot j (f b)) := by
  classical
  let P := fun n => ∃ (a : Ax) (j : Mark), rank (rot j (f a)) = n
  have h : ∃ n, P n := ⟨_,0,0,rfl⟩
  obtain ⟨a,j,he⟩ := Nat.find_spec h
  refine ⟨a,j,fun b => ?_⟩
  rw [he]
  have hlo (k : Mark) : Nat.find h ≤ rank (rot k (rot j (f b))) := by
    have eq : rot k (rot j (f b)) = rot (j+k) (f b) :=
      funext fun p => congrArg (f b) (spin_add j k p)
    rw [eq]
    exact Nat.find_min' h ⟨b,j+k,rfl⟩
  exact le_min (le_min (hlo 0) (hlo 1)) (le_min (hlo 2) (hlo 3))

theorem by_index (verified : allMaps.map datum = axes.map entry) {f : Labelling} (hf : Good f) :
    ∃ i ∈ axes, ∃ σ : Equiv.Perm Un, farAxis i = digits (σ ∘ f) ∧ edgeKey i = mask f ∧
      axisRank i = rank f ∧ axisLow i = low f := by
  obtain ⟨u,hu,σ,rfl⟩ := maps_complete hf
  have h := List.mem_map_of_mem (f := datum) hu
  rw [verified] at h
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  refine ⟨i,hi,σ,?_⟩
  simpa only [entry,datum,Prod.mk.injEq,mask_comp,rank_comp,low_comp] using he

end Far

namespace Far

theorem get_index {α : Type} [Inhabited α] {a : α} {xs : List α} (ha : a ∈ xs) :
    ∃ i < xs.length, xs[i]?.getD default = a := by
  obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp ha
  exact ⟨i,h,by rw [List.getElem?_eq_getElem h]; exact e⟩

theorem cover {a b c : Nat} (ha : a ∈ axes) (hb : b ∈ axes) (hc : c ∈ axes)
    (h0 : axisRank a ≤ axisLow a) (h1 : axisRank a ≤ axisLow b) (h2 : axisRank a ≤ axisLow c)
    (hab : Nat.land (edgeKey a) (edgeKey b) = 0)
    (hac : Nat.land (edgeKey a) (edgeKey c) = 0)
    (hbc : Nat.land (edgeKey b) (edgeKey c) = 0)
    (hs : b ≤ c) :
    ∃ i < farCount, ∃ j < farRows i, (a,b,c) ∈ farBatchIds i j := by
  have hA : a ∈ firsts := List.mem_filter.mpr ⟨ha,Nat.ble_eq.mpr h0⟩
  have hB : b ∈ likes a := List.mem_filter.mpr
    ⟨hb,by rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq.mpr h1,Nat.beq_eq.mpr hab⟩⟩
  have hC : c ∈ likes a := List.mem_filter.mpr
    ⟨hc,by rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq.mpr h2,Nat.beq_eq.mpr hac⟩⟩
  have hT : (a,b,c) ∈ triples a b := List.mem_map.mpr ⟨c,List.mem_filter.mpr
    ⟨hC,by rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq.mpr hs,Nat.beq_eq.mpr hbc⟩⟩,rfl⟩
  obtain ⟨i,hi,ei⟩ := get_index hA
  obtain ⟨j,hj,ej⟩ := get_index hB
  change primary i = a at ei
  change (likes a)[j]?.getD 0 = b at ej
  refine ⟨i,hi,j,?_,?_⟩
  · rwa [farRows,ei]
  · change (a,b,c) ∈ triples (primary i) ((likes (primary i))[j]?.getD 0)
    rwa [ei,ej]

theorem arrange (a : Ax) (id : Ax → Nat) :
    ∃ π : Equiv.Perm Ax, π 0 = a ∧ id (π 1) ≤ id (π 2) := by
  let τ := Equiv.swap 0 a
  have ht : τ 0 = a := Equiv.swap_apply_left _ _
  rcases le_total (id (τ 1)) (id (τ 2)) with h|h
  · exact ⟨τ,ht,h⟩
  · refine ⟨(Equiv.swap 1 2).trans τ,?_,?_⟩
    · change τ ((Equiv.swap 1 2) 0) = a
      rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Ax) ≠ 1) (by decide : (0:Ax) ≠ 2)]
      exact ht
    · change id (τ ((Equiv.swap 1 2) 1)) ≤ id (τ ((Equiv.swap 1 2) 2))
      rwa [Equiv.swap_apply_left,Equiv.swap_apply_right]

theorem as_ids (verified : allMaps.map datum = axes.map entry) (f : FMap) (hf : Legal f) :
    ∃ i < farCount, ∃ j < farRows i, ∃ w ∈ farBatchIds i j,
      (∀ a, coord w a < 425) ∧ Equivalent f (decode (farPack w)) := by
  obtain ⟨a,j,hmin⟩ := choose_first f
  let g := fun b => rot j (f b)
  have good (b : Ax) : Good (g b) := (legal_good hf b).rotate j
  have idx (b : Ax) := by_index verified (good b)
  let t := fun b => Classical.choose (idx b)
  have hidx (b : Ax) := Classical.choose_spec (idx b)
  let σ := fun b => Classical.choose (hidx b).2
  have info (b : Ax) : farAxis (t b) = digits (σ b ∘ g b) ∧ edgeKey (t b) = mask (g b) ∧
      axisRank (t b) = rank (g b) ∧ axisLow (t b) = low (g b) :=
    Classical.choose_spec (hidx b).2
  have ht (b : Ax) : t b ∈ axes := (hidx b).1
  obtain ⟨π,hπ,hord⟩ := arrange a t
  have hr (b : Ax) : axisRank (t (π 0)) ≤ axisLow (t (π b)) := by
    rw [hπ,(info a).2.2.1,(info _).2.2.2]
    exact hmin (π b)
  have hd (b c : Ax) (h : b ≠ c) : Nat.land (edgeKey (t (π b))) (edgeKey (t (π c))) = 0 := by
    rw [(info _).2.1,(info _).2.1]
    exact mask_disjoint fun p q hpq => spin_inj j p q (hf.2.2 _ _ (π.injective.ne h) hpq)
  obtain ⟨i,hi,l,hl,hm⟩ := cover (ht (π 0)) (ht (π 1)) (ht (π 2)) (hr 0) (hr 1) (hr 2)
    (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 1 2 (by decide)) hord
  let w : Packed := (t (π 0),t (π 1),t (π 2))
  have ew (b : Ax) : coord w b = t (π b) := by fin_cases b <;> rfl
  have ep (b : Ax) : coord (farPack w) b = farAxis (t (π b)) := by fin_cases b <;> rfl
  refine ⟨i,hi,l,hl,w,hm,?_,j,π,fun b => σ (π b),?_⟩
  · intro b
    rw [ew]
    exact List.mem_range.mp (ht (π b))
  · intro b p
    unfold decode
    rw [ep,(info _).1,digit_at]
    apply Fin.ext
    exact Nat.mod_eq_of_lt ((σ (π b) ∘ g (π b)) p).isLt

end Far


theorem far_complete_ids (f : FMap) (hf : Legal f) :
    ∃ i < farCount, ∃ j < farRows i, ∃ w ∈ farBatchIds i j,
      (∀ a, coord w a < 425) ∧ Equivalent f (decode (farPack w)) :=
  Far.as_ids Far.certify f hf

theorem far_complete (f : FMap) (hf : Legal f) :
    ∃ i < farCount, ∃ j < farRows i, ∃ w ∈ farBatch i j, Equivalent f (decode w) := by
  obtain ⟨i,hi,j,hj,w,hw,_,he⟩ := far_complete_ids f hf
  exact ⟨i,hi,j,hj,farPack w,List.mem_map.mpr ⟨w,hw,rfl⟩,he⟩

end KTen
