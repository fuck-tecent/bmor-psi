import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Bitwise

namespace Necklace

open Finset

abbrev I := range 24
abbrev J := range 12

structure RingData (n : ℕ) (f : ℕ → ℕ) : Prop where
  inj : Set.InjOn f (↑I : Set ℕ)
  prime : ∀ i ∈ I, Nat.Prime (f i)
  cover : I.image (fun i => f i + f ((i+1) % 24)) = I.image (fun i => n+2*i)

variable {n : ℕ} {f : ℕ → ℕ}

def val (f : ℕ → ℕ) (i : ℕ) := f (i % 24)
def edge (f : ℕ → ℕ) (i : ℕ) := val f i + val f (i+1)
def cost (n x : ℕ) := (x - (n+23)) + (n+23-x)
def pos (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i % 2 = 0 then val f i + 23 else n+46 - val f i

theorem RingData.labels (h : RingData n f) :
    I.image (edge f) = I.image (fun i => n+2*i) := by
  rw [← h.cover]
  apply image_congr
  intro i hi
  simp only [edge, val, Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem RingData.labelInj (h : RingData n f) : Set.InjOn (edge f) (↑I : Set ℕ) := by
  rw [← card_image_iff, h.labels, card_image_iff]
  intro i _ j _ e
  dsimp at e
  omega

theorem RingData.sumCost (h : RingData n f) :
    ∑ i ∈ I, cost n (edge f i) = 288 := by
  have hj : Set.InjOn (fun i => n+2*i) (↑I : Set ℕ) := by
    intro i _ j _ e
    dsimp at e
    omega
  rw [← sum_image h.labelInj, h.labels, sum_image hj]
  calc
    _ = ∑ i ∈ I, cost 0 (2*i) := by
      apply sum_congr rfl
      intro i _
      unfold cost
      omega
    _ = 288 := by rfl

theorem RingData.label (h : RingData n f) (i : ℕ) :
    ∃ j ∈ I, n+2*j = edge f i := by
  apply mem_image.mp
  rw [← h.labels]
  refine mem_image.mpr ⟨i % 24, mem_range.mpr (by omega), ?_⟩
  simp only [edge, val, Nat.mod_mod, Nat.mod_add_mod]

theorem RingData.pr (h : RingData n f) (i : ℕ) : (val f i).Prime :=
  h.prime _ (mem_range.mpr (Nat.mod_lt _ (by decide)))

theorem RingData.odd (h : RingData n f) (hn : Even n) (i : ℕ) :
    val f i % 2 = 1 := by
  obtain ⟨j, -, he⟩ := h.label i
  have hi : val f i ≠ val f (i+1) := by
    intro eq
    have e := h.inj (show i % 24 ∈ I from mem_range.mpr (by omega))
      (show (i+1) % 24 ∈ I from mem_range.mpr (by omega)) eq
    omega
  obtain ⟨m, hm⟩ := hn
  unfold edge at he
  have h1 := (h.pr i).eq_two_or_odd
  have h2 := (h.pr (i+1)).eq_two_or_odd
  omega

theorem RingData.step (h : RingData n f) (i : ℕ) :
    pos n f i ≤ pos n f (i+1) + cost n (edge f i) ∧
    pos n f (i+1) ≤ pos n f i + cost n (edge f i) := by
  obtain ⟨j, hj, he⟩ := h.label i
  replace hj := mem_range.mp hj
  unfold edge at he
  unfold pos cost edge
  split <;> split <;> omega

def cumul (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  ∑ j ∈ range i, cost n (edge f j)

theorem RingData.path (h : RingData n f) {i j : ℕ} (hij : i ≤ j) :
    pos n f i + cumul n f i ≤ pos n f j + cumul n f j ∧
    pos n f j + cumul n f i ≤ pos n f i + cumul n f j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have hs := h.step j
    have e : cumul n f (j+1) = cumul n f j + cost n (edge f j) :=
      sum_range_succ _ _
    omega

theorem RingData.diam (h : RingData n f) {i j : ℕ} (hi : i < 24) (hj : j < 24) :
    pos n f i ≤ pos n f j + 144 := by
  have pc : cumul n f 24 = 288 := h.sumCost
  have pz : cumul n f 0 = 0 := by simp [cumul]
  have pe : pos n f 24 = pos n f 0 := by rfl
  rcases le_total i j with e | e
  · have a := h.path e
    have b := h.path (Nat.zero_le i)
    have c := h.path hj.le
    omega
  · have a := h.path e
    have b := h.path (Nat.zero_le j)
    have c := h.path hi.le
    omega

theorem RingData.span (h : RingData n f) {i j : ℕ} (hi : i < 24) (hj : j < 24)
    (he : i % 2 = j % 2) : f i ≤ f j + 144 := by
  have a := h.diam hi hj
  have b := h.diam hj hi
  have bound (k : ℕ) (hk : k < 24) : f k ≤ n + 46 := by
    obtain ⟨l, hl, el⟩ := h.label k
    replace hl := mem_range.mp hl
    simp only [edge, val, Nat.mod_eq_of_lt hk] at el
    omega
  have ai := bound i hi
  have aj := bound j hj
  simp only [pos, val, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, he] at a b
  by_cases hz : j % 2 = 0 <;> simp only [hz, ite_false, ite_true] at a b <;> omega

end Necklace

namespace Necklace
abbrev N := 50000472
abbrev M := 25000258
def lo (x : ℕ) := 2*x+1
def hi (x : ℕ) := N+45-2*x

def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let r := pat d k; r ||| (r <<< (d <<< k))

theorem pat_sound (d k i : ℕ) (h : (pat d k).testBit i = true) : d ∣ i := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => exact dvd_zero d
    | succ i =>
      have e : 1 < 2 ^ (i+1) := Nat.one_lt_two_pow (by omega)
      rw [pat, Nat.testBit_eq_false_of_lt e] at h
      contradiction
  | succ k ih =>
    simp only [pat, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hl,h⟩
    · exact ih i h
    · exact (Nat.dvd_sub_iff_left hl (by rw [Nat.shiftLeft_eq]; exact dvd_mul_right _ _)).mp
        (ih _ h)

def shift (x d : ℕ) :=
  let t := (d/2 + d - x % d) % d
  if x+t ≤ d/2 then t+d else t

def bad (x : ℕ) (rev : Bool) (d k : ℕ) :=
  if rev then
    let j := (M-x-d/2) % d
    if 2 ≤ d ∧ hi (x+j) % d = 0 then pat d k <<< j else 0
  else
    let j := shift x d
    if 2 ≤ d ∧ d < lo (x+j) ∧ lo (x+j) % d = 0 then pat d k <<< j else 0

def ok (x i : ℕ) (rev : Bool) :=
  if rev then (hi (x+i)).Prime else (lo (x+i)).Prime
 

theorem bad_sound {x i d k : ℕ} {rev : Bool} (h : ok x i rev) (hd : d < hi (x+i)) :
    (bad x rev d k).testBit i = false := by
  by_contra! ne
  have ht : (bad x rev d k).testBit i = true := by simpa using ne
  cases rev <;> simp only [ok, bad, Bool.false_eq_true, ite_false, ite_true] at h ht
  · split at ht
    · rename_i z
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨hl,hb⟩ := ht
      have hm := dvd_mul_of_dvd_right (pat_sound _ _ _ hb) 2
      have ha := Nat.dvd_add (Nat.dvd_of_mod_eq_zero z.2.2) hm
      unfold lo at *
      exact Nat.not_prime_of_dvd_of_lt (by convert ha using 1; omega : d ∣ 2*(x+i)+1)
        z.1 (by omega) h
    · simp at ht
  · split at ht
    · rename_i z
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨hl,hb⟩ := ht
      have hm := dvd_mul_of_dvd_right (pat_sound _ _ _ hb) 2
      have ha := Nat.dvd_of_mod_eq_zero z.2
      apply Nat.not_prime_of_dvd_of_lt _ z.1 hd h
      rw [Nat.dvd_add_iff_left hm]
      unfold hi at *
      convert ha using 1; omega
    · simp at ht

def rows (x : ℕ) (rev : Bool) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d,k)::ds =>
    let tail := rows x rev ds
    if d < 10000 then tail ||| bad x rev d k else tail

theorem rows_sound {x i : ℕ} {rev : Bool} (h : ok x i rev) (hi' : 10000 ≤ hi (x+i))
    (ds : List (ℕ × ℕ)) : (rows x rev ds).testBit i = false := by
  induction ds with
  | nil => simp [rows]
  | cons dk ds ih =>
    obtain ⟨d,k⟩ := dk
    rw [rows]
    split
    · rw [Nat.testBit_or, ih, bad_sound h (by omega)]
      rfl
    · exact ih

def merge (x : ℕ) (rev : Bool) : List (List (ℕ × ℕ)) → ℕ
  | [] => 0
  | ds::ss => rows x rev ds ||| merge x rev ss

theorem merge_sound {x i : ℕ} {rev : Bool} (h : ok x i rev) (hi' : 10000 ≤ hi (x+i))
    (ss : List (List (ℕ × ℕ))) : (merge x rev ss).testBit i = false := by
  induction ss with
  | nil => simp [merge]
  | cons ds ss ih => rw [merge, Nat.testBit_or, ih, rows_sound h hi']; rfl

def low (w : ℕ) := (1 <<< w) - 1

theorem low_bit (w i : ℕ) : (low w).testBit i = decide (i < w) := by
  simp [low, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

def mask (w x : ℕ) (rev : Bool) (ss : List (List (ℕ × ℕ))) :=
  let m := low w
  m ^^^ (merge x rev ss &&& m)

theorem mask_sound {x i w : ℕ} {rev : Bool} (h : ok x i rev) (hi' : 10000 ≤ hi (x+i))
    (hw : i < w) (ss : List (List (ℕ × ℕ))) : (mask w x rev ss).testBit i = true := by
  simp [mask, Nat.testBit_xor, Nat.testBit_and, low_bit, hw, merge_sound h hi']

def spread : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => let m := spread k x; m ||| (m >>> (1 <<< k))

theorem spread_sound {x i j k : ℕ} (hj : j < 2^k) (h : x.testBit (i+j) = true) :
    (spread k x).testBit i = true := by
  induction k generalizing i j with
  | zero =>
    simp only [Nat.pow_zero] at hj
    have e : j = 0 := by omega
    simpa [spread, e] using h
  | succ k ih =>
    rw [spread, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
    by_cases e : j < 2^k
    · exact Or.inl (ih e h)
    · right
      rw [Nat.pow_succ] at hj
      rw [Nat.shiftLeft_eq, one_mul]
      apply ih (show j-2^k < 2^k by omega)
      convert h using 2; omega

def near (m : ℕ) := let z := spread 6 m; z ||| (z >>> 9)

theorem near_sound {m i j : ℕ} (hj : j ≤ 72) (h : m.testBit (i+j) = true) :
    (near m).testBit i = true := by
  rw [near, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
  by_cases e : j < 64
  · exact Or.inl (spread_sound (k := 6) e h)
  · right
    apply spread_sound (show j-9 < 2^6 by omega)
    convert h using 2; omega

def pool (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => pool a b k &&& near (a &&& (b >>> k))

theorem pool_sound {a b i : ℕ} (ha : a.testBit i = true) (k : ℕ)
    (h : ∀ d < k, ∃ j ≤ 72, a.testBit (i+j) = true ∧ b.testBit (d+(i+j)) = true) :
    (pool a b k).testBit i = true := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    obtain ⟨j,hj,u,v⟩ := h k (by omega)
    rw [pool, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨ih (fun d hd => h d (by omega)), near_sound hj ?_⟩
    rw [Nat.testBit_and, Nat.testBit_shiftRight, u, v]
    rfl

end Necklace
namespace Necklace
open Finset

def A (z : ℕ) := z % 100
def D (z : ℕ) := z / 100
def B (z : ℕ) := A z + D z

def Family (E : ℕ → Prop) (a b : ℕ) : Prop :=
  (∀ z, E z → A z ≤ 72 ∧ D z < 24 ∧ a.testBit (A z) = true ∧ b.testBit (B z) = true) ∧
  (∀ d < 24, ∃ z, E z ∧ D z = d) ∧
  (∀ z w, E z → E w → D z = D w → z = w) ∧
  (∃ z, E z ∧ A z = 0) ∧
  (∀ g ∈ [A,B], ∀ z, E z → ∃ w, E w ∧ w ≠ z ∧ g w = g z ∧
    ∀ v, E v → g v = g z → v = z ∨ v = w) ∧
  (∀ z w, E z → E w → B z ≤ B w + 72) ∧
  (∀ P : ℕ → Prop, (∀ z w, E z → E w → (A z = A w ∨ B z = B w) → (P z ↔ P w)) →
    ∀ z w, E z → E w → (P z ↔ P w))

def At (a b i : ℕ) : Prop :=
  ∃ E, Family E (a >>> i) (b >>> i)

def left (r i : ℕ) := if i % 2 = r % 2 then i else (i+1) % 24
def right (r i : ℕ) := if i % 2 = r % 2 then (i+1) % 24 else i

theorem ends (r i : ℕ) (hi : i < 24) :
    left r i < 24 ∧ right r i < 24 ∧ left r i % 2 = r % 2 ∧
    right r i % 2 = 1 - r % 2 := by
  unfold left right
  split <;> omega

theorem mates (r : ℕ) (g : ℕ → ℕ) (hg : g = left r ∨ g = right r)
    (i : ℕ) (hi : i < 24) : ∃ j < 24, j ≠ i ∧ g j = g i ∧
      ∀ k < 24, g k = g i → k = i ∨ k = j := by
  suffices h : ∀ s : ℕ, s < 2 → (∀ k < 24, g k = if k % 2 = s then k else (k+1) % 24) →
      ∃ j < 24, j ≠ i ∧ g j = g i ∧ ∀ k < 24, g k = g i → k = i ∨ k = j by
    rcases hg with rfl | rfl
    · exact h (r % 2) (by omega) fun _ _ => rfl
    · apply h (1-r % 2) (by omega)
      intro k _
      unfold right
      split <;> split <;> omega
  intro s se hs
  by_cases e : i % 2 = s
  · refine ⟨(i+23) % 24, by omega, by omega, ?_, ?_⟩
    · rw [hs _ (by omega), hs _ hi, ite_eq_left e, ite_eq_right (by omega)]
      omega
    · intro k hk
      rw [hs _ hk, hs _ hi, ite_eq_left e]
      split <;> omega
  · refine ⟨(i+1) % 24, by omega, by omega, ?_, ?_⟩
    · rw [hs _ (by omega), hs _ hi, ite_eq_right e, ite_eq_left (by omega)]
    · intro k hk
      rw [hs _ hk, hs _ hi, ite_eq_right e]
      split <;> omega

variable {f : ℕ → ℕ}

theorem minimum (h : RingData N f) :
    ∃ r < 24, f r ≤ 25000259 ∧ ∀ i < 24, f r ≤ f i := by
  have ne : (I.image f).Nonempty := ⟨f 0, mem_image.mpr ⟨0, mem_range.mpr (by decide), rfl⟩⟩
  obtain ⟨r,hr,er⟩ := mem_image.mp (min'_mem _ ne)
  have hm (i : ℕ) (hi : i < 24) : f r ≤ f i := by
    rw [er]
    exact min'_le _ _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  obtain ⟨j,hj,he⟩ := h.label 0
  replace hj := mem_range.mp hj
  change N+2*j = f 0 + f 1 at he
  have a := hm 0 (by decide)
  have b := hm 1 (by decide)
  unfold N at he
  exact ⟨r,mem_range.mp hr,by omega,hm⟩

def enc (f : ℕ → ℕ) (r i : ℕ) :=
  let l := f (left r i)
  let u := f (right r i)
  (l-f r)/2 + 100*((N+46-(l+u))/2)

theorem endpoints (h : RingData N f) {r : ℕ} (hr : r < 24)
    (hm : ∀ i < 24, f r ≤ f i) (i : ℕ) (hi : i < 24) :
    A (enc f r i) ≤ 72 ∧ D (enc f r i) < 24 ∧
    lo (f r/2 + A (enc f r i)) = f (left r i) ∧
    Necklace.hi (f r/2 + B (enc f r i)) = f (right r i) ∧
    edge f i + 2 * D (enc f r i) = N + 46 := by
  have hn : Even N := ⟨25000236,rfl⟩
  obtain ⟨hl,hu,el,_⟩ := ends r i hi
  have o1 := h.odd hn (left r i)
  have o2 := h.odd hn r
  simp only [val, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at o1 o2
  have u := hm _ hl
  have v := h.span hl hr el
  have e : edge f i = f (left r i) + f (right r i) := by
    simp only [edge, val, Nat.mod_eq_of_lt hi, left, right]
    split <;> omega
  obtain ⟨j,hj,ej⟩ := h.label i
  replace hj := mem_range.mp hj
  simp only [enc, lo, Necklace.hi, B, A, D, N] at *
  omega

theorem reduce (h : RingData N f) (w x i r : ℕ) (hr : r < 24)
    (hm : ∀ j < 24, f r ≤ f j) (he : x + i = f r/2) (hw : i < w)
    (hx : f r ≤ 25000259) (ss : List (List (ℕ × ℕ))) :
    let a := mask (w+96) x false ss
    let b := mask (w+96) x true ss
    At a b i ∧ (pool a b 24).testBit i = true := by
  intro a b
  let z := enc f r
  let E := fun v => ∃ j < 24, z j = v
  have hp (j : ℕ) (hj : j < 24) := endpoints h hr hm j hj
  have hz {j k : ℕ} (hj : j < 24) (hk : k < 24) (e : D (z j) = D (z k)) :
      j = k := by
    have y := (hp j hj).2.2.2.2
    have y' := (hp k hk).2.2.2.2
    apply h.labelInj (mem_range.mpr hj) (mem_range.mpr hk)
    unfold z at e
    omega
  have bound (v : ℕ) (hv : E v) :
      A v ≤ 72 ∧ D v < 24 ∧ (a >>> i).testBit (A v) = true ∧
        (b >>> i).testBit (B v) = true := by
    obtain ⟨j,hj,rfl⟩ := hv
    obtain ⟨h1,h2,h3,h4,_⟩ := hp j hj
    obtain ⟨hl,hu,_⟩ := ends r j hj
    refine ⟨h1,h2,?_,?_⟩
    · rw [Nat.testBit_shiftRight]
      apply mask_sound _ _ _ ss
      · change (lo (x + (i + A (enc f r j)))).Prime
        rw [← Nat.add_assoc, he, h3]
        exact h.prime _ (mem_range.mpr hl)
      · unfold hi N z; omega
      · unfold z; omega
    · rw [Nat.testBit_shiftRight]
      apply mask_sound _ _ _ ss
      · change (hi (x + (i + B (enc f r j)))).Prime
        rw [← Nat.add_assoc, he, h4]
        exact h.prime _ (mem_range.mpr hu)
      · unfold hi N z B; omega
      · unfold z B; omega
  have allD (d : ℕ) (hd : d < 24) : ∃ v, E v ∧ D v = d := by
    have ht : N+2*(23-d) ∈ I.image (fun j => N+2*j) :=
      mem_image.mpr ⟨23-d,mem_range.mpr (by omega),rfl⟩
    rw [← h.labels] at ht
    obtain ⟨j,hj,ej⟩ := mem_image.mp ht
    replace hj := mem_range.mp hj
    refine ⟨z j, ⟨j,hj,rfl⟩, ?_⟩
    have := (hp j hj).2.2.2.2
    unfold z
    omega
  have anch : ∃ v, E v ∧ A v = 0 := by
    refine ⟨z r, ⟨r,hr,rfl⟩, ?_⟩
    have e := (hp r hr).2.2.1
    simp only [left, ite_true, lo] at e
    unfold z; omega
  have eqL (j k : ℕ) (hj : j < 24) (hk : k < 24) :
      A (z j) = A (z k) ↔ left r j = left r k := by
    have y := (hp j hj).2.2.1
    have y' := (hp k hk).2.2.1
    unfold z
    constructor
    · intro e
      exact h.inj (mem_range.mpr (ends r j hj).1) (mem_range.mpr (ends r k hk).1)
        (y.symm.trans (by rw [e, y']))
    · intro e
      rw [e] at y
      unfold lo at *
      omega
  have spanR (j k : ℕ) (hj : j < 24) (hk : k < 24) :
      B (z j) ≤ B (z k) + 72 ∧ (B (z j) = B (z k) ↔ right r j = right r k) := by
    obtain ⟨l,m,_,ej⟩ := ends r j hj
    obtain ⟨l',m',_,ek⟩ := ends r k hk
    obtain ⟨h1,h2,_,y,_⟩ := hp j hj
    obtain ⟨h3,h4,_,y',_⟩ := hp k hk
    have g := h.span m' m (ek.trans ej.symm)
    have t : f (right r j) = f (right r k) → right r j = right r k :=
      h.inj (mem_range.mpr m) (mem_range.mpr m')
    unfold hi N B at y y'
    unfold z B
    refine ⟨by omega,fun e => t (by omega),?_⟩
    intro e
    rw [e] at y
    omega
  constructor
  · refine ⟨E, bound, allD, ?_, anch, ?_, ?_, ?_⟩
    · rintro _ _ ⟨j,hj,rfl⟩ ⟨k,hk,rfl⟩ e
      rw [hz hj hk e]
    · intro g hg
      have pair : ∃ t, (t = left r ∨ t = right r) ∧
          ∀ j k, j < 24 → k < 24 → (g (z j) = g (z k) ↔ t j = t k) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨left r,Or.inl rfl,eqL⟩
        · exact ⟨right r,Or.inr rfl,fun j k hj hk => (spanR j k hj hk).2⟩
      obtain ⟨t,ht,et⟩ := pair
      rintro _ ⟨j,hj,rfl⟩
      obtain ⟨k,hk,ne,e,rest⟩ := mates r t ht j hj
      refine ⟨z k, ⟨k,hk,rfl⟩, fun u => ne (hz hk hj (congrArg D u)),
        (et k j hk hj).mpr e, ?_⟩
      rintro _ ⟨l,hl,rfl⟩ el
      rcases rest l hl ((et l j hl hj).mp el) with rfl | rfl <;> simp
    · rintro _ _ ⟨j,hj,rfl⟩ ⟨k,hk,rfl⟩
      exact (spanR j k hj hk).1
    · intro P hP
      have same (j : ℕ) (hj : j < 24) : P (z 0) ↔ P (z j) := by
        induction j with
        | zero => rfl
        | succ j ih =>
          have lj : j < 24 := by omega
          refine (ih lj).trans (hP _ _ ⟨j,lj,rfl⟩ ⟨j+1,hj,rfl⟩ ?_)
          rw [eqL _ _ lj hj, (spanR _ _ lj hj).2]
          unfold left right
          split <;> split <;> omega
      rintro _ _ ⟨j,hj,rfl⟩ ⟨k,hk,rfl⟩
      exact (same j hj).symm.trans (same k hk)
  · apply pool_sound
    · obtain ⟨v,hv,ev⟩ := anch
      have e := (bound v hv).2.2.1
      rwa [ev, Nat.testBit_shiftRight, Nat.add_zero] at e
    · intro d hd
      obtain ⟨v,hv,ev⟩ := allD d hd
      obtain ⟨u,_,s,t⟩ := bound v hv
      rw [Nat.testBit_shiftRight] at s t
      unfold B at t
      exact ⟨A v, u, s, by rwa [show d+(i+A v) = i+(A v+D v) by omega]⟩

end Necklace
namespace Necklace
def bit (j : ℕ) : ℕ := 1 <<< j
def twice (k x : ℕ) : ℕ := x ||| (x <<< k)
def reps (k x : ℕ) : ℕ :=
  let t := x ||| (x <<< k) ||| (x <<< (2*k))
  twice (12*k) (twice (6*k) (twice (3*k) t))
def grid (a b : ℕ) := reps 100 (a &&& low 73) &&& reps 99 (b &&& low 96)
def colA (a : ℕ) := reps 100 1 <<< a
def colB (b : ℕ) := reps 99 1 <<< b
def row (d : ℕ) := low 73 <<< (100*d)
def trim (x y : ℕ) := x ^^^ (x &&& y)
def shrink (s r z : ℕ) :=
  let a := colA (A z)
  let b := colB (B z)
  let rem := trim r (row (D z) |||
    (if s &&& a = 0 then 0 else a) ||| (if s &&& b = 0 then 0 else b))
  rem &&& reps 99 ((low (B z+73) &&& low 96) ^^^ low (B z-72))
def dropBit (x : ℕ) := x &&& (x-1)
def tbl : ℕ := 0x4c24c391c4c40a391d8204c53f20a44e991e3418214fd4c65b53f355e0a52f64ea61391f60834284c8221ca4fe7464c79435b64013f45a555f79b0a65d62f732b4eb95761401b9201fa60908b34337084d0ca8230341cb7a14ff3b47477504c88a69442145b70e940205d3f58635a60de56084779c69a0a73225d73342f819632c6244ec6ee95869f61521c01c13f9213161fb41960a3a608c92834485b3717ce84e2b10cb07b8241d20351f41cc2717a29135005103b50ac7481e97513c14c97858a72a79458bc21542d5b82990ea00040347505e3683f672f8646545a782e0df7b45614e584832779d0da69b7ca0a800032348a5d852433557c2f91c019748e32d6606250004ed2776ef70e95993b6a080e61618621d5dc01d22614079592257631737c1fc8c941a26060b66e3a752808d1b792954334558585c6673724b77cf89084f1202b23390cc43407c49f8255381d34d80365b01f531d1cd72a2725807a31709148fb5017a851177c3b675f0ad3dd74978e1ea2fd75263a3c25f04ca3567869038a80fa2a80109468d58bd1c42160d442e5935b917529a62f0eb8f30006764046e547619b05f5993699343f76a87307708656db6553825a887382f4920e06897b58005629194e655b8493fe32808879e2110db33169c4167cb1f10a92a400065132448748b70b5d93795256643364d557d7792fa9001c162c19876d48f55832e64e6616296265bf0006cb4ee2582785c26f03e970f20295a5fa93c0006a144480f5e76175061876ce21e2c75dd64301e0492274f114181b79605892342857725b31800b37d7061fd7018ca27b41b13126139260c7ad66f5c53a88875295cc08e15a1b86f392a17b54489934644b5863ec85d2936688cf3736fb4b87127d07c28913d38505161212052b36af33a46e0cd12a43595d07d2cf4a030482687f5395fd1d428a4d92800374be5b193f1f68a231e3121ce78172b0002735725815347a43521716a49152a08fc2545024247a944751287b77d4203b78e47608120ae2bd3de00074a3bb78f5ea1eb0522fe23775390b63b61a3c32e95f123d4cb8e83575097870429041368a97180fb18a2a943c0118399477648d66d18be4551c53af2171e40d522142f6355944115ba8161762ca29b2e46302660ec0748f45e00000c16771aa4050b26e664647773719c6800604ad59a02136a26b9357593f82c16a904c7316927713978667d66dc22a6567e238339f5a93e28744f48306ba4931120e147f68a1447b60f18018b256300091a81e4e74fb55c61184a7443ff7993290190890c879f74e21205b0dc69833262269d13d4179267cc0791f29110aa3bf2a542b0003666527b23257c848857a48c00070c80c5da79337a25e52654166588e33749d4d631b57e8f977a3db2fb5ee90100e1c259162d67419993276e3804907fe55908632f1ef64f70966277762a5566276c95c02000005e56cc6414ef0562597042793905c35ca6f18973ea8cd7103d120346c95b3025fb27e93d3100005326a225244541e8100005e823561823b5071341888376cf3ad21f40f2c82645de1a864467e01f75704a39522839d4f21101428b081c60f7970c605962092490f4297b057880a25c88c3193d900c67237e0847075541fe63f7025c88cb46a27c53041c2331323ab26267c39310e60d61e7ae88a6705525c652e3a910c88852c52a0695cd06b08f3c715b5cf1b986c6f406d92b10517c0915451af89a3c93472ed44c15d58714c3ed5d185e8562941bb6697258d086e3745f56fc6f64b98df71306f7d173f7c392d89240a3d410785124151717e1226c12060932b42466b054733b84146f1b10ce4cf12b89c4367dc95e3cb07e71f2d03494a10b73052ef8278ec88044e53a4635fe15f1d551c28b5894da2d628114e03835b4bf3ef5b26059405d31f70318a386031f6eb3138581cf50d78229672c4e20001bd27418357366b58211d5357277a578b3538d21726e26a587091620e2a13768fd64b2555f75030464256fe7aa1574486f851312787c4bb77e34f4218e13b89088e57157611e18130710af4aa2be7d33df47c00074174b13a3bc7c579049a5eb92f1ec6c60538942ff24f23840c7548ad90c3d663c23061b1093c41022ea8535f273c23e2434cc71c8e951935802e50a18078820b0431249054a71376c38aa0ff7192080fc16618b0952aa16943d2b60121a183a24894818e7656b28d77f26d25498bf09845633d1c69533b08432182ad1e54710d665c2221b343016c6360d05956854124d15bb44081712d1777be2cb89e29c2b92e54386310bd2677de0ed0150750008f57fa5e13cd0001a40c20806780651ab72140683d0b32d26e711964734b47824b7384a319d94f6810b906194b4ae30759b7e80222f136b19126c8299364b275a8ee3f97682c28826aa56d04d4507326b569353c77230b3984658678da7d76006dd1dc22b1616577f57e31d738459f3a051e5aa6d53e328d8752de4f558b83154c6bb4dc4947ec1132d80e28c248028368b3891451507b709b0f203a8020268b335d5644590004c191b0a281f3f14e83404fc5b455d2f561260784b1c97459424005a479a5d532a95601a1f908a36f0c90337a03b374f8a52130e805c8620dd8466993213331956236ed69e21b13e3154183a592785a7cd2b007a1d11f327091250f0ab1e83c07842a68bb42c29800047436772e65382d7b34e43260d97c900048952357b1bf48d65f00027670d93a80d1855db22579457537b8c825f66d5271b65425846664b688f11f33843349e5374d75af31c72957f16f8fa7a777b75e3dc78d2fc6395ef3559020f900f8d41c30d359217462e8f26756e419a5989336a776f6da3818724916887ff91855a3fd0872103304151f02a365048670a3786634d47788ff62b76c55764d6285be6ca2575c13e82015f90004435e65056cd2c66420484f081a05742725a00a70570027a1303917ac5c48865cb1596f217a89844a3eb2928ce6fa7117c13d25152046ae46d12995c2ce30387e5fc28927f4bd93e8a13117800005715333516a329f25342344687a41f8e38112bc0003ba5e905123690a6192e823c8e750804113571718943b8387636d04543ae1e32206344108152c92e32650735df0c01a90b164573667f4ac02026a7582c004b6913967d52297e139e3e14f36b911147e1430f08b100081d4fa6107437980180c774d05a69762113c9250789103be42a3657b17c757900080b79225d54088d49c31a8f83da5ed00d59067393137f7fd0851ee7087765556c81ff5e464005570338f5c98968cc3d046b30127d30f53125141d00023423a1338363ac40e2631a767d75639439c10f8af60e0c561f90e7af80988b3d867108355363e5c746952f2323aa67b10d61d88955152d10b52b06806a3c65ce86b06c1040901ae3c82ec15c14b5d08551ba72486d5f46f58de06e73e92c40910624017d6c00922455468401b04ce89b7db3ca71e3480b62ee8eb44d46215e51b5882d514d35a3ee6045d203085f6ea85750c2954e11bc18266a11c72678a8d16e186f20d37564a5f60456fd1566f71264ba34e8e09077141e00704a97d247b7401397c449992e6c589324e40b8ac3d522f10810185273b24271b51802d17f20a1234a66c20fe2071650941682b51a024718d6b17f154809733c9528422ac47065b1b216b0cf6844d043f12c7bd89d2b84370bc7dd01495f7f93cc1a307f06472083c2d111834a24a4a294e0b894a3067e72f01908284b18ed76788156c44f6b453b30a4648d95ff1db1607f41d659e51d6d428c2dd58a54b4db7eb2d78c128238814f09a03902535c4584c00a13f033f5b32f46061c89415a35d49551f836e0323b28a40e78618453201946ec21a3143a48592af1d026f50e1e77838ba29747372d82c4e30d80005221be65e2759391842245748c766c1b55834b511e4325365ae72816e7a675d78c6383540f88d30d21738f16e35976a66d98716879173fc20f4142a24853774d38fe76b64c5bd2563e75f84425042c50478194260096ff12f7ab8851581794492916f97c05146ad1282cd87d2884bc8a077f57035029e4228798e22bb3b90509092e78e604071643a7624531e26338142e20720bf0b07354ab2692bf6907d47e03e06b847d0ef0004f974201774c69613b0773bd3647c600079153f49b8f75ec58f9307fc1ed7756c75e305438e8953cf30030e25000023983540d1a675539b8ae0c490d8083d708263d46823167a61c55010a0673c586a1031ad2eb14a8547235f38dd73d40823f6bf24483f4cd7da71d0b58ea46151a2d435960302f6e950b4e018111b7896e020c64904415512534d9061df4a847a1384986c424d8ab22e10073a71a02c2094a50fd16416719f18c7f00969512ab65a16a68343e7bc2b70bb0137f81a206383b11724994d9497e618f4b076656b6b33098d81da7f359d6d32dc54a7ea8c03870990244570a033e2f31c75a295436d3b10e68441932193a32ae26e1e68b947282b0d752165d9382238c61b44b44315ad16d75c6370f70d18f05966d86863fb4134844d276a5bc3e64412c481800812e8841782907bf6ac2cc28789f56f29d8782ba04f2e603f4394526322e10be73426868f7df6b70ee4f801669507636300053e8f658e7fb7745e238d3ce30d0008341a539a0c380708146767954f0668691ac1497228dc4076be83e7d90b44602d36026e84df11a6df64815434c1de47949724c22d73902b4a416319e7ef9506596827bb0ba7f706211694c7e54af56a3081d959c2db7e938602309f2f25a136c0e51923a226d8b882a5209378c54b35ac75b0f68ef6d73fa4837693e52c300788328f6ab28656e87704e03e4512e073368e6b64f769436253d58d77338c30c83339980646654e8681488db6bd7d845f6014de6de1531dd49622c02a1627ee6587ba7f61157e45691d82da38509e5a00e43a18b751f8c45ab0f56d64823e400628e28587603d2df68d4f636158c38b83280554d1476bc45e4dd1524950297ed7b91145682d909d0e38b68c30f448100528403c68c36038a80414645d1510287b856709c8b50f300403b35f80345c0275668b400335e45b56500245a001000000
def idx (x : ℕ) := (tbl >>> (12*((x - dropBit x) % 2437))) &&& 4095
def dots := reps 100 1
def flags := dots <<< 85
def hasRows (x : ℕ) := ((x ||| flags)-dots) &&& flags
def dropRows (x : ℕ) := ((x ||| flags)-dots) &&& x

def selectV (r : ℕ) (best : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => best
  | k+1, m =>
    if m = 0 then best else
    let i := (idx m)
    let col := if i < 100 then colA i else colB (i-100)
    let cand := r &&& col
    if dropBit cand = 0 then 24+i else selectV r best k (m ^^^ bit i)

def pick (s r m : ℕ) :=
  let r0 := hasRows r
  let empty := (hasRows s ||| r0) ^^^ flags
  if empty ≠ 0 then (idx empty) / 100 else
  let r1 := dropRows r
  let origin := r &&& colA 0
  if s &&& colA 0 = 0 ∧ dropBit (dropBit origin) = 0 then 24 else
  let single := r0 ^^^ hasRows r1
  if single ≠ 0 then (idx single) / 100 else
  let r2 := dropRows r1
  let few := r0 ^^^ hasRows r2
  let best := if few = 0 then (idx r0) / 100 else (idx few) / 100
  let alt := if s &&& colA 0 = 0 then 24 else best
  selectV r alt 24 m

def domainMask (g : ℕ) :=
  if g < 24 then row g else if g < 124 then colA (g-24) else colB (g-124)

def required (s g : ℕ) : Bool :=
  let t := s &&& domainMask g
  if g < 24 then t == 0 else (g == 24 && t == 0) || (g < 220 && t == bit (idx t))

def incident (z : ℕ) := colA (A z) ||| colB (B z)
def reach (s : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, seen, _ => seen
  | k+1, seen, todo =>
    if todo = 0 then seen else
    let z := (idx todo)
    let t := seen ||| bit z
    reach s k t (trim (todo ||| (s &&& incident z)) t)

def crossEdge (s p z : ℕ) : Bool :=
  s &&& incident z != 0 && trim (s &&& incident z) p != 0

def covers (s : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (s &&& row k != 0) && covers s k


def branch (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, t => t != 0
  | k+1, t =>
    if t = 0 then false else
    let z := (idx t)
    test z || branch test k (t ^^^ bit z)

def orphan (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, t =>
    if t = 0 then false else
    let z := idx t
    (s &&& bit z != 0 && ((s &&& colA (A z) == bit z) || (s &&& colB (B z) == bit z))) ||
      orphan s k (t ^^^ bit z)

def endTest (s : ℕ) : Bool :=
  if !covers s 24 then true else
  if s &&& colA 0 = 0 then false else
  let p := s &&& reach s 24 0 (bit (idx s))
  if p ≠ 0 ∧ p ≠ s then branch (crossEdge s p) 24 p else
    !(orphan s 24 s)

def sat : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, s, _, _ => endTest s
  | k+1, s, r, m =>
    let g := pick s r m
    if required s g then
      branch (fun z => sat k (s ||| bit z) (shrink s r z) (m ^^^ (bit (A z) ||| bit (100+B z))))
        24 (r &&& domainMask g)
    else true

def search (a b : ℕ) := sat 24 0 (grid a b) 0
end Necklace
namespace Necklace

theorem bit_spec (i j : ℕ) : (bit i).testBit j = true ↔ i = j := by
  simp [bit, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem trim_spec (x y j : ℕ) : (trim x y).testBit j = true ↔
    x.testBit j = true ∧ y.testBit j ≠ true := by
  rw [trim,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit j <;> cases y.testBit j <;> decide

theorem nz {x j : ℕ} (h : x.testBit j = true) : x ≠ 0 := by
  intro e
  simp [e] at h

theorem someBit {x : ℕ} (h : x ≠ 0) : ∃ j, x.testBit j = true :=
  ⟨_,Nat.testBit_log2 h⟩

def Has (x k l z : ℕ) := ∀ j, z.testBit j = true ↔ ∃ t < l, ∃ i,
    x.testBit i = true ∧ j = k*t+i

theorem has_or {x k l m z y : ℕ} (h : Has x k l z) (h' : Has x k m y) :
    Has x k (l+m) (z ||| (y <<< (l*k))) := by
  intro j
  rw [Nat.testBit_or, Bool.or_eq_true, h, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, h']
  constructor
  · rintro (⟨t,ht,i,hi,e⟩|⟨hl, t,ht,i,hi,e⟩)
    · exact ⟨t,by omega,i,hi,e⟩
    · refine ⟨l+t,by omega,i,hi,?_⟩
      rw [Nat.mul_add, Nat.mul_comm k l]
      omega
  · rintro ⟨t,ht,i,hi,e⟩
    by_cases htl : t < l
    · exact Or.inl ⟨t,htl,i,hi,e⟩
    · have a : k*t = l*k + k*(t-l) := by
        rw [Nat.mul_comm l k, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
      exact Or.inr ⟨by omega,t-l,by omega,i,hi,by omega⟩

theorem reps_spec (k x : ℕ) : Has x k 24 (reps k x) := by
  have h : Has x k 1 x := by
    intro j
    simp
  have h2 := has_or h h
  rw [one_mul] at h2
  have h3 := has_or h2 h
  have h6 := has_or h3 h3
  have h12 := has_or h6 h6
  exact has_or h12 h12

theorem rep_one (k v z : ℕ) :
    ((reps k 1 <<< v).testBit z = true) ↔ ∃ t < 24, z = k*t+v := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, reps_spec k 1]
  constructor
  · rintro ⟨h,t,ht,i,hi,e⟩
    have a := (bit_spec 0 i).mp hi
    exact ⟨t,ht,by omega⟩
  · rintro ⟨t,ht,e⟩
    exact ⟨by omega,t,ht,0,rfl,by omega⟩

variable {a b z w s r : ℕ} {E : ℕ → Prop}

theorem colA_spec (h : D z < 24) (i : ℕ) (hi : i < 100) :
    (colA i).testBit z = true ↔ A z = i := by
  rw [colA,rep_one]
  unfold A D at *
  exact ⟨by rintro ⟨t,ht,e⟩; omega,fun e => ⟨z/100,h,by omega⟩⟩

theorem colB_spec (h : D z < 24) (h' : A z ≤ 72) (i : ℕ) (hi : i < 96) :
    (colB i).testBit z = true ↔ B z = i := by
  rw [colB,rep_one]
  unfold B A D at *
  exact ⟨by rintro ⟨t,ht,e⟩; omega,fun e => ⟨z/100,h,by omega⟩⟩

theorem row_spec (h : A z ≤ 72) (d : ℕ) : (row d).testBit z = true ↔ D z = d := by
  rw [row,Nat.testBit_shiftLeft,low_bit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  unfold A D at *
  omega

theorem grid_hit (h : Family E a b) (e : E z) : (grid a b).testBit z = true := by
  obtain ⟨ha,hd,h1,h2⟩ := h.1 _ e
  rw [grid,Nat.testBit_and,Bool.and_eq_true,reps_spec,reps_spec]
  constructor
  · refine ⟨D z,hd,A z,?_,?_⟩
    · rw [Nat.testBit_and,h1,low_bit,decide_eq_true (by omega)]; rfl
    · unfold A D; omega
  · refine ⟨D z,hd,B z,?_,?_⟩
    · rw [Nat.testBit_and,h2,low_bit,decide_eq_true (by unfold B; omega)]; rfl
    · unfold B A D; omega

theorem branch_true {test : ℕ → Bool} {j t : ℕ} (k : ℕ)
    (ht : t.testBit j = true) (hj : test j = true) : branch test k t = true := by
  induction k generalizing t with
  | zero => simp [branch,nz ht]
  | succ k ih =>
    rw [branch,ite_eq_right (nz ht),Bool.or_eq_true]
    by_cases e : idx t = j
    · exact Or.inl (e.symm ▸ hj)
    · right
      apply ih
      have hb := (bit_spec (idx t) j).not.mpr e
      simp [Nat.testBit_xor, ht, Bool.eq_false_iff.mpr hb]

structure State (E : ℕ → Prop) (s r : ℕ) : Prop where
  sub : ∀ v, s.testBit v = true → E v
  full : ∀ v, E v → s.testBit v = true ∨ r.testBit v = true

theorem baseA (h : Family E a b) (e : E z) (v : ℕ) (hv : v < 100) :
    (colA v).testBit z = true ↔ A z = v := colA_spec (h.1 _ e).2.1 v hv

theorem baseB (h : Family E a b) (e : E z) (v : ℕ) (hv : v < 96) :
    (colB v).testBit z = true ↔ B z = v :=
  colB_spec (h.1 _ e).2.1 (h.1 _ e).1 v hv

theorem boundB (h : Family E a b) (e : E z) : B z < 96 := by
  obtain ⟨x,y,_⟩ := h.1 _ e
  unfold B; omega

theorem room (h : Family E a b) (st : State E s r)
    (ez : E z) (ew : E w) (sz : s.testBit z ≠ true) (sw : s.testBit w ≠ true)
    (ne : w ≠ z) (g : ℕ → ℕ) (hg : g ∈ [A,B]) (col : ℕ)
    (hc : ∀ v, E v → (col.testBit v = true ↔ g v = g z)) :
    (if s &&& col = 0 then 0 else col).testBit w ≠ true := by
  split
  · simp
  · rename_i hs
    obtain ⟨u,hu⟩ := someBit hs
    rw [Nat.testBit_and, Bool.and_eq_true] at hu
    have eu := st.sub _ hu.1
    intro hw
    obtain ⟨v,_,_,_,uniq⟩ := h.2.2.2.2.1 g hg z ez
    have eq := (uniq w ew ((hc w ew).mp hw)).resolve_left ne
    rcases uniq u eu ((hc u eu).mp hu.2) with e | e
    · exact sz (e ▸ hu.1)
    · exact sw ((e.trans eq.symm) ▸ hu.1)

theorem advance (h : Family E a b) (st : State E s r) (ez : E z)
    (sz : s.testBit z ≠ true) : State E (s ||| bit z) (shrink s r z) := by
  constructor
  · intro v hv
    rw [Nat.testBit_or, Bool.or_eq_true,bit_spec] at hv
    exact hv.elim (st.sub v) (fun e => e ▸ ez)
  · intro w ew
    rw [Nat.testBit_or, Bool.or_eq_true,bit_spec]
    by_cases sw : s.testBit w = true
    · exact Or.inl (Or.inl sw)
    by_cases ne : w = z
    · exact Or.inl (Or.inr ne.symm)
    have x := (h.1 z ez).1
    have y := boundB h ez
    have ca := room h st ez ew sz sw ne A (by simp) (colA (A z))
      (fun _ e => baseA h e _ (by omega))
    have cb := room h st ez ew sz sw ne B (by simp) (colB (B z))
      (fun _ e => baseB h e _ y)
    have nd : (row (D z)).testBit w ≠ true :=
      (row_spec (h.1 _ ew).1 _).not.mpr (fun e => ne (h.2.2.1 _ _ ew ez e))
    right
    simp only [shrink,Nat.testBit_and,Bool.and_eq_true,trim_spec]
    refine ⟨⟨(st.full _ ew).resolve_left sw, ?_⟩,?_⟩
    · simp only [Nat.testBit_or, Bool.eq_false_iff.mpr ca, Bool.eq_false_iff.mpr cb,
        Bool.eq_false_iff.mpr nd]; decide
    · apply (reps_spec _ _ _).mpr
      refine ⟨D w,(h.1 _ ew).2.1,B w,?_,by unfold B A D;omega⟩
      have u := h.2.2.2.2.2.1 w z ew ez
      have v := h.2.2.2.2.2.1 z w ez ew
      have wb := boundB h ew
      rw [Nat.testBit_xor,Nat.testBit_and,low_bit,low_bit,low_bit,
        decide_eq_true (by omega),decide_eq_true wb,decide_eq_false (by omega)]
      rfl

theorem demand (h : Family E a b) (st : State E s r) (g : ℕ) (hr : required s g = true) :
    ∃ z, E z ∧ s.testBit z ≠ true ∧ (r &&& domainMask g).testBit z = true := by
  suffices u : ∃ z, E z ∧ s.testBit z ≠ true ∧ (domainMask g).testBit z = true by
    obtain ⟨v,e,t,c⟩ := u
    exact ⟨v,e,t,by rw [Nat.testBit_and,(st.full _ e).resolve_left t,c];rfl⟩
  unfold required at hr
  dsimp only at hr
  split at hr
  · rename_i lt
    obtain ⟨v,ev,hv⟩ := h.2.1 g lt
    have u : (domainMask g).testBit v = true := by
      rw [domainMask,ite_eq_left lt,row_spec (h.1 _ ev).1,hv]
    refine ⟨v,ev,?_,u⟩
    intro he
    exact nz (by rw [Nat.testBit_and,he,u]; rfl : (s &&& domainMask g).testBit v = true)
      (eq_of_beq hr)
  · rename_i ge
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
    rcases hr with ⟨rfl,hr⟩ | ⟨lt,hr⟩
    · obtain ⟨v,e,hv⟩ := h.2.2.2.1
      have c : (domainMask 24).testBit v = true := (baseA h e 0 (by decide)).mpr hv
      exact ⟨v,e,fun he => nz (by rw [Nat.testBit_and,he,c];rfl :
        (s &&& domainMask 24).testBit v = true) hr,c⟩
    · let u := idx (s &&& domainMask g)
      have hu : (s &&& domainMask g).testBit u = true := by
        exact (congrArg (fun (x : ℕ) => x.testBit u) hr).trans ((bit_spec u u).mpr rfl)
      rw [Nat.testBit_and,Bool.and_eq_true] at hu
      have eu := st.sub u hu.1
      have ex : ∃ f ∈ [A,B], ∃ i, ∀ v, E v → ((domainMask g).testBit v = true ↔ f v = i) := by
        rw [domainMask,ite_eq_right ge]
        split
        · exact ⟨A, by simp, g-24,fun _ e => baseA h e _ (by omega)⟩
        · exact ⟨B, by simp, g-124,fun _ e => baseB h e _ (by omega)⟩
      obtain ⟨f,hf,i,eq⟩ := ex
      obtain ⟨v,ev,ne,hv,_⟩ := h.2.2.2.2.1 f hf u eu
      have c := (eq v ev).mpr (hv.trans ((eq u eu).mp hu.2))
      refine ⟨v,ev,?_,c⟩
      intro sv
      have cv : (s &&& domainMask g).testBit v = true := by
        rw [Nat.testBit_and,sv,c];rfl
      rw [hr,bit_spec] at cv
      exact ne cv.symm

end Necklace
namespace Necklace

variable {a b z w s r : ℕ} {E : ℕ → Prop}

theorem coverage (k : ℕ) (h : covers s k = true) (d : ℕ) (hd : d < k) :
    s &&& row d ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [covers,Bool.and_eq_true,bne_iff_ne] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with e | e
    · subst d; exact h.1
    · exact ih h.2 e

theorem orphan_false (h : Family E a b) (hs : ∀ v, s.testBit v = true ↔ E v)
    (k t : ℕ) : orphan s k t = false := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [orphan]
    split
    · rfl
    · let z := idx t
      dsimp only
      rw [ih,Bool.or_false]
      by_contra! bad
      simp only [Bool.not_eq_false,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,beq_iff_eq] at bad
      obtain ⟨v,hv⟩ := someBit bad.1
      rw [Nat.testBit_and,Bool.and_eq_true,bit_spec] at hv
      have ez : E z := (hs z).mp (by unfold z; rw [hv.2]; exact hv.1)
      have no (g : ℕ → ℕ) (hg : g ∈ [A,B]) (u : ℕ)
          (hu : ∀ j, E j → (u.testBit j = true ↔ g j = g z)) (he : s &&& u = bit z) :
          False := by
        obtain ⟨j,ej,ne,e,_⟩ := h.2.2.2.2.1 g hg z ez
        have y : (s &&& u).testBit j = true := by
          rw [Nat.testBit_and,(hs j).mpr ej,(hu _ ej).mpr e];rfl
        rw [he,bit_spec] at y
        exact ne y.symm
      rcases bad.2 with e | e
      · exact no A (by simp) (colA (A z))
          (fun _ ev => baseA h ev _ (Nat.lt_of_le_of_lt (h.1 z ez).1 (by decide))) e
      · exact no B (by simp) (colB (B z)) (fun _ ev => baseB h ev _ (boundB h ez)) e

theorem cross (h : Family E a b) (hs : ∀ v, s.testBit v = true ↔ E v)
    (p : ℕ) (hp : ∀ v, p.testBit v = true → s.testBit v = true)
    (hn : p ≠ 0) (hne : p ≠ s) : branch (crossEdge s p) 24 p = true := by
  by_contra bad
  have c (z w : ℕ) (ez : E z) (ew : E w) (e : A z = A w ∨ B z = B w)
      (p1 : p.testBit z = true) : p.testBit w = true := by
    by_contra pn
    have ed : (incident z).testBit w = true := by
      rw [incident,Nat.testBit_or,Bool.or_eq_true,
        baseA h ew _ (Nat.lt_of_le_of_lt (h.1 z ez).1 (by decide)),
        baseB h ew _ (boundB h ez)]
      exact e.imp Eq.symm Eq.symm
    have u : (s &&& incident z).testBit w = true := by
      rw [Nat.testBit_and,(hs _).mpr ew,ed];rfl
    have v := (trim_spec _ _ _).mpr ⟨u,pn⟩
    apply bad
    apply branch_true _ p1
    simp [crossEdge,nz u,nz v]
  obtain ⟨j,hj⟩ := someBit hn
  have ej := (hs j).mp (hp j hj)
  have conn := h.2.2.2.2.2.2 (fun z => p.testBit z = true)
    (fun z w ez ew e => ⟨c z w ez ew e,c w z ew ez (e.imp Eq.symm Eq.symm)⟩)
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr ⟨hp i,fun u => (conn j i ej ((hs _).mp u)).mp hj⟩

theorem terminal (h : Family E a b) (st : State E s r) : endTest s = true := by
  rw [endTest]
  split
  · rfl
  · rename_i co
    have t : covers s 24 = true := by simpa using co
    have hs (j : ℕ) : s.testBit j = true ↔ E j := by
      refine ⟨st.sub j,?_⟩
      intro ej
      obtain ⟨v,hv⟩ := someBit (coverage 24 t _ (h.1 j ej).2.1)
      rw [Nat.testBit_and,Bool.and_eq_true] at hv
      have ev := st.sub v hv.1
      have eq := (row_spec (h.1 _ ev).1 _).mp hv.2
      exact h.2.2.1 _ _ ev ej eq ▸ hv.1
    obtain ⟨j,ej,aj⟩ := h.2.2.2.1
    have a0 : (s &&& colA 0).testBit j = true := by
      rw [Nat.testBit_and,(hs j).mpr ej,(baseA h ej 0 (by decide)).mpr aj];rfl
    rw [ite_eq_right (nz a0)]
    dsimp only
    split
    · rename_i l
      refine cross h hs _ ?_ l.1 l.2
      intro v hv
      rw [Nat.testBit_and,Bool.and_eq_true] at hv
      exact hv.1
    · rw [orphan_false h hs];rfl

theorem sat_true (h : Family E a b) (st : State E s r) (k m : ℕ) : sat k s r m = true := by
  induction k generalizing s r m with
  | zero => exact terminal h st
  | succ k ih =>
    rw [sat]
    split
    · rename_i hr
      obtain ⟨v,ev,sv,rv⟩ := demand h st _ hr
      exact branch_true 24 rv (ih (advance h st ev sv) _)
    · rfl

theorem search_true (h : Family E a b) : search a b = true := by
  apply sat_true h
  exact ⟨by simp,fun _ e => Or.inr (grid_hit h e)⟩

end Necklace
namespace Necklace

def fork (test : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, t, c => if t = 0 then c else 0
  | k+1, t, c =>
    if t = 0 then c else
    let z := idx t
    let v := test z c
    if v = 0 then 0 else fork test k (t ^^^ bit z) v

def guided : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, s, _, c => if endTest s then 0 else c
  | k+1, s, r, c =>
    let j := c &&& 31
    let g := if j < 25 then j else (j-25)*32 + 25 + ((c >>> 5) &&& 31)
    if required s g then
      fork (fun z => guided k (s ||| bit z) (shrink s r z)) 24 (r &&& domainMask g)
        (c >>> (if j < 25 then 5 else 10))
    else 0

theorem fork_zero {test : ℕ → ℕ → ℕ} {j t : ℕ} (k c : ℕ)
    (ht : t.testBit j = true) (hj : ∀ l, test j l = 0) : fork test k t c = 0 := by
  induction k generalizing t c with
  | zero => simp [fork,nz ht]
  | succ k ih =>
    rw [fork,ite_eq_right (nz ht)]
    dsimp only
    split
    · rfl
    · rename_i no
      apply ih
      by_cases e : idx t = j
      · exact False.elim (no (e.symm ▸ hj c))
      have hb := (bit_spec (idx t) j).not.mpr e
      simp [Nat.testBit_xor, ht, Bool.eq_false_iff.mpr hb]

theorem guided_zero {a b s r : ℕ} {E : ℕ → Prop} (h : Family E a b) (st : State E s r)
    (k c : ℕ) : guided k s r c = 0 := by
  induction k generalizing s r c with
  | zero => simp [guided,terminal h st]
  | succ k ih =>
    rw [guided]
    split <;> split
    all_goals first | rfl | (rename_i hr; obtain ⟨v,ev,sv,rv⟩ := demand h st _ hr; apply fork_zero _ _ rv; intro l; exact ih (advance h st ev sv) l)

def check (a b c : ℕ) :=
  if c = 0 then search a b else guided 24 0 (grid a b) c == 0

theorem check_true {E : ℕ → Prop} {a b : ℕ} (h : Family E a b) (c : ℕ) :
    check a b c = true := by
  unfold check
  split
  · exact search_true h
  · exact beq_iff_eq.mpr (guided_zero h ⟨by simp,fun _ e => Or.inr (grid_hit h e)⟩ _ _)

end Necklace
namespace Necklace

def scan (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, x, t => if t = 0 then false else f x
  | k+1, x, t =>
    if t = 0 then false else
    let d := bit k
    scan f k x (t &&& low d) || scan f k (x+d) (t >>> d)

theorem scan_true {f : ℕ → Bool} {x t i : ℕ} (k : ℕ)
    (h : i < 2^k) (ht : t.testBit i = true) (hf : f (x+i) = true) :
    scan f k x t = true := by
  induction k generalizing x t i with
  | zero =>
    rw [Nat.pow_zero] at h
    have hi : i = 0 := by omega
    simpa [scan,nz ht,hi] using hf
  | succ k ih =>
    rw [scan,ite_eq_right (nz ht)]
    rw [Nat.pow_succ] at h
    simp only [bit,Nat.shiftLeft_eq,one_mul,Bool.or_eq_true]
    by_cases e : i < 2^k
    · exact Or.inl (ih e (by rw [Nat.testBit_and,low_bit,decide_eq_true e,ht];rfl) hf)
    · right
      apply ih (show i-2^k < 2^k by omega)
      · rwa [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega)]
      · rwa [Nat.add_assoc,Nat.add_sub_of_le (by omega)]

abbrev Rows := List (List (ℕ × ℕ))
def run (ss : Rows) (hint : ℕ → ℕ) (x w : ℕ) :=
  let a := mask (w+96) x false ss
  let b := mask (w+96) x true ss
  scan (fun i => check (a >>> i) (b >>> i) (hint (x+i))) 20 0 (pool a b 24 &&& low w)

def Clear (l u : ℕ) := ∀ f, RingData N f → ∀ r < 24, f r ≤ 25000259 →
  (∀ j < 24, f r ≤ f j) → l ≤ f r/2 → f r/2 < u → False

theorem joinClear {l m u : ℕ} (a : Clear l m) (b : Clear m u) : Clear l u := by
  intro f h r hr hp hm hl hu
  by_cases e : f r/2 < m
  · exact a f h r hr hp hm hl e
  · exact b f h r hr hp hm (by omega) hu

theorem clearOf (ss : Rows) (hint : ℕ → ℕ) (x w : ℕ)
    (hw : w ≤ 1048576) (hc : run ss hint x w = false) : Clear x (x+w) := by
  intro f h r hr hp hm hl hu
  let i := f r/2-x
  have e : i < w := by unfold i; omega
  have eg : x+i = f r/2 := Nat.add_sub_of_le hl
  obtain ⟨⟨E,he⟩,ht⟩ := reduce h w x i r hr hm eg e hp ss
  have n := Bool.eq_false_iff.mp hc
  apply n
  unfold run
  apply scan_true (i := i) _ (by omega)
  · rw [Nat.testBit_and,low_bit,decide_eq_true e,ht]; rfl
  · rw [Nat.zero_add]
    exact check_true he _

end Necklace

namespace Necklace
def ds : Rows := [
[(3,18),(5,17),(7,17),(11,16),(13,16),(17,15),(19,15),(23,15),(29,15),(31,15),(37,14),(41,14),(43,14),(47,14),(53,14),(59,14),(61,14),(67,13),(71,13),(73,13),(79,13),(83,13),(89,13),(97,13)],
[(101,13),(103,13),(107,13),(109,13),(113,13),(127,13),(131,12),(137,12),(139,12),(149,12),(151,12),(157,12),(163,12),(167,12),(173,12),(179,12),(181,12),(191,12),(193,12),(197,12),(199,12),(211,12),(223,12),(227,12)],
[(229,12),(233,12),(239,12),(241,12),(251,12),(257,11),(263,11),(269,11),(271,11),(277,11),(281,11),(283,11),(293,11),(307,11),(311,11),(313,11),(317,11),(331,11),(337,11),(347,11),(349,11),(353,11),(359,11),(367,11)],
[(373,11),(379,11),(383,11),(389,11),(397,11),(401,11),(409,11),(419,11),(421,11),(431,11),(433,11),(439,11),(443,11),(449,11),(457,11),(461,11),(463,11),(467,11),(479,11),(487,11),(491,11),(499,11),(503,11),(509,11)],
[(521,10),(523,10),(541,10),(547,10),(557,10),(563,10),(569,10),(571,10),(577,10),(587,10),(593,10),(599,10),(601,10),(607,10),(613,10),(617,10),(619,10),(631,10),(641,10),(643,10),(647,10),(653,10),(659,10),(661,10)],
[(673,10),(677,10),(683,10),(691,10),(701,10),(709,10),(719,10),(727,10),(733,10),(739,10),(743,10),(751,10),(757,10),(761,10),(769,10),(773,10),(787,10),(797,10),(809,10),(811,10),(821,10),(823,10),(827,10),(829,10)],
[(839,10),(853,10),(857,10),(859,10),(863,10),(877,10),(881,10),(883,10),(887,10),(907,10),(911,10),(919,10),(929,10),(937,10),(941,10),(947,10),(953,10),(967,10),(971,10),(977,10),(983,10),(991,10),(997,10),(1009,10)],
[(1013,10),(1019,10),(1021,10),(1031,9),(1033,9),(1039,9),(1049,9),(1051,9),(1061,9),(1063,9),(1069,9),(1087,9),(1091,9),(1093,9),(1097,9),(1103,9),(1109,9),(1117,9),(1123,9),(1129,9),(1151,9),(1153,9),(1163,9),(1171,9)],
[(1181,9),(1187,9),(1193,9),(1201,9),(1213,9),(1217,9),(1223,9),(1229,9),(1231,9),(1237,9),(1249,9),(1259,9),(1277,9),(1279,9),(1283,9),(1289,9),(1291,9),(1297,9),(1301,9),(1303,9),(1307,9),(1319,9),(1321,9),(1327,9)],
[(1361,9),(1367,9),(1373,9),(1381,9),(1399,9),(1409,9),(1423,9),(1427,9),(1429,9),(1433,9),(1439,9),(1447,9),(1451,9),(1453,9),(1459,9),(1471,9),(1481,9),(1483,9),(1487,9),(1489,9),(1493,9),(1499,9),(1511,9),(1523,9)],
[(1531,9),(1543,9),(1549,9),(1553,9),(1559,9),(1567,9),(1571,9),(1579,9),(1583,9),(1597,9),(1601,9),(1607,9),(1609,9),(1613,9),(1619,9),(1621,9),(1627,9),(1637,9),(1657,9),(1663,9),(1667,9),(1669,9),(1693,9),(1697,9)],
[(1699,9),(1709,9),(1721,9),(1723,9),(1733,9),(1741,9),(1747,9),(1753,9),(1759,9),(1777,9),(1783,9),(1787,9),(1789,9),(1801,9),(1811,9),(1823,9),(1831,9),(1847,9),(1861,9),(1867,9),(1871,9),(1873,9),(1877,9),(1879,9)],
[(1889,9),(1901,9),(1907,9),(1913,9),(1931,9),(1933,9),(1949,9),(1951,9),(1973,9),(1979,9),(1987,9),(1993,9),(1997,9),(1999,9),(2003,9),(2011,9),(2017,9),(2027,9),(2029,9),(2039,9),(2053,8),(2063,8),(2069,8),(2081,8)],
[(2083,8),(2087,8),(2089,8),(2099,8),(2111,8),(2113,8),(2129,8),(2131,8),(2137,8),(2141,8),(2143,8),(2153,8),(2161,8),(2179,8),(2203,8),(2207,8),(2213,8),(2221,8),(2237,8),(2239,8),(2243,8),(2251,8),(2267,8),(2269,8)],
[(2273,8),(2281,8),(2287,8),(2293,8),(2297,8),(2309,8),(2311,8),(2333,8),(2339,8),(2341,8),(2347,8),(2351,8),(2357,8),(2371,8),(2377,8),(2381,8),(2383,8),(2389,8),(2393,8),(2399,8),(2411,8),(2417,8),(2423,8),(2437,8)],
[(2441,8),(2447,8),(2459,8),(2467,8),(2473,8),(2477,8),(2503,8),(2521,8),(2531,8),(2539,8),(2543,8),(2549,8),(2551,8),(2557,8),(2579,8),(2591,8),(2593,8),(2609,8),(2617,8),(2621,8),(2633,8),(2647,8),(2657,8),(2659,8)],
[(2663,8),(2671,8),(2677,8),(2683,8),(2687,8),(2689,8),(2693,8),(2699,8),(2707,8),(2711,8),(2713,8),(2719,8),(2729,8),(2731,8),(2741,8),(2749,8),(2753,8),(2767,8),(2777,8),(2789,8),(2791,8),(2797,8),(2801,8),(2803,8)],
[(2819,8),(2833,8),(2837,8),(2843,8),(2851,8),(2857,8),(2861,8),(2879,8),(2887,8),(2897,8),(2903,8),(2909,8),(2917,8),(2927,8),(2939,8),(2953,8),(2957,8),(2963,8),(2969,8),(2971,8),(2999,8),(3001,8),(3011,8),(3019,8)],
[(3023,8),(3037,8),(3041,8),(3049,8),(3061,8),(3067,8),(3079,8),(3083,8),(3089,8),(3109,8),(3119,8),(3121,8),(3137,8),(3163,8),(3167,8),(3169,8),(3181,8),(3187,8),(3191,8),(3203,8),(3209,8),(3217,8),(3221,8),(3229,8)],
[(3251,8),(3253,8),(3257,8),(3259,8),(3271,8),(3299,8),(3301,8),(3307,8),(3313,8),(3319,8),(3323,8),(3329,8),(3331,8),(3343,8),(3347,8),(3359,8),(3361,8),(3371,8),(3373,8),(3389,8),(3391,8),(3407,8),(3413,8),(3433,8)],
[(3449,8),(3457,8),(3461,8),(3463,8),(3467,8),(3469,8),(3491,8),(3499,8),(3511,8),(3517,8),(3527,8),(3529,8),(3533,8),(3539,8),(3541,8),(3547,8),(3557,8),(3559,8),(3571,8),(3581,8),(3583,8),(3593,8),(3607,8),(3613,8)],
[(3617,8),(3623,8),(3631,8),(3637,8),(3643,8),(3659,8),(3671,8),(3673,8),(3677,8),(3691,8),(3697,8),(3701,8),(3709,8),(3719,8),(3727,8),(3733,8),(3739,8),(3761,8),(3767,8),(3769,8),(3779,8),(3793,8),(3797,8),(3803,8)],
[(3821,8),(3823,8),(3833,8),(3847,8),(3851,8),(3853,8),(3863,8),(3877,8),(3881,8),(3889,8),(3907,8),(3911,8),(3917,8),(3919,8),(3923,8),(3929,8),(3931,8),(3943,8),(3947,8),(3967,8),(3989,8),(4001,8),(4003,8),(4007,8)],
[(4013,8),(4019,8),(4021,8),(4027,8),(4049,8),(4051,8),(4057,8),(4073,8),(4079,8),(4091,8),(4093,8),(4099,7),(4111,7),(4127,7),(4129,7),(4133,7),(4139,7),(4153,7),(4157,7),(4159,7),(4177,7),(4201,7),(4211,7),(4217,7)],
[(4219,7),(4229,7),(4231,7),(4241,7),(4243,7),(4253,7),(4259,7),(4261,7),(4271,7),(4273,7),(4283,7),(4289,7),(4297,7),(4327,7),(4337,7),(4339,7),(4349,7),(4357,7),(4363,7),(4373,7),(4391,7),(4397,7),(4409,7),(4421,7)],
[(4423,7),(4441,7),(4447,7),(4451,7),(4457,7),(4463,7),(4481,7),(4483,7),(4493,7),(4507,7),(4513,7),(4517,7),(4519,7),(4523,7),(4547,7),(4549,7),(4561,7),(4567,7),(4583,7),(4591,7),(4597,7),(4603,7),(4621,7),(4637,7)],
[(4639,7),(4643,7),(4649,7),(4651,7),(4657,7),(4663,7),(4673,7),(4679,7),(4691,7),(4703,7),(4721,7),(4723,7),(4729,7),(4733,7),(4751,7),(4759,7),(4783,7),(4787,7),(4789,7),(4793,7),(4799,7),(4801,7),(4813,7),(4817,7)],
[(4831,7),(4861,7),(4871,7),(4877,7),(4889,7),(4903,7),(4909,7),(4919,7),(4931,7),(4933,7),(4937,7),(4943,7),(4951,7),(4957,7),(4967,7),(4969,7),(4973,7),(4987,7),(4993,7),(4999,7),(5003,7),(5009,7),(5011,7),(5021,7)],
[(5023,7),(5039,7),(5051,7),(5059,7),(5077,7),(5081,7),(5087,7),(5099,7),(5101,7),(5107,7),(5113,7),(5119,7),(5147,7),(5153,7),(5167,7),(5171,7),(5179,7),(5189,7),(5197,7),(5209,7),(5227,7),(5231,7),(5233,7),(5237,7)],
[(5261,7),(5273,7),(5279,7),(5281,7),(5297,7),(5303,7),(5309,7),(5323,7),(5333,7),(5347,7),(5351,7),(5381,7),(5387,7),(5393,7),(5399,7),(5407,7),(5413,7),(5417,7),(5419,7),(5431,7),(5437,7),(5441,7),(5443,7),(5449,7)],
[(5471,7),(5477,7),(5479,7),(5483,7),(5501,7),(5503,7),(5507,7),(5519,7),(5521,7),(5527,7),(5531,7),(5557,7),(5563,7),(5569,7),(5573,7),(5581,7),(5591,7),(5623,7),(5639,7),(5641,7),(5647,7),(5651,7),(5653,7),(5657,7)],
[(5659,7),(5669,7),(5683,7),(5689,7),(5693,7),(5701,7),(5711,7),(5717,7),(5737,7),(5741,7),(5743,7),(5749,7),(5779,7),(5783,7),(5791,7),(5801,7),(5807,7),(5813,7),(5821,7),(5827,7),(5839,7),(5843,7),(5849,7),(5851,7)],
[(5857,7),(5861,7),(5867,7),(5869,7),(5879,7),(5881,7),(5897,7),(5903,7),(5923,7),(5927,7),(5939,7),(5953,7),(5981,7),(5987,7),(6007,7),(6011,7),(6029,7),(6037,7),(6043,7),(6047,7),(6053,7),(6067,7),(6073,7),(6079,7)],
[(6089,7),(6091,7),(6101,7),(6113,7),(6121,7),(6131,7),(6133,7),(6143,7),(6151,7),(6163,7),(6173,7),(6197,7),(6199,7),(6203,7),(6211,7),(6217,7),(6221,7),(6229,7),(6247,7),(6257,7),(6263,7),(6269,7),(6271,7),(6277,7)],
[(6287,7),(6299,7),(6301,7),(6311,7),(6317,7),(6323,7),(6329,7),(6337,7),(6343,7),(6353,7),(6359,7),(6361,7),(6367,7),(6373,7),(6379,7),(6389,7),(6397,7),(6421,7),(6427,7),(6449,7),(6451,7),(6469,7),(6473,7),(6481,7)],
[(6491,7),(6521,7),(6529,7),(6547,7),(6551,7),(6553,7),(6563,7),(6569,7),(6571,7),(6577,7),(6581,7),(6599,7),(6607,7),(6619,7),(6637,7),(6653,7),(6659,7),(6661,7),(6673,7),(6679,7),(6689,7),(6691,7),(6701,7),(6703,7)],
[(6709,7),(6719,7),(6733,7),(6737,7),(6761,7),(6763,7),(6779,7),(6781,7),(6791,7),(6793,7),(6803,7),(6823,7),(6827,7),(6829,7),(6833,7),(6841,7),(6857,7),(6863,7),(6869,7),(6871,7),(6883,7),(6899,7),(6907,7),(6911,7)],
[(6917,7),(6947,7),(6949,7),(6959,7),(6961,7),(6967,7),(6971,7),(6977,7),(6983,7),(6991,7),(6997,7),(7001,7),(7013,7),(7019,7),(7027,7),(7039,7),(7043,7),(7057,7),(7069,7)]
]
end Necklace
