import Conjectures.Erdos.P556.GraphBridge
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- Alternating
section
namespace Erdos556.Repair

variable {m k : Nat} {c : Coloring m} {blue : Color}
variable {a b : Nat → Vertex m} {x u : Vertex m}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem alternatingClosure (hk : 2 ≤ k)
    (ha : ∀ i j, i < k-1 → j < k-1 → a i = a j → i = j)
    (hb : ∀ i j, i < k → j < k → b i = b j → i = j)
    (hab : ∀ i j, i < k-1 → j < k → a i ≠ b j ∧ c.color (a i) (b j) = blue)
    (haout : ∀ i, i < k-1 → a i ≠ x ∧ a i ≠ u)
    (hbout : ∀ j, j < k → b j ≠ x ∧ b j ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (first : c.color u (b 0) = blue) (last : c.color (b (k-1)) x = blue) :
    HasMonoCycle c (2*k+1) := by
  let f : Nat → Vertex m := fun i =>
    if i = 2*k then u else if i = 2*k-1 then x else
    if i % 2 = 0 then b (i/2) else a (i/2)
  have inj : ∀ i j, i ≤ 2*k → j ≤ 2*k → f i = f j → i = j := by
    intro i j hi hj he
    have oi : i/2 < k-1 → a (i/2) ≠ x ∧ a (i/2) ≠ u := haout _
    have oj : j/2 < k-1 → a (j/2) ≠ x ∧ a (j/2) ≠ u := haout _
    have pi := hbout (i/2)
    have pj := hbout (j/2)
    have ca := ha (i/2) (j/2)
    have cb := hb (i/2) (j/2)
    have dij := hab (i/2) (j/2)
    have dji := hab (j/2) (i/2)
    unfold f at he
    split at he <;> split at he <;> try grind
  refine ⟨fun i => f i.val, blue, fun i j h => Fin.ext (inj i j (by omega) (by omega) h), ?_⟩
  intro i
  change c.color (f i.val) (f (next i).val) = blue
  by_cases hi : i.val = 2*k
  · rw [next_val_of_last (by omega),hi]
    simpa [f,show 0 ≠ 2*k by omega,show 0 ≠ 2*k-1 by omega] using first
  rw [next_val_of_lt (by omega)]
  by_cases hx : i.val = 2*k-1
  · simpa [f,hx,show 2*k-1 ≠ 2*k by omega,show 2*k-1+1 = 2*k by omega] using cross
  by_cases hz : i.val = 2*k-2
  · simp only [f,if_neg hi,if_neg hx,if_neg (show i.val+1 ≠ 2*k by omega),
      if_pos (show i.val+1 = 2*k-1 by omega), if_pos (show i.val % 2 = 0 by omega),
      show i.val/2 = k-1 by omega]
    exact last
  simp only [f, if_neg hi, if_neg hx, if_neg (show i.val+1 ≠ 2*k by omega),
    if_neg (show i.val+1 ≠ 2*k-1 by omega)]
  by_cases he : i.val % 2 = 0
  · rw [if_pos he, if_neg (show (i.val+1) % 2 ≠ 0 by omega),c.symmetric]
    exact (hab _ _ (by omega) (by omega)).2
  · rw [if_neg he, if_pos (show (i.val+1) % 2 = 0 by omega)]
    exact (hab _ _ (by omega) (by omega)).2

def entry (L : List (Vertex m)) (fallback : Vertex m) (i : Nat) :=
  L[i]?.getD fallback

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem entry_mem {L : List (Vertex m)} {i : Nat} (h : i < L.length) :
    entry L x i ∈ L := by
  simp only [entry,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem entry_inj {L : List (Vertex m)} (hd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (he : entry L x i = entry L x j) : i = j := by
  apply (List.getElem?_inj hi hd).mp
  simp only [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] at he ⊢
  exact congrArg some he

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem equalityObstruction (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    {v w : Vertex m} (hv : v ∈ B) (hw : w ∈ B) (hne : v ≠ w)
    (first : c.color u v = blue) (last : c.color w x = blue) :
    HasMonoCycle c (2*k+1) := by
  have hw' : w ∈ B.erase v := (List.mem_erase_of_ne hne.symm).mpr hw
  let L := v :: (B.erase v).erase w
  have len : k-1 ≤ L.length := by
    simp only [L, List.length_cons,List.length_erase_of_mem hw',List.length_erase_of_mem hv]
    omega
  have nd : L.Nodup :=
    List.nodup_cons.mpr ⟨fun h => nb.not_mem_erase (List.mem_of_mem_erase h),
      (nb.erase v).erase w⟩
  have nw : w ∉ L := by
    simp only [L,List.mem_cons]
    exact fun h => h.elim hne.symm (nb.erase v).not_mem_erase
  let a := entry A x
  let b := fun i => if i = k-1 then w else entry L x i
  have am (i : Nat) (hi : i < k-1) : a i ∈ A := entry_mem (by omega)
  have bm (i : Nat) (hi : i < k) : b i ∈ B := by
    unfold b
    split
    · exact hw
    · have he : entry L x i ∈ L := entry_mem (by omega)
      rcases List.mem_cons.mp he with h|h
      · exact h ▸ hv
      · exact List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have binj (i j : Nat) (hi : i < k) (hj : j < k) (e : b i = b j) : i = j := by
    unfold b at e
    split at e <;> split at e
    · omega
    · exact False.elim (nw (e.symm ▸ (entry_mem (x := x) (L := L) (i := j) (by omega))))
    · exact False.elim (nw (e ▸ (entry_mem (x := x) (L := L) (i := i) (by omega))))
    · exact entry_inj nd (by omega) (by omega) e
  refine alternatingClosure (a := a) (b := b) hk ?_ binj
    (fun i j hi hj => join _ (am i hi) _ (bm j hj))
    (fun i hi => ao _ (am i hi)) (fun i hi => bo _ (bm i hi)) hxu cross ?_ ?_
  · intro i j hi hj e
    exact entry_inj na (by omega) (by omega) e
  · simpa [b, show 0 ≠ k-1 by omega, entry,L] using first
  · simpa [b] using last

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem repairedJoin (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (hu : ∃ v ∈ B, c.color u v = blue)
    (hx : ∃ w ∈ B, ∃ z ∈ B, w ≠ z ∧ c.color x w = blue ∧ c.color x z = blue) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨v,hv,h1⟩ := hu
  obtain ⟨w,hw,z,hz,hwz,h2,h3⟩ := hx
  by_cases he : v = w
  · subst v
    exact equalityObstruction hk na nb sa sb join ao bo hxu cross hw hz hwz h1
      ((c.symmetric z x).trans h3)
  · exact equalityObstruction hk na nb sa sb join ao bo hxu cross hv hw he h1
      ((c.symmetric w x).trans h2)

end Erdos556.Repair
end

-- RepairArithmetic
section
namespace Erdos556.Repair

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem contactContradiction {k b m t g h σ : Nat}
    (_hk : 4 ≤ k) (total : m + t + b = 8 * k + 1)
    (hm : m ≤ 4 * k) (ht : t ≤ 4 * k)
    (small : b < (3 * k - σ) / 2) (cap : g + h ≤ k + σ)
    (left : 3 * k + 2 ≤ m → 2 * k ≤ g + 2 * (4 * k - m) + 1)
    (right : 3 * k + 2 ≤ t → 2 * k ≤ h + 2 * (4 * k - t) + 1) : False := by
  have budget : 2 * b + σ + 2 ≤ 3 * k := by omega
  by_cases lm : 3 * k + 2 ≤ m
  · have l := left lm
    by_cases rt : 3 * k + 2 ≤ t
    · have r := right rt
      omega
    · omega
  · have r := right (by omega)
    omega

end Erdos556.Repair
end

-- CoreMax
section
namespace Erdos556.Core

abbrev Mask (m : Nat) := Fin m → Bool

variable {m : Nat}

def join (S T : Mask m) : Mask m := fun i => S i || T i

def Apart (S T : Mask m) : Prop := ∀ i, S i = true → T i = false

def size (S : Mask m) : Nat := (List.finRange m).countP S

def edges (c : Coloring m) (r : Color) : List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => (i, j)).filter
      fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)

def inside (S : Mask m) (p : Fin m × Fin m) : Bool := S p.1 && S p.2

def across (S T : Mask m) (p : Fin m × Fin m) : Bool :=
  (S p.1 && T p.2) || (T p.1 && S p.2)

def e (c : Coloring m) (r : Color) (S : Mask m) : Nat :=
  (edges c r).countP (inside S)

def cut (c : Coloring m) (r : Color) (S T : Mask m) : Nat :=
  (edges c r).countP (across S T)

def phi (c : Coloring m) (r : Color) (k : Nat) (S : Mask m) : Int :=
  (e c r S : Int) - (↑(k * size S) : Int)

def Bip (c : Coloring m) (r : Color) (S : Mask m) : Prop :=
  ∃ side : Mask m, ∀ i j, i ≠ j → S i = true → S j = true →
    c.color i j = r → side i ≠ side j

structure Optimal (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (B : Mask m) : Prop where
  ok : P B
  best : ∀ X, P X → phi c r k X ≤ phi c r k B
  least : ∀ X, P X → phi c r k X = phi c r k B → size B ≤ size X

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem size_join {S T : Mask m} (h : Apart S T) :
    size (join S T) = size S + size T := by
  unfold size
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    have point : (if join S T i then 1 else 0 : Nat) =
        (if S i then 1 else 0) + (if T i then 1 else 0) := by
      have ni := h i
      unfold join
      cases hs : S i <;> cases ht : T i <;> simp_all
    simp only [List.countP_cons, point]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem split_indicator {S T : Mask m} (h : Apart S T) (p : Fin m × Fin m) :
    (if inside (join S T) p then 1 else 0 : Nat) =
      (if inside S p then 1 else 0) + (if inside T p then 1 else 0) +
      (if across S T p then 1 else 0) := by
  have ha := h p.1
  have hb := h p.2
  unfold inside join across
  cases sa : S p.1 <;> cases sb : S p.2 <;>
    cases ta : T p.1 <;> cases tb : T p.2 <;> simp_all

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem e_join (c : Coloring m) (r : Color) {S T : Mask m} (h : Apart S T) :
    e c r (join S T) = e c r S + e c r T + cut c r S T := by
  unfold e cut
  induction edges c r with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, split_indicator h p]
    omega

variable {c : Coloring m} {r : Color} {k : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem gain {A X : Mask m} (h : Apart A X) :
    phi c r k (join A X) = phi c r k A + ↑(e c r X + cut c r A X) - ↑(k * size X) := by
  unfold phi
  rw [size_join h, Nat.mul_add, e_join c r h]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem extension {P : Mask m → Prop} {B X : Mask m}
    (opt : Optimal c r k P B) (h : Apart B X) (ok : P (join B X)) :
    e c r X + cut c r B X ≤ k * size X := by
  have cmp := opt.best _ ok
  rw [gain h] at cmp
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem strict_of_smaller {P : Mask m → Prop} {B A : Mask m}
    (opt : Optimal c r k P B) (ok : P A) (sm : size A < size B) :
    phi c r k A < phi c r k B := by
  have le := opt.best _ ok
  have ne : phi c r k A ≠ phi c r k B := fun eq => Nat.not_le_of_gt sm (opt.least _ ok eq)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bip_deletion {A X : Mask m} (opt : Optimal c r k (Bip c r) (join A X))
    (h : Apart A X) (pos : 0 < size X) :
    k * size X < e c r X + cut c r A X := by
  have ok : Bip c r A := by
    obtain ⟨side, good⟩ := opt.ok
    refine ⟨side, fun i j ne ai aj col => good i j ne ?_ ?_ col⟩
    · simp [join, ai]
    · simp [join, aj]
  have cmp := strict_of_smaller opt ok (by rw [size_join h]; omega)
  rw [gain h] at cmp
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem minimum {α : Type} (P : α → Prop) (rank : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → rank y ≤ rank z := by
  generalize heq : rank x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : ∃ y, P y ∧ rank y < rank x
    · obtain ⟨y, hy, lt⟩ := h
      exact ih (rank y) (by omega) y hy rfl
    · refine ⟨x, hx, fun z hz => Nat.le_of_not_gt ?_⟩
      exact fun lt => h ⟨z, hz, lt⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem optimize (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (x : Mask m) (hx : P x) :
    ∃ B, Optimal c r k P B := by
  let gap := fun S => (edges c r).length - e c r S + k * size S
  have relate (S : Mask m) : (gap S : Int) + phi c r k S = ↑(edges c r).length := by
    have bound : e c r S ≤ (edges c r).length := List.countP_le_length
    unfold gap phi
    omega
  obtain ⟨Y, hy, low⟩ := minimum P gap x hx
  obtain ⟨B, ⟨hb, eq⟩, small⟩ :=
    minimum (fun S => P S ∧ gap S = gap Y) size Y ⟨hy, rfl⟩
  have rb := relate B
  refine ⟨B, hb, ?_, ?_⟩
  · intro X ok
    have rx := relate X
    have cmp := low X ok
    omega
  · intro X ok tie
    have rx := relate X
    exact small X ⟨ok, by omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bip_core (c : Coloring m) (r : Color) (k : Nat) :
    ∃ B, Optimal c r k (Bip c r) B ∧ (0 < size B → k * size B < e c r B) := by
  let Z : Mask m := fun _ => false
  have ok : Bip c r Z := ⟨Z, fun _ _ _ h => Bool.noConfusion h⟩
  obtain ⟨B, opt⟩ := optimize c r k (Bip c r) Z ok
  refine ⟨B, opt, fun pos => ?_⟩
  have sz : size Z = 0 := List.countP_eq_zero.mpr (by simp [Z])
  have ez : e c r Z = 0 := List.countP_eq_zero.mpr (by simp [inside, Z])
  have cmp := strict_of_smaller opt ok (by omega)
  unfold phi at cmp
  rw [sz, ez, Nat.mul_zero] at cmp
  omega

end Erdos556.Core
end

-- OddParity
section
namespace Erdos556.Core

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem alternating_values (s : Nat → Bool) {n : Nat}
    (step : ∀ i, i + 1 < n → s i ≠ s (i + 1)) :
    ∀ i, i < n → s i = if i % 2 = 0 then s 0 else !s 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [Bool.eq_not_of_ne (Ne.symm (step j hi)), ih (by omega)]
    by_cases hj : j % 2 = 0
    · rw [if_pos hj, if_neg (by omega)]
    · rw [if_neg hj, if_pos (by omega), Bool.not_not]

end Erdos556.Core
end

-- OddProfile
section
namespace Erdos556.OddEarly.Fifth

open Erdos556.Levels

def inner (l n : Nat) : Nat :=
  if l = 5 then (if n ≤ 33 then 7 else 10)
  else if l = 7 then 18 else 31

structure oddProfile (p H L : Nat → Nat) (l m E A b c t low : Nat) : Prop where
  sentinel : b = 1 ∨ (l+1)/2 < b
  ceiling : b ≤ l
  cap : c = min ((l+1)/2) (l+1-b)
  tail : t = b-c
  lower : low = if b = 1 then 0 else 1
  size : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  floorH : ∀ i, i < c → low ≤ H i
  ones : ∀ i, c ≤ i → i < c+t → H i = 1
  area : A = H 0 + prefixSum H (c-1) + t
  outside : E ≤ p m
  scarce : E ≤ m + p (m-H (l/2))
  first : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1))
  twice : 2*E ≤ L 0 + 2*(p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1)) + (m-H 0)*H 1
  levels : ∀ i, 1 ≤ i → i < c+t → E ≤ L i + p (m-H i)
  budget : A + L 0 + prefixSum L (c+t-1) ≤ l*m

private def through (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => test (n+1) && through test n

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem through_at {test : Nat → Bool} {x n : Nat}
    (ok : through test n = true) (hx : 1 ≤ x) (hn : x ≤ n) : test x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [through, Bool.and_eq_true] at ok
    by_cases eq : x = n + 1
    · exact eq ▸ ok.1
    · exact ih ok.2 (by omega)

private def initial (p : Nat → Nat) (m t x y e : Nat) : Nat :=
  let d := m - x
  let u := p d + d * (m - d - y)
  max (e - u) (2*e - (2*u + d*y)) + t * (e - p (m-1))

private def extend (p : Nat → Nat) (m : Nat) (cost : Nat → Nat) (x e : Nat) : Nat :=
  cost e + (e - p (m-x))

private def stop (outside budget target r s h : Nat) (cost : Nat → Nat) : Bool :=
  let e := target + 1 - (s + r*h)
  Nat.ble (outside+1) e || Nat.ble (budget+1) (s + cost e)

private def upto (test : Nat → Bool) (n : Nat) : Bool :=
  test 0 && through test n

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem upto_at {test : Nat → Bool} {x n : Nat}
    (ok : upto test n = true) (hn : x ≤ n) : test x = true := by
  rw [upto, Bool.and_eq_true] at ok
  by_cases h : x = 0
  · exact h ▸ ok.1
  · exact through_at ok.2 (by omega) hn

private def descend (cut test : Nat → Bool) : Nat → Bool
  | 0 => test 0
  | n+1 => cut (n+1) || (test (n+1) && descend cut test n)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem descend_at {cut test : Nat → Bool} {x n : Nat}
    (ok : descend cut test n = true) (hx : x ≤ n)
    (live : ∀ k, x ≤ k → cut k = true → False) : test x = true := by
  induction n with
  | zero =>
    rw [descend] at ok
    exact (show x = 0 by omega) ▸ ok
  | succ n ih =>
    rw [descend, Bool.or_eq_true, Bool.and_eq_true] at ok
    have pair := ok.resolve_left (live _ hx)
    by_cases eq : x = n + 1
    · exact eq ▸ pair.1
    · exact ih pair.2 (by omega)

private def scan (p : Nat → Nat) (l m c target : Nat) :
    Nat → Nat → Nat → (Nat → Nat) → Bool
  | 0, s, h, cost =>
    stop (p m) (l*m) target 0 s h cost ||
    (c-1 == l/2 && Nat.ble (s + (m + p (m-h))) target)
  | r+1, s, h, cost =>
    descend (fun k => stop (p m) (l*m) target (r+1) s k cost)
      (fun x => scan p l m c target r (s+x) x (extend p m cost x)) h

private def row (p : Nat → Nat) (l m target c t x : Nat) : Bool :=
  if c = 1 then
    scan p l m c target 0 (x+t) x (initial p m t x 1)
  else
    upto (fun y =>
      scan p l m c target (c-2) (x+t+y) y (extend p m (initial p m t x y) y)) x

def thin (l : Nat) (p : Nat → Nat) (n : Nat) : Bool :=
  let m := n-l
  let target := p n - inner l n
  through (fun b =>
    if b = 1 ∨ (l+1)/2 < b then
      let c := min ((l+1)/2) (l+1-b)
      upto (row p l m target c (b-c)) m
    else true) l

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sum_step (f : Nat → Nat) (i : Nat) :
    prefixSum f (i+1) = prefixSum f i + f (i+1) := by rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sum_upper {H : Nat → Nat} (mono : ∀ i, H (i+1) ≤ H i)
    (i r k : Nat) (hk : H (i+1) ≤ k) :
    prefixSum H (i+r) ≤ prefixSum H i + r*k := by
  induction r generalizing i with
  | zero => simp only [Nat.add_zero, Nat.zero_mul, Nat.le_refl]
  | succ r ih =>
    rw [show i + r.succ = i + 1 + r by omega, Nat.succ_mul]
    have h := ih (i+1) (Nat.le_trans (mono (i+1)) hk)
    rw [sum_step H i] at h
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sum_lower {L : Nat → Nat} {i d k : Nat}
    (h : ∀ j, i < j → j ≤ i+d → k ≤ L j) :
    prefixSum L i + d*k ≤ prefixSum L (i+d) := by
  induction d with
  | zero => simp only [Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ d ih =>
    rw [← Nat.add_assoc i d 1, sum_step L (i+d), Nat.succ_mul]
    have last := h (i+d+1) (by omega) (by omega)
    have prev := ih (fun j hj hj' => h j hj (by omega))
    omega

variable {p H L : Nat → Nat} {l m E A b c t low : Nat}

private def Paid (L : Nat → Nat) (E c t i : Nat) (cost : Nat → Nat) : Prop :=
  ∀ e, e ≤ E → cost e + prefixSum L (c-1) ≤ L 0 + prefixSum L i + prefixSum L (c+t-1)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem start_paid (P : oddProfile p H L l m E A b c t low) (hc : 1 ≤ c) :
    Paid L E c t 0 (initial p m t (H 0) (H 1)) := by
  intro e he
  have tail : prefixSum L (c-1) + t*(e - p (m-1)) ≤ prefixSum L (c-1+t) := by
    apply sum_lower
    intro j hj hj'
    have h := P.levels j (by omega) (by omega)
    rw [P.ones j (by omega) (by omega)] at h
    omega
  rw [show c-1+t = c+t-1 by omega] at tail
  have first := P.first
  have twice := P.twice
  simp only [initial]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem next_paid (P : oddProfile p H L l m E A b c t low)
    {cost : Nat → Nat} {i : Nat} (hi : i+1 < c) (h : Paid L E c t i cost) :
    Paid L E c t (i+1) (extend p m cost (H (i+1))) := by
  intro e he
  have level := P.levels (i+1) (by omega) (by omega)
  have old := h e he
  rw [sum_step]
  unfold extend
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cannot_stop (P : oddProfile p H L l m E A b c t low)
    {target s r i : Nat} {cost : Nat → Nat}
    (bad : target < E + A) (hr : i+r = c-1)
    (hs : s = H 0 + prefixSum H i + t) (pay : Paid L E c t i cost)
    {k : Nat} (hk : H (i+1) ≤ k)
    (done : stop (p m) (l*m) target r s k cost = true) : False := by
  have area := P.area
  rw [← hr] at area
  have upper := sum_upper P.mono i r k hk
  have lower : prefixSum H i + r*0 ≤ prefixSum H (i+r) :=
    sum_lower (fun _ _ _ => Nat.zero_le _)
  rw [Nat.mul_zero] at lower
  have he : target + 1 - (s + r * k) ≤ E := by omega
  have bound := pay _ he
  rw [← hr] at bound
  have lmono : prefixSum L i + r*0 ≤ prefixSum L (i+r) :=
    sum_lower (fun _ _ _ => Nat.zero_le _)
  rw [Nat.mul_zero] at lmono
  have budget := P.budget
  have outside := P.outside
  unfold stop at done
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at done
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem scan_sound (P : oddProfile p H L l m E A b c t low)
    {target s r i : Nat} {cost : Nat → Nat}
    (bad : target < E + A) (hr : i+r = c-1)
    (hs : s = H 0 + prefixSum H i + t) (pay : Paid L E c t i cost)
    (ok : scan p l m c target r s (H i) cost = true) : False := by
  induction r generalizing i s cost with
  | zero =>
    rw [scan, Bool.or_eq_true] at ok
    rcases ok with done | more
    · exact cannot_stop P bad hr hs pay (P.mono i) done
    · rw [Bool.and_eq_true, Nat.ble_eq] at more
      have eq : i = l/2 := hr.trans (eq_of_beq more.1)
      have scarce := P.scarce
      rw [← eq] at scarce
      have area := P.area
      rw [← hr, Nat.add_zero] at area
      omega
  | succ r ih =>
    rw [scan] at ok
    have hi : i+1 < c := by omega
    have step := descend_at ok (P.mono i) (fun _ hk => cannot_stop P bad hr hs pay hk)
    exact ih (i := i+1) (by omega) (by rw [sum_step]; omega) (next_paid P hi pay) step

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem profileBound (P : oddProfile p H L l m E A b c t low)
    (hl : 5 ≤ l) (_hm : 2 ≤ m) (ok : thin l p (l+m) = true) :
    E+A ≤ p (l+m) - inner l (l+m) := by
  unfold thin at ok
  rw [Nat.add_sub_cancel_left] at ok
  have hb := P.sentinel
  have ceil := P.ceiling
  have cap := P.cap
  have tail := P.tail
  have hc : 1 ≤ c := by omega
  have rows := through_at ok (show 1 ≤ b by omega) ceil
  simp only [if_pos hb, ← cap, ← tail] at rows
  have good := upto_at rows P.size
  apply Nat.le_of_not_gt
  intro bad
  have pay := start_paid P hc
  unfold row at good
  by_cases small : c = 1
  · have hy := P.ones 1 (by omega) (by omega)
    rw [if_pos small, ← hy] at good
    exact scan_sound P bad (by omega) (by rfl) pay good
  · rw [if_neg small] at good
    have hi : 1 < c := by omega
    have step := upto_at good (P.mono 0)
    have pay' := next_paid P hi pay
    exact scan_sound P bad (by omega)
      (by rw [sum_step H 0, show prefixSum H 0 = 0 by rfl, Nat.zero_add]; omega) pay' step

end Erdos556.OddEarly.Fifth
end
