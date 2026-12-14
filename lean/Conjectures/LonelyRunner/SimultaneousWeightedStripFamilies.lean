import Mathlib

namespace LFWeightedFamilies

open scoped Classical
noncomputable section

private structure LFBox where
  s : ℕ
  n : ℕ
  u : ℕ
  h : ℕ
  v : ℕ
  l : ℕ
  bits : ℕ
  w : ℕ

private def lfIn (start len x : ℕ) : Prop :=
  HMod.hMod (x + 443 - HMod.hMod start 443) 443 < len

private abbrev lfWidth : ℕ := 43

private def lfUncovered (v s : Fin 12 → ZMod 443) : Finset (ZMod 443) :=
  Finset.univ.filter fun x : ZMod 443 => ∀ i : Fin 12, lfWidth ≤ (v i * x - s i).val

private def lfGood (k : ℕ) (v : Fin 12 → ZMod 443) (a b c : Fin 12) (z : LFBox) : Prop :=
  ∀ s : Fin 12 → ZMod 443,
    lfIn z.s z.n (s a).val → lfIn z.u z.h (s b).val → lfIn z.v z.l (s c).val →
    k ≤ (lfUncovered v s).card

private def lfProjects (r t : ℕ) (zs : List LFBox) : Prop :=
  ∀ i j : ℕ, i < 443 → j < 443 → ∃ z ∈ zs, ∃ k : ℕ,
    lfIn z.s z.n k ∧ lfIn z.u z.h (i + r * k) ∧ lfIn z.v z.l (j + t * k)

private instance lfFieldFact : Fact (Nat.Prime 443) := ⟨by norm_num⟩

private def lfwWeight (z : LFBox) (x : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight z.w (z.bits * x)) (2 ^ z.bits)

private def lfwSum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i k => k + f i) n

private def lfwWindow (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  lfwSum (fun y => f (t + y)) lfWidth

private def lfwSweep (f : ℕ → ℕ) (t n : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (lfwWindow f t, 0)
    (fun i p => (p.1 + f (t + i + lfWidth) - f (t + i), max p.1 p.2)) n

private def lfwPull (z : LFBox) (d : ZMod 443) (j : ℕ) : ℕ :=
  lfwWeight z (Nat.mod (j * d⁻¹.val) 443)

private def lfwCap (z : LFBox) (d : ZMod 443) (t n : ℕ) : ℕ :=
  (lfwSweep (lfwPull z d) t n).2

private def lfwMax (xs : List (ZMod 443)) (f : ZMod 443 → ℕ) : ℕ :=
  xs.foldr (fun d m => max (f d) m) 0

private theorem lfwMax_spec (xs : List (ZMod 443)) (f : ZMod 443 → ℕ) (d : ZMod 443)
    (hd : d ∈ xs) : f d ≤ lfwMax xs f := by
  induction xs with
  | nil => cases hd
  | cons x xs ih =>
    change f d ≤ max (f x) (lfwMax xs f)
    rcases List.mem_cons.mp hd with h | h
    · rw [h]
      exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

private def lfwBudget (p : Fin 12 → List (ZMod 443)) (a b c : Fin 12) (z : LFBox)
    (i : Fin 12) : ℕ :=
  if i = a then lfwMax (p i) (fun d => lfwCap z d z.s z.n)
  else if i = b then lfwMax (p i) (fun d => lfwCap z d z.u z.h)
  else if i = c then lfwMax (p i) (fun d => lfwCap z d z.v z.l)
  else lfwMax (p i) (fun d => lfwCap z d 0 443)

private def lfwPeak (z : LFBox) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i p => max (lfwWeight z i) p) n

private def lfCert (k : ℕ) (p : Fin 12 → List (ZMod 443)) (a b c : Fin 12) (z : LFBox) : Bool :=
  decide (lfwSum (fun i => if h : i < 12 then lfwBudget p a b c z ⟨i, h⟩ else 0) 12 +
    (k - 1) * lfwPeak z 443 < lfwSum (lfwWeight z) 443)

private theorem lfwSum_spec (f : ℕ → ℕ) (n : ℕ) :
    lfwSum f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [lfwSum]
  | succ n ih =>
    change lfwSum f n + f n = _
    rw [Finset.sum_range_succ, ih]

private theorem lfwStep (f : ℕ → ℕ) (t m : ℕ) :
    lfwSum (fun y => f (t + y)) m + f (t + m) - f t =
      lfwSum (fun y => f (t + 1 + y)) m := by
  have h := (Finset.sum_range_succ (fun j => f (t + j)) m).symm.trans
    (Finset.sum_range_succ' (fun j => f (t + j)) m)
  rw [lfwSum_spec, lfwSum_spec, h, Nat.add_zero, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

private theorem lfwCurrent (f : ℕ → ℕ) (t n : ℕ) :
    (lfwSweep f t n).1 = lfwWindow f (t + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (lfwSweep f t n).1 + f (t + n + lfWidth) - f (t + n) = _
    rw [ih]
    exact lfwStep f (t + n) lfWidth

private theorem lfwUpper (f : ℕ → ℕ) (t n k : ℕ) (hk : k < n) :
    lfwWindow f (t + k) ≤ (lfwSweep f t n).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change _ ≤ max (lfwSweep f t n).1 (lfwSweep f t n).2
    rw [lfwCurrent]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · rw [h]
      exact le_max_left _ _

private def lfwHit (z : LFBox) (d s x : ZMod 443) : ℕ :=
  if (d * x - s).val < lfWidth then lfwWeight z x.val else 0

private theorem lfwArc (z : LFBox) (d : ZMod 443) (hd : d ≠ 0) (t : ℕ) :
    lfwWindow (lfwPull z d) t = ∑ x : ZMod 443, lfwHit z d t x := by
  have hr (y : ℕ) : d * (((t : ZMod 443) + y) * d⁻¹) - t = y := by
    rw [mul_comm _ d⁻¹, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel_left]
  have hy (y : ℕ) (h : y ∈ Finset.range lfWidth) :
      (d * (((t : ZMod 443) + y) * d⁻¹) - t).val = y := by
    rw [hr]
    exact ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp h)
      (by decide : lfWidth ≤ 443))
  unfold lfwWindow lfwHit
  rw [lfwSum_spec, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y : ℕ => ((t : ZMod 443) + y) * d⁻¹)
    (fun x : ZMod 443 => (d * x - t).val) ?_ ?_ hy ?_ ?_
  · intro y h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_eq_of_lt (hy y h) (Finset.mem_range.mp h)⟩
  · intro x h
    exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  · intro x _
    rw [ZMod.natCast_zmod_val, add_sub_cancel, mul_comm d x, mul_assoc, mul_inv_cancel₀ hd,
      mul_one]
  · intro y _
    have h := ZMod.val_natCast 443 ((t + y) * d⁻¹.val)
    rw [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val] at h
    exact congrArg (lfwWeight z) h.symm

private theorem lfwCap_spec (z : LFBox) (d s : ZMod 443) (hd : d ≠ 0) (t n : ℕ)
    (h : lfIn t n s.val) :
    (∑ x : ZMod 443, lfwHit z d s x) ≤ lfwCap z d t n := by
  let k := Nat.mod (s.val + 443 - Nat.mod t 443) 443
  have hk : k < n := h
  have ht : Nat.mod t 443 ≤ s.val + 443 :=
    (Nat.le_of_lt (Nat.mod_lt t (by decide : 0 < 443))).trans (Nat.le_add_left _ _)
  have he : ((k : ℕ) : ZMod 443) = ((s.val + 443 - Nat.mod t 443 : ℕ) : ZMod 443) :=
    ZMod.natCast_mod _ _
  have hm : ((Nat.mod t 443 : ℕ) : ZMod 443) = t := ZMod.natCast_mod _ _
  have hs : ((t + k : ℕ) : ZMod 443) = s := by
    rw [Nat.cast_add, he, Nat.cast_sub ht, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_self, hm, add_zero, add_sub_cancel]
  have hw := lfwUpper (lfwPull z d) t n k hk
  rw [lfwArc z d hd, hs] at hw
  exact hw

private theorem lfwBudget_spec (p : Fin 12 → List (ZMod 443)) (v : Fin 12 → ZMod 443) (a b c : Fin 12) (z : LFBox)
    (hv : ∀ i, v i ∈ p i) (hn : ∀ i, v i ≠ 0) (s : Fin 12 → ZMod 443)
    (ha : lfIn z.s z.n (s a).val) (hb : lfIn z.u z.h (s b).val)
    (hc : lfIn z.v z.l (s c).val) (i : Fin 12) :
    (∑ x : ZMod 443, lfwHit z (v i) (s i) x) ≤ lfwBudget p a b c z i := by
  unfold lfwBudget
  split
  · subst i
    exact le_trans (lfwCap_spec z _ _ (hn a) _ _ ha)
      (lfwMax_spec (p a) (fun d => lfwCap z d z.s z.n) _ (hv a))
  split
  · subst i
    exact le_trans (lfwCap_spec z _ _ (hn b) _ _ hb)
      (lfwMax_spec (p b) (fun d => lfwCap z d z.u z.h) _ (hv b))
  split
  · subst i
    exact le_trans (lfwCap_spec z _ _ (hn c) _ _ hc)
      (lfwMax_spec (p c) (fun d => lfwCap z d z.v z.l) _ (hv c))
  exact le_trans (lfwCap_spec z _ _ (hn i) 0 443 (Nat.mod_lt _ (by decide : 0 < 443)))
    (lfwMax_spec (p i) (fun d => lfwCap z d 0 443) _ (hv i))

private theorem lfwPeak_spec (z : LFBox) (n x : ℕ) (hx : x < n) :
    lfwWeight z x ≤ lfwPeak z n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change _ ≤ max (lfwWeight z n) (lfwPeak z n)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · rw [h]
      exact le_max_left _ _

private theorem lfwTotal_le (v s : Fin 12 → ZMod 443) (z : LFBox) :
    (∑ x : ZMod 443, lfwWeight z x.val) ≤
      (∑ i : Fin 12, ∑ x : ZMod 443, lfwHit z (v i) (s i) x) +
        (lfUncovered v s).card * lfwPeak z 443 := by
  calc
    _ ≤ (∑ x : ZMod 443, ∑ i : Fin 12, lfwHit z (v i) (s i) x) +
          ∑ _ ∈ lfUncovered v s, lfwPeak z 443 := by
      unfold lfUncovered
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      split
      · exact le_trans (lfwPeak_spec z 443 x.val x.val_lt) (Nat.le_add_left _ _)
      · rename_i h
        push Not at h
        obtain ⟨i, hi⟩ := h
        refine le_trans ?_ (Nat.le_add_right _ _)
        refine le_trans ?_ (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i))
        simp [lfwHit, hi]
    _ = _ := by rw [Finset.sum_comm, Finset.sum_const, Nat.nsmul_eq_mul]

private theorem lfCert_spec (k : ℕ) (p : Fin 12 → List (ZMod 443)) (v : Fin 12 → ZMod 443) (a b c : Fin 12) (z : LFBox)
    (hv : ∀ i, v i ∈ p i) (hn : ∀ i, v i ≠ 0) (hc : lfCert k p a b c z = true) :
    lfGood k v a b c z := by
  intro s ha hb hd
  unfold lfCert at hc
  have hlt := of_decide_eq_true hc
  have htot : lfwSum (lfwWeight z) 443 = ∑ x : ZMod 443, lfwWeight z x.val :=
    (lfwSum_spec (lfwWeight z) 443).trans (Fin.sum_univ_eq_sum_range (lfwWeight z) 443).symm
  rw [htot, lfwSum_spec, ← Finset.sum_fin_eq_sum_range (lfwBudget p a b c z)] at hlt
  by_contra hk
  have hcard : (lfUncovered v s).card ≤ k - 1 := Nat.le_sub_one_of_lt (lt_of_not_ge hk)
  apply not_le_of_gt hlt
  refine le_trans (lfwTotal_le v s z) (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hcard))
  exact Finset.sum_le_sum fun i _ => lfwBudget_spec p v a b c z hv hn s ha hb hd i

private def lfmCols (v l d : ℕ) : ℕ :=
  let m := 2 ^ l - 1
  (m ||| (m <<< 443)) >>> (HMod.hMod (d + 443 - HMod.hMod v 443) 443)

private theorem lfmCols_spec (v l d j : ℕ) (hb : (lfmCols v l d).testBit j = true) :
    lfIn v l (j + d) := by
  simp only [lfmCols, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Bool.or_eq_true_iff, Bool.and_eq_true_iff,
    decide_eq_true_eq] at hb
  have hv : HMod.hMod v 443 ≤ d + 443 := by omega
  unfold lfIn
  rw [Nat.add_assoc j d, Nat.add_sub_assoc hv, ← Nat.add_mod_mod, Nat.add_comm j]
  rcases hb with h | ⟨h, h'⟩
  · exact lt_of_le_of_lt (Nat.mod_le _ _) h
  · rw [Nat.mod_eq_sub_mod h]
    exact lt_of_le_of_lt (Nat.mod_le _ _) h'

private def lfmCell (z : LFBox) (r t i k : ℕ) : ℕ :=
  bif Nat.blt (HMod.hMod (i + r * k + 443 - HMod.hMod z.u 443) 443) z.h then
    lfmCols z.v z.l (t * k)
  else 0

private theorem lfmCell_spec (z : LFBox) (r t i j k : ℕ)
    (hb : (lfmCell z r t i k).testBit j = true) :
    lfIn z.u z.h (i + r * k) ∧ lfIn z.v z.l (j + t * k) := by
  unfold lfmCell at hb
  cases he : Nat.blt (HMod.hMod (i + r * k + 443 - HMod.hMod z.u 443) 443) z.h with
  | false =>
    rw [Bool.cond_neg he, Nat.zero_testBit] at hb
    contradiction
  | true =>
    rw [Bool.cond_pos he] at hb
    exact ⟨Nat.blt_eq.mp he, lfmCols_spec _ _ _ _ hb⟩

private def lfmUnion {α : Type} (xs : List α) (f : α → ℕ) : ℕ :=
  xs.foldr (fun x m => f x ||| m) 0

private theorem lfmUnion_spec {α : Type} {xs : List α} {f : α → ℕ} {j : ℕ}
    (hb : (lfmUnion xs f).testBit j = true) : ∃ x ∈ xs, (f x).testBit j = true := by
  induction xs with
  | nil => simp [lfmUnion] at hb
  | cons x xs ih =>
    change (f x ||| lfmUnion xs f).testBit j = true at hb
    rw [Nat.testBit_or] at hb
    rcases Bool.or_eq_true_iff.mp hb with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hbit⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem x hy, hbit⟩

private def lfCover (r t : ℕ) (zs : List LFBox) : Bool :=
  (List.range 443).all fun i =>
    let row := lfmUnion zs fun z =>
      lfmUnion (List.range z.n) fun a => lfmCell z r t i (HMod.hMod z.s 443 + a)
    (row &&& (2 ^ 443 - 1)) == (2 ^ 443 - 1)

private theorem lfCover_spec (r t : ℕ) (zs : List LFBox) (hc : lfCover r t zs = true) :
    lfProjects r t zs := by
  intro i j hi hj
  unfold lfCover at hc
  have he := beq_iff_eq.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
  have hb := congrArg (fun m : ℕ => m.testBit j) he
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj,
    Bool.and_true] at hb
  obtain ⟨z, hz, hbox⟩ := lfmUnion_spec hb
  obtain ⟨a, ha, hcell⟩ := lfmUnion_spec hbox
  refine ⟨z, hz, HMod.hMod z.s 443 + a, ?_, lfmCell_spec z r t i j _ hcell⟩
  unfold lfIn
  rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_mod_right]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (List.mem_range.mp ha)

private theorem lfsIn {start len x : ℕ} (h : lfIn start len x) :
    lfIn start len (x : ZMod 443).val := by
  have hs := (Nat.mod_lt start (show 0 < 443 by decide)).le
  unfold lfIn at h ⊢
  rw [ZMod.val_natCast, Nat.add_sub_assoc hs, Nat.mod_add_mod, ← Nat.add_sub_assoc hs]
  exact h

private theorem lfAvoid (k : ℕ) (v : Fin 12 → ZMod 443) (a b c : Fin 12) (r t : ℕ) (zs : List LFBox)
    (ha : v a ≠ 0) (hb : v b = (r : ZMod 443) * v a) (hd : v c = (t : ZMod 443) * v a)
    (hp : lfProjects r t zs) (hg : ∀ z ∈ zs, lfGood k v a b c z) :
    ∀ s : Fin 12 → ZMod 443, k ≤ (lfUncovered v s).card := by
  intro s
  let i := s b - (r : ZMod 443) * s a
  let j := s c - (t : ZMod 443) * s a
  obtain ⟨z, hz, q, hq, hi, hj⟩ := hp i.val j.val i.val_lt j.val_lt
  let h := (v a)⁻¹ * ((q : ZMod 443) - s a)
  have he : v a * h = (q : ZMod 443) - s a := by
    unfold h
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  let u := fun d : Fin 12 => s d + v d * h
  have ea : u a = (q : ZMod 443) := by
    change s a + v a * h = _
    rw [he]
    ring
  have eb : u b = ((i.val + r * q : ℕ) : ZMod 443) := by
    change s b + v b * h = _
    rw [hb, mul_assoc, he, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold i
    ring
  have ec : u c = ((j.val + t * q : ℕ) : ZMod 443) := by
    change s c + v c * h = _
    rw [hd, mul_assoc, he, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold j
    ring
  have hu : k ≤ (lfUncovered v u).card := hg z hz u (by rw [ea]; exact lfsIn hq)
    (by rw [eb]; exact lfsIn hi) (by rw [ec]; exact lfsIn hj)
  unfold lfUncovered at hu ⊢
  refine le_trans hu (Finset.card_le_card_of_injOn (fun x : ZMod 443 => x - h) ?_ ?_)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro d
    have e : v d * (x - h) - s d = v d * x - u d := by
      change v d * (x - h) - s d = v d * x - (s d + v d * h)
      ring
    rw [e]
    exact (Finset.mem_filter.mp hx).2 d
  · intro x _ y _ hxy
    exact sub_left_inj.mp hxy

private theorem lfRun (k : ℕ) (p : Fin 12 → List (ZMod 443)) (v : Fin 12 → ZMod 443)
    (b : Fin 12) (r t : ℕ) (z w : LFBox)
    (hv : ∀ i, v i ∈ p i) (hz : ∀ i, (0 : ZMod 443) ∉ p i)
    (ha : v 0 = 1) (hb : v b = (r : ZMod 443)) (hc : v 11 = (t : ZMod 443))
    (hm : lfCover r t [z, w] = true)
    (hz1 : lfCert k p 0 b 11 z = true) (hz2 : lfCert k p 0 b 11 w = true) :
    ∀ s : Fin 12 → ZMod 443, k ≤ (lfUncovered v s).card := by
  have hn (i : Fin 12) : v i ≠ 0 := by
    intro h
    have hi := hv i
    rw [h] at hi
    exact hz i hi
  refine lfAvoid k v 0 b 11 r t [z, w] (hn 0) (by rw [hb, ha, mul_one])
    (by rw [hc, ha, mul_one]) (lfCover_spec _ _ _ hm) ?_
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · rw [h]
    exact lfCert_spec k p v 0 b 11 z hv hn hz1
  · have e := List.mem_singleton.mp h
    rw [e]
    exact lfCert_spec k p v 0 b 11 w hv hn hz2

private def lfA1 : LFBox :=
  ⟨397, 51, 391, 32, 387, 71, 7,
    0x116000633b10000000000000000000000000000000b1a000000064000000299c2c9000000000000000024124680066c90323a0000b000d48000e1320260001b6e00000000000001e407ff42742a0000e0000400001b3d0e600025ba01046009065652a40005f60caf8001fc00000000250003fde01ffd0f98e00008c003c300031bf4dfc000db6ca8aa60361a4ef7f00ff810f2fe0001a005400000e006a3d7807eb046aff01498b91774000e505b640003fdc32da800b46c4b8ee03c6c25fff800110000000002fca0244201fac15e1fc06e341807d0003fa487fc000ef3cc990001d800103b80ab627e9fe0001b00000000001098fe0007ec49e6c70138d8812f0000ff3d45f000258004000001e1423e84030b560cbf800000000000002f543560000c12a28e00001000002000fe8818ce8000000000000002390034000608986900000000000000000000000000000000000000000060100135ecd40000000000000000000000000000000000000⟩

private def lfB1 : LFBox :=
  ⟨397, 51, 422, 32, 387, 71, 7,
    0xa19af2600230000000000000000000000000000000000000000000d2c11300000680721000000000000001d460345f8040000000200047449580000b06aa5e00000000000001fd9306b840427c1028f0000002012c000bea27ff0001e09106e7008f353e2fc0007f30840000000000360007fd33ec5501de00000ec00032667f70003fc349fc000fa0031adc03ff02b63f0085200655e00000000220001fff92d9e00777024dda0141b19b9fc000c8da0f20002e8b72c6900ff548d8fc02f1ed401c000000a80340007fe48707f01f9ea735b00531456ded0003fa67f8c000861c0460001c4c1febf80bdfc0004a000000003f80017d930be00052a4b0cc80032080752c000cc8678d0000800007000055a04fafe03c800000000000003736000134099c0000a4180160001d64819330140889480000000000000001216394c0000000c80000000d1600000000000000000000000000000221dc60000b020000000000000000000000000000000000000000⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfCover1 : lfCover 9 71 [lfA1, lfB1] = true := by
  decide +kernel

private def lfA2 : LFBox :=
  ⟨393, 59, 403, 20, 375, 95, 5,
    0x40000000000a000000000000000000000000000000e00280030000800300123000000308da8020038000600068090001b202603048007000c7038007c20c8814002e2076000401ac03d70400098061e89f9053005fc12eb9d0a00ee012d90fe40fb81da03960664037cc0f83ff07fe0f8011c01fc06fe0ae00cf93ff0672403e00067eafdc1d6833b07e80e3800f90df07fe1ffc18022bf03ea0cd412f81ff046e0c348088df06ca5f502b905620c201f20008046e077c1f00ee001fa00d0008801d003e064c809000f01520364000504059803002c400060c001170000018006840000002002000480030000000000000018000000000006000000000000000000000000000000000000⟩

private def lfB2 : LFBox :=
  ⟨393, 59, 422, 20, 375, 95, 5,
    0xc0000000000030000000000000060024004000100000002d000c00000e8801800c0025800180cb00a8000326024a0780120126c07c00e801100281074e005c60f83ee05e2040004f8118046a0cd40afca4d83c71011b805e20fbc1f902b9055e0fd500c03ff0ffe0f989f001dc053e0de40de82ff57f20041e026720ffc9f6031507f60e3c188801f07fe0ffc1f01be604b20b7014e81df04be1cd88071c14839dd903eb06280cbc5d08c1300200bf818d0200043a015c00a0059007e00700e6000e002401c120934008100d00300001c00041569180000001a40018001001800500070000000000000000000000000000001400000000002000000000000000000000⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfCover2 : lfCover 135 150 [lfA2, lfB2] = true := by
  decide +kernel

private def lfY : List (ZMod 443) :=
  [4, 8]

private theorem lfMemY {d : ZMod 443} (h : d ∈ ({4, 8} : Finset (ZMod 443))) :
    d ∈ lfY := by
  simpa only [lfY, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton] using h

private def lfZ : List (ZMod 443) :=
  [5, 7, 10, 12]

private theorem lfMemZ {d : ZMod 443} (h : d ∈ ({5, 7, 10, 12} : Finset (ZMod 443))) :
    d ∈ lfZ := by
  simpa only [lfZ, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton] using h

private def lfX : List (ZMod 443) :=
  [2, 3, 4, 5, 6, 7, 8, 9]

private theorem lfMemX {d : ZMod 443} (h : d ∈ ({2, 3, 4, 5, 6, 7, 8, 9} : Finset (ZMod 443))) :
    d ∈ lfX := by
  simpa only [lfX, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton] using h

private def lfE : List (ZMod 443) :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16]

private theorem lfMemE {d : ZMod 443} (h : d ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16} : Finset (ZMod 443))) :
    d ∈ lfE := by
  simpa only [lfE, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton] using h

private def lfT : List (ZMod 443) :=
  [10, 2, 3, 4, 5, 6, 7, 8, 9]

private theorem lfMemT {d : ZMod 443} (h : d ∈ ({10, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (ZMod 443))) :
    d ∈ lfT := by
  simpa only [lfT, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton] using h

private def lfD : List (ZMod 443) :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 27, 28, 32, 35, 46, 56, 63, 126, 153, 162, 202, 214, 217, 218, 219, 220]

private theorem lfMemD {d : ZMod 443} (h : d ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 27, 28, 32, 35, 46, 56, 63, 126, 153, 162, 202, 214, 217, 218, 219, 220} : Finset (ZMod 443))) :
    d ∈ lfD := by
  simpa only [lfD, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton] using h

private def lfP1 : Fin 12 → List (ZMod 443) :=
  ![[1], [2], [3], lfY, lfZ, [6], lfZ, lfY, [9], lfZ, lfZ, [71]]

private theorem lfNZ1 : ∀ i, (0 : ZMod 443) ∉ lfP1 i := by
  intro i
  fin_cases i <;> decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfTest1A : lfCert 2 lfP1 0 8 11 lfA1 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfTest1B : lfCert 2 lfP1 0 8 11 lfB1 = true := by
  decide +kernel

private def lfP2 : Fin 12 → List (ZMod 443) :=
  ![[1], lfX, lfX, lfX, lfX, lfX, lfX, lfX, lfX, lfE, [135], [150]]

private theorem lfNZ2 : ∀ i, (0 : ZMod 443) ∉ lfP2 i := by
  intro i
  fin_cases i <;> decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfTest2A : lfCert 3 lfP2 0 10 11 lfA2 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfTest2B : lfCert 3 lfP2 0 10 11 lfB2 = true := by
  decide +kernel

private def lfP3 : Fin 12 → List (ZMod 443) :=
  ![[1], lfT, lfT, lfT, lfT, lfT, lfT, lfT, lfT, lfT, [135], [150]]

private theorem lfNZ3 : ∀ i, (0 : ZMod 443) ∉ lfP3 i := by
  intro i
  fin_cases i <;> decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfTest3A : lfCert 1 lfP3 0 10 11 lfA2 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfTest3B : lfCert 1 lfP3 0 10 11 lfB2 = true := by
  decide +kernel

private def lfP4 : Fin 12 → List (ZMod 443) :=
  ![[1], [2], [3], [4], lfD, [6], [7], [8], [9], lfD, [135], [150]]

private theorem lfNZ4 : ∀ i, (0 : ZMod 443) ∉ lfP4 i := by
  intro i
  fin_cases i <;> decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfTest4A : lfCert 1 lfP4 0 10 11 lfA2 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfTest4B : lfCert 1 lfP4 0 10 11 lfB2 = true := by
  decide +kernel

private def lfP5 : Fin 12 → List (ZMod 443) :=
  ![[1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [135], [150]]

private theorem lfNZ5 : ∀ i, (0 : ZMod 443) ∉ lfP5 i := by
  intro i
  fin_cases i <;> decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfTest5A : lfCert 4 lfP5 0 10 11 lfA2 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
private theorem lfTest5B : lfCert 4 lfP5 0 10 11 lfB2 = true := by
  decide +kernel

end
end LFWeightedFamilies

open LFWeightedFamilies

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
theorem Conjectures.LonelyRunner.SimultaneousWeightedStripFamilies : (by
  classical
  exact
    let Q : (Fin 12 → ZMod 443) → ℕ → Prop := fun d h =>
      ∀ s : Fin 12 → ZMod 443,
        h ≤ (Finset.univ.filter (fun x : ZMod 443 =>
          ∀ i, 43 ≤ (d i * x - s i).val)).card
    let Y : Finset (ZMod 443) := {4,8}
    let Z : Finset (ZMod 443) := {5,7,10,12}
    let X : Finset (ZMod 443) := {2,3,4,5,6,7,8,9}
    let E : Finset (ZMod 443) := {2,3,4,5,6,7,8,9,10,12,14,16}
    let D : Finset (ZMod 443) := {2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,
      27,28,32,35,46,56,63,126,153,162,202,214,217,218,219,220}
    (∀ a ∈ Y, ∀ b ∈ Y, ∀ z : Fin 4 → ZMod 443, (∀ i, z i ∈ Z) →
      Q ![1,2,3,a,z 0,6,z 1,b,9,z 2,z 3,71] 2) ∧
    (∀ y : Fin 8 → ZMod 443, (∀ i, y i ∈ X) → ∀ z ∈ E,
      Q ![1,y 0,y 1,y 2,y 3,y 4,y 5,y 6,y 7,z,135,150] 3) ∧
    (∀ y : Fin 9 → ZMod 443, (∀ i, y i ∈ insert 10 X) →
      Q ![1,y 0,y 1,y 2,y 3,y 4,y 5,y 6,y 7,y 8,135,150] 1) ∧
    (∀ y ∈ D, ∀ z ∈ D, Q ![1,2,3,4,y,6,7,8,9,z,135,150] 1) ∧
    Q ![1,2,3,4,5,6,7,8,9,10,135,150] 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb z hz
    refine lfRun 2 lfP1 ![1, 2, 3, a, z 0, 6, z 1, b, 9, z 2, z 3, 71]
      8 9 71 lfA1 lfB1 ?_ lfNZ1 rfl rfl rfl lfCover1 lfTest1A lfTest1B
    intro i
    fin_cases i
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact lfMemY (ha)
    · exact lfMemZ (hz 0)
    · exact List.mem_cons_self
    · exact lfMemZ (hz 1)
    · exact lfMemY (hb)
    · exact List.mem_cons_self
    · exact lfMemZ (hz 2)
    · exact lfMemZ (hz 3)
    · exact List.mem_cons_self
  · intro y hy z hz
    refine lfRun 3 lfP2 ![1, y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, z, 135, 150]
      10 135 150 lfA2 lfB2 ?_ lfNZ2 rfl rfl rfl lfCover2 lfTest2A lfTest2B
    intro i
    fin_cases i
    · exact List.mem_cons_self
    · exact lfMemX (hy 0)
    · exact lfMemX (hy 1)
    · exact lfMemX (hy 2)
    · exact lfMemX (hy 3)
    · exact lfMemX (hy 4)
    · exact lfMemX (hy 5)
    · exact lfMemX (hy 6)
    · exact lfMemX (hy 7)
    · exact lfMemE (hz)
    · exact List.mem_cons_self
    · exact List.mem_cons_self
  · intro y hy
    refine lfRun 1 lfP3 ![1, y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, y 8, 135, 150]
      10 135 150 lfA2 lfB2 ?_ lfNZ3 rfl rfl rfl lfCover2 lfTest3A lfTest3B
    intro i
    fin_cases i
    · exact List.mem_cons_self
    · exact lfMemT (hy 0)
    · exact lfMemT (hy 1)
    · exact lfMemT (hy 2)
    · exact lfMemT (hy 3)
    · exact lfMemT (hy 4)
    · exact lfMemT (hy 5)
    · exact lfMemT (hy 6)
    · exact lfMemT (hy 7)
    · exact lfMemT (hy 8)
    · exact List.mem_cons_self
    · exact List.mem_cons_self
  · intro y hy z hz
    refine lfRun 1 lfP4 ![1, 2, 3, 4, y, 6, 7, 8, 9, z, 135, 150]
      10 135 150 lfA2 lfB2 ?_ lfNZ4 rfl rfl rfl lfCover2 lfTest4A lfTest4B
    intro i
    fin_cases i
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact lfMemD (hy)
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact lfMemD (hz)
    · exact List.mem_cons_self
    · exact List.mem_cons_self
  · refine lfRun 4 lfP5 ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 135, 150]
      10 135 150 lfA2 lfB2 ?_ lfNZ5 rfl rfl rfl lfCover2 lfTest5A lfTest5B
    intro i
    fin_cases i <;> exact List.mem_cons_self
