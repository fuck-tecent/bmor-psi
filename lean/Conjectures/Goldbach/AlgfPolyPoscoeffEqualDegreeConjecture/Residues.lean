import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Binary
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Progressions

/-! Kronecker substitution for cyclic convolution. With radix B,
reduction modulo B^q-1 wraps powers at the length of the cycle. -/

namespace PosSplit.Rec
open Finset

variable {q B : ℕ} [NeZero q]

/-- Pack a vector on a cyclic group as a natural number in radix B. -/
def pack (B : ℕ) (f : ZMod q → ℕ) : ℕ := ∑ j, f j * B^j.val

theorem pack_add (B : ℕ) (f g : ZMod q → ℕ) :
    pack B (fun i => f i + g i) = pack B f + pack B g := by
  simp only [pack, add_mul, sum_add_distrib]

theorem pack_sum {ι : Type*} (B : ℕ) (s : Finset ι) (F : ι → ZMod q → ℕ) :
    pack B (fun i => ∑ k ∈ s, F k i) = ∑ k ∈ s, pack B (F k) := by
  simp only [pack, Finset.sum_mul]
  exact sum_comm

theorem pack_range (B : ℕ) (f : ZMod q → ℕ) :
    pack B f = ∑ j ∈ range q, f j * B^j := by
  refine sum_nbij' ZMod.val (fun j => (j : ZMod q))
    (fun a _ => mem_range.mpr a.val_lt) (fun _ _ => mem_univ _)
    (fun a _ => ZMod.natCast_zmod_val a) (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h)) ?_
  intro a _
  rw [ZMod.natCast_zmod_val]

theorem pack_const (hB : 2 ≤ B) (v : ℕ) :
    pack (q:=q) B (fun _ => v) = v * ((B^q-1)/(B-1)) := by
  rw [pack_range, ← Finset.mul_sum, ← geom_sum_mul_of_one_le (show 1 ≤ B by omega) q,
    Nat.mul_div_cancel _ (by omega)]

private lemma pack_max (hB : 2 ≤ B) :
    pack (q:=q) B (fun _ => B-1) = B^q-1 := by
  rw [pack_range, ← Finset.mul_sum, mul_comm,
    geom_sum_mul_of_one_le (show 1 ≤ B by omega)]

theorem pack_lt (hB : 2 ≤ B) {f : ZMod q → ℕ} (hf : ∀ i, f i < B) :
    pack B f < B^q := by
  have hp : 1 ≤ B^q := Nat.one_le_pow q B (by omega)
  have hm : pack B f ≤ B^q-1 := by
    rw [← pack_max (q:=q) hB]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by change f i ≤ B-1; have := hf i; omega)
  omega

theorem pack_lt_sub (hB : 2 ≤ B) {f : ZMod q → ℕ} (hf : ∀ i, f i < B-1) :
    pack B f < B^q-1 := by
  rw [← pack_max (q:=q) hB]
  exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    Nat.mul_lt_mul_of_pos_right (hf i) (pow_pos (by omega) _)

private lemma digit_sum (B v m : ℕ) :
    (∑ i ∈ range m, (v / B^i % B) * B^i) = v % B^m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, mul_comm (v / B^m % B)]

theorem pack_digit (_hB : 2 ≤ B) (v : ℕ) (hv : v < B^q) :
    pack (q:=q) B (fun j => (v / B^j.val) % B) = v := by
  rw [pack_range, ← Nat.mod_eq_of_lt hv, ← digit_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [ZMod.val_natCast_of_lt (mem_range.mp hi), digit_sum, Nat.mod_eq_of_lt hv]

private lemma digit_extract (hB : 2 ≤ B) {m i : ℕ} {f : ℕ → ℕ}
    (hf : ∀ k, f k < B) (hi : i < m) :
    (∑ k ∈ range m, f k * B^k) / B^i % B = f i := by
  induction m generalizing i f with
  | zero => omega
  | succ m ih =>
    have he : (∑ k ∈ range (m+1), f k * B^k) =
        f 0 + B * ∑ k ∈ range m, f (k+1) * B^k := by
      rw [sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      exact congrArg (f 0 + ·) (sum_congr rfl fun k _ => by ring)
    rw [he]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    | succ i =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (f := fun k => f (k+1)) (fun k => hf _) (by omega)

theorem pack_extract (hB : 2 ≤ B) {f : ZMod q → ℕ} (hf : ∀ i, f i < B) (i : ZMod q) :
    pack B f / B^i.val % B = f i := by
  rw [pack_range, digit_extract (f := fun k => f k) hB (fun _ => hf _) i.val_lt,
    ZMod.natCast_zmod_val]

theorem pack_inj (hB : 2 ≤ B) {f g : ZMod q → ℕ}
    (hf : ∀ i, f i < B-1) (hg : ∀ i, g i < B-1)
    (he : pack B f ≡ pack B g [MOD B^q-1]) : f = g := by
  have hx := he.eq_of_lt_of_lt (pack_lt_sub hB hf) (pack_lt_sub hB hg)
  funext i
  have hf' (j) : f j < B := (hf j).trans_le (Nat.sub_le _ _)
  have hg' (j) : g j < B := (hg j).trans_le (Nat.sub_le _ _)
  rw [← pack_extract hB hf', hx, pack_extract hB hg']

omit [NeZero q] in
private lemma cyclic_power (hB : 2 ≤ B) (m : ℕ) :
    B^(m % q) ≡ B^m [MOD B^q-1] := by
  have h := (Nat.modEq_sub (Nat.one_le_pow q B (by omega))).pow (m/q)
  rw [one_pow, ← pow_mul] at h
  have hh := h.mul_left (B^(m % q))
  rw [mul_one, ← pow_add, Nat.mod_add_div] at hh
  exact hh.symm

theorem pack_mul (hB : 2 ≤ B) (f g : ZMod q → ℕ) :
    pack B (fun i => ∑ j, f j * g (i-j)) ≡ pack B f * pack B g [MOD B^q-1] := by
  rw [pack, pack, pack, Finset.sum_mul]
  simp only [Finset.sum_mul]
  rw [sum_comm]
  apply Nat.ModEq.sum
  intro j _
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft j)
    (fun i => f j * g (i-j) * B^i.val)]
  apply Nat.ModEq.sum
  intro i _
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, ZMod.val_add]
  refine ((cyclic_power (q:=q) hB (j.val+i.val)).mul_left (f j * g i)).trans ?_
  rw [pow_add, show f j * g i * (B^j.val * B^i.val) =
    f j * B^j.val * (g i * B^i.val) by ring]

end PosSplit.Rec

/-! Indexing a finite cyclic group by its canonical integer representatives. -/

namespace PosSplit.Rec
open Finset

theorem sum_zmod_range {q : ℕ} [NeZero q] (f : ℕ → ℕ) :
    (∑ j : ZMod q, f j.val) = ∑ i ∈ Finset.range q, f i := by
  refine sum_bij (fun j _ => j.val) (fun j _ => mem_range.mpr j.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective q h) ?_ (fun _ _ => rfl)
  intro j hj
  exact ⟨j, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hj)⟩

theorem sub_zmod_val {q : ℕ} [NeZero q] (i j : ZMod q) :
    (i-j).val = (i.val+q-j.val) % q := by
  rw [← ZMod.val_natCast, Nat.cast_sub (by have := j.val_lt; omega), Nat.cast_add]
  simp

end PosSplit.Rec

/-! Centering a convolution on a finite additive group removes all
coefficients in the range where the first factor is uniform. -/

noncomputable section
namespace PosSplit.Rec

open Finset

variable {I : Type} [Fintype I]

def center (L : ℕ → I → ℝ) (n : ℕ) (i : I) : ℝ :=
  (Fintype.card I : ℝ) * L n i - ∑ k, L n k

theorem center_sum (L : ℕ → I → ℝ) (n : ℕ) :
    ∑ i, center L n i = 0 := by
  simp only [center, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sub_self]

variable [AddCommGroup I]

private theorem center_conv (a : I → ℝ) (L : ℕ → I → ℝ) (m : ℕ) (i : I) :
    (∑ j, a j * center L m (i-j)) =
      (Fintype.card I : ℝ) * (∑ j, a j * L m (i-j)) - ∑ k, ∑ j, a j * L m (k-j) := by
  rw [sum_comm (f := fun k j => a j * L m (k-j)), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, show (∑ k, L m (k-j)) = ∑ k, L m k from
    Equiv.sum_comp (Equiv.subRight j) (L m)]
  unfold center
  ring

variable [DecidableEq I]

theorem center_rec {D : ℕ} {A L : ℕ → I → ℝ} (hd : 0 < D)
    (h0 : ∀ i, A 0 i = if i = 0 then 1 else 0)
    (hu : ∀ n, D ≤ n → ∀ i j, A n i = A n j)
    (hc : ∀ (n : ℕ) i, (n:ℝ) * A n i = ∑ d ∈ range n, ∑ k, A d k * L (n-d) (i-k))
    {n : ℕ} (hn : D ≤ n) (i : I) :
    center L n i + (∑ k ∈ Icc 1 (D-1), ∑ j, A k j * center L (n-k) (i-j)) = 0 := by
  have hz : center A n i = 0 := by
    rw [center, sum_congr rfl (fun j _ => hu n hn j i)]
    simp
  have hfull : (∑ d ∈ range n, ∑ j, A d j * center L (n-d) (i-j)) = 0 := by
    simp_rw [center_conv]
    rw [sum_sub_distrib, ← mul_sum, sum_comm (f := fun d k => ∑ j, A d j * L (n-d) (k-j))]
    simp_rw [← hc]
    rw [← mul_sum]
    unfold center at hz
    linear_combination (n:ℝ) * hz
  have hshort : (∑ d ∈ range D, ∑ j, A d j * center L (n-d) (i-j)) = 0 := by
    apply Eq.trans _ hfull
    refine sum_subset (range_mono hn) fun d _ hd' => ?_
    have hD : D ≤ d := le_of_not_gt (fun h => hd' (mem_range.mpr h))
    rw [sum_congr rfl (fun j _ => congrArg (fun x => x * center L (n-d) (i-j))
      (hu d hD j 0)), ← mul_sum]
    rw [show (∑ j, center L (n-d) (i-j)) = ∑ j, center L (n-d) j from
      Equiv.sum_comp (Equiv.subLeft i) (center L (n-d)), center_sum, mul_zero]
  have hsplit : range D = insert 0 (Icc 1 (D-1)) := by
    ext d
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hsplit, sum_insert (by simp)] at hshort
  simpa only [h0, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    Nat.sub_zero, sub_zero] using hshort

end PosSplit.Rec

end

/-! A finite test for decay in a group-valued linear recurrence.
One multiplies the recurrence by a short series of translations.
Constant functions annihilate any vector whose coordinate sum is zero,
so each auxiliary vector can be shifted to have nonnegative entries. -/

noncomputable section
namespace PosSplit.Rec
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def action (a : G → ℕ) (v : G → ℝ) (i : G) : ℝ :=
  ∑ j, (a j:ℝ) * v (i-j)

def cyclic (a b : G → ℕ) (i : G) : ℕ := ∑ j, a j * b (i-j)

def keys (h r t : ℕ) : Finset ℕ :=
  (Icc 1 r).filter fun k => k ≤ t ∧ t-k < h

def size (b : G → ℕ) (c : ℕ) : ℕ := ∑ x : G, Nat.dist (b x) c

structure Contract (h r : ℕ) (A B : ℕ → G → ℕ) (C K : ℕ → ℕ) : Prop where
  pos : 0 < h
  start : ∀ i : G, B 0 i = if i = 0 then 1 else 0
  row : ∀ t : ℕ, 0 < t → t < h+r → ∀ i, B t i +
    (∑ k ∈ keys h r t, cyclic (A k) (B (t-k)) i) = C t
  small : (∑ j ∈ range r, size (B (h+j)) (K j) * 4^(h+j) * 7^(r-j)) ≤ 7^(h+r)

structure Recurrence (r : ℕ) (A : ℕ → G → ℕ) (W : ℕ → G → ℝ) : Prop where
  vanish : ∀ n, ∑ i, W n i = 0
  step : ∀ n, r < n → ∀ i, W n i + (∑ k ∈ Icc 1 r, action (A k) (W (n-k)) i) = 0

omit [DecidableEq G] in
private theorem action_cyclic (a b : G → ℕ) (v : G → ℝ) (i : G) :
    action (cyclic a b) v i = action b (action a v) i := by
  unfold action cyclic
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset G)) (f := fun y j =>
    (b y:ℝ) * ((a j:ℝ) * v (i-y-j)))]
  refine sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun x => ?_
  change (a j:ℝ) * b (x-j) * v (i-x) = (b (x-j):ℝ) * (a j * v (i-(x-j)-j))
  rw [show i-(x-j)-j=i-x by abel]
  ring

private theorem diagonal_sum (h r : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ t ∈ range (h+r), ∑ k ∈ keys h r t, f (t-k) k) =
    ∑ u ∈ range h, ∑ k ∈ Icc 1 r, f u k := by
  unfold keys
  simp_rw [sum_filter]
  rw [sum_comm, sum_comm (s := range h)]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_Icc] at hk
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => u+k) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_range] at *
    omega
  · intro a _ b _ he
    omega
  · intro t ht
    simp only [mem_filter, mem_range] at ht
    exact ⟨t-k, mem_range.mpr ht.2.2, by omega⟩
  · intro u _
    rw [Nat.add_sub_cancel]

variable {h r : ℕ} {A B : ℕ → G → ℕ} {C K : ℕ → ℕ} {W : ℕ → G → ℝ}

private theorem row_action (T : Contract h r A B C K) (D : Recurrence r A W)
    {n t : ℕ} (ht : t < h+r) (i : G) :
    action (B t) (W (n-t)) i +
      (∑ k ∈ keys h r t, action (cyclic (A k) (B (t-k))) (W (n-t)) i) =
    if t = 0 then W n i else 0 := by
  rcases t.eq_zero_or_pos with rfl | hp
  · have he : keys h r 0 = ∅ := by
      ext k
      simp only [keys, mem_filter, mem_Icc, notMem_empty, iff_false]
      omega
    simp only [he, sum_empty, add_zero, Nat.sub_zero, action, T.start,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul, sum_ite_eq',
      mem_univ, ite_true, sub_zero]
  rw [ite_eq_right hp.ne']
  unfold action
  rw [sum_comm (s := keys h r t), ← sum_add_distrib]
  have hz : ∑ j, W (n-t) (i-j) = 0 := ((Equiv.subLeft i).sum_comp (W (n-t))).trans (D.vanish _)
  calc
    _ = ∑ j, (C t:ℝ) * W (n-t) (i-j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [← T.row _ hp ht j, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul]
    _ = 0 := by rw [← Finset.mul_sum, hz, mul_zero]

theorem Contract.expand (T : Contract h r A B C K) (D : Recurrence r A W)
    {n : ℕ} (hn : h+r ≤ n) (i : G) :
    W n i = ∑ j ∈ range r, action (B (h+j)) (W (n-(h+j))) i := by
  have hs (u : ℕ) (hu : u ∈ range h) :
      action (B u) (W (n-u)) i +
        (∑ k ∈ Icc 1 r, action (cyclic (A k) (B u)) (W (n-(u+k))) i) = 0 := by
    have hlt := mem_range.mp hu
    simp_rw [action_cyclic, ← Nat.sub_sub]
    unfold action
    rw [sum_comm (s := Icc 1 r), ← sum_add_distrib]
    refine sum_eq_zero fun x _ => ?_
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_eq_zero_of_right _ (D.step _ (by omega) _)
  let F (u k : ℕ) := action (cyclic (A k) (B u)) (W (n-(u+k))) i
  have H : (∑ t ∈ range (h+r), (action (B t) (W (n-t)) i +
      ∑ k ∈ keys h r t, F (t-k) k)) = W n i := by
    have hp := T.pos
    calc
      _ = ∑ t ∈ range (h+r), if t = 0 then W n i else 0 := by
        refine sum_congr rfl fun t ht => ?_
        rw [← row_action T D (mem_range.mp ht) i]
        exact congrArg (_ + ·) (sum_congr rfl fun k hk => by
          unfold F
          rw [Nat.sub_add_cancel (mem_filter.mp hk).2.1])
      _ = W n i := by simp [show 0 < h+r by omega]
  rw [sum_add_distrib, diagonal_sum, sum_range_add] at H
  have he := sum_eq_zero hs
  rw [sum_add_distrib] at he
  unfold F at H
  linarith only [H, he]

private theorem cast_distance (x y : ℕ) :
    (Nat.dist x y:ℝ) = |(x:ℝ)-y| := by
  rcases le_total y x with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

omit [DecidableEq G] in
private theorem action_bound (b : G → ℕ) (c : ℕ) {v : G → ℝ} (hv : ∑ i, v i = 0)
    {d : ℝ} (hd : ∀ i, |v i| ≤ d) (i : G) :
    |action b v i| ≤ (size b c:ℝ) * d := by
  have hz : ∑ j, v (i-j) = 0 := ((Equiv.subLeft i).sum_comp v).trans hv
  have he : action b v i = ∑ j, ((b j:ℝ)-c) * v (i-j) := by
    simp only [sub_mul, sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero, action]
  rw [he, size, Nat.cast_sum, Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul, cast_distance]
  exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _)

private theorem Contract.real_bound (T : Contract h r A B C K) :
    ∑ j ∈ range r, ((size (B (h+j)) (K j):ℝ) * (7/4:ℝ)^(r-j)) ≤ (7/4:ℝ)^(h+r) := by
  have hm : (∑ j ∈ range r, ((size (B (h+j)) (K j):ℝ) * 4^(h+j) * 7^(r-j))) ≤
      (7:ℝ)^(h+r) := by exact_mod_cast T.small
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (4:ℝ)^(h+r))
  rw [← mul_pow, show (7/4:ℝ)*4 = 7 by norm_num, Finset.sum_mul]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hm
  intro j hj
  have hj' := mem_range.mp hj
  calc
    _ = (size (B (h+j)) (K j):ℝ) * 4^(h+j) * ((7/4:ℝ)^(r-j)*4^(r-j)) := by
      conv_lhs =>
        rhs
        rw [show h+r = (h+j)+(r-j) by omega, pow_add]
      ring
    _ = _ := by rw [← mul_pow, show (7/4:ℝ)*4 = 7 by norm_num]

theorem Contract.decay (T : Contract h r A B C K) (D : Recurrence r A W)
    {c : ℝ} (hc : 0 ≤ c)
    (base : ∀ n, n < h+r → ∀ i, |W n i| ≤ c * (7/4:ℝ)^n)
    (n : ℕ) (i : G) : |W n i| ≤ c * (7/4:ℝ)^n := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    rcases lt_or_ge n (h+r) with hl | hn
    · exact base n hl i
    rw [T.expand D hn]
    let d := c * (7/4:ℝ)^(n-(h+r))
    have hp : 0 ≤ d := by unfold d; positivity
    calc
      _ ≤ ∑ j ∈ range r, (size (B (h+j)) (K j):ℝ) * (7/4:ℝ)^(r-j) * d := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro j hj
        have hj' := mem_range.mp hj
        rw [mul_assoc]
        refine action_bound _ _ (D.vanish _) ?_ _
        intro x
        have hh := T.pos
        refine (ih (n-(h+j)) (by omega) x).trans_eq ?_
        dsimp only [d]
        rw [show n-(h+j) = (r-j)+(n-(h+r)) by omega, pow_add]
        ring
      _ ≤ (7/4:ℝ)^(h+r) * d := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right T.real_bound hp
      _ = _ := by
        unfold d
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hn]

end PosSplit.Rec

end

/-! Packing the second coordinate of convolution on a product of cycles. -/

namespace PosSplit.Rec
open Finset

variable {p q B : ℕ} [NeZero p] [NeZero q]

def row (B : ℕ) (f : ZMod p × ZMod q → ℕ) (i : ZMod p) : ℕ :=
  pack B (fun j => f (i,j))

theorem row_mul (hB : 2 ≤ B) (f g : ZMod p × ZMod q → ℕ) (i : ZMod p) :
    row B (fun x => ∑ y : ZMod p × ZMod q, f y * g (x-y)) i ≡
      ∑ t : ZMod p, row B f t * row B g (i-t) [MOD B^q-1] := by
  unfold row
  simp only [Fintype.sum_prod_type]
  rw [pack_sum]
  apply Nat.ModEq.sum
  intro t _
  exact pack_mul hB (fun j => f (t,j)) (fun j => g (i-t,j))

theorem row_sum_mul (hB : 2 ≤ B) {ι : Type} (s : Finset ι)
    (f g : ι → ZMod p × ZMod q → ℕ) (a : ZMod p × ZMod q → ℕ) (i : ZMod p) :
    row B (fun x => a x + ∑ k ∈ s, ∑ y : ZMod p × ZMod q, f k y * g k (x-y)) i ≡
      row B a i + ∑ k ∈ s, ∑ t : ZMod p, row B (f k) t * row B (g k) (i-t) [MOD B^q-1] := by
  rw [row, pack_add, pack_sum]
  exact (Nat.ModEq.sum (fun k _ => row_mul hB (f k) (g k) i)).add_left (row B a i)

end PosSplit.Rec

/-! Binary polynomial multiplication and long division for short residue systems. -/

namespace PosSplit.Rec
open Polynomial BitPoly

def timesAux (a : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) fun _ recFn b =>
    Nat.xor (Nat.mul (Nat.land b 1) a) (Nat.shiftLeft (recFn (Nat.shiftRight b 1)) 1)

def timesWord (a b : ℕ) : ℕ := timesAux a (Nat.add (Nat.log2 b) 1) b

def remAux (m d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun x => x) fun j recFn x =>
    recFn (Nat.xor x (Nat.mul (Nat.shiftRight x (Nat.add d j)) (Nat.shiftLeft m j)))

def modWord (m a : ℕ) : ℕ :=
  remAux m (Nat.log2 m) (Nat.sub (Nat.add (Nat.log2 a) 1) (Nat.log2 m)) a

def mulMod (m a b : ℕ) : ℕ := modWord m (timesWord a b)

def powMod (m a : ℕ) : ℕ → ℕ := Nat.rec 1 fun _ x => mulMod m a x

end PosSplit.Rec

/-! Two-generator systems of polynomial residue classes over the binary field. -/

namespace PosSplit.Rec
open Polynomial BitPoly

def rep (m u v i j : ℕ) : ℕ := mulMod m (powMod m u i) (powMod m v j)

noncomputable def y (m u v : ℕ) {p q : ℕ} [NeZero p] [NeZero q]
    (k : ZMod p × ZMod q) : R := decode (rep m u v k.1.val k.2.val)

structure GroupMod (m p q u v : ℕ) [NeZero p] [NeZero q] : Prop where
  cop : ∀ i : ZMod p × ZMod q, IsCoprime (y m u v i) (decode m)
  mul : ∀ i j : ZMod p × ZMod q, decode m ∣ y m u v i * y m u v j - y m u v (i+j)
  eq : ∀ {i j : ZMod p × ZMod q}, decode m ∣ y m u v i - y m u v j → i = j
  surj : ∀ {G : R}, IsCoprime G (decode m) → ∃ i : ZMod p × ZMod q, decode m ∣ G - y m u v i
  bound : ∀ i : ZMod p × ZMod q, rep m u v i.1.val i.2.val < 2^m.log2

end PosSplit.Rec

/-! Arithmetic certificates for the binary representation of residue classes. -/

namespace PosSplit.Rec
open Polynomial BitPoly

private theorem low_high (b : ℕ) :
    decode b = decode (b &&& 1) + X * decode (b >>> 1) := by
  have e : ((b &&& 1) ^^^ ((b >>> 1) <<< 1)) = b := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    cases i with
    | zero => simp
    | succ i =>
      have hi : Nat.testBit 1 (i+1) = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_pow (by omega) (by decide))
      simp [hi, Nat.add_comm]
  simpa only [decode_xor, decode_shiftLeft, pow_one] using (congrArg decode e).symm

private theorem timesAux_eq (a b k : ℕ) (hb : b < 2^k) :
    decode (timesAux a k b) = decode a * decode b := by
  induction k generalizing b with
  | zero =>
    have he : b = 0 := by simpa using hb
    change decode 0 = _
    rw [he, decode_zero, mul_zero]
  | succ k ih =>
    have hlow : decode ((b &&& 1) * a) = decode (b &&& 1) * decode a := by
      rw [Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one b with h|h <;> simp [h]
    have hhigh : b >>> 1 < 2^k := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact hb
    change decode (((b &&& 1) * a) ^^^ (timesAux a k (b >>> 1) <<< 1)) = _
    rw [decode_xor, hlow, decode_shiftLeft, pow_one, ih _ hhigh, low_high b]
    ring

theorem timesWord_eq (a b : ℕ) : decode (timesWord a b) = decode a * decode b :=
  timesAux_eq a b _ Nat.lt_log2_self

private theorem xor_top_cancel {x y d : ℕ} (hx : 2^d ≤ x) (hy : 2^d ≤ y)
    (hx' : x < 2^(d+1)) (hy' : y < 2^(d+1)) : x ^^^ y < 2^d := by
  have hx0 := (Nat.two_pow_pos d).trans_le hx
  have hy0 := (Nat.two_pow_pos d).trans_le hy
  have bx := Nat.testBit_log2 hx0.ne'
  have by' := Nat.testBit_log2 hy0.ne'
  rw [(Nat.log2_eq_iff hx0.ne').mpr ⟨hx, hx'⟩] at bx
  rw [(Nat.log2_eq_iff hy0.ne').mpr ⟨hy, hy'⟩] at by'
  apply Nat.lt_of_testBit d
  · rw [Nat.testBit_xor, bx, by', Bool.xor_self]
  · rw [Nat.testBit_two_pow, decide_eq_true rfl]
  · intro j hj
    rw [Nat.testBit_eq_false_of_lt ((Nat.xor_lt_two_pow hx' hy').trans_le
      (Nat.pow_le_pow_right (by decide) hj)), Nat.testBit_two_pow, decide_eq_false hj.ne]

private theorem remAux_zero (k a : ℕ) : remAux 0 0 k a = a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change remAux 0 0 k (a ^^^ ((a >>> (0+k)) * (0 <<< k))) = a
    rw [ih, Nat.zero_shiftLeft, mul_zero, Nat.xor_zero]

private theorem remAux_spec {m : ℕ} (hm : 0 < m) (a k : ℕ) (ha : a < 2^(m.log2+k)) :
    decode m ∣ decode a - decode (remAux m m.log2 k a) ∧
      remAux m m.log2 k a < 2^m.log2 := by
  induction k generalizing a with
  | zero =>
    change decode m ∣ decode a - decode a ∧ a < 2^m.log2
    exact ⟨by rw [sub_self]; exact dvd_zero _, ha⟩
  | succ k ih =>
    rw [← add_assoc] at ha
    change decode m ∣ decode a - decode (remAux m m.log2 k
      (a ^^^ ((a >>> (m.log2+k)) * (m <<< k)))) ∧ remAux m m.log2 k
      (a ^^^ ((a >>> (m.log2+k)) * (m <<< k))) < 2^m.log2
    by_cases hlo : a < 2^(m.log2+k)
    · rw [Nat.shiftRight_eq_zero _ _ hlo, zero_mul, Nat.xor_zero]
      exact ih a hlo
    have hs : a >>> (m.log2+k) = 1 := by
      rw [Nat.shiftRight_eq_div_pow]
      refine Nat.div_eq_of_lt_le (by rw [one_mul]; exact not_lt.mp hlo) ?_
      rw [pow_succ] at ha
      rwa [mul_comm]
    rw [hs, one_mul]
    have hy : 2^(m.log2+k) ≤ m <<< k := by
      rw [Nat.shiftLeft_eq, pow_add]
      exact Nat.mul_le_mul_right _ ((Nat.le_log2 hm.ne').mp le_rfl)
    have hy' : m <<< k < 2^(m.log2+k+1) := by
      rw [show m.log2+k+1 = m.log2+1+k by omega]
      exact Nat.shiftLeft_lt Nat.lt_log2_self
    obtain ⟨hd, hu⟩ := ih _ (xor_top_cancel (not_lt.mp hlo) hy ha hy')
    refine ⟨?_, hu⟩
    have hdiff : decode m ∣ decode a - decode (a ^^^ (m <<< k)) := by
      rw [decode_xor, decode_shiftLeft, sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    convert dvd_add hdiff hd using 1
    ring

theorem modWord_dvd (m a : ℕ) : decode m ∣ decode a - decode (modWord m a) := by
  by_cases hm : m = 0
  · subst m
    unfold modWord
    rw [show Nat.log2 0 = 0 by rfl, remAux_zero, sub_self]
    exact dvd_zero _
  exact (remAux_spec (Nat.pos_of_ne_zero hm) a (a.log2 + 1 - m.log2)
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).1

theorem modWord_lt {m : ℕ} (hm : 0 < m) (a : ℕ) : modWord m a < 2^m.log2 :=
  (remAux_spec hm a (a.log2 + 1 - m.log2)
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).2

theorem mulMod_dvd (m a b : ℕ) :
    decode m ∣ decode a * decode b - decode (mulMod m a b) := by
  rw [← timesWord_eq]
  exact modWord_dvd _ _

theorem mulMod_lt {m : ℕ} (hm : 0 < m) (a b : ℕ) : mulMod m a b < 2^m.log2 :=
  modWord_lt hm _

theorem powMod_dvd (m a i : ℕ) :
    decode m ∣ decode a ^ i - decode (powMod m a i) := by
  induction i with
  | zero =>
    change decode m ∣ decode a ^ 0 - decode 1
    rw [pow_zero, decode_one, sub_self]
    exact dvd_zero _
  | succ i ih =>
    change decode m ∣ decode a ^ (i+1) - decode (mulMod m a (powMod m a i))
    convert dvd_add (dvd_mul_of_dvd_right ih (decode a)) (mulMod_dvd m a (powMod m a i)) using 1
    ring

theorem powMod_lt {m : ℕ} (hm : 0 < m.log2) (a i : ℕ) : powMod m a i < 2^m.log2 := by
  cases i with
  | zero => exact Nat.one_lt_pow hm.ne' (by decide)
  | succ i =>
    have hx : 0 < m := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, show Nat.log2 0 = 0 by rfl] at hm
      exact Nat.lt_irrefl _ hm
    exact mulMod_lt hx a (powMod m a i)

end PosSplit.Rec

/-! The prime-power logarithmic derivative on a product of two cyclic residue groups. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

namespace Rec
open BitPoly
open scoped Classical

variable {m p q u v : ℕ} [NeZero p] [NeZero q]

private def test (m u v : ℕ) (j : (ZMod p × ZMod q)) (G : R) : ℝ :=
  if decode m ∣ G - y m u v j then 1 else 0

private def multCount (m u v : ℕ) (n : ℕ) (j : (ZMod p × ZMod q)) : ℝ :=
  ((monics n).filter fun G => decode m ∣ G - y m u v j).card

private def multWeight (m u v : ℕ) (n : ℕ) (j : (ZMod p × ZMod q)) : ℝ := PP.weight n (test m u v j)

variable (S : GroupMod m p q u v)
include S

private theorem cop {G : R} {k : (ZMod p × ZMod q)} (h : (decode m) ∣ G - (y m u v (p := p) (q := q)) k) :
    IsCoprime G (decode m) := by
  obtain ⟨t, hv⟩ := h
  rw [show G = (y m u v (p := p) (q := q)) k + (decode m) * t by rw [← hv]; ring]
  exact (S.cop k).add_mul_left_left _

private theorem test_single {G : R} {k : (ZMod p × ZMod q)}
    (h : (decode m) ∣ G - (y m u v (p := p) (q := q)) k) (i : (ZMod p × ZMod q)) :
    (test m u v (p := p) (q := q)) i G = if i = k then 1 else 0 := by
  unfold test
  congr 1
  apply propext
  constructor
  · intro hi
    apply S.eq
    convert dvd_sub h hi using 1
    ring
  · rintro rfl
    exact h

private theorem test_noncop {G : R} (h : ¬ IsCoprime G (decode m)) (i : (ZMod p × ZMod q)) :
    (test m u v (p := p) (q := q)) i G = 0 := by
  unfold test
  exact ite_eq_right (fun hi => h (cop S hi))

private theorem test_shift (j : (ZMod p × ZMod q)) (P : R) {H : R} {k : (ZMod p × ZMod q)}
    (hk : (decode m) ∣ H - (y m u v (p := p) (q := q)) k) :
    (test m u v (p := p) (q := q)) j (P*H) = (test m u v (p := p) (q := q)) (j-k) P := by
  have he : (decode m) ∣ (y m u v (p := p) (q := q)) (j-k) * H - (y m u v (p := p) (q := q)) j := by
    have h := S.mul (j-k) k
    rw [sub_add_cancel] at h
    convert dvd_add (dvd_mul_of_dvd_right hk ((y m u v (p := p) (q := q)) (j-k))) h using 1
    ring
  unfold test
  congr 1
  apply propext
  constructor
  · intro h
    apply (cop S hk).symm.dvd_of_dvd_mul_right
    convert dvd_sub h he using 1
    ring
  · intro h
    convert dvd_add (dvd_mul_of_dvd_left h H) he using 1
    ring

private theorem test_mul (j : (ZMod p × ZMod q)) (P H : R) :
    (test m u v (p := p) (q := q)) j (P*H) = ∑ k : (ZMod p × ZMod q), (test m u v (p := p) (q := q)) k H * (test m u v (p := p) (q := q)) (j-k) P := by
  by_cases h : IsCoprime H (decode m)
  · obtain ⟨k, hk⟩ := S.surj h
    simp only [test_single S hk, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    exact test_shift S j P hk
  · have h' : ¬ IsCoprime (P*H) (decode m) := fun hh => h hh.of_mul_left_right
    simp only [test_noncop S h', test_noncop S h, zero_mul, sum_const_zero]

private theorem weight_shift (j : (ZMod p × ZMod q)) (n : ℕ) (H : R) :
    PP.weight n (fun P => (test m u v (p := p) (q := q)) j (P*H)) = ∑ k, (test m u v (p := p) (q := q)) k H * (multWeight m u v (p := p) (q := q)) n (j-k) := by
  unfold multWeight PP.weight
  simp_rw [test_mul S j _ H, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => sum_congr rfl (fun t _ => ?_))
  ring

private theorem full_convolution (n : ℕ) (j : (ZMod p × ZMod q)) :
    (n:ℝ) * (multCount m u v (p := p) (q := q)) n j =
      ∑ d ∈ range n, ∑ k, (multCount m u v (p := p) (q := q)) d k * (multWeight m u v (p := p) (q := q)) (n-d) (j-k) := by
  have hh (d : ℕ) (k : (ZMod p × ZMod q)) : (multCount m u v (p := p) (q := q)) d k = ∑ H ∈ monics d, (test m u v (p := p) (q := q)) k H := by
    unfold multCount test
    rw [sum_boole]
  rw [hh, PP.convolution]
  refine sum_congr rfl fun d _ => ?_
  simp_rw [weight_shift S, hh, Finset.sum_mul]
  rw [sum_comm]

private theorem count_zero (i : (ZMod p × ZMod q)) : (multCount m u v (p := p) (q := q)) 0 i = if i = 0 then 1 else 0 := by
  have hz : (decode m) ∣ 1 - (y m u v (p := p) (q := q)) 0 := by
    have hh := S.mul 0 0
    rw [add_zero] at hh
    apply (S.cop 0).symm.dvd_of_dvd_mul_right
    convert dvd_neg.mpr hh using 1
    ring
  have he : monics 0 = {1} := by
    ext P
    rw [mem_monics, mem_singleton]
    exact ⟨fun h => eq_one_of_monic_natDegree_zero h.1 h.2,
      by rintro rfl; exact ⟨monic_one, natDegree_one⟩⟩
  have hc : (multCount m u v (p := p) (q := q)) 0 i = ∑ H ∈ monics 0, (test m u v (p := p) (q := q)) i H := by
    unfold multCount test
    rw [sum_boole]
  rw [hc, he, sum_singleton, test_single S hz]

variable (hm : 0 < m.log2)

omit S in
private theorem deg_decode (w : ℕ) (hw : w ≠ 0) :
    (decode w).Monic ∧ (decode w).natDegree = w.log2 :=
  decode_degree ((Nat.le_log2 hw).mp le_rfl) Nat.lt_log2_self

include hm
omit S in
private theorem modulus_deg : ((decode m)).natDegree = m.log2 :=
  (deg_decode m (by rintro rfl; exact absurd hm (by decide))).2

omit S in
private theorem modulus_ne : (decode m) ≠ 0 :=
  (deg_decode m (by rintro rfl; exact absurd hm (by decide))).1.ne_zero

private theorem rep_deg (i : (ZMod p × ZMod q)) :
    ((y m u v (p := p) (q := q)) i).Monic ∧ ((y m u v (p := p) (q := q)) i).natDegree = (rep m u v i.1.val i.2.val).log2 ∧ ((y m u v (p := p) (q := q)) i).natDegree < m.log2 := by
  have hw : rep m u v i.1.val i.2.val ≠ 0 := by
    intro he
    have hh : (y m u v (p := p) (q := q)) i = 0 := by rw [y, he, decode_zero]
    have hu := natDegree_eq_zero_of_isUnit ((S.cop i).isUnit_of_dvd'
      (show (decode m) ∣ (y m u v (p := p) (q := q)) i by rw [hh]; exact dvd_zero _) (dvd_refl _))
    rw [modulus_deg hm] at hu
    omega
  obtain ⟨hh,hd⟩ := deg_decode _ hw
  refine ⟨hh,hd,?_⟩
  change (decode (rep m u v i.1.val i.2.val)).natDegree < _
  rw [hd]
  exact lt_of_not_ge fun h => (S.bound i).not_ge ((Nat.le_log2 hw).mp h)

private theorem count_low {n : ℕ} (hn : n < m.log2) (i : (ZMod p × ZMod q)) :
    (multCount m u v (p := p) (q := q)) n i = if (rep m u v i.1.val i.2.val).log2 = n then 1 else 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := rep_deg S hm i
  have h : ((monics n).filter fun G => (decode m) ∣ G - (y m u v (p := p) (q := q)) i) =
      (monics n).filter fun G => G = (y m u v (p := p) (q := q)) i := by
    refine filter_congr (fun P hp => ⟨fun hd => ?_, by rintro rfl; simp⟩)
    by_contra he
    have h₄ := (natDegree_le_of_dvd hd (sub_ne_zero.mpr he)).trans (natDegree_sub_le P _)
    rw [modulus_deg hm,(mem_monics.mp hp).2] at h₄
    omega
  unfold multCount
  rw [h, filter_eq']
  simp only [mem_monics,h₁,h₂,true_and]
  split <;> simp

omit S in
private theorem count_high {n : ℕ} (hn : m.log2 ≤ n) (i : (ZMod p × ZMod q)) :
    (multCount m u v (p := p) (q := q)) n i = 2^(n-m.log2) := by
  unfold multCount
  rw [card_monics_mod (modulus_ne hm) ((modulus_deg hm).trans_le hn),modulus_deg hm]
  push_cast
  rfl

omit S hm in
private theorem test_pos (i : (ZMod p × ZMod q)) (G : R) : 0 ≤ (test m u v (p := p) (q := q)) i G := by
  unfold test
  split <;> norm_num

omit S hm in
private theorem weight_pos (n : ℕ) (i : (ZMod p × ZMod q)) : 0 ≤ (multWeight m u v (p := p) (q := q)) n i :=
  PP.weight_pos _ (test_pos i)

private theorem weight_bound (n : ℕ) (i : (ZMod p × ZMod q)) :
    (multWeight m u v (p := p) (q := q)) n i ≤ (n:ℝ) * 2^(n-m.log2) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [multWeight, PP.weight, PP.powers]
  have hA : (multCount m u v (p := p) (q := q)) n i ≤ 2^(n-m.log2) := by
    rcases lt_or_ge n m.log2 with h|h
    · rw [count_low S hm h, Nat.sub_eq_zero_of_le h.le, pow_zero]
      split <;> norm_num
    · exact (count_high hm h i).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n))
  rw [full_convolution S]
  have h₀ : ∀ d : ℕ, ∀ j : (ZMod p × ZMod q), 0 ≤ (multCount m u v (p := p) (q := q)) d j * (multWeight m u v (p := p) (q := q)) (n-d) (i-j) := by
    intro d j
    refine mul_nonneg ?_ (weight_pos _ _)
    unfold multCount
    positivity
  have h₁ := single_le_sum (s := range n)
    (f := fun d => ∑ j : (ZMod p × ZMod q), (multCount m u v (p := p) (q := q)) d j * (multWeight m u v (p := p) (q := q)) (n-d) (i-j))
    (fun d _ => sum_nonneg (fun j _ => h₀ d j)) (mem_range.mpr hn)
  simpa only [count_zero S, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    Nat.sub_zero, sub_zero] using h₁

omit S hm in
private theorem group_card : Fintype.card ((ZMod p × ZMod q)) = p*q := by
  rw [Fintype.card_prod,ZMod.card,ZMod.card]

private theorem center_bound (n : ℕ) (i : (ZMod p × ZMod q)) :
    |center (multWeight m u v (p := p) (q := q)) n i| ≤ ((p*q:ℕ):ℝ) * (n:ℝ) * 2^(n-m.log2) := by
  let B : ℝ := (n:ℝ) * 2^(n-m.log2)
  have hu : ∑ j : (ZMod p × ZMod q), (multWeight m u v (p := p) (q := q)) n j ≤ ((p*q:ℕ):ℝ) * B := by
    refine le_trans (sum_le_sum (s := univ) fun j _ => weight_bound S hm n j) ?_
    rw [sum_const,card_univ,nsmul_eq_mul,group_card]
  have hl : 0 ≤ ∑ j : (ZMod p × ZMod q), (multWeight m u v (p := p) (q := q)) n j := sum_nonneg fun j _ => weight_pos n j
  have hi : ((p*q:ℕ):ℝ) * (multWeight m u v (p := p) (q := q)) n i ≤ ((p*q:ℕ):ℝ) * B :=
    mul_le_mul_of_nonneg_left (weight_bound S hm n i) (by positivity)
  rw [center,group_card,mul_assoc]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hl).trans hi,
    (sub_le_self _ (mul_nonneg (by positivity) (weight_pos n i))).trans hu⟩

omit hm in
private theorem weight_total (n : ℕ) : ∑ i : (ZMod p × ZMod q), (multWeight m u v (p := p) (q := q)) n i ≤ 2^n := by
  have hs (P : R) : (∑ i : (ZMod p × ZMod q), (test m u v (p := p) (q := q)) i P) ≤ 1 := by
    by_cases h : IsCoprime P (decode m)
    · obtain ⟨k,hk⟩ := S.surj h
      simp [test_single S hk]
    · simp [test_noncop S h]
  apply le_trans _ (PP.weight_one_le n)
  unfold multWeight PP.weight
  rw [sum_comm]
  exact sum_le_sum fun t _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hs _) (by positivity)

private theorem upper_class (n : ℕ) (hn : m.log2 < n) (b : R) :
    ∃ i, ((((primes n).filter (fun G => (decode m) ∣ G - b)).card:ℝ) * ((p*q:ℕ):ℝ)) * (n:ℝ)
      ≤ 2^n + |center (multWeight m u v (p := p) (q := q)) n i| := by
  by_cases h : ((primes n).filter (fun G => (decode m) ∣ G - b)).Nonempty
  · obtain ⟨P,hP⟩ := h
    obtain ⟨hp,hp'⟩ := mem_filter.mp hP
    obtain ⟨hp₁,hp₂⟩ := mem_primes.mp hp
    have hc : IsCoprime P (decode m) := by
      rw [hp₂.coprime_iff_not_dvd]
      intro hd
      have hl := natDegree_le_of_dvd hd (modulus_ne hm)
      rw [(mem_monics.mp hp₁).2,modulus_deg hm] at hl
      omega
    obtain ⟨i,hi⟩ := S.surj hc
    have hb : (decode m) ∣ b - (y m u v (p := p) (q := q)) i := by
      simpa only [sub_sub_sub_cancel_left] using dvd_sub hi hp'
    have he (G : R) : (test m u v (p := p) (q := q)) i G = if (decode m) ∣ G - b then 1 else 0 := by
      unfold test
      congr 1
      apply propext
      constructor
      · intro h
        convert dvd_sub h hb using 1
        ring
      · intro h
        convert dvd_add h hb using 1
        ring
    refine ⟨i, ?_⟩
    have h₁ : (n:ℝ) * (∑ P ∈ primes n, (test m u v (p := p) (q := q)) i P) ≤ (multWeight m u v (p := p) (q := q)) n i :=
      PP.primes_le_weight n (test_pos i)
    simp_rw [he, sum_boole] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (p*q))
    have h₃ := le_abs_self (center (multWeight m u v (p := p) (q := q)) n i)
    rw [center,group_card] at h₃ ⊢
    linarith only [h₂,h₃,weight_total S n]
  · refine ⟨0, ?_⟩
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul,zero_mul]
    positivity

omit S hm in
theorem group_prime {m p q u v : ℕ} [NeZero p] [NeZero q] (hm : 0 < m.log2)
    (h : GroupMod m p q u v) :
    ∃ W : ℕ → ZMod p × ZMod q → ℝ,
      (∀ n, ∑ i, W n i = 0) ∧
      (∀ n, m.log2 ≤ n → ∀ i, W n i + (∑ k ∈ Icc 1 (m.log2-1), ∑ j : ZMod p × ZMod q,
        (if (rep m u v j.1.val j.2.val).log2 = k then (1:ℝ) else 0) * W (n-k) (i-j)) = 0) ∧
      (∀ (n : ℕ) i, |W n i| ≤ ((p*q : ℕ):ℝ) * (n : ℝ) * 2^(n-m.log2)) ∧
      (∀ (n : ℕ), m.log2 < n → ∀ b : R, ∃ i,
        ((((primes n).filter (fun G => decode m ∣ G-b)).card:ℝ) * ((p*q:ℕ):ℝ)) * (n:ℝ)
          ≤ 2^n + |W n i|) := by
  let T := multCount m u v (p := p) (q := q)
  let V := multWeight m u v (p := p) (q := q)
  refine ⟨center V, center_sum V, ?_, center_bound h hm, upper_class h hm⟩
  intro n hn i
  have hu : ∀ d, m.log2 ≤ d → ∀ i j, T d i = T d j :=
    fun d hd i j => (count_high hm hd i).trans (count_high hm hd j).symm
  have hr := center_rec hm (count_zero h) hu (full_convolution h) hn i
  refine Eq.trans ?_ hr
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_Icc.mp hd).2
  exact sum_congr rfl fun j _ => congrArg (· * center V (n-d) (i-j))
    (count_low h hm (show d < m.log2 by omega) j).symm

end Rec
end PosSplit

end

/-! A finite verifier for translated recurrences on a product of two cyclic
groups. Pack the second coordinate into base 2^20. A product of packed rows
acts by cyclic convolution modulo the corresponding repunit times B-1. -/

namespace PosSplit.Rec.Check
open Finset

def B : ℕ := 1048576

structure Aux where
  word : ℕ → ℕ → ℕ
  constant : ℕ → ℕ
  median : ℕ → ℕ

def checkAll : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => checkAll n f && f n

def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

def bit (m u v k i j : ℕ) := if (rep m u v i j).log2 = k then 1 else 0

def packA (m u v q k i : ℕ) := total q fun j => bit m u v k i j * B^j

def digit (a : Aux) (t i j : ℕ) : ℕ := (a.word t i / B^j) % B

def rowValue (a : Aux) (m u v p q h r t i : ℕ) : ℕ :=
  a.word t i + total (r+1) (fun k =>
    if 1 ≤ k ∧ k ≤ t ∧ t-k < h then
      total p (fun j => packA m u v q k j * a.word (t-k) ((i+p-j) % p))
    else 0)

def checkAux (a : Aux) (p q h r : ℕ) : Bool :=
  checkAll (h+r) fun t => decide (a.constant t < B-1) &&
    checkAll p fun i => decide (a.word t i < B^q) &&
      checkAll q fun j => decide (digit a t i j ≤ 300)

def checkStart (a : Aux) (p q : ℕ) : Bool :=
  checkAll p fun i => checkAll q fun j =>
    decide (digit a 0 i j = if i = 0 ∧ j = 0 then 1 else 0)

def checkEq (a : Aux) (m u v p q h r : ℕ) : Bool :=
  checkAll (h+r) fun t => if t = 0 then true else checkAll p fun i =>
    decide (rowValue a m u v p q h r t i % (B^q-1) =
      (a.constant t * ((B^q-1)/(B-1))) % (B^q-1))

def mass (a : Aux) (p q h k : ℕ) : ℕ :=
  total p fun i => total q fun j => Nat.dist (digit a (h+k) i j) (a.median k)

def checkSmall (a : Aux) (p q h r : ℕ) : Bool :=
  decide ((total r fun j => mass a p q h j * 4^(h+j) * 7^(r-j)) ≤ 7^(h+r))

def valid (a : Aux) (m u v p q h r : ℕ) : Bool :=
  decide (0 < h ∧ 300 + r * (p*q*300) < B-1) &&
  checkAux a p q h r && checkStart a p q && checkEq a m u v p q h r &&
  checkSmall a p q h r

private theorem checkAll_true {n : ℕ} {f : ℕ → Bool}
    (h : checkAll n f = true) (i : ℕ) (hi : i < n) : f i = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [checkAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact ih h.1 _ h'
    · exact h.2

private theorem total_range (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

private theorem total_zmod (q : ℕ) [NeZero q] (f : ℕ → ℕ) :
    total q f = ∑ j : ZMod q, f j.val := by
  rw [total_range, sum_zmod_range]

private theorem base_ge : 2 ≤ B := by decide

variable {p q h r : ℕ} [NeZero p] [NeZero q] {a : Aux} {m u v : ℕ}

def coef (p q : ℕ) [NeZero p] [NeZero q] (m u v k : ℕ) (i : ZMod p × ZMod q) : ℕ :=
  bit m u v k i.1.val i.2.val

def code (p q : ℕ) [NeZero p] [NeZero q] (a : Aux) (t : ℕ) (i : ZMod p × ZMod q) : ℕ :=
  digit a t i.1.val i.2.val

private theorem coef_row (m u v k : ℕ) (i : ZMod p) :
    row B (coef p q m u v k) i = packA m u v q k i.val := by
  rw [packA, total_zmod]
  rfl

private theorem aux_bounds (ha : checkAux a p q h r = true) {t : ℕ} (ht : t < h+r) :
    a.constant t < B-1 ∧ ∀ i : ZMod p, a.word t i.val < B^q ∧
      ∀ j : ZMod q, digit a t i.val j.val ≤ 300 := by
  have h0 := checkAll_true ha t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  refine ⟨h0.1, fun i => ?_⟩
  have h1 := checkAll_true h0.2 _ i.val_lt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, fun j => of_decide_eq_true (checkAll_true h1.2 _ j.val_lt)⟩

private theorem code_row (ha : checkAux a p q h r = true) {t : ℕ} (ht : t < h+r)
    (i : ZMod p) : row B (code p q a t) i = a.word t i.val :=
  pack_digit base_ge _ ((aux_bounds ha ht).2 i).1

private theorem code_start (hs : checkStart a p q = true) (i : ZMod p × ZMod q) :
    code p q a 0 i = if i = 0 then 1 else 0 := by
  have h0 := checkAll_true (checkAll_true hs _ i.1.val_lt) _ i.2.val_lt
  simpa only [code, decide_eq_true_eq, ZMod.val_eq_zero, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero] using h0

private theorem code_small (hs : checkSmall a p q h r = true) :
    (∑ j ∈ range r, size (code p q a (h+j)) (a.median j) * 4^(h+j) * 7^(r-j)) ≤
      7^(h+r) := by
  have hm (j : ℕ) : mass a p q h j = size (code p q a (h+j)) (a.median j) := by
    rw [mass, total_zmod, size, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => total_zmod _ _
  simpa only [checkSmall, decide_eq_true_eq, total_range, hm] using hs

private theorem key_sum (f : ℕ → ℕ) (h r t : ℕ) :
    (∑ k ∈ keys h r t, f k) =
      total (r+1) fun k => if 1 ≤ k ∧ k ≤ t ∧ t-k < h then f k else 0 := by
  rw [total_range, ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [keys, mem_filter, mem_Icc, mem_range]
  omega

private theorem row_eval (ha : checkAux a p q h r = true) (m u v : ℕ)
    {t : ℕ} (ht : t < h+r) (i : ZMod p) :
    row B (code p q a t) i +
      (∑ k ∈ keys h r t, ∑ j : ZMod p, row B (coef p q m u v k) j *
      row B (code p q a (t-k)) (i-j)) = rowValue a m u v p q h r t i.val := by
  rw [rowValue, code_row ha ht]
  refine congrArg (a.word t i.val + ·) ?_
  have hh (k : ℕ) : t-k < h+r := by omega
  simp_rw [coef_row, code_row ha (hh _), sub_zmod_val]
  rw [key_sum]
  refine congrArg (total (r+1)) ?_
  funext k
  split
  · rw [total_zmod p]
  · rfl

private theorem bounded (ha : checkAux a p q h r = true)
    (hw : 300 + r * (p*q*300) < B-1) (m u v : ℕ) {t : ℕ} (ht : t < h+r)
    (x : ZMod p × ZMod q) : code p q a t x +
      (∑ k ∈ keys h r t, cyclic (coef p q m u v k) (code p q a (t-k)) x) < B-1 := by
  have hd (n : ℕ) (hn : n < h+r) (y : ZMod p × ZMod q) : code p q a n y ≤ 300 :=
    ((aux_bounds ha hn).2 y.1).2 y.2
  refine lt_of_le_of_lt (Nat.add_le_add (hd t ht x) ?_) hw
  have he : (keys h r t).card ≤ r := by
    unfold keys
    refine (card_le_card (filter_subset _ _)).trans_eq ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  refine (sum_le_card_nsmul _ _ (p*q*300) ?_).trans (Nat.mul_le_mul_right _ he)
  intro k _
  unfold cyclic
  have hc (y : ZMod p × ZMod q) : coef p q m u v k y ≤ 1 := by
    unfold coef bit
    split <;> decide
  have hv : (univ : Finset (ZMod p × ZMod q)).card = p*q := by
    rw [card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
  refine (sum_le_card_nsmul _ _ 300 ?_).trans_eq ?_
  · intro y _
    exact (Nat.mul_le_mul (hc y) (hd (t-k) (by omega) _)).trans_eq (one_mul _)
  · rw [hv, smul_eq_mul]

private theorem rows (ha : checkAux a p q h r = true)
    (hw : 300 + r * (p*q*300) < B-1) (he : checkEq a m u v p q h r = true)
    (t : ℕ) (ht0 : 0 < t) (ht : t < h+r) (x : ZMod p × ZMod q) :
    code p q a t x +
      (∑ k ∈ keys h r t, cyclic (coef p q m u v k) (code p q a (t-k)) x) = a.constant t := by
  let f (z : ZMod p × ZMod q) := code p q a t z +
    ∑ k ∈ keys h r t, cyclic (coef p q m u v k) (code p q a (t-k)) z
  have h0 := checkAll_true he t ht
  rw [ite_eq_right ht0.ne'] at h0
  have h1 := of_decide_eq_true (checkAll_true h0 _ x.1.val_lt)
  have heq : (fun j => f (x.1,j)) = fun _ => a.constant t := by
    refine pack_inj base_ge (fun j => bounded ha hw m u v ht (x.1,j))
      (fun _ => (aux_bounds ha ht).1) ?_
    rw [pack_const base_ge]
    refine (row_sum_mul base_ge (keys h r t) (coef p q m u v)
      (fun k => code p q a (t-k)) (code p q a t) x.1).trans ?_
    rw [row_eval ha m u v ht]
    exact h1
  exact congrFun heq x.2

theorem checked (hc : valid a m u v p q h r = true) :
    Contract h r (coef p q m u v) (code p q a) a.constant a.median := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hp, hw⟩, ha⟩, hs⟩, he⟩, hsmall⟩ := hc
  exact ⟨hp, code_start hs, rows ha hw he, code_small hsmall⟩

end PosSplit.Rec.Check

/-! Unit groups in three small residue rings over the binary polynomial ring.

The generators are checked by their periods and by a pair of exhaustive
finite tests. Each eleven-bit entry of the certificate either records an
inverse index, or stores a nonzero annihilator of a nonunit. The tests
check both kinds of witnesses modulo the given polynomial.
-/

namespace PosSplit.Rec
open Polynomial BitPoly

theorem decode_surj (G : R) : ∃ w : ℕ, decode w = G := by
  suffices h : ∀ n : ℕ, ∃ w : ℕ, decode w = ∑ i ∈ Finset.range n, C (G.coeff i) * X^i by
    obtain ⟨w, hw⟩ := h (G.natDegree+1)
    exact ⟨w, hw.trans G.as_sum_range_C_mul_X_pow.symm⟩
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    rw [Finset.sum_range_succ, ← hw]
    have h : G.coeff n = 0 ∨ G.coeff n = 1 := (by decide : ∀ x : F, x = 0 ∨ x = 1) _
    rcases h with h|h
    · exact ⟨w, by simp [h]⟩
    · exact ⟨w ^^^ (2^n), by rw [decode_xor, decode_two_pow, h, C_1, one_mul]⟩

private lemma degree_word {m : ℕ} (hm : m ≠ 0) :
    (decode m).natDegree = m.log2 :=
  (decode_degree (Nat.log2_self_le hm) Nat.lt_log2_self).2

private lemma word_lt_degree {a m : ℕ} (hm : 0 < m.log2) (ha : a < 2^m.log2) :
    (decode a).natDegree < m.log2 := by
  by_cases hz : a = 0
  · rwa [hz, decode_zero, natDegree_zero]
  rw [degree_word hz]
  exact (Nat.log2_lt hz).mpr ha

/-- Canonical representatives below the degree of the modulus are unique. -/
theorem word_eq_of_dvd {m a b : ℕ} (hm : 0 < m) (hd : 0 < m.log2)
    (ha : a < 2^m.log2) (hb : b < 2^m.log2)
    (h : decode m ∣ decode a - decode b) : a = b := by
  apply decode_injective
  by_contra hx
  have he := (natDegree_le_of_dvd h (sub_ne_zero.mpr hx)).trans (natDegree_sub_le _ _)
  rw [degree_word hm.ne'] at he
  exact (max_lt (word_lt_degree hd ha) (word_lt_degree hd hb)).not_ge he

private def verify : ℕ → (ℕ → Bool) → Bool := Nat.rec (fun _ => true)
  (fun i prev test => bif test i then prev test else false)

private lemma verify_true {n : ℕ} {test : ℕ → Bool} (h : verify n test = true)
    {i : ℕ} (hi : i < n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (bif test n then verify n test else false) = true at h
    cases he : test n
    · rw [he] at h
      contradiction
    · rw [he, Bool.cond_true] at h
      rcases eq_or_ne i n with heq|hne
      · rwa [heq]
      exact ih h (by omega)

private def get (w k : ℕ) : ℕ := Nat.land (Nat.shiftRight w (Nat.mul 11 k)) 2047

private def testI (m p q u v w : ℕ) : Bool :=
  verify p fun i => verify q fun j =>
    Nat.beq (get w (rep m u v i j)) (Nat.add (Nat.mul q i) j)

private def testS (m p q u v w : ℕ) : Bool :=
  verify (2^m.log2) fun z =>
    let t := get w z
    bif Nat.ble 1024 t then
      let a := Nat.sub t 1024
      Nat.ble 1 a && Nat.ble (Nat.add a 1) (2^m.log2) && Nat.beq (mulMod m a z) 0
    else
      Nat.ble (Nat.add t 1) (Nat.mul p q) &&
        Nat.beq (rep m u v (Nat.div t q) (Nat.mod t q)) z

private lemma mk_powMod (m a i : ℕ) :
    AdjoinRoot.mk (decode m) (decode (powMod m a i)) =
      (AdjoinRoot.mk (decode m) (decode a)) ^ i := by
  rw [← map_pow]
  exact (AdjoinRoot.mk_eq_mk.mpr (powMod_dvd m a i)).symm

private lemma pow_period {m a k : ℕ} (h : powMod m a k = 1) (i : ℕ) :
    AdjoinRoot.mk (decode m) (decode a) ^ (i % k) =
      AdjoinRoot.mk (decode m) (decode a) ^ i := by
  have h' := mk_powMod m a k
  rw [h, decode_one, map_one] at h'
  conv_rhs => rw [← Nat.mod_add_div i k, pow_add, pow_mul, ← h', one_pow, mul_one]

variable {m p q u v w : ℕ} [NeZero p] [NeZero q]

private lemma mk_y (m u v : ℕ) (i : ZMod p × ZMod q) :
    AdjoinRoot.mk (decode m) (y m u v i) =
      AdjoinRoot.mk (decode m) (decode u) ^ i.1.val *
      AdjoinRoot.mk (decode m) (decode v) ^ i.2.val := by
  rw [y, rep, ← AdjoinRoot.mk_eq_mk.mpr (mulMod_dvd _ _ _), map_mul, mk_powMod, mk_powMod]

private lemma group_mul (hu : powMod m u p = 1) (hv : powMod m v q = 1)
    (i j : ZMod p × ZMod q) :
    decode m ∣ y m u v i * y m u v j - y m u v (i+j) := by
  rw [← AdjoinRoot.mk_eq_mk, map_mul, mk_y, mk_y, mk_y, Prod.fst_add, Prod.snd_add,
    ZMod.val_add, ZMod.val_add, pow_period hu, pow_period hv, pow_add, pow_add]
  ring

private lemma group_cop (hu : powMod m u p = 1) (hv : powMod m v q = 1)
    (i : ZMod p × ZMod q) : IsCoprime (y m u v i) (decode m) := by
  have hz : decode m ∣ y m u v (-i) * y m u v i - 1 := by
    rw [← AdjoinRoot.mk_eq_mk, AdjoinRoot.mk_eq_mk.mpr (group_mul hu hv _ _),
      neg_add_cancel, mk_y, map_one]
    simp
  obtain ⟨a, ha⟩ := hz
  refine ⟨y m u v (-i), -a, ?_⟩
  linear_combination ha

private lemma inverse_index (hI : testI m p q u v w = true) (i : ZMod p × ZMod q) :
    get w (rep m u v i.1.val i.2.val) = q * i.1.val + i.2.val :=
  Nat.eq_of_beq_eq_true (verify_true (verify_true hI i.1.val_lt) i.2.val_lt)

private lemma group_eq (hm : 0 < m) (hd : 0 < m.log2) (hI : testI m p q u v w = true)
    {i j : ZMod p × ZMod q} (h : decode m ∣ y m u v i - y m u v j) : i = j := by
  have he := congrArg (get w)
    (word_eq_of_dvd hm hd (mulMod_lt hm _ _) (mulMod_lt hm _ _) h)
  change get w (rep m u v i.1.val i.2.val) = get w (rep m u v j.1.val j.2.val) at he
  rw [inverse_index hI i, inverse_index hI j] at he
  have h2 : i.2.val = j.2.val := by
    have hl := congrArg (· % q) he
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2.val_lt, Nat.mod_eq_of_lt j.2.val_lt] using hl
  rw [h2] at he
  have h1 := Nat.eq_of_mul_eq_mul_left (NeZero.pos q) (Nat.add_right_cancel he)
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

private lemma no_annihilator (hm : 0 < m) (hd : 0 < m.log2) {G : R}
    (hc : IsCoprime G (decode m)) {z a : ℕ} (hz : decode m ∣ G - decode z)
    (ha : 0 < a) (ha' : a < 2^m.log2) (h : mulMod m a z = 0) : False := by
  have hdvd := mulMod_dvd m a z
  rw [h, decode_zero, sub_zero] at hdvd
  have he : decode m ∣ decode a := by
    apply hc.symm.dvd_of_dvd_mul_right
    convert dvd_add (dvd_mul_of_dvd_right hz (decode a)) hdvd using 1
    ring
  have h0 : decode a ≠ 0 := fun e =>
    ha.ne' (decode_injective (e.trans decode_zero.symm))
  have hl := natDegree_le_of_dvd he h0
  rw [degree_word hm.ne'] at hl
  exact (word_lt_degree hd ha').not_ge hl

private lemma group_surj (hm : 0 < m) (hd : 0 < m.log2) (hS : testS m p q u v w = true)
    {G : R} (hc : IsCoprime G (decode m)) :
    ∃ i : ZMod p × ZMod q, decode m ∣ G - y m u v i := by
  obtain ⟨x,rfl⟩ := decode_surj G
  let z := modWord m x
  let t := get w z
  have ht := verify_true hS (modWord_lt hm x)
  have hz : decode m ∣ decode x - decode z := modWord_dvd m x
  change ((bif Nat.ble 1024 t then
      let a := Nat.sub t 1024
      Nat.ble 1 a && Nat.ble (Nat.add a 1) (2^m.log2) && Nat.beq (mulMod m a z) 0
    else
      Nat.ble (Nat.add t 1) (Nat.mul p q) &&
        Nat.beq (rep m u v (Nat.div t q) (Nat.mod t q)) z)) = true at ht
  cases h : Nat.ble 1024 t
  · rw [h, Bool.cond_false, Bool.and_eq_true] at ht
    have hl : t < p * q := Nat.le_of_ble_eq_true ht.1
    have hl' : t / q < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have he : rep m u v (t/q) (t % q) = z := Nat.eq_of_beq_eq_true ht.2
    refine ⟨(↑(t / q), ↑(t % q)), ?_⟩
    simpa only [y, ZMod.val_natCast, Nat.mod_eq_of_lt hl',
      Nat.mod_mod, he] using hz
  · rw [h, Bool.cond_true] at ht
    obtain ⟨hh,he⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hh
    exact (no_annihilator hm hd hc hz (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
      (Nat.eq_of_beq_eq_true he)).elim

private lemma group_of_checks (hm : 0 < m) (hd : 0 < m.log2)
    (hu : powMod m u p = 1) (hv : powMod m v q = 1)
    (hI : testI m p q u v w = true) (hS : testS m p q u v w = true) :
    GroupMod m p q u v where
  cop := group_cop hu hv
  mul := group_mul hu hv
  eq := group_eq hm hd hI
  surj := group_surj hm hd hS
  bound _ := mulMod_lt hm _ _

private def table297 : ℕ :=
  0x8ba10019c218c717673c1b02739e0f83c9cf18c1645d02507e7382b8ba0ca31ce780603c0845d02339e2ec638c739e2e8389ce1260dc1f8bb18c20ce7069176108279ce05e31c5d05b0862e85202901e73c6383e0301ece705d176108458bb01429ce79ce1540c41f8c739e2e82083e0c006ce707d17673c6302b0860380a9ce11e31c5d9cf18c2545d83739e0f84e8c71767381d8ba0881cc2106b39e2ec6384215c1445d8ba06a31c0908507e7380707f0862ec1b9ce16631c5d83e0a818ce701d17673c639ce0dc2441f8c739e2e82602d1761085180f18c05ce78ba11202ce70a907e7381f05f39e2ec638420242345d8c71767384d8ba07010c219cf18c2b45d0330260f80684306c2c45d05339e2ec6306d07e738258ba14231ce708739e0f81e9cf18c0445d8ba1300dc218c71760480583717673c6383e09027ce79ce0ee31c5d0970862e8048bb18c11ce7075176108038c739e2e8029ce00400401

set_option maxRecDepth 16384 in
theorem groupMod297 : GroupMod 297 3 30 44 2 := by
  apply group_of_checks (w := table297) (by decide) (by decide)
  all_goals decide +kernel

private def table1539 : ℕ :=
  0xc030146a5ff2d380624872adb7ff00889bfe43022cdb137806ffd6d9b609c4b5ffbfe2aab6e011651270095d2cd7fe6d839bff5b4a3e01c024fc65449adb806ff834892120b7e010ed7ff00d6d25736eff850c023eeb6dffadb806ff886c025448b44980f5b403e0101d7fe6d8e5c02376b6dff09736eff8680397ff00d6d89253046e01bfe58001cdbadb7ff0088f04780624910c035b4b15ff1f5127008c9bfe5a2b6e019b606c725ff2bf806ffd6d1e57ff00d6d8920901de01c023beb6dff2f336eff8b4bff5b488c0929d7fe6d91fadb806ff926c02014744499b61ec425ff1af806ffd6d0c112700963bfe40ab6e010fb80624934c035b4325ffbfe3a87bcdbadb7ff0082bbfe202b6e011e91270091b063806ffd6d9b60b4485ffadb7ff0093bbfe2b851cdbc035b60ddff1b7806248822c336eff81ac0219eb6dff89222058e012dd7ff00d6dc024cc6b449adb806ff8041457fe6d87fbff5b450e012eb80624812c035b4735ffbfe4f09bcdbadb7ff009539b603c375ff2d7806ffd6d03112700899bfe14ab6e01bff5b41ee0115101e6d8afadb806ff8ecc022f4974491497ff00d6d89231005e01c02476b6dff20f36eff808c024546e449adb806ff8220717fe6d875bff5b485e0124b36eff978c0220eb6dff89228043e012357ff00d6dadb7ff00917bfe34898cdbc035b4a25ff837806248febfe02ab6e012a5127008172ef806ffd6d9b650ca15ff89207884e010bd7ff00d6d12336eff814c022e6b6dff1bd7fe6d949bff5b42ae01c0251456449adb806ff82e1ff806ffd6d9b6364195ffbfe132b6e0125112700841c035b42c5ff0d780624c1badb7ff00879bfe08034cdb06112700881bfe4cab6e019b64047b5ff29b806ffd6dbfe09869cdbadb7ff0084f1f38062488ec035b4465ffc02346b6dff23336eff8742e97ff00d6d89247096e01adb806ff840c020742a449bff5b47ae012317fe0183f80b7ff00895bfe4a819cdbc035b4645ff29780624806bfe36ab6e010cd127008d51d3806ffd6d9b63c48f5ffc0249c3c449adb806ff9082017fe6d88bbff5b439e0101336eff930c020deb6dff8925a808e011797ff00d6dbff5b462e012257fe6d955adb026ff846c021345344913d7ff00d6d89203014e01c0216eb6dff21b36eff8cc24380624842c035b4675ffbfe188a7cdbadb7ff009239b62ec455ff253806ffd6d0b5127008a5bfe482b6e01c022ceb6dff0c736eff87a1617ff00d6d8924e879e01adb80603950c0243caf449bff5b4b2e010897fe6d8a9079127008c3bfe262b6e019b6084925ff283806ffd6dbfe0f8b9cdbadb7ff00825157806248b8c035b4355ff17f806ffd6d9b62d4ad5ffbfe1c2b6e010d9127008cfc035b47e5ff1db806248e2adb7ff00c1bbfe27060cdb8924882ce010517ff00d6d18f36eff8f0c024beb6dff2e57fe6d897bff5b421e01c023845f449adb806ff8e0bfe4d828cdbadb7ff008a71fb80624976c035b48a5ff09d1270082fbfe4b2b6e019b615c6c5ff027806ffd6dadb806ff87c81239c77449bff5b456e010fd7fe6d96dc0238eb6dff10b36eff84a2b97ff00d6d89251823e012a97fe6d89dbff5b430e01c021dc1b449adb806ff94a8925909ce011857ff00d6d1bf36eff8c6c02566b6dffc035b4ab5ff12780624970adb7ff00905bff06c9ecdb093806ffd6d9b644c2b5ffbfe4e2b6e01209127009030bb36eff948c0207eb6dff89234029e011f17ff00d6dc0227c85449adb806ff81620d7fe6d8ebbff5b436e01bfe4fab6e011351270087101b806ffd6d9b659c015ffadb7ff00819bfe0b20dcdbc035b41d5ff0bf8062482a9b61bc605ff2e3806ffd6d281127008b7bfe43ab6e010cb80624894c035b4085ffbfe2e866cdbadb7ff008cb1257ff00d6d8925601ae01c024d6b6dff2b736eff96cbff5b400e010b97fe6d815adb806ff8b6c0255c00401

set_option maxRecDepth 16384 in
theorem groupMod1539 : GroupMod 1539 3 126 211 13 := by
  apply group_of_checks (w := table1539) (by decide) (by decide)
  all_goals decide +kernel

private def table1161 : ℕ :=
  0xf0f60c6457d0f3e1e3fc1bb075f62985f84634028c819eb196bed8390212c2057dafa42a1cf8710902fc386795f5f64084586360c5ff87f0f3d47b40db07e1ebe8b68fe1f878c531495f632d83037206be912f0f2be13d7db0714e11850f0e31c3c47fafb0e441f879eb5f64083ff0e3d6c1d7d95f206188be0355f7c3c278fe3c051c65afa20a7ac81b0708fc3877033e1e3f8a2f0f60e57c310311ffc3cafafb3d6c1f878060540b57d02fe1ebed830f55f7c3d838fe1ca0df87f0e496c1c3119305ebe82e84709c68f870a55f640839b07e1ebecaf8a622c3047f9032bc2657d08314ebed839eb1fe328d3afa39ac1f8710be1e058eaf0f60c34423afa08885c818735f7c3cf586245ac1c651811ffc385595fe1ebed839033d42357db075f7c38d7afb2bc5bc1df0f60e7ad7d1efe1e0689c14b206becf58ca41ec1d7d8fe0483ff871e55f629c39f0e07e57c7f84fe1ebe92203901e4080fafb60c89f87183e1e3f86cf0f0142b57d8621608bc81b075f6328ad90230e7ac2308fe1ebed8395f1ffc3903afa1bac1c53afb60e57f871715f60e833b07196becf5f0e2bc6c47f1f10c7c3d8381a1684ef87f0e466c1d7d9eb206becaf8ca1248440bb07e1ebe8ce14d5f640cafafb60e7af871e7206be8ee8a63161cd7d8ff3d409f8710108fc3d8384f5f7c3889afa1c091c17f0f60c1057d95f14e3f8e4afb2bec1f872291ffc3cf503be1e03d839024140857d8fe2e839f878375f7c3d830f7076be91ef0e0d6c1c231955f60bcf5afb60c17f87f0f2bc7e47fb07e1e188920a7e1ebec399022c41d43184636a13f871511ffc38df8a760c4657d0c31963f896b075f7c3829afb3d657c810850362990fafa172c1f8790227e57d7d09be1ebec27afa3e873c81b070c7c3caf9ebe1e3f80c8cb60c6a57df0f3d6c1d7d0d32061190010d5f7c3d838172bc75f87873e1ebe826f0e46e7ac7fafb60c11c092195f640809b075f7c3c1bafa17867c818cb60c2557d213e1e05866afa112c1f879eb037c38b514f14ebed8390244657d7d8a613c6347f873e1ebe83e1e95f6408bdafb09c77c6510320611876f0e286c1c318ff2be7af870295f7c3d83afb60c38f872490c60b82d84fe1ebe838f0f2bc4547f95f5f629d838fe34872f87f0e3a6c1c23043206becf522b1963f854f0f60e7ad7dafa35a57c1db075f7c389b9033d48357d023e1ebec3903d1ffc392180e03ac1f87f0e1ae02d7d0af206be8ac18508fc3d838fe40836c53b07e1ebe8328cb3d45747f86360c2cf872315f640caf09102fc38cdafb2bec1f879023b46257d9ebe1e11d83afa22037c17b075f6298e395fe1e3fcf5f0f60c8257d173e1ebed8383a4741a423afb3d6c1f8795f1ffc3891f0f0e4584311b3e1e3f8deb075f632895afa0a27ac8181a4382df8713d5f7c3c271f320618caff0e02ec1d7d9eb5f6408ffafb60e57f87f0e0948d47fb07026be808afb06c2ec81b075f7c3865087e1e068b48a760c8857d09d1ffc383dafa2f213c659021d45043195fe1ebed83b07e1e1882cf0e0de57c7fafb60c7df871d108e40cf58ca1f6c1d7d1ab076be89a9eb5f7c3c398fe48006f870d55f6408ab84760c80c53f0e0c67ac7fb07e1ebecaf81633257f871d95f7c3d8310f05ebe8e2f0f3d6c1d7df0f60c8e4239ebe1e3f8908730c7c38ddafa25013c8121be1ebec279032bc0557dafa3fac1f870491fe04807837206be864f0e2cec1d7d8fe0f05dc650e90c7c3d83f0e0ac1b47fb07e1e11cf50f95f60e899afb0e48ff87afa2aac1c530611ffc3caf197e1ebed8382e3867ad7db0708fc388f86237049c81f0f09e57d7d1fbe1e3f80690218c5957d07719618d830551ffc3cf5afa2621cf8715314e3fcaff0f60c7057d8462386dc8184f5f7c38050c55f632d838ff3d44bf878a72bec1d7d11b206be804afb60e7af8795f5f640803b07e1ebe802f0e00400401

set_option maxRecDepth 16384 in
theorem groupMod1161 : GroupMod 1161 7 42 55 2 := by
  apply group_of_checks (w := table1161) (by decide) (by decide)
  all_goals decide +kernel

end PosSplit.Rec

/-! The contracted recurrence controls the error in the polynomial
prime count in each class of a small explicit modulus. -/

namespace PosSplit.Rec
open Finset
open scoped Classical

private lemma group_initial {n : ℕ} (hn : n < 25) :
    512 * (n:ℝ) * 2^(n-8) ≤ 2048 * (7/4:ℝ)^n := by
  interval_cases n <;> norm_num

private lemma group_tail {n : ℕ} (hn : 128 ≤ n) :
    2048 * (7/4:ℝ)^n ≤ (1/1000:ℝ) * 2^n := by
  rw [show (7/4 : ℝ) = 7/8*2 by norm_num, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num) hn) (by norm_num)) ?_
  norm_num

theorem group_decay {m p q u v h n : ℕ} [NeZero p] [NeZero q]
    (hm : 8 ≤ m.log2) (hg : p*q ≤ 512) (hh : h+(m.log2-1) ≤ 25)
    (hn : 128 ≤ n) (H : GroupMod m p q u v)
    (T : ∃ B C K, Contract h (m.log2-1)
      (fun k (i : ZMod p × ZMod q) =>
        if (rep m u v i.1.val i.2.val).log2 = k then 1 else 0) B C K)
    (b : R) :
    ((((primes n).filter (fun G => BitPoly.decode m ∣ G-b)).card:ℝ) * ((p*q:ℕ):ℝ))
      ≤ (1001/1000:ℝ)*2^n/n := by
  obtain ⟨W,hzero,hstep,hbound,hprime⟩ := group_prime (by omega) H
  obtain ⟨B,C,K,hT⟩ := T
  have hW : Recurrence (m.log2-1)
      (fun k (i : ZMod p × ZMod q) =>
        if (rep m u v i.1.val i.2.val).log2 = k then 1 else 0) W := by
    refine ⟨hzero, fun d hd i => ?_⟩
    simpa only [action, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      using hstep d (by omega) i
  have hstart : ∀ k : ℕ, k < h+(m.log2-1) → ∀ i, |W k i| ≤ 2048 * (7/4:ℝ)^k := by
    intro k hk i
    refine (hbound k i).trans (le_trans ?_ (group_initial (by omega : k < 25)))
    have hhg : (↑(p*q:ℕ):ℝ) ≤ 512 := by exact_mod_cast hg
    have hkm : k-m.log2 ≤ k-8 := by omega
    gcongr
    norm_num
  obtain ⟨i,hi⟩ := hprime n (by omega) b
  have htail := (hT.decay hW (by norm_num : (0:ℝ) ≤ 2048) hstart n i).trans (group_tail hn)
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)]
  linarith only [hi,htail]

end PosSplit.Rec
