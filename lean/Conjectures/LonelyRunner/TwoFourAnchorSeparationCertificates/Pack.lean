import Mathlib
-- Adapted from Conjectures.LonelyRunner.ThreeAnchorShiftCertificate.
open scoped Classical
noncomputable section
namespace LR
def taPack (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * 1024 ^ i

def taOnes (n : ℕ) : ℕ :=
  ((1 <<< (10 * n)) - 1) / 1023

def taMark (n x : ℕ) : ℕ :=
  ((x &&& (512 * taOnes n)) >>> 9)

def taRows (b : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ r => (r <<< 4010) + 1) b

def taMiss (p : ℕ → ℕ) (v : ℕ) : ℕ :=
  p (v - 40) + (p (v + 361) - p (v + 1))

def taSum (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k z => z + u k) n

def taClip (n w : ℕ) : ℕ :=
  w - 511 * taOnes n - taMark n w

def taExcess (n : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun h d => taClip n (512 * taOnes n + d + u (h + 41) - u h)) k

def taMinimum (n : ℕ) (u : ℕ → ℕ) (inv : ℕ) : ℕ :=
  let f := fun k => u (Nat.mod (k * inv) 401)
  taSum f 41 - taExcess n f 401

def taWin (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range 41, f (k+r)

def taMinWin (f : ℕ → ℕ) : ℕ :=
  (Finset.range 401).inf' ⟨0, by simp⟩ (taWin f)

theorem taOnes_eq (n : ℕ) : taOnes n = taPack n (fun _ => 1) := by
  simp only [taOnes, taPack, Nat.shiftLeft_eq, one_mul, pow_mul]
  rw [show (2 : ℕ) ^ 10 = 1024 by decide, ← geom_sum_mul_of_one_le (by decide : 1 ≤ (1024 : ℕ)) n]
  exact Nat.mul_div_cancel _ (by decide : 0 < 1023)

theorem taDigit_head (n : ℕ) (f : ℕ → ℕ) :
    taPack (n + 1) f = f 0 + 1024 * taPack n (fun i => f (i + 1)) := by
  unfold taPack
  rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.add_comm, Finset.mul_sum]
  refine congrArg (f 0 + ·) (Finset.sum_congr rfl ?_)
  intro i _
  rw [pow_succ', Nat.mul_left_comm]

theorem taDigit_shift (k a b : ℕ) :
    a &&& (2 ^ k * b) = 2 ^ k * ((a / 2 ^ k) &&& b) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have ht := Nat.land_bit (Nat.bodd a) (Nat.div2 a) false (2 ^ k * b)
    rw [Nat.bit_bodd_div2, Bool.and_false, Nat.bit_false, Nat.div2_val] at ht
    rw [pow_succ', Nat.mul_assoc, ht, ih, Nat.div_div_eq_div_mul, Nat.mul_assoc]

theorem taDigit_land (a p q : ℕ) (ha : a < 1024) :
    (a + 1024 * p) &&& (512 + 1024 * q) = 512 * (a / 512) + 1024 * (p &&& q) := by
  rw [show 512 + 1024 * q = 2 ^ 9 * (2 * q + 1) by ring, taDigit_shift,
      show (2 : ℕ) ^ 9 = 512 by decide,
      show (a + 1024 * p) / 512 = 2 * p + a / 512 by omega]
  rcases show a / 512 = 0 ∨ a / 512 = 1 by omega with h | h
  · rw [h, Nat.add_zero, show 2 * p &&& (2 * q + 1) = 2 * (p &&& q) from
        Nat.land_bit false p true q]
    ring
  · rw [h, show (2 * p + 1) &&& (2 * q + 1) = 2 * (p &&& q) + 1 from
        Nat.land_bit true p true q]
    ring

theorem taDigit_mask (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < n → f i < 1024) :
    taPack n f &&& (512 * taPack n (fun _ => 1)) = 512 * taPack n (fun i => f i / 512) := by
  induction n generalizing f with
  | zero => simp [taPack]
  | succ n ih =>
    rw [taDigit_head, taDigit_head, taDigit_head, Nat.mul_add, Nat.mul_one,
        Nat.mul_left_comm 512 1024, taDigit_land _ _ _ (hf 0 (Nat.succ_pos n)),
        ih (fun i => f (i + 1)) (fun i hi => hf _ (Nat.succ_lt_succ hi)),
        Nat.mul_add, Nat.mul_left_comm 512 1024]

theorem taMark_pack (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < n → f i < 1024) :
    taMark n (taPack n f) = taPack n (fun i => f i / 512) := by
  rw [taMark, taOnes_eq, taDigit_mask n f hf, Nat.shiftRight_eq_div_pow]
  exact Nat.mul_div_cancel_left _ (by decide : 0 < 512)

theorem taPack_inj (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i, i < n → f i < 1024)
    (hg : ∀ i, i < n → g i < 1024) (h : taPack n f = taPack n g) :
    ∀ i, i < n → f i = g i := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [taDigit_head, taDigit_head] at h
    have ht : taPack n (fun i => f (i + 1)) = taPack n (fun i => g (i + 1)) := by
      have hf0 := hf 0 (Nat.succ_pos n)
      have hg0 := hg 0 (Nat.succ_pos n)
      omega
    intro i hi
    cases i with
    | zero =>
      rw [ht] at h
      exact Nat.add_right_cancel h
    | succ i =>
      exact ih (fun j => f (j + 1)) (fun j => g (j + 1))
        (fun j hj => hf _ (Nat.succ_lt_succ hj)) (fun j hj => hg _ (Nat.succ_lt_succ hj))
        ht i (Nat.lt_of_succ_lt_succ hi)

theorem taP_add (n : ℕ) (f g : ℕ → ℕ) :
    taPack n f + taPack n g = taPack n (fun i => f i + g i) := by
  unfold taPack
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (Nat.add_mul (f i) (g i) (1024 ^ i)).symm

theorem taP_sub (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i, i < n → g i ≤ f i) :
    taPack n f - taPack n g = taPack n (fun i => f i - g i) := by
  have hs : taPack n (fun i => f i - g i) + taPack n g = taPack n f := by
    rw [taP_add]
    unfold taPack
    refine Finset.sum_congr rfl ?_
    intro i hi
    dsimp only
    rw [Nat.sub_add_cancel (h i (Finset.mem_range.mp hi))]
  rw [← hs, Nat.add_sub_cancel]

theorem taP_mul (n c : ℕ) (f : ℕ → ℕ) :
    c * taPack n f = taPack n (fun i => c * f i) := by
  unfold taPack
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (Nat.mul_assoc c (f i) (1024 ^ i)).symm

theorem taP_const (n c : ℕ) :
    c * taOnes n = taPack n (fun _ => c) := by
  rw [taOnes_eq, taP_mul]
  simp only [Nat.mul_one]

theorem taP_ext (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i, i < n → f i = g i) :
    taPack n f = taPack n g := by
  unfold taPack
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem taP_sum (n m : ℕ) (f : ℕ → ℕ → ℕ) :
    taSum (fun x => taPack n (fun i => f i x)) m =
      taPack n (fun i => ∑ x ∈ Finset.range m, f i x) := by
  induction m with
  | zero => simp [taSum, taPack]
  | succ m ih =>
    change taSum (fun x => taPack n (fun i => f i x)) m + taPack n (fun i => f i m) = _
    rw [ih, taP_add]
    apply taP_ext
    intro i _
    exact (Finset.sum_range_succ (fun x => f i x) m).symm

theorem taP_get (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < n → f i < 1024)
    (i : ℕ) (hi : i < n) : Nat.mod ((taPack n f) >>> (10*i)) 1024 = f i := by
  rw [Nat.shiftRight_eq_div_pow]
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ n =>
      rw [Nat.mul_zero, pow_zero, Nat.div_one, taDigit_head]
      exact Eq.trans (Nat.add_mul_mod_self_left _ _ _) (Nat.mod_eq_of_lt (hf 0 hi))
  | succ i ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ n =>
      have h0 := hf 0 (Nat.succ_pos n)
      have hd : (f 0 + 1024 * taPack n (fun j => f (j + 1))) / 1024 =
          taPack n (fun j => f (j + 1)) := by omega
      rw [Nat.mul_succ, Nat.add_comm (10 * i) 10, pow_add,
          show (2 : ℕ) ^ 10 = 1024 by decide, ← Nat.div_div_eq_div_mul, taDigit_head, hd]
      exact ih n (fun j => f (j + 1)) (fun j hj => hf _ (Nat.succ_lt_succ hj))
        (Nat.lt_of_succ_lt_succ hi)

theorem taM_rows (b : ℕ) :
    taRows b = ∑ i ∈ Finset.range b, 1024 ^ (401 * i) := by
  induction b with
  | zero => simp [taRows]
  | succ b ih =>
    change (taRows b <<< 4010) + 1 = _
    have hs (r k : ℕ) : r <<< (10 * k) = r * 1024 ^ k := by
      rw [Nat.shiftLeft_eq, pow_mul, show (2 : ℕ) ^ 10 = 1024 by decide]
    have ht (r : ℕ) : r <<< 4010 = r * 1024 ^ 401 := hs r 401
    rw [ht, ih, Finset.sum_mul, Finset.sum_range_succ']
    simp only [Nat.mul_zero, pow_zero, Nat.mul_add, Nat.mul_one, pow_add]

def taM_gap (a i : ℕ) : ℕ :=
  if Nat.mod (a + 401 - i) 401 < 41 then 0 else 1

theorem taM_miss (l b a : ℕ) (w p : ℕ → ℕ) (hb : l + b ≤ 401)
    (hp : ∀ q, p q = ∑ i ∈ Finset.range (min b (q - l)), w i) :
    taMiss p (Nat.mod a 401) = ∑ i ∈ Finset.range b, taM_gap a (l + i) * w i := by
  have h (q : ℕ) : p q = ∑ i ∈ Finset.range b, if l + i < q then w i else 0 := by
    rw [hp, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_range, Finset.mem_filter, lt_min_iff]
    omega
  rw [taMiss, h, h, h, ← Finset.sum_tsub_distrib _ ?_, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : l + i ≤ 401 := by have := Finset.mem_range.mp hi; omega
    have hv : Nat.mod a 401 < 401 := Nat.mod_lt _ (by decide)
    have hm : Nat.mod (a + 401 - (l + i)) 401 =
        HMod.hMod (Nat.mod a 401 + 401 - (l + i)) 401 := by
      rw [Nat.add_sub_assoc hi' a, Nat.add_sub_assoc hi' (Nat.mod a 401)]
      exact (Nat.mod_add_mod _ _ _).symm
    rw [taM_gap, hm, ite_mul, zero_mul, one_mul]
    split_ifs <;> omega
  · intro i _
    split_ifs <;> omega

theorem taM_prod (b : ℕ) (f g : ℕ → ℕ) :
    (∑ i ∈ Finset.range b, f i * 1024 ^ (401 * i)) *
      (∑ j ∈ Finset.range 401, g j * 1024 ^ j) =
      taPack (401 * b) (fun i => f (i / 401) * g (Nat.mod i 401)) := by
  unfold taPack
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih, Nat.mul_succ, Finset.sum_range_add,
      Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hm : Nat.mod (401 * b + j) 401 = j := by
      rw [Nat.add_comm]
      exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt hj')
    dsimp only
    rw [show (401 * b + j) / 401 = b by omega, hm, pow_add]
    ac_rfl

def taSLo (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).inf' ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩ (taWin f)

theorem taSLo_iff (f : ℕ → ℕ) (k m : ℕ) :
    m ≤ taSLo f k ↔ ∀ j, j ≤ k → m ≤ taWin f j := by
  unfold taSLo
  constructor
  · intro h j hj
    exact h.trans (Finset.inf'_le (taWin f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · intro h
    refine Finset.le_inf' _ _ ?_
    intro j hj
    exact h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem taSLo_le (f : ℕ → ℕ) (k : ℕ) : taSLo f k ≤ taWin f k :=
  (taSLo_iff f k _).mp le_rfl k le_rfl

theorem taSLo_step (f : ℕ → ℕ) (k : ℕ) :
    taSLo f (k + 1) = min (taSLo f k) (taWin f (k + 1)) := by
  apply le_antisymm
  · refine le_min ((taSLo_iff f k _).mpr ?_) (taSLo_le f (k + 1))
    intro j hj
    exact (taSLo_iff f (k + 1) _).mp le_rfl j (Nat.le_succ_of_le hj)
  · refine (taSLo_iff f (k + 1) _).mpr ?_
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with he | hl
    · subst j
      exact min_le_right _ _
    · exact (min_le_left _ _).trans ((taSLo_iff f k _).mp le_rfl j (Nat.le_of_lt_succ hl))

theorem taSLo_end (f : ℕ → ℕ) (he : taWin f 401 = taWin f 0) :
    taSLo f 401 = taMinWin f := by
  unfold taMinWin
  apply le_antisymm
  · refine Finset.le_inf' _ _ ?_
    intro j hj
    exact (taSLo_iff f 401 _).mp le_rfl j (Nat.le_of_lt (Finset.mem_range.mp hj))
  · refine (taSLo_iff f 401 _).mpr ?_
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with h | h
    · subst j
      rw [he]
      exact Finset.inf'_le (taWin f) (Finset.mem_range.mpr (by decide : 0 < 401))
    · exact Finset.inf'_le (taWin f) (Finset.mem_range.mpr h)

theorem taSWin_step (f : ℕ → ℕ) (k : ℕ) :
    taWin f (k + 1) + f k = taWin f k + f (k + 41) := by
  calc
    _ = (∑ r ∈ Finset.range 41, f (k + (r + 1))) + f (k + 0) := by
      rw [Nat.add_zero]
      refine congrArg (· + f k) (Finset.sum_congr rfl ?_)
      intro r _
      rw [Nat.add_assoc, Nat.add_comm 1 r]
    _ = _ := (Finset.sum_range_succ' (fun r => f (k + r)) 41).symm.trans
      (Finset.sum_range_succ (fun r => f (k + r)) 41)

def taSD (f : ℕ → ℕ) (k : ℕ) : ℕ := taWin f k - taSLo f k

theorem taSD_le (f : ℕ → ℕ) (hf : ∀ x, f x ≤ 1) (k : ℕ) :
    taSD f k ≤ 41 := by
  calc
    _ ≤ taWin f k := Nat.sub_le _ _
    _ ≤ ∑ _r ∈ Finset.range 41, (1 : ℕ) := Finset.sum_le_sum fun r _ => hf (k + r)
    _ = 41 := by simp

theorem taSD_step (f : ℕ → ℕ) (k : ℕ) :
    taSD f k + f (k + 41) - f k = taSD f (k + 1) := by
  unfold taSD
  rw [taSLo_step]
  have h := taSWin_step f k
  have hl := taSLo_le f k
  omega

theorem taSClip_pack (n : ℕ) (d x y : ℕ → ℕ)
    (hd : ∀ i, d i ≤ 41) (hx : ∀ i, x i ≤ 1) (hy : ∀ i, y i ≤ 1) :
    taClip n (512 * taOnes n + taPack n d + taPack n x - taPack n y) =
      taPack n (fun i => d i + x i - y i) := by
  let w := fun i => 512 + d i + x i - y i
  have he : 512 * taOnes n + taPack n d + taPack n x - taPack n y = taPack n w := by
    rw [taP_const, taP_add, taP_add]
    refine taP_sub n _ y ?_
    intro i _
    have := hy i
    omega
  have hw (i : ℕ) : 511 ≤ w i ∧ w i < 1024 := by
    have h₁ := hd i
    have h₂ := hx i
    have h₃ := hy i
    dsimp only [w]
    omega
  have hc (i : ℕ) (_ : i < n) : w i / 512 ≤ w i - 511 := by
    have := hw i
    omega
  rw [he, taClip, taMark_pack n w (fun i _ => (hw i).2), taP_const,
    taP_sub n w _ (fun i _ => (hw i).1), taP_sub n _ _ hc]
  refine taP_ext n _ _ ?_
  intro i _
  have h := hw i
  dsimp only [w] at h ⊢
  omega

theorem taSExcess (n : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ i x, f i x ≤ 1) (k : ℕ) :
    taExcess n (fun x => taPack n (fun i => f i x)) k = taPack n (fun i => taSD (f i) k) := by
  induction k with
  | zero =>
    change 0 = taPack n (fun i => taSD (f i) 0)
    simp [taPack, taSD, taSLo]
  | succ k ih =>
    change taClip n (512 * taOnes n + taExcess n (fun x => taPack n (fun i => f i x)) k +
      taPack n (fun i => f i (k + 41)) - taPack n (fun i => f i k)) = _
    rw [ih, taSClip_pack n _ _ _ (fun i => taSD_le (f i) (hf i) k)
      (fun i => hf i (k + 41)) (fun i => hf i k)]
    exact taP_ext n _ _ fun i _ => taSD_step (f i) k

theorem taMin_eq (n a : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ i x, f i x ≤ 1) :
    taMinimum n (fun x => taPack n (fun i => f i x)) a =
      taPack n (fun i => taMinWin (fun k => f i (Nat.mod (k*a) 401))) := by
  let g := fun i k => f i (Nat.mod (k * a) 401)
  have he (i : ℕ) : taWin (g i) 401 = taWin (g i) 0 := by
    unfold taWin
    refine Finset.sum_congr rfl ?_
    intro r _
    dsimp only [g]
    rw [Nat.add_mul, Nat.zero_add, Nat.add_comm (401 * a)]
    exact congrArg (f i) (Nat.add_mul_mod_self_left _ _ _)
  have hs : taSum (fun x => taPack n (fun i => g i x)) 41 =
      taPack n (fun i => taWin (g i) 0) := by
    rw [taP_sum n 41 g]
    simp only [taWin, Nat.zero_add]
  change taSum (fun x => taPack n (fun i => g i x)) 41 -
      taExcess n (fun x => taPack n (fun i => g i x)) 401 =
    taPack n (fun i => taMinWin (g i))
  have hd (i : ℕ) (_ : i < n) : taSD (g i) 401 ≤ taWin (g i) 0 :=
    (Nat.sub_le _ _).trans_eq (he i)
  rw [hs, taSExcess n g (fun i k => hf i (Nat.mod (k * a) 401)), taP_sub n _ _ hd]
  refine taP_ext n _ _ ?_
  intro i _
  unfold taSD
  rw [← he i, Nat.sub_sub_self (taSLo_le (g i) 401), taSLo_end (g i) (he i)]


end LR
