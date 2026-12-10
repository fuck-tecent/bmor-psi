import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA1

noncomputable section

namespace Ap2PowSignedOps
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT

/-- Division-free binary-doubling construction of `ones w n` for `n < 2 ^ bits`. -/
def onesBin : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | bits + 1, w, n =>
    let q := n / 2
    let h := onesBin bits w q
    let dbl := h + (h <<< (w * q))
    if n % 2 = 0 then dbl else 1 + (dbl <<< w)

theorem onesBin_eq (bits w n : ℕ) (hn : n < 2 ^ bits) :
    onesBin bits w n = packed w n (fun _ => 1) := by
  induction bits generalizing n with
  | zero =>
    have hz : n = 0 := by omega
    subst hz; simp [onesBin, packed, word]
  | succ bits ih =>
    have hq : n / 2 < 2 ^ bits := by
      have : 2 ^ (bits + 1) = 2 * 2 ^ bits := pow_succ' 2 bits
      omega
    have ihq := ih (n / 2) hq
    rw [onesBin]
    rw [ihq, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ (n / 2))]
    have hdbl : packed w (n / 2) (fun _ => 1) + (2 ^ w) ^ (n / 2) * packed w (n / 2) (fun _ => 1) =
        packed w (2 * (n / 2)) (fun _ => 1) := by
      rw [show 2 * (n / 2) = n / 2 + n / 2 by omega]
      exact (Ap2PowWords.split (2 ^ w) (n / 2) (n / 2) (fun _ => 1)).symm
    rw [hdbl]
    by_cases he : n % 2 = 0
    · rw [if_pos he]; exact congrArg (fun m => packed w m (fun _ => 1)) (by omega)
    · rw [if_neg he, Nat.shiftLeft_eq]
      have h1 : (1 : ℕ) = word (2 ^ w) 1 (fun _ => 1) := by simp [word]
      have hsp := Ap2PowWords.split (2 ^ w) 1 (2 * (n / 2)) (fun _ => 1)
      have hnn : n = 1 + 2 * (n / 2) := by omega
      calc 1 + packed w (2 * (n / 2)) (fun _ => 1) * 2 ^ w
          = word (2 ^ w) 1 (fun _ => 1) + (2 ^ w) ^ 1 * packed w (2 * (n / 2)) (fun _ => 1) := by
            rw [← h1, pow_one, Nat.mul_comm]
        _ = packed w (1 + 2 * (n / 2)) (fun _ => 1) := hsp.symm
        _ = packed w n (fun _ => 1) := by rw [← hnn]

def onesFast (w n : ℕ) : ℕ := onesBin 28 w n

theorem onesFast_eq {w n : ℕ} (hw : 0 < w) (hn : n < 2 ^ 28) :
    onesFast w n = ones w n := by
  rw [onesFast, onesBin_eq 28 w n hn, ← ones_eq w n hw]

def biasFast (W n : ℕ) : ℕ := onesFast W n <<< (W - 1)
def halfBiasFast (W n : ℕ) : ℕ := onesFast W n <<< (W - 2)

theorem biasFast_eq {W n : ℕ} (hW : 1 ≤ W) (hn : n < 2 ^ 28) :
    biasFast W n = bias W n := by
  rw [biasFast, bias, Nat.shiftLeft_eq, ← Nat.one_shiftLeft, onesFast_eq (by omega) hn]

theorem halfBiasFast_eq {W n : ℕ} (hW : 2 ≤ W) (hn : n < 2 ^ 28) :
    halfBiasFast W n = halfBias W n := by
  rw [halfBiasFast, halfBias, Nat.shiftLeft_eq, ← Nat.one_shiftLeft, onesFast_eq (by omega) hn]

def sliceFast (w n s k x : ℕ) : ℕ :=
  let o := onesFast w n
  (x >>> s) &&& ((o <<< k) - o)

theorem sliceFast_eq {w n s k x : ℕ} (hw : 0 < w) (hn : n < 2 ^ 28) :
    sliceFast w n s k x = Ap2PowMomentLaw.slice w n s k x := by
  rw [sliceFast]
  rw [Nat.shiftLeft_eq, show onesFast w n * 2 ^ k - onesFast w n = onesFast w n * (2 ^ k - 1) from by
    rw [Nat.mul_sub, Nat.mul_one], onesFast_eq hw hn, ← Nat.one_shiftLeft, ← mask, Ap2PowMomentLaw.slice]

def evensFast (w m x : ℕ) : ℕ :=
  let o := onesFast (2 * w) m
  x &&& ((o <<< w) - o)
def oddsFast (w m x : ℕ) : ℕ :=
  let o := onesFast (2 * w) m
  (x >>> w) &&& ((o <<< w) - o)

theorem evensFast_eq {w m x : ℕ} (hw : 0 < w) (hm : m < 2 ^ 28) :
    evensFast w m x = evens w m x := by
  rw [evensFast]
  rw [Nat.shiftLeft_eq, show onesFast (2 * w) m * 2 ^ w - onesFast (2 * w) m = onesFast (2 * w) m * (2 ^ w - 1) from by
    rw [Nat.mul_sub, Nat.mul_one], onesFast_eq (by omega) hm, ← Nat.one_shiftLeft, ← mask, evens]

theorem oddsFast_eq {w m x : ℕ} (hw : 0 < w) (hm : m < 2 ^ 28) :
    oddsFast w m x = odds w m x := by
  rw [oddsFast]
  rw [Nat.shiftLeft_eq, show onesFast (2 * w) m * 2 ^ w - onesFast (2 * w) m = onesFast (2 * w) m * (2 ^ w - 1) from by
    rw [Nat.mul_sub, Nat.mul_one], onesFast_eq (by omega) hm, ← Nat.one_shiftLeft, ← mask, odds]

/-- Signed division by 2 on packed `W`-bit words (`n < 2^28`). -/
def ediv2ZFast (W n x : ℕ) : ℕ :=
  sliceFast W n 1 (W - 1) x + halfBiasFast W n

theorem ediv2ZFast_eq {W n : ℕ} (hW : 2 ≤ W) (hn : n < 2 ^ 28) {f : ℕ → ℤ}
    (hf : InBounds W n f) (heven : ∀ i < n, (2 : ℤ) ∣ f i) :
    ediv2ZFast W n (encZ W n f) = encZ W n (fun i => f i / 2) := by
  unfold ediv2ZFast
  rw [sliceFast_eq (by omega) hn, halfBiasFast_eq hW hn, halfBias_eq W n hW, encZ,
    slice_eq (by omega) 1 (W - 1) _ (encZ_fits hW hf) (by omega), pack_add]
  refine pack_congr W n fun i hi => ?_
  dsimp only
  obtain ⟨hl, hu⟩ := hf i hi
  obtain ⟨q, hq⟩ := heven i hi
  have h2W : (2 : ℤ) ^ W = 2 * (2 ^ (W - 1) : ℤ) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
  have h2W1 : (2 : ℤ) ^ (W - 1) = 2 * (2 ^ (W - 2) : ℤ) := by
    conv_lhs => rw [show W - 1 = (W - 2) + 1 by omega, pow_succ']
  have hpow_pos : (1 : ℤ) ≤ 2 ^ (W - 2) := one_le_pow₀ (by decide)
  have hlt : (f i + (2 ^ (W - 1) : ℤ)).toNat >>> 1 < 2 ^ (W - 1) := by
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    apply Nat.div_lt_of_lt_mul
    zify
    rw [Int.toNat_of_nonneg (by linarith)]
    linarith [h2W]
  rw [Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow, pow_one]
  have hnn1 : 0 ≤ f i + (2 ^ (W - 1) : ℤ) := by linarith
  have hnn2 : 0 ≤ q + (2 ^ (W - 2) : ℤ) := by rw [hq, h2W1] at hnn1; linarith
  have hnat_eq : (f i + (2 ^ (W - 1) : ℤ)).toNat = 2 * (q + (2 ^ (W - 2) : ℤ)).toNat := by
    zify [hnn1, hnn2]
    rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, hq, h2W1]
    ring
  have hdiv_nat : (f i + (2 ^ (W - 1) : ℤ)).toNat / 2 = (q + (2 ^ (W - 2) : ℤ)).toNat := by
    rw [hnat_eq, Nat.mul_div_right _ (by decide)]
  have hfi_div : f i / 2 = q := by rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hdiv_nat, hfi_div, h2W1]
  zify [hnn2]
  rw [Int.toNat_of_nonneg hnn2, Int.toNat_of_nonneg (by linarith)]
  ring

/-- Coarsen `2 * M` signed `W`-bit lanes (`M ≤ 2^d`, `M < 2^28`) into `M` signed `W`-bit lanes (`s = 2`). -/
def coarsen2Z (W d M x : ℕ) : ℕ :=
  let sum := evensFast W M x + oddsFast W M x - onesFast (2 * W) M * (1 <<< (W - 1))
  compactV2 d (2 * W) W sum

theorem coarsen2Z_eq {W d M : ℕ} (hW : 2 ≤ W) (hM : M ≤ 2 ^ d) (hM28 : M < 2 ^ 28)
    {f : ℕ → ℤ} (hf : InBounds W (2 * M) f)
    (hf2 : InBounds W M (fun i => f (2 * i) + f (2 * i + 1))) :
    coarsen2Z W d M (encZ W (2 * M) f) = encZ W M (fun i => f (2 * i) + f (2 * i + 1)) := by
  have hev := evens_eq (by omega : 0 < W) _ (encZ_fits hW hf)
  have hod := odds_eq (by omega : 0 < W) _ (encZ_fits hW hf)
  have hsum_add : packed (2 * W) M (fun i => (f (2 * i) + (2 ^ (W - 1) : ℤ)).toNat) +
      packed (2 * W) M (fun i => (f (2 * i + 1) + (2 ^ (W - 1) : ℤ)).toNat) =
      packed (2 * W) M (fun i => (f (2 * i) + (2 ^ (W - 1) : ℤ)).toNat +
        (f (2 * i + 1) + (2 ^ (W - 1) : ℤ)).toNat) := pack_add ..
  have hones : onesFast (2 * W) M * (1 <<< (W - 1)) = packed (2 * W) M (fun _ => 2 ^ (W - 1)) := by
    rw [onesFast_eq (by omega) hM28, Nat.one_shiftLeft, constant_eq _ _ _ (by omega)]
  have hle : ∀ i < M, 2 ^ (W - 1) ≤ (f (2 * i) + (2 ^ (W - 1) : ℤ)).toNat +
      (f (2 * i + 1) + (2 ^ (W - 1) : ℤ)).toNat := fun i hi => by
    obtain ⟨hl1, _⟩ := hf (2 * i) (by omega)
    obtain ⟨hl2, _⟩ := hf (2 * i + 1) (by omega)
    obtain ⟨hlp, _⟩ := hf2 i hi
    zify
    rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]
    linarith
  have hsub_eq : packed (2 * W) M (fun i => (f (2 * i) + (2 ^ (W - 1) : ℤ)).toNat +
        (f (2 * i + 1) + (2 ^ (W - 1) : ℤ)).toNat) -
      packed (2 * W) M (fun _ => 2 ^ (W - 1)) =
      packed (2 * W) M (fun i => (f (2 * i) + f (2 * i + 1) + (2 ^ (W - 1) : ℤ)).toNat) := by
    rw [pack_sub (2 * W) M _ _ hle]
    refine pack_congr (2 * W) M fun i hi => ?_
    obtain ⟨hl1, _⟩ := hf (2 * i) (by omega)
    obtain ⟨hl2, _⟩ := hf (2 * i + 1) (by omega)
    obtain ⟨hlp, _⟩ := hf2 i hi
    zify [hle i hi]
    rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith),
      Int.toNat_of_nonneg (by linarith)]
    ring
  unfold coarsen2Z
  dsimp only
  rw [evensFast_eq (by omega) hM28, oddsFast_eq (by omega) hM28, encZ, hev, hod, hsum_add, hones, hsub_eq]
  exact compactV2_n (by omega) (by omega) hM _ (encZ_fits hW hf2)

theorem sum_block_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a b off : ℕ) :
    (∑ r ∈ range a, ∑ s ∈ range b, f (b * (off + r) + s)) =
      ∑ k ∈ range (a * b), f (b * off + k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, Finset.sum_range_add, ih]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by congr 1; ring

theorem InBounds_of_sum_abs_le {W M s : ℕ} {f : ℕ → ℤ} {B : ℤ}
    (hB : 0 ≤ B) (hSB : (s : ℤ) * B < (2 ^ (W - 1) : ℤ))
    (hf : ∀ j < s * M, |f j| ≤ B) :
    InBounds W M (fun i => ∑ r ∈ range s, f (s * i + r)) := fun i hi => by
  have hsum : |∑ r ∈ range s, f (s * i + r)| ≤ (s : ℤ) * B := by
    calc |∑ r ∈ range s, f (s * i + r)|
        ≤ ∑ r ∈ range s, |f (s * i + r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ range s, B := Finset.sum_le_sum fun r hr =>
          hf (s * i + r) (by have := mem_range.mp hr; nlinarith)
      _ = (s : ℤ) * B := by simp
  exact abs_lt.mp (hsum.trans_lt hSB) |> fun ⟨l, u⟩ => ⟨l.le, u⟩

private theorem InBounds_pair_of_abs {W M : ℕ} {f : ℕ → ℤ} {B : ℤ}
    (h2B : 2 * B < (2 ^ (W - 1) : ℤ)) (hf : ∀ j < 2 * M, |f j| ≤ B) :
    InBounds W M (fun i => f (2 * i) + f (2 * i + 1)) := fun i hi => by
  have h1 := abs_le.mp (hf (2 * i) (by omega))
  have h2 := abs_le.mp (hf (2 * i + 1) (by omega))
  constructor <;> linarith

private theorem coarsenZ_block_le {M s a b : ℕ} {f : ℕ → ℤ} {B : ℤ}
    (hs : s = a * b) (hB : 0 ≤ B) (hf : ∀ j < s * M, |f j| ≤ B) :
    ∀ k < a * M, |∑ r ∈ range b, f (b * k + r)| ≤ (b : ℤ) * B := fun k hk => by
  have hk' : b * (a * M) = s * M := by rw [hs]; ring
  calc |∑ r ∈ range b, f (b * k + r)|
      ≤ ∑ r ∈ range b, |f (b * k + r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ range b, B := Finset.sum_le_sum fun r hr =>
        hf (b * k + r) (by have := mem_range.mp hr; nlinarith [hk'])
    _ = (b : ℤ) * B := by simp

private theorem coarsenZ_comp {W a b M : ℕ} {f : ℕ → ℤ} {c0 c1 : ℕ}
    (_h1 : c0 = encZ W (a * M) (fun j => ∑ s ∈ range b, f (b * j + s)))
    (h2 : c1 = encZ W M (fun i => ∑ r ∈ range a, ∑ s ∈ range b, f (b * (a * i + r) + s))) :
    c1 = encZ W M (fun i => ∑ k ∈ range (a * b), f ((a * b) * i + k)) := by
  rw [h2]
  refine congrArg (encZ W M) (funext fun i => ?_)
  have h := sum_block_mul f a b (a * i)
  rwa [show b * (a * i) = a * b * i by ring] at h

private theorem sum_double_range (n : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ range (2 * n), g k = ∑ t ∈ range n, (g (2 * t) + g (2 * t + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (fun t => g (2 * t) + g (2 * t + 1)),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]

private theorem pow_add_le_mul_pow2 {r W : ℕ} (hW : 1 ≤ W) : 2 ^ r * 2 ^ W ≤ 2 ^ (2 ^ r * W) := by
  have hr : r ≤ 2 ^ r - 1 := by
    induction r with
    | zero => omega
    | succ r ih =>
      have : 1 ≤ 2 ^ r := Nat.two_pow_pos r
      rw [pow_succ]; omega
  calc 2 ^ r * 2 ^ W = 2 ^ (r + W) := (pow_add 2 r W).symm
    _ ≤ 2 ^ ((2 ^ r - 1) * W + W) := by
        apply Nat.pow_le_pow_right (by decide)
        have : r ≤ (2 ^ r - 1) * W := le_trans hr (Nat.le_mul_of_pos_right _ hW)
        omega
    _ = 2 ^ (2 ^ r * W) := by
        congr 1
        cases hpow : 2 ^ r with
        | zero => exfalso; exact (Nat.two_pow_pos r).ne' hpow
        | succ m => rw [Nat.succ_sub_one, Nat.succ_mul]

/-- 1-pass bottom-up bitwise pair-folding of `2^r * M` `w`-bit lanes into `(2^r * w)`-bit lanes. -/
def foldSumN : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | r + 1, w, m, x =>
    let half := m / 2
    foldSumN r (2 * w) half (evensFast w half x + oddsFast w half x)

theorem foldSumN_eq {r w M : ℕ} (hw : 0 < w) (hM28 : 2 ^ (r - 1) * M < 2 ^ 28)
    (f : ℕ → ℕ) (fit : Fits w (2 ^ r * M) f) :
    foldSumN r w (2 ^ r * M) (packed w (2 ^ r * M) f) =
      packed (2 ^ r * w) M (fun i => ∑ t ∈ range (2 ^ r), f (2 ^ r * i + t)) := by
  induction r generalizing w f with
  | zero =>
    simp only [foldSumN, pow_zero, Nat.one_mul, Finset.range_one, Finset.sum_singleton, Nat.add_zero]
  | succ r ih =>
    let half := 2 ^ r * M
    have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
    have hm : 2 ^ (r + 1) * M = 2 * half := by rw [h2r, mul_assoc]
    have hdiv : (2 ^ (r + 1) * M) / 2 = half := by rw [hm, Nat.mul_div_right _ (by decide)]
    have hhalf28 : half < 2 ^ 28 := by simpa only [Nat.succ_sub_one] using hM28
    have hprev28 : 2 ^ (r - 1) * M < 2 ^ 28 := by
      have hp : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul_right M hp) hhalf28
    have fit2 : Fits w (2 * half) f := hm ▸ fit
    have hsum_fit : Fits (2 * w) half (fun j => f (2 * j) + f (2 * j + 1)) := fun j hj => by
      have a := fit2 (2 * j) (by omega)
      have b := fit2 (2 * j + 1) (by omega)
      have hpow : 2 * 2 ^ w ≤ 2 ^ (2 * w) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      calc (f (2 * j) + f (2 * j + 1)) < 2 ^ w + 2 ^ w := Nat.add_lt_add a b
        _ = 2 * 2 ^ w := by ring
        _ ≤ 2 ^ (2 * w) := hpow
    have hstep : evensFast w half (packed w (2 * half) f) + oddsFast w half (packed w (2 * half) f) =
        packed (2 * w) half (fun j => f (2 * j) + f (2 * j + 1)) := by
      rw [evensFast_eq hw hhalf28, oddsFast_eq hw hhalf28, evens_eq hw f fit2, odds_eq hw f fit2, pack_add]
    rw [foldSumN]
    rw [hdiv, hm, hstep, ih (by omega) hprev28 _ hsum_fit]
    rw [show 2 ^ r * (2 * w) = 2 ^ (r + 1) * w by rw [h2r]; ring]
    refine pack_congr (2 ^ (r + 1) * w) M fun i _ => ?_
    rw [h2r, sum_double_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show 2 * (2 ^ r * i + t) = 2 * 2 ^ r * i + 2 * t by ring,
      show 2 * 2 ^ r * i + 2 * t + 1 = 2 * 2 ^ r * i + (2 * t + 1) by ring]

def coarsenPow2Z (r W d M x : ℕ) : ℕ :=
  let s := 1 <<< r
  let sum := foldSumN r W (s * M) x
  let adj := onesFast (s * W) M * ((s - 1) * (1 <<< (W - 1)))
  compactV2 d (s * W) W (sum - adj)

theorem coarsenPow2Z_eq {r W d M : ℕ} (hr : 1 ≤ r) (hW : 2 ≤ W) (hM : M ≤ 2 ^ d)
    (hM28 : 2 ^ (r - 1) * M < 2 ^ 28)
    {f : ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B) (hSB : ((2 ^ r : ℕ) : ℤ) * B < (2 ^ (W - 1) : ℤ))
    (hf : ∀ j < 2 ^ r * M, |f j| ≤ B) :
    coarsenPow2Z r W d M (encZ W (2 ^ r * M) f) =
      encZ W M (fun i => ∑ k ∈ range (2 ^ r), f (2 ^ r * i + k)) := by
  let s := 2 ^ r
  have hs_pos : 0 < s := Nat.two_pow_pos r
  have hM28_1 : M < 2 ^ 28 := by
    have : 1 ≤ 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left M this) hM28
  have hf_in : InBounds W (s * M) f := fun j hj => by
    have := abs_le.mp (hf j hj)
    have hs1 : (1 : ℤ) ≤ (s : ℤ) := Int.ofNat_le.mpr hs_pos
    constructor <;> nlinarith
  have hsum_in : InBounds W M (fun i => ∑ k ∈ range s, f (s * i + k)) :=
    InBounds_of_sum_abs_le hB hSB hf
  have hfold : foldSumN r W (s * M) (encZ W (s * M) f) =
      packed (s * W) M (fun i => ∑ t ∈ range s, (f (s * i + t) + (2 ^ (W - 1) : ℤ)).toNat) :=
    foldSumN_eq (by omega : 0 < W) hM28 _ (encZ_fits hW hf_in)
  have hadj : onesFast (s * W) M * ((s - 1) * (1 <<< (W - 1))) =
      packed (s * W) M (fun _ => (s - 1) * 2 ^ (W - 1)) := by
    rw [onesFast_eq (by nlinarith) hM28_1, Nat.one_shiftLeft,
      constant_eq (s * W) M _ (by nlinarith)]
  have hcast_eq : ∀ i < M,
      ∑ k ∈ range s, (f (s * i + k) + (2 ^ (W - 1) : ℤ)).toNat =
        (s - 1) * 2 ^ (W - 1) + ((∑ k ∈ range s, f (s * i + k)) + (2 ^ (W - 1) : ℤ)).toNat := by
    intro i hi
    have hsum_nn : 0 ≤ (∑ k ∈ range s, f (s * i + k)) + (2 ^ (W - 1) : ℤ) := by
      have := (hsum_in i hi).1; linarith
    zify [hs_pos]
    rw [Int.toNat_of_nonneg hsum_nn]
    have hsum_z : ∑ k ∈ range s, ((f (s * i + k) + (2 ^ (W - 1) : ℤ)).toNat : ℤ) =
        (∑ k ∈ range s, f (s * i + k)) + (s : ℤ) * (2 ^ (W - 1) : ℤ) := by
      rw [Finset.sum_congr rfl fun k _ => Int.toNat_of_nonneg (by
        have := (hf_in (s * i + k) (by have := mem_range.mp ‹_›; nlinarith)).1; linarith)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_z]; ring
  have hle : ∀ i < M, (s - 1) * 2 ^ (W - 1) ≤ ∑ k ∈ range s, (f (s * i + k) + (2 ^ (W - 1) : ℤ)).toNat :=
    fun i hi => by rw [hcast_eq i hi]; omega
  unfold coarsenPow2Z
  dsimp only
  rw [Nat.one_shiftLeft]
  change compactV2 d (s * W) W (foldSumN r W (s * M) (encZ W (s * M) f) -
      onesFast (s * W) M * ((s - 1) * (1 <<< (W - 1)))) = _
  rw [hfold, hadj, pack_sub (s * W) M _ _ hle]
  have hdiff : packed (s * W) M (fun i =>
      (∑ k ∈ range s, (f (s * i + k) + (2 ^ (W - 1) : ℤ)).toNat) - (s - 1) * 2 ^ (W - 1)) =
      packed (s * W) M (fun i => ((∑ k ∈ range s, f (s * i + k)) + (2 ^ (W - 1) : ℤ)).toNat) :=
    pack_congr (s * W) M fun i hi => by rw [hcast_eq i hi, Nat.add_sub_cancel_left]
  rw [hdiff]
  exact compactV2_n (by nlinarith) (Nat.le_mul_of_pos_left W hs_pos) hM _ (encZ_fits hW hsum_in)

def coarsen4Z (W d M x : ℕ) : ℕ := coarsenPow2Z 2 W d M x
def coarsen16Z (W d M x : ℕ) : ℕ := coarsenPow2Z 4 W d M x
def coarsen64Z (W d M x : ℕ) : ℕ := coarsenPow2Z 6 W d M x

theorem coarsen4Z_eq {W d M : ℕ} (hW : 2 ≤ W) (hM : M ≤ 2 ^ d) (hM28 : 2 * M < 2 ^ 28)
    {f : ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B) (hSB : 4 * B < (2 ^ (W - 1) : ℤ))
    (hf : ∀ j < 4 * M, |f j| ≤ B) :
    coarsen4Z W d M (encZ W (4 * M) f) = encZ W M (fun i => ∑ k ∈ range 4, f (4 * i + k)) :=
  coarsenPow2Z_eq (r := 2) (by decide) hW hM (by simpa using hM28) hB (by simpa using hSB) hf

theorem coarsen16Z_eq {W d M : ℕ} (hW : 2 ≤ W) (hM : M ≤ 2 ^ d) (hM28 : 8 * M < 2 ^ 28)
    {f : ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B) (hSB : 16 * B < (2 ^ (W - 1) : ℤ))
    (hf : ∀ j < 16 * M, |f j| ≤ B) :
    coarsen16Z W d M (encZ W (16 * M) f) = encZ W M (fun i => ∑ k ∈ range 16, f (16 * i + k)) :=
  coarsenPow2Z_eq (r := 4) (by decide) hW hM (by simpa using hM28) hB (by simpa using hSB) hf

theorem coarsen64Z_eq {W d M : ℕ} (hW : 2 ≤ W) (hM : M ≤ 2 ^ d) (hM28 : 32 * M < 2 ^ 28)
    {f : ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B) (hSB : 64 * B < (2 ^ (W - 1) : ℤ))
    (hf : ∀ j < 64 * M, |f j| ≤ B) :
    coarsen64Z W d M (encZ W (64 * M) f) = encZ W M (fun i => ∑ k ∈ range 64, f (64 * i + k)) :=
  coarsenPow2Z_eq (r := 6) (by decide) hW hM (by simpa using hM28) hB (by simpa using hSB) hf

def coarsenPow2N (r W d M x : ℕ) : ℕ :=
  let s := 1 <<< r
  compactV2 d (s * W) W (foldSumN r W (s * M) x)

theorem coarsenPow2N_eq {r W d M : ℕ} (hr : 1 ≤ r) (hW : 0 < W) (hM : M ≤ 2 ^ d)
    (hM28 : 2 ^ (r - 1) * M < 2 ^ 28)
    {f : ℕ → ℕ} {B : ℕ} (hSB : 2 ^ r * B < 2 ^ W) (hf : ∀ j < 2 ^ r * M, f j ≤ B) :
    coarsenPow2N r W d M (packed W (2 ^ r * M) f) =
      packed W M (fun i => ∑ k ∈ range (2 ^ r), f (2 ^ r * i + k)) := by
  have hfit_in : Fits W (2 ^ r * M) f := fun j hj => by
    have hs1 : 1 ≤ 2 ^ r := Nat.two_pow_pos r
    exact (hf j hj).trans_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left B hs1) hSB)
  have hsum_fit : Fits W M (fun i => ∑ k ∈ range (2 ^ r), f (2 ^ r * i + k)) := fun i hi => by
    have hs : (∑ k ∈ range (2 ^ r), f (2 ^ r * i + k)) ≤ 2 ^ r * B := by
      calc ∑ k ∈ range (2 ^ r), f (2 ^ r * i + k)
          ≤ ∑ _k ∈ range (2 ^ r), B := Finset.sum_le_sum fun k hk =>
              hf (2 ^ r * i + k) (by have := mem_range.mp hk; nlinarith)
        _ = 2 ^ r * B := by simp
    exact hs.trans_lt hSB
  have hsub : W ≤ 2 ^ r * W := Nat.le_mul_of_pos_left W (Nat.two_pow_pos r)
  have hfold := foldSumN_eq hW hM28 f hfit_in
  unfold coarsenPow2N
  dsimp only
  rw [Nat.one_shiftLeft, hfold]
  exact compactV2_n (by nlinarith) hsub hM _ hsum_fit

def coarsen4N (W d M x : ℕ) : ℕ := coarsenPow2N 2 W d M x
def coarsen16N (W d M x : ℕ) : ℕ := coarsenPow2N 4 W d M x
def coarsen64N (W d M x : ℕ) : ℕ := coarsenPow2N 6 W d M x
def coarsen256N (W d M x : ℕ) : ℕ := coarsenPow2N 8 W d M x

theorem coarsen4N_eq {W d M : ℕ} (hW : 0 < W) (hM : M ≤ 2 ^ d) (hM28 : 2 * M < 2 ^ 28)
    {f : ℕ → ℕ} {B : ℕ} (hSB : 4 * B < 2 ^ W) (hf : ∀ j < 4 * M, f j ≤ B) :
    coarsen4N W d M (packed W (4 * M) f) = packed W M (fun i => ∑ k ∈ range 4, f (4 * i + k)) :=
  coarsenPow2N_eq (r := 2) (by decide) hW hM (by simpa using hM28) hSB hf

theorem coarsen16N_eq {W d M : ℕ} (hW : 0 < W) (hM : M ≤ 2 ^ d) (hM28 : 8 * M < 2 ^ 28)
    {f : ℕ → ℕ} {B : ℕ} (hSB : 16 * B < 2 ^ W) (hf : ∀ j < 16 * M, f j ≤ B) :
    coarsen16N W d M (packed W (16 * M) f) = packed W M (fun i => ∑ k ∈ range 16, f (16 * i + k)) :=
  coarsenPow2N_eq (r := 4) (by decide) hW hM (by simpa using hM28) hSB hf

theorem coarsen64N_eq {W d M : ℕ} (hW : 0 < W) (hM : M ≤ 2 ^ d) (hM28 : 32 * M < 2 ^ 28)
    {f : ℕ → ℕ} {B : ℕ} (hSB : 64 * B < 2 ^ W) (hf : ∀ j < 64 * M, f j ≤ B) :
    coarsen64N W d M (packed W (64 * M) f) = packed W M (fun i => ∑ k ∈ range 64, f (64 * i + k)) :=
  coarsenPow2N_eq (r := 6) (by decide) hW hM (by simpa using hM28) hSB hf

theorem coarsen256N_eq {W d M : ℕ} (hW : 0 < W) (hM : M ≤ 2 ^ d) (hM28 : 128 * M < 2 ^ 28)
    {f : ℕ → ℕ} {B : ℕ} (hSB : 256 * B < 2 ^ W) (hf : ∀ j < 256 * M, f j ≤ B) :
    coarsen256N W d M (packed W (256 * M) f) = packed W M (fun i => ∑ k ∈ range 256, f (256 * i + k)) :=
  coarsenPow2N_eq (r := 8) (by decide) hW hM (by simpa using hM28) hSB hf

/-- Repack signed `W = 44` word (`M ≤ 2^d`, `M < 2^28`) into `W = 30` when every lane fits in `[-2^29, 2^29)`. -/
def repackZ44to30 (d M x : ℕ) : ℕ :=
  let shift := onesFast 44 M * ((1 <<< 43) - (1 <<< 29))
  compactV2 d 44 30 (x - shift)

theorem repackZ44to30_eq {d M : ℕ} (hM : M ≤ 2 ^ d) (hM28 : M < 2 ^ 28)
    {f : ℕ → ℤ} (hf : InBounds 30 M f) :
    repackZ44to30 d M (encZ 44 M f) = encZ 30 M f := by
  have hf44 : InBounds 44 M f := fun i hi => by
    obtain ⟨hl, hu⟩ := hf i hi
    have : (2 : ℤ) ^ 29 ≤ 2 ^ 43 := by norm_num
    change -(2 ^ 29 : ℤ) ≤ f i at hl
    change f i < (2 ^ 29 : ℤ) at hu
    change -(2 ^ 43 : ℤ) ≤ f i ∧ f i < (2 ^ 43 : ℤ)
    omega
  have hones : onesFast 44 M * ((1 <<< 43) - (1 <<< 29)) =
      packed 44 M (fun _ => 2 ^ 43 - 2 ^ 29) := by
    rw [onesFast_eq (by decide) hM28, constant_eq _ _ _ (by decide)]
    rfl
  have hle : ∀ i < M, 2 ^ 43 - 2 ^ 29 ≤ (f i + (2 ^ 43 : ℤ)).toNat := fun i hi => by
    obtain ⟨hl, _⟩ := hf i hi
    change -(2 ^ 29 : ℤ) ≤ f i at hl
    zify
    rw [Int.toNat_of_nonneg (by linarith)]
    norm_num at *; omega
  have hsub : encZ 44 M f - packed 44 M (fun _ => 2 ^ 43 - 2 ^ 29) =
      packed 44 M (fun i => (f i + (2 ^ 29 : ℤ)).toNat) := by
    change packed 44 M (fun i => (f i + (2 ^ 43 : ℤ)).toNat) - _ = _
    rw [pack_sub 44 M _ _ hle]
    refine pack_congr 44 M fun i hi => ?_
    obtain ⟨hl, _⟩ := hf i hi
    change -(2 ^ 29 : ℤ) ≤ f i at hl
    zify [hle i hi]
    rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]
    norm_num; ring
  unfold repackZ44to30
  dsimp only
  rw [hones, hsub]
  exact compactV2_n (by decide) (by decide) hM _ (encZ_fits (by decide) hf)

/-- Lift signed `W = 30` word (`M ≤ 2^d`, `M < 2^28`) into `W = 44`. -/
def repackZ30to44 (d M x : ℕ) : ℕ :=
  expandPow2Fast d 30 44 x + onesFast 44 M * ((1 <<< 43) - (1 <<< 29))

theorem repackZ30to44_eq {d M : ℕ} (hM : M ≤ 2 ^ d) (hM28 : M < 2 ^ 28)
    {f : ℕ → ℤ} (hf : InBounds 30 M f) :
    repackZ30to44 d M (encZ 30 M f) = encZ 44 M f := by
  have hexp : expandPow2Fast d 30 44 (encZ 30 M f) = packed 44 M (fun i => (f i + (2 ^ 29 : ℤ)).toNat) :=
    expandPow2Fast_n (by decide) (by decide) hM _ (encZ_fits (by decide) hf)
  have hones : onesFast 44 M * ((1 <<< 43) - (1 <<< 29)) =
      packed 44 M (fun _ => 2 ^ 43 - 2 ^ 29) := by
    rw [onesFast_eq (by decide) hM28, constant_eq _ _ _ (by decide)]; rfl
  unfold repackZ30to44
  rw [hexp, hones, pack_add, encZ]
  refine pack_congr 44 M fun i hi => ?_
  obtain ⟨hl, _⟩ := hf i hi
  change -(2 ^ 29 : ℤ) ≤ f i at hl
  have hle : 2 ^ 29 ≤ (2 ^ 43 : ℕ) := by norm_num
  zify [hle]
  rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by norm_num at *; linarith)]
  norm_num; ring

/-- Lift signed `W = 16` word (`M ≤ 2^d`, `M < 2^28`) into `W = 44`. -/
def repackZ16to44 (d M x : ℕ) : ℕ :=
  expandPow2Fast d 16 44 x + onesFast 44 M * ((1 <<< 43) - (1 <<< 15))

theorem repackZ16to44_eq {d M : ℕ} (hM : M ≤ 2 ^ d) (hM28 : M < 2 ^ 28)
    {f : ℕ → ℤ} (hf : InBounds 16 M f) :
    repackZ16to44 d M (encZ 16 M f) = encZ 44 M f := by
  have hexp : expandPow2Fast d 16 44 (encZ 16 M f) = packed 44 M (fun i => (f i + (2 ^ 15 : ℤ)).toNat) :=
    expandPow2Fast_n (by decide) (by decide) hM _ (encZ_fits (by decide) hf)
  have hones : onesFast 44 M * ((1 <<< 43) - (1 <<< 15)) =
      packed 44 M (fun _ => 2 ^ 43 - 2 ^ 15) := by
    rw [onesFast_eq (by decide) hM28, constant_eq _ _ _ (by decide)]; rfl
  unfold repackZ16to44
  rw [hexp, hones, pack_add, encZ]
  refine pack_congr 44 M fun i hi => ?_
  obtain ⟨hl, _⟩ := hf i hi
  change -(2 ^ 15 : ℤ) ≤ f i at hl
  have hle : 2 ^ 15 ≤ (2 ^ 43 : ℕ) := by norm_num
  zify [hle]
  rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by norm_num at *; linarith)]
  norm_num; ring

/-- Signed truncation of chunk `c` (each chunk `K` signed `W`-bit lanes) keeping `c * K + i < lim`, replacing tail with `bias` (`0`). -/
def truncChunkZ (W K lim c x : ℕ) : ℕ :=
  let lo := c * K
  if lim ≤ lo then biasFast W K
  else if lo + K ≤ lim then x
  else
    let r := lim - lo
    let sh := W * r
    (x - ((x >>> sh) <<< sh)) + (biasFast W (K - r) <<< sh)

theorem truncChunkZ_eq {W K lim c : ℕ} (hW : 2 ≤ W) (hK28 : K < 2 ^ 28)
    {f : ℕ → ℤ} (hf : InBounds W K f) :
    truncChunkZ W K lim c (encZ W K f) =
      encZ W K (fun i => if c * K + i < lim then f i else 0) := by
  unfold truncChunkZ
  dsimp only
  have h0_eq : bias W K = encZ W K (fun _ => 0) := by
    rw [encZ, bias_eq W K (by omega)]
    exact pack_congr W K fun _ _ => by
      simp only [zero_add]
      rw [show (2 ^ (W - 1) : ℤ) = ((2 ^ (W - 1) : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  by_cases h1 : lim ≤ c * K
  · rw [if_pos h1, biasFast_eq (by omega) hK28, h0_eq]
    rw [encZ, encZ]
    refine pack_congr W K fun i _ => ?_
    have hnot : ¬ c * K + i < lim := by omega
    simp only [hnot, ↓reduceIte]
  · rw [if_neg h1]
    by_cases h2 : c * K + K ≤ lim
    · rw [if_pos h2, encZ, encZ]
      refine pack_congr W K fun i hi => ?_
      rw [if_pos (by omega)]
    · rw [if_neg h2]
      let r := lim - c * K
      have hr_lt : r < K := by omega
      have hK : K = r + (K - r) := by omega
      let g : ℕ → ℕ := fun i => (f i + (2 ^ (W - 1) : ℤ)).toNat
      have g_fit : Fits W K g := encZ_fits hW hf
      have hsp := Ap2PowWords.split (2 ^ W) r (K - r) g
      have hlow : word (2 ^ W) r g < 2 ^ (W * r) :=
        packed_lt W r g (fun i hi => g_fit i (by omega))
      have hsh : (packed W K g) >>> (W * r) = packed W (K - r) (fun j => g (r + j)) := by
        rw [Nat.shiftRight_eq_div_pow]
        change word (2 ^ W) K g / 2 ^ (W * r) = _
        conv_lhs => arg 1; arg 2; rw [hK]
        rw [hsp, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos W)),
          Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlow), Nat.zero_add]
      have hlo : packed W K g - ((packed W K g >>> (W * r)) <<< (W * r)) = packed W r g := by
        rw [hsh, Nat.shiftLeft_eq]
        change word (2 ^ W) K g - word (2 ^ W) (K - r) (fun j => g (r + j)) * 2 ^ (W * r) = _
        conv_lhs => arg 1; arg 2; rw [hK]
        rw [hsp, pow_mul, Nat.mul_comm ((2 ^ W) ^ r), Nat.add_sub_cancel]
      have hbias : biasFast W (K - r) = packed W (K - r) (fun _ => 2 ^ (W - 1)) := by
        rw [biasFast_eq (by omega) (by omega), bias_eq W (K - r) (by omega)]
      have hsp2 := Ap2PowWords.split (2 ^ W) r (K - r) (fun i => if i < r then g i else 2 ^ (W - 1))
      have hleft : word (2 ^ W) r (fun i => if i < r then g i else 2 ^ (W - 1)) = packed W r g :=
        pack_congr W r fun i hi => by simp [hi]
      have hright : word (2 ^ W) (K - r) (fun j => if r + j < r then g (r + j) else 2 ^ (W - 1)) =
          packed W (K - r) (fun _ => 2 ^ (W - 1)) :=
        pack_congr W (K - r) fun j _ => by simp
      change (encZ W K f - ((encZ W K f >>> (W * r)) <<< (W * r))) + (biasFast W (K - r) <<< (W * r)) = _
      rw [show encZ W K f = packed W K g from rfl, hlo, hbias, Nat.shiftLeft_eq, pow_mul,
        Nat.mul_comm _ ((2 ^ W) ^ r), ← hleft, ← hright, ← hsp2]
      rw [← hK, encZ]
      refine pack_congr W K fun i _ => ?_
      dsimp [g]
      by_cases hir : i < r
      · have hil : c * K + i < lim := by dsimp [r] at hir; omega
        simp [hir, hil]
      · have hil : ¬ c * K + i < lim := by dsimp [r] at hir; omega
        simp only [hir, hil, ↓reduceIte, zero_add]
        exact (Int.toNat_natCast (2 ^ (W - 1))).symm

def truncChunksZ (W K lim : ℕ) (cs : List ℕ) : List ℕ :=
  (cs.zip (List.range cs.length)).filterMap (fun ⟨x, c⟩ =>
    if c * K < lim then some (truncChunkZ W K lim c x) else none)

private def c1ExpandDeg (b : ℕ) : ℕ :=
  if b = 132 then 8
  else if b = 80 then 7
  else if b = 52 ∨ b = 40 then 6
  else if b = 20 then 5
  else 4

private theorem c1ChunkTiles_le_pow_deg {k c : ℕ} (hk : k ≤ 4) (hc : c < Ap2PowHistBank.c1NumChunks k) :
    Ap2PowHistBank.c1ChunkTiles k c ≤ 2 ^ c1ExpandDeg (Ap2PowHistBank.c1ChunkTiles k c) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Ap2PowHistBank.c1ChunkTiles, Ap2PowHistBank.c1NumChunks, Ap2PowHistBank.c1ChunkBlks, c1ExpandDeg]
    split_ifs <;> omega

def expandC1 (k c w1 x : ℕ) : ℕ :=
  let b := Ap2PowHistBank.c1ChunkTiles k c
  expandPow2 (c1ExpandDeg b + (19 - k)) 8 w1 x

theorem expandC1_eq {k c w1 : ℕ} (hk : k ≤ 4) (hc : c < Ap2PowHistBank.c1NumChunks k)
    (hw1 : 8 ≤ w1) (f : ℕ → ℕ)
    (fit : Fits 8 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) :
    expandC1 k c w1 (packed 8 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) =
      packed w1 (Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k))
        (fun i => if i < Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) then f i else 0) := by
  have hwpos : 0 < w1 := by omega
  have hle : Ap2PowHistBank.c1ChunkTiles k c ≤ Ap2PowHistBank.c1ChunkBlks k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Ap2PowHistBank.c1ChunkTiles, Ap2PowHistBank.c1NumChunks, Ap2PowHistBank.c1ChunkBlks]
      split_ifs <;> omega
  have hlen_le : Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) ≤
      Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k) := Nat.mul_le_mul_right _ hle
  have hdeg : Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) ≤
      2 ^ (c1ExpandDeg (Ap2PowHistBank.c1ChunkTiles k c) + (19 - k)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (c1ChunkTiles_le_pow_deg hk hc)
  rw [padded w1 _ _ f hlen_le]
  exact expandPow2_n hwpos hw1 hdeg f fit

def expandC1From16 (k c w1 x : ℕ) : ℕ :=
  let b := Ap2PowHistBank.c1ChunkTiles k c
  expandPow2 (c1ExpandDeg b + (19 - k)) 16 w1 x

theorem expandC1From16_eq {k c w1 : ℕ} (hk : k ≤ 4) (hc : c < Ap2PowHistBank.c1NumChunks k)
    (hw1 : 16 ≤ w1) (f : ℕ → ℕ)
    (fit : Fits 16 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) :
    expandC1From16 k c w1 (packed 16 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) =
      packed w1 (Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k))
        (fun i => if i < Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) then f i else 0) := by
  have hwpos : 0 < w1 := by omega
  have hle : Ap2PowHistBank.c1ChunkTiles k c ≤ Ap2PowHistBank.c1ChunkBlks k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Ap2PowHistBank.c1ChunkTiles, Ap2PowHistBank.c1NumChunks, Ap2PowHistBank.c1ChunkBlks]
      split_ifs <;> omega
  have hlen_le : Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) ≤
      Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k) := Nat.mul_le_mul_right _ hle
  have hdeg : Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) ≤
      2 ^ (c1ExpandDeg (Ap2PowHistBank.c1ChunkTiles k c) + (19 - k)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (c1ChunkTiles_le_pow_deg hk hc)
  rw [padded w1 _ _ f hlen_le]
  exact expandPow2_n hwpos hw1 hdeg f fit

def pad8to44Z (k c x : ℕ) : ℕ :=
  expandC1 k c 44 x + biasFast 44 (Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k))

theorem pad8to44Z_eq {k c : ℕ} (hk : k ≤ 4) (hc : c < Ap2PowHistBank.c1NumChunks k)
    (f : ℕ → ℕ) (fit : Fits 8 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) :
    pad8to44Z k c (packed 8 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) =
      encZ 44 (Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k))
        (fun i => if i < Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) then (f i : ℤ) else 0) := by
  let K := Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k)
  have hK28 : K < 2 ^ 28 := by
    dsimp [K]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  unfold pad8to44Z
  rw [expandC1_eq hk hc (by decide) f fit, biasFast_eq (by decide) hK28, bias_eq 44 K (by decide), pack_add, encZ]
  refine pack_congr 44 K fun i _ => ?_
  by_cases hi : i < Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)
  · simp only [hi, ↓reduceIte]
    have hnat : ((f i + 2 ^ 43 : ℕ) : ℤ) = (f i : ℤ) + (2 ^ 43 : ℤ) := by push_cast; norm_num
    rw [← hnat, Int.toNat_natCast]
  · simp only [hi, ↓reduceIte, zero_add]
    exact (Int.toNat_natCast (2 ^ 43)).symm.trans (by norm_num)

def pad8to16Z (k c x : ℕ) : ℕ :=
  expandC1 k c 16 x + biasFast 16 (Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k))

theorem pad8to16Z_eq {k c : ℕ} (hk : k ≤ 4) (hc : c < Ap2PowHistBank.c1NumChunks k)
    (f : ℕ → ℕ) (fit : Fits 8 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) :
    pad8to16Z k c (packed 8 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) =
      encZ 16 (Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k))
        (fun i => if i < Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) then (f i : ℤ) else 0) := by
  let K := Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k)
  have hK28 : K < 2 ^ 28 := by
    dsimp [K]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  unfold pad8to16Z
  rw [expandC1_eq hk hc (by decide) f fit, biasFast_eq (by decide) hK28, bias_eq 16 K (by decide), pack_add, encZ]
  refine pack_congr 16 K fun i _ => ?_
  by_cases hi : i < Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)
  · simp only [hi, ↓reduceIte]
    have hnat : ((f i + 2 ^ 15 : ℕ) : ℤ) = (f i : ℤ) + (2 ^ 15 : ℤ) := by push_cast; norm_num
    rw [← hnat, Int.toNat_natCast]
  · simp only [hi, ↓reduceIte, zero_add]
    exact (Int.toNat_natCast (2 ^ 15)).symm.trans (by norm_num)

def expandC1Width (k c w0 w1 x : ℕ) : ℕ :=
  let b := Ap2PowHistBank.c1ChunkTiles k c
  let s := 19 - k
  if b = 132 then expandTwoFast (7 + s) (2 + s) w0 w1 x
  else if b = 80 then expandTwoFast (6 + s) (4 + s) w0 w1 x
  else if b = 40 then expandTwoFast (5 + s) (3 + s) w0 w1 x
  else if b = 20 then expandTwoFast (4 + s) (2 + s) w0 w1 x
  else if b = 12 then expandTwoFast (3 + s) (2 + s) w0 w1 x
  else expandPow2Fast (6 + s) w0 w1 x

private theorem expandC1Width_eq {k c w0 w1 : ℕ} (hk : k ≤ 4) (hc : c < Ap2PowHistBank.c1NumChunks k)
    (hw0 : w0 ≤ w1) (hw1 : 0 < w1) (f : ℕ → ℕ)
    (fit : Fits w0 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) :
    expandC1Width k c w0 w1 (packed w0 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) =
      packed w1 (Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k))
        (fun i => if i < Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) then f i else 0) := by
  have hle : Ap2PowHistBank.c1ChunkTiles k c ≤ Ap2PowHistBank.c1ChunkBlks k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Ap2PowHistBank.c1ChunkTiles, Ap2PowHistBank.c1NumChunks, Ap2PowHistBank.c1ChunkBlks]
      split_ifs <;> omega
  have hlen_le : Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) ≤
      Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k) := Nat.mul_le_mul_right _ hle
  rw [padded w1 _ _ f hlen_le]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · by_cases hc1 : c + 1 < Ap2PowHistBank.c1NumChunks 0
    · have hb : Ap2PowHistBank.c1ChunkTiles 0 c = 20 := by
        simp [Ap2PowHistBank.c1ChunkTiles, Ap2PowHistBank.c1ChunkBlks, hc1]
      have hsp : 20 * 2 ^ (19 - 0) = 2 ^ (4 + (19 - 0)) + 2 ^ (2 + (19 - 0)) := by decide
      unfold expandC1Width; dsimp only; rw [hb] at fit ⊢
      simp only [show ¬ ((20 : ℕ) = 132) by decide, show ¬ ((20 : ℕ) = 80) by decide,
        show ¬ ((20 : ℕ) = 40) by decide, ite_false, ite_true]
      rw [hsp]; exact expandTwoFast_eq _ _ w0 w1 hw1 hw0 f (hsp ▸ fit)
    · have hceq : c = 6 := by have : Ap2PowHistBank.c1NumChunks 0 = 7 := rfl; omega
      subst hceq
      have hb : Ap2PowHistBank.c1ChunkTiles 0 6 = 12 := by decide
      have hsp : 12 * 2 ^ (19 - 0) = 2 ^ (3 + (19 - 0)) + 2 ^ (2 + (19 - 0)) := by decide
      unfold expandC1Width; dsimp only; rw [hb] at fit ⊢
      simp only [show ¬ ((12 : ℕ) = 132) by decide, show ¬ ((12 : ℕ) = 80) by decide,
        show ¬ ((12 : ℕ) = 40) by decide, show ¬ ((12 : ℕ) = 20) by decide, ite_false, ite_true]
      rw [hsp]; exact expandTwoFast_eq _ _ w0 w1 hw1 hw0 f (hsp ▸ fit)
  · by_cases hc1 : c + 1 < Ap2PowHistBank.c1NumChunks 1
    · have hb : Ap2PowHistBank.c1ChunkTiles 1 c = 40 := by
        simp [Ap2PowHistBank.c1ChunkTiles, Ap2PowHistBank.c1ChunkBlks, hc1]
      have hsp : 40 * 2 ^ (19 - 1) = 2 ^ (5 + (19 - 1)) + 2 ^ (3 + (19 - 1)) := by decide
      unfold expandC1Width; dsimp only; rw [hb] at fit ⊢
      simp only [show ¬ ((40 : ℕ) = 132) by decide, show ¬ ((40 : ℕ) = 80) by decide, ite_false, ite_true]
      rw [hsp]; exact expandTwoFast_eq _ _ w0 w1 hw1 hw0 f (hsp ▸ fit)
    · have hceq : c = 3 := by have : Ap2PowHistBank.c1NumChunks 1 = 4 := rfl; omega
      subst hceq
      have hb : Ap2PowHistBank.c1ChunkTiles 1 3 = 12 := by decide
      have hsp : 12 * 2 ^ (19 - 1) = 2 ^ (3 + (19 - 1)) + 2 ^ (2 + (19 - 1)) := by decide
      unfold expandC1Width; dsimp only; rw [hb] at fit ⊢
      simp only [show ¬ ((12 : ℕ) = 132) by decide, show ¬ ((12 : ℕ) = 80) by decide,
        show ¬ ((12 : ℕ) = 40) by decide, show ¬ ((12 : ℕ) = 20) by decide, ite_false, ite_true]
      rw [hsp]; exact expandTwoFast_eq _ _ w0 w1 hw1 hw0 f (hsp ▸ fit)
  · by_cases hc1 : c + 1 < Ap2PowHistBank.c1NumChunks 2
    · have hb : Ap2PowHistBank.c1ChunkTiles 2 c = 80 := by
        simp [Ap2PowHistBank.c1ChunkTiles, Ap2PowHistBank.c1ChunkBlks, hc1]
      have hsp : 80 * 2 ^ (19 - 2) = 2 ^ (6 + (19 - 2)) + 2 ^ (4 + (19 - 2)) := by decide
      unfold expandC1Width; dsimp only; rw [hb] at fit ⊢
      simp only [show ¬ ((80 : ℕ) = 132) by decide, ite_false, ite_true]
      rw [hsp]; exact expandTwoFast_eq _ _ w0 w1 hw1 hw0 f (hsp ▸ fit)
    · have hceq : c = 1 := by have : Ap2PowHistBank.c1NumChunks 2 = 2 := rfl; omega
      subst hceq
      have hb : Ap2PowHistBank.c1ChunkTiles 2 1 = 52 := by decide
      have hle2 : Ap2PowHistBank.c1ChunkTiles 2 1 * 2 ^ (19 - 2) ≤ 2 ^ (6 + (19 - 2)) := by decide
      unfold expandC1Width; dsimp only; rw [hb]
      simp only [show ¬ ((52 : ℕ) = 132) by decide, show ¬ ((52 : ℕ) = 80) by decide,
        show ¬ ((52 : ℕ) = 40) by decide, show ¬ ((52 : ℕ) = 20) by decide,
        show ¬ ((52 : ℕ) = 12) by decide, ite_false]
      exact expandPow2Fast_n hw1 hw0 hle2 f fit
  · have hceq : c = 0 := by have : Ap2PowHistBank.c1NumChunks 3 = 1 := rfl; omega
    subst hceq
    have hb : Ap2PowHistBank.c1ChunkTiles 3 0 = 132 := by decide
    have hsp : 132 * 2 ^ (19 - 3) = 2 ^ (7 + (19 - 3)) + 2 ^ (2 + (19 - 3)) := by decide
    unfold expandC1Width; dsimp only; rw [hb] at fit ⊢; rw [if_pos rfl, hsp]
    exact expandTwoFast_eq _ _ w0 w1 hw1 hw0 f (hsp ▸ fit)
  · have hceq : c = 0 := by have : Ap2PowHistBank.c1NumChunks 4 = 1 := rfl; omega
    subst hceq
    have hb : Ap2PowHistBank.c1ChunkTiles 4 0 = 132 := by decide
    have hsp : 132 * 2 ^ (19 - 4) = 2 ^ (7 + (19 - 4)) + 2 ^ (2 + (19 - 4)) := by decide
    unfold expandC1Width; dsimp only; rw [hb] at fit ⊢; rw [if_pos rfl, hsp]
    exact expandTwoFast_eq _ _ w0 w1 hw1 hw0 f (hsp ▸ fit)

def expandC1Fast (k c w1 x : ℕ) : ℕ := expandC1Width k c 8 w1 x

theorem expandC1Fast_eq {k c w1 : ℕ} (hk : k ≤ 4) (hc : c < Ap2PowHistBank.c1NumChunks k)
    (hw1 : 8 ≤ w1) (f : ℕ → ℕ)
    (fit : Fits 8 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) :
    expandC1Fast k c w1 (packed 8 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) =
      packed w1 (Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k))
        (fun i => if i < Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) then f i else 0) :=
  expandC1Width_eq hk hc hw1 (by omega) f fit

def expandC1From16Fast (k c w1 x : ℕ) : ℕ := expandC1Width k c 16 w1 x

theorem expandC1From16Fast_eq {k c w1 : ℕ} (hk : k ≤ 4) (hc : c < Ap2PowHistBank.c1NumChunks k)
    (hw1 : 16 ≤ w1) (f : ℕ → ℕ)
    (fit : Fits 16 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) :
    expandC1From16Fast k c w1 (packed 16 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) =
      packed w1 (Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k))
        (fun i => if i < Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) then f i else 0) :=
  expandC1Width_eq hk hc hw1 (by omega) f fit

def repackZ8to44Fast (k c x : ℕ) : ℕ :=
  let Kt := Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)
  let K := Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k)
  expandC1Fast k c 44 x + onesFast 44 Kt * ((1 <<< 43) - (1 <<< 7)) +
    (biasFast 44 (K - Kt) <<< (44 * Kt))

theorem repackZ8to44Fast_eq {k c : ℕ} (hk : k ≤ 4) (hc : c < Ap2PowHistBank.c1NumChunks k)
    {f : ℕ → ℤ} (hf : InBounds 8 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) :
    repackZ8to44Fast k c (encZ 8 (Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)) f) =
      encZ 44 (Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k))
        (fun i => if i < Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k) then f i else 0) := by
  let Kt := Ap2PowHistBank.c1ChunkTiles k c * 2 ^ (19 - k)
  let K := Ap2PowHistBank.c1ChunkBlks k * 2 ^ (19 - k)
  have hle : Kt ≤ K := by
    dsimp [Kt, K]
    exact Nat.mul_le_mul_right _ (by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Ap2PowHistBank.c1ChunkTiles, Ap2PowHistBank.c1NumChunks, Ap2PowHistBank.c1ChunkBlks]
        split_ifs <;> omega)
  have hK28 : K < 2 ^ 28 := by
    dsimp [K]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hKt28 : Kt < 2 ^ 28 := lt_of_le_of_lt hle hK28
  let g : ℕ → ℕ := fun i => (f i + (2 ^ 7 : ℤ)).toNat
  have g_fit : Fits 8 Kt g := encZ_fits (by decide) hf
  have hexp : expandC1Fast k c 44 (encZ 8 Kt f) = packed 44 Kt g := by
    rw [show encZ 8 Kt f = packed 8 Kt g from rfl, expandC1Fast_eq hk hc (by decide) g g_fit,
      ← padded 44 Kt K g hle]
  have hones : onesFast 44 Kt * ((1 <<< 43) - (1 <<< 7)) =
      packed 44 Kt (fun _ => 2 ^ 43 - 2 ^ 7) := by
    rw [onesFast_eq (by decide) hKt28, constant_eq 44 Kt _ (by decide)]; rfl
  have hpre : expandC1Fast k c 44 (encZ 8 Kt f) + onesFast 44 Kt * ((1 <<< 43) - (1 <<< 7)) =
      packed 44 Kt (fun i => (f i + (2 ^ 43 : ℤ)).toNat) := by
    rw [hexp, hones, pack_add]
    refine pack_congr 44 Kt fun i hi => ?_
    obtain ⟨hl, _⟩ := hf i hi
    change -(2 ^ 7 : ℤ) ≤ f i at hl
    have hle7 : 2 ^ 7 ≤ (2 ^ 43 : ℕ) := by norm_num
    zify [hle7]
    dsimp [g]
    rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by norm_num at *; linarith)]
    norm_num; ring
  have hbias : biasFast 44 (K - Kt) = packed 44 (K - Kt) (fun _ => 2 ^ 43) := by
    rw [biasFast_eq (by decide) (by omega), bias_eq 44 (K - Kt) (by decide)]
  unfold repackZ8to44Fast
  dsimp only
  change expandC1Fast k c 44 (encZ 8 Kt f) + onesFast 44 Kt * ((1 <<< 43) - (1 <<< 7)) +
      (biasFast 44 (K - Kt) <<< (44 * Kt)) = _
  rw [hpre, hbias, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ 44) ^ Kt)]
  have hsp := Ap2PowWords.split (2 ^ 44) Kt (K - Kt)
    (fun i => ((if i < Kt then f i else 0) + (2 ^ 43 : ℤ)).toNat)
  have hleft : word (2 ^ 44) Kt (fun i => ((if i < Kt then f i else 0) + (2 ^ 43 : ℤ)).toNat) =
      packed 44 Kt (fun i => (f i + (2 ^ 43 : ℤ)).toNat) :=
    pack_congr 44 Kt fun i hi => by simp [hi]
  have hright : word (2 ^ 44) (K - Kt) (fun j => ((if Kt + j < Kt then f (Kt + j) else 0) + (2 ^ 43 : ℤ)).toNat) =
      packed 44 (K - Kt) (fun _ => 2 ^ 43) :=
    pack_congr 44 (K - Kt) fun j _ => by
      simp only [show ¬ Kt + j < Kt by omega, ↓reduceIte, zero_add]
      exact (Int.toNat_natCast (2 ^ 43)).symm.trans (by norm_num)
  rw [← hleft, ← hright, ← hsp, show Kt + (K - Kt) = K by omega, encZ]

def coarsenTruncChunkZ (r W Kout M x : ℕ) : ℕ :=
  let s := 1 <<< r
  if M = 0 then biasFast W Kout
  else if Kout ≤ M then coarsenPow2Z r W (Nat.log2 Kout + 1) Kout x
  else
    let sh := W * s * M
    let xPre := x - ((x >>> sh) <<< sh)
    let c := coarsenPow2Z r W (Nat.log2 M + 1) M xPre
    c + (biasFast W (Kout - M) <<< (W * M))

theorem coarsenTruncChunkZ_eq {r W Kout M : ℕ} (hr : 1 ≤ r) (hW : 2 ≤ W) (hMK : M ≤ Kout)
    (hK28 : 2 ^ (r - 1) * Kout < 2 ^ 28)
    {f : ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B) (hSB : ((2 ^ r : ℕ) : ℤ) * B < (2 ^ (W - 1) : ℤ))
    (hf : ∀ j < 2 ^ r * Kout, |f j| ≤ B) :
    coarsenTruncChunkZ r W Kout M (encZ W (2 ^ r * Kout) f) =
      encZ W Kout (fun i => if i < M then ∑ k ∈ range (2 ^ r), f (2 ^ r * i + k) else 0) := by
  let s := 2 ^ r
  have hs_pos : 0 < s := Nat.two_pow_pos r
  have hKout28 : Kout < 2 ^ 28 := lt_of_le_of_lt (Nat.le_mul_of_pos_left Kout (Nat.two_pow_pos (r - 1))) hK28
  unfold coarsenTruncChunkZ
  dsimp only
  rw [Nat.one_shiftLeft]
  by_cases hM0 : M = 0
  · subst hM0
    rw [if_pos rfl, biasFast_eq (by omega) hKout28, bias_eq W Kout (by omega), encZ]
    refine pack_congr W Kout fun i _ => ?_
    simp only [Nat.not_lt_zero, ↓reduceIte, zero_add]
    exact (Int.toNat_natCast (2 ^ (W - 1))).symm.trans (by push_cast; rfl)
  · rw [if_neg hM0]
    by_cases hKM : Kout ≤ M
    · rw [if_pos hKM, coarsenPow2Z_eq hr hW Nat.lt_log2_self.le hK28 hB hSB hf, encZ, encZ]
      refine pack_congr W Kout fun i hi => by rw [if_pos (by omega)]
    · rw [if_neg hKM]
      have hM28 : 2 ^ (r - 1) * M < 2 ^ 28 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hMK) hK28
      have hf_in : InBounds W (s * Kout) f := fun j hj => by
        have := abs_le.mp (hf j hj)
        have hs1 : (1 : ℤ) ≤ (s : ℤ) := Int.ofNat_le.mpr hs_pos
        constructor <;> nlinarith
      let g : ℕ → ℕ := fun i => (f i + (2 ^ (W - 1) : ℤ)).toNat
      have g_fit : Fits W (s * Kout) g := encZ_fits hW hf_in
      have hsK : s * Kout = s * M + s * (Kout - M) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hMK]
      have hsp := Ap2PowWords.split (2 ^ W) (s * M) (s * (Kout - M)) g
      have hpow : 2 ^ (W * s * M) = (2 ^ W) ^ (s * M) := by rw [Nat.mul_assoc, pow_mul]
      have hlow : word (2 ^ W) (s * M) g < (2 ^ W) ^ (s * M) := by
        rw [← hpow, Nat.mul_assoc]
        exact packed_lt W (s * M) g fun i hi => g_fit i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hMK))
      have hsh : (encZ W (s * Kout) f) >>> (W * s * M) =
          packed W (s * (Kout - M)) (fun j => g (s * M + j)) := by
        rw [Nat.shiftRight_eq_div_pow]
        change word (2 ^ W) (s * Kout) g / 2 ^ (W * s * M) = _
        conv_lhs => arg 1; arg 2; rw [hsK]
        rw [hsp, hpow,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos W)),
          Nat.div_eq_of_lt hlow, Nat.zero_add]
      have hxPre : encZ W (s * Kout) f - ((encZ W (s * Kout) f >>> (W * s * M)) <<< (W * s * M)) =
          encZ W (s * M) f := by
        rw [hsh, Nat.shiftLeft_eq]
        change word (2 ^ W) (s * Kout) g - word (2 ^ W) (s * (Kout - M)) (fun j => g (s * M + j)) * 2 ^ (W * s * M) = encZ W (s * M) f
        conv_lhs => arg 1; arg 2; rw [hsK]
        rw [hsp, hpow, Nat.mul_comm ((2 ^ W) ^ (s * M)), Nat.add_sub_cancel]
        rfl
      have hcoar : coarsenPow2Z r W (Nat.log2 M + 1) M (encZ W (s * M) f) =
          encZ W M (fun i => ∑ k ∈ range s, f (s * i + k)) :=
        coarsenPow2Z_eq hr hW Nat.lt_log2_self.le hM28 hB hSB
          fun j hj => hf j (Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left _ hMK))
      have hbias : biasFast W (Kout - M) = packed W (Kout - M) (fun _ => 2 ^ (W - 1)) := by
        rw [biasFast_eq (by omega) (by omega), bias_eq W (Kout - M) (by omega)]
      rw [hxPre, hcoar, hbias, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ W) ^ M)]
      let hsum : ℕ → ℤ := fun i => ∑ k ∈ range s, f (s * i + k)
      have hsp2 := Ap2PowWords.split (2 ^ W) M (Kout - M)
        (fun i => ((if i < M then hsum i else 0) + (2 ^ (W - 1) : ℤ)).toNat)
      have hleft : word (2 ^ W) M (fun i => ((if i < M then hsum i else 0) + (2 ^ (W - 1) : ℤ)).toNat) =
          encZ W M hsum := pack_congr W M fun i hi => by simp [hi]
      have hright : word (2 ^ W) (Kout - M) (fun j => ((if M + j < M then hsum (M + j) else 0) + (2 ^ (W - 1) : ℤ)).toNat) =
          packed W (Kout - M) (fun _ => 2 ^ (W - 1)) :=
        pack_congr W (Kout - M) fun j _ => by
          simp only [show ¬ M + j < M by omega, ↓reduceIte, zero_add]
          exact (Int.toNat_natCast (2 ^ (W - 1))).symm.trans (by push_cast; rfl)
      rw [← hleft, ← hright, ← hsp2, show M + (Kout - M) = Kout by omega, encZ]

def buildFoldMasks : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | r + 1, w, m =>
    let half := m / 2
    let o := onesFast (2 * w) half
    (w, (o <<< w) - o) :: buildFoldMasks r (2 * w) half

def applyFoldMasks : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | step :: rest, x => applyFoldMasks rest ((x &&& step.2) + ((x >>> step.1) &&& step.2))

theorem applyFoldMasks_buildFoldMasks (r w m x : ℕ) :
    applyFoldMasks (buildFoldMasks r w m) x = foldSumN r w m x := by
  induction r generalizing w m x with
  | zero => rfl
  | succ r ih =>
    rw [buildFoldMasks, applyFoldMasks, foldSumN]
    exact ih (2 * w) (m / 2) _

def buildCompactSteps : ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | _, _, [] => []
  | w, h, rep :: reps => ((rep <<< h) - rep, w - h) :: buildCompactSteps (2 * w) (2 * h) reps

def applyCompactSteps : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | step :: rest, x =>
    let lo := x &&& step.1
    applyCompactSteps rest (lo + ((x - lo) >>> step.2))

theorem applyCompactSteps_buildCompactSteps (w h : ℕ) (reps : List ℕ) (x : ℕ) :
    applyCompactSteps (buildCompactSteps w h reps) x = compactAux w h reps x := by
  induction reps generalizing w h x with
  | nil => rfl
  | cons rep reps ih =>
    rw [buildCompactSteps, applyCompactSteps, compactAux]
    exact ih (2 * w) (2 * h) _

structure CoarsenPlan where
  zeroMode : Bool
  fullMode : Bool
  useTree : Bool
  dComp : ℕ
  wComp : ℕ
  hComp : ℕ
  sh : ℕ
  foldMasks : List (ℕ × ℕ)
  adj : ℕ
  compSteps : List (ℕ × ℕ)
  biasTail : ℕ

def mkCoarsenPlan (r W Kout M : ℕ) : CoarsenPlan :=
  let s := 1 <<< r
  if M = 0 then ⟨true, false, false, 0, 0, 0, 0, [], 0, [], biasFast W Kout⟩
  else if Kout ≤ M then
    let d := Nat.log2 Kout + 1
    let useTree := match Ap2PowDilate.compactLeafSpec (s * W) W with
      | some (dL, _) => decide (dL < d)
      | none => false
    let compSteps := if useTree then [] else buildCompactSteps (s * W) W (buildReps d ((s * W) <<< d) 1 [])
    ⟨false, true, useTree, d, s * W, W, 0, buildFoldMasks r W (s * Kout),
     onesFast (s * W) Kout * ((s - 1) * (1 <<< (W - 1))),
     compSteps, 0⟩
  else
    let d := Nat.log2 M + 1
    let useTree := match Ap2PowDilate.compactLeafSpec (s * W) W with
      | some (dL, _) => decide (dL < d)
      | none => false
    let compSteps := if useTree then [] else buildCompactSteps (s * W) W (buildReps d ((s * W) <<< d) 1 [])
    ⟨false, false, useTree, d, s * W, W, W * s * M, buildFoldMasks r W (s * M),
     onesFast (s * W) M * ((s - 1) * (1 <<< (W - 1))),
     compSteps, biasFast W (Kout - M) <<< (W * M)⟩

def runPlanCompact (p : CoarsenPlan) (y : ℕ) : ℕ :=
  if p.useTree then Ap2PowDilate.compactV2 p.dComp p.wComp p.hComp y
  else applyCompactSteps p.compSteps y

def applyCoarsenPlan (p : CoarsenPlan) (x : ℕ) : ℕ :=
  if p.zeroMode then p.biasTail
  else if p.fullMode then
    runPlanCompact p (applyFoldMasks p.foldMasks x - p.adj)
  else
    let xPre := x - ((x >>> p.sh) <<< p.sh)
    runPlanCompact p (applyFoldMasks p.foldMasks xPre - p.adj) + p.biasTail

private theorem runPlanCompact_eq_compactV2 (d w h y : ℕ) :
    (if (match Ap2PowDilate.compactLeafSpec w h with | some (dL, _) => decide (dL < d) | none => false) = true then
      Ap2PowDilate.compactV2 d w h y
    else
      applyCompactSteps (if (match Ap2PowDilate.compactLeafSpec w h with | some (dL, _) => decide (dL < d) | none => false) = true then [] else buildCompactSteps w h (buildReps d (w <<< d) 1 [])) y) =
    Ap2PowDilate.compactV2 d w h y := by
  by_cases hT : (match Ap2PowDilate.compactLeafSpec w h with | some (dL, _) => decide (dL < d) | none => false) = true
  · simp [hT]
  · simp only [hT, Bool.false_eq_true, ↓reduceIte, applyCompactSteps_buildCompactSteps]
    cases hs : Ap2PowDilate.compactLeafSpec w h with
    | none => simp [Ap2PowDilate.compactV2, Ap2PowDilate.compactV2Direct, hs]
    | some p =>
      rcases p with ⟨dL, steps⟩
      rw [hs] at hT
      have hle : d ≤ dL := by simp at hT; omega
      simp [Ap2PowDilate.compactV2, Ap2PowDilate.compactV2Direct, hs, hle]

theorem applyCoarsenPlan_eq (r W Kout M x : ℕ) :
    applyCoarsenPlan (mkCoarsenPlan r W Kout M) x = coarsenTruncChunkZ r W Kout M x := by
  by_cases hM0 : M = 0
  · simp [mkCoarsenPlan, applyCoarsenPlan, coarsenTruncChunkZ, hM0]
  · by_cases hKM : Kout ≤ M
    · simp only [mkCoarsenPlan, applyCoarsenPlan, runPlanCompact, coarsenTruncChunkZ, coarsenPow2Z,
        hM0, hKM, ↓reduceIte, Bool.false_eq_true, applyFoldMasks_buildFoldMasks]
      exact runPlanCompact_eq_compactV2 (Nat.log2 Kout + 1) ((1 <<< r) * W) W _
    · simp only [mkCoarsenPlan, applyCoarsenPlan, runPlanCompact, coarsenTruncChunkZ, coarsenPow2Z,
        hM0, hKM, ↓reduceIte, Bool.false_eq_true, applyFoldMasks_buildFoldMasks]
      exact congrArg (· + (biasFast W (Kout - M) <<< (W * M)))
        (runPlanCompact_eq_compactV2 (Nat.log2 M + 1) ((1 <<< r) * W) W _)

def truncChunkZTail (W K lim c : ℕ) : ℕ :=
  let lo := c * K
  if lim ≤ lo then biasFast W K
  else if lo + K ≤ lim then 0
  else biasFast W (K - (lim - lo)) <<< (W * (lim - lo))

def truncChunkZWith (W K lim c tail x : ℕ) : ℕ :=
  let lo := c * K
  if lim ≤ lo then tail
  else if lo + K ≤ lim then x
  else
    let sh := W * (lim - lo)
    (x - ((x >>> sh) <<< sh)) + tail

theorem truncChunkZWith_eq (W K lim c x : ℕ) :
    truncChunkZWith W K lim c (truncChunkZTail W K lim c) x = truncChunkZ W K lim c x := by
  unfold truncChunkZWith truncChunkZTail truncChunkZ
  dsimp only
  split_ifs <;> rfl

end Ap2PowSignedOps

namespace Ap2PowCoordTransform
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowIntPoly Ap2PowGroupFFT Ap2PowSignedOps

def coordDim : ℕ → ℕ
  | 0 => 1
  | t + 1 => 2 ^ t

def c2Branch (k σ : ℕ) (f : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ :=
  fun u i => if σ = 0 then f u i + f (2 ^ k + u) i else f u i - f (2 ^ k + u) i

def fwdCyc (t : ℕ) : ℕ → (ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ
  | 0, v => v
  | m + 1, v =>
    if t = m + 1 then fun u i => v u i - v (2 ^ m + u) i
    else fwdCyc t m (fun u i => v u i + v (2 ^ m + u) i)

def fwdBlock (k σ t : ℕ) (f : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ :=
  fwdCyc t k (c2Branch k σ f)

def c2BranchW (bK k σ : ℕ) (xs : List ℕ) : List ℕ :=
  let n := 1 <<< k
  if σ = 0 then listAddZ bK (xs.take n) (xs.drop n)
  else listSubZ bK (xs.take n) (xs.drop n)

def fwdCycW (bK t : ℕ) : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | m + 1, xs =>
    let n := 1 <<< m
    if t = m + 1 then listSubZ bK (xs.take n) (xs.drop n)
    else fwdCycW bK t m (listAddZ bK (xs.take n) (xs.drop n))

def fwdBlockW (W K k σ t : ℕ) (xs : List ℕ) : List ℕ :=
  fwdCycW (biasFast W K) t k (c2BranchW (biasFast W K) k σ xs)

theorem fwdCyc_L1_le {K d t : ℕ} (ht : t ≤ d) {v : ℕ → ℕ → ℤ} {S : ℕ → ℤ}
    (hv : L1Bounded K (2 ^ d) v S) :
    L1Bounded K (coordDim t) (fwdCyc t d v) S := by
  induction d generalizing v with
  | zero =>
    have h0 : t = 0 := by omega
    subst h0
    simpa [fwdCyc, coordDim] using hv
  | succ m ih =>
    rw [pow_succ'] at hv
    unfold fwdCyc
    by_cases htm : t = m + 1
    · rw [if_pos htm, htm, coordDim]
      exact L1_fold_sub hv
    · rw [if_neg htm]
      exact ih (by omega) (L1_fold_add hv)

theorem fwdBlock_L1_le {K k σ t : ℕ} (ht : t ≤ k) {f : ℕ → ℕ → ℤ} {S : ℕ → ℤ}
    (hf : L1Bounded K (2 * 2 ^ k) f S) :
    L1Bounded K (coordDim t) (fwdBlock k σ t f) S := by
  refine fwdCyc_L1_le ht ?_
  unfold c2Branch
  by_cases hs : σ = 0
  · simp only [hs, ↓reduceIte]; exact L1_fold_add hf
  · simp only [hs, ↓reduceIte]; exact L1_fold_sub hf

theorem fwdCycW_eq {W K d t : ℕ} (hW : 2 ≤ W) (hK28 : K < 2 ^ 28) (ht : t ≤ d)
    {xs : List ℕ} {v : ℕ → ℕ → ℤ} {S : ℕ → ℤ}
    (hx : EncList W K (2 ^ d) xs v) (hv : L1Bounded K (2 ^ d) v S)
    (hS : ∀ i < K, S i < (2 ^ (W - 1) : ℤ)) :
    EncList W K (coordDim t) (fwdCycW (biasFast W K) t d xs) (fwdCyc t d v) := by
  rw [biasFast_eq (by omega) hK28]
  induction d generalizing xs v with
  | zero =>
    have h0 : t = 0 := by omega
    subst h0
    simpa [fwdCycW, fwdCyc, coordDim] using hx
  | succ m ih =>
    rw [pow_succ'] at hx hv
    unfold fwdCycW fwdCyc
    dsimp only
    rw [Nat.one_shiftLeft]
    by_cases htm : t = m + 1
    · rw [if_pos htm, if_pos htm, htm, coordDim]
      have hL := L1_fold_sub hv
      exact EncList_sub hW (EncList_take hx) (EncList_drop hx) (InBounds_of_L1 hL hS)
    · rw [if_neg htm, if_neg htm]
      have hL := L1_fold_add hv
      exact ih (by omega) (EncList_add hW (EncList_take hx) (EncList_drop hx) (InBounds_of_L1 hL hS)) hL

theorem fwdBlockW_eq {W K k σ t : ℕ} (hW : 2 ≤ W) (hK28 : K < 2 ^ 28) (ht : t ≤ k)
    {xs : List ℕ} {f : ℕ → ℕ → ℤ} {S : ℕ → ℤ}
    (hx : EncList W K (2 * 2 ^ k) xs f) (hf : L1Bounded K (2 * 2 ^ k) f S)
    (hS : ∀ i < K, S i < (2 ^ (W - 1) : ℤ)) :
    EncList W K (coordDim t) (fwdBlockW W K k σ t xs) (fwdBlock k σ t f) := by
  unfold fwdBlockW fwdBlock
  have hc2 : EncList W K (2 ^ k) (c2BranchW (biasFast W K) k σ xs) (c2Branch k σ f) := by
    rw [biasFast_eq (by omega) hK28]
    unfold c2BranchW c2Branch
    dsimp only
    rw [Nat.one_shiftLeft]
    by_cases hs : σ = 0
    · simp only [hs, ↓reduceIte]
      exact EncList_add hW (EncList_take hx) (EncList_drop hx) (InBounds_of_L1 (L1_fold_add hf) hS)
    · simp only [hs, ↓reduceIte]
      exact EncList_sub hW (EncList_take hx) (EncList_drop hx) (InBounds_of_L1 (L1_fold_sub hf) hS)
  have hL : L1Bounded K (2 ^ k) (c2Branch k σ f) S := by
    unfold c2Branch
    by_cases hs : σ = 0
    · simp only [hs, ↓reduceIte]; exact L1_fold_add hf
    · simp only [hs, ↓reduceIte]; exact L1_fold_sub hf
  exact fwdCycW_eq hW hK28 ht hc2 hL hS

theorem fwdCyc_congr {d t : ℕ} (ht : t ≤ d) {a b : ℕ → ℕ → ℤ}
    (hab : ∀ u < 2 ^ d, ∀ i, a u i = b u i) :
    ∀ u < coordDim t, ∀ i, fwdCyc t d a u i = fwdCyc t d b u i := by
  induction d generalizing a b with
  | zero =>
    have h0 : t = 0 := by omega
    subst h0
    intro u hu i
    simp only [coordDim] at hu
    simp only [fwdCyc]
    exact hab u (by simpa using hu) i
  | succ m ih =>
    unfold fwdCyc
    by_cases htm : t = m + 1
    · subst htm
      simp only [↓reduceIte, coordDim]
      intro u hu i
      rw [hab u (by rw [pow_succ']; omega) i, hab (2 ^ m + u) (by rw [pow_succ']; omega) i]
    · simp only [htm, ↓reduceIte]
      apply ih (by omega)
      intro u hu i
      rw [hab u (by rw [pow_succ']; omega) i, hab (2 ^ m + u) (by rw [pow_succ']; omega) i]

private theorem fwdCyc_succ_ne {t r : ℕ} (htr : t ≠ r + 1) (f : ℕ → ℕ → ℤ) :
    fwdCyc t (r + 1) f = fwdCyc t r (fun v i => f v i + f (2 ^ r + v) i) := by
  rw [fwdCyc, if_neg htr]

private theorem fwdCyc_succ_self (r : ℕ) (f : ℕ → ℕ → ℤ) :
    fwdCyc (r + 1) (r + 1) f = fun v i => f v i - f (2 ^ r + v) i := by
  rw [fwdCyc, if_pos rfl]

private theorem fwdCyc_specCyc_zero (d K : ℕ) (f g : ℕ → ℕ → ℤ) (m : ℕ) :
    ∀ u < 1, fwdCyc 0 d (specCyc d K f g) u m =
      specCyc 0 K (fwdCyc 0 d f) (fwdCyc 0 d g) u m := by
  induction d generalizing f g with
  | zero => intro _ _; rfl
  | succ r ih =>
    let fe : ℕ → ℕ → ℤ := fun v i => f v i + f (2 ^ r + v) i
    let fo : ℕ → ℕ → ℤ := fun v i => f v i - f (2 ^ r + v) i
    let ge : ℕ → ℕ → ℤ := fun v i => g v i + g (2 ^ r + v) i
    let go : ℕ → ℕ → ℤ := fun v i => g v i - g (2 ^ r + v) i
    have hadd_eq : ∀ v < 2 ^ r, ∀ i,
        specCyc (r + 1) K f g v i + specCyc (r + 1) K f g (2 ^ r + v) i = specCyc r K fe ge v i := by
      intro v hv i
      obtain ⟨h1, h2⟩ := specCyc_step r K f g hv i
      change specCyc r K fe ge v i + specNeg r K fo go v i = 2 * specCyc (r + 1) K f g v i at h1
      change specCyc r K fe ge v i - specNeg r K fo go v i = 2 * specCyc (r + 1) K f g (2 ^ r + v) i at h2
      linarith
    have hcongr := fwdCyc_congr (Nat.zero_le r) hadd_eq
    have hss := fwdCyc_succ_ne (by omega : (0 : ℕ) ≠ r + 1) (specCyc (r + 1) K f g)
    have hff := fwdCyc_succ_ne (by omega : (0 : ℕ) ≠ r + 1) f
    have hgg := fwdCyc_succ_ne (by omega : (0 : ℕ) ≠ r + 1) g
    intro u hu
    rw [hss, hcongr u (by simpa [coordDim] using hu) m, ih fe ge u hu, hff, hgg]

private theorem fwdCyc_specCyc_pos (d K t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ d) (f g : ℕ → ℕ → ℤ) (m : ℕ) :
    ∀ u < 2 ^ (t - 1), fwdCyc t d (specCyc d K f g) u m =
      specNeg (t - 1) K (fwdCyc t d f) (fwdCyc t d g) u m := by
  induction d generalizing f g with
  | zero => omega
  | succ r ih =>
    let fe : ℕ → ℕ → ℤ := fun v i => f v i + f (2 ^ r + v) i
    let fo : ℕ → ℕ → ℤ := fun v i => f v i - f (2 ^ r + v) i
    let ge : ℕ → ℕ → ℤ := fun v i => g v i + g (2 ^ r + v) i
    let go : ℕ → ℕ → ℤ := fun v i => g v i - g (2 ^ r + v) i
    have hadd_eq : ∀ v < 2 ^ r, ∀ i,
        specCyc (r + 1) K f g v i + specCyc (r + 1) K f g (2 ^ r + v) i = specCyc r K fe ge v i := by
      intro v hv i
      obtain ⟨h1, h2⟩ := specCyc_step r K f g hv i
      change specCyc r K fe ge v i + specNeg r K fo go v i = 2 * specCyc (r + 1) K f g v i at h1
      change specCyc r K fe ge v i - specNeg r K fo go v i = 2 * specCyc (r + 1) K f g (2 ^ r + v) i at h2
      linarith
    have hsub_eq : ∀ v < 2 ^ r, ∀ i,
        specCyc (r + 1) K f g v i - specCyc (r + 1) K f g (2 ^ r + v) i = specNeg r K fo go v i := by
      intro v hv i
      obtain ⟨h1, h2⟩ := specCyc_step r K f g hv i
      change specCyc r K fe ge v i + specNeg r K fo go v i = 2 * specCyc (r + 1) K f g v i at h1
      change specCyc r K fe ge v i - specNeg r K fo go v i = 2 * specCyc (r + 1) K f g (2 ^ r + v) i at h2
      linarith
    by_cases htr : t = r + 1
    · intro u hu
      subst htr
      have hff := fwdCyc_succ_self r f
      have hgg := fwdCyc_succ_self r g
      have hss := fwdCyc_succ_self r (specCyc (r + 1) K f g)
      rw [hss, Nat.add_sub_cancel, hff, hgg]
      exact hsub_eq u hu m
    · have ht_le : t ≤ r := by omega
      have hcongr := fwdCyc_congr ht_le hadd_eq
      have hff := fwdCyc_succ_ne htr f
      have hgg := fwdCyc_succ_ne htr g
      have hss := fwdCyc_succ_ne htr (specCyc (r + 1) K f g)
      intro u hu
      have hu' : u < coordDim t := by
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        simpa [coordDim] using hu
      rw [hss, hcongr u hu' m, ih ht_le fe ge u hu, hff, hgg]

private theorem fwdCyc_specCyc (d K t : ℕ) (ht : t ≤ d) (f g : ℕ → ℕ → ℤ) (m : ℕ) :
    (t = 0 → ∀ u < 1, fwdCyc 0 d (specCyc d K f g) u m =
      specCyc 0 K (fwdCyc 0 d f) (fwdCyc 0 d g) u m) ∧
    (1 ≤ t → ∀ u < 2 ^ (t - 1), fwdCyc t d (specCyc d K f g) u m =
      specNeg (t - 1) K (fwdCyc t d f) (fwdCyc t d g) u m) :=
  ⟨fun ht0 => ht0 ▸ fwdCyc_specCyc_zero d K f g m, fun ht1 => fwdCyc_specCyc_pos d K t ht1 ht f g m⟩

theorem fwdBlock_ring_hom {k σ t K : ℕ} (ht : t ≤ k) (f g : ℕ → ℕ → ℤ) (m : ℕ) :
    (t = 0 → fwdBlock k σ 0 (specGroup k K f g) 0 m =
      convZ K (fwdBlock k σ 0 f 0) (fwdBlock k σ 0 g 0) m) ∧
    (1 ≤ t → ∀ u < 2 ^ (t - 1), fwdBlock k σ t (specGroup k K f g) u m =
      specNeg (t - 1) K (fwdBlock k σ t f) (fwdBlock k σ t g) u m) := by
  have hc2 : ∀ v < 2 ^ k, ∀ i,
      c2Branch k σ (specGroup k K f g) v i =
        specCyc k K (c2Branch k σ f) (c2Branch k σ g) v i := by
    intro v hv i
    obtain ⟨h1, h2⟩ := specGroup_step k K f g hv i
    unfold c2Branch
    by_cases hs : σ = 0
    · simp only [hs, ↓reduceIte] at *; linarith
    · simp only [hs, ↓reduceIte] at *; linarith
  have hcongr := fwdCyc_congr ht hc2
  obtain ⟨hs0, hs1⟩ := fwdCyc_specCyc k K t ht (c2Branch k σ f) (c2Branch k σ g) m
  constructor
  · intro ht0
    subst ht0
    unfold fwdBlock
    rw [hcongr 0 (by decide) m, hs0 rfl 0 (by decide)]
    simp [specCyc]
  · intro ht1 u hu
    unfold fwdBlock
    have hu' : u < coordDim t := by
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      simpa [coordDim] using hu
    rw [hcongr u hu' m, hs1 ht1 u hu]

def invCyc (g : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, i => g 0 0 i
  | m + 1, j, i =>
    let half := 2 ^ m
    let r := j % half
    let c := invCyc g m r i
    let d := (half : ℤ) * g (m + 1) r i
    if j < half then c + d else c - d

theorem invCyc_eq (d : ℕ) (v : ℕ → ℕ → ℤ) {j : ℕ} (hj : j < 2 ^ d) (i : ℕ) :
    invCyc (fun t => fwdCyc t d v) d j i = (2 ^ d : ℤ) * v j i := by
  induction d generalizing v j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [invCyc, fwdCyc]
  | succ m ih =>
    have hfwd_lo : ∀ t ≤ m, fwdCyc t (m + 1) v =
        fwdCyc t m (fun u i => v u i + v (2 ^ m + u) i) := fun _ ht =>
      fwdCyc_succ_ne (by omega) v
    have hcongr : ∀ s, s ≤ m → ∀ r < 2 ^ s,
        invCyc (fun t => fwdCyc t (m + 1) v) s r i =
          invCyc (fun t => fwdCyc t m (fun u i => v u i + v (2 ^ m + u) i)) s r i := by
      intro s hs
      induction s with
      | zero =>
        intro r _
        simp [invCyc, hfwd_lo 0 (by omega)]
      | succ s' ihs =>
        intro r hr
        unfold invCyc
        dsimp only
        rw [hfwd_lo (s' + 1) hs]
        have hr' : r % 2 ^ s' < 2 ^ s' := Nat.mod_lt _ (Nat.two_pow_pos s')
        rw [ihs (by omega) (r % 2 ^ s') hr']
    have hr_lt : j % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
    have hrec := hcongr m le_rfl (j % 2 ^ m) hr_lt
    rw [ih (fun u i => v u i + v (2 ^ m + u) i) hr_lt] at hrec
    have hdiff : fwdCyc (m + 1) (m + 1) v (j % 2 ^ m) i =
        v (j % 2 ^ m) i - v (2 ^ m + j % 2 ^ m) i := by
      rw [fwdCyc, if_pos rfl]
    unfold invCyc
    dsimp only
    rw [hrec, hdiff, pow_succ']
    by_cases hjm : j < 2 ^ m
    · have hrm : j % 2 ^ m = j := Nat.mod_eq_of_lt hjm
      rw [if_pos hjm, hrm]
      push_cast; ring
    · rw [if_neg hjm]
      rw [pow_succ'] at hj
      have hjd : 2 ^ m + j % 2 ^ m = j := by
        have hdm := Nat.div_add_mod j (2 ^ m)
        have hdiv : j / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hdiv, Nat.mul_one] at hdm
        exact hdm
      rw [hjd]
      push_cast; ring

def invFwd (k : ℕ) (b0 b1 : ℕ → ℕ → ℕ → ℤ) (u i : ℕ) : ℤ :=
  let r := u % 2 ^ k
  let c0 := invCyc b0 k r i
  let c1 := invCyc b1 k r i
  if u < 2 ^ k then c0 + c1 else c0 - c1

theorem invFwd_eq (k : ℕ) (f : ℕ → ℕ → ℤ) {u : ℕ} (hu : u < 2 * 2 ^ k) (i : ℕ) :
    invFwd k (fun t => fwdBlock k 0 t f) (fun t => fwdBlock k 1 t f) u i =
      2 * (2 ^ k : ℤ) * f u i := by
  let r := u % 2 ^ k
  have hr : r < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have h0 := invCyc_eq k (c2Branch k 0 f) hr i
  have h1 := invCyc_eq k (c2Branch k 1 f) hr i
  unfold invFwd
  dsimp only
  change (if u < 2 ^ k then invCyc (fun t => fwdCyc t k (c2Branch k 0 f)) k r i +
      invCyc (fun t => fwdCyc t k (c2Branch k 1 f)) k r i
    else invCyc (fun t => fwdCyc t k (c2Branch k 0 f)) k r i -
      invCyc (fun t => fwdCyc t k (c2Branch k 1 f)) k r i) = _
  rw [h0, h1]
  simp only [c2Branch, ↓reduceIte, one_ne_zero]
  by_cases huk : u < 2 ^ k
  · rw [if_pos huk, show r = u by exact Nat.mod_eq_of_lt huk]; ring
  · rw [if_neg huk]
    have hud : 2 ^ k + r = u := by
      have hdm := Nat.div_add_mod u (2 ^ k)
      have hdiv : u / 2 ^ k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv, Nat.mul_one] at hdm
      exact hdm
    rw [hud]; ring

/-- Multiply an `encZ W N` packed vector by `2 ^ m` via repeated doubling (`addZ`). -/
def scalePow2Z (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x => scalePow2Z b m (addZ b x x)

theorem scalePow2Z_eq {W N : ℕ} (hW : 2 ≤ W) (m : ℕ) {f : ℕ → ℤ}
    (hbnd : ∀ s ≤ m, InBounds W N (fun i => (2 ^ s : ℤ) * f i)) :
    scalePow2Z (bias W N) m (encZ W N f) = encZ W N (fun i => (2 ^ m : ℤ) * f i) := by
  induction m generalizing f with
  | zero => simp [scalePow2Z]
  | succ m ih =>
    have hf0 : InBounds W N f := by simpa using hbnd 0 (Nat.zero_le _)
    have hf2 : InBounds W N (fun i => f i + f i) := by
      have h1 := hbnd 1 (by omega)
      simpa [two_mul] using h1
    rw [scalePow2Z, addZ_eq hW hf0 hf0 hf2]
    have hmul : (fun i => (f i + f i)) = (fun i => 2 * f i) := funext fun i => by ring
    rw [hmul, ih fun s hs => by
      have := hbnd (s + 1) (by omega)
      simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using this]
    exact congrArg (encZ W N) (funext fun i => by rw [pow_succ]; ring)

def invCycW (b : ℕ) (bs : ℕ → List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => (bs 0).getD 0 0
  | m + 1, j =>
    let half := 2 ^ m
    let r := j % half
    let c := invCycW b bs m r
    let d := scalePow2Z b m ((bs (m + 1)).getD r 0)
    if j < half then addZ b c d else subZ b c d

def invFwdW (W N k : ℕ) (b0 b1 : ℕ → List ℕ) (u : ℕ) : ℕ :=
  let b := biasFast W N
  let r := u % 2 ^ k
  let c0 := invCycW b b0 k r
  let c1 := invCycW b b1 k r
  if u < 2 ^ k then addZ b c0 c1 else subZ b c0 c1

private lemma invCyc_step_eq (m : ℕ) (v : ℕ → ℕ → ℤ) :
    ∀ s ≤ m, ∀ r i,
      invCyc (fun t => fwdCyc t (m + 1) v) s r i =
      invCyc (fun t => fwdCyc t m (fun u j => v u j + v (2 ^ m + u) j)) s r i := by
  intro s hs
  induction s with
  | zero =>
    intro r i
    unfold invCyc
    rw [fwdCyc_succ_ne (by omega : (0 : ℕ) ≠ m + 1)]
  | succ s' ihs =>
    intro r i
    unfold invCyc; dsimp only
    have hfw : fwdCyc (s' + 1) (m + 1) v (r % 2 ^ s') i =
        fwdCyc (s' + 1) m (fun u j => v u j + v (2 ^ m + u) j) (r % 2 ^ s') i :=
      congrFun (congrFun (fwdCyc_succ_ne (by omega : s' + 1 ≠ m + 1) v) (r % 2 ^ s')) i
    rw [ihs (by omega) (r % 2 ^ s') i, hfw]

theorem invCycW_eq {W N : ℕ} (hW : 2 ≤ W) (hN28 : N < 2 ^ 28) (d : ℕ)
    {bs : ℕ → List ℕ} {v : ℕ → ℕ → ℤ} {B : ℤ}
    (hv : ∀ u < 2 ^ d, ∀ i, |v u i| ≤ B)
    (hB : (2 ^ (d + 1) : ℤ) * B < (2 ^ (W - 1) : ℤ))
    (hbs : ∀ t ≤ d, EncList W N (coordDim t) (bs t) (fwdCyc t d v)) :
    ∀ j < 2 ^ d, invCycW (biasFast W N) bs d j =
      encZ W N (invCyc (fun t => fwdCyc t d v) d j) := by
  rw [biasFast_eq (by omega) hN28]
  induction d generalizing v bs B with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    change (bs 0).getD 0 0 = encZ W N (fwdCyc 0 0 v 0)
    exact ((hbs 0 le_rfl).2 0 (by simp [coordDim])).2
  | succ m ih =>
    intro j hj
    have hBnn : 0 ≤ B := (abs_nonneg _).trans (hv 0 (Nat.two_pow_pos (m + 1)) 0)
    let fe : ℕ → ℕ → ℤ := fun u i => v u i + v (2 ^ m + u) i
    have hfe_bnd : ∀ u < 2 ^ m, ∀ i, |fe u i| ≤ 2 * B := fun u hu i => by
      have h1 := hv u (by rw [pow_succ']; omega) i
      have h2 := hv (2 ^ m + u) (by rw [pow_succ']; omega) i
      exact (abs_add_le _ _).trans (by linarith)
    have hBm : (2 ^ (m + 1) : ℤ) * (2 * B) < (2 ^ (W - 1) : ℤ) := by
      have hp : (2 ^ (m + 2) : ℤ) = 2 * 2 ^ (m + 1) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
      rw [← mul_assoc, mul_comm (2 ^ (m + 1) : ℤ) 2, ← hp]
      exact hB
    have hBm_half : (2 ^ m : ℤ) * (2 * B) < (2 ^ (W - 1) : ℤ) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) (by omega)) (by linarith)).trans_lt hBm
    have hbs_lo : ∀ t ≤ m, EncList W N (coordDim t) (bs t) (fwdCyc t m fe) := by
      intro t ht
      have h := hbs t (by omega)
      have heq : fwdCyc t (m + 1) v = fwdCyc t m fe := fwdCyc_succ_ne (by omega) v
      rwa [heq] at h
    have hcongr_inv : ∀ r,
        invCyc (fun t => fwdCyc t (m + 1) v) m r = invCyc (fun t => fwdCyc t m fe) m r := by
      intro r; funext i; exact invCyc_step_eq m v m le_rfl r i
    have hih := ih hfe_bnd hBm hbs_lo
    let r := j % 2 ^ m
    have hr : r < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
    have hc_eq : invCycW (bias W N) bs m r = encZ W N (invCyc (fun t => fwdCyc t (m + 1) v) m r) := by
      rw [hih r hr, hcongr_inv r]
    have hd_enc : (bs (m + 1)).getD r 0 = encZ W N (fwdCyc (m + 1) (m + 1) v r) :=
      ((hbs (m + 1) le_rfl).2 r (by simpa [coordDim] using hr)).2
    have hpow_le : (2 ^ (m + 1) : ℤ) ≤ 2 ^ (m + 2) :=
      pow_le_pow_right₀ (by decide) (by omega)
    have hBm2 : (2 ^ (m + 1) : ℤ) * B < (2 ^ (W - 1) : ℤ) :=
      (mul_le_mul_of_nonneg_right hpow_le hBnn).trans_lt hB
    have hscale_bnd : ∀ p ≤ m, InBounds W N (fun i => (2 ^ p : ℤ) * fwdCyc (m + 1) (m + 1) v r i) := by
      intro p hp i _
      have hdiff : fwdCyc (m + 1) (m + 1) v r i = v r i - v (2 ^ m + r) i := by
        unfold fwdCyc; simp
      have h1 := hv r (by rw [pow_succ']; omega) i
      have h2 := hv (2 ^ m + r) (by rw [pow_succ']; omega) i
      have habs : |fwdCyc (m + 1) (m + 1) v r i| ≤ 2 * B := by
        rw [hdiff]; exact (abs_sub _ _).trans (by linarith)
      have hp2 : (2 ^ p : ℤ) ≤ 2 ^ m := pow_le_pow_right₀ (by decide) hp
      have hmul : |(2 ^ p : ℤ) * fwdCyc (m + 1) (m + 1) v r i| ≤ (2 ^ m : ℤ) * (2 * B) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul hp2 habs (abs_nonneg _) (by positivity)
      have hlt : |(2 ^ p : ℤ) * fwdCyc (m + 1) (m + 1) v r i| < (2 ^ (W - 1) : ℤ) :=
        hmul.trans_lt hBm_half
      exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hd_eq : scalePow2Z (bias W N) m ((bs (m + 1)).getD r 0) =
        encZ W N (fun i => (2 ^ m : ℤ) * fwdCyc (m + 1) (m + 1) v r i) := by
      rw [hd_enc]
      exact scalePow2Z_eq hW m hscale_bnd
    have hinv_c : InBounds W N (invCyc (fun t => fwdCyc t (m + 1) v) m r) := fun i _ => by
      rw [hcongr_inv r, invCyc_eq m fe hr i]
      have hlt : |(2 ^ m : ℤ) * fe r i| < (2 ^ (W - 1) : ℤ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hfe_bnd r hr i) (by positivity)).trans_lt hBm_half
      exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hinv_d : InBounds W N (fun i => (2 ^ m : ℤ) * fwdCyc (m + 1) (m + 1) v r i) :=
      hscale_bnd m le_rfl
    have hinv_res : InBounds W N (invCyc (fun t => fwdCyc t (m + 1) v) (m + 1) j) := fun i _ => by
      rw [invCyc_eq (m + 1) v hj i]
      have hlt : |(2 ^ (m + 1) : ℤ) * v j i| < (2 ^ (W - 1) : ℤ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hv j hj i) (by positivity)).trans_lt hBm2
      exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    unfold invCycW
    dsimp only
    rw [hc_eq, hd_eq]
    by_cases hjm : j < 2 ^ m
    · rw [if_pos hjm]
      have hres : InBounds W N (fun i => invCyc (fun t => fwdCyc t (m + 1) v) m r i +
          (2 ^ m : ℤ) * fwdCyc (m + 1) (m + 1) v r i) := fun i hi => by
        simpa [invCyc, hjm, r] using hinv_res i hi
      rw [addZ_eq hW hinv_c hinv_d hres]
      refine congrArg (encZ W N) (funext fun i => ?_)
      simp [invCyc, hjm, r]
    · rw [if_neg hjm]
      have hres : InBounds W N (fun i => invCyc (fun t => fwdCyc t (m + 1) v) m r i -
          (2 ^ m : ℤ) * fwdCyc (m + 1) (m + 1) v r i) := fun i hi => by
        simpa [invCyc, hjm, r] using hinv_res i hi
      rw [subZ_eq hW hinv_c hinv_d hres]
      refine congrArg (encZ W N) (funext fun i => ?_)
      simp [invCyc, hjm, r]

theorem invFwdW_eq {W N : ℕ} (hW : 2 ≤ W) (hN28 : N < 2 ^ 28) (k : ℕ)
    {b0 b1 : ℕ → List ℕ} {f : ℕ → ℕ → ℤ} {B : ℤ}
    (hf : ∀ u < 2 * 2 ^ k, ∀ i, |f u i| ≤ B)
    (hB : (2 ^ (k + 2) : ℤ) * B < (2 ^ (W - 1) : ℤ))
    (hb0 : ∀ t ≤ k, EncList W N (coordDim t) (b0 t) (fwdBlock k 0 t f))
    (hb1 : ∀ t ≤ k, EncList W N (coordDim t) (b1 t) (fwdBlock k 1 t f)) :
    ∀ u < 2 * 2 ^ k, invFwdW W N k b0 b1 u = encZ W N (fun i => 2 * (2 ^ k : ℤ) * f u i) := by
  have hBnn : 0 ≤ B := (abs_nonneg _).trans (hf 0 (Nat.mul_pos (by decide) (Nat.two_pow_pos k)) 0)
  have hc2_0 : ∀ u < 2 ^ k, ∀ i, |c2Branch k 0 f u i| ≤ 2 * B := fun u hu i => by
    unfold c2Branch; simp only [↓reduceIte]
    exact (abs_add_le _ _).trans (by linarith [hf u (by omega) i, hf (2 ^ k + u) (by omega) i])
  have hc2_1 : ∀ u < 2 ^ k, ∀ i, |c2Branch k 1 f u i| ≤ 2 * B := fun u hu i => by
    unfold c2Branch; simp only [one_ne_zero, ↓reduceIte]
    exact (abs_sub _ _).trans (by linarith [hf u (by omega) i, hf (2 ^ k + u) (by omega) i])
  have hB' : (2 ^ (k + 1) : ℤ) * (2 * B) < (2 ^ (W - 1) : ℤ) := by
    have hp : (2 ^ (k + 2) : ℤ) = 2 * 2 ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']
    rw [← mul_assoc, mul_comm (2 ^ (k + 1) : ℤ) 2, ← hp]
    exact hB
  have hB_half : (2 ^ k : ℤ) * (2 * B) < (2 ^ (W - 1) : ℤ) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) (by omega)) (by linarith)).trans_lt hB'
  have hinv0 := invCycW_eq hW hN28 k hc2_0 hB' hb0
  have hinv1 := invCycW_eq hW hN28 k hc2_1 hB' hb1
  intro u hu
  let r := u % 2 ^ k
  have hr : r < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hpow_le : (2 * (2 ^ k : ℤ)) ≤ 2 ^ (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ', pow_succ]
    have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by decide)
    linarith
  have hi0 : InBounds W N (invCyc (fun t => fwdCyc t k (c2Branch k 0 f)) k r) := fun i _ => by
    rw [invCyc_eq k (c2Branch k 0 f) hr i]
    have hlt : |(2 ^ k : ℤ) * c2Branch k 0 f r i| < (2 ^ (W - 1) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hc2_0 r hr i) (by positivity)).trans_lt hB_half
    exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hi1 : InBounds W N (invCyc (fun t => fwdCyc t k (c2Branch k 1 f)) k r) := fun i _ => by
    rw [invCyc_eq k (c2Branch k 1 f) hr i]
    have hlt : |(2 ^ k : ℤ) * c2Branch k 1 f r i| < (2 ^ (W - 1) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hc2_1 r hr i) (by positivity)).trans_lt hB_half
    exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hres_bnd : InBounds W N (fun i => 2 * (2 ^ k : ℤ) * f u i) := fun i _ => by
    have hlt : |2 * (2 ^ k : ℤ) * f u i| < (2 ^ (W - 1) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact ((mul_le_mul_of_nonneg_left (hf u hu i) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hpow_le hBnn)).trans_lt hB
    exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hfeq := invFwd_eq k f hu
  unfold invFwdW
  dsimp only
  rw [hinv0 r hr, hinv1 r hr, biasFast_eq (by omega) hN28]
  by_cases huk : u < 2 ^ k
  · rw [if_pos huk]
    have hsum : InBounds W N (fun i => invCyc (fun t => fwdCyc t k (c2Branch k 0 f)) k r i +
        invCyc (fun t => fwdCyc t k (c2Branch k 1 f)) k r i) := fun i hi => by
      have hi_eq := hfeq i
      simp only [invFwd, huk, ↓reduceIte] at hi_eq
      change invCyc (fun t => fwdCyc t k (c2Branch k 0 f)) k r i +
          invCyc (fun t => fwdCyc t k (c2Branch k 1 f)) k r i = 2 * (2 ^ k : ℤ) * f u i at hi_eq
      dsimp only
      rw [hi_eq]
      exact hres_bnd i hi
    rw [addZ_eq hW hi0 hi1 hsum]
    refine congrArg (encZ W N) (funext fun i => ?_)
    have hi_eq := hfeq i
    simp only [invFwd, huk, ↓reduceIte] at hi_eq
    exact hi_eq
  · rw [if_neg huk]
    have hsub : InBounds W N (fun i => invCyc (fun t => fwdCyc t k (c2Branch k 0 f)) k r i -
        invCyc (fun t => fwdCyc t k (c2Branch k 1 f)) k r i) := fun i hi => by
      have hi_eq := hfeq i
      simp only [invFwd, huk, ↓reduceIte] at hi_eq
      change invCyc (fun t => fwdCyc t k (c2Branch k 0 f)) k r i -
          invCyc (fun t => fwdCyc t k (c2Branch k 1 f)) k r i = 2 * (2 ^ k : ℤ) * f u i at hi_eq
      dsimp only
      rw [hi_eq]
      exact hres_bnd i hi
    rw [subZ_eq hW hi0 hi1 hsub]
    refine congrArg (encZ W N) (funext fun i => ?_)
    have hi_eq := hfeq i
    simp only [invFwd, huk, ↓reduceIte] at hi_eq
    exact hi_eq

end Ap2PowCoordTransform
end
