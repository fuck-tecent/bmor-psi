import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.Base

namespace Polymath246
noncomputable section
open Finset BigOperators

/-! ### blk5: list utilities -/

private theorem blk5_getD_map (f : ℕ → ℕ) (hf : f 0 = 0) (xs : List ℕ) (i : ℕ) :
    (xs.map f).getD i 0 = f (xs.getD i 0) := by
  induction xs generalizing i with
  | nil => simp [hf]
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

private theorem blk5_getD_ge (xs : List ℕ) (i : ℕ) (h : xs.length ≤ i) : xs.getD i 0 = 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      rw [List.getD_cons_succ]
      exact ih i (by simp at h; omega)

private theorem blk5_getD_map_range (f : ℕ → ℕ) (n i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-! ### blk5: positional evaluation, packing and unpacking -/

private def blk5_ev (B : ℕ) (c : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, c i * B ^ i

private theorem blk5_ev_succ (B : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    blk5_ev B c (n + 1) = c 0 + B * blk5_ev B (fun i => c (i + 1)) n := by
  unfold blk5_ev
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    ring

private theorem blk5_ev_digit (B : ℕ) : ∀ (n : ℕ) (c : ℕ → ℕ) (k : ℕ), (∀ i, c i < B) → k < n →
    blk5_ev B c n / B ^ k % B = c k := by
  intro n
  induction n with
  | zero => intro c k _ hk; omega
  | succ n ih =>
    intro c k hc hk
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hc 0)
    rw [blk5_ev_succ]
    cases k with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hc 0), zero_add]
      exact ih (fun i => c (i + 1)) k (fun i => hc (i + 1)) (by omega)

private theorem blk5_ev_ext (B : ℕ) (c : ℕ → ℕ) (m n : ℕ) (hc : ∀ i, m ≤ i → c i = 0)
    (hmn : m ≤ n) : blk5_ev B c n = blk5_ev B c m := by
  unfold blk5_ev
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hmn)
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  rw [hc i hi, zero_mul]

private theorem blk5_ev_mul (B : ℕ) (fa fb : ℕ → ℕ) (la lb n : ℕ)
    (ha : ∀ i, la ≤ i → fa i = 0) (hb : ∀ j, lb ≤ j → fb j = 0) (hn : la + lb ≤ n) :
    blk5_ev B fa la * blk5_ev B fb lb = blk5_ev B (convSpec fa fb) n := by
  have e1 : blk5_ev B (convSpec fa fb) n =
      ∑ k ∈ range n, ∑ i ∈ range (k + 1), (fa i * B ^ i) * (fb (k - i) * B ^ (k - i)) := by
    unfold blk5_ev convSpec
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp : B ^ k = B ^ i * B ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
    rw [hp]
    ring
  have hflip := Finset.sum_range_diag_flip n (fun i t => (fa i * B ^ i) * (fb t * B ^ t))
  rw [e1, hflip, ← blk5_ev_ext B fa la n ha (by omega)]
  unfold blk5_ev
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  by_cases hil : la ≤ i
  · rw [ha i hil]
    simp
  · congr 1
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro t _ ht
    rw [Finset.mem_range, not_lt] at ht
    rw [hb t ht, zero_mul]

private theorem blk5_packRev_cons (bits x : ℕ) (xs : List ℕ) (acc : ℕ) :
    packRev bits (x :: xs) acc = packRev bits xs (acc * 2 ^ bits + x) := by
  have h1 : Nat.add (Nat.shiftLeft acc bits) x = acc * 2 ^ bits + x := by
    show acc <<< bits + x = acc * 2 ^ bits + x
    rw [Nat.shiftLeft_eq]
  simp only [packRev]
  rw [h1]
  cases h : Nat.beq (acc * 2 ^ bits + x) 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true h]

private theorem blk5_packRev_append (bits : ℕ) : ∀ (l1 l2 : List ℕ) (acc : ℕ),
    packRev bits (l1 ++ l2) acc = packRev bits l2 (packRev bits l1 acc) := by
  intro l1
  induction l1 with
  | nil => intro l2 acc; rfl
  | cons x xs ih =>
    intro l2 acc
    rw [List.cons_append, blk5_packRev_cons, blk5_packRev_cons, ih]

private theorem blk5_packNat_cons (bits x : ℕ) (xs : List ℕ) :
    packNat bits (x :: xs) = packNat bits xs * 2 ^ bits + x := by
  unfold packNat
  rw [List.reverse_cons, blk5_packRev_append, blk5_packRev_cons]
  rfl

private theorem blk5_packNat_ev (bits : ℕ) : ∀ xs : List ℕ,
    packNat bits xs = blk5_ev (2 ^ bits) (fun i => xs.getD i 0) xs.length := by
  intro xs
  induction xs with
  | nil => simp [packNat, packRev, blk5_ev]
  | cons x xs ih =>
    rw [blk5_packNat_cons, ih, List.length_cons, blk5_ev_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem blk5_unpack_succ (bits mask n v : ℕ) :
    unpackNat bits mask (n + 1) v =
      Nat.land v mask :: unpackNat bits mask n (Nat.shiftRight v bits) := by
  simp only [unpackNat]
  cases h : Nat.beq (Nat.shiftRight v bits) 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true h]

private theorem blk5_unpack_length (bits mask : ℕ) :
    ∀ n v, (unpackNat bits mask n v).length = n := by
  intro n
  induction n with
  | zero => intro v; simp [unpackNat]
  | succ n ih => intro v; rw [blk5_unpack_succ, List.length_cons, ih]

private theorem blk5_unpack_getD (bits : ℕ) : ∀ n v k, k < n →
    (unpackNat bits (2 ^ bits - 1) n v).getD k 0 = v / (2 ^ bits) ^ k % 2 ^ bits := by
  intro n
  induction n with
  | zero => intro v k hk; omega
  | succ n ih =>
    intro v k hk
    rw [blk5_unpack_succ]
    cases k with
    | zero =>
      rw [List.getD_cons_zero, pow_zero, Nat.div_one]
      exact Nat.and_two_pow_sub_one_eq_mod v bits
    | succ k =>
      rw [List.getD_cons_succ, ih _ k (by omega),
        show Nat.shiftRight v bits = v / 2 ^ bits from Nat.shiftRight_eq_div_pow v bits,
        Nat.div_div_eq_div_mul, ← pow_succ']

private theorem blk5_kron_getD (bits outLen : ℕ) (a b : List ℕ)
    (hfit : ∀ k : ℕ, convSpec (fun i => a.getD i 0) (fun j => b.getD j 0) k < 2 ^ bits)
    (k : ℕ) (hk : k < outLen) :
    (convKronecker bits outLen a b).getD k 0 =
      convSpec (fun i => a.getD i 0) (fun j => b.getD j 0) k := by
  have hmask : Nat.sub (Nat.shiftLeft 1 bits) 1 = 2 ^ bits - 1 := by
    show 1 <<< bits - 1 = 2 ^ bits - 1
    rw [Nat.one_shiftLeft]
  have hconv : convKronecker bits outLen a b =
      unpackNat bits (2 ^ bits - 1) outLen (packNat bits a * packNat bits b) := by
    simp only [convKronecker]
    rw [hmask]
    rfl
  rw [hconv, blk5_unpack_getD bits outLen _ k hk, blk5_packNat_ev, blk5_packNat_ev,
    blk5_ev_mul (2 ^ bits) _ _ a.length b.length (a.length + b.length + k + 1)
      (fun i hi => blk5_getD_ge a i hi) (fun j hj => blk5_getD_ge b j hj) (by omega)]
  exact blk5_ev_digit (2 ^ bits) _ _ k hfit (by omega)

/-- Length preservation of Kronecker-packed convolution. -/
theorem convKronecker_length (bits outLen : ℕ) (a b : List ℕ) :
    (convKronecker bits outLen a b).length = outLen := by
  simp only [convKronecker]
  exact blk5_unpack_length bits _ outLen _

/-- Exact soundness of Kronecker-packed convolution when every output entry is < 2^bits. -/
theorem convKronecker_getD (bits outLen : ℕ) (a b : List ℕ)
    (hbits : 1 ≤ bits)
    (hfit : ∀ k : ℕ, convSpec (fun i => a.getD i 0) (fun j => b.getD j 0) k < 2 ^ bits)
    (k : ℕ) (hk : k < outLen) :
    (convKronecker bits outLen a b).getD k 0 =
      convSpec (fun i => a.getD i 0) (fun j => b.getD j 0) k := by
  have _hb := hbits
  exact blk5_kron_getD bits outLen a b hfit k hk

/-! ### blk5: strict list sum and max, fit certificates -/

private def blk5_maxStrict : List ℕ → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc =>
    match Nat.ble acc x with
    | true => blk5_maxStrict xs x
    | false => blk5_maxStrict xs acc

private def blk5_fit (bits : ℕ) (a b : List ℕ) : Bool :=
  Nat.blt (Nat.mul (sumListStrict a 0) (blk5_maxStrict b 0)) (Nat.pow 2 bits)

private theorem blk5_sumListStrict_eq : ∀ (xs : List ℕ) (acc : ℕ),
    sumListStrict xs acc = acc + xs.sum := by
  intro xs
  induction xs with
  | nil => intro acc; simp [sumListStrict]
  | cons x xs ih =>
    intro acc
    simp only [sumListStrict]
    cases h : Nat.beq (Nat.add acc x) 0
    · show sumListStrict xs (acc + x) = acc + (x :: xs).sum
      rw [ih, List.sum_cons]
      omega
    · show sumListStrict xs 0 = acc + (x :: xs).sum
      have h0 : acc + x = 0 := Nat.eq_of_beq_eq_true h
      rw [ih, List.sum_cons]
      omega

private theorem blk5_maxStrict_cons (x : ℕ) (xs : List ℕ) (acc : ℕ) :
    blk5_maxStrict (x :: xs) acc = blk5_maxStrict xs (max acc x) := by
  simp only [blk5_maxStrict]
  cases h : Nat.ble acc x
  · have hx : x < acc := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h
      exact absurd h (by decide)
    rw [max_eq_left (by omega)]
  · rw [max_eq_right (Nat.le_of_ble_eq_true h)]

private theorem blk5_maxStrict_spec : ∀ (xs : List ℕ) (acc : ℕ),
    acc ≤ blk5_maxStrict xs acc ∧ ∀ j, xs.getD j 0 ≤ blk5_maxStrict xs acc := by
  intro xs
  induction xs with
  | nil => intro acc; exact ⟨le_refl _, fun j => by simp⟩
  | cons x xs ih =>
    intro acc
    rw [blk5_maxStrict_cons]
    obtain ⟨h1, h2⟩ := ih (max acc x)
    refine ⟨le_trans (le_max_left _ _) h1, fun j => ?_⟩
    cases j with
    | zero => rw [List.getD_cons_zero]; exact le_trans (le_max_right _ _) h1
    | succ j => rw [List.getD_cons_succ]; exact h2 j

private theorem blk5_sum_range_getD_le : ∀ (xs : List ℕ) (n : ℕ),
    ∑ i ∈ range n, xs.getD i 0 ≤ xs.sum := by
  intro xs
  induction xs with
  | nil => intro n; simp
  | cons x xs ih =>
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', List.sum_cons, List.getD_cons_zero]
      simp only [List.getD_cons_succ]
      have := ih n
      omega

private theorem blk5_fit_spec (bits : ℕ) (a b : List ℕ) (h : blk5_fit bits a b = true) :
    ∀ k, convSpec (fun i => a.getD i 0) (fun j => b.getD j 0) k < 2 ^ bits := by
  intro k
  have h1 : a.sum * blk5_maxStrict b 0 < 2 ^ bits := by
    have h2 := h
    unfold blk5_fit at h2
    rw [Nat.blt_eq] at h2
    rw [blk5_sumListStrict_eq, zero_add] at h2
    exact h2
  have hM := (blk5_maxStrict_spec b 0).2
  calc convSpec (fun i => a.getD i 0) (fun j => b.getD j 0) k
      ≤ ∑ i ∈ range (k + 1), a.getD i 0 * blk5_maxStrict b 0 := by
        unfold convSpec
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_left _ (hM _)
    _ = (∑ i ∈ range (k + 1), a.getD i 0) * blk5_maxStrict b 0 := by rw [Finset.sum_mul]
    _ ≤ a.sum * blk5_maxStrict b 0 :=
        Nat.mul_le_mul_right _ (blk5_sum_range_getD_le a (k + 1))
    _ < 2 ^ bits := h1

private theorem blk5_fits :
    blk5_fit 66 g2List g2List = true ∧
    blk5_fit 120 L2List L2List = true ∧ blk5_fit 120 U2List U2List = true ∧
    blk5_fit 120 L4List L4List = true ∧ blk5_fit 120 U4List U4List = true ∧
    blk5_fit 120 L8List L8List = true ∧ blk5_fit 120 U8List U8List = true ∧
    blk5_fit 120 L16List L16List = true ∧ blk5_fit 120 U16List U16List = true ∧
    blk5_fit 120 L32List L16List = true ∧ blk5_fit 120 U32List U16List = true ∧
    blk5_fit 96 L48List g2List = true ∧ blk5_fit 96 U48List g2List = true ∧
    blk5_fit 160 U49List e49_0_hi = true ∧ blk5_fit 160 L49List e49_0_lo = true ∧
    blk5_fit 160 L49List e49_1mw_lo = true ∧
    blk5_fit 128 L48List e48_b0_lo = true ∧ blk5_fit 128 L48List e48_b1_lo = true ∧
    blk5_fit 128 L48List e48_b2_lo = true := by
  decide +kernel

/-! ### blk5: discrete convolution algebra for dConv -/

private theorem blk5_convSpec_assoc (f g h : ℕ → ℕ) (n : ℕ) :
    convSpec (convSpec f g) h n = convSpec f (convSpec g h) n := by
  have hflip := Finset.sum_range_diag_flip (n + 1) (fun l t => f l * (g t * h (n - l - t)))
  unfold convSpec
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc ∑ i ∈ range (n + 1), ∑ l ∈ range (i + 1), f l * g (i - l) * h (n - i)
      = ∑ i ∈ range (n + 1), ∑ l ∈ range (i + 1), f l * (g (i - l) * h (n - l - (i - l))) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro l hl
        have h1 := Finset.mem_range.mp hi
        have h2 := Finset.mem_range.mp hl
        rw [show n - l - (i - l) = n - i by omega]
        ring
    _ = ∑ l ∈ range (n + 1), ∑ t ∈ range (n + 1 - l), f l * (g t * h (n - l - t)) := hflip
    _ = ∑ l ∈ range (n + 1), ∑ t ∈ range (n - l + 1), f l * (g t * h (n - l - t)) := by
        apply Finset.sum_congr rfl
        intro l hl
        have h1 := Finset.mem_range.mp hl
        rw [show n + 1 - l = n - l + 1 by omega]

private theorem blk5_conv_delta_right (f : ℕ → ℕ) (j : ℕ) : convSpec f (dConv 0) j = f j := by
  unfold convSpec
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [dConv]
  · intro i hi
    have : j - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [dConv, this]

private theorem blk5_conv_delta_left (f : ℕ → ℕ) (j : ℕ) : convSpec (dConv 0) f j = f j := by
  unfold convSpec
  rw [Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [dConv]
  · intro i _
    simp [dConv]

private theorem blk5_dConv_succ (k j : ℕ) : dConv (k + 1) j = convSpec (dConv k) g2Fn j := rfl

private theorem blk5_dConv_add (a b : ℕ) : ∀ j, dConv (a + b) j = convSpec (dConv a) (dConv b) j := by
  induction b with
  | zero => intro j; rw [blk5_conv_delta_right]; rfl
  | succ b ih =>
    intro j
    have e1 : dConv (b + 1) = convSpec (dConv b) g2Fn := funext (fun i => blk5_dConv_succ b i)
    rw [show a + (b + 1) = (a + b) + 1 from rfl, blk5_dConv_succ, e1,
      show dConv (a + b) = convSpec (dConv a) (dConv b) from funext ih]
    exact blk5_convSpec_assoc _ _ _ _

private theorem blk5_g2_getD (i : ℕ) : g2List.getD i 0 = dConv 1 i := by
  have h1 : g2List.getD i 0 = g2Fn i := by
    unfold g2List
    rw [blk5_getD_map (fun x => Nat.mul x x) rfl gInt i]
    rfl
  rw [h1, blk5_dConv_succ, blk5_conv_delta_left]

/-! ### blk5: shifted lower/upper bound propagation -/

private theorem blk5_shrFloor_getD (sh : ℕ) (xs : List ℕ) (i : ℕ) :
    (shrFloor sh xs).getD i 0 = xs.getD i 0 / 2 ^ sh := by
  unfold shrFloor
  rw [blk5_getD_map (fun x => Nat.shiftRight x sh) (Nat.zero_shiftRight sh) xs i]
  exact Nat.shiftRight_eq_div_pow _ _

private theorem blk5_shrCeil_getD (sh : ℕ) (xs : List ℕ) (i : ℕ) :
    (shrCeil sh xs).getD i 0 = (xs.getD i 0 + (2 ^ sh - 1)) / 2 ^ sh := by
  have hadd : Nat.sub (Nat.shiftLeft 1 sh) 1 = 2 ^ sh - 1 := by
    show 1 <<< sh - 1 = 2 ^ sh - 1
    rw [Nat.one_shiftLeft]
  have hp : 0 < 2 ^ sh := Nat.two_pow_pos sh
  have h0 : Nat.shiftRight (Nat.add 0 (2 ^ sh - 1)) sh = 0 := by
    show (0 + (2 ^ sh - 1)) >>> sh = 0
    rw [Nat.shiftRight_eq_div_pow, zero_add]
    exact Nat.div_eq_of_lt (by omega)
  simp only [shrCeil]
  rw [hadd, blk5_getD_map (fun x => Nat.shiftRight (Nat.add x (2 ^ sh - 1)) sh) h0 xs i]
  exact Nat.shiftRight_eq_div_pow _ _

private theorem blk5_ceil_ge (x P : ℕ) (hP : 0 < P) : x ≤ (x + (P - 1)) / P * P := by
  have h1 := Nat.div_add_mod (x + (P - 1)) P
  have h2 := Nat.mod_lt (x + (P - 1)) hP
  rw [Nat.mul_comm] at h1
  generalize (x + (P - 1)) / P * P = T at h1 ⊢
  generalize (x + (P - 1)) % P = r at h1 h2
  omega

private theorem blk5_conv_lo (bits N sA sB : ℕ) (A B : List ℕ) (f g : ℕ → ℕ)
    (hfit : ∀ k, convSpec (fun i => A.getD i 0) (fun j => B.getD j 0) k < 2 ^ bits)
    (hA : ∀ i, i < N → A.getD i 0 * 2 ^ sA ≤ f i)
    (hB : ∀ i, i < N → B.getD i 0 * 2 ^ sB ≤ g i)
    (j : ℕ) (hj : j < N) :
    (convKronecker bits N A B).getD j 0 * 2 ^ (sA + sB) ≤ convSpec f g j := by
  rw [blk5_kron_getD bits N A B hfit j hj]
  simp only [convSpec]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc A.getD i 0 * B.getD (j - i) 0 * 2 ^ (sA + sB)
      = (A.getD i 0 * 2 ^ sA) * (B.getD (j - i) 0 * 2 ^ sB) := by rw [pow_add]; ring
    _ ≤ f i * g (j - i) := Nat.mul_le_mul (hA i (by omega)) (hB (j - i) (by omega))

private theorem blk5_conv_hi (bits N sA sB : ℕ) (A B : List ℕ) (f g : ℕ → ℕ)
    (hfit : ∀ k, convSpec (fun i => A.getD i 0) (fun j => B.getD j 0) k < 2 ^ bits)
    (hA : ∀ i, i < N → f i ≤ A.getD i 0 * 2 ^ sA)
    (hB : ∀ i, i < N → g i ≤ B.getD i 0 * 2 ^ sB)
    (j : ℕ) (hj : j < N) :
    convSpec f g j ≤ (convKronecker bits N A B).getD j 0 * 2 ^ (sA + sB) := by
  rw [blk5_kron_getD bits N A B hfit j hj]
  simp only [convSpec]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc f i * g (j - i) ≤ (A.getD i 0 * 2 ^ sA) * (B.getD (j - i) 0 * 2 ^ sB) :=
        Nat.mul_le_mul (hA i (by omega)) (hB (j - i) (by omega))
    _ = A.getD i 0 * B.getD (j - i) 0 * 2 ^ (sA + sB) := by rw [pow_add]; ring

private theorem blk5_stepL (bits sh sA sB s : ℕ) (A B : List ℕ) (f g h : ℕ → ℕ)
    (hs : s = sh + (sA + sB))
    (hfit : ∀ k, convSpec (fun i => A.getD i 0) (fun j => B.getD j 0) k < 2 ^ bits)
    (hA : ∀ i, i < 1200 → A.getD i 0 * 2 ^ sA ≤ f i)
    (hB : ∀ i, i < 1200 → B.getD i 0 * 2 ^ sB ≤ g i)
    (hh : ∀ j, convSpec f g j = h j) :
    ∀ j, j < 1200 → (shrFloor sh (convKronecker bits 1200 A B)).getD j 0 * 2 ^ s ≤ h j := by
  intro j hj
  rw [blk5_shrFloor_getD, hs, pow_add, ← mul_assoc, ← hh j]
  calc (convKronecker bits 1200 A B).getD j 0 / 2 ^ sh * 2 ^ sh * 2 ^ (sA + sB)
      ≤ (convKronecker bits 1200 A B).getD j 0 * 2 ^ (sA + sB) :=
        Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ convSpec f g j := blk5_conv_lo bits 1200 sA sB A B f g hfit hA hB j hj

private theorem blk5_stepU (bits sh sA sB s : ℕ) (A B : List ℕ) (f g h : ℕ → ℕ)
    (hs : s = sh + (sA + sB))
    (hfit : ∀ k, convSpec (fun i => A.getD i 0) (fun j => B.getD j 0) k < 2 ^ bits)
    (hA : ∀ i, i < 1200 → f i ≤ A.getD i 0 * 2 ^ sA)
    (hB : ∀ i, i < 1200 → g i ≤ B.getD i 0 * 2 ^ sB)
    (hh : ∀ j, convSpec f g j = h j) :
    ∀ j, j < 1200 → h j ≤ (shrCeil sh (convKronecker bits 1200 A B)).getD j 0 * 2 ^ s := by
  intro j hj
  rw [blk5_shrCeil_getD, hs, pow_add, ← mul_assoc, ← hh j]
  calc convSpec f g j ≤ (convKronecker bits 1200 A B).getD j 0 * 2 ^ (sA + sB) :=
        blk5_conv_hi bits 1200 sA sB A B f g hfit hA hB j hj
    _ ≤ ((convKronecker bits 1200 A B).getD j 0 + (2 ^ sh - 1)) / 2 ^ sh * 2 ^ sh *
          2 ^ (sA + sB) :=
        Nat.mul_le_mul_right _ (blk5_ceil_ge _ _ (Nat.two_pow_pos sh))

private theorem blk5_LU_chain :
    (∀ j : ℕ, j < N_bin → L48List.getD j 0 * 2 ^ S48_shift ≤ dConv 48 j) ∧
    (∀ j : ℕ, j < N_bin → L49List.getD j 0 * 2 ^ S48_shift ≤ dConv 49 j) ∧
    (∀ j : ℕ, j < N_bin → dConv 49 j ≤ U49List.getD j 0 * 2 ^ S48_shift) := by
  rw [show S48_shift = 1343 from rfl, show N_bin = 1200 from rfl]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, -⟩ := blk5_fits
  have gL : ∀ i, i < 1200 → g2List.getD i 0 * 2 ^ 0 ≤ dConv 1 i := fun i _ => by
    rw [pow_zero, mul_one, blk5_g2_getD]
  have gU : ∀ i, i < 1200 → dConv 1 i ≤ g2List.getD i 0 * 2 ^ 0 := fun i _ => by
    rw [pow_zero, mul_one, blk5_g2_getD]
  have l2 : ∀ j, j < 1200 → L2List.getD j 0 * 2 ^ 4 ≤ dConv 2 j :=
    blk5_stepL 66 4 0 0 4 g2List g2List (dConv 1) (dConv 1) (dConv 2) rfl
      (blk5_fit_spec _ _ _ f1) gL gL (fun j => (blk5_dConv_add 1 1 j).symm)
  have u2 : ∀ j, j < 1200 → dConv 2 j ≤ U2List.getD j 0 * 2 ^ 4 :=
    blk5_stepU 66 4 0 0 4 g2List g2List (dConv 1) (dConv 1) (dConv 2) rfl
      (blk5_fit_spec _ _ _ f1) gU gU (fun j => (blk5_dConv_add 1 1 j).symm)
  have l4 : ∀ j, j < 1200 → L4List.getD j 0 * 2 ^ 61 ≤ dConv 4 j :=
    blk5_stepL 120 53 4 4 61 L2List L2List (dConv 2) (dConv 2) (dConv 4) rfl
      (blk5_fit_spec _ _ _ f2) l2 l2 (fun j => (blk5_dConv_add 2 2 j).symm)
  have u4 : ∀ j, j < 1200 → dConv 4 j ≤ U4List.getD j 0 * 2 ^ 61 :=
    blk5_stepU 120 53 4 4 61 U2List U2List (dConv 2) (dConv 2) (dConv 4) rfl
      (blk5_fit_spec _ _ _ f3) u2 u2 (fun j => (blk5_dConv_add 2 2 j).symm)
  have l8 : ∀ j, j < 1200 → L8List.getD j 0 * 2 ^ 176 ≤ dConv 8 j :=
    blk5_stepL 120 54 61 61 176 L4List L4List (dConv 4) (dConv 4) (dConv 8) rfl
      (blk5_fit_spec _ _ _ f4) l4 l4 (fun j => (blk5_dConv_add 4 4 j).symm)
  have u8 : ∀ j, j < 1200 → dConv 8 j ≤ U8List.getD j 0 * 2 ^ 176 :=
    blk5_stepU 120 54 61 61 176 U4List U4List (dConv 4) (dConv 4) (dConv 8) rfl
      (blk5_fit_spec _ _ _ f5) u4 u4 (fun j => (blk5_dConv_add 4 4 j).symm)
  have l16 : ∀ j, j < 1200 → L16List.getD j 0 * 2 ^ 408 ≤ dConv 16 j :=
    blk5_stepL 120 56 176 176 408 L8List L8List (dConv 8) (dConv 8) (dConv 16) rfl
      (blk5_fit_spec _ _ _ f6) l8 l8 (fun j => (blk5_dConv_add 8 8 j).symm)
  have u16 : ∀ j, j < 1200 → dConv 16 j ≤ U16List.getD j 0 * 2 ^ 408 :=
    blk5_stepU 120 56 176 176 408 U8List U8List (dConv 8) (dConv 8) (dConv 16) rfl
      (blk5_fit_spec _ _ _ f7) u8 u8 (fun j => (blk5_dConv_add 8 8 j).symm)
  have l32 : ∀ j, j < 1200 → L32List.getD j 0 * 2 ^ 876 ≤ dConv 32 j :=
    blk5_stepL 120 60 408 408 876 L16List L16List (dConv 16) (dConv 16) (dConv 32) rfl
      (blk5_fit_spec _ _ _ f8) l16 l16 (fun j => (blk5_dConv_add 16 16 j).symm)
  have u32 : ∀ j, j < 1200 → dConv 32 j ≤ U32List.getD j 0 * 2 ^ 876 :=
    blk5_stepU 120 60 408 408 876 U16List U16List (dConv 16) (dConv 16) (dConv 32) rfl
      (blk5_fit_spec _ _ _ f9) u16 u16 (fun j => (blk5_dConv_add 16 16 j).symm)
  have l48 : ∀ j, j < 1200 → L48List.getD j 0 * 2 ^ 1343 ≤ dConv 48 j :=
    blk5_stepL 120 59 876 408 1343 L32List L16List (dConv 32) (dConv 16) (dConv 48) rfl
      (blk5_fit_spec _ _ _ f10) l32 l16 (fun j => (blk5_dConv_add 32 16 j).symm)
  have u48 : ∀ j, j < 1200 → dConv 48 j ≤ U48List.getD j 0 * 2 ^ 1343 :=
    blk5_stepU 120 59 876 408 1343 U32List U16List (dConv 32) (dConv 16) (dConv 48) rfl
      (blk5_fit_spec _ _ _ f11) u32 u16 (fun j => (blk5_dConv_add 32 16 j).symm)
  refine ⟨l48, fun j hj => ?_, fun j hj => ?_⟩
  · have h := blk5_conv_lo 96 1200 1343 0 L48List g2List (dConv 48) (dConv 1)
      (blk5_fit_spec _ _ _ f12) l48 gL j hj
    have e49 : dConv 49 j = convSpec (dConv 48) (dConv 1) j := blk5_dConv_add 48 1 j
    rw [← e49, Nat.add_zero] at h
    unfold L49List
    exact h
  · have h := blk5_conv_hi 96 1200 1343 0 U48List g2List (dConv 48) (dConv 1)
      (blk5_fit_spec _ _ _ f13) u48 gU j hj
    have e49 : dConv 49 j = convSpec (dConv 48) (dConv 1) j := blk5_dConv_add 48 1 j
    rw [← e49, Nat.add_zero] at h
    unfold U49List
    exact h

/-- Binary-exponentiation bounds connecting L48List, L49List, U49List to exact dConv 48 and dConv 49. -/
theorem conv_pow_bounds :
    (∀ j : ℕ, j < N_bin → L48List.getD j 0 * 2 ^ S48_shift ≤ dConv 48 j) ∧
    (∀ j : ℕ, j < N_bin → L49List.getD j 0 * 2 ^ S48_shift ≤ dConv 49 j) ∧
    (∀ j : ℕ, j < N_bin → dConv 49 j ≤ U49List.getD j 0 * 2 ^ S48_shift) :=
  blk5_LU_chain

/-! ### blk5: exact Irwin-Hall B-spline moments via pure-Nat certificates -/

private def blk5_L : ℕ := 3099044504245996706400

private def blk5_chf (n j : ℕ) : ℕ := n.factorial / (j.factorial * (n - j).factorial)

private theorem blk5_chf_eq {n j : ℕ} (h : j ≤ n) : blk5_chf n j = Nat.choose n j :=
  (Nat.choose_eq_factorial_div_factorial h).symm

private def blk5_IN (k r c : ℕ) : ℕ :=
  ∑ s ∈ Finset.range k, blk5_chf (k - 1) s * c ^ (k - 1 - s) * (blk5_L / (r + s + 1))

private def blk5_tbl (k r : ℕ) : List ℕ := (List.range 49).map (blk5_IN k r)

private def blk5_Aev (k : ℕ) : List ℕ :=
  (List.range 49).map (fun j => if j % 2 = 0 then blk5_chf k j else 0)

private def blk5_Aod (k : ℕ) : List ℕ :=
  (List.range 49).map (fun j => if j % 2 = 0 then 0 else blk5_chf k j)

private def blk5_Pl (k r : ℕ) : List ℕ := convKronecker 400 49 (blk5_Aev k) (blk5_tbl k r)

private def blk5_Nl (k r : ℕ) : List ℕ := convKronecker 400 49 (blk5_Aod k) (blk5_tbl k r)

private theorem blk5_bs_check :
    blk5_fit 400 (blk5_Aev 49) (blk5_tbl 49 0) = true ∧
    blk5_fit 400 (blk5_Aod 49) (blk5_tbl 49 0) = true ∧
    blk5_fit 400 (blk5_Aev 49) (blk5_tbl 49 1) = true ∧
    blk5_fit 400 (blk5_Aod 49) (blk5_tbl 49 1) = true ∧
    blk5_fit 400 (blk5_Aev 48) (blk5_tbl 48 0) = true ∧
    blk5_fit 400 (blk5_Aod 48) (blk5_tbl 48 0) = true ∧
    blk5_fit 400 (blk5_Aev 48) (blk5_tbl 48 1) = true ∧
    blk5_fit 400 (blk5_Aod 48) (blk5_tbl 48 1) = true ∧
    blk5_fit 400 (blk5_Aev 48) (blk5_tbl 48 2) = true ∧
    blk5_fit 400 (blk5_Aod 48) (blk5_tbl 48 2) = true ∧
    (∀ d, d < 51 → 0 < d → blk5_L % d = 0) ∧
    (∀ m, m < 49 →
      e49_0_lo.getD m 0 * (Nat.factorial 48 * blk5_L) + (blk5_Nl 49 0).getD m 0 * 2 ^ 60 ≤
        (blk5_Pl 49 0).getD m 0 * 2 ^ 60 ∧
      (blk5_Pl 49 0).getD m 0 * 2 ^ 60 ≤
        e49_0_hi.getD m 0 * (Nat.factorial 48 * blk5_L) + (blk5_Nl 49 0).getD m 0 * 2 ^ 60 ∧
      e49_1mw_lo.getD m 0 * (Nat.factorial 48 * blk5_L) +
          ((blk5_Nl 49 0).getD m 0 + (blk5_Pl 49 1).getD m 0) * 2 ^ 60 ≤
        ((blk5_Pl 49 0).getD m 0 + (blk5_Nl 49 1).getD m 0) * 2 ^ 60) ∧
    (∀ m, m < 48 →
      e48_b0_lo.getD m 0 * (Nat.factorial 47 * blk5_L) +
          ((blk5_Nl 48 0).getD m 0 + 2 * (blk5_Pl 48 1).getD m 0 + (blk5_Nl 48 2).getD m 0) *
            2 ^ 60 ≤
        ((blk5_Pl 48 0).getD m 0 + 2 * (blk5_Nl 48 1).getD m 0 + (blk5_Pl 48 2).getD m 0) *
          2 ^ 60 ∧
      e48_b1_lo.getD m 0 * (Nat.factorial 47 * blk5_L) +
          (2 * (blk5_Nl 48 1).getD m 0 + 2 * (blk5_Pl 48 2).getD m 0) * 2 ^ 60 ≤
        (2 * (blk5_Pl 48 1).getD m 0 + 2 * (blk5_Nl 48 2).getD m 0) * 2 ^ 60 ∧
      e48_b2_lo.getD m 0 * (Nat.factorial 47 * blk5_L) + (blk5_Nl 48 2).getD m 0 * 2 ^ 60 ≤
        (blk5_Pl 48 2).getD m 0 * 2 ^ 60) := by
  decide +kernel

private theorem blk5_Pl_eq (k r m : ℕ) (hm : m < 49)
    (hfit : blk5_fit 400 (blk5_Aev k) (blk5_tbl k r) = true) :
    (blk5_Pl k r).getD m 0 =
      ∑ j ∈ Finset.range (m + 1),
        if j % 2 = 0 then blk5_chf k j * blk5_IN k r (m - j) else 0 := by
  unfold blk5_Pl
  rw [blk5_kron_getD 400 49 _ _ (blk5_fit_spec _ _ _ hfit) m hm]
  simp only [convSpec]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold blk5_Aev blk5_tbl
  rw [blk5_getD_map_range _ 49 j (by omega), blk5_getD_map_range _ 49 (m - j) (by omega)]
  split_ifs <;> simp

private theorem blk5_Nl_eq (k r m : ℕ) (hm : m < 49)
    (hfit : blk5_fit 400 (blk5_Aod k) (blk5_tbl k r) = true) :
    (blk5_Nl k r).getD m 0 =
      ∑ j ∈ Finset.range (m + 1),
        if j % 2 = 0 then 0 else blk5_chf k j * blk5_IN k r (m - j) := by
  unfold blk5_Nl
  rw [blk5_kron_getD 400 49 _ _ (blk5_fit_spec _ _ _ hfit) m hm]
  simp only [convSpec]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold blk5_Aod blk5_tbl
  rw [blk5_getD_map_range _ 49 j (by omega), blk5_getD_map_range _ 49 (m - j) (by omega)]
  split_ifs <;> simp

private theorem blk5_mu_eq (k r m : ℕ) (hk : 1 ≤ k) (hkr : r + k ≤ 50)
    (hdvd : ∀ d, d < 51 → 0 < d → blk5_L % d = 0) :
    muBSpline k r m * (((Nat.factorial (k - 1) : ℕ) : ℝ) * (blk5_L : ℝ)) =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) * ((blk5_IN k r (m - j) : ℕ) : ℝ) := by
  have hF : ((Nat.factorial (k - 1) : ℕ) : ℝ) ≠ 0 := by
    have := Nat.factorial_pos (k - 1)
    positivity
  have h1 : ∀ S : ℝ, 1 / ((Nat.factorial (k - 1) : ℕ) : ℝ) * S *
      (((Nat.factorial (k - 1) : ℕ) : ℝ) * (blk5_L : ℝ)) = S * (blk5_L : ℝ) := by
    intro S
    field_simp
  unfold muBSpline
  rw [h1, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have key : ∀ s ∈ Finset.range k,
      ((Nat.choose (k - 1) s : ℕ) : ℝ) * (((m - j : ℕ) : ℝ) ^ (k - 1 - s)) /
          (((r + s + 1 : ℕ) : ℝ)) * (blk5_L : ℝ) =
        ((blk5_chf (k - 1) s * (m - j) ^ (k - 1 - s) * (blk5_L / (r + s + 1)) : ℕ) : ℝ) := by
    intro s hs
    have hs' : s < k := Finset.mem_range.mp hs
    have hd : (r + s + 1) ∣ blk5_L :=
      Nat.dvd_of_mod_eq_zero (hdvd (r + s + 1) (by omega) (by omega))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_div hd (by positivity), blk5_chf_eq (by omega),
      Nat.cast_pow]
    ring
  rw [mul_assoc, Finset.sum_mul, Finset.sum_congr rfl key, ← Nat.cast_sum]
  rfl

private theorem blk5_sign_split (m : ℕ) (X : ℕ → ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j) * (X j : ℝ) =
      ((∑ j ∈ Finset.range (m + 1), if j % 2 = 0 then X j else 0 : ℕ) : ℝ) -
      ((∑ j ∈ Finset.range (m + 1), if j % 2 = 0 then 0 else X j : ℕ) : ℝ) := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
    ring
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
    ring

private theorem blk5_mu_PN (k r m F : ℕ) (hk : 1 ≤ k) (hkr : r + k ≤ 50) (hm : m < 49)
    (hmk : m ≤ k) (hF : F = Nat.factorial (k - 1) * blk5_L)
    (hfitP : blk5_fit 400 (blk5_Aev k) (blk5_tbl k r) = true)
    (hfitN : blk5_fit 400 (blk5_Aod k) (blk5_tbl k r) = true)
    (hdvd : ∀ d, d < 51 → 0 < d → blk5_L % d = 0) :
    muBSpline k r m * (F : ℝ) =
      ((blk5_Pl k r).getD m 0 : ℝ) - ((blk5_Nl k r).getD m 0 : ℝ) := by
  rw [hF, Nat.cast_mul, blk5_mu_eq k r m hk hkr hdvd, blk5_Pl_eq k r m hm hfitP,
    blk5_Nl_eq k r m hm hfitN]
  have hc : ∀ j ∈ Finset.range (m + 1), blk5_chf k j = Nat.choose k j := by
    intro j hj
    have := Finset.mem_range.mp hj
    exact blk5_chf_eq (by omega)
  have hP : (∑ j ∈ Finset.range (m + 1),
      if j % 2 = 0 then blk5_chf k j * blk5_IN k r (m - j) else 0) =
      ∑ j ∈ Finset.range (m + 1),
        if j % 2 = 0 then Nat.choose k j * blk5_IN k r (m - j) else 0 :=
    Finset.sum_congr rfl (fun j hj => by rw [hc j hj])
  have hN : (∑ j ∈ Finset.range (m + 1),
      if j % 2 = 0 then 0 else blk5_chf k j * blk5_IN k r (m - j)) =
      ∑ j ∈ Finset.range (m + 1),
        if j % 2 = 0 then 0 else Nat.choose k j * blk5_IN k r (m - j) :=
    Finset.sum_congr rfl (fun j hj => by rw [hc j hj])
  rw [hP, hN, ← blk5_sign_split m (fun j => Nat.choose k j * blk5_IN k r (m - j))]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem blk5_lo_of {x : ℝ} {F e P N : ℕ} (hF : 0 < F)
    (hx : x * (F : ℝ) = (P : ℝ) - (N : ℝ))
    (h : e * F + N * 2 ^ 60 ≤ P * 2 ^ 60) : (e : ℝ) ≤ x * 2 ^ 60 := by
  have h' : (e : ℝ) * F + N * 2 ^ 60 ≤ P * 2 ^ 60 := by exact_mod_cast h
  have hF' : (0 : ℝ) < F := by exact_mod_cast hF
  apply le_of_mul_le_mul_right _ hF'
  calc (e : ℝ) * F ≤ ((P : ℝ) - N) * 2 ^ 60 := by linarith
    _ = x * 2 ^ 60 * F := by rw [← hx]; ring

private theorem blk5_hi_of {x : ℝ} {F e P N : ℕ} (hF : 0 < F)
    (hx : x * (F : ℝ) = (P : ℝ) - (N : ℝ))
    (h : P * 2 ^ 60 ≤ e * F + N * 2 ^ 60) : x * 2 ^ 60 ≤ (e : ℝ) := by
  have h' : (P : ℝ) * 2 ^ 60 ≤ e * F + N * 2 ^ 60 := by exact_mod_cast h
  have hF' : (0 : ℝ) < F := by exact_mod_cast hF
  apply le_of_mul_le_mul_right _ hF'
  calc x * 2 ^ 60 * F = ((P : ℝ) - N) * 2 ^ 60 := by rw [← hx]; ring
    _ ≤ (e : ℝ) * F := by linarith

/-- Exact 60-bit integer bounds on Irwin-Hall B-spline moments muBSpline. -/
theorem bspline_moment_bounds :
    (∀ m : ℕ, m < 49 →
      ((e49_0_lo.getD m 0 : ℝ) ≤ muBSpline 49 0 m * ((2 : ℝ) ^ 60)) ∧
      (muBSpline 49 0 m * ((2 : ℝ) ^ 60) ≤ (e49_0_hi.getD m 0 : ℝ)) ∧
      ((e49_1mw_lo.getD m 0 : ℝ) ≤ (muBSpline 49 0 m - muBSpline 49 1 m) * ((2 : ℝ) ^ 60))) ∧
    (∀ m : ℕ, m < 48 →
      ((e48_b0_lo.getD m 0 : ℝ) ≤
        (muBSpline 48 0 m - 2 * muBSpline 48 1 m + muBSpline 48 2 m) * ((2 : ℝ) ^ 60)) ∧
      ((e48_b1_lo.getD m 0 : ℝ) ≤
        (2 * muBSpline 48 1 m - 2 * muBSpline 48 2 m) * ((2 : ℝ) ^ 60)) ∧
      ((e48_b2_lo.getD m 0 : ℝ) ≤ muBSpline 48 2 m * ((2 : ℝ) ^ 60))) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hdvd, h49, h48⟩ := blk5_bs_check
  have hL : 0 < blk5_L := by
    unfold blk5_L
    norm_num
  have hF49 : 0 < Nat.factorial 48 * blk5_L := Nat.mul_pos (Nat.factorial_pos 48) hL
  have hF48 : 0 < Nat.factorial 47 * blk5_L := Nat.mul_pos (Nat.factorial_pos 47) hL
  constructor
  · intro m hm
    have m0 := blk5_mu_PN 49 0 m (Nat.factorial 48 * blk5_L) (by norm_num) (by norm_num) hm
      (by omega) rfl c1 c2 hdvd
    have m1 := blk5_mu_PN 49 1 m (Nat.factorial 48 * blk5_L) (by norm_num) (by norm_num) hm
      (by omega) rfl c3 c4 hdvd
    obtain ⟨i1, i2, i3⟩ := h49 m hm
    refine ⟨blk5_lo_of hF49 m0 i1, blk5_hi_of hF49 m0 i2, blk5_lo_of hF49 ?_ i3⟩
    rw [sub_mul, m0, m1]
    push_cast
    ring
  · intro m hm
    have m0 := blk5_mu_PN 48 0 m (Nat.factorial 47 * blk5_L) (by norm_num) (by norm_num)
      (by omega) (by omega) rfl c5 c6 hdvd
    have m1 := blk5_mu_PN 48 1 m (Nat.factorial 47 * blk5_L) (by norm_num) (by norm_num)
      (by omega) (by omega) rfl c7 c8 hdvd
    have m2 := blk5_mu_PN 48 2 m (Nat.factorial 47 * blk5_L) (by norm_num) (by norm_num)
      (by omega) (by omega) rfl c9 c10 hdvd
    obtain ⟨i1, i2, i3⟩ := h48 m hm
    refine ⟨blk5_lo_of hF48 ?_ i1, blk5_lo_of hF48 ?_ i2, blk5_lo_of hF48 m2 i3⟩
    · rw [add_mul, sub_mul, mul_assoc, m0, m1, m2]
      push_cast
      ring
    · rw [sub_mul, mul_assoc, mul_assoc, m1, m2]
      push_cast
      ring

/-! ### blk5: pointwise bounds for the W arrays -/

private theorem blk5_reindex (K n : ℕ) (X : ℕ → ℝ) (hX : ∀ m, K ≤ m → X m = 0) :
    ∑ m ∈ Finset.range (n + 1), X m = ∑ m ∈ Finset.range K, if m ≤ n then X m else 0 := by
  have e1 : ∑ m ∈ Finset.range (n + 1), X m = ∑ m ∈ Finset.range (min (n + 1) K), X m := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left _ _))
    intro m hm hm'
    rw [Finset.mem_range] at hm hm'
    exact hX m (by omega)
  have e2 : ∑ m ∈ Finset.range K, (if m ≤ n then X m else 0) =
      ∑ m ∈ Finset.range (min (n + 1) K), (if m ≤ n then X m else 0) := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (min_le_right _ _))
    intro m hm hm'
    rw [Finset.mem_range] at hm hm'
    split_ifs with h
    · omega
    · rfl
  rw [e1, e2]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  split_ifs with h
  · rfl
  · omega

private theorem blk5_conv_reflect (A e : List ℕ) (n : ℕ) :
    convSpec (fun i => A.getD i 0) (fun j => e.getD j 0) n =
      ∑ m ∈ Finset.range (n + 1), A.getD (n - m) 0 * e.getD m 0 := by
  unfold convSpec
  have hr := Finset.sum_range_reflect (fun i => A.getD i 0 * e.getD (n - i) 0) (n + 1)
  rw [← hr]
  apply Finset.sum_congr rfl
  intro m hm
  have := Finset.mem_range.mp hm
  rw [show n + 1 - 1 - m = n - m by omega, show n - (n - m) = m by omega]

private theorem blk5_W_lo (bits K S : ℕ) (A e : List ℕ) (d : ℕ → ℕ) (μ : ℕ → ℝ)
    (he : e.length = K)
    (hfit : ∀ k, convSpec (fun i => A.getD i 0) (fun j => e.getD j 0) k < 2 ^ bits)
    (hA : ∀ j, j < 1200 → A.getD j 0 * 2 ^ S ≤ d j)
    (hμ : ∀ m, m < K → (e.getD m 0 : ℝ) ≤ μ m * 2 ^ 60)
    (n : ℕ) (hn : n < 1200) :
    ((convKronecker bits 1200 A e).getD n 0 : ℝ) * 2 ^ S ≤
      (∑ m ∈ Finset.range K, if m ≤ n then (d (n - m) : ℝ) * μ m else 0) * 2 ^ 60 := by
  rw [blk5_kron_getD bits 1200 A e hfit n hn, blk5_conv_reflect, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_mul,
    blk5_reindex K n (fun m => ((A.getD (n - m) 0 * e.getD m 0 : ℕ) : ℝ) * 2 ^ S)]
  · apply Finset.sum_le_sum
    intro m hm
    have hmK := Finset.mem_range.mp hm
    split_ifs with hmn
    · have h1 : ((A.getD (n - m) 0 : ℕ) : ℝ) * 2 ^ S ≤ (d (n - m) : ℝ) := by
        exact_mod_cast hA (n - m) (by omega)
      have h2 := hμ m hmK
      push_cast
      calc (A.getD (n - m) 0 : ℝ) * (e.getD m 0 : ℝ) * 2 ^ S
          = ((A.getD (n - m) 0 : ℝ) * 2 ^ S) * (e.getD m 0 : ℝ) := by ring
        _ ≤ (d (n - m) : ℝ) * (μ m * 2 ^ 60) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (d (n - m) : ℝ) * μ m * 2 ^ 60 := by ring
    · simp
  · intro m hm
    rw [blk5_getD_ge e m (by omega)]
    simp

private theorem blk5_W_hi (bits K S : ℕ) (A e : List ℕ) (d : ℕ → ℕ) (μ : ℕ → ℝ)
    (he : e.length = K)
    (hfit : ∀ k, convSpec (fun i => A.getD i 0) (fun j => e.getD j 0) k < 2 ^ bits)
    (hA : ∀ j, j < 1200 → d j ≤ A.getD j 0 * 2 ^ S)
    (hμ : ∀ m, m < K → μ m * 2 ^ 60 ≤ (e.getD m 0 : ℝ))
    (n : ℕ) (hn : n < 1200) :
    (∑ m ∈ Finset.range K, if m ≤ n then (d (n - m) : ℝ) * μ m else 0) * 2 ^ 60 ≤
      ((convKronecker bits 1200 A e).getD n 0 : ℝ) * 2 ^ S := by
  rw [blk5_kron_getD bits 1200 A e hfit n hn, blk5_conv_reflect, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_mul,
    blk5_reindex K n (fun m => ((A.getD (n - m) 0 * e.getD m 0 : ℕ) : ℝ) * 2 ^ S)]
  · apply Finset.sum_le_sum
    intro m hm
    have hmK := Finset.mem_range.mp hm
    split_ifs with hmn
    · have h1 : (d (n - m) : ℝ) ≤ ((A.getD (n - m) 0 : ℕ) : ℝ) * 2 ^ S := by
        exact_mod_cast hA (n - m) (by omega)
      have h2 := hμ m hmK
      push_cast
      calc (d (n - m) : ℝ) * μ m * 2 ^ 60 = (d (n - m) : ℝ) * (μ m * 2 ^ 60) := by ring
        _ ≤ (d (n - m) : ℝ) * (e.getD m 0 : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ ((A.getD (n - m) 0 : ℝ) * 2 ^ S) * (e.getD m 0 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = (A.getD (n - m) 0 : ℝ) * (e.getD m 0 : ℝ) * 2 ^ S := by ring
    · simp
  · intro m hm
    rw [blk5_getD_ge e m (by omega)]
    simp

/-- Combined pointwise bounds connecting W49_* / W48_* Nat arrays to W49Exact* / W48Exact*. -/
theorem W_exact_bounds :
    ∀ n : ℕ, n < N_bin →
      W49Exact0 n * ((2 : ℝ) ^ 60) ≤ (W49_0_hi.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ∧
      (W49_0_lo.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ≤ W49Exact0 n * ((2 : ℝ) ^ 60) ∧
      (W49_1mw_lo.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ≤ W49Exact1mw n * ((2 : ℝ) ^ 60) ∧
      (W48_b0.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ≤ W48ExactB0 n * ((2 : ℝ) ^ 60) ∧
      (W48_b1.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ≤ W48ExactB1 n * ((2 : ℝ) ^ 60) ∧
      (W48_b2.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ≤ W48ExactB2 n * ((2 : ℝ) ^ 60) := by
  intro n hn
  have hn' : n < 1200 := hn
  obtain ⟨hL48, hL49, hU49⟩ := blk5_LU_chain
  obtain ⟨hb49, hb48⟩ := bspline_moment_bounds
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, f14, f15, f16, f17, f18, f19⟩ := blk5_fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact blk5_W_hi 160 49 S48_shift U49List e49_0_hi (dConv 49) (fun m => muBSpline 49 0 m) rfl
      (blk5_fit_spec _ _ _ f14) hU49 (fun m hm => (hb49 m hm).2.1) n hn'
  · exact blk5_W_lo 160 49 S48_shift L49List e49_0_lo (dConv 49) (fun m => muBSpline 49 0 m) rfl
      (blk5_fit_spec _ _ _ f15) hL49 (fun m hm => (hb49 m hm).1) n hn'
  · exact blk5_W_lo 160 49 S48_shift L49List e49_1mw_lo (dConv 49)
      (fun m => muBSpline 49 0 m - muBSpline 49 1 m) rfl
      (blk5_fit_spec _ _ _ f16) hL49 (fun m hm => (hb49 m hm).2.2) n hn'
  · exact blk5_W_lo 128 48 S48_shift L48List e48_b0_lo (dConv 48)
      (fun m => muBSpline 48 0 m - 2 * muBSpline 48 1 m + muBSpline 48 2 m) rfl
      (blk5_fit_spec _ _ _ f17) hL48 (fun m hm => (hb48 m hm).1) n hn'
  · exact blk5_W_lo 128 48 S48_shift L48List e48_b1_lo (dConv 48)
      (fun m => 2 * muBSpline 48 1 m - 2 * muBSpline 48 2 m) rfl
      (blk5_fit_spec _ _ _ f18) hL48 (fun m hm => (hb48 m hm).2.1) n hn'
  · exact blk5_W_lo 128 48 S48_shift L48List e48_b2_lo (dConv 48) (fun m => muBSpline 48 2 m) rfl
      (blk5_fit_spec _ _ _ f19) hL48 (fun m hm => (hb48 m hm).2.2) n hn'

end
end Polymath246

