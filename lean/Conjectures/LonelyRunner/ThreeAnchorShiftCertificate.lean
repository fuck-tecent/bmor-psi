import Mathlib

open scoped Classical
noncomputable section

private def taArc : ZMod 401 → ZMod 401 → Finset (ZMod 401) := fun a s =>
  Finset.univ.filter (fun x : ZMod 401 => (a * (x - s)).val < 41)

private def taLo : (ZMod 401 → ℕ) → ℕ := fun f =>
  (Finset.univ : Finset (ZMod 401)).inf' ⟨0, Finset.mem_univ 0⟩ f

private def taScore : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → Fin 11 →
    ZMod 401 → ZMod 401 → ℕ := fun v i j k s t =>
  let U := taArc (v i) 0 ∪ taArc (v j) s ∪ taArc (v k) t
  123 - U.card + ∑ r : Fin 11, if r = i ∨ r = j ∨ r = k then 0 else
    taLo (fun h => (U ∩ taArc (v r) h).card)

private def taScan : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → Fin 11 → ℕ :=
  fun v i j k => taLo (fun s => taLo (fun t => taScore v i j k s t))

private def taSample : Fin 11 → ZMod 401 := ![8, 10, 20, 28, 41, 67, 69, 96, 112, 154, 173]

private def taPack (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * 1024 ^ i

private def taOnes (n : ℕ) : ℕ :=
  ((1 <<< (10 * n)) - 1) / 1023

private def taMark (n x : ℕ) : ℕ :=
  ((x &&& (512 * taOnes n)) >>> 9)

private def taRows (b : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ r => (r <<< 4010) + 1) b

private def taMiss (p : ℕ → ℕ) (v : ℕ) : ℕ :=
  p (v - 40) + (p (v + 361) - p (v + 1))

private def taMask (l b x : ℕ) : ℕ :=
  let e := taOnes (401 * b)
  if Nat.mod (67 * x) 401 < 41 then e else
    e - taMiss (fun q => taRows (min b (q - l))) (Nat.mod (112 * x) 401) *
      taMiss (fun q => taOnes (min 401 q)) (Nat.mod (173 * x) 401)

private def taSum (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k z => z + u k) n

private def taClip (n w : ℕ) : ℕ :=
  w - 511 * taOnes n - taMark n w

private def taExcess (n : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun h d => taClip n (512 * taOnes n + d + u (h + 41) - u h)) k

private def taMinimum (n : ℕ) (u : ℕ → ℕ) (inv : ℕ) : ℕ :=
  let f := fun k => u (Nat.mod (k * inv) 401)
  taSum f 41 - taExcess n f 401

private def taBlock (l b : ℕ) : ℕ :=
  let n := 401 * b
  let u := taMask l b
  let m := taMinimum n u
  123 * taOnes n - taSum u 401 +
    (m 351 + m 361 + m 381 + m 43 + m 313 + m 93 + m 330 + m 263)

private def taFlags (l b : ℕ) : ℕ :=
  let n := 401 * b
  taMark n (444 * taOnes n + taBlock l b)

private def taMem (i j x : ℕ) : ℕ :=
  if Nat.mod (67*x) 401 < 41 ∨ Nat.mod (112*x+401-i) 401 < 41 ∨
    Nat.mod (173*x+401-j) 401 < 41 then 1 else 0

private def taWin (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range 41, f (k+r)

private def taMinWin (f : ℕ → ℕ) : ℕ :=
  (Finset.range 401).inf' ⟨0, by simp⟩ (taWin f)

private def taUnion (s t : ZMod 401) : Finset (ZMod 401) :=
  taArc 67 0 ∪ taArc 112 s ∪ taArc 173 t

private theorem taGenLoLe (f : ZMod 401 → ℕ) (s : ZMod 401) : taLo f ≤ f s :=
  Finset.inf'_le f (Finset.mem_univ s)

private theorem taGenLoEq (f : ZMod 401 → ℕ) : ∃ s, taLo f = f s := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨0, Finset.mem_univ 0⟩ f
  exact ⟨s, hs⟩

private theorem taGenScanLe (v : Fin 11 → ZMod 401) (i j k : Fin 11) (s t : ZMod 401) :
    taScan v i j k ≤ taScore v i j k s t :=
  (taGenLoLe (fun u => taLo (taScore v i j k u)) s).trans (taGenLoLe (taScore v i j k s) t)

private theorem taGenScanEq (v : Fin 11 → ZMod 401) (i j k : Fin 11) :
    ∃ s t, taScore v i j k s t = taScan v i j k := by
  obtain ⟨s, hs⟩ := taGenLoEq (fun u => taLo (taScore v i j k u))
  obtain ⟨t, ht⟩ := taGenLoEq (taScore v i j k s)
  exact ⟨s, t, (hs.trans ht).symm⟩

private theorem taGenPrime : Nat.Prime 401 := by norm_num

private theorem taGenCard {a : ZMod 401} (ha : a ≠ 0) (s : ZMod 401) :
    (taArc a s).card ≤ 41 := by
  have hp : Fact (Nat.Prime 401) := ⟨taGenPrime⟩
  calc
    (taArc a s).card ≤ (Finset.range 41).card := by
      refine Finset.card_le_card_of_injOn (fun x : ZMod 401 => (a * (x - s)).val) ?_ ?_
      · intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x _ y _ h
        exact sub_left_inj.mp (mul_left_cancel₀ ha (ZMod.val_injective 401 h))
    _ = 41 := Finset.card_range _

private theorem taGeneral : (∀ (v : Fin 11 → ZMod 401) (i j k : Fin 11), (∀ r, v r ≠ 0) →
      i ≠ j → i ≠ k → j ≠ k →
      (50 < taScan v i j k ↔ ∀ s t : ZMod 401, 50 < taScore v i j k s t) ∧
      (taScan v i j k ≤ 50 → ∃ s t : ZMod 401, taScore v i j k s t = taScan v i j k) ∧
      (50 < taScan v i j k → ∀ h : Fin 11 → ZMod 401,
        ∃ x : ZMod 401, ∀ r : Fin 11, x ∉ taArc (v r) (h r))) := by
  intro v i j k hv hij hik hjk
  have allScores : 50 < taScan v i j k ↔ ∀ s t : ZMod 401, 50 < taScore v i j k s t := by
    refine ⟨fun h s t => lt_of_lt_of_le h (taGenScanLe v i j k s t), fun h => ?_⟩
    obtain ⟨s, t, he⟩ := taGenScanEq v i j k
    rw [← he]
    exact h s t
  refine ⟨allScores, fun _ => taGenScanEq v i j k, ?_⟩
  intro hscan h
  let B (r : Fin 11) := taArc (v r) (h r - h i)
  let U := taArc (v i) 0 ∪ B j ∪ B k
  let S := ({i, j, k} : Finset (Fin 11))ᶜ
  let F (r : Fin 11) := B r \ U
  let L (r : Fin 11) := taLo (fun z => (U ∩ taArc (v r) z).card)
  have hscore : 50 < 123 - U.card + ∑ r ∈ S, L r := by
    rw [← Fintype.sum_ite_mem]
    simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, ite_not]
    exact allScores.mp hscan (h j - h i) (h k - h i)
  have hS : S.card = 8 := by simp [S, Finset.card_compl, hij, hik, hjk]
  have hB (r : Fin 11) : (B r).card ≤ 41 := taGenCard (hv r) (h r - h i)
  have hU : U.card ≤ 123 := by
    calc
      U.card ≤ (taArc (v i) 0 ∪ B j).card + (B k).card := Finset.card_union_le _ _
      _ ≤ (41 + 41) + 41 := Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (taGenCard (hv i) 0) (hB j))) (hB k)
  have hFL (r : Fin 11) : (F r).card + L r ≤ 41 := by
    have hL : L r ≤ (U ∩ B r).card :=
      taGenLoLe (fun z => (U ∩ taArc (v r) z).card) (h r - h i)
    rw [Finset.inter_comm] at hL
    calc
      (F r).card + L r ≤ (F r).card + (B r ∩ U).card := Nat.add_le_add le_rfl hL
      _ = (B r).card := Finset.card_sdiff_add_card_inter (B r) U
      _ ≤ 41 := hB r
  have hsum : (∑ r ∈ S, (F r).card) + (∑ r ∈ S, L r) ≤ 328 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _r ∈ S, 41 := Finset.sum_le_sum fun r _ => hFL r
      _ = 328 := by simp [hS]
  have hsmall : (U ∪ S.biUnion F).card < (Finset.univ : Finset (ZMod 401)).card := by
    rw [Finset.card_univ, ZMod.card]
    have ha := Finset.card_union_le U (S.biUnion F)
    have hb := Finset.card_biUnion_le (s := S) (t := F)
    omega
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hyU : y ∉ U := fun hyu => hy (Finset.mem_union.mpr (.inl hyu))
  refine ⟨y + h i, fun r hr => ?_⟩
  have hyB : y ∈ B r := by
    simpa only [B, taArc, Finset.mem_filter, Finset.mem_univ, sub_sub_eq_add_sub] using hr
  have hrS : r ∈ S := by
    apply Finset.mem_compl.mpr
    intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    apply hyU
    simp only [U, Finset.mem_union]
    rcases he with e | e | e <;> rw [e] at hyB
    · exact .inl (.inl (by simpa [B] using hyB))
    · exact .inl (.inr hyB)
    · exact .inr hyB
  exact hy (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
    ⟨r, hrS, Finset.mem_sdiff.mpr ⟨hyB, hyU⟩⟩)))

private theorem taCombine (lower : ∀ s t : ZMod 401, 68 ≤ taScore taSample 5 8 10 s t)
    (exactScore : taScore taSample 5 8 10 253 249 = 68) : taScan taSample 5 8 10 = 68 := by
  obtain ⟨s, t, he⟩ := taGenScanEq taSample 5 8 10
  exact le_antisymm ((taGenScanLe taSample 5 8 10 253 249).trans_eq exactScore)
    ((lower s t).trans_eq he)

private theorem taOnes_eq (n : ℕ) : taOnes n = taPack n (fun _ => 1) := by
  simp only [taOnes, taPack, Nat.shiftLeft_eq, one_mul, pow_mul]
  rw [show (2 : ℕ) ^ 10 = 1024 by decide, ← geom_sum_mul_of_one_le (by decide : 1 ≤ (1024 : ℕ)) n]
  exact Nat.mul_div_cancel _ (by decide : 0 < 1023)

private theorem taDigit_head (n : ℕ) (f : ℕ → ℕ) :
    taPack (n + 1) f = f 0 + 1024 * taPack n (fun i => f (i + 1)) := by
  unfold taPack
  rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.add_comm, Finset.mul_sum]
  refine congrArg (f 0 + ·) (Finset.sum_congr rfl ?_)
  intro i _
  rw [pow_succ', Nat.mul_left_comm]

private theorem taDigit_shift (k a b : ℕ) :
    a &&& (2 ^ k * b) = 2 ^ k * ((a / 2 ^ k) &&& b) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have ht := Nat.land_bit (Nat.bodd a) (Nat.div2 a) false (2 ^ k * b)
    rw [Nat.bit_bodd_div2, Bool.and_false, Nat.bit_false, Nat.div2_val] at ht
    rw [pow_succ', Nat.mul_assoc, ht, ih, Nat.div_div_eq_div_mul, Nat.mul_assoc]

private theorem taDigit_land (a p q : ℕ) (ha : a < 1024) :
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

private theorem taDigit_mask (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < n → f i < 1024) :
    taPack n f &&& (512 * taPack n (fun _ => 1)) = 512 * taPack n (fun i => f i / 512) := by
  induction n generalizing f with
  | zero => simp [taPack]
  | succ n ih =>
    rw [taDigit_head, taDigit_head, taDigit_head, Nat.mul_add, Nat.mul_one,
        Nat.mul_left_comm 512 1024, taDigit_land _ _ _ (hf 0 (Nat.succ_pos n)),
        ih (fun i => f (i + 1)) (fun i hi => hf _ (Nat.succ_lt_succ hi)),
        Nat.mul_add, Nat.mul_left_comm 512 1024]

private theorem taMark_pack (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < n → f i < 1024) :
    taMark n (taPack n f) = taPack n (fun i => f i / 512) := by
  rw [taMark, taOnes_eq, taDigit_mask n f hf, Nat.shiftRight_eq_div_pow]
  exact Nat.mul_div_cancel_left _ (by decide : 0 < 512)

private theorem taPack_inj (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i, i < n → f i < 1024)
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

private theorem taP_add (n : ℕ) (f g : ℕ → ℕ) :
    taPack n f + taPack n g = taPack n (fun i => f i + g i) := by
  unfold taPack
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (Nat.add_mul (f i) (g i) (1024 ^ i)).symm

private theorem taP_sub (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i, i < n → g i ≤ f i) :
    taPack n f - taPack n g = taPack n (fun i => f i - g i) := by
  have hs : taPack n (fun i => f i - g i) + taPack n g = taPack n f := by
    rw [taP_add]
    unfold taPack
    refine Finset.sum_congr rfl ?_
    intro i hi
    dsimp only
    rw [Nat.sub_add_cancel (h i (Finset.mem_range.mp hi))]
  rw [← hs, Nat.add_sub_cancel]

private theorem taP_mul (n c : ℕ) (f : ℕ → ℕ) :
    c * taPack n f = taPack n (fun i => c * f i) := by
  unfold taPack
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (Nat.mul_assoc c (f i) (1024 ^ i)).symm

private theorem taP_const (n c : ℕ) :
    c * taOnes n = taPack n (fun _ => c) := by
  rw [taOnes_eq, taP_mul]
  simp only [Nat.mul_one]

private theorem taP_ext (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i, i < n → f i = g i) :
    taPack n f = taPack n g := by
  unfold taPack
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

private theorem taP_sum (n m : ℕ) (f : ℕ → ℕ → ℕ) :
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

private theorem taP_get (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < n → f i < 1024)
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

private theorem taM_rows (b : ℕ) :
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

private def taM_gap (a i : ℕ) : ℕ :=
  if Nat.mod (a + 401 - i) 401 < 41 then 0 else 1

private theorem taM_miss (l b a : ℕ) (w p : ℕ → ℕ) (hb : l + b ≤ 401)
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

private theorem taM_prod (b : ℕ) (f g : ℕ → ℕ) :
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

private theorem taMask_eq (l b x : ℕ) (hb : l + b ≤ 401) :
    taMask l b x = taPack (401*b) (fun i => taMem (l + i / 401) (Nat.mod i 401) x) := by
  simp only [taMask]
  split
  · rename_i h
    rw [taOnes_eq]
    exact taP_ext _ _ _ (fun i _ => by simp [taMem, h])
  · rename_i h
    have hr := taM_miss l b (112*x) (fun i => 1024 ^ (401 * i))
      (fun q => taRows (min b (q - l))) hb (fun _ => taM_rows _)
    have hc := taM_miss 0 401 (173*x) (fun j => 1024 ^ j)
      (fun q => taOnes (min 401 q)) (by decide) (fun q => by
        simp only [taOnes_eq, taPack, one_mul, Nat.sub_zero])
    simp only [Nat.zero_add] at hc
    rw [hr, hc, taOnes_eq, taM_prod b (fun i => taM_gap (112*x) (l+i)) (taM_gap (173*x)),
      taP_sub _ _ _ ?_]
    · apply taP_ext
      intro i _
      simp only [taM_gap, taMem, h, false_or]
      split_ifs <;> omega
    · intro i _
      unfold taM_gap
      split_ifs <;> decide

private def taSLo (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).inf' ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩ (taWin f)

private theorem taSLo_iff (f : ℕ → ℕ) (k m : ℕ) :
    m ≤ taSLo f k ↔ ∀ j, j ≤ k → m ≤ taWin f j := by
  unfold taSLo
  constructor
  · intro h j hj
    exact h.trans (Finset.inf'_le (taWin f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · intro h
    refine Finset.le_inf' _ _ ?_
    intro j hj
    exact h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

private theorem taSLo_le (f : ℕ → ℕ) (k : ℕ) : taSLo f k ≤ taWin f k :=
  (taSLo_iff f k _).mp le_rfl k le_rfl

private theorem taSLo_step (f : ℕ → ℕ) (k : ℕ) :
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

private theorem taSLo_end (f : ℕ → ℕ) (he : taWin f 401 = taWin f 0) :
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

private theorem taSWin_step (f : ℕ → ℕ) (k : ℕ) :
    taWin f (k + 1) + f k = taWin f k + f (k + 41) := by
  calc
    _ = (∑ r ∈ Finset.range 41, f (k + (r + 1))) + f (k + 0) := by
      rw [Nat.add_zero]
      refine congrArg (· + f k) (Finset.sum_congr rfl ?_)
      intro r _
      rw [Nat.add_assoc, Nat.add_comm 1 r]
    _ = _ := (Finset.sum_range_succ' (fun r => f (k + r)) 41).symm.trans
      (Finset.sum_range_succ (fun r => f (k + r)) 41)

private def taSD (f : ℕ → ℕ) (k : ℕ) : ℕ := taWin f k - taSLo f k

private theorem taSD_le (f : ℕ → ℕ) (hf : ∀ x, f x ≤ 1) (k : ℕ) :
    taSD f k ≤ 41 := by
  calc
    _ ≤ taWin f k := Nat.sub_le _ _
    _ ≤ ∑ _r ∈ Finset.range 41, (1 : ℕ) := Finset.sum_le_sum fun r _ => hf (k + r)
    _ = 41 := by simp

private theorem taSD_step (f : ℕ → ℕ) (k : ℕ) :
    taSD f k + f (k + 41) - f k = taSD f (k + 1) := by
  unfold taSD
  rw [taSLo_step]
  have h := taSWin_step f k
  have hl := taSLo_le f k
  omega

private theorem taSClip_pack (n : ℕ) (d x y : ℕ → ℕ)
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

private theorem taSExcess (n : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ i x, f i x ≤ 1) (k : ℕ) :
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

private theorem taMin_eq (n a : ℕ) (f : ℕ → ℕ → ℕ)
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


private theorem taWval (x : ℕ) : Nat.mod x 401 = (x : ZMod 401).val :=
  (ZMod.val_natCast 401 x).symm

private theorem taWdiff (x : ℕ) (y : ZMod 401) :
    Nat.mod (x + 401 - y.val) 401 = ((x : ZMod 401) - y).val := by
  have h : y.val ≤ x + 401 := y.val_lt.le.trans (Nat.le_add_left _ _)
  rw [taWval, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

private theorem taWmem (s t : ZMod 401) (x : ℕ) :
    taMem (112*s).val (173*t).val x = if (x : ZMod 401) ∈ taUnion s t then 1 else 0 := by
  rw [taMem, taWdiff, taWdiff, taWval]
  simp only [taUnion, taArc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, sub_zero, mul_sub, Nat.cast_mul, Nat.cast_ofNat, or_assoc]

private theorem taWcount (s t : ZMod 401) (n : ℕ) (f : ℕ → ℕ) (g : ZMod 401 → ℕ)
    (V : Finset (ZMod 401)) (hv : ∀ x, x ∈ V ↔ g x < n)
    (hg : ∀ r, r < n → g (f r) = r) (hf : ∀ x, (f (g x) : ZMod 401) = x) :
    (∑ r ∈ Finset.range n, taMem (112*s).val (173*t).val (f r)) = (taUnion s t ∩ V).card := by
  simp only [taWmem, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij' (fun r _ => (f r : ZMod 401)) (fun x _ => g x) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr, hu⟩ := Finset.mem_filter.mp hr
    have ht := Finset.mem_range.mp hr
    exact Finset.mem_inter.mpr ⟨hu, (hv _).mpr ((hg r ht).trans_lt ht)⟩
  · intro x hx
    obtain ⟨hu, hx⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hv x).mp hx), ?_⟩
    rw [hf]
    exact hu
  · intro r hr
    exact hg r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
  · intro x _
    exact hf x

private theorem taMem_card (s t : ZMod 401) :
    (∑ x ∈ Finset.range 401, taMem (112*s).val (173*t).val x) = (taUnion s t).card := by
  have h := taWcount s t 401 (fun x => x) ZMod.val Finset.univ
    (fun x => iff_of_true (Finset.mem_univ x) x.val_lt)
    (fun _ hx => ZMod.val_natCast_of_lt hx) (fun x => ZMod.natCast_zmod_val x)
  rw [Finset.inter_univ] at h
  exact h

private theorem taWwin (s t a : ZMod 401) (inv : ℕ) (hi : a * (inv : ZMod 401) = 1)
    (k : ℕ) :
    taWin (fun q => taMem (112*s).val (173*t).val (Nat.mod (q*inv) 401)) k =
      (taUnion s t ∩ taArc a (k * (inv : ZMod 401))).card := by
  refine taWcount s t 41 (fun r => Nat.mod ((k+r)*inv) 401)
    (fun x => (a * (x - k * (inv : ZMod 401))).val) _ ?_ ?_ ?_
  · intro x
    simp only [taArc, Finset.mem_filter, Finset.mem_univ, true_and]
  · intro r hr
    rw [taWval, ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_add,
      ← sub_mul, add_sub_cancel_left, mul_left_comm, hi, mul_one]
    exact ZMod.val_natCast_of_lt (hr.trans (by decide))
  · intro x
    rw [taWval, ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_add,
      ZMod.natCast_zmod_val, add_mul, mul_right_comm a, hi, one_mul, add_comm, sub_add_cancel]

private theorem taMin_card (s t a : ZMod 401) (inv : ℕ) (hi : a * (inv : ZMod 401) = 1) :
    taMinWin (fun k => taMem (112*s).val (173*t).val (Nat.mod (k*inv) 401)) =
      taLo (fun h => (taUnion s t ∩ taArc a h).card) := by
  let f := fun k => taMem (112*s).val (173*t).val (Nat.mod (k*inv) 401)
  let F := fun h => (taUnion s t ∩ taArc a h).card
  change taMinWin f = taLo F
  apply le_antisymm
  · obtain ⟨h, he⟩ := taGenLoEq F
    have hh : ((a * h).val : ZMod 401) * inv = h := by
      rw [ZMod.natCast_zmod_val, mul_right_comm, hi, one_mul]
    have hw : taWin f (a * h).val = F h := by
      exact (taWwin s t a inv hi _).trans (congrArg F hh)
    exact (Finset.inf'_le (taWin f) (Finset.mem_range.mpr (a * h).val_lt)).trans_eq
      (hw.trans he.symm)
  · unfold taMinWin
    refine Finset.le_inf' _ _ ?_
    intro k _
    exact (taGenLoLe F (k * (inv : ZMod 401))).trans_eq (taWwin s t a inv hi k).symm


private def taFee (i j a : ℕ) : ℕ :=
  taMinWin (fun k => taMem i j (Nat.mod (k*a) 401))

private def taVal (i j : ℕ) : ℕ :=
  123 - (∑ x ∈ Finset.range 401, taMem i j x) +
    (taFee i j 351 + taFee i j 361 + taFee i j 381 + taFee i j 43 +
      taFee i j 313 + taFee i j 93 + taFee i j 330 + taFee i j 263)

private theorem taScore_sum (F : ZMod 401 → ℕ) :
    (∑ r : Fin 11, if r = 5 ∨ r = 8 ∨ r = 10 then 0 else F (taSample r)) =
      F 8 + F 10 + F 20 + F 28 + F 41 + F 69 + F 96 + F 154 := by
  rewrite [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_eight]
  rfl

private def taScoreTerm (s t a : ZMod 401) : ℕ :=
  taLo (fun h => (taUnion s t ∩ taArc a h).card)

private theorem taScore_expand (s t : ZMod 401) :
    taScore taSample 5 8 10 s t = 123 - (taUnion s t).card +
      (taScoreTerm s t 8 + taScoreTerm s t 10 + taScoreTerm s t 20 + taScoreTerm s t 28 +
       taScoreTerm s t 41 + taScoreTerm s t 69 + taScoreTerm s t 96 + taScoreTerm s t 154) :=
  congrArg (fun n => 123 - (taUnion s t).card + n) (taScore_sum (taScoreTerm s t))

private theorem taVal_score (s t : ZMod 401) :
    taVal (112*s).val (173*t).val = taScore taSample 5 8 10 s t := by
  have h (a : ZMod 401) (inv : ℕ) (hi : a * (inv : ZMod 401) = 1) :
      taFee (112*s).val (173*t).val inv = taScoreTerm s t a :=
    taMin_card s t a inv hi
  rw [taVal, taMem_card, taScore_expand, h 8 351 (by decide), h 10 361 (by decide),
    h 20 381 (by decide), h 28 43 (by decide), h 41 313 (by decide),
    h 69 93 (by decide), h 96 330 (by decide), h 154 263 (by decide)]

private theorem taU_bound (s t : ZMod 401) : (taUnion s t).card ≤ 123 := by
  calc
    (taUnion s t).card ≤ (taArc 67 0 ∪ taArc 112 s).card + (taArc 173 t).card :=
      Finset.card_union_le _ _
    _ ≤ (41 + 41) + 41 := Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (taGenCard (a := 67) (by decide) 0)
        (taGenCard (a := 112) (by decide) s))) (taGenCard (a := 173) (by decide) t)

private theorem taScore_le (s t : ZMod 401) : taScore taSample 5 8 10 s t ≤ 451 := by
  have h (a : ZMod 401) (ha : a ≠ 0) : taScoreTerm s t a ≤ 41 :=
    (taGenLoLe (fun z => (taUnion s t ∩ taArc a z).card) 0).trans
      ((Finset.card_le_card Finset.inter_subset_right).trans (taGenCard ha 0))
  rw [taScore_expand]
  exact Nat.add_le_add (Nat.sub_le _ _)
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (h 8 (by decide)) (h 10 (by decide)))
        (h 20 (by decide))) (h 28 (by decide))) (h 41 (by decide))) (h 69 (by decide)))
          (h 96 (by decide))) (h 154 (by decide)))

private theorem taCoords (i j : ℕ) (hi : i < 401) (hj : j < 401) :
    ∃ s t : ZMod 401, (112*s).val = i ∧ (173*t).val = j := by
  refine ⟨111 * (i : ZMod 401), 51 * (j : ZMod 401), ?_, ?_⟩
  · rw [← mul_assoc, show (112 : ZMod 401) * 111 = 1 by decide, one_mul]
    exact ZMod.val_natCast_of_lt hi
  · rw [← mul_assoc, show (173 : ZMod 401) * 51 = 1 by decide, one_mul]
    exact ZMod.val_natCast_of_lt hj

private theorem taBlock_eq (l b : ℕ) (hb : l + b ≤ 401) :
    taBlock l b = taPack (401*b) (fun i => taVal (l + i / 401) (Nat.mod i 401)) := by
  let f := fun (i x : ℕ) => taMem (l + i / 401) (Nat.mod i 401) x
  have hf (i x : ℕ) : f i x ≤ 1 := by
    unfold f taMem
    split <;> decide
  have hu : taMask l b = fun x => taPack (401*b) (fun i => f i x) := by
    funext x
    exact taMask_eq l b x hb
  have hs : taSum (taMask l b) 401 =
      taPack (401*b) (fun i => ∑ x ∈ Finset.range 401, f i x) := by
    rw [hu]
    exact taP_sum (401*b) 401 f
  have hm (a : ℕ) : taMinimum (401*b) (taMask l b) a =
      taPack (401*b) (fun i => taFee (l + i / 401) (Nat.mod i 401) a) := by
    rw [hu]
    exact taMin_eq (401*b) a f hf
  have hle (i : ℕ) (hi : i < 401*b) : (∑ x ∈ Finset.range 401, f i x) ≤ 123 := by
    have hq : l + i / 401 < 401 := by omega
    obtain ⟨s, t, h₁, h₂⟩ := taCoords (l + i / 401) (Nat.mod i 401) hq
      (Nat.mod_lt i (by decide : 0 < 401))
    unfold f
    rw [← h₁, ← h₂, taMem_card]
    exact taU_bound s t
  dsimp only [taBlock]
  rw [taP_const, hs, taP_sub (401*b) (fun _ => 123)
    (fun i => ∑ x ∈ Finset.range 401, f i x) hle]
  simp only [hm, taP_add, taVal, f]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_0 : taFlags 0 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_26 : taFlags 26 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_52 : taFlags 52 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_78 : taFlags 78 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_104 : taFlags 104 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_130 : taFlags 130 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_156 : taFlags 156 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_182 : taFlags 182 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_208 : taFlags 208 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_234 : taFlags 234 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_260 : taFlags 260 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_286 : taFlags 286 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_312 : taFlags 312 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_338 : taFlags 338 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_364 : taFlags 364 26 = taOnes (401 * 26) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheck_390 : taFlags 390 11 = taOnes (401 * 11) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem taCheckExact : Nat.mod ((taBlock 260 26) >>> (10 * (6 * 401 + 170))) 1024 = 68 := by
  decide +kernel

private theorem taCovers (i : ℕ) (hi : i < 401) :
    ∃ l b : ℕ, l ≤ i ∧ i < l + b ∧ l + b ≤ 401 ∧ taFlags l b = taOnes (401*b) := by
  by_cases h0 : i < 26
  · exact ⟨0, 26, by omega, by omega, by decide, taCheck_0⟩
  by_cases h26 : i < 52
  · exact ⟨26, 26, by omega, by omega, by decide, taCheck_26⟩
  by_cases h52 : i < 78
  · exact ⟨52, 26, by omega, by omega, by decide, taCheck_52⟩
  by_cases h78 : i < 104
  · exact ⟨78, 26, by omega, by omega, by decide, taCheck_78⟩
  by_cases h104 : i < 130
  · exact ⟨104, 26, by omega, by omega, by decide, taCheck_104⟩
  by_cases h130 : i < 156
  · exact ⟨130, 26, by omega, by omega, by decide, taCheck_130⟩
  by_cases h156 : i < 182
  · exact ⟨156, 26, by omega, by omega, by decide, taCheck_156⟩
  by_cases h182 : i < 208
  · exact ⟨182, 26, by omega, by omega, by decide, taCheck_182⟩
  by_cases h208 : i < 234
  · exact ⟨208, 26, by omega, by omega, by decide, taCheck_208⟩
  by_cases h234 : i < 260
  · exact ⟨234, 26, by omega, by omega, by decide, taCheck_234⟩
  by_cases h260 : i < 286
  · exact ⟨260, 26, by omega, by omega, by decide, taCheck_260⟩
  by_cases h286 : i < 312
  · exact ⟨286, 26, by omega, by omega, by decide, taCheck_286⟩
  by_cases h312 : i < 338
  · exact ⟨312, 26, by omega, by omega, by decide, taCheck_312⟩
  by_cases h338 : i < 364
  · exact ⟨338, 26, by omega, by omega, by decide, taCheck_338⟩
  by_cases h364 : i < 390
  · exact ⟨364, 26, by omega, by omega, by decide, taCheck_364⟩
  exact ⟨390, 11, by omega, by omega, by decide, taCheck_390⟩

private theorem taFinish_bound (l b : ℕ) (hb : l + b ≤ 401) (i : ℕ) (hi : i < 401 * b) :
    taVal (l + i / 401) (Nat.mod i 401) ≤ 451 := by
  obtain ⟨s, t, hs, ht⟩ := taCoords (l + i / 401) (Nat.mod i 401)
    (by omega) (Nat.mod_lt i (by decide))
  rw [← hs, ← ht, taVal_score]
  exact taScore_le s t

private theorem taFinish_mark (l b : ℕ) (hb : l + b ≤ 401)
    (hflags : taFlags l b = taOnes (401 * b)) (i : ℕ) (hi : i < 401 * b) :
    68 ≤ taVal (l + i / 401) (Nat.mod i 401) := by
  let f := fun k => 444 + taVal (l + k / 401) (Nat.mod k 401)
  have hf : ∀ k, k < 401 * b → f k < 1024 := by
    intro k hk
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (taFinish_bound l b hb k hk) 444)
      (by decide)
  change taMark (401 * b) (444 * taOnes (401 * b) + taBlock l b) = _ at hflags
  rw [taP_const, taBlock_eq l b hb, taP_add, taMark_pack _ f hf, taOnes_eq] at hflags
  have hg : ∀ k, k < 401 * b → f k / 512 < 1024 := by
    intro k hk
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hf k hk)
  have he := taPack_inj (401 * b) (fun k => f k / 512) (fun _ => 1) hg
    (fun _ _ => by decide) hflags i hi
  change (444 + taVal (l + i / 401) (Nat.mod i 401)) / 512 = 1 at he
  omega

private theorem taLower (s t : ZMod 401) : 68 ≤ taScore taSample 5 8 10 s t := by
  rw [← taVal_score]
  let i := (112 * s).val
  let j := (173 * t).val
  have hj : j < 401 := ZMod.val_lt _
  obtain ⟨l, b, hl, hu, hb, hflags⟩ := taCovers i (ZMod.val_lt _)
  have hidx : j + 401 * (i - l) < 401 * b := by omega
  have hd : l + (j + 401 * (i - l)) / 401 = i := by omega
  have hm : Nat.mod (j + 401 * (i - l)) 401 = j :=
    Eq.trans (Nat.add_mul_mod_self_left _ _ _) (Nat.mod_eq_of_lt hj)
  have h := taFinish_mark l b hb hflags _ hidx
  rw [hd, hm] at h
  exact h

private theorem taFinish_get (l b : ℕ) (hb : l + b ≤ 401) (i : ℕ) (hi : i < 401 * b) :
    Nat.mod ((taBlock l b) >>> (10 * i)) 1024 =
      taVal (l + i / 401) (Nat.mod i 401) := by
  rw [taBlock_eq l b hb]
  refine taP_get (401 * b) (fun k => taVal (l + k / 401) (Nat.mod k 401)) ?_ i hi
  intro k hk
  exact Nat.lt_of_le_of_lt (taFinish_bound l b hb k hk) (by decide)

private theorem taFinish_param (l b i : ℕ) (s t : ZMod 401)
    (hb : l + b ≤ 401) (hi : i < 401 * b)
    (hs : (112 * s).val = l + i / 401) (ht : (173 * t).val = Nat.mod i 401)
    (h : Nat.mod ((taBlock l b) >>> (10 * i)) 1024 = 68) :
    taScore taSample 5 8 10 s t = 68 :=
  (taVal_score s t).symm.trans ((congrArg₂ taVal hs ht).trans
    ((taFinish_get l b hb i hi).symm.trans h))

private theorem taExact : taScore taSample 5 8 10 253 249 = 68 :=
  taFinish_param 260 26 (6 * 401 + 170) 253 249
    (by decide) (by decide) (by decide) (by decide) taCheckExact

private theorem taConclusion (taLower : ∀ s t : ZMod 401, 68 ≤ taScore taSample 5 8 10 s t)
    (taExact : taScore taSample 5 8 10 253 249 = 68) : (by
  classical
  exact
    let arc : ZMod 401 → ZMod 401 → Finset (ZMod 401) := fun a s =>
      Finset.univ.filter (fun x : ZMod 401 => (a * (x - s)).val < 41)
    let lo : (ZMod 401 → ℕ) → ℕ := fun f =>
      (Finset.univ : Finset (ZMod 401)).inf' ⟨0, Finset.mem_univ 0⟩ f
    let score : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → Fin 11 →
        ZMod 401 → ZMod 401 → ℕ := fun v i j k s t =>
      let U := arc (v i) 0 ∪ arc (v j) s ∪ arc (v k) t
      123 - U.card + ∑ r : Fin 11, if r = i ∨ r = j ∨ r = k then 0 else
        lo (fun h => (U ∩ arc (v r) h).card)
    let scan : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → Fin 11 → ℕ :=
      fun v i j k => lo (fun s => lo (fun t => score v i j k s t))
    let sample : Fin 11 → ZMod 401 := ![8, 10, 20, 28, 41, 67, 69, 96, 112, 154, 173]
    (∀ (v : Fin 11 → ZMod 401) (i j k : Fin 11), (∀ r, v r ≠ 0) →
      i ≠ j → i ≠ k → j ≠ k →
      (50 < scan v i j k ↔ ∀ s t : ZMod 401, 50 < score v i j k s t) ∧
      (scan v i j k ≤ 50 → ∃ s t : ZMod 401, score v i j k s t = scan v i j k) ∧
      (50 < scan v i j k → ∀ h : Fin 11 → ZMod 401,
        ∃ x : ZMod 401, ∀ r : Fin 11, x ∉ arc (v r) (h r))) ∧
    scan sample 5 8 10 = 68 ∧ score sample 5 8 10 253 249 = 68) := by
  intro arc _lo score scan sample
  have ha : arc = taArc := rfl
  have hs : score = taScore := rfl
  have hc : scan = taScan := rfl
  have hv : sample = taSample := rfl
  rw [hs, hc, ha, hv]
  exact ⟨taGeneral, taCombine taLower taExact, taExact⟩

theorem Conjectures.LonelyRunner.ThreeAnchorShiftCertificate : (by
  classical
  exact
    let arc : ZMod 401 → ZMod 401 → Finset (ZMod 401) := fun a s =>
      Finset.univ.filter (fun x : ZMod 401 => (a * (x - s)).val < 41)
    let lo : (ZMod 401 → ℕ) → ℕ := fun f =>
      (Finset.univ : Finset (ZMod 401)).inf' ⟨0, Finset.mem_univ 0⟩ f
    let score : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → Fin 11 →
        ZMod 401 → ZMod 401 → ℕ := fun v i j k s t =>
      let U := arc (v i) 0 ∪ arc (v j) s ∪ arc (v k) t
      123 - U.card + ∑ r : Fin 11, if r = i ∨ r = j ∨ r = k then 0 else
        lo (fun h => (U ∩ arc (v r) h).card)
    let scan : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → Fin 11 → ℕ :=
      fun v i j k => lo (fun s => lo (fun t => score v i j k s t))
    let sample : Fin 11 → ZMod 401 := ![8, 10, 20, 28, 41, 67, 69, 96, 112, 154, 173]
    (∀ (v : Fin 11 → ZMod 401) (i j k : Fin 11), (∀ r, v r ≠ 0) →
      i ≠ j → i ≠ k → j ≠ k →
      (50 < scan v i j k ↔ ∀ s t : ZMod 401, 50 < score v i j k s t) ∧
      (scan v i j k ≤ 50 → ∃ s t : ZMod 401, score v i j k s t = scan v i j k) ∧
      (50 < scan v i j k → ∀ h : Fin 11 → ZMod 401,
        ∃ x : ZMod 401, ∀ r : Fin 11, x ∉ arc (v r) (h r))) ∧
    scan sample 5 8 10 = 68 ∧ score sample 5 8 10 253 249 = 68) := by
  exact taConclusion taLower taExact

end
