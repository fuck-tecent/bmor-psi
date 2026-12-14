import Mathlib

open scoped Classical
noncomputable section

private def lcPhi : ℚ → ℚ := fun x => Int.fract x * (1 - Int.fract x)

private def lcValue : ℕ → ℤ → ℤ → ℤ → ℚ := fun p r s d =>
  let A : ℚ := 3 * (r : ℚ) / (p : ℚ)
  let θ : ℚ := ((r : ℚ) + (s : ℚ)) / 20
  1 / 2 + (lcPhi θ - lcPhi (θ + A)) / (2 * A * ((d : ℚ) - A))

private def lcRatios : ℕ → Finset ℚ := fun p =>
  ((Finset.Icc (-(p : ℤ)) (2 * (p : ℤ))).filter (fun r : ℤ =>
    let s := (3 * r - (p : ℤ)) / 2
    2 * s = 3 * r - (p : ℤ) ∧ ¬ (p : ℤ) ∣ r ∧ ¬ (p : ℤ) ∣ s ∧
      (3 : ℚ) / 4 < lcValue p r s 1)).image
    (fun r : ℤ => (r : ℚ) / (((3 * r - (p : ℤ)) / 2 : ℤ) : ℚ))

private def lcMultiplicity : ℕ → ℚ → ℕ := fun p z =>
  (((lcRatios p).product (lcRatios p)).filter
    (fun b : ℚ × ℚ => b.1 ≠ b.2 ∧ b.1 / b.2 = z)).card

private def lcJ : ℕ → ℤ → ℤ → ℚ := fun p v w =>
  let g : ℤ := (Nat.gcd v.natAbs w.natAbs : ℤ)
  let n : ℤ := (3 * v - 2 * w) / (p : ℤ)
  if n = 0 then 0 else
    let r := Int.sign n * (v / g)
    let s := Int.sign n * (w / g)
    lcValue p r s ((n.natAbs : ℤ) / g)

private def lcTerms : ℕ → ℕ → Bool → ℚ × ℚ × ℚ × ℚ := fun n₂ n₃ sharpen =>
  let b : ℚ := n₂
  let c : ℚ := n₃
  let K := 2 * b + 3 * c
  let P := (K ^ 2 - 4 * b - 9 * c) / 2
  let Z₂ := 2 * b * (b - 1)
  let Z₃ := 9 * c * (c - 1) / 2
  let Z₁ := P - Z₂ - Z₃
  let Jₛ := Z₁ + 3 * Z₂ / 4 + 2 * Z₃ / 3 -
    (if sharpen then 6 * b * (c - 2) / 8 else 0)
  let Mₛ := Z₁ / 2 + 5 * Z₂ / 16 + 7 * Z₃ / 27
  (K, P, Jₛ, Mₛ)

private def lcPick : ℕ → ℕ → ℕ → Bool → ℚ := fun p n₂ n₃ sharpen =>
  let (K, P, Jₛ, _) := lcTerms n₂ n₃ sharpen
  (K * (543 / 1900) / 2 - Jₛ / (p : ℚ)) / P

private def lcAdmissible : ℕ → ℕ → ℕ → Bool → Prop := fun p n₂ n₃ sharpen =>
  let x := lcPick p n₂ n₃ sharpen
  let K := (lcTerms n₂ n₃ sharpen).1
  0 < x ∧ x < 1 / 30 ∧ 1 / 10 < K * x

private def lcBudget : ℕ → ℕ → ℕ → Bool → ℚ := fun p n₂ n₃ sharpen =>
  let (K, P, Jₛ, Mₛ) := lcTerms n₂ n₃ sharpen
  let x := lcPick p n₂ n₃ sharpen
  (P * x ^ 2 + 2 * Jₛ * x / (p : ℚ) + 2 * Mₛ / (p : ℚ) ^ 2) /
    (K * x - 1 / 10)

private def lcRs401 : List ℤ :=
  [-17, -9, -1, 7, 15, 23, 29, 37, 45, 53, 61, 69, 75, 83, 91, 99, 107, 115, 121, 129, 137, 145, 153]

private def lcRs409 : List ℤ :=
  [-23, -15, -7, 1, 9, 17, 23, 31, 39, 47, 55, 63, 69, 77, 85, 93, 101, 109, 115, 123, 131, 139, 147]

private def lcQ (p : ℕ) (r : ℤ) : ℚ :=
  (r : ℚ) / (((3 * r - (p : ℤ)) / 2 : ℤ) : ℚ)

private def lcGood (p r : ℤ) : Bool :=
  let s := (3 * r - p) / 2
  let u := Int.emod (r + s) 20 * p
  let v := Int.emod ((r + s) * p + 60 * r) (20 * p)
  let c := 3 * r * (p - 3 * r)
  decide (2 * s = 3 * r - p ∧ Int.emod r p ≠ 0 ∧ Int.emod s p ≠ 0 ∧
    0 < c * (u * (20 * p - u) - v * (20 * p - v) - 200 * c))

private def lcChunk (p : ℕ) (a : ℤ) (n : ℕ) : List ℤ :=
  ((List.range n).map (fun i : ℕ => a + (i : ℤ))).filter (lcGood (p : ℤ))

private theorem lcCard401 : (lcRs401.map (lcQ 401)).toFinset.card = 23 := by
  decide +kernel

private theorem lcCard409 : (lcRs409.map (lcQ 409)).toFinset.card = 23 := by
  decide +kernel

private theorem lcPosTest (a b : ℚ) :
    3 / 4 < 1 / 2 + a / b ↔ 0 < b * (4 * a - b) := by
  have h : 3 / 4 < 1 / 2 + a / b ↔ 1 / 4 < a / b := by
    constructor <;> intro ha <;> linarith
  rw [h, mul_pos_iff]
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [lt_div_iff_of_neg hb]
    simp only [hb, not_lt.mpr hb.le, false_and, false_or, true_and]
    constructor <;> intro ha <;> linarith
  · rw [hb]
    norm_num
  · rw [lt_div_iff₀ hb]
    simp only [hb, not_lt.mpr hb.le, false_and, or_false, true_and]
    constructor <;> intro ha <;> linarith

private theorem lcGood_iff (p : ℕ) (hp : 0 < p) (r : ℤ) :
    lcGood (p : ℤ) r = true ↔
    let s := (3 * r - (p : ℤ)) / 2
    2 * s = 3 * r - (p : ℤ) ∧ ¬ (p : ℤ) ∣ r ∧ ¬ (p : ℤ) ∣ s ∧
      (3 : ℚ) / 4 < lcValue p r s 1 := by
  let s := (3 * r - (p : ℤ)) / 2
  let u := Int.emod (r + s) 20 * (p : ℤ)
  let v := Int.emod ((r + s) * (p : ℤ) + 60 * r) (20 * (p : ℤ))
  let c := 3 * r * ((p : ℤ) - 3 * r)
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hp
  have hu : Int.fract (((r : ℚ) + s) / 20) = (u : ℚ) / (20 * p) := by
    have h := Int.fract_div_intCast_eq_div_intCast_mod (k := ℚ) (m := r + s) (n := 20)
    simp only [Int.cast_add, Nat.cast_ofNat] at h
    rw [h]
    dsimp [u]
    rw [Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ hp'.ne']
    rfl
  have hv : Int.fract (((r : ℚ) + s) / 20 + 3 * r / p) = (v : ℚ) / (20 * p) := by
    have e : ((r : ℚ) + s) / 20 + 3 * r / p =
        ((((r + s) * (p : ℤ) + 60 * r : ℤ) : ℚ) / ((20 * p : ℕ) : ℚ)) := by
      push_cast
      field_simp
      ring
    rw [e, Int.fract_div_intCast_eq_div_intCast_mod]
    simp only [v, Nat.cast_mul, Nat.cast_ofNat]
    rfl
  have hmain : (3 : ℚ) / 4 < lcValue p r s 1 ↔
      0 < c * (u * (20 * (p : ℤ) - u) - v * (20 * (p : ℤ) - v) - 200 * c) := by
    dsimp only [lcValue, lcPhi]
    rw [Int.cast_one, hu, hv, lcPosTest]
    have hden : 0 < 50 * (p : ℚ) ^ 4 := by positivity
    rw [← Int.cast_pos (R := ℚ)]
    refine Iff.trans ?_ (div_pos_iff_of_pos_right hden)
    apply Iff.of_eq
    congr 1
    dsimp [c]
    push_cast
    field_simp
    ring
  simp only [lcGood, decide_eq_true_eq, Int.dvd_iff_emod_eq_zero]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl hmain.symm))

private theorem lcEnum (p : ℕ) (hp : 0 < p) :
    lcRatios p = ((lcChunk p (-(p : ℤ)) (3 * p + 1)).map (lcQ p)).toFinset := by
  ext q
  rw [lcRatios, Finset.mem_image, List.mem_toFinset, List.mem_map]
  apply exists_congr
  intro r
  rw [Finset.mem_filter, Finset.mem_Icc, lcChunk, List.mem_filter, List.mem_map, lcGood_iff p hp]
  refine and_congr (and_congr ?_ Iff.rfl) Iff.rfl
  simp only [List.mem_range]
  constructor
  · intro h
    exact ⟨(r + p).toNat, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

private theorem lcChunkJoin {p : ℕ} {a : ℤ} {m n : ℕ} {l₁ l₂ : List ℤ}
    (h₁ : lcChunk p a m = l₁) (h₂ : lcChunk p (a + m) n = l₂) :
    lcChunk p a (m + n) = l₁ ++ l₂ := by
  rw [← h₁, ← h₂]
  simp only [lcChunk, List.range_add, List.map_append, List.filter_append, List.map_map,
    Function.comp_def, Nat.cast_add, add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_0 : lcChunk 401 (-401) 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_1 : lcChunk 401 (-301) 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_2 : lcChunk 401 (-201) 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_3 : lcChunk 401 (-101) 100 = [-17, -9] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_4 : lcChunk 401 (-1) 100 = [-1, 7, 15, 23, 29, 37, 45, 53, 61, 69, 75, 83, 91] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_5 : lcChunk 401 99 100 = [99, 107, 115, 121, 129, 137, 145, 153] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_6 : lcChunk 401 199 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_7 : lcChunk 401 299 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_8 : lcChunk 401 399 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_9 : lcChunk 401 499 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_10 : lcChunk 401 599 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_11 : lcChunk 401 699 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart401_12 : lcChunk 401 799 4 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem lcRange401 : lcChunk 401 (-401) 1204 = lcRs401 := by
  have h := (lcChunkJoin lcPart401_0
    (lcChunkJoin lcPart401_1
    (lcChunkJoin lcPart401_2
    (lcChunkJoin lcPart401_3
    (lcChunkJoin lcPart401_4
    (lcChunkJoin lcPart401_5
    (lcChunkJoin lcPart401_6
    (lcChunkJoin lcPart401_7
    (lcChunkJoin lcPart401_8
    (lcChunkJoin lcPart401_9
    (lcChunkJoin lcPart401_10
    (lcChunkJoin lcPart401_11
    lcPart401_12))))))))))))
  exact h

private theorem lcRatios401_eq :
    lcRatios 401 = (lcRs401.map (lcQ 401)).toFinset := by
  have h := lcEnum 401 (by decide)
  change lcRatios 401 = ((lcChunk 401 (-401) 1204).map (lcQ 401)).toFinset at h
  rw [lcRange401] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_0 : lcChunk 409 (-409) 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_1 : lcChunk 409 (-309) 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_2 : lcChunk 409 (-209) 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_3 : lcChunk 409 (-109) 100 = [-23, -15] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_4 : lcChunk 409 (-9) 100 = [-7, 1, 9, 17, 23, 31, 39, 47, 55, 63, 69, 77, 85] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_5 : lcChunk 409 91 100 = [93, 101, 109, 115, 123, 131, 139, 147] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_6 : lcChunk 409 191 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_7 : lcChunk 409 291 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_8 : lcChunk 409 391 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_9 : lcChunk 409 491 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_10 : lcChunk 409 591 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_11 : lcChunk 409 691 100 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcPart409_12 : lcChunk 409 791 28 = [] := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem lcRange409 : lcChunk 409 (-409) 1228 = lcRs409 := by
  have h := (lcChunkJoin lcPart409_0
    (lcChunkJoin lcPart409_1
    (lcChunkJoin lcPart409_2
    (lcChunkJoin lcPart409_3
    (lcChunkJoin lcPart409_4
    (lcChunkJoin lcPart409_5
    (lcChunkJoin lcPart409_6
    (lcChunkJoin lcPart409_7
    (lcChunkJoin lcPart409_8
    (lcChunkJoin lcPart409_9
    (lcChunkJoin lcPart409_10
    (lcChunkJoin lcPart409_11
    lcPart409_12))))))))))))
  exact h

private theorem lcRatios409_eq :
    lcRatios 409 = (lcRs409.map (lcQ 409)).toFinset := by
  have h := lcEnum 409 (by decide)
  change lcRatios 409 = ((lcChunk 409 (-409) 1228).map (lcQ 409)).toFinset at h
  rw [lcRange409] at h
  exact h

private theorem lcCard : (lcRatios 401).card = 23 ∧ (lcRatios 409).card = 23 := by
  rw [lcRatios401_eq, lcRatios409_eq]
  exact ⟨lcCard401, lcCard409⟩

private def lcMScan : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, s => (!s.testBit x) && lcMScan xs (s ||| (1 <<< x))

private theorem lcMScan_sound (xs : List ℕ) (s : ℕ) (h : lcMScan xs s = true) :
    xs.Nodup ∧ ∀ y ∈ xs, s.testBit y = false := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    have hh : s.testBit x = false ∧ lcMScan xs (s ||| (1 <<< x)) = true := by
      simpa [lcMScan] using h
    obtain ⟨hd, ht⟩ := ih _ hh.2
    constructor
    · refine List.nodup_cons.mpr ⟨?_, hd⟩
      intro hx
      have hu := ht x hx
      rw [Nat.testBit_lor, Nat.shiftLeft_eq, one_mul] at hu
      simp at hu
    · intro y hy
      rcases List.mem_cons.mp hy with hxy | hy'
      · subst y
        exact hh.1
      · have hu := ht y hy'
        rw [Nat.testBit_lor] at hu
        cases e : s.testBit y with
        | false => rfl
        | true => simp [e] at hu

private def lcMPairs (l : List ℚ) : List (ℚ × ℚ) :=
  (l.product l).filter fun b => decide (b.1 ≠ b.2)

private def lcMKeys (l : List ℚ) (c : ℚ × ℚ → ℕ) (f : ℚ → ℕ → ℕ) : List ℕ :=
  (lcMPairs l).map fun b => f (b.1 / b.2) (c b)

private theorem lcMBound (p n : ℕ) (l : List ℚ) (c : ℚ × ℚ → ℕ) (f : ℚ → ℕ → ℕ)
    (hl : lcRatios p = l.toFinset) (hc : ∀ b, c b < n)
    (hs : lcMScan (lcMKeys l c f) 0 = true) (z : ℚ) : lcMultiplicity p z ≤ n := by
  have hd : ((lcMPairs l).map fun b => f (b.1 / b.2) (c b)).Nodup :=
    (lcMScan_sound _ _ hs).1
  unfold lcMultiplicity
  rw [hl]
  refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range n) c ?_ ?_)
    (Finset.card_range n).le
  · intro b _
    exact Finset.mem_range.mpr (hc b)
  · intro a ha b hb he
    obtain ⟨ha₀, ha₁, ha₂⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb₀, hb₁, hb₂⟩ := Finset.mem_filter.mp hb
    refine List.inj_on_of_nodup_map hd (x := a) ?_ (y := b) ?_ ?_
    · exact List.mem_filter.mpr ⟨List.mem_product.mpr
        (by simpa only [List.mem_toFinset] using Finset.mem_product.mp ha₀),
        decide_eq_true ha₁⟩
    · exact List.mem_filter.mpr ⟨List.mem_product.mpr
        (by simpa only [List.mem_toFinset] using Finset.mem_product.mp hb₀),
        decide_eq_true hb₁⟩
    · rw [ha₂, hb₂, he]

private def lcMColor (b : ℚ × ℚ) : ℕ :=
  if b.1 = lcQ 401 115 ∨ b.2 = lcQ 401 115 then 1 else 0

private def lcMHash401 (z : ℚ) (c : ℕ) : ℕ :=
  Nat.mod (z.num.natAbs * 12 + z.den + 1234 * c) 20011

private def lcMHash409 (z : ℚ) (_c : ℕ) : ℕ :=
  Nat.mod (z.num.natAbs * 91 + z.den) 16381

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lcMScan401 :
    lcMScan (lcMKeys (lcRs401.map (lcQ 401)) lcMColor lcMHash401) 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lcMScan409 :
    lcMScan (lcMKeys (lcRs409.map (lcQ 409)) (fun _ => 0) lcMHash409) 0 = true := by
  decide +kernel

private theorem lcMult : ∀ z : ℚ, lcMultiplicity 401 z ≤ 2 ∧ lcMultiplicity 409 z ≤ 1 := by
  intro z
  constructor
  · refine lcMBound 401 2 _ lcMColor lcMHash401 lcRatios401_eq ?_ lcMScan401 z
    intro b
    unfold lcMColor
    split <;> decide
  · exact lcMBound 409 1 _ (fun _ => 0) lcMHash409 lcRatios409_eq (fun _ => by decide)
      lcMScan409 z

private theorem lcPhiDiff (x a : ℚ) :
    |lcPhi x - lcPhi (x + a)| ≤ lcPhi a := by
  unfold lcPhi
  rcases Int.fract_add_eq_or x a with h | h
  · have hsum := sub_nonneg.mpr (Int.fract_add_eq_add_iff.mp h).le
    have ha := Int.fract_nonneg a
    rw [h, abs_le]
    constructor <;> linarith only [mul_nonneg ha (Int.fract_nonneg x), mul_nonneg ha hsum]
  · have hsum := sub_nonneg.mpr (Int.fract_add_eq_add_sub_one_iff.mp h)
    have ha := sub_nonneg.mpr (Int.fract_lt_one a).le
    have hx := sub_nonneg.mpr (Int.fract_lt_one x).le
    rw [h, abs_le]
    constructor <;> linarith only [mul_nonneg ha hx, mul_nonneg ha hsum]

private theorem lcPhiNeg (x : ℚ) : lcPhi (-x) = lcPhi x := by
  unfold lcPhi
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h]
    ring

private theorem lcPhiUpper (x : ℚ) : lcPhi x ≤ 1 / 4 := by
  unfold lcPhi
  linarith only [sq_nonneg (Int.fract x - 1 / 2)]

private theorem lcPhiLeSelf {x : ℚ} (hx : 0 ≤ x) : lcPhi x ≤ x := by
  rcases lt_or_ge x 1 with h | h
  · unfold lcPhi
    rw [Int.fract_eq_self.mpr ⟨hx, h⟩]
    linarith only [sq_nonneg x]
  · linarith only [lcPhiUpper x, h]

private theorem lcPhiLeft {D a : ℚ} (hd : 1 ≤ D) (ha : a ≤ D - a) :
    lcPhi a * D ≤ |a * (D - a)| := by
  have hD : 0 ≤ D := by linarith only [hd]
  rcases le_or_gt a 0 with h | h
  · have ht := lcPhiLeSelf (neg_nonneg.mpr h)
    rw [lcPhiNeg] at ht
    linarith only [mul_le_mul_of_nonneg_right ht hD, sq_nonneg a, neg_le_abs (a * (D - a))]
  rcases lt_or_ge a 1 with h1 | h1
  · unfold lcPhi
    rw [Int.fract_eq_self.mpr ⟨h.le, h1⟩]
    linarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hd), le_abs_self (a * (D - a))]
  · have hh : 0 ≤ D - a := h.le.trans ha
    linarith only [mul_le_mul_of_nonneg_right (lcPhiUpper a) hD,
      mul_le_mul_of_nonneg_right h1 hh, ha, hD, le_abs_self (a * (D - a))]

private theorem lcPhiBound {d : ℤ} (a : ℚ) (hd : 1 ≤ (d : ℚ)) :
    lcPhi a * (d : ℚ) ≤ |a * ((d : ℚ) - a)| := by
  rcases le_total a ((d : ℚ) - a) with h | h
  · exact lcPhiLeft hd h
  · have hp : lcPhi ((d : ℚ) - a) = lcPhi a := by
      unfold lcPhi
      rw [sub_eq_add_neg, Int.fract_intCast_add]
      exact lcPhiNeg a
    have h' := lcPhiLeft (a := (d : ℚ) - a) hd (by linarith only [h])
    rw [hp, sub_sub_cancel, mul_comm ((d : ℚ) - a)] at h'
    exact h'

private theorem lcQuotBound {D Y B : ℚ} (hD : 1 ≤ D)
    (hdiff : |Y| * D ≤ |B|) (hy : |Y| ≤ 1 / 4) :
    1 / 2 + Y / (2 * B) ≤ 1 ∧
      (3 / 4 < 1 / 2 + Y / (2 * B) → D < 2 ∧ |B| < 1 / 2) := by
  by_cases h : B = 0
  · subst B
    norm_num
  have hpos : 0 < |2 * B| := abs_pos.mpr (mul_ne_zero (by norm_num) h)
  have h2 : |2 * B| = 2 * |B| := by
    rw [abs_mul, abs_of_pos (show (0 : ℚ) < 2 by norm_num)]
  constructor
  · have hq : |Y / (2 * B)| ≤ 1 / 2 := by
      rw [abs_div, div_le_iff₀ hpos, h2]
      linarith only [hdiff, mul_le_mul_of_nonneg_left hD (abs_nonneg Y)]
    linarith only [hq, le_abs_self (Y / (2 * B))]
  · intro hq
    have h' : 1 / 4 < |Y / (2 * B)| := by
      linarith only [hq, le_abs_self (Y / (2 * B))]
    rw [abs_div, lt_div_iff₀ hpos, h2] at h'
    constructor
    · by_contra! hne
      linarith only [h', hdiff, mul_le_mul_of_nonneg_left hne (abs_nonneg Y)]
    · linarith only [h', hy]

private theorem lcValueBound {p : ℕ} {r s d : ℤ} (hp : 0 < p) (hd : 1 ≤ d) :
    lcValue p r s d ≤ 1 ∧
      ((3 : ℚ) / 4 < lcValue p r s d → d = 1 ∧ -(p : ℤ) ≤ r ∧ r ≤ 2 * (p : ℤ)) := by
  let a := 3 * (r : ℚ) / (p : ℚ)
  let x := ((r : ℚ) + (s : ℚ)) / 20
  have hdq : 1 ≤ (d : ℚ) := by exact_mod_cast hd
  have hdiff := lcPhiDiff x a
  have hscaled := (mul_le_mul_of_nonneg_right hdiff
    (show 0 ≤ (d : ℚ) by linarith only [hdq])).trans (lcPhiBound a hdq)
  have hbound := lcQuotBound hdq hscaled (hdiff.trans (lcPhiUpper a))
  have hval : lcValue p r s d =
      1 / 2 + (lcPhi x - lcPhi (x + a)) / (2 * (a * ((d : ℚ) - a))) := by
    rw [← mul_assoc]
    rfl
  rw [hval]
  refine ⟨hbound.1, fun hh => ?_⟩
  obtain ⟨hsmall, hprod⟩ := hbound.2 hh
  have hd2 : d < 2 := by exact_mod_cast hsmall
  have hd1 : d = 1 := by omega
  rw [hd1, Int.cast_one] at hprod
  have hneg := neg_le_abs (a * (1 - a))
  have hleft : -3 ≤ a := by linarith only [hprod, hneg, sq_nonneg a]
  have hright : a ≤ 6 := by linarith only [hprod, hneg, sq_nonneg (a - 1)]
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp
  have hl : -3 * (p : ℚ) ≤ 3 * (r : ℚ) := (le_div_iff₀ hpq).mp hleft
  have hr : 3 * (r : ℚ) ≤ 6 * (p : ℚ) := (div_le_iff₀ hpq).mp hright
  refine ⟨hd1, ?_, ?_⟩
  · exact_mod_cast (show -(p : ℚ) ≤ (r : ℚ) by linarith only [hl])
  · exact_mod_cast (show (r : ℚ) ≤ 2 * (p : ℚ) by linarith only [hr])

private theorem lcRecover {x n g : ℤ} (hn : n ≠ 0) (hx : g ∣ x) :
    (Int.sign n * g) * (Int.sign n * (x / g)) = x := by
  rw [mul_mul_mul_comm, Int.mul_ediv_cancel' hx]
  rcases lt_or_gt_of_ne hn with h | h
  · simp [Int.sign_eq_neg_one_of_neg h]
  · simp [Int.sign_eq_one_of_pos h]

private theorem lcValueRatios {p : ℕ} {v w r s d c : ℤ}
    (hp : 0 < p) (hd : 1 ≤ d) (hc : c ≠ 0)
    (hv : ¬ (p : ℤ) ∣ v) (hw : ¬ (p : ℤ) ∣ w)
    (hcr : c * r = v) (hcs : c * s = w)
    (heq : (p : ℤ) * (c * d) = 3 * v - 2 * w) :
    lcValue p r s d ≤ 1 ∧
      ((3 : ℚ) / 4 < lcValue p r s d → (v : ℚ) / (w : ℚ) ∈ lcRatios p) := by
  obtain ⟨hub, hbound⟩ := lcValueBound (r := r) (s := s) hp hd
  refine ⟨hub, fun hh => ?_⟩
  obtain ⟨hd1, hl, hr⟩ := hbound hh
  subst d
  have hlin : (p : ℤ) = 3 * r - 2 * s := by
    apply mul_left_cancel₀ hc
    calc
      c * (p : ℤ) = (p : ℤ) * (c * 1) := by ring
      _ = 3 * v - 2 * w := heq
      _ = c * (3 * r - 2 * s) := by
        rw [← hcr, ← hcs]
        ring
  have hs : (3 * r - (p : ℤ)) / 2 = s := by omega
  have hnr : ¬ (p : ℤ) ∣ r := by
    intro h
    apply hv
    rw [← hcr]
    exact dvd_mul_of_dvd_right h c
  have hns : ¬ (p : ℤ) ∣ s := by
    intro h
    apply hw
    rw [← hcs]
    exact dvd_mul_of_dvd_right h c
  unfold lcRatios
  refine Finset.mem_image.mpr ⟨r, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hr⟩, ?_⟩
    dsimp only
    rw [hs]
    exact ⟨by linarith only [hlin], hnr, hns, hh⟩
  · rw [hs, ← hcr, ← hcs, Int.cast_mul, Int.cast_mul]
    have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    exact (mul_div_mul_left (r : ℚ) (s : ℚ) hcq).symm

private theorem lcHigh {p : ℕ} {u v w : ℤ} (hp : p = 401 ∨ p = 409)
    (hu : ¬ (p : ℤ) ∣ u) (hv : (p : ℤ) ∣ v - 2 * u) (hw : (p : ℤ) ∣ w - 3 * u) :
    lcJ p v w ≤ 1 ∧ ((3 : ℚ) / 4 < lcJ p v w → (v : ℚ) / (w : ℚ) ∈ lcRatios p) := by
  let G := Nat.gcd v.natAbs w.natAbs
  let g : ℤ := G
  let n := (3 * v - 2 * w) / (p : ℤ)
  let d := (n.natAbs : ℤ) / g
  have hJ : lcJ p v w = if n = 0 then 0 else
      lcValue p (Int.sign n * (v / g)) (Int.sign n * (w / g)) d := rfl
  rw [hJ]
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    norm_num
  rw [ite_eq_right hn]
  have hprime : p.Prime := by
    rcases hp with rfl | rfl <;> norm_num
  have h2 : IsCoprime (p : ℤ) (2 : ℤ) := by
    rcases hp with rfl | rfl <;> decide
  have h3 : IsCoprime (p : ℤ) (3 : ℤ) := by
    rcases hp with rfl | rfl <;> decide
  have hvp : ¬ (p : ℤ) ∣ v := fun h =>
    hu (h2.dvd_of_dvd_mul_left ((dvd_sub_right h).mp hv))
  have hwp : ¬ (p : ℤ) ∣ w := fun h =>
    hu (h3.dvd_of_dvd_mul_left ((dvd_sub_right h).mp hw))
  have hpn : (p : ℤ) * n = 3 * v - 2 * w := by
    apply Int.mul_ediv_cancel'
    obtain ⟨a, ha⟩ := hv
    obtain ⟨b, hb⟩ := hw
    refine ⟨3 * a - 2 * b, ?_⟩
    linarith only [ha, hb]
  have hgv : g ∣ v := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgw : g ∣ w := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hpG : Nat.Coprime p G := by
    apply hprime.coprime_iff_not_dvd.mpr
    intro h
    exact hvp (dvd_trans (Int.natCast_dvd_natCast.mpr h) hgv)
  have hgn : g ∣ n := by
    apply hpG.isCoprime.symm.dvd_of_dvd_mul_left
    rw [hpn]
    exact dvd_sub (dvd_mul_of_dvd_right hgv 3) (dvd_mul_of_dvd_right hgw 2)
  have hgd : g * d = (n.natAbs : ℤ) := Int.mul_ediv_cancel' (Int.dvd_natAbs.mpr hgn)
  have hd : 1 ≤ d := by
    have hprod : 0 < g * d := by
      rw [hgd]
      exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr hn)
    have hpos : 0 < d := pos_of_mul_pos_right hprod (Int.natCast_nonneg G)
    omega
  have hcd : (Int.sign n * g) * d = n := by
    rw [mul_assoc, hgd, Int.sign_mul_natAbs]
  have hc : Int.sign n * g ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcd
    exact hn hcd.symm
  exact lcValueRatios hprime.pos hd hc hvp hwp (lcRecover hn hgv) (lcRecover hn hgw)
    (by rw [hcd, hpn])

private theorem lcComb
    (hMult : ∀ z : ℚ, lcMultiplicity 401 z ≤ 2 ∧ lcMultiplicity 409 z ≤ 1)
    (hHigh : ∀ {p : ℕ} {u v w : ℤ}, (p = 401 ∨ p = 409) → ¬ (p : ℤ) ∣ u →
      (p : ℤ) ∣ v - 2 * u → (p : ℤ) ∣ w - 3 * u →
      lcJ p v w ≤ 1 ∧ ((3 : ℚ) / 4 < lcJ p v w → (v : ℚ) / (w : ℚ) ∈ lcRatios p)) :
    ∀ (p n₂ n₃ : ℕ) (u : ℤ) (v : Fin n₂ → ℤ) (w : Fin n₃ → ℤ),
      (p = 401 ∨ p = 409) → 2 ≤ n₂ → 2 ≤ n₃ → ¬ (p : ℤ) ∣ u →
      (∀ i, (p : ℤ) ∣ v i - 2 * u) → (∀ j, (p : ℤ) ∣ w j - 3 * u) →
      Function.Injective (Sum.elim (fun i => (v i).natAbs) (fun j => (w j).natAbs)) →
      (∀ i j, (3 : ℚ) / 4 < lcJ p (v i) (w j) →
        (v i : ℚ) / (w j : ℚ) ∈ lcRatios p) ∧
      (∑ i, ∑ j, lcJ p (v i) (w j)) ≤
        (n₂ : ℚ) * (n₃ : ℚ) - (n₂ : ℚ) * ((n₃ : ℚ) - 2) / 8 := by
  intro p n₂ n₃ u v w hp h₂ _ hU hv hw hInj
  let J := fun i j => lcJ p (v i) (w j)
  let H := fun i j => (3 : ℚ) / 4 < J i j
  have hRatio (i : Fin n₂) (j : Fin n₃) :
      H i j → (v i : ℚ) / (w j : ℚ) ∈ lcRatios p :=
    (hHigh hp hU (hv i) (hw j)).2
  refine ⟨hRatio, ?_⟩
  have hNZ (i : Fin n₂) (j : Fin n₃) (h : H i j) :
      (v i : ℚ) ≠ 0 ∧ (w j : ℚ) ≠ 0 := by
    apply div_ne_zero_iff.mp
    have hm := hRatio i j h
    unfold lcRatios at hm
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hm
    have hd := (Finset.mem_filter.mp hr).2
    have hz {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : (b : ℚ) ≠ 0 := by
      apply Int.cast_ne_zero.mpr
      intro hb0
      apply hb
      rw [hb0]
      exact dvd_zero _
    rw [← he]
    exact div_ne_zero (hz hd.2.1) (hz hd.2.2.1)
  have hV : Function.Injective (fun i => (v i : ℚ)) := by
    intro i k he
    have e : v i = v k := Int.cast_inj.mp he
    exact Sum.inl.inj (@hInj (.inl i) (.inl k) (congrArg Int.natAbs e))
  have hW : Function.Injective (fun j => (w j : ℚ)) := by
    intro j l he
    have e : w j = w l := Int.cast_inj.mp he
    exact Sum.inr.inj (@hInj (.inr j) (.inr l) (congrArg Int.natAbs e))
  have hBound (z : ℚ) : lcMultiplicity p z ≤ 2 := by
    rcases hp with rfl | rfl
    · exact (hMult z).1
    · exact (hMult z).2.trans (by decide)
  have hCard (i k : Fin n₂) (hik : i ≠ k) :
      (Finset.univ.filter (fun j => H i j ∧ H k j)).card ≤ 2 := by
    refine le_trans ?_ (hBound ((v i : ℚ) / (v k : ℚ)))
    unfold lcMultiplicity
    refine Finset.card_le_card_of_injOn
      (fun j => ((v i : ℚ) / (w j : ℚ), (v k : ℚ) / (w j : ℚ))) ?_ ?_
    · intro j hj
      obtain ⟨hi, hk⟩ := (Finset.mem_filter.mp hj).2
      have hn := (hNZ i j hi).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hRatio i j hi, hRatio k j hk⟩,
          fun he => hik (hV ((div_left_inj₀ hn).mp he)),
          div_div_div_cancel_right₀ hn _ _⟩
    · intro j hj l _ he
      have hn := (hNZ i j (Finset.mem_filter.mp hj).2.1).1
      have hq : (v i : ℚ) / (w j : ℚ) = (v i : ℚ) / (w l : ℚ) :=
        congrArg Prod.fst he
      simp only [div_eq_mul_inv] at hq
      exact hW (inv_injective (mul_left_cancel₀ hn hq))
  let R := fun i => ∑ j, J i j
  have hPair (i k : Fin n₂) (hik : i ≠ k) :
      R i + R k ≤ 7 * (n₃ : ℚ) / 4 + 1 / 2 := by
    let S := Finset.univ.filter (fun j => H i j ∧ H k j)
    have hs : (S.card : ℚ) ≤ 2 := by
      have hc : S.card ≤ 2 := hCard i k hik
      exact_mod_cast hc
    change (∑ j, J i j) + (∑ j, J k j) ≤ _
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ j : Fin n₃, ((7 : ℚ) / 4 + if H i j ∧ H k j then 1 / 4 else 0) := by
        refine Finset.sum_le_sum ?_
        intro j _
        have hi : J i j ≤ 1 := (hHigh hp hU (hv i) (hw j)).1
        have hk : J k j ≤ 1 := (hHigh hp hU (hv k) (hw j)).1
        split
        · linarith only [hi, hk]
        · rename_i h
          rcases not_and_or.mp h with h | h
          · have hl : J i j ≤ 3 / 4 := le_of_not_gt h
            linarith only [hl, hk]
          · have hl : J k j ≤ 3 / 4 := le_of_not_gt h
            linarith only [hi, hl]
      _ = (n₃ : ℚ) * (7 / 4) + (S.card : ℚ) * (1 / 4) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp only [S, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by linarith only [hs]
  let : NeZero n₂ := ⟨by omega⟩
  let a : Fin n₂ := ⟨1, by omega⟩
  let σ := Equiv.addRight a
  have hShift (i : Fin n₂) : i ≠ σ i := by
    intro h
    have he : i + a = i := h.symm
    have ha : a = 0 := add_eq_left.mp he
    have h10 : (1 : ℕ) = 0 := congrArg Fin.val ha
    exact Nat.one_ne_zero h10
  have hSum : (∑ i, (R i + R (σ i))) ≤ ∑ _ : Fin n₂, (7 * (n₃ : ℚ) / 4 + 1 / 2) :=
    Finset.sum_le_sum fun i _ => hPair i (σ i) (hShift i)
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ R, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  change (∑ i, R i) ≤ _
  linarith only [hSum]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem lcBudgetAll : ∀ p b c : ℕ, b + c = 11 →
    ((p = 401 ∧ 4 ≤ b ∧ b ≤ 6) ∨ (p = 409 ∧ 4 ≤ b ∧ b ≤ 5)) →
    (∀ sharpen : Bool, lcAdmissible p b c sharpen) ∧
    lcBudget p b c false ≥ (543 : ℚ) / 1900 ∧ lcBudget p b c true < (543 : ℚ) / 1900 := by
  intro p b c hsum hrange
  have h : (p = 401 ∧ b = 4 ∧ c = 7) ∨ (p = 401 ∧ b = 5 ∧ c = 6) ∨
      (p = 401 ∧ b = 6 ∧ c = 5) ∨ (p = 409 ∧ b = 4 ∧ c = 7) ∨
      (p = 409 ∧ b = 5 ∧ c = 6) := by omega
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    constructor
    · intro sharpen
      cases sharpen <;> dsimp only [lcAdmissible] <;> decide +kernel
    · decide +kernel

theorem Conjectures.LonelyRunner.SmallPrimeCrossWeight : (by
  classical
  exact
    let φ : ℚ → ℚ := fun x => Int.fract x * (1 - Int.fract x)
    let value : ℕ → ℤ → ℤ → ℤ → ℚ := fun p r s d =>
      let A : ℚ := 3 * (r : ℚ) / (p : ℚ)
      let θ : ℚ := ((r : ℚ) + (s : ℚ)) / 20
      1 / 2 + (φ θ - φ (θ + A)) / (2 * A * ((d : ℚ) - A))
    let ratios : ℕ → Finset ℚ := fun p =>
      ((Finset.Icc (-(p : ℤ)) (2 * (p : ℤ))).filter (fun r : ℤ =>
        let s := (3 * r - (p : ℤ)) / 2
        2 * s = 3 * r - (p : ℤ) ∧ ¬ (p : ℤ) ∣ r ∧ ¬ (p : ℤ) ∣ s ∧
          (3 : ℚ) / 4 < value p r s 1)).image
        (fun r : ℤ => (r : ℚ) / (((3 * r - (p : ℤ)) / 2 : ℤ) : ℚ))
    let multiplicity : ℕ → ℚ → ℕ := fun p z =>
      (((ratios p).product (ratios p)).filter
        (fun b : ℚ × ℚ => b.1 ≠ b.2 ∧ b.1 / b.2 = z)).card
    let J : ℕ → ℤ → ℤ → ℚ := fun p v w =>
      let g : ℤ := (Nat.gcd v.natAbs w.natAbs : ℤ)
      let n : ℤ := (3 * v - 2 * w) / (p : ℤ)
      if n = 0 then 0 else
        let r := Int.sign n * (v / g)
        let s := Int.sign n * (w / g)
        value p r s ((n.natAbs : ℤ) / g)
    let terms : ℕ → ℕ → Bool → ℚ × ℚ × ℚ × ℚ := fun n₂ n₃ sharpen =>
      let b : ℚ := n₂
      let c : ℚ := n₃
      let K := 2 * b + 3 * c
      let P := (K ^ 2 - 4 * b - 9 * c) / 2
      let Z₂ := 2 * b * (b - 1)
      let Z₃ := 9 * c * (c - 1) / 2
      let Z₁ := P - Z₂ - Z₃
      let Jₛ := Z₁ + 3 * Z₂ / 4 + 2 * Z₃ / 3 -
        (if sharpen then 6 * b * (c - 2) / 8 else 0)
      let Mₛ := Z₁ / 2 + 5 * Z₂ / 16 + 7 * Z₃ / 27
      (K, P, Jₛ, Mₛ)
    let pick : ℕ → ℕ → ℕ → Bool → ℚ := fun p n₂ n₃ sharpen =>
      let (K, P, Jₛ, _) := terms n₂ n₃ sharpen
      (K * (543 / 1900) / 2 - Jₛ / (p : ℚ)) / P
    let admissible : ℕ → ℕ → ℕ → Bool → Prop := fun p n₂ n₃ sharpen =>
      let x := pick p n₂ n₃ sharpen
      let K := (terms n₂ n₃ sharpen).1
      0 < x ∧ x < 1 / 30 ∧ 1 / 10 < K * x
    let budget : ℕ → ℕ → ℕ → Bool → ℚ := fun p n₂ n₃ sharpen =>
      let (K, P, Jₛ, Mₛ) := terms n₂ n₃ sharpen
      let x := pick p n₂ n₃ sharpen
      (P * x ^ 2 + 2 * Jₛ * x / (p : ℚ) + 2 * Mₛ / (p : ℚ) ^ 2) /
        (K * x - 1 / 10)
    (ratios 401).card = 23 ∧ (ratios 409).card = 23 ∧
    (∀ z : ℚ, multiplicity 401 z ≤ 2 ∧ multiplicity 409 z ≤ 1) ∧
    (∀ (p n₂ n₃ : ℕ) (u : ℤ) (v : Fin n₂ → ℤ) (w : Fin n₃ → ℤ),
      (p = 401 ∨ p = 409) → 2 ≤ n₂ → 2 ≤ n₃ → ¬ (p : ℤ) ∣ u →
      (∀ i, (p : ℤ) ∣ v i - 2 * u) → (∀ j, (p : ℤ) ∣ w j - 3 * u) →
      Function.Injective (Sum.elim (fun i => (v i).natAbs) (fun j => (w j).natAbs)) →
      (∀ i j, (3 : ℚ) / 4 < J p (v i) (w j) →
        (v i : ℚ) / (w j : ℚ) ∈ ratios p) ∧
      (∑ i, ∑ j, J p (v i) (w j)) ≤
        (n₂ : ℚ) * (n₃ : ℚ) - (n₂ : ℚ) * ((n₃ : ℚ) - 2) / 8) ∧
    (∀ p b c : ℕ, b + c = 11 →
      ((p = 401 ∧ 4 ≤ b ∧ b ≤ 6) ∨ (p = 409 ∧ 4 ≤ b ∧ b ≤ 5)) →
      (∀ sharpen : Bool, admissible p b c sharpen) ∧
      budget p b c false ≥ (543 : ℚ) / 1900 ∧ budget p b c true < (543 : ℚ) / 1900)) := by
  exact ⟨lcCard.1, lcCard.2, lcMult, lcComb lcMult lcHigh, lcBudgetAll⟩

end
