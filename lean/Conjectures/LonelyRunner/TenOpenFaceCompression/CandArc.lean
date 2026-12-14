import Mathlib
namespace TFace.CandData

lemma cover {h B j : ℕ} (hh : 0 < h) (hj : j < h) :
    ∃ z < Nat.gcd B h, ∃ k : ℕ, (z + B*k) % h = j := by
  by_cases hl : Nat.gcd B h < h
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hl
    let g := Nat.gcd B h
    refine ⟨j % g, Nat.mod_lt _ (Nat.gcd_pos_of_pos_right B hh), m*(j/g), ?_⟩
    have he : B*m ≡ g [MOD h] := by
      show B*m % h = Nat.gcd B h % h
      rw [hm, Nat.mod_eq_of_lt hl]
    rw [← mul_assoc, ((Nat.ModEq.refl (j % g)).add (he.mul_right (j/g)) :
      (j % g + B * m * (j / g)) % h = (j % g + g * (j / g)) % h),
      Nat.mod_add_div, Nat.mod_eq_of_lt hj]
  · exact ⟨j,by omega,0,by simp [Nat.mod_eq_of_lt hj]⟩

private lemma fract_mod (c : ℤ) (n m : ℕ) (hm : 0 < m) :
    Int.fract ((c:ℚ) * (n % m:ℕ)/m) = Int.fract ((c:ℚ)*n/m) := by
  refine Int.fract_eq_fract.mpr ⟨-c * (n / m:ℕ), ?_⟩
  have he : ((n % m:ℕ):ℚ) + (m:ℚ)*(n / m:ℕ) = n := by
    exact_mod_cast Nat.mod_add_div n m
  have h0 : (m:ℚ) ≠ 0 := by positivity
  rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  rw [show ((n % m:ℕ):ℚ) = n - (m:ℚ)*(n / m:ℕ) from eq_sub_of_add_eq he]
  field_simp
  ring

lemma changePhase {h B a q u : ℕ} {s : ℤ} (φ : ℚ) (hh : 0<h) (hq : 0<q)
    (he : Int.fract ((B:ℚ)*a/h) = Int.fract ((s:ℚ)*u/q)) (z k : ℕ) :
    Int.fract (φ + (((z + B*k) % h:ℕ) : ℚ) * a / h) =
    Int.fract (Int.fract (φ + (z:ℚ)*a/h) + (s:ℚ)*(u*k % q:ℕ)/q) := by
  have hf := fract_mod (a:ℤ) (z+B*k) h hh
  rw [Int.cast_natCast, mul_comm (a:ℚ), mul_comm (a:ℚ)] at hf
  rw [Int.fract_fract_add, ← Int.fract_add_fract φ, hf, Int.fract_add_fract,
      ← Int.fract_add_fract (φ + (z:ℚ)*a/h), fract_mod s _ _ hq, Int.fract_add_fract]
  obtain ⟨t,ht⟩ := Int.fract_eq_fract.mp he
  refine Int.fract_eq_fract.mpr ⟨t*k, ?_⟩
  push_cast
  rw [← ht]
  ring
end TFace.CandData
namespace TFace.CandData

def cutGood (x : ℚ) : Prop := 1 / 20 < Int.fract x ∧ Int.fract x < 19 / 20

private lemma cutGood_neg (x : ℚ) : cutGood x ↔ cutGood (-x) := by
  unfold cutGood
  by_cases hx : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr hx, hx]
  · rw [Int.fract_neg hx]
    constructor <;> intro h <;> constructor <;> linarith

private lemma cutGood_shift (x : ℚ) :
    cutGood x ↔ ¬ Int.fract (x+1/20) ≤ 1/10 := by
  unfold cutGood
  rw [← Int.fract_fract_add, not_le]
  have a := Int.fract_nonneg x
  have b := Int.fract_lt_one x
  by_cases hx : Int.fract x < 19/20
  · have eq : ⌊Int.fract x + 1/20⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [show Int.fract (Int.fract x+1/20) = Int.fract x+1/20 by
      rw [Int.fract,eq,Int.cast_zero,sub_zero]]
    constructor
    · intro h
      linarith
    · intro h
      exact ⟨by linarith,hx⟩
  · have eq : ⌊Int.fract x + 1/20⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [show Int.fract (Int.fract x+1/20) = Int.fract x+1/20-1 by
      rw [Int.fract,eq,Int.cast_one]]
    constructor <;> intro h <;> exfalso <;> linarith

def phase0 (s : ℤ) (x : ℚ) := Int.fract ((if s < 0 then -x else x) + 1/20)

lemma cutGood_rot (s : ℤ) (x v : ℚ) :
    cutGood (x+s*v) ↔ ¬ Int.fract (phase0 s x + (s.natAbs:ℚ)*v) ≤ 1/10 := by
  unfold phase0
  rw [Int.fract_fract_add, ← Int.cast_natCast (R := ℚ), Int.natCast_natAbs]
  split
  · rename_i h
    rw [cutGood_neg,cutGood_shift,abs_of_neg h,Int.cast_neg]
    ring_nf
  · rename_i h
    rw [cutGood_shift, abs_of_nonneg (le_of_not_gt h)]
    ring_nf

lemma cutGood_interval {q m v : ℕ} (hm : 0 < m) (hv : v < q)
    (y : ℚ) (hy : 0 ≤ y) (hu : y < 1) :
    Int.fract (y + (m:ℚ)*((v:ℚ)/q)) ≤ 1/10 ↔
      ∃ n ∈ Finset.range (m+1),
        min q (⌈(q:ℚ)*((n:ℚ)-y)/m⌉ : ℤ).toNat ≤ v ∧
        v < min q (⌊(q:ℚ)*((n:ℚ)+1/10-y)/m⌋ + 1 : ℤ).toNat := by
  let t := y + (m:ℚ)*((v:ℚ)/q)
  have qm : 0 < (q:ℚ) := by exact_mod_cast (by omega : 0 < q)
  have mm : 0 < (m:ℚ) := by exact_mod_cast hm
  have tl : 0 ≤ t := by unfold t; positivity
  have th : t < (m:ℚ)+1 := by
    have hlt : (v:ℚ)/q < 1 := (div_lt_one qm).mpr (by exact_mod_cast hv)
    unfold t
    linarith [mul_lt_mul_of_pos_left hlt mm]
  have coord (n : ℕ) :
      (min q (⌈(q:ℚ)*((n:ℚ)-y)/m⌉ : ℤ).toNat ≤ v ∧
        v < min q (⌊(q:ℚ)*((n:ℚ)+1/10-y)/m⌋ + 1 : ℤ).toNat) ↔
      (n:ℚ) ≤ t ∧ t ≤ (n:ℚ)+1/10 := by
    have low (l : ℤ) : min q l.toNat ≤ v ↔ l ≤ (v:ℤ) := by omega
    have high (r : ℤ) : v < min q (r+1).toNat ↔ (v:ℤ) ≤ r := by omega
    rw [low,high,Int.ceil_le,Int.le_floor,Int.cast_natCast,div_le_iff₀ mm,le_div_iff₀ mm]
    unfold t
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ qm, ← le_sub_iff_add_le', div_le_iff₀ qm]
    constructor <;> intro h <;> constructor <;> linarith
  simp_rw [coord]
  change Int.fract t ≤ 1/10 ↔ _
  constructor
  · intro h
    have h0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr tl
    have h1 : ⌊t⌋ < (m:ℤ)+1 := Int.floor_lt.mpr (by push_cast; exact th)
    refine ⟨⌊t⌋.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [Int.fract] at h
    exact ⟨Int.floor_le _,by linarith⟩
  · rintro ⟨n,_,h,h'⟩
    have e : ⌊t⌋ = (n:ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact ⟨h,by linarith⟩)
    rw [Int.fract,e,Int.cast_natCast]
    linarith

end TFace.CandData

namespace TFace.CandData
open Finset

def ends (q : ℕ) (s : ℤ) (x : ℚ) : Finset ℕ :=
  (range (s.natAbs + 1)).image (fun n : ℕ =>
    (⌊(q:ℚ)*((n:ℚ)+1/10-phase0 s x)/(s.natAbs:ℚ)⌋ + 1).toNat)

lemma back {q l v : ℕ} {s : ℤ} {x : ℚ} (hm : 0 < s.natAbs)
    (hl : l ≤ v) (hv : v < q) (he : ∀ k ∈ ends q s x, k ≤ v → k ≤ l)
    (hg : cutGood (x + (s:ℚ)*v/q)) : cutGood (x + (s:ℚ)*l/q) := by
  have hy : 0 ≤ phase0 s x := Int.fract_nonneg _
  have hu : phase0 s x < 1 := Int.fract_lt_one _
  rw [mul_div_assoc,cutGood_rot,cutGood_interval hm hv _ hy hu] at hg
  rw [mul_div_assoc,cutGood_rot,cutGood_interval hm (lt_of_le_of_lt hl hv) _ hy hu]
  rintro ⟨n,hn,a,b⟩
  apply hg
  refine ⟨n,hn,a.trans hl,?_⟩
  have h := he _ (mem_image_of_mem _ hn)
  omega

def pool (q : ℕ) (R : Fin 10 → ℤ) (S : Finset (Fin 10)) (x : Fin 10 → ℚ) :=
  insert 0 ((S.biUnion fun i => ends q (R i) (x i)).filter fun t => t < q)

lemma pool_card (q : ℕ) (R : Fin 10 → ℤ) (S : Finset (Fin 10)) (x : Fin 10 → ℚ)
    (hr : ∀ i ∈ S, (R i).natAbs ≤ 60) : (pool q R S x).card ≤ 611 := by
  have hs : S.card ≤ 10 := by simpa using card_le_card (subset_univ S)
  have h : (S.biUnion fun i => ends q (R i) (x i)).card ≤ 610 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ S, (61:ℕ) := by
        apply sum_le_sum
        intro i hi
        apply card_image_le.trans
        rw [card_range]
        have := hr i hi
        omega
      _ ≤ 610 := by simp only [sum_const,smul_eq_mul]; omega
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_filter_le _ _).trans h))

lemma pool_ok {q v : ℕ} {R : Fin 10 → ℤ} {S : Finset (Fin 10)} {x : Fin 10 → ℚ}
    (hv : v < q) (hm : ∀ i ∈ S, 0 < (R i).natAbs)
    (hg : ∀ i ∈ S, cutGood (x i + (R i:ℚ)*v/q)) :
    ∃ l ∈ pool q R S x, l < q ∧ ∀ i ∈ S, cutGood (x i + (R i:ℚ)*l/q) := by
  let A := (pool q R S x).filter (· ≤ v)
  have ha : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,Nat.zero_le _⟩⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp (A.max'_mem ha)
  refine ⟨A.max' ha,h1,h2.trans_lt hv,?_⟩
  intro i hi
  apply back (hm i hi) h2 hv _ (hg i hi)
  intro k hk kv
  exact A.le_max' _ (mem_filter.mpr ⟨mem_insert_of_mem
    (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hk⟩,kv.trans_lt hv⟩),kv⟩)

end TFace.CandData
