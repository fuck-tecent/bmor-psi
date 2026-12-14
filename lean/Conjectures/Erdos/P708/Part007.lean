import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.Erdos.P708.Part000
import Conjectures.Erdos.P708.Part002
import Conjectures.Erdos.P708.Part006

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- VCore.lean
section
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}
def mass (L : ℝ → ℝ) (n : ℕ) := -L (density n)
def pc (n : ℕ) : ℝ := (below (n:ℝ)).card
def hs (n : ℕ) := harmonic (n:ℝ)
theorem one (D : LogRules L) : L 1 = 0 := by
  have h := D.mul (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
  rw [mul_one] at h
  linarith
theorem contrast (D : LogRules L) (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ L y - L x ∧ L y - L x ≤ (y-x)/x := by
  have h1 := D.tangent hx hy
  have h2 := D.tangent hy hx
  rw [sub_div,sub_div,div_self hy.ne',div_self hx.ne']
  constructor <;> linarith
theorem below_floor (x : ℝ) : below x = below (⌊x⌋₊:ℝ) := by
  unfold below
  rw [Nat.floor_natCast]
theorem below_step (n : ℕ) :
    below (n+1:ℕ) = if (n+1).Prime then insert (n+1) (below n) else below n := by
  unfold below
  rw [Nat.floor_natCast,Nat.floor_natCast,range_add_one,filter_insert]
theorem fresh (n : ℕ) : n+1 ∉ below n := by
  simp [below]
theorem step (D : LogRules L) (n : ℕ) :
    (n:ℝ) * (mass L (n+1) - mass L n) ≤ pc (n+1) - pc n ∧
    pc (n+1) - pc n ≤ ((n:ℝ)+1) * (mass L (n+1) - mass L n) ∧
    hs (n+1) - hs n ≤ mass L (n+1) - mass L n := by
  unfold mass pc hs harmonic
  rw [below_step,density]
  by_cases hp : (n+1).Prime
  · rw [ite_eq_left hp,ite_eq_left hp,card_insert_of_notMem (fresh n),sum_insert (fresh n)]
    push_cast
    have hu := density_pos (n+1)
    rw [density,ite_eq_left hp,Nat.cast_add,Nat.cast_one] at hu
    have hd := density_pos n
    have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from Nat.lt_of_succ_lt_succ hp.one_lt)
    let v := density n
    have hv : 0 < v := hd
    obtain ⟨h1,h2⟩ := contrast D hu hd
    have he1 : (v - (v-v/(n+1)))/v = 1/(n+1) := by field_simp; ring
    have he2 : (v - (v-v/(n+1)))/(v-v/(n+1)) = 1/n := by
      rw [div_eq_div_iff hu.ne' hn.ne']
      field_simp
      ring
    rw [he1] at h1
    rw [he2] at h2
    have hl := (div_le_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mp h1
    have hh := (le_div_iff₀ hn).mp h2
    constructor
    · linarith only [hh]
    constructor
    · linarith only [hl]
    · linarith only [h1]
  rw [ite_eq_right hp,ite_eq_right hp]
  simp
theorem harmonic_mass (D : LogRules L) (hle : x ≤ y) :
    harmonic y - harmonic x ≤ mass L ⌊y⌋₊ - mass L ⌊x⌋₊ := by
  have h : Monotone (fun n ↦ mass L n - hs n) :=
    monotone_nat_of_le_succ (by intro n; linarith [(step D n).2.2])
  have hh := h (Nat.floor_mono hle)
  unfold hs harmonic at *
  rw [below_floor x,below_floor y]
  linarith only [hh]
end
end Erdos708.ProductClock.Recip
end

-- VSmallCounts.lean
section
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
structure SmallCounts (L : ℝ → ℝ) : Prop where
  tiny : ∀ n : ℕ, 5 ≤ n → n < 300 → pc n * L n ≤ 126/100*n
  medium : ∀ n : ℕ, 300 ≤ n → n ≤ 30000 → pc n * L n ≤ 122/100*n
  start : pc 30000 * L 30000 ≤ 112/100*30000
  low : ∀ n : ℕ, 27 ≤ n → n ≤ 30000 → (n:ℝ) ≤ pc n * L n
end
end Erdos708.ProductClock.Recip
end

-- ElementaryPiFast.lean
section
namespace Erdos708.ElementaryPi
def factorial173 : ℕ := 36927733697396923753829554635211962404299715564140382424433649868278555214296659802052327860953228596413291334931704037143411082635200789592708437910693220744422451783693904122568819692138717826140678603271725989637483256524946200711557865266227200777205900363920166407372800000000000000000000000000000000000000000
theorem factorial173_eq : factorial173 = (173:ℕ).factorial := by decide +kernel
def divisorKey (n : ℕ) := if n ≤ 174 then (n-1).factorial else factorial173
def fastPrime (n : ℕ) : Bool := decide (2 ≤ n ∧ Nat.gcd n (divisorKey n) = 1)
private theorem divisorKey_eq (n : ℕ) : divisorKey n = (min 173 (n-1)).factorial := by
  unfold divisorKey
  split_ifs with hn
  · rw [min_eq_right (by omega)]
  · rw [min_eq_left (by omega),factorial173_eq]
private theorem not_dvd_fact_of_lt {p : ℕ} (hp : p.Prime) (m : ℕ) (h : m<p) :
    ¬ p ∣ m.factorial := by
  induction m with
  | zero => exact hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro hm
    rcases hp.dvd_mul.mp hm with hd | hd
    · exact (Nat.not_le.mpr h) (Nat.le_of_dvd (Nat.succ_pos _) hd)
    · exact ih (by omega) hd
theorem fastPrime_iff {n : ℕ} (hn : n ≤ 30001) : fastPrime n = true ↔ n.Prime := by
  rw [fastPrime, decide_eq_true_eq, divisorKey_eq]
  constructor
  · rintro ⟨h2,hg⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨h2,?_⟩
    intro d hd hsq hdv
    have h0 : 0 < d := by omega
    have h1 : d ≤ n-1 := by
      have hh := Nat.sqrt_lt_self h2
      omega
    have hs : Nat.sqrt 30001 < 174 := Nat.sqrt_lt.mpr (by decide +kernel)
    have hh : d ≤ 173 := by
      have := hsq.trans (Nat.sqrt_le_sqrt hn)
      omega
    have hdf : d ∣ (min 173 (n-1)).factorial := Nat.dvd_factorial h0 (le_min hh h1)
    have hz := Nat.dvd_gcd hdv hdf
    rw [hg] at hz
    have hle := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) hz
    omega
  · intro h
    have hmin : min 173 (n-1) < n := by
      have := min_le_right 173 (n-1)
      have := h.two_le
      omega
    exact ⟨h.two_le,h.coprime_iff_not_dvd.mpr (not_dvd_fact_of_lt h _ hmin)⟩
theorem count_fast {a b : ℕ} (hb : b ≤ 30001) :
    Nat.count (fun n ↦ fastPrime (a+n) = true) (b-a) =
      Nat.count (fun n ↦ (a+n).Prime) (b-a) := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext n
  simp only [Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨hn,(fastPrime_iff (by omega)).mp h⟩
  · rintro ⟨hn,h⟩
    exact ⟨hn,(fastPrime_iff (by omega)).mpr h⟩
set_option maxHeartbeats 4000000 in
theorem pi_fast_probe : Nat.count (fun j => fastPrime (29101+j)=true) 32 = 4 :=
  by decide +kernel
end Erdos708.ElementaryPi
end

-- ElementaryPiTable.lean
section
namespace Erdos708.ElementaryPi
open Nat
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def S : ℕ := Erdos708.Slim.S
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def lowLog (n : ℕ) : ℕ :=
  let k := n.log2
  Erdos708.Slim.lowLog n (2^k) + k*Erdos708.Slim.lowLog 2 1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def highLog (n : ℕ) : ℕ := lowLog n + 10000*(n.log2+1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def cuts : Array ℕ := #[5, 7, 11, 13, 17, 19, 23, 27, 30, 35, 40, 43, 47, 53, 59, 67,
  73, 79, 83, 89, 97, 103, 109, 113, 127, 139, 151, 163, 179, 193, 211, 229,
  251, 271, 283, 300, 313, 331, 349, 367, 383, 401, 421, 439, 461, 479, 499, 521,
  557, 593, 619, 647, 673, 709, 743, 787, 827, 877, 929, 983, 1039, 1093, 1153, 1223,
  1291, 1373, 1459, 1553, 1627, 1723, 1847, 1987, 2129, 2281, 2423, 2617, 2791, 2999, 3251, 3517,
  3779, 4057, 4363, 4721, 5099, 5519, 5981, 6473, 6997, 7591, 8269, 9007, 9787, 10657, 11681, 12757,
  13931, 15269, 16729, 18311, 20123, 22109, 24239, 26711, 29429, 30001]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def counts : Array ℕ := #[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18,
  20, 21, 22, 23, 24, 26, 28, 29, 30, 33, 35, 37, 40, 43, 46, 49,
  53, 57, 60, 62, 64, 66, 69, 72, 75, 78, 81, 84, 88, 91, 94, 97,
  101, 107, 113, 117, 121, 126, 131, 137, 143, 150, 157, 165, 174, 182, 190, 199,
  209, 219, 231, 244, 257, 268, 282, 299, 319, 338, 359, 379, 405, 429, 457, 490,
  525, 559, 595, 635, 680, 728, 781, 839, 899, 964, 1036, 1118, 1206, 1299, 1401, 1521,
  1646, 1781, 1933, 2098, 2275, 2477, 2696, 2929, 3197, 3245]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def cut (i : ℕ) : ℕ := cuts[i]?.getD 0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def cnt (i : ℕ) : ℕ := counts[i]?.getD 0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def countBefore (n : ℕ) := Nat.primeCounting' n
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def Good (i : ℕ) : Prop :=
  cut i < cut (i+1) ∧
  cnt (i+1) = cnt i + Nat.count (fun n => fastPrime (cut i + n) = true) (cut (i+1)-cut i) ∧
  (cut i < 300 → cut (i+1) ≤ 300) ∧
  cnt (i+1) * highLog (cut i) * 100 ≤
    S * (cut i) * (if cut i < 300 then 126 else 122) ∧
  (27 ≤ cut i → (cnt i + if fastPrime (cut i) = true then 1 else 0) * lowLog (cut (i+1))
      ≥ S * cut (i+1)) ∧
  (cut i < 27 → cut (i+1) ≤ 27)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
instance (i : ℕ) : Decidable (Good i) := by unfold Good; infer_instance
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page0 : ∀ j : Fin 3, Good (0 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page3 : ∀ j : Fin 3, Good (3 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page6 : ∀ j : Fin 3, Good (6 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page9 : ∀ j : Fin 3, Good (9 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page12 : ∀ j : Fin 3, Good (12 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page15 : ∀ j : Fin 3, Good (15 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page18 : ∀ j : Fin 3, Good (18 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page21 : ∀ j : Fin 3, Good (21 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page24 : ∀ j : Fin 3, Good (24 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page27 : ∀ j : Fin 3, Good (27 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page30 : ∀ j : Fin 3, Good (30 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page33 : ∀ j : Fin 3, Good (33 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page36 : ∀ j : Fin 3, Good (36 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page39 : ∀ j : Fin 3, Good (39 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page42 : ∀ j : Fin 3, Good (42 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page45 : ∀ j : Fin 3, Good (45 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page48 : ∀ j : Fin 3, Good (48 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page51 : ∀ j : Fin 3, Good (51 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page54 : ∀ j : Fin 3, Good (54 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page57 : ∀ j : Fin 3, Good (57 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page60 : ∀ j : Fin 3, Good (60 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page63 : ∀ j : Fin 3, Good (63 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page66 : ∀ j : Fin 3, Good (66 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page69 : ∀ j : Fin 3, Good (69 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page72 : ∀ j : Fin 3, Good (72 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page75 : ∀ j : Fin 3, Good (75 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page78 : ∀ j : Fin 3, Good (78 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page81 : ∀ j : Fin 3, Good (81 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page84 : ∀ j : Fin 3, Good (84 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page87 : ∀ j : Fin 3, Good (87 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page90 : ∀ j : Fin 3, Good (90 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page93 : ∀ j : Fin 3, Good (93 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page96 : ∀ j : Fin 3, Good (96 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page99 : ∀ j : Fin 3, Good (99 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem page102 : ∀ j : Fin 3, Good (102 + j.val) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem good {i : ℕ} (hi : i < 105) : Good i := by
  by_cases h0 : i < 3
  · have he : 0 + (i-0) = i := by omega
    simpa only [he] using page0 ⟨i-0,by omega⟩
  by_cases h3 : i < 6
  · have he : 3 + (i-3) = i := by omega
    simpa only [he] using page3 ⟨i-3,by omega⟩
  by_cases h6 : i < 9
  · have he : 6 + (i-6) = i := by omega
    simpa only [he] using page6 ⟨i-6,by omega⟩
  by_cases h9 : i < 12
  · have he : 9 + (i-9) = i := by omega
    simpa only [he] using page9 ⟨i-9,by omega⟩
  by_cases h12 : i < 15
  · have he : 12 + (i-12) = i := by omega
    simpa only [he] using page12 ⟨i-12,by omega⟩
  by_cases h15 : i < 18
  · have he : 15 + (i-15) = i := by omega
    simpa only [he] using page15 ⟨i-15,by omega⟩
  by_cases h18 : i < 21
  · have he : 18 + (i-18) = i := by omega
    simpa only [he] using page18 ⟨i-18,by omega⟩
  by_cases h21 : i < 24
  · have he : 21 + (i-21) = i := by omega
    simpa only [he] using page21 ⟨i-21,by omega⟩
  by_cases h24 : i < 27
  · have he : 24 + (i-24) = i := by omega
    simpa only [he] using page24 ⟨i-24,by omega⟩
  by_cases h27 : i < 30
  · have he : 27 + (i-27) = i := by omega
    simpa only [he] using page27 ⟨i-27,by omega⟩
  by_cases h30 : i < 33
  · have he : 30 + (i-30) = i := by omega
    simpa only [he] using page30 ⟨i-30,by omega⟩
  by_cases h33 : i < 36
  · have he : 33 + (i-33) = i := by omega
    simpa only [he] using page33 ⟨i-33,by omega⟩
  by_cases h36 : i < 39
  · have he : 36 + (i-36) = i := by omega
    simpa only [he] using page36 ⟨i-36,by omega⟩
  by_cases h39 : i < 42
  · have he : 39 + (i-39) = i := by omega
    simpa only [he] using page39 ⟨i-39,by omega⟩
  by_cases h42 : i < 45
  · have he : 42 + (i-42) = i := by omega
    simpa only [he] using page42 ⟨i-42,by omega⟩
  by_cases h45 : i < 48
  · have he : 45 + (i-45) = i := by omega
    simpa only [he] using page45 ⟨i-45,by omega⟩
  by_cases h48 : i < 51
  · have he : 48 + (i-48) = i := by omega
    simpa only [he] using page48 ⟨i-48,by omega⟩
  by_cases h51 : i < 54
  · have he : 51 + (i-51) = i := by omega
    simpa only [he] using page51 ⟨i-51,by omega⟩
  by_cases h54 : i < 57
  · have he : 54 + (i-54) = i := by omega
    simpa only [he] using page54 ⟨i-54,by omega⟩
  by_cases h57 : i < 60
  · have he : 57 + (i-57) = i := by omega
    simpa only [he] using page57 ⟨i-57,by omega⟩
  by_cases h60 : i < 63
  · have he : 60 + (i-60) = i := by omega
    simpa only [he] using page60 ⟨i-60,by omega⟩
  by_cases h63 : i < 66
  · have he : 63 + (i-63) = i := by omega
    simpa only [he] using page63 ⟨i-63,by omega⟩
  by_cases h66 : i < 69
  · have he : 66 + (i-66) = i := by omega
    simpa only [he] using page66 ⟨i-66,by omega⟩
  by_cases h69 : i < 72
  · have he : 69 + (i-69) = i := by omega
    simpa only [he] using page69 ⟨i-69,by omega⟩
  by_cases h72 : i < 75
  · have he : 72 + (i-72) = i := by omega
    simpa only [he] using page72 ⟨i-72,by omega⟩
  by_cases h75 : i < 78
  · have he : 75 + (i-75) = i := by omega
    simpa only [he] using page75 ⟨i-75,by omega⟩
  by_cases h78 : i < 81
  · have he : 78 + (i-78) = i := by omega
    simpa only [he] using page78 ⟨i-78,by omega⟩
  by_cases h81 : i < 84
  · have he : 81 + (i-81) = i := by omega
    simpa only [he] using page81 ⟨i-81,by omega⟩
  by_cases h84 : i < 87
  · have he : 84 + (i-84) = i := by omega
    simpa only [he] using page84 ⟨i-84,by omega⟩
  by_cases h87 : i < 90
  · have he : 87 + (i-87) = i := by omega
    simpa only [he] using page87 ⟨i-87,by omega⟩
  by_cases h90 : i < 93
  · have he : 90 + (i-90) = i := by omega
    simpa only [he] using page90 ⟨i-90,by omega⟩
  by_cases h93 : i < 96
  · have he : 93 + (i-93) = i := by omega
    simpa only [he] using page93 ⟨i-93,by omega⟩
  by_cases h96 : i < 99
  · have he : 96 + (i-96) = i := by omega
    simpa only [he] using page96 ⟨i-96,by omega⟩
  by_cases h99 : i < 102
  · have he : 99 + (i-99) = i := by omega
    simpa only [he] using page99 ⟨i-99,by omega⟩
  have he : 102 + (i-102) = i := by omega
  simpa only [he] using page102 ⟨i-102,by omega⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cut_zero : cut 0 = 5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cut_last : cut 105 = 30001 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cut_le_last {i : ℕ} (hi : i ≤ 105) : cut i ≤ 30001 :=
  (show ∀ j : Fin 106, cut j.val ≤ 30001 from by decide +kernel) ⟨i,by omega⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem last_cnt : cnt 105 = 3245 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem last_ratio : 1000 * cnt 105 * highLog 30000 ≤ 1120 * 30000 * S := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem exact_count {i : ℕ} (hi : i ≤ 105) : cnt i = countBefore (cut i) := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have h := good (show i < 105 by omega)
    have hstep := h.2.1
    have hinc := h.1
    have hcut : cut (i+1) = cut i + (cut (i+1) - cut i) := by omega
    rw [hstep, ih (by omega), count_fast (cut_le_last (by omega))]
    unfold countBefore Nat.primeCounting'
    rw [← Nat.count_add]
    exact congrArg (Nat.count Nat.Prime) hcut.symm
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cover_aux {n i : ℕ} (hi : i ≤ 105) (hn : 5 ≤ n) (hni : n < cut i) :
    ∃ j < i, cut j ≤ n ∧ n < cut (j+1) := by
  induction i with
  | zero => rw [cut_zero] at hni; omega
  | succ i ih =>
    by_cases h : n < cut i
    · obtain ⟨j,hj,a,b⟩ := ih (by omega) h
      exact ⟨j,by omega,a,b⟩
    · exact ⟨i,by omega,by omega,hni⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cover {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 30000) :
    ∃ i < 105, cut i ≤ n ∧ n < cut (i+1) :=
  cover_aux le_rfl hn (by rw [cut_last]; omega)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem pi_30000 : Nat.primeCounting 30000 = 3245 := by
  simpa [countBefore,Nat.primeCounting,cut_last,last_cnt] using (exact_count (i := 105) le_rfl).symm
end Erdos708.ElementaryPi
end

-- ElementaryPiBounds.lean
section
namespace Erdos708.ElementaryPi
structure LogFacts (L : ℝ → ℝ) : Prop where
  lower : ∀ n : ℕ, 5 ≤ n → n ≤ 30001 → (lowLog n:ℝ)/S ≤ L n
  upper : ∀ n : ℕ, 5 ≤ n → n ≤ 30001 → L n ≤ (highLog n:ℝ)/S
  ratio : ∀ a b : ℕ, 5 ≤ a → a ≤ b → L b / b ≤ L a / a
private theorem cut_bounds {i : ℕ} (hi : i ≤ 105) : 5 ≤ cut i ∧ cut i ≤ 30001 := by
  have mono : ∀ {a b : ℕ}, a ≤ b → b ≤ 105 → cut a ≤ cut b := by
    intro a b hab hcap
    induction b with
    | zero =>
      have he : a = 0 := by omega
      rw [he]
    | succ b ih =>
      by_cases hh : a ≤ b
      · exact (ih hh (by omega)).trans (good (show b < 105 by omega)).1.le
      · have : a = b+1 := by omega
        rw [this]
  exact ⟨cut_zero ▸ mono (Nat.zero_le i) hi, cut_last ▸ mono hi le_rfl⟩
theorem pi_upper {L : ℝ → ℝ} (H : LogFacts L) {n : ℕ}
    (hn : 5 ≤ n) (hm : n ≤ 30000) :
    (n.primeCounting:ℝ) * (L n / n) ≤ (if n < 300 then 126/100 else 122/100 : ℝ) := by
  obtain ⟨i,hi,hlo,hhi⟩ := cover hn hm
  let a := cut i
  let b := cut (i+1)
  have h := good hi
  obtain ⟨ha1,ha2⟩ := cut_bounds hi.le
  have hN0 : 0 ≤ L n := (by positivity : 0 ≤ (lowLog n:ℝ)/S).trans (H.lower n hn (by omega))
  have hpc : n.primeCounting ≤ cnt (i+1) := by
    rw [exact_count (by omega), countBefore, Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.monotone_primeCounting' (by omega)
  have hcases : (a < 300) ↔ (n < 300) := by
    constructor
    · intro ha
      have hb := h.2.2.1 ha
      omega
    · exact fun hn' ↦ lt_of_le_of_lt hlo hn'
  have hrat : L n / n ≤ ((highLog a:ℝ)/S)/(a:ℝ) :=
    (H.ratio a n ha1 hlo).trans (div_le_div_of_nonneg_right (H.upper a ha1 ha2) (by positivity))
  have hcast : (n.primeCounting:ℝ) ≤ cnt (i+1) := by exact_mod_cast hpc
  refine (mul_le_mul hcast hrat (div_nonneg hN0 (by positivity)) (by positivity)).trans ?_
  have hdS : 0 < (S:ℝ) := by norm_num [S,Erdos708.Slim.S]
  have hda : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  by_cases hn3 : n < 300
  · have ha3 := hcases.mpr hn3
    have hh := h.2.2.2.1
    change cnt (i+1)*highLog a*100 ≤ S*a*(if a<300 then 126 else 122) at hh
    rw [ite_eq_left ha3] at hh
    have hreal : (cnt (i+1):ℝ)*highLog a*100 ≤ (S:ℝ)*a*126 := by exact_mod_cast hh
    rw [ite_eq_left hn3]
    field_simp [hdS.ne',hda.ne'] at ⊢
    linarith only [hreal]
  · have ha3 : ¬ a < 300 := fun z ↦ hn3 (hcases.mp z)
    have hh := h.2.2.2.1
    change cnt (i+1)*highLog a*100 ≤ S*a*(if a<300 then 126 else 122) at hh
    rw [ite_eq_right ha3] at hh
    have hreal : (cnt (i+1):ℝ)*highLog a*100 ≤ (S:ℝ)*a*122 := by exact_mod_cast hh
    rw [ite_eq_right hn3]
    field_simp [hdS.ne',hda.ne'] at ⊢
    linarith only [hreal]
theorem pi_lower {L : ℝ → ℝ} (H : LogFacts L) {n : ℕ}
    (hn : 27 ≤ n) (hm : n ≤ 30000) :
    1 ≤ (n.primeCounting:ℝ) * (L (n+1) / (n+1)) := by
  obtain ⟨i,hi,hlo,hhi⟩ := cover (by omega) hm
  let a := cut i
  let b := cut (i+1)
  have h := good hi
  obtain ⟨hb1,hb2⟩ := cut_bounds (show i+1 ≤ 105 by omega)
  have ha : 27 ≤ a := by
    by_contra! z
    have := h.2.2.2.2.2 z
    omega
  let c := cnt i + if a.Prime then 1 else 0
  have hcount_eq : c = a.primeCounting := by
    unfold c a
    rw [exact_count hi.le, countBefore, Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  have hcount : (c:ℝ) ≤ n.primeCounting := by
    exact_mod_cast hcount_eq ▸ Nat.monotone_primeCounting hlo
  have hfa : (lowLog b:ℝ)/S/(b:ℝ) ≤ L (n+1) / (n+1) := by
    refine (div_le_div_of_nonneg_right (H.lower b hb1 hb2) (by positivity)).trans ?_
    have hr := H.ratio (n+1) b (by omega) (by omega)
    push_cast at hr
    exact hr
  refine LE.le.trans ?_ (mul_le_mul hcount hfa (by positivity) (by positivity))
  have hz := h.2.2.2.2.1 ha
  have hf : fastPrime a = true ↔ a.Prime := fastPrime_iff (cut_le_last hi.le)
  change S*b ≤ (cnt i + if fastPrime a = true then 1 else 0)*lowLog b at hz
  rw [if_congr hf rfl rfl] at hz
  change S*b ≤ c*lowLog b at hz
  have hdS : 0 < (S:ℝ) := by norm_num [S,Erdos708.Slim.S]
  have hdb : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hreal : (S:ℝ)*b ≤ c*lowLog b := by exact_mod_cast hz
  field_simp [hdS.ne',hdb.ne']
  linarith only [hreal]
theorem pi_at_30000 {L : ℝ → ℝ} (H : LogFacts L) :
    (Nat.primeCounting 30000:ℝ) * (L 30000 / 30000) ≤ 1120/1000 := by
  rw [pi_30000]
  have hdS : 0 < (S:ℝ) := by norm_num [S,Erdos708.Slim.S]
  have hc := last_ratio
  rw [last_cnt] at hc
  have hreal : (1000:ℝ)*3245*highLog 30000 ≤ 1120*30000*S := by exact_mod_cast hc
  have hL := H.upper 30000 (by decide) (by decide)
  calc
    _ ≤ (3245:ℝ)*(((highLog 30000:ℝ)/S)/30000) := by
      norm_num only [Nat.cast_ofNat] at hL ⊢
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hL (by norm_num)) (by norm_num)
    _ ≤ _ := by
      field_simp [hdS.ne']
      linarith only [hreal]
end Erdos708.ElementaryPi
end

-- ElementaryPiCounts.lean
section
namespace Erdos708.ElementaryPi
open Erdos708.ProductClock Erdos708.ProductClock.Recip Erdos708.Double.Problem
theorem pc_eq (n : ℕ) : pc n = (n.primeCounting:ℝ) := by
  unfold pc below Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range,Nat.floor_natCast]
theorem LogFacts.smallCounts {L : ℝ → ℝ} (H : LogFacts L) : SmallCounts L := by
  constructor
  · intro n h h'
    have ht := pi_upper H h (by omega)
    rw [ite_eq_left h', ←mul_div_assoc] at ht
    rw [pc_eq]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp ht
  · intro n h h'
    have ht := pi_upper H (by omega) h'
    rw [ite_eq_right (not_lt.mpr h), ←mul_div_assoc] at ht
    rw [pc_eq]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp ht
  · rw [pc_eq]
    norm_num only [Nat.cast_ofNat]
    linarith only [pi_at_30000 H]
  · intro n h h'
    have hr := H.ratio n (n+1) (by omega) (by omega)
    push_cast at hr
    have ht := (pi_lower H h h').trans (mul_le_mul_of_nonneg_left hr (by positivity))
    rw [←mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n:ℝ)),one_mul] at ht
    rw [pc_eq]
    exact ht
end Erdos708.ElementaryPi
end

-- StampLarge.lean
section
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp Erdos708.FloorKernels Erdos708.ElementaryPi
open Finset ArithmeticFunction
noncomputable section
def psi (n : ℕ) := ∑ d ∈ Icc 1 n, vonMangoldt d
def budget (n : ℕ) := (n.primeCounting:ℝ) * Real.log n
theorem psi_step (n : ℕ) :
    psi (n+1) = psi n + vonMangoldt (n+1) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext a
    simp only [mem_insert,mem_Icc]
    omega
  rw [psi,psi,h,sum_insert (by simp),add_comm]
theorem psi_le {n : ℕ} (hn : 0 < n) : psi n ≤ budget n := by
  have h := mangoldt_stamps n (fun _ ↦ 1)
  simp only [mul_one] at h
  have he : primeList n = ProductClock.below n := by
    unfold primeList ProductClock.below
    rw [Nat.floor_natCast]
    ext p
    simp only [mem_filter,mem_Icc,mem_range]
    exact ⟨fun h ↦ ⟨by omega,h.2⟩,fun h ↦ ⟨⟨h.2.one_le,by omega⟩,h.2⟩⟩
  unfold psi budget
  rw [h,←pc_eq,ProductClock.Recip.pc,←he,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  have hp' := (mem_filter.mp hp).2
  have hs : (p:ℝ)^p.log n ≤ n := by exact_mod_cast Nat.pow_log_le_self p hn.ne'
  have hx := Real.log_le_log (pow_pos (by exact_mod_cast hp'.pos : (0:ℝ) < p) _) hs
  rw [Real.log_pow] at hx
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  simpa using hx
variable {γ : ℝ}
theorem psi_band (C : FloorCertificate Real.log γ) {n : ℕ} (hn : 250000 ≤ n) :
    916/1000*n ≤ psi n ∧ psi n ≤ 1081/1000*n := by
  have h := (mangoldt_floor C (X:=(n:ℝ)) (by exact_mod_cast hn)).2.2
  simp only [rows,Nat.floor_natCast] at h
  unfold psi
  constructor <;> linarith only [h.1,h.2]
private theorem step_pc (n : ℕ) :
    (n+1).primeCounting = n.primeCounting + if (n+1).Prime then 1 else 0 := by
  change Nat.count Nat.Prime ((n+1)+1) = Nat.count Nat.Prime (n+1) + if (n+1).Prime then 1 else 0
  rw [Nat.count_succ]
theorem gap_step {n : ℕ} (hn : 0 < n)
    (hc : (n.primeCounting:ℝ) ≤ (n:ℝ)/5) :
    budget (n+1) - psi (n+1) ≤ budget n - psi n + 1/5 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_sub_one_of_pos (show 0 < ((n+1:ℕ):ℝ)/n by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at hl
  have haux : ((n+1:ℕ):ℝ)/n-1 = 1/(n:ℝ) := by push_cast;field_simp;ring
  rw [haux] at hl
  have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n.primeCounting)
  have ha : (n.primeCounting:ℝ)*(1/n) ≤ 1/5 := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ hp]
    linarith
  unfold budget
  rw [psi_step,step_pc]
  split
  · rename_i h
    rw [vonMangoldt_apply_prime h,Nat.cast_add,Nat.cast_one]
    linarith only [hh,ha]
  · rw [Nat.add_zero]
    linarith only [hh,ha,show 0 ≤ vonMangoldt (n+1) from vonMangoldt_nonneg]
theorem large_upper (C : FloorCertificate Real.log γ)
    (log1000 : 65/10 ≤ Real.log 1000)
    (finite : ∀ n : ℕ, 1000 ≤ n → n ≤ 250000 → budget n ≤ 13/10*n)
    {n : ℕ} (hn : 1000 ≤ n) :
    budget n - psi n ≤ (n:ℝ)/5 + 1300 ∧ budget n ≤ 13/10*n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := finite 1000 le_rfl (by decide)
    have h0 : 0 ≤ psi 1000 := sum_nonneg (fun _ _ ↦ vonMangoldt_nonneg)
    refine ⟨?_,h⟩
    norm_num only [Nat.cast_ofNat] at h ⊢
    linarith
  | succ n hn ih =>
    have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
    have hh := log1000.trans (Real.log_le_log (by norm_num) hn')
    have hx : (n.primeCounting:ℝ) ≤ (n:ℝ)/5 := by
      have hu := ih.2
      unfold budget at hu
      linarith only [hu,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n.primeCounting)]
    have hgap : budget (n+1) - psi (n+1) ≤ ((n+1:ℕ):ℝ)/5 + 1300 := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [gap_step (by omega : 0 < n) hx,ih.1]
    refine ⟨hgap,?_⟩
    rcases le_total (n+1) 250000 with h|h
    · exact finite _ (by omega) h
    · linarith only [hgap,(psi_band C h).2,show (250000:ℝ) ≤ (n+1:ℕ) by exact_mod_cast h]
end
end Erdos708.Stamps
end

-- StampBase.lean
section
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp
structure State where
  last : ℕ
  count : ℕ
  low : ℕ
  high : ℕ
  size : ℕ
deriving DecidableEq
abbrev Mark := ℕ × ℕ
def value (r : Mark) := r.1 ^ r.2
def initial : State := ⟨1,0,0,0,0⟩
def step (s : State) (r : Mark) : State :=
  ⟨value r, s.count + (if r.2 = 1 then 1 else 0),
   s.low + logLo r.1 / value r, s.high + ceilD (logHi r.1) (value r), s.size+1⟩
def covers (s : State) (b : ℕ) : Bool := decide (41 ≤ b →
    41 ≤ s.last ∧
    100 * (s.high) + 47 * scale ≤ 100 * logLo s.last ∧
    100 * logHi b ≤ 100*s.low + 68 * scale ∧
    10 * s.count * logHi b ≤ 13 * s.last * scale ∧
    9 * b * scale ≤ 10 * s.count * logLo s.last)
def valid (s : State) (r : Mark) : Bool :=
  fastPrime r.1 && decide (0 < r.2 ∧ s.last < value r ∧ value r ≤ limit) &&
  covers s (value r-1)
def run : State → List Mark → State × Bool
  | s, [] => (s,true)
  | s, r::rs =>
    let v := run (step s r) rs
    (v.1, valid s r && v.2)
structure Chunk where
  start : State
  data : List Mark
  stop : State
def Chunk.good (c : Chunk) : Prop := run c.start c.data = (c.stop,true)
instance (c : Chunk) : Decidable c.good := by unfold Chunk.good; infer_instance
def linked : State → List Chunk → State → Bool
  | a, [], b => decide (a=b)
  | a, c::cs, b => decide (a=c.start) && linked c.stop cs b
theorem run_append (s : State) (xs ys : List Mark) :
    run s (xs++ys) = ((run (run s xs).1 ys).1,(run s xs).2 && (run (run s xs).1 ys).2) := by
  induction xs generalizing s <;> simp [run,Bool.and_assoc, *]
theorem chain {a b : State} {cs : List Chunk} (hc : List.Forall Chunk.good cs)
    (hl : linked a cs b = true) : run a (cs.flatMap Chunk.data) = (b,true) := by
  induction cs generalizing a with
  | nil =>
    simp only [linked,decide_eq_true_eq] at hl
    subst b
    rfl
  | cons c cs ih =>
    simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at hl
    obtain ⟨hf,hcs⟩ := (List.forall_cons _ _ _).mp hc
    unfold Chunk.good at hf
    rw [hl.1,List.flatMap_cons,run_append,hf]
    simp [ih hcs hl.2]
end Erdos708.Stamps
end
