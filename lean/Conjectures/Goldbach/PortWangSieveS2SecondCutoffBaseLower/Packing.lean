import Mathlib
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Sieve
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers

section

/-! Greedy partitions of a finite decreasing sequence, including partitions
with a prescribed initial segment in one of the two smaller factors. -/

noncomputable section
namespace WangS1.Split

def mass {α : Type*} (v : α → ℝ) (xs : List α) : ℝ := (xs.map v).sum

variable {α : Type*} {v : α → ℝ} {xs ys zs : List α} {x : α} {A B C : ℝ}

@[simp] theorem mass_nil : mass v [] = 0 := by simp [mass]
@[simp] theorem mass_cons : mass v (x :: xs) = v x + mass v xs := by simp [mass]
@[simp] theorem mass_append : mass v (xs ++ ys) = mass v xs + mass v ys := by simp [mass]

def Room (v : α → ℝ) : ℝ → List α → Prop
  | _, [] => True
  | q, x :: ts => 2 * v x ≤ q ∧ Room v (q - v x) ts

theorem Room.mono (h : Room v A xs) (hAB : A ≤ B) : Room v B xs := by
  induction xs generalizing A B with
  | nil => trivial
  | cons x xs ih =>
    rw [Room] at h ⊢
    exact ⟨h.1.trans hAB,ih h.2 (by linarith)⟩

theorem Room.tail (h : Room v A (xs ++ ys)) : Room v (A - mass v xs) ys := by
  induction xs generalizing A with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.cons_append, Room] at h
    exact (ih h.2).mono (by rw [mass_cons]; linarith)

theorem Room.pack (h : Room v (A+B) xs) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ l r : List α, xs.Perm (l ++ r) ∧ mass v l ≤ A ∧ mass v r ≤ B := by
  induction xs generalizing A B with
  | nil => exact ⟨[],[],List.Perm.nil,by simpa,by simpa⟩
  | cons x xs ih =>
    rw [Room] at h
    by_cases hx : v x ≤ A
    · obtain ⟨l,r,hp,hl,hr⟩ := ih (A := A - v x) (B := B) (h.2.mono (by linarith))
        (by linarith) hb
      exact ⟨x::l,r,hp.cons _,by rw [mass_cons]; linarith,hr⟩
    obtain ⟨l,r,hp,hl,hr⟩ := ih (A := A) (B := B-v x) (h.2.mono (by linarith)) ha
      (by linarith [h.1])
    exact ⟨l,x::r,(hp.cons _).trans List.perm_middle.symm,hl,by rw [mass_cons]; linarith⟩

theorem small_prefix_aux (h : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ A) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ l r : List α, xs = l ++ r ∧ mass v l ≤ B + A ∧
      (B ≤ mass v l ∨ r = []) := by
  induction xs generalizing B with
  | nil => exact ⟨[],[],rfl,by simp; linarith,Or.inr rfl⟩
  | cons x xs ih =>
    obtain ⟨hx,hx'⟩ := h x List.mem_cons_self
    by_cases ht : B ≤ v x
    · exact ⟨[x],xs,rfl,by simp; linarith,Or.inl (by simpa)⟩
    obtain ⟨l,r,he,hl,hr⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (show 0 ≤ B-v x by linarith)
    exact ⟨x::l,r,by rw [List.cons_append,he],by rw [mass_cons]; linarith,
      hr.imp_left (fun p => by rw [mass_cons]; linarith)⟩

theorem small_prefix (hA : 0 ≤ A) (hB : 2 * A ≤ B)
    (h : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ B)
    (hs : xs.Pairwise (fun x y => v y ≤ v x)) :
    ∃ l r : List α, xs = l ++ r ∧ mass v l ≤ B ∧
      (A ≤ mass v l ∨ r = []) := by
  cases xs with
  | nil => exact ⟨[],[],rfl,by simp; linarith,Or.inr rfl⟩
  | cons x xs =>
    obtain ⟨hx,hx'⟩ := h x List.mem_cons_self
    by_cases ht : A ≤ v x
    · exact ⟨[x],xs,rfl,by simpa using hx',Or.inl (by simpa)⟩
    have hh : ∀ y ∈ x::xs, 0 ≤ v y ∧ v y ≤ A := by
      intro y hy
      refine ⟨(h y hy).1,?_⟩
      rcases List.mem_cons.mp hy with rfl | hym
      · exact le_of_not_ge ht
      · exact ((List.pairwise_cons.mp hs).1 y hym).trans (le_of_not_ge ht)
    obtain ⟨l,r,he,hl,hr⟩ := small_prefix_aux hh hA hA
    exact ⟨l,r,he,by linarith,hr⟩

end WangS1.Split

end
end

section

/-!
Three factors for the moving residue estimate in the lower sieve.
The small-prime factor is put on the left. This makes the smooth part of
the right factor trivial. The exponents depend on the shorter variable
in the Heath-Brown rectangle, not on the even residue.
-/

noncomputable section

namespace WangS1
open Finset Filter Goldbach.Dyadic2k.HighModulus

def level : ℝ := 54525 / 100000
def slack : ℝ := 1 / 5000
def span (ν : ℝ) := level - hbSplit ν
def freq (ν : ℝ) := level + span ν + ν - 1

structure Plan (ν : ℝ) where
  u : ℝ
  w : ℝ
  t : ℝ
  u₀ : 0 ≤ u
  w₀ : 0 ≤ w
  t₀ : 0 ≤ t
  split : w + t = span ν
  cap : u ≤ 9 / 100
  inside : u ≤ span ν
  costs : (u + w ≤ 1 - 2*ν - slack ∧
      2*freq ν + span ν - ν/2 + (ν - hbSplit ν) + slack ≤ u/2 + w) ∨
    (492/1000 ≤ ν ∧ w = 0 ∧ u = 0)

def HasPart (H : ℕ) (a b : ℝ) (r : ℕ) : Prop :=
  ∃ j ∈ r.divisors, (j : ℝ) ≤ (H : ℝ)^a ∧ ((r/j : ℕ) : ℝ) ≤ (H : ℝ)^b

def PrimeSupport (H : ℕ) (r : ℕ) :=
  0 < r ∧ roughMask (r3Primes H : Set ℕ) r = 1

def Shape (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ (p : Plan ν) (W T : ℕ → ℝ),
    (∀ n, |W n| ≤ (n.divisors.card : ℝ)^J ∧ |T n| ≤ (n.divisors.card : ℝ)^J) ∧
    (∀ n, W n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.w) ∧
    (∀ n, T n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.t) ∧
    (∀ a b, W a ≠ 0 → T b ≠ 0 → HasPart H p.u (span ν - p.u) (a*b)) ∧
    β = divisorConvolution W T

def APFactor (J k : ℕ) (ν : ℝ) (α β : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β n| ≤ (n.divisors.card : ℝ) ^ J) ∧
  (∀ n : ℕ, (⌊(H : ℝ) ^ hbSplit ν⌋₊ < n → α n = 0) ∧
    (⌊(H : ℝ) ^ span ν⌋₊ < n → β n = 0))

def InBox (A : ℕ) (W : ℕ → ℝ) : Prop :=
  ∀ n, W n ≠ 0 → A ≤ n ∧ n < 2*A

def DyadicShape (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) (A B : ℕ) : Prop :=
  ∃ (p : Plan ν) (W T : ℕ → ℝ),
    (∀ n, |W n| ≤ (n.divisors.card : ℝ)^J ∧ |T n| ≤ (n.divisors.card : ℝ)^J) ∧
    (∀ n, W n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.w) ∧
    (∀ n, T n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.t) ∧
    (∀ a b, W a ≠ 0 → T b ≠ 0 → HasPart H p.u (span ν - p.u) (a*b)) ∧
    InBox A W ∧ InBox B T ∧ β = divisorConvolution W T

def BoxShape (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) (R : ℕ) : Prop :=
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A*B ≤ 2*R ∧ R ≤ 4*A*B ∧ DyadicShape H J ν β A B

def RightShape (H J D R : ℕ) (ν : ℝ) (ell : ℕ → ℕ → ℂ) : Prop :=
  ∃ β : ℕ → ℝ, BoxShape H J ν β R ∧
    ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R, ell d r = if d = 1 then (β r : ℂ) else 0

def Bins (H J : ℕ) (ν : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ DyadicShape H J ν β A B

/-- The two outer weights have already absorbed the masks cutting out
the lower boundary of the interval of moduli. -/
def APWindow (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∀ (G : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ α β : ℕ → ℝ, APFactor J k ν α β → Bins (2^k) J ν β →
      ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) G α
          (r3SmallBeta (2^k) β) 1 1‖ ≤ C) →
    |weightedError (highModuliAbove (49999/100000) k) c G| ≤
      (1 + (k : ℝ))^J * C

theorem level_lt : level < 14/25 := by norm_num [level]

theorem split_le {ν : ℝ} (h : ν ≤ 1/2) : hbSplit ν ≤ level := by
  unfold hbSplit level
  split <;> linarith

theorem span_nonneg {ν : ℝ} (h : ν ≤ 1/2) : 0 ≤ span ν :=
  sub_nonneg.mpr (split_le h)

theorem ordinary_factor {k J : ℕ} {ν : ℝ} {α β : ℕ → ℝ}
    (h : APFactor J k ν α β) : FactorPair J k (hbSplit ν) α β := by
  refine ⟨h.1, fun n => ⟨(h.2 n).1, fun hn => (h.2 n).2 ?_⟩⟩
  have hH : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
  exact (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH
    (sub_le_sub_right level_lt.le _))).trans_lt hn

end WangS1

end
end

section

/-! Rational grid and upper levels for the three single-mark intervals. -/
noncomputable section
namespace WangS4

def a (j : ℕ) : ℝ := (625+(j:ℝ))/3200
def b (j : ℕ) : ℝ := (626+(j:ℝ))/3200
def d (j : ℕ) : ℝ := 54522/100000 - b j
def s (j : ℕ) : ℝ := (545218/1000000 - b j)/(9/100)

def upperCut : ℝ := 449/30000
def upperExp : ℝ := 45/1000

theorem a_zero : a 0 = 25/128 := by norm_num [a]
theorem a_end : a 175 = 1/4 := by norm_num [a]
theorem b_end : b 174 = 1/4 := by norm_num [b]

theorem b_next (j : ℕ) : b j = a (j+1) := by
  unfold a b
  push_cast
  ring

theorem a_step (j : ℕ) : b j - a j = 1/3200 := by unfold a b; ring

theorem interval_bounds {j : ℕ} (hj : j < 175) :
    25/128 ≤ a j ∧ a j < b j ∧ b j ≤ 1/4 := by
  have h : (j:ℝ) ≤ 174 := by exact_mod_cast (show j ≤ 174 by omega)
  unfold a b
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) j]
  constructor <;> linarith

theorem bd (j : ℕ) : b j + d j = 54522/100000 := by unfold d; ring

theorem d_bounds {j : ℕ} (hj : j < 175) : 295/1000 ≤ d j ∧ d j ≤ 35/100 := by
  obtain ⟨ha,hb,hc⟩ := interval_bounds hj
  unfold d
  constructor <;> linarith

theorem s_bounds {j : ℕ} (hj : j < 175) : 3 ≤ s j ∧ s j ≤ 4 := by
  obtain ⟨ha,hb,hc⟩ := interval_bounds hj
  unfold s
  constructor <;> linarith

theorem s_gap (j : ℕ) : 9/100 * s j < d j := by
  unfold s d
  linarith

end WangS4

end
end

section

/-! A two-sided product condition on the right in the moving residue test.
We use the finite Fourier majorant in the dyadic closure. -/

noncomputable section
namespace WangS1
open Finset Goldbach.Dyadic2k.HighModulus

theorem remove_band {ι : Type*}
    (S : Finset ι) (v r : ι → ℕ) (w : ι → ℂ) {R U : ℕ} {H C : ℝ}
    (hR : 1 ≤ R) (hRU : 2 * R ≤ U)
    (hH : 1 < H) (hlog : 1 ≤ Real.log H) (hUH : (U : ℝ) ≤ H)
    (hs : ∀ i ∈ S, 0 < v i ∧ v i ≤ U ∧ 0 < r i ∧ r i ≤ U)
    (hC : 0 ≤ C)
    (hB : ∀ (g b : ℕ → ℂ), (∀ m, ‖g m‖ ≤ 1) → (∀ m, ‖b m‖ ≤ 1) →
      ‖∑ i ∈ S, w i * g (v i) * b (r i)‖ ≤ C) :
    ‖∑ i ∈ S, w i * (if R ≤ v i * r i ∧ v i * r i < 2*R then 1 else 0)‖ ≤
      (120 * Real.log H) * C := by
  have outer (T : ℕ) (ht : T ≤ U) :
      ‖∑ i ∈ S, w i * (if T < v i * r i then 1 else 0)‖ ≤ 60 * Real.log H * C := by
    by_cases h : 1 ≤ T
    · exact (norm_abl_quarter_modulusCutoff_le S v r w h ht hs hC hB).trans
        (mul_le_mul_of_nonneg_right (abl_quarter_modulusCutoff_log hH hlog ht hUH) hC)
    have ht0 : T = 0 := by omega
    have he : (∑ i ∈ S, w i * (if T < v i * r i then 1 else 0)) = ∑ i ∈ S, w i := by
      refine sum_congr rfl fun i hi => ?_
      have hp := Nat.mul_pos (hs i hi).1 (hs i hi).2.2.1
      rw [ht0, if_pos hp, mul_one]
    rw [he]
    have h₁ : ‖∑ i ∈ S, w i‖ ≤ C := by
      simpa using hB 1 1 (by simp) (by simp)
    exact h₁.trans (le_mul_of_one_le_left hC (by linarith))
  have heq : (∑ i ∈ S, w i * (if R ≤ v i * r i ∧ v i * r i < 2*R then 1 else 0)) =
      (∑ i ∈ S, w i * (if R-1 < v i * r i then 1 else 0)) -
      (∑ i ∈ S, w i * (if 2*R-1 < v i * r i then 1 else 0)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> first | omega | ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (outer (R-1) (by omega)) (outer (2*R-1) (by omega))).trans_eq (by ring)

end WangS1

end
end

section

noncomputable section
namespace WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs : List α}

def term (v : α → ℝ) (xs : List α) (i : ℕ) :=
  if h : i < xs.length then v xs[i] else 0

def acc (v : α → ℝ) (xs : List α) (i : ℕ) := mass v (xs.take i)

theorem term_eq {i : ℕ} (hi : i < xs.length) : term v xs i = v xs[i] := by
  simp [term,hi]

theorem term_nil {i : ℕ} (hi : xs.length ≤ i) : term v xs i = 0 := by
  simp [term,not_lt.mpr hi]

theorem acc_succ (i : ℕ) :
    acc v xs (i+1) = acc v xs i + term v xs i := by
  unfold acc
  by_cases hi : i < xs.length
  · rw [List.take_succ_eq_append_getElem hi, mass_append, term_eq hi]
    simp
  simp [term,hi,List.take_of_length_le (le_of_not_gt hi),
    List.take_of_length_le (show xs.length ≤ i+1 by omega)]

@[simp] theorem acc_zero : acc v xs 0 = 0 := by simp [acc]

theorem room_of_prefix {A : ℝ}
    (h : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ A) : Room v A xs := by
  induction xs generalizing A with
  | nil => trivial
  | cons x xs ih =>
    rw [Room]
    refine ⟨by simpa [term] using h 0,ih ?_⟩
    intro i
    have he : term v (x::xs) (i+1) = term v xs i := by simp [term]
    have hs := h (i+1)
    rw [he,acc,List.take_succ_cons,mass_cons] at hs
    unfold acc
    linarith

structure Profile (v : α → ℝ) (xs : List α) : Prop where
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ 9/100
  mono : Antitone (term v xs)
  square : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ 54633/100000
  cube : ∀ i : ℕ, Odd i → acc v xs i + 3 * term v xs i ≤ 54633/100000

structure Clear (v : α → ℝ) (xs : List α) : Prop where
  big : 5815/100000 ≤ term v xs 6 →
    9994/10000 ≤ 2 * acc v xs 7 + term v xs 6 → False
  west : (∀ i : ℕ, i < 7 → leftBand (term v xs i)) → False
  east : 4842/10000 ≤ acc v xs 8 →
    (∀ i : ℕ, i < 7 → rightBand (29/1000) (term v xs i)) →
    2905/100000 ≤ term v xs 7 → term v xs 7 ≤ 3106/100000 →
    27/1000 ≤ term v xs 8 → 581/10000 ≤ term v xs 8 + term v xs 7 → False
  tail : (∀ i : ℕ, i < 11 → rightBand (27/1000) (term v xs i)) → False

namespace Profile
variable (p : Profile v xs)

include p
theorem ordered : xs.Pairwise (fun x y => v y ≤ v x) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [term_eq hi,term_eq hj] using p.mono hij.le

theorem after (i : ℕ) : ∀ x ∈ xs.drop i, 0 ≤ v x ∧ v x ≤ term v xs i := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have h : i+j < xs.length := by rw [List.length_drop] at hj; omega
  rw [List.getElem_drop, ← term_eq (v := v) h]
  exact ⟨p.pos _,p.mono (by omega)⟩

theorem acc_mono : Monotone (acc v xs) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [acc_succ]
  exact le_add_of_nonneg_right (p.pos i)

theorem acc_cap (i : ℕ) : acc v xs i ≤ i * (9/100 : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [p.cap i]

theorem acc_min {i j : ℕ} (h : i ≤ j) : (i : ℝ) * term v xs j ≤ acc v xs i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [p.mono (show i ≤ j by omega),ih (by omega)]

omit p in
theorem length_of_pos {i : ℕ} (h : 0 < term v xs i) : i < xs.length := by
  by_contra! he
  rw [term_nil he] at h
  exact lt_irrefl _ h

end Profile
end WangS1.Split

end
end

section

/-! Real and complex trilinear tests for three independent factors. -/
noncomputable section
namespace WangS1
open Finset Goldbach.Dyadic2k.HighModulus

def RawSplit (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ))^J ∧
      (∀ i, APFactor J k ν (α i) (β i) ∧ Shape (2^k) J ν (β i)) ∧
      ∀ r ∈ highModuli k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

namespace Trilinear

private theorem complex_test {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (x : ι → ℕ) {C : ℝ}
    (h : ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) → ‖∑ i ∈ S, z i * (f (x i) : ℂ)‖ ≤ C)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) : ‖∑ i ∈ S, z i * g (x i)‖ ≤ 2*C := by
  have a := h (fun n => (g n).re) fun n => (Complex.abs_re_le_norm _).trans (hg n)
  have b := h (fun n => (g n).im) fun n => (Complex.abs_im_le_norm _).trans (hg n)
  have eq : (∑ i ∈ S, z i * g (x i)) =
      (∑ i ∈ S, z i * ((g (x i)).re : ℂ)) +
      (∑ i ∈ S, z i * ((g (x i)).im : ℂ)) * Complex.I := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc,← mul_add,Complex.re_add_im]
  rw [eq,two_mul]
  exact (norm_add_le _ _).trans (add_le_add a (by rw [norm_mul,Complex.norm_I,mul_one]; exact b))

theorem of_real {ι : Type*} (S : Finset ι) (z : ι → ℝ) (x y t : ι → ℕ) {C : ℝ}
    (h : ∀ f g b : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ i ∈ S, z i * f (x i) * g (y i) * b (t i)| ≤ C) :
    ProductTestBound univ S (![x,y,t] : Fin 3 → ι → ℕ) (fun i => (z i : ℂ)) (8*C) := by
  intro φ hφ
  have h₀ := hφ 0 (mem_univ _)
  have h₁ := hφ 1 (mem_univ _)
  have h₂ := hφ 2 (mem_univ _)
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,mul_one,← mul_assoc]
  rw [show 8*C=2*(2*(2*C)) by ring]
  apply complex_test S _ t _ (φ 2) h₂
  intro b hb
  have e : (∑ i ∈ S, (z i : ℂ)*φ 0 (x i)*φ 1 (y i)*(b (t i) : ℂ)) =
      ∑ i ∈ S, ((z i : ℂ)*(b (t i) : ℂ)*φ 0 (x i))*φ 1 (y i) := by
    exact sum_congr rfl (by intros; ring)
  rw [e]
  apply complex_test S _ y _ (φ 1) h₁
  intro g hg
  have e' : (∑ i ∈ S, (z i : ℂ)*(b (t i) : ℂ)*φ 0 (x i)*(g (y i) : ℂ)) =
      ∑ i ∈ S, ((z i : ℂ)*(b (t i) : ℂ)*(g (y i) : ℂ))*φ 0 (x i) := by
    exact sum_congr rfl (by intros; ring)
  rw [e']
  apply complex_test S _ x _ (φ 0) h₀
  intro f hf
  have hcast : (∑ i ∈ S, (z i : ℂ)*(b (t i) : ℂ)*(g (y i) : ℂ)*(f (x i) : ℂ)) =
      ((∑ i ∈ S, z i * f (x i) * g (y i) * b (t i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun _ _ => ?_
    simp only [Complex.ofReal_mul]
    ring
  rw [hcast,Complex.norm_real,Real.norm_eq_abs]
  exact h f g b hf hg hb

def cost (T U : ℕ) : ℝ := (4 + 2 * Real.log (productCutoffModulus T 3 U)) * 8

theorem upper {ι : Type*} (S : Finset ι) (z : ι → ℝ) (x y t : ι → ℕ)
    {C : ℝ} {T U : ℕ} (ht : 1 ≤ T) (htu : T ≤ U)
    (hs : ∀ i ∈ S, 0 < x i ∧ x i ≤ U ∧ 0 < y i ∧ y i ≤ U ∧ 0 < t i ∧ t i ≤ U)
    (h : ∀ f g b : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ i ∈ S, z i * f (x i) * g (y i) * b (t i)| ≤ C) :
    |∑ i ∈ S, z i * (if T < x i * (y i * t i) then 1 else 0)| ≤ cost T U * C := by
  let m := productCutoffModulus T 3 U
  have hm : 0 < m := by unfold m productCutoffModulus; positivity
  letI : NeZero m := ⟨hm.ne'⟩
  have hi : productCutoffIndex T (Fintype.card (Fin 3)) + 1 < m := by
    simpa only [Fintype.card_fin] using productCutoffIndex_lt_modulus (k := 3) ht htu
  let c : Fin 3 → ι → ℕ := ![x,y,t]
  have hz (i : ι) (h' : i ∈ S) (j : Fin 3) : 0 < c j i := by
    obtain ⟨ha,_,hb,_,hd,_⟩ := hs i h'
    fin_cases j <;> simp [c,ha,hb,hd]
  have hu (i : ι) (h' : i ∈ S) (j : Fin 3) : c j i ≤ U := by
    obtain ⟨_,ha,_,hb,_,hd⟩ := hs i h'
    fin_cases j <;> simp [c,ha,hb,hd]
  have h₁ := of_real S z x y t h
  have h₂ := h₁.restrict_product_le (fun _ => id) ht hi hz
    (fun i h' => sum_productCutoffCoordinate_lt_modulus T U (fun j => c j i) (hu i h'))
  have plain : |∑ i ∈ S, z i| ≤ C := by simpa using h 1 1 1 (by simp) (by simp) (by simp)
  have low : |∑ i ∈ S, z i * (if x i * (y i * t i) ≤ T then 1 else 0)| ≤
      (3 + 2 * Real.log m) * (8*C) := by
    have h₃ := h₂ (fun _ _ => 1) (by simp)
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
    simpa [Fin.prod_univ_succ,Complex.ofReal_mul, apply_ite Complex.ofReal] using h₃
  have eq : (∑ i ∈ S, z i * (if T < x i * (y i * t i) then 1 else 0)) =
      (∑ i ∈ S, z i) - ∑ i ∈ S, z i * (if x i * (y i * t i) ≤ T then 1 else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hd : x i * (y i * t i) ≤ T
    · simp [hd,not_lt_of_ge hd]
    · simp [hd,lt_of_not_ge hd]
  rw [eq]
  refine (abs_sub _ _).trans ((add_le_add plain low).trans ?_)
  have hC := (abs_nonneg _).trans plain
  change C + (3 + 2 * Real.log m) * (8*C) ≤ (4 + 2 * Real.log m) * 8 * C
  linarith

end Trilinear
end WangS1

end
end

section

/-! The marked factor lies in a half-open interval of powers. -/
noncomputable section
namespace WangS4
open Finset WangSieve

def marks (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b

def markWeight (N : ℕ) (a b : ℝ) : ArithmeticFunction ℝ :=
  ∑ q ∈ marks N a b, mark q

def totalLevel (k : ℕ) := ⌊((2^k:ℕ):ℝ) ^ (54525/100000:ℝ)⌋₊

variable {N q : ℕ} {a b : ℝ}

theorem mem_marks : q ∈ marks N a b ↔ q ≤ N ∧ q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b := by
  simp only [marks,mem_filter,mem_range,Nat.lt_succ_iff]

theorem markWeight_apply (N : ℕ) (a b : ℝ) (r : ℕ) :
    markWeight N a b r = if r ∈ marks N a b then 1 else 0 := by
  rw [markWeight,arith_sum_apply]
  by_cases h : r ∈ marks N a b
  · have h₀ := (mem_marks.mp h).2.1.ne_zero
    simp [mark_apply,h₀,h]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun q hq => by
      rw [mark_apply,ite_eq_right]
      exact fun he => h (he.1.symm ▸ hq)

theorem markWeight_bound (N : ℕ) (a b : ℝ) (r : ℕ) : |markWeight N a b r| ≤ 1 := by
  rw [markWeight_apply]
  split <;> norm_num

theorem markWeight_mem (h : markWeight N a b q ≠ 0) : q ∈ marks N a b := by
  by_contra hn
  exact h (by rw [markWeight_apply,ite_eq_right hn])

end WangS4

end
end

section

/-! Delete the upper-sieve terms whose ordered prime set reaches an
exceptional initial segment. -/
noncomputable section
namespace WangS4
open Finset WangSieve Dyadic2k.RI
open scoped Classical

def goodUpper (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D : ℕ) :
    ArithmeticFunction ℝ where
  toFun d := if Covered bad d.primeFactors then 0 else rosserArithmeticWeight Q D true d
  map_zero' := by simp

theorem goodUpper_apply (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D d : ℕ) :
    goodUpper bad Q D d =
      if Covered bad d.primeFactors then 0 else rosserArithmeticWeight Q D true d := rfl

theorem goodUpper_ne_zero {bad : Fin 4 → Finset ℕ → Prop} {Q : Finset ℕ} {D d : ℕ}
    (h : goodUpper bad Q D d ≠ 0) : rosserArithmeticWeight Q D true d ≠ 0 := by
  intro he
  simp [goodUpper_apply,he] at h

theorem goodUpper_abs_le_one (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D d : ℕ) :
    |goodUpper bad Q D d| ≤ 1 := by
  rw [goodUpper_apply]
  split
  · norm_num
  apply rosserArithmeticWeight_abs_le_one

theorem goodUpper_empty (Q : Finset ℕ) (D : ℕ) :
    goodUpper (fun _ _ => False) Q D = rosserArithmeticWeight Q D true := by
  ext d
  simp [goodUpper_apply,Covered]

end WangS4

end
end

section

noncomputable section
namespace WangS1.Split
open Finset WangSieve

def initial (r i : ℕ) := (univ : Finset (Fin r)).filter fun j => j.val < i

variable {r k : ℕ} {v : Fin r → ℝ} {x : Fin r → ℕ} {i : ℕ}

theorem mem_initial {j : Fin r} : j ∈ initial r i ↔ j.val < i := by simp [initial]

theorem initial_succ (hi : i < r) :
    initial r (i+1) = insert (⟨i,hi⟩ : Fin r) (initial r i) := by
  ext j
  simp only [mem_initial,mem_insert,Fin.ext_iff]
  omega

theorem initial_card (hi : i ≤ r) : (initial r i).card = i := by
  induction i with
  | zero => simp [initial]
  | succ i ih =>
    rw [initial_succ (by omega),card_insert_of_notMem (by simp [mem_initial]),ih (by omega)]

theorem term_fin (hi : i < r) : term v (List.finRange r) i = v ⟨i,hi⟩ := by
  rw [term_eq (by simpa),List.getElem_finRange]
  rfl

theorem term_out (hi : r ≤ i) : term v (List.finRange r) i = 0 :=
  term_nil (by simpa)

theorem acc_fin (hi : i ≤ r) : acc v (List.finRange r) i = ∑ j ∈ initial r i, v j := by
  induction i with
  | zero => simp [initial]
  | succ i ih =>
    rw [acc_succ,term_fin (by omega),initial_succ (by omega),
      sum_insert (by simp [mem_initial]),add_comm,ih (by omega)]

def topSet (x : Fin r → ℕ) (i : ℕ) : Finset ℕ := (initial r i).image x

theorem top_card (hx : StrictAnti x) (hi : i ≤ r) : (topSet x i).card = i := by
  rw [topSet,card_image_of_injective _ hx.injective,initial_card hi]

theorem mem_top {p : ℕ} : p ∈ topSet x i ↔ ∃ j : Fin r, j.val < i ∧ x j = p := by
  simp only [topSet,mem_image,mem_initial]

theorem forall_top (hi : i ≤ r) {P : ℝ → Prop} :
    (∀ p ∈ topSet x i, P (bin k p)) ↔
      ∀ j : ℕ, j < i → P (term (fun t => bin k (x t)) (List.finRange r) j) := by
  constructor
  · intro h j hj
    rw [term_fin (hj.trans_le hi)]
    exact h _ (mem_top.mpr ⟨⟨j,hj.trans_le hi⟩,hj,rfl⟩)
  · intro h p hp
    obtain ⟨j,hj,rfl⟩ := mem_top.mp hp
    simpa only [term_fin j.isLt] using h j.val hj

theorem top_sum (hx : StrictAnti x) (hi : i ≤ r) :
    (∑ p ∈ topSet x i, bin k p) =
      acc (fun j => bin k (x j)) (List.finRange r) i := by
  rw [topSet,sum_image hx.injective.injOn,acc_fin hi]

theorem top_erase (hx : StrictAnti x) (hi : i < r) :
    (topSet x (i+1)).erase (x ⟨i,hi⟩) = topSet x i := by
  have hn : x ⟨i,hi⟩ ∉ topSet x i := by
    intro h
    obtain ⟨j,hj,he⟩ := mem_top.mp h
    rw [hx.injective he] at hj
    exact lt_irrefl _ hj
  unfold topSet at *
  rw [initial_succ hi,image_insert,erase_insert hn]

theorem top_min (hx : StrictAnti x) (hi : i < r) :
    x ⟨i,hi⟩ ∈ topSet x (i+1) ∧ ∀ p ∈ topSet x (i+1), x ⟨i,hi⟩ ≤ p := by
  refine ⟨mem_top.mpr ⟨⟨i,hi⟩,Nat.lt_succ_self i,rfl⟩,?_⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_top.mp hp
  exact hx.antitone (show j.val ≤ i by omega)

theorem top_pair (hx : StrictAnti x) (hi : i+1 < r) :
    finalPair (topSet x (i+2)) (x ⟨i+1,hi⟩) (x ⟨i,by omega⟩) := by
  unfold finalPair
  rw [top_erase hx hi]
  exact ⟨(top_min hx hi).1,(top_min hx (by omega : i < r)).1,
    (top_min hx hi).2,(top_min hx (by omega : i < r)).2⟩

theorem top_eq_filter (hx : StrictAnti x) (hi : i < r) :
    topSet x (i+1) = (univ.image x).filter (fun p => x ⟨i,hi⟩ ≤ p) := by
  ext p
  rw [mem_top,mem_filter]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,hx.antitone (show j.val ≤ i by omega)⟩
  rintro ⟨hp,he⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  exact ⟨j,Nat.lt_succ_of_le (hx.le_iff_ge.mp he),rfl⟩

theorem top_evenCut (hx : StrictAnti x) (hi : i+1 < r) (ho : Odd i)
    (h : Profile (fun j => bin k (x j)) (List.finRange r)) :
    evenCut k (topSet x (i+2)) := by
  refine ⟨_,_,top_pair hx hi,?_⟩
  rw [top_erase hx hi,top_sum hx hi.le,acc_succ]
  have hi' : i < r := by omega
  rw [term_fin hi']
  have hh := h.cube i ho
  rw [term_fin hi'] at hh
  linarith

end WangS1.Split

end
end

section

/-! A two-factor option when the exponent of the product is smaller.
This option does not require a second internal decomposition. -/
noncomputable section
namespace WangS1
open Finset Goldbach.Dyadic2k.HighModulus

def LeanRight (H : ℕ) (ν : ℝ) (α β : ℕ → ℝ) : Prop :=
  4399/10000 ≤ ν ∧ (∀ r, β r ≠ 0 → PrimeSupport H r) ∧
    ∀ q r, α q ≠ 0 → β r ≠ 0 →
      (q:ℝ)*(r:ℝ)^5 ≤ (H:ℝ)^(19998/10000 - 5*ν/2)

def FlexSplit (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ))^J ∧
      (∀ i, APFactor J k ν (α i) (β i) ∧
        (Shape (2^k) J ν (β i) ∨ LeanRight (2^k) ν (α i) (β i))) ∧
      ∀ r ∈ highModuli k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

theorem RawSplit.flex {J k : ℕ} {c : ℕ → ℝ} (h : RawSplit J k c) : FlexSplit J k c := by
  intro ν hn hn'
  obtain ⟨n,b,α,β,hb,he,hc⟩ := h ν hn hn'
  exact ⟨n,b,α,β,hb,fun i => ⟨(he i).1,Or.inl (he i).2⟩,hc⟩

def Available (H J : ℕ) (ν : ℝ) (α β : ℕ → ℝ) : Prop :=
  Bins H J ν β ∨ LeanRight H ν α β

def RightOptions (H J Q D R : ℕ) (ν : ℝ) (ell : ℕ → ℕ → ℂ) : Prop :=
  RightShape H J D R ν ell ∨
    (4399/10000 ≤ ν ∧ (Q:ℝ)*(R:ℝ)^5 ≤ (H:ℝ)^(19998/10000 - 5*ν/2))

def FlexWindow (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∀ (G : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ α β : ℕ → ℝ, APFactor J k ν α β → Available (2^k) J ν α β →
      ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) G α
          (r3SmallBeta (2^k) β) 1 1‖ ≤ C) →
    |weightedError (highModuliAbove (49999/100000) k) c G| ≤
      (1 + (k : ℝ))^J * C

end WangS1

end
end

section

/-! The upper endpoint in each dyadic prime bin is harmless once the
number of large prime factors has been bounded. -/

noncomputable section
namespace WangS1.Split
open Finset WangSieve Dyadic2k.RI

def tagWeight (k j : ℕ) : ℝ :=
  min (9 / 100) (((j+1 : ℕ) : ℝ) / (k : ℝ))

variable {r k D : ℕ} {x : Fin r → ℕ} {v : Fin r → ℝ}

theorem bin_nonneg (k p : ℕ) : 0 ≤ bin k p :=
  le_min (by norm_num) (by positivity)

theorem bin_le (k p : ℕ) : bin k p ≤ 9/100 := min_le_left _ _

theorem bin_mono (k : ℕ) : Monotone (bin k) := by
  intro p q hp
  unfold bin
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hp)) (by positivity))

theorem bin_covers {p : ℕ} (hk : 0 < k)
    (hp : (p:ℝ) ≤ (2^k : ℝ) ^ (9/100 : ℝ)) :
    (p:ℝ) ≤ (2^k : ℝ) ^ bin k p := by
  unfold bin
  rcases min_choice (9/100 : ℝ) (((Nat.log 2 p + 1 : ℕ) : ℝ) / k) with h | h
  · rwa [h]
  rw [h,← Real.rpow_natCast_mul (by norm_num),mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_natCast]
  exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) p).le

theorem bin_log {p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    bin k p * Real.log (2^k : ℝ) ≤ Real.log (p:ℝ) + Real.log 2 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hs := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ Nat.log 2 p)
    (by exact_mod_cast Nat.pow_log_le_self 2 hp.ne' : (2:ℝ)^Nat.log 2 p ≤ p)
  rw [Real.log_pow] at hs ⊢
  have h := mul_le_mul_of_nonneg_right
    (min_le_right (9/100 : ℝ) (((Nat.log 2 p + 1 : ℕ) : ℝ) / (k:ℝ)))
    (by positivity : (0:ℝ) ≤ k)
  rw [div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),Nat.cast_add,Nat.cast_one] at h
  rw [← mul_assoc,bin,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right h h2.le).trans ?_
  linarith

theorem prefix_log_bound {δ : ℝ} (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^δ)
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ δ + 1/100000 := by
  have hk0 : 0 < k := by omega
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k : ℝ) := by rw [Real.log_pow]; positivity
  have hc : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hδ : ((I.card:ℝ)+2) * Real.log 2 ≤ (1/100000:ℝ) * Real.log (2^k:ℝ) := by
    have h₀ := (Nat.mul_le_mul_right 100000 (Nat.add_le_add_right hc 2)).trans hk
    have h' : ((I.card:ℝ)+2)*100000 ≤ (k:ℝ) := by exact_mod_cast h₀
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have hprod : 0 < (∏ i∈I,x i)*x j^2 :=
    Nat.mul_pos (prod_pos (fun i _ => hp i)) (pow_pos (hp j) 2)
  have h := Real.log_le_log (by exact_mod_cast hprod :
      (0 : ℝ) < (((∏ i∈I,x i)*x j^2:ℕ):ℝ)) ((Nat.cast_le.mpr he.le).trans hD)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,
    Real.log_mul (by exact_mod_cast (prod_pos fun i (_ : i ∈ I) => hp i).ne')
      (by have := hp j; positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'),Real.log_pow,Real.log_rpow
      (by positivity)] at h
  have hh := sum_le_sum (fun i (_ : i ∈ I) => bin_log hk0 (hp i))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hL
  push_cast at h
  linarith only [h,hh,hδ,bin_log hk0 (hp j)]

theorem prefix_log (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(54632/100000:ℝ))
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ 54633/100000 := by
  linarith [prefix_log_bound hk hp hD I j he]

theorem mk_profile (hpos : ∀ i : ℕ, 0 ≤ term v (List.finRange r) i)
    (hcap : ∀ i : ℕ, term v (List.finRange r) i ≤ 9/100)
    (hm : Antitone (term v (List.finRange r)))
    (hc : ∀ i : ℕ, i < r → Odd i →
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ 54633/100000) :
    Profile v (List.finRange r) := by
  have hs (i : ℕ) :
      acc v (List.finRange r) i + 2 * term v (List.finRange r) i ≤ 54633/100000 := by
    induction i with
    | zero => rw [acc_zero]; linarith [hcap 0]
    | succ i ih =>
      by_cases h : i+1 < r
      · by_cases he : Odd (i+1)
        · linarith [hc _ h he,hpos (i+1)]
        have ho : Odd i := by rw [Nat.odd_add_one] at he; exact of_not_not he
        rw [acc_succ]
        linarith [hc i (by omega) ho,hm (Nat.le_succ i)]
      rw [term_out (le_of_not_gt h),acc_succ]
      linarith [hpos i]
  refine ⟨hpos,hcap,hm,hs,?_⟩
  intro i ho
  by_cases h : i < r
  · exact hc i h ho
  have hh := hs i
  rw [term_out (le_of_not_gt h)] at hh ⊢
  linarith

theorem bin_profile (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(54632/100000:ℝ)) (h : tupleRosserCut D false x) :
    Profile (fun j => bin k (x j)) (List.finRange r) := by
  have hpos (i : ℕ) : 0 ≤ term (fun j => bin k (x j)) (List.finRange r) i := by
    by_cases hi : i < r
    · rw [term_fin hi]; exact bin_nonneg _ _
    rw [term_out (le_of_not_gt hi)]
  apply mk_profile hpos
  · intro i
    by_cases hi : i < r
    · rw [term_fin hi]; exact bin_le _ _
    rw [term_out (le_of_not_gt hi)]; norm_num
  · intro i j hij
    by_cases hj : j < r
    · rw [term_fin hj,term_fin (hij.trans_lt hj)]
      exact bin_mono _ (h.1.antitone hij)
    rw [term_out (le_of_not_gt hj)]
    exact hpos i
  · intro i hi ho
    let j : Fin r := ⟨i,hi⟩
    have hj := h.2.2 j (by simpa [j,Nat.even_add_one])
    have he : Iic j = initial r (i+1) := by
      ext t
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m := t.val) (n := i)).symm
    rw [he] at hj
    have h₀ := prefix_log hk hp hD _ _ hj
    rw [← acc_fin (show i+1 ≤ r by omega),acc_succ,term_fin hi] at h₀
    rw [term_fin hi]
    change acc _ _ _ + 3 * bin k (x j) ≤ _
    linarith

end WangS1.Split

end
end

section

/-! The ordinary term is kept separate from the exceptional corrections. -/
noncomputable section
namespace WangS4
open WangSieve Dyadic2k.RI

def upperWeight (η a b d : ℝ) (N : ℕ) (seed : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  markWeight N a b * (seed * rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^d⌋₊ true)

end WangS4

end
end

section

/-! A single exceptional initial segment of the upper sieve with a fixed prime mark.
The exponent m is the upper endpoint of the cell containing the mark. -/

noncomputable section
namespace WangS4
open Finset
open WangS1 (bin finalPair)

def bad (k : ℕ) (m : ℝ) (s : Finset ℕ) : Prop :=
  s.card = 4 ∧
  (∀ p ∈ s, 607/10000 ≤ bin k p) ∧
  ∃ p q, finalPair s p q ∧
    9994/10000 ≤ 2*(m + ∑ z ∈ s, bin k z) + bin k p ∧
    m + (∑ z ∈ s.erase p, bin k z) + 2*bin k q ≤ 54523/100000

theorem bad_total {k : ℕ} {m : ℝ} {s : Finset ℕ} (h : bad k m s) :
    m + (∑ z ∈ s, bin k z) ≤ 48453/100000 := by
  obtain ⟨_,hlo,p,q,hpq,_,hcut⟩ := h
  have hle := WangSieve.bin_mono k (hpq.2.2.1 q (mem_erase.mp hpq.2.1).2)
  rw [← add_sum_erase _ _ hpq.1]
  linarith only [hlo p hpq.1,hle,hcut]

theorem bad_min_le {k : ℕ} {m : ℝ} {s : Finset ℕ} (h : bad k m s)
    (hm : 25/128 ≤ m) {p : ℕ} (hp : p ∈ s) (hmin : ∀ q ∈ s, p ≤ q) :
    bin k p ≤ 7/100 := by
  obtain ⟨hc,_,p',q,hpq,_,hcut⟩ := h
  have he : p = p' := le_antisymm (hmin p' hpq.1) (hpq.2.2.1 p hp)
  subst p'
  have hle := WangSieve.bin_mono k (hmin q (mem_erase.mp hpq.2.1).2)
  have hsum : 4 * bin k p ≤ ∑ z ∈ s, bin k z := by
    simpa only [sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat] using
      sum_le_sum (fun z hz => WangSieve.bin_mono k (hmin z hz))
  rw [← add_sum_erase _ _ hp] at hsum
  linarith only [hle,hcut,hsum,hm]

end WangS4

end
end

section

/-! For an upper sieve the sign of the pairing is reversed. We apply the
initial segment argument to the negative of the upper weight, removing even prefixes.
The two unweighted identities come from the project's SieveLayers file. -/

noncomputable section
namespace WangS4
open Finset WangSieve Dyadic2k.RI
open scoped Classical
open private Dyadic2k.RI.upperRosserSetWeight_pair_nonneg from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers
open private Dyadic2k.RI.upperRosserWeight_prod_eq_setWeight from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers

variable {B : Fin 4 → Finset ℕ → Prop} {Q : Finset ℕ} {D : ℕ}

theorem upper_mask_data (hQ : ∀ p ∈ Q, p.Prime) (hD : ∀ p ∈ Q, p < D)
    (hb : ∀ i s, B i s → Even s.card) :
    MaskData B Q (fun s => -upperRosserSetWeight D s) where
  pair q hq s _ hmin := by
    rw [← neg_add, neg_nonpos]
    exact Dyadic2k.RI.upperRosserSetWeight_pair_nonneg (fun h => (hmin q h).false)
      (hQ q hq) (hD q hq) (fun p hp => (hmin p hp).le)
  bad_nonpos i s _ h := by
    unfold upperRosserSetWeight
    simp only [ite_eq_left (hb i s h)]
    split <;> norm_num
  le_one s _ := by
    unfold upperRosserSetWeight
    split_ifs <;> norm_num

theorem upper_on_prod {s : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hs : s ⊆ Q) :
    rosserArithmeticWeight Q D true (s.prod id) = upperRosserSetWeight D s := by
  have hsq : Squarefree (Q.prod id) := by
    have h := Nat.squarefree_prod_primeFactors (Q.prod id)
    rwa [primeSet_factors hQ] at h
  exact Dyadic2k.RI.upperRosserWeight_prod_eq_setWeight hsq (by rwa [primeSet_factors hQ])

theorem negative_on_prod {s : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hs : s ⊆ Q) :
    -goodUpper B Q D (s.prod id) = mask B (fun t => -upperRosserSetWeight D t) s := by
  rw [goodUpper_apply, primeSet_factors (fun p hp => hQ p (hs hp)), upper_on_prod hQ hs,mask]
  split <;> simp

theorem negative_on_divisors (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) {m : ℕ} (hm : m ≠ 0) :
    -divisorSum (goodUpper B Q D) m =
      ∑ s ∈ (Q ∩ m.primeFactors).powerset, mask B (fun t => -upperRosserSetWeight D t) s := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hs (d) (hd : goodUpper B Q D d ≠ 0) : d ∈ (Q.prod id).divisors :=
    (rosserArithmeticWeight_support _ _ _ hQ (goodUpper_ne_zero hd)).1
  rw [divisorSum, sum_on_primeSet hp _ hs hm, ← sum_neg_distrib]
  exact sum_congr rfl (fun _ h => negative_on_prod hp ((mem_powerset.mp h).trans inter_subset_left))

theorem upper_mass (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) (hD : ∀ p ∈ Q, p < D)
    (hb : ∀ i s, B i s → Even s.card) :
    oddTotientMass D (goodUpper B Q D) ≤
      oddTotientMass D (rosserArithmeticWeight Q D true) := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hg (p) (hq : p ∈ Q) : 0 ≤ phiWeight p ∧ phiWeight p ≤ 1 := by
    have h2 : 2 < p := lt_of_le_of_ne (hp p hq).two_le (by
      rintro rfl
      exact (by decide : ¬Odd (2:ℕ)) (hQ 2 hq).2)
    exact phiWeight_bounds h2
  have hs (n) (hn : rosserArithmeticWeight Q D true n ≠ 0) :
      n ∈ (Q.prod id).divisors ∧ Odd n ∧ n ≤ D := by
    obtain ⟨hd,ho,hl,_⟩ := rosserArithmeticWeight_support _ _ _ hQ hn
    exact ⟨hd,ho,hl.le⟩
  rw [oddMass_on_sets hp _ (fun n hn => hs n (goodUpper_ne_zero hn)), oddMass_on_sets hp _ hs]
  apply neg_le_neg_iff.mp
  simp only [← sum_neg_distrib, ← neg_mul]
  refine le_trans ?_ ((upper_mask_data hp hD hb).weighted_le phiWeight hg |>.trans_eq ?_)
  · exact le_of_eq (sum_congr rfl (fun _ h => by rw [upper_on_prod hp (mem_powerset.mp h)]))
  · exact sum_congr rfl (fun _ h => by rw [negative_on_prod hp (mem_powerset.mp h)])

end WangS4

end
end

section

/-! Fourier box indicator for the four-prime exceptional initial segment.
The loose Rosser cutoff at 2^k is automatic on these products. -/
noncomputable section
namespace WangS4.Pack
open Finset WangSieve Dyadic2k.RI WangS1.Split
open WangS1 (bin finalPair_unique)
open scoped Classical

variable {k : ℕ} {P : Finset ℕ} {m : ℝ}

def chosen (k : ℕ) (P : Finset ℕ) (m : ℝ) : Finset (Fin 4 → ℕ) :=
  (boxProfiles P (2^k) 4 (2^k) false).filter fun j =>
    ∃ x ∈ Fintype.piFinset (fun s => primeBin P (j s)), StrictAnti x ∧ bad k m (tuplePrimes x)

theorem chosen_sub : chosen k P m ⊆ boxProfiles P (2^k) 4 (2^k) false :=
  filter_subset _ _

theorem chosen_mem : ∀ j ∈ chosen k P m,
    ∃ x ∈ Fintype.piFinset (fun s => primeBin P (j s)), StrictAnti x ∧ bad k m (tuplePrimes x) :=
  fun _ hj => (mem_filter.mp hj).2

namespace MarkBox

theorem tuple_top (x : Fin 4 → ℕ) : tuplePrimes x = topSet x 4 := by
  have h : initial 4 4 = univ := by ext j; simp [mem_initial]
  rw [tuplePrimes,topSet,h]

theorem same_bad {x y : Fin 4 → ℕ} (hx : StrictAnti x) (hy : StrictAnti y)
    (he : (fun j => bin k (x j)) = (fun j => bin k (y j)))
    (h : bad k m (tuplePrimes x)) : bad k m (tuplePrimes y) := by
  rw [tuple_top] at h ⊢
  obtain ⟨_,ha,p,q,hpq,hlo,hhi⟩ := h
  have hn : 2+1 < 4 := by decide
  obtain ⟨rfl,rfl⟩ := finalPair_unique (top_pair (i := 2) hx hn) hpq
  refine ⟨top_card hy le_rfl,?_,_,_,top_pair (i := 2) hy hn,?_,?_⟩
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := mem_top.mp hr
    have hv : bin k (x j) = bin k (y j) := congrFun he j
    rw [← hv]
    exact ha _ (mem_top.mpr ⟨j,hj,rfl⟩)
  · rw [top_sum hx le_rfl,he] at hlo
    rw [top_sum hy le_rfl]
    have hv : bin k (x ⟨2+1,hn⟩) = bin k (y ⟨2+1,hn⟩) := congrFun he _
    rwa [hv] at hlo
  · rw [top_erase hx hn,top_sum hx hn.le,he] at hhi
    rw [top_erase hy hn,top_sum hy hn.le]
    have hv : bin k (x ⟨2,by decide⟩) = bin k (y ⟨2,by decide⟩) := congrFun he _
    rwa [hv] at hhi

theorem level_lt {s : Finset ℕ} {a : ℕ} (hk : 0 < k) (hm : 25/128 ≤ m) (hb : bad k m s)
    (hcap : ∀ p ∈ s, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ))
    (ha : (a:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) : s.prod id * a^2 < 2^k := by
  let H : ℝ := ((2^k:ℕ):ℝ)
  have hH : 1 < H := by
    unfold H
    exact_mod_cast one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'
  have hs : ((s.prod id:ℕ):ℝ) ≤ H^(3/10:ℝ) := by
    rw [Nat.cast_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun p hp => cast_le_pow_bin hk (hcap p hp))) ?_
    rw [← Real.rpow_sum_of_pos (zero_lt_one.trans hH)]
    exact Real.rpow_le_rpow_of_exponent_le hH.le (by simp only [id_eq]; linarith only [bad_total hb,hm])
  have ha' : (a:ℝ) ≤ H^(9/100:ℝ) := by simpa [H] using ha
  have hex : 3/10 + 9/100 * (2:ℕ) < (1:ℝ) := by norm_num
  have h : ((s.prod id:ℕ):ℝ) * (a:ℝ)^2 < H := by
    refine lt_of_le_of_lt (mul_le_mul hs (pow_le_pow_left₀ (Nat.cast_nonneg _) ha' 2)
      (by positivity) (by positivity)) ?_
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
    exact (Real.rpow_lt_rpow_of_exponent_lt hH hex).trans_eq (Real.rpow_one _)
  unfold H at h
  exact_mod_cast h

theorem permitted {d : ℕ} (hk : 0 < k) (hmark : 25/128 ≤ m)
    (hcap : ∀ p ∈ P, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ))
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hm : marked (fun _ => bad k m) 0 P d ≠ 0) :
    rosserPermitted P (2^k) false d ∧ d.primeFactors.card = 4 := by
  obtain ⟨s,hs,rfl⟩ := marked_support hm
  obtain ⟨hsub,hb⟩ := mem_badSets.mp hs
  have hb' : bad k m s := hb
  have hcap' (p : ℕ) (hp : p ∈ s) := hcap _ (hsub hp)
  have hp (p : ℕ) (hp : p ∈ s) := (hP _ (hsub hp)).1
  have hpf := primeSet_factors hp
  have hpos := primeSet_prod_pos hp
  have ha : ((1:ℕ):ℝ) ≤ (2^k:ℝ)^(9/100:ℝ) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
  refine ⟨⟨(marked_nonzero hP hm).1,by simpa using level_lt hk hmark hb' hcap' ha,?_⟩,by rw [hpf]; exact hb'.1⟩
  change LowerRosserAdmissibleSet (2^k) (s.prod id).primeFactors
  rw [hpf]
  intro p hp' _
  have hd : (s.filter fun q => p ≤ q).prod id ∣ s.prod id :=
    prod_dvd_prod_of_subset _ _ id (filter_subset _ _)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos hd)) (level_lt hk hmark hb' hcap' (hcap' p hp'))

theorem flag {d : ℕ} {j : Fin 4 → ℕ} (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hn : rosserBoxCount P j (2^k) false d ≠ 0) :
    (∃ x ∈ Fintype.piFinset (fun s => primeBin P (j s)), StrictAnti x ∧ bad k m (tuplePrimes x)) ↔
      marked (fun _ => bad k m) 0 P d ≠ 0 := by
  unfold rosserBoxCount at hn
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  have ht : tupleRosserCut (2^k) false x ∧ (∏ a,x a) = d := by
    by_contra hn
    exact h (ite_eq_right hn)
  have hm (a : Fin 4) : x a ∈ P := (mem_filter.mp (Fintype.mem_piFinset.mp hx a)).1
  have hsub : tuplePrimes x ⊆ P := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact hm _
  have he : d = (tuplePrimes x).prod id := by
    rw [← ht.2,tuplePrimes,prod_image ht.1.1.injective.injOn]
    rfl
  rw [he,marked_prod (fun p hp => (hP p hp).1) hsub]
  constructor
  · rintro ⟨y,hy,hay,hb⟩
    have heq : (fun t => bin k (y t)) = (fun t => bin k (x t)) := by
      funext t
      have h₁ := (mem_filter.mp (Fintype.mem_piFinset.mp hx t)).2
      have h₂ := (mem_filter.mp (Fintype.mem_piFinset.mp hy t)).2
      rw [bin,bin,h₁,h₂]
    have hb' := same_bad hay ht.1.1 heq hb
    rw [ite_eq_left hb']
    exact one_ne_zero
  · intro hne
    exact ⟨x,hx,ht.1.1,Classical.byContradiction fun hn => hne (ite_eq_right hn)⟩

end MarkBox

theorem chosen_eq (hk : 0 < k) (hm : 25/128 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hcap : ∀ p ∈ P, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) (d : ℕ) :
    marked (fun _ => bad k m) 0 P d =
      (∑ j ∈ chosen k P m, rosserBoxCount P j (2^k) false d).re := by
  have hcap' (p : ℕ) (hp : p ∈ P) : p ≤ 2^k := by
    have h := (hcap p hp).trans ((Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by norm_num : (9/100:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
    exact_mod_cast h
  rw [chosen,sum_filter]
  by_cases hzero : marked (fun _ => bad k m) 0 P d = 0
  · rw [hzero,sum_eq_zero,Complex.zero_re]
    intro j _
    by_cases he : rosserBoxCount P j (2^k) false d = 0
    · simp [he]
    exact ite_eq_right (fun h => (MarkBox.flag (m := m) hP he).mp h hzero)
  have hcount := rosser_degree_eq_count P (2^k) 4 d false (fun p hp => (hP p hp).1)
  obtain ⟨hperm,hcard⟩ := MarkBox.permitted hk hm hcap hP hzero
  rw [ite_eq_left hcard,rosser_signed_indicator,ite_eq_left hperm,hcard] at hcount
  have ht : (rosserDegreeCount P 4 (2^k) false d).re = 1 :=
    mul_left_cancel₀ (show (-1:ℝ)^4 ≠ 0 by simp) (hcount.symm.trans (mul_one _).symm)
  rw [(marked_nonzero hP hzero).2.2.2.2,← ht,rosserDegreeCount,
    rosser_group_by_bins P (2^k) 4 (2^k) d false hcap']
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases he : rosserBoxCount P j (2^k) false d = 0
  · simp [he]
  exact (ite_eq_left ((MarkBox.flag (m := m) hP he).mpr hzero)).symm

end WangS4.Pack

end
end

section

/-!
The marked prime is larger than every sieve prime. Hence the three
totient masses multiply without a diagonal or a coprimality loss.
-/
noncomputable section
namespace WangS4.Ordinary
open Finset WangSieve Dyadic2k.RI

variable {N k q : ℕ} {x y z η : ℝ} {seed : ArithmeticFunction ℝ}

theorem mark_support : Supported ⌊(N:ℝ)^y⌋₊ (markWeight N x y) := by
  intro p hp
  by_contra h
  have hm := mem_marks.mp (markWeight_mem h)
  exact hp ⟨hm.2.2.1,Nat.le_floor hm.2.2.2.2.2.le⟩

theorem mark_mass (N : ℕ) (x y : ℝ) :
    oddTotientMass ⌊(N:ℝ)^y⌋₊ (markWeight N x y) = ∑ q ∈ marks N x y, phiWeight q := by
  unfold oddTotientMass
  trans ∑ q ∈ marks N x y, markWeight N x y q / (q.totient : ℝ)
  · symm
    apply sum_subset
    · intro p hp
      obtain ⟨_,hpr,ho,_,_,hu⟩ := mem_marks.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,Nat.le_floor hu.le⟩,ho⟩
    intro p _ hp
    rw [markWeight_apply,ite_eq_right hp,zero_div]
  refine sum_congr rfl (fun q hq => ?_)
  have hpr := (mem_marks.mp hq).2.1
  rw [markWeight_apply,ite_eq_left hq,Nat.totient_prime hpr,
    Nat.cast_sub hpr.pos,Nat.cast_one,phiWeight]

theorem mark_sum_nonneg (N : ℕ) (x y : ℝ) : 0 ≤ ∑ q ∈ marks N x y, phiWeight q := by
  refine sum_nonneg fun q hq => ?_
  have h := mem_marks.mp hq
  exact (phiWeight_bounds (h.2.1.odd_iff.mp h.2.2.1)).1

theorem upper_budget (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 54522/100000) :
    ⌊(N:ℝ)^y⌋₊ * (smallLevel N * ⌊(N:ℝ)^z⌋₊) ≤ WangS4.totalLevel k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hg (r : ℝ) (hr : 0 ≤ r) : (⌊(N:ℝ)^r⌋₊ : ℝ) ≤ ((2^k:ℕ):ℝ)^r :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr)
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul]
  refine le_trans (mul_le_mul (hg _ hy)
    (mul_le_mul (hg _ (by norm_num : (0:ℝ) ≤ 1/100000)) (hg _ hz)
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add h0, ← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [h])

theorem tail_support (hs : Seed η N seed) (z : ℝ) :
    Supported (smallLevel N * ⌊(N:ℝ)^z⌋₊)
      (seed * rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true) :=
  oddSupport_convolution le_rfl hs.support
    (rosser_support (fun _ h => band_info h) le_rfl)

theorem upper_support (hs : Seed η N seed) (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 54522/100000) :
    Supported (WangS4.totalLevel k) (upperWeight η x y z N seed) :=
  oddSupport_convolution (upper_budget hu hy hz h) mark_support (tail_support hs z)

theorem rosser_large_prime (η : ℝ) (N D : ℕ) :
    HasPrimeSupport (largeQ η N) (rosserArithmeticWeight (largeQ η N) D true) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ h => band_info h) hn).2.2.2

theorem upper_inner_prime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N) (D : ℕ) :
    HasPrimeSupport (primeSet (9/100) N)
      (seed * rosserArithmeticWeight (largeQ η N) D true) := by
  rw [← band_union hN hη]
  exact prime_support_mul (prime_support_le hs.prime subset_union_left)
    (prime_support_le (rosser_large_prime η N D) subset_union_right)

theorem mark_prime_coprime (hN : 1 < N) (hx : 9/100 < x) (hm : q ∈ marks N x y)
    {f : ArithmeticFunction ℝ} (hf : HasPrimeSupport (primeSet (9/100) N) f)
    {r : ℕ} (hr : f r ≠ 0) : q.Coprime r := by
  have hp := (mem_marks.mp hm).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hs := hf _ hr (Nat.mem_primeFactors.mpr ⟨hp,hd,fun h => hr (by simp [h])⟩)
  exact (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN : (1:ℝ) < N) hx).not_ge
    ((mem_marks.mp hm).2.2.2.2.1.trans (primeSet_mem.mp hs).2.2.2)

theorem mass_identity (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 < N)
    (hu : N ≤ 2^k) (hx : 9/100 < x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 54522/100000) :
    oddTotientMass (WangS4.totalLevel k) (upperWeight η x y z N seed) =
      (∑ q ∈ marks N x y, phiWeight q) *
        (oddTotientMass (smallLevel N) seed *
          oddTotientMass ⌊(N:ℝ)^z⌋₊ (rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true)) := by
  rw [upperWeight, oddTotientMass_convolution (upper_budget hu hy hz h)
    mark_support (tail_support hs z)
    (fun _ _ hq hr => mark_prime_coprime hN hx (markWeight_mem hq)
      (upper_inner_prime hs hη hN.le _) hr),
    mark_mass, oddTotientMass_convolution (g := rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true)
      le_rfl hs.support
      (rosser_support (fun _ h => band_info h) le_rfl)
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η (9/100) N)
        hs.prime (rosser_large_prime η N _))]

end WangS4.Ordinary

end
end
