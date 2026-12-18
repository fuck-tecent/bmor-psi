import Mathlib

noncomputable section
namespace WM
open scoped Classical
open Finset

abbrev Seq := ℕ → ℝ
abbrev Pt := ℕ × ℕ

def S (a : Seq) (N t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 (min N t), a i * ∑ j ∈ Icc 1 (min N (t-i)), a j
def P (a : Seq) (N : ℕ) : ℝ :=
  (range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
def C (a : Seq) (N k : ℕ) : ℝ := ∑ i ∈ Icc 1 (N-k), a i*a (i+k)
def T (a : Seq) (N i j : ℕ) : ℝ :=
  ∑ x ∈ Icc 1 (N-j), a x*a (x+i)*a (x+j)
def ok (a : Seq) (N : ℕ) : Prop :=
  a 1 = 1 ∧ a N = 1 ∧ (∑ i ∈ Icc 1 N, a i) = 0 ∧
  ∀ i ∈ Icc 1 N, a i = -1 ∨ a i = 0 ∨ a i = 1
def free (N : ℕ) (a b : Seq) : Prop :=
  (∑ i ∈ Icc 1 N, (i:ℝ)*a i) = (∑ i ∈ Icc 1 N, (i:ℝ)*b i) ∧
  ∀ k < N, C a N k = C b N k
def supp (N : ℕ) (a : Seq) : Finset ℕ := (Icc 1 N).filter fun i => a i ≠ 0
def A (N : ℕ) (a : Seq) : Prop := ok a N ∧ (supp N a).card ≤ 12
def J (N : ℕ) : Finset Pt := ((range N) ×ˢ (range N)).filter fun p => p.1 ≤ p.2
def same (N : ℕ) (Q : Finset Pt) (a b : Seq) : Prop :=
  free N a b ∧ ∀ p ∈ Q, T a N p.1 p.2 = T b N p.1 p.2
def solves (N : ℕ) (Q : Finset Pt) : Prop :=
  ∀ a b, A N a → A N b → same N Q a b → P a N = P b N
def Rand (N K : ℕ) : Prop :=
  ∀ m ≤ (J N).card, let U := (J N).powersetCard m
  ∀ f : Finset Pt → Seq → ℝ,
   (∀ Q ∈ U, ∀ a b, A N a → A N b → same N Q a b → f Q a = f Q b) →
   (∀ a, A N a → 2*U.card ≤ 3*(U.filter fun Q => f Q a = P a N).card) →
   N^2 ≤ K*m
def Adapt (N K : ℕ) : Prop :=
  ∀ a, A N a → ∃ Q ⊆ J N, Q.card ≤ K ∧
    ∀ b c, A N b → A N c → free N a b → same N Q b c → P b N = P c N

end WM
end

noncomputable section
namespace WM
open scoped Classical
open Finset

def spike (p i : ℕ) : ℝ := if i = p then 1 else 0

def word (N a b c e : ℕ) (i : ℕ) : ℝ :=
  spike 1 i - spike a i - spike b i - spike c i + spike e i + spike N i

structure Ordered (N a b c e : ℕ) : Prop where
  ha : 1 < a
  hb : a < b
  hc : b < c
  he : c < e
  hn : e < N

def line (N a b c e : ℕ) (f : Seq) : ℝ :=
  f 1 - f a - f b - f c + f e + f N

theorem sum_word {N a b c e : ℕ} (h : Ordered N a b c e) (f : Seq) :
    (∑ i ∈ Icc 1 N, word N a b c e i * f i) = line N a b c e f := by
  have hs (p : ℕ) (hp : p ∈ Icc 1 N) :
      (∑ i ∈ Icc 1 N, spike p i * f i) = f p := by
    simp [spike, ite_mul, hp]
  obtain ⟨_,_,_,_,_⟩ := h
  simp only [word, line, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  repeat' rw [hs _ (mem_Icc.mpr (by constructor <;> omega))]

theorem word_supp {N a b c e i : ℕ} (hi : word N a b c e i ≠ 0) :
    i ∈ ({1,a,b,c,e,N} : Finset ℕ) := by
  by_contra he
  simp only [mem_insert,mem_singleton] at he
  push Not at he
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := he
  exact hi (by simp [word,spike,h1,h2,h3,h4,h5,h6])

theorem word_ok {N a b c e : ℕ} (h : Ordered N a b c e) : A N (word N a b c e) := by
  have hs := sum_word h (fun _ => 1)
  obtain ⟨ha,hb,hc,he,hn⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp (disch := omega) [word,spike, ite_eq_right]
  · simp (disch := omega) [word,spike, ite_eq_right]
  · simpa [line] using hs
  · intro i _
    by_cases h : word N a b c e i = 0
    · exact Or.inr (Or.inl h)
    have hi := word_supp h
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := omega) [word,spike, ite_eq_right]
  · suffices (supp N (word N a b c e)).card ≤ ({1,a,b,c,e,N} : Finset ℕ).card by
      apply this.trans
      have t := card_insert_le 1 ({a,b,c,e,N} : Finset ℕ)
      have u := card_insert_le a ({b,c,e,N} : Finset ℕ)
      have v := card_insert_le b ({c,e,N} : Finset ℕ)
      have w := card_insert_le c ({e,N} : Finset ℕ)
      have x := card_insert_le e ({N} : Finset ℕ)
      rw [card_singleton] at x
      omega
    exact card_le_card (fun _ hi => word_supp (mem_filter.mp hi).2)

def step (t p : ℕ) : ℝ := if p ≤ t then 1 else 0

theorem S_word {N a b c e : ℕ} (h : Ordered N a b c e) (t : ℕ) :
    S (word N a b c e) N t =
    line N a b c e (fun i => line N a b c e (fun j => step t (i+j))) := by
  let w := word N a b c e
  have aux (i : ℕ) :
      line N a b c e (fun j => step t (i+j)) = ∑ j ∈ Icc 1 (min N (t-i)), w j := by
    rw [← sum_word h]
    symm
    calc
      _ = ∑ j ∈ Icc 1 (min N (t-i)), w j * step t (i+j) := by
        apply sum_congr rfl
        intro j hj
        have hm := mem_Icc.mp hj
        have := le_min_iff.mp hm.2
        rw [step, ite_eq_left (by omega), mul_one]
      _ = _ := by
        apply sum_subset
        · intro j hj
          rw [mem_Icc] at hj ⊢
          exact ⟨hj.1,le_trans hj.2 (min_le_left _ _)⟩
        intro j hj hn
        simp only [mem_Icc,le_min_iff] at hj hn
        rw [step, ite_eq_right (by omega), mul_zero]
  rw [← sum_word h]
  simp_rw [aux]
  unfold S
  apply sum_subset
  · intro j hj
    rw [mem_Icc] at hj ⊢
    exact ⟨hj.1,le_trans hj.2 (min_le_left _ _)⟩
  intro i hi hn
  simp only [mem_Icc,le_min_iff] at hi hn
  simp [show t-i=0 by omega]

theorem C_word {N a b c e : ℕ} (h : Ordered N a b c e) (k : ℕ) :
    C (word N a b c e) N k = line N a b c e (fun i => word N a b c e (i+k)) := by
  rw [← sum_word h]
  apply sum_subset
  · intro j hj
    simp only [mem_Icc] at hj ⊢
    omega
  intro i hi hn
  have hz : word N a b c e (i+k) = 0 := by
    by_contra hx
    have hm := word_supp hx
    obtain ⟨_,_,_,_,_⟩ := h
    simp only [mem_insert,mem_singleton] at hm
    simp only [mem_Icc] at hi hn
    omega
  rw [hz,mul_zero]

theorem mom_word {N a b c e : ℕ} (h : Ordered N a b c e) :
    (∑ i ∈ Icc 1 N, (i:ℝ)*word N a b c e i) =
    (1:ℝ) - a - b - c + e + N := by
  calc
    _ = ∑ i ∈ Icc 1 N, word N a b c e i * (i:ℝ) := sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by simpa [line] using sum_word h (fun i => i)
end WM
end

noncomputable section
namespace WM
open scoped Classical
open Finset

def leftRow (N u v : ℕ) : Seq :=
  word N (1+v) (1+2*u) (1+u+2*v) (1+3*u+v)
def rightRow (N u v : ℕ) : Seq :=
  word N (1+u) (1+2*v) (1+u+2*v) (1+2*u+2*v)
structure Fits (N u v : ℕ) : Prop where
  endpt : N = 1+3*u+2*v
  low : 3*u < 2*v
  high : v < 2*u

def PairLaw : Prop :=
  ∀ N u v : ℕ, Fits N u v →
    A N (leftRow N u v) ∧ A N (rightRow N u v) ∧
    free N (leftRow N u v) (rightRow N u v) ∧ P (leftRow N u v) N ≠ P (rightRow N u v) N

theorem left_order {N u v : ℕ} (h : Fits N u v) :
    Ordered N (1+v) (1+2*u) (1+u+2*v) (1+3*u+v) := by
  obtain ⟨h1,h2,h3⟩ := h
  constructor <;> omega

theorem right_order {N u v : ℕ} (h : Fits N u v) :
    Ordered N (1+u) (1+2*v) (1+u+2*v) (1+2*u+2*v) := by
  obtain ⟨h1,h2,h3⟩ := h
  constructor <;> omega

end WM
end

noncomputable section
namespace WM
open scoped Classical
open Finset

set_option maxHeartbeats 1200000 in
theorem pair_free {N u v : ℕ} (h : Fits N u v) :
    free N (leftRow N u v) (rightRow N u v) := by
  unfold leftRow rightRow
  constructor
  · rw [mom_word (left_order h),mom_word (right_order h)]
    push_cast
    ring
  intro k _
  rw [C_word (left_order h),C_word (right_order h)]
  obtain ⟨hN,hlo,hhi⟩ := h
  subst N
  have l01 : ((1)+k = (1+v)) ↔ k = v := by omega
  have l02 : ((1)+k = (1+2*u)) ↔ k = 2*u := by omega
  have l03 : ((1)+k = (1+u+2*v)) ↔ k = u+2*v := by omega
  have l04 : ((1)+k = (1+3*u+v)) ↔ k = 3*u+v := by omega
  have l05 : ((1)+k = (1+3*u+2*v)) ↔ k = 3*u+2*v := by omega
  have l10 : ¬((1+v)+k = (1)) := by omega
  have l12 : ((1+v)+k = (1+2*u)) ↔ k+v = 2*u := by omega
  have l13 : ((1+v)+k = (1+u+2*v)) ↔ k = u+v := by omega
  have l14 : ((1+v)+k = (1+3*u+v)) ↔ k = 3*u := by omega
  have l15 : ((1+v)+k = (1+3*u+2*v)) ↔ k = 3*u+v := by omega
  have l20 : ¬((1+2*u)+k = (1)) := by omega
  have l21 : ¬((1+2*u)+k = (1+v)) := by omega
  have l23 : ((1+2*u)+k = (1+u+2*v)) ↔ k+u = 2*v := by omega
  have l24 : ((1+2*u)+k = (1+3*u+v)) ↔ k = u+v := by omega
  have l25 : ((1+2*u)+k = (1+3*u+2*v)) ↔ k = u+2*v := by omega
  have l30 : ¬((1+u+2*v)+k = (1)) := by omega
  have l31 : ¬((1+u+2*v)+k = (1+v)) := by omega
  have l32 : ¬((1+u+2*v)+k = (1+2*u)) := by omega
  have l34 : ((1+u+2*v)+k = (1+3*u+v)) ↔ k+v = 2*u := by omega
  have l35 : ((1+u+2*v)+k = (1+3*u+2*v)) ↔ k = 2*u := by omega
  have l40 : ¬((1+3*u+v)+k = (1)) := by omega
  have l41 : ¬((1+3*u+v)+k = (1+v)) := by omega
  have l42 : ¬((1+3*u+v)+k = (1+2*u)) := by omega
  have l43 : ¬((1+3*u+v)+k = (1+u+2*v)) := by omega
  have l45 : ((1+3*u+v)+k = (1+3*u+2*v)) ↔ k = v := by omega
  have l50 : ¬((1+3*u+2*v)+k = (1)) := by omega
  have l51 : ¬((1+3*u+2*v)+k = (1+v)) := by omega
  have l52 : ¬((1+3*u+2*v)+k = (1+2*u)) := by omega
  have l53 : ¬((1+3*u+2*v)+k = (1+u+2*v)) := by omega
  have l54 : ¬((1+3*u+2*v)+k = (1+3*u+v)) := by omega
  have r01 : ((1)+k = (1+u)) ↔ k = u := by omega
  have r02 : ((1)+k = (1+2*v)) ↔ k = 2*v := by omega
  have r04 : ((1)+k = (1+2*u+2*v)) ↔ k = 2*u+2*v := by omega
  have r10 : ¬((1+u)+k = (1)) := by omega
  have r12 : ((1+u)+k = (1+2*v)) ↔ k+u = 2*v := by omega
  have r13 : ((1+u)+k = (1+u+2*v)) ↔ k = 2*v := by omega
  have r14 : ((1+u)+k = (1+2*u+2*v)) ↔ k = u+2*v := by omega
  have r15 : ((1+u)+k = (1+3*u+2*v)) ↔ k = 2*u+2*v := by omega
  have r20 : ¬((1+2*v)+k = (1)) := by omega
  have r21 : ¬((1+2*v)+k = (1+u)) := by omega
  have r23 : ((1+2*v)+k = (1+u+2*v)) ↔ k = u := by omega
  have r24 : ((1+2*v)+k = (1+2*u+2*v)) ↔ k = 2*u := by omega
  have r25 : ((1+2*v)+k = (1+3*u+2*v)) ↔ k = 3*u := by omega
  have r31 : ¬((1+u+2*v)+k = (1+u)) := by omega
  have r32 : ¬((1+u+2*v)+k = (1+2*v)) := by omega
  have r34 : ((1+u+2*v)+k = (1+2*u+2*v)) ↔ k = u := by omega
  have r40 : ¬((1+2*u+2*v)+k = (1)) := by omega
  have r41 : ¬((1+2*u+2*v)+k = (1+u)) := by omega
  have r42 : ¬((1+2*u+2*v)+k = (1+2*v)) := by omega
  have r43 : ¬((1+2*u+2*v)+k = (1+u+2*v)) := by omega
  have r45 : ((1+2*u+2*v)+k = (1+3*u+2*v)) ↔ k = u := by omega
  have r51 : ¬((1+3*u+2*v)+k = (1+u)) := by omega
  have r52 : ¬((1+3*u+2*v)+k = (1+2*v)) := by omega
  have r54 : ¬((1+3*u+2*v)+k = (1+2*u+2*v)) := by omega
  simp only [line, word, spike, Nat.add_eq_left, l01, l02, l03, l04, l05, l10, l12, l13, l14, l15, l20, l21, l23, l24, l25,
    l30, l31, l32, l34, l35, l40, l41, l42, l43, l45, l50, l51, l52, l53, l54,
    r01, r02, r04, r10, r12, r13, r14, r15, r20, r21, r23, r24, r25,
    r31, r32, r34, r40, r41, r42, r43, r45, r51, r52, r54, ite_false]
  ring

end WM
end

noncomputable section
namespace WM
open scoped Classical
open Finset

set_option maxHeartbeats 800000 in
theorem left_high {N u v : ℕ} (h : Fits N u v) :
    5 ≤ P (leftRow N u v) N := by
  have hN : 1 ≤ N := by have := h.endpt; omega
  have hval : S (leftRow N u v) N (N+1) = 5 := by
    rw [leftRow, S_word (left_order h)]
    obtain ⟨he,hl,hh⟩ := h
    subst N
    simp (disch := omega) [line, step, ite_eq_left, ite_eq_right]
    norm_num
  unfold P
  have hx : N+1 ∈ range (2*N+1) := mem_range.mpr (by omega)
  have hb := le_sup' (f := fun t => |S (leftRow N u v) N t|) hx
  simpa only [hval, abs_of_pos (by norm_num : (0:ℝ) < 5)] using hb

set_option maxHeartbeats 1100000 in
theorem S_right {N u v : ℕ} (h : Fits N u v) (t : ℕ) :
    S (rightRow N u v) N t =
      step t (2) - 2*step t (2+u) + step t (2+2*u)
       - 2*step t (2+2*v) + 4*step t (2+2*u+2*v) + step t (2+4*v)
       - 2*step t (2+4*u+2*v) + 2*step t (2+u+4*v) - step t (2+2*u+4*v)
       - 4*step t (2+3*u+4*v) - step t (2+4*u+4*v) + 2*step t (2+5*u+4*v)
       + step t (2+6*u+4*v) := by
  rw [rightRow, S_word (right_order h), h.endpt]
  simp only [line]
  ring_nf

theorem step_mono (t : ℕ) {i j : ℕ} (h : i ≤ j) : step t j ≤ step t i := by
  unfold step
  split_ifs <;> first | omega | norm_num

set_option maxHeartbeats 800000 in
theorem right_low {N u v : ℕ} (h : Fits N u v) :
    P (rightRow N u v) N ≤ 3 := by
  apply sup'_le
  intro t _
  rw [S_right h, abs_le]
  have hl := h.low
  have hh := h.high
  have h0 : step t (2) ≤ 1 := by unfold step; split <;> norm_num
  have h1 : step t (2+u) ≤ step t (2) := step_mono _ (by omega)
  have h2 : step t (2+2*u) ≤ step t (2+u) := step_mono _ (by omega)
  have h3 : step t (2+2*v) ≤ step t (2+2*u) := step_mono _ (by omega)
  have h4 : step t (2+2*u+2*v) ≤ step t (2+2*v) := step_mono _ (by omega)
  have h5 : step t (2+4*v) ≤ step t (2+2*u+2*v) := step_mono _ (by omega)
  have h6 : step t (2+4*u+2*v) ≤ step t (2+4*v) := step_mono _ (by omega)
  have h7 : step t (2+u+4*v) ≤ step t (2+4*u+2*v) := step_mono _ (by omega)
  have h8 : step t (2+2*u+4*v) ≤ step t (2+u+4*v) := step_mono _ (by omega)
  have h9 : step t (2+3*u+4*v) ≤ step t (2+2*u+4*v) := step_mono _ (by omega)
  have h10 : step t (2+4*u+4*v) ≤ step t (2+3*u+4*v) := step_mono _ (by omega)
  have h11 : step t (2+5*u+4*v) ≤ step t (2+4*u+4*v) := step_mono _ (by omega)
  have h12 : step t (2+6*u+4*v) ≤ step t (2+5*u+4*v) := step_mono _ (by omega)
  have h13 : 0 ≤ step t (2+6*u+4*v) := by unfold step; split <;> norm_num
  constructor <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]

theorem example_pair : PairLaw := by
  intro N u v h
  refine ⟨word_ok (left_order h), word_ok (right_order h), pair_free h, ?_⟩
  exact ne_of_gt ((right_low h).trans_lt (lt_of_lt_of_le (by norm_num) (left_high h)))

end WM
end

noncomputable section
namespace WM
open scoped Classical
open Finset

private theorem peak_congr {N : ℕ} {b c : Seq}
    (h : ∀ i ∈ Icc 1 N, b i = c i) : P b N = P c N := by
  unfold P
  apply sup'_congr _ rfl
  intro t _
  apply congrArg (fun z : ℝ => |z|)
  unfold S
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  rw [h i (mem_Icc.mpr ⟨hi₁, le_trans hi₂ (min_le_left _ _)⟩)]
  apply congrArg (fun z : ℝ => c i * z)
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  exact h j (mem_Icc.mpr ⟨hj₁, le_trans hj₂ (min_le_left _ _)⟩)

private def reading (N i : ℕ) : Pt := (i-1,N-1)

private theorem read_value {N i : ℕ} {b : Seq} (hb : A N b)
    (hi : i ∈ Icc 1 N) : T b N (i-1) (N-1) = b i := by
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  unfold T
  rw [show N - (N-1) = 1 by omega, Icc_self, sum_singleton,
    show 1 + (i-1) = i by omega, show 1 + (N-1) = N by omega,
    hb.1.1, hb.1.2.1, one_mul, mul_one]

private theorem readings_valid {N : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Icc 1 N) : R.image (reading N) ⊆ J N := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp (hR hi)
  simp only [J, reading, mem_filter, mem_product, mem_range]
  omega

private theorem readings_solve {N : ℕ} {R : Finset ℕ} {b c : Seq}
    (hb : A N b) (hc : A N c)
    (hR : supp N b ⊆ R) (hR' : supp N c ⊆ R)
    (hs : same N (R.image (reading N)) b c) : P b N = P c N := by
  apply peak_congr
  intro i hi
  by_cases hr : i ∈ R
  · have h := hs.2 (reading N i) (mem_image_of_mem _ hr)
    exact (read_value hb hi).symm.trans (h.trans (read_value hc hi))
  · have hb0 : b i = 0 := by
      by_contra hn
      exact hr (hR (mem_filter.mpr ⟨hi, hn⟩))
    have hc0 : c i = 0 := by
      by_contra hn
      exact hr (hR' (mem_filter.mpr ⟨hi, hn⟩))
    exact hb0.trans hc0.symm

theorem linear_upper (N : ℕ) (hN : 2 ≤ N) : ∃ Q ⊆ J N, Q.card ≤ N ∧ solves N Q := by
  refine ⟨(Icc 1 N).image (reading N), readings_valid (Subset.refl _),
    card_image_le.trans ?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  · intro b c hb hc hs
    exact readings_solve hb hc (filter_subset _ _) (filter_subset _ _) hs

private abbrev Slot := Fin 12
private def ListsSupp (x : Slot → ℕ) (U : Finset ℕ) :=
  (∀ i, x i ∈ U) ∧ (∀ t ∈ U, ∃ i, x i = t)

private theorem list_supp {N : ℕ} (hN : 2 ≤ N) {a : Seq} (ha : A N a) :
    ∃ x, ListsSupp x (supp N a) := by
  let U := supp N a
  have ho : 1 ∈ U := mem_filter.mpr ⟨mem_Icc.mpr (by omega), by rw [ha.1.1]; exact one_ne_zero⟩
  let e := U.equivFin
  let x : Slot → U := fun i => if h : i.val < U.card then e.symm ⟨i.val,h⟩ else ⟨1,ho⟩
  refine ⟨fun i => (x i).val, fun i => (x i).property, ?_⟩
  intro t ht
  let z : U := ⟨t, ht⟩
  let i : Slot := ⟨(e z).val, lt_of_lt_of_le (e z).isLt ha.2⟩
  have he : x i = z := by
    dsimp only [x, i]
    rw [dite_eq_left (e z).isLt]
    exact e.symm_apply_apply z
  exact ⟨i, congrArg Subtype.val he⟩

private theorem appears_pos {N p q : ℕ} {a b : Seq} (hf : free N a b)
    (hp : p ∈ supp N b) (hq : q ∈ supp N b) (hlt : p < q)
    (hu : ∀ u ∈ supp N b, ∀ v ∈ supp N b,
      (v : ℤ) - u = (q : ℤ) - p → u = p ∧ v = q) :
    ∃ u ∈ supp N a, ∃ v ∈ supp N a, (v : ℤ) - u = (q : ℤ) - p := by
  obtain ⟨hp', hbp⟩ := mem_filter.mp hp
  obtain ⟨hq', hbq⟩ := mem_filter.mp hq
  obtain ⟨hp₁, hp₂⟩ := mem_Icc.mp hp'
  obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq'
  let k := q - p
  have hk : k < N := by omega
  have hh : C a N k ≠ 0 := by
    rw [hf.2 k hk]
    unfold C
    rw [sum_eq_single_of_mem p (mem_Icc.mpr (by omega))]
    · rw [show p + k = q by omega]
      exact mul_ne_zero hbp hbq
    · intro t ht hne
      obtain ⟨ht₁, ht₂⟩ := mem_Icc.mp ht
      by_contra h
      have ht' : t ∈ supp N b :=
        mem_filter.mpr ⟨mem_Icc.mpr (by omega), left_ne_zero_of_mul h⟩
      have ht'' : t+k ∈ supp N b :=
        mem_filter.mpr ⟨mem_Icc.mpr (by omega), right_ne_zero_of_mul h⟩
      exact hne (hu t ht' (t+k) ht'' (by omega)).1
  unfold C at hh
  obtain ⟨t, ht, ht'⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨ht₁, ht₂⟩ := mem_Icc.mp ht
  exact ⟨t, mem_filter.mpr ⟨mem_Icc.mpr (by omega), left_ne_zero_of_mul ht'⟩,
    t+k, mem_filter.mpr ⟨mem_Icc.mpr (by omega), right_ne_zero_of_mul ht'⟩, by omega⟩

private theorem appears {N p q : ℕ} {a b : Seq} (hf : free N a b)
    (hp : p ∈ supp N b) (hq : q ∈ supp N b) (hne : p ≠ q)
    (hu : ∀ u ∈ supp N b, ∀ v ∈ supp N b,
      (v : ℤ) - u = (q : ℤ) - p → u = p ∧ v = q) :
    ∃ u ∈ supp N a, ∃ v ∈ supp N a, (v : ℤ) - u = (q : ℤ) - p := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact appears_pos hf hp hq h hu
  · have hu' : ∀ u ∈ supp N b, ∀ v ∈ supp N b,
        (v : ℤ) - u = (p : ℤ) - q → u = q ∧ v = p := by
      intro u huu v hv he
      exact (hu v hv u huu (by omega)).symm
    obtain ⟨u,huu,v,hv,he⟩ := appears_pos hf hq hp h hu'
    exact ⟨v,hv,u,huu,by omega⟩

private abbrev Quad := Slot × Slot × Slot × Slot
private abbrev Pattern := Finset Quad × Finset Quad

private def lag (x : Slot → ℕ) (i j : Slot) : ℤ := (x j : ℤ) - x i

private def comparisons (x z : Slot → ℕ) : Finset Quad :=
  univ.filter fun t => lag x t.1 t.2.1 = lag z t.2.2.1 t.2.2.2

private def pattern (z x : Slot → ℕ) : Pattern :=
  (comparisons x x, comparisons x z)

private theorem comparison_of_eq {x z y w : Slot → ℕ} {i j k l : Slot}
    (h : comparisons x z = comparisons y w) (he : lag x i j = lag z k l) :
    lag y i j = lag w k l := by
  have hm : (i,j,k,l) ∈ comparisons x z := by
    unfold comparisons
    exact mem_filter.mpr ⟨mem_univ _, he⟩
  rw [h] at hm
  unfold comparisons at hm
  exact (mem_filter.mp hm).2

private theorem extreme_pair (x d : Slot → ℤ) :
    ∃ i j, (∀ k, d i ≤ d k) ∧ (∀ k, d k ≤ d j) ∧
      (∀ k, d k = d i → x i ≤ x k) ∧ (∀ k, d k = d j → x k ≤ x j) := by
  obtain ⟨u, _, hu⟩ := exists_min_image univ d univ_nonempty
  obtain ⟨v, _, hv⟩ := exists_max_image univ d univ_nonempty
  obtain ⟨i, hi, hi'⟩ := exists_min_image (univ.filter fun k => d k = d u) x
    ⟨u, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨j, hj, hj'⟩ := exists_max_image (univ.filter fun k => d k = d v) x
    ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hiu := (mem_filter.mp hi).2
  have hjv := (mem_filter.mp hj).2
  refine ⟨i,j,fun k => ?_,fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · exact hiu.trans_le (hu k (mem_univ _))
  · exact (hv k (mem_univ _)).trans_eq hjv.symm
  · exact hi' k (mem_filter.mpr ⟨mem_univ _, hk.trans hiu⟩)
  · exact hj' k (mem_filter.mpr ⟨mem_univ _, hk.trans hjv⟩)

private theorem pattern_unique {N : ℕ} {a b : Seq} {z x y : Slot → ℕ}
    (hf : free N a b) (ha : ListsSupp z (supp N a))
    (hx : ListsSupp x (supp N b)) (he : pattern z x = pattern z y)
    (hlo : ∃ k, y k ≤ x k) (hhi : ∃ k, x k ≤ y k) : x = y := by
  have hxx : comparisons x x = comparisons y y := congrArg Prod.fst he
  have hxz : comparisons x z = comparisons y z := congrArg Prod.snd he
  let d (i : Slot) := (y i : ℤ) - x i
  obtain ⟨i,j,hmin,hmax,hleft,hright⟩ := extreme_pair (fun t => x t) d
  by_cases h : d i = d j
  · obtain ⟨l,hl⟩ := hlo
    obtain ⟨u,hu⟩ := hhi
    have h₁ := hmin l
    have h₂ := hmax u
    funext t
    have h₃ := hmin t
    have h₄ := hmax t
    dsimp only [d] at *
    omega
  have hn : x i ≠ x j := by
    intro heq
    have he' : lag x i j = lag x i i := by simp [lag, heq]
    have hy := comparison_of_eq hxx he'
    unfold lag at hy
    dsimp only [d] at h
    omega
  have hu : ∀ u ∈ supp N b, ∀ v ∈ supp N b,
      (v : ℤ) - u = (x j : ℤ) - x i → u = x i ∧ v = x j := by
    intro u huu v hv hvu
    obtain ⟨k,rfl⟩ := hx.2 u huu
    obtain ⟨l,rfl⟩ := hx.2 v hv
    have hyp := comparison_of_eq hxx (show lag x k l = lag x i j from hvu)
    have hd : d l - d k = d j - d i := by
      unfold lag at hyp
      dsimp only [d]
      omega
    have h₁ := hmin k
    have h₂ := hmax l
    have h₃ := hleft k (by omega)
    have h₄ := hright l (by omega)
    omega
  obtain ⟨u,huu,v,hv,heq⟩ := appears hf (hx.1 i) (hx.1 j) hn hu
  obtain ⟨k,rfl⟩ := ha.2 u huu
  obtain ⟨l,rfl⟩ := ha.2 v hv
  have hyp := comparison_of_eq hxz (show lag x i j = lag z k l from heq.symm)
  unfold lag at hyp
  dsimp only [d] at h
  omega

private theorem at_one {N : ℕ} (hN : 2 ≤ N) {a : Seq} (ha : A N a) :
    1 ∈ supp N a :=
  mem_filter.mpr ⟨mem_Icc.mpr (by omega), by rw [ha.1.1]; exact one_ne_zero⟩

private theorem representative {N : ℕ} (hN : 2 ≤ N) {a : Seq} {z : Slot → ℕ}
    (hz : ListsSupp z (supp N a)) (p : Pattern) :
    ∃ y : Slot → ℕ, ∀ b x, A N b → free N a b → ListsSupp x (supp N b) →
      pattern z x = p → x = y := by
  by_cases h : ∃ c y, A N c ∧ ListsSupp y (supp N c) ∧ pattern z y = p
  · obtain ⟨c,y,hc,hy,hp⟩ := h
    refine ⟨y, ?_⟩
    intro b x hb hf hx he
    refine pattern_unique hf hz hx (he.trans hp.symm) ?_ ?_
    · obtain ⟨k,hk⟩ := hy.2 1 (at_one hN hc)
      exact ⟨k, hk.trans_le (mem_Icc.mp (mem_filter.mp (hx.1 k)).1).1⟩
    · obtain ⟨k,hk⟩ := hx.2 1 (at_one hN hb)
      exact ⟨k, hk.trans_le (mem_Icc.mp (mem_filter.mp (hy.1 k)).1).1⟩
  · exact ⟨fun _ => 0, fun b x hb _ hx hp => (h ⟨b,x,hb,hx,hp⟩).elim⟩

private theorem readings_of_array {α : Type} [Fintype α] (N : ℕ) (r : α → ℕ) :
    ∃ R ⊆ Icc 1 N, R.card ≤ Fintype.card α ∧ ∀ k, r k ∈ Icc 1 N → r k ∈ R := by
  let U := univ.image r
  have hu : U.card ≤ Fintype.card α := card_image_le.trans card_univ.le
  refine ⟨U.filter fun i => i ∈ Icc 1 N, ?_, (card_filter_le _ _).trans hu, ?_⟩
  · exact fun _ hi => (mem_filter.mp hi).2
  · exact fun k hk => mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ k), hk⟩

theorem adaptive : ∃ K : ℕ, ∀ N : ℕ, 2 ≤ N → Adapt N K := by
  refine ⟨Fintype.card (Pattern × Slot), ?_⟩
  intro N hN a ha
  obtain ⟨z,hz⟩ := list_supp hN ha
  let r := fun p => Classical.choose (representative hN hz p)
  obtain ⟨R,hR,hcard,hmem⟩ := readings_of_array N (fun t : Pattern × Slot => r t.1 t.2)
  have covers : ∀ b, A N b → free N a b → supp N b ⊆ R := by
    intro b hb hf i hi
    obtain ⟨x,hx⟩ := list_supp hN hb
    obtain ⟨k,hk⟩ := hx.2 i hi
    have he : x = r (pattern z x) :=
      Classical.choose_spec (representative hN hz (pattern z x)) b x hb hf hx rfl
    have hval := (congrFun he.symm k).trans hk
    rw [← hval]
    exact hmem (pattern z x,k) (hval.symm ▸ (mem_filter.mp hi).1)
  refine ⟨R.image (reading N), readings_valid hR, card_image_le.trans hcard, ?_⟩
  · intro b c hb hc hf hs
    have hf' : free N a c := ⟨hf.1.trans hs.1.1,
      fun k hk => (hf.2 k hk).trans (hs.1.2 k hk)⟩
    exact readings_solve hb hc (covers b hb hf) (covers c hc hf') hs

end WM
end

noncomputable section
namespace WM
open scoped Classical
open Finset

private def diffInv (L s : ℕ) : ℕ → ℕ
  | 0 => (s+L)/3
  | 1 => (2*L-s)/4
  | 2 => (s+L)/4
  | 3 => (2*L-s)/3
  | 4 => (3*L-s)/7
  | 5 => s
  | 6 => (3*L-s)/6
  | 7 => (s+3*L)/8
  | 8 => (L-s)/2
  | 9 => (s+2*L)/6
  | _ => s/2

private def diffPars (L s : ℕ) : Finset ℕ := (range 11).image (diffInv L s)

set_option maxHeartbeats 1000000 in
private theorem left_diff {N u v x s : ℕ} (h : Fits N u v)
    (hx : leftRow N u v x ≠ 0) (hy : leftRow N u v (x+s) ≠ 0)
    (hs : s ≠ 0) (hl : s ≠ N-1) :
    u+v ∈ diffPars (N-1) s := by
  have h1 := word_supp hx
  have h2 := word_supp hy
  obtain ⟨hN, hlo, hhi⟩ := h
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with e|e|e|e|e|e <;> rcases h2 with f|f|f|f|f|f <;> try omega
  · refine mem_image.mpr ⟨0, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨1, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨2, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨3, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨4, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨5, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨6, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨3, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨7, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨5, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨2, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨4, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨1, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨0, by decide, ?_⟩
    simp only [diffInv]
    omega

set_option maxHeartbeats 1000000 in
private theorem right_diff {N u v x s : ℕ} (h : Fits N u v)
    (hx : rightRow N u v x ≠ 0) (hy : rightRow N u v (x+s) ≠ 0)
    (hs : s ≠ 0) (hl : s ≠ N-1) :
    u+v ∈ diffPars (N-1) s := by
  have h1 := word_supp hx
  have h2 := word_supp hy
  obtain ⟨hN, hlo, hhi⟩ := h
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with e|e|e|e|e|e <;> rcases h2 with f|f|f|f|f|f <;> try omega
  · refine mem_image.mpr ⟨8, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨9, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨2, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨10, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨7, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨9, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨2, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨10, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨8, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨1, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨6, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨8, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨1, by decide, ?_⟩
    simp only [diffInv]
    omega
  · refine mem_image.mpr ⟨8, by decide, ?_⟩
    simp only [diffInv]
    omega

private theorem T_diag_zero {N : ℕ} {a : Seq} (ha : A N a) : T a N 0 0 = 0 := by
  simp only [T, Nat.sub_zero, Nat.add_zero]
  refine Eq.trans ?_ ha.1.2.2.1
  apply sum_congr rfl
  intro x hx
  rcases ha.1.2.2.2 x hx with h|h|h <;> norm_num [h]

private theorem T_at_end {N i : ℕ} (hn : 1 ≤ N) {a : Seq} (ha : A N a)
    (hi : i = 0 ∨ i = N-1) : T a N i (N-1) = 1 := by
  have h1 : N-(N-1) = 1 := by omega
  have hN : 1+(N-1) = N := by omega
  rcases hi with rfl|rfl <;> simp [T,h1,hN,ha.1.1,ha.1.2.1]

private theorem T_absent {N i j s : ℕ} {a : Seq} (hs : s = i ∨ s = j)
    (h : ∀ x, a x ≠ 0 → a (x+s) ≠ 0 → False) : T a N i j = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases hx : a x = 0
  · simp [hx]
  have hz : a (x+s) = 0 := by_contra (h x hx)
  rcases hs with rfl|rfl <;> simp [hz]

private def allPars (N : ℕ) (p : Pt) : Finset ℕ :=
  diffPars (N-1) p.1 ∪ diffPars (N-1) p.2

private theorem allPars_card (N : ℕ) (p : Pt) : (allPars N p).card ≤ 22 := by
  have h (s : ℕ) : (diffPars (N-1) s).card ≤ 11 :=
    card_image_le.trans (card_range 11).le
  exact (card_union_le _ _).trans (Nat.add_le_add (h p.1) (h p.2))

private theorem agree_outside {N u v : ℕ} {p : Pt} (h : Fits N u v)
    (ha : A N (leftRow N u v)) (hb : A N (rightRow N u v))
    (hp : p ∈ J N) (ho : u+v ∉ allPars N p) :
    T (leftRow N u v) N p.1 p.2 = T (rightRow N u v) N p.1 p.2 := by
  have hle : p.1 ≤ p.2 := (mem_filter.mp hp).2
  have hlt : p.2 < N := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2
  have aux (s : ℕ) (hs : s = p.1 ∨ s = p.2) (hz : s ≠ 0) (he : s ≠ N-1) :
      T (leftRow N u v) N p.1 p.2 = T (rightRow N u v) N p.1 p.2 := by
    have hnot : u+v ∉ diffPars (N-1) s := by
      intro hw
      apply ho
      rcases hs with rfl|rfl
      · exact mem_union.mpr (.inl hw)
      · exact mem_union.mpr (.inr hw)
    have hL : T (leftRow N u v) N p.1 p.2 = 0 :=
      T_absent hs fun _ hx hy => hnot (left_diff h hx hy hz he)
    have hR : T (rightRow N u v) N p.1 p.2 = 0 :=
      T_absent hs fun _ hx hy => hnot (right_diff h hx hy hz he)
    exact hL.trans hR.symm
  by_cases hz : p.2 = 0
  · rw [hz, show p.1 = 0 by omega, T_diag_zero ha, T_diag_zero hb]
  by_cases he : p.2 = N-1
  · by_cases hi : p.1 = 0 ∨ p.1 = N-1
    · have hn : 1 ≤ N := by omega
      rw [he, T_at_end hn ha hi, T_at_end hn hb hi]
    · exact aux _ (.inl rfl) (by omega) (by omega)
  · exact aux _ (.inr rfl) hz he

private def paramRange (N : ℕ) : Finset ℕ :=
  Ioo (5*(N-1)/12) ((3*(N-1)+6)/7)

private theorem cover_params (h : PairLaw) {N : ℕ} {Q : Finset Pt}
    (hQ : Q ⊆ J N) (hsol : solves N Q) :
    paramRange N ⊆ Q.biUnion (allPars N) := by
  intro B hB
  obtain ⟨hl,hh⟩ := mem_Ioo.mp hB
  let u := N-1-2*B
  let v := 3*B+1-N
  have hfit : Fits N u v := by
    unfold u v
    constructor <;> omega
  have hsum : u+v = B := by
    unfold u v
    omega
  obtain ⟨ha,hb,hfree,hne⟩ := h N u v hfit
  by_contra hmiss
  apply hne
  apply hsol _ _ ha hb
  refine ⟨hfree, ?_⟩
  intro p hp
  apply agree_outside hfit ha hb (hQ hp)
  rw [hsum]
  exact fun hmem => hmiss (mem_biUnion.mpr ⟨p,hp,hmem⟩)

theorem linear_lower (h : PairLaw) :
    ∃ K : ℕ, ∀ N : ℕ, 1000 ≤ N → ∀ Q ⊆ J N, solves N Q → N ≤ K*Q.card := by
  refine ⟨2200, ?_⟩
  intro N hN Q hQ hsol
  have hlo : N ≤ 100 * (paramRange N).card := by
    rw [paramRange, Nat.card_Ioo]
    omega
  have hhi : (paramRange N).card ≤ 22 * Q.card := by
    calc
      _ ≤ (Q.biUnion (allPars N)).card := card_le_card (cover_params h hQ hsol)
      _ ≤ ∑ p ∈ Q, (allPars N p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ Q, 22 := sum_le_sum fun p _ => allPars_card N p
      _ = 22 * Q.card := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  omega

end WM
end

noncomputable section
namespace WM
open scoped Classical
open Finset

private def tripleSet (N : ℕ) (a : Seq) : Finset Pt :=
  ((supp N a) ×ˢ ((supp N a) ×ˢ (supp N a))).image fun t =>
    (t.2.1 - t.1, t.2.2 - t.1)

private theorem triple_card {N : ℕ} {a : Seq} (ha : A N a) :
    (tripleSet N a).card ≤ 1728 := by
  unfold tripleSet
  refine card_image_le.trans ?_
  rw [card_product, card_product]
  exact Nat.mul_le_mul ha.2 (Nat.mul_le_mul ha.2 ha.2)

private theorem triple_zero {N : ℕ} {a : Seq} {p : Pt} (hp : p ∈ J N)
    (ho : p ∉ tripleSet N a) : T a N p.1 p.2 = 0 := by
  have hab : p.1 ≤ p.2 := (mem_filter.mp hp).2
  unfold T
  refine sum_eq_zero ?_
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_Icc.mp hx
  by_cases h1 : a x = 0
  · simp [h1]
  by_cases h2 : a (x + p.1) = 0
  · simp [h2]
  by_cases h3 : a (x + p.2) = 0
  · simp [h3]
  exfalso
  apply ho
  refine mem_image.mpr ⟨(x, x + p.1, x + p.2), ?_, by simp⟩
  have hj : p.2 < N := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2
  have hxj := (Nat.le_sub_iff_add_le hj.le).mp hx2
  have h0 : x ∈ Icc 1 N := mem_Icc.mpr (by omega)
  have hi : x + p.1 ∈ Icc 1 N := mem_Icc.mpr (by omega)
  have he : x + p.2 ∈ Icc 1 N := mem_Icc.mpr (by omega)
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h0,h1⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨hi,h2⟩, mem_filter.mpr ⟨he,h3⟩⟩⟩

private theorem grid_lower (N : ℕ) : N^2 ≤ 2 * (J N).card := by
  have hsub : range N ×ˢ range N ⊆ J N ∪ (J N).image Prod.swap := by
    rintro ⟨i,j⟩ hij
    by_cases ilj : i ≤ j
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hij, ilj⟩))
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    exact mem_union.mpr (.inr (mem_image.mpr ⟨(j,i),
      mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩, show j ≤ i by omega⟩, rfl⟩))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product, card_range] at h
  rw [pow_two]
  have hi : ((J N).image Prod.swap).card ≤ (J N).card := card_image_le
  omega

private theorem hit_count {L : Finset Pt} {m : ℕ} (hm : 1 ≤ m)
    {p : Pt} (hp : p ∈ L) :
    L.card * ((L.powersetCard m).filter fun Q => p ∈ Q).card =
      (L.powersetCard m).card * m := by
  have h := card_filter_powersetCard_subset {p} L m (singleton_subset_iff.mpr hp)
    (by simpa using hm)
  simp only [singleton_subset_iff, card_singleton] at h
  rw [h, card_powersetCard]
  have hL : 1 ≤ L.card := card_pos.mpr ⟨p,hp⟩
  have hc := Nat.add_one_mul_choose_eq (L.card - 1) (m - 1)
  rw [Nat.sub_add_cancel hL, Nat.sub_add_cancel hm] at hc
  exact hc

private theorem hit_bound {L D : Finset Pt} {m : ℕ} {H : Finset (Finset Pt)}
    (hm : 1 ≤ m) (hD : D ⊆ L) (hH : H ⊆ L.powersetCard m)
    (hhit : ∀ Q ∈ H, ∃ p ∈ D, p ∈ Q) :
    L.card * H.card ≤ D.card * ((L.powersetCard m).card * m) := by
  let F := fun p : Pt => (L.powersetCard m).filter fun Q => p ∈ Q
  have hsub : H ⊆ D.biUnion F := by
    intro Q hQ
    obtain ⟨p,hp,hpQ⟩ := hhit Q hQ
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hH hQ,hpQ⟩⟩
  calc
    _ ≤ L.card * ∑ p ∈ D, (F p).card :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ _p ∈ D, (L.powersetCard m).card * m := by
      rw [mul_sum]
      exact sum_congr rfl fun _ hp => hit_count hm (hD hp)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

theorem random_lower {N : ℕ} (_hn : 2 ≤ N) {a b : Seq} (ha : A N a) (hb : A N b)
    (hfr : free N a b) (hne : P a N ≠ P b N) : Rand N 30000 := by
  intro m hm U f hf hs
  let X := U.filter fun Q => f Q a = P a N
  let Y := U.filter fun Q => f Q b = P b N
  let H := X ∩ Y
  let D := (tripleSet N a ∪ tripleSet N b) ∩ J N
  have hD : D.card ≤ 3456 := by
    refine (card_le_card inter_subset_left).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add (triple_card ha) (triple_card hb)
  have hx : X ⊆ U := filter_subset _ _
  have hy : Y ⊆ U := filter_subset _ _
  have hHU : H ⊆ U := inter_subset_left.trans hx
  have hc : U.card ≤ 3 * H.card := by
    have hx' : 2 * U.card ≤ 3 * X.card := hs a ha
    have hy' : 2 * U.card ≤ 3 * Y.card := hs b hb
    have hu := card_le_card (union_subset hx hy)
    have hi : (X ∪ Y).card + H.card = X.card + Y.card := card_union_add_card_inter _ _
    omega
  have hhit : ∀ Q ∈ H, ∃ p ∈ D, p ∈ Q := by
    intro Q hQ
    obtain ⟨hQx,hQy⟩ := mem_inter.mp hQ
    have hQU := hHU hQ
    have hQa : f Q a = P a N := (mem_filter.mp hQx).2
    have hQb : f Q b = P b N := (mem_filter.mp hQy).2
    by_contra h
    apply hne
    refine hQa.symm.trans ((hf Q hQU a b ha hb ⟨hfr,?_⟩).trans hQb)
    intro p hp
    have hpJ := (mem_powersetCard.mp hQU).1 hp
    have hpa : p ∉ tripleSet N a :=
      fun he => h ⟨p, mem_inter.mpr ⟨mem_union.mpr (.inl he), hpJ⟩, hp⟩
    have hpb : p ∉ tripleSet N b :=
      fun he => h ⟨p, mem_inter.mpr ⟨mem_union.mpr (.inr he), hpJ⟩, hp⟩
    exact (triple_zero hpJ hpa).trans (triple_zero hpJ hpb).symm
  have hU : 0 < U.card := by
    dsimp only [U]
    rw [card_powersetCard]
    exact Nat.choose_pos hm
  have hm' : 1 ≤ m := by
    obtain ⟨Q,hQ⟩ := card_pos.mp (show 0 < H.card by omega)
    obtain ⟨p,_,hpQ⟩ := hhit Q hQ
    rw [← (mem_powersetCard.mp (hHU hQ)).2]
    exact card_pos.mpr ⟨p,hpQ⟩
  have hcount : (J N).card * H.card ≤ D.card * (U.card * m) :=
    hit_bound hm' inter_subset_right hHU hhit
  have hbound : U.card * (J N).card ≤ U.card * (10368 * m) := by
    calc
      _ ≤ 3 * H.card * (J N).card := Nat.mul_le_mul_right _ hc
      _ = 3 * ((J N).card * H.card) := by ring
      _ ≤ 3 * (D.card * (U.card * m)) := Nat.mul_le_mul_left _ hcount
      _ ≤ 3 * (3456 * (U.card * m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD)
      _ = _ := by ring
  have hj := Nat.le_of_mul_le_mul_left hbound hU
  have hg := grid_lower N
  omega

end WM
end

noncomputable section
namespace WM
open scoped Classical
open Finset

theorem solved :
    ∃ K : ℕ, 0 < K ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (∃ Q ⊆ J N, Q.card ≤ K*N ∧ solves N Q) ∧
      (∀ Q ⊆ J N, solves N Q → N ≤ K*Q.card) ∧
      Adapt N K ∧ Rand N K := by
  obtain ⟨L,hL⟩ := linear_lower example_pair
  obtain ⟨D,hD⟩ := adaptive
  let K := 30000+L+D
  have hk : 30000 ≤ K := by unfold K; omega
  refine ⟨K, by omega, 1000, by norm_num, ?_⟩
  intro N hn
  have hN : 2 ≤ N := by omega
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨Q,hQ,hc,hs⟩ := linear_upper N hN
    exact ⟨Q,hQ,hc.trans (Nat.le_mul_of_pos_left N (by omega)),hs⟩
  · intro Q hQ hs
    exact (hL N hn Q hQ hs).trans (Nat.mul_le_mul_right _ (by unfold K; omega))
  · intro a ha
    obtain ⟨Q,hQ,hc,hs⟩ := hD N hN a ha
    exact ⟨Q,hQ,hc.trans (by unfold K; omega),hs⟩
  · let B := 5*(N-1)/12+1
    have hfit : Fits N (N-1-2*B) (3*B+1-N) := by
      constructor <;> unfold B <;> omega
    obtain ⟨ha,hb,hfr,hne⟩ := example_pair _ _ _ hfit
    intro m hm U f h1 h2
    exact (random_lower hN ha hb hfr hne m hm f h1 h2).trans (Nat.mul_le_mul_right m hk)

end WM
end

theorem Conjectures.TriangleLogSaving.Wma2 : (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (a : ℕ → ℝ) (N : ℕ) =>
  (Finset.range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
let C := fun (a : ℕ → ℝ) (N k : ℕ) => ∑ i ∈ Finset.Icc 1 (N-k), a i*a (i+k)
let T := fun (a : ℕ → ℝ) (N i j : ℕ) =>
  ∑ x ∈ Finset.Icc 1 (N-j), a x*a (x+i)*a (x+j)
let ok := fun (a : ℕ → ℝ) (N : ℕ) =>
  a 1 = 1 ∧ a N = 1 ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0 ∧
  ∀ i ∈ Finset.Icc 1 N, a i = -1 ∨ a i = 0 ∨ a i = 1
let free := fun (N : ℕ) (a b : ℕ → ℝ) =>
 (∑ i ∈ Finset.Icc 1 N, (i:ℝ)*a i) = (∑ i ∈ Finset.Icc 1 N, (i:ℝ)*b i) ∧
 ∀ k < N, C a N k = C b N k
∃ K : ℕ, 0 < K ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let A := fun a : ℕ → ℝ => ok a N ∧ ((Finset.Icc 1 N).filter fun i => a i ≠ 0).card ≤ 12
let J := ((Finset.range N) ×ˢ (Finset.range N)).filter fun p => p.1 ≤ p.2
let eq := fun (Q : Finset (ℕ × ℕ)) (a b : ℕ → ℝ) =>
 free N a b ∧ ∀ p ∈ Q, T a N p.1 p.2 = T b N p.1 p.2
let solves := fun Q => ∀ a b, A a → A b → eq Q a b → P a N = P b N
(∃ Q ⊆ J, Q.card ≤ K*N ∧ solves Q) ∧
(∀ Q ⊆ J, solves Q → N ≤ K*Q.card) ∧
(∀ a, A a → ∃ Q ⊆ J, Q.card ≤ K ∧ ∀ b c, A b → A c → free N a b → eq Q b c → P b N = P c N) ∧
∀ m ≤ J.card, let U := J.powersetCard m
∀ f : Finset (ℕ × ℕ) → (ℕ → ℝ) → ℝ,
 (∀ Q ∈ U, ∀ a b, A a → A b → eq Q a b → f Q a = f Q b) →
 (∀ a, A a → 2*U.card ≤ 3*(U.filter fun Q => f Q a = P a N).card) →
 N^2 ≤ K*m) := by
  exact WM.solved
