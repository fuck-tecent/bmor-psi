import Mathlib

namespace BinaryShiftR
open Finset
noncomputable section

def t (n : ℕ) := (-1 : ℝ)^(Nat.digits 2 n).sum
def C (m d : ℕ) := (∑ n ∈ range (2^m), t n * t (n+d)) / (2:ℝ)^m

lemma te (n : ℕ) : t (2*n) = t n := by
  by_cases h : n = 0
  · simp [h]
  simp [t, Nat.digits_base_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero h)]

lemma to1 (n : ℕ) : t (2*n+1) = -t n := by
  rw [Nat.add_comm, t, Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))]
  simp [t, pow_add]

lemma pair (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N*2), f i = ∑ i ∈ range N, (f (2*i) + f (2*i+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, ih, sum_range_succ, Nat.mul_comm n 2]
    ring

lemma ce (m d : ℕ) : C (m+1) (2*d) = C m d := by
  unfold C
  rw [pow_succ, pair, pow_succ]
  have e (i : ℕ) : t (2*i)*t (2*i+2*d)+t (2*i+1)*t (2*i+1+2*d) =
      2*(t i*t (i+d)) := by
    rw [show 2*i+1+2*d = 2*(i+d)+1 by omega, ← Nat.mul_add, te, te, to1, to1]
    ring
  simp_rw [e]
  rw [← mul_sum]
  ring

lemma co (m d : ℕ) : C (m+1) (2*d+1) = -(C m d + C m (d+1))/2 := by
  unfold C
  rw [pow_succ, pair, pow_succ]
  have e (i : ℕ) : t (2*i)*t (2*i+(2*d+1))+t (2*i+1)*t (2*i+1+(2*d+1)) =
      -(t i*t (i+d)+t i*t (i+(d+1))) := by
    rw [show 2*i+(2*d+1) = 2*(i+d)+1 by omega,
      show 2*i+1+(2*d+1) = 2*(i+(d+1)) by omega, te, to1, to1, te]
    ring
  simp_rw [e]
  rw [sum_neg_distrib, sum_add_distrib]
  ring

lemma cb (m d : ℕ) : |C m d| ≤ 1 := by
  unfold C
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^m), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul, t, abs_pow]

lemma gap (k m d : ℕ) (h : k ≤ m) (hd : 2^k ∣ d) :
    |C m (d+1) + C m d / 3| ≤ 3/(2:ℝ)^k := by
  induction k generalizing m d with
  | zero =>
    rw [pow_zero, div_one]
    have a := abs_le.mp (cb m (d+1))
    have b := abs_le.mp (cb m d)
    rw [abs_le]
    constructor <;> linarith
  | succ k ih =>
    obtain _ | m := m
    · omega
    obtain ⟨x,rfl⟩ := hd
    rw [pow_succ', Nat.mul_assoc, co, ce, pow_succ]
    have a := abs_le.mp (ih m (2^k*x) (by omega) (dvd_mul_right _ _))
    rw [abs_le, ← div_div]
    constructor <;> linarith

lemma step (m d g s : ℕ) (hg : 1 ≤ g) (hm : g ≤ m+1)
    (hd : 2^(g-1) ∣ d)
    (ih : |C m d - (-(1:ℝ)/3)^s| ≤ 3*(s:ℝ)/2^g) :
    |C (m+1) (2*d+1) - (-(1:ℝ)/3)^(s+1)| ≤ 3*((s+1:ℕ):ℝ)/2^g := by
  have a := abs_le.mp (gap (g-1) m d (by omega) hd)
  have e : (2:ℝ)^g = 2^(g-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hg]
  rw [co, pow_succ, Nat.cast_succ, mul_add, mul_one, add_div]
  have b := abs_le.mp ih
  have c : 0 ≤ 3*(s:ℝ)/2^g := by positivity
  rw [show (3:ℝ)/2^g = 3/2^(g-1)/2 by rw [e, div_div], abs_le]
  constructor <;> linarith

lemma main (m g : ℕ) (hg : 1 ≤ g) (S : Finset ℕ)
    (hm : ∀ j ∈ S, j+g ≤ m)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → i+g ≤ j) :
    |C m (∑ j ∈ S, 2^j) - (-(1:ℝ)/3)^S.card| ≤ 3*(S.card:ℝ)/2^g := by
  induction m generalizing S with
  | zero =>
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := hm j hj
      omega
    simp [he, C, t]
  | succ m ih =>
    let U := S.erase 0
    let T := U.image (fun i => i-1)
    have u {i : ℕ} (hi : i ∈ U) := mem_erase.mp hi
    have inj : Set.InjOn (fun i : ℕ => i-1) ↑U := by
      intro i hi j hj hij
      change i-1 = j-1 at hij
      have := (u hi).1
      have := (u hj).1
      omega
    have ct : T.card = U.card := card_image_of_injOn inj
    have dt : 2 * (∑ i ∈ T, 2^i : ℕ) = ∑ j ∈ U, 2^j := by
      unfold T
      rw [sum_image inj, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (u hi).1)]
    have recu := ih T (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have := hm i (u hi).2
      have := (u hi).1
      omega) (by
      intro i hi j hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      intro hab
      have := (u ha).1
      have := hs a (u ha).2 b (u hb).2 (by omega)
      omega)
    by_cases h : 0 ∈ S
    · have hd : 2^(g-1) ∣ (∑ j ∈ T, 2^j : ℕ) := by
        refine dvd_sum fun i hi => ?_
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
        have := hs 0 h a (u ha).2 (Nat.pos_of_ne_zero (u ha).1)
        exact pow_dvd_pow 2 (by omega)
      have r := step m _ g _ hg (by simpa using hm 0 h) hd recu
      rw [dt, ct, show U.card + 1 = S.card from card_erase_add_one h,
        show (∑ j ∈ U, 2^j : ℕ) + 1 = ∑ j ∈ S, 2^j by
          simpa [U] using sum_erase_add _ (fun j : ℕ => (2:ℕ)^j) h] at r
      exact r
    · have r := ce m (∑ i ∈ T, 2^i)
      rw [dt, show U = S from erase_eq_of_notMem h] at r
      rw [r]
      rw [ct, show U = S from erase_eq_of_notMem h] at recu
      exact recu

end
end BinaryShiftR


theorem Conjectures.Goldbach.RedSeparatedBinaryShiftCorrelation : (by
  classical
  exact
    let t := fun n : ℕ => (-1 : ℝ)^(Nat.digits 2 n).sum
    ∀ M g : ℕ, 1 ≤ g → ∀ S : Finset ℕ,
      (∀ j ∈ S, j+g ≤ M) →
      (∀ i ∈ S, ∀ j ∈ S, i < j → i+g ≤ j) →
      let d := ∑ j ∈ S, 2^j
      |(∑ n ∈ Finset.range (2^M), t n * t (n+d)) / (2:ℝ)^M -
        (-(1:ℝ)/3)^S.card| ≤ 3*(S.card:ℝ)/(2:ℝ)^g) := by
  exact BinaryShiftR.main

