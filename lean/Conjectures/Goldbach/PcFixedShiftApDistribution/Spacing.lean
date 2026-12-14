import Conjectures.Goldbach.PcFixedShiftApDistribution.Decay
import Conjectures.Goldbach.PcFixedShiftApDistribution.Rational

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D H Y i j n : ℕ} {U : ℝ}

def grid (Y j : ℕ) := (j:ℝ)/Y
def diff (Y j : ℕ) (c : Center U (grid Y j)) := offset Y j c.r c.t

theorem grid_unit (h : j < Y) : 0 ≤ grid Y j ∧ grid Y j < 1 := by
  have hy : 0 < Y := by omega
  exact ⟨by unfold grid; positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast h)⟩

theorem diff_eq (hy : 0 < Y) (j : ℕ) (c : Center U (grid Y j)) :
    diff Y j c = Y * (grid Y j - (c.t:ℝ)/c.r) := by
  unfold diff offset grid
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)]

set_option maxRecDepth 4000 in
theorem diff_bound (s : Scale b X D U) (hy : 0 < Y) (j : ℕ) (c : Center U (grid Y j)) :
    |diff Y j c| < Y := by
  have h : 1 < (c.r:ℝ) * U^86 := by
    have h1 : (1:ℝ) ≤ c.r := by exact_mod_cast (show 1 ≤ c.r from c.pos)
    have h2 := one_lt_pow₀ (by linarith [s.bu] : 1 < U) (by decide : (86:ℕ) ≠ 0)
    nlinarith
  rw [diff_eq hy,abs_mul,Nat.abs_cast]
  have ht : 1 / ((c.r:ℝ) * U^86) < 1 := by
    rw [one_div]
    exact inv_lt_one_of_one_lt₀ h
  simpa only [mul_one] using mul_lt_mul_of_pos_left (c.near.trans_lt ht)
    (by positivity : (0:ℝ) < Y)

theorem grid_gap (hy : 0 < Y) (hi : i ≠ j) (c : Center U (grid Y i)) (e : Center U (grid Y j))
    (hd : |diff Y i c - diff Y j e| < 1) :
    1 ≤ 2*(c.r:ℝ)*e.r*|grid Y i - grid Y j| := by
  have hp : (0:ℝ) < Y := by positivity
  have hc := c.pos
  have he := e.pos
  have h1 : 1 ≤ |(i:ℝ)-j| := by
    have h := int_gap (show (i:ℤ)-j ≠ 0 by omega)
    simpa using h
  have h2 : (i:ℝ)-j = Y * (grid Y i - grid Y j) := by
    unfold grid
    rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  have h3 : (Y:ℝ)*((c.t:ℝ)/c.r-(e.t:ℝ)/e.r) =
      (i:ℝ)-j-(diff Y i c-diff Y j e) := by unfold diff offset; ring
  have h4 : |(c.t:ℝ)/c.r-(e.t:ℝ)/e.r| ≤ 2*|grid Y i-grid Y j| := by
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp,← abs_mul,h3,abs_of_pos hp,mul_left_comm,
      ← abs_of_pos hp,← abs_mul,← h2]
    exact (abs_sub _ _).trans (by linarith only [hd,h1])
  have h5 : 1 ≤ (c.r:ℝ)*e.r*|(c.t:ℝ)/c.r-(e.t:ℝ)/e.r| := by
    by_contra! hn
    have h := (close_rat hc he c.t e.t hn).1
    rw [h,sub_self,mul_zero] at h3
    exact not_lt_of_ge h1 ((sub_eq_zero.mp h3.symm) ▸ hd)
  linarith only [h5,mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ c.r*e.r)]

theorem band_depth (s : Scale b X D U) (he : X = b*b^H)
    (c : Center U (grid Y j)) (hn : Nat.log b c.r = n) : 2*n+3 ≤ H := by
  have h1 := s.bp
  have h2 : 1 < b := by have := s.base; omega
  have hu := s.pos
  have hp : (b:ℝ)^n ≤ U^87 := by
    have h := Nat.pow_log_le_self b c.pos.ne'
    rw [hn] at h
    exact (by exact_mod_cast h : (b:ℝ)^n ≤ c.r).trans c.bound
  have h3 : b*b^(2*n+3) ≤ b*b^H := by
    rw [← he]
    suffices (b:ℝ)*(b:ℝ)^(2*n+3) ≤ X by exact_mod_cast this
    calc
      _ = ((b:ℝ)^n)^2 * (b:ℝ)^4 := by rw [pow_add,mul_comm 2 n,pow_mul]; ring
      _ ≤ (U^87)^2 * U^4 := by have := s.big; gcongr
      _ ≤ _ := by
        rw [← pow_mul,← pow_add,s.size]
        exact pow_le_pow_right₀ s.one (by decide)
  exact (pow_le_pow_iff_right₀ h2).mp (Nat.le_of_mul_le_mul_left h3 h1)

theorem band_gap (hb : 100 ≤ b) (hy : 0 < Y) (hi : i ≠ j)
    (c : Center U (grid Y i)) (e : Center U (grid Y j))
    (hc : Nat.log b c.r = n) (he : Nat.log b e.r = n)
    (hd : |diff Y i c - diff Y j e| < 1) :
    1 ≤ (b:ℝ)^(2*n+3)*|grid Y i - grid Y j| := by
  have ub (r : ℕ) (h : Nat.log b r = n) : (r:ℝ) ≤ (b:ℝ)^(n+1) := by
    have ht := Nat.lt_pow_succ_log_self (by omega : 1 < b) r
    rw [h] at ht
    exact_mod_cast ht.le
  refine (grid_gap hy hi c e hd).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [show 2*n+3 = 1+(n+1)+(n+1) by omega,pow_add,pow_add,pow_one]
  have h2 : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hc' := ub _ hc
  have he' := ub _ he
  gcongr

theorem card_by_spacing (b k : ℕ) (s : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ j ∈ s, 0 ≤ x j ∧ x j < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ (b:ℝ)^k * |x i - x j|)
    (hb : 0 < b) : (s.card:ℝ) ≤ (b:ℝ)^k := by
  let f := fun j => ⌊(b:ℝ)^k * x j⌋₊
  have hf : Set.MapsTo f (↑s) (↑(range (b^k))) := by
    intro j hj
    obtain ⟨h1,h2⟩ := hx j hj
    apply mem_range.mpr
    apply (Nat.floor_lt (by positivity)).mpr
    rw [Nat.cast_pow]
    simpa only [mul_one] using mul_lt_mul_of_pos_left h2 (by positivity : 0 < (b:ℝ)^k)
  have he (i : ℕ) (hi : i ∈ s) :
      (f i:ℝ) ≤ (b:ℝ)^k*x i ∧ (b:ℝ)^k*x i < f i+1 :=
    ⟨Nat.floor_le (mul_nonneg (by positivity) (hx i hi).1),Nat.lt_floor_add_one _⟩
  have hinj : Set.InjOn f (↑s) := by
    intro i hi j hj hh
    by_contra hne
    have hi' := he i hi
    have hj' := he j hj
    rw [hh] at hi'
    have h := hsep i hi j hj hne
    rw [← abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^k),← abs_mul,mul_sub] at h
    exact not_lt_of_ge h (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have h := card_le_card_of_injOn _ hf hinj
  rw [card_range] at h
  exact_mod_cast h

end PCDist
