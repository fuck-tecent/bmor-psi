import Mathlib

/- Triple projection for the problem formulated by lXiaoSel1.
The official brief suggests lifting to three points and comparing the missing
length with the two nontrivial third-turn classes. See also the survey of
Perarnau and Serra, https://arxiv.org/abs/2409.20160v3. -/

open MeasureTheory Set
namespace TripleCover
noncomputable section

def distZ (x : ℝ) := min (Int.fract x) (1 - Int.fract x)
def near (x d : ℝ) : Prop := ∃ n : ℤ, |x - n| < d

theorem round_small (x : ℝ) : |x - (round x : ℤ)| = distZ x :=
  abs_sub_round_eq_min x

theorem dist_le (x : ℝ) (n : ℤ) : distZ x ≤ |x - n| := by
  rw [← round_small]
  exact round_le x n

theorem near_iff (x d : ℝ) : near x d ↔ distZ x < d := by
  constructor
  · rintro ⟨n, hn⟩
    exact (dist_le x n).trans_lt hn
  · intro h
    exact ⟨round x, by rwa [round_small]⟩

def Window (v h : ℝ) := near (v + 1/3) h ∨ near (v - 1/3) h

theorem unique_third {v x y : ℝ} (hx : |x| < 1/6) (hy : |y| < 1/6)
    (hx' : ∃ n : ℤ, 3 * x = 3 * v + n)
    (hy' : ∃ n : ℤ, 3 * y = 3 * v + n) : x = y := by
  obtain ⟨n, hn⟩ := hx'
  obtain ⟨m, hm⟩ := hy'
  rw [abs_lt] at hx hy
  have h : -1 < n - m ∧ n - m < 1 := by
    have q : (-1:ℝ) < (n:ℝ) - m ∧ (n:ℝ) - m < 1 := by constructor <;> linarith
    exact_mod_cast q
  have en : n = m := by omega
  subst n
  linarith

theorem to_window {v x h : ℝ} {n : ℤ} (hx : |x| < h)
    (he : 3 * x = 3 * v + n) (hn : ¬ (3:ℤ) ∣ n) : Window v h := by
  have hmod : n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3 + 1) - 1 := by omega
  rcases hmod with e | e
  · left
    refine ⟨-(n/3), ?_⟩
    have q : (n:ℝ) = 3 * ((n/3:ℤ):ℝ) + 1 := by exact_mod_cast e
    rw [show v + 1/3 - ((-(n/3) : ℤ):ℝ) = x by push_cast; linarith]
    exact hx
  · right
    refine ⟨-(n/3+1), ?_⟩
    have q : (n:ℝ) = 3 * (((n/3:ℤ):ℝ) + 1) - 1 := by exact_mod_cast e
    rw [show v - 1/3 - ((-(n/3+1) : ℤ):ℝ) = x by push_cast; linarith]
    exact hx

theorem narrow {v m a b : ℝ} (hm : 0 < m) (hsmall : m*a+b ≤ 1/6)
    (h : ∀ center : ℝ, ∃ e f : ℝ, |e| < a ∧ |f| < b ∧ 7/100 ≤ |3*e-center| ∧
      ∃ n : ℤ, 3*(m*e-f) = 3*v+n ∧ ¬(3:ℤ) ∣ n) :
    Window v (m*a+b-m*(7/150)) := by
  have ht (e f : ℝ) (he : |e| < a) (hf : |f| < b) : |m*e-f| < 1/6 := by
    rw [abs_lt] at he hf ⊢
    constructor <;> nlinarith [mul_lt_mul_of_pos_left he.1 hm, mul_lt_mul_of_pos_left he.2 hm]
  obtain ⟨e,f,he,hf,h0,n,hn,hn'⟩ := h (3*a-7/100)
  obtain ⟨g,k,hg,hk,h1,l,hl,_⟩ := h (-3*a+7/100)
  have eq := unique_third (v := v) (ht e f he hf) (ht g k hg hk) ⟨n,hn⟩ ⟨l,hl⟩
  apply to_window (x := m*e-f) _ hn hn'
  rw [abs_lt] at he hf hg hk ⊢
  have ee : e ≤ a-7/150 := by
    rw [le_abs] at h0
    rcases h0 with t | t <;> linarith
  have gg : -a+7/150 ≤ g := by
    rw [le_abs] at h1
    rcases h1 with t | t <;> linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left gg hm.le]
  · linarith [mul_le_mul_of_nonneg_left ee hm.le]

end
end TripleCover
