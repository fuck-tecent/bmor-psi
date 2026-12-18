import Conjectures.TriangleLogSaving.Lc3.FreqBase

namespace LC3
open Finset

def close (u x δ : ℝ) := ∃ m : ℤ, |u-x-m| < δ

namespace AngleAux

lemma dist_eq (n m : ℕ) : (Nat.dist n m:ℝ) = |(n:ℝ) - m| := by
  rcases le_total n m with h|h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    simp only [Nat.dist, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    simp only [Nat.dist, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

lemma ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a-b ≤ a * (Real.log a-Real.log b) := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne',inv_div,one_sub_div ha.ne', div_le_iff₀ ha] at h
  rwa [mul_comm]

lemma log_low {N : ℕ} (hN : 100 ≤ N) : (1:ℝ)/2 < Real.log N := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ N by exact_mod_cast (by omega : 2 ≤ N))
  linarith [Real.log_two_gt_d9]

lemma bound_u {N n : ℕ} (hN : 100 ≤ N) (hn : n ∈ Icc 2 (N^43)) :
    0 ≤ u N n ∧ u N n ≤ (43:ℝ)/100 := by
  have h : 0 < Real.log N := by linarith [log_low hN]
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have hl := Real.log_le_log (show 0 < (n:ℝ) by positivity)
    (show (n:ℝ) ≤ (N:ℝ)^43 by exact_mod_cast hn2)
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  refine ⟨div_nonneg (Real.log_natCast_nonneg _) (by positivity),?_⟩
  rw [u, div_le_iff₀ (by positivity : (0:ℝ)<100*Real.log N)]
  linarith

lemma no_wrap {a b x δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 43/100) (hb : 0 ≤ b ∧ b ≤ 43/100)
    (hd : δ ≤ 1/100) (hac : close a x δ) (hbc : close b x δ) :
    |a-b| ≤ 2*δ := by
  obtain ⟨i,hi⟩ := hac
  obtain ⟨j,hj⟩ := hbc
  obtain ⟨hi₁,hi₂⟩ := abs_lt.mp hi
  obtain ⟨hj₁,hj₂⟩ := abs_lt.mp hj
  have h : |(i:ℝ) - j| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have he : |i-j| < 1 := by exact_mod_cast h
  have : i = j := sub_eq_zero.mp (Int.abs_lt_one_iff.mp he)
  subst j
  rw [abs_le]
  constructor <;> linarith

lemma log_bound {N n m : ℕ} {x d : ℝ} (hN : 100 ≤ N)
    (hs : d ≤ 1/(1000*Real.log N)) (hn : n ∈ Icc 2 (N^43)) (hm : m ∈ Icc (N/2) N)
    (hc : close (u N m) x d) (hc' : close (u N n) x d) :
    |Real.log n - Real.log m| ≤ 200 * d * Real.log N := by
  have hl := log_low hN
  have hp : 0 < 100*Real.log N := by linarith
  have hd : d ≤ 1/100 := by
    apply hs.trans
    rw [div_le_iff₀ (by linarith : 0 < 1000 * Real.log N)]
    linarith
  have hm' : m ∈ Icc 2 (N^43) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    exact mem_Icc.mpr ⟨by omega, h₂.trans (Nat.le_self_pow (by decide) _)⟩
  have hb := no_wrap (bound_u hN hn) (bound_u hN hm') hd hc' hc
  rw [u,u,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hb
  exact hb.trans_eq (by ring)

lemma one_sided {n m z : ℝ} (hn : 0 < n) (hm : 0 < m)
    (h : |Real.log n - Real.log m| ≤ z) : n-m ≤ n*z ∧ m-n ≤ m*z :=
  ⟨(ratio n m hn hm).trans (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp h).1 hn.le),
    (ratio m n hm hn).trans (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp h).2 hm.le)⟩

lemma zone {N n m : ℕ} {x d : ℝ} (hN : 100 ≤ N)
    (hle : d ≤ 1/(1000*Real.log N)) (hn : n ∈ Icc 2 (N^43)) (hm : m ∈ Icc (N/2) N)
    (hc : close (u N m) x d) (hc' : close (u N n) x (1/(1000*Real.log N))) :
    (N:ℝ)/4 ≤ n ∧ n ≤ 2*N := by
  have hl := log_low hN
  have hp : 0 < Real.log N := by linarith
  obtain ⟨k,hk⟩ := hc
  have he := log_bound hN le_rfl hn hm ⟨k,hk.trans_le hle⟩ hc'
  have hx : 200 * (1 / (1000 * Real.log N)) * Real.log N = 1/5 := by field_simp; ring
  rw [hx] at he
  have hm1 := (mem_Icc.mp hm).1
  have hn1 := (mem_Icc.mp hn).1
  have hm2 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨ha,hb⟩ := one_sided (by positivity) hm2 he
  have hmin : (N:ℝ) ≤ 2*m+1 := by exact_mod_cast (by omega : N ≤ 2*m+1)
  have hmax : (m:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hm).2
  have hne : (100:ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨by linarith, by exact_mod_cast (by linarith : (n:ℝ) ≤ 2*N)⟩

end AngleAux

theorem geo (N D : ℕ) (hN : 100≤N) (d : ℝ) (hd : 0<d)
    (hle : d≤1/(1000*Real.log N)) (hδ : 400*(N:ℝ)*d*Real.log N ≤ D)
    (x : ℝ) (n m : ℕ) (hn : n ∈ Finset.Icc 2 (N^43)) (hm : m ∈ Finset.Icc (N/2) N)
    (hc : close (u N m) x d) :
    (close (u N n) x (1/(1000*Real.log N)) → (N:ℝ)/4 ≤ n ∧ n ≤ 2*N) ∧
    (close (u N n) x d → Nat.dist n m ≤ D) := by
  have hz := AngleAux.zone hN hle hn hm hc
  refine ⟨hz,fun hc' => ?_⟩
  obtain ⟨k,hk⟩ := hc'
  have hb := (hz ⟨k,hk.trans_le hle⟩).2
  have hmr := (mem_Icc.mp hm).1
  have hnr := (mem_Icc.mp hn).1
  have hm2 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog := AngleAux.log_bound hN hle hn hm hc ⟨k,hk⟩
  obtain ⟨ha,hb'⟩ := AngleAux.one_sided (by positivity) hm2 hlog
  have hl : 0 ≤ 200*d * Real.log N := mul_nonneg (by positivity)
    (Real.log_natCast_nonneg _)
  have hlim (a : ℕ) (ha : a ≤ 2*N) :
      (a:ℝ) * (200*d*Real.log N) ≤ D := by
    have he := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ 2*N by exact_mod_cast ha) hl
    exact he.trans ((show (2:ℝ)*N * (200*d*Real.log N) =
      400*(N:ℝ)*d*Real.log N by ring).trans_le hδ)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [AngleAux.dist_eq,abs_sub_le_iff]
  exact ⟨ha.trans (hlim n hb),hb'.trans (hlim m ((mem_Icc.mp hm).2.trans (by omega)))⟩

theorem near_scale (N D n m : ℕ) (hN : 100≤N) (hn : (N:ℝ)/4 ≤ n)
    (h : Nat.dist n m ≤ D) :
    |Real.sqrt m / Real.sqrt n - 1| ≤ 4*(D:ℝ)/N := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hs := Real.sqrt_pos_of_pos hp
  have ht : 0 < Real.sqrt m + Real.sqrt n := by positivity
  have hh : |(m:ℝ) - n| ≤ D := by
    rw [abs_sub_comm,← AngleAux.dist_eq]
    exact_mod_cast h
  have he : (Real.sqrt m - Real.sqrt n) * (Real.sqrt m + Real.sqrt n) = (m:ℝ) - n := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hp.le]
  have hl : |Real.sqrt m / Real.sqrt n - 1| ≤ (D:ℝ) / n := by
    rw [div_sub_one hs.ne', abs_div, abs_of_pos hs, div_le_div_iff₀ hs hp]
    have hm : (n:ℝ) ≤ (Real.sqrt m + Real.sqrt n) * Real.sqrt n := by
      rw [add_mul,← sq,Real.sq_sqrt hp.le]
      exact le_add_of_nonneg_left (by positivity)
    apply (mul_le_mul_of_nonneg_left hm (abs_nonneg (Real.sqrt m - Real.sqrt n))).trans
    rw [← mul_assoc,← abs_of_pos ht, ← abs_mul,he]
    exact mul_le_mul_of_nonneg_right hh hs.le
  apply hl.trans
  rw [div_le_div_iff₀ hp hN']
  nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) D)]

end LC3
