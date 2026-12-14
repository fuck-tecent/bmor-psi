import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpK3

/-!
Orthogonality over the auxiliary prime detects an integer equality on the
support of the three weights. The omitted frequency is estimated separately.
-/

noncomputable section
namespace Dwork.FKM
open Dwork.Tau Finset

variable {p c l : ℕ} [Fact p.Prime] [Fact c.Prime] {P R M L : ℝ}

private lemma detect_phase (a : ZMod p) (d : ℤ) (hd : |(d:ℝ)| < c) :
    (∑ b : ZMod c, phase (glue a b * (d:ZMod (p*c)))) =
      if d = 0 then (c:ℂ) else 0 := by
  simp only [glue_phase,map_intCast]
  rw [← mul_sum,phase_orthog']
  by_cases hz : d = 0
  · simp [hz]
  have hne : (d:ZMod c) ≠ 0 := fun h =>
    hz (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd d c).mp h)
      (by exact_mod_cast hd))
  rw [ite_eq_right hne,ite_eq_right hz,mul_zero]

private lemma detect_pair (a : ZMod p) (b : ZMod c) (l : ℕ) (x y m : ℤ) (X Y : ℂ) :
    X * phase (glue a b * ((x:ZMod (p*c)) * (y:ZMod (p*c)))) *
      (Y * phase (-(glue a b * (l:ZMod (p*c)) * (m:ZMod (p*c))))) =
    X * Y * phase (glue a b * ((x*y - (l:ℤ)*m:ℤ):ZMod (p*c))) := by
  rw [mul_mul_mul_comm,← phase_add]
  congr 2
  push_cast
  ring

omit [Fact c.Prime] in
private lemma detect_size (hP : 0 < P) (hR : 0 < R) (hm : P*R = M) (hl : 0 < l)
    (h2 : (l:ℝ) ≤ 2*L) (hc : 32*M*L < c) {x y m : ℤ}
    (hx : x ∈ band (P*l)) (hy : y ∈ band R) (hm' : m ∈ band (4*M)) :
    |((x*y - (l:ℤ)*m:ℤ):ℝ)| < c := by
  have hM : 0 < M := hm ▸ mul_pos hP hR
  have hL : 0 < L := by linarith [show 0 < (l:ℝ) by positivity]
  push_cast
  calc
    _ ≤ |(x:ℝ)*y| + |(l:ℝ)*m| := abs_sub _ _
    _ ≤ 2*(P*l)*(2*R) + l*(2*(4*M)) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
      exact add_le_add (mul_le_mul ((mem_band (by positivity)).mp hx) ((mem_band hR).mp hy)
        (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left ((mem_band (by positivity)).mp hm') (by positivity))
    _ = 12*M*l := by rw [← hm]; ring
    _ ≤ 12*M*(2*L) := by gcongr
    _ < c := by linarith [mul_pos hM hL]

private lemma detect_all (hP : 0 < P) (hR : 0 < R) (hm : P*R = M) (hl : 0 < l)
    (h2 : (l:ℝ) ≤ 2*L) (hc : 32*M*L < c) (n a : ZMod p) (α β : ℝ) :
    (∑ b : ZMod c, boxTwist (P*l) R (α/l) β (glue a b) * mTwist (4*M) n l a b) =
      (c:ℂ) * ampDiag n l P R M α β := by
  simp only [boxTwist,mTwist,ampDiag,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m hm' => ?_
  simp only [detect_pair]
  rw [← mul_sum,detect_phase a _ (detect_size hP hR hm hl h2 hc hx hy hm')]
  simp only [sub_eq_zero]
  split <;> ring


private lemma detect_main (hP : 0 < P) (hR : 0 < R) (hm : P*R = M) (hl : 0 < l)
    (h2 : (l:ℝ) ≤ 2*L) (hc : 32*M*L < c) (n : ZMod p) (α β : ℝ) :
    ampMix n l c P R M α β - (c:ℂ) * (p-1:ℂ) * ampDiag n l P R M α β =
      -∑ a ∈ (univ : Finset (ZMod p)).erase 0,
        boxTwist (P*l) R (α/l) β (glue a (0:ZMod c)) * mTwist (4*M) n l a (0:ZMod c) := by
  unfold ampMix
  simp only [sum_erase_eq_sub (mem_univ (0:ZMod c)),detect_all hP hR hm hl h2 hc]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ (0:ZMod p)),
    card_univ,ZMod.card,Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one]
  ring

private lemma detect_band {T A : ℝ} (hT : 1/2 ≤ T) (hA : 0 ≤ A) (f : ℤ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ A) : ‖∑ x ∈ band T, f x‖ ≤ 6 * T * A := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun x _ => hf x)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (band_card_le hT) hA

private lemma detect_box {T : ℝ} (hT : 1/2 ≤ T) (hR : 1/2 ≤ R)
    (α β : ℝ) (z : ZMod (p*c)) :
    ‖boxTwist T R α β z‖ ≤ 6 * T * (6 * R) := by
  have ht : 0 < T := by linarith
  have hr : 0 < R := by linarith
  unfold boxTwist
  refine detect_band hT (by positivity) _ fun x => ?_
  rw [← mul_one (6*R)]
  refine detect_band hR zero_le_one _ fun y => ?_
  rw [norm_mul,norm_mul,norm_phase,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_wave_le_one ht α x)).trans
    (norm_wave_le_one hr β y)

private lemma detect_m (hM : 1 ≤ M) (n a : ZMod p) (b : ZMod c) (l : ℕ) :
    ‖mTwist (4*M) n l a b‖ ≤ 6 * (4*M) * (3*p) := by
  unfold mTwist
  refine detect_band (by linarith) (by positivity) _ fun m => ?_
  rw [norm_mul,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (chi_abs_le_one (by positivity) _)).trans
    (norm_K3_le _)


omit [Fact c.Prime] [Fact p.Prime] in
private lemma detect_budget (hM : 1 ≤ M) (hm : P*R = M) (hL : 1 ≤ L)
    (h2 : (l:ℝ) ≤ 2*L) (hp : L^2 ≤ p) (hc2 : M*L^2 ≤ c) :
    (p-1:ℝ) * (6 * (P*l) * (6*R) * (6 * (4*M) * (3*p))) ≤
      (c:ℝ) * (p-1:ℝ) * (10^6 * (p:ℝ)*M/L) := by
  have hp1 : 0 ≤ (p:ℝ) - 1 := by nlinarith
  calc
    _ = (p-1:ℝ) * (2592*M*M*l*p) := by rw [← hm]; ring
    _ ≤ (p-1:ℝ) * (2592*M*M*(2*L)*p) := by gcongr
    _ = M*L^2 * (p-1:ℝ) * (5184 * (p:ℝ)*M/L) := by
      have : 0 < L := by linarith
      field_simp
      ring
    _ ≤ _ := by gcongr; norm_num

theorem amp_detect (hP : 1/2 ≤ P) (hR : 1/2 ≤ R) (hM : 1 ≤ M) (hm : P*R=M)
    (hL : 1 ≤ L) (hl : l.Prime) (h1 : L ≤ l) (h2 : (l:ℝ) ≤ 2*L)
    (hp : L^2 ≤ p) (hc : 32*M*L < c) (hc2 : M*L^2 ≤ c) (n : ZMod p) (α β : ℝ) :
    ‖ampMix n l c P R M α β - (c:ℂ) * (p-1:ℂ) * ampDiag n l P R M α β‖ ≤
      (c:ℝ) * (p-1:ℝ) * (10^6 * (p:ℝ)*M/L) := by
  have hPl : 1/2 ≤ P*l := hP.trans (le_mul_of_one_le_right (by linarith) (hL.trans h1))
  rw [detect_main (by linarith) (by linarith) hm hl.pos h2 hc,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (6 * (P*l) * (6*R) * (6 * (4*M) * (3*p))) ?_).trans ?_
  · intro a _
    rw [norm_mul]
    exact mul_le_mul (detect_box hPl hR _ _ _) (detect_m hM n a _ l)
      (norm_nonneg _) (by positivity)
  · rw [nsmul_eq_mul,card_erase_of_mem (mem_univ (0:ZMod p)),card_univ,ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one]
    exact detect_budget hM hm hL h2 hp hc2

end Dwork.FKM
