import Conjectures.Goldbach.BwSphereMeanSquare.Box.Split
import Conjectures.Goldbach.BwSphereMeanSquare.Shift
namespace SpBox
open Finset Real MeasureTheory SpBW
noncomputable section
def D (d : ℤ) : ℝ := if d = 0 then 0
    else ∏ l ∈ d.natAbs.primeFactors.filter (fun l => 2 < l), (1 + 1 / ((l : ℝ) - 2))
def digit (b : ℕ) (u : ℕ → ℤ) (j : ℕ) := u j * (b:ℤ)^j
def ok (b n : ℕ) (u : ℕ → ℤ) :=
  ∀ j ∈ Icc 1 n, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1

lemma digit_le {b n : ℕ} (hb : 2 ≤ b) {u : ℕ → ℤ} (hu : ok b n u)
    (i : ℕ) (hi : i ∈ Icc 1 n) : |(digit b u i:ℝ)| ≤ b * (b:ℝ)^n := by
  have hi' := (mem_Icc.mp hi).2
  have h : |(u i:ℝ)| ≤ b := by
    simpa using (Nat.cast_le (α:=ℝ)).mpr ((hu i hi).2.trans (Nat.sub_le _ _))
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  simpa [digit,abs_mul] using mul_le_mul h (pow_le_pow_right₀ hb' hi') (by positivity) (by positivity)

set_option maxHeartbeats 900000 in
lemma dsum {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ u, ok b n u →
      ∑ q ∈ Quad (Icc 1 n), D (shift (digit b u) q)^2 ≤ K * (n:ℝ)^4 := by
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hp : 0 < log b := log_pos (by linarith)
  let C := 4 * (b:ℝ) + 1 / log b
  have hc : 1 ≤ C := by unfold C; linarith [show 0 < 1 / log b by positivity]
  obtain ⟨K,hK,hh⟩ := SpShift.moments.1 b hb 1 2 C (1/log b) one_pos le_rfl
    (by norm_num) hc (by positivity)
  refine ⟨K,hK,?_⟩
  intro n hn u hu
  let S := Icc 1 n
  let a := digit b u
  let X := (b:ℝ)^n
  have hx : 2 ≤ X := hb'.trans (le_self_pow₀ (by linarith) (by omega))
  have hl : 1/log b * log X = (n:ℝ) := by
    rw [show log X = (n:ℝ) * log b from log_pow _ _]
    field_simp
  have hl' : (n:ℝ) ≤ C * log X := hl.ge.trans (mul_le_mul_of_nonneg_right
    (by unfold C; linarith) (log_nonneg (by linarith)))
  have hs : S.card = n := by simp [S]
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have single (i j k : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
      ∑ l ∈ S, D (shift a ((i,j),(k,l)))^2 ≤ K * (n:ℝ) := by
    let d := a i + a j - a k
    have hg : ∀ l ∈ S, |(d:ℝ) + ((-u l:ℤ):ℝ)*(b:ℝ)^l| ≤ C * X := by
      intro l hl
      have he : (d:ℝ) + ((-u l:ℤ):ℝ)*(b:ℝ)^l = (a i:ℝ) + a j - a k - a l := by
        simp [d,a,digit]; ring
      rw [he]
      have h (r) (hr : r ∈ S) : |(a r:ℝ)| ≤ b*X := digit_le hb hu r hr
      apply (abs_sub _ _).trans
      have hc' : 4*(b:ℝ) * X ≤ C * X :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by linarith)
      linarith [abs_sub ((a i:ℝ) + a j) (a k:ℝ),abs_add_le (a i:ℝ) (a j:ℝ),
        h i hi,h j hj,h k hk,h l hl]
    have hh' := hh n X S d (fun l => -u l) hn hx hl.le hl' (by exact subset_rfl)
      (by rw [hs,one_mul]) (by intro l hl; simpa using hu l hl) hg
    rw [hs,inv_mul_le_iff₀ hnp,mul_comm (n:ℝ) K] at hh'
    convert hh' using 1
    apply sum_congr rfl
    intro l _
    rw [Real.rpow_two]
    rw [show shift a ((i,j),(k,l)) = d + -u l * (b:ℤ)^l by unfold shift d a digit; ring]
    rfl
  simp only [Quad,sum_product]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, K * (n:ℝ) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk => single i j k hi hj hk
    _ = _ := by simp only [sum_const,nsmul_eq_mul,hs]; ring

set_option maxHeartbeats 900000 in
theorem weight_bound {b : ℕ} (hb : 2 ≤ b) {L : ℝ} (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (u : ℕ → ℤ), 1 ≤ n → ok b n u →
      ∀ A : ℝ → ℝ, Continuous A → (∀ x, 0 ≤ A x) →
        ‖∫ x, (A x:ℂ) ∂μ‖ ≤ L * n →
        (∀ d : ℤ, d ≠ 0 → ‖cf (fun x => (A x:ℂ)) d‖ ≤ L * D d) →
        (∫ z, avgWeight A n (digit b u) z ∂ν) ≤ K := by
  obtain ⟨J,hJ,hdiag⟩ := SpShift.moments.2 b hb
  obtain ⟨K,hK,hoff⟩ := dsum hb
  refine ⟨L^2 * (K + J) + L^2,by positivity,?_⟩
  intro n u hn hu A hA ha h0 hd
  let a := digit b u
  let S := Quad (Icc 1 n)
  let f := fun d => cf (fun x => (A x:ℂ)) d
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hD (d : ℤ) : 0 ≤ D d := by
    unfold D
    split
    · exact le_rfl
    apply prod_nonneg
    intro p hp
    have h : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact add_nonneg zero_le_one (one_div_nonneg.mpr (by linarith))
  have hz : ‖f 0‖ ≤ L*n := by simpa [f,cf,e] using h0
  have hpoint (q) : ‖f (shift a q)‖^2 ≤
      L^2 * D (shift a q)^2 + (if shift a q = 0 then (L*n)^2 else 0) := by
    split
    next hh =>
      rw [hh]
      exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    next hh =>
      rw [add_zero, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hd _ hh) _
  have hnz : ((S.filter fun q => shift a q = 0).card : ℝ) ≤ J * (n:ℝ)^2 := by
    simpa only [shift,sub_eq_zero,S,Quad,a,digit] using! hdiag n u hn hu
  have hs : ∑ q ∈ S, ‖f (shift a q)‖ ^ 2 ≤ (n:ℝ)^4 * (L^2 * (K + J)) := by
    apply (sum_le_sum (s:=S) (fun q _ => hpoint q)).trans
    rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hoff n hn u hu) (sq_nonneg L))
      (mul_le_mul_of_nonneg_right hnz (sq_nonneg (L*n)))).trans_eq
    ring
  rw [(weight_int hA n a).2, mass ha]
  apply add_le_add
  · rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
    exact hs
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h0 _
end
end SpBox
