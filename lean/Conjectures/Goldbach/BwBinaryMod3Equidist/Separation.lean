import Mathlib
import Conjectures.Goldbach.BwBinaryMod3Equidist.Weights

namespace BW
open Finset
open scoped Classical
noncomputable section

lemma e_eq_one (x : ℝ) : e x = 1 ↔ ∃ k : ℤ, x = k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨k, Complex.ofReal_injective ?_⟩
    apply mul_right_cancel₀ (show (2:ℂ)*Real.pi*Complex.I ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    push_cast at hk ⊢
    rw [← hk]; ring
  rintro ⟨k,rfl⟩
  exact e_int k

theorem sep_angle : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x y : ℝ,
    (∀ k : ℤ, 1/12 ≤ |(y-x) - k|) → ‖e x + e y‖ ≤ 2*q := by
  let F := fun t : ℝ => ‖1 + e t‖
  have hf : Continuous F := by unfold F e; fun_prop
  obtain ⟨t,ht,hmax⟩ := (isCompact_Icc (a:=(1:ℝ)/12) (b:=11/12)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num)) hf.continuousOn
  have hne : (1:ℂ) ≠ e t := by
    intro eq
    obtain ⟨k,hk⟩ := (e_eq_one t).mp eq.symm
    have h0 : (0:ℝ) < k := by linarith [ht.1]
    have h1 : (k:ℝ) < 1 := by linarith [ht.2]
    have : 0 < k := by exact_mod_cast h0
    have : k < 1 := by exact_mod_cast h1
    omega
  have ht2 : F t < 2 := by
    have hp := parallelogram_law_with_norm ℂ (1 : ℂ) (e t)
    rw [norm_one, e_norm] at hp
    have hh := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    dsimp [F]
    nlinarith only [hp,sq_pos_of_pos hh]
  refine ⟨(2 + F t)/4,by have : 0 ≤ F t := norm_nonneg _;linarith,by linarith,?_⟩
  intro x y hd
  let k := ⌊y-x⌋
  have h1 := hd k
  have h2 := hd (k+1)
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at h1
  rw [Int.cast_add,Int.cast_one,abs_of_nonpos (sub_nonpos.mpr (Int.lt_floor_add_one _).le)] at h2
  have hle : F (y-x-k) ≤ F t := hmax (show y-x-(k:ℝ) ∈ Set.Icc (1/12:ℝ) (11/12) from ⟨h1,by linarith only [h2]⟩)
  have ee : e x + e y = e x * (1 + e (y-x-k)) := by
    have eq : e y = e x * e (y-x-k) := by
      calc
        _ = e (x + (y-x-k) + k) := by congr 1;ring
        _ = _ := by rw [e_add, e_add, e_int, mul_one]
    rw [mul_add,mul_one,eq]
  rw [ee,norm_mul,e_norm,one_mul]
  exact hle.trans (by linarith only [ht2])

end
end BW

namespace BW
open Finset

private lemma close_double {b k l d : ℤ} (h : 4*|b-k*d| < d)
    (h' : 4*|2*b-l*d| < d) : l = 2*k := by
  have hd : 0 < d := lt_of_le_of_lt (by positivity) h
  have h₁ := le_abs_self (b-k*d)
  have h₂ := neg_le_abs (b-k*d)
  have h₃ := le_abs_self (2*b-l*d)
  have h₄ := neg_le_abs (2*b-l*d)
  rcases lt_trichotomy l (2*k) with hl | hl | hl
  · linarith [mul_le_mul_of_nonneg_right (show l+1 ≤ 2*k by omega) hd.le]
  · exact hl
  · linarith [mul_le_mul_of_nonneg_right (show 2*k+1 ≤ l by omega) hd.le]

private lemma close_chain (b d : ℤ) (j m : ℕ)
    (h : ∀ i : ℕ, j ≤ i → i ≤ j+m → ∃ k : ℤ, 4*|b*2^i-k*d| < d) :
    ∃ k : ℤ, 4*2^m*|b*2^j-k*d| < d := by
  induction m generalizing j with
  | zero => simpa using h j le_rfl le_rfl
  | succ m ih =>
    obtain ⟨k,hk⟩ := h j le_rfl (by omega)
    obtain ⟨l,hl⟩ := ih (j+1) (fun i hi hi' => h i (by omega) (by omega))
    have hl' : 4*|b*2^(j+1)-l*d| < d := by
      refine lt_of_le_of_lt ?_ hl
      have hm : (1 : ℤ) ≤ 2^m := one_le_pow₀ (by decide)
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    rw [show b*2^(j+1) = 2*(b*2^j) by ring] at hl'
    have hel := close_double hk hl'
    refine ⟨k, ?_⟩
    rw [hel, show b*2^(j+1)-2*k*d = 2*(b*2^j-k*d) by ring,
      abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at hl
    rw [pow_succ]
    linarith only [hl]

private lemma escape (d c : ℕ) (a : ℤ) (hd : Odd d) (ha : Nat.Coprime a.natAbs d)
    (hc : 0 < c) (hcd : c < d) (s : ℕ) :
    ∃ j : ℕ, s+1 ≤ j ∧ j+1 ≤ s+(Nat.log 2 d+4) ∧
      ∀ k : ℤ, (d : ℤ) ≤ 4*|(c : ℤ)*a*2^j-k*d| := by
  by_contra! hf
  obtain ⟨k,hk⟩ := close_chain ((c:ℤ)*a) d (s+1) (Nat.log 2 d+1)
    (fun i hi hi' => hf i hi (by omega))
  have hp : (d:ℤ) < 2^(Nat.log 2 d+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have he : (c:ℤ)*a*2^(s+1)-k*d = 0 := by
    by_contra hn
    have h1 : 1 ≤ |(c:ℤ)*a*2^(s+1)-k*d| := by
      have := abs_pos.mpr hn
      omega
    have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ 4*(2:ℤ)^(Nat.log 2 d+1)) h1
    linarith
  have hdv : (d:ℤ) ∣ (c:ℤ)*a*2^(s+1) := ⟨k, by rw [mul_comm (d:ℤ)]; exact sub_eq_zero.mp he⟩
  have hh : d ∣ c * (a.natAbs * 2^(s+1)) := by
    simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc] using Int.natAbs_dvd_natAbs.mpr hdv
  have hcop := ha.symm.mul_right (hd.coprime_two_right.pow_right (s+1))
  exact (not_le_of_gt hcd) (Nat.le_of_dvd hc (hcop.dvd_of_dvd_mul_right hh))

theorem sepdiff (d : ℕ) (a : ℤ) (u : ℕ → ℤ) (h : ℕ)
    (hu : ∀ j ∈ Icc 1 h, u j = 1 ∨ u j = -1) (hd : Odd d)
    (hc : 3 < d ∨ (d = 3 ∧ ((∀ j ∈ Icc 1 h, u j = 1) ∨ (∀ j ∈ Icc 1 h, u j = -1))))
    (ha : Nat.Coprime a.natAbs d) (s : ℕ) (hs : s + (Nat.log 2 d + 4) ≤ h) :
    ∃ j : ℕ, s+1 ≤ j ∧ j+1 ≤ s+(Nat.log 2 d+4) ∧ ∀ k : ℤ,
      1/12 ≤ |((a : ℝ) * ((u (j+1) * (2:ℤ)^(j+1) : ℤ) : ℝ) / (d : ℝ) -
        (a : ℝ) * ((u j * (2:ℤ)^j : ℤ) : ℝ) / (d : ℝ)) - k| := by
  obtain ⟨c,hc₀,hcd,hcases⟩ : ∃ c : ℕ, 0 < c ∧ c < d ∧
      ∀ j ∈ Icc 1 h, j+1 ∈ Icc 1 h →
        ∃ w : ℤ, |w| ≤ 3 ∧ w * (2*u (j+1) - u j) = c := by
    rcases hc with h3 | ⟨h3,hconst⟩
    · refine ⟨3, by decide, h3, ?_⟩
      intro j hj hj'
      rcases hu j hj with hp | hp <;> rcases hu (j+1) hj' with hq | hq
      · exact ⟨3, by decide, by rw [hp,hq]; norm_num⟩
      · exact ⟨-1, by decide, by rw [hp,hq]; norm_num⟩
      · exact ⟨1, by decide, by rw [hp,hq]; norm_num⟩
      · exact ⟨-3, by decide, by rw [hp,hq]; norm_num⟩
    · refine ⟨1, by decide, by omega, ?_⟩
      intro j hj hj'
      rcases hconst with hu' | hu'
      · exact ⟨1, by decide, by rw [hu' _ hj,hu' _ hj']; norm_num⟩
      · exact ⟨-1, by decide, by rw [hu' _ hj,hu' _ hj']; norm_num⟩
  obtain ⟨j,hj,hj',hfar⟩ := escape d c a hd ha hc₀ hcd s
  obtain ⟨w,hw,hw'⟩ := hcases j (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
  refine ⟨j,hj,hj',?_⟩
  intro k
  let X : ℤ := a * (u (j+1) * 2^(j+1)) - a * (u j * 2^j) - k*d
  have hX : (c : ℤ)*a*2^j-(w*k)*d = w*X := by
    dsimp [X]
    rw [← hw']
    ring
  have hl := hfar (w*k)
  rw [hX, abs_mul] at hl
  have hl' : (d:ℤ) ≤ 12*|X| := by
    linarith only [hl, mul_le_mul_of_nonneg_right hw (abs_nonneg X)]
  have hreal : (d:ℝ) ≤ 12*|(X:ℝ)| := by exact_mod_cast hl'
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (lt_trans hc₀ hcd)
  have hrewrite :
      (a : ℝ) * ((u (j+1) * (2:ℤ)^(j+1) : ℤ) : ℝ) / (d : ℝ) -
        (a : ℝ) * ((u j * (2:ℤ)^j : ℤ) : ℝ) / (d : ℝ) - k = (X:ℝ) / d := by
    dsimp [X]
    push_cast
    field_simp
  rw [hrewrite, abs_div, abs_of_pos hd₀, le_div_iff₀ hd₀]
  linarith

end BW

namespace BW
open Finset

theorem separated : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ∀ (d : ℕ) (a : ℤ) (u : ℕ → ℤ) (h : ℕ),
      (∀ j ∈ Icc 1 h, u j = 1 ∨ u j = -1) → Odd d →
      (3 < d ∨ (d = 3 ∧ ((∀ j ∈ Icc 1 h, u j = 1) ∨ (∀ j ∈ Icc 1 h, u j = -1)))) →
      Nat.Coprime a.natAbs d → ∀ s : ℕ, s + (Nat.log 2 d + 4) ≤ h →
        ∃ j : ℕ, s+1 ≤ j ∧ j+1 ≤ s+(Nat.log 2 d+4) ∧
          ‖term a d u j + term a d u (j+1)‖ ≤ 2*q := by
  obtain ⟨q,hq,hq',hsep⟩ := sep_angle
  refine ⟨q,hq,hq',?_⟩
  intro d a u h hu hd hc ha s hs
  obtain ⟨j,hj,hj',hfar⟩ := sepdiff d a u h hu hd hc ha s hs
  exact ⟨j,hj,hj',hsep _ _ hfar⟩

end BW
