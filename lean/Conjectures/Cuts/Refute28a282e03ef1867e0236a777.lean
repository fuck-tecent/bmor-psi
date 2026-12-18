import Mathlib

namespace D64
open Finset
noncomputable section

def freq (n : ℕ) (i : Fin n) : ℝ := ((n+i.val:ℕ):ℝ)
def amp (n : ℕ) : ℂ := ((Real.sqrt (2 * (n:ℝ)))⁻¹ : ℝ)
def kernel (y : ℝ) : ℂ := ((1 / ((1 + |y|) ^ 4)) : ℝ)

def far (n : ℕ) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n =>
    (Real.log 3) ^ 2 < |freq n p.1 - freq n p.2|),
    ‖amp n‖ * ‖amp n‖ * ‖kernel (freq n p.1 - freq n p.2)‖

theorem far_nn (n : ℕ) : 0 ≤ far n := sum_nonneg fun _ _ => by positivity

theorem unit_bound (n : ℕ) (hn : 0 < n) (m : ℕ) :
    (∑ _p ∈ univ.filter (fun p : Fin n => (m:ℝ) ≤ freq n p ∧ freq n p < (m:ℝ)+1),
      ‖amp n‖) ≤
      1 * ((m:ℝ)+1)^(-(1/2:ℝ)) * Real.log ((m:ℝ)+2)^2 := by
  let s := univ.filter (fun p : Fin n => (m:ℝ) ≤ freq n p ∧ freq n p < (m:ℝ)+1)
  have key (p : Fin n) (hp : p ∈ s) : n+p.val=m := by
    obtain ⟨h1,h2⟩ := (mem_filter.mp hp).2
    unfold freq at h1 h2
    have he : m ≤ n+p.val := by exact_mod_cast h1
    have he' : n+p.val < m+1 := by exact_mod_cast h2
    omega
  by_cases h : s.Nonempty
  · obtain ⟨p,hp⟩ := h
    have he := key p hp
    have hs : s = {p} := by
      ext q
      rw [mem_singleton]
      constructor
      · intro hq
        exact Fin.ext (by have := key q hq; omega)
      · rintro rfl
        exact hp
    change (∑ _ ∈ s, ‖amp n‖) ≤ _
    rw [hs,sum_singleton,amp,Complex.norm_of_nonneg (by positivity),
      one_mul,Real.rpow_neg (by positivity),←Real.sqrt_eq_rpow]
    have hmn : (m:ℝ)+1 ≤ 2 * n := by exact_mod_cast (show m+1 ≤ 2*n by omega)
    have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hl : 1 ≤ Real.log ((m:ℝ)+2) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9])
    exact (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hmn)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  · change (∑ _ ∈ s, ‖amp n‖) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    positivity

theorem far_large (n : ℕ) (hn : 10 ≤ n) : 1 / 5184 ≤ far n := by
  let e : Fin (n-5) → Fin n × Fin n :=
    fun i => (⟨i.val,by omega⟩,⟨i.val+5,by omega⟩)
  have hi : Function.Injective e := by
    intro i j h
    exact Fin.ext (congrArg (fun p => p.1.val) h)
  have he (i : Fin (n-5)) : |freq n (e i).1 - freq n (e i).2| = 5 := by
    simp only [e,freq,Nat.cast_add,Nat.cast_ofNat]
    ring_nf
    norm_num
  have hlog : (Real.log 3)^2 < 5 := by
    have h1 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    nlinarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm : 10 ≤ (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∑ _i : Fin (n-5), (1:ℝ) / (2*n) * (1/1296) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega)]
      push_cast
      field_simp
      linarith
    _ ≤ far n := by
      unfold far
      refine sum_le_sum_of_injOn e hi.injOn ?_ ?_ (fun _ _ _ => by positivity)
      · intro p hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨mem_univ _,by rw [he]; exact hlog⟩
      intro i _
      rw [kernel,he,Complex.norm_of_nonneg (by positivity),amp,
        Complex.norm_of_nonneg (by positivity),←sq, inv_pow, Real.sq_sqrt (by positivity)]
      norm_num

end
end D64

theorem Conjectures.Cuts.Refute28a282e03ef1867e0236a777 : ¬ (∀ (Cχ C0 : ℝ), 0 < Cχ → 0 < C0 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (J : ℕ) (M : Fin (J + 1) → ℕ)
      (v : ∀ j : Fin (J + 1), Fin (M j) → ℝ)
      (c : ∀ j : Fin (J + 1), Fin (M j) → ℂ)
      (χhat : ℝ → ℂ),
      3 ≤ X →
      (∀ y : ℝ, ‖χhat y‖ ≤ Cχ / ((1 + |y|) ^ 4)) →
      (∀ j : Fin (J + 1), ∀ p : Fin (M j), ((2 ^ j.1 : ℕ) : ℝ) ≤ v j p ∧ v j p < ((2 ^ (j.1 + 1) : ℕ) : ℝ)) →
      (∀ (j : Fin (J + 1)) (m : ℕ),
        (∑ p ∈ Finset.univ.filter (fun p : Fin (M j) => (m : ℝ) ≤ v j p ∧ v j p < (m : ℝ) + 1), ‖c j p‖)
          ≤ C0 * Real.rpow ((m : ℝ) + 1) (-(1 / 2 : ℝ)) * (Real.log ((m : ℝ) + 2)) ^ 2) →
      (∑ j : Fin (J + 1),
        ∑ p ∈ Finset.univ.filter (fun p : Fin (M j) × Fin (M j) => (Real.log X) ^ 2 < |v j p.1 - v j p.2|),
          ‖c j p.1‖ * ‖c j p.2‖ * ‖χhat (v j p.1 - v j p.2)‖)
        ≤ C) := by
  intro h
  obtain ⟨C,_hc,hu⟩ := h 1 1 (by norm_num) (by norm_num)
  obtain ⟨J,hJ⟩ := exists_nat_gt (5184*C)
  let K := J+5
  let M := fun j : Fin (K+1) => 2^j.val
  have hk (y : ℝ) : ‖D64.kernel y‖ ≤ 1 / ((1 + |y|)^4) := by
    rw [D64.kernel,Complex.norm_of_nonneg (by positivity)]
  have hh := hu 3 K M (fun j => D64.freq (M j)) (fun j _ => D64.amp (M j))
    D64.kernel (by norm_num) hk (by
      intro j p
      unfold D64.freq
      rw [Nat.cast_le,Nat.cast_lt,pow_succ]
      have := p.isLt
      change M j ≤ M j + p.val ∧ M j + p.val < M j * 2
      omega) (fun j m => D64.unit_bound (M j) (by dsimp [M]; positivity) m)
  change ∑ j : Fin (K+1), D64.far (M j) ≤ C at hh
  let e : Fin J → Fin (K+1) := fun i => ⟨i.val+4, by unfold K; omega⟩
  have hi : Function.Injective e := by
    intro i j hij
    have := congrArg Fin.val hij
    exact Fin.ext (Nat.add_right_cancel this)
  have he : ∑ _ : Fin J, (1:ℝ)/5184 ≤ ∑ j : Fin (K+1), D64.far (M j) := by
    refine Finset.sum_le_sum_of_injOn e hi.injOn (Finset.subset_univ _) ?_
      (fun j _ _ => D64.far_nn _)
    intro i _
    apply D64.far_large
    exact le_trans (by decide : 10 ≤ (2:ℕ)^4) (pow_le_pow_right₀ (by norm_num) (by dsimp [e]; omega))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  linarith
