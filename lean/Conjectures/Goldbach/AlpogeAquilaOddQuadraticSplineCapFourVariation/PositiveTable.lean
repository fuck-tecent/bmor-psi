import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.KernelGrid

section

noncomputable section

namespace AquilaSpline

def positiveSample (a : ℝ) (H j : ℕ) := cumulative a (gridPt H j)

theorem positiveSample_start (a : ℝ) {H j : ℕ} (hH : 0 < H) (hj : j ≤ H) :
    positiveSample a H j = 1 := by
  apply cumulative_initial
  exact (div_le_one (Nat.cast_pos.mpr hH)).mpr (Nat.cast_le.mpr hj)

theorem positiveSample_increment {a : ℝ} (ha : 0 ≤ a) {H j : ℕ} (hH : 0 < H) (hj : H ≤ j) :
    a*positiveSample a H (j-H)/(j+1:ℕ) ≤ positiveSample a H (j+1)-positiveSample a H j ∧
    positiveSample a H (j+1)-positiveSample a H j ≤ a*positiveSample a H (j+1-H)/j := by
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hj₀ : 0 < (j:ℝ) := Nat.cast_pos.mpr (hH.trans_le hj)
  have ha₁ : 1 ≤ gridPt H j := (le_div_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hj)
  have hlen := gridPt_len hH j
  have hab : gridPt H j < gridPt H (j+1) := by linarith [one_div_pos.mpr hp]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (cumulative a)
    (fun t ↦ a*cumulative a (t-1)/t) hab (cumulative_continuous _).continuousOn
    (fun t ht ↦ cumulative_deriv a (ha₁.trans_lt ht.1))
  have hz₀ : 0 < z := by linarith [hz.1]
  have eqn : positiveSample a H (j+1)-positiveSample a H j = a*cumulative a (z-1)/((H:ℝ)*z) := by
    rw [hlen] at he
    unfold positiveSample
    field_simp [hp.ne',hz₀.ne'] at he ⊢
    linarith
  rw [eqn]
  have hjH : (j-H:ℕ) = (j:ℝ)-(H:ℝ) := Nat.cast_sub hj
  have hjH' : (j+1-H:ℕ) = (j+1:ℕ)-(H:ℝ) := Nat.cast_sub (by omega)
  have hl : gridPt H (j-H) ≤ z-1 := by
    unfold gridPt at hz ⊢
    rw [hjH]
    have hh := (div_lt_iff₀ hp).mp hz.1
    apply (div_le_iff₀ hp).mpr
    nlinarith only [hh]
  have hr : z-1 ≤ gridPt H (j+1-H) := by
    unfold gridPt at hz ⊢
    rw [hjH']
    have hh := (lt_div_iff₀ hp).mp hz.2
    apply (le_div_iff₀ hp).mpr
    nlinarith only [hh]
  have hd₁ : (j:ℝ) ≤ H*z := by
    have hh := (div_lt_iff₀ hp).mp hz.1
    nlinarith only [hh]
  have hd₂ : (H:ℝ)*z ≤ (j+1:ℕ) := by
    have hh := (lt_div_iff₀ hp).mp hz.2
    nlinarith only [hh]
  constructor
  · exact div_le_div₀ (mul_nonneg ha (zero_le_one.trans (cumulative_ge_one ha _)))
      (mul_le_mul_of_nonneg_left (cumulative_monotone ha hl) ha) (mul_pos hp hz₀) hd₂
  · exact div_le_div₀ (mul_nonneg ha (zero_le_one.trans (cumulative_ge_one ha _)))
      (mul_le_mul_of_nonneg_left (cumulative_monotone ha hr) ha) hj₀ hd₁

end AquilaSpline

end
end

section

noncomputable section

namespace AquilaSpline
namespace KernelCert

def scaleTick (u : ℕ → ℤ) (j : ℕ) : ℝ := (u j : ℝ)/4294967296

theorem positive_table_upper {H N p q : ℕ} (hH : 0 < H) (hp : 0 < p) (hq : 0 < q)
    (u : ℕ → ℤ) (hb : ∀ j, j ≤ H → j ≤ N → 4294967296 ≤ u j)
    (hs : ∀ j, H ≤ j → j < N → (p:ℤ)*u (j+1-H) ≤ (q:ℤ)*j*(u (j+1)-u j)) :
    ∀ j, j ≤ N → positiveSample ((p:ℝ)/q) H j ≤ scaleTick u j := by
  intro j hn
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j ≤ H
    · rw [positiveSample_start _ hH hj,scaleTick]
      apply (le_div_iff₀ (by norm_num)).mpr
      simpa only [one_mul] using (show (4294967296:ℝ) ≤ (u j:ℝ) by exact_mod_cast hb j hj hn)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hk : H ≤ k := by omega
      have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
      have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (hH.trans_le hk)
      have ha : 0 ≤ (p:ℝ)/q := div_nonneg (Nat.cast_nonneg _) hq'.le
      have hi := (positiveSample_increment ha hH hk).2
      have h₁ := ih k (by omega) (by omega)
      have h₂ := ih (k+1-H) (by omega) (by omega)
      have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ ha) hk'.le
      have ht := hs k hk (by omega)
      have ht' : (p:ℝ)*(u (k+1-H):ℝ) ≤ (q:ℝ)*k*((u (k+1):ℝ)-(u k:ℝ)) := by exact_mod_cast ht
      have hs' : ((p:ℝ)/q)*scaleTick u (k+1-H)/k ≤ scaleTick u (k+1)-scaleTick u k := by
        unfold scaleTick
        field_simp [hq'.ne',hk'.ne']
        nlinarith only [ht']
      linarith only [h₁,hi,h₃,hs']

theorem positive_table_lower {H N p q : ℕ} (hH : 0 < H) (hp : 0 < p) (hq : 0 < q)
    (u : ℕ → ℤ) (hb : ∀ j, j ≤ H → j ≤ N → u j ≤ 4294967296)
    (hs : ∀ j, H ≤ j → j < N → (q:ℤ)*(j+1:ℕ)*(u (j+1)-u j) ≤ (p:ℤ)*u (j-H)) :
    ∀ j, j ≤ N → scaleTick u j ≤ positiveSample ((p:ℝ)/q) H j := by
  intro j hn
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j ≤ H
    · rw [positiveSample_start _ hH hj,scaleTick]
      apply (div_le_one (by norm_num)).mpr
      exact_mod_cast hb j hj hn
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hk : H ≤ k := by omega
      have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
      have hk' : 0 < (k+1:ℕ) := Nat.succ_pos _
      have kk : 0 < ((k+1:ℕ):ℝ) := Nat.cast_pos.mpr hk'
      have ha : 0 ≤ (p:ℝ)/q := div_nonneg (Nat.cast_nonneg _) hq'.le
      have hi := (positiveSample_increment ha hH hk).1
      have h₁ := ih k (by omega) (by omega)
      have h₂ := ih (k-H) (by omega) (by omega)
      have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ ha) kk.le
      have ht := hs k hk (by omega)
      have ht' : (q:ℝ)*(k+1:ℕ)*((u (k+1):ℝ)-(u k:ℝ)) ≤ (p:ℝ)*(u (k-H):ℝ) := by exact_mod_cast ht
      have hs' : scaleTick u (k+1)-scaleTick u k ≤ ((p:ℝ)/q)*scaleTick u (k-H)/(k+1:ℕ) := by
        unfold scaleTick
        field_simp [hq'.ne',kk.ne']
        nlinarith only [ht']
      linarith only [h₁,hi,h₃,hs']

end KernelCert
end AquilaSpline

end
end
