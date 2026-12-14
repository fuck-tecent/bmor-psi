import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrAna

namespace Tr

open Finset TrSix
open Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
variable {M : ℕ} [NeZero M]

theorem smallWave (f g h : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    {δ : ℝ} (hd : 0 ≤ δ) (hs : h ≤ δ^3) :
    f*g*h ≤ δ*(f^((9:ℝ)/4) + g^((9:ℝ)/4) + h^6) := by
  let m := f^((9:ℝ)/4) + g^((9:ℝ)/4) + h^6
  have hf' : 0 ≤ f^((9:ℝ)/4) := Real.rpow_nonneg hf _
  have hg' : 0 ≤ g^((9:ℝ)/4) := Real.rpow_nonneg hg _
  have hh' : 0 ≤ h^6 := pow_nonneg hh _
  have hm : 0 ≤ m := add_nonneg (add_nonneg hf' hg') hh'
  have mf : f^((9:ℝ)/4) ≤ m := by unfold m; linarith
  have mg : g^((9:ℝ)/4) ≤ m := by unfold m; linarith
  have mh : h^6 ≤ m := by unfold m; linarith
  have ef : (f^((9:ℝ)/4))^4 = f^9 := by
    rw [← Real.rpow_mul_natCast hf,show (9:ℝ)/4*(4:ℕ) = (9:ℕ) by norm_num,Real.rpow_natCast]
  have eg : (g^((9:ℝ)/4))^4 = g^9 := by
    rw [← Real.rpow_mul_natCast hg,show (9:ℝ)/4*(4:ℕ) = (9:ℕ) by norm_num,Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (mul_nonneg hd hm)
  calc
    (f*g*h)^9 = (f^((9:ℝ)/4))^4 * (g^((9:ℝ)/4))^4 * (h^6) * h^3 := by
      rw [ef,eg]
      ring
    _ ≤ m^4 * m^4 * m * (δ^3)^3 := by gcongr
    _ = (δ*m)^9 := by ring

theorem twoWay {ι : Type*} (s : Finset ι) (f g h : ι → ℂ)
    {δ : ℝ} (hd : 0 ≤ δ) (hf : ∀ i ∈ s, δ^3 ≤ ‖h i‖ → ‖f i‖ ≤ δ^8) :
    ‖∑ i ∈ s, f i*g i*h i‖ ≤ δ*((∑ i ∈ s, ‖f i‖^((9:ℝ)/4)) +
      (∑ i ∈ s, ‖g i‖^((9:ℝ)/4)) + ∑ i ∈ s, ‖h i‖^6) := by
  refine (norm_sum_le s _).trans ?_
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rcases le_total (δ^3) ‖h i‖ with h1 | h1
  · exact holder_point _ _ _ hd (hf i hi h1)
  rw [norm_mul,norm_mul]
  exact smallWave _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hd h1

theorem detectLocal (f g : ZMod M → ℝ) (L : ZMod M) (hl : IsUnit L)
    (a b c : ℤ) (T : ℕ) (ha : a ≠ 0) (ht : 0 < T)
    (hm : 6*(a.natAbs*T^2+b.natAbs*T) < M)
    {K δ : ℝ} (hd : 0 ≤ δ)
    (hf : (∑ r, ‖F f r‖^((9:ℝ)/4)) ≤ K)
    (hg : (∑ r, ‖F g r‖^((9:ℝ)/4)) ≤ K)
    (he : ∀ r, r ≠ 0 → δ^3 ≤ ‖wave T a b c r‖ → ‖F g (-r)‖ ≤ δ^8)
    (hmargin : δ*(K+K+10000*(M:ℝ)/(T:ℝ)^2) < E g * E f) :
    ∃ t ∈ range T, ∃ x : ZMod M, f x ≠ 0 ∧
      g (L*x+((a*(t:ℤ)^2+b*(t:ℤ)+c:ℤ) : ZMod M)) ≠ 0 := by
  classical
  by_contra hh
  have h := avoid f g L a b c T fun t h1 x =>
    or_iff_not_imp_left.mpr fun hx => by
      by_contra h2
      exact hh ⟨t,h1,x,hx,h2⟩
  let S := (univ : Finset (ZMod M)).erase 0
  have hb := twoWay S (fun r => F g (-r)) (fun r => F f (r*L)) (wave T a b c)
    hd (fun r hr => he r (mem_erase.mp hr).1)
  have hle {u : ZMod M → ℝ} {k : ℝ} (hu : ∀ r, 0 ≤ u r) (hs : ∑ r, u r ≤ k) :
      ∑ r ∈ S, u r ≤ k :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => hu _).trans hs
  have h1 : (∑ r ∈ S, ‖F g (-r)‖^((9:ℝ)/4)) ≤ K := by
    apply hle (fun _ => by positivity)
    refine le_trans (le_of_eq ?_) hg
    exact Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ (fun _ => rfl)
  have h2 : (∑ r ∈ S, ‖F f (r*L)‖^((9:ℝ)/4)) ≤ K := by
    apply hle (fun _ => by positivity)
    refine le_trans (le_of_eq ?_) hf
    obtain ⟨v,rfl⟩ := hl
    exact Fintype.sum_equiv (v.mulRight) _ _ (fun _ => rfl)
  have h3 := hle (fun _ => by positivity) (sixth (M:=M) T a b c ha ht hm)
  have hlt := lt_of_le_of_lt (hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h1 h2) h3) hd)) hmargin
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod M))] at h
  have hz : wave T a b c (0 : ZMod M) = 1 := by
    simp [wave,raw,phase,ht.ne']
  rw [neg_zero,zero_mul,Fzero,Fzero,hz,mul_one] at h
  have eqn := eq_neg_of_add_eq_zero_right h
  dsimp [S] at hlt
  rw [eqn,norm_neg,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs] at hlt
  exact (not_lt_of_ge (le_abs_self _)) hlt

end Tr
