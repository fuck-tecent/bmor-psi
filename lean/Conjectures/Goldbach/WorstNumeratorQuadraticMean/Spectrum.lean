import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.SampleTagKernel
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.ScreenFibres
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.CapSum

/-! The three-term test on the original grid. The two right-hand factors
are copies of the same list with multiplicity, not a set of distinct dilates. -/

namespace Worst23

open Finset AddCircle WnqmGoldbach19 WnqmGoldbach19.Sample WnqmGoldbach19.Collision
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ι κ : Type} {X : Finset ι} {Y : Finset κ} {x : ι → (AddCircle (1:ℝ))} {y : κ → (AddCircle (1:ℝ))}

noncomputable def flux (S : Finset ι) (z : ι → (AddCircle (1:ℝ))) (d : ℤ) : ℂ :=
  ∑ i ∈ S, fourier d (z i)

noncomputable def test (X : Finset ι) (x : ι → (AddCircle (1:ℝ))) (Y : Finset κ) (y : κ → (AddCircle (1:ℝ)))
    (W : ℝ) := ((X ×ˢ Y ×ˢ Y).filter fun p => ‖x p.1 - y p.2.1 - y p.2.2‖ ≤ 1/W).card

private theorem gap (h k : ℕ) :
    ‖flux X x ((h:ℤ)-k)‖ = ‖flux X x (Nat.dist h k)‖ := by
  rcases le_total k h with hh | hh
  · rw [Nat.dist_eq_sub_of_le_right hh, Nat.cast_sub hh]
  · rw [Nat.dist_eq_sub_of_le hh, show (h:ℤ)-k = -((k-h:ℕ):ℤ) by omega]
    simp only [flux, fourier_neg, ← map_sum, Complex.norm_conj]

private theorem kernel_expansion (K : ℕ) :
    ((∑ p ∈ X ×ˢ Y ×ˢ Y, tagKernel K (x p.1 - y p.2.1 - y p.2.2) : ℝ) : ℂ) =
      ∑ h ∈ range K, ∑ k ∈ range K, flux X x ((h:ℤ)-k) *
        conj (flux Y y ((h:ℤ)-k)) ^ 2 := by
  have hs (d : ℤ) (t u : (AddCircle (1:ℝ))) :
      fourier d (t-u) = fourier d t * conj (fourier d u) := by
    rw [← fourier_neg, sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply,
      zsmul_add, smul_neg, neg_smul, toCircle_add, Circle.coe_mul]
  have he (z : (AddCircle (1:ℝ))) : (tagKernel K z : ℂ) =
      ∑ h ∈ range K, ∑ k ∈ range K, fourier ((h:ℤ)-k) z := by
    rw [tagKernel, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    exact sum_congr rfl fun h _ => by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [sub_eq_add_neg, fourier_add, fourier_neg]
  rw [Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [sum_product, hs, flux, map_sum, sq, ← mul_assoc, ← sum_mul, ← mul_sum]

private theorem gaps_le (K : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ h ∈ range K, ∑ k ∈ range K, f (Nat.dist h k)) ≤
      (K:ℝ) * (f 0 + 2 * ∑ d ∈ (range K).erase 0, f d) := by
  have hr (h : ℕ) (hh : h ∈ range K) :
      (∑ k ∈ range K, f (Nat.dist h k)) ≤ f 0 + 2 * ∑ d ∈ (range K).erase 0, f d := by
    rw [← add_sum_erase _ _ hh, Nat.dist_eq_zero rfl]
    apply add_le_add le_rfl
    apply sum_repeated f _ _ (fun d _ => hf d)
    · intro k hk
      obtain ⟨hne,hk'⟩ := mem_erase.mp hk
      have h₁ := mem_range.mp hh
      have h₂ := mem_range.mp hk'
      rw [mem_erase, mem_range, Nat.dist]
      omega
    · intro d _
      have hs : ((range K).erase h).filter (fun k => Nat.dist h k = d) ⊆ {h-d,h+d} := by
        intro k hk
        have hk' := (mem_filter.mp hk).2
        rw [Nat.dist] at hk'
        rw [mem_insert, mem_singleton]
        omega
      exact_mod_cast (card_le_card hs).trans card_le_two
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hr

/-- Keep the zero frequency separate. The Fourier estimate on the left
list is only required up to the exact length of the Fejer kernel. -/
theorem triple_kernel {W L : ℝ} (hw : 0 < W) {K : ℕ} (hk : K = ⌈W/16⌉₊)
    (hl : ∀ d ∈ (range K).erase 0, ‖flux X x (d:ℤ)‖ ≤ L) :
    (K:ℝ) * test X x Y y W ≤ 4 *
      ((X.card:ℝ) * (Y.card:ℝ)^2 + 2*L * ∑ d ∈ (range K).erase 0, ‖flux Y y (d:ℤ)‖^2) := by
  let f (d : ℕ) := ‖flux X x (d:ℤ)‖ * ‖flux Y y (d:ℤ)‖^2
  let S := X ×ˢ Y ×ˢ Y
  let z (p : ι × κ × κ) := x p.1 - y p.2.1 - y p.2.2
  have htest : (K:ℝ)^2 * test X x Y y W ≤ 4 * ∑ p ∈ S, tagKernel K (z p) := by
    let R := S.filter fun p => ‖z p‖ ≤ 1/W
    calc
      _ = ∑ _p ∈ R, (K:ℝ)^2 := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
      _ ≤ ∑ p ∈ R, 4 * tagKernel K (z p) := by
        refine sum_le_sum fun p hp => ?_
        rw [hk]
        exact tagKernel_lower hw (mem_filter.mp hp).2
      _ ≤ ∑ p ∈ S, 4 * tagKernel K (z p) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun _ _ _ => mul_nonneg (by norm_num) (tagKernel_nonneg ..))
      _ = _ := (mul_sum ..).symm
  have hnorm : (∑ p ∈ S, tagKernel K (z p)) ≤ ∑ h ∈ range K, ∑ k ∈ range K, f (Nat.dist h k) := by
    have hp : 0 ≤ ∑ p ∈ S, tagKernel K (z p) := sum_nonneg fun _ _ => tagKernel_nonneg ..
    rw [← Real.norm_of_nonneg hp, ← Complex.norm_real, kernel_expansion (x:=x) (y:=y)]
    refine norm_sum_le_of_le _ fun h _ => norm_sum_le_of_le _ fun k _ => ?_
    simp only [f, norm_mul, norm_pow, Complex.norm_conj, gap]
    exact le_rfl
  have hf0 : f 0 = (X.card:ℝ) * (Y.card:ℝ)^2 := by
    simp only [f, flux, Nat.cast_zero, fourier_zero, sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
  have hf : (∑ d ∈ (range K).erase 0, f d) ≤ L * ∑ d ∈ (range K).erase 0, ‖flux Y y (d:ℤ)‖^2 := by
    rw [mul_sum]
    exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hl d hd) (sq_nonneg _)
  have hk' : 0 < (K:ℝ) := lt_of_lt_of_le (by positivity : 0 < W/16) (hk ▸ Nat.le_ceil _)
  have hn := hnorm.trans (gaps_le K f (by intro d; unfold f; positivity))
  rw [hf0] at hn
  apply le_of_mul_le_mul_left _ hk'
  linarith only [htest,hn,mul_le_mul_of_nonneg_left hf hk'.le]

noncomputable def grid (D i : ℕ) : (AddCircle (1:ℝ)) := (((i:ℝ)/D : ℝ) : (AddCircle (1:ℝ)))
noncomputable def dilate (D : ℕ) (p : ℕ × ℕ) := p.1 • grid D p.2

/-- Parseval after summing over the nonzero products `d*b`. The upper
frequency is strictly below D, so there is no zero-residue exception. -/
theorem product_parseval {D K : ℕ} {B T : Finset ℕ} {τ : ℝ}
    (hd : 0 < D) (ht : T ⊆ range D)
    (hb : ∀ d ∈ (range K).erase 0, ∀ b ∈ B, 0 < d*b ∧ d*b < D)
    (htau : ∀ t ∈ (range D).erase 0, (t.divisors.card:ℝ) ≤ τ) (htau0 : 0 ≤ τ) :
    (∑ d ∈ (range K).erase 0, ‖flux (B ×ˢ T) (dilate D) (d:ℤ)‖^2) ≤
      (B.card:ℝ) * (τ * ((D:ℝ) * T.card)) := by
  let F (t : ℕ) := flux T (grid D) (t:ℤ)
  have hc (d : ℕ) : flux (B ×ˢ T) (dilate D) (d:ℤ) = ∑ b ∈ B, F (d*b) := by
    rw [flux, sum_product]
    refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
    simp only [dilate, fourier_apply, natCast_zsmul, mul_smul]
  have hp : (∑ t ∈ range D, ‖F t‖^2) = (D:ℝ) * T.card := by
    simpa only [F, flux, grid, tagMoment, zero_add] using tagMoment_grid hd ht 0
  have hsum : (∑ d ∈ (range K).erase 0, ∑ b ∈ B, ‖F (d*b)‖^2) ≤
      τ * ((D:ℝ) * T.card) := by
    rw [← hp, ← sum_product']
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (erase_subset 0 (range D)) (fun _ _ _ => sq_nonneg _)) htau0)
    apply sum_repeated (q := fun p : ℕ × ℕ => p.1 * p.2) (fun t => ‖F t‖^2)
    · intro p h
      obtain ⟨h1,h2⟩ := mem_product.mp h
      obtain ⟨h3,h4⟩ := hb _ h1 _ h2
      exact mem_erase.mpr ⟨h3.ne', mem_range.mpr h4⟩
    · intro t ht'
      apply le_trans _ (htau t ht')
      exact Nat.cast_le.mpr (Boxes.screen_long_fibre _ _
        (Nat.pos_of_ne_zero (mem_erase.mp ht').1))
    · exact fun _ _ => sq_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [hc]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

/-- Finite version of the upper estimate for the completed leg. -/
theorem spectral_bound {D K : ℕ} {B T : Finset ℕ} {W L τ : ℝ}
    (hw : 0 < W) (hk : K = ⌈W/16⌉₊) (hd : 0 < D) (ht : T ⊆ range D)
    (hb : ∀ d ∈ (range K).erase 0, ∀ b ∈ B, 0 < d*b ∧ d*b < D)
    (htau : ∀ t ∈ (range D).erase 0, (t.divisors.card:ℝ) ≤ τ) (htau0 : 0 ≤ τ)
    (hl : ∀ d ∈ (range K).erase 0, ‖flux X x (d:ℤ)‖ ≤ L) (hl0 : 0 ≤ L) :
    (K:ℝ) * test X x (B ×ˢ T) (dilate D) W ≤ 4 *
      ((X.card:ℝ) * (B.card * (T.card:ℝ))^2 + 2*L * (B.card * (τ * ((D:ℝ) * T.card)))) := by
  apply (triple_kernel hw hk hl).trans
  rw [card_product, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (product_parseval hd ht hb htau htau0) (by positivity))) (by norm_num)


open WnqmGoldbach19.Multiplier

/-- An elementary finite form of the dyadic summation in (17). -/
theorem folded_cap (Q : Finset ℕ) (z : ℕ → (AddCircle (1:ℝ))) (b : ℕ) {L : ℝ}
    (hn : (Q.card:ℝ) ≤ L)
    (hf : ∀ i < b, ((Q.filter fun q => ‖z q‖ ≤ 1/(2:ℝ)^i).card:ℝ) * 2^i ≤ L) :
    (∑ q ∈ Q, cap (2^b) (z q)) ≤ (b+1:ℝ)*L := by
  induction b with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,pow_zero]
    apply (sum_le_sum (s:=Q) (fun q _ => cap_le one_pos (z q))).trans
    simpa only [sum_const,nsmul_eq_mul,mul_one] using hn
  | succ b ih =>
    have hs : (∑ q ∈ Q, if ‖z q‖ ≤ 1/(2:ℝ)^b then (2:ℝ)^b else 0) ≤ L := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact hf b (by omega)
    rw [pow_succ]
    apply (sum_le_sum (fun q _ => cap_step (by positivity : 0 < (2:ℝ)^b) (z q))).trans
    rw [sum_add_distrib]
    apply (add_le_add (ih (fun i hi => hf i (by omega))) hs).trans_eq
    push_cast
    ring

private theorem geom_cap (z : (AddCircle (1:ℝ))) (J : ℕ) :
    ‖∑ j ∈ range J, (fourier 1 z)^j‖ ≤ cap J z := by
  have h := partial_sum (W:=J) (l:=J) (r:=2*J)
  by_cases hj : 0 < J
  · specialize h hj le_rfl (by omega) le_rfl z
    rw [Finset.sum_Ico_eq_sum_range, show 2*J-J = J by omega] at h
    have hu : ‖fourier 1 z‖ = 1 := by rw [fourier_one, Circle.norm_coe]
    simpa only [pow_add, ← mul_sum, norm_mul, norm_pow, hu, one_pow, one_mul] using h
  · have h0 : J = 0 := by omega
    rw [h0, sum_range_zero, norm_zero,cap]
    split <;> positivity

noncomputable def leg (θ : ℕ → (AddCircle (1:ℝ))) (p : ℕ × ℕ) : (AddCircle (1:ℝ)) := p.2 • θ p.1

theorem completed_flux (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (b d : ℕ) {L : ℝ}
    (hn : (Q.card:ℝ) ≤ L)
    (hf : ∀ i < b, ((Q.filter fun q => ‖d • θ q‖ ≤ 1/(2:ℝ)^i).card:ℝ) * 2^i ≤ L) :
    ‖flux (Q ×ˢ range (2^b)) (leg θ) (d:ℤ)‖ ≤ (b+1:ℝ)*L := by
  apply le_trans _ (folded_cap Q (fun q => d • θ q) b hn hf)
  rw [flux, sum_product]
  refine norm_sum_le_of_le _ fun q _ => ?_
  have hh (j : ℕ) : fourier (d:ℤ) (leg θ (q,j)) = (fourier 1 (d • θ q))^j := by
    rw [leg,fourier_apply,fourier_one,natCast_zsmul,smul_comm,toCircle_nsmul,Circle.coe_pow]
  simp_rw [hh]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using geom_cap (d • θ q) (2^b)

theorem original_grid {D K : ℕ} {B T Q : Finset ℕ} {W L τ : ℝ}
    (θ : ℕ → (AddCircle (1:ℝ))) (b : ℕ) (hw : 0 < W) (hk : K = ⌈W/16⌉₊) (hd : 0 < D) (ht : T ⊆ range D)
    (hb : ∀ d ∈ (range K).erase 0, ∀ r ∈ B, 0 < d*r ∧ d*r < D)
    (htau : ∀ t ∈ (range D).erase 0, (t.divisors.card:ℝ) ≤ τ) (htau0 : 0 ≤ τ)
    (hn : (Q.card:ℝ) ≤ L)
    (hf : ∀ d ∈ (range K).erase 0, ∀ i < b,
      ((Q.filter fun q => ‖d • θ q‖ ≤ 1/(2:ℝ)^i).card:ℝ) * 2^i ≤ L) :
    (K:ℝ) * test (Q ×ˢ range (2^b)) (leg θ) (B ×ˢ T) (dilate D) W ≤ 4 *
      ((Q.card:ℝ) * 2^b * (B.card * (T.card:ℝ))^2 +
        2*((b+1:ℝ)*L) * (B.card * (τ * ((D:ℝ) * T.card)))) := by
  have hL := (Nat.cast_nonneg _).trans hn
  simpa only [card_product,card_range,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    spectral_bound hw hk hd ht hb htau htau0 (fun d hd' => completed_flux Q θ b d hn (hf d hd'))
      (by positivity)


end Worst23
