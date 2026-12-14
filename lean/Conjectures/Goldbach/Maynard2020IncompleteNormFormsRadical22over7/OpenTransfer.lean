import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SplitClasses

namespace RadicalSieve
open Finset Filter NumberField MaynardTruncated MaynardBilinear MaynardMaximal
open MaynardCell MaynardComparison MaynardHarman MaynardStatement
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n k H θ M : ℕ}
variable {δ τ a c ε : ℝ} {b s : Multiset ℕ}

def negligible (m : ℕ) (f : ℕ → ℝ) :=
  Tendsto (fun H => f H / scale m H) atTop (𝓝 0)

theorem scale_pos {H : ℕ} (m : ℕ) (hH : 1 < H) : 0 < scale m H :=
  div_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (Real.log_pos (by exact_mod_cast hH))

theorem negligible.of_bound {m : ℕ} {f g : ℕ → ℝ} (hg : negligible m g)
    (C : ℝ) (he : ∀ᶠ H : ℕ in atTop, |f H| ≤ C * g H) :
    negligible m f := by
  unfold negligible at *
  have hlim : Tendsto (fun H => C * (g H / scale m H)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hg.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [he,eventually_gt_atTop (1:ℕ)] with H h hH
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (scale_pos m hH),← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (scale_pos m hH).le

theorem negligible.coeff {m : ℕ} {f g h : ℕ → ℝ} (hf : negligible m f)
    (hg : negligible m g) {C : ℝ} (hc : C ≠ 0) (D : ℝ)
    (he : ∀ᶠ H : ℕ in atTop, |f H - C * h H| ≤ D * g H) : negligible m h := by
  have h₁ : negligible m (fun H => f H - C * h H) := hg.of_bound D he
  unfold negligible at *
  have h₂ := (hf.sub h₁).div_const C
  rw [sub_zero,zero_div] at h₂
  apply h₂.congr'
  filter_upwards with H
  simp only [sub_div,sub_sub_cancel, mul_div_assoc, mul_div_cancel_left₀ _ hc]

def patterns (n : ℕ) (τ δ : ℝ) : Finset (Multiset ℕ) :=
  ((factorLimit n τ • Multiset.range (⌈44/δ⌉₊+1)).powerset.toFinset).filter
    (fun s => s.card ≤ factorLimit n τ ∧ openPattern δ s)

theorem mem_patterns {I : Ideal (𝓞 K)} (hn : 0 < n) (hH : 1 < (H:ℝ)) (hτ : 0 < τ)
    (ha : 0 < a) (hac : a < c) (hc : c ≤ H) (hδ : 0 < δ)
    (hi : I ∈ window K n a c H) (hcop : (primorial (cutoff H τ)).Coprime I.absNorm)
    (ho : openPattern δ (pattern n H τ δ I)) :
    pattern n H τ δ I ∈ patterns n τ δ := by
  have hc' : (pattern n H τ δ I).card ≤ factorLimit n τ := by
    rw [pattern,shape_card]
    exact supp_card hH hτ ha hac hc hi hcop _
  refine mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr ?_),hc',ho⟩
  apply Multiset.le_iff_count.mpr
  intro i
  by_cases h : i ∈ pattern n H τ δ I
  · obtain ⟨P,hP,he⟩ := (mem_shape (idx n H δ)).mp h
    obtain ⟨h₀,_,hu,_⟩ := mem_pool.mp (mem_supp.mp hP).1
    have hl : ht n H P ≤ 44 := by
      rw [ht_le_iff hn hH h₀,show 44*(n:ℝ)/22 = span n by unfold span;ring]
      exact hu
    have hi' : i ≤ ⌈44/δ⌉₊ := he ▸ Nat.ceil_mono (div_le_div_of_nonneg_right hl hδ.le)
    have he' := Multiset.count_pos.mpr
      (Multiset.mem_range.mpr (show i < ⌈44/δ⌉₊+1 by omega))
    rw [Multiset.count_nsmul]
    exact (Multiset.count_le_card i _).trans (hc'.trans (Nat.le_mul_of_pos_right _ he'))
  rw [Multiset.count_eq_zero.mpr h]
  exact Nat.zero_le _

theorem negligible.const_mul {m : ℕ} {f : ℕ → ℝ} (hf : negligible m f) (C : ℝ) :
    negligible m (fun H => C * f H) := by
  unfold negligible at *
  simpa only [mul_zero, mul_div_assoc] using hf.const_mul C

theorem negligible.finite_sum {ι : Type*} {m : ℕ} {F : ι → ℕ → ℝ}
    (S : Finset ι) (h : ∀ s ∈ S, negligible m (F s)) :
    negligible m (fun H => ∑ s ∈ S, F s H) := by
  unfold negligible at *
  simp_rw [sum_div]
  simpa only [sum_const_zero] using tendsto_finsetSum S h

theorem class_limit (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (hkn : 22*k ≤ 7*n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (u : Fin (n-k) → Fin M)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ u a c) (hb : ∀ i, 1 ≤ (u i).val)
    (hε : buffer n ε) (he : ε ≤ dust) (hτ : 0 < τ) (ht : τ ≤ ε)
    (hδ : 0 < δ) (hd : (factorLimit n τ:ℝ)*δ ≤ dust)
    (hbad : negligible (n-k) (fun H => badMass (window K n a c H) (cutoff H τ)
      (discrepancy hn E u a c H))) (hs : s ∈ patterns n τ δ) :
    negligible (n-k) (fun H => classSum n H a c τ δ s (discrepancy hn E u a c H)) := by
  obtain ⟨_,hc,b,hb',hl,hu⟩ := mem_filter.mp hs
  have hd' := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr ((Multiset.card_le_card hb').trans hc)) hδ.le).trans hd
  obtain ⟨t,rfl⟩ := exists_add_of_le hb'
  have hpos : 0 < (b+t).powerset.count b :=
    Multiset.count_pos.mpr (Multiset.mem_powerset.mpr hb')
  have hp' : (((b+t).powerset.count b):ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  let f := fun H => pairTotal (window K n a c H) (rowGroup K n H c τ δ t)
    (allGroup K n H τ δ b) (discrepancy hn E u a c H)
  have hf : negligible (n-k) f := group_rect hn E hk hkn hθpos hθ ha hac u hband hb
    hε he hτ ht hδ hd' hl hu t
  apply hf.coeff hbad hp' ((2:ℝ)^factorLimit n τ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop c,
    eventually_gt_atTop (1:ℕ)] with H hcH hH
  exact class_compare hn (by exact_mod_cast hH) hτ ha hac hcH δ b t _

def openSum (n H : ℕ) (a c τ δ : ℝ) (w : Ideal (𝓞 K) → ℝ) :=
  ∑ I ∈ window K n a c H with clean (cutoff H τ) I ∧ openPattern δ (pattern n H τ δ I),
    roughWeight n H (cutoff H τ) (span n) δ I * w I

theorem rough_cost {I : Ideal (𝓞 K)} (n H : ℕ) (δ : ℝ)
    (h : (primorial (cutoff H τ)).Coprime I.absNorm) :
    roughWeight n H (cutoff H τ) (span n) δ I = cost δ (pattern n H τ δ I) := by
  rw [roughWeight,if_pos h,pattern,cost_eq]
  rfl

theorem open_eq (hn : 0 < n) (hH : 1 < (H:ℝ)) (hτ : 0 < τ)
    (ha : 0 < a) (hac : a < c) (hc : c ≤ H) (hδ : 0 < δ) (w : Ideal (𝓞 K) → ℝ) :
    openSum n H a c τ δ w =
      ∑ s ∈ patterns n τ δ, cost δ s * classSum n H a c τ δ s w := by
  simp only [openSum,classSum,sum_filter,mul_sum]
  rw [sum_comm (s:=patterns n τ δ)]
  apply sum_congr rfl
  intro I hi
  by_cases he : clean (cutoff H τ) I ∧ openPattern δ (pattern n H τ δ I)
  · rw [if_pos he,rough_cost n H δ he.1.1]
    have hmem := mem_patterns hn hH hτ ha hac hc hδ hi he.1.1 he.2
    rw [sum_eq_single_of_mem _ hmem,if_pos ⟨he.1,rfl⟩]
    intro b _ hne
    rw [if_neg (fun h => hne h.2.symm),mul_zero]
  rw [if_neg he]
  symm
  apply sum_eq_zero
  intro b hb
  have hne : ¬(clean (cutoff H τ) I ∧ pattern n H τ δ I = b) := by
    rintro ⟨h,rfl⟩
    exact he ⟨h,(mem_filter.mp hb).2.2⟩
  rw [if_neg hne,mul_zero]

theorem open_limit (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (hkn : 22*k ≤ 7*n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (u : Fin (n-k) → Fin M)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ u a c) (hb : ∀ i, 1 ≤ (u i).val)
    (hε : buffer n ε) (he : ε ≤ dust) (hτ : 0 < τ) (ht : τ ≤ ε)
    (hδ : 0 < δ) (hd : (factorLimit n τ:ℝ)*δ ≤ dust)
    (hbad : negligible (n-k) (fun H => badMass (window K n a c H) (cutoff H τ)
      (discrepancy hn E u a c H))) :
    negligible (n-k) (fun H => openSum n H a c τ δ (discrepancy hn E u a c H)) := by
  let f := fun s H => cost δ s * classSum n H a c τ δ s (discrepancy hn E u a c H)
  have hsum : negligible (n-k) (fun H => ∑ s ∈ patterns n τ δ, f s H) :=
    negligible.finite_sum _ fun s hs => (class_limit hn E hk hkn hθpos hθ ha hac u
      hband hb hε he hτ ht hδ hd hbad hs).const_mul _
  apply Filter.Tendsto.congr' _ hsum
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop c,
    eventually_gt_atTop (1:ℕ)] with H hcH hH
  rw [open_eq hn (by exact_mod_cast hH) hτ ha hac hcH hδ]

end
end RadicalSieve
