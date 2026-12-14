import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.PairSizes

/-! Moving the prime pair along the wheel may miss a short initial segment.
The sieve bound controls this loss uniformly at every translated index. -/

noncomputable section
namespace ShortAP.Pairs
open Finset
open scoped BigOperators
open FixedCluster (scale)

variable {X A b : ℕ}

private theorem sum_shift (j : ℕ) {g : ℕ → ℝ} {M : ℝ}
    (hpos : ∀ n, 0 ≤ g n) (hM : 0 ≤ M) (hle : ∀ n ∈ I X b, g n ≤ M) :
    (∑ n ∈ I X b, g n) ≤ (∑ n ∈ I X b, g (n+W X*j)) + (W X*j:ℕ) * M := by
  let k := W X*j
  let U := (I X b).image (fun n => n+k)
  let V := I X b ∩ Ioc (X/3) (X/3+k)
  have hsub : I X b ⊆ U ∪ V := by
    intro n hn
    obtain ⟨hl,hu,hb⟩ := FixedCluster.mem_starts.mp hn
    by_cases hk : n ≤ X/3+k
    · exact mem_union_right _ (mem_inter.mpr ⟨hn,mem_Ioc.mpr ⟨hl,hk⟩⟩)
    · apply mem_union_left
      have he : n-k+k = n := Nat.sub_add_cancel (by omega)
      refine mem_image.mpr ⟨n-k,FixedCluster.mem_starts.mpr ⟨by omega,by omega,?_⟩,he⟩
      rw [← Nat.add_mul_mod_self_left _ _ j,show n-k+W X*j = n from he,hb]
  have hdis : Disjoint U V := by
    apply disjoint_left.mpr
    intro n hn hv
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact (Nat.add_lt_add_right (FixedCluster.mem_starts.mp hm).1 k).not_ge
      (mem_Ioc.mp (mem_inter.mp hv).2).2
  have hc : V.card ≤ k := by
    simpa only [Nat.card_Ioc,Nat.add_sub_cancel_left] using
      card_le_card (show V ⊆ Ioc (X/3) (X/3+k) from inter_subset_right)
  have hU : ∑ n ∈ U, g n = ∑ n ∈ I X b, g (n+k) :=
    sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)
  calc
    _ ≤ ∑ n ∈ U ∪ V, g n := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hpos n)
    _ = (∑ n ∈ I X b, g (n+k)) + ∑ n ∈ V, g n := by rw [sum_union hdis,hU]
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact (sum_le_card_nsmul V g M (fun n hn => hle n (mem_inter.mp hn).1)).trans
        (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hM)

variable {q : ℕ} [NeZero q] {a N₀ : ℕ} {E : Finset ℕ} {ν : ℤ → ℝ}

private theorem shift_budget (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (z : ZMod q) :
    ((W X * z.val:ℕ):ℝ) * (40 * (L X:ℝ))^2 ≤ (I X b).card * (c0^2/40) := by
  have hs := r.hs
  have hk : W X*z.val ≤ H X := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (z.val_lt.le.trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 20)))).trans s.upper
  have hk' : ((W X*z.val:ℕ):ℝ) ≤ (L X:ℝ)^6 := by exact_mod_cast hk
  calc
    _ ≤ (scale X)^6 * (40*scale X)^2 := by
      apply mul_le_mul (hk'.trans (pow_le_pow_left₀ (by positivity) r.hLscale _))
      · exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left r.hLscale (by norm_num)) _
      · positivity
      · positivity
    _ = 64000/40 * (scale X)^8 := by ring
    _ ≤ (c0^2 * scale X)/40 * (scale X)^8 := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right r.hwin (by norm_num)) (by positivity)
    _ = (scale X)^9 * (c0^2/40) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hs (by decide : 9 ≤ 998)).trans (r.hI s)) (by positivity)

private theorem compare_row (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (hν : Sieve X ν) {N : ℕ} (hN : N ∈ E) {z : ZMod q} (hz : z.val < q / 4) :
    (𝔼 n ∈ I X b, f X n * f X ((N:ℤ)-n)) ≤
      (𝔼 n ∈ I X b, F X (N,n) z) + c0^2/40 := by
  let g := fun n : ℕ => f X n * f X ((N:ℤ)-n)
  have hg (n : ℕ) : 0 ≤ g n := mul_nonneg (f_nonneg _ _) (f_nonneg _ _)
  have hM (n : ℕ) (hn : n ∈ I X b) : g n ≤ (40 * (L X:ℝ))^2 := by
    have hω : (N,n) ∈ windows X b E := mem_product.mpr ⟨hN,hn⟩
    have h := (s.f_le r.hH hν hω (0:ZMod q)).2
    have hq := r.hq q s.lower
    simpa [F,coord,g,show 0 < q/4 by omega] using h.1.trans h.2
  have hshift := sum_shift z.val hg (sq_nonneg _) hM
  have hF (n : ℕ) : F X (N,n) z = g (n+W X*z.val) := by
    simp [F,hz,g,coord]
  have hI : (0:ℝ) < (I X b).card := Nat.cast_pos.mpr (s.I_nonempty r.hH).card_pos
  apply le_of_mul_le_mul_left _ hI
  rw [card_mul_expect,mul_add,card_mul_expect]
  simp_rw [hF]
  exact hshift.trans (add_le_add le_rfl (shift_budget r s z))

private theorem selected_mass (hq : 20 ≤ q) :
    c0^2/200 ≤ 𝔼 z : ZMod q, if z.val < q/4 then c0^2/40 else 0 := by
  have hc : (univ.filter fun z : ZMod q => z.val < q/4).card = q/4 := by
    conv_rhs => rw [← card_range (q/4)]
    apply card_bij (fun z _ => z.val)
    · exact fun z hz => mem_range.mpr (mem_filter.mp hz).2
    · exact fun _ _ _ _ h => ZMod.val_injective _ h
    · intro n hn
      have hn' := mem_range.mp hn
      have he : (n : ZMod q).val = n := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
      exact ⟨n, mem_filter.mpr ⟨mem_univ _, by rwa [he]⟩,he⟩
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,hc,card_univ,ZMod.card]
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hu : (q:ℝ) ≤ 5*((q/4:ℕ):ℝ) := by exact_mod_cast (show q ≤ 5*(q/4) by omega)
  rw [le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg c0)]

theorem window_of_positive (r : Sizes X A) (s : Sample X A q a b N₀ E) (hν : Sieve X ν)
    (h : c0^2 / 20 ≤ 𝔼 ω ∈ windows X b E, f X ω.2 * f X ((ω.1:ℤ) - ω.2)) :
    c0^2 / 200 ≤ 𝔼 ω ∈ windows X b E, density (F (q:=q) X ω) := by
  unfold density
  rw [expect_comm]
  apply (selected_mass (r.hq q s.lower)).trans
  apply expect_le_expect
  intro z _
  split
  · rename_i hz
    rw [windows,expect_product] at h ⊢
    have he := expect_le_expect (s := E) (fun N hN => compare_row r s hν hN hz)
    rw [expect_add_distrib,expect_const s.ne] at he
    exact le_trans (by linarith : c0^2/40 ≤ c0^2/20 - c0^2/40)
      (sub_le_iff_le_add.mpr (h.trans he))
  · exact expect_nonneg (fun ω hω => (s.f_le r.hH hν hω z).1)

end ShortAP.Pairs
