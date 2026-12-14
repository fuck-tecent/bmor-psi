import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SieveComparison

namespace RadicalSieve
open NumberField Finset Filter MaynardComparison MaynardMaximal MaynardHarman
open MaynardCell MaynardStatement MaynardFrozenSeries MaynardLocalization MaynardPureNorm
open MaynardMacroPartition MaynardTranslatedUpper MaynardSelbergUpper
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n k H θ M : ℕ} {a c τ δ ε : ℝ}

def Margin (K : Type) [Field K] [NumberField K] (n : ℕ) (a c : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ δ : ℝ, 0 < δ ∧
    (factorLimit n τ:ℝ)*δ ≤ dust ∧ ∀ᶠ H : ℕ in atTop,
    d * scale n H ≤ ((primeWindow K n a c H).card:ℝ) - totalLoss K n H a c τ δ

theorem margin_of_loss_bound (hn : 0<n) (ha : 0<a) (hac : a<c)
    {r : ℝ} (hr : r < 1)
    (h : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ δ : ℝ, 0 < δ ∧ (factorLimit n τ:ℝ)*δ ≤ dust ∧
      ∀ᶠ H : ℕ in atTop, totalLoss K n H a c τ δ / scale n H ≤ r * ((c-a)/(n:ℝ))) :
    Margin K n a c := by
  let p := (c-a)/(n:ℝ)
  have hp : 0 < p := div_pos (sub_pos.mpr hac) (Nat.cast_pos.mpr hn)
  have hd := sub_pos.mpr (mul_lt_of_lt_one_left hp hr)
  refine ⟨(p-r*p)/2,half_pos hd,?_⟩
  filter_upwards [h] with τ hτ
  obtain ⟨δ,hδ,hd',hh⟩ := hτ
  refine ⟨δ,hδ,hd',?_⟩
  have hprime : Tendsto (fun H : ℕ => ((primeWindow K n a c H).card:ℝ) / scale n H)
      atTop (𝓝 p) := by
    simp only [scale,div_div_eq_mul_div]
    exact prime_window_limit K hn ha hac
  filter_upwards [hh,hprime.eventually_const_lt
    (show r*p+(p-r*p)/2 < p by linarith),eventually_gt_atTop (1:ℕ)] with H h₁ h₂ hH
  apply (le_div_iff₀ (scale_pos n hH)).mp
  conv_rhs => rw [sub_div]
  change _ ≤ r*p at h₁
  linarith

theorem off_identity (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (a c τ δ : ℝ) :
    offSum n H a c τ δ (multiplicity hn E b H) =
      offSum n H a c τ δ (discrepancy hn E b a c H) +
        (∑ I ∈ window K n a c H, outside n H τ δ I) * mainWeight K n (n-k) θ a c H := by
  rw [offSum,offSum,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [discrepancy,mul_sub,mainWeight,sub_add_cancel]

theorem off_le_cell (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (ha : 0<a) (hac : a<c) {b : Fin (n-k) → Fin M}
    (hband : inBand (n:=n) (k:=k) θ b a c)
    (hτ : 0 < τ) (hδ : 0 < δ) (hd : (factorLimit n τ:ℝ)*δ ≤ dust) :
    ∀ᶠ H : ℕ in atTop,
      offSum n H a c τ δ (multiplicity hn E b H) ≤ (cellCount n k θ M b H:ℝ) := by
  filter_upwards [outside_le (K:=K) hn ha hac hτ hδ hd,eventually_gt_atTop (0:ℕ)]
    with H h hH
  let f := fun I : Ideal (𝓞 K) => I.absNorm.Prime
  apply le_trans (b:=∑ I ∈ window K n a c H with f I, multiplicity hn E b H I)
  · rw [offSum,sum_filter]
    apply sum_le_sum
    intro I hi
    refine (mul_le_mul_of_nonneg_right (h I hi) (mult_pos ..)).trans ?_
    simp only [f,ite_mul,one_mul,zero_mul,le_refl]
  rw [multiplicity_sum hn E ha hac hband hH f]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  have hp := (mem_filter.mp hu).2
  unfold f at hp
  rw [cellIdeal_norm] at hp
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_,hp⟩
  have hpos := (mul_pos ha (pow_pos (Nat.cast_pos.mpr hH : (0:ℝ)<H) n)).trans
    (hband H hH u).1
  have hz : 0 < MaynardSquarefree.translateForm n (n-k) θ H (blockOffset H b) u :=
    by exact_mod_cast hpos
  have htwo := hp.two_le
  omega

theorem cell_lower (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (hkn : 22*k ≤ 7*n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (b : Fin (n-k) → Fin M)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hb : ∀ i, 1 ≤ (b i).val)
    (hmargin : Margin K n a c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ H : ℕ in atTop, d * scale (n-k) H ≤ cellCount n k θ M b H := by
  obtain ⟨d,hd,h⟩ := hmargin
  let p := singularRatio K n θ (n-k) / (dedekindZeta_residue K * (c-a))
  have hs := (singular_ratio_convergence K (by omega) (by omega) (Nat.sub_le n k)
    hθpos hθ E).2.2.1
  have hp : 0 < p := div_pos hs (mul_pos (dedekindZeta_residue_pos K) (sub_pos.mpr hac))
  have hη : 0 < d*p/4 := by positivity
  refine ⟨d*p/4,hη,?_⟩
  have hcomp := comparison hn E hk hkn hθpos hθ ha hac b hband hb (d*p/4) hη
  have hτs : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ ∧ τ ≤ dust :=
    (show ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ from self_mem_nhdsWithin).and
      ((eventually_le_nhds (show 0 < dust by unfold dust;norm_num)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨τ,⟨hτ,ht⟩,hcomp',δ,hδ,hδ',hL⟩ := (hτs.and (hcomp.and h)).exists
  have hm := (main_limit K (n-k) θ hn ha hac).eventually_const_lt
    (show p/2 < p by linarith)
  filter_upwards [hL,hm,hcomp' δ hδ hδ',outside_sum (K:=K) hn ha hac hτ ht hδ hδ',
    off_le_cell hn E ha hac hband hτ hδ hδ',eventually_gt_atTop (1:ℕ)]
      with H h₁ h₂ h₃ h₄ h₅ hH
  have h₀ := scale_pos (n-k) hH
  have h₆ := (lt_div_iff₀ h₀).mp h₂
  have hw : 0 ≤ mainWeight K n (n-k) θ a c H := by unfold mainWeight; positivity
  have hmain := mul_le_mul_of_nonneg_right (h₁.trans h₄) hw
  have h₇ := mul_lt_mul_of_pos_left h₆ hd
  rw [off_identity hn E] at h₅
  linarith only [h₇,hmain,h₅,(abs_lt.mp h₃).1]

theorem global_lower {b : Fin (n-k) → Fin M} (hM : 0 < M)
    {d : ℝ} (hd : 0 < d) (hl : ∀ᶠ H : ℕ in atTop, d * scale (n-k) H ≤ cellCount n k θ M b H) :
    ∃ (c_rad : ℝ) (N₀ : ℕ), 0 < c_rad ∧ 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c_rad * ((N:ℝ)^(n-k)) / Real.log N ≤ (positivePrimeBox n (n-k) θ N).card := by
  let r := 1 / (M:ℝ)^(n-k)
  have hr : 0 < r := by unfold r; positivity
  have hrat := (floor_scale_ratio (n-k) hM).eventually_const_lt (show r/2 < r by linarith)
  have hsub := (Nat.tendsto_div_const_atTop hM.ne').eventually hl
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (3:ℕ)).and (hrat.and hsub))
  refine ⟨d*(r/2),N₀,by positivity,(hN₀ _ le_rfl).1,?_⟩
  intro N hN
  obtain ⟨h₀,h₁,h₂⟩ := hN₀ N hN
  have hle : cellCount n k θ M b (N/M) ≤ (positivePrimeBox n (n-k) θ N).card := by
    apply le_trans _ (remainder_bound n (n-k) θ M N hM).1
    rw [partition_exact]
    exact single_le_sum (fun j _ => Nat.zero_le (translatedPrimeCount n (n-k) θ (N/M)
      (blockOffset (N/M) j))) (mem_univ b)
  have hv := (lt_div_iff₀ (scale_pos (n-k) (by omega : 1<N))).mp h₁
  have hu := mul_le_mul_of_nonneg_left hv.le hd.le
  rw [←mul_assoc] at hu
  rw [mul_div_assoc]
  exact hu.trans (h₂.trans (Nat.cast_le.mpr hle))

theorem finish (hmargin : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (a c : ℝ),
    0 < n → 0 < a → a < c → Margin K n a c)
    (n k θ : ℕ) (hk : 1 ≤ k) (hkn : 22*k ≤ 7*n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ (c_rad : ℝ) (N₀ : ℕ), 0 < c_rad ∧ 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c_rad * ((N:ℝ)^(n-k)) / Real.log N ≤ (positivePrimeBox n (n-k) θ N).card := by
  have hn : 0 < n := by omega
  let := radicalField hn hθ
  let := radical_number_field hn hθ
  let E : RationalOrder n θ ≃ₐ[ℚ] RadicalAlgebra n θ := AlgEquiv.refl
  obtain ⟨M,hM,b,hb⟩ := exists_interior_box n k θ (by omega)
  obtain ⟨hpos,hint⟩ := mem_interiorBoxes.mp hb
  obtain ⟨a,c,ha,hac,hband⟩ := positive_norm_band hM hpos
  obtain ⟨d,hd,hl⟩ := cell_lower hn E hk hkn (by omega) hθ ha hac b hband hint
    (hmargin _ _ _ _ hn ha hac)
  exact global_lower hM hd hl

end
end RadicalSieve
