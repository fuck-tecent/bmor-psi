import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SquareCell

namespace RadicalSieve
open NumberField Finset Filter MaynardHighDegree MaynardComparison MaynardTypeILevel
open MaynardMaximal MaynardCell MaynardStatement MaynardFrozenSeries
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n m k H z θ M : ℕ} {τ σ a c : ℝ}

theorem negligible.add {f g : ℕ → ℝ} (hf : negligible m f) (hg : negligible m g) :
    negligible m (fun H => f H + g H) := by
  unfold negligible at *
  simp only [add_div]
  simpa only [add_zero] using hf.add hg

theorem mult_pos (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : Ideal (𝓞 K)) : 0 ≤ multiplicity hn E b H I :=
  Nat.cast_nonneg _

theorem mult_bound (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hband : inBand (n:=n) (k:=k) θ b a c) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H → ∀ I : Ideal (𝓞 K), multiplicity hn E b H I ≤ C := by
  obtain ⟨C,hC,h⟩ := cellIdeal_fiber_bound hn E k a ha
  refine ⟨C,Nat.cast_pos.mpr hC,fun H hH I => Nat.cast_le.mpr (h M H hH b ?_ I)⟩
  exact fun u => (hband H hH u).1.le.trans (le_abs_self _)

def mainWeight (K : Type) [Field K] [NumberField K] (n m θ : ℕ) (a c : ℝ) (H : ℕ) :=
  singularRatio K n θ m * (H:ℝ)^m / (window K n a c H).card

theorem main_limit (K : Type) [Field K] [NumberField K] (m θ : ℕ)
    (hn : 0 < n) (ha : 0 < a) (hac : a < c) :
    Tendsto (fun H : ℕ => mainWeight K n m θ a c H * scale n H / scale m H)
      atTop (𝓝 (singularRatio K n θ m / (dedekindZeta_residue K * (c-a)))) := by
  have hz := mul_pos (dedekindZeta_residue_pos K) (sub_pos.mpr hac)
  apply (tendsto_const_nhds.div (window_limit K hn ha hac) hz.ne').congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
  have hx := Nat.cast_pos (α:=ℝ) |>.mpr (show 0 < H by omega)
  have hy := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  unfold mainWeight scale
  rw [div_div_eq_mul_div]
  field_simp
  rw [Pi.div_apply,div_div_eq_mul_div]

theorem bad_main_limit (K : Type) [Field K] [NumberField K] (m θ : ℕ)
    (hn : 0 < n) (ha : 0 < a) (hac : a < c) (hτ : 0 < τ) :
    negligible m (fun H => (((window K n a c H).filter (bad (cutoff H τ))).card:ℝ) *
      |mainWeight K n m θ a c H|) := by
  have hb := bad_window_limit K n a (ha.trans hac) hτ
  unfold negligible at *
  have hlim := hb.mul (main_limit K m θ hn ha hac).abs
  rw [zero_mul] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
  rw [abs_div,abs_mul,abs_of_pos (scale_pos n hH),abs_of_pos (scale_pos m hH)]
  field_simp [(scale_pos n hH).ne']

theorem mult_bad_limit (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h3 : 3*k < n) (hθ : 0<θ) (hτ : 0<τ)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hband : inBand (n:=n) (k:=k) θ b a c) :
    negligible (n-k) (fun H => ∑ I ∈ window K n a c H with bad (cutoff H τ) I,
      multiplicity hn E b H I) := by
  let σ := ((n-k:ℕ):ℝ) - (n:ℝ)/3*2
  have hσ : 0 < σ := by
    have he : 3*(k:ℝ) < n := by exact_mod_cast h3
    unfold σ
    rw [Nat.cast_sub (show k ≤ n by omega)]
    linarith
  have hσm : σ < ((n-k:ℕ):ℝ) := sub_lt_self _ (by positivity)
  obtain ⟨C,hC,hfib⟩ := mult_bound hn E ha hband
  have hs := smallCell_limit hn E b (by omega) hθ hτ hσ hσm
  have hl := large_window_limit K a τ (ha.trans hac) h3
  apply (hs.add (hl.const_mul C)).of_bound 1
  filter_upwards [eventually_ge_atTop (1:ℕ)] with H hH
  let z := cutoff H τ
  let Y := (H:ℝ)^((n:ℝ)/3)
  let W := window K n a c H
  let L := covered W z Y
  let V := W.filter (fun I => ∃ D ∈ smallSquares K (n-k) H z σ, D ∣ I)
  let w := multiplicity hn E b H
  have hw (I) : 0 ≤ w I := mult_pos ..
  have hsubset : W.filter (bad z) ⊆ V ∪ L := by
    intro I hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    have h₀ : I ≠ ⊥ := (CMGold.mem_idealBall.mp (mem_sdiff.mp hi).1).1
    obtain ⟨D,hd,hD⟩ := square_witness h₀ hb
    by_cases hp : Y^2 ≤ D.absNorm
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,D,hd,hD,hp⟩)
    have hd' : D ∈ levelIdeals K (n-k) σ H 1 := by
      apply (mem_levelIdeals K).mpr
      refine ⟨hD.1,Nat.coprime_one_left _,(not_le.mp hp).le.trans_eq ?_⟩
      have hx : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
      unfold Y σ
      rw [sub_sub_cancel,Real.rpow_mul hx.le,Real.rpow_two]
    exact mem_union_left _ (mem_filter.mpr ⟨hi,D,mem_filter.mpr ⟨hd',hD⟩,hd⟩)
  have hV : (∑ I ∈ V, w I) = ((smallCell hn E b H z σ).card:ℝ) :=
    multiplicity_sum hn E ha hac hband hH _
  have hL : (∑ I ∈ L, w I) ≤ C * (L.card:ℝ) := by
    apply (sum_le_sum (s:=L) (g:=fun _ => C) (fun I _ => hfib H hH I)).trans_eq
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [one_mul,abs_of_nonneg (sum_nonneg (fun _ _ => hw _))]
  apply (sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => hw _)).trans
  apply le_trans _ (add_le_add hV.le hL)
  exact (le_add_of_nonneg_right
    (sum_nonneg (s:=V ∩ L) (f:=w) (fun _ _ => hw _))).trans_eq sum_union_inter

theorem bad_limit (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h3 : 3*k < n) (hθ : 0<θ) (hτ : 0<τ)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hband : inBand (n:=n) (k:=k) θ b a c) :
    negligible (n-k) (fun H => badMass (window K n a c H) (cutoff H τ)
      (discrepancy hn E b a c H)) := by
  have hm := mult_bad_limit hn E hk h3 hθ hτ ha hac hband
  have hr := bad_main_limit K (n-k) θ hn ha hac hτ
  apply (hm.add hr).of_bound 1
  filter_upwards with H
  unfold badMass
  rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _),one_mul]
  let W := (window K n a c H).filter (bad (cutoff H τ))
  have he : (W.card:ℝ) * |mainWeight K n (n-k) θ a c H| =
      ∑ _I ∈ W, |mainWeight K n (n-k) θ a c H| := by rw [sum_const,nsmul_eq_mul]
  change (∑ I ∈ W, |discrepancy hn E b a c H I|) ≤
    (∑ I ∈ W, multiplicity hn E b H I) + (W.card:ℝ) * _
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro I hi
  unfold discrepancy
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (mult_pos ..)]
  exact le_rfl


end
end RadicalSieve
