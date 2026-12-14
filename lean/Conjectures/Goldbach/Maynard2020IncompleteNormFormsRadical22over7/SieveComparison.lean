import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Outside
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SquareError

namespace RadicalSieve
open NumberField Finset Filter MaynardComparison MaynardMaximal MaynardHarman
open MaynardCell MaynardStatement MaynardFrozenSeries
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n k H θ M : ℕ} {a c τ δ ε : ℝ}

def offSum (n H : ℕ) (a c τ δ : ℝ) (w : Ideal (𝓞 K) → ℝ) :=
  ∑ I ∈ window K n a c H, outside n H τ δ I * w I

def weightedSum (n H : ℕ) (a c τ δ : ℝ) (w : Ideal (𝓞 K) → ℝ) :=
  ∑ I ∈ window K n a c H, roughWeight n H (cutoff H τ) (span n) δ I * w I

theorem decompose (n H : ℕ) (a c τ δ : ℝ) (w : Ideal (𝓞 K) → ℝ) :
    weightedSum n H a c τ δ w - offSum n H a c τ δ w - openSum n H a c τ δ w =
      ∑ I ∈ window K n a c H with bad (cutoff H τ) I,
        roughWeight n H (cutoff H τ) (span n) δ I * w I := by
  rw [weightedSum,offSum,openSum,sum_filter,sum_filter,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro I hi
  by_cases hc : (primorial (cutoff H τ)).Coprime I.absNorm
  · by_cases hs : Squarefree I.absNorm
    · by_cases ho : openPattern δ (pattern n H τ δ I) <;>
        simp [outside,clean,bad,hc,hs,ho] <;> split <;> simp_all
    simp [outside,clean,bad,hc,hs]
  simp [outside,roughWeight,clean,bad,hc]

theorem weighted_bad (hn : 0 < n) (hH : 1 < (H:ℝ)) (ha : 0 < a) (hac : a < c)
    (hc : c ≤ H) (hτ : 0 < τ) (hδ : 0 < δ) (w : Ideal (𝓞 K) → ℝ) :
    |weightedSum n H a c τ δ w - offSum n H a c τ δ w - openSum n H a c τ δ w| ≤
      (2^(factorLimit n τ) * 16385) * badMass (window K n a c H) (cutoff H τ) w := by
  rw [decompose,badMass,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro I hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  rw [abs_mul,roughWeight,if_pos hb.1]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (sieve_abs (fun P _ => grid_nonneg n H hδ P)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (supp_card hH hτ ha hac hc hi hb.1 _)) (by norm_num)

theorem negligible.lt {m : ℕ} {f : ℕ → ℝ} (hf : negligible m f)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H in atTop, |f H| < η * scale m H := by
  unfold negligible at hf
  have h := hf.abs.eventually_lt_const (by rwa [abs_zero] : |(0:ℝ)| < η)
  filter_upwards [h,eventually_gt_atTop (1:ℕ)] with H hh hH
  rw [abs_div,abs_of_pos (scale_pos m hH)] at hh
  exact (div_lt_iff₀ (scale_pos m hH)).mp hh

theorem off_error (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (hkn : 22*k ≤ 7*n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (u : Fin (n-k) → Fin M)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ u a c) (hb : ∀ i, 1 ≤ (u i).val)
    (hε : buffer n ε) (he : ε ≤ dust) (hτ : 0 < τ) (ht : τ ≤ ε)
    (hδ : 0 < δ) (hd : (factorLimit n τ:ℝ)*δ ≤ dust) :
    let w := discrepancy hn E u a c
    negligible (n-k) (fun H =>
      weightedSum n H a c τ δ (w H) - offSum n H a c τ δ (w H)) := by
  intro w
  have hbad := bad_limit hn E hk (by omega) hθpos hτ ha hac hband
  have ho := open_limit hn E hk hkn hθpos hθ ha hac u hband hb hε he hτ ht hδ hd hbad
  have hr : negligible (n-k) (fun H =>
      weightedSum n H a c τ δ (w H) - offSum n H a c τ δ (w H) -
      openSum n H a c τ δ (w H)) := by
    apply hbad.of_bound (2^(factorLimit n τ)*16385)
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop c,
      eventually_gt_atTop (1:ℕ)] with H hc hH
    exact weighted_bad hn (by exact_mod_cast hH) ha hac hc hτ hδ _
  simpa only [w,sub_add_cancel] using hr.add ho

theorem exists_buffer (n : ℕ) : ∃ ε, buffer n ε ∧ ε ≤ dust := by
  have hp : 0 < ((n:ℝ)+1) := by positivity
  refine ⟨dust / (n+1:ℝ),⟨div_pos (by unfold dust;norm_num) hp,?_⟩,?_⟩
  · rw [mul_div_cancel₀ _ hp.ne']
    unfold dust
    norm_num
  exact div_le_self (by unfold dust;norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem comparison (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (hkn : 22*k ≤ 7*n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (u : Fin (n-k) → Fin M)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ u a c) (hb : ∀ i, 1 ≤ (u i).val)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → (factorLimit n τ:ℝ)*δ ≤ dust →
      ∀ᶠ H : ℕ in atTop, |offSum n H a c τ δ (discrepancy hn E u a c H)| <
        η * scale (n-k) H := by
  obtain ⟨ε,hε,he⟩ := exists_buffer n
  have hw := weight_small hn hkn hk E hθpos hθ ha hac hband (span n) (η/2) (half_pos hη)
  filter_upwards [hw,self_mem_nhdsWithin,(eventually_le_nhds hε.1).filter_mono
    nhdsWithin_le_nhds] with τ h hτ ht
  intro δ hδ hd
  have h' := off_error hn E hk hkn hθpos hθ ha hac u hband hb hε he (show 0 < τ from hτ) ht hδ hd
  filter_upwards [h,negligible.lt h' (half_pos hη)] with H h₁ h₂
  have h₃ : |weightedSum n H a c τ δ (discrepancy hn E u a c H)| < η/2 * scale (n-k) H :=
    h₁ δ hδ
  apply abs_lt.mpr
  rw [abs_lt] at h₂ h₃
  constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2]


end
end RadicalSieve
