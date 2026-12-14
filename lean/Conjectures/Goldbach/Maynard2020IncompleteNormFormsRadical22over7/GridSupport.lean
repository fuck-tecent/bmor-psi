import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GridLevel

namespace RadicalSieve
open Finset Filter NumberField MaynardTruncated MaynardComparison MaynardHarman
open MaynardPreSieve UniqueFactorizationMonoid
open scoped Classical Topology
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k H z : ℕ} {a c l τ δ ε : ℝ}
variable {A T : Finset (Ideal (𝓞 K))} {I D : Ideal (𝓞 K)}

def factorLimit (n : ℕ) (τ : ℝ) := ⌊((n:ℝ)+1)/τ⌋₊
def span (n : ℕ) := 2*(n:ℝ)
def cutoff (H : ℕ) (τ : ℝ) := ⌊(H:ℝ)^τ⌋₊
def dust : ℝ := 1/10000000

theorem mem_supp {P : Ideal (𝓞 K)} :
    P ∈ supp H z l I ↔ P ∈ pool K H z l ∧ P ∣ I := mem_filter

theorem supp_card (hH : 1 < (H:ℝ)) (hτ : 0 < τ) (ha : 0 < a) (hac : a < c)
    (hc : c ≤ H) (hi : I ∈ window K n a c H)
    (hcop : (primorial (cutoff H τ)).Coprime I.absNorm) (l : ℝ) :
    (supp H (cutoff H τ) l I).card ≤ factorLimit n τ := by
  have h0 : I ≠ ⊥ := (CMGold.mem_idealBall.mp (mem_sdiff.mp hi).1).1
  have hs : supp H (cutoff H τ) l I ⊆ (normalizedFactors I).toFinset := by
    intro P hp
    have e := mem_supp.mp hp
    exact Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff h0).mpr
      ⟨prime_of_pool e.1,e.2⟩)
  exact (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    (factors_card_bound K hH hτ ha hac hc hi hcop))

theorem supp_modulus (hs : T ⊆ pool K H z l) :
    supp H z l (modulus T) = T := by
  ext P
  rw [mem_supp]
  constructor
  · rintro ⟨hp,hd⟩
    have hpr := prime_of_pool hp
    obtain ⟨Q,hq,hdiv⟩ := (hpr.dvd_finsetProd_iff id).mp hd
    have heq := associated_iff_eq.mp (hpr.associated_of_dvd (prime_of_pool (hs hq)) hdiv)
    exact heq.symm ▸ hq
  intro hp
  exact ⟨hs hp,(modulus_dvd_iff hs _).mp dvd_rfl _ hp⟩

theorem window_span (hn : 0 < n) (hH : 1 < (H:ℝ)) (ha : 0 < a) (hac : a < c)
    (hc : c ≤ H) (hi : I ∈ window K n a c H) :
    (I.absNorm:ℝ) ≤ (H:ℝ)^(span n) := by
  have hu := ((mem_window K n ha.le (ha.trans hac).le H I).mp hi).2
  have h := hu.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_lt_one.trans hH).le n))
  rw [mul_comm,← pow_succ,← Real.rpow_natCast] at h
  apply h.trans
  apply Real.rpow_le_rpow_of_exponent_le hH.le
  unfold span
  push_cast
  have h1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  linarith

theorem norm_dvd (hI : I ≠ ⊥) (hd : D ∣ I) : (D.absNorm:ℝ) ≤ I.absNorm := by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))
    (map_dvd Ideal.absNorm hd)

theorem supp_all (hI : I ≠ ⊥) (hcop : (primorial z).Coprime I.absNorm)
    (hs : (I.absNorm:ℝ) ≤ (H:ℝ)^l) :
    supp H z l I = (normalizedFactors I).toFinset := by
  ext P
  rw [Multiset.mem_toFinset,mem_normalizedFactors_iff hI,mem_supp]
  refine ⟨fun h => ⟨prime_of_pool h.1,h.2⟩,?_⟩
  rintro ⟨hp,hd⟩
  exact ⟨mem_pool.mpr ⟨hp.ne_zero,Ideal.isPrime_of_prime hp,(norm_dvd hI hd).trans hs,
    hcop.of_dvd_right (map_dvd Ideal.absNorm hd)⟩,hd⟩

theorem exact_product (hI : I ≠ ⊥) (hcop : (primorial z).Coprime I.absNorm)
    (hs : (I.absNorm:ℝ) ≤ (H:ℝ)^l) (hsq : Squarefree I) :
    modulus (supp H z l I) = I := by
  rw [supp_all hI hcop hs,modulus,Finset.prod_eq_multiset_prod]
  have hn := (squarefree_iff_nodup_normalizedFactors hI).mp hsq
  simp only [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hn,Multiset.map_id']
  exact associated_iff_eq.mp (prod_normalizedFactors hI)

theorem window_ht (K : Type) [Field K] [NumberField K] (hn : 0 < n) (ha : 0 < a)
    (hac : a < c) :
    ∀ᶠ H : ℕ in atTop, ∀ I ∈ window K n a c H,
      22 - dust ≤ ht n H I ∧ ht n H I ≤ 22 + dust := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hc := ha.trans hac
  have hd : 0 < dust := by unfold dust; norm_num
  have hh := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hlim (b : ℝ) :
      Tendsto (fun H : ℕ => 22/(n:ℝ) * (Real.log b / Real.log H)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x:=Real.log b) |>.div_atTop hh).const_mul (22/(n:ℝ))
  filter_upwards [(hlim a).eventually_const_lt (neg_lt_zero.mpr hd),
    (hlim c).eventually_lt_const hd,eventually_gt_atTop (1:ℕ)] with H hl hu hH
  intro I hi
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  have hH₀ := zero_lt_one.trans hH'
  have hlog := Real.log_pos hH'
  have hi' := ((mem_window K n ha.le hc.le H I).mp hi)
  have hp := mul_pos ha (pow_pos hH₀ n)
  have hb (b : ℝ) (hb : 0 < b) :
      22/(n:ℝ) * (Real.log (b*(H:ℝ)^n) / Real.log H) =
        22 + 22/(n:ℝ) * (Real.log b / Real.log H) := by
    rw [Real.log_mul hb.ne' (pow_pos hH₀ n).ne',Real.log_pow]
    field_simp
    ring
  have hscale : (0:ℝ) ≤ 22/(n:ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.log_le_log hp hi'.1.le) hlog.le) hscale
  have h₂ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.log_le_log (hp.trans hi'.1) hi'.2) hlog.le) hscale
  rw [hb a ha] at h₁
  rw [hb c hc] at h₂
  exact ⟨le_trans (by linarith only [hl]) h₁,le_trans h₂ (by linarith only [hu])⟩

theorem good_size (hn : 0 < n) (hτ : 0 < τ) (ha : 0 < a) (hac : a < c)
    (hδ : 0 < δ) (hd : (factorLimit n τ:ℝ)*δ ≤ dust) :
    ∀ᶠ H : ℕ in atTop, ∀ I ∈ window K n a c H,
      (primorial (cutoff H τ)).Coprime I.absNorm → Squarefree I →
      sized (grid n H δ) (supp H (cutoff H τ) (span n) I) := by
  filter_upwards [window_ht K hn ha hac,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop c,
    eventually_gt_atTop (1:ℕ)] with H hh hc hH
  intro I hi hcop hsq
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  have h0 : I ≠ ⊥ := (CMGold.mem_idealBall.mp (mem_sdiff.mp hi).1).1
  have he := exact_product h0 hcop (window_span hn hH' ha hac hc hi) hsq
  have hh' := grid_bounds n hH' hδ (A:=supp H (cutoff H τ) (span n) I)
    (fun _ hp => (mem_pool.mp (mem_supp.mp hp).1).1)
  rw [he] at hh'
  have h' := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (supp_card hH' hτ ha hac hc hi hcop (span n))) hδ.le).trans hd
  obtain ⟨h₁,h₂⟩ := hh I hi
  unfold dust at h₁ h₂ h'
  exact ⟨le_trans (by linarith only [h₁]) hh'.1,le_trans hh'.2 (by linarith only [h₂,h'])⟩


end
end RadicalSieve
