import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.OpenTransfer

namespace RadicalSieve
open Finset NumberField Filter MaynardTruncated MaynardComparison
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n H z : ℕ} {τ δ a c : ℝ}
variable {P I : Ideal (𝓞 K)}

def outside (n H : ℕ) (τ δ : ℝ) (I : Ideal (𝓞 K)) :=
  if clean (cutoff H τ) I ∧ ¬openPattern δ (pattern n H τ δ I)
  then roughWeight n H (cutoff H τ) (span n) δ I else 0

def loss (δ : ℝ) (s : Multiset ℕ) :=
  if openPattern δ s then 0 else max 0 (-cost δ s)

def totalLoss (K : Type) [Field K] [NumberField K] (n H : ℕ) (a c τ δ : ℝ) :=
  ∑ I ∈ window K n a c H with clean (cutoff H τ) I, loss δ (pattern n H τ δ I)

theorem loss_nonneg (δ : ℝ) (s : Multiset ℕ) : 0 ≤ loss δ s := by
  unfold loss
  split
  · exact le_rfl
  exact le_max_left ..

theorem prime_norm (h0 : P ≠ ⊥) (hP : P.IsPrime) (hs : Squarefree P.absNorm) :
    P.absNorm.Prime := by
  let p := (P.under ℤ).absNorm
  let : NeZero P := ⟨h0⟩
  have hp : p.Prime := Nat.absNorm_under_prime P
  have he : p^P.inertiaDeg ℤ = P.absNorm := Ideal.pow_inertiaDeg p P
  have hf := P.inertiaDeg_pos ℤ
  by_cases h : P.inertiaDeg ℤ = 1
  · rw [←he,h,pow_one]
    exact hp
  have hdiv : p^2 ∣ P.absNorm := by rw [←he];exact pow_dvd_pow p (by omega)
  rw [sq] at hdiv
  exact (hp.ne_one (Nat.isUnit_iff.mp (hs _ hdiv))).elim

theorem single_prime (hI : I ≠ ⊥) (hs : (I.absNorm:ℝ) ≤ (H:ℝ)^(span n))
    (hc : clean z I) (hcard : (supp H z (span n) I).card = 1) :
    I.absNorm.Prime := by
  have he := exact_product hI hc.1 hs (clean_sq hc)
  obtain ⟨P,hP⟩ := card_eq_one.mp hcard
  have hp := mem_supp.mp (show P ∈ supp H z (span n) I from hP.symm ▸ mem_singleton_self _)
  rw [hP,modulus,prod_singleton] at he
  rw [← he]
  exact prime_norm (mem_pool.mp hp.1).1 (mem_pool.mp hp.1).2.1 (he.symm ▸ hc.2)

theorem outside_le (hn : 0<n) (ha : 0<a) (hac : a<c)
    (hτ : 0 < τ) (hδ : 0 < δ) (hd : (factorLimit n τ:ℝ)*δ ≤ dust) :
    ∀ᶠ H : ℕ in atTop, ∀ I ∈ window K n a c H, outside n H τ δ I ≤
      if I.absNorm.Prime then (1:ℝ) else 0 := by
  filter_upwards [good_size (K:=K) hn hτ ha hac hδ hd,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop c,
    eventually_gt_atTop (1:ℕ)] with H hs hc hH
  intro I hi
  unfold outside
  split
  next h =>
    have hI : I ≠ ⊥ := (CMGold.mem_idealBall.mp (mem_sdiff.mp hi).1).1
    have ho : ¬accessible (grid n H δ) (supp H (cutoff H τ) (span n) I) :=
      fun h' => h.2 ((accessible_iff (idx n H δ) δ _).mp h')
    rw [roughWeight,if_pos h.1.1]
    refine (sieve_upper (hs I hi h.1.1 (clean_sq h.1)) ho
      (fun P _ => grid_nonneg n H hδ P)).trans ?_
    split
    next hh =>
      rw [if_pos (single_prime hI (window_span hn (by exact_mod_cast hH) ha hac hc hi) h.1 hh)]
    split <;> norm_num
  split <;> norm_num

theorem singleton_eval {ι : Type*} [DecidableEq ι] {x : ι} {w : ι → ℝ}
    (hs : sized w {x}) : ¬accessible w {x} ∧ sieve w {x} = 1 := by
  have h₁ := hs.1
  have h : level < mass w {x} := by unfold level; linarith
  constructor
  · rintro ⟨T,hT,hl,hu⟩
    rcases subset_singleton_iff.mp hT with hT|hT
    · norm_num [hT,mass,border] at hl
    rw [hT] at hu
    unfold topCut at hu
    unfold level at h
    linarith
  have he : coeff w {x} = 0 := if_neg (not_le.mpr h)
  have hz : coeff w ∅ = 1 := by
    norm_num [coeff,core,mass,amplitude,sign,level,border]
  rw [sieve,split_at (mem_singleton_self _)]
  simp [he,hz]

theorem prime_inside (hn : 0 < n) (ha : 0 < a) (hac : a < c)
    (hτ : 0 < τ) (ht : τ ≤ dust) (hδ : 0 < δ) (hd : (factorLimit n τ:ℝ)*δ ≤ dust) :
    ∀ᶠ H : ℕ in atTop, ∀ I ∈ window K n a c H, I.absNorm.Prime →
      clean (cutoff H τ) I ∧ outside n H τ δ I = 1 := by
  filter_upwards [window_ht K hn ha hac,good_size (K:=K) hn hτ ha hac hδ hd,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop c,
    eventually_gt_atTop (1:ℕ)] with H hh hs hc hH
  intro I hi hp
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hI : I ≠ ⊥ := (CMGold.mem_idealBall.mp (mem_sdiff.mp hi).1).1
  have hgt : (H:ℝ)^τ < I.absNorm := by
    apply lt_of_lt_of_le _ ((le_ht_iff hn hH' hI _).mp (hh I hi).1)
    apply Real.rpow_lt_rpow_of_exponent_lt hH'
    unfold dust at *
    linarith
  have hcop : (primorial (cutoff H τ)).Coprime I.absNorm := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,hp.dvd_primorial_iff]
    exact not_le.mpr ((Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^τ)).mpr hgt)
  have hclean : clean (cutoff H τ) I := ⟨hcop,hp.squarefree⟩
  have hmem : I ∈ pool K H (cutoff H τ) (span n) :=
    mem_pool.mpr ⟨hI,Ideal.isPrime_of_irreducible_absNorm hp,
      window_span hn hH' ha hac hc hi,hcop⟩
  have he : supp H (cutoff H τ) (span n) I = {I} := by
    simpa only [modulus,prod_singleton] using supp_modulus (singleton_subset_iff.mpr hmem)
  have hsize := hs I hi hcop (clean_sq hclean)
  rw [he] at hsize
  obtain ⟨ho,hs'⟩ := singleton_eval hsize
  have hnop : ¬openPattern δ (pattern n H τ δ I) := by
    rw [pattern,he,←accessible_iff]
    exact ho
  refine ⟨hclean,?_⟩
  rw [outside,if_pos ⟨hclean,hnop⟩,roughWeight,if_pos hcop,he,hs']

theorem outside_sum (hn : 0 < n) (ha : 0 < a) (hac : a < c)
    (hτ : 0 < τ) (ht : τ ≤ dust) (hδ : 0 < δ) (hd : (factorLimit n τ:ℝ)*δ ≤ dust) :
    ∀ᶠ H : ℕ in atTop,
      ((primeWindow K n a c H).card:ℝ) - totalLoss K n H a c τ δ ≤
        ∑ I ∈ window K n a c H, outside n H τ δ I := by
  filter_upwards [prime_inside (K:=K) hn ha hac hτ ht hδ hd] with H hh
  rw [primeWindow,natCast_card_filter,totalLoss,sum_filter,←sum_sub_distrib]
  apply sum_le_sum
  intro I hi
  by_cases hp : I.absNorm.Prime
  · obtain ⟨he,ho⟩ := hh I hi hp
    rw [if_pos hp,if_pos he,ho]
    exact sub_le_self _ (loss_nonneg ..)
  rw [if_neg hp,zero_sub,outside]
  by_cases he : clean (cutoff H τ) I
  · rw [if_pos he]
    by_cases ho : openPattern δ (pattern n H τ δ I)
    · rw [if_neg (fun h => h.2 ho)]
      exact neg_nonpos.mpr (loss_nonneg ..)
    rw [if_pos ⟨he,ho⟩,rough_cost n H δ he.1,loss,if_neg ho]
    exact neg_le.mpr (le_max_right ..)
  rw [if_neg he,if_neg (fun h => he h.1),neg_zero]


end
end RadicalSieve
