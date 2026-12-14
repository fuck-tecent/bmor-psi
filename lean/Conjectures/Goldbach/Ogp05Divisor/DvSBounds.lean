import Conjectures.Goldbach.Ogp05Divisor.DvPBasic
import Conjectures.Goldbach.Ogp05Divisor.AdCrt
import Conjectures.Goldbach.Anon05Conditional.AcDensity
import Conjectures.Goldbach.Anon05Conditional.AcShell

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05.StrictBounds

def block (X : ℝ) : Finset G := coset X (gOnePlusI^3) (gOnePlusI^2-1)
def avoid (X : ℝ) := (block X).filter (fun z => ¬ Squarefree z)
def keep (X : ℝ) := (block X).filter Squarefree

lemma block_val {X : ℝ} {z : G} (hz : z ∈ block X) :
    z ≠ 0 ∧ z+1 ≠ 0 ∧ gOnePlusI ∣ z+1 ∧ gVal (z+1) gOnePlusI = 2 := by
  have hp := isPrimaryPrime_gOnePlusI.2
  have he : gOnePlusI^3 ∣ z+1-gOnePlusI^2 := by
    rw [show z+1-gOnePlusI^2 = z-(gOnePlusI^2-1) by ring]
    exact (mem_coset.mp hz).2
  have h2 : gOnePlusI^2 ∣ z+1 :=
    (dvd_sub_left (dvd_refl (gOnePlusI^2))).mp ((pow_dvd_pow _ (by decide : 2≤3)).trans he)
  have hd : gOnePlusI ∣ z+1 := (dvd_pow_self _ (by decide : 2≠0)).trans h2
  have h3 : ¬ gOnePlusI^3 ∣ z+1 := by
    intro hd'
    have hdiv := dvd_sub hd' he
    rw [sub_sub_cancel] at hdiv
    have hn := gnorm_dvd_of_dvd hdiv
    rw [gnorm_pow,gnorm_pow,gnorm_gOnePlusI] at hn
    norm_num at hn
  have hnz : z+1 ≠ 0 := by intro e; exact h3 (by rw [e]; exact dvd_zero _)
  have hz' : z ≠ 0 := by
    intro e
    rw [e,zero_add] at hd
    exact hp.not_isUnit (isUnit_iff_dvd_one.mpr hd)
  rw [pow_dvd_iff_le_gVal hnz hp] at h2 h3
  exact ⟨hz',hnz,hd,by omega⟩

lemma block_mod : gOnePlusI^3 ≠ 0 :=
  pow_ne_zero _ isPrimaryPrime_gOnePlusI.2.ne_zero

lemma block_norm : N (gOnePlusI^3) = 8 := by
  rw [N_pow,N_nat,gnorm_gOnePlusI]
  norm_num

lemma block_error {X : ℝ} (hX : 0 ≤ X) :
    π*X/8 - 10*√X - 33 ≤ ((block X).card : ℝ) := by
  have hh := (abs_le.mp (coset_count hX block_mod (gOnePlusI^2-1))).1
  rw [block_norm] at hh
  unfold block
  linarith only [hh,sqrt_le_sqrt (by linarith : X/8 ≤ X)]

def subblock (X : ℝ) (p : G) := (block X).filter (fun z => p^2 ∣ z)

lemma subblock_fee {X : ℝ} (hX : 0≤X) {p : G} (hp : p ≠ 0) :
    ((subblock X p).card:ℝ) ≤ (π*X/8)*(1/(N p)^2) + 43*√X*(1/N p) := by
  have hN := N_pos hp
  rcases (subblock X p).eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hb,hd⟩ := mem_filter.mp hz
  obtain ⟨hz0,_,hdp,_⟩ := block_val hb
  have hcop : IsCoprime gOnePlusI (p^2) := by
    obtain ⟨u,hu⟩ := hdp
    obtain ⟨v,hv⟩ := hd
    exact ⟨u,-v, by linear_combination hv - hu⟩
  have hnorm : (N p)^2 ≤ X := by
    rw [←N_pow]
    exact (N_dvd hz0 hd).trans (mem_coset.mp hb).1
  have hbound : 1 ≤ √X / N p := by
    rw [one_le_div hN]
    exact Real.le_sqrt_of_sq_le hnorm
  have hc : IsCoprime (gOnePlusI^3) (p^2) := hcop.pow_left
  obtain ⟨c,he⟩ := Dv05Aux.Sieve.common hc X (gOnePlusI^2-1) 0
  simp only [sub_zero] at he
  have hco := (abs_le.mp (coset_count hX (mul_ne_zero block_mod (pow_ne_zero 2 hp)) c)).2
  rw [N_mul,block_norm,N_pow] at hco
  have hr : √(X/(8*(N p)^2)) ≤ √X / N p := by
    apply le_trans (b:=√(X/(N p)^2))
    · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hX (by positivity) (by nlinarith))
    rw [Real.sqrt_div hX,Real.sqrt_sq hN.le]
  rw [subblock,block,he]
  rw [show π*X/8*(1/(N p)^2) = π*X/(8*(N p)^2) by ring,
    show 43*√X*(1/N p) = 43*(√X/N p) by ring]
  linarith only [hco,hbound,hr]

-- The covering step below follows Ac05.union_bad in AcUnion.
lemma avoid_fee {X : ℝ} (hX : 1≤X)
    (hmass : (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) ≤ 2 * log (log X)) :
    ((avoid X).card:ℝ) ≤ (π*X/8)*(48/100) + 43*√X*(2*log (log X)) := by
  have hx := zero_le_one.trans hX
  have sub : avoid X ⊆ (gPrimaryPrimes ⌊X⌋₊).biUnion (subblock X) := by
    intro z hz
    obtain ⟨hb,hsq⟩ := mem_filter.mp hz
    have hz₀ := (block_val hb).1
    rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hz₀] at hsq
    push Not at hsq
    obtain ⟨r,hr,hdiv⟩ := hsq
    let p := primary r
    have hp : IsPrimaryPrime p :=
      isPrimaryPrime_primary (UniqueFactorizationMonoid.irreducible_iff_prime.mp hr)
    have hpr : p ∣ r := (primary_associated r).dvd
    have hd : p^2 ∣ z := by rw [sq]; exact (mul_dvd_mul hpr hpr).trans hdiv
    have hpd : p ∣ z := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    have hN := (N_dvd hz₀ hpd).trans (mem_coset.mp hb).1
    rw [N_nat] at hN
    exact mem_biUnion.mpr ⟨p,mem_gPrimaryPrimes.mpr ⟨hp,Nat.le_floor hN⟩,mem_filter.mpr ⟨hb,hd⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum fun p hp => subblock_fee hx (mem_gPrimaryPrimes.mp hp).1.2.ne_zero).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (Ac05.shell _) (by positivity))
    (mul_le_mul_of_nonneg_left hmass (by positivity))

lemma keep_lower :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)/100 ≤ ((keep X).card : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually As05.p_mass,
    As05.log_bound 2, tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 10000)),
    eventually_ge_atTop (1:ℕ)] with X hm hs hl hx
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hx0 := zero_le_one.trans hx'
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  have hu : ((block X).card:ℝ) ≤ ((keep X).card:ℝ) + (avoid X).card := by
    suffices block X ⊆ keep X ∪ avoid X by
      exact_mod_cast (card_le_card this).trans (card_union_le _ _)
    intro z hz
    by_cases hz' : Squarefree z
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hz'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,hz'⟩)
  have hll := Real.log_le_sub_one_of_pos (by linarith : 0 < log (X:ℝ))
  have h1 := Real.one_le_sqrt.mpr hx'
  have he : (86*log (log X) + 43) * √(X:ℝ) ≤ X / 20 := by
    have hg : 86*log (log X) + 43 ≤ √(X:ℝ)/20 := by nlinarith
    refine (mul_le_mul_of_nonneg_right hg (sqrt_nonneg _)).trans_eq ?_
    rw [div_mul_eq_mul_div,mul_self_sqrt hx0]
  linarith only [hx0,hu,h1,he,block_error hx0,avoid_fee hx' hm,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le hx0]

lemma square_odd {z : G} (hz : Squarefree z) : oddPart z = 1 := by
  apply prod_eq_one
  intro p hp
  obtain ⟨hz0,hpr,hd⟩ := mem_gPrimeFactors.mp hp
  have h1 := (gVal_pos_iff hz0 hpr.2).mpr hd
  have h2 : ¬ 2 ≤ gVal z p := by
    rw [←pow_dvd_iff_le_gVal hz0 hpr.2]
    intro hp2
    rw [sq] at hp2
    exact hpr.2.not_isUnit (hz p hp2)
  rw [show gVal z p = 1 by omega, o_one]

lemma keep_zero {X : ℝ} {z : G} (hz : z ∈ keep X) : good z = 0 := by
  obtain ⟨hb,hsq⟩ := mem_filter.mp hz
  obtain ⟨_,hz',hd,hv⟩ := block_val hb
  have hm := mem_gPrimeFactors.mpr ⟨hz', isPrimaryPrime_gOnePlusI,hd⟩
  have h3 : 3 ∣ oddPart (z+1) := by
    have he := dvd_prod_of_mem (fun p => o (gVal (z+1) p)) hm
    rw [hv,o_two] at he
    exact he
  rw [good,square_odd hsq,ite_eq_right]
  intro he
  rw [←he] at h3
  norm_num at h3

lemma sum_bounds (X : ℕ) :
    ((Ac05.T X).card : ℝ) ≤ (∑ w ∈ As05.S X, good (As05.Z w)) ∧
    ((keep X).card : ℝ) ≤ ((As05.S X).card : ℝ) - ∑ w ∈ As05.S X, good (As05.Z w) := by
  constructor
  · have he : ((Ac05.T X).card : ℝ) = ∑ w ∈ Ac05.T X, good (As05.Z w) := by
      rw [← mul_one ((Ac05.T X).card:ℝ),←nsmul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro w hw
      obtain ⟨_,hs,hs'⟩ := mem_filter.mp hw
      rw [good,square_odd hs,square_odd hs',ite_eq_left rfl]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by unfold good; split <;> norm_num)
  let s := (As05.S X).filter (fun w => good (As05.Z w) = 0)
  have hi : keep X ⊆ s.image As05.Z := by
    intro z hz
    have hb := (mem_filter.mp hz).1
    obtain ⟨h0,h1,_⟩ := block_val hb
    have hs : (z.re,z.im) ∈ As05.S X := by
      exact As05.in_S.mpr ⟨mem_disk.mpr (mem_coset.mp hb).1,h0,h1⟩
    exact mem_image.mpr ⟨(z.re,z.im),mem_filter.mpr ⟨hs,keep_zero hz⟩,rfl⟩
  apply (Nat.cast_le.mpr ((card_le_card hi).trans card_image_le)).trans
  have hsum : ((s.card):ℝ) = ∑ w ∈ s, (1 - good (As05.Z w)) := by
    simp [s, sum_congr rfl (show ∀ w ∈ s, 1-good (As05.Z w) = 1 by
      intro w hw; rw [(mem_filter.mp hw).2,sub_zero])]
  rw [hsum]
  have hb := sum_le_sum_of_subset_of_nonneg (f:=fun w => 1-good (As05.Z w))
    (show s ⊆ As05.S X from filter_subset _ _)
    (fun _ _ _ => by unfold good; split <;> norm_num)
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] using hb

end Dv05.StrictBounds
namespace Dv05

theorem bounds : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ε ≤ density X ∧ density X ≤ 1 - ε := by
  refine ⟨1/4700, by norm_num, ?_⟩
  filter_upwards [Ac05.density Ac05.shell,StrictBounds.keep_lower,
    eventually_ge_atTop (10000:ℕ)] with X ht hk hx
  have hsu : ((As05.S X).card:ℝ) ≤ 47*X := by
    have hs : (As05.S X).image As05.Z ⊆ disk X := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (As05.in_S.mp hw).1
    have hu := card_le_card hs
    rw [card_image_of_injective _ As05.Z_inj] at hu
    exact (Nat.cast_le.mpr hu).trans (disk_le (by exact_mod_cast (show 1≤X by omega)))
  have hpos : 0 < ((As05.S X).card:ℝ) := by
    have hl := As05.S_lower hx
    have hx' : (10000:ℝ) ≤ X := by exact_mod_cast hx
    linarith
  obtain ⟨hl,hu⟩ := StrictBounds.sum_bounds X
  rw [density,le_div_iff₀ hpos,div_le_iff₀ hpos]
  constructor <;> linarith

end Dv05
