import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Flags

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def extension (f : Fn) (d : G) := ∏ p ∈ d.primeFactors, f p

lemma ext_abs (f : Fn) (d : G) : ‖extension f d‖ = rprod (fun p => ‖f p‖) d := by
  rw [extension,norm_prod,rprod]
lemma ext_ratio (f g : Fn) (d : G) :
    ‖extension f d * extension g d‖ = rprod (ratio f g) d := by
  simp only [norm_mul,ext_abs,rprod,ratio,prod_mul_distrib]

lemma ext_one {f : Fn} (hf : B f) (d : G) : ‖extension f d‖ ≤ 1 := by
  rw [ext_abs,rprod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hf.2.1 _)

lemma coprime_of_prime {p x : G} (hp : IsPrimaryPrime p) (hx : x ≠ 0)
    (h : ¬ p ∣ x) : IsCoprime p x := by
  rw [← disjoint_primeFactors hp.ne_zero hx, Zsqrtd.primeFactors,gPrimeFactors_prime hp,
    disjoint_singleton_left]
  exact fun hh => h (dvd_of_mem_primeFactors hh)

lemma mult_set {f : Fn} (hf : B f) {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p)
    {x : G} (hx : ∀ p ∈ P, ¬p ∣ x) :
    f (prodG P*x) = (∏ p ∈ P, f p) * f x := by
  by_cases h0 : x = 0
  · simp [h0,hf.1]
  induction P using Finset.induction_on with
  | empty => simp [prodG]
  | @insert p P h ih =>
    have hs (q : G) (hq : q ∈ P) := hp q (mem_insert_of_mem hq)
    have hpp := hp p (mem_insert_self _ _)
    have hcop : IsCoprime p (prodG P*x) := by
      refine coprime_of_prime hpp (mul_ne_zero (prodG_nz hs) h0) ?_
      intro hd
      rcases hpp.2.dvd_or_dvd hd with hd | hd
      · obtain ⟨q,hq,hdq⟩ := hpp.dvd_finset_prod_iff.mp hd
        exact h (((prime_dvd_prime_iff_eq hpp (hs q hq)).mp hdq).symm ▸ hq)
      · exact hx p (mem_insert_self _ _) hd
    rw [show prodG (insert p P) = p * prodG P from prod_insert h,mul_assoc,
      hf.2.2 p _ hpp.ne_zero (mul_ne_zero (prodG_nz hs) h0) hcop,
      ih hs (fun _ hm => hx _ (mem_insert_of_mem hm)),prod_insert h,mul_assoc]

lemma mult_ext {f : Fn} (hf : B f) {d : G} (hd : Canonical d) {x : G}
    (hx : ∀ p ∈ d.primeFactors, ¬p ∣ x) :
    f (d*x) = extension f d * f x := by
  have he := mult_set hf (fun _ h => prime_of_mem_primeFactors h) hx
  rwa [show prodG d.primeFactors = d from hd] at he

lemma mult_bound {f : Fn} (hf : B f) {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p)
    {n : G} (hd : ∀ p ∈ P, p ∣ n) (hs : ∀ p ∈ P, ¬p^2 ∣ n) :
    ‖f n‖ ≤ ∏ p ∈ P, ‖f p‖ := by
  obtain ⟨x,rfl⟩ := (prodG_dvd hp n).mpr hd
  have hv : ∀ p ∈ P, ¬p ∣ x := by
    intro p h hpx
    apply hs p h
    rw [sq]
    exact mul_dvd_mul ((prodG_dvd hp (prodG P)).mp (dvd_refl _) p h) hpx
  rw [mult_set hf hp hv,norm_mul,norm_prod]
  exact mul_le_of_le_one_right (by positivity) (hf.2.1 x)

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def shield (f : Fn) {P : Finset G} (a : Flags P) :=
  ∏ p : P, if a p then ‖f p.val‖ else (1:ℝ)

lemma shield_nn (f : Fn) {P : Finset G} (a : Flags P) : 0 ≤ shield f a :=
  prod_nonneg fun _ _ => by split <;> positivity

lemma shield_one {f : Fn} (hf : B f) {P : Finset G} (a : Flags P) : shield f a ≤ 1 :=
  prod_le_one₀ (fun _ _ => by split <;> positivity)
    (fun _ _ => by split; exact hf.2.1 _; exact le_rfl)

lemma shield_cost {f : Fn} (P : Finset G) (hp : ∀ p ∈ P, IsPrimaryPrime p) :
    (original P hp).average (shield f) ≤ exp (-cost (fun p => ‖f p‖) P) := by
  let v (p : P) := paddingOriginalPrimeLaw (gnorm p.val) (hp _ p.property).two_le
  let F (p : P) (a : Bool) := if a then ‖f p.val‖ else (1:ℝ)
  change (FiniteLaw.independent v).average (fun a => ∏ p, F p (a p)) ≤ _
  rw [FiniteLaw.independent_average_product v F,cost,← sum_coe_sort,← sum_neg_distrib,Real.exp_sum]
  apply prod_le_prod₀
  · intro p _
    exact (v p).average_nonneg (fun b => by unfold F; split <;> positivity)
  intro p _
  apply le_trans _ (Real.add_one_le_exp _)
  simp only [v,paddingOriginalPrimeLaw,FiniteLaw.average,booleanLaw,F,Fintype.sum_bool,
    Bool.false_eq_true,ite_false,ite_true,N_nat]
  exact le_of_eq (by ring)

lemma avoid_square {f : Fn} (hf : B f) (P : Finset G)
    (hp : ∀ p ∈ P, IsPrimaryPrime p) (n : G) :
    ‖f n‖ ≤ shield f (flags P n) + ∑ p ∈ P, if p^2 ∣ n then (1:ℝ) else 0 := by
  have hn := shield_nn f (flags P n)
  by_cases he : ∃ p ∈ P, p^2 ∣ n
  · obtain ⟨p,hp',hd⟩ := he
    apply (hf.2.1 n).trans
    apply le_add_of_nonneg_of_le hn
    apply le_trans _ (single_le_sum (f:=fun p => if p^2 ∣ n then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hp')
    rw [ite_eq_left hd]
  push Not at he
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => by split <;> norm_num)
  rw [shield,← prod_filter]
  have heq : ∏ p ∈ occupied (flags P n), ‖f p‖ =
      ∏ p : P with flags P n p, ‖f p.val‖ := by
    rw [occupied,prod_image Subtype.val_injective.injOn]
  rw [← heq,occupied_flags]
  exact mult_bound hf (fun _ h => hp _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2) (fun _ h => he _ (mem_filter.mp h).1)

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

lemma disk_multiples {X : ℝ} {d : G} (hd : d ≠ 0) (hx : N d ≤ X) :
    (∑ n ∈ disk X, if d ∣ n then (1:ℝ) else 0) ≤ 47 * X / N d := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_div_assoc]
  simpa only [coset,sub_zero] using coset_le ((N_nn d).trans hx) hd 0
    ((one_le_div (N_pos hd)).mpr hx) le_rfl

lemma square_error {L X : ℝ} (hl : 1000 ≤ L) (hx : exp (L^200000/2) ≤ X)
    {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p)
    (hu : ∀ p ∈ P, N p ≤ exp L) (hlo : ∀ p ∈ P, L^2 ≤ N p)
    (hm : primeHarmonicMass P ≤ L) :
    (∑ n ∈ disk X, ∑ p ∈ P, if p^2 ∣ n then (1:ℝ) else 0) ≤ 47 * X / L := by
  have hx0 := (exp_pos _).le.trans hx
  have h0 : 0 < L := by linarith
  rw [sum_comm]
  have he (p) (h : p ∈ P) :
      (∑ n ∈ disk X, if p^2 ∣ n then (1:ℝ) else 0) ≤ 47*X/L^2 * (N p)⁻¹ := by
    have hr : N (p^2) ≤ X := by
      rw [N_pow]
      apply (pow_le_pow_left₀ (N_nn p) (hu p h) 2).trans
      apply le_trans _ ((large_room hl).trans hx)
      rw [sq,← exp_add]
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith) (sq_nonneg L)]
    have hz := (hp p h).ne_zero
    apply (disk_multiples (pow_ne_zero _ hz) hr).trans
    rw [N_pow,sq,← div_eq_mul_inv,div_div]
    have hv := N_pos hz
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (hlo p h) hv.le)
  apply (sum_le_sum he).trans
  rw [← mul_sum,← harmonic_eq]
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 47*X/L^2)).trans
  exact le_of_eq (by field_simp)

def largePool (L : ℝ) := band (padLow L) L
lemma in_pool {L : ℝ} (hl : 1 ≤ L) : largePool L ⊆ band 1 L :=
  band_mono (Real.one_le_rpow hl (by norm_num)) le_rfl
lemma large_upper {L : ℝ} {p : G} (hp : p ∈ largePool L) : N p ≤ exp L :=
  (mem_to (exp_pos _).le |>.mp (mem_filter.mp hp).1).2
lemma large_prime {L : ℝ} (p) (hp : p ∈ largePool L) : IsPrimaryPrime p :=
  (mem_band.mp hp).1
lemma large_lower {L : ℝ} (hl : 0 < L) (ht : 2 * log L ≤ padLow L) (p)
    (hp : p ∈ largePool L) : L^2 ≤ N p := by
  have h := exp_le_exp.mpr (ht.trans (mem_band.mp hp).2.1.le)
  rwa [exp_log (N_pos (large_prime p hp).ne_zero),two_mul,exp_add,exp_log hl,← sq] at h

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

lemma large_card {L : ℝ} (hl : 1000 ≤ L) : ((largePool L).card : ℝ) ≤ exp L := by
  have he : exp L ≥ 10000 := by
    have h : 100 ≤ exp (L/2) := by linarith [hl,Real.add_one_le_exp (L/2)]
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) h 2
    rw [sq (exp _),← exp_add,add_halves] at h'
    norm_num at h'
    exact h'
  have hs : largePool L ⊆ gPrimaryPrimes ⌊exp L⌋₊ :=
    fun _ h => (mem_filter.mp h).1
  have hb : gPrimeBall ⌊exp L⌋₊ ⊆ disk (exp L) := by
    rw [disk_eq (exp_pos _).le]
    exact filter_subset ..
  have hc := card_le_card hb
  rw [card_gPrimeBall] at hc
  have hc' : 4 * ((gPrimaryPrimes ⌊exp L⌋₊).card : ℝ) ≤ (disk (exp L)).card := by exact_mod_cast hc
  have hd := (abs_le.mp (disk_count (exp_pos L).le)).2
  have hr : √(exp L) ≤ exp L / 100 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right he (exp_pos L).le]⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans
    (by linarith [mul_le_mul_of_nonneg_right pi_lt_d2.le (exp_pos L).le])

def decay (L : ℝ) := L ^ (-b)
def bigLoss (L : ℝ) (f : Fn) := cost (fun p => ‖f p‖) (largePool L)

lemma decay_inv {L : ℝ} (hL : 1 ≤ L) : L⁻¹ ≤ decay L := by
  rw [decay,Real.rpow_neg (by linarith : 0 ≤ L)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith : 0 < L) b)
    (Real.rpow_le_self_of_one_le hL b_le)

theorem eventually_attenuated :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℝ, exp (L^200000/2) ≤ X → ∀ f : Fn, B f →
      b * log L ≤ bigLoss L f → (∑ n ∈ disk X, ‖f n‖) ≤ 141 * X * decay L := by
  filter_upwards [eventually_flags,harmonic_full,eventually_ge_atTop (1000:ℝ),
    log_tiny (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 1/100000),
    ShiftGraph.eventually_log_thousand] with L hr hm hl ht hlog
  intro X hx f hf hd
  have hL : 1 < L := by linarith
  have h0 : 0 < L := by linarith
  have hx0 := (exp_pos _).le.trans hx
  have hne : (largePool L).Nonempty := by
    by_contra hh
    rw [bigLoss,cost,not_nonempty_iff_eq_empty.mp hh,sum_empty] at hd
    exact not_lt.mpr hd (mul_pos b_pos (log_pos hL))
  have hp := @large_prime L
  have hmass := (ShiftGraph.mass_le (in_pool hL.le)).trans hm
  have hmass' : primeHarmonicMass (largePool L) ≤ L := by linarith [log_pos hL]
  have hs := hr _ hp hne (large_card hl) (fun _ hp => large_upper hp) hmass X hx
    (shield f) (shield_nn f) (fun a => (shield_one hf a).trans (one_le_exp (by positivity)))
  have he : exp (-cost (fun p => ‖f p‖) (largePool L)) ≤ decay L := by
    rw [decay,Real.rpow_def_of_pos h0]
    exact exp_le_exp.mpr (by unfold bigLoss at hd; linarith)
  have he' : exp (-L) ≤ decay L := by
    apply le_trans _ (decay_inv hL.le)
    rw [exp_neg]
    exact inv_anti₀ h0 (by linarith [Real.add_one_le_exp L])
  have h1 := hs.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((shield_cost _ hp).trans he) he') (by positivity))
  have h2 := square_error hl hx hp (fun _ h => large_upper h) (large_lower h0 ht) hmass'
  refine (sum_le_sum (fun n _ => avoid_square hf (largePool L) hp n)).trans ?_
  rw [sum_add_distrib]
  have h3 : 47*X/L ≤ 47*X*decay L := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (decay_inv hL.le) (by positivity)
  exact (add_le_add h1 (h2.trans h3)).trans_eq (by ring)
