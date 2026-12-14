import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Progression
import Conjectures.Goldbach.Ogp05DiskAll.Deletion

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

open Waves

def freqAmp (a : Amplitude) (β : G) (θ : ℂ) : Amplitude :=
  fun d q => a d q * e θ (-(β*q*d))

lemma freq_amp {a : Amplitude} (ha : PhaseBound a) (β : G) (θ : ℂ) :
    PhaseBound (freqAmp a β θ) := by
  intro d q
  rw [freqAmp,norm_mul,e_norm,mul_one]
  exact ha d q

def masked (h m β : G) (a : Amplitude) (f g : Fn) (d q n : G) : ℂ :=
  if m ∣ n - β*q*d then summand h a f g d q n else 0

lemma mask_complete {m : G} (hm : m ≠ 0) [Fintype (GMod m)]
    (h β : G) (a : Amplitude) (f g : Fn) (d q n : G) :
    (N m : ℂ) * masked h m β a f g d q n =
      ∑ u : GMod m, summand h (freqAmp a β (freq u)) (modulate f (freq u)) g d q n := by
  rw [masked,res_sum hm]
  apply sum_congr rfl
  intro u _
  rw [summand,summand]
  split_ifs
  · rw [freqAmp,modulate,sub_eq_add_neg,e_add]
    ring
  simp

def gather (F : ℤ → c.Label → G → ℂ) :=
  ∑ j ∈ c.bins, ∑ d : c.Label, ∑ q ∈ c.Q, if c.binOf (c.tuple d) q = j then F j d q else 0

def basic (h m β : G) (a : Amplitude) (f g : Fn) (T : ℝ) (d q : G) :=
  (∑ n ∈ disk T, masked h m β a f g d q n) / (T:ℂ)

def restricted (h m β : G) (a : Amplitude) (X : ℝ) (f g : Fn) :=
  c.gather fun j d q => basic h m β a f g (c.scale X j) (c.tuple d) q

lemma restricted_freq {m : G} (hm : m ≠ 0) [Fintype (GMod m)] (h β : G)
    (a : Amplitude) (X : ℝ) (f g : Fn) :
    (N m : ℂ) * c.restricted h m β a X f g =
      ∑ u : GMod m, ∑ j ∈ c.bins, c.expr h (freqAmp a β (freq u)) X (modulate f (freq u)) g j := by
  rw [restricted,gather,mul_sum,sum_comm (s:=univ)]
  apply sum_congr rfl
  intro j _
  simp only [expr,sum_div]
  rw [mul_sum,sum_comm (s:=univ)]
  apply sum_congr rfl
  intro d _
  rw [mul_sum,sum_comm (s:=univ)]
  apply sum_congr rfl
  intro q _
  by_cases hj : c.binOf (c.tuple d) q = j
  · simp only [hj,ite_true,basic,← mul_div_assoc,mul_sum,mask_complete hm]
    rw [sum_comm, sum_div]
  simp [hj]

theorem restricted_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (c : Columns L) (h m β : G),
      SmallShift L h → m ≠ 0 → ∀ a : Amplitude, PhaseBound a → ∀ X : ℝ,
      exp (L^200000/2) ≤ X → ∀ f g : Fn, B f → B g →
      ‖c.restricted h m β a X f g‖ ≤ C * (c.S*c.V) * c.eps := by
  obtain ⟨C,hC,hb⟩ := compressed_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with L ht
  intro c h m β hh hm a ha X hx f g hf hg
  letI := fintypeGMod hm
  apply scale_bound hm _ (c.restricted_freq hm h β a X f g)
  intro u
  apply (norm_sum_le _ _).trans
  exact ht c h hh _ (freq_amp ha β (freq u)) X hx _ g
    (fun n => by rw [mod_norm]; exact hf.2.1 n) hg.2.1

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

abbrev Choices := Finset (Fin c.J)
def portion (I : c.Choices) (d : c.Label) := ∏ i ∈ I, (d i).val
abbrev rest (I : c.Choices) := c.portion Iᶜ
def tagsOf (I : c.Choices) (d : c.Label) := I.image fun i => (d i).val

lemma portion_prod (I : c.Choices) (d : c.Label) :
    c.portion I d = prodG (c.tagsOf I d) := by
  rw [prodG,tagsOf,prod_image (c.val_inj d).injOn]; rfl

lemma tags_sub (I : c.Choices) (d : c.Label) :
    c.tagsOf I d ⊆ c.pool := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact c.sub i (d i).property
lemma portion_can (I : c.Choices) (d : c.Label) :
    Canonical (c.portion I d) := by
  rw [c.portion_prod]
  exact canonical_prod fun _ h => c.pool_prime (c.tags_sub I d h)
lemma portion_ne (I : c.Choices) (d : c.Label) : c.portion I d ≠ 0 :=
  (c.portion_can I d).ne_zero
lemma portion_factors (I : c.Choices) (d : c.Label) :
    (c.portion I d).primeFactors = c.tagsOf I d := by
  rw [c.portion_prod]
  exact prodG_factors fun _ h => c.pool_prime (c.tags_sub I d h)
lemma portion_sub (I : c.Choices) (d : c.Label) :
    (c.portion I d).primeFactors ⊆ c.pool := by rw [c.portion_factors]; exact c.tags_sub I d

lemma portions (I : c.Choices) (d : c.Label) :
    c.rest I d * c.portion I d = c.tuple d := by
  rw [mul_comm]
  exact prod_mul_prod_compl _ (fun i => (d i).val)

lemma portion_dvd (I : c.Choices) (d : c.Label) : c.portion I d ∣ c.tuple d := by
  rw [← c.portions I d]; exact dvd_mul_left _ _

lemma portion_lower {I : c.Choices} (hi : I ≠ ∅) (d : c.Label) :
    exp (minLog L) ≤ N (c.portion I d) := by
  obtain ⟨i,h⟩ := nonempty_iff_ne_empty.mpr hi
  have hp := c.pool_sub (c.sub i (d i).property)
  have hu := exp_le_exp.mpr (mem_band.mp hp).2.1.le
  rw [exp_log (N_pos (mem_band.mp hp).1.ne_zero)] at hu
  exact hu.trans (N_dvd (c.portion_ne I d)
    (dvd_prod_of_mem (fun i => (d i).val) h))

lemma portion_top (hc : c.Regular) (I : c.Choices) (d : c.Label) :
    N (c.portion I d) ≤ exp (2*L) :=
  (N_dvd (c.tuple_full_ne d) (c.portion_dvd I d)).trans
    ((log_le_iff_le_exp (N_pos (c.tuple_full_ne _))).mp (hc.dlim d))

lemma portion_rough (I : c.Choices) (d : c.Label) : PairSieve.rough L (c.portion I d) := by
  intro p hp hd
  have ht := mem_band.mp hp
  have hu := mem_band.mp (c.pool_sub (c.portion_sub I d
    (mem_primeFactors.mpr ⟨ht.1,hd,c.portion_ne _ _⟩)))
  exact (not_lt.mpr (ht.2.2.trans (PairSieve.Z_lt (by linarith [c.hL])).le)) hu.2.1

lemma portion_dvd_iff (I : c.Choices) (d : c.Label) (n : G) :
    c.portion I d ∣ n ↔ ∀ i ∈ I, (d i).val ∣ n := by
  rw [c.portion_prod,prodG_dvd (fun _ h => c.pool_prime (c.tags_sub I d h))]
  simp only [tagsOf,forall_mem_image]

lemma tuple_center (d : c.Label) (n : G) :
    ShiftGraph.center (c.tuple d) n =
      ∑ I : c.Choices, if c.rest I d ∣ n then (-1:ℝ)^I.card / N (c.portion I d) else 0 := by
  rw [ShiftGraph.center,centeredTuple,c.tuple_factors,prod_image (c.val_inj d).injOn,
    prod_sub, powerset_univ]
  apply sum_congr rfl
  intro I _
  rw [prod_boole,rest,c.portion_dvd_iff,portion,N_prod]
  simp only [N_nat,prod_inv_distrib,compl_eq_univ_sdiff]
  split_ifs <;> simp [div_eq_mul_inv]

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

def values (I : c.Choices) := univ.image (c.portion I)

lemma values_mass (I : c.Choices) :
    ∑ t ∈ c.values I, (N t)⁻¹ ≤ c.V := by
  let decode (w : (i : I) → c.P i.val) := ∏ i : I, (w i).val
  have he : (∑ t ∈ c.values I, (N t)⁻¹) ≤ ∑ w, (N (decode w))⁻¹ := by
    apply finite_decoding_weight_bound _ decode _ _ (fun _ => inv_nonneg.mpr (N_nn _))
    intro t ht
    obtain ⟨d,_,rfl⟩ := mem_image.mp ht
    have h : decode (fun i : I => d i.val) = c.portion I d :=
      prod_coe_sort I (fun i => (d i).val)
    exact ⟨_,h,by rw [h]⟩
  apply he.trans
  have hb : (∑ w, (N (decode w))⁻¹) = ∏ i ∈ I, primeHarmonicMass (c.P i) := by
    simp only [decode,N_prod,← prod_inv_distrib]
    rw [← Fintype.prod_sum (fun (i : I) (p : c.P i.val) => (N p.val)⁻¹),
      ← prod_coe_sort I (fun i => primeHarmonicMass (c.P i))]
    apply prod_congr rfl
    intro i _
    rw [harmonic_eq]
    exact sum_coe_sort (c.P i.val) (fun p => (N p)⁻¹)
  rw [hb,V,← prod_mul_prod_compl I]
  have hm (i : Fin c.J) := W_one.trans (c.mass i)
  exact le_mul_of_one_le_right (prod_nonneg fun i _ => zero_le_one.trans (hm i))
    (one_le_prod₀ fun i _ => hm i)

lemma portion_coprime (I : c.Choices) (d : c.Label) :
    IsCoprime (c.rest I d) (c.portion I d) := by
  rw [← disjoint_primeFactors (c.portion_ne _ _) (c.portion_ne _ _),
    c.portion_factors,c.portion_factors]
  apply disjoint_left.mpr
  intro p hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,he⟩ := mem_image.mp hy
  exact mem_compl.mp hi (c.val_inj d he ▸ hk)

lemma portion_pad (I : c.Choices) (d : c.Label) {q : G} (hq : q ∈ c.Q) :
    IsCoprime q (c.portion I d) :=
  (disjoint_primeFactors (c.Q_ne hq) (c.portion_ne _ _)).mp
    (c.dis.symm.mono (c.products_sub (c.Q_sub hq)) (c.portion_sub I d))

lemma together (I : c.Choices) (d : c.Label) {q : G} (hq : q ∈ c.Q) :
    IsCoprime (q*c.rest I d) (c.portion I d) :=
  (c.portion_pad I d hq).mul_left (c.portion_coprime I d)

lemma merged (I : c.Choices) (d : c.Label) {q : G} (hq : q ∈ c.Q) :
    Canonical (q*c.rest I d) :=
  canonical_mul (c.portion_pad Iᶜ d hq) (c.products_can (c.Q_sub hq)) (c.portion_can _ _)

lemma merged_sub (I : c.Choices) (d : c.Label) {q : G} (hq : q ∈ c.Q) :
    (q*c.rest I d).primeFactors ⊆ c.pool ∪ c.pads := by
  rw [primeFactors_mul (c.Q_ne hq) (c.portion_ne _ _)]
  exact union_subset ((c.products_sub (c.Q_sub hq)).trans subset_union_right)
    ((c.portion_sub Iᶜ d).trans subset_union_left)

lemma merged_size (I : c.Choices) (d : c.Label) {q : G} (hq : q ∈ c.Q) :
    ((q*c.rest I d).primeFactors.card : ℝ) ≤ 101*log L := by
  rw [primeFactors_mul (c.Q_ne hq) (c.portion_ne _ _),c.portion_factors,tagsOf]
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  have hp := card_image_le (s:=Iᶜ) (f:=fun i => (d i).val)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (hp.trans (card_le_univ _))
  rw [Fintype.card_fin] at hv
  have h1 := (Nat.cast_le.mpr (mem_filter.mp hq).2.1).trans
    (Nat.floor_le (show 0 ≤ 100*log L by have := log_nonneg c.large; positivity))
  push_cast
  linarith [c.logJ]
