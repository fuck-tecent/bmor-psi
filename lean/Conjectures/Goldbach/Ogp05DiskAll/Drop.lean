import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Flags

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

def liftedValue (d : c.Label) (i : Fin c.J) : c.pool :=
  ⟨(d i).val,c.sub i (d i).property⟩

lemma lifted_inj (d : c.Label) : Function.Injective (c.liftedValue d) :=
  fun _ _ h => c.val_inj d (congrArg Subtype.val h)

def tags (d : c.Label) := univ.image (c.liftedValue d)
def param (p : c.pool) := 1 / (gnorm p.val : ℝ)
lemma param0 (p : c.pool) : 0 ≤ c.param p := by unfold param; positivity
lemma param1 (p : c.pool) : c.param p ≤ 1 := by
  have ht : (1:ℝ) ≤ gnorm p.val := by exact_mod_cast (c.pool_prime p.property).one_lt.le
  exact (div_le_one (zero_lt_one.trans_le ht)).mpr ht

def env (d : c.Label) := positiveCenterWeight c.param (c.tags d)
abbrev tilt (d : c.Label) := 2^c.J * (N (c.tuple d))⁻¹

lemma tilt_nn (d : c.Label) : 0 ≤ c.tilt d :=
  mul_nonneg (by positivity) (inv_nonneg.mpr (N_nn _))

lemma env_prod (d : c.Label) (a : Flags c.pool) :
    c.env d a = ∏ i, ((if a (c.liftedValue d i) then 1 else 0) + c.param (c.liftedValue d i)) := by
  rw [env,positiveCenterWeight,prod_ite_mem_eq,tags,prod_image (c.lifted_inj d).injOn]

lemma env_nn (d : c.Label) (a : Flags c.pool) : 0 ≤ c.env d a := by
  rw [c.env_prod]
  apply prod_nonneg
  intro i _
  exact add_nonneg (by split <;> norm_num) (c.param0 _)

lemma env_top (d : c.Label) (a : Flags c.pool) : c.env d a ≤ 2^c.J := by
  rw [c.env_prod,show (2:ℝ)^c.J = ∏ _i : Fin c.J, (2:ℝ) by simp]
  apply prod_le_prod₀
  · exact fun _ _ => add_nonneg (by split <;> norm_num) (c.param0 _)
  intro i _
  have := c.param1 (c.liftedValue d i)
  split <;> linarith

lemma env_center (d : c.Label) (n : G) :
    |ShiftGraph.center (c.tuple d) n| ≤ c.env d (flags c.pool n) := by
  rw [ShiftGraph.center,c.tuple_factors,centeredTuple,prod_image (c.val_inj d).injOn,
    abs_prod,c.env_prod]
  apply prod_le_prod₀ (fun i _ => abs_nonneg _)
  intro i _
  simp only [flags,liftedValue,param,one_div,decide_eq_true_eq]
  exact (abs_sub _ _).trans_eq (by simp [apply_ite abs]; split_ifs <;> simp_all)

lemma env_norm (d : c.Label) :
    positiveCenterNormalizer c.param (c.tags d) = c.tilt d := by
  rw [positiveCenterNormalizer,prod_ite_mem_eq,tags,prod_image (c.lifted_inj d).injOn,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,tilt,tuple,N_prod]
  simp only [param,liftedValue,N_nat,one_div,prod_inv_distrib]

lemma env_mean (d : c.Label) : c.muP.average (c.env d) = c.tilt d :=
  (positive_center_tilt_total c.param (c.tags d) c.param0 c.param1).trans (c.env_norm d)

lemma env_tail (d : c.Label) :
    c.muP.average (fun a => c.env d a * if 6*W*c.J < booleanCount a then 1 else 0) ≤
      c.tilt d * exp (-2 * W * c.J) := by
  have htag : (c.tags d).card = c.J := by
    rw [tags,card_image_of_injective _ (c.lifted_inj d),card_univ,Fintype.card_fin]
  have hsum : ∑ p, c.param p ≤ 2 * W * (c.tags d).card := by
    have ht : primeHarmonicMass c.pool ≤ 2*W*c.J := by
      have hd : ((univ : Finset (Fin c.J)) : Set (Fin c.J)).PairwiseDisjoint c.P :=
        fun i _ j _ h => c.hdis i j (Ne.symm h)
      rw [harmonic_eq,pool,sum_biUnion hd]
      have hm := sum_le_sum (s:=univ) (fun i _ => (c.top i).trans
        (show (27/25:ℝ)*W ≤ 2*W by linarith [W_pos]))
      simp only [harmonic_eq,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hm
      exact hm.trans_eq (mul_comm _ _)
    simpa only [htag,param,one_div,primeHarmonicMass] using ht
  have hw : 10 ≤ W := by unfold W; linarith [Real.add_one_le_exp 1000]
  have hh := positive_center_weighted_degree_tail c.param (c.tags d) c.param0 c.param1 W hw hsum
  rw [htag,c.env_norm] at hh
  exact hh

lemma tilt_sum : ∑ d : c.Label, c.tilt d = 2 ^ c.J * c.V := by
  simp only [tilt,← mul_sum,c.tuple_mass]

end Columns

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

lemma bool_prod {P : Finset G} (a : Flags P) (x : ℝ) :
    (∏ p, if a p then x else 1) = x^(occupied a).card := by
  rw [← prod_filter,prod_const,occupied,card_image_of_injective _ Subtype.val_injective]

lemma pad_vertex (P : Finset G) (n : G) :
    paddingTiltWeight P (flags P n) = actualPaddingVertex P n ^ 2 := by
  rw [paddingTiltWeight,bool_prod,occupied_flags,actualPaddingVertex_sq]
  rfl

lemma pad_normal (P : Finset G) : paddingTiltNormalizer P = padMass P := by
  rw [padMass,← prod_coe_sort]
  simp only [paddingTiltNormalizer,N_nat]

lemma supported_iff {P : Finset G} (a b : Flags P) :
    PaddingSelectionSupported P a b ↔ occupied b ⊆ occupied a := by
  constructor
  · intro h p hp
    obtain ⟨hp,he⟩ := mem_occupied.mp hp
    exact mem_occupied.mpr ⟨hp,h ⟨p,hp⟩ he⟩
  · intro h p hp
    exact (occupied_coe a p).mp (h ((occupied_coe b p).mpr hp))

lemma padlog_eq {P : Finset G} (a : Flags P) :
    paddingLog P a = ∑ p ∈ occupied a, log (N p) := by
  rw [occupied,sum_image Subtype.val_injective.injOn,sum_filter]
  simp only [paddingLog,N_nat]

lemma probability_eq_average {α : Type} [Fintype α] (μ : FiniteLaw α)
    (E : α → Prop) [DecidablePred E] :
    μ.probability E = μ.average (fun x => if E x then 1 else 0) := by
  unfold FiniteLaw.probability
  apply congrArg
  funext x
  by_cases h : E x <;> simp [h]

namespace Columns
variable {L : ℝ} (c : Columns L)

abbrev Pad := Flags c.pads
abbrev tiltQ := paddingAvailableLaw c.pads (supply_two L c.pool)
abbrev w := paddingTiltWeight c.pads

lemma w_pos (a : c.Pad) : 0 < c.w a := paddingTiltWeight_pos _ _
lemma pad_tilt (F : c.Pad → ℝ) :
    c.muQ.average (fun a => c.w a * F a) = c.S * c.tiltQ.average F := by
  rw [S,← pad_normal]
  exact padding_tilt_average c.pads (supply_two L c.pool) F
lemma pad_total : c.muQ.average c.w = c.S := by
  rw [S,← pad_normal]
  exact padding_tilt_total c.pads (supply_two L c.pool)

lemma flag_factors {q : G} (hq : q ∈ c.products) :
    occupied (flags c.pads q) = q.primeFactors := by
  rw [occupied_flags]
  ext p
  refine ⟨fun h => ?_, fun h => mem_filter.mpr ⟨c.products_sub hq h,dvd_of_mem_primeFactors h⟩⟩
  exact mem_primeFactors.mpr ⟨c.pads_prime _ (mem_filter.mp h).1,(mem_filter.mp h).2,
    (c.products_can hq).ne_zero⟩

lemma flag_inj : Set.InjOn (flags c.pads) (c.Q : Set G) := by
  intro q hq r hr he
  have hs := c.Q_sub hq
  have ht := c.Q_sub hr
  have hh : q.primeFactors = r.primeFactors := by rw [← c.flag_factors hs,he,c.flag_factors ht]
  rw [← prod_primeFactors_of_squarefree (c.products_can hs),hh,prod_primeFactors_of_squarefree
    (c.products_can ht)]

lemma flag_log {q : G} (hq : q ∈ c.products) :
    paddingLog c.pads (flags c.pads q) = log (N q) := by
  rw [padlog_eq,c.flag_factors hq,logN_prod (c.products_can hq)]

lemma pad_divides {q : G} (hq : q ∈ c.products) (n : G) :
    q.primeFactors ⊆ occupied (flags c.pads n) ↔ q ∣ n := by
  rw [occupied_flags,squarefree_divisor_iff _ (c.products_can hq)]
  exact ⟨fun h _ hp => (mem_filter.mp (h hp)).2,
    fun h _ hp => mem_filter.mpr ⟨c.products_sub hq hp,h _ hp⟩⟩

lemma pad_tail (hc : c.Regular) :
    c.tiltQ.probability (fun a => 400*log L < booleanCount a) ≤ exp (-100*log L) := by
  let f (p : c.pads) := 5/((gnorm p.val:ℝ)+4)
  have h0 (p) : 0 ≤ f p := by unfold f; positivity
  have h1 (p) : f p ≤ 1 := by
    have ht : (2:ℝ) ≤ gnorm p.val := by exact_mod_cast (c.pads_prime p p.property).two_le
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hm : ∑ p, f p ≤ 10 * log L := by
    have hs := (ShiftGraph.mass_le (show c.pads ⊆ c.pool ∪ c.pads from subset_union_right)).trans hc.tot
    refine le_trans (b := 5 * primeHarmonicMass c.pads) ?_ (by linarith)
    unfold primeHarmonicMass
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [← div_eq_mul_inv]
    have hp : 0 < (gnorm p.val:ℝ) := by exact_mod_cast (c.pads_prime p p.property).pos
    exact div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
  apply (independent_boolean_tail f h0 h1 1 (10*log L) _ zero_le_one hm).trans
  apply exp_le_exp.mpr
  nlinarith [log_nonneg c.large,exp_one_lt_d9]

def raw (d : G) (j : ℤ) (a : c.Pad) : ℝ :=
  ∑ q ∈ c.Q, if c.binOf d q = j ∧ q.primeFactors ⊆ occupied a
    then actualPaddingCoefficient q else 0

def chance (d : G) (j : ℤ) (a : c.Pad) :=
  paddingBinMass c.pads a c.eps (log (N d)) j

lemma raw_nn (d : G) (j : ℤ) (a : c.Pad) : 0 ≤ c.raw d j a := by
  apply sum_nonneg
  intro q _
  split
  · exact actualPaddingCoefficient_nonneg q
  · exact le_rfl

lemma chance_bound (d : G) (j : ℤ) (a : c.Pad) :
    c.raw d j a ≤ c.chance d j a * c.w a := by
  apply (div_le_iff₀ (c.w_pos a)).mp
  unfold raw chance paddingBinMass
  rw [probability_eq_average]
  unfold FiniteLaw.average
  rw [sum_div]
  let F := fun b : c.Pad => (paddingDivisorLaw c.pads a).weight b *
    (if paddingBin c.eps (log (N d)) (paddingLog c.pads b) = j then (1:ℝ) else 0)
  refine le_trans (b:=∑ b ∈ c.Q.image (flags c.pads), F b) ?_ ?_
  · rw [sum_image c.flag_inj]
    apply sum_le_sum
    intro q hq
    dsimp only [F]
    have hs := c.Q_sub hq
    rw [paddingDivisorLaw_weight_eq,supported_iff,paddingDivisorCoefficient,bool_prod,
      c.flag_factors hs,c.flag_log hs]
    unfold binOf actualPaddingCoefficient w
    by_cases h : paddingBin c.eps (log (N d)) (log (N q)) = j <;>
      by_cases h' : q.primeFactors ⊆ occupied a <;> simp [h,h']
  · refine sum_le_sum_of_subset_of_nonneg (f:=F) (subset_univ _) ?_
    intro b _ _
    exact mul_nonneg ((paddingDivisorLaw c.pads a).nonneg b) (by split <;> norm_num)

end Columns

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

lemma probabilities_le {α : Type} [Fintype α] (μ : FiniteLaw α) (f : α → ℤ)
    (B : Finset ℤ) : ∑ j ∈ B, μ.probability (fun x => f x = j) ≤ 1 := by
  simp_rw [probability_eq_average]
  rw [← μ.average_finset_sum B (fun j x => if f x = j then 1 else 0)]
  apply le_trans _ (μ.average_const 1).le
  apply μ.average_mono
  intro a
  rw [sum_ite_eq]
  split <;> norm_num

namespace Columns
variable {L : ℝ} (c : Columns L)

def cap := paddingCap c.J
lemma cap_pos : 0 < c.cap := exp_pos _
lemma cap_le : c.cap ≤ exp (4*log L) := exp_le_exp.mpr (by gcongr; exact c.logJ)

def busy (d : G) (j : ℤ) (b : c.Pad) :=
  c.cap / L < c.raw d j b / c.w b ∨ 400*log L < booleanCount b

def overload (d : G) (j : ℤ) (b : c.Pad) :=
  if c.busy d j b then c.raw d j b else 0

def squares (d : G) (b : c.Pad) := ∑ j ∈ c.bins, (c.chance d j b)^2

lemma raw_sum (d : G) (b : c.Pad) : ∑ j ∈ c.bins, c.raw d j b ≤ c.w b := by
  refine (sum_le_sum (fun j _ => c.chance_bound d j b)).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (c.w_pos b).le
    (probabilities_le (paddingDivisorLaw c.pads b)
      (fun x => paddingBin c.eps (log (N d)) (paddingLog c.pads x)) c.bins)

lemma overload_sum (d : G) (b : c.Pad) :
    ∑ j ∈ c.bins, c.overload d j b ≤ c.w b *
      ((if 400*log L < booleanCount b then 1 else 0) + L/c.cap * c.squares d b) := by
  have hw := c.w_pos b
  have hc := c.cap_pos
  have hl := c.positive
  have hs : 0 ≤ c.squares d b := sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hb : 400*log L < booleanCount b
  · simp only [overload,busy,hb,or_true,ite_true]
    exact (c.raw_sum d b).trans (le_mul_of_one_le_right hw.le (le_add_of_nonneg_right
      (by positivity)))
  rw [ite_eq_right hb,zero_add,squares,mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  unfold overload
  split_ifs with hd
  · have h1 := (hd.resolve_right hb).le.trans ((div_le_iff₀ hw).mpr (c.chance_bound d j b))
    have h2 : 1 ≤ L / c.cap * c.chance d j b := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc,one_mul]
      exact (div_le_iff₀' hl).mp h1
    have hp := (div_pos hc hl).le.trans h1
    exact (c.chance_bound d j b).trans ((le_mul_of_one_le_right (mul_nonneg hp hw.le)
      h2).trans_eq (by ring))
  · positivity

def CollisionOK (C : ℝ) : Prop := ∀ d, c.tiltQ.average (c.squares d) ≤ C/L

theorem eventually_collide :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ c : Columns L, c.CollisionOK C := by
  obtain ⟨C,hC,h⟩ := collision_supply
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with L ht
  intro c d
  exact ht c.pool c.pool_reserve c.pool_mass _ (log (N d)) c.eps_pos c.eps_one c.bins

lemma overload_mean (hc : c.Regular) {C : ℝ} (hb : c.CollisionOK C) (d : G) :
    c.muQ.average (fun b => ∑ j ∈ c.bins, c.overload d j b) ≤
      c.S * (exp (-100 * log L) + C/c.cap) := by
  apply (c.muQ.average_mono (c.overload_sum d)).trans
  rw [c.pad_tilt,FiniteLaw.average_add,FiniteLaw.average_const_mul]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans c.S_one)
  apply add_le_add
  · have h := c.pad_tail hc
    rw [probability_eq_average] at h
    exact h
  · have := c.cap_pos
    have := c.positive
    exact (mul_le_mul_of_nonneg_left (hb d) (by positivity : 0 ≤ L/c.cap)).trans_eq
      (by field_simp)

end Columns

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

abbrev Major := Flags c.pool
def excess (a : c.Major) := 6*W*c.J < booleanCount a
def denied (d : c.Label) (j : ℤ) (a : c.Major) (b : c.Pad) :=
  c.excess a ∨ c.busy (c.tuple d) j b
def dropPart (d : c.Label) (j : ℤ) (a : c.Major) (b : c.Pad) :=
  if c.denied d j a b then c.env d a * c.raw (c.tuple d) j b else 0
def dropRow (j : ℤ) (a : c.Major) (b : c.Pad) := ∑ d : c.Label, c.dropPart d j a b

def model (j : ℤ) := c.muP.average fun a => c.muQ.average (c.dropRow j a)

lemma drop_nonneg (d : c.Label) (j : ℤ) (a : c.Major) (b : c.Pad) :
    0 ≤ c.dropPart d j a b := by
  unfold dropPart
  split
  · exact mul_nonneg (c.env_nn _ _) (c.raw_nn _ _ _)
  · exact le_rfl
lemma row_nonneg (j : ℤ) (a : c.Major) (b : c.Pad) : 0 ≤ c.dropRow j a b :=
  sum_nonneg fun d _ => c.drop_nonneg d j a b
lemma model_nn (j : ℤ) : 0 ≤ c.model j :=
  c.muP.average_nonneg fun a => c.muQ.average_nonneg (c.row_nonneg j a)

lemma raw_bound (hc : c.Regular) (h : G) (hh : SmallShift L h) {j : ℤ} (hj : j ∈ c.bins)
    (d : c.Label) (b : c.Pad) : c.raw (c.tuple d) j b ≤ exp (103*L) := by
  let u := c.graph hc hh hj
  have hQ : (c.Q.card:ℝ) ≤ exp (102*L) := by
    have he := u.card_padding c.hL
    rw [Fintype.card_coe] at he
    exact he
  refine le_trans (b := ∑ _q ∈ c.Q, exp L) ?_ ?_
  · apply sum_le_sum
    intro q hq
    split_ifs with hd
    · exact u.coeff_le c.hL hc.log_small ((c.pair_label (d:=d) hq).mpr hd.1)
    · exact (exp_pos _).le
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hQ (exp_pos _).le).trans_eq
    (by rw [← exp_add,show 102*L+L=103*L by ring])

lemma two_pow : (2:ℝ)^c.J ≤ exp c.J := by
  have he : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he c.J).trans_eq
    (by rw [← exp_nat_mul,mul_one])

lemma row_bound (hc : c.Regular) (h : G) (hh : SmallShift L h) {j : ℤ} (hj : j ∈ c.bins)
    (a : c.Major) (b : c.Pad) : c.dropRow j a b ≤ exp (110*L) := by
  have hD : (Fintype.card c.Label:ℝ) ≤ exp (3*L) := (c.graph hc hh hj).card_label c.hL
  refine le_trans (b := ∑ _d : c.Label, exp L * exp (103*L)) ?_ ?_
  · apply sum_le_sum
    intro d _
    unfold dropPart
    split
    · have ht := c.two_pow.trans (exp_le_exp.mpr (c.logJ.trans (log_le_self c.positive.le)))
      exact mul_le_mul ((c.env_top d a).trans ht) (c.raw_bound hc h hh hj d b)
        (c.raw_nn _ _ _) (exp_pos _).le
    · positivity
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ exp L * exp (103*L))).trans
    (by rw [← exp_add,← exp_add]; exact exp_le_exp.mpr (by linarith [c.hL]))

lemma drop_sum (d : c.Label) (a : c.Major) (b : c.Pad) :
    ∑ j ∈ c.bins, c.dropPart d j a b ≤
      (c.env d a * if 6*W*c.J < booleanCount a then 1 else 0) * c.w b +
      c.env d a * ∑ j ∈ c.bins, c.overload (c.tuple d) j b := by
  have h0 := c.env_nn d a
  by_cases h : 6*W*c.J < booleanCount a
  · have hn : 0 ≤ ∑ j ∈ c.bins, c.overload (c.tuple d) j b := by
      apply sum_nonneg
      intro j _
      unfold overload
      split
      · exact c.raw_nn _ _ _
      · exact le_rfl
    simp only [dropPart,denied,excess,h,true_or,ite_true,mul_one,← mul_sum]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (c.raw_sum _ b) h0) (mul_nonneg h0 hn)
  · rw [ite_eq_right h,mul_zero,zero_mul,zero_add,mul_sum]
    refine sum_le_sum (fun j _ => ?_)
    simp only [dropPart,denied,excess,h,false_or,overload,mul_ite,mul_zero,le_refl]

lemma drop_one (hc : c.Regular) {C : ℝ} (hb : c.CollisionOK C) (d : c.Label) :
    c.muP.average (fun a => c.muQ.average (fun b => ∑ j ∈ c.bins, c.dropPart d j a b)) ≤
      c.tilt d * (c.S * (exp (-2*W*c.J) + exp (-100*log L) + C/c.cap)) := by
  refine le_trans (c.muP.average_mono fun a => c.muQ.average_mono (c.drop_sum d a)) ?_
  simp only [FiniteLaw.average_add, FiniteLaw.average_const_mul, c.pad_total]
  rw [FiniteLaw.average_mul_const,FiniteLaw.average_mul_const,c.env_mean]
  exact (add_le_add (mul_le_mul_of_nonneg_right (c.env_tail d) (zero_le_one.trans c.S_one))
    (mul_le_mul_of_nonneg_left (c.overload_mean hc hb (c.tuple d)) (c.tilt_nn d))).trans_eq
      (by ring)

lemma budget_scale {C : ℝ} (hC : 0 ≤ C) :
    (2:ℝ)^c.J * (exp (-2*W*c.J) + exp (-100*log L) + C/c.cap) ≤ (2+C)*c.eps := by
  have h0 := Nat.cast_nonneg (α:=ℝ) c.J
  have hl := log_nonneg c.large
  have h1 : exp (-2*W*c.J) ≤ exp (-(2*c.J)) :=
    exp_le_exp.mpr (by nlinarith [W_one])
  have h2 : exp (-100*log L) ≤ exp (-(2*c.J)) :=
    exp_le_exp.mpr (by linarith [c.logJ])
  have h3 : C/c.cap ≤ C*exp (-(2*c.J)) := by
    rw [div_eq_mul_inv,cap,paddingCap,← exp_neg]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hC
  have := c.cap_pos
  refine (mul_le_mul c.two_pow (add_le_add (add_le_add h1 h2) h3)
    (by positivity) (exp_pos _).le).trans_eq ?_
  rw [show exp (-(2*c.J)) + exp (-(2*c.J)) + C*exp (-(2*c.J)) =
      (2+C)*exp (-(2*c.J)) by ring, mul_left_comm,← exp_add,
    show (c.J:ℝ)+ -(2*c.J) = -(c.J:ℝ) by ring]
  rfl

lemma model_total (hc : c.Regular) {C : ℝ} (hC : 0 ≤ C) (hb : c.CollisionOK C) :
    ∑ j ∈ c.bins, c.model j ≤ (2+C)*(c.S*c.V)*c.eps := by
  have he : ∑ j ∈ c.bins, c.model j =
      ∑ d : c.Label, c.muP.average (fun a => c.muQ.average
        (fun b => ∑ j ∈ c.bins, c.dropPart d j a b)) := by
    unfold model dropRow
    simp only [FiniteLaw.average_finset_sum]
    exact sum_comm
  rw [he]
  refine (sum_le_sum (fun d _ => c.drop_one hc hb d)).trans ?_
  rw [← sum_mul,c.tilt_sum]
  have hs := mul_nonneg (zero_le_one.trans c.S_one) (zero_le_one.trans c.V_one)
  linarith only [mul_le_mul_of_nonneg_right (c.budget_scale hC) hs]

end Columns
