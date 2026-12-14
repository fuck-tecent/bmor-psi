import Conjectures.Goldbach.ZwsSharp.MellinPhase
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: MellinDivisors, MellinKernel, MellinSeries, MellinRaw. Grouped and scoped for this proof. -/
/- MellinDivisors.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

theorem log_budget {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (Finset.prod_pos hp)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr
    (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))

def cost (N : ℕ) :=
  (∑ p ∈ N.primeFactors, Real.log p ^ 2 / p) / Real.log N

theorem cost_nonneg (N : ℕ) : 0 ≤ cost N :=
  div_nonneg (Finset.sum_nonneg (by intros; positivity)) (Real.log_natCast_nonneg N)

theorem cost_limit : Tendsto cost atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hlog.eventually (gt_mem_nhds (half_pos hε)))
  let f (p : ℕ) : ℝ := Real.log p ^ 2 / p
  let F (p : ℕ) := if p < K then f p else 0
  have hf (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have hF (p : ℕ) : 0 ≤ F p := by unfold F; split; exact hf p; exact le_rfl
  let C := ∑ p ∈ Finset.range K, F p
  have hC : Tendsto (fun N : ℕ => C/Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hC.eventually (gt_mem_nhds (half_pos hε)),eventually_gt_atTop 1] with N hN hn
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (cost_nonneg N)]
  apply (div_lt_iff₀ hL).mpr
  calc
    _ ≤ ∑ p ∈ N.primeFactors, (F p + ε/2 * Real.log p) := by
      apply Finset.sum_le_sum
      intro p _
      change f p ≤ _
      unfold F
      split
      · exact le_add_of_nonneg_right (mul_nonneg (half_pos hε).le (Real.log_natCast_nonneg p))
      · rename_i ht
        rw [zero_add]
        calc
          _ = Real.log p / p * Real.log p := by unfold f; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hK p (not_lt.mp ht)).le (Real.log_natCast_nonneg _)
    _ ≤ C + ε/2 * Real.log N := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      apply add_le_add _ (mul_le_mul_of_nonneg_left (log_budget (by omega)) (half_pos hε).le)
      have he : ∑ p ∈ N.primeFactors, F p =
          ∑ p ∈ N.primeFactors.filter (· < K), F p :=
        (Finset.sum_subset (Finset.filter_subset _ _) (by
          intro p hp ht
          simp [F,show ¬p<K from fun h => ht (Finset.mem_filter.mpr ⟨hp,h⟩)])).symm
      rw [he]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) (fun p _ _ => hF p)
    _ < _ := by linarith [(div_lt_iff₀ hL).mp hN]

end SpectralChen.Mellin
end
end


/- MellinKernel.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

inductive Kernel where
  | single (u v : ℂ)
  | double (u v z w : ℂ)

namespace Kernel

def Valid : Kernel → Prop
  | single u v => 0 ≤ u.re ∧ 0 ≤ v.re
  | double u v z w => 0 ≤ u.re ∧ 0 ≤ v.re ∧ 0 ≤ z.re ∧ 0 ≤ w.re

def Small (L : ℝ) : Kernel → Prop
  | single u v => Central L u ∧ Central L v
  | double u v z w => Central L u ∧ Central L v ∧ Central L z ∧ Central L w

variable {k : Kernel} {L : ℝ} {p : ℕ}

lemma Small.valid (h : k.Small L) : k.Valid := by
  cases k with
  | single u v => exact ⟨h.1.1,h.2.1⟩
  | double u v z w => exact ⟨h.1.1,h.2.1.1,h.2.2.1.1,h.2.2.2.1⟩

def weight (p : ℕ) : Kernel → ℝ
  | single u v => ‖S (phase p u) (phase p v)‖
  | double u v z w => ‖S (phase p u) (phase p v)‖ + ‖S (phase p z) (phase p w)‖

def away (p : ℕ) : Kernel → ℂ
  | single u v => R₁ (1/p) (phase p u) (phase p v)
  | double u v z w => R₂ (1/p) (phase p u) (phase p v) (phase p z) (phase p w)

def excluded (p : ℕ) : Kernel → ℂ
  | single u v => A (1/p) (phase p u) (phase p v)
  | double u v z w => A (1/p) (phase p u) (phase p v) * A (1/p) (phase p z) (phase p w)

lemma weight_bound (h : k.Valid) (hp : 2 ≤ p) : k.weight p ≤ 8 := by
  cases k with
  | single u v => exact (phase_local hp h.1 h.2).S_bound.trans (by norm_num)
  | double u v z w =>
    exact (add_le_add (phase_local hp h.1 h.2.1).S_bound
      (phase_local hp h.2.2.1 h.2.2.2).S_bound).trans (by norm_num)

lemma weight_center (h : k.Small L) (hL : 0 < L) (p : ℕ) :
    k.weight p ≤ 32 * Real.log p ^ 2 / L := by
  cases k with
  | single u v => exact (center_S p hL h.1 h.2).trans (by gcongr; norm_num)
  | double u v z w =>
    exact (add_le_add (center_S p hL h.1 h.2.1)
      (center_S p hL h.2.2.1 h.2.2.2)).trans (by apply le_of_eq; ring)

lemma away_delta (h : k.Valid) (hp : 2 < p) :
    ‖k.away p - 1‖ ≤ 352*(1/(p:ℝ))^2*k.weight p := by
  have ht : 1/(p:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  cases k with
  | single u v =>
    apply ((phase_local hp.le h.1 h.2).R₁_delta ht).trans
    rw [weight]
    gcongr
    norm_num
  | double u v z w =>
    exact (phase_local hp.le h.1 h.2.1).R₂_delta
      (phase_local hp.le h.2.2.1 h.2.2.2) ht

lemma excluded_delta (h : k.Valid) (hp : 2 ≤ p) :
    ‖k.excluded p - 1‖ ≤ 32*(1/(p:ℝ))*k.weight p := by
  cases k with
  | single u v =>
    apply (phase_local hp h.1 h.2).A_delta.trans
    rw [weight]
    gcongr
    norm_num
  | double u v z w =>
    exact (phase_local hp h.1 h.2.1).AA_delta
      (phase_local hp h.2.2.1 h.2.2.2)

def part (k : Kernel) (N : ℕ) := ∏ p ∈ N.primeFactors, k.excluded p

theorem part_bound {N : ℕ} (hN : 1 < N) (h : k.Small (Real.log N)) :
    ‖k.part N - 1‖ ≤ Real.exp (1024*cost N)-1 := by
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have hb := N.primeFactors.norm_prod_one_add_sub_one_le (fun p => k.excluded p-1)
  simp only [add_sub_cancel] at hb
  apply hb.trans
  refine sub_le_sub ?_ le_rfl
  apply Real.exp_le_exp.mpr
  rw [cost,← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  apply (excluded_delta h.valid (Nat.prime_of_mem_primeFactors hp).two_le).trans
  apply le_trans (mul_le_mul_of_nonneg_left (weight_center h hL p) (by positivity))
  exact le_of_eq (by ring)

theorem part_limit {ι : Type*} {l : Filter ι} {K : ι → Kernel} {N : ι → ℕ}
    (hN : Tendsto N l atTop) (h : ∀ᶠ i in l, (K i).Small (Real.log (N i))) :
    Tendsto (fun i => (K i).part (N i)) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun i => Real.exp (1024*cost (N i)) - 1) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hN.eventually (eventually_gt_atTop 1),h] with i hi hk
    exact part_bound hi hk
  · simpa using (((cost_limit.comp hN).const_mul 1024).rexp.sub_const 1)

def term (k : Kernel) (skipPrime : ℕ → Prop) (p : Nat.Primes) : ℂ := by
  classical
  exact if 2 < p.val ∧ ¬ skipPrime p then k.away p else 1

def major (p : Nat.Primes) : ℝ := 2816 * (1/(p:ℝ)^2)

lemma major_summable : Summable major := by
  exact ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num) |>.comp_injective
    (i := fun p : Nat.Primes => p.val) Subtype.val_injective).mul_left 2816

lemma term_bound (h : k.Valid) (skipPrime : ℕ → Prop) (p : Nat.Primes) :
    ‖k.term skipPrime p - 1‖ ≤ major p := by
  unfold term major
  split
  · rename_i hp
    apply (away_delta h hp.1).trans
    apply le_trans (mul_le_mul_of_nonneg_left (weight_bound h hp.1.le) (by positivity))
    exact le_of_eq (by ring)
  · rw [sub_self,norm_zero]; positivity

lemma term_center (h : k.Small L) (hL : 0 < L) (skipPrime : ℕ → Prop) (p : Nat.Primes) :
    ‖k.term skipPrime p - 1‖ ≤ (352*(1/(p:ℝ))^2*32*Real.log p^2)/L := by
  unfold term
  split
  · rename_i hp
    apply (away_delta h.valid hp.1).trans
    apply le_trans (mul_le_mul_of_nonneg_left (weight_center h hL p) (by positivity))
    exact le_of_eq (by ring)
  · rw [sub_self,norm_zero]; positivity

def tail (k : Kernel) (skipPrime : ℕ → Prop) := ∏' p, k.term skipPrime p

theorem term_multipliable (h : k.Valid) (skipPrime : ℕ → Prop) : Multipliable (k.term skipPrime) := by
  have hs := major_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound h skipPrime)
  simpa using multipliable_one_add_of_summable hs

theorem tail_limit {ι : Type*} {l : Filter ι} {K : ι → Kernel} {L : ι → ℝ}
    (hL : Tendsto L l atTop) (h : ∀ᶠ i in l, (K i).Small (L i)) (skipPrime : ι → ℕ → Prop) :
    Tendsto (fun i => (K i).tail (skipPrime i)) l (𝓝 1) := by
  have hc (p : Nat.Primes) : Tendsto (fun i => (K i).term (skipPrime i) p-1) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun i => (352*(1/(p:ℝ))^2*32*Real.log p^2)/L i) (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [h,hL.eventually (eventually_gt_atTop 0)] with i hi hl
      exact term_center hi hl (skipPrime i) p
    · exact tendsto_const_nhds.div_atTop hL
  have hb := tendsto_tprod_one_add_of_dominated_convergence
    (f := fun i p => (K i).term (skipPrime i) p - 1) (g := fun _ => 0)
    major_summable hc (h.mono fun i hi => term_bound hi.valid (skipPrime i))
  simpa [tail] using hb

def residue (k : Kernel) (N : ℕ) := k.part N * k.tail (fun p => p ∣ N)

theorem residue_limit {ι : Type*} {l : Filter ι} {K : ι → Kernel} {N : ι → ℕ}
    (hN : Tendsto N l atTop) (h : ∀ᶠ i in l, (K i).Small (Real.log (N i))) :
    Tendsto (fun i => (K i).residue (N i)) l (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  simpa [residue] using
    (part_limit hN h).mul (tail_limit hl h (fun i p => p ∣ N i))

end Kernel
end SpectralChen.Mellin
end
end


/- MellinSeries.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

lemma finite_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (f : ℕ → ℂ) :
    HasProd (fun p : Nat.Primes => if p.val ∈ s then f p else 1) (∏ p ∈ s, f p) := by
  let g (p : ℕ) := if p ∈ s then f p else 1
  have hg : HasProd g (∏ p ∈ s, g p) :=
    hasProd_prod_of_ne_finset_one (by intro p hp; simp [g,hp])
  have he : ∏ p ∈ s, g p = ∏ p ∈ s, f p :=
    Finset.prod_congr rfl (by intro p hp; simp [g,hp])
  rw [he] at hg
  have hn : ∀ p, p ∉ Set.range (fun q : Nat.Primes => q.val) → g p = 1 := by
    intro p hp
    exact ite_eq_right (fun h => hp ⟨⟨p,hs p h⟩,rfl⟩)
  exact (Subtype.val_injective.hasProd_iff hn).mpr hg

theorem primes_of_modulus {N : ℕ} (hN : N ≠ 0) (f : ℕ → ℂ) :
    HasProd (fun p : Nat.Primes => if p.val ∣ N then f p else 1)
      (∏ p ∈ N.primeFactors, f p) := by
  apply (finite_primes N.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) f).congr_fun
  intro p
  simp [Nat.mem_primeFactors,p.prop,hN]

lemma base_multipliable : Multipliable (fun i => (baseFactor i : ℂ)) := by
  have hs : Summable (fun i : ℕ => 1 / ((i:ℝ)+2)^2) := by
    simpa using (summable_nat_add_iff 2).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
  have h : Summable (fun i => ‖(baseFactor i : ℂ)-1‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (baseFactor_bounds i).2)]
    linarith [(baseFactor_bounds i).1]
  simpa using multipliable_one_add_of_summable h

def oddBase (p : ℕ) : ℂ :=
  if p.Prime ∧ 2 < p then base (1/p) else 1

theorem oddBase_prod :
    HasProd (fun p : Nat.Primes => oddBase p) (primeProduct : ℂ) := by
  have hi : HasProd (fun i => (baseFactor i : ℂ)) (primeProduct : ℂ) := by
    rw [base_multipliable.hasProd_iff_tendsto_nat]
    simpa [initialProduct] using primeProduct_limit.ofReal
  have hf : HasProd (oddBase ∘ (fun i => i+3)) (primeProduct : ℂ) := by
    apply hi.congr_fun
    intro i
    by_cases hp : (i+3).Prime
    · simpa [oddBase,hp] using base_index i hp
    · simp [oddBase,hp,baseFactor]
  have hn : ∀ p, p ∉ Set.range (fun i : ℕ => i+3) → oddBase p = 1 := by
    intro p hp
    have h : ¬2 < p := fun ht => hp ⟨p-3,by dsimp; omega⟩
    simp [oddBase,h]
  have hh := (show Function.Injective (fun i : ℕ => i+3) from
    fun _ _ h => Nat.add_right_cancel h).hasProd_iff hn |>.mp hf
  have hnp : ∀ p, p ∉ Set.range (fun q : Nat.Primes => q.val) → oddBase p = 1 := by
    intro p hp
    simp [oddBase,show ¬p.Prime from fun h => hp ⟨⟨p,h⟩,rfl⟩]
  exact (Subtype.val_injective.hasProd_iff hnp).mpr hh

theorem correction_product (N : ℕ) (hN : N ≠ 0) :
    HasProd (fun p : Nat.Primes =>
      if p.val ∣ N ∧ 2 < p.val then ((p:ℂ)-1)/((p:ℂ)-2) else 1)
      (localCorrection N : ℂ) := by
  unfold localCorrection
  push_cast
  apply (finite_primes _ (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (fun p => ((p:ℂ)-1)/((p:ℂ)-2))).congr_fun
  intro p
  simp [Nat.mem_primeFactors,p.prop,hN]

lemma odd_correction {p : ℕ} (hp : 2 < p) :
    base (1/p) * (((p:ℂ)-1)/((p:ℂ)-2)) = (1-((1/p:ℝ):ℂ))⁻¹ := by
  have h1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show p ≠ 1 by omega))
  have h2 : (p:ℂ)-2 ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show p ≠ 2 by omega))
  have h0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [base_value hp]
  push_cast
  rw [show 1-1/(p:ℂ) = ((p:ℂ)-1)/p by field_simp]
  field_simp
  ring

def seriesFactor (N : ℕ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then (1-((1/(p:ℝ):ℝ):ℂ))⁻¹ else base (1/(p:ℝ))

theorem series_product {N : ℕ} (hN : N ≠ 0) (he : 2 ∣ N) :
    HasProd (seriesFactor N) (singularSeries N : ℂ) := by
  have ht : HasProd (fun p : Nat.Primes => if p.val = 2 then (2:ℂ) else 1) 2 := by
    simpa using finite_primes {2} (by simp [Nat.prime_two]) (fun _ => (2:ℂ))
  unfold singularSeries
  push_cast
  apply ((ht.mul oddBase_prod).mul (correction_product N hN)).congr_fun
  intro p
  have hp := p.prop
  have hp' := hp.two_le
  rcases hp'.eq_or_lt with hh|hh
  · norm_num [seriesFactor,oddBase,← hh,he]
  · simp only [oddBase,seriesFactor,hp,hh,and_true,hh.ne',ite_false,ite_true,one_mul]
    split
    · exact (odd_correction hh).symm
    · simp

end SpectralChen.Mellin
end
end


/- MellinRaw.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def Bp (p : ℕ) (u v : ℂ) := B (phase p u) (phase p v)
def raw₁ (N : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else 1 + Bp p u v / ((p:ℂ)-1)
def raw₂ (N : ℕ) (u v z w : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else 1 + (Bp p u v + Bp p z w) / p

def K₁ (N : ℕ) (u v : ℂ) := ∏' p, raw₁ N u v p
def K₂ (N : ℕ) (u v z w : ℂ) :=
  (N.totient : ℂ)/N * ∏' p, raw₂ N u v z w p

variable {N : ℕ} {u v z w : ℂ}

theorem Kernel.residue_product {k : Kernel} (h : k.Valid) (hN : N ≠ 0) (he : 2 ∣ N) :
    HasProd (fun p : Nat.Primes => if p.val ∣ N then k.excluded p else k.away p)
      (k.residue N) := by
  apply ((primes_of_modulus hN (fun p => k.excluded p)).mul
    (Kernel.term_multipliable h (fun p => p ∣ N)).hasProd).congr_fun
  intro p
  by_cases hp : p.val ∣ N
  · simp [Kernel.term,hp]
  · have hodd : 2 < p.val := lt_of_le_of_ne p.prop.two_le (by rintro hh; exact hp (hh ▸ he))
    simp [Kernel.term,hp,hodd]

lemma prime_odd {p : Nat.Primes} (he : 2 ∣ N) (hp : ¬p.val ∣ N) : 2 < p.val :=
  lt_of_le_of_ne p.prop.two_le (by rintro hh; exact hp (hh ▸ he))

lemma recast {p : Nat.Primes} (b : ℂ) :
    ((1/(p:ℝ):ℝ):ℂ)*b/(1-((1/(p:ℝ):ℝ):ℂ)) = b/((p:ℂ)-1) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  push_cast
  rw [show 1-1/(p:ℂ) = ((p:ℂ)-1)/p by field_simp,div_div_eq_mul_div]
  congr 1
  field_simp

theorem single_product (hN : N ≠ 0) (he : 2 ∣ N) (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (raw₁ N u v)
      ((Kernel.single u v).residue N * Z u v * (singularSeries N : ℂ)) := by
  have hr := Kernel.residue_product (k := .single u v) ⟨hu.le,hv.le⟩ hN he
  apply ((hr.mul (Z_product hu hv)).mul (series_product hN he)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  by_cases hp : p.val ∣ N
  · simp only [raw₁,seriesFactor,hp,ite_true,Kernel.excluded,h.A_cancel,
      mul_inv_cancel₀ h.one_sub_ne]
  · have ht : 1/(p:ℝ) ≤ 1/3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast prime_odd he hp)
    simp only [raw₁,Bp,seriesFactor,hp,ite_false,Kernel.away,h.R₁_cancel ht,recast]

theorem K₁_eq (hN : N ≠ 0) (he : 2 ∣ N) (hu : 0 < u.re) (hv : 0 < v.re) :
    K₁ N u v = (Kernel.single u v).residue N * Z u v * (singularSeries N : ℂ) :=
  (single_product hN he hu hv).tprod_eq

def tot (N : ℕ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1-(p:ℂ)⁻¹ else 1

theorem tot_product (hN : N ≠ 0) : HasProd (tot N) ((N.totient:ℂ)/N) := by
  have h := congrArg (fun q : ℚ => (q : ℂ)) (Nat.totient_eq_mul_prod_factors N)
  push_cast at h
  rw [h,mul_div_cancel_left₀ _ (show (N:ℂ) ≠ 0 by exact_mod_cast hN)]
  exact primes_of_modulus hN (fun p => 1-(p:ℂ)⁻¹)

lemma tot_ne (N : ℕ) (p : Nat.Primes) : tot N p ≠ 0 := by
  unfold tot
  split
  · have h := (phase_local p.prop.two_le (u := 0) (v := 0) (by simp) (by simp)).one_sub_ne
    simpa using h
  · exact one_ne_zero

theorem double_product (hN : N ≠ 0) (he : 2 ∣ N) (hu : 0 < u.re) (hv : 0 < v.re)
    (hz : 0 < z.re) (hw : 0 < w.re) :
    HasProd (fun p => raw₂ N u v z w p * tot N p)
      ((Kernel.double u v z w).residue N * Z u v * Z z w * (singularSeries N : ℂ)) := by
  have hr := Kernel.residue_product (k := .double u v z w)
    ⟨hu.le,hv.le,hz.le,hw.le⟩ hN he
  apply (((hr.mul (Z_product hu hv)).mul (Z_product hz hw)).mul (series_product hN he)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  have g := phase_local p.prop.two_le hz.le hw.le
  by_cases hp : p.val ∣ N
  · simp only [raw₂,tot,seriesFactor,hp,ite_true,Kernel.excluded,one_mul]
    rw [mul_right_comm _ (A _ (phase _ z) _),h.A_cancel,mul_assoc _ (A _ (phase _ z) _),
      g.A_cancel,mul_assoc,mul_inv_cancel₀ h.one_sub_ne,mul_one]
    simp
  · have ht : 1/(p:ℝ) ≤ 1/3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast prime_odd he hp)
    simp only [raw₂,tot,Bp,seriesFactor,hp,ite_false,Kernel.away,h.R₂_cancel g ht,mul_one]
    simp [div_eq_mul_inv,mul_comm]

theorem K₂_eq (hN : N ≠ 0) (he : 2 ∣ N) (hu : 0 < u.re) (hv : 0 < v.re)
    (hz : 0 < z.re) (hw : 0 < w.re) :
    K₂ N u v z w = (Kernel.double u v z w).residue N * Z u v * Z z w *
      (singularSeries N : ℂ) := by
  have h : (N.totient:ℂ)/N ≠ 0 := div_ne_zero
    (by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN)).ne')
    (by exact_mod_cast hN)
  have hc := (double_product hN he hu hv hz hw).div₀ (tot_product hN) h
  have heq := hc.congr_fun (g := raw₂ N u v z w)
    (fun p => (mul_div_cancel_right₀ _ (tot_ne N p)).symm)
  rw [K₂,heq.tprod_eq,mul_div_cancel₀ _ h]

end SpectralChen.Mellin
end
end
