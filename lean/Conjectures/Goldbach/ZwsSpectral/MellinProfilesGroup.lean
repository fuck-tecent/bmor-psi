import Conjectures.Goldbach.ZwsSpectral.MellinHalfGroup
import Conjectures.Goldbach.ZwsSpectral.BasicGroup
import Conjectures.Goldbach.ZwsSpectral.EnergyGroup
import Conjectures.Goldbach.ZwsSpectral.MellinPoleGroup
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- MellinProfiles.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Wave

def hatA (s : ℝ) := (Real.sqrt a : ℂ)⁻¹ * ramp a s
def hatB (s : ℝ) := (Real.sqrt a : ℂ)⁻¹ * ramp b s
def hatU (s : ℝ) := (Real.sqrt c : ℂ)⁻¹ * ramp c s
def hatV (s : ℝ) := (Real.sqrt c : ℂ)⁻¹ *
  ((((alpha-beta*e:ℝ):ℂ) * ramp e s + (beta:ℂ) * curve e s) + (-(j:ℂ)) * ramp c s)

theorem hatA_integrable : Integrable hatA := (ramp_integrable a).const_mul _
theorem hatB_integrable : Integrable hatB := (ramp_integrable b).const_mul _
theorem hatU_integrable : Integrable hatU := (ramp_integrable c).const_mul _
theorem hatV_integrable : Integrable hatV :=
  ((((ramp_integrable e).const_mul ((alpha-beta*e:ℝ):ℂ)).add
    ((curve_integrable e).const_mul (beta:ℂ))).add
    ((ramp_integrable c).const_mul (-(j:ℂ)))).const_mul _

lemma inverse_sum {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    inverse (fun s => f s+g s) x = inverse f x + inverse g x := by
  unfold inverse
  simp only [add_mul]
  rw [contour_add (inverse_integrable hf x) (inverse_integrable hg x)]

lemma inverse_scale (u : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    inverse (fun s => u*f s) x = u*inverse f x := by
  unfold inverse
  simp only [mul_assoc]
  rw [contour_mul]

theorem hatA_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatA x = (Cut.pA.phi x : ℂ) := by
  unfold hatA
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pA,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatB_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatB x = (Cut.pB.phi x : ℂ) := by
  unfold hatB
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pB,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatU_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatU x = (Cut.pU.phi x : ℂ) := by
  unfold hatU
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pU,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatV_inverse {x : ℝ} (hx : 0 ≤ x) : inverse hatV x = (Cut.pV.phi x : ℂ) := by
  unfold hatV
  have h₁ := (ramp_integrable e).const_mul ((alpha-beta*e:ℝ):ℂ)
  have h₂ := (curve_integrable e).const_mul (beta:ℂ)
  have h₃ := (ramp_integrable c).const_mul (-(j:ℂ))
  have h12 : Integrable (fun s => ((alpha-beta*e:ℝ):ℂ)*ramp e s + (beta:ℂ)*curve e s) :=
    h₁.add h₂
  rw [inverse_scale,inverse_sum h12 h₃,inverse_sum h₁ h₂,
    inverse_scale,inverse_scale,inverse_scale]
  unfold inverse
  rw [ramp_inverse,curve_inverse (c_pos.le.trans c_le_e) hx,ramp_inverse]
  simp only [Cut.pV]
  push_cast
  ring

lemma sqrt_sq {r : ℝ} (hr : 0 < r) (x : ℂ) :
    (Real.sqrt r : ℂ)⁻¹*((Real.sqrt r : ℂ)⁻¹*x) = x/(r:ℂ) := by
  rw [← mul_assoc,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt hr.le,
    mul_comm,div_eq_mul_inv]

theorem pairAA : Pair hatA hatA 1 := by
  have h := ((rr a_pos.le a_pos.le le_rfl).scale_left (Real.sqrt a : ℂ)⁻¹).scale_right
    (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos,div_self (by exact_mod_cast a_pos.ne')] at h
  exact h

theorem pairAB : Pair hatA hatB 1 := by
  have h := ((rr a_pos.le b_pos.le (by norm_num [a,b,gap])).scale_left
    (Real.sqrt a : ℂ)⁻¹).scale_right (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos,div_self (by exact_mod_cast a_pos.ne')] at h
  exact h

theorem pairUU : Pair hatU hatU 1 := by
  have h := ((rr c_pos.le c_pos.le le_rfl).scale_left (Real.sqrt c : ℂ)⁻¹).scale_right
    (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos,div_self (by exact_mod_cast c_pos.ne')] at h
  exact h

theorem pairBB : Pair hatB hatB ((b/a:ℝ):ℂ) := by
  have h := ((rr b_pos.le b_pos.le le_rfl).scale_left (Real.sqrt a : ℂ)⁻¹).scale_right
    (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos] at h
  rw [Complex.ofReal_div]
  exact h

lemma rr_rev {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    Pair (ramp x) (ramp y) y := by
  have hh := pair_ramp (ramp_integrable x) hy
  rw [inverse,inverse,ramp_inverse,ramp_inverse,sub_zero,max_eq_left (hy.trans h),
    max_eq_left (sub_nonneg.mpr h),← Complex.ofReal_sub,sub_sub_cancel] at hh
  exact hh

def rawHat (s : ℝ) :=
  (((alpha-beta*e:ℝ):ℂ) * ramp e s + (beta:ℂ) * curve e s) + (-(j:ℂ)) * ramp c s

def combine (x y z : ℂ) := ((alpha-beta*e:ℝ):ℂ)*x + (beta:ℂ)*y + (-(j:ℂ))*z

lemma right_comb {f : ℝ → ℂ} {x y z : ℂ} (h : Pair f (ramp e) x)
    (h' : Pair f (curve e) y) (h'' : Pair f (ramp c) z) :
    Pair f rawHat (combine x y z) :=
  ((h.scale_right _).add_right (h'.scale_right _)).add_right (h''.scale_right _)

lemma left_comb {f : ℝ → ℂ} {x y z : ℂ} (h : Pair (ramp e) f x)
    (h' : Pair (curve e) f y) (h'' : Pair (ramp c) f z) :
    Pair rawHat f (combine x y z) :=
  ((h.scale_left _).add_left (h'.scale_left _)).add_left (h''.scale_left _)

theorem pairUV : Pair hatU hatV 1 := by
  have he := c_pos.le.trans c_le_e
  have h := ((right_comb (rr c_pos.le he c_le_e) (rc c_pos.le c_le_e)
    (rr c_pos.le c_pos.le le_rfl)).scale_left (Real.sqrt c : ℂ)⁻¹).scale_right (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos] at h
  convert h using 1 <;> try rfl
  unfold combine alpha
  push_cast
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast c_pos.ne'
  field_simp
  ring

theorem pairVV : Pair hatV hatV (Shape.K:ℂ) := by
  have he := c_pos.le.trans c_le_e
  have h₁ := right_comb (rr he he le_rfl) (rc he le_rfl) (rr_rev c_pos.le c_le_e)
  have h₂ := right_comb (cr he he le_rfl) (cc he) (cr he c_pos.le c_le_e)
  have h₃ := right_comb (rr c_pos.le he c_le_e) (rc c_pos.le c_le_e)
    (rr c_pos.le c_pos.le le_rfl)
  have h := ((left_comb h₁ h₂ h₃).scale_left
    (Real.sqrt c : ℂ)⁻¹).scale_right (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos] at h
  convert h using 1 <;> try rfl
  unfold combine Shape.K Shape.normAt
  push_cast
  ring

end SpectralChen.Mellin
end
end

-- MellinMean.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def R₀ (t : ℝ) (x y : ℂ) := (1+(t:ℂ)*B x y)/Zp t x y

lemma Local.R₀_delta {t : ℝ} {x y : ℂ} (h : Local t x y) :
    ‖R₀ t x y - 1‖ ≤ 4*t^2*‖S x y‖ := by
  have hid : R₀ t x y-1 = -(t:ℂ)^2*S x y*(x*y)/D t x y := by
    rw [R₀,Zp,div_div_eq_mul_div,div_sub_one h.D_ne]
    unfold D S B
    ring
  rw [hid,norm_div,norm_mul,norm_mul,norm_neg,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg h.nonneg]
  apply (div_le_iff₀ (by linarith [h.D_lower] : 0 < ‖D t x y‖)).mpr
  have hxy : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans h.right
  calc
    _ ≤ t^2*‖S x y‖ := mul_le_of_le_one_right (by positivity) hxy
    _ = 4*t^2*‖S x y‖*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.D_lower (by positivity)

def meanTerm (N : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else R₀ (1/p.val) (phase p u) (phase p v)
def meanTail (N : ℕ) (u v : ℂ) := ∏' p, meanTerm N u v p
def meanResidue (N : ℕ) (u v : ℂ) := (Kernel.single u v).part N * meanTail N u v
def raw₀ (N : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else 1 + Bp p u v / p
def K₀ (N : ℕ) (u v : ℂ) := (N.totient:ℂ) / N * ∏' p, raw₀ N u v p

variable {N : ℕ} {u v : ℂ}

lemma mean_bound (N : ℕ) (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (p : Nat.Primes) :
    ‖meanTerm N u v p-1‖ ≤ Kernel.major p := by
  have h := phase_local p.prop.two_le hu hv
  unfold meanTerm Kernel.major
  split
  · simp only [sub_self,norm_zero]; positivity
  apply h.R₀_delta.trans
  apply le_trans (mul_le_mul_of_nonneg_left h.S_bound (by positivity))
  rw [div_pow,one_pow]
  linarith only [show 0 ≤ 1/(p:ℝ)^2 by positivity]

lemma mean_multipliable (N : ℕ) (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    Multipliable (meanTerm N u v) := by
  have hs := Kernel.major_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (mean_bound N hu hv)
  simpa using multipliable_one_add_of_summable hs

theorem mean_vertical : ∀ᶠ N : ℕ in atTop, ∀ u v : ℂ, 0 ≤ u.re → 0 ≤ v.re →
    ‖meanResidue N u v‖ ≤ Kernel.lineBound N * Kernel.tailConstant := by
  filter_upwards [Kernel.part_vertical] with N hN
  intro u v hu hv
  rw [meanResidue,norm_mul]
  have h := hN (.single u v) ⟨hu,hv⟩
  apply mul_le_mul h _ (norm_nonneg _) ((norm_nonneg _).trans h)
  apply le_of_tendsto (Tendsto.norm (mean_multipliable N hu hv).hasProd)
  filter_upwards with s
  apply (Kernel.prod_norm s _).trans
  exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun p _ => mean_bound N hu hv p).trans
    (Kernel.major_summable.sum_le_tsum s (by intros; unfold Kernel.major; positivity)))

theorem mean_product (hN : N ≠ 0) (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (fun p => raw₀ N u v p * tot N p) (meanResidue N u v * Z u v) := by
  have ha := primes_of_modulus hN (fun p => A (1/p) (phase p u) (phase p v))
  have hb := (mean_multipliable N hu.le hv.le).hasProd
  apply ((ha.mul hb).mul (Z_product hu hv)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  by_cases hp : p.val ∣ N
  · simp only [raw₀,tot,meanTerm,hp,ite_true,one_mul,mul_one,h.A_cancel]
    simp
  · simp only [raw₀,tot,meanTerm,hp,ite_false,one_mul,mul_one,R₀,div_mul_cancel₀ _ h.Zp_ne,Bp]
    simp [div_eq_mul_inv,mul_comm]

theorem K₀_eq (hN : N ≠ 0) (hu : 0 < u.re) (hv : 0 < v.re) :
    K₀ N u v = meanResidue N u v * Z u v := by
  have h : (N.totient:ℂ)/N ≠ 0 := div_ne_zero
    (by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN)).ne')
    (by exact_mod_cast hN)
  have hc := (mean_product hN hu hv).div₀ (tot_product hN) h
  have heq := hc.congr_fun (g := raw₀ N u v)
    (fun p => (mul_div_cancel_right₀ _ (tot_ne N p)).symm)
  rw [K₀,heq.tprod_eq,mul_div_cancel₀ _ h]

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}

theorem mean_limit {a b : ι → ℂ} (h : Tendsto n l atTop)
    (ha : ∀ᶠ i in l, Central (Real.log (n i)) (a i))
    (hb : ∀ᶠ i in l, Central (Real.log (n i)) (b i)) :
    Tendsto (fun i => meanResidue (n i) (a i) (b i)) l (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
  have hc (p : Nat.Primes) : Tendsto (fun i => meanTerm (n i) (a i) (b i) p-1) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun i => 4*(1/(p:ℝ))^2*16*Real.log p^2/Real.log (n i))
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [ha,hb,hl.eventually (eventually_gt_atTop 0)] with i hi hj ht
      change 0 < Real.log (n i) at ht
      unfold meanTerm
      split
      · rw [sub_self,norm_zero]; positivity
      apply (phase_local p.prop.two_le hi.1 hj.1).R₀_delta.trans
      apply le_trans (mul_le_mul_of_nonneg_left (center_S p ht hi hj) (by positivity))
      exact le_of_eq (by ring)
    · exact tendsto_const_nhds.div_atTop hl
  have hd := tendsto_tprod_one_add_of_dominated_convergence
    (f := fun i p => meanTerm (n i) (a i) (b i) p - 1) (g := fun _ => 0)
    Kernel.major_summable hc ((ha.and hb).mono fun i hi => mean_bound (n i) hi.1.1 hi.2.1)
  have he := Kernel.part_limit (K := fun i => .single (a i) (b i)) h (ha.and hb)
  simpa [meanResidue,meanTail] using he.mul hd

theorem K₀_limit (h : Tendsto n l atTop) (s t : ℝ) :
    Tendsto (fun i => (Real.log (n i) : ℂ)*K₀ (n i) (shift (n i) s) (shift (n i) t))
      l (𝓝 (form s t)) := by
  have ht := (mean_limit h (shift_small h s) (shift_small h t)).mul (shift_Z h s t)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 1)] with i hn
  rw [K₀_eq (by omega) (shift_pos hn s) (shift_pos hn t)]
  ring

end SpectralChen.Mellin
end
end

-- MellinForced.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def forced (r : ℕ) (u v : ℂ) :=
  ∏ p ∈ r.primeFactors, star (1/p) (phase p u) (phase p v)

def forcedResidue (N r : ℕ) (u v : ℂ) :=
  (Kernel.single u v).part N *
    (Kernel.single u v).tail (fun p => p ∣ N ∨ p ∣ r) * forced r u v

def rawStar (N r : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ r then Bp p u v / ((p:ℂ)-1) else raw₁ N u v p

variable {N r : ℕ} {u v : ℂ}

lemma coprime_skip (hc : r.Coprime N) {p : ℕ} (hp : p.Prime) (hr : p ∣ r) : ¬p ∣ N := by
  intro h
  have ht : p ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd hr h
  exact hp.ne_one (Nat.eq_one_of_dvd_one ht)

theorem forced_product (hN : N ≠ 0) (he : 2 ∣ N) (hr : r ≠ 0) (hc : r.Coprime N)
    (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (rawStar N r u v)
      (forcedResidue N r u v * Z u v * (singularSeries N : ℂ)) := by
  let k := Kernel.single u v
  have ha := primes_of_modulus hN (fun p => k.excluded p)
  have hb := (Kernel.term_multipliable (k := k) ⟨hu.le,hv.le⟩
    (fun p => p ∣ N ∨ p ∣ r)).hasProd
  have hd := primes_of_modulus hr (fun p => star (1/p) (phase p u) (phase p v))
  apply ((((ha.mul hb).mul hd).mul (Z_product hu hv)).mul (series_product hN he)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  by_cases hp : p.val ∣ N
  · have hn : ¬p.val ∣ r := fun ht => coprime_skip hc p.prop ht hp
    simp only [rawStar,raw₁,k,Kernel.term,seriesFactor,hp,hn,ite_true,ite_false,
      true_or,not_true_eq_false,and_false,mul_one,Kernel.excluded,h.A_cancel,
      mul_inv_cancel₀ h.one_sub_ne]
  have hodd := prime_odd he hp
  have ht : 1/(p:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hodd)
  by_cases hn : p.val ∣ r
  · simp only [rawStar,Bp,k,Kernel.term,seriesFactor,hp,hn,ite_true,ite_false,
      or_true,not_true_eq_false,and_false,one_mul,h.star_cancel ht,recast]
  · simp only [rawStar,raw₁,Bp,k,Kernel.term,seriesFactor,hp,hn,hodd,ite_true,ite_false,
      or_self,not_false_eq_true,and_self,one_mul,mul_one,Kernel.away,h.R₁_cancel ht,recast]

def smallPrimeConstant := ∏ p ∈ Finset.range 5184, max 1 (5184/(p:ℝ))

theorem forced_bound (he : 2 ∣ N) (hr : Squarefree r) (hc : r.Coprime N)
    (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    ‖forced r u v‖^2 * r ≤ smallPrimeConstant := by
  rw [forced,norm_prod,← Finset.prod_pow]
  have heq : (r:ℝ) = ∏ p ∈ r.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hr]
  rw [heq,← Finset.prod_mul_distrib]
  let f (p : ℕ) := max 1 (5184/(p:ℝ))
  have h1 (p : ℕ) : 1 ≤ f p := le_max_left _ _
  have h0 (p : ℕ) : 0 ≤ f p := zero_le_one.trans (h1 p)
  calc
    _ ≤ ∏ p ∈ r.primeFactors, f p := by
      refine Finset.prod_le_prod₀ (by intros; positivity) ?_
      intro p hp
      have ht := Nat.prime_of_mem_primeFactors hp
      have hno := coprime_skip hc ht (Nat.dvd_of_mem_primeFactors hp)
      have hodd : 2 < p := lt_of_le_of_ne ht.two_le (by rintro hh; exact hno (hh ▸ he))
      have hpl : 1/(p:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hodd)
      have hpos : 0 < (p:ℝ) := by exact_mod_cast ht.pos
      apply le_trans _ (le_max_right _ _)
      calc
        _ ≤ (72*(1/(p:ℝ)))^2*p := by
          gcongr
          exact (phase_local ht.two_le hu hv).star_bound hpl
        _ = _ := by field_simp; ring
    _ = ∏ p ∈ r.primeFactors.filter (· < 5184), f p := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hn
      have hp' : (5184:ℝ) ≤ p := by
        exact_mod_cast not_lt.mp (fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩))
      exact max_eq_left ((div_le_one (by linarith : 0 < (p:ℝ))).mpr hp')
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => h0 p) (fun p _ _ => h1 p)

def KStar (N r : ℕ) (u v : ℂ) := ∏' p, rawStar N r u v p

lemma forced_norm (he : 2 ∣ N) (hr : Squarefree r) (hc : r.Coprime N)
    (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    ‖forced r u v‖ ≤ Real.sqrt (smallPrimeConstant / r) := by
  have h := forced_bound he hr hc hu hv
  have ht : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ ht).mpr h)

theorem KStar_limit {ι : Type*} {l : Filter ι} {n d : ι → ℕ}
    (h : Tendsto n l atTop) (hd : Tendsto d l atTop)
    (he : ∀ᶠ i in l, 2 ∣ n i ∧ Squarefree (d i) ∧ (d i).Coprime (n i)) (s t : ℝ) :
    Tendsto (fun i => (Real.log (n i) : ℂ) *
      KStar (n i) (d i) (shift (n i) s) (shift (n i) t) / singularSeries (n i)) l (𝓝 0) := by
  let k (i : ι) := Kernel.single (shift (n i) s) (shift (n i) t)
  have hh : ∀ᶠ i in l, (k i).Small (Real.log (n i)) := (shift_small h s).and (shift_small h t)
  have ha := Kernel.part_limit h hh
  have hb := Kernel.tail_limit (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h))
    hh (fun i p => p ∣ n i ∨ p ∣ d i)
  have hf : Tendsto (fun i => forced (d i) (shift (n i) s) (shift (n i) t)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hm : Tendsto (fun i => smallPrimeConstant/(d i:ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
    apply squeeze_zero' (g := fun i => Real.sqrt (smallPrimeConstant/(d i:ℝ)))
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [he,hh] with i hi hk
      exact forced_norm hi.1 hi.2.1 hi.2.2 hk.1.1 hk.2.1
    · simpa using hm.sqrt
  have hc := (((ha.mul hb).mul hf).mul (shift_Z h s t))
  rw [mul_zero,zero_mul] at hc
  apply hc.congr'
  filter_upwards [he,h.eventually (eventually_gt_atTop 1)] with i hi hn
  rw [KStar,(forced_product (by omega) hi.1 hi.2.1.ne_zero hi.2.2
    (shift_pos hn s) (shift_pos hn t)).tprod_eq,← mul_assoc _ _ (singularSeries _ : ℂ),
    mul_div_cancel_right₀ _ (series_ne _),forcedResidue]
  unfold k
  ring

end SpectralChen.Mellin
end
end

-- MellinIntegrals.lean
section
noncomputable section
namespace SpectralChen.Mellin

def I₁ (f g : ℝ → ℂ) (N : ℕ) :=
  contour (fun s => contour (fun t => f s*g t*K₁ N (shift N s) (shift N t)))

def I₀ (f g : ℝ → ℂ) (N : ℕ) :=
  contour (fun s => contour (fun t => f s*g t*K₀ N (shift N s) (shift N t)))

def IStar (f g : ℝ → ℂ) (N r : ℕ) :=
  contour (fun s => contour (fun t => f s*g t*KStar N r (shift N s) (shift N t)))

def I₂ (f g u v : ℝ → ℂ) (N : ℕ) :=
  contour (fun s => contour (fun t => contour (fun a => contour (fun b =>
    f s*g t*(u a*v b)*K₂ N (shift N s) (shift N t) (shift N a) (shift N b)))))

theorem phase_norm {p : ℕ} (hp : 0 < p) (u : ℂ) :
    ‖phase p u‖ = (p:ℝ)^(-u.re) := by
  rw [phase_eq hp,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
    (by exact_mod_cast hp),Complex.neg_re]

theorem shift_re (N : ℕ) (s : ℝ) : (shift N s).re = 1/Real.log N := by
  rw [shift,Complex.div_ofReal_re,line_re]

theorem shift_phase_norm (N : ℕ) {p : ℕ} (hp : 0 < p) (s : ℝ) :
    ‖phase p (shift N s)‖ = (p:ℝ)^(-(1/Real.log N)) := by
  rw [phase_norm hp,shift_re]

end SpectralChen.Mellin
end
end

-- MellinGrowth.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter Real

lemma left_height (s t : ℝ) : |s| ≤ height s t := by
  apply le_trans (by simpa only [line_im] using Complex.abs_im_le_norm (line s) : |s| ≤ ‖line s‖)
  rw [height,mul_assoc]
  exact le_mul_of_one_le_right (norm_nonneg _)
    (one_le_mul_of_one_le_of_one_le (line_norm_ge _) (line_norm_ge _))

lemma right_height (s t : ℝ) : |t| ≤ height s t := by
  simpa only [height,add_comm t s,mul_comm ‖line t‖ ‖line s‖] using left_height t s

def centralCost := Real.exp 1
def outerCost := Real.exp (256/Real.log 2)*Real.exp ((768:ℕ)*Real.log 2)

lemma outerCost_eq : outerCost = Real.exp (256/Real.log 2)*2^768 := by
  rw [outerCost,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
def partCost := centralCost + outerCost

lemma outerCost_pos : 0 < outerCost := by unfold outerCost; positivity

lemma centralCost_pos : 0 < centralCost := Real.exp_pos 1

lemma partCost_pos : 0 < partCost := by
  rw [partCost]
  exact add_pos centralCost_pos outerCost_pos

theorem moving_part : ∀ᶠ N : ℕ in atTop, ∀ (k : Kernel) (H : ℝ), k.Valid → 1 ≤ H →
    (H ≤ Real.sqrt (Real.log N) → k.Small (Real.log N)) →
      ‖k.part N‖ ≤ partCost * H^(1/8:ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm : Tendsto (fun N => 1024*cost N) atTop (nhds 0) := by
    simpa using cost_limit.const_mul 1024
  filter_upwards [Kernel.part_vertical,hm.eventually (gt_mem_nhds zero_lt_one),
    hl.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1,
    hl.eventually (eventually_log_power 768 (by norm_num : (0:ℝ) < 1/16))]
    with N hn hc hL hN hp
  intro k H hk hH h
  have ht : 1 ≤ H^(1/8:ℝ) := Real.one_le_rpow hH (by norm_num)
  rcases le_total H (Real.sqrt (Real.log N)) with h₁|h₁
  · have hb := (norm_sub_norm_le _ _).trans (Kernel.part_bound hN (h h₁))
    rw [norm_one] at hb
    have he : ‖k.part N‖ ≤ centralCost :=
      (sub_le_sub_iff_right _).mp hb |>.trans (Real.exp_le_exp.mpr hc.le)
    exact (he.trans (le_add_of_nonneg_right outerCost_pos.le)).trans (le_mul_of_one_le_right partCost_pos.le ht)
  · have hx : Real.log N ^ (1/16:ℝ) ≤ H^(1/8:ℝ) := by
      apply le_trans _ (Real.rpow_le_rpow (Real.sqrt_nonneg _) h₁ (by norm_num : (0:ℝ) ≤ 1/8))
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Real.log_natCast_nonneg N)]
      norm_num
    apply (hn k hk).trans
    rw [Kernel.lineBound,mul_pow,← mul_assoc,← outerCost_eq]
    exact mul_le_mul (show outerCost ≤ partCost from le_add_of_nonneg_left centralCost_pos.le) (hp.trans hx)
      (by positivity) partCost_pos.le

def residueCost := partCost * Kernel.tailConstant

lemma tailConstant_pos : 0 < Kernel.tailConstant := Real.exp_pos _
lemma residueCost_pos : 0 < residueCost := by
  rw [residueCost]
  exact mul_pos partCost_pos tailConstant_pos

lemma mean_tail_norm (N : ℕ) {u v : ℂ} (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    ‖meanTail N u v‖ ≤ Kernel.tailConstant := by
  apply le_of_tendsto (Tendsto.norm (mean_multipliable N hu hv).hasProd)
  filter_upwards with s
  apply (Kernel.prod_norm s _).trans
  exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun p _ => mean_bound N hu hv p).trans
    (Kernel.major_summable.sum_le_tsum s (by intros; unfold Kernel.major; positivity)))

lemma short_height {N : ℕ} (hN : 1 ≤ Real.log N) {s t : ℝ}
    (h : height s t ≤ Real.sqrt (Real.log N)) :
    Central (Real.log N) (shift N s) ∧ Central (Real.log N) (shift N t) :=
  ⟨center_line hN ((left_height s t).trans h),center_line hN ((right_height s t).trans h)⟩

theorem single_growth : ∀ᶠ N : ℕ in atTop, ∀ s t : ℝ,
    let k := Kernel.single (shift N s) (shift N t)
    ‖k.part N‖ ≤ partCost * height s t^(1/8:ℝ) ∧
    ‖k.residue N‖ ≤ residueCost * height s t^(1/8:ℝ) ∧
    ‖meanResidue N (shift N s) (shift N t)‖ ≤ residueCost * height s t^(1/8:ℝ) := by
  filter_upwards [moving_part,eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with N h hN hL
  intro s t
  let k := Kernel.single (shift N s) (shift N t)
  have hk : k.Valid := ⟨(shift_pos hN s).le,(shift_pos hN t).le⟩
  have hp := h k _ hk (height_ge s t) (short_height hL)
  have hb (x : ℂ) (hx : ‖x‖ ≤ Kernel.tailConstant) :
      ‖k.part N*x‖ ≤ residueCost * height s t^(1/8:ℝ) := by
    rw [norm_mul,residueCost,mul_right_comm partCost]
    exact mul_le_mul hp hx (norm_nonneg _) ((norm_nonneg _).trans hp)
  exact ⟨hp,hb _ (Kernel.tail_norm hk _),hb _ (mean_tail_norm N hk.1 hk.2)⟩

theorem double_growth : ∀ᶠ N : ℕ in atTop, ∀ s t a b : ℝ,
    let k := Kernel.double (shift N s) (shift N t) (shift N a) (shift N b)
    ‖k.residue N‖ ≤ residueCost * (height s t * height a b)^(1/8:ℝ) := by
  filter_upwards [moving_part,eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with N h hN hL
  intro s t a b
  let k := Kernel.double (shift N s) (shift N t) (shift N a) (shift N b)
  have hk : k.Valid := ⟨(shift_pos hN s).le,(shift_pos hN t).le,(shift_pos hN a).le,
    (shift_pos hN b).le⟩
  have hp := h k _ hk (one_le_mul_of_one_le_of_one_le (height_ge s t) (height_ge a b))
    (fun hm => by
      have ha := short_height hL ((le_mul_of_one_le_right (height_pos s t).le
        (height_ge a b)).trans hm)
      have hb := short_height hL ((le_mul_of_one_le_left (height_pos a b).le
        (height_ge s t)).trans hm)
      exact ⟨ha.1,ha.2,hb⟩)
  change ‖k.part N*k.tail (fun p => p ∣ N)‖ ≤ _
  rw [norm_mul,residueCost,mul_right_comm partCost]
  exact mul_le_mul hp (Kernel.tail_norm hk _) (norm_nonneg _) ((norm_nonneg _).trans hp)

end SpectralChen.Mellin
end
end

-- MellinDecay.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Wave Set

structure Decay (f : ℝ → ℂ) : Prop where
  integrable : Integrable f
  bound : ∃ C : ℝ, 0 < C ∧ ∀ s, ‖f s‖ * ‖line s‖^2 ≤ C

lemma Decay.add {f g : ℝ → ℂ} (hf : Decay f) (hg : Decay g) :
    Decay (fun s => f s+g s) := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  obtain ⟨D,hD,hg'⟩ := hg.bound
  refine ⟨hf.integrable.add hg.integrable,C+D,by positivity,fun s => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (sq_nonneg _))
  rw [add_mul]
  exact add_le_add (hf' _) (hg' _)

lemma Decay.scale {f : ℝ → ℂ} (hf : Decay f) (c : ℂ) : Decay (fun s => c * f s) := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  refine ⟨hf.integrable.const_mul _,‖c‖*C+1,by positivity,fun s => ?_⟩
  rw [norm_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hf' _) (norm_nonneg c)).trans (le_add_of_nonneg_right zero_le_one)

theorem ramp_norm (a s : ℝ) : ‖ramp a s‖ * ‖line s‖^2 = Real.exp a := by
  rw [ramp,norm_div,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,line_re,mul_zero,sub_zero,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ (line_norm_pos s).ne')]

lemma ramp_decay (a : ℝ) : Decay (ramp a) :=
  ⟨ramp_integrable a,Real.exp a,Real.exp_pos a,fun s => (ramp_norm a s).le⟩

lemma curve_decay (a : ℝ) : Decay (curve a) := by
  let C := ∫ b in Ioc 0 a, Real.exp b
  have hC : 0 ≤ C := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨curve_integrable a,C+1,by positivity,fun s => ?_⟩
  rw [curve]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (sq_nonneg _))
  rw [← integral_mul_const]
  simp_rw [ramp_norm]
  exact le_add_of_nonneg_right zero_le_one

theorem hatA_decay : Decay hatA := (ramp_decay a).scale _
theorem hatB_decay : Decay hatB := (ramp_decay b).scale _
theorem hatU_decay : Decay hatU := (ramp_decay c).scale _
theorem hatV_decay : Decay hatV :=
  ((((ramp_decay e).scale _).add ((curve_decay e).scale _)).add ((ramp_decay c).scale _)).scale _

end SpectralChen.Mellin
end
end

-- MellinWeighted.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter

lemma split_powers (x : ℝ) (hx : 0 < x) :
    x^(1/8:ℝ)*x^(1/8:ℝ) = x^(-(3/4:ℝ))*x := by
  rw [← Real.rpow_add hx,← Real.rpow_add_one hx.ne']
  norm_num

theorem weighted_zeta {f g : ℝ → ℂ} (hf : Decay f) (hg : Decay g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ s t : ℝ,
      ‖f s*g t*LZ N s t‖ * height s t^(1/8:ℝ) ≤ C * envelope (s,t) := by
  obtain ⟨A,hA,hf'⟩ := hf.bound
  obtain ⟨B,hB,hg'⟩ := hg.bound
  obtain ⟨D,hD,ht⟩ := ratio_vertical
  refine ⟨D*(A*B),by positivity,?_⟩
  filter_upwards [ht] with N hn
  intro s t
  have hp := height_pos s t
  apply le_of_mul_le_mul_right _ hp
  rw [norm_mul,norm_mul]
  calc
    _ = ‖f s‖*‖g t‖*(‖LZ N s t‖*height s t)*height s t^(1/8:ℝ) := by ring
    _ ≤ ‖f s‖*‖g t‖*(D*height s t^(1/8:ℝ)*(‖line s‖^2 * ‖line t‖^2))*
          height s t^(1/8:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn s t)
        (by positivity)) (by positivity)
    _ = D*((‖f s‖*‖line s‖^2)*(‖g t‖*‖line t‖^2))*
          (height s t^(1/8:ℝ)*height s t^(1/8:ℝ)) := by ring
    _ ≤ D*(A*B)*(height s t^(1/8:ℝ)*height s t^(1/8:ℝ)) := by
      gcongr
      · exact hf' s
      · exact hg' t
    _ = _ := by rw [split_powers _ hp,← mul_assoc]; rfl

lemma forced_growth : ∀ᶠ N : ℕ in atTop, 2 ∣ N → ∀ r : ℕ, Squarefree r → r.Coprime N →
    ∀ s t : ℝ, ‖forcedResidue N r (shift N s) (shift N t)‖ ≤
      (residueCost * Real.sqrt smallPrimeConstant) * height s t^(1/8:ℝ) := by
  filter_upwards [single_growth,eventually_gt_atTop 1] with N hh hn
  intro he r hr hc s t
  have hs := (shift_pos hn s).le
  have ht := (shift_pos hn t).le
  have h := forced_norm he hr hc hs ht
  have h₀ : 0 ≤ smallPrimeConstant := by
    unfold smallPrimeConstant
    exact Finset.prod_nonneg (fun _ _ => zero_le_one.trans (le_max_left _ _))
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr.ne_zero
  have h' := h.trans (Real.sqrt_le_sqrt (div_le_self h₀ hr'))
  have hp := (hh s t).1
  have hk : (Kernel.single (shift N s) (shift N t)).Valid := ⟨hs,ht⟩
  rw [forcedResidue,norm_mul,norm_mul,residueCost,mul_right_comm _ (Real.sqrt _),
    mul_right_comm partCost]
  refine mul_le_mul ?_ h' (norm_nonneg _) ?_
  · exact mul_le_mul hp (Kernel.tail_norm hk _) (norm_nonneg _) ((norm_nonneg _).trans hp)
  · exact mul_nonneg ((norm_nonneg _).trans hp) tailConstant_pos.le

end SpectralChen.Mellin
end
end

-- MellinDominated.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory Real
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Four := Plane × Plane
abbrev planar : Measure Plane := volume.prod volume
abbrev fourfold : Measure Four := planar.prod planar

def twice (f : Plane → ℂ) := contour (fun s => contour (fun t => f (s,t)))
def four (f : Four → ℂ) := twice (fun p => twice (fun q => f (p,q)))
def scale₂ := (2*(π:ℂ))*(2*(π:ℂ))

lemma twice_eq {f : Plane → ℂ} (hf : Integrable f planar) :
    twice f = (∫ p, f p ∂planar) / scale₂ := by
  rw [twice,contour,integral_prod f hf,scale₂]
  simp only [contour,integral_div,div_div]

lemma four_eq {f : Four → ℂ} (hf : Integrable f fourfold) :
    four f = (∫ p, f p ∂fourfold) / (scale₂*scale₂) := by
  have he : (fun p => twice (fun q => f (p,q))) =ᵐ[planar]
      fun p => (∫ q, f (p,q) ∂planar)/scale₂ := by
    filter_upwards [hf.prod_right_ae] with p hp
    exact twice_eq hp
  have hi := (hf.integral_prod_left.div_const scale₂).congr he.symm
  rw [four,twice_eq hi,integral_congr_ae he,integral_div,integral_prod f hf,div_div]

variable {ι α : Type*} [MeasurableSpace α] {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

theorem normalized_dct {μ : Measure α} {F : ι → α → ℂ} {f : α → ℂ}
    {bound : α → ℝ} (hb : Integrable bound μ)
    (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (he : ∀ᶠ i in l, ∀ p, ‖F i p‖ ≤ bound p)
    (hl : ∀ p, Tendsto (fun i => F i p) l (𝓝 (f p)))
    (A : (α → ℂ) → ℂ) (d : ℂ)
    (hA : ∀ g, Integrable g μ → A g = (∫ p, g p ∂μ)/d) :
    Tendsto (fun i => A (F i)) l (𝓝 (A f)) := by
  have he' : ∀ᶠ i in l, ∀ᵐ p ∂μ, ‖F i p‖ ≤ bound p :=
    he.mono (fun _ h => .of_forall h)
  have hl' : ∀ᵐ p ∂μ, Tendsto (fun i => F i p) l (𝓝 (f p)) := .of_forall hl
  have ht := tendsto_integral_filter_of_dominated_convergence bound (.of_forall hm) he' hb hl'
  have hm' : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae l hm hl'
  have hf : Integrable f μ := hb.mono' hm' (.of_forall fun p =>
    le_of_tendsto (hl p).norm (he.mono fun _ hi => hi p))
  rw [hA f hf]
  apply (ht.div_const d).congr'
  filter_upwards [he'] with i he
  exact (hA _ (hb.mono' (hm i) he)).symm

theorem twice_dct {F : ι → Plane → ℂ} {f : Plane → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (F i) planar)
    (he : ∃ C : ℝ, ∀ᶠ i in l, ∀ p, ‖F i p‖ ≤ C * envelope p)
    (hl : ∀ p, Tendsto (fun i => F i p) l (𝓝 (f p))) :
    Tendsto (fun i => twice (F i)) l (𝓝 (twice f)) := by
  obtain ⟨C,hC⟩ := he
  exact normalized_dct (envelope_integrable.const_mul C) hm hC hl twice scale₂
    (fun _ => twice_eq)

theorem four_dct {F : ι → Four → ℂ} {f : Four → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (F i) fourfold)
    (he : ∃ C : ℝ, ∀ᶠ i in l, ∀ p, ‖F i p‖ ≤ C * (envelope p.1 * envelope p.2))
    (hl : ∀ p, Tendsto (fun i => F i p) l (𝓝 (f p))) :
    Tendsto (fun i => four (F i)) l (𝓝 (four f)) := by
  obtain ⟨C,hC⟩ := he
  exact normalized_dct ((envelope_integrable.mul_prod envelope_integrable).const_mul C)
    hm hC hl four (scale₂*scale₂) (fun _ => four_eq)

lemma twice_mul (c : ℂ) (f : Plane → ℂ) : twice (fun p => c*f p) = c*twice f := by
  simp_rw [twice,contour_mul c]

lemma four_mul (c : ℂ) (f : Four → ℂ) : four (fun p => c*f p) = c*four f := by
  simp_rw [four,twice_mul c]

lemma four_split (f g : Plane → ℂ) :
    four (fun p => f p.1*g p.2) = twice f * twice g := by
  rw [four]
  simp_rw [twice_mul]
  rw [mul_comm,← twice_mul]
  congr 1
  funext p
  exact mul_comm _ _

end SpectralChen.Mellin
end
end

-- MellinMeasurable.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory

def M₀ (N : ℕ) (p : Plane) :=
  (Real.log N:ℂ)*K₀ N (shift N p.1) (shift N p.2)

def M₁ (N : ℕ) (p : Plane) :=
  (Real.log N:ℂ)*K₁ N (shift N p.1) (shift N p.2)/singularSeries N

def MStar (N r : ℕ) (p : Plane) :=
  (Real.log N:ℂ)*KStar N r (shift N p.1) (shift N p.2)/singularSeries N

def M₂ (N : ℕ) (p : Four) := (Real.log N:ℂ)^2 *
  K₂ N (shift N p.1.1) (shift N p.1.2) (shift N p.2.1) (shift N p.2.2)/singularSeries N

lemma measurable_M₀ (N : ℕ) : StronglyMeasurable (M₀ N) := by
  have h : StronglyMeasurable (fun p : Plane => ∏' q, raw₀ N (shift N p.1) (shift N p.2) q) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Plane) => raw₀ N (shift N p.1) (shift N p.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    unfold raw₀ Bp B phase shift line
    split <;> fun_prop (disch := simp [q.prop.ne_zero])
  exact stronglyMeasurable_const.mul (stronglyMeasurable_const.mul h)

lemma measurable_M₁ (N : ℕ) : StronglyMeasurable (M₁ N) := by
  have h : StronglyMeasurable (fun p : Plane => K₁ N (shift N p.1) (shift N p.2)) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Plane) => raw₁ N (shift N p.1) (shift N p.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    unfold raw₁ Bp B phase shift line
    split <;> fun_prop
  exact (stronglyMeasurable_const.mul h).mul (stronglyMeasurable_const
    (b := (singularSeries N : ℂ)⁻¹))

lemma measurable_MStar (N r : ℕ) : StronglyMeasurable (MStar N r) := by
  have h : StronglyMeasurable (fun p : Plane => KStar N r (shift N p.1) (shift N p.2)) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Plane) => rawStar N r (shift N p.1) (shift N p.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    by_cases hr : q.val ∣ r <;> by_cases hn : q.val ∣ N <;>
      simp only [rawStar,raw₁,hr,hn,ite_true,ite_false,Bp,B,phase,shift,line] <;> fun_prop
  exact (stronglyMeasurable_const.mul h).mul (stronglyMeasurable_const
    (b := (singularSeries N : ℂ)⁻¹))

lemma measurable_M₂ (N : ℕ) : StronglyMeasurable (M₂ N) := by
  have h : StronglyMeasurable (fun p : Four => ∏' q, raw₂ N (shift N p.1.1)
      (shift N p.1.2) (shift N p.2.1) (shift N p.2.2) q) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Four) => raw₂ N (shift N p.1.1)
      (shift N p.1.2) (shift N p.2.1) (shift N p.2.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    unfold raw₂ Bp B phase shift line
    split <;> fun_prop
  exact (stronglyMeasurable_const.mul (stronglyMeasurable_const.mul h)).mul
    (stronglyMeasurable_const (b := (singularSeries N : ℂ)⁻¹))

def weight (f g : ℝ → ℂ) (p : Plane) := f p.1*g p.2

theorem weight_measurable {f g : ℝ → ℂ} (hf : Decay f) (hg : Decay g) :
    AEStronglyMeasurable (weight f g) planar :=
  (hf.integrable.mul_prod hg.integrable).aestronglyMeasurable

end SpectralChen.Mellin
end
end

-- MellinConvergence.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {n r : ι → ℕ}
  {f g u v : ℝ → ℂ} {m k : ℂ}

lemma weighted_limit (hf : Decay f) (hg : Decay g) (h : Tendsto n l atTop)
    {M : ι → Plane → ℂ} (hm : ∀ i, StronglyMeasurable (M i))
    (hb : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in l, ∀ s t : ℝ, ∃ z : ℂ,
      M i (s,t) = LZ (n i) s t * z ∧ ‖z‖ ≤ D * (height s t)^(1/8:ℝ))
    {a : Plane → ℂ} (hl : ∀ p, Tendsto (fun i => M i p) l (𝓝 (a p))) :
    Tendsto (fun i => twice (fun p => weight f g p * M i p)) l
      (𝓝 (twice (fun p => weight f g p * a p))) := by
  obtain ⟨C,_,hc⟩ := weighted_zeta hf hg
  obtain ⟨D,hd,hb'⟩ := hb
  apply twice_dct
  · exact fun i => (weight_measurable hf hg).mul (hm i).aestronglyMeasurable
  · refine ⟨D*C,?_⟩
    filter_upwards [h.eventually hc,hb'] with i hi hi'
    rintro ⟨s,t⟩
    obtain ⟨z,hz,hz'⟩ := hi' s t
    rw [hz,← mul_assoc,norm_mul]
    apply (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)).trans
    rw [mul_left_comm,mul_assoc D C]
    exact mul_le_mul_of_nonneg_left (hi s t) hd
  · exact fun p => (hl p).const_mul _

lemma pull_two (c : ℂ) (F : Plane → ℂ) :
    twice (fun p => weight f g p * (c * F p)) =
      c * contour (fun s => contour (fun t => f s * g t * F (s,t))) := by
  rw [← show twice (fun p => weight f g p * F p) =
    contour (fun s => contour (fun t => f s * g t * F (s,t))) from rfl,← twice_mul]
  exact congrArg twice (funext fun _ => mul_left_comm _ _ _)

theorem I₀_limit (hf : Decay f) (hg : Decay g) (hp : Pair f g m) (h : Tendsto n l atTop) :
    Tendsto (fun i => (Real.log (n i):ℂ) * I₀ f g (n i)) l (𝓝 m) := by
  have hh := weighted_limit hf hg h (M := fun i => M₀ (n i)) (fun _ => measurable_M₀ _)
    (a := fun p => form p.1 p.2) (by
      refine ⟨residueCost,residueCost_pos.le,?_⟩
      filter_upwards [h.eventually single_growth,h.eventually (eventually_gt_atTop 1)] with i hi hn
      intro s t
      refine ⟨_,?_,(hi s t).2.2⟩
      rw [M₀,K₀_eq (by omega) (shift_pos hn s) (shift_pos hn t),LZ]
      ring) (fun p => K₀_limit h p.1 p.2)
  rw [show twice (fun p => weight f g p * form p.1 p.2) = m from hp.eval] at hh
  exact hh.congr (fun i => pull_two (f := f) (g := g) (Real.log (n i)) (fun p => K₀ (n i) (shift (n i) p.1) (shift (n i) p.2)))

lemma pull_div (c d : ℂ) (F : Plane → ℂ) :
    twice (fun p => weight f g p * (c * F p/d)) =
      c * contour (fun s => contour (fun t => f s * g t * F (s,t))) / d := by
  rw [mul_div_right_comm,← pull_two (f := f) (g := g) _ F]
  apply congrArg twice
  funext p
  ring

theorem I₁_limit (hf : Decay f) (hg : Decay g) (hp : Pair f g m)
    (h : Tendsto n l atTop) (he : ∀ᶠ i in l, 2 ∣ n i) :
    Tendsto (fun i => (Real.log (n i):ℂ) * I₁ f g (n i)/singularSeries (n i)) l (𝓝 m) := by
  have hh := weighted_limit hf hg h (M := fun i => M₁ (n i)) (fun _ => measurable_M₁ _)
    (a := fun p => form p.1 p.2) (by
      refine ⟨residueCost,residueCost_pos.le,?_⟩
      filter_upwards [h.eventually single_growth,h.eventually (eventually_gt_atTop 1),he]
        with i hi hn he'
      intro s t
      refine ⟨_,?_,(hi s t).2.1⟩
      rw [M₁,K₁_eq (by omega) he' (shift_pos hn s) (shift_pos hn t),LZ,
        ← mul_assoc _ _ (singularSeries _ : ℂ),mul_div_cancel_right₀ _ (series_ne _)]
      ring) (fun p => K₁_limit h he p.1 p.2)
  rw [show twice (fun p => weight f g p * form p.1 p.2) = m from hp.eval] at hh
  exact hh.congr (fun i => pull_div (f := f) (g := g) (Real.log (n i)) (singularSeries (n i)) (fun p => K₁ (n i) (shift (n i) p.1) (shift (n i) p.2)))

theorem IStar_limit (hf : Decay f) (hg : Decay g) (h : Tendsto n l atTop)
    (hr : Tendsto r l atTop)
    (he : ∀ᶠ i in l, 2 ∣ n i ∧ Squarefree (r i) ∧ (r i).Coprime (n i)) :
    Tendsto (fun i => (Real.log (n i):ℂ) * IStar f g (n i) (r i)/singularSeries (n i))
      l (𝓝 0) := by
  have hh := weighted_limit hf hg h (M := fun i => MStar (n i) (r i))
    (fun _ => measurable_MStar _ _) (a := fun _ => 0) (by
      refine ⟨_,mul_nonneg residueCost_pos.le (Real.sqrt_nonneg smallPrimeConstant),?_⟩
      filter_upwards [h.eventually forced_growth,h.eventually (eventually_gt_atTop 1),he]
        with i hi hn he'
      intro s t
      refine ⟨_,?_,hi he'.1 _ he'.2.1 he'.2.2 s t⟩
      rw [MStar,KStar,(forced_product (by omega) he'.1 he'.2.1.ne_zero he'.2.2
        (shift_pos hn s) (shift_pos hn t)).tprod_eq,LZ,← mul_assoc _ _ (singularSeries _ : ℂ),
        mul_div_cancel_right₀ _ (series_ne _)]
      ring) (fun p => KStar_limit h hr he p.1 p.2)
  rw [show twice (fun p => weight f g p * 0) = 0 by simp [twice,contour]] at hh
  exact hh.congr (fun i => pull_div (f := f) (g := g) (Real.log (n i)) (singularSeries (n i))
    (fun p => KStar (n i) (r i) (shift (n i) p.1) (shift (n i) p.2)))

end SpectralChen.Mellin
end
end

-- MellinFour.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory
open scoped Topology

def twiceWeight (f g u v : ℝ → ℂ) (p : Four) :=
  weight f g p.1 * weight u v p.2

lemma M₂_weight {f g u v : ℝ → ℂ} (hf : Decay f) (hg : Decay g) (hu : Decay u) (hv : Decay v) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, 2 ∣ N → ∀ p : Four,
      ‖twiceWeight f g u v p * M₂ N p‖ ≤ C * (envelope p.1 * envelope p.2) := by
  obtain ⟨A,ha,ha'⟩ := weighted_zeta hf hg
  obtain ⟨B,hb,hb'⟩ := weighted_zeta hu hv
  refine ⟨residueCost*(A*B),?_⟩
  filter_upwards [ha',hb',double_growth,eventually_gt_atTop 1] with N haN hbN hr hn
  rintro he ⟨⟨s,t⟩,a,b⟩
  let k := Kernel.double (shift N s) (shift N t) (shift N a) (shift N b)
  have heq : twiceWeight f g u v ((s,t),(a,b)) * M₂ N ((s,t),(a,b)) =
      k.residue N * ((f s*g t*LZ N s t)*(u a*v b*LZ N a b)) := by
    change f s*g t*(u a*v b) * ((Real.log N:ℂ)^2 *
      K₂ N (shift N s) (shift N t) (shift N a) (shift N b)/singularSeries N) = _
    rw [K₂_eq (by omega) he (shift_pos hn s) (shift_pos hn t) (shift_pos hn a) (shift_pos hn b),
      ← mul_assoc _ _ (singularSeries _ : ℂ),mul_div_cancel_right₀ _ (series_ne _)]
    unfold k LZ
    ring
  rw [heq,norm_mul,norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (hr s t a b) (by positivity))
  rw [Real.mul_rpow (height_pos _ _).le (height_pos _ _).le]
  have h := mul_le_mul (haN s t) (hbN a b)
    (by have := height_pos a b; positivity) ((by have := height_pos s t; positivity :
      0 ≤ ‖f s*g t*LZ N s t‖ * height s t^(1/8:ℝ)).trans (haN s t))
  apply le_trans _ ((mul_le_mul_of_nonneg_left h residueCost_pos.le).trans ?_)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

theorem I₂_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {n : ι → ℕ} {f g u v : ℝ → ℂ} {m k : ℂ} (hf : Decay f) (hg : Decay g)
    (hu : Decay u) (hv : Decay v) (hp : Pair f g m) (hq : Pair u v k)
    (h : Tendsto n l atTop) (he : ∀ᶠ i in l, 2 ∣ n i) :
    Tendsto (fun i => (Real.log (n i):ℂ)^2 * I₂ f g u v (n i)/singularSeries (n i))
      l (𝓝 (m*k)) := by
  let F := fun i p => twiceWeight f g u v p * M₂ (n i) p
  let P := fun p : Plane => weight f g p * form p.1 p.2
  let Q := fun p : Plane => weight u v p * form p.1 p.2
  have hh : Tendsto (fun i => four (F i)) l (𝓝 (four (fun p => P p.1*Q p.2))) := by
    apply four_dct
    · intro i
      exact ((weight_measurable hf hg).comp_fst.mul
        (weight_measurable hu hv).comp_snd).mul (measurable_M₂ _).aestronglyMeasurable
    · obtain ⟨C,hC⟩ := M₂_weight hf hg hu hv
      exact ⟨C,(he.and (h.eventually hC)).mono fun _ hi => hi.2 hi.1⟩
    · intro p
      have ht := (K₂_limit h he p.1.1 p.1.2 p.2.1 p.2.2).const_mul (twiceWeight f g u v p)
      rw [show P p.1*Q p.2 = twiceWeight f g u v p *
        (form p.1.1 p.1.2 * form p.2.1 p.2.2) by unfold P Q twiceWeight; ring]
      exact ht
  rw [four_split P Q,show twice P = m from hp.eval,show twice Q = k from hq.eval] at hh
  apply hh.congr
  intro i
  let G := fun p : Four => twiceWeight f g u v p * K₂ (n i)
    (shift (n i) p.1.1) (shift (n i) p.1.2) (shift (n i) p.2.1) (shift (n i) p.2.2)
  change four (F i) = (Real.log (n i):ℂ)^2 * four G / singularSeries (n i)
  rw [mul_div_right_comm,← four_mul]
  apply congrArg four
  funext p
  unfold F G M₂
  ring

end SpectralChen.Mellin
end
end
