import Conjectures.Goldbach.ZwsSharp.MellinLimit
import Conjectures.Goldbach.ZwsSharp.MellinMajorant
import Conjectures.Goldbach.ZwsSharp.MellinMean
import Conjectures.Goldbach.ZwsSharp.MellinPair
import Mathlib.Data.Nat.Squarefree

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: MellinForced, MellinIntegrals, MellinGrowth, MellinDecay. Grouped and scoped for this proof. -/
/- MellinForced.lean -/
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


/- MellinIntegrals.lean -/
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


/- MellinGrowth.lean -/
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


/- MellinDecay.lean -/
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
