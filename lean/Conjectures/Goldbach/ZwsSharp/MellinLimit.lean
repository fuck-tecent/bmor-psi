import Conjectures.Goldbach.ZwsSharp.MellinPhase
import Conjectures.Goldbach.ZwsSharp.MellinRaw
import Mathlib.Analysis.Complex.ExponentialBounds

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: MellinMertens, MellinVertical, MellinLimit. Grouped and scoped for this proof. -/
/- MellinMertens.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def damp (a : ℝ) (p : ℕ) := (1/(p:ℝ))*Real.exp (-Real.log p*a)

theorem damp_nonneg (a : ℝ) (p : ℕ) : 0 ≤ damp a p := by
  unfold damp; positivity

lemma damp_prime {a : ℝ} (ha : 0 < a) (p : Nat.Primes) :
    Real.exp (damp a p) ≤ ‖(1-(p:ℂ)^(-(1+(a:ℂ))))⁻¹‖ := by
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast p.prop.two_le
  have h₁ : damp a p ≤ 1/2 := by
    unfold damp
    apply le_trans _ (one_div_le_one_div_of_le (by norm_num) hp)
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff,neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (Real.log_natCast_nonneg _) ha.le)
  have he : (p:ℂ)^(-(1+(a:ℂ))) = (damp a p : ℂ) := by
    rw [phase_shift p.prop.pos,phase,damp]
    push_cast
    rfl
  rw [he,norm_inv,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  have hd : 0 < 1-damp a p := by linarith
  rw [← Real.exp_log (inv_pos.mpr hd),Real.exp_le_exp,Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos hd]

theorem damp_sum {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ p ∈ N.primeFactors, damp a p ≤ Real.log ‖riemannZeta (1+(a:ℂ))‖ := by
  let f : {p // p ∈ N.primeFactors} → Nat.Primes :=
    fun i => ⟨i.val,Nat.prime_of_mem_primeFactors i.property⟩
  have hf : Function.Injective f := fun i j hij => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) hij)
  let U := N.primeFactors.attach.image f
  have hu : ∑ p ∈ N.primeFactors, damp a p = ∑ p ∈ U, damp a p := by
    rw [Finset.sum_image hf.injOn]
    exact (Finset.sum_attach _ _).symm
  have ha' : 1 < (1+(a:ℂ)).re := by simpa using ha
  apply (Real.le_log_iff_exp_le (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re ha'))).mpr
  rw [hu]
  have ht := Tendsto.norm (riemannZeta_eulerProduct_hasProd ha')
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop U] with V hV
  apply le_trans (Real.exp_le_exp.mpr
    (Finset.sum_le_sum_of_subset_of_nonneg (show U ⊆ V from hV)
      (fun p _ _ => damp_nonneg a p)))
  rw [Real.exp_sum,norm_prod]
  exact Finset.prod_le_prod₀ (by intros; positivity) (fun p _ => damp_prime ha p)

lemma split_recip {L : ℝ} (hL : 1 < L) {p : ℕ} (hp : 2 ≤ p) :
    1/(p:ℝ) ≤ 3*damp (1/Real.log L) p + Real.log p / (Real.log 2*L) := by
  have hl := Real.log_pos hL
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp' : 0 < (p:ℝ) := by linarith
  rcases le_total (p:ℝ) L with h|h
  · apply le_add_of_le_of_nonneg _ (div_nonneg (Real.log_natCast_nonneg _) (by positivity))
    have he : Real.exp (-1) ≤ Real.exp (-Real.log p*(1/Real.log L)) := by
      rw [Real.exp_le_exp,neg_mul,← div_eq_mul_one_div,neg_le_neg_iff]
      exact (div_le_one hl).mpr (Real.log_le_log hp' h)
    rw [Real.exp_neg] at he
    have h3 := (one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le)
    rw [one_div (Real.exp 1)] at h3
    have h4 := le_trans h3 he
    unfold damp
    calc
      _ = 3*(1/(p:ℝ)*(1/3)) := by ring
      _ ≤ _ := by gcongr
  · apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (damp_nonneg _ _))
    apply le_trans (one_div_le_one_div_of_le (by linarith : 0 < L) h)
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((one_le_div h2).mpr
      (Real.log_le_log (by norm_num) ht)) (by linarith)

theorem reciprocal_sum {N : ℕ} (hN : 0 < N) (hL : 1 < Real.log N) :
    ∑ p ∈ N.primeFactors, 1/(p:ℝ) ≤
      3*Real.log ‖riemannZeta (1+((1/Real.log (Real.log N):ℝ):ℂ))‖ + 1 / Real.log 2 := by
  have hl := Real.log_pos hL
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply le_trans (Finset.sum_le_sum (fun p hp =>
    split_recip hL (Nat.prime_of_mem_primeFactors hp).two_le))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
  refine add_le_add (mul_le_mul_of_nonneg_left (damp_sum (by positivity) N) (by norm_num)) ?_
  have hh : 0 < Real.log N := by linarith
  apply le_trans (div_le_div_of_nonneg_right (log_budget hN)
    (show 0 ≤ Real.log 2 * Real.log N by positivity))
  exact le_of_eq (by field_simp)

lemma zeta_upper : ∀ᶠ L : ℝ in atTop,
    ‖riemannZeta (1+((1/Real.log L:ℝ):ℂ))‖ ≤ 2*Real.log L := by
  have hl : ∀ᶠ L : ℝ in atTop, 0 < Real.log L :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)
  have ht : Tendsto (fun L : ℝ => ((1/Real.log L:ℝ):ℂ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).div_atTop Real.tendsto_log_atTop |>.ofReal
  have hh := pole_limit ht (by
    filter_upwards [hl] with L hL
    exact_mod_cast (by positivity : (1:ℝ)/Real.log L ≠ 0))
  filter_upwards [hl,hh.norm.eventually (gt_mem_nhds (by simp : ‖(1:ℂ)‖ < 2))] with L hl hh
  rw [pole,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    one_div,inv_mul_eq_div] at hh
  simpa only [one_div] using ((div_lt_iff₀ hl).mp hh).le

theorem reciprocal_sum_bound : ∀ᶠ N : ℕ in atTop,
    ∑ p ∈ N.primeFactors, 1/(p:ℝ) ≤
      3*Real.log (2*Real.log (Real.log N)) + 1 / Real.log 2 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 1),
    ht.eventually zeta_upper] with N hN hL hz
  change 1 < Real.log N at hL
  apply (reciprocal_sum hN hL).trans
  have hn : 1 < (1+((1/Real.log (Real.log N):ℝ):ℂ)).re := by
    simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,lt_add_iff_pos_right]
    exact one_div_pos.mpr (Real.log_pos hL)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.log_le_log (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hn)) hz)
    (by norm_num)) le_rfl

end SpectralChen.Mellin
end
end


/- MellinVertical.lean -/
section
noncomputable section
namespace SpectralChen.Mellin.Kernel
open Filter
open scoped Topology

lemma prod_norm {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ ≤ Real.exp (∑ i ∈ s, ‖f i-1‖) := by
  have h := s.norm_prod_one_add_sub_one_le (fun i => f i - 1)
  simp only [add_sub_cancel] at h
  have ht := norm_sub_norm_le (∏ i ∈ s, f i) (1:ℂ)
  rw [norm_one] at ht
  linarith

def tailConstant := Real.exp (∑' p, major p)

theorem tail_norm {k : Kernel} (h : k.Valid) (skipPrime : ℕ → Prop) :
    ‖k.tail skipPrime‖ ≤ tailConstant := by
  apply le_of_tendsto (Tendsto.norm (term_multipliable h skipPrime).hasProd)
  filter_upwards with s
  apply (prod_norm s _).trans
  exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun p _ => term_bound h skipPrime p).trans
    (major_summable.sum_le_tsum s (by intros; unfold major; positivity)))

lemma part_norm {k : Kernel} (h : k.Valid) (N : ℕ) :
    ‖k.part N‖ ≤ Real.exp (256*(∑ p ∈ N.primeFactors, 1/(p:ℝ))) := by
  apply (prod_norm N.primeFactors _).trans
  apply Real.exp_le_exp.mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have ht := (Nat.prime_of_mem_primeFactors hp).two_le
  apply (excluded_delta h ht).trans
  apply le_trans (mul_le_mul_of_nonneg_left (weight_bound h ht) (by positivity))
  exact le_of_eq (by ring)

def lineBound (N : ℕ) :=
  Real.exp (256/Real.log 2) * (2*Real.log (Real.log N))^768

theorem part_vertical : ∀ᶠ N : ℕ in atTop, ∀ k : Kernel, k.Valid →
    ‖k.part N‖ ≤ lineBound N := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [reciprocal_sum_bound,ht.eventually (eventually_gt_atTop 1)] with N hn hN
  intro k hk
  change 1 < Real.log N at hN
  have h : 0 < 2*Real.log (Real.log N) := mul_pos (by norm_num) (Real.log_pos hN)
  apply (part_norm hk N).trans
  apply le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn (by norm_num)))
  rw [lineBound,show 256*(3*Real.log (2*Real.log (Real.log N))+1/Real.log 2) =
    256/Real.log 2+(768:ℕ)*Real.log (2*Real.log (Real.log N)) by push_cast; ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log h]

theorem residue_vertical : ∀ᶠ N : ℕ in atTop, ∀ k : Kernel, k.Valid →
    ‖k.residue N‖ ≤ lineBound N * tailConstant := by
  filter_upwards [part_vertical] with N hN
  intro k hk
  rw [residue,norm_mul]
  exact mul_le_mul (hN k hk) (tail_norm hk _) (norm_nonneg _)
    ((norm_nonneg _).trans (hN k hk))

end SpectralChen.Mellin.Kernel
end
end


/- MellinLimit.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def line (s : ℝ) : ℂ := 1+s*Complex.I
def shift (N : ℕ) (s : ℝ) := line s / (Real.log N : ℂ)
def form (s t : ℝ) := line s*line t/(line s+line t)

lemma line_ne (s : ℝ) : line s ≠ 0 := by
  intro h
  simpa [line] using congrArg Complex.re h

lemma line_add_ne (s t : ℝ) : line s+line t ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num [line] at hh

lemma shift_pos {N : ℕ} (hN : 1 < N) (s : ℝ) : 0 < (shift N s).re := by
  have hn := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  rw [shift,Complex.div_ofReal_re]
  simp [line,hn]

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}

lemma shift_small (h : Tendsto N l atTop) (s : ℝ) :
    ∀ᶠ i in l, Central (Real.log (N i)) (shift (N i) s) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (|s|^2))] with i hi hs
  exact center_line hi ((Real.le_sqrt (abs_nonneg _) (Real.log_natCast_nonneg _)).mpr hs)

theorem shift_Z (h : Tendsto N l atTop) (s t : ℝ) :
    Tendsto (fun i => (Real.log (N i) : ℂ)*Z (shift (N i) s) (shift (N i) t)) l
      (𝓝 (form s t)) :=
  center (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h))
    (line_ne s) (line_ne t) (line_add_ne s t)

lemma series_ne (n : ℕ) : (singularSeries n : ℂ) ≠ 0 := by
  exact_mod_cast (singularSeries_pos n).ne'

theorem K₁_limit (h : Tendsto N l atTop) (he : ∀ᶠ i in l, 2 ∣ N i) (s t : ℝ) :
    Tendsto (fun i => (Real.log (N i) : ℂ)*K₁ (N i) (shift (N i) s) (shift (N i) t) /
      singularSeries (N i)) l (𝓝 (form s t)) := by
  have hr := Kernel.residue_limit (K := fun i => .single (shift (N i) s) (shift (N i) t))
    h ((shift_small h s).and (shift_small h t))
  have ht := hr.mul (shift_Z h s t)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [he,h.eventually (eventually_gt_atTop 1)] with i hi hn
  rw [K₁_eq (by omega) hi (shift_pos hn s) (shift_pos hn t),← mul_assoc _ _ (singularSeries _ : ℂ),
    mul_div_cancel_right₀ _ (series_ne _)]
  ring

theorem K₂_limit (h : Tendsto N l atTop) (he : ∀ᶠ i in l, 2 ∣ N i) (s t a b : ℝ) :
    Tendsto (fun i => (Real.log (N i) : ℂ)^2 *
      K₂ (N i) (shift (N i) s) (shift (N i) t) (shift (N i) a) (shift (N i) b) /
      singularSeries (N i)) l (𝓝 (form s t * form a b)) := by
  have hr := Kernel.residue_limit (K := fun i => .double (shift (N i) s) (shift (N i) t)
    (shift (N i) a) (shift (N i) b)) h ((shift_small h s).and ((shift_small h t).and
    ((shift_small h a).and (shift_small h b))))
  have ht := hr.mul ((shift_Z h s t).mul (shift_Z h a b))
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [he,h.eventually (eventually_gt_atTop 1)] with i hi hn
  rw [K₂_eq (by omega) hi (shift_pos hn s) (shift_pos hn t) (shift_pos hn a) (shift_pos hn b),
    ← mul_assoc _ _ (singularSeries _ : ℂ),mul_div_cancel_right₀ _ (series_ne _)]
  ring

end SpectralChen.Mellin
end
end
