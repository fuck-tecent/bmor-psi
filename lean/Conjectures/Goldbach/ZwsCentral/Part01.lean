import Conjectures.Goldbach.ZwsCentral.Part00
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Data.Nat.Totient

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- MellinRaw.lean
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

-- MellinMertens.lean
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

-- MellinVertical.lean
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

-- MellinLimit.lean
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

-- MellinHalf.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real
open scoped FourierTransform Convolution

def half (z : ℂ) : ℝ → ℂ := (Ioi (0:ℝ)).indicator
  (fun x => Complex.exp ((-(1+z))*x))

def conv (z : ℂ) := half z ⋆[ContinuousLinearMap.mul ℂ ℂ] half 0

def response (z : ℂ) (x : ℝ) :=
  ∫ t in (0:ℝ)..max x 0, Complex.exp (-z*t)

lemma response_zero (x : ℝ) : response 0 x = (max x 0 : ℝ) := by
  simp [response]

lemma response_ne {z : ℂ} (hz : z ≠ 0) (x : ℝ) :
    response z x = (1-Complex.exp (-z*(max x 0 : ℝ)))/z := by
  rw [response,integral_exp_mul_complex (neg_ne_zero.mpr hz)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  ring

lemma continuous_response (z : ℂ) : Continuous (response z) := by
  by_cases hz : z = 0
  · subst z
    simp_rw [show response 0 = fun x => ((max x 0 : ℝ):ℂ) from funext response_zero]
    fun_prop
  · rw [show response z = _ from funext (response_ne hz)]
    fun_prop

lemma conv_value (z : ℂ) (x : ℝ) : conv z x = Complex.exp (-x:ℂ) * response z x := by
  rw [conv,convolution_def,response,intervalIntegral.integral_of_le (le_max_right _ _),
    integral_Ioc_eq_integral_Ioo,← integral_const_mul,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ContinuousLinearMap.mul_apply',half,indicator,Ioi,mem_ofPred_eq,mem_Ioo]
  by_cases ht : 0 < t
  · by_cases hx : t < x
    · simp only [ht,sub_pos.mpr hx,lt_max_of_lt_left hx,and_self,ite_true,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · have hm : ¬ t < max x 0 := not_lt.mpr (max_le (not_lt.mp hx) ht.le)
      simp [ht,hm,sub_pos,hx]
  · simp [ht]

lemma continuous_conv (z : ℂ) : Continuous (conv z) := by
  rw [show conv z = _ from funext (conv_value z)]
  have := continuous_response z
  fun_prop

lemma half_integrable {z : ℂ} (hz : 0 ≤ z.re) : Integrable (half z) := by
  rw [half,integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_mul_complex_Ioi (by simp; linarith) _

lemma conv_integrable {z : ℂ} (hz : 0 ≤ z.re) : Integrable (conv z) :=
  (half_integrable hz).integrable_convolution _ (half_integrable (by simp))

lemma line_re (s : ℝ) : (line s).re = 1 := by simp [line]
lemma line_im (s : ℝ) : (line s).im = s := by simp [line]

lemma half_fourier {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) :
    𝓕 (half z) s = (line (2*π*s)+z)⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hn : (-(line (2*π*s)+z)).re < 0 := by
    rw [Complex.neg_re,Complex.add_re,line_re]; linarith
  calc
    _ = ∫ x : ℝ in Ioi 0, Complex.exp (-(line (2*π*s)+z)*x) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : 0 < x
      · simp only [half,indicator_of_mem (show x ∈ Ioi 0 from hx),smul_eq_mul,
          ← Complex.exp_add,line]
        congr 1
        push_cast
        ring
      · simp [half,indicator,hx]
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi hn,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
        neg_div_neg_eq,one_div]

lemma conv_fourier {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) :
    𝓕 (conv z) s = (line (2*π*s)+z)⁻¹ * (line (2*π*s))⁻¹ := by
  have h₀ : 0 ≤ (0:ℂ).re := by simp
  rw [conv,Real.fourier_mul_convolution_eq (half_integrable hz) (half_integrable h₀),
    half_fourier hz,half_fourier h₀,add_zero]


lemma inv_sq_shift {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) :
    ‖(line s+z)⁻¹‖^2 ≤ (1+(s+z.im)^2)⁻¹ := by
  rw [norm_inv,inv_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,line_re,line_im]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

lemma line_shift_ne {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) : line s+z ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  rw [Complex.add_re,line_re,Complex.zero_re] at hr
  linarith

lemma pole_pair_integrable {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun s => (line s+z)⁻¹ * (line s)⁻¹) := by
  have hm : Continuous (fun s => (line s+z)⁻¹ * (line s)⁻¹) := by
    have h : Continuous line := by unfold line; fun_prop
    exact ((h.add continuous_const).inv₀ (line_shift_ne hz)).mul (h.inv₀ line_ne)
  refine ((integrable_inv_one_add_sq.comp_add_right z.im).add integrable_inv_one_add_sq).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_mul]
  have h := inv_sq_shift hz s
  have h' : ‖(line s)⁻¹‖^2 ≤ (1+s^2)⁻¹ := by
    simpa using inv_sq_shift (z := 0) (by simp) s
  change _ ≤ (1+(s+z.im)^2)⁻¹+(1+s^2)⁻¹
  nlinarith [sq_nonneg (‖(line s+z)⁻¹‖-‖(line s)⁻¹‖)]

lemma conv_transform_integrable {z : ℂ} (hz : 0 ≤ z.re) : Integrable (𝓕 (conv z)) := by
  rw [show 𝓕 (conv z) = _ from funext (conv_fourier hz)]
  exact (pole_pair_integrable hz).comp_mul_left' (by positivity : 2*π ≠ 0)

end SpectralChen.Mellin
end
end

-- MellinInverse.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real
open scoped FourierTransform

def contour (f : ℝ → ℂ) := (∫ s : ℝ, f s) / (2 * (π:ℂ))

lemma contour_rescale (f : ℝ → ℂ) : contour f = ∫ s : ℝ, f (2*π*s) := by
  rw [contour,Measure.integral_comp_mul_left,abs_of_pos (by positivity),Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]

lemma contour_mul (c : ℂ) (f : ℝ → ℂ) : contour (fun s => c*f s) = c*contour f := by
  rw [contour,contour,integral_const_mul,mul_div_assoc]

lemma contour_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    contour (fun s => f s-g s) = contour f-contour g := by
  rw [contour,contour,contour,integral_sub hf hg,sub_div]

def wave (z : ℂ) (x s : ℝ) :=
  Complex.exp (line s*x) * ((line s+z)⁻¹ * (line s)⁻¹)

lemma wave_integrable {z : ℂ} (hz : 0 ≤ z.re) (x : ℝ) : Integrable (wave z x) := by
  have hc : Continuous line := by unfold line; fun_prop
  have hm : Continuous (wave z x) := by
    unfold wave
    exact (hc.mul continuous_const).cexp.mul
      (((hc.add continuous_const).inv₀ (line_shift_ne hz)).mul (hc.inv₀ line_ne))
  apply ((pole_pair_integrable hz).norm.const_mul (Real.exp x)).mono' hm.aestronglyMeasurable
  filter_upwards with s
  rw [wave,norm_mul,Complex.norm_exp,Complex.mul_re,line_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,one_mul]

theorem contour_wave {z : ℂ} (hz : 0 ≤ z.re) (x : ℝ) :
    contour (wave z x) = response z x := by
  have h := (conv_integrable hz).fourierInv_fourier_eq
    (conv_transform_integrable hz) (continuous_conv z).continuousAt (v := x)
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,conv_value] at h
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-(x:ℂ)))
  rw [← h,contour_rescale,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [wave,conv_fourier hz,smul_eq_mul,← mul_assoc,← Complex.exp_add]
  congr 2
  unfold line
  push_cast
  ring

def ramp (a s : ℝ) := Complex.exp (line s * a) / (line s)^2

theorem wave_zero (a : ℝ) : wave 0 a = ramp a := by
  funext s
  simp [wave,ramp,div_eq_mul_inv,pow_two]

theorem ramp_integrable (a : ℝ) : Integrable (ramp a) := by
  rw [← wave_zero]
  exact wave_integrable (by simp) a

theorem contour_ramp (a : ℝ) : contour (ramp a) = (max a 0 : ℝ) := by
  rw [← wave_zero,contour_wave (by simp),response_zero]

theorem ramp_inverse (a x : ℝ) :
    contour (fun s => ramp a s * Complex.exp (-(line s)*x)) = (max (a-x) 0 : ℝ) := by
  rw [← contour_ramp]
  congr 1
  funext s
  rw [ramp,ramp,div_mul_eq_mul_div,← Complex.exp_add,Complex.ofReal_sub,
    mul_sub,neg_mul,sub_eq_add_neg]

def joint (a b s t : ℝ) := ramp a s * ramp b t * form s t

lemma joint_wave (a b s : ℝ) :
    joint a b s = fun t => Complex.exp (line s*a)/line s * wave (line s) b t := by
  funext t
  rw [joint,ramp,ramp,form,wave,add_comm (line t)]
  field_simp [line_ne,line_add_ne]

lemma joint_integrable (a b s : ℝ) : Integrable (joint a b s) := by
  rw [joint_wave]
  exact (wave_integrable (by rw [line_re]; norm_num) b).const_mul _

theorem contour_joint (a b s : ℝ) (hb : 0 ≤ b) :
    contour (joint a b s) = ramp a s - ramp (a-b) s := by
  rw [joint_wave,contour_mul,contour_wave (by rw [line_re]; norm_num),
    response_ne (line_ne s),max_eq_left hb,ramp,ramp,Complex.ofReal_sub,mul_sub,
    sub_eq_add_neg (line s * a),Complex.exp_add,neg_mul]
  field_simp [line_ne]


theorem ramp_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    contour (fun s => contour (joint a b s)) = (min a b : ℝ) := by
  simp_rw [contour_joint _ _ _ hb]
  rw [contour_sub (ramp_integrable a) (ramp_integrable (a-b)),
    contour_ramp,contour_ramp,max_eq_left ha,← Complex.ofReal_sub]
  congr 1
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),sub_sub_cancel]

end SpectralChen.Mellin
end
end

-- MellinCurve.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real Function

def curve (a s : ℝ) := ∫ b in Ioc 0 a, ramp b s

lemma continuous_line : Continuous line := by unfold line; fun_prop

lemma ramp_mul (a s : ℝ) : ramp a s = Complex.exp (line s*a) * ramp 0 s := by
  simp [ramp,div_eq_mul_inv]

set_option maxHeartbeats 700000 in
lemma ramp_fubini_integrable (a : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (fun s => ramp 0 s * f s)) :
    Integrable (uncurry (fun s b => ramp b s * f s))
      (volume.prod (volume.restrict (Ioc 0 a))) := by
  let g (s : ℝ) := ramp 0 s * f s
  have h : Integrable g := hf
  have hb : Integrable (fun b : ℝ => Real.exp b) (volume.restrict (Ioc 0 a)) :=
    continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : Continuous (fun p : ℝ × ℝ => Complex.exp (line p.1*p.2)) := by
    have := continuous_line
    fun_prop
  have he : uncurry (fun s b => ramp b s * f s) =
      fun p : ℝ × ℝ => Complex.exp (line p.1*p.2) * g p.1 := by
    ext1 p
    exact (congrArg (· * f p.1) (ramp_mul p.2 p.1)).trans (mul_assoc _ _ _)
  rw [he]
  apply (h.norm.mul_prod hb).mono' (hm.aestronglyMeasurable.mul h.aestronglyMeasurable.comp_fst)
  filter_upwards with p
  change ‖Complex.exp (line p.1*p.2) * g p.1‖ ≤ ‖g p.1‖ * Real.exp p.2
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,line_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,one_mul,mul_comm]

lemma curve_mul_integrable (a : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (fun s => ramp 0 s * f s)) :
    Integrable (fun s => curve a s * f s) := by
  simpa only [uncurry_apply_pair,integral_mul_const,curve] using
    (ramp_fubini_integrable a hf).integral_prod_left

lemma curve_integrable (a : ℝ) : Integrable (curve a) := by
  simpa only [mul_one] using curve_mul_integrable a (f := fun _ => 1)
    (by simpa using ramp_integrable 0)

lemma contour_curve_mul (a : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (fun s => ramp 0 s * f s)) :
    contour (fun s => curve a s * f s) =
      ∫ b in Ioc 0 a, contour (fun s => ramp b s * f s) := by
  have h := integral_integral_swap (ramp_fubini_integrable a hf)
  simp only [integral_mul_const] at h
  unfold contour curve
  rw [h,integral_div]

lemma ramp_inverse_integrable (a x : ℝ) :
    Integrable (fun s => ramp a s * Complex.exp (-(line s)*x)) := by
  have h : (fun s => ramp a s * Complex.exp (-(line s)*x)) = ramp (a-x) := by
    funext s
    rw [ramp,ramp,div_mul_eq_mul_div,← Complex.exp_add,Complex.ofReal_sub,
      mul_sub,neg_mul,sub_eq_add_neg]
  exact h.symm ▸ ramp_integrable (a-x)

lemma ramp_integral {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (∫ b in Ioc 0 a, max (b-x) 0) = max (a-x) 0 ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le ha]
  have hh : Continuous (fun b : ℝ => max (b-x) 0) := by fun_prop
  rcases le_total a x with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hz : (∫ b in (0:ℝ)..a, max (b-x) 0) = ∫ _b in (0:ℝ)..a, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro b hb
      rw [uIcc_of_le ha] at hb
      exact max_eq_right (sub_nonpos.mpr (hb.2.trans h))
    rw [hz]; simp
  rw [max_eq_left (sub_nonneg.mpr h),← intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable 0 x) (hh.intervalIntegrable x a)]
  have h0 : (∫ b in (0:ℝ)..x, max (b-x) 0) = ∫ _b in (0:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le hx] at hb
    exact max_eq_right (sub_nonpos.mpr hb.2)
  have h1 : (∫ b in x..a, max (b-x) 0) = ∫ b in x..a, b-x := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le h] at hb
    exact max_eq_left (sub_nonneg.mpr hb.1)
  rw [h0,h1,intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem curve_inverse {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    contour (fun s => curve a s * Complex.exp (-(line s)*x)) =
      ((max (a-x) 0 ^ 2 / 2 : ℝ):ℂ) := by
  rw [contour_curve_mul a (ramp_inverse_integrable 0 x)]
  simp_rw [ramp_inverse]
  rw [integral_complex_ofReal,ramp_integral ha hx]

end SpectralChen.Mellin
end
end

-- MellinMajorant.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Real

def height (s t : ℝ) := ‖line s‖ * ‖line t‖ * ‖line (s+t)‖
def envelope (p : ℝ × ℝ) := (height p.1 p.2)^(-(3/4:ℝ))
def decay (s : ℝ) := ‖line s‖^(-(9/8:ℝ))

lemma line_norm_sq (s : ℝ) : ‖line s‖^2 = 1+s^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,line_re,line_im]; ring

lemma line_norm_pos (s : ℝ) : 0 < ‖line s‖ := norm_pos_iff.mpr (line_ne s)

lemma line_norm_ge (s : ℝ) : 1 ≤ ‖line s‖ := by
  nlinarith [line_norm_sq s,norm_nonneg (line s),sq_nonneg s]

lemma height_ge (s t : ℝ) : 1 ≤ height s t :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (line_norm_ge s) (line_norm_ge t)) (line_norm_ge _)

lemma height_pos (s t : ℝ) : 0 < height s t := zero_lt_one.trans_le (height_ge s t)

lemma decay_integrable : Integrable decay := by
  have h : decay = fun s : ℝ => (1+‖s‖^2)^(-(9/8:ℝ)/2) := by
    funext s
    rw [decay,Real.norm_eq_abs,sq_abs,← line_norm_sq,← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num
  rw [h]
  exact integrable_rpow_neg_one_add_norm_sq (by norm_num)

set_option maxHeartbeats 600000 in
lemma decay_shear : Integrable (fun p : ℝ × ℝ => decay p.1 * decay (p.1+p.2)) (volume.prod volume) := by
  exact (measurePreserving_prod_add (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (decay_integrable.mul_prod decay_integrable)

lemma two_brackets {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hbc : b ≤ c) :
    (a*b*c)^(-(3/4:ℝ)) ≤ a^(-(9/8:ℝ))*b^(-(9/8:ℝ)) := by
  have hc := ha.trans_le hac
  have h : (a*b)^3 ≤ (a*b*c)^2 := by
    rw [pow_succ,mul_pow (a*b) c]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul hac hbc hb.le hc.le) (sq_nonneg _)
  have hm := Real.rpow_le_rpow_of_nonpos (by positivity) h
    (by norm_num : -(3/8:ℝ) ≤ 0)
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast_mul (by positivity),
    Real.mul_rpow ha.le hb.le] at hm
  norm_num at hm
  exact hm

lemma envelope_le (s t : ℝ) : envelope (s,t) ≤
    decay s * decay t + decay s * decay (s+t) + decay t * decay (s+t) := by
  have hd (u : ℝ) : 0 ≤ decay u := by unfold decay; positivity
  have ha := line_norm_pos s
  have hb := line_norm_pos t
  have hc := line_norm_pos (s+t)
  change (‖line s‖*‖line t‖*‖line (s+t)‖)^(-(3/4:ℝ)) ≤ _
  rcases le_total ‖line s‖ ‖line t‖ with h|h
  · rcases le_total ‖line t‖ ‖line (s+t)‖ with h'|h'
    · exact (two_brackets ha hb (h.trans h') h').trans
        ((le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))).trans
          (le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))))
    · rw [mul_right_comm ‖line s‖]
      exact (two_brackets ha hc h h').trans
        ((le_add_of_nonneg_left (mul_nonneg (hd _) (hd _))).trans
          (le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))))
  · rcases le_total ‖line s‖ ‖line (s+t)‖ with h'|h'
    · exact (two_brackets ha hb h' (h.trans h')).trans
        ((le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))).trans
          (le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))))
    · rw [mul_comm ‖line s‖,mul_right_comm ‖line t‖]
      exact (two_brackets hb hc h h').trans (le_add_of_nonneg_left
        (add_nonneg (mul_nonneg (hd _) (hd _)) (mul_nonneg (hd _) (hd _))))

set_option maxHeartbeats 600000 in
theorem envelope_integrable : Integrable envelope (volume.prod volume) := by
  have hm : Continuous envelope := by
    have h : Continuous (fun p : ℝ × ℝ => height p.1 p.2) := by
      have := continuous_line
      unfold height
      fun_prop
    exact h.rpow_const (fun p => Or.inl (height_pos p.1 p.2).ne')
  have h := ((decay_integrable.mul_prod decay_integrable).add decay_shear).add decay_shear.swap
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards with p
  change ‖envelope p‖ ≤ decay p.1*decay p.2 + decay p.1*decay (p.1+p.2) +
    decay p.2*decay (p.2+p.1)
  rw [Real.norm_of_nonneg (show 0 ≤ envelope p from Real.rpow_nonneg (height_pos _ _).le _), add_comm p.2 p.1]
  exact envelope_le _ _

end SpectralChen.Mellin
end
end
