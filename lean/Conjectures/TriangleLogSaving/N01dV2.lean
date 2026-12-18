import Mathlib

/- Move a prescribed finite multiset of ordinates by including symmetric
   shifted zeta factors. Their simple poles create the order differences.
   Higher shifts account for the second harmonic correction and have no
   zeros or poles in the right half-plane. A finite exponential corrects
   the cutoff; finally use meromorphic normal form to fill cancellations. -/

noncomputable section
namespace LiftN01
open Complex Filter Topology

def rho (a : ℝ) : ℂ := 1/2 + (a:ℂ)*I

def mult (a : ℝ) := analyticOrderNatAt riemannZeta (rho a)

def reg (z : ℂ) := if z = 1 then (1:ℂ) else (z-1)*riemannZeta z

def shift (a : ℝ) (z : ℂ) := riemannZeta (z+rho a)
def high (a : ℝ) (z : ℂ) := riemannZeta (z+(1+(a:ℂ)*I))

def pair (a : ℝ) (z : ℂ) := shift a z * shift (-a) z
def upper (a : ℝ) (z : ℂ) := high a z * high (-a) z

def ratio (a b : ℝ) (m : ℕ) (z : ℂ) :=
  (pair a z / pair b z)^m * (upper 0 z / upper (b-a) z)^(m^2)

def changeOne (a b : ℝ) (m k : ℕ) :=
  let L := Real.log k;
  -2*(m:ℝ)*(Real.cos (b*L)-Real.cos (a*L))/Real.sqrt k +
    2*(m:ℝ)^2*(1-Real.cos ((b-a)*L))/(k:ℝ)

def coeff (k : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt k / Real.log k:ℝ):ℂ)
def base (z : ℂ) (k : ℕ) := coeff k * (k:ℂ)^(-z)

variable {n : ℕ}

def freqCount (a : Fin n → ℝ) (m : Fin n → ℕ) (y : ℝ) :=
  ∑ j, ((if a j = y then m j else 0) + (if -a j = y then m j else 0))

def diff (a b : Fin n → ℝ) (m : Fin n → ℕ) (k : ℕ) :=
  ∑ j, changeOne (a j) (b j) (m j) k

def corr (a b : Fin n → ℝ) (m : Fin n → ℕ) (N : ℕ) (z : ℂ) :=
  exp (-(∑ k ∈ Finset.range N, (diff a b m k:ℂ)*base z k))

def liftRaw (a b : Fin n → ℝ) (m : Fin n → ℕ) (N : ℕ) (z : ℂ) :=
  reg z * (∏ j, ratio (a j) (b j) (m j) z) * corr a b m N z

def cf (a b : Fin n → ℝ) (m : Fin n → ℕ) (N k : ℕ) : ℝ :=
  if k < 2 then 0 else
    ArithmeticFunction.vonMangoldt k * (if N ≤ k then 1+diff a b m k else 1) / Real.log k

def term (a b : Fin n → ℝ) (m : Fin n → ℕ) (N : ℕ) (z : ℂ) (k : ℕ) :=
  (cf a b m N k:ℂ)*(k:ℂ)^(-z)

lemma rho_re (a : ℝ) : (rho a).re = 1/2 := by simp [rho]
lemma rho_im (a : ℝ) : (rho a).im = a := by simp [rho]
lemma rho_ne_one (a : ℝ) : rho a ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [rho_re,one_re] at this
  norm_num at this

lemma reg_eq {z : ℂ} (hz : z ≠ 1) : reg z = (z-1)*riemannZeta z := ite_eq_right hz

lemma reg_event {z : ℂ} (hz : z ≠ 1) :
    reg =ᶠ[𝓝 z] (fun s => (s-1)*riemannZeta s) := by
  filter_upwards [eventually_ne_nhds hz] with s hs using reg_eq hs

lemma reg_analytic (z : ℂ) : AnalyticAt ℂ reg z := by
  have h (s : ℂ) (hs : s ≠ 1) : AnalyticAt ℂ reg s :=
    ((show AnalyticAt ℂ (fun z : ℂ => z-1) s by fun_prop).fun_mul
      (analyticOn_riemannZeta s hs)).congr (reg_event hs).symm
  by_cases hz : z = 1
  · subst z
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with s hs using (h s hs).differentiableAt
    rw [continuousAt_iff_punctured_nhds, show reg 1 = 1 by simp [reg]]
    exact riemannZeta_residue_one.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs using (reg_eq hs).symm)
  · exact h z hz

lemma zeta_off (hRH : RiemannHypothesis) {z : ℂ} (hz : 0 < z.re)
    (ho : z.re ≠ 1/2) (hn : z ≠ 1) : riemannZeta z ≠ 0 := by
  intro he
  apply ho (hRH z he ?_ hn)
  rintro ⟨r,hr⟩
  rw [hr] at hz
  simp at hz
  linarith [Nat.cast_nonneg (α := ℝ) r]

end LiftN01
end

noncomputable section
namespace LiftN01
open Complex Filter Topology

def Val (z : ℂ) (f : ℂ → ℂ) (k : ℤ) : Prop :=
  MeromorphicAt f z ∧ meromorphicOrderAt f z = (k:WithTop ℤ)

namespace Val
variable {z : ℂ} {f g : ℂ → ℂ} {i j : ℤ}

lemma mul (hf : Val z f i) (hg : Val z g j) :
    Val z (fun w => f w * g w) (i+j) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  change meromorphicOrderAt (f*g) z = _
  rw [meromorphicOrderAt_mul hf.1 hg.1, hf.2, hg.2, WithTop.coe_add]

lemma div (hf : Val z f i) (hg : Val z g j) :
    Val z (fun w => f w / g w) (i-j) := by
  refine ⟨hf.1.div hg.1, ?_⟩
  change meromorphicOrderAt (f/g) z = _
  rw [meromorphicOrderAt_div hf.1 hg.1, hf.2, hg.2]
  rfl

lemma pow (hf : Val z f i) (m : ℕ) :
    Val z (fun w => f w ^ m) ((m:ℤ)*i) := by
  refine ⟨hf.1.pow m, ?_⟩
  change meromorphicOrderAt (f^m) z = _
  rw [meromorphicOrderAt_pow hf.1, hf.2, WithTop.coe_mul,WithTop.coe_natCast]

lemma prod {ι : Type} {s : Finset ι} {f : ι → ℂ → ℂ} {k : ι → ℤ}
    (hf : ∀ i ∈ s, Val z (f i) (k i)) :
    Val z (fun w => ∏ i ∈ s, f i w) (∑ i ∈ s, k i) := by
  have hm : ∀ i ∈ s, MeromorphicAt (f i) z := fun i h => (hf i h).1
  exact ⟨MeromorphicAt.fun_prod hm, by
    rw [meromorphicOrderAt_fun_prod hm,WithTop.coe_sum]
    exact Finset.sum_congr rfl (fun i h => (hf i h).2)⟩

lemma zero (hf : AnalyticAt ℂ f z) (hn : f z ≠ 0) : Val z f 0 := by
  exact ⟨hf.meromorphicAt, by rw [hf.meromorphicOrderAt_eq,hf.analyticOrderAt_eq_zero.mpr hn];rfl⟩

lemma translate (c : ℂ) (hf : Val (z+c) f i) : Val z (fun w => f (w+c)) i := by
  refine ⟨hf.1.comp_analyticAt (g := fun w => w+c) (by fun_prop), ?_⟩
  change meromorphicOrderAt (f ∘ fun w => w+c) z = _
  rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,hf.2]

lemma congr (hf : Val z f i) (he : i = j) : Val z f j := he ▸ hf

end Val

lemma zeta_one : Val 1 riemannZeta (-1) := by
  let p := fun z : ℂ => z-1
  have hp : Val 1 p 1 := ⟨(show AnalyticAt ℂ p 1 by unfold p;fun_prop).meromorphicAt,
    by simp [p]⟩
  have hr : Val 1 reg 0 := Val.zero (reg_analytic _) (by simp [reg])
  have he : (fun z => reg z / p z) =ᶠ[𝓝[≠] (1:ℂ)] riemannZeta := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w ≠ 1 := hw
    dsimp [p]
    rw [reg_eq hne]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)
  exact ⟨(hr.div hp).1.congr he, by
    rw [← meromorphicOrderAt_congr he, (hr.div hp).2]
    norm_num⟩

lemma zeta_meromorphic : Meromorphic riemannZeta := by
  intro z
  by_cases h : z = 1
  · subst z; exact zeta_one.1
  · exact (analyticOn_riemannZeta _ h).meromorphicAt

lemma zeta_finite (z : ℂ) : meromorphicOrderAt riemannZeta z ≠ ⊤ := by
  apply (zeta_meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall.mp ?_) z
  exact ⟨1, by rw [zeta_one.2]; simp⟩

lemma val_line (y : ℝ) : Val (rho y) reg (mult y) := by
  have ha := analyticOn_riemannZeta _ (rho_ne_one y)
  have ht : analyticOrderAt riemannZeta (rho y) ≠ ⊤ := by
    have := zeta_finite (rho y)
    rw [ha.meromorphicOrderAt_eq, Ne, ENat.map_eq_top_iff] at this
    exact this
  have hz : Val (rho y) riemannZeta (mult y) := by
    refine ⟨ha.meromorphicAt, ?_⟩
    rw [ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt ht, ENat.map_natCast]
    rfl
  have hp : Val (rho y) (fun z : ℂ => z-1) 0 := Val.zero (by fun_prop)
    (sub_ne_zero.mpr (rho_ne_one _))
  refine ⟨(reg_analytic _).meromorphicAt,?_⟩
  rw [meromorphicOrderAt_congr ((reg_event (rho_ne_one _)).filter_mono nhdsWithin_le_nhds),
    (hp.mul hz).2,zero_add]

lemma val_off (hRH : RiemannHypothesis) {z : ℂ} (hz : 0 < z.re)
    (ho : z.re ≠ 1/2) : Val z reg 0 := by
  apply Val.zero (reg_analytic z)
  by_cases hn : z = 1
  · simp [hn,reg]
  rw [reg_eq hn]
  exact mul_ne_zero (sub_ne_zero.mpr hn) (zeta_off hRH hz ho hn)

end LiftN01
end

noncomputable section
namespace LiftN01
open Complex Filter Topology

lemma zeta_right {z c : ℂ} (h : 1 < (z+c).re) :
    AnalyticAt ℂ (fun w => riemannZeta (w+c)) z ∧ riemannZeta (z+c) ≠ 0 := by
  have hn : z+c ≠ 1 := fun e => by rw [e,one_re] at h; exact lt_irrefl _ h
  exact ⟨(analyticOn_riemannZeta _ hn).fun_comp (f:=fun w=>w+c) (by fun_prop),
    riemannZeta_ne_zero_of_one_lt_re h⟩

lemma upper_right {z : ℂ} (hz : 0 < z.re) (a : ℝ) :
    AnalyticAt ℂ (upper a) z ∧ upper a z ≠ 0 := by
  have h (t : ℝ) : AnalyticAt ℂ (high t) z ∧ high t z ≠ 0 :=
    zeta_right (c := 1+(t:ℂ)*I) (by simp; linarith)
  exact ⟨(h a).1.fun_mul (h (-a)).1,mul_ne_zero (h a).2 (h (-a)).2⟩

lemma pair_right {z : ℂ} (hz : 1 < z.re) (a : ℝ) :
    AnalyticAt ℂ (pair a) z ∧ pair a z ≠ 0 := by
  have h (t : ℝ) : AnalyticAt ℂ (shift t) z ∧ shift t z ≠ 0 :=
    zeta_right (c := rho t) (by rw [add_re,rho_re]; linarith)
  exact ⟨(h a).1.fun_mul (h (-a)).1,mul_ne_zero (h a).2 (h (-a)).2⟩

lemma upper_order {z : ℂ} (hz : 0 < z.re) (a : ℝ) : Val z (upper a) 0 :=
  Val.zero (upper_right hz a).1 (upper_right hz a).2

lemma shift_off (hRH : RiemannHypothesis) {z : ℂ} (hz : 0 < z.re)
    (ho : z.re ≠ 1/2) (a : ℝ) : Val z (shift a) 0 := by
  have h : (z + rho a).re = z.re + 1/2 := by rw [add_re,rho_re]
  have hn : z + rho a ≠ 1 := fun e => by rw [e,one_re] at h; apply ho; linarith
  exact Val.translate (rho a) (Val.zero (analyticOn_riemannZeta _ hn)
    (zeta_off hRH (by linarith) (by linarith) hn))

lemma shift_line (hRH : RiemannHypothesis) (y a : ℝ) :
    Val (rho y) (shift a) (if -a = y then -1 else 0) := by
  apply Val.translate (rho a) (f:=riemannZeta)
  split_ifs with h
  · subst y
    rw [show rho (-a) + rho a = 1 by unfold rho; rw [ofReal_neg]; ring]
    exact zeta_one
  have hn : rho y + rho a ≠ 1 := by
    intro e
    have he := congrArg Complex.im e
    rw [add_im,rho_im,rho_im,one_im] at he
    exact h (by linarith)
  have hr : (rho y + rho a).re = 1 := by rw [add_re,rho_re,rho_re];norm_num
  exact Val.zero (analyticOn_riemannZeta _ hn) (zeta_off hRH (by linarith) (by linarith) hn)

def hit (a y : ℝ) (m : ℕ) :=
  (if a = y then m else 0) + (if -a = y then m else 0)

lemma pair_line (hRH : RiemannHypothesis) (y a : ℝ) (m : ℕ) :
    Val (rho y) (fun z => (pair a z)^m) (-(hit a y m:ℤ)) := by
  apply (((shift_line hRH y a).mul (shift_line hRH y (-a))).pow m).congr
  simp only [hit,neg_neg]
  split_ifs <;> push_cast <;> ring

lemma ratio_line (hRH : RiemannHypothesis) (y a b : ℝ) (m : ℕ) :
    Val (rho y) (ratio a b m) ((hit b y m:ℤ) - (hit a y m:ℤ)) := by
  have hz : 0 < (rho y).re := by rw [rho_re]; norm_num
  have hu := ((upper_order hz 0).div (upper_order hz (b-a))).pow (m^2)
  unfold ratio
  simp_rw [div_pow (pair a _) (pair b _)]
  apply (((pair_line hRH y a m).div (pair_line hRH y b m)).mul hu).congr
  ring

lemma ratio_off (hRH : RiemannHypothesis) {z : ℂ} (hz : 0 < z.re)
    (ho : z.re ≠ 1/2) (a b : ℝ) (m : ℕ) : Val z (ratio a b m) 0 := by
  have hp (t : ℝ) : Val z (pair t) 0 :=
    ((shift_off hRH hz ho t).mul (shift_off hRH hz ho (-t))).congr (by simp)
  have hu := ((upper_order hz 0).div (upper_order hz (b-a))).pow (m^2)
  apply ((((hp a).div (hp b)).pow m).mul hu).congr
  ring

lemma analytic_base (z : ℂ) (k : ℕ) : AnalyticAt ℂ (fun w => base w k) z := by
  by_cases hk : k = 0
  · simp [hk,base,coeff,analyticAt_const]
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  unfold base
  simp_rw [Complex.cpow_def_of_ne_zero hn]
  fun_prop

variable {n : ℕ} (a b : Fin n → ℝ) (m : Fin n → ℕ) (N : ℕ)

lemma analytic_corr (z : ℂ) : AnalyticAt ℂ (corr a b m N) z := by
  have h := Finset.analyticAt_fun_sum (f:=fun k w => (diff a b m k:ℂ)*base w k)
    (Finset.range N) (fun k _ => analyticAt_const.fun_mul (analytic_base z k))
  exact h.neg.cexp

lemma val_corr (z : ℂ) : Val z (corr a b m N) 0 :=
  Val.zero (analytic_corr a b m N z) (exp_ne_zero _)

lemma raw_off (hRH : RiemannHypothesis) {z : ℂ} (hz : 0 < z.re) (ho : z.re ≠ 1/2) :
    Val z (liftRaw a b m N) 0 := by
  have hp := Val.prod (s:=Finset.univ) (k:=fun _ => 0)
    (f:=fun i => ratio (a i) (b i) (m i)) (fun i _ => ratio_off hRH hz ho _ _ _)
  apply (((val_off hRH hz ho).mul hp).mul (val_corr a b m N z)).congr
  simp

lemma raw_line (hRH : RiemannHypothesis) (y : ℝ) :
    Val (rho y) (liftRaw a b m N) ((mult y:ℤ) - (freqCount a m y:ℤ) + (freqCount b m y:ℤ)) := by
  have hp := Val.prod (s:=Finset.univ) (k:=fun i => (hit (b i) y (m i):ℤ) - (hit (a i) y (m i):ℤ))
    (f:=fun i => ratio (a i) (b i) (m i)) (fun i _ => ratio_line hRH y _ _ _)
  apply (((val_line y).mul hp).mul (val_corr a b m N (rho y))).congr
  rw [Finset.sum_sub_distrib]
  unfold freqCount hit
  push_cast
  ring

lemma raw_analytic {z : ℂ} (hz : 1 < z.re) : AnalyticAt ℂ (liftRaw a b m N) z := by
  have ht : 0 < z.re := by linarith
  have hp (j : Fin n) : AnalyticAt ℂ (ratio (a j) (b j) (m j)) z := by
    have p := (pair_right hz (a j)).1.fun_div (pair_right hz (b j)).1 (pair_right hz (b j)).2
    have u := (upper_right ht 0).1.fun_div (upper_right ht (b j - a j)).1
      (upper_right ht (b j - a j)).2
    exact (p.fun_pow (m j)).fun_mul (u.fun_pow (m j ^ 2))
  exact ((reg_analytic z).fun_mul (Finset.analyticAt_fun_prod
    (f:=fun j => ratio (a j) (b j) (m j)) Finset.univ (fun j _ => hp j))).fun_mul
      (analytic_corr a b m N z)

end LiftN01
end

noncomputable section
namespace LiftN01
open Complex Filter Topology ArithmeticFunction

def logZ (z : ℂ) := ∑' k, base z k

lemma base_sum {z : ℂ} (hz : 1 < z.re) : HasSum (base z) (logZ z) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_nat_rpow.mpr (by linarith : -z.re < -1))
  filter_upwards [eventually_gt_atTop 1] with k hk
  have hlog : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have hb : ‖coeff k‖ ≤ 1 := by
    rw [coeff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg vonMangoldt_nonneg hlog.le)]
    exact (div_le_one hlog).mpr vonMangoldt_le_log
  rw [base,norm_mul,norm_natCast_cpow_of_pos (by omega : 0 < k), neg_re]
  exact mul_le_of_le_one_left (by positivity) hb

lemma exp_logZ {z : ℂ} (hz : 1 < z.re) : exp (logZ z) = riemannZeta z := by
  rw [← riemannZeta_eq_exp_LSeries hz,LSeries_def₀ (by simp)]
  unfold logZ
  congr 1
  apply tsum_congr
  intro k
  rw [base,coeff,Complex.ofReal_div, Complex.cpow_neg, div_eq_mul_inv _ ((k:ℂ)^z)]

def sumCos (c : ℂ) (a : ℝ) (z : ℂ) :=
  logZ (z+(c+(a:ℂ)*I)) + logZ (z+(c+((-a:ℝ):ℂ)*I))

lemma sumCos_sum {z c : ℂ} (hz : 1 < z.re) (hc : 0 ≤ c.re) (a : ℝ) :
    HasSum (fun k : ℕ =>
      (2 * (Real.cos (a*Real.log k):ℂ)) * (k:ℂ)^(-c) * base z k) (sumCos c a z) := by
  have hs (t : ℝ) : 1 < (z+(c+(t:ℂ)*I)).re := by simp; linarith
  apply ((base_sum (hs a)).add (base_sum (hs (-a)))).congr_fun
  intro k
  by_cases hk : k = 0
  · simp [hk,base,coeff]
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have he (t : ℝ) : base (z+(c+(t:ℂ)*I)) k =
      ((k:ℂ)^(-c) * exp (-((t:ℂ) * (Real.log k:ℂ)) * I)) * base z k := by
    unfold base
    rw [show -(z+(c+(t:ℂ)*I)) = (-c + -((t:ℂ)*I)) + -z by ring,
      cpow_add _ _ hn,cpow_add _ _ hn,cpow_def_of_ne_zero hn (-((t:ℂ)*I))]
    rw [← Complex.ofReal_natCast k,← Complex.ofReal_log (Nat.cast_nonneg _)]
    rw [show (Real.log k:ℂ) * -((t:ℂ)*I) = -((t:ℂ) * (Real.log k:ℂ)) * I by ring]
    ring
  rw [he a,he (-a),Complex.ofReal_cos,Complex.ofReal_mul]
  rw [Complex.ofReal_neg, neg_mul (a:ℂ), neg_neg]
  unfold Complex.cos
  ring

lemma cpow_half (k : ℕ) (_hk : 0 < k) :
    (k:ℂ)^(-(1/2:ℂ)) = ((Real.sqrt k:ℂ))⁻¹ := by
  rw [Complex.cpow_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

lemma sumCos_half {z : ℂ} (hz : 1 < z.re) (a : ℝ) :
    HasSum (fun k : ℕ =>
      ((2 * Real.cos (a*Real.log k)/Real.sqrt k:ℝ):ℂ)*base z k)
      (sumCos (1/2) a z) := by
  apply (sumCos_sum hz (by norm_num : 0 ≤ (1/2:ℂ).re) a).congr_fun
  intro k
  rcases Nat.eq_zero_or_pos k with hk|hk
  · simp [hk,base,coeff]
  rw [cpow_half k hk]
  push_cast
  rw [div_eq_mul_inv]

lemma sumCos_one {z : ℂ} (hz : 1 < z.re) (a : ℝ) :
    HasSum (fun k : ℕ =>
      ((2 * Real.cos (a*Real.log k)/k:ℝ):ℂ)*base z k)
      (sumCos 1 a z) := by
  apply (sumCos_sum hz (by norm_num : 0 ≤ (1:ℂ).re) a).congr_fun
  intro k
  rw [cpow_neg,cpow_one]
  push_cast
  rw [div_eq_mul_inv]

end LiftN01
end

noncomputable section
namespace LiftN01
open Complex Filter Topology ArithmeticFunction

def logRatio (a b : ℝ) (m : ℕ) (z : ℂ) :=
  (m:ℂ)*(sumCos (1/2) a z-sumCos (1/2) b z) +
    ((m^2:ℕ):ℂ)*(sumCos 1 0 z-sumCos 1 (b-a) z)

lemma exp_logRatio {z : ℂ} (hz : 1 < z.re) (a b : ℝ) (m : ℕ) :
    exp (logRatio a b m z) = ratio a b m z := by
  have h (c : ℂ) (hc : 0 ≤ c.re) (t : ℝ) :
      exp (sumCos c t z) =
      riemannZeta (z+(c+(t:ℂ)*I)) * riemannZeta (z+(c+((-t:ℝ):ℂ)*I)) := by
    have hs (v : ℝ) : 1 < (z+(c+(v:ℂ)*I)).re := by simp; linarith
    rw [sumCos,exp_add,exp_logZ (hs _),exp_logZ (hs _)]
  have ha (t : ℝ) : exp (sumCos (1/2) t z) = pair t z := h _ (by norm_num) _
  have hb (t : ℝ) : exp (sumCos 1 t z) = upper t z := h _ (by norm_num) _
  rw [logRatio,exp_add,exp_nat_mul,exp_nat_mul,exp_sub,exp_sub,ha,ha,hb,hb]
  rfl

lemma change_sum {z : ℂ} (hz : 1 < z.re) (a b : ℝ) (m : ℕ) :
    HasSum (fun k : ℕ => (changeOne a b m k:ℂ)*base z k) (logRatio a b m z) := by
  have ha := ((sumCos_half hz a).sub (sumCos_half hz b)).mul_left (m:ℂ)
  have hb := ((sumCos_one hz 0).sub (sumCos_one hz (b-a))).mul_left ((m^2:ℕ):ℂ)
  apply (ha.add hb).congr_fun
  intro k
  simp only [changeOne,zero_mul,Real.cos_zero]
  push_cast
  ring

variable {n : ℕ} (a b : Fin n → ℝ) (m : Fin n → ℕ) (N : ℕ)

lemma diff_sum {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun k : ℕ => (diff a b m k:ℂ)*base z k)
      (∑ j, logRatio (a j) (b j) (m j) z) := by
  apply (hasSum_sum (s:=Finset.univ)
    (f:=fun j k => (changeOne (a j) (b j) (m j) k:ℂ)*base z k)
    (a:=fun j => logRatio (a j) (b j) (m j) z)
    (fun j _ => change_sum hz _ _ _)).congr_fun
  intro k
  rw [diff,ofReal_sum,Finset.sum_mul]

lemma term_sum {z : ℂ} (hz : 1 < z.re) :
    HasSum (term a b m N z)
      (logZ z + (∑ j, logRatio (a j) (b j) (m j) z) -
        (∑ k ∈ Finset.range N, (diff a b m k:ℂ)*base z k)) := by
  let cut := fun k : ℕ => if k < N then (diff a b m k:ℂ)*base z k else 0
  have hs : HasSum cut (∑ k ∈ Finset.range N, (diff a b m k:ℂ)*base z k) := by
    have ht : (∑ k ∈ Finset.range N, (diff a b m k:ℂ)*base z k) =
        (∑ k ∈ Finset.range N, cut k) :=
      Finset.sum_congr rfl (fun k h => (ite_eq_left (Finset.mem_range.mp h)).symm)
    rw [ht]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    exact ite_eq_right (mt Finset.mem_range.mpr hk)
  apply (((base_sum hz).add (diff_sum a b m hz)).sub hs).congr_fun
  intro k
  by_cases hk : k < 2
  · interval_cases k <;> simp [cut,term,base,coeff,cf]
  by_cases h : N ≤ k
  · simp only [term,cf,ite_eq_right hk,ite_eq_left h,cut,ite_eq_right (not_lt.mpr h),base,coeff]
    push_cast
    ring
  · simp only [term,cf,ite_eq_right hk,ite_eq_right h,cut,ite_eq_left (lt_of_not_ge h),base,coeff]
    push_cast
    ring

lemma raw_series {z : ℂ} (hz : 1 < z.re) :
    Summable (fun k => ‖term a b m N z k‖) ∧
      liftRaw a b m N z = (z-1)*exp (∑' k, term a b m N z k) := by
  have ht := term_sum a b m N hz
  refine ⟨ht.summable.norm,?_⟩
  have hn : z ≠ 1 := by rintro rfl; norm_num at hz
  rw [ht.tsum_eq,exp_sub,exp_add,exp_logZ hz,exp_sum,liftRaw,reg_eq hn,corr,exp_neg]
  simp_rw [exp_logRatio hz]
  ring

end LiftN01
end

noncomputable section
namespace LiftN01
open Complex Filter Topology

lemma nf_nat {f : ℂ → ℂ} {z : ℂ} (hn : MeromorphicNFAt f z) {k : ℕ}
    (ho : meromorphicOrderAt f z = ((k:ℤ):WithTop ℤ)) :
    AnalyticAt ℂ f z ∧ analyticOrderNatAt f z = k ∧ (f z = 0 ↔ 0 < k) := by
  have ha : AnalyticAt ℂ f z := hn.meromorphicOrderAt_nonneg_iff_analyticAt.mp (by
    rw [ho,WithTop.coe_nonneg]
    exact Int.natCast_nonneg _)
  refine ⟨ha,?_,?_⟩
  · rw [ha.meromorphicOrderAt_eq] at ho
    have ht : analyticOrderAt f z ≠ ⊤ := by
      intro he
      rw [he,ENat.map_top] at ho
      exact WithTop.coe_ne_top ho.symm
    rw [← Nat.cast_analyticOrderNatAt ht,ENat.map_natCast] at ho
    have : (analyticOrderNatAt f z:ℤ) = k := WithTop.coe_inj.mp ho
    exact_mod_cast this
  · have hh := hn.meromorphicOrderAt_eq_zero_iff
    rw [ho, WithTop.coe_eq_zero, Int.natCast_eq_zero] at hh
    rw [Nat.pos_iff_ne_zero,Ne,hh,not_ne_iff]

theorem main (hRH : RiemannHypothesis) {n : ℕ} (a b : Fin n → ℝ) (m : Fin n → ℕ) (N : ℕ)
    (hc : ∀ y, freqCount a m y ≤ mult y) :
    ∃ F : ℂ → ℂ, (∀ z : ℂ, 1 < z.re → Summable (fun k => ‖term a b m N z k‖) ∧
      F z = (z-1)*exp (∑' k, term a b m N z k)) ∧
      (∀ z : ℂ, 0 < z.re → AnalyticAt ℂ F z ∧ (z.re ≠ 1/2 → F z ≠ 0)) ∧
      (∀ y : ℝ, analyticOrderNatAt F (rho y) = mult y - freqCount a m y + freqCount b m y ∧
        (F (rho y) = 0 ↔ 0 < mult y - freqCount a m y + freqCount b m y)) := by
  let U := {z : ℂ | 0 < z.re}
  let R := liftRaw a b m N
  let F := toMeromorphicNFOn R U
  have hline (y : ℝ) : Val (rho y) R ((mult y - freqCount a m y + freqCount b m y:ℕ):ℤ) := by
    rw [Nat.cast_add,Nat.cast_sub (hc y)]
    exact raw_line a b m N hRH y
  have he (z : ℂ) (h : z.re = 1/2) : z = rho z.im :=
    Complex.ext (by rw [rho_re,h]) (rho_im _).symm
  have hM : MeromorphicOn R U := by
    intro z hz
    by_cases ho : z.re = 1/2
    · rw [he z ho]
      exact (hline _).1
    · exact (raw_off a b m N hRH hz ho).1
  have hNF : MeromorphicNFOn F U := meromorphicNFOn_toMeromorphicNFOn R U
  have line (y : ℝ) : AnalyticAt ℂ F (rho y) ∧
      analyticOrderNatAt F (rho y) = mult y - freqCount a m y + freqCount b m y ∧
      (F (rho y) = 0 ↔ 0 < mult y - freqCount a m y + freqCount b m y) := by
    have hy : rho y ∈ U := by change 0 < (rho y).re;rw [rho_re];norm_num
    exact nf_nat (hNF hy) ((meromorphicOrderAt_toMeromorphicNFOn hM hy).trans (hline y).2)
  refine ⟨F, ?_, ?_, fun y => (line y).2⟩
  · intro z hz
    have hp : z ∈ U := show 0 < z.re by linarith
    have hf : F z = R z := by
      rw [show F z = toMeromorphicNFAt R z z from toMeromorphicNFOn_eq_toMeromorphicNFAt hM hp,
        toMeromorphicNFAt_eq_self.mpr (raw_analytic a b m N hz).meromorphicNFAt]
    rw [hf]
    exact raw_series a b m N hz
  · intro z hz
    by_cases ho : z.re = 1/2
    · refine ⟨?_,fun h => (h ho).elim⟩
      rw [he z ho]
      exact (line _).1
    have hp : z ∈ U := hz
    have hm : meromorphicOrderAt F z = 0 := by
      exact (meromorphicOrderAt_toMeromorphicNFOn hM hp).trans (raw_off a b m N hRH hz ho).2
    exact ⟨(hNF hp).meromorphicOrderAt_nonneg_iff_analyticAt.mp hm.ge,
      fun _ => (hNF hp).meromorphicOrderAt_eq_zero_iff.mp hm⟩

end LiftN01
end

theorem Conjectures.TriangleLogSaving.N01dV2 :
RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
∀ (n : ℕ) (γ v : Fin n → ℝ) (m : Fin n → ℕ) (x₀ : ℕ),
(∀ j, 0 < γ j ∧ 0 < v j ∧ 0 < m j) →
let count : (Fin n → ℝ) → ℝ → ℕ := fun a y =>
 ∑ j, ((if a j = y then m j else 0) + (if -a j = y then m j else 0))
(∀ y : ℝ, count γ y ≤ mult y) →
max 2 (16*(∑ j, m j)^2) ≤ x₀ →
let δ : ℕ → ℝ := fun k =>
 let L := Real.log k
 ∑ j, (-2*(m j:ℝ)*(Real.cos (v j*L)-Real.cos (γ j*L))/Real.sqrt k +
  2*(m j:ℝ)^2*(1-Real.cos ((v j-γ j)*L))/(k:ℝ))
let a : ℕ → ℝ := fun k => if k < 2 then 0 else
 (ArithmeticFunction.vonMangoldt k:ℝ)*(if x₀ ≤ k then 1+δ k else 1)/Real.log k
let f : ℂ → ℕ → ℂ := fun z k => (a k:ℂ)*(k:ℂ)^(-z)
∃ F : ℂ → ℂ, (∀ z : ℂ, 1 < z.re → Summable (fun k => ‖f z k‖) ∧
 F z = (z-1)*Complex.exp (∑' k, f z k)) ∧
 (∀ z : ℂ, 0 < z.re → AnalyticAt ℂ F z ∧ (z.re ≠ 1/2 → F z ≠ 0)) ∧
 (∀ y : ℝ, analyticOrderNatAt F (ρ y) = mult y - count γ y + count v y ∧
   (F (ρ y) = 0 ↔ 0 < mult y - count γ y + count v y)) := by
  intro hRH ρ mult n γ v m x₀ _ count hc _ δ a f
  exact LiftN01.main hRH γ v m x₀ hc
