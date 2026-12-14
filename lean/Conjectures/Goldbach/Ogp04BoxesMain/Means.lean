import Conjectures.Goldbach.Ogp04BoxesMain.SmoothPart

/- Window -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

def smoothWin (d : G) := Set.Ioc (1/N d) (5/(4*N d))
def hardWin (x : ℝ) (m : G) := Set.Ioc (N m/x) (2*N m/x)
def spanY (Y : ℝ) := Set.Ioc (1/Y) 2
def stepFn (I : Set ℝ) (c : ℂ) := I.indicator (fun _ => c)
def smallSum (Y z : ℝ) (F : G → ℂ) (u : ℝ) :=
  ∑ d ∈ soft (primesAt z) Y, stepFn (smoothWin d) (F d * (4*(N d:ℂ))) u
def bigSum (x z : ℝ) (F : G → ℂ) (u : ℝ) :=
  ∑ m ∈ hard x z, stepFn (hardWin x m) (F m) u

lemma smooth_sub {d : G} {Y : ℝ} (hd : d ≠ 0) (hy : N d ≤ Y) :
    smoothWin d ⊆ spanY Y := by
  have hn : 1 ≤ N d := by rw [norm_nat]; exact_mod_cast (gnorm_pos_iff d).mpr hd
  exact Set.Ioc_subset_Ioc (one_div_le_one_div_of_le (by linarith) hy)
    ((div_le_iff₀ (by linarith)).mpr (by linarith))

lemma step_product (I J : Set ℝ) (a b : ℂ) :
    (fun u => stepFn I a u * stepFn J b u) = stepFn (I ∩ J) (a*b) := by
  funext u
  simp only [stepFn,Set.indicator,Set.mem_inter_iff]
  split_ifs <;> simp_all

lemma window_arith {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    max (min (2*a) (5/(4*b)) - max a (1/b)) 0 * (4*b) =
    max 0 (min 1 (5-4*(a*b))) - max 0 (min 1 (5-4*(2*a*b))) := by
  have h : 0 ≤ 4*b := by positivity
  rw [max_mul_of_nonneg _ _ h,zero_mul,sub_mul,min_mul_of_nonneg _ _ h,max_mul_of_nonneg _ _ h,
    div_mul_cancel₀ _ (by positivity : 4*b ≠ 0),show 1/b*(4*b) = 4 by field_simp]
  rw [show 2*a*(4*b) = 8*(a*b) by ring,show a*(4*b) = 4*(a*b) by ring,
    show 4*(2*a*b) = 8*(a*b) by ring]
  have : 0 < a*b := mul_pos ha hb
  generalize a*b = u at this ⊢
  grind

lemma window_int {x Y : ℝ} (hx : 0 < x) {m d : G}
    (hm : m ≠ 0) (hd : d ≠ 0) (hy : N d ≤ Y) (F : G → ℂ) :
    (∫ u in spanY Y, stepFn (hardWin x m) (F m) u *
        stepFn (smoothWin d) (F d * (4*(N d:ℂ))) u) =
      F m * F d * phi bump x (m*d) := by
  rw [step_product]
  let s := hardWin x m ∩ smoothWin d
  have hs : s ⊆ spanY Y := Set.inter_subset_right.trans (smooth_sub hd hy)
  have he (c : ℂ) : ∫ u in spanY Y, stepFn s c u = (volume.real s:ℂ)*c := by
    rw [stepFn,setIntegral_indicator (show MeasurableSet s from measurableSet_Ioc.inter measurableSet_Ioc),
      Set.inter_eq_self_of_subset_right hs,setIntegral_const,Complex.real_smul]
  rw [he]
  have ha := npos hm
  have hb := npos hd
  have hh : volume.real s * (4*N d) =
      max 0 (min 1 (5-4*(N (m*d)/x))) - max 0 (min 1 (5-4*(N (m*d)/(x/2)))) := by
    rw [show s = Set.Ioc (max (N m/x) (1/N d)) (min (2*N m/x) (5/(4*N d))) from Set.Ioc_inter_Ioc,volume_real_Ioc,nmul,
      show 2*N m/x = 2*(N m/x) by ring,window_arith (by positivity) hb]
    ring_nf
  have hphi : phi bump x (m*d) = ((volume.real s * (4*N d):ℝ):ℂ) := by
    rw [hh,N,normG,phi,bump,bump,Complex.ofReal_sub]
  rw [hphi]
  push_cast
  ring

lemma step_int {x Y : ℝ} (m d : G) (F : G → ℂ) :
    Integrable (fun u => stepFn (hardWin x m) (F m) u *
      stepFn (smoothWin d) (F d * (4*(N d:ℂ))) u) (volume.restrict (spanY Y)) := by
  rw [step_product,stepFn,integrable_indicator_iff (show MeasurableSet (hardWin x m ∩ smoothWin d) from measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by unfold spanY; finiteness)

lemma thin_eq {x Y : ℝ} (hx : 0 < x) (hy : 0 ≤ Y) (z : ℝ)
    {F : G → ℂ} (hf : Mult F) :
    (∑ a ∈ thin x Y z, F a * phi bump x a) =
      ∫ u in spanY Y, bigSum x z F u * smallSum Y z F u := by
  rw [hard_join hx hy z hf]
  unfold bigSum smallSum
  simp only [sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun d _ => step_int m d F))]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ (fun d _ => step_int m d F)]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨⟨hd,hnd⟩,_⟩ := (soft_mem hy).mp hd
  exact (window_int hx (mem_erase.mp (mem_filter.mp hm).1).1 (isPrimary_ne_zero hd) hnd F).symm

end B2.Polar
end

/- Weights -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

def wall (A u : ℝ) := A + log 2 - log u
def price (A u : ℝ) := u^3 * wall A u ^ 2

lemma wall_pos {A u : ℝ} (ha : 0 < A) (hu : 0 < u) (hu' : u ≤ 2) :
    0 < wall A u := by
  unfold wall
  linarith only [log_le_log hu hu',ha]

lemma price_pos {A u : ℝ} (ha : 0 < A) (hu : 0 < u) (hu' : u ≤ 2) :
    0 < price A u := mul_pos (by positivity) (sq_pos_of_pos (wall_pos ha hu hu'))

lemma price_ct {A Y : ℝ} (hy : 0 < Y) :
    ContinuousOn (price A) (Set.Icc (1/Y) 2) := by
  unfold price wall
  have hn (x : ℝ) (hx : x ∈ Set.Icc (1/Y) 2) : x ≠ 0 :=
    ((by positivity : 0 < 1/Y).trans_le hx.1).ne'
  exact (continuousOn_id.pow 3).mul ((continuousOn_const.sub (continuousOn_id.log hn)).pow 2)

lemma wall_int {A Y : ℝ} (ha : 0 < A) (hy : 1 ≤ Y) :
    IntegrableOn (fun u => u^2 / price A u) (spanY Y) ∧
      (∫ u in spanY Y, u^2 / price A u) ≤ 1/A := by
  have hy0 : 0 < Y := by linarith
  have hh : 1/Y ≤ 2 := (div_le_iff₀ hy0).mpr (by linarith)
  have hp (u : ℝ) (hu : u ∈ Set.Icc (1/Y) 2) := (by positivity : 0 < 1/Y).trans_le hu.1
  have hc : ContinuousOn (fun u => u^2 / price A u) (Set.Icc (1/Y) 2) :=
    (continuousOn_id.pow 2).div (price_ct hy0) fun u hu => (price_pos ha (hp u hu) hu.2).ne'
  refine ⟨hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self,?_⟩
  have hd (u : ℝ) (hu : u ∈ Set.uIcc (1/Y) 2) :
      HasDerivAt (fun x => (wall A x)⁻¹) (u^2 / price A u) u := by
    rw [Set.uIcc_of_le hh] at hu
    have hu0 := hp u hu
    have hw := wall_pos ha hu0 hu.2
    have hd : HasDerivAt (wall A) (-u⁻¹) u :=
      (hasDerivAt_log hu0.ne').const_sub _
    convert hd.inv hw.ne' using 1
    unfold price
    field_simp
  rw [spanY,← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hh),
    show wall A 2 = A by unfold wall; ring,one_div A]
  exact sub_le_self _ (inv_nonneg.mpr (wall_pos ha (by positivity) hh).le)

lemma step_sq {Y : ℝ} (_hy : 0 < Y) {s : Finset G} (I : G → Set ℝ)
    (hi : ∀ a, MeasurableSet (I a)) (b : G → ℂ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (1/Y) 2)) :
    IntegrableOn (fun u => ‖∑ i ∈ s, stepFn (I i) (b i) u‖^2 * f u) (spanY Y) := by
  have hm : Measurable (fun u => ∑ i ∈ s, stepFn (I i) (b i) u) :=
    Finset.measurable_fun_sum s fun i _ => measurable_const.indicator (hi i)
  have hm' : AEStronglyMeasurable (fun u => ‖∑ i ∈ s, stepFn (I i) (b i) u‖^2 * f u)
      (volume.restrict (spanY Y)) :=
    (hm.norm.pow_const (2:ℕ)).aestronglyMeasurable.mul
      ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have hint : IntegrableOn (fun u => (∑ i ∈ s, ‖b i‖)^2 * ‖f u‖) (spanY Y) :=
    ((hf.norm.const_mul _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  refine Integrable.mono' hint hm' (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (norm_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  unfold stepFn Set.indicator
  split <;> simp [norm_nonneg]

lemma small_int {Y : ℝ} (hy : 0 < Y) (z A : ℝ) (F : G → ℂ) :
    IntegrableOn (fun u => ‖smallSum Y z F u‖^2 * price A u) (spanY Y) :=
  step_sq hy smoothWin (fun _ => measurableSet_Ioc) _ (price_ct hy)

lemma big_int {Y A : ℝ} (hy : 0 < Y) (ha : 0 < A) (x z : ℝ) (F : G → ℂ) :
    IntegrableOn (fun u => ‖bigSum x z F u‖^2 / price A u) (spanY Y) := by
  have hn (u : ℝ) (hu : u ∈ Set.Icc (1/Y) 2) : price A u ≠ 0 :=
    (price_pos ha (lt_of_lt_of_le (by positivity : 0 < 1/Y) hu.1) hu.2).ne'
  simp only [div_eq_mul_inv (‖bigSum x z F _‖^2)]
  exact step_sq hy (hardWin x) (fun _ => measurableSet_Ioc) _ ((price_ct hy).inv₀ hn)

end B2.Polar
end

/- Cauchy -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

lemma integral_CS {S : Set ℝ} (hs : MeasurableSet S) {f g : ℝ → ℂ} {w : ℝ → ℝ}
    (hw : ∀ u ∈ S, 0 < w u) (hi : IntegrableOn (fun u => f u * g u) S)
    (hf : IntegrableOn (fun u => ‖f u‖^2 / w u) S)
    (hg : IntegrableOn (fun u => ‖g u‖^2 * w u) S)
    {B : ℝ} (hb : 0 < B) (hg' : (∫ u in S, ‖g u‖^2 * w u) ≤ B) :
    ‖∫ u in S, f u * g u‖^2 ≤ B * ∫ u in S, ‖f u‖^2 / w u := by
  let M := ‖∫ u in S, f u * g u‖
  have hm : 0 ≤ M := norm_nonneg _
  have hp (u : ℝ) (hu : u ∈ S) :
      2*B*M * ‖f u*g u‖ ≤ B^2*(‖f u‖^2 / w u) + M^2*(‖g u‖^2 * w u) := by
    rw [norm_mul]
    have hu' := hw u hu
    field_simp
    nlinarith only [sq_nonneg (B*‖f u‖-M*w u*‖g u‖)]
  have he := setIntegral_mono_on (hi.norm.const_mul (2*B*M))
    ((hf.const_mul (B^2)).add (hg.const_mul (M^2))) hs hp
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add (hf.const_mul _) (hg.const_mul _),
    integral_const_mul,integral_const_mul] at he
  have he' : 2*B*M*M ≤ B^2*(∫ u in S, ‖f u‖^2 / w u) + M^2*B :=
    (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity : 0 ≤ 2*B*M)).trans
      (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg' (sq_nonneg _))))
  apply (mul_le_mul_iff_right₀ hb).mp
  change B*M^2 ≤ _
  linarith only [he']

lemma product_int (x Y z : ℝ) (F : G → ℂ) :
    IntegrableOn (fun u => bigSum x z F u * smallSum Y z F u) (spanY Y) := by
  unfold bigSum smallSum
  simp only [sum_mul]
  simp only [mul_sum]
  exact integrable_finsetSum _ (fun m _ => integrable_finsetSum _ (fun d _ => step_int m d F))

lemma thin_CS {x Y z A B : ℝ} (hx : 0 < x) (hy : 0 < Y) (ha : 0 < A) (hb : 0 < B)
    {t : Finset G} {F : G → G → ℂ} (hf : ∀ k, Mult (F k))
    (hs : ∀ k ∈ t, (∫ u in spanY Y, ‖smallSum Y z (F k) u‖^2 * price A u) ≤ B) :
    (∑ k ∈ t, ‖∑ a ∈ thin x Y z, F k a * phi bump x a‖^2) ≤
      B * ∫ u in spanY Y, (∑ k ∈ t, ‖bigSum x z (F k) u‖^2) / price A u := by
  simp_rw [sum_div]
  rw [integral_finsetSum t (fun k _ => big_int hy ha x z (F k)),mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [thin_eq hx hy.le z (hf k)]
  exact integral_CS (show MeasurableSet (spanY Y) from measurableSet_Ioc)
    (fun _ hu => price_pos ha (lt_trans (by positivity : 0 < 1/Y) hu.1) hu.2)
    (product_int _ _ _ _) (big_int hy ha _ _ _) (small_int hy _ _ _) hb (hs _ hk)

end B2.Polar
end

/- Big -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

lemma big_model {x z u : ℝ} (hx : 0 < x) (hu : 0 < u) (hu' : u ≤ 2)
    {q : G} (χ : GaussianChar q) (b : G → ℂ) (k : G) :
    bigSum x z (rotated χ b k) u =
      poly2 (roughZone z (x*u))
        (fun m => stepFn (hardWin x m) (b m * gCharEval χ m) u) k := by
  let I := (hard x z).filter (fun m => u ∈ hardWin x m)
  have hi : I ⊆ hard x z := filter_subset _ _
  have hj : I ⊆ roughZone z (x*u) := by
    intro m hm
    obtain ⟨hm,h1,h2⟩ := mem_filter.mp hm
    have ha := (div_lt_iff₀ hx).mp h1
    have hb := (le_div_iff₀ hx).mp h2
    exact mem_filter.mpr ⟨(zone_mem (by positivity)).mpr ⟨by nlinarith,by nlinarith⟩,
      (mem_filter.mp hm).2⟩
  unfold bigSum poly2
  rw [← sum_subset hi,← sum_subset hj]
  · refine sum_congr rfl fun m hm => ?_
    simp only [stepFn,Set.indicator_of_mem (mem_filter.mp hm).2,rotated]
  · intro m hm hm'
    have he : u ∉ hardWin x m := by
      intro h
      obtain ⟨h1,h2⟩ := mem_filter.mp hm
      obtain ⟨ha,hb⟩ := (zone_mem (mul_pos hx hu)).mp h1
      refine hm' (mem_filter.mpr ⟨mem_filter.mpr ⟨(nz_mem (by positivity)).mpr
        ⟨nzN (by nlinarith),?_⟩,h2⟩,h⟩)
      have hc := (div_lt_iff₀ hx).mp h.1
      nlinarith
    simp only [stepFn,Set.indicator_of_notMem he,zero_mul]
  · intro m hm hm'
    exact Set.indicator_of_notMem (fun hu => hm' (mem_filter.mpr ⟨hm,hu⟩)) _

lemma big_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {X z x Y A : ℝ}, 1000000000 ≤ log X →
    0 < x → 1 ≤ Y → 0 < A → X^(0.95:ℝ) ≤ x/Y → 5 ≤ z → z ≤ X^(0.003:ℝ) →
    ∀ {n : ℕ}, 0 < n → 32*(n:ℝ)^2 ≤ X →
    ∀ {t : Finset G}, t ⊆ rect n → (t.card:ℝ) ≤ X^(0.004:ℝ) →
    ∀ {q : G} (χ : GaussianChar q) {b : G → ℂ}, q ≠ 0 → Mult b →
    (∫ u in spanY Y, (∑ k ∈ t, ‖bigSum x z (rotated χ b k) u‖^2) / price A u) ≤
      (K*x/log z)^2*(1/A) := by
  obtain ⟨K,hK,h⟩ := rough_zone
  refine ⟨K,hK,?_⟩
  intro X z x Y A hX hx hy ha hxy hz hz' n hn hn' t ht hc q χ b hq hb
  have hy0 : 0 < Y := by linarith
  have hl := log_pos (by linarith : 1 < z)
  obtain ⟨hi,hj⟩ := wall_int ha hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (sq_nonneg _))
  rw [← integral_const_mul]
  have hi' : IntegrableOn (fun u => (∑ k ∈ t, ‖bigSum x z (rotated χ b k) u‖^2) / price A u)
      (spanY Y) := by
    simp_rw [sum_div]
    exact integrable_finsetSum t (fun _ _ => big_int hy0 ha _ _ _)
  apply setIntegral_mono_on hi' (hi.const_mul _) measurableSet_Ioc
  intro u hu
  have hu0 := lt_trans (by positivity : 0 < 1/Y) hu.1
  have hxu : X^(0.95:ℝ) ≤ x*u :=
    hxy.trans ((show x/Y = x*(1/Y) by ring).trans_le (mul_le_mul_of_nonneg_left hu.1.le hx.le))
  obtain ⟨hcard,he⟩ := h hX hxu hz hz' hn hn' ht hc
  let a (m : G) := stepFn (hardWin x m) (b m * gCharEval χ m) u
  have hv : (∑ m ∈ roughZone z (x*u), ‖a m‖^2) ≤ K*(x*u)/log z := by
    refine le_trans ?_ hcard
    have hw (m : G) : ‖a m‖^2 ≤ 1 := by
      have hh := (mul_le_of_le_one_right (norm_nonneg (b m)) (norm_gCharEval_le_one hq χ m)).trans (hb.2.1 m)
      unfold a stepFn Set.indicator
      split
      · rw [norm_mul]
        simpa using pow_le_pow_left₀ (by positivity) hh 2
      · norm_num
    simpa using sum_le_sum (s:=roughZone z (x*u)) (fun m _ => hw m)
  simp_rw [big_model hx hu0 hu.2 χ b]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (price_pos ha hu0 hu.2).le
  exact ((he a).trans (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq (by ring)

end B2.Polar
end

/- Range -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


def topY (X : ℝ) := exp (log X/100)
def smallZ (X L : ℝ) := exp (log X/L)
def pivot (X L : ℝ) := log X/L^16

lemma ranges {X L H : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L) :
    1000000000 ≤ log X ∧ 1 ≤ topY X ∧ 0 < pivot X L ∧
    5 ≤ smallZ X L ∧ smallZ X L ≤ X^(0.003:ℝ) ∧
    X^(0.95:ℝ) ≤ (X/L^26)/topY X ∧
    L^26 ≤ exp ((log X/100)/(4*log (smallZ X L))) := by
  have h0 := (exp_pos _).trans_le hl
  have h1 : 1 ≤ L := by linarith [large hl]
  have h2 : 1000000 ≤ L := by linarith [add_one_le_exp 1000000]
  have hx : 0 < X := by linarith only [hs.1]
  have h3 : L^2 ≤ log X := (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 100000)).trans
    ((scale_limit hs.1 h0).mp hs.2.1)
  have h4 : 1000000000 ≤ log X := by nlinarith
  have hx' : 0 < log X := by linarith
  have h5 : 5 ≤ log X/L := (le_div_iff₀ h0).mpr (by nlinarith)
  have h6 : 26 * log L ≤ L/400 := by
    have ht := lgR hl
    have hw := mul_le_mul_of_nonneg_right (show (20800:ℝ) ≤ exp (log L/2) by
      linarith [add_one_le_exp (log L/2)]) (exp_pos (log L/2)).le
    rw [← exp_add,add_halves,exp_log h0] at hw
    linarith only [hw,add_one_le_exp (log L/2)]
  refine ⟨h4,one_le_exp_iff.mpr (by positivity),by unfold pivot; positivity,?_,?_,?_,?_⟩
  · unfold smallZ
    linarith [add_one_le_exp (log X/L)]
  · rw [smallZ,rpow_def_of_pos hx,exp_le_exp,div_le_iff₀ h0]
    nlinarith
  · rw [topY,rpow_def_of_pos hx,← log_le_log_iff (exp_pos _) (by positivity),
      log_div (by positivity) (by positivity),log_div hx.ne' (by positivity),log_exp,log_exp,log_pow]
    push_cast
    nlinarith
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow,smallZ,log_exp]
    push_cast
    refine h6.trans_eq ?_
    field_simp; norm_num

lemma thick_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {X L H x : ℝ}, Scales X L H → exp 1000000 ≤ L → 0 < x →
    ((thick x (topY X) (smallZ X L)).card:ℝ) ≤ C*x/L^26 := by
  obtain ⟨C,hC,h⟩ := thick_count
  refine ⟨2*C,by positivity,?_⟩
  intro X L H x hs hl hx
  obtain ⟨_,_,_,hz,_,_,hu⟩ := ranges hs hl
  have h0 := (exp_pos _).trans_le hl
  have hi := h _ (2*x) (log X/100) hz (by positivity)
  have hsub : thick x (topY X) (smallZ X L) ⊆
      (nzDisc (2*x)).filter (heavy (smallZ X L) (log X/100)) := by
    intro a ha
    obtain ⟨hr,ha⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ring_in hx hr,?_⟩
    have hh := log_le_log (exp_pos _) ha.le
    rw [log_exp] at hh
    exact hh
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul (Nat.cast_le.mpr (card_le_card hsub)) hu (by positivity)
    (Nat.cast_nonneg _)).trans (hi.trans_eq (by ring))

lemma thick_energy {x Y z L C : ℝ} (hx : 0 < x)
    (hc : ((thick x Y z).card:ℝ) ≤ C*x/L^26)
    {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {b : G → ℂ} (hb : Mult b)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ x)
    {t : Finset G} (ht : t ⊆ rect n) :
    (∑ k ∈ t, ‖∑ a ∈ thick x Y z, rotated χ b k a * phi bump x a‖^2) ≤
      96000*C*(x/L^13)^2 := by
  have hx1 : 1 ≤ x := by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  let U := thick x Y z
  let f := cf χ b bump x
  have he (k : G) :
      ∑ a ∈ U, rotated χ b k a * phi bump x a = poly2 U f k := by
    unfold poly2
    exact sum_congr rfl fun a _ => by unfold rotated f cf; ring
  change (∑ k ∈ t, ‖∑ a ∈ U, rotated χ b k a * phi bump x a‖^2) ≤ _
  simp_rw [he]
  have h := hybrid_rect hx1 (s:=U) (fun _ ha => (ring_iff hx).mp (mem_filter.mp ha).1) hn hn' ht f
  have h1 : ∑ a ∈ U, ‖f a‖^2 ≤ C*x/L^26*2^2 := by
    have hh := sum_le_sum (s:=U) (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (cf_norm (x:=x) hq χ hb cutoff a) 2)
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hc (by norm_num))
  exact (h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq (by ring)

end B2.Polar
end

/- Strong -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


def strongFar {q : G} (χ : GaussianChar q) (f : G → ℂ) (X L : ℝ) (k : G) :=
  ∀ v : ℝ, |v| ≤ log X →
    40*log L ≤ loss X (fun p => f p * gCharEval χ p * arch k.re ((k.im:ℝ)/2-v) p)
def StrongExceptional : Prop :=
  ∀ B : ℝ, 1 ≤ B →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧
    ∀ (X L H x : ℝ) (f : G → ℂ) (j : ℕ) (q : G) (χ : GaussianChar q) (n : ℕ),
    Scales X L H → Mult f → j < 4 → (∀ u, IsUnit u → f u = g u ^ j) →
    L₀ ≤ L → X/L^26 < x → x ≤ B^2*X → 1 ≤ N q → N q ≤ L^4 →
    0 < n → 4*(n:ℝ) ≤ radial X L H →
    (∀ k ∈ exceptions χ f L n j, strongFar χ f X L k) →
    ∑ k ∈ exceptions χ f L n j, ‖poly2 (support x L) (cf χ f bump x) k‖^2 ≤ (C*x/L^13)^2
theorem discrete_of_strong (h : StrongExceptional) : Discrete := by
  refine ⟨bump,cutoff,?_⟩
  intro B hB
  obtain ⟨C,T,hC,hT,he⟩ := h B hB
  refine ⟨C+110000,max T (exp 1000000),by positivity,hT.trans (le_max_left _ _),?_⟩
  intro X L H x f j q χ n hs hf hj hL hx hbx hq hq' hd hn hr
  obtain ⟨hT',hl⟩ := max_le_iff.mp hL
  have h2 := hT.trans hT'
  have hL' : 0 < L := by linarith
  have hX : 0 < X := by linarith [hs.1]
  have hx' := (show 0 < X/L^26 by positivity).trans hx
  have hqn : q ≠ 0 := by intro hq0; norm_num [N,hq0,Zsqrtd.norm_zero] at hq
  rcases hj with ⟨hf0,_⟩|⟨hj,hju⟩
  · simp [hf0,spectrum,cf,sq_nonneg]
  have hlg : 1 ≤ log X := (le_log_iff_exp_le hX).mpr (by linarith [hs.1,exp_one_lt_d9])
  have h0 : ∀ k ∈ exceptions χ f L n j, strongFar χ f X L k := by
    intro k hk v hv
    obtain ⟨hk,_,ha'⟩ := mem_filter.mp hk
    obtain ⟨hm,ht⟩ := rect_mem.mp hk
    have ht' : |(k.im:ℝ)/2| ≤ radial X L H := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [rect_abs ht,abs_nonneg (k.im:ℝ)]
    exact raw (X:=X) (L:=L) (H:=H) (f:=f) (j:=j) χ k.re ((k.im:ℝ)/2) v hX.le hlg hj hqn hd ha'
      ((rect_abs hm).trans hr) ht' hv
  have h1 := he X L H x f j q χ n hs hf hj hju hT' hx hbx hq hq' hn hr h0
  have h3 := quiet_estimate hqn χ hf hs hl hx hn hr
    (filter_subset (fun k => ¬ loud χ f L k) (rect n)) (fun _ hk => (mem_filter.mp hk).2)
  rw [partition hx' χ hf hju n]
  refine (add_le_add h1 h3).trans ?_
  have h4 : C^2 + 11000000000 ≤ (C+110000)^2 := by nlinarith
  calc
    _ = (C^2+11000000000)*(x/L^13)^2 := by ring
    _ ≤ (C+110000)^2*(x/L^13)^2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = _ := by ring


def StrongSparse : Prop :=
  ∀ B : ℝ, 1 ≤ B →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧
    ∀ (X L H x : ℝ) (f : G → ℂ) (j : ℕ) (q : G) (χ : GaussianChar q) (n : ℕ),
    Scales X L H → Mult f → j < 4 → (∀ u, IsUnit u → f u = g u ^ j) →
    L₀ ≤ L → X/L^26 < x → x ≤ B^2*X → 1 ≤ N q → N q ≤ L^4 →
    0 < n → 4*(n:ℝ) ≤ radial X L H →
    ∀ t ⊆ rect n, (t.card:ℝ) ≤ X^(0.004:ℝ) →
    (∀ k ∈ t, admiss q χ j k) → (∀ k ∈ t, strongFar χ f X L k) →
    ∑ k ∈ t, wt2 χ f x L k ≤ (C*x/L^13)^2

theorem strong_of_sparse (h : StrongSparse) : StrongExceptional := by
  intro B hB
  obtain ⟨C,T,hC,hT,he⟩ := h B hB
  obtain ⟨U,hU,hu⟩ := thinning
  have hc := errC_pos hB
  refine ⟨C+2*errC B+1,max T U,by positivity,hU.trans (le_max_right _ _),?_⟩
  intro X L H x f j q χ n hs hf hj hju hL hx hbx hq hq' hn hn' hd
  obtain ⟨h1,h2⟩ := max_le_iff.mp hL
  have hl : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hqn : q ≠ 0 := nzN (by linarith)
  obtain ⟨t,ht,hcard,ht'⟩ := hu (j:=j) χ hs h2 hB hx hbx hqn hf hn hn'
  have hh := he X L H x f j q χ n hs hf hj hju h1 hx hbx hq hq' hn hn' t
    (ht.trans (filter_subset _ _)) hcard (fun _ hk => (mem_filter.mp (ht hk)).2.2)
    (fun _ hk => hd _ (ht hk))
  refine ht'.trans ((add_le_add hh (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ hl (by norm_num : 26 ≤ 65)))).trans ?_)
  have h3 : C^2 + 2*errC B ≤ (C + 2*errC B + 1)^2 := by nlinarith only [hc,hC,mul_pos hc hC,sq_nonneg (errC B)]
  calc
    _ = (C^2 + 2*errC B)*(x/L^13)^2 := by ring
    _ ≤ (C + 2*errC B + 1)^2*(x/L^13)^2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = _ := by ring

end B2.Polar
end

/- Distance -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


lemma band_cost : ∃ L₀ : ℝ, ∀ {L : ℝ}, L₀ ≤ L →
    (∑ p ∈ band L, (1:ℝ)/gnorm p) ≤ 2*log L := by
  obtain ⟨C,hC,h⟩ := gMertens_sum_inv_error
  refine ⟨max (exp 1000000) (exp (1+C)),?_⟩
  intro L hl
  obtain ⟨hl,hc⟩ := max_le_iff.mp hl
  have hl' := large hl
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hlog : 1+C ≤ log L := (le_log_iff_exp_le h0).mpr hc
  let w := cut L 0.05
  let z := cut L 0.96
  have hw : 1 ≤ log (w:ℝ) := (one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 0.05)).trans
    (cut_log h1 (by norm_num)).1
  have hw' : 2 ≤ w := by
    have hm : 2 ≤ (w:ℝ) := by
      have hwp : 0 < (w:ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
      linarith [log_le_sub_one_of_pos hwp]
    exact_mod_cast hm
  have hwz : w ≤ z := Nat.ceil_mono (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le h1 (by norm_num)))
  have hz : 1 ≤ log (z:ℝ) := (one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 0.96)).trans
    (cut_log h1 (by norm_num)).1
  have hz' : log (z:ℝ) ≤ 2*L :=
    (cut_log h1 (by norm_num : (0:ℝ) ≤ 0.96)).2.trans
      (mul_le_mul_of_nonneg_left (by simpa using rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.96:ℝ) ≤ 1)) (by norm_num))
  have ht : log (log (z:ℝ)/log (w:ℝ)) ≤ 1+log L := by
    refine (log_le_log (div_pos (by linarith) (by linarith))
      ((div_le_self (by linarith) hw).trans hz')).trans ?_
    rw [log_mul (by norm_num) h0.ne']
    linarith only [log_two_rng.2]
  have he := (abs_le.mp (h w z hw' hwz)).2
  change (∑ p ∈ gPrimeAnnulus w z, (1:ℝ)/gnorm p) ≤ _
  linarith only [he,ht,hlog,div_le_self hC.le hw]

lemma full_loss {q : G} {χ : GaussianChar q} {f : G → ℂ} {X L : ℝ} {k : G}
    (hf : Mult (rotated χ f k)) (hu : ∀ e, IsUnit e → rotated χ f k e = 1)
    (h : strongFar χ f X L k) (v : ℝ) (hv : |v| ≤ log X) :
    40*log L ≤ idealLoss X (rotated χ f k) v := by
  rw [← ideal_loss hf hu]
  refine (h v hv).trans_eq ?_
  refine congrArg (loss X) (funext fun z => ?_)
  rw [rotated,phase2]
  have he : arch k.re ((k.im:ℝ)/2-v) z =
      arch k.re ((k.im:ℝ)/2) z * arch 0 (-v) z := by
    unfold arch
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

lemma omit_loss {q : G} (χ : GaussianChar q) {f : G → ℂ} {X L : ℝ} {k : G}
    (hf : Mult (rotated χ f k)) (v : ℝ) :
    idealLoss X (rotated χ f k) v ≤ idealLoss X (rotated χ (omitBand L f) k) v +
      ∑ p ∈ band L, (1:ℝ)/gnorm p := by
  let U := gPrimaryPrimes ⌊X⌋₊
  let V := U.filter (fun p => p ∈ band L)
  have hs : V ⊆ band L := fun _ hp => (mem_filter.mp hp).2
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)))
  unfold idealLoss V
  rw [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hp' := (mem_gPrimaryPrimes.mp hp).1
  by_cases h : p ∈ band L
  · have he : hits (band L) p ≠ ∅ := nonempty_iff_ne_empty.mp ⟨p,mem_filter.mpr ⟨h,dvd_refl p⟩⟩
    have hh : ‖rotated χ f k p * arch 0 (-v) p‖ ≤ 1 := by
      rw [norm_mul,show ‖arch 0 (-v) p‖ = 1 by simp [arch,Complex.norm_exp],mul_one]
      exact hf.2.1 p
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hh)).1
    rw [ite_eq_left h,show rotated χ (omitBand L f) k p = 0 by simp [rotated,omitBand,he],
      zero_mul,Complex.zero_re,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have he : hits (band L) p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hr,hd⟩ := mem_filter.mp hr
    exact primaryPrime_not_dvd_of_ne (band_data hr).1 hp' (by rintro rfl; contradiction) hd
  simp [h,rotated,omitBand,he]

end B2.Polar
end

/- Endpoint -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

def SmoothRMS : Prop :=
  ∃ C L₀ : ℝ, 0 < C ∧ ∀ {X L : ℝ}, 3 ≤ X → L₀ ≤ L →
    L^100000 ≤ log X → ∀ F : G → ℂ, Mult F → (∀ u, IsUnit u → F u = 1) →
    (∀ v : ℝ, |v| ≤ log X → 38*log L ≤ idealLoss X F v) →
    (∫ u in spanY (topY X),
      ‖smallSum (topY X) (smallZ X L) F u‖^2 * price (pivot X L) u) ≤ C*(log X)^3/L^44

lemma smooth_ring (h : SmoothRMS) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ {X L H x : ℝ}, Scales X L H → L₀ ≤ L → X/L^26 < x →
    ∀ {n : ℕ}, 0 < n → 4*(n:ℝ) ≤ radial X L H →
    ∀ {t : Finset G}, t ⊆ rect n → (t.card:ℝ) ≤ X^(0.004:ℝ) →
    ∀ {q : G} (χ : GaussianChar q) {b : G → ℂ}, q ≠ 0 → Mult b →
    (∀ k ∈ t, ∀ u, IsUnit u → rotated χ b k u = 1) →
    (∀ k ∈ t, ∀ v : ℝ, |v| ≤ log X → 38*log L ≤ idealLoss X (rotated χ b k) v) →
    ∑ k ∈ t, ‖poly2 (ringSet x) (cf χ b bump x) k‖^2 ≤ C*(x/L^13)^2 := by
  obtain ⟨C,M,hC,hs⟩ := h
  obtain ⟨K,hK,hbig⟩ := big_bound
  obtain ⟨J,hJ,htail⟩ := thick_bound
  refine ⟨4*(C*K^2+96000*J),max M (exp 1000000),by positivity,?_⟩
  intro X L H x hscale hL hx n hn hr t ht hc q χ b hq hb hu hd
  obtain ⟨hm,hl⟩ := max_le_iff.mp hL
  obtain ⟨hX,hY,hA,hz,hz',hxy,_⟩ := ranges hscale hl
  have hL0 := (exp_pos _).trans_le hl
  have hX0 : 0 < X := by linarith only [hscale.1]
  have hlog : 0 < log X := by linarith
  have hx0 := (by positivity : 0 < X/L^26).trans hx
  let Y := topY X
  let z := smallZ X L
  have hY0 : 0 < Y := exp_pos _
  have hu' := hbig hX hx0 hY hA (hxy.trans (div_le_div_of_nonneg_right hx.le hY0.le)) hz hz'
    hn (samples hscale hl hr) ht hc χ hq hb
  let F := rotated χ b
  have hF (k : G) : Mult (F k) := rotated_mult hq χ hb k
  have hi : ∑ k ∈ t, ‖∑ a ∈ thin x Y z, F k a * phi bump x a‖^2 ≤ C*K^2*(x/L^13)^2 := by
    have hp : 0 < C*(log X)^3/L^44 := by positivity
    have hd' := hs hscale.1 hm ((scale_limit hscale.1 hL0).mp hscale.2.1)
    refine (thin_CS hx0 hY0 hA hp hF (fun k hk => hd' (F k) (hF k) (hu k hk) (hd k hk))).trans
      ((mul_le_mul_of_nonneg_left hu' hp.le).trans_eq ?_)
    rw [pivot,smallZ,log_exp]
    field_simp
  have hcut : 1 ≤ (cut L 0.96:ℝ) := by exact_mod_cast Nat.ceil_pos.mpr (exp_pos (L^(0.96:ℝ)))
  have hn' := cofactor_size hscale hl hx hr zero_lt_one hcut
  rw [div_one] at hn'
  have he := thick_energy hx0 (htail hscale hl hx0) hq χ hb hn hn' ht
  let W (s : Finset G) (k : G) := ∑ a ∈ s, F k a * phi bump x a
  have hbound (k : G) : ‖poly2 (ringSet x) (cf χ b bump x) k‖^2 ≤
      4*(‖W (thin x Y z) k‖^2 + ‖W (thick x Y z) k‖^2) := by
    have heq : poly2 (ringSet x) (cf χ b bump x) k =
        W (thin x Y z) k + W (thick x Y z) k := by
      unfold W thin thick F
      rw [sum_filter,sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      simp only [cf,rotated,← not_le]
      split_ifs <;> ring
    rw [heq]
    simpa using sum3 (W (thin x Y z) k) 0 (W (thick x Y z) k)
  refine (sum_le_sum (s:=t) fun k _ => hbound k).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hi he) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end B2.Polar
end

/- Boxes -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


theorem sparse_of_rms (h : SmoothRMS) : StrongSparse := by
  obtain ⟨C,M,hC,hmain⟩ := smooth_ring h
  obtain ⟨W,hW⟩ := band_cost
  intro B _
  refine ⟨2*√C,max M (max W (exp 1000000)),by positivity,
    (show (2:ℝ) ≤ exp 1000000 by linarith [add_one_le_exp 1000000]).trans
      ((le_max_right _ _).trans (le_max_right _ _)),?_⟩
  intro X L H x f j q χ n hs hf _ hj hL hx _ hq _ hn hr t ht hc had hd
  obtain ⟨hm,hL⟩ := max_le_iff.mp hL
  obtain ⟨hw,hl⟩ := max_le_iff.mp hL
  have h0 := (exp_pos _).trans_le hl
  have hX : 0 < X := by linarith only [hs.1]
  have hx0 := (by positivity : 0 < X/L^26).trans hx
  have hqn := nzN (by linarith only [hq] : 0 < N q)
  have hu := fun k hk => rotated_units (attenuation.refl hf) hj (had k hk)
  have hv := fun k hk => full_loss (rotated_mult hqn χ hf k) (hu k hk) (hd k hk)
  have hl1 : 0 ≤ log L := log_nonneg (by linarith [large hl])
  have h1 := hmain hs hm hx hn hr ht hc χ hqn hf hu
    (fun k hk v h => (show 38 * log L ≤ 40 * log L by linarith).trans (hv k hk v h))
  have h2 := hmain hs hm hx hn hr ht hc χ hqn (omit_mult hf L)
    (fun k hk => rotated_units (attenuation.omit hf L) hj (had k hk)) (by
      intro k hk v h
      have h3 := omit_loss (X:=X) (L:=L) χ (rotated_mult hqn χ hf k) v
      linarith only [hv k hk v h,h3,hW hw])
  have hh : (√C*x/L^13)^2 = C*(x/L^13)^2 := by
    rw [div_pow,mul_pow,sq_sqrt hC.le,div_pow,mul_div_assoc]
  rw [← hh] at h1 h2
  have he := energy_diff (a:=poly2 (ringSet x) (cf χ f bump x))
    (b:=poly2 (ringSet x) (cf χ (omitBand L f) bump x))
    (Y:=√C*x/L^13) (by positivity) h1 h2
  simp only [wt2,ring_recover χ f hx0]
  exact he.trans_eq (by ring)

end B2.Polar
end

theorem boxes_of_rms (h : B2.Polar.SmoothRMS) : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∀ U : Set ℂ, Bornology.IsBounded U → MeasurableSet U → MeasureTheory.volume U = 1 →
    (∃ s : Finset (ℝ → ℂ), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧ frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ ∀ (X L H : ℝ) (f : GaussianInt → ℂ) (j : ℕ) (γ : ℂ),
    3 ≤ X → B f → J f j → L₀ ≤ L → L ≤ Real.log X ^ (1/100000 : ℝ) → Real.exp (L^(0.995 : ℝ)) ≤ H → H ≤ X →
    let Y := Real.sqrt H
    let R := Real.sqrt X
    let M := 2*L^30*R/Y+10*Real.log X
    40*Real.log L ≤ D X (if γ = 0 then 1 else L^4) M M f j →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.91 : ℝ)) := by
  exact boxes_of_discrete (B2.Polar.discrete_of_strong (B2.Polar.strong_of_sparse (B2.Polar.sparse_of_rms h)))
