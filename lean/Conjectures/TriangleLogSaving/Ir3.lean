import Mathlib
import Conjectures.TriangleLogSaving.Ix1
import Conjectures.TriangleLogSaving.Ix3

/- IR3. Compare two good prime rows by a logarithmic mesh, retaining
the square of the Lipschitz error. Apply IX3 on the resulting positive
measure set of translations and return to the individual samples. -/
open Real Finset MeasureTheory Filter intervalIntegral
namespace LogRigidity
noncomputable section

def e (t : ℝ) := Complex.exp (Complex.I * (t:ℂ))
def L := log (5/4:ℝ)
def pt (Y : ℝ) (k : ℕ) := log ((k:ℝ)/Y)
def R (X : ℕ) := Finset.Icc X (5*X/4)
def mass (X p : ℕ) (E : ℕ → ℝ) := ∑ k ∈ R X, if p ∣ k then E k else 0

lemma Llo : (1:ℝ)/5 ≤ L := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/5)
  have hi : Real.log (5/4:ℝ) = -Real.log (4/5:ℝ) := by rw [← Real.log_inv]; norm_num
  unfold L
  linarith

lemma Lhi : L ≤ 1 := by
  unfold L
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)]

lemma point {Y : ℝ} {k : ℕ} (hY : 0 < Y) (hk : Y ≤ k) :
    0 ≤ pt Y k := log_nonneg ((one_le_div hY).mpr hk)

lemma mesh {Y : ℝ} {k : ℕ} (hY : 0 < Y) (hk : Y ≤ k) :
    0 ≤ pt Y (k+1) - pt Y k ∧ pt Y (k+1) - pt Y k ≤ 1/Y ∧
    ((k:ℝ)+1 ≤ 2*Y → 1/(2*Y) ≤ pt Y (k+1) - pt Y k) := by
  have hk' := hY.trans_le hk
  have hu := log_le_sub_one_of_pos (by positivity : 0 < ((k:ℝ)+1)/k)
  have hl := log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ)/(k+1))
  rw [log_div (by positivity) (by positivity)] at hu hl
  unfold pt
  push_cast
  rw [log_div (by positivity) hY.ne',log_div hk'.ne' hY.ne',sub_sub_sub_cancel_right]
  refine ⟨sub_nonneg.mpr (log_le_log hk' (by linarith)),hu.trans ?_,fun hz => ?_⟩
  · field_simp
    linarith
  · apply le_trans (b := 1-(k:ℝ)/(k+1)) _ (by linarith)
    field_simp
    linarith

lemma approx_end {T Y : ℝ} (hY : 0 < Y) (hY' : Y ≤ (⌊Y*Real.exp T⌋₊:ℝ)) :
    pt Y ⌊Y*Real.exp T⌋₊ ≤ T ∧ T - pt Y ⌊Y*Real.exp T⌋₊ ≤ 1/Y := by
  let m := ⌊Y*Real.exp T⌋₊
  have he : (m:ℝ) ≤ Y*Real.exp T := Nat.floor_le (by positivity)
  have he' : Y*Real.exp T < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hp := hY.trans_le hY'
  constructor
  · exact (log_le_iff_le_exp (div_pos hp hY)).mpr ((div_le_iff₀ hY).mpr (by linarith))
  · have ht : T ≤ pt Y (m+1) := by
      apply (le_log_iff_exp_le (by positivity)).mpr
      rw [le_div_iff₀ hY]
      push_cast
      linarith
    exact (sub_le_sub ht (le_refl (pt Y m))).trans (mesh hY hY').2.1

lemma endpoints {Y T : ℝ} (hY : 100 ≤ Y) (hT : 1/10 ≤ T) :
    let i := ⌊Y⌋₊+1
    let j := ⌊Y*Real.exp T⌋₊
    i ≤ j ∧ Y ≤ i ∧ pt Y i ≤ 1/Y ∧ pt Y j ≤ T ∧ T - pt Y j ≤ 1/Y := by
  intro i j
  have hp : 0 < Y := by linarith
  have hi : Y ≤ (i:ℝ) := by unfold i; push_cast; exact (Nat.lt_floor_add_one Y).le
  have hi' : (i:ℝ) ≤ Y+1 := by unfold i; push_cast; linarith [Nat.floor_le hp.le]
  have hij : i ≤ j := Nat.le_floor (by nlinarith [Real.add_one_le_exp T])
  refine ⟨hij,hi,?_,approx_end hp (hi.trans (by exact_mod_cast hij : (i:ℝ) ≤ j))⟩
  apply (log_le_sub_one_of_pos (div_pos (hp.trans_le hi) hp)).trans
  field_simp
  linarith

lemma tri {x y z : ℂ} : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa [dist_eq_norm] using dist_triangle x y z

lemma exp_mem {t : ℝ} (ht : t ∈ Set.Icc 0 L) : Real.exp t ∈ Set.Icc (1:ℝ) (5/4) :=
  ⟨one_le_exp_iff.mpr ht.1, (le_log_iff_exp_le (by norm_num)).mp ht.2⟩

lemma exp_lip {t u : ℝ} (ht : t ∈ Set.Icc 0 L) (hu : u ∈ Set.Icc 0 L) :
    |Real.exp t - Real.exp u| ≤ 2*|t-u| := by
  have aux (x y : ℝ) (hx : x ∈ Set.Icc 0 L) (hxy : y ≤ x) :
      Real.exp x - Real.exp y ≤ 2*(x-y) := by
    have h1 := Real.add_one_le_exp (y-x)
    rw [Real.exp_sub,le_div_iff₀ (exp_pos _)] at h1
    linarith [mul_le_mul_of_nonneg_right (exp_mem hx).2 (sub_nonneg.mpr hxy),sub_nonneg.mpr hxy]
  rcases le_total u t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux t u ht h
  · rw [abs_sub_comm,abs_sub_comm t u,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux u t hu h

lemma cont {G : ℝ → ℂ} {D : ℝ} (hp : 0 ≤ D)
    (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ D*|x-y|) :
    ContinuousOn G (Set.Icc 0 L) := by
  apply LipschitzOnWith.continuousOn (K := ⟨D,hp⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,Real.dist_eq]
  exact hl _ hx _ hy

lemma data {F : ℝ → ℂ} {D : ℝ} (hp : 0 ≤ D)
    (hl : ∀ x ∈ Set.Icc 1 (5/4:ℝ), ∀ y ∈ Set.Icc 1 (5/4:ℝ),
      ‖F x-F y‖ ≤ D*|x-y|) :
    ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L,
      ‖F (Real.exp x)-F (Real.exp y)‖ ≤ (2*D)*|x-y| := by
  intro x hx y hy
  exact (hl _ (exp_mem hx) _ (exp_mem hy)).trans
    ((mul_le_mul_of_nonneg_left (exp_lip hx hy) hp).trans (le_of_eq (by ring)))


lemma pt_mono {Y : ℝ} (hY : 0 < Y) {k j : ℕ} (hk : Y ≤ k) (h : k ≤ j) :
    pt Y k ≤ pt Y j :=
  log_le_log (div_pos (hY.trans_le hk) hY)
    (div_le_div_of_nonneg_right (by exact_mod_cast h) hY.le)

lemma transfer {i j : ℕ} {Y T A : ℝ} {f : ℝ → ℝ} {F : ℕ → ℝ}
    (hy : 0 < Y) (hi : Y ≤ i) (hij : i ≤ j) (hj : pt Y j ≤ T)
    (hT : T ≤ 1) (hA : 0 ≤ A) (hf : ContinuousOn f (Set.Icc 0 T))
    (hf' : ∀ x ∈ Set.Icc 0 T, f x ≤ 4)
    (hF : ∀ k ∈ Ico i j, 0 ≤ F k)
    (h : ∀ k ∈ Ico i j, ∀ t ∈ Set.Icc (pt Y k) (pt Y (k+1)), f t ≤ F k + A) :
    (∫ t in Set.Icc 0 T, f t) ≤ (1/Y)*(∑ k ∈ Ico i j, F k) + A +
        4*(pt Y i+(T-pt Y j)) := by
  have ha := point hy hi
  have hb := pt_mono hy hi hij
  have hc := ha.trans hb
  have ht := hc.trans hj
  have int {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
      IntervalIntegrable f volume x y :=
    ContinuousOn.intervalIntegrable_of_Icc hxy (hf.mono (Set.Icc_subset_Icc hx hy))
  have bound {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
      (∫ t in x..y, f t) ≤ 4*(y-x) := by
    have hu : (∫ t in x..y, f t) ≤ ∫ _ in x..y, (4:ℝ) :=
      integral_mono_on hxy (int hx hxy hy) (continuous_const.intervalIntegrable _ _)
        (fun t ht => hf' t (Set.Icc_subset_Icc hx hy ht))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hu
  have sub (k : ℕ) (hk : k ∈ Ico i j) :
      0 ≤ pt Y k ∧ pt Y k ≤ pt Y (k+1) ∧ pt Y (k+1) ≤ T := by
    obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
    have hky := hi.trans (show (i:ℝ) ≤ k by exact_mod_cast hk1)
    exact ⟨point hy hky,pt_mono hy hky (by omega),
      (pt_mono hy (hi.trans (by exact_mod_cast (show i ≤ k+1 by omega) : (i:ℝ) ≤ ((k+1:ℕ):ℝ)))
        (show k+1 ≤ j from hk2)).trans hj⟩
  have hu : (∑ k ∈ Ico i j, ∫ t in pt Y k..pt Y (k+1), f t) ≤
      ∑ k ∈ Ico i j, ((1/Y)*F k + (pt Y (k+1)-pt Y k)*A) := by
    apply sum_le_sum
    intro k hk
    obtain ⟨h1,h2,h3⟩ := sub k hk
    have he : (∫ t in pt Y k..pt Y (k+1), f t) ≤ ∫ _ in pt Y k..pt Y (k+1), F k+A :=
      integral_mono_on h2 (int h1 h2 h3) (continuous_const.intervalIntegrable _ _) (h k hk)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_add] at he
    exact he.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mesh hy (hi.trans (by exact_mod_cast (mem_Ico.mp hk).1 :
        (i:ℝ) ≤ k))).2.1 (hF k hk)) le_rfl)
  rw [sum_integral_adjacent_intervals_Ico hij (fun k hk => int (sub k (mem_Ico.mpr hk)).1 (sub k (mem_Ico.mpr hk)).2.1 (sub k (mem_Ico.mpr hk)).2.2),
    sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sum_Ico_sub _ hij] at hu
  have e1 := integral_add_adjacent_intervals (int le_rfl ha (hb.trans hj)) (int ha hb hj)
  have e2 := integral_add_adjacent_intervals (int le_rfl hc hj) (int hc hj le_rfl)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  linarith only [hu,e1,e2,bound le_rfl ha (hb.trans hj),bound hc hj le_rfl,
    mul_le_of_le_one_left hA (by linarith : pt Y j-pt Y i ≤ 1)]

lemma back {X : ℕ} {A : ℝ} {f : ℝ → ℝ} (hx : 0 < (X:ℝ)) (hA : 0 ≤ A)
    (hf : ContinuousOn f (Set.Icc 0 L)) (hf0 : ∀ t, 0 ≤ f t)
    (hf' : ∀ t ∈ Set.Icc 0 L, f t ≤ 4)
    (h : ∀ u ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, |u-t| ≤ 1/(X:ℝ) → f u ≤ 2*f t+A) :
    (∑ k ∈ R X, f (pt X k))/(X:ℝ) ≤ 4*(∫ t in Set.Icc 0 L, f t) + 2*A+4/X := by
  let j := 5*X/4
  have hij : X ≤ j := by unfold j; omega
  have h1 : 5*(X:ℝ) ≥ 4*j := by exact_mod_cast (show 5*X ≥ 4*j by unfold j; omega)
  have hj : pt X j ≤ L := log_le_log (div_pos (hx.trans_le (by exact_mod_cast hij)) hx)
    ((div_le_iff₀ hx).mpr (by linarith))
  have ha : pt X X = 0 := by unfold pt; rw [div_self hx.ne',log_one]
  have hb := point hx (show (X:ℝ) ≤ j by exact_mod_cast hij)
  have sub (k : ℕ) (hk : k ∈ Ico X j) :
      0 ≤ pt X k ∧ pt X k ≤ pt X (k+1) ∧ pt X (k+1) ≤ L := by
    obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
    have hk' : (X:ℝ) ≤ k := by exact_mod_cast hk1
    exact ⟨point hx hk',pt_mono hx hk' (by omega),
      (pt_mono hx (by exact_mod_cast (show X ≤ k+1 by omega) : (X:ℝ) ≤ ((k+1:ℕ):ℝ)) (show k+1 ≤ j from hk2)).trans hj⟩
  have int (k : ℕ) (hk : k ∈ Ico X j) :
      IntervalIntegrable f volume (pt X k) (pt X (k+1)) :=
    ContinuousOn.intervalIntegrable_of_Icc (sub k hk).2.1
      (hf.mono (Set.Icc_subset_Icc (sub k hk).1 (sub k hk).2.2))
  have hu : (∑ k ∈ Ico X j, (1/(2*(X:ℝ)))*f (pt X k)) ≤
      ∑ k ∈ Ico X j, (2*(∫ t in pt X k..pt X (k+1), f t)+(pt X (k+1)-pt X k)*A) := by
    apply sum_le_sum
    intro k hk
    obtain ⟨h2,h3,h4⟩ := sub k hk
    obtain ⟨h5,h6⟩ := mem_Ico.mp hk
    have h7 : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j from h6)
    have h8 := mesh hx (by exact_mod_cast h5 : (X:ℝ) ≤ k)
    have he : (∫ _ in pt X k..pt X (k+1), f (pt X k)) ≤
        ∫ t in pt X k..pt X (k+1), 2*f t + A := by
      apply integral_mono_on h3 (continuous_const.intervalIntegrable _ _)
        (((int k hk).const_mul 2).add (continuous_const.intervalIntegrable _ _))
      intro t ht
      apply h _ ⟨h2,h3.trans h4⟩ _ (Set.Icc_subset_Icc h2 h4 ht)
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
      linarith [ht.2,h8.2.1]
    rw [intervalIntegral.integral_const,intervalIntegral.integral_add
      ((int k hk).const_mul 2) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul] at he
    exact (mul_le_mul_of_nonneg_right (h8.2.2 (by linarith)) (hf0 _)).trans he
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,sum_integral_adjacent_intervals_Ico hij (fun k hk => int k (mem_Ico.mpr hk)),
    ← Finset.sum_mul,sum_Ico_sub _ hij,ha] at hu
  have hL : 0 ≤ L := hb.trans hj
  have hint := integral_mono_interval (le_refl 0) hb hj (Filter.Eventually.of_forall hf0)
    (ContinuousOn.intervalIntegrable_of_Icc hL hf) (μ := volume)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  unfold R
  rw [← sum_Ico_add_eq_sum_Icc hij,add_div]
  apply add_le_add _ (div_le_div_of_nonneg_right (hf' _ ⟨hb,hj⟩) hx.le)
  rw [div_eq_mul_one_div,mul_comm,show 1/(X:ℝ) = 2*(1/(2*X:ℝ)) by ring]
  linarith only [hu,hint,mul_le_of_le_one_left hA (by linarith [Lhi] : pt X j-0 ≤ 1)]

lemma ratio_bounds {h : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hh : h ∈ Set.Icc (1/100:ℝ) (1/50)) (he : |h-log ((q:ℝ)/p)| ≤ 1/100) :
    p ≤ q ∧ (q:ℝ) ≤ 21/20*p := by
  have hr : 0 < (q:ℝ)/p := by positivity
  obtain ⟨hl,hu⟩ := hh
  obtain ⟨h1,h2⟩ := abs_le.mp he
  have hb : 0 ≤ log ((q:ℝ)/p) := by linarith
  have ht : log ((q:ℝ)/p) ≤ 3/100 := by linarith
  have hl' := Real.one_le_exp_iff.mpr hb
  have ht' : Real.exp (log ((q:ℝ)/p)) ≤ 21/20 :=
    (Real.exp_bound_div_one_sub_of_interval hb (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-log ((q:ℝ)/p))).mpr (by linarith))
  rw [exp_log hr] at hl' ht'
  exact ⟨by exact_mod_cast (one_le_div (by positivity : (0:ℝ) < p)).mp hl',
    (div_le_iff₀ (by positivity : (0:ℝ) < p)).mp ht'⟩


lemma mass_sum {X r i j : ℕ} {E : ℕ → ℝ} (hr : 0 < r)
    (hE : ∀ k, 0 ≤ E k) (h : ∀ k ∈ Ico i j, r*k ∈ R X) :
    ∑ k ∈ Ico i j, E (r*k) ≤ mass X r E := by
  have hinj : Function.Injective (fun k => r*k) := fun _ _ => Nat.eq_of_mul_eq_mul_left hr
  apply sum_le_sum_of_injOn _ hinj.injOn
  · intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    exact h k hk
  · intro k _
    rw [ite_eq_left (dvd_mul_right r k)]
  · intro k _ _
    split <;> simp [hE]

lemma mk_mem {X k : ℕ} (hx : 0 < (X:ℝ)) (hk : 0 < k)
    (ht : pt X k ∈ Set.Icc 0 L) : k ∈ R X := by
  have hh := exp_mem ht
  rw [pt,Real.exp_log (by positivity)] at hh
  have hi : X ≤ k := by exact_mod_cast (one_le_div hx).mp hh.1
  have hu : 4*k ≤ 5*X := by
    exact_mod_cast (show 4*(k:ℝ) ≤ 5*X by linarith [(div_le_iff₀ hx).mp hh.2])
  exact mem_Icc.mpr ⟨hi,by omega⟩

lemma ratio {X k p q : ℕ} (hx : 0 < (X:ℝ)) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    pt X (p*k) = pt ((X:ℝ)/p) k ∧
    pt X (q*k) = pt ((X:ℝ)/p) k + log ((q:ℝ)/p) := by
  unfold pt
  push_cast
  rw [log_div (by positivity) hx.ne',log_div (by positivity) (by positivity),
    log_div (by positivity) hx.ne',log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  constructor <;> ring

lemma ratio_err {X k p q : ℕ} {G : ℝ → ℂ} {a : ℕ → ℂ}
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) :
    ‖G (pt X (q*k)) - a q/a p*G (pt X (p*k))‖ ≤
      ‖G (pt X (q*k))-a (q*k)‖ + ‖G (pt X (p*k))-a (p*k)‖ := by
  have hn : a p ≠ 0 := norm_ne_zero_iff.mp (by rw [ha p hp]; norm_num)
  have hh : a (q*k) = a q/a p*a (p*k) := by
    rw [hmul _ _ hp hk, hmul _ _ hq hk, ← mul_assoc, div_mul_cancel₀ _ hn]
  apply tri.trans
  apply add_le_add le_rfl
  rw [hh,← mul_sub,norm_mul,norm_div,ha _ hq,ha _ hp,div_one,one_mul,norm_sub_rev]

lemma shift_cont {G : ℝ → ℂ} (hc : ContinuousOn G (Set.Icc 0 L))
    (z : ℂ) {h : ℝ} (hh : 0 ≤ h) :
    ContinuousOn (fun t => ‖G (t+h)-z*G t‖^2) (Set.Icc 0 (L-h)) := by
  have hc' : ContinuousOn (fun t => G (t+h)) (Set.Icc 0 (L-h)) := by
    apply hc.comp (g:=G) (f:=fun t => t+h) (by fun_prop)
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (hc'.sub (continuousOn_const.mul (hc.mono (Set.Icc_subset_Icc le_rfl (by linarith))))).norm.pow 2

lemma quad {t u v w : ℝ} (ht : 0 ≤ t) (h : t ≤ u+v+w) :
    t^2 ≤ 4*(u^2+v^2)+4*w^2 := by
  nlinarith [pow_le_pow_left₀ ht h 2,sq_nonneg (u-v),sq_nonneg (u+v-w),
    sq_nonneg w]


lemma distance {z : ℂ} {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hz : ‖z‖ = 1) : ‖u-z*v‖^2 ≤ 4 := by
  have h := norm_sub_le u (z*v)
  rw [norm_mul,hu,hv,hz] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)

lemma shift {X p q : ℕ} {a : ℕ → ℂ} {G : ℝ → ℂ} {D h ρ C : ℝ}
    (hx : 0 < (X:ℝ)) (hp : 0 < p) (hq : 0 < q) (hd : 0 ≤ D)
    (hh : h ∈ Set.Icc (1/100:ℝ) (1/50)) (hρ : 0 < ρ) (hr : ρ ≤ 1/100)
    (hy : 100 ≤ (X:ℝ)/p) (hy' : 1/((X:ℝ)/p) ≤ ρ)
    (hnear : |h-log ((q:ℝ)/p)| ≤ ρ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n)
    (hG : ∀ x ∈ Set.Icc 0 L, ‖G x‖ = 1)
    (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ D*|x-y|)
    (hpE : (p:ℝ)*mass X p (fun k => ‖G (pt X k)-a k‖^2) ≤ C*X)
    (hqE : (q:ℝ)*mass X q (fun k => ‖G (pt X k)-a k‖^2) ≤ C*X) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (∫ t in Set.Icc 0 (L-h), ‖G (t+h)-z*G t‖^2) ≤
      8*C+36*(D*ρ)^2+12*ρ := by
  let Y := (X:ℝ)/p
  let T := L-h-ρ
  let i := ⌊Y⌋₊+1
  let j := ⌊Y*Real.exp T⌋₊
  let z := a q/a p
  let E := fun k => ‖G (pt X k)-a k‖^2
  let A := fun k => 4*(E (q*k)+E (p*k))
  let g := fun t => ‖G (t+h)-z*G t‖^2
  have hz : ‖z‖ = 1 := by unfold z; rw [norm_div,ha _ hq,ha _ hp,div_one]
  refine ⟨z,hz,?_⟩
  have hY : 0 < Y := by unfold Y; positivity
  have hT : 1/10 ≤ T := by unfold T; linarith [Llo,hh.2]
  have h0 : 0 ≤ h := by linarith [hh.1]
  have hu : T ≤ L-h := by unfold T; linarith
  obtain ⟨hij,hi,hi',hj,hj'⟩ := endpoints hy hT
  have h1 (k : ℕ) (hk : k ∈ Ico i j) :
      0 < k ∧ Y ≤ k ∧ pt Y k ≤ T ∧ pt Y (k+1) ≤ T := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hk
    have hk' := hi.trans (show (i:ℝ) ≤ k by exact_mod_cast hl)
    exact ⟨by exact_mod_cast hY.trans_le hk',hk',
      (pt_mono hY hk' hr.le).trans hj,
      (pt_mono hY (hk'.trans (by exact_mod_cast (show k ≤ k+1 by omega) : (k:ℝ) ≤ ((k+1:ℕ):ℝ)))
        (show k+1 ≤ j from hr)).trans hj⟩
  have h2 (k : ℕ) (hk : k ∈ Ico i j) :
      pt X (p*k) ∈ Set.Icc 0 L ∧ pt X (q*k) ∈ Set.Icc 0 L := by
    obtain ⟨hk0,hk',ht,_⟩ := h1 k hk
    obtain ⟨hp',hq'⟩ := ratio hx hp hq hk0
    have hp0 := point hY hk'
    change pt X (p*k) = pt Y k at hp'
    change pt X (q*k) = pt Y k+_ at hq'
    rw [hp',hq']
    obtain ⟨hne1,hne2⟩ := abs_le.mp hnear
    have ht' : pt Y k ≤ L-h-ρ := ht
    exact ⟨⟨hp0,by linarith⟩,⟨by linarith [hh.1],by linarith⟩⟩
  have h3 (t : ℝ) (ht : t ∈ Set.Icc 0 (L-h)) : g t ≤ 4 :=
    distance (hG _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (hG _ ⟨ht.1,by linarith [ht.2]⟩) hz
  have h4 (k : ℕ) (hk : k ∈ Ico i j) (t : ℝ) (ht : t ∈ Set.Icc (pt Y k) (pt Y (k+1))) :
      g t ≤ A k + 36*(D*ρ)^2 := by
    obtain ⟨hk0,hk',htk,htk'⟩ := h1 k hk
    have ht' : 0 ≤ t := (point hY hk').trans ht.1
    have htt := ht.2.trans (htk'.trans hu)
    have hdiff : |t-pt Y k| ≤ ρ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_le_sub ht.2 le_rfl).trans ((mesh hY hk').2.1.trans hy')
    have hp' : pt X (p*k) = pt Y k := (ratio hx hp hq hk0).1
    have hq' : pt X (q*k) = pt Y k+log ((q:ℝ)/p) := (ratio hx hp hq hk0).2
    have he1 : ‖G (t+h)-G (pt X (q*k))‖ ≤ D*(ρ+ρ) := by
      apply (hl _ ⟨by linarith,by linarith⟩ _ (h2 k hk).2).trans
      apply mul_le_mul_of_nonneg_left _ hd
      rw [hq',add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add hdiff hnear)
    have he2 : ‖z*G (pt X (p*k))-z*G t‖ ≤ D*ρ := by
      rw [norm_sub_rev,← mul_sub,norm_mul,hz,one_mul]
      apply (hl _ ⟨ht',by linarith⟩ _ (h2 k hk).1).trans
      rw [hp']
      exact mul_le_mul_of_nonneg_left hdiff hd
    have he3 := ratio_err (G := G) (X := X) hp hq hk0 ha hmul
    have he4 := tri.trans (add_le_add he1 (tri.trans (add_le_add he3 he2)))
    let u := ‖G (pt X (q*k))-a (q*k)‖
    let v := ‖G (pt X (p*k))-a (p*k)‖
    have he : ‖G (t+h)-z*G t‖ ≤ u+v+3*(D*ρ) := by
      unfold u v
      linarith only [he4]
    exact (quad (norm_nonneg _) he).trans (le_of_eq (by unfold A E u v; ring))
  have h5 := transfer (i:=i) (j:=j) (Y:=Y) (f:=g) (F:=A) hY hi hij (hj.trans hu)
    (by linarith [Lhi]) (by positivity : 0 ≤ 36*(D*ρ)^2)
    (shift_cont (cont hd hl) z h0) h3
    (by intro k _; unfold A E; positivity) h4
  have hpS := mass_sum (X:=X) (i:=i) (j:=j) (E:=E) hp (fun k => sq_nonneg _)
    (fun k hk => mk_mem hx (Nat.mul_pos hp (h1 k hk).1) (h2 k hk).1)
  have hqS := mass_sum (X:=X) (i:=i) (j:=j) (E:=E) hq (fun k => sq_nonneg _)
    (fun k hk => mk_mem hx (Nat.mul_pos hq (h1 k hk).1) (h2 k hk).2)
  have h6 : (1/Y)*(∑ k ∈ Ico i j, A k) ≤ 8*C := by
    unfold A Y
    rw [← Finset.mul_sum,sum_add_distrib,one_div,inv_div,div_mul_eq_mul_div,div_le_iff₀ hx]
    have hp' := (mul_le_mul_of_nonneg_left hpS (Nat.cast_nonneg _)).trans hpE
    have hq' := (mul_le_mul_of_nonneg_left hqS (Nat.cast_nonneg _)).trans hqE
    have hq'' := mul_le_mul_of_nonneg_right
      (show (p:ℝ) ≤ q by exact_mod_cast (ratio_bounds hp hq hh (hnear.trans hr)).1)
      (show 0 ≤ ∑ k ∈ Ico i j, E (q*k) from sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hp',hq',hq'']
  have he1 : pt Y i ≤ ρ := hi'.trans hy'
  have he2 : L-h-ρ-pt Y j ≤ ρ := hj'.trans hy'
  exact h5.trans (by linarith only [h6,he1,he2])


lemma chord (x y : ℝ) : ‖e x - e y‖ ≤ |x-y| := by
  have ea (u v : ℝ) : e (u+v) = e u * e v := by simp [e,mul_add,Complex.exp_add]
  have en : ‖e y‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have he : e x - e y = (e (x-y)-1) * e y := by
    rw [sub_mul,← ea, sub_add_cancel,one_mul]
  rw [he,norm_mul,en,mul_one,e,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma resample {X : ℕ} {G : ℝ → ℂ} {D K σ b ρ : ℝ} (hx : 0 < (X:ℝ))
    (hD : 0 ≤ D) (hK : 0 < K) (hr : 1/(X:ℝ) ≤ ρ)
    (hG : ∀ x ∈ Set.Icc 0 L, ‖G x‖ = 1)
    (hl : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ D*|x-y|)
    (hs : |σ| ≤ K*D) :
    (∑ k ∈ R X, ‖G (pt X k)-e (b+σ*pt X k)‖^2)/(X:ℝ) ≤
      4*(∫ t in Set.Icc 0 L, ‖G t-e (b+σ*t)‖^2) + 4*((1+K)*(D*ρ))^2 + 4/X := by
  let f := fun t => ‖G t-e (b+σ*t)‖^2
  have hc : ContinuousOn f (Set.Icc 0 L) := by
    exact ((cont hD hl).sub (g := fun t => e (b+σ*t)) (by unfold e; fun_prop)).norm.pow 2
  have h0 : ∀ t, 0 ≤ f t := fun _ => sq_nonneg _
  have h1 (t : ℝ) (ht : t ∈ Set.Icc 0 L) : f t ≤ 4 := by
    have hu := norm_sub_le (G t) (e (b+σ*t))
    rw [hG _ ht,show ‖e (b+σ*t)‖ = 1 from Complex.norm_exp_I_mul_ofReal _] at hu
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (by norm_num)
  have h2 (u : ℝ) (hu : u ∈ Set.Icc 0 L) (t : ℝ) (ht : t ∈ Set.Icc 0 L)
      (hh : |u-t| ≤ 1/(X:ℝ)) : f u ≤ 2*f t+2*((1+K)*(D*ρ))^2 := by
    have ha := (hl _ hu _ ht).trans (mul_le_mul_of_nonneg_left (hh.trans hr) hD)
    have hb : ‖e (b+σ*t)-e (b+σ*u)‖ ≤ K*D*ρ := by
      apply (chord _ _).trans
      rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_sub_comm t u]
      exact mul_le_mul hs (hh.trans hr) (abs_nonneg _) (by positivity)
    have hc' := tri.trans (add_le_add ha (tri (y:=e (b+σ*t)) |>.trans (add_le_add le_rfl hb)))
    have he : ‖G u-e (b+σ*u)‖ ≤ ‖G t-e (b+σ*t)‖ + (1+K)*(D*ρ) := by linarith only [hc']
    unfold f
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,
      sq_nonneg (‖G t-e (b+σ*t)‖-(1+K)*(D*ρ))]
  exact (back hx (by positivity) hc h0 h1 h2).trans (le_of_eq (by unfold f;ring))

lemma mean_le {X : ℕ} {E : ℕ → ℝ} (hx : 0 < (X:ℝ)) (hlog : 8 ≤ log X)
    (hE : ∀ k, 0 ≤ E k) (hE' : ∀ k ∈ R X, E k ≤ 4) :
    let M := (∑ k ∈ R X, E k)/(X:ℝ)
    M ≤ √(M*log X) := by
  intro M
  have hM : 0 ≤ M := div_nonneg (sum_nonneg (fun k _ => hE k)) hx.le
  have he : M ≤ 8 := by
    apply (div_le_iff₀ hx).mpr
    have hc : (R X).card ≤ 2*X := by
      have hx' : 0 < X := by exact_mod_cast hx
      rw [R,Nat.card_Icc]; omega
    apply (sum_le_sum hE').trans
    rw [sum_const,nsmul_eq_mul]
    linarith [show ((R X).card:ℝ) ≤ 2*X by exact_mod_cast hc]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

lemma lower_scales :
    ∀ᶠ X : ℕ in atTop, 100 ≤ √X ∧ 8 ≤ log X ∧ (X:ℝ)^(-(3/8:ℝ)) ≤ 1/100 := by
  have h1 : Tendsto (fun X : ℕ => √X) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun X : ℕ => (X:ℝ)^(-(3/8:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop 100,h2.eventually_ge_atTop 8,
    h3.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100))] with X hX hl hr
  exact ⟨hX,hl,hr.le⟩

lemma end_bound {K C M T r ρ : ℝ} (hK : 0 < K) (hC : 0 < C) (hM : M ≤ T)
    (hT : 0 ≤ T) (hr : 0 ≤ r) (hr' : ρ ≤ r) :
    4*(K*(8*(C*M)+36*(4*r)+12*ρ)) + 4*((1+K)^2*(4*r)) + 4*r ≤
      (32*K*C+624*K+16*(1+K)^2+4)*(T+r) := by
  have h1 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ K*C)
  have h2 := mul_le_mul_of_nonneg_left hr' hK.le
  linarith only [h1,h2,mul_nonneg (by positivity : 0 ≤ K*C) hr,
    mul_nonneg (by positivity : 0 ≤ 624*K+16*(1+K)^2+4) hT]

end
end LogRigidity

open LogRigidity in
theorem Conjectures.TriangleLogSaving.Ir3 :
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ F : ℝ → ℂ, (∀ x ∈ Set.Icc (1:ℝ) (5/4), ‖F x‖ = 1) →
(∀ x ∈ Set.Icc (1:ℝ) (5/4), ∀ y ∈ Set.Icc (1:ℝ) (5/4),
 ‖F x-F y‖ ≤ (X:ℝ)^(1/4:ℝ)*|x-y|) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let M := (∑ k ∈ R X, ‖F ((k:ℝ)/X) - a k‖^2)/(X:ℝ)
∃ σ b : ℝ, |σ| ≤ C*(X:ℝ)^(1/4:ℝ) ∧
 (∑ k ∈ R X, ‖F ((k:ℝ)/X) - e (b+σ*Real.log ((k:ℝ)/X))‖^2)/(X:ℝ)
 ≤ C*(Real.sqrt (M*Real.log X) + (X:ℝ)^(-(1/4:ℝ))) := by
  obtain ⟨C,γ,hC,hγ,X₁,hX₁,hpair⟩ :=
    Conjectures.TriangleLogSaving.Ix1 (1/8) (by norm_num) (by norm_num)
  obtain ⟨K,hK,hmain⟩ := Conjectures.TriangleLogSaving.Ix3 γ hγ
  obtain ⟨X₂,hX₂⟩ := eventually_atTop.mp lower_scales
  let U := 32*K*C+624*K+16*(1+K)^2+4
  refine ⟨U,by unfold U; positivity,max X₁ X₂,hX₁.trans (le_max_left _ _),?_⟩
  intro X hX F hF hl a ha hmul M
  obtain ⟨hh,hlog,hr⟩ := hX₂ X ((le_max_right _ _).trans hX)
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx := zero_lt_one.trans_le hx1
  let D := 2*(X:ℝ)^(1/4:ℝ)
  let ρ := (X:ℝ)^(-(3/8:ℝ))
  let r := (X:ℝ)^(-(1/4:ℝ))
  let G := fun t => F (Real.exp t)
  let E := fun k => ‖G (pt X k)-a k‖^2
  have hD : 1 ≤ D := by
    unfold D
    linarith [Real.one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 1/4)]
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ ≤ r := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hsq : (D*ρ)^2 = 4*r := by
    unfold D ρ r
    rw [mul_assoc,← rpow_add hx,mul_pow,← rpow_mul_natCast hx.le _ 2]
    norm_num
  have hG : ∀ x ∈ Set.Icc 0 L, ‖G x‖ = 1 := fun _ ht => hF _ (exp_mem ht)
  have hL : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x-G y‖ ≤ D*|x-y| :=
    data (by positivity) hl
  have hE : ∀ k, 0 ≤ E k := fun _ => sq_nonneg _
  have hg (k : ℕ) (hk : k ∈ R X) : G (pt X k) = F ((k:ℝ)/X) := by
    have hk' : (X:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    have := hx.trans_le hk'
    unfold G pt
    rw [Real.exp_log (by positivity)]
  have he (k : ℕ) (hk : k ∈ R X) : E k ≤ 4 := by
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have hlo : (X:ℝ) ≤ k := by exact_mod_cast hk1
    have hhi : 4*(k:ℝ) ≤ 5*X := by exact_mod_cast (show 4*k ≤ 5*X by omega)
    have hu := norm_sub_le (G (pt X k)) (a k)
    rw [hg _ hk,hF _ ⟨(one_le_div hx).mpr hlo,(div_le_iff₀ hx).mpr (by linarith)⟩,
      ha k (by omega)] at hu
    unfold E
    rw [hg _ hk]
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (by norm_num)
  have hMeq : (∑ k ∈ R X, E k)/(X:ℝ) = M := by
    unfold M
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    unfold E
    rw [hg _ hk]
  have hM : 0 ≤ M := hMeq ▸ (div_nonneg (sum_nonneg (fun k _ => hE k)) hx.le)
  have hMr : M ≤ √(M*log X) := by rw [← hMeq];exact mean_le hx hlog hE he
  have hXρ : 1/(X:ℝ) ≤ ρ := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  obtain ⟨p,⟨hpr,_,hp,hpE⟩,S,hS,hsub,hvol,hq⟩ :=
    hpair X ((le_max_left _ _).trans hX) E hE
  have hp0 := hpr.pos
  have hy : √X ≤ (X:ℝ)/p := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [← sq,Real.sq_sqrt hx.le] using
      mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg (X:ℝ))
  have hy' : 1/((X:ℝ)/p) ≤ ρ := by
    apply (one_div_le_one_div_of_le (by linarith : 0 < √(X:ℝ)) hy).trans
    rw [sqrt_eq_rpow,one_div,← rpow_neg hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  let B := 8*(C*M)+36*(D*ρ)^2+12*ρ
  have trans : ∀ h ∈ S, ∃ z : ℂ, ‖z‖ = 1 ∧
      (∫ t in Set.Icc 0 (L-h), ‖G (t+h)-z*G t‖^2) ≤ B := by
    intro h hmem
    obtain ⟨q,⟨hqr,_,_,hqE⟩,hnear⟩ := hq h hmem
    rw [show -(1/2:ℝ)+1/8 = -(3/8) by norm_num] at hnear
    have hc : C*X*((∑ k ∈ R X, E k)/(X:ℝ)) = C*M*X := by rw [hMeq];ring
    exact shift hx hp0 hqr.pos (by linarith : 0 ≤ D) (hsub hmem) hρ hr
      (hh.trans hy) hy' hnear ha hmul hG hL (hpE.trans_eq hc) (hqE.trans_eq hc)
  obtain ⟨σ,b,hs,hb⟩ := hmain S hS hsub hvol D B hD (by unfold B; positivity) G hG hL trans
  refine ⟨σ,b,?_,?_⟩
  · apply hs.trans
    unfold D
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold U
    linarith [mul_pos hK hC,sq_nonneg (1+K)]
  · have hout := resample (b := b) hx (by linarith : 0 ≤ D) hK hXρ hG hL hs
    have heq : (∑ k ∈ R X, ‖F ((k:ℝ)/X)-e (b+σ*pt X k)‖^2) =
        ∑ k ∈ R X, ‖G (pt X k)-e (b+σ*pt X k)‖^2 := by
      apply sum_congr rfl
      intro k hk
      rw [hg _ hk]
    change (∑ k ∈ R X, ‖F ((k:ℝ)/X)-e (b+σ*pt X k)‖^2)/(X:ℝ) ≤ _
    rw [heq]
    apply hout.trans
    rw [mul_pow (1+K),hsq]
    apply le_trans _ (end_bound hK hC hMr (Real.sqrt_nonneg _) (by unfold r;positivity) hr')
    change (∫ t in Set.Icc 0 L, ‖G t-e (b+σ*t)‖^2) ≤ K*B at hb
    unfold B at hb
    rw [hsq] at hb
    have hXr := hXρ.trans hr'
    rw [show 4/(X:ℝ) = 4*(1/X) by ring]
    linarith only [hb,hXr]
