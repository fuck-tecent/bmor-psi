import Mathlib
import Conjectures.TriangleLogSaving.D02dV2
import Conjectures.TriangleLogSaving.Z05cV2

/- This localizes the dyadic argument in our verified D02aV2 and D02dV2.
   Replace the reflected global kernel by the exact local mean on [0,3X].
   For each height strip the spectral mean takes finitely many values;
   choose a maximizing height before integrating in the spatial variable.
   On decreasing spatial shells use the square partition of our Z05cV2
   when T < Y and the independent smoothed explicit formula when T ≥ Y.
   Widened boxes are charged by the telescoping logarithmic potential,
   not a factor exponential in the width: this costs only 1+Δ per scale.
   Two comparisons at multiplier 4 absorb the final 6N endpoint. -/
section
noncomputable section
namespace ZUpper.Prox
open Set MeasureTheory Complex
open scoped ComplexConjugate

def weight (x y z : ℝ) : ℝ :=
  (∫ u in Icc (0:ℝ) (3*x), (wave y u * conj (wave z u)).re) / (81*x^2)

def F (x t : ℝ) := ∑ y ∈ upperList t, ∑ z ∈ upperList t, weight x y z

lemma F_eq (x t : ℝ) (S : Finset ℝ) (hs : full (Ioc 0 t) S) :
    F x t = ∑ y ∈ S, ∑ z ∈ S, weight x y z := by
  have hh : upperList t = S := Finset.ext (fun y =>
    ((Classical.choose_spec (full_exists t)) y).trans (hs y).symm)
  rw [F, hh]

lemma f_formula (x t : ℝ) (S : Finset ℝ) (hs : full (Ioc 0 t) S) :
    F x t = (∫ u in Icc (0:ℝ) (3*x), ‖P S u‖^2)/(81*x^2) := by
  have hc (y z : ℝ) : Continuous (fun u => (wave y u * conj (wave z u)).re) :=
    Complex.continuous_re.comp ((wave_cont y).mul (wave_cont z).star)
  have he (u : ℝ) : ‖P S u‖^2 = ∑ y ∈ S, ∑ z ∈ S, (wave y u * conj (wave z u)).re := by
    rw [←Complex.normSq_eq_norm_sq, ←Complex.ofReal_re (Complex.normSq _),
      ←Complex.mul_conj, P, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    simp_rw [Complex.re_sum]
  rw [F_eq x t S hs]
  simp_rw [he]
  rw [integral_finsetSum S (fun y _ =>
    (continuous_finsetSum _ (fun z _ => hc y z)).integrableOn_Icc),Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [integral_finsetSum S (fun z _ => (hc y z).integrableOn_Icc),Finset.sum_div]
  rfl

lemma f_nonneg {X : ℝ} (_hx : 0 < X) (t : ℝ) : 0 ≤ F X t := by
  obtain ⟨S,hs⟩ := full_exists t
  rw [f_formula _ _ S hs]
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)

lemma mean_three {X t : ℝ} (hx : 0 < X) (S : Finset ℝ) (hs : full (Ioc 0 t) S) :
    (M (3*X) (P S))^2 ≤ 81*X^2 * F X t := by
  rw [f_formula _ _ S hs, M_sq (P_cont _), mul_div_cancel₀ _ (by positivity)]

end ZUpper.Prox
end
noncomputable section
namespace ZUpper.Prox
open MeasureTheory Set

lemma fExpand (X : ℝ) {b : ℝ} {S : Finset ℝ} (hs : full (Ioc 0 b) S)
    {t : ℝ} (ht : t ≤ b) :
    F X t = ∑ y ∈ S, ∑ z ∈ S, if y ≤ t ∧ z ≤ t then weight X y z else 0 := by
  have hs' : full (Ioc 0 t) (S.filter (fun y => y ≤ t)) := by
    intro y
    rw [Finset.mem_filter,hs]
    constructor
    · rintro ⟨⟨⟨h1,_⟩,h2⟩,h3⟩
      exact ⟨⟨h1,h3⟩,h2⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨⟨h1,h2.trans ht⟩,h3⟩,h2⟩
  rw [F_eq _ _ _ hs', Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y ≤ t <;> simp [h, Finset.sum_filter]

lemma f_int (X B : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (F X t + F X B)/t^2) volume a b := by
  obtain ⟨S,hs⟩ := full_exists b
  let f := fun y z : ℝ => (Ici (max y z)).indicator (fun t => weight X y z/t^2)
  have hi : IntegrableOn (fun t => ∑ y ∈ S, ∑ z ∈ S, f y z t) (Icc a b) :=
    integrable_finsetSum _ (fun y _ => integrable_finsetSum _ (fun z _ =>
      (constDivSq ha (weight X y z)).indicator measurableSet_Ici))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (hi.add (constDivSq ha (F X B))).congr_fun ?_ measurableSet_Icc
  intro t ht
  dsimp only [Pi.add_apply]
  rw [add_div, fExpand X hs ht.2, Finset.sum_div]
  apply congrArg (· + F X B / t^2)
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  simp [f, Set.indicator, max_le_iff, ite_div]

lemma f_constant (X B : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (he : ∀ t ∈ Set.Ico a b, F X t = F X a) :
    (∫ t in a..b, (F X t + F X B)/t^2) = (a⁻¹ - b⁻¹)*(F X a + F X B) := by
  let c := F X a + F X B
  have h : (∫ t in a..b, (F X t + F X B)/t^2) = ∫ t in a..b, c/t^2 := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico (fun t ht => by rw [he t ht])
  rw [h]
  have hint : IntervalIntegrable (fun t => c/t^2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (constDivSq ha c)
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ => -(x⁻¹)*c) (c/t^2) t := by
    rw [uIcc_of_le hab]
    intro t ht
    have ht' := (lt_of_lt_of_le ha ht.1).ne'
    convert (((hasDerivAt_id' t).inv ht').neg.mul_const c) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  unfold c
  ring

end ZUpper.Prox
end
noncomputable section
namespace ZUpper.Prox
open MeasureTheory Set

def cost (X B t : ℝ) := F X B/B + ∫ u in B..t, (F X u + F X B)/u^2
def risk (X B : ℝ) := (F X (2*B)+F X B)/B + ∫ u in B..2*B, (F X u + F X B)/u^2
def capacity (B t : ℝ) := 2/B - t⁻¹

def good (X B : ℝ) (G s : Finset ℝ) (d : ℝ) :=
  (M (3*X) (residual G s d))^2 ≤ capacity B d * (81*X^2 * cost X B d)

lemma add_sq_weight {r s a l p q : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hr : r^2 ≤ l*p) (hs : s^2 ≤ q) :
    (r+a*s)^2 ≤ (l+a)*(p+a*q) := by
  have hm : 2*r*s ≤ p+l*q := by
    apply le_of_mul_le_mul_left _ hl
    nlinarith [sq_nonneg (r-l*s),mul_le_mul_of_nonneg_left hs (sq_nonneg l)]
  nlinarith [mul_le_mul_of_nonneg_left hm ha,mul_le_mul_of_nonneg_left hs (sq_nonneg a)]

lemma capacity_positive {B d : ℝ} (hb : 0 < B) (hd : B ≤ d) : 0 < capacity B d := by
  have h := one_div_le_one_div_of_le hb hd
  rw [one_div,one_div] at h
  unfold capacity
  rw [div_eq_mul_inv]
  linarith [inv_pos.mpr hb]

lemma good_update {X B d t : ℝ} {G s r : Finset ℝ} (hb : 0 < B) (hbd : B ≤ d) (hdt : d ≤ t)
    (hg : good X B G s d)
    (hp : (M (3*X) (P (G ∪ s)))^2 ≤ 81*X^2 * F X d)
    (hc : cost X B d + (d⁻¹ - t⁻¹)*F X d ≤ cost X B t)
    (he : residual G r t = fun u =>
      residual G s d u + ((rho d)⁻¹-(rho t)⁻¹)*P (G ∪ s) u) :
    good X B G r t := by
  have hd := hb.trans_le hbd
  have ht := hd.trans_le hdt
  have ha : 0 ≤ d⁻¹ - t⁻¹ := by
    rw [inv_sub_inv hd.ne' ht.ne']
    exact div_nonneg (sub_nonneg.mpr hdt) (mul_pos hd ht).le
  have hi : ‖(rho d)⁻¹-(rho t)⁻¹‖ ≤ d⁻¹ - t⁻¹ := by
    rw [inv_sub_inv hd.ne' ht.ne']
    exact inv_step hd hdt
  have h₁ : M (3*X) (residual G r t) ≤
      M (3*X) (residual G s d) + (d⁻¹ - t⁻¹)*M (3*X) (P (G ∪ s)) := by
    rw [he]
    apply (M_add (res_cont _ _ _) _ _).trans
    rw [M_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hi lpNorm_nonneg)
  unfold good
  apply (pow_le_pow_left₀ (show 0 ≤ M (3*X) (residual G r t) from lpNorm_nonneg) h₁ 2).trans
  apply (add_sq_weight ha (capacity_positive hb hbd) hg hp).trans
  rw [show capacity B d + (d⁻¹-t⁻¹) = capacity B t by unfold capacity;ring]
  apply mul_le_mul_of_nonneg_left _ (capacity_positive hb (hbd.trans hdt)).le
  exact (show 81*X^2*cost X B d + (d⁻¹-t⁻¹)*(81*X^2*F X d) =
      81*X^2*(cost X B d+(d⁻¹-t⁻¹)*F X d) by ring).trans_le
    (mul_le_mul_of_nonneg_left hc (by positivity))

lemma good_start {X B : ℝ} (G : Finset ℝ) (hb : 0 < B)
    (hp : (M (3*X) (P G))^2 ≤ 81*X^2*F X B) : good X B G ∅ B := by
  have he : residual G ∅ B = fun u => -(rho B)⁻¹ * P G u := by
    funext u
    simp [residual,W]
  rw [good,he,M_mul,norm_neg,mul_pow,cost,intervalIntegral.integral_same,add_zero,capacity]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (inv_weight hb) 2)
    hp (sq_nonneg _) (sq_nonneg _)).trans_eq
  ring

end ZUpper.Prox
end
noncomputable section
namespace ZUpper.Prox
open MeasureTheory Set

lemma cost_step {X B d t : ℝ} (hx : 0 < X) (hb : 0 < B) (hbd : B ≤ d) (hdt : d ≤ t)
    (he : ∀ u ∈ Ico d t, F X u = F X d) :
    cost X B d + (d⁻¹ - t⁻¹)*F X d ≤ cost X B t := by
  have hd := hb.trans_le hbd
  have hgap : 0 ≤ d⁻¹ - t⁻¹ := by
    rw [inv_sub_inv hd.ne' (hd.trans_le hdt).ne']
    exact div_nonneg (sub_nonneg.mpr hdt) (mul_pos hd (hd.trans_le hdt)).le
  unfold cost
  rw [← intervalIntegral.integral_add_adjacent_intervals (f_int X B hb hbd)
    (f_int X B hd hdt), f_constant X B hd hdt he,← add_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (f_nonneg hx B)) hgap)

lemma extend_good {X B d t : ℝ} {G s r : Finset ℝ}
    (hx : 0 < X) (hb : 0 < B) (hbd : B ≤ d) (hdt : d ≤ t)
    (hG : full (Ioc 0 B) G) (hs : full (Ioc B d) s) (hr : full (Ioc B t) r)
    (he : ∀ y ∈ r, y < t → y ∈ s) (_hsub : s ⊆ r)
    (hstep : residual G r t = fun u =>
      residual G s d u + ((rho d)⁻¹-(rho t)⁻¹)*P (G ∪ s) u)
    (hg : good X B G s d) : good X B G r t := by
  have hprefix := positive_union hb hbd hG hs
  apply good_update hb hbd hdt hg (mean_three hx _ hprefix) _ hstep
  apply cost_step hx hb hbd hdt
  intro u hu
  have hmid : full (Ioc B u) s := by
    intro y
    constructor
    · intro hy
      obtain ⟨⟨hyb,hyd⟩,hm⟩ := (hs y).mp hy
      exact ⟨⟨hyb,hyd.trans hu.1⟩,hm⟩
    · rintro ⟨⟨hyb,hyu⟩,hm⟩
      have hyt := hyu.trans_lt hu.2
      exact he y ((hr y).mpr ⟨⟨hyb,hyt.le⟩,hm⟩) hyt
  rw [F_eq X u _ (positive_union hb (hbd.trans hu.1) hG hmid), F_eq X d _ hprefix]

lemma bridge {X B d t : ℝ} {G s : Finset ℝ}
    (hx : 0 < X) (hb : 0 < B) (hbd : B ≤ d) (hdt : d ≤ t)
    (hG : full (Ioc 0 B) G) (hs : full (Ioc B d) s) (hr : full (Ioc B t) s)
    (hg : good X B G s d) : good X B G s t := by
  apply extend_good hx hb hbd hdt hG hs hr (fun _ hy _ => hy) (by rfl) _ hg
  funext u
  unfold residual
  ring

lemma restricted {B t d : ℝ} {s : Finset ℝ} (hs : full (Ioc B t) s)
    (hdt : d ≤ t) (h : ∀ y ∈ s, y ≤ d) : full (Ioc B d) s := by
  intro y
  rw [hs]
  exact ⟨fun hy => ⟨⟨hy.1.1,h y ((hs y).mpr hy)⟩,hy.2⟩,
    fun hy => ⟨⟨hy.1.1,hy.1.2.trans hdt⟩,hy.2⟩⟩

lemma good_end {X B t : ℝ} {G s : Finset ℝ}
    (hx : 0 < X) (hb : 0 < B) (hbt : B ≤ t)
    (hG : full (Ioc 0 B) G) (hs : full (Ioc B t) s) : good X B G s t := by
  classical
  induction s using Finset.induction_on_max generalizing t with
  | empty =>
    have hs' : full (Ioc B B) ∅ := by intro y;simp
    exact bridge hx hb le_rfl hbt hG hs' hs (good_start G hb (mean_three hx G hG))
  | insert y s hmax ih =>
    have hy := ((hs y).mp (Finset.mem_insert_self _ _)).1
    have hys : y ∉ s := fun h => lt_irrefl _ (hmax y h)
    have hyg : y ∉ G := fun h => ((hG y).mp h).1.2.not_gt hy.1
    have he : full (Ioc B y) (insert y s) := by
      apply restricted hs hy.2
      intro z hz
      rcases Finset.mem_insert.mp hz with h|h
      · exact h.le
      exact (hmax z h).le
    let d := (insert B s).max' (Finset.insert_nonempty B s)
    have hbd : B ≤ d := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hdy : d < y := by
      have hd : d ∈ insert B s := Finset.max'_mem _ _
      rcases Finset.mem_insert.mp hd with h|h
      · exact h.trans_lt hy.1
      exact hmax _ h
    have hd : full (Ioc B d) s := by
      intro z
      constructor
      · intro hz
        have ha := (he z).mp (Finset.mem_insert_of_mem hz)
        exact ⟨⟨ha.1.1,Finset.le_max' _ _ (Finset.mem_insert_of_mem hz)⟩,ha.2⟩
      · rintro ⟨⟨h₁,h₂⟩,hm⟩
        have hl := h₂.trans_lt hdy
        exact (Finset.mem_insert.mp ((he z).mpr ⟨⟨h₁,hl.le⟩,hm⟩)).resolve_left hl.ne
    apply bridge hx hb hy.1.le hy.2 hG he hs
    apply extend_good hx hb hbd hdy.le hG hd he
      (fun _ hz hl => (Finset.mem_insert.mp hz).resolve_left hl.ne)
      (Finset.subset_insert _ _) _ (ih hbd hd)
    funext u
    unfold residual W P
    rw [Finset.sum_insert hys,Finset.union_insert,Finset.sum_insert (by simp [hyg,hys])]
    ring

end ZUpper.Prox
end
noncomputable section
namespace ZUpper.Prox
open Set MeasureTheory

lemma decomposition (X B : ℝ) : risk X B = cost X B (2*B)+F X (2*B)/B := by
  unfold risk cost
  ring

lemma cost_pos {X B : ℝ} (hx : 0 < X) (hb : 0 < B) : 0 ≤ cost X B (2*B) := by
  unfold cost
  refine add_nonneg (div_nonneg (f_nonneg hx _) hb.le) (intervalIntegral.integral_nonneg
    (by linarith : B ≤ 2*B) ?_)
  intro t _
  exact div_nonneg (add_nonneg (f_nonneg hx _) (f_nonneg hx _)) (sq_nonneg _)

lemma risk_pos {X B : ℝ} (hx : 0 < X) (hb : 0 < B) : 0 ≤ risk X B := by
  rw [decomposition]
  exact add_nonneg (cost_pos hx hb) (div_nonneg (f_nonneg hx _) hb.le)

lemma block_estimate {X B : ℝ} (hx : 0 < X) (hb : 0 < B) (s : Finset ℝ)
    (hs : full (Ioc B (2*B)) s) :
    (M (3*X) (W s))^2 ≤ 324*X^2/B * risk X B := by
  have hbt : B ≤ 2*B := by linarith
  obtain ⟨G,hG⟩ := full_exists B
  have hp := mean_three hx _ (positive_union hb hbt hG hs)
  have hc := cost_pos hx hb
  have hg : (M (3*X) (residual G s (2*B)))^2 ≤ 2/B*(81*X^2*cost X B (2*B)) := by
    apply le_trans (good_end hx hb hbt hG hs)
    exact mul_le_mul_of_nonneg_right
      (sub_le_self _ (show 0 ≤ (2*B)⁻¹ by positivity)) (by positivity)
  have he : W s = fun u => residual G s (2*B) u + (rho (2*B))⁻¹*P (G ∪ s) u := by
    funext u
    simp [residual]
  have ht : M (3*X) (W s) ≤ M (3*X) (residual G s (2*B)) + 1/B * M (3*X) (P (G ∪ s)) := by
    rw [he]
    apply (M_add (res_cont _ _ _) _ _).trans
    rw [M_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((inv_weight (hb.trans_le hbt)).trans (one_div_le_one_div_of_le hb hbt)) lpNorm_nonneg)
  have hF := f_nonneg hx (2*B)
  apply (pow_le_pow_left₀ (show 0 ≤ M (3*X) (W s) from lpNorm_nonneg) ht 2).trans
  calc
    _ ≤ 2*(M (3*X) (residual G s (2*B)))^2 + 2*(1/B * M (3*X) (P (G ∪ s)))^2 := by
      nlinarith [sq_nonneg (M (3*X) (residual G s (2*B)) - 1/B * M (3*X) (P (G ∪ s)))]
    _ ≤ 2*(2/B*(81*X^2*cost X B (2*B))) + 4*((1/B)^2 * (81*X^2 * F X (2*B))) := by
      rw [mul_pow (1/B)]
      gcongr
      norm_num
    _ = _ := by rw [decomposition]; ring

lemma g_block {X H T : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X)
    (ht : 0 < T) (hlo : X/(2*H) < T) (j : ℕ) (s : Finset ℝ)
    (hs : full (Ioc ((2:ℝ)^j*T) (2*((2:ℝ)^j*T))) s) :
    (∫ u in Icc X (2*X), ‖g H (sym s) u‖^2) ≤
      10368*H*X * risk X ((2:ℝ)^j*T) / (2:ℝ)^j := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  let B := (2:ℝ)^j*T
  have hb : 0 < B := by unfold B;positivity
  have hp (y : ℝ) (hy : y ∈ s) : 0 < y := hb.trans ((hs y).mp hy).1.1
  apply (integral_estimate hx0 hh0.le (show 2*X+H ≤ 3*X by linarith) s hp).2.trans
  apply (mul_le_mul_of_nonneg_left (block_estimate hx0 hb s hs) (by norm_num : (0:ℝ) ≤ 16)).trans
  rw [← mul_assoc, mul_div_right_comm (10368*H*X)]
  apply mul_le_mul_of_nonneg_right _ (risk_pos hx0 hb)
  have hlow := (div_lt_iff₀ (show 0 < 2*H by positivity)).mp hlo
  unfold B
  field_simp
  nlinarith

end ZUpper.Prox
end
noncomputable section
namespace ZUpper.Prox
open MeasureTheory Set

def fee (X T : ℝ) (J : ℕ) :=
  ∑ j ∈ Finset.range J, (1/Real.sqrt 2)^j * risk X ((2:ℝ)^j*T)
def budget (X T : ℝ) (J : ℕ) := F X T / T + fee X T J

lemma Mwin_sq (X H : ℝ) (S : Finset ℝ) :
    (Mwin X (g H S))^2 = ∫ u in Icc X (2*X), ‖g H S u‖^2 := by
  rw [Mwin,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (g_cont H S).aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow,Real.sq_sqrt]
  exact integral_nonneg (fun _ => sq_nonneg _)

lemma Mwin_union (X H : ℝ) (a b : Finset ℝ) (hd : Disjoint a b) :
    Mwin X (g H (a ∪ b)) ≤ Mwin X (g H a) + Mwin X (g H b) := by
  have he : g H (a ∪ b) = g H a + g H b := by
    funext u
    exact Finset.sum_union hd
  rw [he]
  apply lpNorm_add_le (p:=2) _ (by norm_num)
  apply (memLp_two_iff_integrable_sq_norm (g_cont _ _).aestronglyMeasurable).mpr
  exact ((g_cont _ _).norm.pow 2).integrableOn_Icc

lemma layer_full (T : ℝ) (j : ℕ) : full (Ioc 0 ((2:ℝ)^j*T)) (layer T j) :=
  Classical.choose_spec (full_exists _)

lemma layer_succ (T : ℝ) (j : ℕ) : full (Ioc 0 (2*((2:ℝ)^j*T))) (layer T (j+1)) := by
  rw [show 2*((2:ℝ)^j*T) = (2:ℝ)^(j+1)*T by ring]
  exact layer_full _ _

lemma ring_full {T : ℝ} (ht : 0 < T) (j : ℕ) :
    full (Ioc ((2:ℝ)^j*T) (2*((2:ℝ)^j*T))) (ringList T j) := by
  have hb : 0 < (2:ℝ)^j*T := by positivity
  intro y
  rw [ringList,Finset.mem_sdiff,layer_succ,layer_full]
  constructor
  · rintro ⟨⟨⟨h₀,h₂⟩,hm⟩,h₁⟩
    exact ⟨⟨lt_of_not_ge (fun h => h₁ ⟨⟨h₀,h⟩,hm⟩), h₂⟩,hm⟩
  · rintro ⟨⟨h₁,h₂⟩,hm⟩
    exact ⟨⟨⟨hb.trans h₁,h₂⟩,hm⟩,fun h => h₁.not_ge h.1.2⟩

lemma tower (X H : ℝ) {T : ℝ} (ht : 0 < T) (J : ℕ) :
    Mwin X (g H (sym (layer T J))) ≤ Mwin X (g H (sym (layer T 0))) +
      ∑ j ∈ Finset.range J, Mwin X (g H (sym (ringList T j))) := by
  induction J with
  | zero => simp
  | succ j ih =>
    let B := (2:ℝ)^j*T
    have hb : 0 < B := by unfold B;positivity
    have ha := sym_full (le_refl 0) _ (layer_full T j)
    have hr := sym_full hb.le _ (ring_full ht j)
    have hc := sym_full (le_refl 0) _ (layer_succ T j)
    have hdis : Disjoint (sym (layer T j)) (sym (ringList T j)) := by
      rw [Finset.disjoint_left]
      intro y hy hz
      exact ((hr y).mp hz).1.1.not_ge ((ha y).mp hy).1.2
    have he : sym (layer T (j+1)) = sym (layer T j) ∪ sym (ringList T j) := by
      ext y
      rw [Finset.mem_union,ha,hr,hc]
      change ((0 < |y| ∧ |y| ≤ 2*B) ∧ 0 < mult y) ↔
        ((0 < |y| ∧ |y| ≤ B) ∧ 0 < mult y) ∨ ((B < |y| ∧ |y| ≤ 2*B) ∧ 0 < mult y)
      constructor
      · rintro ⟨⟨h,h₂⟩,hm⟩
        rcases le_or_gt |y| B with hl|hl
        · exact Or.inl ⟨⟨h,hl⟩,hm⟩
        exact Or.inr ⟨⟨hl,h₂⟩,hm⟩
      · rintro (⟨⟨h,h₂⟩,hm⟩|⟨⟨h,h₂⟩,hm⟩)
        · exact ⟨⟨h,by linarith⟩,hm⟩
        exact ⟨⟨hb.trans h,h₂⟩,hm⟩
    rw [he,Finset.sum_range_succ,← add_assoc]
    exact (Mwin_union X H _ _ hdis).trans (add_le_add ih le_rfl)

lemma fee_pos {X T : ℝ} (hx : 0 < X) (ht : 0 < T) (J : ℕ) : 0 ≤ fee X T J := by
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (risk_pos hx (by positivity)))

lemma budget_pos {X T : ℝ} (hx : 0 < X) (ht : 0 < T) (J : ℕ) : 0 ≤ budget X T J := by
  unfold budget
  exact add_nonneg (div_nonneg (f_nonneg hx _) ht.le) (fee_pos hx ht J)

lemma high_layers {X H T : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X)
    (ht : 0 < T) (hlo : X/(2*H) < T) (J : ℕ) :
    (∑ j ∈ Finset.range J, Mwin X (g H (sym (ringList T j))))^2 ≤
      4*(10368*H*X)*fee X T J := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  apply combine J _ (fun j => Mwin X (g H (sym (ringList T j))))
    (fun j => risk X ((2:ℝ)^j*T)) (by positivity) (fun _ _ => lpNorm_nonneg)
    (fun _ _ => risk_pos hx0 (by positivity))
  intro j _
  rw [Mwin_sq]
  exact g_block hx hh hhx ht hlo j _ (ring_full ht j)

end ZUpper.Prox
end
noncomputable section
namespace ZUpper.Prox
open MeasureTheory Set Complex
open scoped ComplexConjugate

lemma low_pos (X H T : ℝ) (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X) (ht : 0 < T)
    (htx : T ≤ X/H) (s : Finset ℝ) (hs : full (Ioc 0 T) s) :
    (∫ u in Icc X (2*X), ‖g H (sym s) u‖^2) ≤ 324*H*X*(F X T/T) := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have hsp : ∀ y ∈ s, 0 < y := fun y hy => ((hs y).mp hy).1.1
  have hg (u : ℝ) (hu : u ∈ Icc X (2*X)) : ‖g H (sym s) u‖^2 ≤ 4*‖g H s u‖^2 := by
    have h1 := hx0.le.trans hu.1
    have h2 := add_nonneg h1 hh0.le
    have he : g H (sym s) u = g H s u + conj (g H s u) := by
      simp only [g_eq,W_sym _ hsp h2,W_sym _ hsp h1,map_sub]
      ring
    have hnorm : ‖g H (sym s) u‖ ≤ 2*‖g H s u‖ := by
      rw [he]
      simpa [two_mul] using norm_add_le (g H s u) (conj (g H s u))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
  have hi (U : Finset ℝ) : IntegrableOn (fun u => ‖g H U u‖^2) (Icc X (2*X)) :=
    ((g_cont H U).norm.pow 2).continuousOn.integrableOn_Icc
  have hM := mean_three hx0 s hs
  have hf : 0 ≤ F X T := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hM) (by positivity)
  calc
    _ ≤ ∫ u in Icc X (2*X), 4 * ‖g H s u‖ ^ 2 :=
      setIntegral_mono_on (hi _) ((hi s).const_mul 4) measurableSet_Icc hg
    _ ≤ 4 * (H^2/X^2 * (81*X^2 * F X T)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((low X H hx hh hhx s).trans
        (mul_le_mul_of_nonneg_left hM (by positivity))) (by norm_num)
    _ = 324 * H * (H * F X T) := by field_simp; ring
    _ ≤ 324 * H * (X/T * F X T) := by
      have h' := (le_div_iff₀ hh0).mp htx
      have h : H ≤ X/T := (le_div_iff₀ ht).mpr (by linarith)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hf) (by positivity)
    _ = _ := by ring

end ZUpper.Prox
end
noncomputable section
namespace ZUpper.Prox
open Set MeasureTheory

lemma tower_sq {X H T : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X)
    (ht : 0 < T) (hlo : X/(2*H) < T) (htx : T ≤ X/H) (J : ℕ) :
    (∫ u in Icc X (2*X), ‖g H (sym (layer T J)) u‖^2) ≤
      100000*H*X*(budget X T J+budget (2*X) T J) := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have hs : full (Ioc 0 T) (layer T 0) := by simpa only [pow_zero,one_mul] using layer_full T 0
  have hl := low_pos X H T hx hh hhx ht htx _ hs
  rw [← Mwin_sq] at hl
  have hu := high_layers hx hh hhx ht hlo J
  let l := Mwin X (g H (sym (layer T 0)))
  let u := ∑ j ∈ Finset.range J, Mwin X (g H (sym (ringList T j)))
  have hmid : (l+u)^2 ≤ 2*(324*H*X*(F X T/T)) + 2*(4*(10368*H*X)*fee X T J) := by
    change l^2 ≤ _ at hl
    change u^2 ≤ _ at hu
    nlinarith [sq_nonneg (l-u)]
  rw [← Mwin_sq]
  apply (pow_le_pow_left₀ (show 0 ≤ Mwin X (g H (sym (layer T J))) from lpNorm_nonneg)
    (tower X H ht J) 2).trans
  apply hmid.trans
  have h1 := mul_nonneg (mul_pos hh0 hx0).le (div_nonneg (f_nonneg hx0 T) ht.le)
  have h2 := mul_nonneg (mul_pos hh0 hx0).le (fee_pos hx0 ht J)
  have h3 := mul_nonneg (mul_pos hh0 hx0).le (budget_pos (show 0 < 2*X by positivity) ht J)
  rw [budget]
  linarith

lemma final_est (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℝ) (m L : ℕ), 2 ≤ X → 1 ≤ H → H ≤ X →
      let T := (2:ℝ)^m
      X/(2*H) < T → T ≤ X/H → X^2 ≤ (2:ℝ)^L → (2:ℝ)^L < 2*X^2 →
      (∀ Y : ℝ, Y = X ∨ Y = 2*X → ∀ j < L-m, let B := (2:ℝ)^j*T
        IntervalIntegrable (fun t => (F Y t + F Y B)/t^2) volume B (2*B)) ∧
      IntegrableOn (fun x => (psiStep (x+H)-psiStep x-H)^2) (Icc X (2*X)) ∧
      (∫ x in Icc X (2*X), (psiStep (x+H)-psiStep x-H)^2) ≤
        C*(H*X*(budget X T (L-m)+budget (2*X) T (L-m))+Real.log (2*X)^2) := by
  obtain ⟨C,hC,hz⟩ := Conjectures.TriangleLogSaving.Z01bV2 hRH
  refine ⟨2*C+2*100000,by positivity,?_⟩
  intro X H m L hx hh hhx T hlo htx hz₁ hz₂
  have ht : 0 < T := by unfold T; positivity
  have hx0 : 0 < X := by linarith
  have hml : m ≤ L := by
    have h : T ≤ (2:ℝ)^L :=
      htx.trans ((div_le_self hx0.le hh).trans ((show X ≤ X^2 by nlinarith).trans hz₁))
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h
  have he : (2:ℝ)^(L-m)*T = (2:ℝ)^L := by unfold T;rw [← pow_add,Nat.sub_add_cancel hml]
  have hfull : full (Ioc 0 ((2:ℝ)^L)) (layer T (L-m)) := by
    simpa only [he] using layer_full T (L-m)
  obtain ⟨S,hS,hr⟩ := hz X H ((2:ℝ)^L) hx hh hhx hz₁ hz₂
  have hQ := add_nonneg (budget_pos hx0 ht (L-m))
    (budget_pos (show 0 < 2*X by positivity) ht (L-m))
  constructor
  · intro Y _ j _ B
    have hb : 0 < B := by unfold B; positivity
    exact f_int Y B hb (by linarith)
  apply transfer X H _ C 100000 _ hx hh hC (by norm_num) hQ S hS hr
  rw [sym_eq hfull hS]
  exact tower_sq hx hh hhx ht hlo htx (L-m)

end ZUpper.Prox
end
noncomputable section
namespace ZUpper.Prox
open Set MeasureTheory

def A (x : ℝ) := ∑ m ∈ levels x, (F x ((2:ℝ)^m)/(2:ℝ)^m +
  ∫ t in ((2:ℝ)^m)..((2:ℝ)^(m+1)), F x t / t^2)

def ticks (x : ℝ) (m : ℕ) := F x ((2:ℝ)^m)/(2:ℝ)^m
def slab (x : ℝ) (m : ℕ) := ∫ t in ((2:ℝ)^m)..((2:ℝ)^(m+1)), F x t / t^2
def score (x : ℝ) (L : ℕ) :=
  (∑ n ∈ Finset.range (L+1), ticks x n) + ∑ n ∈ Finset.range L, slab x n

lemma ticks_nonneg {x : ℝ} (hx : 0 < x) (m : ℕ) : 0 ≤ ticks x m :=
  div_nonneg (f_nonneg hx _) (by positivity)

lemma slab_nonneg {x : ℝ} (hx : 0 < x) (m : ℕ) : 0 ≤ slab x m := by
  apply intervalIntegral.integral_nonneg (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_succ m))
  exact fun t _ => div_nonneg (f_nonneg hx t) (sq_nonneg _)

lemma A_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ A x := by
  have h : 0 < x := by linarith
  exact Finset.sum_nonneg (fun m _ => add_nonneg (ticks_nonneg h m) (slab_nonneg h m))

lemma A_int {x : ℝ} (_hx : 2 ≤ x) (m : ℕ) (_hm : m ∈ levels x) :
    IntervalIntegrable (fun t => F x t/t^2) volume ((2:ℝ)^m) ((2:ℝ)^(m+1)) := by
  have hzero : F x 0 = 0 := by
    rw [F_eq _ _ ∅ (by intro y;simp)]
    simp
  have h := f_int x 0 (a:=(2:ℝ)^m) (b:=(2:ℝ)^(m+1)) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  simpa only [hzero,add_zero] using h

lemma score_le {x : ℝ} (hx : 0 < x) {L : ℕ} (hl : (2:ℝ)^L ≤ 2*x^2) : score x L ≤ A x := by
  have hle : L ≤ ⌊Real.logb 2 (2*x^2)⌋₊ := by
    apply Nat.le_floor
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast]
    exact hl
  have hs : Finset.range (L+1) ⊆ levels x := Finset.range_mono (Nat.succ_le_succ hle)
  have ht : Finset.range L ⊆ levels x := (Finset.range_mono (Nat.le_succ _)).trans hs
  change score x L ≤ ∑ n ∈ levels x, (ticks x n + slab x n)
  rw [Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => ticks_nonneg hx i))
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => slab_nonneg hx i))

lemma dyadic_total {X : ℝ} {L : ℕ} (hx : 2 ≤ X) (h₁ : X^2 ≤ (2:ℝ)^L)
    (h₂ : (2:ℝ)^L < 2*X^2) :
    (∑ m ∈ Finset.range L,
      (budget X ((2:ℝ)^m) (L-m) + budget (2*X) ((2:ℝ)^m) (L-m))) ≤ 17*(A X+A (2*X)) := by
  have h0 : 0 < X := by linarith
  have h0' : 0 < 2*X := by linarith
  let V : ℝ → ℝ → ℝ := fun y t => if 0 < y then F y t else 0
  have hp (y t : ℝ) : 0 ≤ V y t := by
    unfold V
    split
    · exact f_nonneg (by assumption) _
    · exact le_rfl
  have h := Conjectures.TriangleLogSaving.D02c X L V h0 h₁ h₂ hp
  have hpow (m j : ℕ) : (2:ℝ)^(m+j) = (2:ℝ)^j*(2:ℝ)^m := by rw [pow_add,mul_comm]
  have he (t : ℝ) : V X t = F X t := ite_eq_left h0
  have he' (t : ℝ) : V (2*X) t = F (2*X) t := ite_eq_left h0'
  dsimp only at h
  simp only [he,he'] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (score_le h0 h₂.le) (score_le (L:=L) h0' (by nlinarith))) (by norm_num : (0:ℝ)≤17))
  refine le_trans ?_ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m _
  simp only [budget,fee,risk,hpow]

end ZUpper.Prox
end

noncomputable section
namespace ZUpper.Prox
open Set MeasureTheory

lemma dyadic_rotate {X : ℝ} {k L : ℕ} (hx : 2 ≤ X)
    (hk : (2:ℝ)^k ≤ X) (hk' : X < (2:ℝ)^(k+1)) (h₁ : X^2 ≤ (2:ℝ)^L)
    (h₂ : (2:ℝ)^L < 2*X^2) (N : ℕ) :
    (∑ i ∈ (Finset.range N).filter (fun i => (2:ℝ)^i ≤ X),
      (budget X ((2:ℝ)^(k-i)) (L-(k-i)) + budget (2*X) ((2:ℝ)^(k-i)) (L-(k-i)))) ≤
      17*(A X+A (2*X)) := by
  let S := (Finset.range N).filter (fun i => (2:ℝ)^i ≤ X)
  let b := fun m : ℕ => budget X ((2:ℝ)^m) (L-m) + budget (2*X) ((2:ℝ)^m) (L-m)
  have hik (i : ℕ) (hi : i ∈ S) : i ≤ k := by
    have h := (Finset.mem_filter.mp hi).2.trans_lt hk'
    exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h)
  have hkl : k < L :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (show (2:ℝ)^k < (2:ℝ)^L by nlinarith)
  have hsub : S.image (fun i => k-i) ⊆ Finset.range L := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le k i) hkl)
  have hinj : Set.InjOn (fun i : ℕ => k-i) (↑S : Set ℕ) := by
    intro i hi j hj h
    have h1 := hik i hi
    have h2 := hik j hj
    dsimp at h
    omega
  have hpos (m : ℕ) : 0 ≤ b m := by
    have h0 : 0 < X := by linarith
    exact add_nonneg (budget_pos h0 (by positivity) _) (budget_pos (by positivity) (by positivity) _)
  change (∑ i ∈ S, b (k-i)) ≤ _
  rw [← Finset.sum_image (f:=b) hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hpos m)).trans
    (dyadic_total hx h₁ h₂)

theorem dtotal (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (N : ℕ), 2 ≤ X →
      (∑ i ∈ (Finset.range N).filter (fun i => (2:ℝ)^i ≤ X), Jc X ((2:ℝ)^i)/(2:ℝ)^i) ≤
        C * (Real.log (2*X)^2 + X * (A X + A (2*X))) := by
  obtain ⟨C,hC,hest⟩ := final_est hRH
  refine ⟨17*C,by positivity,?_⟩
  intro X N hx
  have hx0 : 0 < X := by linarith
  obtain ⟨L,h₁,h₂⟩ := dyadic_ceil hx
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (show 1 ≤ X by linarith) (by norm_num : (1:ℝ)<2)
  let S := (Finset.range N).filter (fun i => (2:ℝ)^i ≤ X)
  let q := fun i : ℕ => budget X ((2:ℝ)^(k-i)) (L-(k-i)) +
    budget (2*X) ((2:ℝ)^(k-i)) (L-(k-i))
  have hq : (∑ i ∈ S, q i) ≤ 17*(A X+A (2*X)) := dyadic_rotate hx hk hk' h₁ h₂ N
  have hs (i : ℕ) (hi : i ∈ S) : Jc X ((2:ℝ)^i)/(2:ℝ)^i ≤
      C*X*q i + C*Real.log (2*X)^2*((2:ℝ)^i)⁻¹ := by
    have hix := (Finset.mem_filter.mp hi).2
    have hik : i ≤ k := Nat.le_of_lt_succ
      ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (hix.trans_lt hk'))
    have hmul : (2:ℝ)^(k-i)*2^i = 2^k := by rw [← pow_add,Nat.sub_add_cancel hik]
    have hlo : X/(2*2^i) < (2:ℝ)^(k-i) := by
      rw [div_lt_iff₀ (by positivity), ← mul_assoc,mul_comm ((2:ℝ)^(k-i)) 2, mul_assoc,hmul]
      simpa only [pow_succ,mul_comm] using hk'
    have hhi : (2:ℝ)^(k-i) ≤ X/2^i := (le_div_iff₀ (by positivity)).mpr (hmul.trans_le hk)
    have hmain : Jc X ((2:ℝ)^i) ≤ C*((2:ℝ)^i*X*q i + Real.log (2*X)^2) :=
      (hest X (2^i) (k-i) L hx (one_le_pow₀ (by norm_num)) hix hlo hhi h₁ h₂).2.2
    apply (div_le_div_of_nonneg_right hmain (show 0 ≤ (2:ℝ)^i by positivity)).trans_eq
    field_simp
  apply (Finset.sum_le_sum hs).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left hq (show 0 ≤ C*X by positivity))
    (mul_le_mul_of_nonneg_left (geom_bound (N:=N) X) (show 0 ≤ C*Real.log (2*X)^2 by positivity))).trans
  linarith [show 0 ≤ C*Real.log (2*X)^2 by positivity]

end ZUpper.Prox
end

noncomputable section
namespace ZUpper.Prox
open Finset ZLayer

def bag (N : ℕ) := ∑ r ∈ rows N, grid N r*(A (grid N r) + A (2*grid N r))

lemma bag_nonneg (N : ℕ) : 0 ≤ bag N := by
  apply sum_nonneg
  intro r hr
  have hx : 2 ≤ grid N r := (mem_filter.mp hr).2
  exact mul_nonneg (by linarith) (add_nonneg (A_nonneg hx) (A_nonneg (by linarith)))

def JControl (C : ℝ) :=
  ∀ (X : ℝ) (N : ℕ), 2 ≤ X →
    (∑ i ∈ (range N).filter (fun i => (2:ℝ)^i ≤ X), Jc X ((2:ℝ)^i)/(2:ℝ)^i) ≤
      C * (Real.log (2*X)^2 + X * (A X + A (2*X)))

lemma cross_bound {N : ℕ} (hn : 2 ≤ N) (k : ℕ) {C : ℝ} (hC : 0 < C) (hc : JControl C) :
    (∑ i ∈ range k, ∑ r ∈ wid N (2^i), Jc (grid N r) ((2^i:ℕ):ℝ)/((2^i:ℕ):ℝ)) ≤
       C * (25*(N:ℝ)*Real.log N^2 + bag N) := by
  rw [cross]
  apply (sum_le_sum (fun r hr => hc (grid N r) k (mem_filter.mp hr).2)).trans
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (row_logs hn) le_rfl) hC.le

lemma levels_bound {N k : ℕ} (hn : 2 ≤ N) (hk : 2^k ≤ N)
    {C : ℝ} (hC : 0 < C) (he : EdgeControl C) {D : ℝ} (hD : 0 < D) (hc : JControl D) :
    (∑ i ∈ range (k+1), mass err N (2^i)/(2*(2:ℝ)^i)) ≤
       2500*C*N*Real.log N^2 + D * (25*(N:ℝ)*Real.log N^2 + bag N) := by
  have hm (i : ℕ) (hi : i ∈ range (k+1)) :
      mass err N (2^i)/(2*(2:ℝ)^i) ≤ 1250*C*(2:ℝ)^i*Real.log N^2 +
        ∑ r ∈ wid N (2^i), Jc (grid N r) ((2^i:ℕ):ℝ)/((2^i:ℕ):ℝ) := by
    have hip : 2^i ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_of_lt_succ (mem_range.mp hi))).trans hk
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      mass_bound hC he hn (Nat.one_le_two_pow (n:=i)) hip
  refine (sum_le_sum hm).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  refine add_le_add ?_ (cross_bound hn (k+1) hD hc)
  have hgeom : (∑ i ∈ range (k+1), (2:ℝ)^i) ≤ 2*N := by
    have hk' : (2:ℝ)^k ≤ N := by exact_mod_cast hk
    rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
    linarith
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hgeom hC.le]

theorem integrated (hRH : RiemannHypothesis) {C : ℝ} (hC : 0 < C) (he : EdgeControl C) :
    ∃ W : ℝ, 0 < W ∧ ∀ N : ℕ, 2 ≤ N → |tri N| ≤ W*((N:ℝ)*Real.log N^2 + bag N) := by
  obtain ⟨D,hD,hj⟩ := dtotal hRH
  refine ⟨2525*C+25*D,by positivity,?_⟩
  intro N hn
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by omega : 1 ≤ N) (by decide : (1:ℕ) < 2)
  rw [← box_one]
  apply (decompose err_zero hk'.le).trans
  apply (add_le_add (terminal hC he hn hk'.le) (levels_bound hn hk hC he hD hj)).trans
  linarith [mul_nonneg hC.le (bag_nonneg N),mul_nonneg hD.le (bag_nonneg N)]

end ZUpper.Prox
end
end


section
namespace ZUpper.Prox
open Set MeasureTheory
noncomputable section

lemma max_at (X a b : ℝ) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∀ u ∈ Icc a b, F X u ≤ F X t := by
  classical
  let E := F X '' Icc a b
  have he : E.Finite := by
    let e (S : Finset ℝ) := ∑ y ∈ S, ∑ z ∈ S, weight X y z
    apply ((upperList b).powerset.finite_toSet.image e).subset
    rintro v ⟨u,hu,rfl⟩
    refine ⟨upperList u,Finset.mem_powerset.mpr ?_,rfl⟩
    intro y hy
    have h := ((Classical.choose_spec (full_exists u)) y).mp hy
    exact ((Classical.choose_spec (full_exists b)) y).mpr ⟨⟨h.1.1,h.1.2.trans hu.2⟩,h.2⟩
  have hn : he.toFinset.Nonempty :=
    ⟨F X a,he.mem_toFinset.mpr ⟨a,left_mem_Icc.mpr hab,rfl⟩⟩
  obtain ⟨t,ht,hf⟩ := he.mem_toFinset.mp (he.toFinset.max'_mem hn)
  refine ⟨t,ht,fun u hu => ?_⟩
  rw [hf]
  exact Finset.le_max' he.toFinset _ (he.mem_toFinset.mpr ⟨u,hu,rfl⟩)

lemma A_pick {X : ℝ} (hx : 2 ≤ X) :
    ∃ t : ℕ → ℝ, (∀ j ∈ levels X, (2:ℝ)^j ≤ t j ∧ t j ≤ (2:ℝ)^(j+1)) ∧
    A X ≤ 2 * ∑ j ∈ levels X, F X (t j)/(2:ℝ)^j := by
  have hpow (j : ℕ) : (2:ℝ)^j ≤ (2:ℝ)^(j+1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  choose t ht hm using (fun j : ℕ => max_at X _ _ (hpow j))
  refine ⟨t,fun j _ => ht j,?_⟩
  rw [A, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j hj
  let B := (2:ℝ)^j
  have hb : 0 < B := by unfold B; positivity
  have hs : (∫ u in ((2:ℝ)^j)..((2:ℝ)^(j+1)), F X u/u^2) ≤
      F X (t j)/B := by
    calc
      _ ≤ ∫ _u in ((2:ℝ)^j)..((2:ℝ)^(j+1)), F X (t j)/B^2 := by
        refine intervalIntegral.integral_mono_on (hpow j) (A_int hx j hj)
          intervalIntegrable_const ?_
        intro u hu
        have h0 : 0 < u := hb.trans_le hu.1
        have hf := f_nonneg (show 0 < X by linarith) (t j)
        exact (div_le_div_of_nonneg_right (hm j u hu) (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left hf (by positivity) (pow_le_pow_left₀ hb.le hu.1 _))
      _ = _ := by
        rw [intervalIntegral.integral_const,smul_eq_mul,pow_succ]
        change (B*2-B)*(F X (t j)/B^2) = F X (t j)/B
        field_simp
        ring
  rw [two_mul]
  exact add_le_add (div_le_div_of_nonneg_right (hm _ _ (left_mem_Icc.mpr (hpow j))) hb.le) hs

end
end ZUpper.Prox
end


section
noncomputable section
namespace Move4
open Patch5 TriSD3Local

def hi4 (Y : ℝ) (m : ℕ) (d : ℝ) := hi Y m * Real.exp (2*d)
def boxes4 (Y a T d : ℝ) :=
  ∑ m ∈ idx Y, if lo Y m/4 ≤ T ∧ a < 2*hi4 Y m d then
    min T (2*hi4 Y m d)*(Real.log Y/(m:ℝ))^2 else 0

def free4 (Y a b d : ℝ) := ∀ m : ℕ, 2 ≤ m → ∀ u ∈ Set.Icc a b,
  let th := Real.log (u/(2*Real.pi))/2
  Real.log Y ∉ Set.Icc (2*(m:ℝ)*(th-Real.log 16-d)-Real.log 2-3/10)
    (2*(m:ℝ)*th+(m:ℝ)/2+3/10)

def Good4 (k : ℝ → ℝ) (c : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (Y C d : ℝ) :=
  ∀ j : ℕ, t j + width c t j < Y → free4 Y (t j) (t j+width c t j) d →
    ∀ Γ : Finset ℝ, (∀ y : ℝ, y ∈ Γ ↔ y ∈ Set.Icc (t j) (t j+width c t j) ∧ 0 < wt y) →
      Q (kernel k (Real.log Y)) Γ (fun y => wt y * φ j y) ≤
      C * width c t j * Real.log (t j/(2*Real.pi)) / (2*Real.pi)

def fee4 (Y T z d : ℝ) (m : ℕ) : ℝ :=
  if lo Y m/4 ≤ T ∧ z ≤ hi4 Y m d then (Real.log Y/(m:ℝ))^2 else 0

lemma fee4_pos (Y T z d : ℝ) (m : ℕ) : 0 ≤ fee4 Y T z d m := by
  unfold fee4
  split <;> positivity

end Move4
end
end


section
namespace Move4
open Patch5 Finset
noncomputable section

theorem boxes_pos (Y T d : ℝ) (_hY : 2 ≤ Y) (hT : 0 ≤ T) : 0 ≤ boxes4 Y 0 T d := by
  unfold boxes4
  refine sum_nonneg fun m _ => ?_
  split
  · rename_i h
    exact mul_nonneg (le_min hT h.2.le) (sq_nonneg _)
  · exact le_rfl

theorem boxes_mono (Y d : ℝ) (hY : 2 ≤ Y) : Monotone (fun T => boxes4 Y 0 T d) := by
  intro s t hst
  dsimp only [boxes4]
  refine sum_le_sum fun m _ => ?_
  have hy : 0 < Y := by linarith
  have hl : 0 < lo Y m := by unfold lo; positivity
  split
  · rename_i hs
    rw [ite_eq_left (show lo Y m/4 ≤ t ∧ 0 < 2*hi4 Y m d from ⟨hs.1.trans hst,hs.2⟩)]
    exact mul_le_mul_of_nonneg_right (min_le_min_right _ hst) (sq_nonneg _)
  · split
    · rename_i ht
      exact mul_nonneg (le_min (by linarith [ht.1]) ht.2.le) (sq_nonneg _)
    · exact le_rfl

lemma box_ratio {Y : ℝ} {m : ℕ} (hY : 2 ≤ Y) (hm : 2 ≤ m) :
    hi Y m ≤ 256 * Real.exp 2 * lo Y m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 : (Real.log 2 + 3/10)/(m:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h2 : (3/10:ℝ)/(m:ℝ) ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have he := Real.exp_le_exp.mpr (show (Real.log 2+3/10)/(m:ℝ) ≤
    2+(-(1/2:ℝ)-(3/10:ℝ)/(m:ℝ)) by linarith)
  rw [Real.exp_add] at he
  have hy : 0 < Y := by linarith
  unfold lo hi
  calc
    _ ≤ 512 * Real.pi * (Real.exp 2 * Real.exp (-(1/2:ℝ)-(3/10:ℝ)/(m:ℝ))) * Y^(1/(m:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = _ := by ring

def cap4 (d : ℝ) : ℝ := 4096 * Real.exp 2 * Real.exp (2*d)
lemma cap4_pos (d : ℝ) : 0 < cap4 d := by unfold cap4; positivity

private lemma cap4_log (d : ℝ) (hd : 0 ≤ d) :
    Real.log (1+cap4 d) ≤ 8200*(1+d) := by
  have h : 1 ≤ Real.exp 2 * Real.exp (2*d) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by positivity)
  have hh := Real.log_le_log (add_pos zero_lt_one (cap4_pos d))
    (show 1+cap4 d ≤ 8192 * Real.exp 2 * Real.exp (2*d) by unfold cap4; linarith)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp, Real.log_exp] at hh
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8192)]

private lemma log_budget {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 2) (hxy : y ≤ x) :
    y ≤ 8 * (Real.log (1+x)-Real.log (1+x/2)) := by
  have hr := Real.log_le_sub_one_of_pos (show 0 < (1+x/2)/(1+x) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hr
  have hh : y ≤ 8 * (1 - (1+x/2)/(1+x)) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hy hx]
  linarith

lemma box_dyad {Y d : ℝ} {m : ℕ} (hY : 2 ≤ Y) (hd : 0 ≤ d) (hm : 2 ≤ m) (k : ℕ) :
    (∑ j ∈ range k, (if lo Y m/4 ≤ (2:ℝ)^(j+1) ∧ 0 < 2*hi4 Y m d then
      min ((2:ℝ)^(j+1)) (2*hi4 Y m d)*(Real.log Y/(m:ℝ))^2 else 0)/(2:ℝ)^j) ≤
      65600*(1+d)*(Real.log Y/(m:ℝ))^2 := by
  let x := fun j : ℕ => 2*hi4 Y m d/(2:ℝ)^j
  let f := fun j : ℕ => Real.log (1+min (cap4 d) (x j))
  let w := (Real.log Y/(m:ℝ))^2
  have hw : 0 ≤ w := sq_nonneg _
  have hy : 0 < Y := by linarith
  have hh : 0 < hi4 Y m d := by unfold hi4 hi; positivity
  have hx (j : ℕ) : 0 ≤ x j := by unfold x; positivity
  calc
    _ ≤ ∑ j ∈ range k, 8*(f j-f (j+1))*w := by
      refine sum_le_sum fun j _ => ?_
      have hhalf : x (j+1) = x j/2 := by unfold x; rw [pow_succ,div_div]
      have hdec : x (j+1) ≤ x j := by rw [hhalf]; linarith [hx j]
      split
      · rename_i ht
        have hu : x j ≤ cap4 d := by
          rw [show x j = 2*hi4 Y m d/(2:ℝ)^j from rfl,div_le_iff₀ (by positivity : 0 < (2:ℝ)^j)]
          have h0 : lo Y m ≤ 8*(2:ℝ)^j := by
            have h := ht.1
            rw [pow_succ] at h
            linarith
          have hu' : 2*hi Y m ≤ 4096 * Real.exp 2 * (2:ℝ)^j := by
            linarith [box_ratio hY hm,mul_le_mul_of_nonneg_left h0 (Real.exp_pos 2).le]
          unfold cap4 hi4
          linarith [mul_le_mul_of_nonneg_right hu' (Real.exp_pos (2*d)).le]
        dsimp only [f]
        rw [min_eq_right hu, min_eq_right (hdec.trans hu), hhalf, mul_div_right_comm]
        apply mul_le_mul_of_nonneg_right _ hw
        refine log_budget (hx j) ?_ ?_
        · rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^j)]
          exact (min_le_left _ _).trans_eq (by rw [pow_succ,mul_comm])
        · exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      · rw [zero_div]
        have hn := le_min (cap4_pos d).le (hx (j+1))
        have hf : f (j+1) ≤ f j := Real.log_le_log (by linarith : 0 <
          1+min (cap4 d) (x (j+1))) (add_le_add le_rfl (min_le_min_left _ hdec))
        exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hf)) hw
    _ = 8*(f 0-f k)*w := by rw [← sum_mul,← mul_sum,sum_range_sub']
    _ ≤ _ := by
      have h0 : f 0 ≤ 8200*(1+d) := (Real.log_le_log
        (add_pos_of_pos_of_nonneg zero_lt_one (le_min (cap4_pos d).le (hx 0)))
        (add_le_add le_rfl (min_le_left _ _))).trans (cap4_log d hd)
      have hk : 0 ≤ f k := Real.log_nonneg (le_add_of_nonneg_right
        (le_min (cap4_pos d).le (hx k)))
      exact mul_le_mul_of_nonneg_right (by linarith) hw

theorem boxes_sum : ∃ C : ℝ, 0 < C ∧ ∀ Y d : ℝ, 2 ≤ Y → 0 ≤ d → ∀ k : ℕ,
    (∑ j ∈ Finset.range k, boxes4 Y 0 ((2:ℝ)^(j+1)) d/(2:ℝ)^j) ≤ C*(1+d)*Real.log Y^2 := by
  have ht := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  let P := ∑' m : ℕ, 1/(m:ℝ)^2
  have hp : 0 ≤ P := tsum_nonneg fun _ => by positivity
  refine ⟨65600*(P+1),by positivity,?_⟩
  intro Y d hY hd k
  unfold boxes4
  simp_rw [sum_div]
  rw [sum_comm]
  refine (sum_le_sum (fun m hm => box_dyad hY hd (mem_Ico.mp hm).1 k)).trans ?_
  calc
    _ = (65600*(1+d)*Real.log Y^2) * ∑ m ∈ idx Y, 1/(m:ℝ)^2 := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [div_pow]
      ring
    _ ≤ (65600*(1+d)*Real.log Y^2)*(P+1) := by
      have hs : (∑ m ∈ idx Y, 1/(m:ℝ)^2) ≤ P := ht.sum_le_tsum _ (fun _ _ => by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith)
        (by positivity)
    _ = _ := by ring

end
end Move4
end


section
namespace Move4
open Finset Patch5
variable {c : ℝ} {t : ℕ → ℝ}

lemma bad_interval4 {Y u d : ℝ} {m : ℕ} (hp : 0 < Y) (hu : 0 < u) (hm : 2 ≤ m)
    (h : Real.log Y ∈ Set.Icc
      (2*(m:ℝ)*(Real.log (u/(2*Real.pi))/2-Real.log 16-d)-Real.log 2-3/10)
      (2*(m:ℝ)*(Real.log (u/(2*Real.pi))/2)+(m:ℝ)/2+3/10)) :
    lo Y m ≤ u ∧ u ≤ hi4 Y m d := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [Set.mem_Icc,Real.log_div hu.ne' (by positivity)] at h
  constructor
  · apply (Real.log_le_log_iff (by unfold lo;positivity) hu).mp
    unfold lo
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow hp,
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
    field_simp
    linarith [h.2]
  · apply (Real.log_le_log_iff hu (by unfold hi4 hi; positivity)).mp
    rw [hi4, Real.log_mul (by unfold hi; positivity) (by positivity),Real.log_exp, log_hi5 _ _ hp]
    field_simp
    linarith [h.1]


lemma log_bad4 {Y z d : ℝ} {m : ℕ} (hp : 0 < Y) (hz : 10 ≤ z) (hm : 2 ≤ m)
    (hh : z ≤ hi4 Y m d) : Real.log (z + 2) ≤ 42 + 2*d + Real.log Y/(m:ℝ) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hz' : 0 < z := by linarith
  have h₁ := Real.log_le_log (by positivity : 0 < z+2) (show z + 2 ≤ 2*z by linarith)
  rw [Real.log_mul (by positivity) hz'.ne'] at h₁
  have h₂ := Real.log_le_log hz' hh
  rw [hi4, Real.log_mul (by unfold hi; positivity) (by positivity),Real.log_exp, log_hi5 _ _ hp] at h₂
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h₃ : (Real.log 2+3/10)/(m:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < m)]
    linarith
  linarith [Real.pi_lt_four,Real.log_le_sub_one_of_pos (by positivity : 0 < 2*Real.pi),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]


lemma fee4_point (g : Grid c t) {Y T d : ℝ} (hp : 0 < Y) (hY : 10 ≤ Real.log Y)
    (hd : 0 ≤ d) (hT : T < Y) (j : ℕ) (hj : t j + width c t j ≤ T) :
    free4 Y (t j) (t j + width c t j) d ∨
    Real.log (t j+2)^2 ≤
      10000 * ((1+d)*Real.log Y + (∑ m ∈ idx Y, fee4 Y T (t j) d m)) := by
  by_cases h' : free4 Y (t j) (t j + width c t j) d
  · exact Or.inl h'
  right
  have hz := g.ten j
  unfold free4 at h'
  push Not at h'
  obtain ⟨m,hm,u,hu,he⟩ := h'
  obtain ⟨hl,hh⟩ := bad_interval4 (d:=d) hp
    (by linarith [hu.1] : 0 < u) hm (not_not.mp he)
  have hh' := hu.1.trans hh
  have hs := sum_nonneg (s:=idx Y) (fun m _ => fee4_pos Y T (t j) d m)
  have hz' := Real.log_nonneg (show 1 ≤ t j + 2 by linarith)
  have hu₁ := Real.log_le_log (show 0 < t j+2 by linarith)
    (show t j+2 ≤ 2*Y by linarith [g.wpos j])
  rw [Real.log_mul (by norm_num) hp.ne'] at hu₁
  have hu' : Real.log (t j+2) ≤ 2*Real.log Y := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlarge : Real.log (t j+2)^2 ≤ 168*Real.log Y + 8*d*Real.log Y +
      (Real.log Y/(m:ℝ))^2 := by
    have h0 := mul_le_mul_of_nonneg_left (log_bad4 hp hz hm hh') hz'
    have h1 := mul_le_mul_of_nonneg_left hu' hd
    nlinarith [sq_nonneg (Real.log (t j+2)-Real.log Y/(m:ℝ))]
  have hmul := mul_nonneg hd (show 0 ≤ Real.log Y by linarith)
  by_cases h : m < ⌈Real.sqrt (Real.log Y/6)⌉₊
  · have h₂ : lo Y m/4 ≤ T := by linarith [hu.1,hu.2]
    have h₃ := single_le_sum (f:=fee4 Y T (t j) d)
      (fun i _ => fee4_pos Y T (t j) d i) (show m ∈ idx Y from mem_Ico.mpr ⟨hm,h⟩)
    rw [show fee4 Y T (t j) d m = (Real.log Y/(m:ℝ))^2 by
          exact ite_eq_left ⟨h₂,hh'⟩] at h₃
    linarith
  · have mp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h₁ := (Nat.le_ceil (Real.sqrt (Real.log Y/6))).trans
      (show (⌈Real.sqrt (Real.log Y/6)⌉₊:ℝ) ≤ m by exact_mod_cast le_of_not_gt h)
    have h₂ : Real.log Y ≤ 6*(m:ℝ)^2 := by
      linarith [(sq_le_sq₀ (Real.sqrt_nonneg _) mp.le).mpr h₁,
        Real.sq_sqrt (show 0 ≤ Real.log Y / 6 by linarith)]
    have h₃ : (Real.log Y/(m:ℝ))^2 ≤ 6 * Real.log Y := by
      rw [div_pow,div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Real.log Y by linarith)]
    linarith

lemma total_fee4 (g : Grid c t) {Y a T d : ℝ} (hp : 0 < Y) (ht : 0 < T)
    (J : Finset ℕ) (hj : ∀ j ∈ J, a < t j ∧ t j + width c t j ≤ T) (m : ℕ) :
    (∑ j ∈ J, width c t j * fee4 Y T (t j) d m) ≤
      2 * (if lo Y m/4 ≤ T ∧ a < 2*hi4 Y m d then
        min T (2*hi4 Y m d)*(Real.log Y/(m:ℝ))^2 else 0) := by
  have hx : 0 < hi4 Y m d := by unfold hi4 hi; positivity
  let P := fun j => lo Y m/4 ≤ T ∧ t j ≤ hi4 Y m d
  have h₁ : (∑ j ∈ J, width c t j * fee4 Y T (t j) d m) =
      (∑ j ∈ J.filter P, width c t j) * (Real.log Y/(m:ℝ))^2 := by
    rw [sum_mul,sum_filter]
    apply sum_congr rfl
    intro j _
    simp only [fee4,mul_ite,mul_zero]
  rw [h₁]
  split
  next =>
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply g.total_w (by positivity)
    intro j h
    obtain ⟨hj',_,hhi⟩ := mem_filter.mp h
    exact le_min (by linarith [(hj j hj').2,g.wpos j]) (by linarith [g.wupper j])
  next hn =>
    have hem : J.filter P = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j h
      obtain ⟨hj',hl,hhi⟩ := mem_filter.mp h
      exact hn ⟨hl,by linarith [(hj j hj').1]⟩
    rw [hem,sum_empty,zero_mul,mul_zero]

end Move4
end


section
open MeasureTheory Patch5 TriSD3Local
noncomputable section
namespace Move4
variable {c : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
open Finset

lemma avg_fee4a (g : Grid c t) {Y a T d : ℝ} (hp : 0 < Y) (hY : 10 ≤ Real.log Y)
    (hd : 0 ≤ d) (ht : 0 < T) (J : Finset ℕ)
    (hj : ∀ j ∈ J, a < t j ∧ t j + width c t j ≤ T) :
    (∑ j ∈ J, width c t j * ((1+d)*Real.log Y + (∑ m ∈ idx Y, fee4 Y T (t j) d m)))
      ≤ 2 * ((1+d)*T*Real.log Y + boxes4 Y a T d) := by
  have hw : (∑ j ∈ J, width c t j) ≤ 2*T :=
    g.total_w ht.le J (fun j h => by linarith [(hj j h).2,g.wpos j])
  have h₁ := mul_le_mul_of_nonneg_right hw (mul_nonneg (show 0 ≤ 1+d by linarith)
    (show 0 ≤ Real.log Y by linarith))
  have h₄ : (∑ j ∈ J, width c t j * (∑ m ∈ idx Y, fee4 Y T (t j) d m)) ≤ 2 * boxes4 Y a T d := by
    simp only [mul_sum]
    rw [sum_comm,boxes4,mul_sum]
    exact sum_le_sum (fun m _ => total_fee4 (d:=d) g hp ht J hj m)
  simp only [mul_add,sum_add_distrib,← sum_mul]
  linarith


theorem scalara (hg : Grid c t) (Y a T C d : ℝ) (hd : 0 ≤ d) (hY : 10 ≤ Real.log Y) (hp : 0 < Y)
    (ha : 0 ≤ a) (haT : a < T) (hT : T < Y) (hC : 0 < C) (J : Finset ℕ)
    (hj : ∀ j ∈ J, a < t j ∧ t j + width c t j ≤ T) (G : ℕ → ℝ)
    (hrough : ∀ j ∈ J, G j ≤ C*width c t j*Real.log (t j+2)^2)
    (hgood : ∀ j ∈ J, t j + width c t j < Y → free4 Y (t j) (t j + width c t j) d →
      G j ≤ C*width c t j*Real.log Y) :
    ∑ j ∈ J, G j ≤ 10000000*C*((1+d)*T*Real.log Y + boxes4 Y a T d) := by
  have ht := lt_of_le_of_lt ha haT
  refine le_trans ?_ (le_of_eq
    (show 5000000*C * (2*((1+d)*T*Real.log Y + boxes4 Y a T d)) =
      10000000*C*((1+d)*T*Real.log Y + boxes4 Y a T d) by ring))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_fee4a hg hp hY hd ht J hj) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j h
  have hw := hg.wpos j
  have hs := sum_nonneg (s:=idx Y) (fun m _ => fee4_pos Y T (t j) d m)
  have ht' := mul_nonneg hd (show 0 ≤ Real.log Y by linarith)
  rw [show 5000000*C * (width c t j * ((1+d)*Real.log Y + (∑ m ∈ idx Y, fee4 Y T (t j) d m))) =
      C * width c t j * (5000000 * ((1+d)*Real.log Y + (∑ m ∈ idx Y, fee4 Y T (t j) d m)))
      by ring]
  rcases fee4_point hg hp hY hd hT j (hj j h).2 with hf|hr
  · exact (hgood j h ((hj j h).2.trans_lt hT) hf).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · exact (hrough j h).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))


lemma low_piecesa (hp : Patch c t φ) (k : ℝ → ℝ) (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C)
    {Y a T d : ℝ} {Γ : Finset ℝ} (hY : 10 ≤ Real.log Y) (hy : 0 < Y)
    (hd0 : 0 ≤ d) (ht : T < Y) (hd : Decay (kernel k (Real.log Y)) A) (h : Band wt a T Γ)
    (ha : a < T) (hg : Good4 k c t φ Y C d) :
    (∑ j ∈ sel c t a T, Q (kernel k (Real.log Y)) Γ (fun y => wt y * φ j y)) ≤
    10000000*(5760000*A+C)*((1+d)*T*Real.log Y + boxes4 Y a T d) := by
  have hj (j : ℕ) (e : j ∈ sel c t a T) :
      a < t j ∧ t j + width c t j ≤ T ∧ t 0 + width c t 0 ≤ t j :=
    (Finset.mem_filter.mp e).2
  refine scalara hp.toGrid Y a T _ d hd0 hY hy h.nonneg ha ht (by positivity : 0 < 5760000*A+C)
    (sel c t a T) (fun j e => ⟨(hj j e).1,(hj j e).2.1⟩)
    (fun j => Q (kernel k (Real.log Y)) Γ (fun y => wt y * φ j y)) ?_ ?_
  · intro j e
    obtain ⟨e₁,e₂,e₃⟩ := hj j e
    exact (patch5_block hp hd h e₁ e₂ e₃).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC.le) (hp.toGrid.wpos j).le) (sq_nonneg _))
  · intro j e hlt hfree
    obtain ⟨e₁,e₂,e₃⟩ := hj j e
    obtain ⟨S,hS,he⟩ := (patch5_block hp hd h e₁ e₂ e₃).1
    rw [he]
    have hw := hp.toGrid.wpos j
    exact (hg j hlt hfree S hS).trans ((good_log (hp.toGrid.ten j)
      (by linarith : t j < Y) hY hC hw).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hw.le)
        (by linarith)))



theorem local_bound (hRH : RiemannHypothesis) {c : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (hp : Patch c t φ) {k : ℝ → ℝ} (hk : Window k) (hk' : smooth k)
    (hs : ∀ u : ℝ, u ∉ Set.Icc (-3/10:ℝ) (Real.log 2+3/10) → k u = 0)
    (hm : ∀ u ∈ Set.Icc 0 (Real.log 2), 1 ≤ k u)
    (C L₀ : ℝ) (hC : 0 < C) (Δ : ℝ → ℝ) (hl : ∀ x, 0 ≤ Δ x)
    (hgood : ∀ Y, Real.exp L₀ ≤ Y → Good4 k c t φ Y C (Δ Y)) :
    ∃ D R : ℝ, 0 < D ∧ 2 ≤ R ∧ ∀ Y T : ℝ, R ≤ Y → 1 ≤ T →
    IntegrableOn (fun x => ‖sharp 0 T x‖^2/x) (Set.Icc Y (2*Y)) ∧
    (∫ x in Set.Icc Y (2*Y), ‖sharp 0 T x‖^2/x) ≤ D*((1+Δ Y)*T*Real.log Y+boxes4 Y 0 T (Δ Y)) := by
  obtain ⟨A,hA,hK⟩ := decay hk hk'
  obtain ⟨D,hD,hband⟩ := spectrum hRH
  obtain ⟨R,hR,hhigh⟩ := high hRH hk hs A D hA hD
  obtain ⟨E,hE,he⟩ := glue hp
  let r := 2 + (t 0 + width c t 0)^2
  have hr : 1 ≤ r := by unfold r; nlinarith [sq_nonneg (t 0 + width c t 0)]
  obtain ⟨P,hP,hsmall⟩ := modest A r hA hr
  let B := P+R+10000000*(5760000*A+C)+E*A*D*100
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, max 4 (Real.exp (max L₀ 10)), hB, (by norm_num : (2:ℝ) ≤ 4).trans (le_max_left _ _), ?_⟩
  intro Y T hY' ht
  have h4 : 4 ≤ Y := (le_max_left _ _).trans hY'
  have hY : 2 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := by linarith
  have hmY : Real.exp (max L₀ 10) ≤ Y := (le_max_right _ _).trans hY'
  have hML : max L₀ 10 ≤ Real.log Y := (Real.le_log_iff_exp_le hY0).2 hmY
  have hL : 10 ≤ Real.log Y := (le_max_right _ _).trans hML
  have hc : Real.exp L₀ ≤ Y := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hmY
  obtain ⟨Γ,hΓ,hq⟩ := hband 0 T le_rfl hT0
  have hd := hK (Real.log Y)
  obtain ⟨hi,hE'⟩ := globalize hΓ hY0 hk hm
  refine ⟨hi,hE'.trans ?_⟩
  have hnn : 0 ≤ T*Real.log Y := mul_nonneg hT0.le (Real.log_nonneg (by linarith))
  have hbr : T*Real.log Y ≤ (1+Δ Y)*T*Real.log Y+boxes4 Y 0 T (Δ Y) := by
    linarith [mul_nonneg (hl Y) hnn,boxes_pos Y T (Δ Y) hY hT0.le]
  have hbase : P+R ≤ B := by
    unfold B
    have hh : 0 ≤ E*A*D*100 := by positivity
    linarith
  by_cases hrt : T ≤ r
  · apply (hsmall _ _ _ _ _ hY ht hrt hd hΓ).trans
    rw [mul_assoc]
    exact mul_le_mul (by linarith) hbr hnn hB.le
  have hT : 2 ≤ T := by unfold r at hrt;nlinarith [sq_nonneg (t 0+width c t 0)]
  have hh : (t 0+width c t 0)^2 ≤ T := by unfold r at hrt; linarith
  rcases lt_or_ge T Y with hty|hyt
  · have hmul : (10000000*(5760000*A+C)+E*A*D*100) ≤ B := by
      unfold B
      linarith
    refine (he _ _ hd wt 0 T Γ hΓ hh).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right hmul (hnn.trans hbr)))
    rw [add_mul]
    apply add_le_add (low_piecesa hp k A C hA hC hL hY0 (hl Y) hty hd hΓ hT0 (hgood Y hc))
    calc
      E*A*total wt 0 T Γ ≤ E*A*(D*(100*T)) :=
        mul_le_mul_of_nonneg_left ((hq hT).trans
          (mul_le_mul_of_nonneg_left (logedge hT) hD.le)) (by positivity)
      _ = E*A*D*100*T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right hT0.le
        (by linarith : 1 ≤ Real.log Y)).trans hbr) (by positivity)
  · apply (hhigh _ _ _ _ h4 hyt hd hΓ (hq hT)).trans
    rw [mul_assoc]
    exact mul_le_mul (by linarith) hbr hnn hB.le

end Move4
end
end


section
namespace Move4
open Finset
noncomputable section

def limited (Y l T : ℝ) := boxes4 Y 0 T (l-1)/l

def GoodBoxes (lam : ℝ → ℝ) : Prop :=
    (∀ Y : ℝ, 2 ≤ Y → Monotone (limited Y (lam Y))) ∧
    (∀ Y T : ℝ, 2 ≤ Y → 0 ≤ T → 0 ≤ limited Y (lam Y) T) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ k : ℕ,
      (∑ j ∈ Finset.range k, limited Y (lam Y) ((2:ℝ)^(j+1))/(2:ℝ)^j)
       ≤ C*Real.log Y^2
end
end Move4
end


section
namespace Move4

lemma boxes_ok (lam : ℝ → ℝ) (hl : ∀ x, 1 ≤ lam x) : GoodBoxes lam := by
  have hp (Y : ℝ) : 0 < lam Y := lt_of_lt_of_le zero_lt_one (hl _)
  refine ⟨?_,?_,?_⟩
  · intro Y hY a b hab
    exact div_le_div_of_nonneg_right (boxes_mono Y _ hY hab) (hp _).le
  · intro Y T hY hT
    exact div_nonneg (boxes_pos Y T _ hY hT) (hp _).le
  obtain ⟨C,hC,hc⟩ := boxes_sum
  refine ⟨C,hC,?_⟩
  intro Y hY k
  have h := hc Y (lam Y-1) hY (sub_nonneg.mpr (hl _)) k
  have h1 (j : ℕ) : limited Y (lam Y) ((2:ℝ)^(j+1))/(2:ℝ)^j =
      (boxes4 Y 0 ((2:ℝ)^(j+1)) (lam Y-1)/(2:ℝ)^j)/lam Y := by
    unfold limited
    ring
  simp_rw [h1]
  rw [← Finset.sum_div, div_le_iff₀ (hp _)]
  exact h.trans_eq (by ring)

end Move4
end


section
namespace Move4
open MeasureTheory

theorem shell (X R C D : ℝ) (f : ℝ → ℝ)
    (hx : 2 ≤ X) (hr : 2 ≤ R) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hsmall : ∀ x ∈ Set.Icc 0 (2*R), f x ≤ D*X^2)
    (hblock : ∀ Y : ℝ, R ≤ Y → Y ≤ 3*X →
      (∫ x in Set.Icc Y (2*Y), f x) ≤ C*Y^2) :
    (∫ x in Set.Icc 0 (3*X), f x) ≤ (2*R*D + 9*C)*X^2 := by
  have : 0 ≤ f 0 := hf0 0
  have hfirst (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 2*R) :
      (∫ x in (0:ℝ)..t, f x) ≤ 2*R*D*X^2 + C*t^2 := by
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    calc
      _ ≤ ∫ _ in Set.Icc (0:ℝ) t, D*X^2 := by
        refine setIntegral_mono_on hf.integrableOn_Icc continuous_const.integrableOn_Icc
          measurableSet_Icc ?_
        intro x hxt
        exact hsmall x ⟨hxt.1,hxt.2.trans h⟩
      _ = t*(D*X^2) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht, sub_zero]
      _ ≤ 2*R*(D*X^2) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hc (sq_nonneg t)]
  have hall (n : ℕ) : ∀ t : ℝ, 0 ≤ t → t ≤ 3*X → t ≤ 2^n*(2*R) →
      (∫ x in (0:ℝ)..t, f x) ≤ 2*R*D*X^2 + C*t^2 := by
    induction n with
    | zero =>
      intro t ht _ h
      exact hfirst t ht (by simpa using h)
    | succ n ih =>
      intro t ht ht' h
      by_cases hr' : t ≤ 2*R
      · exact hfirst t ht hr'
      have hu : 0 ≤ t/2 := by linarith
      have hu' : t/2 ≤ 3*X := by linarith
      have hu'' : t/2 ≤ 2^n*(2*R) := by rw [pow_succ] at h; linarith
      have hlo := ih (t/2) hu hu' hu''
      have hhi := hblock (t/2) (by linarith) hu'
      rw [show 2*(t/2)=t by ring] at hhi
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 (t/2)) (hf.intervalIntegrable (t/2) t),
        intervalIntegral.integral_of_le (show t/2 ≤ t by linarith), ← integral_Icc_eq_integral_Ioc]
      nlinarith [mul_nonneg hc (sq_nonneg t)]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3*X) (by norm_num : (1:ℝ) < 2)
  have ht : 0 ≤ 3*X := by linarith
  have h := hall n (3*X) ht le_rfl
    (hn.le.trans (le_mul_of_one_le_right (by positivity) (by linarith)))
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc] at h
  exact h.trans_eq (by ring)

end Move4
end


section
open private ZUpper.prefixZeros from Conjectures.TriangleLogSaving.D02dV2
namespace Move4
open ZUpper Finset TriSD3Local

private lemma mass_up {X T a : ℝ} (hx : 2 ≤ X) (ha : 1 ≤ a) (ha' : a ≤ 2*X^2)
    (ht : a ≤ T) (ht' : T ≤ 2*a) :
    (∑ y ∈ upperList T, wt y) ≤ 19500*Real.log X*a := by
  let n := ⌊T⌋₊
  have h : full (Set.Ioc 0 T) (upperList T) := Classical.choose_spec (full_exists T)
  have hn : ∀ z ∈ upperList T, z < (n:ℝ)+1 :=
    fun z hz => lt_of_le_of_lt ((h z).mp hz).1.2 (Nat.lt_floor_add_one T)
  have hz : zeros (upperList T) := fun z hz => ⟨((h z).mp hz).1.1, zero_of_mult ((h z).mp hz).2⟩
  have hle : (n:ℝ) ≤ T := Nat.floor_le (by linarith)
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < X := by linarith
  have h1 : (n:ℝ) + 1 ≤ 3*a := by linarith
  have h2 : Real.log ((n:ℝ)+2) ≤ 5 * Real.log X := by
    have h3 : (n:ℝ)+2 ≤ X^5 := by
      have h4 : 8*X^2 ≤ X^5 := by
        have : (2:ℝ)^3*X^2 ≤ X^3*X^2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 3) (by positivity)
        linarith
      nlinarith
    have hh := Real.log_le_log (by positivity : 0 < (n:ℝ)+2) h3
    rw [Real.log_pow, Nat.cast_ofNat] at hh
    exact hh
  have hlog : 0 ≤ Real.log ((n:ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  calc
    _ ≤ ((n:ℝ)+1) * (1300 * Real.log ((n:ℝ)+2)) := ZUpper.prefixZeros hz n hn
    _ ≤ 3*a * (1300 * (5*Real.log X)) := by gcongr
    _ = _ := by ring

private lemma p_up {X R T a x : ℝ} (hx : 2 ≤ X) (ha : 1 ≤ a) (ha' : a ≤ 2*X^2)
    (ht : a ≤ T) (ht' : T ≤ 2*a) (hu : x ∈ Set.Icc 0 (2*R)) :
    ‖P (upperList T) x‖^2 / a ≤ (2 * 19500^2 * R * Real.log X^2) * a := by
  have ha0 : 0 < a := by linarith
  have hn (y : ℝ) : ‖wave y x‖ = wt y * Real.sqrt x := by
    rw [wave, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_nonneg hu.1
      (by rw [ZUpper.rho_re]; norm_num), ZUpper.rho_re, Real.sqrt_eq_rpow]
    rfl
  have hP : ‖P (upperList T) x‖ ≤ 19500*Real.log X*a * Real.sqrt x := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [hn]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (mass_up hx ha ha' ht ht') (Real.sqrt_nonneg _)
  rw [div_le_iff₀ ha0]
  calc
    _ ≤ (19500*Real.log X*a * Real.sqrt x)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hP _
    _ = (19500*Real.log X*a)^2 * x := by rw [mul_pow, Real.sq_sqrt hu.1]
    _ ≤ (19500*Real.log X*a)^2 * (2*R) := mul_le_mul_of_nonneg_left hu.2 (sq_nonneg _)
    _ = _ := by ring

theorem point_small (_hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X R : ℝ) (t : ℕ → ℝ), 2 ≤ X → 2 ≤ R →
    (∀ j ∈ levels X, (2:ℝ)^j ≤ t j ∧ t j ≤ (2:ℝ)^(j+1)) →
    ∀ x ∈ Set.Icc 0 (2*R),
      (∑ j ∈ levels X, ‖P (upperList (t j)) x‖^2/(2:ℝ)^j) ≤ C*R*Real.log X^2*X^2 := by
  refine ⟨8*19500^2, by norm_num, ?_⟩
  intro X R t hx hr ht x hu
  let L := ⌊Real.logb 2 (2*X^2)⌋₊
  have hx0 : 0 < X := by linarith
  have hr0 : 0 < R := by linarith
  have hL : (2:ℝ)^L ≤ 2*X^2 := by
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith))
  have hsum : ∑ j ∈ levels X, (2:ℝ)^j ≤ 4*X^2 := by
    change ∑ j ∈ range (L+1), (2:ℝ)^j ≤ _
    rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
    linarith
  calc
    _ ≤ ∑ j ∈ levels X, (2 * 19500^2 * R * Real.log X^2) * (2:ℝ)^j := by
      apply sum_le_sum
      intro j hj
      have hle : j ≤ L := Nat.le_of_lt_succ (mem_range.mp hj)
      obtain ⟨ht1,ht2⟩ := ht j hj
      rw [pow_succ, mul_comm] at ht2
      exact p_up hx (one_le_pow₀ (by norm_num))
        ((pow_le_pow_right₀ (by norm_num) hle).trans hL) ht1 ht2 hu
    _ ≤ (2 * 19500^2 * R * Real.log X^2) * (4*X^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end Move4
end


section
namespace Move4
open MeasureTheory Set ZUpper
noncomputable section

def Proposal (lam : ℝ → ℝ) (D R : ℝ) :=
    ∀ Y T : ℝ, R ≤ Y → 1 ≤ T →
      IntegrableOn (fun x => ‖Patch5.sharp 0 T x‖^2/x) (Icc Y (2*Y)) ∧
      (∫ x in Icc Y (2*Y), ‖Patch5.sharp 0 T x‖^2/x) ≤
        D*lam Y*(T*Real.log Y+limited Y (lam Y) T)

lemma P_eq {x : ℝ} (hx : 0 < x) (T : ℝ) :
    P (upperList T) x = (Real.sqrt x:ℂ) * Patch5.sharp 0 T x := by
  have hband : Patch5.Band TriSD3Local.wt 0 T (upperList T) := by
    refine ⟨le_rfl,fun y => ?_⟩
    rw [upperList,(Classical.choose_spec (full_exists T)) y]
    exact and_congr Iff.rfl Nat.cast_pos.symm
  rw [Patch5.sharp_eq hband 0, P, Patch5.wave, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have h0 : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have e1 : (↑(Real.sqrt x) : ℂ) = (x:ℂ)^(1/2:ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]
    push_cast
    rfl
  rw [wave, rho, Complex.cpow_add _ _ h0, Complex.cpow_def_of_ne_zero h0 ((y:ℂ)*Complex.I),
    ←Complex.ofReal_log hx.le, e1, sub_zero, zero_add, TriSD3Local.wt,Complex.ofReal_natCast]
  have he : (↑(Real.log x):ℂ) * ((y:ℂ)*Complex.I) = Complex.I * ((Real.log x*y:ℝ):ℂ) := by
    push_cast
    ring
  rw [he]
  change (mult y:ℂ) * _ = _ * ((mult y:ℂ) * _)
  ring

lemma P_transfer {lam : ℝ → ℝ} {D R Y T : ℝ} (hr : 2 ≤ R) (hq : Proposal lam D R)
    (hy : R ≤ Y) (ht : 1 ≤ T) :
    (∫ x in Icc Y (2*Y), ‖P (upperList T) x‖^2) ≤
      (2*Y)^2 * (D*lam Y*(T*Real.log Y+limited Y (lam Y) T)) := by
  obtain ⟨hi,hb⟩ := hq Y T hy ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rw [←integral_const_mul]
  apply setIntegral_mono_on ((P_cont _).norm.pow 2).integrableOn_Icc
    (hi.const_mul _) measurableSet_Icc
  intro x hx
  have hx0 : 0 < x := by linarith [hx.1]
  change ‖P (upperList T) x‖ ^ 2 ≤ _
  rw [P_eq hx0, norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg x),mul_pow, Real.sq_sqrt hx0.le]
  rw [←mul_div_assoc, le_div_iff₀ hx0]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le hx.2 2)
    (sq_nonneg ‖Patch5.sharp 0 T x‖)
  simpa only [sq, mul_assoc,mul_comm,mul_left_comm] using hh

lemma count_levels {X : ℝ} (hx : 2 ≤ X) : ((levels X).card:ℝ) ≤ 8*Real.log X := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx
  have ht := Real.log_two_gt_d9
  rw [levels,Finset.card_range,Nat.cast_add,Nat.cast_one]
  have h := Nat.floor_le (Real.logb_nonneg (by norm_num : (1:ℝ)<2)
    (show 1 ≤ 2*X^2 by nlinarith))
  refine le_trans (add_le_add h le_rfl) ?_
  rw [Real.logb, Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  apply (le_sub_iff_add_le).mp
  rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
  push_cast
  nlinarith

def curve (X : ℝ) (t : ℕ → ℝ) (x : ℝ) :=
    ∑ j ∈ levels X, ‖P (upperList (t j)) x‖^2/(2:ℝ)^j

lemma curve_cont (X : ℝ) (t : ℕ → ℝ) : Continuous (curve X t) :=
  continuous_finsetSum _ (fun _ _ => ((P_cont _).norm.pow 2).div_const _)

lemma curve_nn (X : ℝ) (t : ℕ → ℝ) (x : ℝ) : 0 ≤ curve X t x :=
  Finset.sum_nonneg (fun _ _ => by positivity)

lemma int_curve (X : ℝ) (t : ℕ → ℝ) (a b : ℝ) :
    (∫ x in Icc a b, curve X t x) =
    ∑ j ∈ levels X, (∫ x in Icc a b, ‖P (upperList (t j)) x‖^2)/(2:ℝ)^j := by
  unfold curve
  rw [integral_finsetSum (μ:=volume.restrict (Icc a b)) (f:=fun j x => ‖P (upperList (t j)) x‖^2/(2:ℝ)^j) (levels X) (fun j _ =>
    (show Continuous (fun x => ‖P (upperList (t j)) x‖^2/(2:ℝ)^j) from
      ((P_cont (upperList (t j))).norm.pow 2).div_const ((2:ℝ)^j)).integrableOn_Icc)]
  simp_rw [integral_div]

end
end Move4
end


section
open MeasureTheory Set ZUpper
namespace Move4
noncomputable section

def picks (X : ℝ) (t : ℕ → ℝ) :=
  ∀ j ∈ levels X, (2:ℝ)^j ≤ t j ∧ t j ≤ (2:ℝ)^(j+1)

def boxControl (lam : ℝ → ℝ) (E : ℝ) := ∀ Y : ℝ, 2 ≤ Y → ∀ k : ℕ,
    (∑ j ∈ Finset.range k, limited Y (lam Y) ((2:ℝ)^(j+1))/(2:ℝ)^j) ≤ E*Real.log Y^2

lemma cost_eq {lam : ℝ → ℝ} {X Y E : ℝ} (hx : 2 ≤ X) (hy : 2 ≤ Y) (hyx : Y ≤ 3*X)
    (he : 0 < E) (hb : boxControl lam E) :
    (∑ j ∈ levels X, (2*Real.log Y + limited Y (lam Y) ((2:ℝ)^(j+1))/(2:ℝ)^j)) ≤
      (80 + 25*E)*Real.log X^2 := by
  have hx0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hy0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hyy := ZLayer.log_bound hx (show 1 ≤ Y by linarith) (show Y ≤ 10*X by linarith)
  have he1 : Real.log Y ≤ 5*Real.log X := by nlinarith
  have h1 := mul_le_mul (count_levels hx)
    (show 2*Real.log Y ≤ 10*Real.log X by linarith) (by positivity) (by positivity)
  have h2 := hb Y hy (⌊Real.logb 2 (2*X^2)⌋₊+1)
  rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul]
  refine (add_le_add h1 h2).trans ?_
  linarith [mul_le_mul_of_nonneg_left hyy he.le]

lemma big_bound {lam : ℝ → ℝ} {D R X E : ℝ} {t : ℕ → ℝ}
    (hl : ∀ x, 1 ≤ lam x) (hbox : GoodBoxes lam) (hm : Monotone lam) (hd : 0 < D) (hr : 2 ≤ R)
    (hq : Proposal lam D R) (hx : 2 ≤ X) (ht : picks X t)
    (he : 0 < E) (hb : boxControl lam E) (Y : ℝ) (hy : R ≤ Y) (hyx : Y ≤ 3*X) :
    (∫ x in Icc Y (2*Y), curve X t x) ≤
      (4*D*(80+25*E)*lam (3*X)*Real.log X^2)*Y^2 := by
  have hy2 := hr.trans hy
  have hly : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hlam : 0 < lam (3*X) := lt_of_lt_of_le zero_lt_one (hl _)
  rw [int_curve]
  let v (j : ℕ) := 2*Real.log Y + limited Y (lam Y) ((2:ℝ)^(j+1))/(2:ℝ)^j
  calc
    _ ≤ ∑ j ∈ levels X, (2*Y)^2*(D*lam (3*X))*v j := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have h0 : 1 ≤ t j := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans (ht _ hj).1
      have h1 := P_transfer hr hq hy h0
      have h2 := hbox.2.1 Y (t j) hy2 (by linarith)
      have h3 : t j*Real.log Y+limited Y (lam Y) (t j) ≤
          (2:ℝ)^(j+1)*Real.log Y+limited Y (lam Y) ((2:ℝ)^(j+1)) := by
        exact add_le_add (mul_le_mul_of_nonneg_right (ht j hj).2 hly)
          (hbox.1 Y hy2 (ht j hj).2)
      have h4 := mul_le_mul (mul_le_mul_of_nonneg_left (hm hyx) hd.le) h3
        (add_nonneg (mul_nonneg (by linarith) hly) h2) (by positivity)
      refine (div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h4
        (sq_nonneg _))) (by positivity : 0 ≤ (2:ℝ)^j)).trans_eq ?_
      unfold v
      rw [pow_succ]
      field_simp
      ring
    _ = (2*Y)^2*(D*lam (3*X))*(∑ j ∈ levels X, v j) := by rw [← Finset.mul_sum]
    _ ≤ (2*Y)^2*(D*lam (3*X))*((80 + 25*E)*Real.log X^2) :=
      mul_le_mul_of_nonneg_left (cost_eq hx hy2 hyx he hb) (by positivity)
    _ = _ := by ring

end
end Move4
end


section
open MeasureTheory Set ZUpper
namespace Move4
noncomputable section

lemma ticks_pick (X : ℝ) (t : ℕ → ℝ) :
    (∑ j ∈ levels X, Prox.F X (t j)/(2:ℝ)^j) =
      (∫ x in Icc 0 (3*X), curve X t x) / (81*X^2) := by
  rw [int_curve, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Prox.f_formula X _ (upperList (t j)) (Classical.choose_spec (full_exists _))]
  ring

theorem A_total (hRH : RiemannHypothesis) {lam : ℝ → ℝ} (hl : ∀ x, 1 ≤ lam x)
    (hbox : GoodBoxes lam) (hm : Monotone lam) {D R : ℝ} (hd : 0 < D) (hr : 2 ≤ R) (hq : Proposal lam D R) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → Prox.A X ≤ C*lam (3*X)*Real.log X^2 := by
  obtain ⟨E,he,hb⟩ := hbox.2.2
  obtain ⟨A,ha,ha'⟩ := point_small hRH
  have hr0 : 0 < R := by linarith
  let b := 4*D*(80+25*E)
  have hb0 : 0 < b := by unfold b; positivity
  refine ⟨2*(2*R*(A*R)+9*b)/81, by positivity, ?_⟩
  intro X hx
  have hx0 : 0 < X := by linarith
  obtain ⟨t,ht,hle⟩ := Prox.A_pick hx
  let m := lam (3*X)*Real.log X^2
  have hl0 : 0 < lam (3*X) := lt_of_lt_of_le zero_lt_one (hl _)
  have hm0 : 0 ≤ m := by unfold m; positivity
  have hs : ∀ x ∈ Icc 0 (2*R), curve X t x ≤ A*R*m*X^2 := by
    intro x hx'
    apply (ha' X R t hx hr ht x hx').trans
    unfold m
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg _) (hl _)) (by positivity)) (sq_nonneg _)
  have hg : ∀ Y : ℝ, R ≤ Y → Y ≤ 3*X →
      (∫ x in Icc Y (2*Y), curve X t x) ≤ b*m*Y^2 := by
    intro Y hy hyx
    unfold m
    rw [←mul_assoc b]
    exact big_bound hl hbox hm hd hr hq hx ht he hb Y hy hyx
  have hh := shell X R (b*m) (A*R*m) _ hx hr (by positivity) (by positivity)
    (curve_cont X t) (curve_nn X t) hs hg
  rw [ticks_pick] at hle
  apply hle.trans
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 81*X^2)) (by norm_num : (0:ℝ)≤2)).trans_eq ?_
  unfold m
  field_simp

end
end Move4
end


section
namespace Move4
open Patch5 TriSD3Local MeasureTheory

def claim (lam : ℝ → ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
  |∑ a ∈ Finset.Icc 1 (N-1), ∑ b ∈ Finset.Icc 1 (N-a),
    (ArithmeticFunction.vonMangoldt a-1)*(ArithmeticFunction.vonMangoldt b-1)| ≤
      C * lam (N:ℝ) * (N:ℝ) * Real.log N ^ 2

def bridge : Prop := RiemannHypothesis → ∀ {c : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℝ → ℝ},
  Patch c t φ → ∀ {k : ℝ → ℝ}, Window k → smooth k →
  (∀ u ∉ Set.Icc (-3/10:ℝ) (Real.log 2+3/10), k u = 0) →
  (∀ u ∈ Set.Icc 0 (Real.log 2), 1 ≤ k u) → ∀ C L₀ : ℝ, 0 < C →
  ∀ Δ : ℝ → ℝ, (∀ x, 0 ≤ Δ x) → Monotone Δ →
  (∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x → 1+Δ (4*x) ≤ B*(1+Δ x)) →
  (∀ Y, Real.exp L₀ ≤ Y → Good4 k c t φ Y C (Δ Y)) → claim (fun x => 1+Δ x)
end Move4
end


section
namespace Move4
open ZUpper ZLayer

theorem rows_sum (N : ℕ) : (∑ r ∈ rows N, grid N r) ≤ 2*(N:ℝ) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun r _ _ => ?_)).trans ?_
  · unfold grid
    positivity
  unfold grid
  simp_rw [div_eq_mul_inv, ←inv_pow]
  rw [← Finset.mul_sum,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [geom_sum_eq (by norm_num : (2:ℝ)⁻¹ ≠ 1), div_le_iff_of_neg
    (by norm_num : (2:ℝ)⁻¹ - 1 < 0)]
  linarith [show 0 ≤ ((2:ℝ)⁻¹)^N by positivity]

theorem bagBound (lam : ℝ → ℝ) (hl : ∀ x, 1 ≤ lam x) (hm : Monotone lam)
    {C E : ℝ} (hc : 0 < C) (he : 0 < E)
    (hA : ∀ X : ℝ, 2 ≤ X → Prox.A X ≤ C*lam (3*X)*Real.log X^2)
    (hs : ∀ x : ℝ, 2 ≤ x → lam (6*x) ≤ E*lam x)
    (N : ℕ) (hn : 2 ≤ N) :
    Prox.bag N ≤ 100*C*E*lam N*N*Real.log N^2 := by
  have hn' : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have hl' : 0 < lam N := lt_of_lt_of_le zero_lt_one (hl _)
  have hu (x : ℝ) (hx : 2 ≤ x) (hxn : x ≤ 2*N) :
      Prox.A x ≤ C*(E*lam N)*(25*Real.log (N:ℝ)^2) := by
    apply (hA x hx).trans
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hc.le)
      (log_bound hn' (by linarith) (by linarith)) (sq_nonneg _) (by positivity)
    exact (hm (show 3*x ≤ 6*N by linarith)).trans (hs _ hn')
  let B := C*(E*lam N)*(25*Real.log (N:ℝ)^2)
  calc
    Prox.bag N ≤ ∑ r ∈ rows N, grid N r*(B+B) := by
      refine Finset.sum_le_sum ?_
      intro r hr
      have hx : 2 ≤ grid N r := (Finset.mem_filter.mp hr).2
      have hnx := grid_le N r
      exact mul_le_mul_of_nonneg_left (add_le_add (hu _ hx (by linarith))
        (hu _ (by linarith) (by linarith))) (by linarith)
    _ ≤ 2*(N:ℝ)*(B+B) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (rows_sum N) (by unfold B; positivity)
    _ = _ := by unfold B; ring

theorem tri_eq (N : ℕ) (_hn : 2 ≤ N) :
    (∑ a ∈ Finset.Icc 1 (N-1), ∑ b ∈ Finset.Icc 1 (N-a),
      (ArithmeticFunction.vonMangoldt a-1)*(ArithmeticFunction.vonMangoldt b-1)) =
      tri N := by
  rw [tri]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le N 1)) ?_
  intro i hi hn'
  have h : i = N := by
    simp only [Finset.mem_Icc] at hi hn'
    omega
  simp [h]

theorem conclude (hRH : RiemannHypothesis) (lam : ℝ → ℝ) (hl : ∀ x, 1 ≤ lam x)
    (hm : Monotone lam)
    (hs : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x → lam (4*x) ≤ B*lam x)
    (ha : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → Prox.A X ≤ C*lam (3*X)*Real.log X^2) :
    claim lam := by
  obtain ⟨C,hC,hA⟩ := ha
  obtain ⟨E,hE,hg⟩ := hs
  have he (x : ℝ) (hx : 2 ≤ x) : lam (6*x) ≤ (E*E) * lam x := by
    rw [mul_assoc]
    exact (hm (show 6*x ≤ 4*(4*x) by linarith)).trans
      ((hg _ (by linarith)).trans (mul_le_mul_of_nonneg_left (hg x hx) hE.le))
  obtain ⟨F,hF,hf⟩ := edge (jlarge hRH)
  obtain ⟨W,hW,hw⟩ := Prox.integrated hRH hF hf
  refine ⟨W*(1+100*C*(E*E)),by positivity,?_⟩
  intro N hn
  rw [tri_eq N hn]
  apply (hw N hn).trans
  have h1 := le_mul_of_one_le_left
    (show 0 ≤ (N:ℝ)*Real.log (N:ℝ)^2 by positivity) (hl (N:ℝ))
  have h2 := bagBound lam hl hm hC (mul_pos hE hE) hA he N hn
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hW.le).trans_eq ?_
  ring

end Move4
end


section
namespace Move4
open Patch5 TriSD3Local MeasureTheory

lemma win_eq (k : ℝ → ℝ) (hk : Window k) (L u v : ℝ) (f : ℝ → ℝ) (Γ : Finset ℝ)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ y ∈ Set.Icc u v ∧ 0 < wt y) :
    (∫ τ : ℝ, k τ * ‖∑ᶠ γ : ℝ,
        if u ≤ γ ∧ γ ≤ v then
          (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℂ) *
            (f γ : ℂ) *
            Complex.exp (Complex.I * (((L + τ) * γ : ℝ) : ℂ))
        else 0‖ ^ 2) =
      Q (Patch5.kernel k L) Γ (fun y => wt y*f y) := by
  rw [← quad_eq hk]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  dsimp only [wave]
  congr 3
  rw [finsum_eq_sum_of_support_subset _ (s:=Γ)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    have hi : u ≤ y ∧ y ≤ v := ((hΓ y).mp hy).1
    simp only [hi,true_and,↓reduceIte,wt,rho,Complex.ofReal_mul,Complex.ofReal_natCast]
  intro y hy
  refine (hΓ y).mpr ?_
  by_cases hi : u ≤ y ∧ y ≤ v
  · refine ⟨hi,?_⟩
    change 0 < (analyticOrderNatAt riemannZeta (rho y):ℝ)
    rw [Nat.cast_pos]
    apply Nat.pos_of_ne_zero
    intro he
    apply hy
    unfold rho at he
    simp only [he,Nat.cast_zero,zero_mul,ite_self]
  · exact (hy (by simp [hi])).elim

theorem front (h : bridge) : open MeasureTheory in
open scoped Classical in
let FZZ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
  let FSS : ℕ → ℝ := fun N =>
    ∑ a ∈ Finset.Icc 1 (N - 1), ∑ b ∈ Finset.Icc 1 (N - a), FZZ a * FZZ b
  let FW : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun c t j => c * Real.sqrt (t j)
  let FN : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun c t j =>
    FW c t j * Real.log (t j / (2 * Real.pi)) / (2 * Real.pi)
  let FKer : (ℝ → ℝ) → Prop := fun k =>
    (∀ n : ℕ, ContDiff ℝ n k) ∧ (∀ x, 0 ≤ k x) ∧
    (∀ x, (x < -(0.3 : ℝ) ∨ x > Real.log 2 + (0.3 : ℝ)) → k x = 0) ∧
    (∀ x, 0 ≤ x → x ≤ Real.log 2 → 1 ≤ k x)
  let FWin : ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → Prop := fun c t φ =>
    1 ≤ c ∧ c ≤ 4 ∧ 10 ≤ t 0 ∧
    (∀ j, t (j+1) = t j + FW c t j / 2) ∧
    (∀ j, ∀ n : ℕ, ContDiff ℝ n (φ j)) ∧
    (∀ j x, 0 ≤ φ j x) ∧
    (∀ j x, (x < t j ∨ t j + FW c t j < x) → φ j x = 0) ∧
    (∀ j x, |deriv (φ j) x| ≤ 8 / FW c t j) ∧
    (∀ x, t 0 + FW c t 0 ≤ x → ∑' j, (φ j x) ^ 2 = 1)
  let FEnergy : (ℝ → ℝ) → ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → ℝ → ℕ → ℝ :=
    fun k c t φ x j =>
      ∫ τ : ℝ, k τ * ‖∑ᶠ γ : ℝ,
        if t j ≤ γ ∧ γ ≤ t j + FW c t j then
          (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℂ) *
            (φ j γ : ℂ) *
            Complex.exp (Complex.I * (((Real.log x + τ) * γ : ℝ) : ℂ))
        else 0‖ ^ 2
  let FBD : (ℝ → ℝ) → ℝ → ℝ → ℕ → Prop := fun Δ x u m =>
    let th : ℝ := (1 / 2 : ℝ) * Real.log (u / (2 * Real.pi))
    2 * (m : ℝ) * (th - Real.log 16 - Δ x) - Real.log 2 - (0.3 : ℝ) ≤ Real.log x ∧
      Real.log x ≤ 2 * (m : ℝ) * th + (m : ℝ) / 2 + (0.3 : ℝ)
  let FConD : ℝ → (ℕ → ℝ) → (ℝ → ℝ) → ℝ → ℕ → Prop := fun c t Δ x j =>
    ∃ m : ℕ, 2 ≤ m ∧ ∃ u : ℝ, t j ≤ u ∧ u ≤ t j + FW c t j ∧ FBD Δ x u m
  let FNABD : (ℝ → ℝ) → ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → (ℝ → ℝ) → Prop :=
    fun k c t φ Δ =>
      ∃ C1 L0 : ℝ, 0 < C1 ∧ ∀ (x : ℝ) (j : ℕ),
        Real.exp L0 ≤ x → t j + FW c t j < x → ¬ FConD c t Δ x j →
          FEnergy k c t φ x j ≤ C1 * FN c t j

  let FSlowD := fun Δ : ℝ → ℝ => ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x → 1+Δ (4*x) ≤ B*(1+Δ x)
  ∀ (k : ℝ → ℝ), FKer k → ∀ (c : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ), FWin c t φ →
  RiemannHypothesis →
  ∀ (Δ : ℝ → ℝ), (∀ x, 0 ≤ Δ x) → Monotone Δ → FSlowD Δ →
    FNABD k c t φ Δ →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N →
      |FSS N| ≤ C * (1 + Δ (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  intro _ _ FW FN _ _ FEnergy FB FCon _ _ k hk c t φ hφ hRH lam hl hm slow hn
  obtain ⟨hs,hp,hk0,hk1⟩ := hk
  obtain ⟨hc1,hc4,ht,hstep,hreg,hnn,hzero,hder,hpart⟩ := hφ
  obtain ⟨C,L,hC,hgood⟩ := hn
  have hw : Patch c t φ := by
    refine ⟨⟨hc1,hc4,ht,hstep⟩,fun j => ⟨hreg j,fun x =>
      ⟨hnn j x,fun hx => hzero j x ?_,hder j x⟩⟩,?_⟩
    · exact not_and_or.mp hx |>.imp (fun h => lt_of_not_ge h) (fun h => lt_of_not_ge h)
    intro x hx
    have hh := hpart x hx
    have hsum : Summable (fun j => φ j x ^ 2) := by
      by_contra hno
      exact zero_ne_one ((tsum_eq_zero_of_not_summable hno).symm.trans hh)
    exact hh ▸ hsum.hasSum
  have hs0 (u : ℝ) (hu : u ∉ Set.Icc (-3/10:ℝ) (Real.log 2+3/10)) : k u = 0 := by
    apply hk0
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    rcases hu with hl|hr
    · left; linarith
    · right; linarith
  have hwin : Window k := by
    refine ⟨(hs 0).continuous, HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-3/10:ℝ)) (b := Real.log 2+3/10)) ?_,hp⟩
    intro u hu
    by_contra hn'
    exact hu (hs0 u hn')
  refine h hRH hw hwin hs hs0 (fun u hu => hk1 u hu.1 hu.2) C L hC lam hl hm slow ?_
  intro Y hY j hj hfree Γ hΓ
  have hnc : ¬ FCon c t lam Y j := by
    rintro ⟨m,hm,u,hu,hv,hb⟩
    apply hfree m hm u ⟨hu,hv⟩
    dsimp only [FB] at hb
    constructor <;> linarith [hb.1,hb.2]
  have hb := hgood Y j hY hj hnc
  dsimp only [FEnergy,FN,FW] at hb
  rw [win_eq k hwin (Real.log Y) (t j) (t j+c*Real.sqrt (t j)) (φ j) Γ hΓ] at hb
  exact hb.trans_eq (by unfold width; ring)

end Move4
end


namespace Move4

theorem solve4 : bridge := by
  intro hRH c t φ hp k hk hk' hs hm C L₀ hC Δ hd hmono hslow hgood
  obtain ⟨D,R,hD,hR,hq⟩ :=
    local_bound hRH hp hk hk' hs hm C L₀ hC Δ hd hgood
  let lam : ℝ → ℝ := fun Y => 1+Δ Y
  have hl : ∀ Y, 1 ≤ lam Y := fun Y => le_add_of_nonneg_right (hd Y)
  have hml : Monotone lam := fun _ _ h => add_le_add le_rfl (hmono h)
  apply conclude hRH lam hl hml hslow
  refine A_total hRH hl (boxes_ok lam hl) hml hD hR ?_
  intro Y T hY hT
  obtain ⟨hi,hb⟩ := hq Y T hY hT
  refine ⟨hi,hb.trans_eq ?_⟩
  have he : 0 < 1+Δ Y := by linarith [hd Y]
  unfold limited lam
  rw [add_sub_cancel_left]
  field_simp

end Move4

theorem Conjectures.TriangleLogSaving.Am04V2 : open MeasureTheory in
open scoped Classical in
let FZZ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
  let FSS : ℕ → ℝ := fun N =>
    ∑ a ∈ Finset.Icc 1 (N - 1), ∑ b ∈ Finset.Icc 1 (N - a), FZZ a * FZZ b
  let FW : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun c t j => c * Real.sqrt (t j)
  let FN : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun c t j =>
    FW c t j * Real.log (t j / (2 * Real.pi)) / (2 * Real.pi)
  let FKer : (ℝ → ℝ) → Prop := fun k =>
    (∀ n : ℕ, ContDiff ℝ n k) ∧ (∀ x, 0 ≤ k x) ∧
    (∀ x, (x < -(0.3 : ℝ) ∨ x > Real.log 2 + (0.3 : ℝ)) → k x = 0) ∧
    (∀ x, 0 ≤ x → x ≤ Real.log 2 → 1 ≤ k x)
  let FWin : ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → Prop := fun c t φ =>
    1 ≤ c ∧ c ≤ 4 ∧ 10 ≤ t 0 ∧
    (∀ j, t (j+1) = t j + FW c t j / 2) ∧
    (∀ j, ∀ n : ℕ, ContDiff ℝ n (φ j)) ∧
    (∀ j x, 0 ≤ φ j x) ∧
    (∀ j x, (x < t j ∨ t j + FW c t j < x) → φ j x = 0) ∧
    (∀ j x, |deriv (φ j) x| ≤ 8 / FW c t j) ∧
    (∀ x, t 0 + FW c t 0 ≤ x → ∑' j, (φ j x) ^ 2 = 1)
  let FEnergy : (ℝ → ℝ) → ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → ℝ → ℕ → ℝ :=
    fun k c t φ x j =>
      ∫ τ : ℝ, k τ * ‖∑ᶠ γ : ℝ,
        if t j ≤ γ ∧ γ ≤ t j + FW c t j then
          (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℂ) *
            (φ j γ : ℂ) *
            Complex.exp (Complex.I * (((Real.log x + τ) * γ : ℝ) : ℂ))
        else 0‖ ^ 2
  let FBD : (ℝ → ℝ) → ℝ → ℝ → ℕ → Prop := fun Δ x u m =>
    let th : ℝ := (1 / 2 : ℝ) * Real.log (u / (2 * Real.pi))
    2 * (m : ℝ) * (th - Real.log 16 - Δ x) - Real.log 2 - (0.3 : ℝ) ≤ Real.log x ∧
      Real.log x ≤ 2 * (m : ℝ) * th + (m : ℝ) / 2 + (0.3 : ℝ)
  let FConD : ℝ → (ℕ → ℝ) → (ℝ → ℝ) → ℝ → ℕ → Prop := fun c t Δ x j =>
    ∃ m : ℕ, 2 ≤ m ∧ ∃ u : ℝ, t j ≤ u ∧ u ≤ t j + FW c t j ∧ FBD Δ x u m
  let FNABD : (ℝ → ℝ) → ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → (ℝ → ℝ) → Prop :=
    fun k c t φ Δ =>
      ∃ C1 L0 : ℝ, 0 < C1 ∧ ∀ (x : ℝ) (j : ℕ),
        Real.exp L0 ≤ x → t j + FW c t j < x → ¬ FConD c t Δ x j →
          FEnergy k c t φ x j ≤ C1 * FN c t j

  let FSlowD := fun Δ : ℝ → ℝ => ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x → 1+Δ (4*x) ≤ B*(1+Δ x)
  ∀ (k : ℝ → ℝ), FKer k → ∀ (c : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ), FWin c t φ →
  RiemannHypothesis →
  ∀ (Δ : ℝ → ℝ), (∀ x, 0 ≤ Δ x) → Monotone Δ → FSlowD Δ →
    FNABD k c t φ Δ →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N →
      |FSS N| ≤ C * (1 + Δ (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
  Move4.front Move4.solve4
