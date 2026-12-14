import Conjectures.Tfc.Tf031.Lens

namespace Tf031Proof

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

def chain (p : ℕ → Segment) : Prop := Monotone p ∨ Antitone p

def stepVar (n : ℕ) (p : ℕ → Segment) (f : Segment → ℝ) :=
  ∑ i ∈ Finset.range n, |f (p (i+1)) - f (p i)|

def varSet (n : ℕ) (f : E) : Set ℝ :=
  {r | ∃ p, chain p ∧ r = stepVar n p f}

def totalVar (n : ℕ) (f : E) := sSup (varSet n f)

theorem var_nonempty (n : ℕ) (f : E) : (varSet n f).Nonempty :=
  ⟨_,fun _ => axis,Or.inl monotone_const,rfl⟩

theorem bound_eval (f : E) (x : Segment) : |f x| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x

theorem var_bdd (n : ℕ) (f : E) : BddAbove (varSet n f) := by
  refine ⟨∑ _ ∈ Finset.range n, (‖f‖+‖f‖),?_⟩
  rintro _ ⟨p,_,rfl⟩
  exact Finset.sum_le_sum fun i _ =>
    (abs_sub _ _).trans (add_le_add (bound_eval _ _) (bound_eval _ _))

theorem chain.bound {p : ℕ → Segment} (hp : chain p) (n : ℕ) (f : E) :
    stepVar n p f ≤ totalVar n f :=
  le_csSup (var_bdd n f) ⟨p,hp,rfl⟩

theorem total_le {n : ℕ} {f : E} {r : ℝ} (h : ∀ p, chain p → stepVar n p f ≤ r) :
    totalVar n f ≤ r := by
  apply csSup_le (var_nonempty n f)
  rintro _ ⟨p,hp,rfl⟩
  exact h p hp

theorem total_nonneg (n : ℕ) (f : E) : 0 ≤ totalVar n f :=
  (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
    ((show chain (fun _ => axis) from Or.inl monotone_const).bound n f)

theorem chain.mono_value {p : ℕ → Segment} (hp : chain p) (n : ℕ) {f : Segment → ℝ}
    (hf : Monotone f ∨ Antitone f) : stepVar n p f = |f (p n) - f (p 0)| := by
  have hm : Monotone (f ∘ p) ∨ Antitone (f ∘ p) := by
    rcases hp with hp|hp <;> rcases hf with hf|hf
    · exact Or.inl (hf.comp hp)
    · exact Or.inr (hf.comp_monotone hp)
    · exact Or.inr (hf.comp_antitone hp)
    · exact Or.inl (hf.comp hp)
  unfold stepVar
  rcases hm with hm | hm
  · have he (i : ℕ) : |f (p (i+1)) - f (p i)| = f (p (i+1))-f (p i) :=
      abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i)))
    simp_rw [he]
    rw [Finset.sum_range_sub (fun i => f (p i)),abs_of_nonneg (sub_nonneg.mpr
      (show f (p 0) ≤ f (p n) from hm (Nat.zero_le _)))]
  · have he (i : ℕ) : |f (p (i+1)) - f (p i)| = f (p i)-f (p (i+1)) := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
        (show f (p (i+1)) ≤ f (p i) from hm (Nat.le_succ i)))]
    simp_rw [he]
    rw [Finset.sum_range_sub' (fun i => f (p i)),abs_sub_comm (f (p n)),
      abs_of_nonneg (sub_nonneg.mpr (show f (p n) ≤ f (p 0) from hm (Nat.zero_le _)))]

theorem chain.length {p : ℕ → Segment} (hp : chain p) (n : ℕ) :
    stepVar n p (fun r => (r:ℝ)) ≤ 1 := by
  rw [hp.mono_value n (Or.inl fun _ _ h => h),abs_le]
  constructor <;> linarith [(p 0).2.1,(p 0).2.2,(p n).2.1,(p n).2.2]

theorem total_mul {w V u : E} (hV : Antitone V) (hw : ∀ r, w r = V r*u r) (n : ℕ) :
    totalVar n w ≤ ‖V‖*totalVar n u + ‖u‖*(‖V‖+‖V‖) := by
  apply total_le
  intro p hp
  have hv : stepVar n p V ≤ ‖V‖+‖V‖ := by
    rw [hp.mono_value n (Or.inr hV)]
    exact (abs_sub _ _).trans (add_le_add (bound_eval _ _) (bound_eval _ _))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hp.bound n u) (norm_nonneg V))
    (mul_le_mul_of_nonneg_left hv (norm_nonneg u)))
  simp only [stepVar,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [hw,hw,show V (p (i+1))*u (p (i+1))-V (p i)*u (p i) =
    V (p (i+1))*(u (p (i+1))-u (p i))+u (p i)*(V (p (i+1))-V (p i)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (bound_eval _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (bound_eval _ _) (abs_nonneg _))

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

theorem chain.comp {p : ℕ → Segment} (hp : chain p) {q : Segment → Segment}
    (hq : Monotone q ∨ Antitone q) : chain (q ∘ p) := by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact Or.inl (hq.comp hp)
  · exact Or.inr (hq.comp_monotone hp)
  · exact Or.inr (hq.comp_antitone hp)
  · exact Or.inl (hq.comp hp)

def sweep (e y : Space N) (r : ℝ) : Segment := coord (r • e-y)
def junction (e y : Space N) := max 0 (inner ℝ e y)
def leftArc (e y : Space N) (r : Segment) :=
  sweep e y (min (r:ℝ) (junction e y))
def rightArc (e y : Space N) (r : Segment) :=
  sweep e y (max (r:ℝ) (junction e y))

theorem left_anti_norm {e : Space N} (he : ‖e‖=1) (y : Space N) :
    Antitone (fun r : Segment => ‖min (r:ℝ) (junction e y) • e - y‖) := by
  intro r s hrs
  let t := junction e y
  by_cases h : inner ℝ e y ≤ 0
  · have ht : t = 0 := max_eq_left h
    change ‖min (s:ℝ) t • e - y‖ ≤ ‖min (r:ℝ) t • e - y‖
    rw [ht,min_eq_right s.2.1,min_eq_right r.2.1]
  have ht : t = inner ℝ e y := max_eq_right (le_of_not_ge h)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ha := le_min r.2.1 ht0
  have hb := le_min s.2.1 ht0
  have hle : min (r:ℝ) t ≤ min (s:ℝ) t := min_le_min hrs le_rfl
  have hdiff : ‖min (s:ℝ) t • e-y‖ ^ 2 - ‖min (r:ℝ) t • e-y‖ ^ 2 ≤ 0 := by
    rw [norm_ray_diff he ha hb]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle)
      (by linarith only [min_le_right (s:ℝ) t,min_le_right (r:ℝ) t,ht])
  exact le_of_sq_le_sq (sub_nonpos.mp hdiff) (norm_nonneg _)

theorem left_anti {e : Space N} (he : ‖e‖=1) (y : Space N) :
    Antitone (leftArc e y) :=
  fun _ _ h => min_le_min (left_anti_norm he y h) le_rfl

theorem right_mono_norm {e : Space N} (he : ‖e‖=1) (y : Space N) :
    Monotone (fun r : Segment => ‖max (r:ℝ) (junction e y) • e - y‖) := by
  intro r s hrs
  let t := junction e y
  have ht : inner ℝ e y ≤ t := le_max_right _ _
  have ha : 0 ≤ max (r:ℝ) t := r.2.1.trans (le_max_left _ _)
  have hb : 0 ≤ max (s:ℝ) t := s.2.1.trans (le_max_left _ _)
  have hle : max (r:ℝ) t ≤ max (s:ℝ) t := max_le_max hrs le_rfl
  have hdiff : 0 ≤ ‖max (s:ℝ) t • e-y‖ ^ 2 - ‖max (r:ℝ) t • e-y‖ ^ 2 := by
    rw [norm_ray_diff he ha hb]
    exact mul_nonneg (sub_nonneg.mpr hle)
      (by linarith only [le_max_right (s:ℝ) t,le_max_right (r:ℝ) t,ht])
  exact le_of_sq_le_sq (sub_nonneg.mp hdiff) (norm_nonneg _)

theorem right_mono {e : Space N} (he : ‖e‖=1) (y : Space N) :
    Monotone (rightArc e y) :=
  fun _ _ h => min_le_min (right_mono_norm he y h) le_rfl

theorem split_arc (e y : Space N) (w : E) (r : Segment) :
    w (sweep e y r) = w (leftArc e y r)+w (rightArc e y r)-w (sweep e y (junction e y)) := by
  unfold leftArc rightArc
  rcases le_total (r:ℝ) (junction e y) with h|h
  · rw [min_eq_left h,max_eq_right h];ring
  · rw [min_eq_right h,max_eq_left h];ring

theorem chain.sweep_bound {p : ℕ → Segment} (hp : chain p)
    (n : ℕ) {e : Space N} (he : ‖e‖=1) (y : Space N) (w : E) :
    stepVar n p (fun r => w (sweep e y r)) ≤ 2 * totalVar n w := by
  have hu := (hp.comp (Or.inr (left_anti he y))).bound n w
  have hv := (hp.comp (Or.inl (right_mono he y))).bound n w
  rw [two_mul]
  refine le_trans ?_ (add_le_add hu hv)
  simp only [stepVar,Function.comp_apply,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [split_arc,split_arc,sub_sub_sub_cancel_right,add_sub_add_comm]
  exact abs_add_le _ _

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal
noncomputable section
namespace Transfer031
variable {α a b c d t x y z : ℝ}

def Bell (a x z : ℝ) : ℝ := if z ≤ x then exp (a*(z-x)) else 0

def link (a b x y : ℝ) : ℝ :=
  exp (a*(min x y-x)+b*(min x y-y))/(a+b)

theorem bell_int (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    Integrable (fun z => Bell a x z * Bell b y z) ∧
      (∫ z, Bell a x z * Bell b y z) = link a b x y := by
  let H := fun z => exp ((a+b)*z) * exp (-(a*x+b*y))
  have hi : IntegrableOn H (Iic (min x y)) :=
    (integrableOn_exp_mul_Iic (add_pos ha hb) _).mul_const _
  have he : (fun z => Bell a x z * Bell b y z) =
      (Iic (min x y)).indicator H := by
    funext z
    simp only [Bell,Set.indicator,H,mem_Iic,le_min_iff]
    by_cases h : z ≤ x
    · by_cases h' : z ≤ y
      · rw [ite_eq_left h,ite_eq_left h',ite_eq_left ⟨h,h'⟩,← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      · simp [h']
    · simp [h]
  rw [he]
  refine ⟨hi.integrable_indicator measurableSet_Iic,?_⟩
  rw [integral_indicator measurableSet_Iic]
  unfold H link
  rw [integral_mul_const,integral_exp_mul_Iic (add_pos ha hb),div_mul_eq_mul_div,← Real.exp_add]
  congr 2
  ring

def wave (a b x z : ℝ) := Bell a x z - Bell b x z

theorem wave_integral (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    Integrable (fun z => wave a b x z * wave a b y z) ∧
    (∫ z, wave a b x z * wave a b y z) =
      link a a x y - link a b x y - (link b a x y - link b b x y) := by
  have h₁ := bell_int ha ha x y
  have h₂ := bell_int ha hb x y
  have h₃ := bell_int hb ha x y
  have h₄ := bell_int hb hb x y
  have he : (fun z => wave a b x z * wave a b y z) =
      (fun z => Bell a x z * Bell a y z - Bell a x z * Bell b y z -
        (Bell b x z * Bell a y z - Bell b x z * Bell b y z)) := by
    funext z
    rw [wave,wave,sub_mul,mul_sub,mul_sub]
  rw [he]
  have hi : Integrable (fun z => Bell a x z * Bell a y z - Bell a x z * Bell b y z) :=
    h₁.1.sub h₂.1
  have hj : Integrable (fun z => Bell b x z * Bell a y z - Bell b x z * Bell b y z) :=
    h₃.1.sub h₄.1
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,integral_sub h₁.1 h₂.1,
    integral_sub h₃.1 h₄.1,h₁.2,h₂.2,h₃.2,h₄.2]

def pulse (a x y : ℝ) := exp (-a*|x-y|)

theorem pulse_id (ha : 0 < a) (x y : ℝ) :
    pulse a x y = 2*a*link a a x y := by
  have he : -a*|x-y| = a*(min x y-x)+a*(min x y-y) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  rw [pulse,he,link,← two_mul]
  field_simp

theorem wave_id (ha : 0 < a) (hab : a < b) (x y : ℝ) :
    b*pulse a x y - a*pulse b x y = 2*a*b*(a+b)/(b-a) *
      (link a a x y - link a b x y - (link b a x y - link b b x y)) := by
  have hb := ha.trans hab
  have hc := sub_pos.mpr hab
  have hold : link a b x y + link b a x y =
      (pulse a x y+pulse b x y)/(a+b) := by
    rw [link,link,add_comm b a,← add_div,pulse,pulse]
    rcases le_total x y with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),sub_self,mul_zero,mul_zero,
        zero_add,zero_add,neg_mul_neg,neg_mul_neg,add_comm]
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h),sub_self,mul_zero,mul_zero, add_zero,add_zero,neg_mul,neg_mul,← mul_neg,← mul_neg,neg_sub]
  rw [show link a a x y - link a b x y - (link b a x y - link b b x y) =
      link a a x y + link b b x y - (link a b x y + link b a x y) by ring,
    hold,pulse_id ha,pulse_id hb]
  field_simp
  ring

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal
noncomputable section
namespace Transfer031
variable {α a b c d t x y z : ℝ}

def PSD (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ (s : Finset ι) (w r : ι → ℝ), (∀ i ∈ s, 0 < r i) →
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * K (r i) (r j)

variable {K L : ℝ → ℝ → ℝ}

theorem PSD.add (h : PSD K) (k : PSD L) : PSD (fun x y => K x y + L x y) := by
  intro ι s w r hr
  simp only [mul_add,Finset.sum_add_distrib]
  exact add_nonneg (h s w r hr) (k s w r hr)

theorem PSD.scale (h : PSD K) (ha : 0 ≤ a) : PSD (fun x y => a*K x y) := by
  intro ι s w r hr
  simp_rw [mul_left_comm (_*_ : ℝ) a,← Finset.mul_sum]
  exact mul_nonneg ha (h s w r hr)

theorem PSD.replace (h : PSD K) (he : ∀ x y, 0 < x → 0 < y → K x y = L x y) : PSD L := by
  intro ι s w r hr
  refine le_trans (h s w r hr) (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    congrArg _ (he _ _ (hr i hi) (hr j hj))

theorem PSD.limit {F : ℕ → ℝ → ℝ → ℝ} (hp : ∀ n, PSD (F n))
    (he : ∀ x y, 0 < x → 0 < y → Tendsto (fun n => F n x y) atTop (𝓝 (K x y))) :
    PSD K := by
  intro ι s w r hr
  exact ge_of_tendsto
    (tendsto_finsetSum s fun i hi => tendsto_finsetSum s fun j hj =>
      (he (r i) (r j) (hr i hi) (hr j hj)).const_mul (w i*w j))
    (Eventually.of_forall fun n => hp n s w r hr)

theorem PSD.gram (f : ℝ → ℝ → ℝ)
    (hi : ∀ x y, Integrable (fun z => f x z * f y z))
    (hk : ∀ x y, K x y = ∫ z, f x z * f y z) : PSD K := by
  intro ι s w r hr
  let g := fun (i j : ι) (z : ℝ) => w i*w j*(f (r i) z*f (r j) z)
  have hg (i j : ι) : Integrable (g i j) := (hi _ _).const_mul _
  have he : (∑ i ∈ s, ∑ j ∈ s, w i*w j*K (r i) (r j)) =
      ∫ z, ∑ i ∈ s, ∑ j ∈ s, g i j z := by
    rw [integral_finsetSum s (fun i _ => integrable_finsetSum s fun j _ => hg i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum s (fun j _ => hg i j)]
    exact Finset.sum_congr rfl fun j _ => by rw [hk]; unfold g; rw [integral_const_mul]
  rw [he]
  apply integral_nonneg
  intro z
  have hu := sq_nonneg (∑ i ∈ s, w i*f (r i) z)
  rw [sq,Finset.sum_mul_sum] at hu
  exact le_trans hu (le_of_eq (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by unfold g;ring))

def pulseLog (a x y : ℝ) := pulse a (log x) (log y)

theorem pulse_psd (ha : 0 < a) : PSD (pulseLog a) := by
  have hg : PSD (fun x y => link a a (log x) (log y)) :=
    PSD.gram (fun x => Bell a (log x)) (fun x y => (bell_int ha ha (log x) (log y)).1)
      (fun x y => (bell_int ha ha (log x) (log y)).2.symm)
  exact (hg.scale (mul_nonneg zero_le_two ha.le)).replace fun x y _ _ =>
    (pulse_id ha (log x) (log y)).symm

theorem pulse_gap (ha : 0 < a) (hab : a ≤ b) : PSD (fun x y => b*pulseLog a x y - a*pulseLog b x y) := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
    intro ι s w r hr
    simp
  · have hb := ha.trans h
    have hgap := sub_pos.mpr h
    have hg : PSD (fun x y => link a a (log x) (log y) - link a b (log x) (log y) -
        (link b a (log x) (log y) - link b b (log x) (log y))) :=
      PSD.gram (fun x => wave a b (log x)) (fun x y => (wave_integral ha hb (log x) (log y)).1)
        (fun x y => (wave_integral ha hb (log x) (log y)).2.symm)
    exact (hg.scale (show 0 ≤ 2*a*b*(a+b)/(b-a) by positivity)).replace fun x y _ _ =>
      (wave_id ha h (log x) (log y)).symm

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal
noncomputable section
namespace Transfer031
variable {α a b c d t x y z : ℝ}

variable {K : ℝ → ℝ → ℝ}

theorem PSD.twist (h : PSD K) (v : ℝ → ℝ) : PSD (fun x y => v x*v y*K x y) := by
  intro ι s w r hr
  refine le_trans (h s (fun i => w i*v (r i)) r hr) (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pair_eq (α t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    powPair α t x y = x^(α/2)*y^(α/2)*pulseLog (t-α/2) x y := by
  unfold powPair pulseLog pulse
  rw [rpow_def_of_pos (lt_min hx hy),rpow_def_of_pos (lt_max_of_lt_left hx),
    rpow_def_of_pos hx,rpow_def_of_pos hy,← exp_add,← exp_add,← exp_add]
  congr 1
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr (log_le_log hx h))]
    ring
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr (log_le_log hy h))]
    ring

theorem pair_base (hα : 0 < α) : PSD (powPair α α) := by
  have hq : 0 < α-α/2 := by linarith only [hα]
  apply ((pulse_psd hq).twist (fun x => x^(α/2))).replace
  exact fun _ _ hx hy => (pair_eq α α hx hy).symm

theorem pair_gap (ha : α/2 < a) (hab : a ≤ b) :
    PSD (fun x y => powPair α a x y - (a-α/2)/(b-α/2)*powPair α b x y) := by
  have hb := sub_pos.mpr (ha.trans_le hab)
  have h := pulse_gap (sub_pos.mpr ha) (show a-α/2 ≤ b-α/2 by linarith only [hab])
  have hp := (h.twist (fun x => x^(α/2))).scale (inv_pos.mpr hb).le
  refine hp.replace ?_
  intro x y hx hy
  rw [pair_eq α a hx hy,pair_eq α b hx hy]
  have aux (u v : ℝ) (hv : 0 < v) (p q r : ℝ) :
      v⁻¹*(p*(v*q-u*r)) = p*q-u/v*(p*r) := by
    field_simp
  exact aux _ _ hb _ _ _

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair Height035 Height036
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

def outer (N : ℕ) (α x y : ℝ) (j : ℕ) : ℝ :=
  cc N α (j+1)/(2*(j:ℝ)+2-α) * powPair α (2*(j:ℝ)+2) x y

def innerFee (N : ℕ) (α x y : ℝ) (j : ℕ) : ℝ :=
  cc N α j/(2*(j:ℝ)+N) * powPair α (2*(j:ℝ)+N) x y

def baseFee (N : ℕ) (α x y : ℝ) (j : ℕ) : ℝ :=
  cc N α j / α * powPair α α x y

def ticket (N : ℕ) (α : ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  baseFee N α x y j - baseFee N α x y (j+1) +
    (outer N α x y j - innerFee N α x y j)

theorem allocation {p q w r s t : ℝ} (ht : 0 < t) (he : p*r+q*s=w*t)
    (x y z : ℝ) :
    p*(x-r/t*z)+q*(y-s/t*z) = p*x+(q*y-w*z) := by
  rw [show w = (p*r+q*s)/t from (eq_div_iff ht.ne').mpr he.symm]
  ring

theorem ticket_psd (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2) (j : ℕ) :
    PSD (ticket N α j) := by
  have h₂ : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hj := Nat.cast_nonneg (α:=ℝ) j
  have hq₀ := cc_anti hN hα hα' j
  have hq := div_nonneg (sub_nonneg.mpr hq₀) hα.le
  have hp := div_nonneg (cc_pos hN hα' (j+1)).le (show 0 ≤ 2*(j:ℝ)+2-α by linarith)
  have hbase := (pair_gap (show α/2 < α by linarith)
    (show α ≤ 2*(j:ℝ)+N by linarith)).scale hq
  have htop := (pair_gap (show α/2 < 2*(j:ℝ)+2 by linarith)
    (show 2*(j:ℝ)+2 ≤ 2*(j:ℝ)+N by linarith)).scale hp
  have ht : 0 < 2*(j:ℝ)+N-α/2 := by linarith
  have he : ((cc N α j-cc N α (j+1))/α)*(α-α/2) +
      cc N α (j+1)/(2*(j:ℝ)+2-α)*(2*(j:ℝ)+2-α/2) =
      cc N α j/(2*(j:ℝ)+N)*(2*(j:ℝ)+N-α/2) := by
    have hm (x : ℝ) : x/α*(α-α/2)=x/2 := by field_simp; ring
    rw [hm,add_comm]
    exact cc_balance hN hα' j
  refine (hbase.add htop).replace ?_
  intro x y _ _
  rw [allocation ht he]
  unfold ticket baseFee outer innerFee
  ring

def strip (N : ℕ) (α : ℝ) (k : ℕ) (x y : ℝ) :=
  baseFee N α x y 0 + ∑ j ∈ Finset.range k, (outer N α x y j-innerFee N α x y j)

theorem strip_psd (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2) (k : ℕ) :
    PSD (strip N α k) := by
  have hp (m : ℕ) : PSD (fun x y => strip N α m x y-baseFee N α x y m) := by
    induction m with
    | zero =>
      intro ι s w r hr
      simp [strip]
    | succ m ih =>
      refine (ih.add (ticket_psd hN hα hα' m)).replace ?_
      intro x y _ _
      rw [ticket,strip,strip,Finset.sum_range_succ]
      ring
  have hn := (pair_base hα).scale (div_nonneg (cc_pos hN hα' k).le hα.le)
  exact ((hp k).add hn).replace fun x y _ _ => sub_add_cancel _ (baseFee N α x y k)

theorem paid_psd (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    {K : ℝ → ℝ → ℝ} (he : ∀ x y, 0 < x → 0 < y →
      HasSum (fun j => outer N α x y j - innerFee N α x y j)
        (K x y - baseFee N α x y 0)) : PSD K := by
  refine PSD.limit (strip_psd hN hα hα') ?_
  intro x y hx hy
  have h := (he x y hx hy).tendsto_sum_nat.const_add (baseFee N α x y 0)
  rw [add_sub_cancel] at h
  exact h

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair Height035 Height036
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

theorem radial_zero (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2) {r : ℝ}
    (hr : 0 < r) : radial N α 0 r = r^(α-1)*sphereCoefficient N := by
  have hNα : α < N := hα'.trans_le (by exact_mod_cast hN)
  have hc := rieszConstant_pos hα hNα
  have he (θ : UnitSphere N) : rieszKernel N α (√1 • (0 : Space N) - r • θ.1) =
      rieszConstant N α * r^(α-(N:ℝ)) := by
    have hrn := norm_positive_smul_sphere θ hr
    have hne : r • θ.1 ≠ 0 := norm_ne_zero_iff.mp (hrn.trans_ne hr.ne')
    rw [smul_zero,zero_sub,rieszKernel_neg,rieszKernel,rieszKernelWithOrigin,ite_eq_right hne,hrn]
  unfold radial shellAt
  simp_rw [he]
  rw [integral_const,smul_eq_mul,angularMeasure_mass_allN (by omega : 1 ≤ N),
    show α-1 = ((N:ℝ)-1)+(α-N) by ring,Real.rpow_add hr]
  field_simp

theorem radial_series (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    {e : Space N} (he : ‖e‖ = 1) {a r : ℝ} (ha : 0 < a) (har : a < r) :
    HasSum (fun j => r^(α-1) * (cc N α j * (a/r)^(2*j))) (radial N α (a • e) r) := by
  have hr := ha.trans har
  have hc := rieszConstant_pos hα (show α < N from hα'.trans_le (by exact_mod_cast hN))
  have hx : ‖a • e‖ = a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,he,mul_one]
  have ht : ‖a • e‖ < r := hx.trans_lt har
  have hxe : (a • e) ≠ (0:Space N) := norm_ne_zero_iff.mp (hx.trans_ne ha.ne')
  have hm (θ : UnitSphere N) :
      rieszKernel N α (√1 • (a • e) - r • θ.1) =
      (rieszConstant N α * r^(α-(N:ℝ))) * ‖e - (a/r) • θ.1‖ ^ (α-(N:ℝ)) := by
    have hne : √1 • (a • e) - r • θ.1 ≠ 0 := by
      rw [Real.sqrt_one,one_smul]
      exact sub_ne_zero.mpr fun heq =>
        ht.ne ((congrArg norm heq).trans (norm_positive_smul_sphere θ hr))
    rw [rieszKernel,rieszKernelWithOrigin,ite_eq_right hne,shell_norm ht hxe,Real.sqrt_one,hx,
      inv_smul_smul₀ ha.ne',one_mul,Real.mul_rpow hr.le (norm_nonneg _),← mul_assoc]
  have hs := (angular_cc hN hα hα' e he (a/r) ⟨(div_pos ha hr).le,
    (div_lt_one hr).mpr har⟩).mul_left (r^(α-1))
  unfold radial shellAt
  simp_rw [hm]
  rw [integral_const_mul]
  convert hs using 1
  rw [show α-1 = ((N:ℝ)-1)+(α-N) by ring,Real.rpow_add hr]
  field_simp

def outsideTerm (N : ℕ) (α a : ℝ) (j : ℕ) (r : ℝ) :=
  (cc N α (j+1)*a^(2*(j:ℝ)+2)) * r^(α-1-(2*(j:ℝ)+2))

theorem outside_has (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    {e : Space N} (he : ‖e‖ = 1) {a r : ℝ} (ha : 0 < a) (har : a < r) :
    HasSum (fun j => outsideTerm N α a j r)
      (radial N α (a • e) r - radial N α 0 r) := by
  have hr := ha.trans har
  have hs := (hasSum_nat_add_iff' 1).mpr (radial_series hN hα hα' he ha har)
  simp only [Finset.sum_range_one,mul_zero,pow_zero,mul_one,cc_zero] at hs
  rw [radial_zero hN hα hα' hr]
  convert hs using 1
  funext j
  rw [outsideTerm,← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
    mul_add,mul_one,Real.div_rpow ha.le hr.le,Real.rpow_sub hr]
  ring

theorem outside_nn (hN : 2 ≤ N) (hα' : α < 2)
    (ha : 0 < a) (j : ℕ) {r : ℝ} (hr : 0 < r) : 0 ≤ outsideTerm N α a j r := by
  have h := cc_pos hN hα' (j+1)
  unfold outsideTerm
  positivity

theorem outside_integral (hα' : α < 2) (ha : 0 < a) (hab : a ≤ b)
    (N : ℕ) (j : ℕ) :
    IntegrableOn (outsideTerm N α a j) (Ioi b) ∧
      (∫ r in Ioi b, outsideTerm N α a j r) = outer N α a b j := by
  have hb := ha.trans_le hab
  have hi : α-1-(2*(j:ℝ)+2) < -1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  refine ⟨(integrableOn_Ioi_rpow_of_lt hi hb).const_mul _,?_⟩
  unfold outsideTerm outer powPair
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hi hb,min_eq_left hab,max_eq_right hab,
    show α-1-(2*(j:ℝ)+2)+1 = α-(2*j+2) by ring,
    show 2*(j:ℝ)+2-α = -(α-(2*j+2)) by ring,div_neg]
  ring

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair Height035 Height036
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

def annulus (N : ℕ) (α : ℝ) (x : Space N) (r : ℝ) :=
  radial N α x r - radial N α 0 r

theorem annulus_local (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    (x : Space N) (R : ℝ) :
    IntegrableOn (annulus N α x) (Ioc 0 R) ∧
      (∫ r in Ioc 0 R, annulus N α x r) =
        (pot N α R x-pot N α R 0) / rieszConstant N α := by
  obtain ⟨hi,he⟩ := radial_ball hN hα hα' R x
  obtain ⟨hj,hf⟩ := radial_ball hN hα hα' R 0
  constructor
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hi.sub hj
  · unfold annulus
    rw [integral_Ioc_eq_integral_Ioo,integral_sub hi hj,he,hf,sub_div]

theorem annulus_top (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2) (x : Space N)
    (hb : 0 < b) :
    Tendsto (fun R => ∫ r in b..R, annulus N α x r)
      atTop (𝓝 ((pot N α b 0-pot N α b x) / rieszConstant N α)) := by
  have hn : 1 ≤ N := by omega
  have hαN : α < N := hα'.trans_le (by exact_mod_cast hN)
  have h := (((pot_centered hn hα hα' hαN x).sub
    (pot_centered hn hα hα' hαN 0)).div_const (rieszConstant N α)).sub_const
    ((pot N α b x-pot N α b 0) / rieszConstant N α)
  rw [sub_zero,zero_div,zero_sub,← neg_div,neg_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop b] with R hR
  have he := annulus_local hN hα hα' x R
  have hf := annulus_local hN hα hα' x b
  have hm : IntegrableOn (annulus N α x) (Ioc b R) :=
    he.1.mono_set (fun _ hr => ⟨hb.trans hr.1,hr.2⟩)
  have hdis : Disjoint (Ioc (0:ℝ) b) (Ioc b R) :=
    disjoint_left.mpr fun _ hu hv => not_lt_of_ge hu.2 hv.1
  have hsplit := setIntegral_union hdis
    measurableSet_Ioc hf.1 hm
  rw [Ioc_union_Ioc_eq_Ioc hb.le hR,he.2,hf.2] at hsplit
  rw [intervalIntegral.integral_of_le hR,sub_sub_sub_cancel_right]
  exact sub_eq_of_eq_add' hsplit

theorem outer_series (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    {e : Space N} (he : ‖e‖=1) (ha : 0 < a) (hab : a ≤ b) :
    HasSum (outer N α a b) ((pot N α b 0-pot N α b (a • e))/rieszConstant N α) := by
  let x := a • e
  have hb := ha.trans_le hab
  have hlim := annulus_top hN hα hα' x hb
  have hs (r : ℝ) (hr : b < r) :
      HasSum (fun j => outsideTerm N α a j r) (annulus N α x r) :=
    outside_has hN hα hα' he ha (hab.trans_lt hr)
  have hnn (j : ℕ) (r : ℝ) (hr : r ∈ Ioi b) : 0 ≤ outsideTerm N α a j r :=
    outside_nn hN hα' ha j (hb.trans hr)
  have hn (r : ℝ) (hr : b < r) : 0 ≤ annulus N α x r :=
    by
      rw [← (hs r hr).tsum_eq]
      exact tsum_nonneg (fun j => hnn j r hr)
  have hi : IntegrableOn (annulus N α x) (Ioi b) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto
      ((pot N α b 0-pot N α b x) / rieszConstant N α) b (fun R =>
      (annulus_local hN hα hα' x R).1.mono_set (fun _ hr => ⟨hb.trans hr.1,hr.2⟩))
      tendsto_id ?_
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop b] with R hR
    rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
    exact setIntegral_congr_fun measurableSet_Ioc
      (fun r hr => (Real.norm_of_nonneg (hn r hr.1)).symm)
  have htotal := tendsto_nhds_unique hlim (intervalIntegral_tendsto_integral_Ioi b hi tendsto_id)
  rw [htotal]
  exact series_integral measurableSet_Ioi hi
    (fun j => (outside_integral hα' ha hab N j).1)
    (fun j => (outside_integral hα' ha hab N j).2) hnn hs

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open Height033 Height033.Pair Height035 Height036
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

def dropBall (N : ℕ) (α : ℝ) (e : Space N) (x y : ℝ) :=
  pot N α y 0 - pot N α y (x • e)

def totalBall (N : ℕ) (α : ℝ) (e : Space N) (x y : ℝ) :=
  (dropBall N α e x y + dropBall N α e y x)/rieszConstant N α

theorem center_pot_eq (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    (ha : 0 < a) :
    pot N α a 0 = potMass N α * a^α := by
  have h := pot_bounds (show 1 ≤ N by omega) hα hα'
    (show α < N from hα'.trans_le (by exact_mod_cast hN)) (show ‖(0:Space N)‖ < a by simpa)
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,
    sub_zero,add_zero] at h
  exact le_antisymm h.2 h.1

theorem ball_payment (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    {e : Space N} (he : ‖e‖=1) (ha : 0 < a) (hab : a ≤ b) :
    HasSum (fun j => outer N α a b j - innerFee N α a b j)
        (totalBall N α e a b-baseFee N α a b 0) := by
  have hc := rieszConstant_pos hα (show α < N from hα'.trans_le (by exact_mod_cast hN))
  have hi : HasSum (innerFee N α a b) (pot N α a (b • e)/rieszConstant N α) :=
    inside_ball_series hN hα hα' he ha hab
  have hj := outer_series hN hα hα' he ha hab
  have hb : baseFee N α a b 0 = pot N α a 0 / rieszConstant N α := by
    rw [baseFee,cc_zero,powPair,min_eq_left hab,max_eq_right hab,sub_self,
      Real.rpow_zero,mul_one,center_pot_eq hN hα hα' ha,potMass]
    field_simp
  rw [hb]
  convert hj.sub hi using 1
  unfold totalBall dropBall
  ring

theorem ball_psd (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    {e : Space N} (he : ‖e‖=1) :
    PSD (fun x y => dropBall N α e x y + dropBall N α e y x) := by
  have hc := rieszConstant_pos hα (show α < N from hα'.trans_le (by exact_mod_cast hN))
  have hp : PSD (totalBall N α e) := by
    refine paid_psd hN hα hα' ?_
    intro x y hx hy
    rcases le_total x y with h|h
    · exact ball_payment hN hα hα' he hx h
    · have h' := ball_payment hN hα hα' he hy h
      simpa only [outer,innerFee,baseFee,powPair,totalBall,min_comm y x,max_comm y x, add_comm (dropBall N α e y x)] using h'
  refine (hp.scale hc.le).replace ?_
  intro x y _ _
  unfold totalBall
  exact mul_div_cancel₀ _ hc.ne'

theorem ball_energy (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < 2)
    {e : Space N} (he : ‖e‖=1) {ι : Type} (s : Finset ι) (w r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) :
    0 ≤ ∑ i ∈ s, w i * (∑ j ∈ s, w j * dropBall N α e (r i) (r j)) := by
  have hp := ball_psd hN hα hα' he s w r hr
  simp only [mul_add,Finset.sum_add_distrib] at hp
  have hm : (∑ i ∈ s, ∑ j ∈ s, w i*w j*dropBall N α e (r j) (r i)) =
      (∑ i ∈ s, ∑ j ∈ s, w i*w j*dropBall N α e (r i) (r j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (w j)]
  rw [hm] at hp
  simp only [Finset.mul_sum,← mul_assoc]
  linarith only [hp]

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

open TfcTf000.AlphaZero TfcTf000.CriticalProfile Height035 Height036
variable {e : Space N} {δ : ℝ}

def capK (N : ℕ) (α δ r : ℝ) :=
  rieszConstant N α * max δ r ^ (α-(N:ℝ))

def inward (N : ℕ) (α δ : ℝ) (y : Space N) :=
  rieszKernel N α y - capK N α δ ‖y‖

theorem capK_cont (hδ : 0 < δ) (N : ℕ) (α : ℝ) : Continuous (capK N α δ) :=
  continuous_const.mul ((continuous_const.max continuous_id).rpow_const
    fun _ => Or.inl (hδ.trans_le (le_max_left _ _)).ne')

theorem capK_anti (hα : 0 < α) (hαN : α < N) (hδ : 0 < δ) :
    Antitone (capK N α δ) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (hδ.trans_le (le_max_left _ _)) (max_le_max le_rfl h)
      (sub_nonpos.mpr hαN.le))
    (rieszConstant_pos hα hαN).le

theorem capK_bound (hα : 0 < α) (hαN : α < N) (hδ : 0 < δ)
    {r : ℝ} (hr : 0 ≤ r) : |capK N α δ r| ≤ capK N α δ 0 := by
  have hi := rieszConstant_pos hα hαN
  have hm := hδ.trans_le (le_max_left δ r)
  have h : 0 ≤ capK N α δ r := by unfold capK;positivity
  exact (abs_of_nonneg h).trans_le (capK_anti hα hαN hδ hr)

theorem inward_bound (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (hδ : 0 < δ)
    {y : Space N} (hy : y ≠ 0) : ‖inward N α δ y‖ ≤ potTerm N α δ 0 y := by
  have hαN : α < N := ha.trans_le (by exact_mod_cast hN)
  have hy' := norm_pos_iff.mpr hy
  rw [inward,potTerm,zero_sub,rieszKernel_neg,ballIndicator,
    rieszKernel_eq_norm_rpow hαN,capK]
  by_cases h : ‖y‖ < δ
  · rw [indicator_of_mem (show y ∈ Metric.ball (0:Space N) δ by simpa only
        [Metric.mem_ball,dist_zero_right] using h),mul_one,max_eq_left h.le,
      Real.norm_of_nonneg (sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hy' h.le (sub_nonpos.mpr hαN.le))
          (rieszConstant_pos hα hαN).le))]
    exact sub_le_self _ (mul_nonneg (rieszConstant_pos hα hαN).le (Real.rpow_nonneg hδ.le _))
  · rw [indicator_of_notMem (show y ∉ Metric.ball (0:Space N) δ by simpa only
        [Metric.mem_ball,dist_zero_right] using h),max_eq_right (le_of_not_gt h),sub_self,
      norm_zero,mul_zero]

theorem inward_small (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (hδ : 0 < δ) :
    Integrable (inward N α δ) ∧ (∫ y, ‖inward N α δ y‖) ≤ potMass N α * δ^α := by
  have hαN : α < N := ha.trans_le (by exact_mod_cast hN)
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hm : Measurable (inward N α δ) :=
    (rieszKernel_measurable N α).sub ((capK_cont hδ N α).measurable.comp measurable_norm)
  have hi : Integrable (potTerm N α δ 0) := potTerm_int (by omega) hα hαN _ _
  have hs : ∀ᵐ y ∂volume, ‖inward N α δ y‖ ≤ potTerm N α δ 0 y := by
    have hne : ∀ᵐ y : Space N ∂volume, y ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with y hy
    exact inward_bound hN hα ha hδ hy
  have hg := hi.mono' hm.aestronglyMeasurable hs
  refine ⟨hg,?_⟩
  rw [← center_pot_eq hN hα ha hδ]
  exact integral_mono_ae hg.norm hi hs

theorem chain.capK_bound {p : ℕ → Segment} (hp : chain p)
    (hα : 0 < α) (hαN : α < N) (hδ : 0 < δ) (n : ℕ)
    (he : ‖e‖=1) (y : Space N) :
    stepVar n p (fun r => capK N α δ ‖(r:ℝ) • e-y‖) ≤ 4 * capK N α δ 0 := by
  let f := fun s : ℝ => capK N α δ ‖s • e-y‖
  let q := junction e y
  let A := fun r : Segment => f (min (r:ℝ) q)
  let B := fun r : Segment => f (max (r:ℝ) q)
  have hu : Monotone A := (capK_anti hα hαN hδ).comp (left_anti_norm he y)
  have hv : Antitone B := (capK_anti hα hαN hδ).comp_monotone (right_mono_norm he y)
  have he' (r : Segment) : f r = A r+B r-f q := by
    unfold A B
    rcases le_total (r:ℝ) q with h|h
    · rw [min_eq_left h,max_eq_right h];ring
    · rw [min_eq_right h,max_eq_left h];ring
  have hf (s : ℝ) : |f s| ≤ capK N α δ 0 :=
    Transfer031.capK_bound hα hαN hδ (norm_nonneg _)
  have hA : stepVar n p A ≤ capK N α δ 0 + capK N α δ 0 := by
    rw [hp.mono_value n (Or.inl hu)]
    exact (abs_sub _ _).trans (add_le_add (hf _) (hf _))
  have hB : stepVar n p B ≤ capK N α δ 0 + capK N α δ 0 := by
    rw [hp.mono_value n (Or.inr hv)]
    exact (abs_sub _ _).trans (add_le_add (hf _) (hf _))
  refine le_trans (b := stepVar n p A + stepVar n p B) ?_ (by linarith only [hA,hB])
  change stepVar n p (fun r => f r) ≤ _
  simp only [stepVar,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [he',he',sub_sub_sub_cancel_right,add_sub_add_comm]
  exact abs_add_le _ _

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

theorem step_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ → Segment} {n : ℕ} {f : Segment → X → ℝ} {g : X → ℝ}
    (hf : ∀ r, Integrable (f r) μ) (hg : Integrable g μ)
    (hle : ∀ y, stepVar n p (fun r => f r y) ≤ g y) :
    stepVar n p (fun r => ∫ y, f r y ∂μ) ≤ ∫ y, g y ∂μ := by
  let d := fun i y => |f (p (i+1)) y-f (p i) y|
  have hi (i : ℕ) : Integrable (d i) μ := ((hf _).sub (hf _)).abs
  refine le_trans (b := ∑ i ∈ Finset.range n, ∫ y, d i y ∂μ) ?_ ?_
  · unfold stepVar
    apply Finset.sum_le_sum
    intro i _
    rw [← integral_sub (hf _) (hf _)]
    simpa only [d, Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ:=μ) (fun y => f (p (i+1)) y - f (p i) y)
  · rw [← integral_finsetSum _ (fun i _ => hi i)]
    exact integral_mono (integrable_finsetSum _ (fun i _ => hi i)) hg hle

theorem step_add (n : ℕ) (p : ℕ → Segment) {x y f : Segment → ℝ}
    {a : ℝ} (he : ∀ r, f r = x r + y r - a) :
    stepVar n p f ≤ stepVar n p x + stepVar n p y := by
  rw [stepVar,stepVar,stepVar,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [he,he,sub_sub_sub_cancel_right,add_sub_add_comm]
  exact abs_add_le _ _

theorem step_const_mul (n : ℕ) (p : ℕ → Segment) (f : Segment → ℝ) (c : ℝ) :
    stepVar n p (fun r => c*f r) = ‖c‖ * stepVar n p f := by
  simp only [stepVar,← mul_sub,abs_mul,Real.norm_eq_abs,Finset.mul_sum]

theorem step_mul_const (n : ℕ) (p : ℕ → Segment) (f : Segment → ℝ) (c : ℝ) :
    stepVar n p (fun r => f r*c) = stepVar n p f * ‖c‖ := by
  simp only [stepVar,← sub_mul,abs_mul,Real.norm_eq_abs,Finset.sum_mul]

theorem coord_continuous (N : ℕ) : Continuous (@coord N) :=
  (continuous_norm.min continuous_const).subtype_mk _

theorem from_edge {w : E} (he : w edge = 0) {y : Space N}
    (hy : y ∉ Metric.ball (0:Space N) 1) : w (coord y)=0 := by
  have hb : 1 ≤ ‖y‖ := le_of_not_gt fun h =>
    hy (by simpa only [Metric.mem_ball,dist_zero_right] using h)
  exact (congrArg w (show coord y = edge from Subtype.ext (min_eq_right hb))).trans he

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

open Height035
variable {e : Space N} {δ : ℝ} {T : E →L[ℝ] E} {w : E}

def hot (N : ℕ) (α δ : ℝ) (e : Space N) (w : E) (r : Segment) (y : Space N) :=
  inward N α δ y * w (sweep e y r)

def cold (N : ℕ) (α δ : ℝ) (e : Space N) (w : E) (r : Segment) (y : Space N) :=
  capK N α δ ‖(r:ℝ) • e-y‖ * w (coord y)

def farPrice (N : ℕ) (α δ : ℝ) (w : E) :=
  volume.real (Metric.ball (0 : Space N) 1) * (4*capK N α δ 0 * ‖w‖)

theorem hot_int (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (hδ : 0 < δ) (w : E)
    (e : Space N) (r : Segment) : Integrable (hot N α δ e w r) := by
  have hc : Continuous (fun y => w (sweep e y r)) :=
    w.continuous.comp ((coord_continuous N).comp (continuous_const.sub continuous_id))
  exact (inward_small hN hα ha hδ).1.mul_bdd hc.aestronglyMeasurable
    (Eventually.of_forall fun y => w.norm_coe_le_norm _)

theorem cold_int (hδ : 0 < δ) (w : E) (e : Space N) (r : Segment) :
    IntegrableOn (cold N α δ e w r) (Metric.ball (0:Space N) 1) := by
  have hc : Continuous (cold N α δ e w r) :=
    ((capK_cont hδ N α).comp (continuous_const.sub continuous_id).norm).mul
      (w.continuous.comp (coord_continuous N))
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem decompose (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (hδ : 0 < δ)
    (hT : Samples N α e T) (hw : w edge=0) (r : Segment) :
    T w r = (∫ y, hot N α δ e w r y) +
      ∫ y in Metric.ball (0:Space N) 1, cold N α δ e w r y := by
  let f := fun y => inward N α δ ((r:ℝ) • e - y) * w (coord y)
  have hf : Integrable f := by
    have hk : Integrable (fun y => inward N α δ ((r:ℝ) • e - y)) :=
      (inward_small hN hα ha hδ).1.comp_sub_left _
    exact hk.mul_bdd (w.continuous.comp (coord_continuous N)).aestronglyMeasurable
      (Eventually.of_forall fun y => w.norm_coe_le_norm _)
  have he : (∫ y in Metric.ball (0:Space N) 1, f y) = ∫ y, hot N α δ e w r y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (show ∀ y, y ∉ Metric.ball (0:Space N) 1 → f y=0 from
          fun y hy => by unfold f;rw [from_edge hw hy,mul_zero]),
      ← integral_sub_left_eq_self _ volume ((r:ℝ) • e)]
    simp only [f,sub_sub_cancel,hot,sweep]
  rw [hT,← he,← integral_add hf.integrableOn (cold_int hδ w e r)]
  apply setIntegral_congr_fun measurableSet_ball
  intro y _
  dsimp only [cold,f,inward]
  ring

theorem hot_var (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (hδ : 0 < δ)
    (w : E) (he : ‖e‖=1) (n : ℕ) {p : ℕ → Segment} (hp : chain p) :
    stepVar n p (fun r => ∫ y, hot N α δ e w r y) ≤
    potMass N α * δ^α * (2*totalVar n w) := by
  have hi := inward_small hN hα ha hδ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi.2
    (mul_nonneg zero_le_two (total_nonneg _ _)))
  rw [← integral_mul_const]
  refine step_integral (hot_int hN hα ha hδ w e) (hi.1.norm.mul_const _) ?_
  intro y
  unfold hot
  rw [step_const_mul]
  exact mul_le_mul_of_nonneg_left (hp.sweep_bound n he y w) (norm_nonneg _)

theorem cold_var (hα : 0 < α) (hαN : α < N) (hδ : 0 < δ)
    (w : E) (he : ‖e‖=1) (n : ℕ) {p : ℕ → Segment} (hp : chain p) :
    stepVar n p (fun r => ∫ y in Metric.ball (0:Space N) 1, cold N α δ e w r y) ≤
      farPrice N α δ w := by
  let M := 4*capK N α δ 0 * ‖w‖
  have hi : IntegrableOn (fun _ : Space N => M) (Metric.ball (0:Space N) 1) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hp' : 0 ≤ capK N α δ 0 := (abs_nonneg _).trans (capK_bound hα hαN hδ le_rfl)
  have heq : farPrice N α δ w = ∫ _y in Metric.ball (0:Space N) 1, M := by
    rw [setIntegral_const,smul_eq_mul]
    rfl
  rw [heq]
  refine step_integral (cold_int hδ w e) hi ?_
  intro y
  unfold cold
  rw [step_mul_const]
  exact mul_le_mul (hp.capK_bound hα hαN hδ n he y) (w.norm_coe_le_norm _)
    (norm_nonneg _) (by positivity)

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

open Height035
variable {e : Space N} {δ h : ℝ} {T : E →L[ℝ] E} {V z₀ w : E}

theorem trace_var (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (hδ : 0 < δ)
    (he : ‖e‖=1) (hT : Samples N α e T) (hw : w edge=0)
    (heq : ∀ r, z₀ r = T w r - h) (n : ℕ) :
    totalVar n z₀ ≤ potMass N α * δ^α * (2*totalVar n w) + farPrice N α δ w := by
  have hαN : α < N := ha.trans_le (by exact_mod_cast hN)
  apply total_le
  intro p hp
  refine le_trans ?_ (add_le_add (hot_var hN hα ha hδ w he n hp)
    (cold_var hα hαN hδ w he n hp))
  exact step_add n p (a:=h) fun r => by rw [heq,decompose hN hα ha hδ hT hw]

theorem source_bv (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (he : ‖e‖=1)
    (hT : Samples N α e T) (hV : Antitone V) (hVe : V edge = 0)
    (hw : ∀ r, w r = V r*z₀ r) (heq : ∀ r, z₀ r=T w r-h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ p : ℕ → Segment, chain p → stepVar n p w ≤ C := by
  have hc : Continuous (fun t : ℝ => 2*‖V‖*(potMass N α*t^α)) :=
    continuous_const.mul (continuous_const.mul (Real.continuous_rpow_const hα.le))
  have hs : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 2*‖V‖*(potMass N α*t^α) < 1 := by
    apply (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds _)
    simp [Real.zero_rpow hα.ne']
  obtain ⟨δ,hδ,hδ'⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)).and hs).exists
  let D := ‖V‖*farPrice N α δ w + ‖z₀‖*(‖V‖+‖V‖)
  let k := 2*‖V‖*(potMass N α*δ^α)
  have hk : 0 < 1-k := sub_pos.mpr hδ'
  refine ⟨max 1 (D/(1-k)),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro n p hp
  have hw₁ : w edge=0 := by rw [hw,hVe,zero_mul]
  have hy := trace_var hN hα ha hδ he hT hw₁ heq n
  have ht := (total_mul hV hw n).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hy (norm_nonneg V)) _)
  refine (hp.bound n w).trans (le_trans ((le_div_iff₀ hk).mpr ?_) (le_max_right _ _))
  unfold k D
  linarith only [ht]

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

variable {p : ℕ → Segment} {n : ℕ} {ε : ℝ}

structure Mesh (p : ℕ → Segment) (n : ℕ) (ε : ℝ) : Prop where
  pos : ∀ i, (0:ℝ) < p i
  mono : Monotone p
  first : (p 0:ℝ) < ε
  step : ∀ i, (p (i+1):ℝ) < (p i:ℝ) + ε
  last : p n = edge

theorem mesh_exists (hε : 0 < ε) : ∃ (p : ℕ → Segment) (n : ℕ), Mesh p n ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn₀ : 0 < (n:ℝ) := (by positivity : (0:ℝ) < 1/ε).trans hn
  have hh : 1/(n:ℝ) < ε := (div_lt_iff₀ hn₀).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hn)
  let p := fun i : ℕ =>
    (⟨min (((i:ℝ)+1)/n) 1,le_min (by positivity) zero_le_one,min_le_right _ _⟩ : Segment)
  refine ⟨p,n,?_,?_,?_,?_,?_⟩
  · exact fun i => lt_min (by positivity) zero_lt_one
  · intro i j hij
    exact min_le_min (div_le_div_of_nonneg_right
      (add_le_add_left (show (i:ℝ) ≤ j by exact_mod_cast hij) _) hn₀.le) le_rfl
  · have h : ((0:ℕ):ℝ)+1 = 1 := by norm_num
    change min ((((0:ℕ):ℝ)+1)/n) 1 < ε
    rw [h]
    exact (min_le_left _ _).trans_lt hh
  · intro i
    change min ((((i+1:ℕ):ℝ)+1)/n) 1 < min (((i:ℝ)+1)/n) 1 + ε
    rw [Nat.cast_add,Nat.cast_one,add_div (((i:ℝ)+1)) 1]
    rcases le_total (((i:ℝ)+1)/n) 1 with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans_lt (by linarith only [hh])
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans_lt (by linarith only [hε])
  · apply Subtype.ext
    exact min_eq_right ((one_le_div hn₀).mpr (by linarith))

def jump (p : ℕ → Segment) (w : E) (i : ℕ) := w (p i) - w (p (i+1))

def tiles (p : ℕ → Segment) (n : ℕ) (w : E) (y : Space N) :=
  ∑ i ∈ Finset.range n, jump p w i * ballIndicator N (p i) y

theorem right_sample (p : ℕ → Segment) (n : ℕ) (w : E) (y : Space N)
    (hmono : Monotone p) (hfirst : (p 0:ℝ) < ε)
    (hstep : ∀ i, (p (i+1):ℝ) < (p i:ℝ)+ε) (hy : ‖y‖ < (p n:ℝ)) :
    ∃ i : ℕ, ‖y‖ < (p i:ℝ) ∧ (p i:ℝ) < ‖y‖+ε ∧
      tiles p n w y = w (p i)-w (p n) := by
  induction n with
  | zero =>
    exact ⟨0,hy,by linarith [norm_nonneg y],by simp [tiles]⟩
  | succ n ih =>
    by_cases h : ‖y‖ < (p n:ℝ)
    · obtain ⟨i,hi,hj,hk⟩ := ih h
      refine ⟨i,hi,hj,?_⟩
      rw [tiles,Finset.sum_range_succ,← tiles,hk,ballIndicator,
        indicator_of_mem (show y ∈ Metric.ball (0:Space N) (p n) by
          simpa only [Metric.mem_ball,dist_zero_right] using h),mul_one,jump]
      ring
    · refine ⟨n+1,hy,by linarith [hstep n],?_⟩
      rw [sub_self]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : (p i:ℝ) ≤ p n := hmono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      have hn : y ∉ Metric.ball (0:Space N) (p i) := by
        simp only [Metric.mem_ball,dist_zero_right]
        exact fun ht => h (ht.trans_le hi')
      rw [ballIndicator,indicator_of_notMem hn,mul_zero]

theorem Mesh.close (hm : Mesh p n ε) {w : E} (hw : w edge=0) {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ r t : Segment, dist r t < ε → dist (w r) (w t) < δ)
    (y : Space N) : |tiles p n w y - w (coord y)| ≤ δ := by
  by_cases h : ‖y‖ < 1
  · have hy : ‖y‖ < (p n:ℝ) := by rw [hm.last];exact h
    obtain ⟨i,hi,hj,hk⟩ := right_sample p n w y hm.mono hm.first hm.step hy
    have hd : dist (p i) (coord y) < ε := by
      change dist (p i:ℝ) (min ‖y‖ 1) < ε
      rw [Real.dist_eq,min_eq_left h.le,abs_of_pos (sub_pos.mpr hi)]
      linarith
    rw [hk,hm.last,hw,sub_zero]
    exact (Real.dist_eq _ _).symm.le.trans (hc _ _ hd).le
  · have hz : tiles p n w y = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hn : y ∉ Metric.ball (0:Space N) (p i) := by
        simp only [Metric.mem_ball,dist_zero_right]
        exact fun ht => h (ht.trans_le (p i).2.2)
      rw [ballIndicator,indicator_of_notMem hn,mul_zero]
    rw [hz,from_edge hw (show y ∉ Metric.ball (0:Space N) 1 by
      simpa only [Metric.mem_ball,dist_zero_right] using h),sub_zero,abs_zero]
    exact hδ.le

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

variable {V w Z : E} {p : ℕ → Segment} {n : ℕ} {ε δ : ℝ}

def toll (V : E) (r s x : Segment) := max (V s) (min (V r) (V x))

theorem toll_diff {r s x y : Segment} (hV : Antitone V) (hxy : x ≤ y) :
    toll V r s x - toll V r s y ≤ V x - V y := by
  have h := hV hxy
  unfold toll
  rw [sub_le_iff_le_add',← max_add_add_right,← min_add_add_right]
  exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))

theorem toll_gap {r s : Segment} (_hrs : r < s) (hV : Antitone V)
    (hnear : ∀ x : Segment, dist x r < δ → b ≤ |Z x|) (hb : 0 < b)
    (hs : (s:ℝ) < (r:ℝ)+δ) (hm : Mesh p n ε) (hε : ε ≤ δ) (i : ℕ) :
    b^2*(toll V r s (p i)-toll V r s (p (i+1))) ≤
      (V (p i)-V (p (i+1)))*(Z (p i))^2 := by
  have ho := hm.mono (Nat.le_succ i)
  have hn := sub_nonneg.mpr (hV ho)
  by_cases h : p (i+1) ≤ r
  · rw [toll,toll,min_eq_left (hV (ho.trans h)),min_eq_left (hV h),sub_self,mul_zero]
    exact mul_nonneg hn (sq_nonneg _)
  by_cases h' : s ≤ p i
  · rw [toll,toll,max_eq_left ((min_le_right _ _).trans (hV h')),
      max_eq_left ((min_le_right _ _).trans (hV (h'.trans ho))),sub_self,mul_zero]
    exact mul_nonneg hn (sq_nonneg _)
  have hl : (r:ℝ) < p (i+1) := lt_of_not_ge h
  have hu : (p i:ℝ) < s := lt_of_not_ge h'
  have hdist : dist (p i) r < δ := by
    change dist (p i:ℝ) (r:ℝ) < δ
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hl,hu,hs,hε,hm.step i]
  have hg := pow_le_pow_left₀ hb.le (hnear _ hdist) 2
  rw [sq_abs] at hg
  rw [mul_comm (b^2)]
  exact mul_le_mul (toll_diff hV ho) hg (sq_nonneg _) hn

theorem step_lower (hV : Antitone V) (hn : ∀ r, 0 ≤ V r) (hw : ∀ r, w r = V r*Z r)
    {r s : Segment} (hrs : r < s) (hnear : ∀ x : Segment, dist x r < δ → b ≤ |Z x|)
    (hb : 0 < b) (hs : (s:ℝ) < (r:ℝ)+δ) (hm : Mesh p n ε) (hε : ε ≤ δ) (i : ℕ) :
    (w (p i)*Z (p i)-w (p (i+1))*Z (p (i+1))) +
      b^2*(toll V r s (p i)-toll V r s (p (i+1))) ≤ 2*(jump p w i * Z (p i)) := by
  have h := toll_gap hrs hV hnear hb hs hm hε i
  rw [jump,hw,hw]
  nlinarith only [h,mul_nonneg (hn (p (i+1))) (sq_nonneg (Z (p i)-Z (p (i+1))))]

theorem mesh_lower (hV : Antitone V) (hn : ∀ r, 0 ≤ V r) (hVe : V edge=0)
    (hw : ∀ r, w r = V r*Z r) {r s : Segment} (hrs : r < s)
    (hnear : ∀ x : Segment, dist x r < δ → b ≤ |Z x|)
    (hb : 0 < b) (hs : (s:ℝ) < (r:ℝ)+δ) (hm : Mesh p n ε) (hε : ε ≤ δ)
    (hε' : ε ≤ (r:ℝ)) :
    b^2*(V r-V s) ≤ 2 * ∑ i ∈ Finset.range n, jump p w i * Z (p i) := by
  have hl := Finset.sum_le_sum (s:=Finset.range n)
    (fun i _ => step_lower hV hn hw hrs hnear hb hs hm hε i)
  rw [Finset.sum_add_distrib,Finset.sum_range_sub' (fun i => w (p i)*Z (p i)),
    ← Finset.mul_sum,Finset.sum_range_sub' (fun i => toll V r s (p i)),← Finset.mul_sum,
    hm.last] at hl
  have he : w edge=0 := by rw [hw,hVe,zero_mul]
  have he₀ : toll V r s (p 0)=V r := by
    have hh : p 0 ≤ r := hm.first.le.trans hε'
    rw [toll,min_eq_left (hV hh),max_eq_right (hV hrs.le)]
  have he₁ : toll V r s edge=V s := by
    rw [toll,max_eq_left ((min_le_right _ _).trans (hV (show s ≤ edge from s.2.2)))]
  have hi : 0 ≤ w (p 0)*Z (p 0) := by
    rw [hw,mul_assoc,← sq]
    exact mul_nonneg (hn _) (sq_nonneg _)
  rw [he,zero_mul,sub_zero,he₀,he₁] at hl
  exact (le_add_of_nonneg_left hi).trans hl

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

open Height035
variable {e : Space N} {T : E →L[ℝ] E} {w : E} {p : ℕ → Segment} {n : ℕ} {ε δ : ℝ}

def tilesAt (e : Space N) (α : ℝ) (p : ℕ → Segment) (n : ℕ) (w : E) (r : Segment) :=
  ∑ i ∈ Finset.range n, jump p w i * pot N α (p i) ((r:ℝ) • e)

theorem tiles_int (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2)
    (e : Space N) (p : ℕ → Segment) (n : ℕ) (w : E) (r : Segment) :
    IntegrableOn (fun y => rieszKernel N α ((r:ℝ) • e-y)*tiles p n w y)
        (Metric.ball (0:Space N) 1) ∧
      (∫ y in Metric.ball (0:Space N) 1, rieszKernel N α ((r:ℝ) • e-y)*tiles p n w y) =
        tilesAt e α p n w r := by
  have hn : 1 ≤ N := by omega
  have hαN : α < N := ha.trans_le (by exact_mod_cast hN)
  let f := fun (i : ℕ) (y : Space N) => jump p w i * potTerm N α (p i) ((r:ℝ) • e) y
  have hi (i : ℕ) : Integrable (f i) :=
    (potTerm_int hn hα hαN _ _).const_mul _
  have he : (fun y => rieszKernel N α ((r:ℝ) • e-y)*tiles p n w y) =
      fun y => ∑ i ∈ Finset.range n, f i y := by
    funext y
    rw [tiles,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold f potTerm
    ring
  rw [he]
  refine ⟨(integrable_finsetSum _ (fun i _ => hi i)).integrableOn,?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  have hs (y : Space N) (hy : y ∉ Metric.ball (0:Space N) 1) : f i y = 0 := by
    have hh : y ∉ Metric.ball (0:Space N) (p i) := fun h => hy (ball_subset_ball (p i).2.2 h)
    rw [show f i y = jump p w i * potTerm N α (p i) ((r:ℝ) • e) y from rfl,
      potTerm,ballIndicator,indicator_of_notMem hh,mul_zero,mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  unfold f
  rw [integral_const_mul]
  rfl

theorem tiles_energy (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2)
    (he : ‖e‖=1) (hm : Mesh p n ε) (w : E) :
    0 ≤ ∑ i ∈ Finset.range n, jump p w i *
      (tilesAt e α p n w axis - tilesAt e α p n w (p i)) := by
  have hi := ball_energy hN hα ha he (Finset.range n) (jump p w)
    (fun i => (p i:ℝ)) (fun i _ => hm.pos i)
  simpa only [tilesAt,axis,zero_smul,dropBall,mul_sub,Finset.sum_sub_distrib] using hi

theorem Mesh.pot_close (hm : Mesh p n ε) (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2)
    (hT : Samples N α e T) (hw : w edge=0) (hδ : 0 < δ)
    (hc : ∀ r t : Segment, dist r t < ε → dist (w r) (w t) < δ)
    (r : Segment) :
    |tilesAt e α p n w r - T w r| ≤ δ * ‖T (1:E)‖ := by
  have hαN : α < N := ha.trans_le (by exact_mod_cast hN)
  let K := fun y => rieszKernel N α ((r:ℝ) • e-y)
  let B := Metric.ball (0:Space N) 1
  have hi : IntegrableOn K B := by
    apply (potTerm_int (show 1 ≤ N by omega) hα hαN 1 ((r:ℝ) • e)).integrableOn.congr_fun _
      measurableSet_ball
    intro y hy
    rw [potTerm,ballIndicator,indicator_of_mem hy,mul_one]
  have hj : IntegrableOn (fun y => K y * w (coord y)) B :=
    hi.mul_bdd (w.continuous.comp (coord_continuous N)).aestronglyMeasurable
      (Eventually.of_forall fun y => w.norm_coe_le_norm _)
  have hk : (∫ y in B, K y) ≤ ‖T (1:E)‖ := by
    refine le_trans (b:=T (1:E) r) ?_ ((le_abs_self _).trans (bound_eval _ _))
    rw [hT]
    simp [B,K]
  obtain ⟨ht,ht'⟩ := tiles_int hN hα ha e p n w r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk hδ.le)
  rw [← ht',hT,← integral_sub ht hj,← Real.norm_eq_abs,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (ht.sub hj).norm (hi.const_mul δ)
  intro y
  change ‖K y * tiles p n w y - K y * w (coord y)‖ ≤ δ*K y
  have hk₀ : 0 ≤ K y := rieszKernel_nonneg hα hαN _
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg hk₀,mul_comm]
  exact mul_le_mul_of_nonneg_right (hm.close hw hδ hc y) hk₀

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

variable {V w Z : E} {p : ℕ → Segment} {n : ℕ} {ε δ h C : ℝ}
variable {e : Space N} {T : E →L[ℝ] E}

theorem mesh_upper (hm : Mesh p n ε) (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (he : ‖e‖=1)
    (hT : Samples N α e T) (hw : w edge=0) (hz : Z axis=0) (heq : ∀ r, Z r=T w r-h)
    (hv : stepVar n p w ≤ C) (hδ : 0 < δ)
    (hc : ∀ r t : Segment, dist r t < ε → dist (w r) (w t) < δ) :
    2 * (∑ i ∈ Finset.range n, jump p w i * Z (p i)) ≤
       4 * C * δ * ‖T (1:E)‖ := by
  let D := fun r => tilesAt e α p n w r - T w r
  have hd (r) : |D r| ≤ δ*‖T (1:E)‖ := hm.pot_close hN hα ha hT hw hδ hc r
  have he' (r) : Z r + (tilesAt e α p n w axis-tilesAt e α p n w r) = D axis-D r := by
    unfold D
    rw [heq]
    linarith only [heq axis,hz]
  have hb (i : ℕ) :
      jump p w i * Z (p i) + jump p w i *
         (tilesAt e α p n w axis-tilesAt e α p n w (p i)) ≤
      |jump p w i| * (δ*‖T (1:E)‖ + δ*‖T (1:E)‖) := by
    rw [← mul_add,he']
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hd _) (hd _)))
      (abs_nonneg _)
  have h' := Finset.sum_le_sum (s:=Finset.range n) (fun i _ => hb i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h'
  have hn := (le_add_of_nonneg_right (tiles_energy hN hα ha he hm w)).trans h'
  have hv' : ∑ i ∈ Finset.range n, |jump p w i| ≤ C := by
    refine le_trans (le_of_eq ?_) hv
    exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  have ht := hn.trans (mul_le_mul_of_nonneg_right hv' (by positivity))
  linarith only [ht]

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real TfcTf000
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Transfer031
variable {N : ℕ} {α a b c d t x y z : ℝ}

variable {e : Space N} {T : E →L[ℝ] E}

theorem near_anchor {Z : E} {r : Segment} (hr : Z r ≠ 0) (hr' : (r:ℝ) < 1) :
    ∃ (s : Segment) (d b : ℝ), r < s ∧ 0 < d ∧ 0 < b ∧ (s:ℝ) < (r:ℝ)+d ∧
      ∀ x : Segment, dist x r < d → b ≤ |Z x| := by
  have hb := half_pos (abs_pos.mpr hr)
  obtain ⟨d,hd,hm⟩ := Metric.continuousAt_iff.mp (Z.continuous.continuousAt (x:=r)) _ hb
  let s : Segment := ⟨min 1 ((r:ℝ)+d/2),le_min zero_le_one
    (add_nonneg r.2.1 (half_pos hd).le),min_le_left _ _⟩
  refine ⟨s,d,_,lt_min hr' (by linarith only [hd]),hd,hb,
    (min_le_right _ _).trans_lt (by linarith only [hd]),?_⟩
  intro x hx
  have h := hm hx
  rw [Real.dist_eq] at h
  have htr := abs_add_le (Z r - Z x) (Z x)
  rw [sub_add_cancel,abs_sub_comm] at htr
  linarith only [h,htr]

theorem center_zero {h : ℝ} {V z w : E} (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2)
    (he : ‖e‖=1) (hT : Samples N α e T) (hV : StrictAnti V) (hn : ∀ r, 0 ≤ V r)
    (hVe : V edge = 0) (hz : z axis = 0) (hw : ∀ r, w r = V r*z r)
    (heq : ∀ r, z r=T w r-h) : z=0 ∧ h=0 := by
  have hwe : w edge=0 := by rw [hw,hVe,zero_mul]
  have hwa : w axis=0 := by rw [hw,hz,mul_zero]
  obtain ⟨C,hC,ht⟩ := source_bv hN hα ha he hT hV.antitone hVe hw heq
  have hzero : w = 0 := by
    ext r
    change w r=0
    by_contra hwr
    have hr : z r ≠ 0 := fun hh => hwr (by rw [hw,hh,mul_zero])
    have hr₀ : (0:ℝ)<r := lt_of_le_of_ne r.2.1 (fun h =>
      hwr ((congrArg w (show r=axis from Subtype.ext h.symm)).trans hwa))
    have hr₁ : (r:ℝ)<1 := lt_of_le_of_ne r.2.2 (fun h =>
      hwr ((congrArg w (show r=edge from Subtype.ext h)).trans hwe))
    obtain ⟨s,d,b,hrs,hd,hb,hs,hnear⟩ := near_anchor hr hr₁
    have hpos := sub_pos.mpr (hV hrs)
    let δ := b^2*(V r-V s)/(4*C*(‖T (1:E)‖+1))
    have hδ : 0 < δ := by unfold δ;positivity
    obtain ⟨m,hm,hU⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous w.continuous) _ hδ
    let ε := min m (min d (r:ℝ))
    have hε : 0 < ε := lt_min hm (lt_min hd hr₀)
    have hεm : ε ≤ m := min_le_left _ _
    obtain ⟨hεd,hεr⟩ := le_min_iff.mp (show ε ≤ min d (r:ℝ) from min_le_right _ _)
    obtain ⟨p,n,hp⟩ := mesh_exists hε
    have hl := mesh_lower hV.antitone hn hVe hw hrs hnear hb hs hp hεd hεr
    have hu := mesh_upper hp hN hα ha he hT hwe hz heq (ht n p (Or.inl hp.mono))
      hδ (fun i j hij => hU (hij.trans_le hεm))
    have he' : b^2*(V r-V s) = 4*C*δ*(‖T (1:E)‖+1) := by
      unfold δ
      field_simp
    linarith only [hl,hu,he',mul_pos hC hδ]
  have hh := heq axis
  rw [hzero,map_zero,ContinuousMap.zero_apply,hz,zero_sub] at hh
  have hh' : h=0 := neg_eq_zero.mp hh.symm
  refine ⟨?_,hh'⟩
  ext r
  rw [heq,hzero,map_zero,ContinuousMap.zero_apply,hh',sub_zero]

end Transfer031
end
end

end Tf031Proof
