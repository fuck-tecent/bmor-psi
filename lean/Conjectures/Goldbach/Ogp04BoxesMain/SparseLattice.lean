import Conjectures.Goldbach.Ogp04BoxesMain.Assembly

/- Linear -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma ph_norm (z k : G) : ‖phase2 z k‖ = 1 := by simp [phase2,arch,Complex.norm_exp]

lemma ph_diff (z k l : G) : phase2 z (k-l) = phase2 z k * star (phase2 z l) := by
  have hu : phase2 z l * star (phase2 z l) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,ph_norm]
    simp
  have h : phase2 z (k-l)*phase2 z l = phase2 z k := by
    simp only [phase2_eq,← phase_add]
    congr 1
    simp
    ring
  calc
    _ = phase2 z (k-l)*(phase2 z l*star (phase2 z l)) := by rw [hu,mul_one]
    _ = _ := by rw [← mul_assoc,h]

def turn (k : G) := -Complex.I * g k
def grad (k z : G) := (turn k / g z) / ((2*π:ℝ):ℂ)

lemma turn_norm (k : G) : ‖turn k‖ = ‖g k‖ := by simp [turn]

lemma grad_eq (k z h : G) : phase (grad k z * g h).re =
    rot ((turn k * (g h/g z)).re) := by
  unfold grad
  rw [show turn k / g z / ((2*π:ℝ):ℂ) * g h =
    turn k * (g h/g z) / ((2*π:ℝ):ℂ) by ring,Complex.div_ofReal_re,phase_unit_frac]

lemma ratio_rot {z h : G} (hz : g z ≠ 0) (hw : ‖g h/g z‖ ≤ 1/2) (k : G) :
    phase2 (z+h) k = phase2 z k * rot ((turn k * Complex.log (1+g h/g z)).re) := by
  have h1 : 1 + g h/g z ≠ 0 := by
    intro he
    have hu : g h/g z = -1 := by linear_combination he
    rw [hu,norm_neg,norm_one] at hw
    norm_num at hw
  let A (z : ℂ) := Complex.exp ((Complex.arg z : ℂ)*Complex.I)
  have he (z : ℂ) : (‖z‖:ℂ)*A z = z := Complex.norm_mul_exp_arg_mul_I z
  have hm : g (z+h) = g z * (1+g h/g z) := by rw [map_add]; field_simp
  have hA : theta (z+h) = theta z * A (1+g h/g z) := by
    have hn : g (z+h) ≠ 0 := hm.trans_ne (mul_ne_zero hz h1)
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
    change (‖g (z+h)‖:ℂ)*A (g (z+h)) = _ * (A (g z) * _)
    rw [he,hm,norm_mul,Complex.ofReal_mul,mul_mul_mul_comm,he,he]
  have hB : radius (z+h) = radius z * rot (log ‖1+g h/g z‖) := by
    unfold radius rot
    rw [hm,norm_mul,log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr h1),
      Complex.ofReal_add,add_mul,Complex.exp_add]
  let w := 1+g h/g z
  have hv : A w ^ k.re * rot (log ‖w‖) ^ k.im = rot ((turn k * Complex.log w).re) := by
    unfold A rot
    rw [← Complex.exp_int_mul,← Complex.exp_int_mul,← Complex.exp_add]
    congr 1
    have hre : (g k).re = (k.re:ℝ) := by simp [g]
    have him : (g k).im = (k.im:ℝ) := by simp [g]
    simp [turn,Complex.log_re,Complex.log_im]
    rw [hre,him]
    push_cast
    ring
  simp only [phase2,arch_eq,hA,hB,mul_zpow]
  rw [← hv]
  ring

lemma rot_lip (a b : ℝ) : ‖rot a - rot b‖ ≤ |a-b| := by
  have he : rot a - rot b = (rot (a-b)-1)*rot b := by
    rw [sub_mul,one_mul]
    have : rot (a-b)*rot b = rot a := by
      unfold rot
      rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,sub_add_cancel]
    rw [this]
  rw [he,norm_mul,rot_norm,mul_one,rot,mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma linear_error {z h : G} (hz : g z ≠ 0) (hw : ‖g h/g z‖ ≤ 1/2) (k : G) :
    ‖phase2 (z+h) k - phase2 z k * phase (grad k z * g h).re‖ ≤
      ‖g k‖ * ‖g h/g z‖^2 := by
  let w := g h/g z
  have hw' : ‖w‖ < 1 := by unfold w; linarith
  have he : ‖Complex.log (1+w)-w‖ ≤ ‖w‖^2 := by
    refine (Complex.norm_log_one_add_sub_self_le hw').trans ?_
    have hi : (1-‖w‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < 1-‖w‖)]
      change ‖w‖ ≤ 1/2 at hw
      linarith
    linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖w‖)]
  rw [ratio_rot hz hw,grad_eq,← mul_sub,norm_mul,ph_norm,one_mul]
  refine (rot_lip _ _).trans ?_
  rw [← Complex.sub_re,← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,turn_norm]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

end B2.Polar
end

/- Shifts -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

abbrev PairIdx := ℕ × ℕ
def tiles (m : ℕ) := range m ×ˢ range m
def stepG (p : PairIdx) : G := ⟨p.1,p.2⟩

lemma tiles_card (m : ℕ) : ((tiles m).card:ℝ) = (m:ℝ)^2 := by simp [tiles,sq]

lemma step_small {p : PairIdx} {m : ℕ} (hp : p ∈ tiles m) : ‖g (stepG p)‖ ≤ 2*(m:ℝ) := by
  obtain ⟨h1,h2⟩ := mem_product.mp hp
  have ha : (p.1:ℝ) ≤ m := by exact_mod_cast (mem_range.mp h1).le
  have hb : (p.2:ℝ) ≤ m := by exact_mod_cast (mem_range.mp h2).le
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp [stepG,g,GaussianInt.toComplex_def']
  linarith

def ray (m : ℕ) (x : ℝ) := ∑ i ∈ range m, phase x ^ i

lemma ray_le (m : ℕ) (x : ℝ) : ‖ray m x‖ ≤ m := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow,nphase]

lemma ray_bound (m : ℕ) (x : ℝ) : |x-round x| * ‖ray m x‖ ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (chord x) (norm_nonneg (ray m x))
  rw [← norm_mul,ray,mul_comm (phase x-1),geom_sum_mul] at h
  have hn := h.trans (norm_sub_le _ _)
  rw [norm_pow,nphase,one_pow,norm_one] at hn
  unfold ray
  linarith

lemma flat_sum (m : ℕ) (u : ℂ) :
    ∑ p ∈ tiles m, phase (u*g (stepG p)).re = ray m u.re * ray m (-u.im) := by
  have he (n : ℕ) (x : ℝ) : phase (n*x) = phase x ^ n := by
    induction n with
    | zero => simp [phase]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,phase_add,ih,pow_succ]
  rw [tiles,sum_product,ray,ray,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← he,← he,← phase_add]
  congr 1
  simp [stepG,g,GaussianInt.toComplex_def']
  ring

lemma flat_bound (m : ℕ) (u : ℂ) :
    gap u * ‖∑ p ∈ tiles m, phase (u*g (stepG p)).re‖ ≤ 2*m := by
  have h : gap u ≤ |u.re-round u.re|+|(-u.im)-round (-u.im)| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [show -u.im - (round (-u.im):ℝ) = -(u.im - (-↑(round (-u.im)))) by ring, abs_neg]
    simp [near,g,GaussianInt.toComplex_def']
  rw [flat_sum,norm_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖ray m u.re‖*‖ray m (-u.im)‖)).trans ?_
  have ha := mul_le_mul (ray_bound m u.re) (ray_le m (-u.im)) (norm_nonneg _) zero_le_one
  have hb := mul_le_mul (ray_bound m (-u.im)) (ray_le m u.re) (norm_nonneg _) zero_le_one
  linarith only [ha,hb]

end B2.Polar
end

/- Params -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def msize (T : ℝ) := ⌈T^14⌉₊
def plate (R : ℝ) := (B3.ball (2*R)).filter (fun z => R/4 ≤ ‖g z‖)
lemma plate_mem {R : ℝ} {z : G} : z ∈ plate R ↔ R/4 ≤ ‖g z‖ ∧ ‖g z‖ ≤ 2*R := by
  rw [plate,mem_filter,B3.mem_ball,and_comm]

structure Room (T R : ℝ) : Prop where
  tall : 1000000 ≤ T
  wide : T^47 ≤ R

namespace Room
variable {T R : ℝ} (h : Room T R)
include h

lemma tp : 0 < T := by linarith only [h.tall]
lemma t1 : 1 ≤ T := by linarith only [h.tall]
lemma rp : 0 < R := lt_of_lt_of_le (pow_pos h.tp _) h.wide
lemma tallR : 1000000 ≤ R := h.tall.trans ((le_self_pow₀ h.t1 (by norm_num)).trans h.wide)
lemma lt_pow {n : ℕ} (hn : n ≠ 0) : 1000000 ≤ T^n := h.tall.trans (le_self_pow₀ h.t1 hn)

omit h in
lemma ms_low : T^14 ≤ (msize T:ℝ) := Nat.le_ceil _
lemma ms_pos : 0 < (msize T:ℝ) := (pow_pos h.tp _).trans_le ms_low
lemma ms_high : (msize T:ℝ) ≤ 2*T^14 := by
  have h' : (msize T:ℝ) < T^14+1 := Nat.ceil_lt_add_one (pow_nonneg h.tp.le _)
  linarith only [h',one_le_pow₀ h.t1 (n:=14)]

lemma shift_range {p : PairIdx} (hp : p ∈ tiles (msize T)) : ‖g (stepG p)‖ ≤ R/16 := by
  have h1 : 64*T^14 ≤ T^47 := by
    rw [show (47:ℕ) = 33+14 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.lt_pow (n:=33) (by norm_num)])
      (pow_nonneg h.tp.le _)
  linarith only [h.wide,h1,h.ms_high,step_small hp]

lemma ratio {p : PairIdx} (hp : p ∈ tiles (msize T)) {z : G} (hz : z ∈ plate R) :
    ‖g (stepG p)/g z‖ ≤ 1/T^30 := by
  have hl := (plate_mem.mp hz).1
  have ht := h.tp
  have hr := h.rp
  rw [norm_div,div_le_div_iff₀ (by linarith) (by positivity),one_mul]
  have h1 : 16*T^44 ≤ T^47 := by
    rw [show (47:ℕ) = 3+44 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.lt_pow (n:=3) (by norm_num)])
      (by positivity)
  have h2 : ‖g (stepG p)‖ ≤ 4*T^14 := by linarith only [step_small hp,h.ms_high]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ T^30)).trans ?_
  rw [mul_assoc,← pow_add,show (14:ℕ)+30 = 44 by decide]
  linarith only [h1,h.wide,hl]

lemma ratio_small : 1/T^30 ≤ 1/2 := by
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by linarith only [h.lt_pow (n:=30) (by norm_num)])

lemma lin_bound : T^51 * (1/T^30)^2 ≤ 1/T^2 := by
  have ht := h.tp
  field_simp
  exact one_le_pow₀ h.t1

end Room

end B2.Polar
end

/- Packing -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma pack_bound {s : Finset G} {F : G → G} {A B : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B)
    (h1 : ∀ z ∈ s, ‖g (F z)‖ ≤ A)
    (h2 : ∀ z ∈ s, ∀ w ∈ s, F z = F w → ‖g z - g w‖ ≤ B) :
    (s.card:ℝ) ≤ 16*A^2*(16*B^2) := by
  have hmap : ∀ z ∈ s, F z ∈ B3.ball A := fun z hz => B3.mem_ball.mpr (h1 z hz)
  have fiber (y : G) : ((s.filter (fun z => F z = y)).card:ℝ) ≤ 16*B^2 := by
    let U := s.filter (fun z => F z = y)
    rcases U.eq_empty_or_nonempty with h|⟨w,hw⟩
    · change (U.card:ℝ) ≤ _
      rw [h,card_empty,Nat.cast_zero]
      positivity
    have he : U.image (fun z => z-w) ⊆ B3.ball B := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      rw [B3.mem_ball,map_sub]
      exact h2 _ (mem_filter.mp hz).1 _ (mem_filter.mp hw).1
        ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    have hc := card_le_card he
    rw [card_image_of_injective _ (show Function.Injective (fun z : G => z-w) from sub_left_injective)] at hc
    exact (Nat.cast_le.mpr hc).trans (card_ball hb)
  have he := sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  refine (sum_le_sum (fun y _ => fiber y)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_ball ha) (by positivity)

lemma grad_identity {z w : G} (hz : g z ≠ 0) (hw : g w ≠ 0) (k : G) :
    ‖g k‖ * ‖g z - g w‖ =
      ‖grad k z - grad k w‖ * ‖g z‖ * ‖g w‖ * (2*π) := by
  have h : (grad k z-grad k w) * g z * g w * ((2*π:ℝ):ℂ) =
      turn k * (g w - g z) := by
    have hπ : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    unfold grad
    field_simp
  have hd := congrArg norm h
  rw [norm_mul,norm_mul,norm_mul,norm_mul,turn_norm,norm_sub_rev (g w),
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)] at hd
  exact hd.symm

def crowded (T R : ℝ) (k : G) :=
  (plate R).filter (fun z => gap (grad k z) < 1/T^12)

lemma grad_max {T R : ℝ} (h : Room T R) {k : G} (hk : ‖g k‖ ≤ T^51)
    {z : G} (hz : z ∈ crowded T R k) : ‖g (near (grad k z))‖ ≤ T^5 := by
  have ht := h.tp
  have hr := h.rp
  have hh := (plate_mem.mp (mem_filter.mp hz).1).1
  have hn : ‖grad k z‖ ≤ 4*T^4 := by
    rw [grad,norm_div,norm_div,turn_norm,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    refine (div_le_self (by positivity) (by linarith [pi_gt_three] : 1 ≤ 2*π)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < ‖g z‖)]
    have h' : T^47 ≤ 4*‖g z‖ := by linarith only [h.wide,hh]
    exact hk.trans ((show T^51 = T^4*T^47 by ring).trans_le
      ((mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ T^4)).trans_eq (by ring)))
  have hg : ‖grad k z - g (near (grad k z))‖ ≤ 1 :=
    (mem_filter.mp hz).2.le.trans (div_le_self zero_le_one (one_le_pow₀ h.t1))
  have he := norm_sub_le (grad k z) (grad k z - g (near (grad k z)))
  rw [sub_sub_cancel] at he
  have hh' := mul_le_mul_of_nonneg_left h.tall (by positivity : 0 ≤ T^4)
  rw [pow_succ T 4]
  linarith only [he,hg,hn,hh',one_le_pow₀ h.t1 (n:=4)]

lemma grad_close {T R : ℝ} (h : Room T R) {k : G} (hk : R/T^2 ≤ ‖g k‖)
    {z w : G} (hz : z ∈ crowded T R k) (hw : w ∈ crowded T R k)
    (he : near (grad k z) = near (grad k w)) : ‖g z - g w‖ ≤ R/T^8 := by
  have ht := h.tp
  have hr := h.rp
  obtain ⟨az,bz⟩ := plate_mem.mp (mem_filter.mp hz).1
  obtain ⟨aw,bw⟩ := plate_mem.mp (mem_filter.mp hw).1
  have h1 : ‖grad k z - grad k w‖ ≤ 2/T^12 := by
    have h' : ‖grad k z-g (near (grad k z))‖ < 1/T^12 := (mem_filter.mp hz).2
    rw [he] at h'
    have h'' : ‖grad k w-g (near (grad k w))‖ < 1/T^12 := (mem_filter.mp hw).2
    rw [norm_sub_rev] at h''
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g (near (grad k w))) _).trans ?_
    rw [show (2:ℝ)/T^12 = 1/T^12 + 1/T^12 by ring]
    exact add_le_add h'.le h''.le
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < R/T^2)).mp
  refine (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans ?_
  rw [grad_identity (norm_pos_iff.mp (by linarith : 0 < ‖g z‖)) (norm_pos_iff.mp (by linarith : 0 < ‖g w‖))]
  have hp : 2*π ≤ 8 := by linarith [pi_le_four]
  refine le_trans (b:=(2/T^12)*(2*R)*(2*R)*8) (by gcongr) ?_
  field_simp
  linarith only [h.lt_pow (n:=2) (by norm_num)]

lemma crowded_card {T R : ℝ} (h : Room T R) {k : G} (hk : R/T^2 ≤ ‖g k‖)
    (hk' : ‖g k‖ ≤ T^51) :
    ((crowded T R k).card:ℝ) ≤ R^2/T^2 := by
  have ht := h.tp
  have hr := h.rp
  have hb : 1 ≤ R/T^8 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ h.t1 (by norm_num : 8 ≤ 47)).trans h.wide)
  refine (pack_bound (s:=crowded T R k) (F:=fun z => near (grad k z))
    (one_le_pow₀ h.t1 (n:=5)) hb (fun _ hz => grad_max h hk' hz)
    (fun _ hz _ hw => grad_close h hk hz hw)).trans ?_
  field_simp
  linarith only [h.lt_pow (n:=4) (by norm_num)]

end B2.Polar
end

/- Far -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def chunk (T : ℝ) (k z : G) := ∑ p ∈ tiles (msize T), phase2 (z+stepG p) k
def bulk (T R : ℝ) := (msize T:ℝ)^2*R^2
lemma bulk_pos {T R : ℝ} (h : Room T R) : 0 < bulk T R :=
  mul_pos (sq_pos_of_pos h.ms_pos) (sq_pos_of_pos h.rp)

lemma clear_sum {T R : ℝ} (h : Room T R) {k : G} (hk : ‖g k‖ ≤ T^51)
    {z : G} (hz : z ∈ plate R) (hg : 1/T^12 ≤ gap (grad k z)) :
    ‖chunk T k z‖ ≤ 3*(msize T:ℝ)^2/T^2 := by
  have ht := h.tp
  have hr := h.rp
  have hz' : g z ≠ 0 := norm_pos_iff.mp (by linarith [(plate_mem.mp hz).1])
  let m := msize T
  let F (p : PairIdx) := phase2 z k * phase (grad k z * g (stepG p)).re
  have h1 : ‖chunk T k z - ∑ p ∈ tiles m, F p‖ ≤ (m:ℝ)^2/T^2 := by
    unfold chunk
    rw [← sum_sub_distrib]
    have he (p : PairIdx) (hp : p ∈ tiles m) :
        ‖phase2 (z+stepG p) k - F p‖ ≤ 1/T^2 := by
      have hh := h.ratio hp hz
      exact (linear_error hz' (hh.trans h.ratio_small) k).trans ((mul_le_mul hk
        (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sq_nonneg _) (by positivity)).trans h.lin_bound)
    refine (norm_sum_le_of_le (tiles m) he).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,tiles_card]
    ring
  have h2 : ‖∑ p ∈ tiles m, F p‖ ≤ 2*(m:ℝ)^2/T^2 := by
    unfold F
    rw [← mul_sum,norm_mul,ph_norm,one_mul]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1/T^12)).mp
    refine ((mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (flat_bound m _)).trans ?_
    have hm : 0 < (m:ℝ) := h.ms_pos
    field_simp
    exact Room.ms_low
  have h3 := (norm_sub_le (chunk T k z - ∑ p ∈ tiles m, F p) (-(∑ p ∈ tiles m, F p)))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h3
  exact h3.trans ((add_le_add h1 h2).trans_eq (by unfold m; ring))

lemma far_sum {T R : ℝ} (h : Room T R) {k : G}
    (hk : R/T^2 ≤ ‖g k‖) (hk' : ‖g k‖ ≤ T^51) :
    ‖∑ z ∈ plate R, chunk T k z‖ ≤ 200*bulk T R/T := by
  have ht := h.tp
  have hr := h.rp
  let m := msize T
  let P (z : G) := gap (grad k z) < 1/T^12
  let V := (plate R).filter (fun z => ¬P z)
  have he (z : G) (_ : z ∈ crowded T R k) : ‖chunk T k z‖ ≤ (m:ℝ)^2 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [ph_norm,sum_const,nsmul_eq_mul,tiles_card,mul_one]
    exact le_rfl
  have h1 := norm_sum_le_of_le (crowded T R k) he
  rw [sum_const,nsmul_eq_mul] at h1
  have h2 := norm_sum_le_of_le V fun z hz => clear_sum h hk' (mem_filter.mp hz).1
    (le_of_not_gt (mem_filter.mp hz).2)
  rw [sum_const,nsmul_eq_mul] at h2
  have h3 : (V.card:ℝ) ≤ 16*(2*R)^2 :=
    (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))).trans
      (card_ball (by linarith only [h.tallR]))
  rw [← sum_filter_add_sum_filter_not (plate R) P]
  refine (norm_add_le _ _).trans ((add_le_add (h1.trans
    (mul_le_mul_of_nonneg_right (crowded_card h hk hk') (sq_nonneg _)))
    (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))).trans ?_)
  unfold bulk m
  have hm := h.ms_pos
  field_simp
  linarith only [h.tall]

end B2.Polar
end

/- LocalDual -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def synth (b : G → ℂ) (t : Finset G) (z : G) := ∑ k ∈ t, b k * phase2 z k

lemma hybrid_shells {y : ℝ} (hy : 1 ≤ y) (m : ℕ) {s : Finset G}
    (hs : ∀ z ∈ s, y/2 ≤ N z ∧ N z ≤ 2^(m+1)*y)
    {M : ℕ} (hM : 1 ≤ M) {t : Finset G} (ht : ∀ k ∈ t, gnorm k ≤ M) (b : G → ℂ) :
    ∑ z ∈ s, ‖synth b t z‖^2 ≤
      ((m:ℝ)+1)*(16384*(2^m*y) + 7000*M) * ∑ k ∈ t, ‖b k‖^2 := by
  have hy0 : 0 < y := by linarith
  have hb : 0 ≤ ∑ k ∈ t, ‖b k‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  induction m generalizing s with
  | zero =>
    have hh (z : G) (hz : z ∈ s) : shell y z := by
      unfold shell
      simpa only [N,normG,zero_add,pow_one] using hs z hz
    simpa [synth] using hybrid_dual hy hh hM ht b
  | succ m ih =>
    let v := 2^(m+1)*y
    let P (z : G) := N z ≤ v
    have hv : y ≤ v := le_mul_of_one_le_left hy0.le (one_le_pow₀ (by norm_num))
    have h1 := ih (s:=s.filter P) (fun z hz => ⟨(hs _ (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
    have h2 := hybrid_dual (hy.trans hv) (s:=s.filter (fun z => ¬ P z)) (fun z hz => by
      obtain ⟨hz',hp⟩ := mem_filter.mp hz
      have h : v < N z := lt_of_not_ge hp
      have hv2 : N z ≤ 2*v := (hs z hz').2.trans_eq (by unfold v; rw [pow_succ']; ring)
      unfold shell
      rw [← normG]
      exact ⟨by change v/2 ≤ N z; linarith,hv2⟩) hM ht b
    rw [← sum_filter_add_sum_filter_not s P]
    refine (add_le_add h1 h2).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hb
    push_cast
    have h3 : 2^m*y ≤ v := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ m)) hy0.le
    change _ ≤ _*(16384*v+7000*(M:ℝ))
    linarith only [mul_le_mul_of_nonneg_left h3
      (show 0 ≤ (m:ℝ)+1 by positivity)]

lemma center_dual {R : ℝ} (hr : 1000000 ≤ R) {s : Finset G}
    (hs : ∀ z ∈ s, R/8 ≤ ‖g z‖ ∧ ‖g z‖ ≤ 3*R)
    {t : Finset G} {c : G} (ht : ∀ k ∈ t, ‖g k - g c‖ ≤ R) (b : G → ℂ) :
    ∑ z ∈ s, ‖synth b t z‖^2 ≤ 10000000*R^2 * ∑ k ∈ t, ‖b k‖^2 := by
  let M := ⌈R^2⌉₊
  have h1 : 1 ≤ R^2/32 := by nlinarith
  have hM : 1 ≤ M := Nat.ceil_pos.mpr (by nlinarith)
  have hM' : (M:ℝ) ≤ R^2+1 := (Nat.ceil_lt_add_one (sq_nonneg R)).le
  have hU (z : G) (hz : z ∈ s) :
      R^2/32/2 ≤ N z ∧ N z ≤ 2^(9+1:ℕ)*(R^2/32) := by
    obtain ⟨a,d⟩ := hs z hz
    rw [N,normG]
    constructor
    · nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ R/8) a 2]
    · nlinarith [pow_le_pow_left₀ (norm_nonneg _) d 2]
  let U := t.image (fun z => z-c)
  have hu (z : G) (hz : z ∈ U) : gnorm z ≤ M := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have h : (gnorm (k-c):ℝ) ≤ M := by
      rw [B2S.norm_g,map_sub]
      exact (pow_le_pow_left₀ (norm_nonneg _) (ht k hk) 2).trans (Nat.le_ceil _)
    exact_mod_cast h
  let a (k : G) := b (k+c)
  have hi : Set.InjOn (fun z => z-c) (↑t:Set G) := Function.Injective.injOn sub_left_injective
  have hb : ∑ k ∈ U, ‖a k‖^2 = ∑ k ∈ t, ‖b k‖^2 := by rw [sum_image hi]; simp [a]
  have he (z : G) : ‖synth a U z‖ = ‖synth b t z‖ := by
    have h' : synth a U z = synth b t z * star (phase2 z c) := by
      unfold synth
      rw [sum_image hi,sum_mul]
      simp only [a,sub_add_cancel,ph_diff,mul_assoc]
    rw [h',norm_mul,norm_star,ph_norm,mul_one]
  have h := hybrid_shells h1 9 hU hM hu a
  simp_rw [he,hb] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  push_cast
  linarith only [hM',h1]

end B2.Polar
end

/- Cluster -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma split_cluster {T R : ℝ} (h : Room T R) {t : Finset G} (ht : (t.card:ℝ) ≤ T)
    {c : G} (hc : c ∈ t) :
    ∃ P : G → Prop, P c ∧ (∀ k ∈ t, P k → ‖g k - g c‖ ≤ R) ∧
      ∀ k ∈ t, P k → ∀ l ∈ t, ¬P l → R/T^2 ≤ ‖g (k-l)‖ := by
  let D := R/T^2
  have hd : 0 < D := div_pos h.rp (sq_pos_of_pos h.tp)
  let idx (k : G) := ⌊‖g k-g c‖/D⌋₊
  have hn : ¬ range (t.card+1) ⊆ t.image idx := by
    intro he
    have hl := (card_le_card he).trans card_image_le
    rw [card_range] at hl
    omega
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hn
  have hc0 : idx c = 0 := by simp [idx]
  have hj0 : idx c ≠ j := fun he => hj' (mem_image.mpr ⟨c,hc,he⟩)
  have hj1 : idx c < j := by omega
  have hj2 : (j:ℝ) ≤ T := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))).trans ht
  have hlo {k : G} (hk : idx k < j) : ‖g k-g c‖ < j*D :=
    (div_lt_iff₀ hd).mp ((Nat.lt_floor_add_one _).trans_le (by
      exact_mod_cast (show idx k+1 ≤ j from hk)))
  refine ⟨fun k => idx k < j,hj1,?_,?_⟩
  · intro k _ hk
    have ht1 : T ≤ T^2 := le_self_pow₀ h.t1 (by norm_num)
    have ht0 := h.tp
    exact (hlo hk).le.trans ((mul_le_mul_of_nonneg_right (hj2.trans ht1) hd.le).trans_eq
      (by unfold D; field_simp))
  intro k _ hk l hl hl'
  have hne : idx l ≠ j := fun he => hj' (mem_image.mpr ⟨l,hl,he⟩)
  have hjl : j+1 ≤ idx l := by omega
  have hl0 : ((j:ℝ)+1)*D ≤ ‖g l-g c‖ := by
    rw [← le_div_iff₀ hd]
    exact (show (j:ℝ)+1 ≤ (idx l:ℝ) by exact_mod_cast hjl).trans
      (Nat.floor_le (div_nonneg (norm_nonneg _) hd.le))
  have hh := norm_sub_le_norm_sub_add_norm_sub (g l) (g k) (g c)
  rw [norm_sub_rev (g l) (g k)] at hh
  rw [map_sub]
  change D ≤ _
  linarith only [hh,hlo hk,hl0]

lemma step_plate {T R : ℝ} (h : Room T R) {p : PairIdx} (hp : p ∈ tiles (msize T))
    {z : G} (hz : z ∈ plate R) :
    R/8 ≤ ‖g (z + stepG p)‖ ∧ ‖g (z + stepG p)‖ ≤ 3*R := by
  obtain ⟨h1,h2⟩ := plate_mem.mp hz
  have hl := norm_sub_le (g (z+stepG p)) (g (stepG p))
  rw [← map_sub,add_sub_cancel_right] at hl
  have hu := norm_add_le (g z) (g (stepG p))
  rw [← map_add] at hu
  constructor <;> linarith [h.rp,h.shift_range hp]

lemma zone_plate {T R : ℝ} (h : Room T R) {p : PairIdx} (hp : p ∈ tiles (msize T))
    {z : G} (hz : z ∈ zone (R^2)) :
    z-stepG p ∈ plate R := by
  have hr := h.rp
  have hn := norm_nonneg (g z)
  obtain ⟨h1,h2⟩ := (zone_mem (sq_pos_of_pos hr)).mp hz
  rw [N,normG] at h1 h2
  have h3 : R*5/16 ≤ ‖g z‖ := by nlinarith
  have h4 : ‖g z‖ ≤ 3*R/2 := by nlinarith
  have hl := norm_add_le (g (z-stepG p)) (g (stepG p))
  rw [← map_add,sub_add_cancel] at hl
  have hu := norm_sub_le (g z) (g (stepG p))
  rw [← map_sub] at hu
  rw [plate_mem]
  constructor <;> linarith only [hr,h3,h4,hl,hu,h.shift_range hp]

end B2.Polar
end

/- Cross -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

abbrev Addr := G × PairIdx
def mixSet (T R : ℝ) := plate R ×ˢ tiles (msize T)
def loc (a : Addr) := a.1 + stepG a.2

lemma cross_pair {T R : ℝ} (h : Room T R) {k l : G}
    (h1 : R/T^2 ≤ ‖g (k-l)‖) (h2 : ‖g (k-l)‖ ≤ T^51) :
    ‖∑ a ∈ mixSet T R, phase2 (loc a) k * star (phase2 (loc a) l)‖ ≤ 200*bulk T R/T := by
  simp only [← ph_diff,mixSet,sum_product,loc]
  exact far_sum h h1 h2

lemma cross_dual {T R : ℝ} (h : Room T R) {u v : Finset G}
    (h1 : ∀ k ∈ u, ∀ l ∈ v, R/T^2 ≤ ‖g (k-l)‖)
    (h2 : ∀ k ∈ u, ∀ l ∈ v, ‖g (k-l)‖ ≤ T^51) (b : G → ℂ) :
    ‖∑ a ∈ mixSet T R, synth b u (loc a) * star (synth b v (loc a))‖ ≤
      200*bulk T R/T * (∑ k ∈ u, ‖b k‖) * (∑ l ∈ v, ‖b l‖) := by
  have he : ∑ a ∈ mixSet T R, synth b u (loc a) * star (synth b v (loc a)) =
      ∑ k ∈ u, ∑ l ∈ v, (b k * star (b l)) *
        ∑ a ∈ mixSet T R, phase2 (loc a) k * star (phase2 (loc a) l) := by
    simp only [synth,star_sum,star_mul,sum_mul]
    simp only [mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun a _ => by ring
  rw [he,mul_sum (s:=u),sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
  rw [norm_mul,norm_mul,norm_star]
  exact (mul_le_mul_of_nonneg_left (cross_pair h (h1 k hk l hl) (h2 k hk l hl))
    (by positivity : 0 ≤ ‖b k‖*‖b l‖)).trans_eq (by ring)

lemma sq_norm_add (x y : ℂ) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2*(x*star y).re := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.star_def]

def mixSum (T R : ℝ) (b : G → ℂ) (t : Finset G) :=
  ∑ a ∈ mixSet T R, ‖synth b t (loc a)‖^2

lemma mix_split {T R : ℝ} (h : Room T R) {t : Finset G}
    {P : G → Prop} [DecidablePred P] {u v : Finset G} (hu : u = t.filter P)
    (hv : v = t.filter (fun k => ¬P k))
    (h1 : ∀ k ∈ u, ∀ l ∈ v, R/T^2 ≤ ‖g (k-l)‖)
    (h2 : ∀ k ∈ u, ∀ l ∈ v, ‖g (k-l)‖ ≤ T^51) (b : G → ℂ) :
    mixSum T R b t ≤ mixSum T R b u + mixSum T R b v +
      2*(200*bulk T R/T*(∑ k ∈ u, ‖b k‖)*(∑ l ∈ v, ‖b l‖)) := by
  have he (z : G) : synth b t z = synth b u z + synth b v z := by
    rw [synth,synth,synth,hu,hv,sum_filter_add_sum_filter_not]
  unfold mixSum
  simp_rw [he,sq_norm_add]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← Complex.re_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (cross_dual h h1 h2 b)) (by norm_num))

end B2.Polar
end

/- Mix -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma mix_center {T R : ℝ} (h : Room T R) {t : Finset G} {c : G}
    (ht : ∀ k ∈ t, ‖g k - g c‖ ≤ R) (b : G → ℂ) :
    mixSum T R b t ≤ 10000000*bulk T R * ∑ k ∈ t, ‖b k‖^2 := by
  let A := ∑ k ∈ t, ‖b k‖^2
  have hi (p : PairIdx) (hp : p ∈ tiles (msize T)) :
      ∑ z ∈ plate R, ‖synth b t (z+stepG p)‖^2 ≤ 10000000*R^2*A := by
    let f (z : G) := z+stepG p
    have h1 := center_dual h.tallR (s:=(plate R).image f) (fun z hz => by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact step_plate h hp hw) ht b
    have hf : Function.Injective f := by intro z w he; exact add_right_cancel he
    rw [sum_image hf.injOn] at h1
    exact h1
  unfold mixSum mixSet
  rw [sum_product,sum_comm]
  refine (sum_le_sum hi).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,tiles_card]
  unfold A bulk
  ring

lemma mix_lower {T R : ℝ} (h : Room T R) (t : Finset G) (b : G → ℂ) :
    (msize T:ℝ)^2*(∑ z ∈ zone (R^2), ‖synth b t z‖^2) ≤ mixSum T R b t := by
  have hi (p : PairIdx) (hp : p ∈ tiles (msize T)) :
      ∑ z ∈ zone (R^2), ‖synth b t z‖^2 ≤ ∑ z ∈ plate R, ‖synth b t (z+stepG p)‖^2 := by
    let f (z : G) := z+stepG p
    have hf : Function.Injective f := by intro z w he; exact add_right_cancel he
    have hs : zone (R^2) ⊆ (plate R).image f := by
      intro z hz
      exact mem_image.mpr ⟨z-stepG p,zone_plate h hp hz,sub_add_cancel _ _⟩
    have hh := sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => sq_nonneg ‖synth b t z‖)
    rw [sum_image hf.injOn] at hh
    exact hh
  have he := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul,tiles_card] at he
  unfold mixSum mixSet
  rw [sum_product,sum_comm]
  exact he

lemma mix_upper {T R : ℝ} (h : Room T R) {t : Finset G} (ht : (t.card:ℝ) ≤ T)
    (hh : ∀ k ∈ t, ∀ l ∈ t, ‖g (k-l)‖ ≤ T^51) (b : G → ℂ) :
    mixSum T R b t ≤ 10000000*bulk T R*(∑ k ∈ t, ‖b k‖^2) +
      200*bulk T R/T*(∑ k ∈ t, ‖b k‖)^2 := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|⟨c,hc⟩
    · simp [mixSum,synth]
    obtain ⟨P,hc',hlo,hgap⟩ := split_cluster h ht hc
    let u := t.filter P
    let v := t.filter (fun k => ¬P k)
    have hu : u ⊆ t := filter_subset _ _
    have hv : v ⊂ t :=
      ⟨filter_subset _ _, fun h => (mem_filter.mp (h hc)).2 hc'⟩
    have h1 := mix_center h (t:=u) (fun k hk => hlo k (hu hk) (mem_filter.mp hk).2) b
    have h2 := ih v hv ((Nat.cast_le.mpr (card_le_card hv.1)).trans ht)
      (fun k hk l hl => hh _ (hv.1 hk) _ (hv.1 hl))
    have h3 := mix_split h (P:=P) (t:=t) (u:=u) (v:=v) rfl rfl
      (fun k hk l hl => hgap _ (hu hk) (mem_filter.mp hk).2 _ (hv.1 hl) (mem_filter.mp hl).2)
      (fun k hk l hl => hh _ (hu hk) _ (hv.1 hl)) b
    have h4 (F : G → ℝ) : (∑ k ∈ t, F k) = (∑ k ∈ u, F k) + ∑ k ∈ v, F k :=
      (sum_filter_add_sum_filter_not t P F).symm
    rw [h4 (fun k => ‖b k‖^2),h4 (fun k => ‖b k‖)]
    have h5 : 0 ≤ 200*bulk T R/T*(∑ k ∈ u, ‖b k‖)^2 :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (bulk_pos h).le) h.tp.le) (sq_nonneg _)
    linarith only [h1,h2,h3,h5]

theorem sparse_dual {T R : ℝ} (h : Room T R) {t : Finset G} (ht : (t.card:ℝ) ≤ T)
    (hh : ∀ k ∈ t, ∀ l ∈ t, ‖g (k-l)‖ ≤ T^51) (b : G → ℂ) :
    ∑ z ∈ zone (R^2), ‖synth b t z‖^2 ≤ 10000200*R^2 * ∑ k ∈ t, ‖b k‖^2 := by
  have he := (mix_lower h t b).trans (mix_upper h ht hh b)
  have h1 : (∑ k ∈ t, ‖b k‖)^2 ≤ T * ∑ k ∈ t, ‖b k‖^2 := by
    have hc := sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (fun k => ‖b k‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right ht (sum_nonneg fun _ _ => sq_nonneg _))
  have hco : 0 ≤ 200*bulk T R/T :=
    div_nonneg (mul_nonneg (by norm_num) (bulk_pos h).le) h.tp.le
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos h.ms_pos)).mp
  refine he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hco)).trans_eq ?_)
  rw [← mul_assoc (_ / T) T,div_mul_cancel₀ _ h.tp.ne']
  unfold bulk
  ring

end B2.Polar
end

/- Power -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma room_scale {X Z : ℝ} (hx : 1000000000 ≤ log X) (hX : 0 < X)
    (hz : X^(0.95:ℝ) ≤ Z) : Room (X^(0.01:ℝ)) (√Z) := by
  have h1 : 1 ≤ X := by linarith [log_le_sub_one_of_pos hX]
  constructor
  · rw [rpow_def_of_pos hX]
    linarith only [hx,add_one_le_exp (log X*0.01)]
  · apply le_sqrt_of_sq_le
    rw [← pow_mul,← rpow_mul_natCast hX.le]
    refine le_trans (rpow_le_rpow_of_exponent_le h1 ?_) hz
    norm_num

lemma room_samples {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (hn : 32*(n:ℝ)^2 ≤ X)
    {k l : G} (hk : k ∈ rect n) (hl : l ∈ rect n)
    (ht : 2 ≤ X^(0.01:ℝ)) :
    ‖g (k-l)‖ ≤ (X^(0.01:ℝ))^51 := by
  have he {z : G} (hz : z ∈ rect n) : ‖g z‖ ≤ √X := by
    apply le_sqrt_of_sq_le
    rw [← B2S.norm_g]
    have hc : (gnorm z:ℝ) ≤ ↑(32*n^2:ℕ) := Nat.cast_le.mpr (rect_norm hz)
    push_cast at hc
    exact hc.trans hn
  have hx : 0 < X := by linarith
  rw [map_sub,pow_succ _ 50,← rpow_mul_natCast hx.le,
    show (0.01:ℝ)*(↑(50:ℕ):ℝ) = 1/2 by norm_num,← sqrt_eq_rpow]
  exact (norm_sub_le _ _).trans ((add_le_add (he hk) (he hl)).trans
    (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)))

lemma room_card {X : ℝ} (hX : 1 ≤ X) : X^(0.004:ℝ) ≤ X^(0.01:ℝ) :=
  rpow_le_rpow_of_exponent_le hX (by norm_num)

end B2.Polar
end

/- Lattice -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

theorem lattice_sparse : LatticeSparse := by
  refine ⟨100000,1000000000,by norm_num,?_⟩
  intro X Z hx hz _ n hn hn' t ht hc
  have h1 : 1 ≤ X := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hx0 : 0 < X := by linarith
  have hz1 : 1 ≤ Z := (one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 0.95)).trans hz
  have hz0 : 0 < Z := by linarith
  have h := room_scale hx hx0 hz
  have hp : 2 ≤ X^(0.01:ℝ) := by linarith only [h.tall]
  have he (b : G → ℂ) : ∑ z ∈ zone Z, ‖synth b t z‖^2 ≤
      10000200*Z * ∑ k ∈ t, ‖b k‖^2 := by
    have hd := sparse_dual h (hc.trans (room_card h1))
      (fun _ hk _ hl => room_samples h1 hn' (ht hk) (ht hl) hp) b
    rwa [sq_sqrt hz0.le] at hd
  have hb : ((zone Z).card:ℝ) ≤ 32*Z := by
    have hsub : zone Z ⊆ B3.ball (√(2*Z)) := filter_subset _ _
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((card_ball
      (one_le_sqrt.mpr (by linarith))).trans_eq ?_)
    rw [sq_sqrt (by positivity : 0 ≤ 2*Z)]
    ring
  intro a A ha
  have hh : ∑ z ∈ zone Z, ‖a z‖^2 ≤ 32*Z*A^2 := by
    refine (sum_le_sum (s:=zone Z) (fun z h => pow_le_pow_left₀ (norm_nonneg _) (ha z h) 2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have h' : 0 ≤ 10000200*Z := by positivity
  refine (duality (zone Z) t phase2 a h' he).trans ((mul_le_mul_of_nonneg_left hh h').trans ?_)
  nlinarith only [sq_nonneg (Z*A)]

theorem last_of_two (p : PrimeRows) (h : Halasz) : LastBound :=
  last_of_estimates p lattice_sparse h

end B2.Polar
end

