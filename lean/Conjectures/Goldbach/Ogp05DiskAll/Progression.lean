import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Reduction
import Conjectures.Goldbach.Ogp05DiskAll.IntegralCost
import Conjectures.Goldbach.Ogp04BoxesMain

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

lemma char_norm {q : G} (hq : q ≠ 0) {χ : Fn}
    (hp : ∀ x y, q ∣ x-y → χ x = χ y)
    (hm : ∀ x y, χ (x*y) = χ x * χ y) (p : G) : ‖χ p‖ ≤ 1 := by
  by_contra! hn
  letI := fintypeGMod hq
  have he (n : ℕ) : χ (p^(n+1)) = χ p ^ (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,hm,ih,← pow_succ]
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => gModMk q (p^(n+1)))
  have hh := congrArg norm (hp _ _ (gModMk_eq_iff.mp heq))
  rw [he,he,norm_pow,norm_pow] at hh
  exact hij (Nat.add_right_cancel ((pow_right_strictMono₀ hn).injective hh))

def point (f χ : Fn) (j : ℕ) (m : ℤ) (t : ℝ) (z : G) :=
  (1 - (f z * star (χ z) * Complex.exp
    (-Complex.I * (((j:ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z

lemma point_nn {f χ : Fn} (hf : B f) (hc : ∀ z, ‖χ z‖ ≤ 1)
    (j : ℕ) (m : ℤ) (t : ℝ) (z : G) : 0 ≤ point f χ j m t z := by
  apply div_nonneg _ (N_nn _)
  apply sub_nonneg.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hc z)).trans (hf.2.1 z)

lemma twisted_sum (X : ℝ) (f χ : Fn) (j : ℕ) (m : ℤ) (t : ℝ) :
    B2.twistLoss X f j χ m t =
      (∑ z ∈ disk X, if Prime z then point f χ j m t z else 0) / 4 := by
  change (∑' z : G, if Prime z ∧ N z ≤ X then point f χ j m t z else 0) / 4 = _
  rw [tsum_eq_sum (s:=disk X)]
  · congr 1
    exact sum_congr rfl (fun z hz => by simp only [mem_disk.mp hz,and_true])
  exact fun z hz => ite_eq_right fun h => hz (mem_disk.mpr h.2)

lemma twist_mono {X Y : ℝ} (hxy : X ≤ Y) {f χ : Fn} (hf : B f)
    (hc : ∀ z, ‖χ z‖ ≤ 1) (j : ℕ) (m : ℤ) (t : ℝ) :
    B2.twistLoss X f j χ m t ≤ B2.twistLoss Y f j χ m t := by
  rw [twisted_sum,twisted_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum_of_subset_of_nonneg (fun z hz => mem_disk.mpr ((mem_disk.mp hz).trans hxy))
    (fun z _ _ => by split; exact point_nn hf hc j m t z; exact le_rfl)

lemma loss_extend {X Y Q M Q' M' : ℝ} (hxy : X ≤ Y) (hq : 1 ≤ Q') (hm : 0 ≤ M')
    (hQ : Q' ≤ Q) (hM : M' ≤ M) {f : Fn} (hf : B f) (j : ℕ)
    (hd : 0 < D X Q M M f j) :
    D X Q M M f j ≤ D Y Q' M' M' f j := by
  have hb : BddBelow (losses X Q M M f j) := by
    by_contra h
    rw [D,Real.sInf_of_not_bddBelow h] at hd
    exact lt_irrefl _ hd
  apply le_csInf
  · refine ⟨_,1,(fun _ => 1),0,0,by simp,by simpa,by simpa,by simpa,
      fun _ _ _ => rfl, fun _ _ => by simp, fun z hz => ?_,fun u _ => by simp,rfl⟩
    exact (hz isCoprime_one_right).elim
  rintro s ⟨q,χ,m,t,h1,h2,h3,h4,hp,hc,hz,hu,rfl⟩
  have hq0 : q ≠ 0 := by intro h; norm_num [h] at h1
  apply le_trans _ (twist_mono hxy hf (char_norm hq0 hp hc) j m t)
  exact csInf_le hb ⟨q,χ,m,t,h1,h2.trans hQ,h3.trans hM,h4.trans hM,hp,hc,hz,hu,rfl⟩

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

structure Shape (X L Y H : ℝ) : Prop where
  hl : 1000 ≤ L
  xy : X ≤ Y
  cover : Y ≤ X * H
  big : exp (minLog L) ≤ H
  top : H ≤ exp (2*L)

def width (L Y H : ℝ) := 2*L^30*√Y/√H+10*log Y

namespace Shape
variable {X L Y H : ℝ} (s : Shape X L Y H)
include s

lemma pos : 0 < H := (exp_pos _).trans_le s.big
lemma hL : 1 ≤ L := by linarith [s.hl]
lemma le_Y (hx : exp (L^200000/2) ≤ X) : H ≤ Y := by
  have he := sqrt_room s.hl hx
  have hh := (exp_pos _).le.trans hx
  have h0 : 1 ≤ √X := (one_le_exp (by linarith [s.hl])).trans he
  apply (s.top.trans (exp_le_exp.mpr (by linarith [s.hl] : 2*L ≤ 500*L))).trans
  exact he.trans ((le_trans (le_self_pow₀ h0 (by decide : 2 ≠ 0)) (sq_sqrt hh).le).trans s.xy)

lemma log_Y (hx : 3 ≤ X) (hscale : L^200000 ≤ log X) : log Y ≤ 2 * log X := by
  have hx0 : 0 < X := by linarith
  have hy0 := hx0.trans_le s.xy
  have hu := s.cover.trans (mul_le_mul_of_nonneg_left s.top hx0.le)
  have he := log_le_log hy0 hu
  rw [log_mul hx0.ne' (exp_pos _).ne',log_exp] at he
  have h2 := (pow_le_pow_right₀ s.hL (show 2 ≤ 200000 by decide)).trans hscale
  linarith [show 2*L ≤ L^2 by nlinarith [s.hl]]

lemma window_width (hx : 3 ≤ X) (hscale : L^200000 ≤ log X) :
    width L Y H ≤ 4*L^30*√X + 20*log X := by
  have hx0 : 0 < X := by linarith
  have h := sqrt_le_sqrt s.cover
  rw [sqrt_mul hx0.le] at h
  have hh : √Y / √H ≤ √X := (div_le_iff₀ (sqrt_pos.mpr s.pos)).mpr h
  have hb : 2*L^30*(√Y/√H) ≤ 2*L^30*√X :=
    mul_le_mul_of_nonneg_left hh (by positivity)
  rw [width,mul_div_assoc]
  linarith [s.log_Y hx hscale,show 0 ≤ L^30*√X by positivity]

lemma Y_scale (hx : L^200000 ≤ log X) (h : 3 ≤ X) :
    L ≤ log Y ^ (1/100000 : ℝ) := by
  have hy0 := (show 0 < X by linarith).trans_le s.xy
  have he := (pow_le_pow_right₀ s.hL (show 100000 ≤ 200000 by decide)).trans
    (hx.trans (log_le_log (by linarith : 0 < X) s.xy))
  have h1 := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans s.hL) _) he
    (by norm_num : (0:ℝ) ≤ 1/100000)
  rw [← Real.rpow_natCast_mul (zero_le_one.trans s.hL)] at h1
  norm_num at h1
  exact h1

lemma distance {f g : Fn} {j : ℕ} {η q : G} (t : GaussDisk.Data X L f g j η q)
    (γ : ℂ) : 40*log L ≤ D Y (if γ = 0 then 1 else L^4)
      (width L Y H) (width L Y H) f j := by
  have hL := s.hL
  have hx := t.hx
  have hy := log_nonneg (show 1 ≤ Y by linarith [s.xy])
  have h1 := one_le_pow₀ hL (n := 4)
  have hs := log_scale hx t.large t.scale
  have hd := lt_of_lt_of_le (by have := Real.log_pos t.large; positivity : 0 < 40*log L) t.sep
  have hm : 0 ≤ width L Y H := by unfold width; positivity
  exact t.sep.trans (loss_extend s.xy (by split <;> first | exact h1 | exact le_rfl) hm
    (by split <;> first | exact h1 | exact le_rfl) (s.window_width hx hs) t.hf j hd)

end Shape
end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

open MeasureTheory

def modulate (f : Fn) (θ : ℂ) : Fn := fun n => f n * e θ n
lemma mod_norm (f : Fn) (θ : ℂ) (n : G) : ‖modulate f θ n‖ = ‖f n‖ := by
  rw [modulate,norm_mul,e_norm,mul_one]

def Boxes (C L Y H : ℝ) (f : Fn) :=
  ∀ γ : ℂ, (∫ x in centers Y, ‖chunk Y H (modulate f γ) x‖) ≤
    π * Y * C * gain L (-91/100) * H

lemma local_poly (Y H : ℝ) (f : Fn) (γ θ : ℂ) (x : ℂ) :
    poly (view Y H x) id (modulate f θ) γ = chunk Y H (modulate f (θ+γ)) x := by
  exact sum_congr rfl fun n _ => by simp only [id_eq,modulate,e_freq,mul_assoc]

theorem eventually_boxes :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ X Y H : ℝ, Shape X L Y H →
      ∀ (f g : Fn) (j : ℕ) (η q : G), GaussDisk.Data X L f g j η q →
      Boxes C L Y H f := by
  obtain ⟨C,L₀,hC,hL,h⟩ := Conjectures.Goldbach.Ogp04BoxesMain patch patch_bounded
    patch_meas patch_vol boundary
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hl
  intro X Y H s f g j η q t γ
  have hs := log_scale t.hx t.large t.scale
  have hy : 3 ≤ Y := t.hx.trans s.xy
  have hd := s.le_Y (X_cover t)
  have hd' : exp (L^(0.995:ℝ)) ≤ H := by
    rw [show (0.995:ℝ) = 199/200 by norm_num]
    exact s.big
  have hb := h Y L H f j γ hy t.hf t.hu hl (s.Y_scale hs t.hx) hd' hd (s.distance t γ)
  have hp := zero_lt_one.trans_le s.hL
  rw [gain_eq hp,show (-91/100:ℝ) = -0.91 by norm_num,← div_le_iff₀ s.pos,← integral_div]
  apply le_trans _ hb
  apply le_of_eq
  apply setIntegral_congr_fun (centers_meas Y)
  intro x hx
  change ‖chunk Y H (modulate f γ) x‖ / H =
    ‖(∑' n : G, if (ι n - x) / ((√H:ℝ):ℂ) ∈ patch then modulate f γ n else 0) / (H:ℂ)‖
  rw [chunk_tsum s.pos hd _ hx,norm_div,Complex.norm_real,Real.norm_of_nonneg s.pos.le]

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

open MeasureTheory

lemma integrated {C L Y H : ℝ} {f r : Fn} (hb : Boxes C L Y H f) (hy : 0 ≤ Y)
    {ι : Type} [Fintype ι] (γ : ι → ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (B : ℝ) (h : ∀ x, ‖chunk Y H r x‖ ≤ B + ∑ i, w i * ‖chunk Y H (modulate f (γ i)) x‖) :
    ‖∫ x in centers Y, chunk Y H r x‖ ≤
      π*Y*B + (∑ i, w i)*(π * Y * C * gain L (-91/100) * H) := by
    let μ := volume.restrict (centers Y)
    let F (i : ι) (x : ℂ) := w i * ‖chunk Y H (modulate f (γ i)) x‖
    have hi (i) : Integrable (F i) μ :=
      Integrable.const_mul (chunk_integrable Y H (modulate f (γ i))).norm (w i)
    have hs : Integrable (fun x => ∑ i, F i x) μ := integrable_finsetSum _ (fun i _ => hi i)
    have hc : Integrable (fun _ => B) μ := integrableOn_const (centers_finite Y)
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono (chunk_integrable Y H r).norm (hc.add hs) h).trans
    change (∫ x, B + ∑ i, F i x ∂μ) ≤ _
    rw [integral_add hc hs,integral_finsetSum (f:=F) _ (fun i _ => hi i)]
    have he : (∫ _x, B ∂μ) = π*Y*B := by
      rw [show μ = volume.restrict (centers Y) from rfl,setIntegral_const,centers_area hy,smul_eq_mul]
    rw [he,sum_mul]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i _
    unfold F
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb (γ i)) (hw i)

lemma local_mean {C L Y H : ℝ} {f g a : Fn} {k d : G}
    (hd : d ≠ 0) [Fintype (GMod d)] (hgrid : 64 * gain L (1/100) * Y < N d)
    (θ : ℂ) (t : Boxes C L Y H f) (hf : B f) (hg : B g)
    (hK : N k ≤ gain L (1/100)) {S : Finset G} (hr : Rough L H S a) (hy : H ≤ Y) :
    ‖∫ x in centers Y, chunk Y H (integrand S k a (modulate f θ) g) x‖ ≤
      π * Y * (940*H*gain L (-26/25)) + (∑ u : GMod d, kernel S a k L H u) *
        (π * Y * C * gain L (-91/100) * H) := by
  have he (x) : ‖chunk Y H (integrand S k a (modulate f θ) g) x‖ ≤
      940 * H * gain L (-26/25) + ∑ u : GMod d, kernel S a k L H u *
        ‖chunk Y H (modulate f (θ+freq u)) x‖ := by
    rw [chunk, rearrange]
    have hc := local_gain hr (view_local hr.pos hy x) hK
      (f:=modulate f θ) (fun n => by rw [mod_norm]; exact hf.2.1 n) hg.2.1 hd hgrid
    simp_rw [local_poly] at hc
    exact hc
  exact integrated t (hr.pos.le.trans hy) (fun u : GMod d => θ+freq u)
    (kernel S a k L H) (kernel_nn S a k L hr.pos) _ he

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

open MeasureTheory

lemma rim_room {Y L H : ℝ} (hl : 1000 ≤ L) (hh : 1 ≤ H) (hu : H ≤ exp (2*L))
    (hy : exp (L^200000/2) ≤ Y) :
    √H * √Y ≤ Y * gain L (-26/25) := by
  have h1 := (exp_pos _).le.trans hy
  have h2 : √H ≤ H := (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith⟩
  have h3 : exp (2*L) ≤ exp (500*L)*gain L (-26/25) := by
    rw [gain,← exp_add,exp_le_exp]
    linarith [log_le_self (by linarith : 0 ≤ L)]
  have h4 := (h2.trans (hu.trans h3)).trans (mul_le_mul_of_nonneg_right (sqrt_room hl hy)
    (gain_pos _ _).le)
  apply (mul_le_mul_of_nonneg_right h4 (sqrt_nonneg _)).trans
  rw [mul_right_comm,Real.mul_self_sqrt h1]

lemma short_cost {L Y H C : ℝ} (hl : 1 ≤ L) (hy : 0 ≤ Y) (hh : 0 ≤ H)
    (hc : 0 < C) (hr : √H*√Y ≤ Y*gain L (-26/25)) :
    130*√H*√Y*(2*H*141) + (π*Y*(940*H*gain L (-26/25)) +
      15040000000 * gain L (-11/25) * (π*Y*C*gain L (-91/100)*H)) ≤
    H * ((36660 + π*940 + 15040000000*π*C) * Y * gain L (-26/25)) := by
  have hb : gain L (-11/25)*gain L (-91/100) ≤ gain L (-26/25) := by
    rw [gain_add]
    exact gain_le hl (by norm_num)
  have he := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 15040000000*π*C*Y*H)
  have he' := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 36660*H)
  linarith only [he,he']

theorem short_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ X Y H : ℝ, Shape X L Y H →
      ∀ (f g : Fn) (j : ℕ) (k q : G), GaussDisk.Data X L f g j k q →
      ∀ (S : Finset G) (a : Fn), Rough L H S a → ∀ θ : ℂ,
      ‖localSum S (disk Y) k a (modulate f θ) g‖ ≤ C * Y * gain L (-26/25) := by
  obtain ⟨C,hC,hb⟩ := eventually_boxes
  refine ⟨36660 + π*940 + 15040000000*π*C,by positivity,?_⟩
  filter_upwards [hb,kernel_mass] with L hb hm
  intro X Y H s f g j k q t S a r θ
  have hx := (X_cover t).trans s.xy
  have hp := (exp_pos _).le.trans hx
  have hHY := s.le_Y (X_cover t)
  have hK : N k ≤ gain L (1/100) := by
    rw [gain_eq (zero_lt_one.trans t.large)]
    exact t.eta2
  obtain ⟨d,hd,hd'⟩ := large_mod (64 * gain L (1/100)*Y)
  letI := fintypeGMod hd
  have hd2 : 48 * gain L (1/100)*H < N d := by
    apply lt_of_le_of_lt _ hd'
    have := gain_pos L (1/100)
    have := s.pos
    gcongr; norm_num
  have hker := hm H S a r k (eta_le t).1 hK d hd hd2
  have hi := local_mean hd hd' θ (hb X Y H s f g j k q t) t.hf t.hg hK r hHY
  have he := chunk_error r.one hHY _ (by norm_num : (0:ℝ) ≤ 141)
    (integrand_bound r k (f:=modulate f θ) (fun n => by rw [mod_norm]; exact t.hf.2.1 _)
      t.hg.2.1)
  rw [rearrange,norm_sub_rev] at he
  have hY := gain_pos L (-91/100)
  have hH := s.pos
  have ht := hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hker
    (by positivity : 0 ≤ π*Y*C*gain L (-91/100)*H)))
  apply le_of_mul_le_mul_left _ hH
  conv_lhs => lhs; rw [← Real.norm_of_nonneg hH.le,← Complex.norm_real]
  rw [← norm_mul]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he ht).trans
    (short_cost s.hL hp hH.le hC (rim_room s.hl r.one s.top hx)))

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

def twist (a : Fn) (β : G) (θ : ℂ) : Fn :=
  fun z => a z * e θ (-(β*z))

lemma twist_norm (a : Fn) (β : G) (θ : ℂ) (z : G) : ‖twist a β θ z‖ = ‖a z‖ := by
  rw [twist,norm_mul,e_norm,mul_one]

lemma scale_bound {q : G} (hq : q ≠ 0) [Fintype (GMod q)] {z : ℂ} (w : GMod q → ℂ)
    (he : (N q:ℂ)*z = ∑ u, w u) {C : ℝ} (hb : ∀ u, ‖w u‖ ≤ C) : ‖z‖ ≤ C := by
  have h0 := N_pos hq
  apply le_of_mul_le_mul_left _ h0
  have hh : N q * ‖z‖ = ‖(N q:ℂ) * z‖ := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h0.le]
  rw [hh,he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun u _ => hb u)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,card_gMod hq,N_nat]

lemma res_sum {q : G} (hq : q ≠ 0) [Fintype (GMod q)] (x : G) (v : ℂ) :
    (N q : ℂ) * (if q ∣ x then v else 0) =
      ∑ u : GMod q, e (freq u) x * v := by
  rw [← sum_mul,complete hq]
  split_ifs <;> simp

lemma corr_filtered (Y : ℝ) (f g : Fn) (k q β : G) :
    corr Y f g k q β =
      ∑ v ∈ disk Y, if q ∣ v-β then f v * g (v+k) else 0 := by
  rw [corr,coset,sum_filter]

def mixed (Y : ℝ) (S : Finset G) (a f g : Fn) (k q β : G) :=
  ∑ z ∈ S, a z * corr Y f g (k*z) q (β*z)

lemma mixed_freq {q : G} (hq : q ≠ 0) [Fintype (GMod q)] (Y : ℝ)
    (S : Finset G) (a f g : Fn) (k β : G) :
    (N q : ℂ) * mixed Y S a f g k q β =
      ∑ u : GMod q, localSum S (disk Y) k (twist a β (freq u)) (modulate f (freq u)) g := by
  unfold mixed localSum
  rw [mul_sum,sum_comm (s:=univ)]
  apply sum_congr rfl
  intro z _
  rw [corr_filtered,mul_left_comm (N q:ℂ),mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro v _
  rw [res_sum hq,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [sub_eq_add_neg,e_add,twist,modulate]
  ring

theorem mixed_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ X Y H : ℝ, Shape X L Y H →
      ∀ (f g : Fn) (j : ℕ) (k q β : G), GaussDisk.Data X L f g j k q →
      ∀ (S : Finset G) (a : Fn), Rough L H S a →
      ‖mixed Y S a f g k q β‖ ≤ C * Y * gain L (-26/25) := by
  obtain ⟨C,hC,hb⟩ := short_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with L ht
  intro X Y H s f g j k q β t S a r
  letI := fintypeGMod t.mod0
  apply scale_bound t.mod0 _ (mixed_freq t.mod0 Y S a f g k β)
  intro u
  exact ht X Y H s f g j k q t S (twist a β (freq u))
    ⟨r.hL,r.hd,r.hu,r.hs,r.hr,fun n hn => by rw [twist_norm]; exact r.ha n hn⟩ (freq u)
