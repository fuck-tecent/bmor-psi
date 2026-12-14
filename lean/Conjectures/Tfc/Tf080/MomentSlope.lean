import Conjectures.Tfc.Tf080.PotBase

namespace TF080
noncomputable section
open Real Set Filter Topology

def primitive (b : Bool) (e t x : ℝ) :=
  if b then (x^(2+t*e)-x^(2-e))/e else x^(2-e)
def grad (b : Bool) (e t x : ℝ) :=
  if b then ((2+t*e)*x^(1+t*e)-(2-e)*x^(1-e))/e else (2-e)*x^(1-e)
def endGrad (b : Bool) (x : ℝ) := if b then x*(2*log x+1) else 2*x

lemma derivPrim (b : Bool) (e t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive b e t) (grad b e t x) x := by
  have h := Real.hasDerivAt_rpow_const (p:=2-e) (Or.inl hx.ne')
  have h' := Real.hasDerivAt_rpow_const (p:=2+t*e) (Or.inl hx.ne')
  rw [show 2-e-1=1-e by ring] at h
  rw [show 2+t*e-1=1+t*e by ring] at h'
  cases b
  · exact h
  · exact (h'.sub h).div_const _

lemma gradMiddle (b : Bool) (e t : ℝ) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    ∃ z ∈ Icc (min x y) (max x y),
      primitive b e t x - primitive b e t y = grad b e t z * (x-y) := by
  have h (u v : ℝ) (hu : 0<u) (huv : u<v) :
      ∃ z ∈ Icc u v, primitive b e t v - primitive b e t u = grad b e t z * (v-u) := by
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (primitive b e t) (grad b e t) huv
      (fun _ h => (derivPrim b e t (hu.trans_le h.1)).continuousAt.continuousWithinAt)
      (fun _ h => derivPrim b e t (hu.trans h.1))
    exact ⟨z,Ioo_subset_Icc_self hz, by rw [hz',div_mul_cancel₀ _ (sub_pos.mpr huv).ne']⟩
  rcases lt_trichotomy y x with hxy|hxy|hxy
  · rw [min_eq_right hxy.le,max_eq_left hxy.le]
    exact h y x hy hxy
  · subst x
    exact ⟨y, by simp,by simp⟩
  · rw [min_eq_left hxy.le,max_eq_right hxy.le]
    obtain ⟨z,hz,hh⟩ := h x y hx hxy
    exact ⟨z,hz,by linarith only [hh]⟩

private lemma first {e w : ℕ → ℝ} {W : ℝ}
    (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 W)) :
    Tendsto (fun n => (exp (e n*w n)-1)/e n) atTop (𝓝 W) := by
  have h := he0.mul hw
  rw [zero_mul] at h
  have h0 := he0.mul (hw.pow 2)
  rw [zero_mul] at h0
  have z : Tendsto (fun n => (exp (e n*w n)-1-e n*w n)/e n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ h0
    filter_upwards [h.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)|<1))] with n hn
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (he n),div_le_iff₀ (he n)]
    exact (abs_exp_sub_one_sub_id_le (le_of_lt hn)).trans_eq (by ring)
  rw [←zero_add W]
  apply (z.add hw).congr'
  filter_upwards with n
  have := he n
  field_simp
  ring

lemma gradLimit (b : Bool) {e t z : ℕ → ℝ} {x : ℝ}
    (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 0)) (hz : ∀ n, 0<z n) (hx : 0<x)
    (h : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => grad b (e n) (t n) (z n)) atTop (𝓝 (endGrad b x)) := by
  have hl := h.log hx.ne'
  have hm := first he he0 hl.neg
  have hp := first he he0 (ht.mul hl)
  have h1 := h.rpow ((tendsto_const_nhds (x:=(1:ℝ))).sub he0) (Or.inl hx.ne')
  have h2 := h.rpow ((tendsto_const_nhds (x:=(1:ℝ))).add (ht.mul he0)) (Or.inl hx.ne')
  simp only [sub_zero,zero_mul,add_zero,rpow_one] at h1 h2 hp
  cases b
  · exact (show Tendsto _ _ (𝓝 (2*x)) by simpa [grad] using
      ((tendsto_const_nhds (x:=(2:ℝ))).sub he0).mul h1)
  · have v := (((h.mul (hp.sub hm)).const_mul 2).add (ht.mul h2)).add h1
    rw [show 2*(x*(0 - -log x))+0*x+x = endGrad true x by simp [endGrad];ring] at v
    apply v.congr'
    filter_upwards with n
    simp only [grad,ite_true, rpow_add (hz n) 1, rpow_one,
      show (1:ℝ)-e n = 1+ -e n by ring]
    rw [rpow_def_of_pos (hz n) (-e n),rpow_def_of_pos (hz n) (t n*e n),
      show log (z n)* -e n=e n * -log (z n) by ring,
      show log (z n)*(t n*e n)=e n*(t n*log (z n)) by ring]
    have := he n
    field_simp
    ring

end
end TF080
