import Conjectures.Erdos.P364.Fields
import Conjectures.Erdos.P364.Height
import Conjectures.Erdos.P364.IntegralRows
import Conjectures.Erdos.P364.Weights
import Mathlib.Algebra.Order.BigOperators.Expect

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Projectors.lean -/
section
namespace BealWork.Cover
open BealWork.Triples
open scoped ComplexConjugate
noncomputable section

def upper (t : ℂ) : ℝ := ‖t‖^2/(‖t‖^2+1)
def lower (t : ℂ) : ℝ := 1/(‖t‖^2+1)
def side (t : ℂ) : ℂ := t/((‖t‖^2+1:ℝ):ℂ)

lemma diag_sum (t : ℂ) : upper t + lower t = 1 := by
  unfold upper lower
  rw [← add_div,div_self (by positivity)]

lemma diag_exchange {t : ℂ} (ht : t ≠ 0) : upper (conj t)⁻¹ = lower t := by
  simp only [upper,lower,norm_inv,RCLike.norm_conj,inv_pow]
  have h : 0 < ‖t‖ := norm_pos_iff.mpr ht
  field_simp
  ring

lemma side_rotate {r : ℂ} (hr : ‖r‖ = 1) (t : ℂ) : side (r*t) = r*side t := by
  simp [side,hr,mul_div_assoc]

lemma side_norm {t : ℂ} {n : ℕ} (p : Point Complex.I n t) :
    ‖side t‖ = 1/(modulus n + (modulus n)⁻¹) := by
  unfold side
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hm := modulus_pos (n:ℝ)
  rcases p.norm_or_inv with he|he <;> rw [he] <;> field_simp
  ring

variable {G : Type*} [Fintype G] (t : G → ℂ)

def diagTop (t : G → ℂ) := 2 / (Fintype.card G : ℝ) * ∑ g, upper (t g)
def diagBot (t : G → ℂ) := 2 / (Fintype.card G : ℝ) * ∑ g, lower (t g)
def off (t : G → ℂ) := 2 / (Fintype.card G : ℂ) * ∑ g, side (t g)

theorem frame_diagonals [Nonempty G] (hn : ∀ g, t g ≠ 0)
    (he : ∃ e : Equiv.Perm G, ∀ g, t (e g) = (conj (t g))⁻¹) :
    diagTop t = 1 ∧ diagBot t = 1 := by
  obtain ⟨e,he⟩ := he
  have h : ∑ g, upper (t g) = ∑ g, lower (t g) := by
    rw [← Equiv.sum_comp e (fun g => upper (t g))]
    exact Finset.sum_congr rfl fun g _ => by rw [he,diag_exchange (hn g)]
  have h2 : ∑ g, upper (t g) + ∑ g, lower (t g) = (Fintype.card G:ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp [diag_sum]
  have hp : 0 < (Fintype.card G:ℝ) := by positivity
  have hv : 2*(∑ g, lower (t g)) = (Fintype.card G:ℝ) := by linarith
  unfold diagTop diagBot
  rw [h,div_mul_eq_mul_div,hv,div_self hp.ne']
  exact ⟨rfl,rfl⟩

theorem frame_off_zero
    (hr : ∃ (r : ℂ) (e : Equiv.Perm G), r ≠ 1 ∧ ‖r‖ = 1 ∧ ∀ g, t (e g) = r*t g) :
    off t = 0 := by
  obtain ⟨r,e,h1,h2,h3⟩ := hr
  have he : (∑ g, side (t g)) = r * ∑ g, side (t g) := by
    conv => lhs; rw [← Equiv.sum_comp e (fun g => side (t g))]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [h3,side_rotate h2]
  have h0 : (1-r) * ∑ g, side (t g) = 0 := by rw [sub_mul,one_mul,sub_eq_zero]; exact he
  rw [off,(mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr h1.symm),mul_zero]

theorem frame_off_bound [Nonempty G] {n : ℕ} (hp : ∀ g, Point Complex.I n (t g)) :
    ‖off t‖ ≤ 2 / modulus n := by
  have hm := modulus_pos (n:ℝ)
  have hc : 0 < (Fintype.card G:ℝ) := by positivity
  rw [off,norm_mul,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,Complex.norm_natCast]
  calc
    _ ≤ 2 / (Fintype.card G:ℝ) * ∑ g, ‖side (t g)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = 2 / (modulus n + (modulus n)⁻¹) := by
      simp_rw [fun g => side_norm (hp g)]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hm (by simp [hm.le])

end
end BealWork.Cover
end

/- Metric.lean -/
section
namespace BealWork.Cover
open Filter Topology Real
open scoped ComplexConjugate
noncomputable section

structure Metric where
  a : ℝ
  d : ℝ
  b : ℂ

namespace Metric

def det (Q : Metric) := Q.a*Q.d - ‖Q.b‖^2
def adj (Q : Metric) (x y : ℂ) :=
  Q.d*‖x‖^2 + Q.a*‖y‖^2 - 2 * (conj x * Q.b * y).re
def volume (Q : Metric) := log Q.det / 2
def fee (Q : Metric) (x y : ℂ) := log (Q.adj x y) / 2 - log Q.det / 4
def rescale (Q : Metric) (c : ℝ) : Metric := ⟨c*Q.a,c*Q.d,c*Q.b⟩
def limit (b : ℂ) : Metric := ⟨1,1,b⟩

lemma det_rescale (Q : Metric) (c : ℝ) : (Q.rescale c).det = c^2 * Q.det := by
  simp only [det,rescale,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma adj_rescale (Q : Metric) (x y : ℂ) (c : ℝ) :
    (Q.rescale c).adj x y = c * Q.adj x y := by
  simp only [adj,rescale,show conj x * (c * Q.b) * y = (c:ℂ) * (conj x * Q.b * y) by ring,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

lemma fee_rescale (Q : Metric) (x y : ℂ) {c : ℝ} (hc : 0 < c)
    (hd : Q.det ≠ 0) (ha : Q.adj x y ≠ 0) :
    (Q.rescale c).fee x y = Q.fee x y := by
  rw [fee,fee,det_rescale,adj_rescale,log_mul hc.ne' ha,log_mul (by positivity) hd,log_pow]
  norm_num
  ring

lemma volume_rescale (Q : Metric) {c : ℝ} (hc : 0 < c) (hd : Q.det ≠ 0) :
    (Q.rescale c).volume = Q.volume + log c := by
  rw [volume,volume,det_rescale,log_mul (by positivity) hd,log_pow]
  norm_num
  ring

variable {b x y : ℂ} {ε : ℝ}

lemma limit_det (b : ℂ) : (limit b).det = 1 - ‖b‖^2 := by simp [limit,det]

lemma limit_det_pos (hb : ‖b‖ ≤ ε) (he : ε ≤ 1/2) : 0 < (limit b).det := by
  rw [limit_det]
  have := norm_nonneg b
  nlinarith

lemma limit_volume (hb : ‖b‖ ≤ ε) (he : ε ≤ 1/2) : (limit b).volume ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply Real.log_nonpos (limit_det_pos hb he).le
  rw [limit_det]; exact sub_le_self _ (sq_nonneg _)

lemma cross_bound (b x y : ℂ) :
    |2 * (conj x*b*y).re| ≤ ‖b‖ * (‖x‖^2 + ‖y‖^2) := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (conj x*b*y))
    (by norm_num : (0:ℝ)≤2)).trans
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  nlinarith [mul_nonneg (norm_nonneg b) (sq_nonneg (‖x‖-‖y‖))]

lemma limit_adj_bounds (hb : ‖b‖ ≤ ε) (x y : ℂ) :
    (1-ε)*(‖x‖^2+‖y‖^2) ≤ (limit b).adj x y ∧
    (limit b).adj x y ≤ (1+ε)*(‖x‖^2+‖y‖^2) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((cross_bound b x y).trans
    (mul_le_mul_of_nonneg_right hb (by positivity)))
  simp only [adj,limit,one_mul]
  constructor <;> linarith

lemma limit_adj_pos (hb : ‖b‖ ≤ ε) (he : ε ≤ 1/2) (hxy : 0 < ‖x‖^2+‖y‖^2) :
    0 < (limit b).adj x y :=
  lt_of_lt_of_le (mul_pos (by linarith : 0 < 1-ε) hxy) (limit_adj_bounds hb x y).1

lemma neg_log_rate (h0 : 0 ≤ ε) (he : ε ≤ 1/2) : -log (1-ε) ≤ 2*ε := by
  have hp : 0 < 1-ε := by linarith
  rw [← log_inv]
  apply (log_le_sub_one_of_pos (inv_pos.mpr hp)).trans
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
  nlinarith

theorem limit_fee (hb : ‖b‖ ≤ ε) (he : ε ≤ 1/2) (hxy : 0 < ‖x‖^2+‖y‖^2) :
    (limit b).fee x y ≤ log (‖x‖^2+‖y‖^2)/2 + ε := by
  have h0 := (norm_nonneg b).trans hb
  have h1 : 0 < 1-ε := by linarith
  have h2 : 0 < 1+ε := by linarith
  have hd : (1-ε)*(1+ε) ≤ (limit b).det := by
    rw [limit_det]
    nlinarith [norm_nonneg b]
  have hl := Real.log_le_log (mul_pos h1 h2) hd
  have ha := Real.log_le_log (limit_adj_pos hb he hxy) (limit_adj_bounds hb x y).2
  rw [log_mul h1.ne' h2.ne'] at hl
  rw [log_mul h2.ne' hxy.ne'] at ha
  have hh := log_le_sub_one_of_pos h2
  unfold fee
  linarith [neg_log_rate h0 he]

structure Converges (Q : ℕ → Metric) (q : Metric) : Prop where
  a : Tendsto (fun m => (Q m).a) atTop (𝓝 q.a)
  d : Tendsto (fun m => (Q m).d) atTop (𝓝 q.d)
  b : Tendsto (fun m => (Q m).b) atTop (𝓝 q.b)

variable {Q : ℕ → Metric} {q : Metric}

lemma Converges.det (h : Converges Q q) : Tendsto (fun m => (Q m).det) atTop (𝓝 q.det) :=
  (h.a.mul h.d).sub (h.b.norm.pow 2)

lemma Converges.adj (h : Converges Q q) (x y : ℂ) :
    Tendsto (fun m => (Q m).adj x y) atTop (𝓝 (q.adj x y)) :=
  ((h.d.mul_const _).add (h.a.mul_const _)).sub
    (((Complex.continuous_re.tendsto _).comp ((h.b.const_mul (conj x)).mul_const y)).const_mul _)

lemma Converges.volume (h : Converges Q q) (hd : 0 < q.det) :
    Tendsto (fun m => (Q m).volume) atTop (𝓝 q.volume) := (h.det.log hd.ne').div_const _

lemma Converges.fee (h : Converges Q q) (hd : 0 < q.det) (ha : 0 < q.adj x y) :
    Tendsto (fun m => (Q m).fee x y) atTop (𝓝 (q.fee x y)) :=
  (((h.adj x y).log ha.ne').div_const _).sub ((h.det.log hd.ne').div_const _)

end Metric
end
end BealWork.Cover
end

/- ArchFrame.lean -/
section
namespace BealWork.Cover
open BealWork.Triples Real
noncomputable section

variable {s i z : Ω} {n : ℕ}

lemma cover_exists (hn : 1 < n) : ∃ s i z : Ω, Axis s i ∧ Point i n z := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (3:Ω) (by decide : 0 < 2)
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Ω) (by decide : 0 < 2)
  obtain ⟨z,hz⟩ := point_exists i hi hn
  exact ⟨s,i,z,⟨hs,hi⟩,hz⟩

def err (n k : ℕ) : ℝ := if k = 12 then 0 else 2 / modulus n

def frameAt (h : Point i n z) (σ : pointField s i z →+* ℂ) (ε : ℝ) : Prop :=
  letI := Fintype.ofFinite (GroupE s i z)
  diagTop (ratio h σ) = 1 ∧ diagBot (ratio h σ) = 1 ∧ ‖off (ratio h σ)‖ ≤ ε

theorem arch_frame (a : Axis s i) (h : Point i n z) (σ : pointField s i z →+* ℂ) :
    frameAt h σ (err n (degree s i z)) := by
  let _ := Fintype.ofFinite (GroupE s i z)
  have hdiag := frame_diagonals (ratio h σ) (fun g => (ratio_point h σ g).ne)
    (ratio_conjugation a h σ)
  refine ⟨hdiag.1,hdiag.2,?_⟩
  unfold err
  split_ifs with hd
  · rw [frame_off_zero _ (ratio_rotation a h σ hd),norm_zero]
  exact frame_off_bound _ (ratio_point h σ)

lemma err_bounds (k : ℕ) (hn : 1 < n) (hr : Regular n) :
    0 ≤ err n k ∧ err n k ≤ 2 / modulus n ∧ (k = 12 → err n k = 0) ∧ err n k ≤ 1/2 := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 0 ≤ 2 / modulus n := div_nonneg (by norm_num) (modulus_pos _).le
  have h2 := modulus_error h0 hr.1
  unfold err
  split_ifs with hk
  · exact ⟨le_rfl,h1,fun _ => rfl,by norm_num⟩
  exact ⟨h1,le_rfl,fun e => (hk e).elim,h2⟩

def FrameInequality : Prop :=
  ∀ (s i z : Ω) (n : ℕ) (_ : Axis s i) (h : Point i n z), 4 ∣ n → Regular n →
    R/2 < margin n → thetaMin 8 ≤ -0.962 →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/2 →
    (∀ σ : pointField s i z →+* ℂ, frameAt h σ ε) →
    localTotal n ≤ R * (2*splitHeight n + log ((degree s i z:ℝ)/2) +
      log 8 + log 12 + 4*(-0.962)) + 2*ε*weightTotal n

theorem from_inequality (hi : FrameInequality) : FrameEstimate := by
  intro n hn hd hr hm ht
  obtain ⟨s,i,z,a,h⟩ := cover_exists hn
  obtain ⟨h1,h2,h3⟩ := degree_bounds a h
  obtain ⟨e1,e2,e3,e4⟩ := err_bounds (degree s i z) hn hr
  exact ⟨_,_,h1,h2,h3,e1,e2,e3,hi s i z n a h hd hr hm ht _ e1 e4 (arch_frame a h)⟩

end
end BealWork.Cover
end

/- GramLimit.lean -/
section
namespace BealWork.Cover
open Filter Topology Real
open scoped ComplexConjugate
noncomputable section

namespace Metric
variable {G : Type*} [Fintype G] {n : ℕ}

def normalized (n : ℕ) (P : Metric) (t : G → ℂ) (m : ℕ) : Metric :=
  ⟨(scaleSq n m)⁻¹ * P.a + 2/(Fintype.card G : ℝ) *
      ∑ g, ratioSq n (t g) m * upper (t g),
   (scaleSq n m)⁻¹ * P.d + 2/(Fintype.card G : ℝ) *
      ∑ g, ratioSq n (t g) m * lower (t g),
   ((scaleSq n m)⁻¹:ℝ) * P.b + 2/(Fintype.card G : ℂ) *
      ∑ g, (ratioSq n (t g) m:ℂ) * side (t g)⟩

lemma convergence_coord (P : ℝ) (t : G → ℂ) (u : ℂ → ℝ) (hn : 1 < n)
    (hp : ∀ g, Point Complex.I n (t g)) :
    Tendsto (fun m => (scaleSq n m)⁻¹ * P + 2/(Fintype.card G : ℝ) *
      ∑ g, ratioSq n (t g) m * u (t g)) atTop (𝓝 (2/(Fintype.card G : ℝ) * ∑ g, u (t g))) := by
  have hl : Tendsto (fun m => ∑ g, ratioSq n (t g) m * u (t g)) atTop (𝓝 (∑ g, u (t g))) := by
    refine tendsto_finsetSum _ fun g _ => ?_
    simpa using (hp g).ratioSq_tendsto.mul_const (u (t g))
  simpa using ((scale_inv_zero hn).mul_const P).add (hl.const_mul (2/(Fintype.card G : ℝ)))

lemma convergence (P : Metric) (t : G → ℂ) (hn : 1 < n) (hp : ∀ g, Point Complex.I n (t g))
    (ht : diagTop t = 1) (hb : diagBot t = 1) :
    Converges (normalized n P t) (limit (off t)) := by
  constructor
  · change Tendsto _ _ (𝓝 (1:ℝ))
    rw [← ht]
    exact convergence_coord _ _ _ hn hp
  · change Tendsto _ _ (𝓝 (1:ℝ))
    rw [← hb]
    exact convergence_coord _ _ _ hn hp
  have hl : Tendsto (fun m => ∑ g, (ratioSq n (t g) m:ℂ) * side (t g))
      atTop (𝓝 (∑ g, side (t g))) := by
    refine tendsto_finsetSum _ fun g _ => ?_
    simpa using (hp g).ratioSq_tendsto.ofReal.mul_const (side (t g))
  simpa only [normalized,limit,off,Complex.ofReal_zero,zero_mul,zero_add] using
    ((scale_inv_zero hn).ofReal.mul_const P.b).add (hl.const_mul (2/(Fintype.card G : ℂ)))

def outer (x y : ℂ) : Metric := ⟨‖x‖^2,‖y‖^2,x*conj y⟩
def splitOuter (s x y : ℂ) := outer (fstSplit s Complex.I x y) (sndSplit s Complex.I x y)

def idSplit (s : ℂ) : Metric :=
  let f := splitOuter s 1 0
  let g := splitOuter s 0 1
  ⟨f.a + g.a, f.d + g.d, f.b + g.b⟩

lemma outer_ratio (t c : ℂ) :
    outer (c*t) c = (Metric.mk (upper t) (lower t) (side t)).rescale (‖c‖^2*(‖t‖^2+1)) := by
  simp only [outer,upper,lower,side,rescale,norm_mul,mul_pow]
  congr 1
  · field_simp
  · field_simp
  · rw [show c*t*conj c = c*conj c*t by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn : ((‖t‖^2 + 1:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : ‖t‖^2+1 ≠ 0)
    rw [Complex.ofReal_mul]
    field_simp

lemma split_outer_ratio {s : ℂ} (a : Axis s Complex.I) (t c : ℂ) :
    splitOuter s (c*(t+1)) (c*(phase s Complex.I*t+phase s (-Complex.I))) =
      (Metric.mk (upper t) (lower t) (side t)).rescale (‖c‖^2*(‖t‖^2+1)) := by
  rw [mul_add c t,mul_one,
      show c*(phase s Complex.I*t+phase s (-Complex.I)) =
        phase s Complex.I*(c*t)+phase s (-Complex.I)*c by ring,
      splitOuter,fst_split_row a,snd_split_row a,outer_ratio]

def flagFee (Q : Metric) (s : ℂ) (j : ℕ) : ℝ :=
  Q.fee (fstSplit s Complex.I (flag s j).x (flag s j).y)
    (sndSplit s Complex.I (flag s j).x (flag s j).y)

lemma limit_flag_fee {b : ℂ} {ε : ℝ} (hb : ‖b‖ ≤ ε) (he : ε ≤ 1/2)
    {s : ℂ} (hs : s^2 = 3) (j : ℕ) :
    (limit b).flagFee s j ≤ log (flagEnergy s j)/2 + ε :=
  limit_fee hb he (flag_energy_pos hs j)

lemma Converges.flag_fee {Q : ℕ → Metric} {b : ℂ} (h : Converges Q (limit b))
    {ε : ℝ} (hb : ‖b‖ ≤ ε) (he : ε ≤ 1/2) {s : ℂ} (hs : s^2 = 3) (j : ℕ) :
    Tendsto (fun m => (Q m).flagFee s j) atTop (𝓝 ((limit b).flagFee s j)) :=
  h.fee (limit_det_pos hb he) (limit_adj_pos hb he (flag_energy_pos hs j))

end Metric
end
end BealWork.Cover
end

/- PhysicalGram.lean -/
section
namespace BealWork.Cover
open Real
noncomputable section
namespace Metric

variable {G : Type*} [Fintype G]
def graph (P : Metric) (A : G → Metric) (c : ℝ) : Metric :=
  ⟨P.a+c*∑ g, (A g).a, P.d+c*∑ g, (A g).d, P.b+(c:ℂ)*∑ g, (A g).b⟩

def projection (t : ℂ) : Metric := ⟨upper t, lower t, side t⟩
def graphOf (s : ℂ) (t : G → ℂ) (c : ℝ) (m : ℕ) : Metric :=
  graph (idSplit s) (fun g => (projection (t g)).rescale (rowEnergy (t g) m)) c

def normalizer (k : ℕ) (c : ℝ) : ℝ := 2/(k:ℝ)/c

lemma graph_scale (s : ℂ) (t : G → ℂ) {c : ℝ} (hc : 0 < c) (n m : ℕ) :
    (graphOf s t c m).rescale ((scaleSq n m)⁻¹ * normalizer (Fintype.card G) c) =
      normalized n ((idSplit s).rescale (normalizer (Fintype.card G) c)) t m := by
  simp only [graphOf,rescale,graph,projection,ratioSq,normalized,normalizer,
    Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  congr 1
  all_goals
    rw [mul_add,mul_assoc,add_right_inj,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    have hn := scaleSq_pos n m
    have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp

variable {s i z : Ω} {n : ℕ}

def actual (s i z : Ω) (σ : pointField s i z →+* ℂ) (c : ℝ) (m : ℕ) : Metric :=
  letI := Fintype.ofFinite (GroupE s i z)
  graph (idSplit (σ (realEntry s i z))) (fun τ : GroupE s i z =>
    splitOuter (σ (realEntry s i z)) (σ (τ (reprX s i z m))) (σ (τ (reprY s i z m)))) c

def scaled {n : ℕ} (s i z : Ω) (σ : pointField s i z →+* ℂ) (c : ℝ) (m : ℕ) : Metric :=
  (actual s i z σ c m).rescale ((scaleSq n m)⁻¹ * normalizer (degree s i z) c)

def averageSide (h : Point i n z) (σ : pointField s i z →+* ℂ) :=
  letI := Fintype.ofFinite (GroupE s i z)
  off (ratio h σ)

theorem scaled_converges (a : Axis s i) (h : Point i n z)
    (σ : pointField s i z →+* ℂ) {c : ℝ} (hc : 0 < c) {ε : ℝ} (ha : frameAt h σ ε) :
    Converges (scaled (n := n) s i z σ c) (limit (averageSide h σ)) := by
  let _ := Fintype.ofFinite (GroupE s i z)
  have he (m : ℕ) :
      actual s i z σ c m = graphOf (σ (realEntry s i z)) (ratio h σ) c m := by
    unfold actual graphOf
    apply congrArg (fun rows : GroupE s i z → Metric => graph _ rows c)
    funext τ
    rw [embeddedX h,embeddedY h,split_outer_ratio (complex_axis a σ)]
    rfl
  have hk : degree s i z = Fintype.card (GroupE s i z) := by
    rw [← Nat.card_eq_fintype_card,degree_card a h]
  have hs : scaled (n := n) s i z σ c =
      normalized n ((idSplit (σ (realEntry s i z))).rescale (normalizer (Fintype.card (GroupE s i z)) c))
        (ratio h σ) := by
    funext m
    rw [scaled,he,hk,graph_scale _ _ hc]
  rw [hs]
  exact convergence _ _ h.large (ratio_point h σ) ha.1 ha.2.1

end Metric
end
end BealWork.Cover
end

/- GraphCosts.lean -/
section
namespace BealWork.Cover
open Real Filter Topology BealWork.Triples BealWork.Weighted
open scoped BigOperators
noncomputable section
namespace Metric

variable {s i z : Ω} {n : ℕ} {ε : ℝ}

def coeff (k : ℕ) := exp (-(2*log 8/k))
def shift (k : ℕ) := log ((k:ℝ)/2)-2*log 8/k

lemma coeff_pos (k : ℕ) : 0 < coeff k := exp_pos _

lemma normalizer_pos {k : ℕ} (hk : 0 < k) : 0 < normalizer k (coeff k) := by
  unfold normalizer coeff
  positivity

lemma normalizer_log {k : ℕ} (hk : 0 < k) :
    log (normalizer k (coeff k)) = -shift k := by
  unfold normalizer coeff shift
  rw [log_div (by positivity) (by positivity), log_exp,
      log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  ring

lemma scale_pos (s i z : Ω) (n m : ℕ) :
    0 < (scaleSq n m)⁻¹ * normalizer (degree s i z) (coeff (degree s i z)) :=
  mul_pos (inv_pos.mpr (scaleSq_pos _ _)) (normalizer_pos (degree_pos _ _ _))

def j (s i z : Ω) (m : ℕ) :=
  𝔼 σ : pointField s i z →+* ℂ, (actual s i z σ (coeff (degree s i z)) m).volume
def S (s i z : Ω) (m l : ℕ) :=
  𝔼 σ : pointField s i z →+* ℂ, (actual s i z σ (coeff (degree s i z)) m).flagFee
    (σ (realEntry s i z)) l
def jInf (s : Ω) (h : Point i n z) :=
  𝔼 σ : pointField s i z →+* ℂ, (limit (averageSide h σ)).volume
def SInf (s : Ω) (h : Point i n z) (l : ℕ) :=
  𝔼 σ : pointField s i z →+* ℂ, (limit (averageSide h σ)).flagFee (σ (realEntry s i z)) l

variable (a : Axis s i) (h : Point i n z) (he : ε ≤ 1/2)
variable (ha : ∀ σ : pointField s i z →+* ℂ, frameAt h σ ε)

include a he ha in
lemma j_at (σ : pointField s i z →+* ℂ) :
    Tendsto (fun m => (actual s i z σ (coeff (degree s i z)) m).volume -
      log (scaleSq n m) - shift (degree s i z))
      atTop (𝓝 ((limit (averageSide h σ)).volume)) := by
  have hl := scaled_converges a h σ (coeff_pos (degree s i z)) (ha σ)
  have hd : 0 < (limit (averageSide h σ)).det := limit_det_pos (ha σ).2.2 he
  refine (hl.volume hd).congr' ?_
  filter_upwards [hl.det.eventually_ne hd.ne'] with m hm
  rw [scaled,det_rescale] at hm
  have hp := normalizer_pos (degree_pos s i z)
  rw [scaled,volume_rescale _ (scale_pos _ _ _ _ _) (right_ne_zero_of_mul hm),
    log_mul (inv_ne_zero (scaleSq_pos _ _).ne') hp.ne',log_inv,normalizer_log (degree_pos s i z)]
  ring

include a he ha in
lemma fee_at (σ : pointField s i z →+* ℂ) (l : ℕ) :
    Tendsto (fun m => (actual s i z σ (coeff (degree s i z)) m).flagFee (σ (realEntry s i z)) l)
      atTop (𝓝 ((limit (averageSide h σ)).flagFee (σ (realEntry s i z)) l)) := by
  have hl := scaled_converges a h σ (coeff_pos (degree s i z)) (ha σ)
  have hd : 0 < (limit (averageSide h σ)).det := limit_det_pos (ha σ).2.2 he
  have hb : ‖averageSide h σ‖ ≤ ε := (ha σ).2.2
  have hs := (complex_axis a σ).real_sq
  have hx := limit_adj_pos hb he (flag_energy_pos hs l)
  refine (hl.flag_fee hb he hs l).congr' ?_
  filter_upwards [hl.det.eventually_ne hd.ne', (hl.adj _ _).eventually_ne hx.ne'] with m hm hu
  rw [scaled,det_rescale] at hm
  rw [scaled,adj_rescale] at hu
  exact fee_rescale _ _ _ (scale_pos _ _ _ _ _) (right_ne_zero_of_mul hm) (right_ne_zero_of_mul hu)

include a he ha in
theorem j_limit :
    Tendsto (fun m => j s i z m - log (scaleSq n m) - shift (degree s i z))
      atTop (𝓝 (jInf s h)) := by
  have hl := expect_converges (fun σ => j_at a h he ha σ)
  simpa only [j,jInf,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] using hl

include a he ha in
theorem S_limit (l : ℕ) : Tendsto (fun m => S s i z m l) atTop (𝓝 (SInf s h l)) :=
  expect_converges (fun σ => fee_at a h he ha σ l)

include he ha in
theorem j_upper : jInf s h ≤ 0 :=
  Finset.expect_le Finset.univ_nonempty fun σ _ => limit_volume (ha σ).2.2 he

include a he ha in
theorem S_upper (l : ℕ) : SInf s h l ≤ log 2 / 2 + ε := by
  calc
    _ ≤ 𝔼 σ : pointField s i z →+* ℂ, (log (flagEnergy (σ (realEntry s i z)) l)/2 + ε) :=
      Finset.expect_le_expect (fun σ _ =>
        limit_flag_fee (ha σ).2.2 he (complex_axis a σ).real_sq l)
    _ = _ := by
      rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
        Finset.expect_eq_sum_div_card,flag_height_sum (entry_sq a z),Finset.card_univ]
      have hc : 0 < (Fintype.card (pointField s i z →+* ℂ):ℝ) := by positivity
      field_simp

include a he ha in
theorem height_limit :
    Tendsto (fun m => j s i z m - 2 * wsum (delta s i z m) + 2*log 8/degree s i z)
      atTop (𝓝 (jInf s h + 2*splitHeight n + log ((degree s i z:ℝ)/2))) := by
  have hl := ((j_limit a h he ha).sub ((delta_limit a h).const_mul 2)).add_const
    (log ((degree s i z:ℝ)/2))
  rw [mul_neg,sub_neg_eq_add] at hl
  refine hl.congr fun m => ?_
  unfold shift
  ring

end Metric
end
end BealWork.Cover
end

/- Passage.lean -/
section
namespace BealWork.Cover
open Filter Topology Real BealWork.Weighted BealWork.Triples
open OAI.NumberTheory.Transcendence.Arith
noncomputable section

variable {E : Type*} [Field E] [NumberField E]
variable {s i z : Ω} {n : ℕ} {ε : ℝ}

def penalty (n : ℕ) (l : FinPlace E → ℕ) (f : ℕ → ℝ) (v : FinPlace E) : ℝ :=
  2 * charge n v.resPrime.val * f (l v)

lemma penalty_total (n : ℕ) (l : FinPlace E → ℕ) (f : ℕ → ℝ) :
    Total (penalty n l f) (wsum (penalty n l f)) := by
  apply total_wsum'
  filter_upwards [(charge_total (E := E) n).eventually] with p hp
  simp [penalty,hp]

lemma penalty_limit (n : ℕ) (l : FinPlace E → ℕ) {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ j, Tendsto (fun m => f m j) atTop (𝓝 (g j))) :
    Tendsto (fun m => wsum (penalty n l (f m))) atTop (𝓝 (wsum (penalty n l g))) := by
  refine tendsto_wsum (fun v => (h (l v)).const_mul _) ?_
  filter_upwards [(charge_total (E := E) n).eventually] with p hp
  simp [penalty,hp]

lemma penalty_upper (n : ℕ) (l : FinPlace E → ℕ) {f : ℕ → ℝ}
    (h : ∀ j, f j ≤ log 2 / 2 + ε) :
    wsum (penalty n l f) ≤ (log 2 + 2*ε) * weightTotal n := by
  apply (penalty_total n l f).le ((charge_total n).mul (log 2 + 2*ε))
  intro p
  unfold penalty
  apply (mul_le_mul_of_nonneg_left (h (l p)) (mul_nonneg (by norm_num) (charge_nonneg _ _))).trans
  exact le_of_eq (by ring)


 
def RowBound (s i z : Ω) (n : ℕ) (l : FinPlace (pointField s i z) → ℕ) (m : ℕ) : Prop :=
  wsum (fun v : FinPlace (pointField s i z) =>
      psi n v.resPrime.val + 2*R*delta s i z m v -
        2*charge n v.resPrime.val * Metric.S s i z m (l v)) ≤
    R * (Metric.j s i z m + log 8 + 2*log 8 / degree s i z + log 12 + 4*(-0.962))

lemma row_rearrange (a : Axis s i) (h : Point i n z)
    {l : FinPlace (pointField s i z) → ℕ} {m : ℕ} (hi : RowBound s i z n l m) :
    localTotal n + log 2 * weightTotal n ≤
      R * (Metric.j s i z m - 2*wsum (delta s i z m) + 2*log 8/degree s i z +
        log 8 + log 12 + 4*(-0.962)) +
      wsum (penalty n l (Metric.S s i z m)) := by
  have ht := (((bare_total n).add ((total_wsum (split_height a h m).finite).mul (2*R))).sub
    (penalty_total n l (Metric.S s i z m))).eq
  unfold RowBound at hi
  unfold penalty at ht ⊢
  rw [ht] at hi
  linarith only [hi]

theorem row_limit (a : Axis s i) (h : Point i n z) (he : ε ≤ 1/2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAt h σ ε)
    (l : FinPlace (pointField s i z) → ℕ)
    (hi : ∀ m, RowBound s i z n l m) :
    localTotal n ≤ R * (2*splitHeight n + log ((degree s i z:ℝ)/2) +
      log 8 + log 12 + 4*(-0.962)) + 2*ε*weightTotal n := by
  have hv := Metric.height_limit a h he ha
  have hf := penalty_limit n l (f := Metric.S s i z) (Metric.S_limit a h he ha)
  have hc := (((((hv.add_const (log 8)).add_const (log 12)).add_const (4*(-0.962))).const_mul R).add hf)
  have hh := ge_of_tendsto' hc (fun m => row_rearrange a h (hi m))
  have h1 := penalty_upper n l (Metric.S_upper a h he ha)
  have h2 := mul_nonpos_of_nonneg_of_nonpos R_pos.le (Metric.j_upper h he ha)
  linarith only [hh,h1,h2]

def SpectralSequence : Prop :=
  ∀ (s i z : Ω) (n : ℕ) (_ : Axis s i) (_ : Point i n z), 4 ∣ n → Regular n →
    R/2 < margin n → thetaMin 8 ≤ -0.962 →
    ∃ l : FinPlace (pointField s i z) → ℕ, ∀ m, RowBound s i z n l m

theorem frame_of_sequence (hi : SpectralSequence) : FrameInequality := by
  intro s i z n a h hd hr hm ht ε _ he ha
  obtain ⟨l,hl⟩ := hi s i z n a h hd hr hm ht
  exact row_limit a h he ha l hl

end
end BealWork.Cover
end
