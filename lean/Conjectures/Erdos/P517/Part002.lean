import Conjectures.Erdos.P517.Part001

-- Erdős 517. Fabry gaps and entire functions.
-- Based on the mathematics of Liam Price and Jordan Rippon.
-- See the main theorem file for attribution and references.

-- Significant coefficients at the old ring dominate the samples at the selected circle.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

lemma Grand.window_cost {L : ℝ} (hl : Grand L) {v : ℝ} (hv : v ≤ exp (81*L/100)) :
    v*(L+L/1000+5) + exp (7*L/10) + 4 ≤ exp (89*L/100) := by
  have hm : L+L/1000+5 ≤ exp (2*log L) :=
    (show L+L/1000+5 ≤ 3*L by linarith only [hl.large]).trans (hl.factor (by norm_num))
  have hw : v*(L+L/1000+5) ≤ exp (82*L/100) :=
    exp_mul_to hv hm (by linarith only [hl.large]) (by linarith only [hl.large,hl.logroom])
  exact exp_sum (exp_sum hw le_rfl (c := 83*L/100)
    (by linarith only [hl.large]) (by linarith only [hl.large]))
    (exp_lift (by norm_num : (0:ℝ) ≤ 4) le_rfl)
    (by linarith only [hl.large]) (by linarith only [hl.large])

structure WindowData (F : ℂ → ℂ) (L u n s a X U : ℝ) (h : ℕ) : Prop where
  scale : Scale L u
  hol : Entire F
  arcs : Arcs F s (U+L^3) (U-exp (89*L/100)) (exp (-(20*u))) h
  width : (h:ℝ) ≤ exp (L/1000)
  high : 0 ≤ U
  left : window L ≤ n
  right : n+window L ≤ X
  within_limit : n ≤ exp (2*L)
  cap : exp L ≤ X
  inside : s ≤ a
  tail : ∀ m : ℕ, mass F (exp s) m ≤
    exp (U + exp (535*L/1000) - |(m:ℝ)-n| * exp (-(L/4+100*u)))

namespace WindowData
variable {F : ℂ → ℂ} {L u n s a X U : ℝ} {h i : ℕ} (p : WindowData F L u n s a X U h)

include p
lemma invisible (hi : i ∈ zone n (window L)) (ha : i ∉ marked F (exp a) X) :
    mass F (exp s) i ≤ exp (U-exp (89*L/100)) := by
  have hx := (exp_pos L).le.trans p.cap
  have hix : (i:ℝ) ≤ X := by linarith only [p.right,(abs_le.mp (in_zone.mp hi)).2]
  have h : mass F (exp a) i < exp (-X) :=
    lt_of_not_ge (fun hw => ha ((mem_marked hx).mpr ⟨hix,hw⟩))
  have hc : exp (89*L/100) ≤ X := (exp_le_exp.mpr
    (by linarith only [p.scale.base.large])).trans p.cap
  have hsm : mass F (exp s) i ≤ mass F (exp a) i := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr p.inside) _) (norm_nonneg _)
  exact (hsm.trans h.le).trans (exp_le_exp.mpr (by linarith only [hc,p.high]))
end WindowData

end FabryGap
end

-- Use the missing indices to control every ordinary class inside the window.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
namespace WindowData
variable {F : ℂ → ℂ} {L u n s a X U : ℝ} {h m : ℕ} [NeZero h]
  (p : WindowData F L u n s a X U h)

def bad (F : ℂ → ℂ) (L u n a X : ℝ) (h : ℕ) [NeZero h] :=
  heavy h (within n (window L) (marked F (exp a) X)) (dense L u h)

include p
theorem inside_bound (hm : m ∈ zone n (window L))
    (hs : (m:ZMod h) ∉ bad F L u n a X h) :
    mass F (exp s) m ≤ exp (U-exp (7*L/10)) := by
  let A := marked F (exp a) X
  let Z := zone n (window L)
  let T := slice Z (m:ZMod h) \ A
  have hb := p.scale
  have hl := hb.base
  have hp := p.arcs.pos
  have hr : (0:ℝ) < h := Nat.cast_pos.mpr hp
  have hu : (T.card:ℝ) ≤ exp (81*L/100) := by
    have hh : T ⊆ Z := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    exact (Nat.cast_le.mpr (Finset.card_le_card hh)).trans (hb.zone_size_ub p.left)
  have hd := many_omitted (A := A) (D := dense L u h) p.left hs
  have lo := hb.enough_nodes (hb.stride_floor hp p.width)
  let k := ⌊n+window L⌋₊
  have cap (i : ℕ) (hi : i ∈ Z) : i ≤ k :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  refine p.arcs.interpolate p.hol m k (cap _ hm) T
    (lt_of_lt_of_le (exp_pos _) (hb.stride_floor hp p.width))
    (hb.stride_top hp) p.width (by linarith only [hl.large]) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hic,hout⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hi',he⟩ := in_slice.mp hic
    refine ⟨cap _ hi',he,?_,p.invisible hi' hout⟩
    rw [offset_norm]
    exact div_le_div_of_nonneg_right (zone_size hi' hm) hr.le
  · linarith only [hl.window_cost hu]
  · change stride L h - 2 - stride L h*(1-exp (-(3*u))) ≤ (T.card:ℝ) at hd
    linarith only [hd,lo]
  · have hc := hl.window_cost (show (0:ℝ) ≤ exp (81*L/100) from (exp_pos _).le)
    linarith only [hc]

theorem count {δ : ℝ} (hd : 0 ≤ δ)
    (hc : ((within n (window L) (marked F (exp a) X)).card:ℝ) ≤
      2*window L*δ*(1+exp (-(3*u)))) :
    ((bad F L u n a X h).card:ℝ) ≤ δ*(1+exp (-u))*h :=
  p.scale.small_class_count _ (exp_pos _ ) hd hc
end WindowData

end FabryGap
end

-- One geometric weight handles the inner and outer coefficient estimates.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
namespace WindowData
variable {F : ℂ → ℂ} {L u n s a X U y : ℝ} {h : ℕ}
  (p : WindowData F L u n s a X U h)

include p
lemma decay (hy : window L ≤ |y-n|) :
    exp (535*L/1000) + exp (53*L/100) + y*exp (-(4*L)) ≤
      |y-n| * exp (-(L/4+100*u)) := by
  have hl := p.scale.base.large
  let k := exp (-(L/4+100*u))
  let d := exp (-(4*L))
  have e : n*d ≤ 1 := (exp_mul_le p.within_limit le_rfl (exp_pos _).le).trans
    (exp_le_one_iff.mpr (by linarith))
  have hh : 2*d ≤ k := by
    rw [two_mul]
    exact exp_chop (by linarith only [p.scale.pay,hl])
  have h : exp (54*L/100) ≤ |y-n| * k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (exp_pos _).le)
    unfold window k
    rw [←exp_add,exp_le_exp]
    linarith only [p.scale.pay,hl]
  have lo : exp (535*L/1000) + exp (53*L/100) + 1 ≤ exp (54*L/100-1) :=
    exp_sum_one (exp_sum le_rfl le_rfl (c := 537*L/1000) (by linarith) (by linarith))
      (by linarith) (by linarith)
  have eq : exp (54*L/100-1)+exp (54*L/100-1) ≤ exp (54*L/100) := exp_chop (by linarith)
  have h' := mul_le_mul_of_nonneg_left hh (abs_nonneg (y-n))
  have hi := mul_le_mul_of_nonneg_right (le_abs_self (y-n)) (show 0 ≤ d from (exp_pos _).le)
  change _ + _ + y*d ≤ |y-n| * k
  linarith only [e,h,h',hi,lo,eq]

lemma center_cost (hy : |y-n| ≤ window L) :
    exp (53*L/100) + y * exp (-(4*L)) ≤ exp (7*L/10) := by
  have hl := p.scale.base.large
  have he : y ≤ exp (3*L) :=
    (show y ≤ n+window L by linarith only [(abs_le.mp hy).2]).trans
      (exp_sum p.within_limit le_rfl (by linarith) (by linarith))
  exact exp_sum le_rfl (exp_mul_le he le_rfl (exp_pos _).le) (by linarith) (by linarith)

lemma gain {m : ℕ} [NeZero h] (hs : (m:ZMod h) ∉ bad F L u n a X h) :
    mass F (exp s) m ≤ exp (U-exp (53*L/100)-m*exp (-(4*L))) := by
  rcases le_total |(m:ℝ)-n| (window L) with h|h
  · exact (p.inside_bound (in_zone.mpr h) hs).trans
      (exp_le_exp.mpr (by linarith only [p.center_cost h]))
  exact (p.tail m).trans (exp_le_exp.mpr (by linarith only [p.decay h]))
end WindowData

end FabryGap
end

-- From one sparse window and angular concentration to a rank certificate.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
open scoped Classical
namespace WindowData
variable {F : ℂ → ℂ} {L u n s a X U δ : ℝ} {h : ℕ} [NeZero h]
  (p : WindowData F L u n s a X U h)

include p
theorem projected {i : ZMod h} (hi : i ∉ bad F L u n a X h)
    {z : ℂ} (hz : ‖z‖ ≤ exp s) :
    ‖part F i z‖ ≤ exp (U-exp (L/2)) := by
  have hl := p.scale.base
  have hf := part_hol p.hol i
  have hc (m : ℕ) : mass (part F i) (exp s) m ≤ exp (U-exp (53*L/100)-m*exp (-(4*L))) := by
    rw [mass,part_coeff p.hol]
    split
    next he => exact p.gain (he.symm ▸ hi)
    next he => rw [norm_zero,zero_mul]; exact (exp_pos _).le
  have ht := exp_tail (mass_summable hf (exp_pos s).le) (exp_pos _) 0 hc
  simp only [Nat.add_zero,Nat.cast_zero,zero_mul,sub_zero] at ht
  have cost : 1+1/exp (-(4*L)) ≤ exp (4*L+1) := by
    rw [one_div,exp_neg,inv_inv,add_comm]
    exact exp_sum_one le_rfl le_rfl (by linarith only [hl.large])
  have hs : exp (L/2) + (4*L+1) ≤ exp (53*L/100) := by
    have hw : 4*L+1 ≤ exp (2*log L) :=
      (show 4*L+1 ≤ 5*L by linarith only [hl.large]).trans (hl.factor (by norm_num))
    exact exp_sum le_rfl hw (by linarith only [hl.large]) (by linarith only [hl.logroom,hl.large])
  exact (by_mass hf hz).trans (ht.trans (exp_mul_to le_rfl cost
    (by positivity) (by linarith only [hs])))
end WindowData

theorem window_projection {L u n s a X δ : ℝ} {h : ℕ} [NeZero h]
    {P : ℂ[X]} {g : ℂ → ℂ} {v : ℂ}
    (p : WindowData (pe P g) L u n s a X (g v).re h)
    (hv : ‖v‖ = exp s)
    (hcard : ((leaders (wheel h) (rating g v) (exp (edgeLog L)/4)).card:ℝ) ≤ L^3)
    (hd : 0 ≤ δ)
    (hc : ((within n (window L) (marked (pe P g) (exp a) X)).card:ℝ) ≤
      2*window L*δ*(1+exp (-(3*u)))) :
    Projection P g s L (δ*(1+exp (-u))) v (WindowData.bad (pe P g) L u n a X h) :=
  ⟨p.arcs.pos,p.width,p.count hd hc,hv,hcard,fun _ hi _ hz => p.projected hi hz⟩

end FabryGap
end

-- Normalize the trace on a regular logarithmic circle and its radial derivative.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def freq (u : ℝ) := exp (100*u)
def moment (t u x : ℝ) := t + x/freq u
def traceAt (g : ℂ → ℂ) (z : ℂ) (u : ℝ) (v : ℂ) := g (dilate z (freq u) v)
def amp (g : ℂ → ℂ) (z : ℂ) (L u : ℝ) (v : ℂ) :=
  Complex.exp (-(L:ℂ)) * modulate g z (freq u) v
def drive (g : ℂ → ℂ) (z : ℂ) (L u : ℝ) (v : ℂ) :=
  amp g z L u v + deriv (amp g z L u) v

lemma freq_pos (u : ℝ) : 0 < freq u := exp_pos _

structure Growth (g : ℂ → ℂ) (t L u : ℝ) : Prop where
  hol : Entire g
  sz : Scale L u
  at_t : height g t = L
  ring : ∀ x : ℝ, |x| ≤ exp (35*u) → height g (moment t u x) ≤ L+x+1

variable {g : ℂ → ℂ} {t L u : ℝ} {z v : ℂ}

lemma trace_hol (hg : Entire g) (z : ℂ) (u : ℝ) : Entire (traceAt g z u) :=
  hg.comp (dilate_hol z _)

lemma amp_hol (hg : Entire g) (z : ℂ) (L u : ℝ) : Entire (amp g z L u) :=
  (differentiable_const _).mul (modulate_hol hg _ _)

lemma drive_hol (hg : Entire g) (z : ℂ) (L u : ℝ) : Entire (drive g z L u) :=
  (amp_hol hg z L u).add (amp_hol hg z L u).deriv

lemma trace_formula (g : ℂ → ℂ) (z : ℂ) (L u : ℝ) (v : ℂ) :
    traceAt g z u v = Complex.exp (L+v) * amp g z L u v := by
  rw [amp,modulate,traceAt,Complex.exp_add,Complex.exp_neg,Complex.exp_neg]
  field_simp

lemma trace_deriv (hg : Entire g) (z : ℂ) (L u : ℝ) (v : ℂ) :
    deriv (traceAt g z u) v = Complex.exp (L+v) * drive g z L u v := by
  have he : traceAt g z u = fun w => Complex.exp (L+w) * amp g z L u w :=
    funext (trace_formula g z L u)
  have hh := (((hasDerivAt_id' v).const_add (L:ℂ)).cexp).fun_mul
    ((amp_hol hg z L u) v).hasDerivAt
  rw [he,hh.deriv]
  simp only [drive,mul_one,mul_add]

lemma trace_real (g : ℂ → ℂ) (z : ℂ) (L u x : ℝ) :
    (traceAt g z u x).re = exp (L+x) * (amp g z L u x).re := by
  rw [trace_formula g z L,←Complex.ofReal_add,←Complex.ofReal_exp,Complex.re_ofReal_mul]

lemma trace_real_deriv (hg : Entire g) (z : ℂ) (L u x : ℝ) :
    (deriv (traceAt g z u) x).re = exp (L+x) * (drive g z L u x).re := by
  rw [trace_deriv hg z L,←Complex.ofReal_add,←Complex.ofReal_exp,Complex.re_ofReal_mul]

end FabryGap
end

-- Cauchy control for the compensated derivative across the whole chart.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {g : ℂ → ℂ} {t L u : ℝ} {z v w : ℂ}

lemma dilate_at (hz : ‖z‖ = exp t) (u : ℝ) (v : ℂ) :
    ‖dilate z (freq u) v‖ = exp (moment t u v.re) := by
  rw [dilate_norm,hz,moment,exp_add]

namespace Growth
variable (h : Growth g t L u)
include h

lemma amp_bound (hz : ‖z‖ = exp t) (hv : ‖v‖ ≤ exp (35*u)) :
    ‖amp g z L u v‖ ≤ exp 1 := by
  have hu := h.ring v.re ((Complex.abs_re_le_norm v).trans hv)
  have ht := (envelope h.hol (dilate_at hz u v).le).trans (exp_le_exp.mpr hu)
  rw [amp,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,modulate_norm]
  exact exp_mul_to le_rfl (exp_mul_le ht le_rfl (exp_pos _).le)
    (mul_nonneg (norm_nonneg _) (exp_pos _).le) (by linarith)

lemma amp_der (hz : ‖z‖ = exp t) (hv : ‖v‖ ≤ exp (34*u)) :
    ‖deriv (amp g z L u) v‖ ≤ exp (-(33*u)) := by
  have hp : exp (34*u) + exp (34*u) ≤ exp (35*u) := exp_chop (by linarith only [h.sz.wide])
  have h' (w : ℂ) (hw : ‖w-0‖ ≤ exp (34*u)+exp (34*u)) :
      ‖amp g z L u w‖ ≤ exp 1 := h.amp_bound hz ((by simpa using hw :
        ‖w‖ ≤ exp (34*u)+exp (34*u)).trans hp)
  refine (local_deriv (amp_hol h.hol z L u).differentiableOn (exp_pos _)
    h' (by simpa)).trans ?_
  rw [←exp_sub,exp_le_exp]
  linarith only [h.sz.wide]

lemma drive_bound (hz : ‖z‖ = exp t) (hv : ‖v‖ ≤ exp (34*u)) :
    ‖drive g z L u v‖ ≤ exp 2 := by
  have hu := hv.trans (exp_le_exp.mpr (show 34*u ≤ 35*u by linarith only [h.sz.wide]))
  exact (norm_add_le _ _).trans (exp_sum (h.amp_bound hz hu) (h.amp_der hz hv)
    (by norm_num) (by linarith only [h.sz.wide]))

lemma drive_move (hz : ‖z‖ = exp t) (hv : ‖v‖ ≤ exp (33*u)) (hw : ‖w‖ ≤ exp (33*u)) :
    ‖drive g z L u w - drive g z L u v‖ ≤ exp (-(32*u))*‖w-v‖ := by
  have hp : exp (33*u) + exp (33*u) ≤ exp (34*u) := exp_chop (by linarith only [h.sz.wide])
  refine (disc_change (drive_hol h.hol z L u) (exp_pos (33*u))
    (fun _ hc => h.drive_bound hz (hc.trans hp)) hv hw).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [←exp_sub,exp_le_exp]
  linarith only [h.sz.wide]
end Growth

end FabryGap
end

-- In the working window the amplitude and derivative follow the same initial complex value.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {g : ℂ → ℂ} {t L u x y : ℝ} {z v w : ℂ}

lemma Scale.room (b : Scale L u) {C : ℝ} (hc : C ≤ 1000000) : C*u ≤ exp u := by
  have hu := b.wide
  have hm : u/2 + 1 ≤ exp (u/2) := add_one_le_exp _
  have h' := add_one_le_exp (u/4)
  have ht : 2000000 ≤ exp (u/2) := by
    rw [show u/2 = u/4+u/4 by ring,exp_add]
    nlinarith only [hu,h']
  rw [show exp u = exp (u/2)*exp (u/2) by rw [←exp_add]; ring_nf]
  linarith only [mul_le_mul_of_nonneg_right hc b.pos.le,
    mul_le_mul hm ht (by norm_num : (0:ℝ) ≤ 2000000) (exp_pos _).le]

lemma Scale.real_room (b : Scale L u) (hx : |x| ≤ 100*u) : ‖(x:ℂ)‖ ≤ exp u := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hx.trans (b.room (by norm_num))

namespace Growth
variable (h : Growth g t L u)
include h

lemma amp_zero (hz : ‖z‖ = exp t) : ‖amp g z L u 0‖ ≤ 1 := by
  rw [amp,modulate_zero,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
  have he := envelope h.hol hz.le
  rw [h.at_t] at he
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  exact he

lemma amp_change (hz : ‖z‖ = exp t) (hv : ‖v‖ ≤ exp u) :
    ‖amp g z L u v - amp g z L u 0‖ ≤ exp (-(32*u)) := by
  have hp : exp u + exp (34*u) ≤ exp (35*u) :=
    merge (by linarith only [h.sz.wide]) (by linarith only [h.sz.wide])
  have hc := disc_change (amp_hol h.hol z L u) (exp_pos (34*u))
    (fun _ he => h.amp_bound hz (he.trans hp)) (z := 0) (by simp [(exp_pos _).le]) hv
  rw [sub_zero,←exp_sub] at hc
  exact hc.trans (exp_mul_to le_rfl hv (norm_nonneg _) (by linarith only [h.sz.wide]))

lemma amp_top (hz : ‖z‖ = exp t) (hv : ‖v‖ ≤ exp u) :
    ‖amp g z L u v‖ ≤ 1+exp (-(32*u)) := by
  linarith only [norm_jump (amp g z L u v) (amp g z L u 0),h.amp_zero hz,h.amp_change hz hv]

lemma drive_at (hz : ‖z‖ = exp t) (hv : ‖v‖ ≤ exp u) :
    ‖drive g z L u v - amp g z L u 0‖ ≤ exp (-(31*u)) := by
  have ht := hv.trans (exp_le_exp.mpr (show u ≤ 34*u by linarith only [h.sz.wide]))
  rw [drive,add_sub_right_comm]
  exact (norm_add_le _ _).trans (exp_sum (h.amp_change hz hv) (h.amp_der hz ht)
    (by linarith only [h.sz.wide]) (by linarith only [h.sz.wide]))
end Growth

end FabryGap
end

-- Represent every maximizing direction by a trace based at the reference radius.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def topRe (g : ℂ → ℂ) (s : ℝ) := sSup ((fun z => (g z).re) '' sphere 0 (exp s))

variable {g : ℂ → ℂ} {t L u x y s : ℝ} {z w : ℂ}

lemma real_max (hg : Entire g) (s : ℝ) :
    ∃ z : ℂ, ‖z‖ = exp s ∧ (g z).re = topRe g s ∧ ∀ v, ‖v‖ = exp s → (g v).re ≤ (g z).re := by
  have hn : (sphere (0:ℂ) (exp s)).Nonempty := ⟨exp s,by simp [Real.norm_of_nonneg (exp_pos s).le]⟩
  obtain ⟨v,hv,hh⟩ := (isCompact_sphere (0:ℂ) (exp s)).exists_isMaxOn hn
    (Complex.continuous_re.comp hg.continuous).continuousOn
  have he : IsGreatest ((fun z => (g z).re) '' sphere 0 (exp s)) (g v).re := by
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hh hy
  exact ⟨v,by simpa using hv,he.csSup_eq.symm,fun _ h => hh (by simpa using h)⟩

lemma under_real (hg : Entire g) (hz : ‖z‖ = exp s) : (g z).re ≤ topRe g s := by
  obtain ⟨_,_,he,h⟩ := real_max hg s
  exact (h z hz).trans_eq he

def Crest (g : ℂ → ℂ) (t u x : ℝ) (z : ℂ) :=
  ‖z‖ = exp t ∧ (traceAt g z u x).re = topRe g (moment t u x)

lemma trace_le (hg : Entire g) (hz : ‖z‖ = exp t) (u : ℝ) (v : ℂ) :
    (traceAt g z u v).re ≤ topRe g (moment t u v.re) :=
  under_real hg (dilate_at hz u v)

lemma retract {v : ℂ} (hv : ‖v‖ = exp (moment t u x)) :
    ∃ z : ℂ, ‖z‖ = exp t ∧ dilate z (freq u) x = v := by
  let a := Complex.exp ((x:ℂ)/freq u)
  have ha : ‖a‖ = exp (x/freq u) := by
    unfold a
    rw [Complex.norm_exp,Complex.div_ofReal_re,Complex.ofReal_re]
  have hn : a ≠ 0 := Complex.exp_ne_zero _
  refine ⟨v/a,?_,div_mul_cancel₀ _ hn⟩
  rw [norm_div,hv,ha,moment,exp_add,mul_div_cancel_right₀ _ (exp_pos _).ne']

lemma exists_crest (hg : Entire g) (t u x : ℝ) : ∃ z, Crest g t u x z := by
  obtain ⟨v,hv,ht,_⟩ := real_max hg (moment t u x)
  obtain ⟨z,hz,he⟩ := retract hv
  exact ⟨z,hz,by rw [traceAt,he,ht]⟩

end FabryGap
end

-- A short rotation of the original maximum makes the main exponential real and positive.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {g : ℂ → ℂ} {t L u x : ℝ} {z : ℂ}

lemma turn_formula (g : ℂ → ℂ) (z : ℂ) (L u x θ : ℝ) :
    (traceAt g z u (x+θ*Complex.I)).re =
      exp (L+x) * (turn θ * amp g z L u (x+θ*Complex.I)).re := by
  rw [trace_formula g z L,←add_assoc,Complex.exp_add,←Complex.ofReal_add,
    ←Complex.ofReal_exp,mul_assoc,Complex.re_ofReal_mul]
  rfl

lemma near_re {x y : ℂ} {C : ℝ} (h : ‖x-y‖ ≤ C) : |x.re-y.re| ≤ C := by
  rw [←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

namespace Growth
variable (h : Growth g t L u)
include h

lemma unit_max : ∃ z : ℂ, ‖z‖ = exp t ∧ ‖amp g z L u 0‖ = 1 := by
  obtain ⟨z,hz,hm,_⟩ := on_circle h.hol (exp_pos t).le
  have hh : ‖g z‖ = exp L := hm.trans (le_antisymm (by
    rw [←h.at_t]
    exact le_exp_log _) (peak_of_height h.hol h.at_t.ge h.sz.base.pos))
  refine ⟨z,hz,?_⟩
  rw [amp,modulate_zero,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,
    hh,←exp_add,neg_add_cancel,exp_zero]

lemma real_lower (hx : |x| ≤ 100*u) :
    exp (L+x)*(1-exp (-(32*u))) ≤ topRe g (moment t u x) := by
  obtain ⟨z,hz,he⟩ := h.unit_max
  obtain ⟨θ,hθ,eq⟩ := orient (amp g z L u 0)
  rw [he,Complex.ofReal_one] at eq
  let v : ℂ := x+θ*Complex.I
  have hv : ‖v‖ ≤ exp u := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith only [hx,hθ,pi_le_four,h.sz.wide,h.sz.room (by norm_num : (101:ℝ) ≤ 1000000)]
  have ht := trace_le h.hol hz u v
  have ev : v.re = x := by simp [v]
  rw [ev] at ht
  refine le_trans ?_ ht
  rw [show v = x+θ*Complex.I from rfl,turn_formula g z L]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have ch := h.amp_change hz hv
  have hch : ‖turn θ * amp g z L u v - 1‖ ≤ exp (-(32*u)) := by
    rw [←eq,←mul_sub,norm_mul,turn_norm,one_mul]
    exact ch
  have hle := (abs_le.mp (near_re hch)).1
  rw [Complex.one_re] at hle
  exact sub_le_comm.mp (by linarith only [hle] : (1:ℝ) - (turn θ * amp g z L u v).re ≤ exp (-(32*u)))
end Growth

end FabryGap
end

-- A direction nearly maximizing the real part stays close to one throughout the window.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def Lit (g : ℂ → ℂ) (t L u x : ℝ) (z : ℂ) : Prop :=
  ‖z‖ = exp t ∧ topRe g (moment t u x) - exp (9*L/10) ≤ (traceAt g z u x).re

variable {g : ℂ → ℂ} {t L u x y : ℝ} {z w : ℂ}

lemma Crest.lit (p : Crest g t u x z) (L : ℝ) : Lit g t L u x z :=
  ⟨p.1,(sub_le_self _ (exp_pos _).le).trans_eq p.2.symm⟩

namespace Growth
variable (h : Growth g t L u)
include h

lemma lit_real (hx : |x| ≤ 100*u) (hz : Lit g t L u x z) :
    1-exp (-(30*u)) ≤ (amp g z L u 0).re := by
  have hb := h.real_lower hx
  have ht := hz.2
  rw [trace_real g z L] at ht
  have hdec : exp (9*L/10) ≤ exp (L+x)*exp (-(32*u)) := by
    rw [←exp_add,exp_le_exp]
    linarith only [(abs_le.mp hx).1,h.sz.pay,h.sz.wide]
  have he := real_diff (h.amp_change hz.1 (h.sz.real_room hx))
  have h₁ : 1-exp (-(32*u))-exp (-(32*u)) ≤ (amp g z L u x).re := by
    apply le_of_mul_le_mul_left _ (exp_pos (L+x))
    linarith only [hb,ht,hdec]
  have h₂ : 3*exp (-(32*u)) ≤ exp (-(30*u)) :=
    exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (exp_pos _).le
      (by linarith only [h.sz.wide])
  linarith only [h₂,h₁,he]

lemma lit_unit (hx : |x| ≤ 100*u) (hz : Lit g t L u x z) :
    ‖amp g z L u 0 - 1‖ ≤ exp (-(14*u)) := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) (h.amp_zero hz.1) 2
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
    map_one,mul_one, sq (exp _),←exp_add]
  have h₂ : exp (-(30*u))+exp (-(30*u)) ≤ exp (-(14*u) + -(14*u)) :=
    exp_chop (by linarith only [h.sz.wide])
  linarith only [hs,h₂,h.lit_real hx hz]

lemma lit_drive (hx : |x| ≤ 100*u) (hz : Lit g t L u x z) (hy : |y| ≤ 100*u) :
    1-exp (-(25*u)) ≤ (drive g z L u y).re := by
  have hv := near_re (h.drive_at hz.1 (h.sz.real_room hy))
  have he : exp (-(31*u)) + exp (-(30*u)) ≤ exp (-(25*u)) :=
    merge (by linarith only [h.sz.wide]) (by linarith only [h.sz.wide])
  linarith only [(abs_le.mp hv).1,he,h.lit_real hx hz]

lemma drive_real_top (hz : ‖z‖ = exp t) (hy : |y| ≤ 100*u) :
    (drive g z L u y).re ≤ 1+exp (-(31*u)) :=
  (real_diff (h.drive_at hz (h.sz.real_room hy))).trans (add_le_add_left
    ((Complex.re_le_norm _).trans (h.amp_zero hz)) _)
end Growth

end FabryGap
end

-- A monotone weighted derivative yields a supporting line without differentiating a maximum.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

lemma supporting_line {f d : ℝ → ℝ} {R : ℝ}
    (hf : ∀ t, HasDerivAt f (d t) t)
    (hd : ∀ x y, |x| ≤ R → |y| ≤ R → x ≤ y → d x ≤ d y)
    {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    f x + d x*(y-x) ≤ f y := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,hc',e⟩ := exists_hasDerivAt_eq_slope f d h hc.continuousOn (fun t _ => hf t)
    rw [eq_div_iff (sub_pos.mpr h).ne'] at e
    have hw := hd x c hx (abs_le.mpr ⟨(abs_le.mp hx).1.trans hc'.1.le,
      hc'.2.le.trans (abs_le.mp hy).2⟩) hc'.1.le
    linarith only [e,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h.le)]
  · simp [h]
  obtain ⟨c,hc',e⟩ := exists_hasDerivAt_eq_slope f d h hc.continuousOn (fun t _ => hf t)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at e
  have hw := hd c x (abs_le.mpr ⟨(abs_le.mp hy).1.trans hc'.1.le,
    hc'.2.le.trans (abs_le.mp hx).2⟩) hx hc'.2.le
  linarith only [e,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h.le)]

lemma exp_tangent (x y : ℝ) : exp x + exp x*(y-x) ≤ exp y := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [←exp_add,add_sub_cancel] at h
  linarith only [h]

lemma weighted_rise {x y a b C L : ℝ} (h : x ≤ y) (hp : 0 ≤ C) (hb : C ≤ b)
    (hd : a-b ≤ C*(y-x)) : exp (L+x)*a ≤ exp (L+y)*b := by
  have ht : a ≤ b + (y-x)*b := by
    linarith only [hd,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h)]
  have hu := exp_tangent (L+x) (L+y)
  rw [add_sub_add_left_eq_sub] at hu
  linarith only [mul_le_mul_of_nonneg_left ht (exp_pos (L+x)).le,
    mul_le_mul_of_nonneg_right hu (hp.trans hb)]

end FabryGap
end

-- Uniform curvature on each active branch gives a common convex correction to the envelope.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def floorRate (u : ℝ) := 1-exp (-(20*u))
def roofRate (u : ℝ) := 1+exp (-(20*u))
def capAt (g : ℂ → ℂ) (t u x : ℝ) := topRe g (moment t u x)

variable {g : ℂ → ℂ} {t L u x y a b : ℝ} {z : ℂ}

lemma Scale.floor (s : Scale L u) : 1/2 ≤ floorRate u := by
  unfold floorRate
  linarith only [s.fee (by norm_num : (0:ℝ)<20) (by norm_num)]

lemma Scale.eps (s : Scale L u) : exp (-(25*u)) + exp (-(32*u)) ≤ exp (-(20*u)) :=
  merge (by linarith only [s.wide]) (by linarith only [s.wide])

namespace Growth
variable (h : Growth g t L u)
include h

lemma speed_rise (hx : |x| ≤ 100*u) (hz : Crest g t u x z)
    (ha : |a| ≤ 100*u) (hb : |b| ≤ 100*u) (hab : a ≤ b) :
    (deriv (traceAt g z u) a).re - floorRate u * exp (L+a) ≤
    (deriv (traceAt g z u) b).re - floorRate u * exp (L+b) := by
  rw [trace_real_deriv h.hol z L,trace_real_deriv h.hol z L,mul_comm (floorRate u),
    mul_comm (floorRate u),←mul_sub,←mul_sub]
  have hl : 1-exp (-(25*u)) ≤ (drive g z L u b).re := h.lit_drive hx (hz.lit L) hb
  apply weighted_rise hab (exp_pos (-(32*u))).le
  · unfold floorRate
    linarith only [h.sz.eps,hl]
  have he (v : ℝ) (hv : |v| ≤ 100*u) : ‖(v:ℂ)‖ ≤ exp (33*u) :=
    (h.sz.real_room hv).trans (exp_le_exp.mpr (by linarith only [h.sz.wide]))
  have hm := real_diff (h.drive_move hz.1 (he _ hb) (he _ ha))
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hab),neg_sub] at hm
  linarith only [hm]

lemma lower_support (hx : |x| ≤ 100*u) (hz : Crest g t u x z) (hy : |y| ≤ 100*u) :
    capAt g t u x - floorRate u*exp (L+x) +
      ((deriv (traceAt g z u) x).re - floorRate u*exp (L+x))*(y-x) ≤
        capAt g t u y - floorRate u*exp (L+y) := by
  let f := fun v : ℝ => (traceAt g z u v).re - floorRate u*exp (L+v)
  let d := fun v : ℝ => (deriv (traceAt g z u) v).re - floorRate u*exp (L+v)
  have hf (v) : HasDerivAt f (d v) v := by
    have hs : HasDerivAt (fun y => exp (L+y)) (exp (L+v)) v := by
      simpa using (((hasDerivAt_id' v).const_add L).exp)
    exact ((trace_hol h.hol z u v).hasDerivAt.real_of_complex).sub (hs.const_mul _)
  have ht := supporting_line hf (fun _ _ ha hb hle => h.speed_rise hx hz ha hb hle) hx hy
  dsimp only [f,d] at ht
  rw [hz.2] at ht
  exact ht.trans (sub_le_sub (trace_le h.hol hz.1 u y) le_rfl)
end Growth

end FabryGap
end

-- Select one derivative per radius. Supporting lines control all jumps of this selection.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
structure Law (g : ℂ → ℂ) (t L u : ℝ) (k : ℝ → ℝ) : Prop where
  data : Growth g t L u
  lo : ∀ x, |x| ≤ 100*u → floorRate u * exp (L+x) ≤ k x
  hi : ∀ x, |x| ≤ 100*u → k x ≤ roofRate u * exp (L+x)
  sep : ∀ x y, |x| ≤ 100*u → |y| ≤ 100*u → x ≤ y →
    floorRate u * (exp (L+y)-exp (L+x)) ≤ k y - k x
  line : ∀ x y, |x| ≤ 100*u → |y| ≤ 100*u →
    capAt g t u x + k x*(y-x) ≤ capAt g t u y

variable {g : ℂ → ℂ} {t L u x y : ℝ}

theorem Growth.law (h : Growth g t L u) : ∃ k, Law g t L u k := by
  choose z hz using fun x => exists_crest h.hol t u x
  let k := fun x : ℝ => (deriv (traceAt g (z x) u) x).re
  have line (x y) (hx : |x| ≤ 100*u) (hy : |y| ≤ 100*u) :
      capAt g t u x - floorRate u*exp (L+x) +
        (k x-floorRate u*exp (L+x))*(y-x) ≤ capAt g t u y-floorRate u*exp (L+y) :=
    h.lower_support hx (hz x) hy
  refine ⟨k,h,fun x hx => ?_,fun x hx => ?_,fun x y hx hy hxy => ?_,fun x y hx hy => ?_⟩
  · unfold k
    rw [trace_real_deriv h.hol _ L,mul_comm (floorRate u)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold floorRate
    linarith only [h.lit_drive hx ((hz x).lit L) hx,h.sz.eps,exp_pos (-(32*u))]
  · unfold k
    rw [trace_real_deriv h.hol _ L,mul_comm (roofRate u)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (h.drive_real_top (hz x).1 hx).trans (add_le_add_right
      (exp_le_exp.mpr (by linarith only [h.sz.wide])) _)
  · rcases hxy.eq_or_lt with he|he
    · simp [he]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
    linarith only [line x y hx hy,line y x hy hx]
  · have ht := exp_tangent (L+x) (L+y)
    rw [add_sub_add_left_eq_sub] at ht
    have hq : 0 ≤ floorRate u := by linarith only [h.sz.floor]
    linarith only [line x y hx hy,mul_le_mul_of_nonneg_left ht hq]

lemma Law.mono {k : ℝ → ℝ} (h : Law g t L u k) (hx : |x| ≤ 100*u) (hy : |y| ≤ 100*u)
    (hxy : x ≤ y) : k x ≤ k y := by
  have hq : 0 ≤ floorRate u := by linarith only [h.data.sz.floor]
  have he := sub_nonneg.mpr (exp_le_exp.mpr (add_le_add_right hxy L))
  exact sub_nonneg.mp ((mul_nonneg hq he).trans (h.sep x y hx hy hxy))

end FabryGap
end

-- Uniform polynomial bounds depend only on the original finite zero factor.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
def polyNorm (P : ℂ[X]) := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖

structure Fixed (P : ℂ[X]) (S L : ℝ) : Prop where
  large : Grand L
  budget : 2*S ≤ L/100
  nonzero : P ≠ 0
  degree : (P.natDegree:ℝ) ≤ L
  mag : polyNorm P ≤ L
  lowest : -log ‖P.trailingCoeff‖ ≤ L

lemma fixed_eventual {P : ℂ[X]} (hp : P ≠ 0) (S : ℝ) : ∀ᶠ L in atTop, Fixed P S L := by
  filter_upwards [grand_eventual,eventually_ge_atTop (200*S),
    eventually_ge_atTop (P.natDegree:ℝ),eventually_ge_atTop (polyNorm P),
    eventually_ge_atTop (-log ‖P.trailingCoeff‖)] with L hl hs hd hb ht
  exact ⟨hl,by linarith only [hs],hp,hd,hb,ht⟩

lemma Fixed.poly {P : ℂ[X]} {S L : ℝ} (f : Fixed P S L)
    (z : ℂ) (hz : ‖z‖ ≤ exp (2*L)) : ‖P.eval z‖ ≤ exp (L^3) := by
  have hl := f.large.large
  have hh : ‖P.eval z‖ ≤ polyNorm P * (exp (2*L))^P.natDegree := by
    rw [eval_eq_sum_range,polyNorm,Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul,norm_pow]
    have hu : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
      (pow_le_pow_right₀ (one_le_exp_iff.mpr (by linarith)) hu)
  rw [←exp_nat_mul] at hh
  refine hh.trans (exp_mul_to (f.mag.trans (exp_lift f.large.pos.le le_rfl))
    le_rfl (exp_pos _).le ?_)
  have h₁ := mul_le_mul_of_nonneg_right f.degree f.large.pos.le
  have h₂ := mul_le_mul_of_nonneg_right hl (sq_nonneg L)
  nlinarith only [hl,h₁,h₂]

lemma Growth.increase {g : ℂ → ℂ} {t L u s : ℝ} (h : Growth g t L u)
    (hs : t ≤ s) : L ≤ height g s := h.at_t.ge.trans ((weak_height h.hol).1 hs)

end FabryGap
end

-- Every candidate circle has room for the outer estimates and the rank argument.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial

def admitted (u x : ℝ) := 0 ≤ x ∧ x ≤ 20*u

structure Scene (P : ℂ[X]) (g : ℂ → ℂ) (t L u a X S : ℝ) : Prop where
  growth : Growth g t L u
  fixed : Fixed P S L
  vanish : g 0 = 0
  mag : sizeOne g ≤ S
  start : 1 ≤ t
  limit : a ≤ L
  edge : a-t = exp (-u)
  supply : exp (height g a)*height g a^20 ≤ X

variable {P : ℂ[X]} {g : ℂ → ℂ} {t L u a X S x : ℝ}

lemma admitted.small (hx : admitted u x) : |x| ≤ 100*u := by
  rw [abs_of_nonneg hx.1]; linarith only [hx.1,hx.2]

lemma Scale.cover (b : Scale L u) {x : ℝ} (hx : x ≤ 100*u) :
    moment t u x ≤ t+exp (-u) := by
  rw [moment,add_le_add_iff_left,div_le_iff₀ (freq_pos _),freq,←exp_add]
  exact (hx.trans (b.room (by norm_num))).trans (exp_le_exp.mpr (by linarith only [b.wide]))

lemma Scale.unit (b : Scale L u) : freq u * exp (-(3*log L)) ≤ 1 := by
  rw [freq,←exp_add,exp_le_one_iff]
  linarith only [b.coupled,b.wide]

namespace Scene
variable (p : Scene P g t L u a X S)
include p

lemma range (hx : admitted u x) : t ≤ moment t u x ∧ moment t u x ≤ a := by
  refine ⟨le_add_of_nonneg_right (div_nonneg hx.1 (freq_pos _).le),?_⟩
  exact (p.growth.sz.cover ((le_abs_self _).trans hx.small)).trans_eq (by linarith only [p.edge])

lemma outer (hx : admitted u x) :
    height g (moment t u x + exp (-(3*log L))) ≤ 2*L := by
  have b := p.growth.sz
  let v := x+freq u * exp (-(3*log L))
  have hv : v ≤ 20*u+1 := add_le_add hx.2 b.unit
  have hv₀ : 0 ≤ v := add_nonneg hx.1 (mul_nonneg (freq_pos _).le (exp_pos _).le)
  have hv' : |v| ≤ exp (35*u) := by
    rw [abs_of_nonneg hv₀]
    exact (hv.trans (by linarith only [b.wide,b.room (by norm_num : (21:ℝ) ≤ 1000000)] :
      20*u+1 ≤ exp u)).trans (exp_le_exp.mpr (by linarith only [b.wide]))
  have h := p.growth.ring v hv'
  have he : moment t u v = moment t u x + exp (-(3*log L)) := by
    unfold moment v
    rw [add_div,mul_div_cancel_left₀ _ (freq_pos _).ne',add_assoc]
  rw [he] at h
  linarith only [h,hv,b.pay,b.wide]

lemma frame (hx : admitted u x) : Frame P g (moment t u x) L := by
  obtain ⟨h₁,h₂⟩ := p.range hx
  have hp := p.fixed
  exact ⟨hp.large,p.growth.hol,p.vanish,
    by linarith only [hp.budget,p.mag,add_one_le_exp (L/100)],
    by linarith only [p.start,h₁],h₂.trans p.limit,p.growth.increase h₁,p.outer hx,
    hp.poly,hp.nonzero,hp.degree,hp.lowest⟩
end Scene

end FabryGap
end

-- Envelope control on two nearby circles gives exponentially decaying mass away from the window.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial

def Tight (g : ℂ → ℂ) (t u x k R E : ℝ) :=
  ∀ y : ℝ, |y| ≤ R → capAt g t u (x+y) ≤ capAt g t u x+k*y+E

def Fits (g : ℂ → ℂ) (t L u x k : ℝ) :=
  Tight g t u x k (exp (-(L/4))) (exp (53*L/100)) ∧
  Tight g t u x k (exp (-(L/20))) (exp (93*L/100))

variable {P : ℂ[X]} {g : ℂ → ℂ} {t L u a X S x k R E y : ℝ}

lemma Scale.adjacent (b : Scale L u) (hx : admitted u x) (hy : |y| ≤ 1) :
    |x+y| ≤ 100*u := by
  refine (abs_add_le x y).trans ?_
  rw [abs_of_nonneg hx.1]
  linarith only [hx.2,hy,b.wide]

lemma Scene.displaced (p : Scene P g t L u a X S) (hx : admitted u x)
    (hy : |y| ≤ 1) : moment t u (x+y) ≤ 2*L := by
  have b := p.growth.sz
  have h := b.cover (t := t) ((le_abs_self _).trans (b.adjacent hx hy))
  linarith only [h,p.edge,p.limit,b.base.large]

lemma Scene.weight (p : Scene P g t L u a X S) (hx : admitted u x)
    (hy : |y| ≤ 1) (ht : Tight g t u x k R E) (hr : |y| ≤ R) (m : ℕ) :
    mass (pe P g) (exp (moment t u x)) m ≤
      exp (capAt g t u x + E + L^3 - (m-freq u*k)*(y/freq u)) := by
  let s := moment t u (x+y)
  have hf := entire_pe P p.growth.hol
  have hmax : peak (pe P g) (exp s) ≤ exp (L^3 + capAt g t u (x+y)) := by
    refine peak_le hf (exp_pos _).le fun z hz => ?_
    rw [pe,norm_mul,Complex.norm_exp]
    have hu := p.fixed.poly z (hz.le.trans (exp_le_exp.mpr (p.displaced hx hy)))
    exact exp_mul_le hu (exp_le_exp.mpr (under_real p.growth.hol hz)) (exp_pos _).le
  rw [←mass_rescale _ _ s]
  refine exp_mul_to ((cauchy_mass hf (exp_pos _) m).trans hmax) le_rfl (exp_pos _).le ?_
  have hs : moment t u x-s = -(y/freq u) := by unfold s moment; ring
  rw [hs,sub_mul,mul_assoc (freq u),mul_left_comm (freq u) k,mul_div_cancel₀ _ (freq_pos _).ne']
  linarith only [ht y hr]

end FabryGap
end

-- For the high directions, exponentiating a real-part bound controls the full complex derivative.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {P : ℂ[X]} {g : ℂ → ℂ} {t L u a X S x k : ℝ}

lemma Scene.at_tail (p : Scene P g t L u a X S) (hx : admitted u x)
    (ht : Fits g t L u x k) (m : ℕ) :
    mass (pe P g) (exp (moment t u x)) m ≤
      exp (capAt g t u x + exp (535*L/1000) - |(m:ℝ)-freq u*k| * exp (-(L/4+100*u))) := by
  have hl := p.fixed.large
  have he : exp (53*L/100) + L^3 ≤ exp (535*L/1000) :=
    exp_sum le_rfl (poly_toll hl (by decide)) (by linarith only [hl.large])
      (by linarith only [hl.large])
  let d := exp (-(L/4))
  have hh : d ≤ 1 := exp_le_one_iff.mpr (by linarith only [hl.large])
  have hd : 0 < d := exp_pos _
  have eq : exp (-(L/4+100*u)) = d/freq u := by
    unfold d freq
    rw [←exp_sub,neg_add]
    ring_nf
  rw [eq]
  rcases le_total (freq u*k) (m:ℝ) with hm|hm
  · have hy : |d| ≤ d := (abs_of_pos hd).le
    apply (p.weight hx (hy.trans hh) ht.1 hy m).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hm),exp_le_exp]
    linarith only [he]
  · have hy : |-d| ≤ d := by rw [abs_neg,abs_of_pos hd]
    apply (p.weight hx (hy.trans hh) ht.1 hy m).trans
    rw [abs_of_nonpos (sub_nonpos.mpr hm),exp_le_exp,neg_div]
    linarith only [he]

lemma halfplane_deriv {F : ℂ → ℂ} (hf : Entire F) {z : ℂ} {d R : ℝ}
    (hd : 0 < d) (hr : 0 < R) (h : ∀ w, ‖w-z‖ = R → (F w-F z).re ≤ d) :
    ‖deriv F z‖ ≤ exp 1 * d / R := by
  let H := fun w => Complex.exp ((F w-F z)/d)
  have hh : Entire H := ((hf.sub (differentiable_const _)).div_const _).cexp
  have h₁ : ‖deriv H z‖ ≤ exp 1/R := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hh.diffContOnCl ?_
    intro w hw
    rw [show H w = Complex.exp ((F w-F z)/d) from rfl,Complex.norm_exp,
      Complex.div_ofReal_re,exp_le_exp,div_le_one hd]
    exact h w (by simpa [dist_eq_norm] using hw)
  have e : deriv H z = deriv F z/d := by
    have hv := ((((hf z).hasDerivAt.sub_const (F z)).div_const (d:ℂ)).cexp).deriv
    simpa using hv
  rw [e,norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,div_le_iff₀ hd] at h₁
  rwa [div_mul_eq_mul_div] at h₁

end FabryGap
end

-- The slope scale is positive and the complex derivative follows it at all high points.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {g : ℂ → ℂ} {t L u x k : ℝ} {z : ℂ}

lemma high_derivative (h : Growth g t L u) (ht : Fits g t L u x k)
    (hp : Lit g t L u x z) :
    ‖deriv (traceAt g z u) x - k‖ ≤ exp (982*L/1000) := by
  let F := fun v : ℂ => traceAt g z u v - k*v
  have hh : Entire F := (trace_hol h.hol _ _).sub ((differentiable_const _).mul differentiable_id)
  have he : deriv F x = deriv (traceAt g z u) x - k := by
    have hd := (trace_hol h.hol z u x).hasDerivAt.fun_sub
      ((hasDerivAt_id' (x:ℂ)).const_mul (k:ℂ))
    simpa [F] using hd.deriv
  have hl := h.sz.base
  have b (w : ℂ) (hw : ‖w-x‖ = exp (-(L/20))) :
      (F w-F x).re ≤ exp (931*L/1000) := by
    have hw' : |w.re-x| ≤ exp (-(L/20)) := by simpa using near_re hw.le
    have h₁ := ht.2 _ hw'
    rw [add_sub_cancel] at h₁
    have h₂ : (traceAt g z u w).re ≤ capAt g t u w.re := trace_le h.hol hp.1 u _
    have h₃ : capAt g t u x - exp (9*L/10) ≤ (traceAt g z u x).re := hp.2
    have room : exp (93*L/100) + exp (9*L/10) ≤ exp (931*L/1000) :=
      merge (by linarith only [hl.large]) (by linarith only [hl.large])
    simp only [F,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re]
    linarith only [room,h₁,h₂,h₃]
  rw [←he]
  refine (halfplane_deriv hh (exp_pos _) (exp_pos _) b).trans ?_
  rw [←exp_add,←exp_sub,exp_le_exp]
  linarith only [hl.large]

lemma Law.low_log {k : ℝ → ℝ} (h : Law g t L u k) (hx : admitted u x) :
    exp (L+x-1) ≤ k x := by
  refine le_trans ?_ (h.lo x hx.small)
  rw [exp_sub,div_eq_mul_inv,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [inv_eq_one_div]
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ exp 1 by linarith only [add_one_le_exp 1])).trans h.data.sz.floor

lemma Law.up_log {k : ℝ → ℝ} (h : Law g t L u k) (hx : admitted u x) :
    k x ≤ exp (L+x+1) := by
  apply (h.hi x hx.small).trans
  rw [exp_add (L+x),mul_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold roofRate
  linarith only [h.data.sz.fee (by norm_num : (0:ℝ) < 20) (by norm_num), add_one_le_exp 1]

end FabryGap
end

-- Work in the logarithm chart centered at the selected frequency.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {z w : ℂ} {L u t x : ℝ} {g : ℂ → ℂ} {k : ℝ → ℝ}

lemma log_region (h : ‖z-1‖ ≤ 1/2) : z ∈ Complex.slitPlane ∧ 1/2 ≤ ‖z‖ := by
  have hr := (abs_le.mp (near_re h)).1
  rw [Complex.one_re] at hr
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)),
    by linarith only [Complex.re_le_norm z,hr]⟩

lemma log_move (hz : ‖z-1‖ ≤ 1/2) (hw : ‖w-1‖ ≤ 1/2) :
    ‖Complex.log w - Complex.log z‖ ≤ 2*‖w-z‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall (1:ℂ) (1/2))
    ?_ ?_ (convex_closedBall _ _) (by rwa [mem_closedBall,dist_eq_norm])
    (by rwa [mem_closedBall,dist_eq_norm])
  · intro v hv
    exact Complex.differentiableAt_log (log_region (by rwa [mem_closedBall,dist_eq_norm] at hv)).1
  intro v hv
  rw [mem_closedBall,dist_eq_norm] at hv
  obtain ⟨he,hl⟩ := log_region hv
  rw [(Complex.hasDerivAt_log he).deriv,norm_inv,inv_eq_one_div,div_le_iff₀ (by linarith : 0<‖v‖)]
  linarith

lemma log_near (h : ‖z-1‖ ≤ 1/2) : ‖Complex.log z‖ ≤ 2*‖z-1‖ := by
  simpa only [Complex.log_one,sub_zero] using log_move (z := 1) (by norm_num) h

def argument (L : ℝ) (k : ℝ → ℝ) (x : ℝ) := log (k x)-L

lemma Law.positive (h : Law g t L u k) (hx : admitted u x) : 0 < k x :=
  (exp_pos _).trans_le (h.low_log hx)

lemma Law.arg_bound (h : Law g t L u k) (hx : admitted u x) :
    |argument L k x| ≤ 21*u := by
  have h₁ := log_le_log (exp_pos _) (h.low_log hx)
  have h₂ := log_le_log (h.positive hx) (h.up_log hx)
  rw [log_exp] at h₁ h₂
  unfold argument
  exact abs_le.mpr ⟨by linarith only [hx.1,h₁,h.data.sz.wide],
    by linarith only [hx.2,h₂,h.data.sz.wide]⟩

lemma Law.relative (h : Law g t L u k) (hx : admitted u x) (ht : Fits g t L u x (k x))
    (hp : Lit g t L u x z) :
    ‖deriv (traceAt g z u) x/(k x:ℂ)-1‖ ≤ exp (-(17*L/1000)) := by
  have hk := h.positive hx
  rw [div_sub_one (Complex.ofReal_ne_zero.mpr hk.ne'),norm_div,
    Complex.norm_real,Real.norm_of_nonneg hk.le,div_le_iff₀ hk]
  refine (high_derivative h.data ht hp).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (h.low_log hx) (exp_pos _).le))
  rw [←exp_add,exp_le_exp]
  linarith only [hx.1,h.data.sz.base.large]

end FabryGap
end

-- Move among neighbouring directions by an imaginary translation in the trace coordinate.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def spoke (t θ : ℝ) : ℂ := exp t * turn θ
def slide (u θ : ℝ) : ℂ := ((freq u * θ:ℝ):ℂ)*Complex.I

lemma spoke_norm (t θ : ℝ) : ‖spoke t θ‖ = exp t := by
  rw [spoke,norm_mul,turn_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]

lemma spoke_exists {z : ℂ} {t : ℝ} (hz : ‖z‖ = exp t) :
    ∃ θ : ℝ, |θ| ≤ 4 ∧ z = spoke t θ := by
  refine ⟨z.arg,?_,?_⟩
  · exact (abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩).trans pi_le_four
  rw [spoke,←hz]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

lemma slide_norm (u θ : ℝ) : ‖slide u θ‖ = freq u * |θ| := by
  rw [slide,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (freq_pos _)]

lemma slide_exp (u θ : ℝ) : Complex.exp (slide u θ / freq u) = turn θ := by
  unfold slide
  rw [mul_div_right_comm,←Complex.ofReal_div,mul_div_cancel_left₀ _ (freq_pos _).ne']
  rfl

lemma spoke_dilate (t u x θ : ℝ) :
    dilate (spoke t θ) (freq u) x = spoke (moment t u x) θ := by
  rw [spoke,dilate,spoke,moment,exp_add,Complex.ofReal_mul,←Complex.ofReal_div,←Complex.ofReal_exp]
  ring

lemma slide_trace (g : ℂ → ℂ) (t u θ φ : ℝ) (z : ℂ) :
    traceAt g (spoke t θ) u (z+slide u (φ-θ)) = traceAt g (spoke t φ) u z := by
  have he : turn θ * turn (φ-θ) = turn φ := by rw [←turn_add,add_sub_cancel]
  rw [traceAt,traceAt,dilate,dilate,add_div,Complex.exp_add,slide_exp,spoke,spoke,←he]
  ring_nf

lemma slide_deriv {g : ℂ → ℂ} (hg : Entire g) (t u θ φ : ℝ) (z : ℂ) :
    deriv (traceAt g (spoke t θ) u) (z+slide u (φ-θ)) =
      deriv (traceAt g (spoke t φ) u) z := by
  let v := slide u (φ-θ)
  have hd : HasDerivAt (fun w => w + v) 1 z := (hasDerivAt_id' z).add_const v
  have he : traceAt g (spoke t θ) u ∘ (fun w => w + v) = traceAt g (spoke t φ) u :=
    funext (slide_trace g t u θ φ)
  have hh := (((trace_hol hg (spoke t θ) u) (z+v)).hasDerivAt.comp_of_eq z hd rfl).deriv
  rw [he,mul_one] at hh
  exact hh.symm

end FabryGap
end

-- A finite logarithmic iteration will serve as a holomorphic approximate inverse.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

structure Chart (u : ℝ) (ψ : ℂ → ℂ) : Prop where
  wide : 1000000 ≤ u
  hol : Entire ψ
  unit : ∀ z, ‖z‖ ≤ exp (28*u) → ‖ψ z - 1‖ ≤ 1/2
  move : ∀ z w, ‖z‖ ≤ exp (28*u) → ‖w‖ ≤ exp (28*u) → ‖ψ z - ψ w‖ ≤ 1/4*‖z-w‖

variable {g : ℂ → ℂ} {t L u x : ℝ} {z : ℂ} {ψ : ℂ → ℂ}

lemma chart_of_lit (h : Growth g t L u) (hx : admitted u x) (hz : Lit g t L u x z) :
    Chart u (drive g z L u) := by
  have hs := h.sz.wide
  have hv : exp (28*u) ≤ exp (33*u) := exp_le_exp.mpr (by linarith only [hs])
  have hp : exp (-(32*u)) ≤ 1/4 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hs,add_one_le_exp (32*u)])
  refine ⟨hs,drive_hol h.hol _ _ _,fun w hw => ?_,fun v w h₁ h₂ =>
    (h.drive_move hz.1 (h₂.trans hv) (h₁.trans hv)).trans (mul_le_mul_of_nonneg_right hp
      (norm_nonneg _))⟩
  have hm := h.drive_move hz.1 (v := 0) (by simp [(exp_pos _).le]) (hw.trans hv)
  rw [sub_zero] at hm
  have h₀ := h.drive_at hz.1 (v := 0) (by simp [(exp_pos _).le])
  have hc := h.lit_unit hx.small hz
  refine (norm_triangle _ (drive g z L u 0) _).trans ?_
  have htop : ‖drive g z L u 0 - 1‖ ≤ exp (-(13*u)) :=
    (norm_triangle _ (amp g z L u 0) _).trans
      (exp_sum h₀ hc (by linarith only [hs]) (by linarith only [hs]))
  exact (exp_sum (hm.trans (exp_mul_le le_rfl hw (norm_nonneg _))) htop
    (c := -2) (by linarith only [hs]) (by linarith only [hs])).trans (exp_tiny le_rfl).le

def iterateLog (ψ : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | n+1 => fun w => w - Complex.log (ψ (iterateLog ψ n w))

namespace Chart
variable (h : Chart u ψ)
include h

lemma bounded {w : ℂ} (hw : ‖w‖ ≤ exp (27*u)) (n : ℕ) :
    ‖iterateLog ψ n w‖ ≤ exp (28*u) := by
  induction n with
  | zero => simp [iterateLog,(exp_pos _).le]
  | succ n ih =>
    have h₁ := h.unit _ ih
    have h₂ := log_near h₁
    rw [iterateLog]
    exact (norm_sub_le _ _).trans (exp_sum hw
      (show ‖Complex.log (ψ (iterateLog ψ n w))‖ ≤ exp 0 by rw [exp_zero]; linarith only [h₁,h₂])
        (by linarith only [h.wide]) (by linarith only [h.wide]))
end Chart

end FabryGap
end

-- Iterating a contraction finitely often suffices, including uniform control on a complex disk.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
namespace Chart
variable {u L δ : ℝ} {ψ : ℂ → ℂ} {w z : ℂ} (h : Chart u ψ)
include h

lemma analytic (n : ℕ) : AnalyticOnNhd ℂ (iterateLog ψ n) (ball 0 (exp (27*u))) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  induction n with
  | zero => exact (differentiable_const _).differentiableOn
  | succ n ih =>
    intro v hv
    have hu := h.unit _ (h.bounded (w := v) (by simpa using
      (mem_ball.mp hv).le) n)
    have hg : DifferentiableWithinAt ℂ (ψ ∘ iterateLog ψ n) (ball 0 (exp (27*u))) v :=
      (h.hol _).comp_differentiableWithinAt v (ih v hv)
    exact differentiableWithinAt_id.fun_sub (hg.clog (log_region hu).1)

lemma contraction (hw : ‖w‖ ≤ exp (27*u)) (hz : ‖z‖ ≤ exp (28*u))
    (he : ‖z+Complex.log (ψ z)-w‖ ≤ δ) (hd : 0 ≤ δ) (n : ℕ) :
    ‖iterateLog ψ n w - z‖ ≤ exp (28*u - n/2)+2*δ := by
  induction n with
  | zero =>
    rw [iterateLog,zero_sub,norm_neg,Nat.cast_zero,zero_div,sub_zero]
    linarith only [hz,hd]
  | succ n ih =>
    let x := iterateLog ψ n w
    have hx := h.bounded hw n
    have hl : ‖Complex.log (ψ x)-Complex.log (ψ z)‖ ≤ 1/2*‖x-z‖ := by
      have h₁ := log_move (h.unit z hz) (h.unit (iterateLog ψ n w) hx)
      exact h₁.trans (by unfold x; linarith only [h.move _ _ hx hz])
    have hh : 1/2*exp (28*u - n/2) ≤ exp (28*u-(↑(n+1):ℝ)/2) := by
      have h₁ : 1/2 ≤ exp (-(1/2)) := by
        rw [exp_neg,inv_eq_one_div]
        exact one_div_le_one_div_of_le (exp_pos _) (exp_at_most_two le_rfl)
      refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans ?_
      rw [←exp_add,exp_le_exp]
      push_cast
      linarith
    change ‖w - Complex.log (ψ x) - z‖ ≤ _
    rw [show w - Complex.log (ψ x) - z =
      -(z + Complex.log (ψ z) - w) - (Complex.log (ψ x) - Complex.log (ψ z)) by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    unfold x at *
    linarith only [he,hl,ih,hh]

lemma locates (hu : Scale L u) (hw : ‖w‖ ≤ exp (27*u)) (hz : ‖z‖ ≤ exp (28*u))
    (he : ‖z+Complex.log (ψ z)-w‖ ≤ exp (-(16*L/1000))) :
    ‖iterateLog ψ ⌈L⌉₊ w - z‖ ≤ exp (-(15*L/1000)) := by
  refine (h.contraction hw hz he (exp_pos _).le _).trans ?_
  rw [two_mul]
  exact exp_sum le_rfl (exp_chop (by linarith : -(16*L/1000)+1 ≤ -(16*L/1000)+1))
    (by linarith only [Nat.le_ceil L,hu.pay,hu.base.large]) (by linarith only [hu.base.large])
end Chart

end FabryGap
end

-- Bounds for the integer sheets in each angular cell.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def spin (j : ℤ) : ℂ := j * (2*π*Complex.I)
def sheets (u : ℝ) : ℕ := ⌈exp (24*u)⌉₊

lemma spin_norm (j : ℤ) : ‖spin j‖ = |(j:ℝ)| * (2*π) := by
  have hπ := pi_pos
  rw [spin,norm_mul,Complex.norm_intCast,norm_mul,Complex.norm_I,mul_one,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hπ.le]
  norm_num

lemma spin_min (j : ℤ) : |(j:ℝ)| ≤ ‖spin j‖ := by
  rw [spin_norm]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [two_le_pi])

lemma spin_max (j : ℤ) : ‖spin j‖ ≤ |(j:ℝ)| * 8 := by
  rw [spin_norm]
  exact mul_le_mul_of_nonneg_left (by linarith only [pi_le_four]) (abs_nonneg _)

lemma spin_sub (i j : ℤ) : spin (i-j) = spin i-spin j := by simp [spin,sub_mul]
lemma spin_add (i j : ℤ) : spin (i+j) = spin i+spin j := by simp [spin,add_mul]

variable {u L : ℝ}
lemma Scale.sheets_max (b : Scale L u) : (sheets u:ℝ) ≤ exp (25*u) :=
  (ceil_exp (show 0 ≤ 24*u by linarith only [b.wide])).trans
    (exp_le_exp.mpr (by linarith only [b.wide]))

lemma sheets_pos (u : ℝ) : 0 < sheets u := Nat.ceil_pos.mpr (exp_pos _)

lemma Scale.spin_bound (b : Scale L u) {j : ℤ} (hj : |j| ≤ 100*(sheets u:ℤ)) :
    ‖spin j‖ ≤ exp (26*u) := by
  have hj' : |(j:ℝ)| ≤ 100*(sheets u:ℝ) := by exact_mod_cast hj
  refine (spin_max j).trans ?_
  have h : |(j:ℝ)| * 8 ≤ 800*sheets u := by linarith only [hj']
  exact h.trans (exp_mul_to (exp_lift (by norm_num) le_rfl) b.sheets_max
    (Nat.cast_nonneg _) (by linarith only [b.wide]))

lemma Scale.cell_room (b : Scale L u) {x θ φ : ℝ} (hx : admitted u x)
    (hc : |φ-θ| ≤ exp (-(78*u))) : ‖(x:ℂ)+slide u (φ-θ)‖ ≤ exp (23*u) := by
  have hr : ‖slide u (φ-θ)‖ ≤ exp (22*u) := by
    rw [slide_norm]
    exact exp_mul_to le_rfl hc (abs_nonneg _) (by linarith)
  exact (norm_add_le _ _).trans (exp_sum (b.real_room hx.small) hr
    (by linarith only [b.wide]) (by linarith only [b.wide]))

end FabryGap
end

-- A near coincidence of exponentials determines a bounded sheet and an approximate preimage.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {L u w : ℝ} {ψ : ℂ → ℂ} {z : ℂ}

lemma scale_log (h : Grand L) {a : ℂ} (ha : ‖a - 1‖ ≤ exp (-(17*L/1000))) :
    a ≠ 0 ∧ ‖Complex.log a‖ ≤ exp (-(16*L/1000)) := by
  have hb : ‖a-1‖ ≤ 1/2 := ha.trans (exp_tiny (by linarith only [h.large])).le
  have hc : 0 < ‖a‖ := by linarith only [(log_region hb).2]
  exact ⟨norm_pos_iff.mp hc,(log_near hb).trans (exp_mul_to
    (exp_lift (by norm_num) le_rfl) ha (norm_nonneg _) (by linarith only [h.large]))⟩

lemma Chart.sheet (d : Chart u ψ) (b : Scale L u) (hz : ‖z‖ ≤ exp (23*u))
    (hw : |w| ≤ 21*u)
    (ha : ‖Complex.exp (z-w) * ψ z - 1‖ ≤ exp (-(17*L/1000))) :
    ∃ j : ℤ, |j| ≤ sheets u ∧
      ‖iterateLog ψ ⌈L⌉₊ (w+spin j) - z‖ ≤ exp (-(15*L/1000)) := by
  let a := Complex.exp (z-w) * ψ z
  have hu := b.wide
  have hz' := hz.trans (exp_le_exp.mpr (show 23*u ≤ 28*u by linarith))
  have hv := d.unit _ hz'
  have hψ : ψ z ≠ 0 := norm_pos_iff.mp (by linarith only [(log_region hv).2])
  obtain ⟨hn,hl⟩ := scale_log b.base ha
  have he : Complex.exp (z+Complex.log (ψ z)-w) = Complex.exp (Complex.log a) := by
    rw [Complex.exp_log hn,add_sub_right_comm,Complex.exp_add,Complex.exp_log hψ]
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  change z+Complex.log (ψ z)-w = Complex.log a + spin j at hj
  have hm : ‖(w:ℂ)‖ ≤ exp u := b.real_room (hw.trans (by linarith))
  have h₁ : ‖Complex.log (ψ z)‖ ≤ 1 := by linarith only [log_near hv,hv]
  have h₂ : ‖Complex.log a‖ ≤ 1 := hl.trans (exp_le_one_iff.mpr
    (by linarith only [b.base.large]))
  have htop : ‖spin j‖ ≤ exp (24*u) := by
    rw [show spin j = (z+Complex.log (ψ z)-w)-Complex.log a by rw [hj,add_sub_cancel_left]]
    have hc : exp (23*u) + exp u + 2 ≤ exp (24*u) :=
      exp_sum (merge (c := 23*u+1) le_rfl (by linarith))
        (exp_lift (by norm_num) le_rfl) (by linarith) (by linarith)
    linarith only [norm_sub_le (z+Complex.log (ψ z)-(w:ℂ)) (Complex.log a),
      norm_sub_le (z+Complex.log (ψ z)) (w:ℂ),norm_add_le z (Complex.log (ψ z)),hz,h₁,h₂,hm,hc]
  have hjs : |(j:ℝ)| ≤ sheets u := (spin_min j).trans (htop.trans (Nat.le_ceil _))
  refine ⟨j,by exact_mod_cast hjs,d.locates b ?_ hz' ?_⟩
  · exact (norm_add_le _ _).trans (exp_sum hm htop (by linarith) (by linarith))
  rw [show z + Complex.log (ψ z) - (w + spin j) = Complex.log a by
      rw [←sub_sub,hj,add_sub_cancel_right]]
  exact hl

end FabryGap
end

-- Every high angle lies on one of the controlled approximate inverse branches.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def highAngle (g : ℂ → ℂ) (t L u x φ : ℝ) :=
  |φ| ≤ 4 ∧ Lit g t L u x (spoke t φ)

def model (g : ℂ → ℂ) (t L u θ : ℝ) := drive g (spoke t θ) L u

def branch (ψ : ℂ → ℂ) (L : ℝ) (j : ℤ) (v : ℂ) := iterateLog ψ ⌈L⌉₊ (v+spin j)

def liftErr (L : ℝ) := exp (-(15*L/1000))

variable {L u t x θ φ : ℝ} {g : ℂ → ℂ} {k : ℝ → ℝ}

lemma Law.shift_eq (h : Law g t L u k) (hx : admitted u x) (θ φ : ℝ) :
    let z := (x:ℂ) + slide u (φ-θ)
    Complex.exp (z - argument L k x) * model g t L u θ z =
      deriv (traceAt g (spoke t φ) u) x / k x := by
  intro z
  rw [←slide_deriv h.data.hol t u θ φ x,trace_deriv h.data.hol _ L]
  unfold model argument
  have hk := h.positive hx
  have he : Complex.exp (z-↑(log (k x)-L)) = Complex.exp (L+z) / k x := by
    rw [Complex.ofReal_sub,show z-((log (k x):ℝ)- (L:ℂ)) = (L:ℂ)+z-log (k x) by ring,
      Complex.exp_sub,←Complex.ofReal_exp,exp_log hk]
  rw [he,div_mul_eq_mul_div]

lemma Law.locate (h : Law g t L u k) (hx : admitted u x) (ht : Fits g t L u x (k x))
    (hp : highAngle g t L u x φ) (hd : Chart u (model g t L u θ))
    (hc : |φ-θ| ≤ exp (-(78*u))) :
    ∃ j : ℤ, |j| ≤ sheets u ∧
      ‖branch (model g t L u θ) L j (argument L k x) - ((x:ℂ) + slide u (φ-θ))‖ ≤ liftErr L := by
  apply hd.sheet h.data.sz (h.data.sz.cell_room hx hc) (h.arg_bound hx)
  rw [h.shift_eq hx θ φ]
  exact h.relative hx ht hp.2

end FabryGap
end

-- Select at most one representative from every angular cell used by any sample.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

def cell (u θ : ℝ) := ⌊(θ+4)*exp (78*u)⌋₊
def available (g : ℂ → ℂ) (t L u θ : ℝ) := ∃ x, admitted u x ∧ highAngle g t L u x θ

structure Cover (g : ℂ → ℂ) (t L u : ℝ) (C : Finset ℝ) : Prop where
  size : (C.card:ℝ) ≤ exp (80*u)
  nice : ∀ θ ∈ C, Chart u (model g t L u θ)
  hit : ∀ φ, available g t L u φ → ∃ θ ∈ C, |φ-θ| ≤ exp (-(78*u))

variable {L u t θ φ : ℝ} {g : ℂ → ℂ}

lemma cell_close (ht : |θ| ≤ 4) (hp : |φ| ≤ 4) (he : cell u φ = cell u θ) :
    |φ-θ| ≤ exp (-(78*u)) := by
  have h₁ (z : ℝ) (hz : |z| ≤ 4) : (cell u z:ℝ) ≤ (z+4)*exp (78*u) :=
    Nat.floor_le (mul_nonneg (by linarith only [(abs_le.mp hz).1]) (exp_pos _).le)
  have h₂ (z : ℝ) : (z+4)*exp (78*u) < (cell u z:ℝ)+1 := by
    simpa [cell] using Nat.lt_succ_floor ((z+4)*exp (78*u))
  have hp₁ := h₁ _ hp
  have hp₂ := h₂ φ
  rw [he] at hp₁ hp₂
  rw [exp_neg,inv_eq_one_div,le_div_iff₀ (exp_pos _),←abs_of_pos (exp_pos (78*u)),
    ←abs_mul]
  exact abs_le.mpr ⟨by linarith only [h₂ θ,hp₁],by linarith only [h₁ _ ht,hp₂]⟩

theorem Growth.cover (h : Growth g t L u) : ∃ C, Cover g t L u C := by
  let active (n : ℕ) := ∃ θ, available g t L u θ ∧ cell u θ = n
  let K := ⌈exp (79*u)⌉₊
  let B := (Finset.range K).filter active
  let pick (n : ℕ) := if e : active n then e.choose else 0
  have spec (n) (hn : n ∈ B) : available g t L u (pick n) ∧ cell u (pick n) = n := by
    have e : active n := (Finset.mem_filter.mp hn).2
    simp only [pick,dif_pos e]
    exact e.choose_spec
  have hs := h.sz.wide
  refine ⟨B.image pick,?_,?_,?_⟩
  · have hcard := Finset.card_image_le (f := pick) (s := B)
    have hu := hcard.trans (Finset.card_filter_le _ _)
    rw [Finset.card_range] at hu
    exact (Nat.cast_le.mpr hu).trans ((ceil_exp (by linarith : 0 ≤ 79*u)).trans
      (exp_le_exp.mpr (by linarith)))
  · intro θ hθ
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hθ
    obtain ⟨x,hx,hp⟩ := (spec n hn).1
    exact chart_of_lit h hx hp.2
  intro φ hp
  have hφ : |φ| ≤ 4 := by obtain ⟨x,_,h'⟩ := hp; exact h'.1
  have hcap : cell u φ < K := by
    have hb : (φ+4)*exp (78*u) < exp (79*u) := by
      have hc : φ+4 ≤ exp 8 := by linarith only [(abs_le.mp hφ).2,add_one_le_exp 8]
      exact (exp_mul_le hc le_rfl (exp_pos _).le).trans_lt
        (exp_lt_exp.mpr (by linarith))
    exact (Nat.floor_lt (mul_nonneg (by linarith only [(abs_le.mp hφ).1])
      (exp_pos _).le)).mpr (hb.trans_le (Nat.le_ceil _))
  have hn : cell u φ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcap,φ,hp,rfl⟩
  obtain ⟨⟨x,_,hq⟩,he⟩ := spec _ hn
  exact ⟨_,Finset.mem_image_of_mem _ hn,cell_close hq.1 hφ he.symm⟩

end FabryGap
end

-- Associate every high direction with a page of a finite family of analytic branches.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

def around (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)

lemma in_around {N : ℕ} {j : ℤ} : j ∈ around N ↔ |j| ≤ N := by
  rw [around,Finset.mem_Icc,abs_le]

lemma count_around (N : ℕ) : (around N).card = 2*N+1 := by
  rw [around,Int.card_Icc]
  omega

abbrev Sheet := ℝ × ℤ

def book (C : Finset ℝ) (u : ℝ) := C ×ˢ around (sheets u)
def entryAt (g : ℂ → ℂ) (t L u : ℝ) (p : Sheet) := branch (model g t L u p.1) L p.2
def bearing (g : ℂ → ℂ) (t L u v : ℝ) (p : Sheet) :=
  p.1 + (entryAt g t L u p v).im / freq u

def Located (g : ℂ → ℂ) (t L u x v : ℝ) (C : Finset ℝ) :=
  ∀ φ, highAngle g t L u x φ →
    ∃ p ∈ book C u,
      |(entryAt g t L u p v).re-x| ≤ liftErr L ∧ |φ-bearing g t L u v p| ≤ liftErr L

variable {g : ℂ → ℂ} {t L u x v : ℝ} {C : Finset ℝ} {k : ℝ → ℝ}

lemma Cover.pages (c : Cover g t L u C) (b : Scale L u) :
    ((book C u).card:ℝ) ≤ exp (106*u) := by
  rw [book,Finset.card_product,count_around]
  push_cast
  have he : 2*(sheets u:ℝ)+1 ≤ exp (26*u) :=
    exp_sum_one (exp_mul_le (exp_lift (by norm_num) le_rfl) b.sheets_max (Nat.cast_nonneg _))
      (by linarith only [b.wide]) (by linarith only [b.wide])
  exact exp_mul_to c.size he (by positivity) (by linarith)

theorem Cover.locations (c : Cover g t L u C) (h : Law g t L u k)
    (hx : admitted u x) (ht : Fits g t L u x (k x)) :
    Located g t L u x (argument L k x) C := by
  intro φ hp
  obtain ⟨θ,hθ,hc⟩ := c.hit φ ⟨x,hx,hp⟩
  obtain ⟨j,hj,hb⟩ := h.locate hx ht hp (c.nice θ hθ) hc
  let p : Sheet := (θ,j)
  let z := entryAt g t L u p (argument L k x)
  have e : ‖z - ((x:ℂ)+slide u (φ-θ))‖ ≤ liftErr L := hb
  refine ⟨p,Finset.mem_product.mpr ⟨hθ,in_around.mpr hj⟩,?_,?_⟩
  · have hr := near_re e
    simpa [slide] using hr
  have hi := (Complex.abs_im_le_norm _).trans e
  simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,zero_add,slide,
    Complex.mul_I_im,Complex.ofReal_re] at hi
  have hf := freq_pos u
  have hq : 1 ≤ freq u := one_le_exp_iff.mpr (by linarith only [h.data.sz.wide])
  change |φ-(θ+z.im/freq u)| ≤ liftErr L
  have eq : φ-(θ+z.im/freq u) = -(z.im - freq u*(φ-θ))/freq u := by field_simp; ring
  rw [eq,abs_div,abs_neg,abs_of_pos hf]
  exact (div_le_self (abs_nonneg _) hq).trans hi

end FabryGap
end

-- Distinct roots cannot hit the same narrow angular interval.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {g : ℂ → ℂ} {t L u x v : ℝ} {C : Finset ℝ} {h : ℕ} {z : ℂ}

lemma turn_close {a b : ℝ} (he : |a-b| ≤ 1) :
    ‖turn a-turn b‖ ≤ 2*|a-b| := by
  have hn : ‖((a-b:ℝ):ℂ)*Complex.I‖ = |a-b| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  have hh : ‖turn (a-b)-1‖ ≤ 2*|a-b| :=
    (Complex.norm_exp_sub_one_le (hn.le.trans he)).trans_eq (by rw [hn])
  have eq : turn a-turn b = (turn (a-b)-1)*turn b := by
    rw [sub_mul,one_mul,←turn_add,sub_add_cancel]
  rwa [eq,norm_mul,turn_norm,mul_one]

lemma near_spokes {a b r : ℝ} {i j : ℂ} (hl : Grand L) (hh : 0 < h)
    (hh' : (h:ℝ) ≤ exp (L/1000)) (hz : ‖z‖ = exp r)
    (hi : i ∈ wheel h) (hj : j ∈ wheel h) (ei : i*z = spoke r a)
    (ej : j*z = spoke r b) (he : |a-b| ≤ 2*liftErr L) : i = j := by
  by_contra hne
  have hgap := phase_gap (wheel_phases hh _ hi) (wheel_phases hh _ hj) hne hh
    ((on_wheel hh hi).trans (on_wheel hh hj).symm)
  have hnorm : ‖i-j‖ = ‖turn a-turn b‖ := by
    apply mul_right_cancel₀ (exp_pos r).ne'
    conv_lhs => rhs; rw [←hz]
    rw [←norm_mul,sub_mul,ei,ej,spoke,spoke,←mul_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le,mul_comm]
  have hsmall : 4*liftErr L ≤ exp (-(L/100)) :=
    exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (exp_pos _).le
      (by linarith only [hl.large])
  have hs : |a-b| ≤ 1 := by
    have hp : 0 < liftErr L := exp_pos _
    have hl' : exp (-(L/100)) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hl.large])
    linarith only [he,hsmall,hp,hl']
  have hd : ‖i-j‖ ≤ exp (-(L/100)) := by
    rw [hnorm]
    linarith only [turn_close hs,he,hsmall]
  exact hgap.not_gt ((exp_mul_le hh' hd (norm_nonneg _)).trans_lt
    (exp_lt_one_iff.mpr (by linarith only [hl.large])))

lemma high_conversion (hx : admitted u x) (hl : Grand L)
    (hz : ‖z‖ = exp (moment t u x))
    (he : topRe g (moment t u x)-exp (9*L/10) ≤ (g z).re) :
    ∃ φ, highAngle g t L u x φ ∧ z = spoke (moment t u x) φ := by
  obtain ⟨φ,hφ,h⟩ := spoke_exists hz
  refine ⟨φ,⟨hφ,spoke_norm _ _,?_⟩,h⟩
  rwa [traceAt,spoke_dilate,←h]

end FabryGap
end

-- The analytic branch count also controls the number of nearly maximal rotations.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {g : ℂ → ℂ} {t L u x v : ℝ} {C : Finset ℝ} {h : ℕ} {z : ℂ}

theorem Located.net (p : Located g t L u x v C) (c : Cover g t L u C)
    (b : Scale L u) (hx : admitted u x) (hh : 0 < h) (hh' : (h:ℝ) ≤ exp (L/1000))
    (hz : ‖z‖ = exp (moment t u x)) (he : (g z).re = topRe g (moment t u x)) :
    ((leaders (wheel h) (rating g z) (exp (edgeLog L)/4)).card:ℝ) ≤ L^3 := by
  let I := leaders (wheel h) (rating g z) (exp (edgeLog L)/4)
  have hw : I ⊆ wheel h := leaders_sub ..
  have hl := b.base
  have f (i : ↥I) : ∃ φ, highAngle g t L u x φ ∧ i.val*z = spoke (moment t u x) φ := by
    apply high_conversion hx hl
    · rw [norm_mul,wheel_phases hh _ (hw i.prop),one_mul,hz]
    have e := (Finset.mem_filter.mp i.prop).2 1 (wheel_one hh)
    rw [rating,one_mul,he,rating] at e
    have hscale : exp (edgeLog L) ≤ exp (9*L/10) :=
      exp_le_exp.mpr (by unfold edgeLog; linarith only [hl.large])
    linarith only [e,hscale,exp_pos (edgeLog L)]
  choose φ lit heq using f
  choose idx inside _h close using fun i => p (φ i) (lit i)
  let M : ↥I → ↥(book C u) := fun i => ⟨idx i,inside i⟩
  have inj : Function.Injective M := by
    intro i j eq
    have e : idx i = idx j := congrArg Subtype.val eq
    have hj := close j
    rw [←e] at hj
    apply Subtype.ext
    apply near_spokes hl hh hh' hz (hw i.prop) (hw j.prop) (heq i) (heq j)
    obtain ⟨h₁,h₂⟩ := abs_le.mp (close i)
    obtain ⟨h₃,h₄⟩ := abs_le.mp hj
    exact abs_le.mpr ⟨by linarith only [h₂,h₃,h₁,h₄],by linarith only [h₂,h₃]⟩
  have hc := Fintype.card_le_of_injective M inj
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  refine (Nat.cast_le.mpr hc).trans ((c.pages b).trans ?_)
  rw [hl.lpow 3,exp_le_exp]
  push_cast
  linarith only [b.coupled,b.wide]

def Aligned (g : ℂ → ℂ) (t L u x : ℝ) (h : ℕ) :=
  0 < h ∧ (h:ℝ) ≤ exp (L/1000) ∧
  ∀ φ, highAngle g t L u x φ → ∃ θ : ℝ,
    turn θ = turn φ ^ h ∧ |θ| ≤ exp (-(20*u))

end FabryGap
end

-- Translate angular alignment at the high points into small residue arcs.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {P : ℂ[X]} {g : ℂ → ℂ} {t L u a X S x : ℝ} {h : ℕ}

lemma Scene.arcs (p : Scene P g t L u a X S) (hx : admitted u x) (ha : Aligned g t L u x h) :
    Arcs (pe P g) (moment t u x) (capAt g t u x+L^3)
      (capAt g t u x-exp (89*L/100)) (exp (-(20*u))) h := by
  let s := moment t u x
  let U := capAt g t u x
  have hl := p.fixed.large
  have rad (v : ℂ) (hv : ‖v‖ = 1) : ‖v*exp s‖ = exp s := by
    rw [norm_mul,hv,one_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  have bound (v : ℂ) (hv : ‖v‖ = 1) :
      ‖pe P g (v*exp s)‖ ≤ exp ((g (v*exp s)).re + L^3) := by
    have hh := p.frame hx
    have h₀ := hh.pol _ ((rad v hv).le.trans (exp_le_exp.mpr
      (show s ≤ 2*L by unfold s; linarith only [hh.top,hl.large])))
    rw [pe,norm_mul,Complex.norm_exp,add_comm]
    exact exp_mul_le h₀ le_rfl (exp_pos _).le
  refine ⟨ha.1,(exp_pos _).le,fun v hv => (bound v hv).trans (exp_le_exp.mpr
    (add_le_add_left (under_real p.growth.hol (rad v hv)) _)),fun v hv => ?_⟩
  rcases le_total (U-exp (9*L/10)) (g (v*exp s)).re with hh|hh
  · obtain ⟨φ,hφ,he⟩ := high_conversion hx hl (rad v hv) hh
    obtain ⟨θ,heq,hθ⟩ := ha.2.2 φ hφ
    have e : v = turn φ := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (exp_pos s).ne')
      rw [mul_comm]
      exact he
    right
    refine ⟨θ*Complex.I,by rw [e]; exact heq,?_⟩
    rwa [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  · left
    have he : L^3 + exp (89*L/100) ≤ exp (9*L/10) :=
      exp_sum (poly_toll hl (by decide)) le_rfl (by linarith only [hl.large])
        (by linarith only [hl.large])
    apply (bound v hv).trans
    exact exp_le_exp.mpr (by change _ ≤ U - _; linarith only [hh,he])

end FabryGap
end

-- The supply and center constraints hold uniformly for all admissible samples.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {P : ℂ[X]} {g : ℂ → ℂ} {t L u a X S x : ℝ} {h : ℕ} {k : ℝ → ℝ}

lemma Scene.stock (p : Scene P g t L u a X S) : exp (L+1000*u) ≤ X := by
  have b := p.growth.sz
  have ht := p.growth.increase (s := a) (by linarith only [p.edge,exp_pos (-u)])
  rw [exp_add]
  refine le_trans ?_ p.supply
  apply mul_le_mul (exp_le_exp.mpr ht) _ (exp_pos _).le ((exp_pos _).le)
  apply le_trans _ (pow_le_pow_left₀ b.base.pos.le ht _)
  rw [b.base.lpow 20,exp_le_exp]
  push_cast
  linarith only [b.coupled,b.wide]

lemma Scene.excess (p : Scene P g t L u a X S) : exp L ≤ X :=
  (exp_le_exp.mpr (by linarith only [p.growth.sz.wide] : L ≤ L+1000*u)).trans p.stock

lemma Law.center_lower (l : Law g t L u k) (hx : admitted u x) :
    window L ≤ freq u*k x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (l.low_log hx) (freq_pos _).le)
  rw [window,freq,←exp_add,exp_le_exp]
  linarith only [l.data.sz.base.large,hx.1,l.data.sz.wide]

lemma Law.center_upper (l : Law g t L u k) (hx : admitted u x) :
    freq u*k x ≤ exp (L+121*u) :=
  exp_mul_to le_rfl (l.up_log hx) (l.positive hx).le (by linarith only [l.data.sz.wide,hx.2])

lemma Scene.window (p : Scene P g t L u a X S) (l : Law g t L u k)
    (hx : admitted u x) (ht : Fits g t L u x (k x)) (ha : Aligned g t L u x h) :
    WindowData (pe P g) L u (freq u*k x) (moment t u x) a X (capAt g t u x) h := by
  have b := p.growth.sz
  have hi := l.center_upper hx
  have he := l.center_lower hx
  have hu : 0 ≤ capAt g t u x := by
    have ht : exp (-(32*u)) ≤ 1 := exp_le_one_iff.mpr (by linarith only [b.wide])
    exact (mul_nonneg (exp_pos _).le (sub_nonneg.mpr ht)).trans (p.growth.real_lower hx.small)
  exact ⟨b,entire_pe P p.growth.hol,p.arcs hx ha,ha.2.1,hu,he,
    (exp_reduce hi (he.trans hi) (by linarith only [b.wide])).trans p.stock,
    hi.trans (exp_le_exp.mpr (by linarith only [b.pay,b.wide])),
    p.excess,(p.range hx).2,p.at_tail hx ht⟩

end FabryGap
end

-- Convert the power barrier parameters into logarithmic grid coordinates.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial SupportCircle
variable {P : ℂ[X]} {g : ℂ → ℂ} {t L u a X S x δ w : ℝ} {h : ℕ} {k : ℝ → ℝ}

def Harvest : Prop :=
  ∀ (P : ℂ[X]) (g : ℂ → ℂ) (t L u a X S δ : ℝ) (M : ℕ) (k : ℝ → ℝ),
    Scene P g t L u a X S → Law g t L u k → (M:ℝ) ≤ L → 0 < δ →
    sparseUpTo (pe P g) (exp a) X δ M →
    ∃ (x : ℝ) (h : ℕ), admitted u x ∧ Fits g t L u x (k x) ∧ Aligned g t L u x h ∧
    ((within (freq u*k x) (window L) (marked (pe P g) (exp a) X)).card:ℝ) ≤
      2*window L*δ*(1+exp (-(3*u)))

lemma scene_output (p : Scene P g t L u a X S) (l : Law g t L u k)
    (hx : admitted u x) (ht : Fits g t L u x (k x)) (ha : Aligned g t L u x h)
    (hd : 0 < δ)
    (count : ((within (freq u*k x) (window L) (marked (pe P g) (exp a) X)).card:ℝ) ≤
      2*window L*δ*(1+exp (-(3*u)))) :
    ∃ (s : ℝ) (v : ℂ) (B : Finset (ZMod h)),
      t ≤ s ∧ s ≤ a ∧ exp L ≤ X ∧ Frame P g s L ∧ Projection P g s L (δ*(1+exp (-u))) v B := by
  letI : NeZero h := ⟨ha.1.ne'⟩
  let s := moment t u x
  obtain ⟨v,hv,he,_⟩ := real_max p.growth.hol s
  obtain ⟨C,cover⟩ := p.growth.cover
  have net := (cover.locations l hx ht).net cover p.growth.sz hx ha.1 ha.2.1 hv he
  have win := p.window l hx ht ha
  change WindowData _ _ _ _ _ _ _ (topRe g s) _ at win
  rw [←he] at win
  exact ⟨s,v,_,(p.range hx).1,(p.range hx).2,p.excess,p.frame hx,
    window_projection win hv net hd.le count⟩

set_option maxRecDepth 4500 in
lemma growth_of_band (hb : Band g t L w) (hg : Entire g) (hl : Grand L)
    (hw : exp 1000000 ≤ w) : Growth g t L (log w) := by
  have wp := (exp_pos _).trans_le hw
  have hw' := log_le_log (exp_pos _) hw
  rw [log_exp] at hw'
  have he (n : ℕ) : exp ((n:ℝ)*log w) = w^n := by rw [exp_nat_mul,exp_log wp]
  have hc := log_le_log (pow_pos wp 98) hb.margin
  rw [log_pow] at hc
  push_cast at hc
  refine ⟨hg,⟨hl,hw',hc⟩,hb.height_eq,fun x hx => ?_⟩
  have eh : freq (log w) = w^100 := by simpa [freq] using he 100
  have hv : |x/freq (log w)| ≤ 1/w^65 := by
    rw [abs_div,abs_of_pos (freq_pos _),div_le_div_iff₀ (freq_pos _) (pow_pos wp _),one_mul,eh]
    have eq : exp (35*log w) = w^35 := by simpa using he 35
    rw [eq] at hx
    exact (mul_le_mul_of_nonneg_right hx (pow_pos wp _).le).trans_eq (by rw [←pow_add])
  have ht := hb.control _ hv
  rw [←eh,mul_div_cancel₀ _ (freq_pos _).ne'] at ht
  exact ht

end FabryGap
end

-- One successful sample for each set of parameters completes the whole descent.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial SupportCircle

theorem transfer_of_harvest (h : Harvest) : Transfer := by
  apply transfer_of_produce
  intro P hp S hs
  refine ⟨exp 1000000,by linarith only [add_one_le_exp 1000000],fun M => ?_⟩
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp
    ((fixed_eventual hp S).and ((eventually_ge_atTop (M:ℝ)).and (eventually_ge_atTop (1:ℝ))))
  refine ⟨L₀,(h₀ _ le_rfl).2.2,?_⟩
  intro g hg hz hb t L w a X δ band hw hl ht ha he hd _ hx sp
  obtain ⟨f,hm,_⟩ := h₀ L hl
  have wp := (exp_pos _).trans_le hw
  have inc : exp (-log w) = 1/w := by rw [exp_neg,exp_log wp,one_div]
  have p : Scene P g t L (log w) a X S := ⟨growth_of_band band hg f.large hw,f,hz,hb,ht,ha,
    he.trans inc.symm,hx⟩
  obtain ⟨k,hk⟩ := p.growth.law
  obtain ⟨x,n,h1,h2,h3,h4⟩ := h P g t L (log w) a X S δ M k p hk hm hd sp
  obtain ⟨s,v,B,lo,hi,cap,fr,pr⟩ := scene_output p hk h1 h2 h3 hd h4
  rw [inc] at pr
  exact ⟨s,v,n,B,lo,hi,cap,fr,pr⟩

end FabryGap
end

-- Compare the real parts of branches by reflecting them over the real axis.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped ComplexConjugate Classical

def extent (u : ℝ) := 2*exp (26*u)
def mirror (g : ℂ → ℂ) (t L u : ℝ) (p : Sheet) (w : ℂ) :=
  entryAt g t L u p w + conj (entryAt g t L u p (conj w))
def compareAt (g : ℂ → ℂ) (t L u : ℝ) (p q : Sheet) (w : ℂ) :=
  mirror g t L u p w - mirror g t L u q w

variable {g : ℂ → ℂ} {t L u : ℝ} {C : Finset ℝ} {p q : Sheet} {w : ℂ}

lemma extent_pos (u : ℝ) : 0 < extent u := by unfold extent; positivity
lemma Scale.extent_small (b : Scale L u) : extent u ≤ exp (log L) :=
  exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (exp_pos _).le
    (by linarith only [b.coupled,b.wide])

lemma Scale.inside_extent (b : Scale L u) {v : ℝ} (hv : |v| ≤ 21*u)
    {j : ℤ} (hj : |j| ≤ 100*(sheets u:ℤ)) : ‖(v:ℂ)+spin j‖ ≤ extent u := by
  have ht := (b.real_room (hv.trans (by linarith only [b.wide]))).trans
    (exp_le_exp.mpr (show u ≤ 26*u by linarith only [b.wide]))
  rw [extent,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ht (b.spin_bound hj))

lemma Scale.shift_room (b : Scale L u) {j : ℤ} (hj : |j| ≤ sheets u)
    (hw : ‖w‖ ≤ 21*extent u) : ‖w+spin j‖ < exp (27*u) := by
  have hs := b.spin_bound (j := j) (by omega)
  have he : 43*exp (26*u) < exp (27*u) := by
    exact (exp_mul_le (exp_lift (by norm_num : (0:ℝ) ≤ 43) le_rfl) le_rfl
      (exp_pos _).le).trans_lt (exp_lt_exp.mpr (by linarith only [b.wide]))
  unfold extent at hw
  linarith only [norm_add_le w (spin j),hs,hw,he]

lemma mirror_real (g : ℂ → ℂ) (t L u : ℝ) (p : Sheet) (v : ℝ) :
    mirror g t L u p v = ↑(2 * (entryAt g t L u p v).re) := by
  rw [mirror,Complex.conj_ofReal]
  apply Complex.ext <;> simp <;> ring

end FabryGap
end

-- All pairwise real-part comparisons are analytic on a larger common disk.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped ComplexConjugate Classical
namespace Cover
variable {g : ℂ → ℂ} {t L u : ℝ} {C : Finset ℝ} {p q : Sheet} {w : ℂ}
  (c : Cover g t L u C) (b : Scale L u)

include c b

lemma page (hp : p ∈ book C u) (hw : ‖w‖ ≤ 21*extent u) :
    DifferentiableAt ℂ (entryAt g t L u p) w ∧ ‖entryAt g t L u p w‖ ≤ exp (28*u) := by
  obtain ⟨hc,hj⟩ := Finset.mem_product.mp hp
  have hd := c.nice _ hc
  have hu := b.shift_room (in_around.mp hj) hw
  refine ⟨?_,hd.bounded hu.le _⟩
  have he : DifferentiableAt ℂ (iterateLog (model g t L u p.1) ⌈L⌉₊) (w+spin p.2) :=
    (hd.analytic _ _ (by rw [mem_ball,dist_zero_right]; exact hu)).differentiableAt
  have h₁ : DifferentiableAt ℂ (fun z => z+spin p.2) w := differentiableAt_id.add_const _
  exact (he.hasDerivAt.comp_of_eq w h₁.hasDerivAt rfl).differentiableAt

lemma reflect (hp : p ∈ book C u) (hw : ‖w‖ ≤ 21*extent u) :
    DifferentiableAt ℂ (mirror g t L u p) w ∧ ‖mirror g t L u p w‖ ≤ 2*exp (28*u) := by
  obtain ⟨hd,h₁⟩ := c.page b hp hw
  obtain ⟨hc,h₂⟩ := c.page b hp (w := conj w) (by rwa [Complex.norm_conj])
  have he := hc.conj_conj
  rw [starRingEnd_apply,starRingEnd_apply,star_star] at he
  refine ⟨hd.fun_add he,?_⟩
  rw [mirror,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ ((Complex.norm_conj _).le.trans h₂))

lemma compare_hol (hp : p ∈ book C u) (hq : q ∈ book C u) :
    AnalyticOnNhd ℂ (compareAt g t L u p q) (closedBall 0 (20*extent u)) := by
  have hd : DifferentiableOn ℂ (compareAt g t L u p q) (ball 0 (21*extent u)) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    exact ((c.reflect b hp hz.le).1.fun_sub (c.reflect b hq hz.le).1).differentiableWithinAt
  apply (hd.analyticOnNhd isOpen_ball).mono
  intro z hz
  rw [mem_closedBall] at hz
  exact mem_ball.mpr (hz.trans_lt (by linarith only [extent_pos u]))

lemma compare_size (hp : p ∈ book C u) (hq : q ∈ book C u) (hw : ‖w‖ ≤ 20*extent u) :
    ‖compareAt g t L u p q w‖ ≤ exp (29*u) := by
  have hw' : ‖w‖ ≤ 21*extent u := by linarith only [hw,extent_pos u]
  have h₀ : 4*exp (28*u) ≤ exp (29*u) := exp_mul_to (exp_lift (by norm_num) le_rfl)
    le_rfl (exp_pos _).le (by linarith only [b.wide])
  unfold compareAt
  refine (norm_sub_le _ _).trans ?_
  linarith only [h₀,(c.reflect b hp hw').2,(c.reflect b hq hw').2]
end Cover

end FabryGap
end

-- The interpolation order easily covers the precision while its logarithmic cost is small.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
def quota (L : ℝ) := exp (90*log L/100)
def precision (L : ℝ) := exp (93*log L/100)
def nodes (L : ℝ) := ⌈exp (94*log L/100)⌉₊
def dust (L : ℝ) := exp (-precision L)

namespace Grand
variable {L : ℝ} (h : Grand L)
include h

lemma ample : 10^9*log L ≤ exp (log L/100) := by
  let y := log L/500
  have h₀ : y ≤ exp y := by linarith only [add_one_le_exp y]
  have hh : 2000 ≤ exp y := by unfold y at *; linarith only [h.logs,h₀]
  have h₁ : 2000^4*y ≤ (exp y)^4*exp y :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hh 4) h₀
      (by unfold y; linarith only [h.logs]) (by positivity)
  rw [←pow_succ,←exp_nat_mul] at h₁
  have he : (↑(4+1:ℕ):ℝ)*y = log L/100 := by unfold y; push_cast; ring
  rw [he] at h₁
  unfold y at h₁
  linarith only [h₁,h.logs]

lemma room_exp : exp (98*log L/100) ≤ L/1000 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000)]
  refine le_trans ?_ (exp_log h.pos).le
  exact exp_mul_to le_rfl (exp_lift (by norm_num) le_rfl) (by norm_num)
    (by linarith only [h.logs])

lemma node_count : (nodes L:ℝ) ≤ exp (95*log L/100) :=
  (ceil_exp (by linarith only [h.logs] : 0 ≤ 94*log L/100)).trans
    (exp_le_exp.mpr (by linarith only [h.logs]))

lemma node_cost :
    -L/100 + (nodes L:ℝ)*(log L+100*log L+5)+1 ≤ -precision L := by
  have hb : log L+100*log L+5 ≤ exp (log L/100) := by linarith only [h.ample,h.logs]
  have hc : (nodes L:ℝ)*(log L+100*log L+5) ≤ exp (98*log L/100) :=
    exp_mul_to h.node_count hb (by linarith only [h.logs]) (by linarith only [h.logs])
  have hd : precision L ≤ exp (98*log L/100) := exp_le_exp.mpr (by linarith only [h.logs])
  linarith only [h.room_exp,hc,hd,h.large]

lemma node_decay {u : ℝ} (hu : 98*u ≤ log L) :
    29*u - nodes L + 1 ≤ -precision L := by
  have hv : 29*u+1 ≤ exp (log L/100) := by linarith only [hu,h.ample,h.logs]
  have hq : (29*u+1)+precision L ≤ exp (94*log L/100) :=
    exp_sum hv le_rfl (by linarith only [h.logs]) (by linarith only [h.logs])
  have hn : exp (94*log L/100) ≤ nodes L := Nat.le_ceil _
  linarith only [hq,hn]
end Grand

end FabryGap
end

-- Extract separated nodes greedily and bound clusters by their extreme indices.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

def Spaced (K : Finset ℕ) (v : ℕ → ℝ) (d : ℝ) :=
  ∀ i ∈ K, ∀ j ∈ K, i ≤ j → ((j:ℝ)-i)*d ≤ v j - v i

variable {K S : Finset ℕ} {v : ℕ → ℝ} {d r : ℝ}

lemma Spaced.mono (h : Spaced K v d) (hs : S ⊆ K) : Spaced S v d :=
  fun _ hi _ hj => h _ (hs hi) _ (hs hj)

lemma Spaced.cost (h : Spaced K v d) (hd : 0 < d) (hr : 0 ≤ r)
    (small : ∀ i ∈ K, ∀ j ∈ K, v j-v i ≤ r) : (K.card:ℝ) ≤ 1+r/d := by
  rcases K.eq_empty_or_nonempty with e|ne
  · rw [e,Finset.card_empty,Nat.cast_zero]
    positivity
  let i := K.min' ne
  let j := K.max' ne
  have hi : i ∈ K := K.min'_mem _
  have hj : j ∈ K := K.max'_mem _
  have he : i ≤ j := K.min'_le _ hj
  have hs : K ⊆ Finset.Icc i j :=
    fun z hz => Finset.mem_Icc.mpr ⟨K.min'_le z hz,K.le_max' z hz⟩
  have hc := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hs)
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hc
  have h₁ := (le_div_iff₀ hd).mpr ((h i hi j hj he).trans (small i hi j hj))
  linarith only [h₁,hc]

lemma Spaced.cluster (h : Spaced K v d) (hd : 0 < d) (hr : 0 ≤ r) (x : ℝ) :
    (((K.filter fun i => |v i-x| ≤ r).card):ℝ) ≤ 1+2*r/d := by
  refine (h.mono (Finset.filter_subset _ _)).cost hd (by positivity) ?_
  intro i hi j hj
  have hi' := (abs_le.mp (Finset.mem_filter.mp hi).2).1
  have hj' := (abs_le.mp (Finset.mem_filter.mp hj).2).2
  linarith only [hi',hj']

lemma Spaced.choose (h : Spaced K v d) (hd : 0 < d) (hr : 0 ≤ r) (m : ℕ)
    (hc : m*(1+2*r/d) < (K.card:ℝ)) :
    ∃ S ⊆ K, S.card = m ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r ≤ |v i-v j| := by
  induction m generalizing K with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
  | succ m ih =>
    have ne : K.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
      ((show 0 ≤ (↑(m+1):ℝ)*(1+2*r/d) by positivity).trans_lt hc))
    obtain ⟨i,hi⟩ := ne
    let B := K.filter fun j => |v j-v i| ≤ r
    have hb := h.cluster hd hr (v i)
    have e := Finset.card_sdiff_of_subset (show B ⊆ K from Finset.filter_subset _ _)
    have es : ((K \ B).card:ℝ) = (K.card:ℝ)-B.card := by
      rw [e,Nat.cast_sub (Finset.card_filter_le ..)]
    rw [Nat.cast_succ] at hc
    have hc' : (m:ℝ)*(1+2*r/d) < (↑(K \ B).card:ℝ) := by
      change (B.card:ℝ) ≤ _ at hb
      linarith only [es,hc,hb]
    obtain ⟨S,hS,card,sep⟩ := ih (h.mono Finset.sdiff_subset) hc'
    have far (j) (hj : j ∈ S) : r < |v j-v i| := by
      obtain ⟨hm,out⟩ := Finset.mem_sdiff.mp (hS hj)
      exact lt_of_not_ge fun he => out (Finset.mem_filter.mpr ⟨hm,he⟩)
    have hni : i ∉ S := by intro hw; have he := far i hw; simp at he; linarith
    refine ⟨insert i S,Finset.insert_subset hi (hS.trans Finset.sdiff_subset),
      by rw [Finset.card_insert_of_notMem hni,card],?_⟩
    intro x hx₀ y hy₀ ne
    rcases Finset.mem_insert.mp hx₀ with rfl|hx
    · rcases Finset.mem_insert.mp hy₀ with rfl|hy
      · exact False.elim (ne rfl)
      rw [abs_sub_comm]
      exact (far _ hy).le
    rcases Finset.mem_insert.mp hy₀ with rfl|hy
    · exact (far _ hx).le
    exact sep _ hx _ hy ne

end FabryGap
end

-- A dense real mesh pays for interpolation of every comparison.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def mesh (L : ℝ) := exp (3*L/10)
def argStep (L u : ℝ) := exp (-(3*L/10 + 40*u))

lemma argStep_pos (L u : ℝ) : 0 < argStep L u := exp_pos _

def Stable (g : ℂ → ℂ) (C : Finset ℝ) (t L u v : ℝ) : Prop :=
  ∀ p ∈ book C u, ∀ q ∈ book C u, ‖compareAt g t L u p q v‖ ≤ exp (-(L/100)) →
    ∀ w : ℂ, ‖w‖ ≤ extent u → ‖compareAt g t L u p q w‖ ≤ dust L

variable {g : ℂ → ℂ} {t L u : ℝ} {C : Finset ℝ}

lemma Scale.cluster_total (b : Scale L u) :
    (nodes L:ℝ)*(1+2*exp (-(100*log L))/argStep L u) ≤ exp (3*L/10 - 500*u) := by
  have hl := b.base
  have hp : 2*exp (-(100*log L))/argStep L u ≤ exp (3*L/10-80*log L) := by
    rw [div_le_iff₀ (argStep_pos _ _),argStep,←exp_add]
    exact exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (exp_pos _).le
      (by linarith only [b.coupled,hl.logs,b.wide])
  have hc : 1+2*exp (-(100*log L))/argStep L u ≤ exp (3*L/10-70*log L) := by
    rw [add_comm]
    exact exp_sum_one hp (by linarith only [hl.logs]) (by linarith only [hl.logroom,hl.logs])
  have hpos := argStep_pos L u
  exact exp_mul_to hl.node_count hc (by positivity)
    (by linarith only [b.coupled,hl.logs,b.wide])

lemma Scale.in_extent (b : Scale L u) {v : ℝ} (h : |v| ≤ 21*u) :
    ‖(v:ℂ)‖ ≤ extent u := by
  have he := b.real_room (h.trans (by linarith only [b.wide]))
  unfold extent
  have hm : exp u ≤ exp (26*u) := exp_le_exp.mpr (by linarith only [b.wide])
  linarith only [he,hm,exp_pos u]

lemma bounded_union {α β : Type} [DecidableEq β] {S : Finset α} {f : α → Finset β} {B : ℝ}
    (h : ∀ i ∈ S, ((f i).card:ℝ) ≤ B) : ((S.biUnion f).card:ℝ) ≤ S.card*B := by
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  simpa using Finset.sum_le_card_nsmul S (fun i => ((f i).card:ℝ)) B h

end FabryGap
end

-- Discard the unstable mesh points simultaneously for all pairs.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
namespace Cover
variable {g : ℂ → ℂ} {t L u : ℝ} {C : Finset ℝ} {p q : Sheet} {K : Finset ℕ} {v : ℕ → ℝ}

def failures (K : Finset ℕ) (v : ℕ → ℝ) (g : ℂ → ℂ) (t L u : ℝ) (p q : Sheet) :=
  K.filter fun i => ‖compareAt g t L u p q (v i)‖ ≤ exp (-(L/100)) ∧
    ¬ ∀ w : ℂ, ‖w‖ ≤ extent u → ‖compareAt g t L u p q w‖ ≤ dust L

lemma unstable_pair (c : Cover g t L u C) (b : Scale L u)
    (hp : p ∈ book C u) (hq : q ∈ book C u) (hK : Spaced K v (argStep L u))
    (hv : ∀ i ∈ K, |v i| ≤ 21*u) :
    ((failures K v g t L u p q).card:ℝ) ≤ exp (3*L/10 - 500*u) := by
  let S := failures K v g t L u p q
  have hs : S ⊆ K := Finset.filter_subset _ _
  by_contra! bad
  obtain ⟨T,ht,hn,hsep⟩ := (hK.mono hs).choose (argStep_pos _ _) (exp_pos _).le
    (nodes L) (b.cluster_total.trans_lt bad)
  have e : S.Nonempty := Finset.card_pos.mp
    (Nat.cast_pos (α := ℝ) |>.mp ((exp_pos _).trans bad))
  obtain ⟨i,hi⟩ := e
  apply (Finset.mem_filter.mp hi).2.2
  intro w hw
  apply interpolate_log T (fun j => (v j:ℂ)) (extent_pos u) b.extent_small
    (show 0 ≤ log L + 100*log L by linarith only [b.base.logs])
    (c.compare_hol b hp hq) (fun z hz => c.compare_size b hp hq hz)
    (d := -(L/100)) (fun i hi => (Finset.mem_filter.mp (ht hi)).2.1)
    (fun i hi => b.in_extent (hv i (hs (ht hi)))) _ hw
  · rw [hn]; linarith only [b.base.node_cost]
  · rw [hn]; exact b.base.node_decay b.coupled
  intro i hi j hj ne
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hsep _ hi _ hj ne

theorem unstable (c : Cover g t L u C) (b : Scale L u) (hK : Spaced K v (argStep L u))
    (hv : ∀ i ∈ K, |v i| ≤ 21*u) :
    ((K.filter fun i => ¬ Stable g C t L u (v i)).card:ℝ) ≤ exp (3*L/10-200*u) := by
  let U := book C u
  let f := fun y : Sheet × Sheet => failures K v g t L u y.1 y.2
  have incl : (K.filter fun i => ¬ Stable g C t L u (v i)) ⊆ (U ×ˢ U).biUnion f := by
    intro i hi
    obtain ⟨hm,h⟩ := Finset.mem_filter.mp hi
    by_contra he
    apply h
    intro p hp q hq hsmall
    exact Classical.byContradiction fun hn => he (Finset.mem_biUnion.mpr
      ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,Finset.mem_filter.mpr ⟨hm,hsmall,hn⟩⟩)
  refine (Nat.cast_le.mpr (Finset.card_le_card incl)).trans ?_
  have hb := bounded_union (S := U ×ˢ U) (f := f) (B := exp (3*L/10-500*u))
    (fun y hy => c.unstable_pair b (Finset.mem_product.mp hy).1 (Finset.mem_product.mp hy).2 hK hv)
  rw [Finset.card_product,Nat.cast_mul] at hb
  exact hb.trans (exp_mul_to (exp_mul_le (c.pages b) (c.pages b) (Nat.cast_nonneg _))
    le_rfl (exp_pos _).le (by linarith only [b.wide]))
end Cover

end FabryGap
end

-- Measure an angular error by a short real representative of the multiplied angle.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def Hits (h : ℕ) (x ε : ℝ) := ∃ θ : ℝ, turn θ = turn (h*x) ∧ |θ| ≤ ε
variable {x y z ε δ u : ℝ} {h : ℕ}

lemma turn_sub (a b : ℝ) : turn (a-b) = turn a / turn b := by
  rw [turn,turn,turn,Complex.ofReal_sub,sub_mul,Complex.exp_sub]

lemma Hits.weaken (p : Hits h x ε) (he : ε ≤ δ) : Hits h x δ := by
  obtain ⟨θ,hθ,hw⟩ := p
  exact ⟨θ,hθ,hw.trans he⟩

lemma Hits.add (p : Hits h x ε) (q : Hits h y δ) : Hits h (x+y) (ε+δ) := by
  obtain ⟨θ,hθ,h₁⟩ := p
  obtain ⟨φ,hφ,h₂⟩ := q
  exact ⟨θ+φ,by rw [turn_add,hθ,hφ,mul_add,turn_add],
    (abs_add_le _ _).trans (add_le_add h₁ h₂)⟩

lemma Hits.sub (p : Hits h x ε) (q : Hits h y δ) : Hits h (x-y) (ε+δ) := by
  obtain ⟨θ,hθ,h₁⟩ := p
  obtain ⟨φ,hφ,h₂⟩ := q
  exact ⟨θ-φ,by rw [turn_sub,hθ,hφ,mul_sub,turn_sub],
    (abs_sub _ _).trans (add_le_add h₁ h₂)⟩

lemma Hits.transport (p : Hits h x ε) (he : |y-x| ≤ δ) : Hits h y (ε+h*δ) := by
  have hq : Hits h (y-x) (h*δ) := ⟨h*(y-x),rfl,by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)⟩
  simpa only [add_sub_cancel] using p.add hq

lemma hits_zero (h : ℕ) : Hits h 0 0 := ⟨0,by simp,by simp⟩

def roundAngle (x : ℝ) := (turn x).arg

lemma round_small (x : ℝ) : |roundAngle x| ≤ 4 :=
  (abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩).trans pi_le_four

lemma round_turn (x : ℝ) : turn (roundAngle x) = turn x := by
  have hh := Complex.norm_mul_exp_arg_mul_I (turn x)
  rwa [turn_norm,Complex.ofReal_one,one_mul] at hh

lemma round_bound (hu : 1000000 ≤ u) (x : ℝ) :
    cell (3*u) (roundAngle x) < ⌈exp (237*u)⌉₊ := by
  have hx := abs_le.mp (round_small x)
  have hc : roundAngle x+4 ≤ exp 8 := by linarith only [hx.2,add_one_le_exp 8]
  have he := exp_mul_le hc le_rfl (exp_pos (78*(3*u))).le
  apply (Nat.floor_lt (mul_nonneg (by linarith only [hx.1]) (exp_pos _).le)).mpr
  exact (he.trans_lt (exp_lt_exp.mpr (by linarith : 8+78*(3*u) < 237*u))).trans_le (Nat.le_ceil _)

end FabryGap
end

-- One denominator localizes all the seed angles by finite pigeonhole.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

def tolerance (u : ℝ) := exp (-(200*u))
lemma tol_pos (u : ℝ) : 0 < tolerance u := exp_pos _

variable {u L : ℝ}

lemma Scale.period_cost (b : Scale L u) {m : ℕ} (hm : (m:ℝ) ≤ exp (81*u)) :
    (↑(⌈exp (237*u)⌉₊ ^ m):ℝ) ≤ exp (quota L) := by
  rw [Nat.cast_pow]
  have h := ceil_exp (show 0 ≤ 237*u by linarith only [b.wide])
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h _).trans ?_
  rw [←exp_nat_mul,exp_le_exp]
  have hp : 237*u+1 ≤ exp u := by linarith only [b.room (by norm_num : (238:ℝ) ≤ 1000000),b.wide]
  exact exp_mul_to hm hp (by linarith only [b.wide])
    (by linarith only [b.coupled,b.wide])

lemma Scale.quota_limit (b : Scale L u) : quota L ≤ L/1000 :=
  (exp_le_exp.mpr (by linarith only [b.base.logs])).trans b.base.room_exp

theorem simultaneous (b : Scale L u) (S : Finset ℝ) (hc : (S.card:ℝ) ≤ exp (81*u)) :
    ∃ h : ℕ, 0 < h ∧ (h:ℝ) ≤ exp (quota L) ∧ ∀ x ∈ S, Hits h x (tolerance u) := by
  let N := ⌈exp (237*u)⌉₊
  let M := N^S.card
  let f : Fin (M+1) → ↥S → Fin N := fun i x =>
    ⟨cell (3*u) (roundAngle (i.val*x.val)),round_bound b.wide _⟩
  have low (i j : Fin (M+1)) (hij : i.val < j.val) (he : f i = f j) :
      ∀ x ∈ S, Hits (j.val-i.val) x (tolerance u) := by
    intro x hx
    have hc' := congrArg Fin.val (congrFun he.symm ⟨x,hx⟩)
    have h := cell_close (round_small (i.val*x)) (round_small (j.val*x)) hc'
    refine ⟨roundAngle (j.val*x)-roundAngle (i.val*x),?_,?_⟩
    · rw [turn_sub,round_turn,round_turn,Nat.cast_sub hij.le,sub_mul,turn_sub]
    exact h.trans (exp_le_exp.mpr (by linarith only [b.wide]))
  have he (i j : Fin (M+1)) (hij : i.val < j.val) (e : f i = f j) :
      ∃ h : ℕ, 0 < h ∧ (h:ℝ) ≤ exp (quota L) ∧ ∀ x ∈ S, Hits h x (tolerance u) := by
    have hle : j.val-i.val ≤ M := by omega
    exact ⟨_,Nat.sub_pos_of_lt hij,(Nat.cast_le.mpr hle).trans (b.period_cost hc),low i j hij e⟩
  have hn : Fintype.card (↥S → Fin N) < Fintype.card (Fin (M+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hn
  rcases lt_or_gt_of_ne (mt Fin.ext ne) with h|h
  · exact he i j h eq
  exact he j i h eq.symm

end FabryGap
end

-- A half-period in a residue walk gives a connection among three indices.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

namespace Path
variable {D B : ℤ}

def spot (D B : ℤ) (i : ℕ) := ((i:ℤ)*B) % D

lemma reduce (h : 0 < D) {r : ℤ} (hr : 0 ≤ r) (hu : r < 2*D) :
    r % D = r ∨ r % D = r - D := by
  rcases lt_or_ge r D with h₁|h₁
  · exact Or.inl (Int.emod_eq_of_lt hr h₁)
  right
  have he := Int.add_emod_right (r-D) D
  rw [sub_add_cancel] at he
  exact he.trans (Int.emod_eq_of_lt (by omega) (by omega))

lemma spot_step (h : 0 < D) (hb : 0 ≤ B) (hl : B < D) (i : ℕ) :
    spot D B (i+1) = spot D B i + B ∨
    spot D B (i+1) = spot D B i + B - D := by
  have h₀ := Int.emod_nonneg ((i:ℤ)*B) h.ne'
  have h₁ := Int.emod_lt_of_pos ((i:ℤ)*B) h
  have e := reduce h (show 0 ≤ ((i:ℤ)*B) % D + B by omega)
    (by omega)
  rw [Int.emod_add_emod] at e
  unfold spot
  rw [Int.natCast_add,Int.natCast_one,add_mul,one_mul]
  exact e

lemma half_period (h : 0 < D) (hb : 0 < B) (hl : B < D) :
    ∃ i : ℕ, (i:ℤ) ≤ D ∧
      (2*spot D B i = D ∨ 2*spot D B i = B ∨ 2*spot D B i = B+D) := by
  have ret : ∃ n : ℕ, 0 < n ∧ spot D B n = 0 := by
    refine ⟨D.toNat,by omega,?_⟩
    rw [spot,Int.toNat_of_nonneg h.le,Int.mul_emod_right]
  let n := Nat.find ret
  obtain ⟨hn,he⟩ := Nat.find_spec ret
  change 0 < n at hn
  change (n:ℤ)*B % D = 0 at he
  have hnD : n ≤ D.toNat := Nat.find_min' ret
    ⟨by omega,by rw [spot,Int.toNat_of_nonneg h.le,Int.mul_emod_right]⟩
  let i := (n+1)/2
  let r := spot D B i
  have hr : 0 ≤ r := Int.emod_nonneg _ h.ne'
  have hr' : r < D := Int.emod_lt_of_pos _ h
  have hd : 2*r % D = (2*(i:ℤ)*B) % D := by
    rw [two_mul,two_mul,add_mul]
    exact (Int.add_emod ((i:ℤ)*B) ((i:ℤ)*B) D).symm
  have e := reduce h (show 0 ≤ 2*r by omega) (by omega)
  refine ⟨i,by omega,?_⟩
  change 2*r = D ∨ 2*r = B ∨ 2*r = B+D
  rcases (show 2*(i:ℤ) = n ∨ 2*(i:ℤ) = (n:ℤ)+1 by omega) with h₁|h₁
  · rw [h₁,he] at hd
    have hne : r ≠ 0 := fun eq => Nat.find_min ret (show i < n by omega) ⟨by omega,eq⟩
    omega
  rw [h₁,add_mul,one_mul,←Int.emod_add_emod,he,zero_add,Int.emod_eq_of_lt hb.le hl] at hd
  omega
end Path

end FabryGap
end

-- Each modular step, including a wrap, is the difference of two available reflections.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

namespace Path

def Steps (K : Finset ℤ) (H h : ℕ) (X : ℤ → ℝ) (ε : ℝ) :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ j : ℤ, |j| ≤ 10*(H:ℤ) →
    Hits h (X (j+2*(a-b))-X j) ε

def cost (H : ℕ) (ε : ℝ) := (4*(H:ℝ)+2)*ε

def Linked (K : Finset ℤ) (H : ℕ) (a b : ℤ) :=
  ∀ h : ℕ, ∀ X : ℤ → ℝ, ∀ ε : ℝ, 0 ≤ ε → Steps K H h X ε →
    Hits h (X b-X a) (cost H ε)

variable {K : Finset ℤ} {H h : ℕ} {X : ℤ → ℝ} {ε : ℝ} {a b c j : ℤ}

lemma linked_self (K : Finset ℤ) (H : ℕ) (a : ℤ) : Linked K H a a := by
  intro h X ε hp _
  rw [sub_self]
  exact (hits_zero h).weaken (by unfold cost; positivity)

lemma linked_reverse (he : Linked K H a b) : Linked K H b a := by
  intro h X ε hp st
  have h₁ := (hits_zero h).sub (he h X ε hp st)
  rwa [zero_sub,neg_sub,zero_add] at h₁

lemma walk (st : Steps K H h X ε) (bound : ∀ i ∈ K, |i| ≤ H)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hj : j ∈ K) (hab : a < b) (hbc : b < c)
    (i : ℕ) : Hits h (X (j+spot (2*(c-a)) (2*(b-a)) i)-X j) (i*ε) := by
  let D := 2*(c-a)
  let B := 2*(b-a)
  have hd : 0 < D := by omega
  have h₀ : 0 ≤ B := by omega
  have ht : B < D := by omega
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp (bound _ ha)
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp (bound _ hc)
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp (bound _ hj)
  induction i with
  | zero => simpa [spot] using hits_zero h
  | succ i ih =>
    let k := j + spot D B i
    have hk : |k| ≤ 10*(H:ℤ) := by
      have hs : 0 ≤ spot D B i := Int.emod_nonneg _ hd.ne'
      have hu : spot D B i < D := Int.emod_lt_of_pos _ hd
      exact abs_le.mpr ⟨by omega,by omega⟩
    have hstep : Hits h (X (j+spot D B (i+1))-X k) ε := by
      rcases spot_step hd h₀ ht i with e|e
      · rw [e,←add_assoc]
        exact st b hb a ha k hk
      rw [e,show j+(spot D B i+B-D) = k+2*(b-c) by omega]
      exact st b hb c hc k hk
    change Hits h (X k - X j) _ at ih
    have ht' := hstep.add ih
    rw [sub_add_sub_cancel] at ht'
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((i:ℝ)*ε) ε]
    exact ht'
end Path

end FabryGap
end

-- Any three indices contain a connected pair. Two starting angles therefore suffice.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open scoped Classical
namespace Path
variable {K : Finset ℤ} {H : ℕ} {a b c : ℤ}

theorem triple (bound : ∀ i ∈ K, |i| ≤ H)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hab : a < b) (hbc : b < c) :
    Linked K H a b ∨ Linked K H a c ∨ Linked K H b c := by
  let D := 2*(c-a)
  let B := 2*(b-a)
  obtain ⟨i,hi,he⟩ := half_period (D := D) (B := B) (by omega) (by omega) (by omega)
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp (bound _ ha)
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp (bound _ hc)
  have hcost : (i:ℝ) ≤ 4*(H:ℝ) := by exact_mod_cast (show i ≤ 4*H by omega)
  have link (j) (hj : j ∈ K) : Linked K H j (j + spot D B i) := by
    intro h X ε hε st
    exact (walk st bound ha hb hc hj hab hbc i).weaken (mul_le_mul_of_nonneg_right
      (show (i:ℝ) ≤ 4*H+2 by linarith only [hcost]) hε)
  rcases he with h|h|h
  · right; left
    exact (show a + spot D B i = c by omega) ▸ (link a ha)
  · left
    exact (show a + spot D B i = b by omega) ▸ (link a ha)
  right; right
  apply linked_reverse
  intro h₀ X ε hε st
  have h₁ := walk st bound ha hb hc hc hab hbc i
  have hk : |c + spot D B i| ≤ 10*(H:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
  have h₂ := st a ha c hc _ hk
  rw [show c+spot D B i+2*(a-c) = b by omega] at h₂
  have h₃ := h₂.add h₁
  rw [sub_add_sub_cancel] at h₃
  exact h₃.weaken (by unfold cost; linarith only [mul_le_mul_of_nonneg_right hcost hε,hε])

theorem seeds (K : Finset ℤ) (H : ℕ) (bound : ∀ i ∈ K, |i| ≤ H) :
    ∃ S : Finset ℤ, S ⊆ K ∧ S.card ≤ 2 ∧ ∀ j ∈ K, ∃ i ∈ S, Linked K H i j := by
  rcases K.eq_empty_or_nonempty with e|ne
  · exact ⟨∅,Finset.empty_subset _,by simp,by simp [e]⟩
  let a := K.min' ne
  have ha : a ∈ K := K.min'_mem ne
  let U := K.filter fun i => ¬Linked K H a i
  by_cases hn : U.Nonempty
  · let b := U.min' hn
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp (show b ∈ U from U.min'_mem hn)
    have hab : a < b := lt_of_le_of_ne (K.min'_le b hb)
      (fun e => hb' (e ▸ linked_self K H a))
    refine ⟨{a,b},Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb),
      by simpa using Finset.card_insert_le a {b},fun c hc => ?_⟩
    by_cases he : Linked K H a c
    · exact ⟨a,by simp,he⟩
    have hbc : b ≤ c := U.min'_le _ (Finset.mem_filter.mpr ⟨hc,he⟩)
    rcases hbc.eq_or_lt with rfl|hlt
    · exact ⟨b,by simp,linked_self _ _ _⟩
    exact ⟨b,by simp,((triple bound ha hb hc hab hlt).resolve_left hb').resolve_left he⟩
  refine ⟨{a},Finset.singleton_subset_iff.mpr ha,by simp,fun c hc => ⟨a,by simp,?_⟩⟩
  exact Classical.byContradiction fun h => hn ⟨c,Finset.mem_filter.mpr ⟨hc,h⟩⟩
end Path

end FabryGap
end

-- Imaginary parts on integer translates express the difference across a reflection.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical ComplexConjugate

def marks (g : ℂ → ℂ) (t L u x v θ : ℝ) :=
  (around (sheets u)).filter fun j =>
    |(entryAt g t L u (θ,j) v).re-x| ≤ liftErr L

def shifts (g : ℂ → ℂ) (t L u v : ℝ) (p : Sheet) (l : ℤ) :=
  (mirror g t L u p (v + spin l)).im / freq u

lemma spin_neg (l : ℤ) : spin (-l) = -spin l := by simp [spin]
lemma conj_spin (l : ℤ) : conj (spin l) = -spin l := by
  have he : conj (2:ℂ) = 2 := by rw [←one_add_one_eq_two,map_add,map_one]
  simp [spin,he]

lemma shifts_eq (g : ℂ → ℂ) (t L u v θ : ℝ) (j l : ℤ) :
    shifts g t L u v (θ,j) l =
      bearing g t L u v (θ,j+l) - bearing g t L u v (θ,j-l) := by
  have h₁ : entryAt g t L u (θ,j) (v+spin l) = entryAt g t L u (θ,j+l) v := by
    unfold entryAt branch
    simp only [spin_add,add_assoc,add_comm (spin l)]
  have h₂ : entryAt g t L u (θ,j) (conj (v+spin l)) = entryAt g t L u (θ,j-l) v := by
    unfold entryAt branch
    simp only [map_add,Complex.conj_ofReal,conj_spin,spin_sub,add_assoc,sub_eq_add_neg,
      spin_add,spin_neg,add_comm (-spin l)]
  rw [shifts,mirror,h₁,h₂,Complex.add_im,Complex.conj_im,bearing,bearing]
  ring

variable {g : ℂ → ℂ} {t L u x v θ : ℝ} {C : Finset ℝ} {p q : Sheet}

lemma marks_bound {j : ℤ} (hj : j ∈ marks g t L u x v θ) : |j| ≤ sheets u :=
  in_around.mp (Finset.mem_filter.mp hj).1

lemma compare_small (hl : Grand L)
    (hp : |(entryAt g t L u p v).re-x| ≤ liftErr L)
    (hq : |(entryAt g t L u q v).re-x| ≤ liftErr L) :
    ‖compareAt g t L u p q v‖ ≤ exp (-(L/100)) := by
  rw [compareAt,mirror_real,mirror_real,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hn : 4*liftErr L ≤ exp (-(L/100)) :=
    exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (exp_pos _).le
      (by linarith only [hl.large])
  obtain ⟨a,b⟩ := abs_le.mp hp
  obtain ⟨c,d⟩ := abs_le.mp hq
  exact abs_le.mpr ⟨by linarith only [a,d,hn],by linarith only [b,c,hn]⟩

end FabryGap
end

-- The common angular accuracy absorbs all losses from the reflection paths.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
namespace Scale
variable {L u : ℝ} {h : ℕ} (b : Scale L u)
include b

lemma high_precision : quota L + 200*u ≤ precision L := by
  have h₂ : 200*u ≤ exp (log L/100) :=
    le_trans (by linarith only [b.wide,b.coupled,b.base.logs]) b.base.ample
  exact exp_sum le_rfl h₂ (by linarith only [b.base.logs]) (by linarith only [b.base.logs])

lemma amplify (hh : (h:ℝ) ≤ exp (quota L)) : h*dust L ≤ tolerance u :=
  exp_mul_to hh le_rfl (exp_pos _).le (by linarith only [b.high_precision])

lemma small_lift : liftErr L ≤ dust L := by
  have h₀ : precision L ≤ L/1000 :=
    (exp_le_exp.mpr (by linarith only [b.base.logs])).trans b.base.room_exp
  exact exp_le_exp.mpr (by linarith only [h₀,b.base.large])

lemma path_cost (hh : (h:ℝ) ≤ exp (quota L)) :
    tolerance u + Path.cost (sheets u) (4*tolerance u) + h*liftErr L ≤ exp (-(20*u)) := by
  have e := (mul_le_mul_of_nonneg_left b.small_lift (Nat.cast_nonneg h)).trans (b.amplify hh)
  have hb : 4*(sheets u:ℝ)+2 ≤ exp (26*u) :=
    exp_sum (exp_mul_le (exp_lift (by norm_num) le_rfl) b.sheets_max (Nat.cast_nonneg _))
      (exp_lift (by norm_num) le_rfl) (by linarith only [b.wide]) (by linarith only [b.wide])
  have ht : Path.cost (sheets u) (4*tolerance u) ≤ exp (-(100*u)) :=
    exp_mul_to hb (exp_mul_le (exp_lift (by norm_num) le_rfl) le_rfl (tol_pos _).le)
      (by have := tol_pos u; positivity) (by linarith only [b.wide])
  have hc : tolerance u + tolerance u ≤ exp (-(100*u)) :=
    exp_chop (by linarith only [b.wide])
  have hs : exp (-(100*u)) + exp (-(100*u)) ≤ exp (-(20*u)) :=
    exp_chop (by linarith only [b.wide])
  linarith only [e,ht,hc,hs]
end Scale

end FabryGap
end

-- Use a single translation table for every occupied angular cell.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
namespace Stable
variable {g : ℂ → ℂ} {t L u x v θ : ℝ} {C : Finset ℝ} {p : Sheet} {h : ℕ}
  (s : Stable g C t L u v) (b : Scale L u) (hv : |v| ≤ 21*u)
  (hp : p ∈ book C u) (h₀ : |(entryAt g t L u p v).re-x| ≤ liftErr L)
  (hh : (h:ℝ) ≤ exp (quota L))
  (ha : ∀ l : ℤ, |l| ≤ 100*(sheets u:ℤ) → Hits h (shifts g t L u v p l) (tolerance u))

include s b hv hp h₀ hh ha

lemma reflection (hc : θ ∈ C) (a : ℤ) (hm : a ∈ marks g t L u x v θ)
    (j : ℤ) (hj : |j| ≤ 20*(sheets u:ℤ)) :
    Hits h (bearing g t L u v (θ,2*a-j)-bearing g t L u v (θ,j)) (2*tolerance u) := by
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hm
  have hq : (θ,a) ∈ book C u := Finset.mem_product.mpr ⟨hc,hi⟩
  have hk := marks_bound hm
  have hl : |a-j| ≤ 100*(sheets u:ℤ) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hj
    obtain ⟨h₃,h₄⟩ := abs_le.mp hk
    exact abs_le.mpr ⟨by omega,by omega⟩
  have heq := s _ hq _ hp (compare_small b.base he h₀) _ (b.inside_extent hv hl)
  have hq' : |shifts g t L u v (θ,a) (a-j)-shifts g t L u v p (a-j)| ≤ dust L := by
    rw [shifts,shifts,←sub_div,abs_div,abs_of_pos (freq_pos _),←Complex.sub_im]
    refine le_trans (div_le_self (abs_nonneg _) (one_le_exp_iff.mpr ?_)) ?_
    · linarith only [b.wide]
    exact (Complex.abs_im_le_norm _).trans heq
  rw [shifts_eq,show a+(a-j) = 2*a-j by ring,sub_sub_cancel] at hq'
  exact ((ha _ hl).transport hq').weaken (by linarith only [b.amplify hh])

lemma translations (hc : θ ∈ C) :
    Path.Steps (marks g t L u x v θ) (sheets u) h
      (fun j => bearing g t L u v (θ,j)) (4*tolerance u) := by
  intro a h₁ d h₂ j hj
  have ref := s.reflection b hv hp h₀ hh ha hc
  have hk := abs_le.mp (marks_bound h₂)
  have he : |2*d-j| ≤ 20*(sheets u:ℤ) := by
    obtain ⟨_,_⟩ := abs_le.mp hj
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hr := (ref a h₁ _ he).add (ref d h₂ j (hj.trans (by omega)))
  rw [sub_add_sub_cancel,show 2*a-(2*d-j) = j+2*(a-d) by ring,
    show 2*tolerance u+2*tolerance u = 4*tolerance u by ring] at hr
  exact hr
end Stable

end FabryGap
end

-- Simultaneous approximation only needs two seeds per cell and the common table.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {u L : ℝ}

lemma Scale.compress (b : Scale L u) (C : Finset ℝ) (hc : (C.card:ℝ) ≤ exp (80*u))
    (V : ℝ → Finset ℤ) (hv : ∀ θ, (V θ).card ≤ 2)
    (f : ℝ → ℤ → ℝ) (T : ℤ → ℝ) :
    ∃ h : ℕ, 0 < h ∧ (h:ℝ) ≤ exp (quota L) ∧
      (∀ l : ℤ, |l| ≤ 100*(sheets u:ℤ) → Hits h (T l) (tolerance u)) ∧
      ∀ θ ∈ C, ∀ j ∈ V θ, Hits h (f θ j) (tolerance u) := by
  let A := around (100*sheets u)
  let Y := fun θ => (V θ).image (f θ)
  let Z := A.image T ∪ C.biUnion Y
  have hlim : (Z.card:ℝ) ≤ exp (81*u) := by
    have hlo : ((A.image T).card:ℝ) ≤ exp (40*u) := by
      refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
      rw [show A = around (100*sheets u) from rfl,count_around]
      push_cast
      rw [←mul_assoc]
      exact exp_sum_one (exp_mul_le (exp_lift (by norm_num) le_rfl) b.sheets_max
        (Nat.cast_nonneg _)) (by linarith only [b.wide]) (by linarith only [b.wide])
    have hup : ((C.biUnion Y).card:ℝ) ≤ exp (80*u+2) := by
      refine (bounded_union (B := 2) (fun i _ => ?_)).trans
        (exp_mul_le hc (exp_lift (by norm_num) le_rfl) (by norm_num))
      exact_mod_cast (show (Y i).card ≤ 2 from Finset.card_image_le.trans (hv i))
    have hu := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_union_le (A.image T) (C.biUnion Y))
    rw [Nat.cast_add] at hu
    exact hu.trans (exp_sum hlo hup (by linarith only [b.wide]) (by linarith only [b.wide]))
  obtain ⟨h,hp,hh,good⟩ := simultaneous b Z hlim
  refine ⟨h,hp,hh,fun l hl => good _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem T ?_)),fun θ hθ j hj => good _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨θ,hθ,Finset.mem_image_of_mem _ hj⟩))⟩
  exact in_around.mpr (by push_cast; exact hl)

end FabryGap
end

-- Every stable sample with the two local variation bounds has a suitable period.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

theorem Stable.align {g : ℂ → ℂ} {t L u x v : ℝ} {C : Finset ℝ}
    (s : Stable g C t L u v) (c : Cover g t L u C) (b : Scale L u) (hv : |v| ≤ 21*u)
    (hl : Located g t L u x v C) :
    ∃ h : ℕ, Aligned g t L u x h := by
  by_cases ha : ∃ φ, highAngle g t L u x φ
  · obtain ⟨φ,hφ⟩ := ha
    obtain ⟨p,hp,h₀,_⟩ := hl φ hφ
    let B := fun θ j => bearing g t L u v (θ,j)
    let M := marks g t L u x v
    choose S _hs size near using fun θ => Path.seeds (M θ) (sheets u) (fun _ hj => marks_bound hj)
    obtain ⟨h,hh,hu,hh₁,hh₂⟩ := b.compress C c.size S size B (shifts g t L u v p)
    refine ⟨h,hh,hu.trans (exp_le_exp.mpr b.quota_limit),fun y hy => ?_⟩
    obtain ⟨⟨θ,j⟩,hj,hj',hangle⟩ := hl y hy
    obtain ⟨hc,hj⟩ := Finset.mem_product.mp hj
    obtain ⟨i,hi,link⟩ := near θ j (Finset.mem_filter.mpr ⟨hj,hj'⟩)
    have hε : 0 ≤ 4*tolerance u := by have := tol_pos u; positivity
    have hstep := s.translations b hv hp h₀ hu hh₁ hc
    have hinc := link h (B θ) _ hε hstep
    have hhit := (hh₂ _ hc i hi).add hinc
    rw [add_sub_cancel] at hhit
    obtain ⟨w,hw,e⟩ := (hhit.transport hangle).weaken (b.path_cost hu)
    exact ⟨w,by rwa [turn_pow],e⟩
  refine ⟨1,by decide,?_,fun θ hθ => False.elim (ha ⟨θ,hθ⟩)⟩
  rw [Nat.cast_one,one_le_exp_iff]
  linarith only [b.base.large]

theorem align_sample {g : ℂ → ℂ} {t L u x : ℝ} {C : Finset ℝ} {k : ℝ → ℝ}
    (c : Cover g t L u C) (l : Law g t L u k) (hx : admitted u x)
    (hf : Fits g t L u x (k x)) (hs : Stable g C t L u (argument L k x)) :
    ∃ h : ℕ, Aligned g t L u x h :=
  hs.align c l.data.sz (l.arg_bound hx) (c.locations l hx hf)

end FabryGap
end

-- Use integer labels on the exponential coordinate, retaining both endpoints under control.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

def indexAt (L : ℝ) (i : ℕ) := log (i:ℝ)-3*L/10
def pitch (L u : ℝ) := exp (7*L/10+100*u)
def centers (L u : ℝ) (k : ℝ → ℝ) (i : ℕ) := freq u * k (indexAt L i)
def logsAt (L : ℝ) (k : ℝ → ℝ) (i : ℕ) := argument L k (indexAt L i)
def allowance (L u : ℝ) := exp (3*L/10-200*u)

structure Grid (L u Z : ℝ) (K : Finset ℕ) : Prop where
  b : Scale L u
  low : exp (3*L/10+9*u) ≤ Z
  high : Z ≤ exp (3*L/10+10*u)
  points : ∀ i ∈ K, mesh L ≤ i ∧ (i:ℝ) ≤ (1-exp (-(8*u)))*Z
  count : (1-exp (-(6*u)))*Z+3*allowance L u ≤ K.card

lemma mesh_pos (L : ℝ) : 0 < mesh L := exp_pos _
lemma pitch_pos (L u : ℝ) : 0 < pitch L u := exp_pos _
lemma allowance_pos (L u : ℝ) : 0 < allowance L u := exp_pos _

lemma log_spacing {x y d D : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d)
    (ha : d*D ≤ y-x) (hD : y ≤ D) : d ≤ log y-log x := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have he := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hy.ne',one_mul] at he
  apply le_of_mul_le_mul_right _ hy
  linarith only [he,ha,mul_le_mul_of_nonneg_left hD hd]

namespace Grid
variable {L u Z : ℝ} {K : Finset ℕ} {i j : ℕ} (p : Grid L u Z K)
include p
lemma pos : 0 < Z := (exp_pos _).trans_le p.low
lemma index_pos (hi : i ∈ K) : (0:ℝ) < i := (mesh_pos L).trans_le (p.points i hi).1
lemma index_le (hi : i ∈ K) : (i:ℝ) ≤ Z := (p.points i hi).2.trans
  (mul_le_of_le_one_left p.pos.le (sub_le_self _ (exp_pos _).le))

lemma okay (hi : i ∈ K) : admitted u (indexAt L i) := by
  have h₁ := log_le_log (mesh_pos L) (p.points i hi).1
  have h₂ := log_le_log (p.index_pos hi) ((p.index_le hi).trans p.high)
  rw [mesh,log_exp] at h₁
  rw [log_exp] at h₂
  unfold admitted indexAt
  exact ⟨by linarith,by linarith only [h₂,p.b.wide]⟩

lemma radial (hi : i ∈ K) :
    exp (L+indexAt L i) = (i:ℝ)*exp (7*L/10) := by
  rw [indexAt,show L + (log (i:ℝ)-3*L/10) = log (i:ℝ)+7*L/10 by ring,
    exp_add,exp_log (p.index_pos hi)]
end Grid

end FabryGap
end

