import Conjectures.Goldbach.B22PrimeDenseProductsExceptionalV3.Part03

namespace B22V3Proof

/- Source unit DiffWindow.lean -/
section UnitDiffWindow
noncomputable section
namespace B22Diff

structure Window (D A : ℝ) (f : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1
  start : f 0 = 0
  stop : f D = 0
  slope : ∀ x y, |f x-f y| ≤ A*|x-y|

namespace Window

variable {D A x y : ℝ} {f : ℝ → ℝ} (h : Window D A f)
include h

lemma unit (x : ℝ) : |f x| ≤ 1 := by rw [abs_of_nonneg (h.nn x)]; exact h.le x

lemma delta (x y : ℝ) : |f x-f y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [h.nn x,h.le y],by linarith [h.nn y,h.le x]⟩

lemma across (hx : 0 ≤ x) (hy : y ≤ D) : |f x-f y| ≤ A*(D-(y-x)) := by
  have h0 := h.slope x 0
  have hD := h.slope y D
  rw [h.start,sub_zero,sub_zero,abs_of_nonneg hx] at h0
  rw [h.stop,sub_zero,abs_of_nonpos (sub_nonpos.mpr hy)] at hD
  exact (abs_sub _ _).trans (by linarith)

lemma wrap (hx : 0 ≤ x) (hx' : x ≤ D) (hy : 0 ≤ y) (hy' : y ≤ D) :
    |f x-f y| ≤ A*(D-|x-y|) := by
  rcases le_total y x with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he),abs_sub_comm]
    exact h.across hy hx'
  · rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    exact h.across hx hy'

end Window
end B22Diff
end
end UnitDiffWindow

/- Source unit DiffFejer.lean -/
section UnitDiffFejer
noncomputable section
namespace B22Diff
open Finset

variable {M i : ℕ} {D A δ x : ℝ} {f : ℝ → ℝ}

lemma spot_range (hD : 0 < D) (hi : i ∈ range M) :
    0 ≤ D*spot M i ∧ D*spot M i ≤ D := by
  have hj : (i:ℝ) < M := by exact_mod_cast mem_range.mp hi
  have h : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hj
  exact ⟨by unfold spot; positivity, mul_le_of_le_one_right hD.le ((div_lt_one h).mpr hj).le⟩

lemma scaled_dist (hD : 0 < D) (x v : ℝ) :
    |x-D*v| = D*|x/D-v| := by
  rw [show x-D*v=D*(x/D-v) by rw [mul_sub,mul_div_cancel₀ _ hD.ne'],abs_mul,abs_of_pos hD]

namespace Window

variable (h : Window D A f)
include h

lemma blend_unit (hm : 1 ≤ M) (x : ℝ) : |blend M D f x-f x| ≤ 1 := by
  have h₁ : 0 ≤ blend M D f x := sum_nonneg fun i _ =>
    mul_nonneg (bead_nn _ _ _) (h.nn _)
  have h₂ : blend M D f x ≤ 1 := (sum_le_sum (s := range M) (fun i _ =>
    mul_le_of_le_one_right (bead_nn M i (x/D)) (h.le (D*spot M i)))).trans_eq
      (partition hm (x/D))
  exact abs_le.mpr ⟨by linarith [h.le x],by linarith [h.nn x]⟩

lemma estimate (hm : 1 ≤ M) (hD : 0 < D) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hx : 0 ≤ x) (hx' : x ≤ D) (hi : i ∈ range M) :
    bead M i (x/D)*|f (D*spot M i)-f x| ≤
    bead M i (x/D)*(A*(D*δ)) + 1/((M:ℝ)^2*δ^2) := by
  have hb := bead_nn M i (x/D)
  rw [abs_sub_comm]
  obtain ⟨hy,hy'⟩ := spot_range hD hi
  rcases le_total |x/D-spot M i| δ with he|he
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hb
    apply (h.slope _ _).trans
    rw [scaled_dist hD]
    gcongr
  rcases le_total (1-δ) |x/D-spot M i| with hf|hf
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hb
    apply (h.wrap hx hx' hy hy').trans
    rw [scaled_dist hD]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  apply le_add_of_nonneg_of_le (by positivity)
  exact (mul_le_of_le_one_right hb (h.delta _ _)).trans (bead_far hm hδ he hf)

end Window
end B22Diff
end
end UnitDiffFejer

/- Source unit DiffUniform.lean -/
section UnitDiffUniform
noncomputable section
namespace B22Diff
open Finset

def slack (M : ℕ) (A D δ : ℝ) := A*(D*δ)+1/(M*δ^2)

variable {M : ℕ} {D A δ x : ℝ} {f : ℝ → ℝ}

lemma slack_nn (M : ℕ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    0 ≤ slack M A D δ := by unfold slack; positivity

lemma Window.uniform (h : Window D A f) (hm : 1 ≤ M) (hD : 0 < D)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hx : 0 ≤ x) (hx' : x ≤ D) :
    |blend M D f x-f x| ≤ slack M A D δ := by
  have he : blend M D f x-f x =
      ∑ i ∈ range M, bead M i (x/D)*(f (D*spot M i)-f x) := by
    simp only [blend,mul_sub,sum_sub_distrib,←sum_mul,partition hm,one_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul,abs_of_nonneg (bead_nn _ _ _)]
  refine (sum_le_sum (fun _ hi => h.estimate hm hD hA hδ hx hx' hi)).trans_eq ?_
  rw [sum_add_distrib,←sum_mul,partition hm,one_mul,sum_const,card_range,nsmul_eq_mul,slack]
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  congr 1
  field_simp

end B22Diff
end
end UnitDiffUniform

/- Source unit DiffTransfer.lean -/
section UnitDiffTransfer
noncomputable section
namespace B22Diff

lemma SmallSum.transfer {a b : ℕ → ℂ} {g : ℕ → ℝ} {E B : ℝ}
    (ha : SmallSum a E) (hg : HasSum g B) (h : ∀ n, ‖b n-a n‖ ≤ g n) :
    SmallSum b (E+B) := by
  obtain ⟨z,hz,he⟩ := ha
  have hs := (Summable.of_norm_bounded (f := fun n => b n-a n) hg.summable h).hasSum
  refine ⟨_,(hz.add hs).congr_fun (fun n => ?_), (norm_add_le _ _).trans
    (add_le_add he (hs.norm_le_of_bounded hg h))⟩
  simp

def period (d : ℝ) := 4*len d^2
def view (d : ℝ) (k : ℕ) (f : ℝ → ℝ) (n : ℕ) :=
  mass d k n * (f (Real.log (left n)):ℂ)

lemma period_ge {d : ℝ} (hd : 2 ≤ d) : 1 ≤ period d := by
  unfold period
  nlinarith [len_ge hd]

variable {d A δ : ℝ} {f : ℝ → ℝ} {M : ℕ}

lemma through (h : Window (period d) A f) (hd : 2 ≤ d)
    (hm : 1 ≤ M) (hA : 0 ≤ A) (hδ : 0 < δ) (k n : ℕ) :
    ‖view d k f n-view d k (blend M (period d) f) n‖ ≤
      slack M A (period d) δ * damp d (left n) + Real.exp (-len d)*damp (2*d) (left n) := by
  rw [view,view,←mul_sub,←Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm,mul_comm]
  have hD := zero_lt_one.trans_le (period_ge hd)
  by_cases hx : Real.log (left n) ≤ period d
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (Real.exp_pos _).le (damp_pos _ _).le)
    exact mul_le_mul (h.uniform hm hD hA hδ (Real.log_nonneg (left_ge _)) hx) (mass_le _ _ _)
      (norm_nonneg _) (slack_nn _ hA hD.le hδ.le)
  · apply le_add_of_nonneg_of_le (mul_nonneg (slack_nn _ hA hD.le hδ.le) (damp_pos _ _).le)
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.blend_unit hm _)).trans
      ((mass_le d k n).trans (damp_tail hd (by unfold period at hx; nlinarith [sq_nonneg (len d)])))

end B22Diff
end
end UnitDiffTransfer

/- Source unit DiffCompare.lean -/
section UnitDiffCompare
noncomputable section
namespace B22Diff

lemma SmallSum.mono {f : ℕ → ℂ} {E B : ℝ} (h : SmallSum f E) (he : E ≤ B) :
    SmallSum f B := by
  obtain ⟨z,hz,hh⟩ := h
  exact ⟨z,hz,hh.trans he⟩

theorem comparison (k b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d A δ : ℝ) (M : ℕ) (f : ℝ → ℝ), 2 ≤ d →
    0 ≤ A → 0 < δ → 1 ≤ M → (M:ℝ) ≤ d^b → Window (period d) A f →
    SmallSum (view d k f) (C*(M*(d^14/d^k)+(slack M A (period d) δ+Real.exp (-len d))*len d)) := by
  obtain ⟨C,hC,h₁⟩ := mass_tests k b
  obtain ⟨B,hB,h₂⟩ := damp_total
  let U := C+65536*B
  have hU : 0 < U := by unfold U; positivity
  refine ⟨U,hU,fun d A δ M f hd hA hδ hm hT hf => ?_⟩
  have hh : 2 ≤ 2*d := by linarith
  have ha := test_blend (h₁ d hd) (period_ge hd) hT hm hf.unit
  have hg := ((damp_series hd).mul_left (slack M A (period d) δ)).add
    ((damp_series hh).mul_left (Real.exp (-len d)))
  have hd' : 0 < d := by linarith
  have hn := slack_nn M hA (zero_le_one.trans (period_ge hd)) hδ.le
  have hp := len_pos hd
  refine (ha.transfer (b := view d k f) hg (through hf hd hm hA hδ k)).mono ?_
  have hc := h₂ d hd
  have hb := h₂ (2*d) hh
  rw [(damp_series hd).tsum_eq] at hc
  rw [(damp_series hh).tsum_eq,len_double] at hb
  have hl : (Z d 0).re ≤ U*len d := hc.trans (mul_le_mul_of_nonneg_right
    (by unfold U; linarith) hp.le)
  have hr : (Z (2*d) 0).re ≤ U*len d := hb.trans (by unfold U; nlinarith)
  have hm' : C*d^14/d^k ≤ U*d^14/d^k := by
    have he : C ≤ U := by unfold U; linarith
    gcongr
  exact (add_le_add (mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _))
    (add_le_add (mul_le_mul_of_nonneg_left hl hn)
      (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le))).trans_eq (by ring)

end B22Diff
end
end UnitDiffCompare

/- Source unit DiffDensity.lean -/
section UnitDiffDensity
noncomputable section
namespace B22Diff

def steep (K : ℕ) (d : ℝ) := len d^(K+1)
def width (K : ℕ) := (16*(K+1))*12
def order (K : ℕ) := width K+14+16*(K+1)*2
def mesh (R : ℝ) := ⌊R^12⌋₊
def res (R : ℝ) := 1/R^5
def fac (K : ℕ) : ℝ := ((2*(K+1)).factorial:ℝ)

variable {K k : ℕ} {d R : ℝ}

lemma steep_ge (K : ℕ) (hd : 2 ≤ d) : len d ≤ steep K d := by
  unfold steep
  simpa only [pow_one] using pow_le_pow_right₀ (len_ge hd) (show 1 ≤ K+1 by omega)

lemma mesh_ge (hR : 1 ≤ R) : 1 ≤ mesh R :=
  (Nat.one_le_floor_iff _).mpr (one_le_pow₀ hR)

lemma mesh_low (hR : 1 ≤ R) : R^12 ≤ 2*(mesh R:ℝ) := by
  have hn : (1:ℝ) ≤ mesh R := by exact_mod_cast mesh_ge hR
  change R^12 ≤ 2*↑⌊R^12⌋₊
  unfold mesh at hn
  linarith [Nat.lt_floor_add_one (R^12)]

lemma mesh_high (R : ℝ) : (mesh R:ℝ) ≤ R^12 := Nat.floor_le (by positivity)

lemma mesh_window (K : ℕ) (d : ℝ) : steep K d ^ 12 = d^width K := by
  rw [width,pow_mul,pow_mul]
  rfl

lemma resolution (hd : 2 ≤ d) (hR : len d ≤ R) :
    slack (mesh R) (3*R) (period d) (res R) ≤ 14/R^2 := by
  have h := (len_ge hd).trans hR
  have hr : 0 < R := by linarith
  have hm : (0:ℝ) < mesh R := by exact_mod_cast mesh_ge h
  have hD : period d ≤ 4*R^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (len_pos hd).le hR _) (by norm_num)
  have he : 3*R*(period d*res R) ≤ 12/R^2 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD
      (by unfold res; positivity : 0 ≤ res R)) (by positivity : 0 ≤ 3*R)).trans_eq
    unfold res
    field_simp
    ring
  have hi : 1/((mesh R:ℝ)*res R^2) ≤ 2/R^2 := by
    unfold res
    field_simp
    linarith only [mesh_low h]
  exact (add_le_add he hi).trans_eq (by ring)

lemma fac_pos (K : ℕ) : 0 < fac K := by unfold fac; positivity

lemma tail_small (hd : 2 ≤ d) (K : ℕ) :
    Real.exp (-len d) ≤ fac K/steep K d^2 := by
  have hp := len_pos hd
  have hf := fac_pos K
  have hh := Real.pow_div_factorial_le_exp _ hp.le (2*(K+1))
  change len d^(2*(K+1))/fac K ≤ _ at hh
  rw [mul_comm,pow_mul,div_le_iff₀ hf] at hh
  rw [Real.exp_neg,inv_eq_one_div,steep,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

end B22Diff
end
end UnitDiffDensity

/- Source unit DiffBudget.lean -/
section UnitDiffBudget
noncomputable section
namespace B22Diff

variable {K k : ℕ} {d : ℝ}

lemma high_order (hd : 2 ≤ d) (h : order K ≤ k) :
    (mesh (steep K d):ℝ)*(d^14/d^k) ≤ 1/(steep K d)^2 := by
  have hp : 0 < d := by linarith
  have r : 0 < steep K d := (len_pos hd).trans_le (steep_ge K hd)
  have he : (mesh (steep K d):ℝ) ≤ d^width K :=
    (mesh_high _).trans_eq (mesh_window K d)
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity : (0:ℝ) ≤ d^14)) (sq_nonneg _)).trans
  apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ d) h)
  rw [order,pow_add,pow_add,pow_mul,pow_mul]
  rfl

lemma budget {R L B x y z : ℝ} (hl : 1 ≤ L) (hr : L ≤ R) (hb : 0 < B)
    (hx : x ≤ 1/R^2) (hy : y ≤ 14/R^2) (hz : z ≤ B/R^2) :
    x+(y+z)*L ≤ (15+B)/R := by
  have hp : 0 < R := by linarith
  calc
    _ ≤ 1/R^2 + (14/R^2+B/R^2)*R := add_le_add hx (mul_le_mul (add_le_add hy hz) hr (by linarith) (by positivity))

    _ ≤ _ := by field_simp; linarith

theorem window_sum (h : order K ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℝ) (f : ℝ → ℝ), 2 ≤ d →
      Window (period d) (3*steep K d) f → SmallSum (view d k f) (C/steep K d) := by
  obtain ⟨C,hC,hq⟩ := comparison k (width K)
  have hp := fac_pos K
  refine ⟨C*(15+fac K),by positivity,fun d f hd hf => ?_⟩
  have hR := steep_ge K hd
  have h₁ := (len_ge hd).trans hR
  refine (hq d _ (res (steep K d)) _ f hd (by linarith) (by unfold res; positivity)
    (mesh_ge h₁) ((mesh_high _).trans_eq (mesh_window _ _)) hf).mono ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (budget (len_ge hd) hR hp (high_order hd h) (resolution hd hR) (tail_small hd K)) hC.le

end B22Diff
end
end UnitDiffBudget

/- Source unit DiffSoft.lean -/
section UnitDiffSoft
noncomputable section
namespace B22Diff

def ramp (L R x : ℝ) := max 0 (min 1 (R*min x (L-x)))
def slab (d x : ℝ) := Real.exp (min 0 (sigma d*(x-len d)))
def soft (d R x : ℝ) := slab d x*ramp (len d) R x

variable {R d u v x : ℝ}

lemma ramp_nn (L R x : ℝ) : 0 ≤ ramp L R x := le_max_left _ _
lemma ramp_le (L R x : ℝ) : ramp L R x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_slope (L : ℝ) (hR : 0 ≤ R) (x y : ℝ) :
    |ramp L R x-ramp L R y| ≤ R*|x-y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]; positivity
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]; positivity
  rw [←mul_sub,abs_mul,abs_of_nonneg hR]
  apply mul_le_mul_of_nonneg_left _ hR
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by
    rw [show L-x-(L-y)=-(x-y) by ring,abs_neg]))

lemma ramp_outside {L : ℝ} (hR : 0 ≤ R) (hx : x ≤ 0 ∨ L ≤ x) :
    ramp L R x = 0 := by
  have h : min x (L-x) ≤ 0 := by
    rcases hx with h|h
    · exact min_le_of_left_le h
    · exact min_le_of_right_le (sub_nonpos.mpr h)
  exact max_eq_left (min_le_of_right_le (mul_nonpos_of_nonneg_of_nonpos hR h))

lemma ramp_inside {L : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ L-1/R) :
    ramp L R x = 1 := by
  have hh : 1/R ≤ min x (L-x) := le_min hx (by linarith)
  rw [ramp,min_eq_left ((div_le_iff₀' hR).mp hh),max_eq_right zero_le_one]

lemma sigma_pos (hd : 2 ≤ d) : 0 < sigma d := zero_lt_one.trans (by
  unfold sigma
  exact lt_add_of_pos_right _ (one_div_pos.mpr (len_pos hd)))

lemma sigma_le (hd : 2 ≤ d) : sigma d ≤ 2 := by
  have hp := (div_le_one (len_pos hd)).mpr (len_ge hd)
  unfold sigma
  linarith

end B22Diff
end
end UnitDiffSoft

/- Source unit DiffSlab.lean -/
section UnitDiffSlab
noncomputable section
namespace B22Diff

variable {R d u v : ℝ}

lemma exp_up (hu : u ≤ 0) : Real.exp u - Real.exp v ≤ |u-v| := by
  rcases le_total u v with he|he
  · exact (sub_nonpos.mpr (Real.exp_le_exp.mpr he)).trans (abs_nonneg _)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
  rw [←Real.exp_add,show u+(v-u)=v by ring] at h
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  nlinarith [Real.exp_le_one_iff.mpr hu]

lemma exp_lipschitz (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u-Real.exp v| ≤ |u-v| := by
  exact abs_sub_le_iff.mpr ⟨exp_up hu,(exp_up hv).trans_eq (abs_sub_comm _ _)⟩

lemma slab_pos (d x : ℝ) : 0 < slab d x := Real.exp_pos _
lemma slab_le (d x : ℝ) : slab d x ≤ 1 := Real.exp_le_one_iff.mpr (min_le_left _ _)

lemma slab_slope (hd : 2 ≤ d) (x y : ℝ) :
    |slab d x-slab d y| ≤ 2*|x-y| := by
  have hs := sigma_pos hd
  unfold slab
  refine (exp_lipschitz (min_le_left _ _) (min_le_left _ _)).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]; positivity
  rw [←mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right (sigma_le hd) (abs_nonneg _)

lemma unit_prod {a b c e : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) :
    |a*b-c*e| ≤ |a-c|+|b-e| := by
  rw [show a*b-c*e=(a-c)*e+a*(b-e) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg he]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) he')
    (mul_le_of_le_one_left (abs_nonneg _) ha')

lemma soft_slope (hd : 2 ≤ d) (hR : 1 ≤ R) (x y : ℝ) :
    |soft d R x-soft d R y| ≤ 3*R*|x-y| := by
  apply (unit_prod (slab_pos d x).le (slab_le d x)
    (ramp_nn (len d) R y) (ramp_le _ _ _)).trans
  exact (add_le_add (slab_slope hd x y) (ramp_slope _ (by linarith : 0 ≤ R) x y)).trans
    (by nlinarith [abs_nonneg (x-y)])

end B22Diff
end
end UnitDiffSlab

/- Source unit DiffCut.lean -/
section UnitDiffCut
noncomputable section
namespace B22Diff
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {d R : ℝ} {N n k K : ℕ}

lemma soft_window (hd : 2 ≤ d) (hR : 1 ≤ R) :
    Window (period d) (3*R) (soft d R) where
  nn x := mul_nonneg (slab_pos _ _).le (ramp_nn _ _ _)
  le x := (mul_le_of_le_one_right (slab_pos _ _).le (ramp_le _ _ _)).trans (slab_le _ _)
  start := by rw [soft,ramp_outside (by linarith : 0 ≤ R) (.inl le_rfl),mul_zero]
  stop := by
    have hD : len d ≤ period d := by unfold period; nlinarith [len_ge hd]
    rw [soft,ramp_outside (by linarith : 0 ≤ R) (.inr hD),mul_zero]
  slope := soft_slope hd hR

structure Stage (d : ℝ) (N : ℕ) : Prop where
  hd : 2 ≤ d
  hn : 0 < (N:ℝ)
  link : Real.log N = len d

def pureTerm (d : ℝ) (k n : ℕ) := (μ (n+1):ℂ)*token d (left n)^k
def cutTerm (d R : ℝ) (k n : ℕ) :=
  pureTerm d k n * (ramp (len d) R (Real.log (left n)):ℂ)

lemma pure_le (d : ℝ) (k n : ℕ) : ‖pureTerm d k n‖ ≤ 1 := by
  rw [pureTerm,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (token_le _ _))).trans
    (mob_le _)

namespace Stage

variable (h : Stage d N)
include h

lemma exp_len : Real.exp (len d) = N := by rw [←h.link,Real.exp_log h.hn]

lemma renormalize {x : ℝ} (hx : x ≤ len d) :
    (N:ℝ)*Real.exp 1*Real.exp (-sigma d*x)*slab d x = 1 := by
  have hp := len_pos h.hd
  have he : sigma d*(x-len d) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sigma_pos h.hd).le (sub_nonpos.mpr hx)
  rw [slab,min_eq_right he,←h.exp_len,←Real.exp_add,←Real.exp_add,←Real.exp_add]
  have hz : len d+1+-sigma d*x+sigma d*(x-len d)=0 := by
    unfold sigma
    field_simp
    ring
  rw [hz,Real.exp_zero]

lemma inside (hn : n ∈ range N) : Real.log (left n) ≤ len d := by
  rw [←h.link]
  apply Real.log_le_log (left_pos _)
  simp only [left]
  exact_mod_cast (show n+1 ≤ N from mem_range.mp hn)

lemma outside (hR : 0 ≤ R) (hn : n ∉ range N) (k : ℕ) :
    view d k (soft d R) n = 0 := by
  have he : len d ≤ Real.log (left n) := by
    rw [←h.link]
    apply Real.log_le_log h.hn
    simp only [mem_range,not_lt] at hn
    unfold left
    exact_mod_cast (by omega : N ≤ n+1)
  rw [view,soft,ramp_outside hR (.inr he),mul_zero,Complex.ofReal_zero,mul_zero]

lemma identify (hn : n ∈ range N) (R : ℝ) (k : ℕ) :
    (((N:ℝ)*Real.exp 1:ℝ):ℂ)*view d k (soft d R) n = cutTerm d R k n := by
  have he : (((N:ℝ)*Real.exp 1:ℝ):ℂ)*(damp d (left n):ℂ)*
      (slab d (Real.log (left n)):ℂ) = 1 := by
    rw [←Complex.ofReal_mul,←Complex.ofReal_mul,damp,h.renormalize (h.inside hn),Complex.ofReal_one]
  rw [view,mass,soft,cutTerm,pureTerm,Complex.ofReal_mul (slab _ _)]
  linear_combination (μ (n+1):ℂ)*token d (left n)^k*
    (ramp (len d) R (Real.log (left n)):ℂ)*he

end Stage
end B22Diff
end
end UnitDiffCut

/- Source unit DiffAdjust.lean -/
section UnitDiffAdjust
noncomputable section
namespace B22Diff
open Finset

variable {d R : ℝ} {N n k K : ℕ}

lemma pure_first (d R : ℝ) (hk : 0 < k) : pureTerm d k 0 = cutTerm d R k 0 := by
  have hh : token d (left 0) = 0 := by simp [token,left,osc_zero]
  rw [cutTerm,pureTerm,hh,zero_pow hk.ne',mul_zero,zero_mul]

lemma adjust_cut (d R : ℝ) (k n : ℕ) : ‖pureTerm d k n-cutTerm d R k n‖ ≤ 1 := by
  rw [cutTerm,←mul_one_sub,norm_mul,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (pure_le d k n)
  rw [abs_of_nonneg (sub_nonneg.mpr (ramp_le _ _ _))]
  exact sub_le_self _ (ramp_nn _ _ _)

def edge (N : ℕ) (R : ℝ) := ⌊(N:ℝ)-N/R⌋₊

lemma edge_count (N : ℕ) (hR : 1 ≤ R) :
    edge N R ≤ N ∧ (N:ℝ) - edge N R ≤ N/R+1 := by
  have he := div_le_self (Nat.cast_nonneg (α := ℝ) N) hR
  have hr : 0 < R := by linarith
  refine ⟨Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (sub_nonneg.mpr he)).trans
    (sub_le_self _ (by positivity))),?_⟩
  unfold edge
  linarith [Nat.lt_floor_add_one ((N:ℝ)-N/R)]

namespace Stage
variable (h : Stage d N)
include h

lemma interior (hR : 2 ≤ R) (hn : n ∈ range (edge N R)) (hk : 0 < k) :
    pureTerm d k n = cutTerm d R k n := by
  by_cases he : n = 0
  · exact he.symm ▸ pure_first d R hk
  have hl : (2:ℝ) ≤ left n := by
    unfold left
    exact_mod_cast (by omega : 2 ≤ n+1)
  have hr : 0 < R := by linarith
  have hu : 1/R ≤ Real.log (left n) :=
    (one_div_le_one_div_of_le (by norm_num) hR).trans
      ((by linarith [Real.log_two_gt_d9] : 1/2 ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) hl))
  have hh : left n ≤ edge N R := by
    unfold left
    exact_mod_cast (show n+1 ≤ edge N R from mem_range.mp hn)
  have hw : Real.log (left n) ≤ len d-1/R := by
    rw [Real.log_le_iff_le_exp (left_pos _),sub_eq_add_neg,Real.exp_add,h.exp_len]
    apply hh.trans
    apply (Nat.floor_le (sub_nonneg.mpr (div_le_self h.hn.le (by linarith : 1 ≤ R)))).trans
    refine le_trans (b := (N:ℝ)*(-(1/R)+1)) (by ring_nf; exact le_rfl) ?_
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) h.hn.le
  rw [cutTerm,ramp_inside hr hu hw,Complex.ofReal_one,mul_one]

end Stage
end B22Diff
end
end UnitDiffAdjust

/- Source unit DiffStrip.lean -/
section UnitDiffStrip
noncomputable section
namespace B22Diff
open Finset

variable {d R C : ℝ} {N n k K : ℕ}

namespace Stage
variable (h : Stage d N)
include h

lemma ramp_loss (hR : 2 ≤ R) (hk : 0 < k) :
    ‖∑ n ∈ range N, pureTerm d k n‖ ≤
      ‖∑ n ∈ range N, cutTerm d R k n‖ + (N/R+1) := by
  have he := edge_count N (by linarith : 1 ≤ R)
  let f := fun n => pureTerm d k n-cutTerm d R k n
  have hz : ∑ n ∈ range (edge N R), f n = 0 :=
    sum_eq_zero (fun n hn => sub_eq_zero.mpr (h.interior hR hn hk))
  have ht : ‖∑ n ∈ range N, f n‖ ≤ (N:ℝ)/R+1 := by
    rw [←sum_range_add_sum_Ico f he.1,hz,zero_add]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ => adjust_cut d R k n)).trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one,Nat.cast_sub he.1]
    exact he.2
  have hr := norm_le_norm_sub_add (∑ n ∈ range N, pureTerm d k n)
    (∑ n ∈ range N, cutTerm d R k n)
  rw [←sum_sub_distrib] at hr
  exact hr.trans ((add_le_add_left ht _).trans_eq (add_comm _ _))

lemma scale_view (hR : 0 ≤ R) (hs : SmallSum (view d k (soft d R)) (C/R)) :
    ‖∑ n ∈ range N, cutTerm d R k n‖ ≤ Real.exp 1*C*((N:ℝ)/R) := by
  obtain ⟨z,hz,he⟩ := hs
  have hi := hz.unique (hasSum_sum_of_ne_finset_zero (fun n hn => h.outside hR hn k))
  have ht : ∑ n ∈ range N, cutTerm d R k n =
      (((N:ℝ)*Real.exp 1:ℝ):ℂ)*z := by
    rw [hi,mul_sum]
    exact sum_congr rfl fun _ hn => (h.identify hn R k).symm
  rw [ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)*Real.exp 1)).trans_eq (by ring)

lemma exp_cost (K : ℕ) : 1 ≤ (((K+1).factorial:ℕ):ℝ)*((N:ℝ)/steep K d) := by
  have hp := len_pos h.hd
  have hu := Real.pow_div_factorial_le_exp _ hp.le (K+1)
  rw [h.exp_len,div_le_iff₀ (by positivity)] at hu
  rw [steep,←mul_div_assoc,one_le_div (by positivity),mul_comm]
  exact hu

end Stage
end B22Diff
end
end UnitDiffStrip

/- Source unit DiffSaving.lean -/
section UnitDiffSaving
noncomputable section
namespace B22Diff
open Finset

def Saving (K : ℕ) (a : ℝ → ℕ → ℂ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℝ) (N : ℕ), Stage d N →
    ‖∑ n ∈ range N, a d n‖ ≤ C*((N:ℝ)/steep K d)

variable {K k : ℕ} {a b : ℝ → ℕ → ℂ}

lemma Saving.sub (ha : Saving K a) (hb : Saving K b) :
    Saving K (fun d n => a d n - b d n) := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  refine ⟨A+B,by positivity,fun d N h => ?_⟩
  rw [sum_sub_distrib,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha d N h) (hb d N h))

lemma Saving.add (ha : Saving K a) (hb : Saving K b) :
    Saving K (fun d n => a d n + b d n) := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  refine ⟨A+B,by positivity,fun d N h => ?_⟩
  rw [sum_add_distrib,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha d N h) (hb d N h))

lemma Saving.equal (ha : Saving K a) (he : ∀ d n, a d n = b d n) : Saving K b :=
  (funext fun d => funext (he d)) ▸ ha

lemma weighted (hk : order K ≤ k) : Saving K (fun d n => pureTerm d k n) := by
  obtain ⟨C,hC,he⟩ := window_sum hk
  refine ⟨Real.exp 1*C+1+((K+1).factorial:ℝ),by positivity,fun d N h => ?_⟩
  have hr := steep_ge K h.hd
  have hR := h.hd.trans ((len_base h.hd).trans hr)
  have hp : 0 < k := lt_of_lt_of_le (by unfold order; omega) hk
  have hs := he d _ h.hd (soft_window h.hd (by linarith : 1 ≤ steep K d))
  apply (h.ramp_loss hR hp).trans
  exact (add_le_add (h.scale_view (by linarith : 0 ≤ steep K d) hs)
    (add_le_add le_rfl (h.exp_cost K))).trans_eq (by ring)

end B22Diff
end
end UnitDiffSaving

/- Source unit DiffUndo.lean -/
section UnitDiffUndo
noncomputable section
namespace B22Diff
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def residual (j k r : ℕ) (d : ℝ) (n : ℕ) :=
  pureTerm d j n * (1-token d (left n)^k)^r

lemma residual_sub (j k r : ℕ) (d : ℝ) (n : ℕ) :
    residual j k r d n-residual (j+k) k r d n = residual j k (r+1) d n := by
  unfold residual pureTerm
  rw [pow_add,pow_succ]
  ring

variable {j k K : ℕ}

lemma high_residual (hj : order K ≤ j) (k r : ℕ) : Saving K (residual j k r) := by
  induction r generalizing j with
  | zero =>
    apply (weighted hj).equal
    intro d n
    simp [residual]
  | succ r ih =>
    exact ((ih hj).sub (ih (j := j+k) (by omega))).equal (residual_sub _ _ _)

lemma undo (hk : order K ≤ k) (r : ℕ) (hr : Saving K (residual 0 k r)) :
    Saving K (fun _ n => (μ (n+1):ℂ)) := by
  induction r with
  | zero =>
    apply hr.equal
    intro d n
    simp [residual,pureTerm]
  | succ r ih =>
    apply ih
    apply (hr.add (high_residual hk k r)).equal
    intro d n
    rw [←residual_sub 0 k r,zero_add,sub_add_cancel]

end B22Diff
end
end UnitDiffUndo

/- Source unit DiffEndpoint.lean -/
section UnitDiffEndpoint
noncomputable section
namespace B22Diff
open Finset

lemma osc_half : osc (1/2) = -1 := by
  rw [osc,show 2*Real.pi*(1/2)=Real.pi by ring,Complex.exp_pi_mul_I]

lemma pow_unit {x : ℂ} (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖1-x^k‖ ≤ (k:ℝ)*‖1-x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 1-x^(k+1)=1-x^k+x^k*(1-x) by ring,Nat.cast_succ,add_mul,one_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add ih
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

variable {d y : ℝ} {N n : ℕ}

lemma token_end (hd : 2 ≤ d) (hy : Real.log y ≤ len d) :
    ‖1-token d y‖ ≤ Real.pi*(len d-Real.log y)/len d := by
  have hp := len_pos hd
  have he : 1-token d y = (osc (step d * Real.log y)-osc (1/2))/2 := by
    rw [token,osc_half]
    ring
  rw [he,norm_div,Complex.norm_ofNat]
  apply (div_le_div_of_nonneg_right (osc_diff _ _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  have hs : step d*Real.log y ≤ 1/2 := by
    rw [step,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hs),step]
  field_simp
  ring

lemma Stage.residual_le (h : Stage d N) (hn : n ∈ range N) (k r : ℕ) :
    ‖residual 0 k r d n‖ ≤
      (((k:ℝ)*Real.pi)^r/len d^r)*(len d-Real.log (left n))^r := by
  have hp := len_pos h.hd
  rw [residual,norm_mul,norm_pow]
  apply (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (pure_le _ _ _)).trans
  apply (pow_le_pow_left₀ (norm_nonneg _) ((pow_unit (token_le _ _) k).trans
    (mul_le_mul_of_nonneg_left (token_end h.hd (h.inside hn)) (Nat.cast_nonneg _))) r).trans_eq
  rw [mul_pow,div_pow,mul_pow,mul_pow]
  ring

end B22Diff
end
end UnitDiffEndpoint

/- Source unit DiffMoment.lean -/
section UnitDiffMoment
noncomputable section
namespace B22Diff
open Finset

lemma sqrt_cell (n : ℕ) :
    1/Real.sqrt (left n) ≤ 2*(Real.sqrt ((n+1:ℕ):ℝ)-Real.sqrt n) := by
  have hs := Real.sqrt_pos.mpr (left_pos n)
  have he : ((n+1:ℕ):ℝ)=left n := by simp [left]
  rw [he,div_le_iff₀ hs]
  have hu : Real.sqrt (left n)^2=(n:ℝ)+1 := Real.sq_sqrt (left_pos n).le
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),
    sq_nonneg (Real.sqrt (left n)-Real.sqrt n)]

lemma sqrt_sum (N : ℕ) :
    ∑ n ∈ range N, 1/Real.sqrt (left n) ≤ 2*Real.sqrt N := by
  refine (sum_le_sum (fun n _ => sqrt_cell n)).trans_eq ?_
  rw [←mul_sum,sum_range_sub (fun i : ℕ => Real.sqrt i)]
  simp

lemma mono_moment {u : ℝ} (hu : 0 ≤ u) (r : ℕ) :
    u^r ≤ (2^r*(r.factorial:ℝ))*Real.sqrt (Real.exp u) := by
  have h := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ u/2) r
  rw [Real.exp_half,div_pow,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

variable {d : ℝ} {N n : ℕ}

lemma Stage.moment (h : Stage d N) (r : ℕ) :
    ∑ n ∈ range N, (len d-Real.log (left n))^r ≤
      2*(2^r*(r.factorial:ℝ))*N := by
  let C : ℝ := 2^r*(r.factorial:ℝ)
  have hc : 0 < C := by unfold C; positivity
  calc
    _ ≤ ∑ n ∈ range N, (C*Real.sqrt N)*(1/Real.sqrt (left n)) := by
      refine sum_le_sum fun n hn => ?_
      refine (mono_moment (sub_nonneg.mpr (h.inside hn)) r).trans_eq ?_
      rw [Real.exp_sub,h.exp_len,Real.exp_log (left_pos _),Real.sqrt_div h.hn.le]
      unfold C
      ring
    _ ≤ C*Real.sqrt N*(2*Real.sqrt N) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (sqrt_sum N) (by positivity)
    _ = _ := by
      rw [show C*Real.sqrt N*(2*Real.sqrt N) = 2*C*Real.sqrt N^2 by ring,
        Real.sq_sqrt h.hn.le]

end B22Diff
end
end UnitDiffMoment

/- Source unit DiffResidual.lean -/
section UnitDiffResidual
noncomputable section
namespace B22Diff
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma residual_save (K k : ℕ) (hk : 0 < k) :
    Saving K (residual 0 k (K+1)) := by
  refine ⟨(k*Real.pi)^(K+1)*(2*(2^(K+1)*((K+1).factorial:ℝ))),by positivity,fun d N h => ?_⟩
  have hp := len_pos h.hd
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun n hn => h.residual_le hn k (K+1))).trans ?_)
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (h.moment (K+1)) (by positivity :
    0 ≤ ((k:ℝ)*Real.pi)^(K+1)/len d^(K+1))).trans_eq (by unfold steep; ring)

theorem recovered (K : ℕ) : Saving K (fun _ n => (μ (n+1):ℂ)) :=
  undo le_rfl (K+1) (residual_save K (order K) (by unfold order; omega))

lemma nat_mob (N : ℕ) :
    (∑ n ∈ range N, (μ (n+1):ℂ)) = ((∑ n ∈ Icc 1 N, (μ n:ℝ):ℝ):ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,sum_Icc_succ_top (by omega : 1 ≤ N+1),
      Complex.ofReal_add,Complex.ofReal_intCast]

end B22Diff
end
end UnitDiffResidual

/- Source unit DiffOrdinary.lean -/
section UnitDiffOrdinary
/- Unconditional arbitrary fixed log savings from finite differences on
   the line Re s = 1 + 1/log N. Only Mathlib is imported transitively. -/
noncomputable section
namespace B22Diff
open Finset Filter

theorem stage_large {N : ℕ} (hn : 0 < (N:ℝ)) (hl : 2^16 ≤ Real.log (N:ℝ)) :
    ∃ d, Stage d N := by
  have hp : 0 < Real.log (N:ℝ) := lt_of_lt_of_le (by norm_num) hl
  let d := Real.log N ^ (((16:ℕ):ℝ)⁻¹)
  have hd : 0 < d := Real.rpow_pos_of_pos hp _
  have he : len d = Real.log N := Real.rpow_inv_natCast_pow hp.le (by decide : 16 ≠ (0:ℕ))
  exact ⟨d,le_of_pow_le_pow_left₀ (n := 16) (by norm_num) hd.le (hl.trans_eq he.symm),hn,he.symm⟩

theorem ordinary : ∀ K : ℕ, ∀ᶠ t : ℕ in atTop,
    |∑ r ∈ Icc 1 t, ((ArithmeticFunction.moebius r : ℤ) : ℝ)| ≤
      (t : ℝ) / Real.log (t : ℝ) ^ K := by
  intro K
  obtain ⟨C,hC,h⟩ := recovered K
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (2^16),ht.eventually_ge_atTop C,
    eventually_gt_atTop 0] with N hl hc hn
  obtain ⟨d,he⟩ := stage_large (by exact_mod_cast hn) hl
  have ho := h d N he
  have hp := hC.trans_le hc
  rw [nat_mob,Complex.norm_real,Real.norm_eq_abs,steep,←he.link] at ho
  apply ho.trans
  apply (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (N:ℝ)/Real.log N^(K+1))).trans_eq
  rw [pow_succ]
  field_simp

end B22Diff
end
end UnitDiffOrdinary

/- Source unit DiffAt.lean -/
section UnitDiffAt
noncomputable section
namespace B22Diff
open Finset Filter

def FamilyGoal : Prop := ∀ K : ℕ, ∀ᶠ t : ℕ in Filter.atTop, |∑ r ∈ Finset.Icc 1 t, ((ArithmeticFunction.moebius r : ℤ) : ℝ)| ≤ (t : ℝ) / Real.log (t : ℝ) ^ K

def FixedGoal (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in Filter.atTop,
    |∑ r ∈ Finset.Icc 1 t, ((ArithmeticFunction.moebius r : ℤ) : ℝ)| ≤
      (t:ℝ) * (C / (1 + Real.log (t:ℝ))^k)

theorem family : FamilyGoal := ordinary

theorem fixed (k : ℕ) : FixedGoal k := by
  refine ⟨2^k,by positivity,?_⟩
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ordinary k,ht.eventually_ge_atTop 1] with N h hl
  have hp : 0 < Real.log N := by linarith
  apply h.trans
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k)
    (Nat.cast_nonneg _)

end B22Diff
end
end UnitDiffAt

/- Source unit FareyLine.lean -/
section UnitFareyLine
/- A telescoping square majorant for separated points.
   The constants here are intentionally non-optimal. -/
noncomputable section
namespace B22Sieve
open Finset
open scoped Classical

variable {ι : Type*} {s : Finset ι} {θ : ι → ℝ} {δ a : ℝ}

def Apart (δ : ℝ) (s : Finset ι) (θ : ι → ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |θ i-θ j|

def Spaced (δ : ℝ) (s : Finset ι) (θ : ι → ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |θ i-θ j| ∧ |θ i-θ j| ≤ 1-δ

lemma decrement (hp : 0 < δ) (h : δ ≤ a) :
    2/(δ*(a+δ))+1/a^2 ≤ 2/(δ*a) := by
  have ha := hp.trans_le h
  field_simp
  nlinarith

lemma square_line (hp : 0 < δ) (ha : δ ≤ a) (h : Apart δ s θ)
    (hu : ∀ i ∈ s, a ≤ θ i) :
    ∑ i ∈ s, 1/(θ i)^2 ≤ 2/(δ*a) := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    have ha' := hp.trans_le ha
    rcases s.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty]; positivity
    obtain ⟨i,hi,hmin⟩ := exists_min_image s θ he
    have hc := hu i hi
    have hm := ha.trans hc
    have ht : Apart δ (s.erase i) θ := fun j hj k hk => h j
      (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
    have hl (j) (hj : j ∈ s.erase i) : θ i+δ ≤ θ j := by
      have he' := mem_erase.mp hj
      have hw := h j he'.2 i hi he'.1
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin _ he'.2))] at hw
      linarith
    rw [←sum_erase_add _ _ hi]
    exact ((add_le_add_left (ih _ (erase_ssubset hi) (by linarith) ht hl) _).trans
      (decrement hp hm)).trans (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (mul_le_mul_of_nonneg_left hc hp.le))

lemma square_base (hp : 0 < δ) (h : Apart δ s θ) (hu : ∀ i ∈ s, δ ≤ θ i) :
    ∑ i ∈ s, 1/(θ i)^2 ≤ 2/δ^2 := by
  simpa only [sq] using square_line hp le_rfl h hu

end B22Sieve
end
end UnitFareyLine

/- Source unit FareySide.lean -/
section UnitFareySide
noncomputable section
namespace B22Sieve
open Finset B22Diff
open scoped Classical

def gram (M B : ℕ) (x : ℝ) : ℝ := ‖geometric M x‖*‖geometric B x‖

lemma geom_ratio (M : ℕ) {x : ℝ} (hx : 0 < |x|) (hx' : |x| < 1) :
    ‖geometric M x‖ ≤ 1/(2*min |x| (1-|x|)) := by
  have hp : 0 < min |x| (1-|x|) := lt_min hx (by linarith)
  have h := mul_le_mul_of_nonneg_left (osc_chord hx'.le) (norm_nonneg (geometric M x))
  rw [←norm_mul,geometric_mul] at h
  have he := h.trans (norm_sub_le _ _)
  rw [osc_unit,norm_one] at he
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma gram_off (M B : ℕ) {x : ℝ} (hx : 0 < |x|) (hx' : |x| < 1) :
    gram M B x ≤ (1/|x|^2 + 1/(1-|x|)^2)/4 := by
  have hp : 0 < min |x| (1-|x|) := lt_min hx (by linarith)
  apply (mul_le_mul (geom_ratio M hx hx') (geom_ratio B hx hx') (norm_nonneg _)
    (by positivity)).trans
  rw [←sq,div_pow,one_pow,mul_pow,show (2:ℝ)^2=4 by norm_num,
    show 1/(4*min |x| (1-|x|)^2) = 1/(min |x| (1-|x|))^2/4 by ring]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases le_total |x| (1-|x|) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (by positivity)

variable {ι : Type*} {s : Finset ι} {θ : ι → ℝ} {δ x : ℝ}

lemma gram_side (M B : ℕ) (hp : 0 < δ)
    (h : Apart δ s (fun i => |x-θ i|))
    (hu : ∀ i ∈ s, δ ≤ |x-θ i| ∧ |x-θ i| ≤ 1-δ) :
    ∑ i ∈ s, gram M B (x-θ i) ≤ 1/δ^2 := by
  have he := square_base hp h fun i hi => (hu i hi).1
  have hc : Apart δ s (fun i => 1-|x-θ i|) := by
    intro i hi j hj hne
    rw [sub_sub_sub_cancel_left]
    exact h j hj i hi hne.symm
  have hf := square_base hp hc fun i hi => by linarith [(hu i hi).2]
  refine (sum_le_sum (fun i hi => gram_off M B (hp.trans_le (hu i hi).1)
    (by linarith [(hu i hi).2]))).trans ?_
  rw [←sum_div,sum_add_distrib]
  exact (div_le_div_of_nonneg_right (add_le_add he hf) (by norm_num : 0 ≤ (4:ℝ))).trans_eq
    (by ring)

end B22Sieve
end
end UnitFareySide

/- Source unit FareyRow.lean -/
section UnitFareyRow
noncomputable section
namespace B22Sieve
open Finset B22Diff
open scoped Classical ComplexConjugate

lemma geom_zero (M : ℕ) : geometric M 0 = (M:ℂ) := by simp [geometric,osc_zero]

lemma geom_neg (M : ℕ) (x : ℝ) : geometric M (-x) = conj (geometric M x) := by
  simp only [geometric,map_sum,mul_neg,osc_neg]

lemma gram_symm (M B : ℕ) (x y : ℝ) : gram M B (x-y) = gram M B (y-x) := by
  rw [←neg_sub y x,gram,gram,geom_neg,geom_neg,Complex.norm_conj,Complex.norm_conj]

variable {ι : Type*} {s : Finset ι} {θ : ι → ℝ} {δ : ℝ}

lemma row_punctured (M B : ℕ) (hp : 0 < δ) (h : Spaced δ s θ) (i : ι) (hi : i ∈ s) :
    ∑ j ∈ s.erase i, gram M B (θ i-θ j) ≤ 2/δ^2 := by
  let t := s.erase i
  let p := fun j => θ j ≤ θ i
  have hx (j) (hj : j ∈ t) := h i hi j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm
  have hL : Apart δ (t.filter p) (fun j => |θ i-θ j|) := by
    intro j hj k hk hne
    dsimp only
    obtain ⟨hj',hc⟩ := mem_filter.mp hj
    obtain ⟨hk',hd⟩ := mem_filter.mp hk
    rw [abs_of_nonneg (sub_nonneg.mpr (show θ j ≤ θ i from hc)),
      abs_of_nonneg (sub_nonneg.mpr (show θ k ≤ θ i from hd)),sub_sub_sub_cancel_left]
    exact (h k (mem_of_mem_erase hk') j (mem_of_mem_erase hj') hne.symm).1
  have hR : Apart δ (t.filter (fun j => ¬p j)) (fun j => |θ i-θ j|) := by
    intro j hj k hk hne
    dsimp only
    obtain ⟨hj',hc⟩ := mem_filter.mp hj
    obtain ⟨hk',hd⟩ := mem_filter.mp hk
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (show ¬ θ j ≤ θ i from hc))),
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (show ¬ θ k ≤ θ i from hd))),
      neg_sub,neg_sub,sub_sub_sub_cancel_right]
    exact (h j (mem_of_mem_erase hj') k (mem_of_mem_erase hk') hne).1
  rw [←sum_filter_add_sum_filter_not t p]
  exact (add_le_add
    (gram_side M B hp hL (fun j hj => hx j (mem_filter.mp hj).1))
    (gram_side M B hp hR (fun j hj => hx j (mem_filter.mp hj).1))).trans_eq (by ring)

lemma row_bound {B : ℕ} (hb : 0 < B) (h : Spaced (1/(B:ℝ)) s θ)
    (W : ℕ) (i : ι) (hi : i ∈ s) :
    ∑ j ∈ s, gram (W+B) B (θ i-θ j) ≤ ((W:ℝ)+3*B)*B := by
  have hp : 0 < (B:ℝ) := by exact_mod_cast hb
  rw [←sum_erase_add _ _ hi]
  apply (add_le_add_left (row_punctured (W+B) B (by positivity) h i hi) _).trans_eq
  rw [sub_self,gram,geom_zero,geom_zero,Complex.norm_natCast,Complex.norm_natCast,
    Nat.cast_add,one_div,inv_pow,div_inv_eq_mul]
  ring

end B22Sieve
end
end UnitFareyRow

/- Source unit FareySchur.lean -/
section UnitFareySchur
noncomputable section
namespace B22Sieve
open Finset

variable {ι : Type*} {s : Finset ι}

lemma schur {K : ι → ι → ℝ} (b : ι → ℂ) {A : ℝ}
    (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hr : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ A) :
    (∑ i ∈ s, ∑ j ∈ s, ‖b i‖*‖b j‖*K i j) ≤ A * ∑ i ∈ s, ‖b i‖^2 := by
  have hm : (∑ i ∈ s, ∑ j ∈ s, ‖b i‖^2*K i j) ≤ A * ∑ i ∈ s, ‖b i‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [←mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have he : (∑ i ∈ s, ∑ j ∈ s, ‖b j‖^2*K i j) ≤ A * ∑ i ∈ s, ‖b i‖^2 := by
    rw [sum_comm]
    apply le_trans _ hm
    exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i])
  have hh : (∑ i ∈ s, ∑ j ∈ s, ‖b i‖*‖b j‖*K i j) ≤
      ∑ i ∈ s, ∑ j ∈ s, (‖b i‖^2*K i j+‖b j‖^2*K i j)/2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hu := mul_nonneg (sq_nonneg (‖b i‖-‖b j‖)) (hn i j)
    linarith
  simp only [←sum_div,sum_add_distrib] at hh
  linarith

lemma schur_norm {F : ι → ι → ℂ} {b : ι → ℂ} {A : ℝ}
    (hs : ∀ i j, ‖F i j‖ = ‖F j i‖) (hr : ∀ i ∈ s, ∑ j ∈ s, ‖F i j‖ ≤ A) :
    ‖∑ i ∈ s, ∑ j ∈ s, b i*star (b j)*F i j‖ ≤ A*∑ i ∈ s, ‖b i‖^2 := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_)
  simp only [norm_mul,norm_star]
  exact schur b (fun _ _ => norm_nonneg _) hs hr

end B22Sieve
end
end UnitFareySchur

/- Source unit FareyBox.lean -/
section UnitFareyBox
noncomputable section
namespace B22Sieve
open Finset B22Diff
open scoped ComplexConjugate

def kernel (M B : ℕ) (x : ℝ) : ℂ := geometric M x * conj (geometric B x)

lemma kernel_sum (M B : ℕ) (x : ℝ) :
    ∑ i ∈ range M, ∑ j ∈ range B, osc (((i:ℝ)-j)*x) = kernel M B x := by
  rw [kernel,geometric,geometric,map_sum,sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [sub_mul,osc_pair]

variable {ι : Type*}

def synth (s : Finset ι) (θ : ι → ℝ) (b : ι → ℂ) (n : ℝ) :=
  ∑ i ∈ s, b i * osc (n*θ i)

lemma synth_norm (s : Finset ι) (θ : ι → ℝ) (b : ι → ℂ) (n : ℝ) :
    ((‖synth s θ b n‖^2:ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, b i*conj (b j)*osc (n*(θ i-θ j)) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,synth,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,mul_sub,←osc_pair]
  ring

lemma exchange {κ : Type*} (J : Finset ι) (K : Finset κ) (M B : ℕ)
    (f : ℕ → ℕ → ι → κ → ℂ) :
    (∑ i ∈ range M, ∑ j ∈ range B, ∑ u ∈ J, ∑ v ∈ K, f i j u v) =
    ∑ u ∈ J, ∑ v ∈ K, ∑ i ∈ range M, ∑ j ∈ range B, f i j u v := by
  have h (i j : ℕ) : (∑ u ∈ J, ∑ v ∈ K, f i j u v) =
      ∑ z ∈ J ×ˢ K, f i j z.1 z.2 := by rw [sum_product]
  simp_rw [h]
  have g (i : ℕ) : (∑ j ∈ range B, ∑ z ∈ J ×ˢ K, f i j z.1 z.2) =
      ∑ z ∈ J ×ˢ K, ∑ j ∈ range B, f i j z.1 z.2 := sum_comm
  simp_rw [g]
  rw [sum_comm,sum_product]

lemma box_identity (s : Finset ι) (θ : ι → ℝ) (b : ι → ℂ) (M B : ℕ) :
    ((∑ i ∈ range M, ∑ j ∈ range B, ‖synth s θ b ((i:ℝ)-j)‖^2:ℝ):ℂ) =
      ∑ u ∈ s, ∑ v ∈ s, b u*conj (b v)*kernel M B (θ u-θ v) := by
  simp_rw [Complex.ofReal_sum,synth_norm]
  rw [exchange]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [←mul_sum,kernel_sum]

end B22Sieve
end
end UnitFareyBox

/- Source unit FareyFrame.lean -/
section UnitFareyFrame
noncomputable section
namespace B22Sieve
open Finset B22Diff
open scoped ComplexConjugate

variable {ι : Type*} {s : Finset ι} {θ : ι → ℝ} {B : ℕ}

lemma kernel_norm (M B : ℕ) (x : ℝ) : ‖kernel M B x‖ = gram M B x := by
  rw [kernel,norm_mul,Complex.norm_conj,gram]

lemma box_bound (hb : 0 < B) (h : Spaced (1/(B:ℝ)) s θ) (W : ℕ) (b : ι → ℂ) :
    (∑ i ∈ range (W+B), ∑ j ∈ range B, ‖synth s θ b ((i:ℝ)-j)‖^2) ≤
      (((W:ℝ)+3*B)*B)*∑ u ∈ s, ‖b u‖^2 := by
  have symm (i j : ι) : ‖kernel (W+B) B (θ i-θ j)‖ = ‖kernel (W+B) B (θ j-θ i)‖ := by
    rw [kernel_norm,kernel_norm,gram_symm]
  have row (i) (hi : i ∈ s) :
      (∑ j ∈ s, ‖kernel (W+B) B (θ i-θ j)‖) ≤ ((W:ℝ)+3*B)*B := by
    simp only [kernel_norm]
    exact row_bound hb h W _ hi
  have he := schur_norm (F := fun i j => kernel (W+B) B (θ i-θ j)) (b := b) symm row
  change ‖∑ i ∈ s, ∑ j ∈ s, b i*conj (b j)*kernel (W+B) B (θ i-θ j)‖ ≤ _ at he
  rw [←box_identity,Complex.norm_real,Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

def twist (θ : ι → ℝ) (a : ℕ) (b : ι → ℂ) (i : ι) := b i*osc (a*θ i)

lemma twist_energy (θ : ι → ℝ) (a : ℕ) (b : ι → ℂ) (s : Finset ι) :
    ∑ u ∈ s, ‖twist θ a b u‖^2 = ∑ u ∈ s, ‖b u‖^2 := by
  simp only [twist,norm_mul,osc_unit,mul_one]

lemma twist_eq (a n j : ℕ) (hn : a ≤ n) (s : Finset ι) (θ : ι → ℝ) (b : ι → ℂ) :
    synth s θ (twist θ a b) (((n-a+j:ℕ):ℝ)-j) = synth s θ b n := by
  refine sum_congr rfl fun i _ => ?_
  rw [twist,mul_assoc,←osc_add,Nat.cast_add,Nat.cast_sub hn]
  ring_nf

end B22Sieve
end
end UnitFareyFrame

/- Source unit FareyDual.lean -/
section UnitFareyDual
noncomputable section
namespace B22Sieve
open Finset

variable {ι : Type*} {s : Finset ι} {θ : ι → ℝ} {B W j : ℕ} {S : Finset ℕ}

lemma cover (a : ℕ) (ha : ∀ n ∈ S, a ≤ n) (hw : ∀ n ∈ S, n-a ≤ W)
    (hj : j ∈ range B) (s : Finset ι) (θ : ι → ℝ) (b : ι → ℂ) :
    ∑ n ∈ S, ‖synth s θ b n‖^2 ≤
      ∑ i ∈ range (W+B), ‖synth s θ (twist θ a b) ((i:ℝ)-j)‖^2 := by
  let f := fun n : ℕ => n-a+j
  have hm : S.image f ⊆ range (W+B) := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (hw n hn) (mem_range.mp hj))
  have hi : Set.InjOn f ↑S := by
    intro n hn m hm he
    have hn' := ha n hn
    have hm' := ha m hm
    dsimp [f] at he
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hm (fun i _ _ => sq_nonneg _))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun n hn => by rw [show f n=n-a+j by rfl,
    twist_eq a n j (ha _ hn)])

theorem dual (hb : 0 < B) (h : Spaced (1/(B:ℝ)) s θ)
    (a : ℕ) (ha : ∀ n ∈ S, a ≤ n) (hw : ∀ n ∈ S, n-a ≤ W) (b : ι → ℂ) :
    (∑ n ∈ S, ‖synth s θ b n‖^2) ≤ ((W:ℝ)+3*B)*∑ u ∈ s, ‖b u‖^2 := by
  have he := box_bound hb h W (twist θ a b)
  rw [sum_comm,twist_energy] at he
  have hx := (sum_le_sum (s := range B) fun j hj => cover a ha hw hj s θ b).trans he
  rw [sum_const,card_range,nsmul_eq_mul] at hx
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : 0 < (B:ℝ))
  exact hx.trans_eq (by ring)

end B22Sieve
end
end UnitFareyDual

/- Source unit FareyTranspose.lean -/
section UnitFareyTranspose
noncomputable section
namespace B22Sieve
open Finset B22Diff
open scoped ComplexConjugate

variable {ι : Type*}
def trigon (S : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) :=
  ∑ n ∈ S, a n*osc ((n:ℝ)*x)

lemma pairing (S : Finset ℕ) (a : ℕ → ℂ) (s : Finset ι) (θ : ι → ℝ) :
    ((∑ i ∈ s, ‖trigon S a (θ i)‖^2:ℝ):ℂ) =
    ∑ n ∈ S, a n*synth s θ (fun i => conj (trigon S a (θ i))) n := by
  simp only [synth,mul_sum]
  rw [sum_comm (s := S),Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  conv_lhs => lhs; unfold trigon
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma transpose {S : Finset ℕ} {s : Finset ι} {θ : ι → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hd : ∀ b, (∑ n ∈ S, ‖synth s θ b n‖^2) ≤ A*∑ i ∈ s, ‖b i‖^2)
    (a : ℕ → ℂ) :
    ∑ i ∈ s, ‖trigon S a (θ i)‖^2 ≤ A*∑ n ∈ S, ‖a n‖^2 := by
  let b := fun i => conj (trigon S a (θ i))
  let Z := ∑ i ∈ s, ‖trigon S a (θ i)‖^2
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have hc : (∑ i ∈ s, ‖b i‖^2) = Z := by simp only [b,Z,Complex.norm_conj]
  have hu : Z ≤ ∑ n ∈ S, ‖a n‖*‖synth s θ b n‖ := by
    have he := norm_sum_le S (fun n => a n*synth s θ b n)
    simp only [norm_mul] at he
    rw [←pairing,Complex.norm_real,Real.norm_eq_abs] at he
    exact (le_abs_self _).trans he
  have ht := hd b
  rw [hc] at ht
  have hb : Z^2 ≤ (∑ n ∈ S, ‖a n‖^2)*(A*Z) :=
    ((pow_le_pow_left₀ hz hu 2).trans (sum_mul_sq_le_sq_mul_sq S _ _)).trans
      (mul_le_mul_of_nonneg_left ht (sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hp : 0 < Z
  · exact le_of_mul_le_mul_right (by rw [sq] at hb; convert hb using 1; ring) hp
  have ha : A*∑ n ∈ S, ‖a n‖^2 ≥ 0 := by
    exact mul_nonneg hA (sum_nonneg fun _ _ => sq_nonneg _)
  exact (le_of_not_gt hp).trans ha

end B22Sieve
end
end UnitFareyTranspose

/- Source unit FareySeparation.lean -/
section UnitFareySeparation
noncomputable section
namespace B22Sieve
open Finset B22V2

abbrev Index := Σ _q : ℕ, ℕ
def points (Q : ℕ) : Finset Index := (Icc 1 Q).sigma reduced
def angle (x : Index) := (x.2:ℝ)/x.1

variable {x y : Index} {Q : ℕ}

lemma valid (hx : x ∈ points Q) :
    1 ≤ x.1 ∧ x.1 ≤ Q ∧ x.2 < x.1 ∧ x.2.Coprime x.1 := by
  simpa only [points,reduced,mem_sigma,mem_Icc,mem_filter,mem_range,and_assoc] using hx

lemma cross_unique (hx : x ∈ points Q) (hy : y ∈ points Q)
    (hc : x.2*y.1=y.2*x.1) : x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  obtain ⟨hi,-,-,ha⟩ := valid hx
  obtain ⟨hj,-,-,hb⟩ := valid hy
  dsimp only at hc ha hb hi hj
  have he : i = j := Nat.dvd_antisymm
    (ha.symm.dvd_of_dvd_mul_left (hc.symm ▸ dvd_mul_left i b))
    (hb.symm.dvd_of_dvd_mul_left (hc ▸ dvd_mul_left j a))
  subst j
  have : a = b := Nat.eq_of_mul_eq_mul_right hi hc
  subst b
  rfl

lemma range_angle (hx : x ∈ points Q) : 0 ≤ angle x ∧ angle x ≤ 1-1/((Q^2:ℕ):ℝ) := by
  obtain ⟨hi,hQ,ha,-⟩ := valid hx
  have hp : 0 < (x.1:ℝ) := by exact_mod_cast hi
  have hl : (x.1:ℝ) ≤ ((Q^2:ℕ):ℝ) := by
    exact_mod_cast hQ.trans (Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) Q)
  have he : (x.2:ℝ)+1 ≤ x.1 := by exact_mod_cast ha
  refine ⟨by unfold angle; positivity,?_⟩
  apply le_trans (b := 1-1/(x.1:ℝ)) _ (sub_le_sub_left (one_div_le_one_div_of_le hp hl) _)
  rw [angle,le_sub_iff_add_le,←add_div,div_le_one hp]
  exact he

lemma lower_angle (hx : x ∈ points Q) (hy : y ∈ points Q) (h : x ≠ y) :
    1/((Q^2:ℕ):ℝ) ≤ |angle x-angle y| := by
  have hu : x.2*y.1 ≠ y.2*x.1 := fun e => h (cross_unique hx hy e)
  have hc : (1:ℝ) ≤ |(x.2:ℝ)*y.1-y.2*x.1| := by
    rcases lt_or_gt_of_ne hu with hi|hi
    · have hh : (x.2:ℝ)*y.1+1 ≤ y.2*x.1 := by exact_mod_cast hi
      linarith [neg_le_abs ((x.2:ℝ)*y.1-y.2*x.1)]
    · have hh : (y.2:ℝ)*x.1+1 ≤ x.2*y.1 := by exact_mod_cast hi
      linarith [le_abs_self ((x.2:ℝ)*y.1-y.2*x.1)]
  obtain ⟨hi,hQ,-⟩ := valid hx
  obtain ⟨hj,hR,-⟩ := valid hy
  have hp : 0 < (x.1:ℝ) := by exact_mod_cast hi
  have hq : 0 < (y.1:ℝ) := by exact_mod_cast hj
  have he : (x.1:ℝ)*y.1 ≤ ((Q^2:ℕ):ℝ) := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hQ hR
  rw [angle,angle,div_sub_div _ _ hp.ne' hq.ne',mul_comm (x.1:ℝ) (y.2:ℝ),
    abs_div,abs_of_pos (mul_pos hp hq)]
  exact (one_div_le_one_div_of_le (mul_pos hp hq) he).trans
    (div_le_div_of_nonneg_right hc (by positivity))

theorem separated (Q : ℕ) : Spaced (1/((Q^2:ℕ):ℝ)) (points Q) angle := by
  intro x hx y hy h
  obtain ⟨hl,hr⟩ := range_angle hx
  obtain ⟨hh,he⟩ := range_angle hy
  exact ⟨lower_angle hx hy h,abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩⟩

end B22Sieve
end
end UnitFareySeparation

/- Source unit FareyAdditive.lean -/
section UnitFareyAdditive
noncomputable section
namespace B22Sieve
open Finset B22V2

def Span (S : Finset ℕ) (W : ℝ) := ∀ i ∈ S, ∀ j ∈ S, (i:ℝ)-j ≤ W

theorem additive {S : Finset ℕ} {W : ℝ} (hw : Span S W) (Q : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ∑ c ∈ reduced q, ‖trigon S a ((c:ℝ)/q)‖^2) ≤
      (W+3*(Q:ℝ)^2)*∑ n ∈ S, ‖a n‖^2 := by
  rcases S.eq_empty_or_nonempty with hs|hs
  · simp [hs,trigon]
  let m := S.min' hs
  have hm : m ∈ S := min'_mem S hs
  have hl (n) (hn : n ∈ S) : m ≤ n := min'_le S n hn
  have hi (n) (hn : n ∈ S) : n-m ≤ ⌊W⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_sub (hl _ hn)]
    exact hw n hn m hm
  have he := hw m hm m hm
  rw [sub_self] at he
  by_cases hQ : Q = 0
  · subst Q; simp
    exact mul_nonneg he (sum_nonneg fun _ _ => sq_nonneg _)
  have ht := transpose (by positivity : 0 ≤ (⌊W⌋₊:ℝ)+3*((Q^2:ℕ):ℝ))
    (dual (by positivity : 0 < Q^2) (separated Q) m hl hi) a
  rw [points,sum_sigma,Nat.cast_pow] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le he) _)
    (sum_nonneg fun _ _ => sq_nonneg _))

end B22Sieve
end
end UnitFareyAdditive

/- Source unit FareyPrimitive.lean -/
section UnitFareyPrimitive
/- Turn the additive estimate into a primitive-character estimate using
   the finite identities supplied for the frozen v2 problem. -/
noncomputable section
namespace B22V2
open Finset
open scoped Classical

def primList (q : ℕ) := (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
def imaginaryPower (j : ℕ) (t : ℝ) := (j:ℂ) ^ (Complex.I * (t:ℂ))
def charPoly {q : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :=
  ∑ j ∈ Icc 1 N, a j * χ (j:ZMod q) * imaginaryPower j t

end B22V2

namespace B22Sieve
open Finset B22Finite B22V2
open scoped Classical

variable {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ)

def samples (c : ZMod q) := trigon S a ((c.val:ℝ)/q)

lemma osc_at (n : ℕ) (c : ZMod q) :
    B22Diff.osc ((n:ℝ)*((c.val:ℝ)/q)) = ZMod.stdAddChar ((n:ZMod q)*c) := by
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,E,B22Diff.osc] using
    E_std (q := q) (n:ℤ) c.val

lemma primitive_identity (χ : X q) (hχ : χ.IsPrimitive) :
    uAn (samples S a) χ =
      ((∑ n ∈ S, a n*χ (n:ZMod q))*gaussSum χ⁻¹ ZMod.stdAddChar) /
        (Real.sqrt q.totient:ℂ) := by
  rw [uAn]
  apply congrArg (fun z : ℂ => z/(Real.sqrt q.totient:ℂ))
  simp only [samples,trigon,osc_at,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have he : (∑ c : ZMod q, χ⁻¹ c * ZMod.stdAddChar ((n:ZMod q)*c)) =
      χ (n:ZMod q)*gaussSum χ⁻¹ ZMod.stdAddChar := by
    change gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n:ZMod q)) = _
    rw [gaussSum_mulShift_of_isPrimitive _ hχ.inv,inv_inv]
  rw [mul_assoc,←he,mul_sum]
  exact sum_congr rfl fun c _ => by ring

lemma primitive_le (χ : X q) (hχ : χ.IsPrimitive) :
    ‖∑ n ∈ S, a n*χ (n:ZMod q)‖^2 ≤ ‖uAn (samples S a) χ‖^2 := by
  rw [primitive_identity S a χ hχ,norm_div,div_pow,norm_mul,mul_pow,
    primitive_gauss_sq _ hχ.inv,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [le_div_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le q) (sq_nonneg _)

end B22Sieve
end
end UnitFareyPrimitive

/- Source unit FareyCharacter.lean -/
section UnitFareyCharacter
noncomputable section
namespace B22Sieve
open Finset B22V2 B22Finite
open scoped Classical

variable {S : Finset ℕ} {W : ℝ}

lemma primitive_row (q : ℕ) [NeZero q] (a : ℕ → ℂ) :
    (∑ χ ∈ primList q, ‖∑ n ∈ S, a n*χ (n:ZMod q)‖^2) ≤
      ∑ c ∈ reduced q, ‖trigon S a ((c:ℝ)/q)‖^2 := by
  have hh := sum_le_sum (s := primList q) fun χ hχ =>
    primitive_le S a χ (mem_filter.mp hχ).2
  apply (hh.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
    intros; exact sq_nonneg _))).trans_eq
  rw [u_energy,reduced,sum_filter]
  refine sum_bij (fun c _ => c.val) (fun c _ => mem_range.mpr c.val_lt) ?_ ?_ ?_
  · intro c _ d _ he
    exact ZMod.val_injective q he
  · intro c hc
    exact ⟨(c : ZMod q),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hc)⟩
  · intro c _
    simp only [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val,samples]

theorem character (hw : Span S W) (Q : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ∑ χ ∈ primList q, ‖∑ n ∈ S, a n*χ (n:ZMod q)‖^2) ≤
      (W+3*(Q:ℝ)^2)*∑ n ∈ S, ‖a n‖^2 := by
  apply le_trans _ (additive hw Q a)
  refine sum_le_sum fun q hq => ?_
  let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  exact primitive_row q a

end B22Sieve
end
end UnitFareyCharacter

/- Source unit SamplingTone.lean -/
section UnitSamplingTone
/- Radian frequencies. Integrating a finite Bessel inequality in one
   frequency cell will suffice for the continuous mean value bound. -/
noncomputable section
namespace B22Sieve
open Finset MeasureTheory B22Diff
open scoped ComplexConjugate

def tone (t x : ℝ) := Complex.exp (((t*x:ℝ):ℂ)*Complex.I)
def spacing (D : ℝ) := 2*Real.pi/D
def freq (D u : ℝ) (j : ℕ) := u+j*spacing D

lemma tone_cont (t : ℝ) : Continuous (tone t) := by unfold tone; fun_prop
lemma tone_cont' (x : ℝ) : Continuous (fun t => tone t x) := by unfold tone; fun_prop

lemma tone_norm (t x : ℝ) : ‖tone t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma tone_space (t x y : ℝ) : tone t (x+y) = tone t x*tone t y := by
  unfold tone
  rw [←Complex.exp_add]
  push_cast
  ring_nf

lemma tone_add (s t x : ℝ) : tone (s+t) x = tone s x*tone t x := by
  unfold tone
  rw [←Complex.exp_add]
  push_cast
  ring_nf

lemma tone_neg (t x : ℝ) : tone (-t) x = conj (tone t x) := by
  apply mul_left_cancel₀ (a := tone t x) (norm_pos_iff.mp (by rw [tone_norm]; norm_num))
  rw [←tone_add,add_neg_cancel,Complex.mul_conj,Complex.normSq_eq_norm_sq,tone_norm]
  simp [tone]

lemma tone_cpow {j : ℕ} (hj : 0 < j) (t : ℝ) :
    tone t (Real.log j) = (j:ℂ)^(Complex.I*(t:ℂ)) := by
  have he : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hj.ne' : (j:ℂ) ≠ 0),tone,
    ←Complex.ofReal_natCast,←Complex.ofReal_log he.le]
  push_cast
  ring_nf

lemma spacing_pos {D : ℝ} (hD : 0 < D) : 0 < spacing D := by unfold spacing; positivity

lemma tone_full {D : ℝ} (hD : 0 < D) (u : ℝ) (j k : ℕ) :
    tone (freq D u j-freq D u k) D = 1 := by
  have he : (freq D u j-freq D u k)*D = 2*Real.pi*((j:ℝ)-k) := by
    unfold freq spacing
    field_simp
    ring
  rw [tone,he,←osc,osc_sub,osc_nat,osc_nat,div_one]

end B22Sieve
end
end UnitSamplingTone

/- Source unit SamplingOrth.lean -/
section UnitSamplingOrth
noncomputable section
namespace B22Sieve
open Finset MeasureTheory
open scoped ComplexConjugate

variable {D : ℝ}

lemma freq_ne (hD : 0 < D) (u : ℝ) {j k : ℕ} (hne : j ≠ k) :
    freq D u j - freq D u k ≠ 0 := by
  rw [freq,freq,add_sub_add_left_eq_sub,←sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) (spacing_pos hD).ne'

lemma tone_integral (hD : 0 < D) (u : ℝ) (j k : ℕ) :
    (∫ x in 0..D, tone (freq D u j-freq D u k) x) = if j=k then (D:ℂ) else 0 := by
  by_cases he : j = k
  · simp [he,tone,intervalIntegral.integral_const]
  let c := ((freq D u j-freq D u k:ℝ):ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (freq_ne hD u he)) Complex.I_ne_zero
  have hh (x : ℝ) : tone (freq D u j-freq D u k) x = Complex.exp (c*x) := by
    unfold tone c
    push_cast
    ring_nf
  rw [ite_eq_right he,funext hh,integral_exp_mul_complex hc,←hh,←hh,tone_full hD]
  simp [tone]

def fan (D u : ℝ) (M : ℕ) (b : ℕ → ℂ) (x : ℝ) :=
  ∑ j ∈ range M, b j*tone (freq D u j) x

lemma fan_cont (D u : ℝ) (M : ℕ) (b : ℕ → ℂ) : Continuous (fan D u M b) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (tone_cont _)

lemma fan_norm (D u : ℝ) (M : ℕ) (b : ℕ → ℂ) (x : ℝ) :
    ((‖fan D u M b x‖^2:ℝ):ℂ) =
    ∑ j ∈ range M, ∑ k ∈ range M,
      b j*conj (b k)*tone (freq D u j-freq D u k) x := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,fan,map_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul,sub_eq_add_neg,tone_add,tone_neg]
  ring

end B22Sieve
end
end UnitSamplingOrth

/- Source unit SamplingInner.lean -/
section UnitSamplingInner
noncomputable section
namespace B22Sieve
open Finset MeasureTheory
open scoped ComplexConjugate

variable {D : ℝ}

lemma fan_energy (hD : 0 < D) (u : ℝ) (M : ℕ) (b : ℕ → ℂ) :
    (∫ x in 0..D, ‖fan D u M b x‖^2) = D*∑ j ∈ range M, ‖b j‖^2 := by
  let g := fun j k x => b j*conj (b k)*tone (freq D u j-freq D u k) x
  have hc (j k : ℕ) : Continuous (g j k) := continuous_const.mul (tone_cont _)
  have hf (j) : Continuous (fun x => ∑ k ∈ range M, g j k x) :=
    continuous_finsetSum _ fun k _ => hc j k
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal]
  simp_rw [fan_norm]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hf j).intervalIntegrable _ _),
    Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hc j k).intervalIntegrable _ _)]
  simp only [g,intervalIntegral.integral_const_mul,tone_integral hD,
    mul_ite,mul_zero,sum_ite_eq,hj,ite_true,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  ring

def fourierAt (D : ℝ) (f : ℝ → ℂ) (t : ℝ) := ∫ x in 0..D, f x*tone t x
def coord (D u : ℝ) (f : ℝ → ℂ) (j : ℕ) := conj (fourierAt D f (freq D u j))

lemma fan_inner {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 D) (u : ℝ) (M : ℕ) :
    (∫ x in 0..D, f x * fan D u M (coord D u f) x) =
      ((∑ j ∈ range M, ‖coord D u f j‖^2:ℝ):ℂ) := by
  have hi (j : ℕ) : IntervalIntegrable (fun x => f x*(coord D u f j*tone (freq D u j) x))
      volume 0 D := hf.mul_continuousOn (continuous_const.mul (tone_cont _)).continuousOn
  simp only [fan,mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j),Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_left_comm (f _) (coord D u f j),intervalIntegral.integral_const_mul,
    ←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  rw [←fourierAt,coord,starRingEnd_self_apply]

end B22Sieve
end
end UnitSamplingInner

/- Source unit SamplingCell.lean -/
section UnitSamplingCell
noncomputable section
namespace B22Sieve
open Finset MeasureTheory

variable {D : ℝ} {f : ℝ → ℂ}

lemma young (hD : 0 < D) (hf : IntervalIntegrable f volume 0 D)
    (hf₂ : IntervalIntegrable (fun x => ‖f x‖^2) volume 0 D)
    {g : ℝ → ℂ} (hg : Continuous g) :
    2*D*‖∫ x in 0..D, f x*g x‖ ≤
      D^2 * (∫ x in 0..D, ‖f x‖^2) + ∫ x in 0..D, ‖g x‖^2 := by
  have hi := (hf.mul_continuousOn hg.continuousOn).norm
  have hj : IntervalIntegrable (fun x => ‖g x‖^2) volume 0 D := (hg.norm.pow 2).intervalIntegrable 0 D
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm hD.le) (by positivity : 0 ≤ 2*D)).trans ?_
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (hf₂.const_mul (D^2)) hj]
  apply intervalIntegral.integral_mono_on hD.le (hi.const_mul _) ((hf₂.const_mul _).add hj)
  intro x _
  rw [norm_mul]
  nlinarith [sq_nonneg (D*‖f x‖-‖g x‖)]

theorem bessel (hD : 0 < D) (hf : IntervalIntegrable f volume 0 D)
    (hf₂ : IntervalIntegrable (fun x => ‖f x‖^2) volume 0 D)
    (M : ℕ) (u : ℝ) :
    ∑ j ∈ range M, ‖fourierAt D f (freq D u j)‖^2 ≤
      D * ∫ x in 0..D, ‖f x‖^2 := by
  have h := young hD hf hf₂ (fan_cont D u M (coord D u f))
  rw [fan_inner hf,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)),fan_energy hD] at h
  simp only [coord,Complex.norm_conj] at h
  apply le_of_mul_le_mul_left _ hD
  linarith

end B22Sieve
end
end UnitSamplingCell

/- Source unit SamplingTile.lean -/
section UnitSamplingTile
noncomputable section
namespace B22Sieve
open Finset MeasureTheory

lemma tiles {F : ℝ → ℝ} (hF : Continuous F) (D a : ℝ) (M : ℕ) :
    (∫ t in a..a+M*spacing D, F t) =
      ∫ u in a..a+spacing D, ∑ j ∈ range M, F (freq D u j) := by
  let endp := fun j : ℕ => a+j*spacing D
  have hh := intervalIntegral.sum_integral_adjacent_intervals (f := F)
    (a := endp) (n := M) (μ := volume) fun _ _ => hF.intervalIntegrable _ _
  have h (j : ℕ) : Continuous (fun u => F (freq D u j)) :=
    hF.comp (continuous_id'.add continuous_const)
  rw [intervalIntegral.integral_finsetSum (fun j _ => (h j).intervalIntegrable _ _)]
  rw [show endp 0 = a by simp [endp]] at hh
  rw [←hh]
  refine sum_congr rfl fun j _ => ?_
  rw [show endp (j+1) = a+spacing D+j*spacing D by
        unfold endp; push_cast; ring,show endp j=a+j*spacing D by rfl]
  exact (intervalIntegral.integral_comp_add_right F (j*spacing D)).symm

lemma tile_weight {F : ℝ → ℝ} {D V C : ℝ} (hD : 0 < D) (hV : 0 < V)
    (hF : Continuous F) (hf : ∀ t, 0 ≤ F t)
    (h : ∀ M u, ∑ j ∈ range M, F (freq D u j) ≤ D*C) :
    (∫ t in -V..V, F t) ≤ 2*Real.pi*C := by
  have hp := spacing_pos hD
  obtain ⟨M,hm⟩ := exists_nat_ge (2*V/spacing D)
  have he : V ≤ -V+M*spacing D := by
    have hw := (div_le_iff₀ hp).mp hm
    linarith
  apply le_trans (intervalIntegral.integral_mono_interval le_rfl (by linarith : -V ≤ V) he
    (Filter.Eventually.of_forall hf) (hF.intervalIntegrable _ _))
  have hc (j : ℕ) : Continuous (fun u => F (freq D u j)) :=
    hF.comp (continuous_id'.add continuous_const)
  have hu : Continuous (fun u => ∑ j ∈ range M, F (freq D u j)) :=
    continuous_finsetSum _ fun j _ => hc _
  rw [tiles hF D (-V) M]
  apply (intervalIntegral.integral_mono_on (by linarith : -V ≤ -V+spacing D)
    (hu.intervalIntegrable _ _) (intervalIntegrable_const (c := D*C)) (fun u _ => h M u)).trans_eq
  rw [intervalIntegral.integral_const,smul_eq_mul,spacing]
  field_simp
  ring

end B22Sieve
end
end UnitSamplingTile

/- Source unit SamplingContinuous.lean -/
section UnitSamplingContinuous
noncomputable section
namespace B22Sieve
open Finset MeasureTheory Filter

variable {D V : ℝ} {f : ℝ → ℂ}

lemma fourierAt_cont (hD : 0 < D) (hf : IntervalIntegrable f volume 0 D) :
    Continuous (fourierAt D f) := by
  unfold fourierAt
  simp_rw [intervalIntegral.integral_of_le hD.le]
  apply continuous_of_dominated (bound := fun x => ‖f x‖)
  · intro t
    exact (hf.mul_continuousOn (tone_cont t).continuousOn).1.aestronglyMeasurable
  · intro t
    exact Eventually.of_forall fun x => by rw [norm_mul,tone_norm,mul_one]
  · exact hf.norm.1
  · exact Eventually.of_forall fun x => continuous_const.mul (tone_cont' _)

theorem mean_square (hD : 0 < D) (hV : 0 < V) (hf : IntervalIntegrable f volume 0 D)
    (hf₂ : IntervalIntegrable (fun x => ‖f x‖^2) volume 0 D) :
    (∫ t in -V..V, ‖fourierAt D f t‖^2) ≤
      2*Real.pi * ∫ x in 0..D, ‖f x‖^2 :=
  tile_weight (F := fun t => ‖fourierAt D f t‖^2) hD hV ((fourierAt_cont hD hf).norm.pow 2)
    (fun _ => sq_nonneg _) (bessel hD hf hf₂)

end B22Sieve
end
end UnitSamplingContinuous

/- Source unit SamplingArc.lean -/
section UnitSamplingArc
noncomputable section
namespace B22Sieve
open Finset MeasureTheory

def pulse (r t : ℝ) := ∫ x in 0..r, tone t x

variable {r t x : ℝ}

lemma real_integral {F : ℝ → ℂ} (hc : Continuous F) (hr : 0 < r) :
    (∫ x in 0..r, (F x).re) = (∫ x in 0..r, F x).re := by
  rw [intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_of_le hr.le]
  exact integral_re (hc.intervalIntegrable (μ := volume) 0 r).1

lemma pulse_re (ht : |t| * r ≤ 1) (hx : x ∈ Set.Icc 0 r) :
    7/8 ≤ (tone t (-r/2) * tone t x).re := by
  rw [←tone_space,tone,Complex.exp_ofReal_mul_I_re]
  have hh : |t*(-r/2+x)| ≤ 1/2 := by
    rw [abs_mul]
    have hu : |-r/2+x| ≤ r/2 := abs_le.mpr
      ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg t)).trans (by linarith)
  refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at he
  linarith

lemma pulse_lower (hr : 0 < r) (ht : |t| * r ≤ 1) : 7/8*r ≤ ‖pulse r t‖ := by
  let g := fun x => tone t (-r/2)*tone t x
  have hc : Continuous g := continuous_const.mul (tone_cont _)
  have hu : (∫ _x in 0..r, (7:ℝ)/8) ≤ ∫ x in 0..r, (g x).re :=
    intervalIntegral.integral_mono_on hr.le intervalIntegrable_const
      ((Complex.continuous_re.comp hc).intervalIntegrable 0 r) (fun _ hx => pulse_re ht hx)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm,real_integral hc hr] at hu
  apply (hu.trans (Complex.re_le_norm _)).trans_eq
  rw [show g = (fun x => tone t (-r/2)*tone t x) by rfl,
    intervalIntegral.integral_const_mul,norm_mul,tone_norm,one_mul,pulse]

lemma pulse_shift (a r t : ℝ) :
    (∫ x in a..a+r, tone t x) = tone t a*pulse r t := by
  have he := intervalIntegral.integral_comp_add_right (a := 0) (b := r) (tone t) a
  rw [zero_add,add_comm r a] at he
  rw [←he]
  simp_rw [tone_space,intervalIntegral.integral_mul_const]
  exact mul_comm _ _

end B22Sieve
end
end UnitSamplingArc

/- Source unit SamplingSupport.lean -/
section UnitSamplingSupport
noncomputable section
namespace B22Sieve
open Finset MeasureTheory B22V2
open scoped Classical

def slide (r : ℝ) (j : ℕ) := Set.Ioc (Real.log j) (Real.log j+r)
def support (N : ℕ) (r x : ℝ) := (Icc 1 N).filter fun j => x ∈ slide r j
def lengthCap (N : ℕ) (r : ℝ) := (N:ℝ)+r

variable {N i j : ℕ} {r x : ℝ}

lemma cap_pos (N : ℕ) (hr : 0 < r) : 0 < lengthCap N r := by unfold lengthCap; positivity

lemma slide_in (hj : j ∈ Icc 1 N) (r : ℝ) : slide r j ⊆ Set.Ioc 0 (lengthCap N r) := by
  obtain ⟨hi,hn⟩ := mem_Icc.mp hj
  have hp : 1 ≤ (j:ℝ) := by exact_mod_cast hi
  have he : (j:ℝ) ≤ N := by exact_mod_cast hn
  intro x hx
  exact ⟨(Real.log_nonneg hp).trans_lt hx.1,hx.2.trans
    (add_le_add_left ((Real.log_le_sub_one_of_pos (by linarith : 0 < (j:ℝ))).trans
      (by linarith : (j:ℝ)-1 ≤ N)) r)⟩

lemma slide_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hj : j ∈ Icc 1 N) (hr : 0 < r) (f : ℝ → E) :
    (∫ x in 0..lengthCap N r, (slide r j).indicator f x)
      = ∫ x in Real.log j..Real.log j+r, f x := by
  rw [intervalIntegral.integral_of_le (cap_pos N hr).le,
    intervalIntegral.integral_of_le (by linarith : Real.log j ≤ Real.log j+r),
    setIntegral_indicator (t := slide r j) measurableSet_Ioc,Set.inter_eq_right.mpr (slide_in hj r)]
  rfl

lemma support_span (N : ℕ) (hr : 0 < r) (x : ℝ) : Span (support N r x) (N*r) := by
  intro i hi j hj
  obtain ⟨hi',hxi⟩ := mem_filter.mp hi
  obtain ⟨hj',hxj⟩ := mem_filter.mp hj
  have hp : 0 < (i:ℝ) := by exact_mod_cast (mem_Icc.mp hi').1
  have hq : 0 < (j:ℝ) := by exact_mod_cast (mem_Icc.mp hj').1
  have hv : (i:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hi').2
  have he := Real.add_one_le_exp (Real.log j-Real.log i)
  rw [Real.exp_sub,Real.exp_log hp,Real.exp_log hq,le_div_iff₀ hp] at he
  have he' : -r ≤ Real.log j-Real.log i := by linarith [hxi.1,hxj.2]
  nlinarith [mul_le_mul_of_nonneg_right he' hp.le]

end B22Sieve
end
end UnitSamplingSupport

/- Source unit SamplingShort.lean -/
section UnitSamplingShort
noncomputable section
namespace B22Sieve
open Finset MeasureTheory B22V2 Filter
open scoped Classical

def shorts {E : Type*} [AddCommMonoid E] (N : ℕ) (r : ℝ) (b : ℕ → E) (x : ℝ) :=
  ∑ j ∈ support N r x, b j

lemma shorts_expand {E : Type*} [AddCommMonoid E] (N : ℕ) (r : ℝ) (b : ℕ → E) (x : ℝ) :
    shorts N r b x = ∑ j ∈ Icc 1 N, (slide r j).indicator (fun _ => b j) x := by
  simp only [shorts,support,sum_filter,Set.indicator]

lemma atom_int {E : Type*} [NormedAddCommGroup E] (c : E) (N j : ℕ) (r : ℝ) :
    IntervalIntegrable ((slide r j).indicator (fun _ => c)) volume 0 (lengthCap N r) := by
  have hi : IntervalIntegrable (fun _ => c) volume 0 (lengthCap N r) :=
    intervalIntegrable_const
  exact ⟨hi.1.indicator measurableSet_Ioc,hi.2.indicator measurableSet_Ioc⟩

lemma shorts_int {E : Type*} [NormedAddCommGroup E] (N : ℕ) (r : ℝ) (b : ℕ → E) :
    IntervalIntegrable (shorts N r b) volume 0 (lengthCap N r) := by
  have he := IntervalIntegrable.sum (Icc 1 N) (fun j _ => atom_int (b j) N j r)
  rw [funext (shorts_expand N r b)]
  simpa only [←Finset.sum_apply] using he

lemma shorts_square (N : ℕ) (r : ℝ) (b : ℕ → ℂ) :
    IntervalIntegrable (fun x => ‖shorts N r b x‖^2) volume 0 (lengthCap N r) := by
  let C := ∑ j ∈ Icc 1 N, ‖b j‖
  have hm : Measurable (shorts N r b) := by
    rw [funext (shorts_expand N r b)]
    exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc
  apply IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := C^2))
    (hm.norm.pow_const 2).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => norm_nonneg _))

end B22Sieve
end
end UnitSamplingShort

/- Source unit SamplingSlices.lean -/
section UnitSamplingSlices
noncomputable section
namespace B22Sieve
open Finset MeasureTheory B22V2
open scoped Classical

variable {r : ℝ}

lemma short_area (N : ℕ) (hr : 0 < r) (b : ℕ → ℝ) :
    (∫ x in 0..lengthCap N r, shorts N r b x) = r*∑ j ∈ Icc 1 N, b j := by
  rw [funext (shorts_expand N r b),
    intervalIntegral.integral_finsetSum (fun j _ => atom_int (b j) N j r),mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [slide_integral hj hr,intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul]

lemma short_spectrum (N : ℕ) (hr : 0 < r) (b : ℕ → ℂ) (t : ℝ) :
    fourierAt (lengthCap N r) (shorts N r b) t =
      (∑ j ∈ Icc 1 N, b j*imaginaryPower j t)*pulse r t := by
  have he (j : ℕ) : IntervalIntegrable
      (fun x => (slide r j).indicator (fun _ => b j) x * tone t x)
      volume 0 (lengthCap N r) :=
    (atom_int (b j) N j r).mul_continuousOn (tone_cont t).continuousOn
  rw [fourierAt,funext (shorts_expand N r b)]
  simp only [sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun j _ => he j)]
  refine sum_congr rfl fun j hj => ?_
  have h (x : ℝ) : (slide r j).indicator (fun _ => b j) x * tone t x =
      (slide r j).indicator (fun y => b j*tone t y) x := by
    by_cases hx : x ∈ slide r j <;> simp [hx]
  rw [funext h,slide_integral hj hr,intervalIntegral.integral_const_mul,
    pulse_shift,tone_cpow (mem_Icc.mp hj).1,imaginaryPower,mul_assoc]

end B22Sieve
end
end UnitSamplingSlices

/- Source unit SamplingCharge.lean -/
section UnitSamplingCharge
noncomputable section
namespace B22Sieve
open Finset MeasureTheory B22V2
open scoped Classical

def dirichletSum (N : ℕ) (b : ℕ → ℂ) (t : ℝ) :=
  ∑ j ∈ Icc 1 N, b j * imaginaryPower j t

lemma dirichlet_cont (N : ℕ) (b : ℕ → ℂ) : Continuous (dirichletSum N b) := by
  refine continuous_finsetSum _ fun j hj => continuous_const.mul ?_
  have he : imaginaryPower j = fun t => tone t (Real.log j) :=
    funext fun t => (tone_cpow (mem_Icc.mp hj).1 t).symm
  rw [he]
  exact tone_cont' _

variable {V r : ℝ}

lemma sampled (hV : 0 < V) (hr : 0 < r) (h : V*r=1) (N : ℕ) (b : ℕ → ℂ) :
    (7/8*r)^2*(∫ t in -V..V, ‖dirichletSum N b t‖^2) ≤
      2*Real.pi * ∫ x in 0..lengthCap N r, ‖shorts N r b x‖^2 := by
  have hk := shorts_int N r b
  have hh := mean_square (cap_pos N hr) hV hk (shorts_square N r b)
  have hu : IntervalIntegrable (fun t => ‖dirichletSum N b t‖^2) volume (-V) V :=
    ((dirichlet_cont _ _).norm.pow 2).intervalIntegrable _ _
  have hw : IntervalIntegrable (fun t => ‖fourierAt (lengthCap N r) (shorts N r b) t‖^2)
      volume (-V) V := ((fourierAt_cont (cap_pos N hr) hk).norm.pow 2).intervalIntegrable _ _
  rw [←intervalIntegral.integral_const_mul]
  apply le_trans _ hh
  apply intervalIntegral.integral_mono_on (by linarith) (hu.const_mul _) hw
  intro t ht
  have hp := pulse_lower hr ((mul_le_mul_of_nonneg_right
    (show |t| ≤ V from abs_le.mpr ht) hr.le).trans_eq h)
  rw [short_spectrum N hr b,norm_mul,mul_pow _ ‖pulse r t‖,mul_comm,dirichletSum]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2) (sq_nonneg _)

end B22Sieve
end
end UnitSamplingCharge

/- Source unit SamplingPool.lean -/
section UnitSamplingPool
noncomputable section
namespace B22Sieve
open Finset MeasureTheory B22V2
open scoped Classical

lemma panel_exchange {ι : Type*} {κ : ι → Type*} {a b : ℝ}
    (s : Finset ι) (J : (i : ι) → Finset (κ i)) (f : (i : ι) → κ i → ℝ → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ J i, IntervalIntegrable (f i j) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, ∑ j ∈ J i, f i j x) volume a b ∧
    (∫ x in a..b, ∑ i ∈ s, ∑ j ∈ J i, f i j x) =
      ∑ i ∈ s, ∑ j ∈ J i, ∫ x in a..b, f i j x := by
  have hu (i) (hi : i ∈ s) : IntervalIntegrable (fun x => ∑ j ∈ J i, f i j x)
      volume a b := by
      convert IntervalIntegrable.sum (J i) (h i hi) using 1
      funext x
      rw [Finset.sum_apply]
  constructor
  · convert IntervalIntegrable.sum s hu using 1
    funext x
    rw [Finset.sum_apply]
  · rw [intervalIntegral.integral_finsetSum hu]
    exact sum_congr rfl fun i hi => intervalIntegral.integral_finsetSum (h i hi)

def modulate (a : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :=
  a n*χ (n:ZMod q)

lemma pool (N Q : ℕ) {r : ℝ} (hr : 0 < r) (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ∑ χ ∈ primList q,
      ∫ x in 0..lengthCap N r, ‖shorts N r (modulate a q χ) x‖^2) ≤
      (N*r+3*(Q:ℝ)^2)*(r*∑ n ∈ Icc 1 N, ‖a n‖^2) := by
  have hh := panel_exchange (Icc 1 Q) primList
    (fun q χ x => ‖shorts N r (modulate a q χ) x‖^2)
    (fun q _ χ _ => shorts_square N r (modulate a q χ))
  let g : ℕ → ℝ := fun n => ‖a n‖^2
  have hu := (shorts_int N r g).const_mul (N*r+3*(Q:ℝ)^2)
  rw [←hh.2,←short_area N hr (fun n => ‖a n‖^2),←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (cap_pos N hr).le hh.1 hu
  intro x _
  exact character (support_span N hr x) Q a

end B22Sieve
end
end UnitSamplingPool

/- Source unit SamplingBudget.lean -/
section UnitSamplingBudget
noncomputable section
namespace B22Sieve

lemma hybrid_const : 6*Real.pi ≤ (7/8)^2*Real.pi^3 := by
  have he : 6 ≤ (7/8)^2*Real.pi^2 := by nlinarith [Real.pi_gt_three]
  exact (mul_le_mul_of_nonneg_right he Real.pi_pos.le).trans_eq (by ring)

lemma hybrid_budget {V r E Z : ℝ} {N Q : ℕ} (hr : 0 < r) (h : V*r=1)
    (he : 0 ≤ E)
    (hs : (7/8*r)^2*Z ≤ 2*Real.pi*((N*r+3*(Q:ℝ)^2)*(r*E))) :
    Z ≤ Real.pi^3*((N:ℝ)+(Q:ℝ)^2*V)*E := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (7/8*r)^2)
  apply hs.trans
  calc
    _ ≤ 6*Real.pi*((N*(r^2)+(Q:ℝ)^2*r)*E) := by
      have hn : 0 ≤ 4*Real.pi*N*r^2*E := by positivity
      linarith
    _ ≤ (7/8)^2*Real.pi^3*((N*r^2+(Q:ℝ)^2*r)*E) :=
      mul_le_mul_of_nonneg_right hybrid_const (by positivity)
    _ = _ := by
      have hr' : (N*r^2+(Q:ℝ)^2*r) = r^2*((N:ℝ)+(Q:ℝ)^2*V) := by
        linear_combination -(Q:ℝ)^2*r*h
      rw [hr']
      ring

end B22Sieve
end
end UnitSamplingBudget

/- Source unit SamplingHybrid.lean -/
section UnitSamplingHybrid
/- Both large sieve estimates, with the original hybrid constant.
   For (40) the additive constant on the Q² term will be 3. -/
noncomputable section
namespace B22V2
open Finset MeasureTheory B22Sieve
open scoped Classical

def poly (a : ℕ → ℂ) (M N : ℕ) (u : ℝ) :=
  ∑ j ∈ Ioc M (M+N), a j * E ((j:ℝ)*u)

theorem additive_sieve (a : ℕ → ℂ) (M N Q : ℕ) :
    (∑ q ∈ Icc 1 Q, ∑ c ∈ reduced q, ‖poly a M N ((c:ℝ)/q)‖^2) ≤
      ((N:ℝ)+3*(Q:ℝ)^2)*∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  have hs : Span (Ioc M (M+N)) N := by
    intro i hi j hj
    have he : i ≤ N+j := by
      obtain ⟨-,ha⟩ := mem_Ioc.mp hi
      obtain ⟨hb,-⟩ := mem_Ioc.mp hj
      omega
    rw [sub_le_iff_le_add]
    exact_mod_cast he
  exact additive hs Q a

theorem hybrid_sieve (a : ℕ → ℂ) (N Q : ℕ) {V : ℝ} (hV : 0 < V) :
    (∑ q ∈ Icc 1 Q, ∑ χ ∈ primList q, ∫ t in -V..V, ‖charPoly a N χ t‖ ^ 2) ≤
      Real.pi ^ 3 * ((N:ℝ) + (Q:ℝ)^2 * V) * ∑ j ∈ Icc 1 N, ‖a j‖ ^ 2 := by
  let r := 1/V
  have hr : 0 < r := by unfold r; positivity
  have hh : V*r=1 := by unfold r; field_simp
  refine hybrid_budget hr hh (sum_nonneg (fun _ _ => sq_nonneg _)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (B22Sieve.pool N Q hr a) (by positivity : 0 ≤ 2*Real.pi))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro q _
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun χ _ => sampled hV hr hh N (modulate a q χ)

theorem mean_sieve (a : ℕ → ℂ) (N : ℕ) {V : ℝ} (hV : 0 < V) :
    (∫ t in -V..V, ‖∑ j ∈ Icc 1 N, a j * imaginaryPower j t‖ ^ 2) ≤
      Real.pi ^ 3 * ((N:ℝ) + V) * ∑ j ∈ Icc 1 N, ‖a j‖ ^ 2 := by
  have hp : (1 : DirichletCharacter ℂ 1) ∈ primList 1 :=
    mem_filter.mpr ⟨mem_univ _,DirichletCharacter.isPrimitive_one_level_one⟩
  have h := hybrid_sieve a N 1 hV
  rw [Icc_self,sum_singleton,Nat.cast_one,one_pow,one_mul] at h
  have he (j : ℕ) : (1 : DirichletCharacter ℂ 1) (j : ZMod 1) = 1 := by
    rw [Subsingleton.elim (j:ZMod 1) 1,map_one]
  have h' := (single_le_sum (f := fun χ => ∫ t in -V..V, ‖charPoly a N χ t‖ ^ 2)
    (fun χ _ => intervalIntegral.integral_nonneg (by linarith : -V ≤ V)
      (fun _ _ => sq_nonneg _)) hp).trans h
  simpa only [charPoly,he,mul_one] using h'

end B22V2
end
end UnitSamplingHybrid

/- Source unit SieveBlocks.lean -/
section UnitSieveBlocks
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

def logRange (N : ℕ) := range (Nat.log 2 N + 1)
def binEnd (i : ℕ) : ℕ := 2^(i+1)
def localCoeffs (a : ℕ → ℂ) (N i j : ℕ) :=
  if j ≤ N ∧ Nat.log 2 j = i then a j else 0

lemma logRange_size (N : ℕ) : ((logRange N).card:ℝ) ≤ 2*logs N := by
  rcases eq_or_ne N 0 with h|h
  · simp [h,logRange,logs]
  have hl := Real.log_le_log (show 0 < (2:ℝ)^Nat.log 2 N by positivity)
    (show (2:ℝ)^Nat.log 2 N ≤ N by exact_mod_cast Nat.pow_log_le_self 2 h)
  rw [Real.log_pow] at hl
  have h₀ : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num
  unfold logRange logs
  rw [card_range,Nat.cast_add,Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]

lemma logs_power (N k : ℕ) : logs (N^k) ≤ (k+1:ℝ)*logs N := by
  unfold logs
  rw [Nat.cast_pow,Real.log_pow]
  linarith [Nat.cast_nonneg (α := ℝ) k,Real.log_natCast_nonneg N]

lemma bin_lower {j : ℕ} (hj : 1 ≤ j) : binEnd (Nat.log 2 j) ≤ 2*j := by
  rw [binEnd,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

lemma bin_upper (j : ℕ) : j < binEnd (Nat.log 2 j) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) j

lemma log_fiber_sum {M : Type*} [AddCommMonoid M] (N i : ℕ) (a : ℕ → ℂ)
    (F : ℕ → ℂ → M) (hF : ∀ j, F j 0 = 0) :
    (∑ j ∈ Icc 1 (binEnd i), F j (localCoeffs a N i j)) =
      ∑ j ∈ Icc 1 N with Nat.log 2 j = i, F j (a j) := by
  symm
  apply sum_subset_zero_on_sdiff
  · intro j hj
    obtain ⟨hj,hi⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,hi ▸ (bin_upper j).le⟩
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    have hn : ¬ (j ≤ N ∧ Nat.log 2 j = i) :=
      fun h => hj' (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hj).1,h.1⟩,h.2⟩)
    rw [localCoeffs,ite_eq_right hn,hF]
  · intro j hj
    obtain ⟨hj,hi⟩ := mem_filter.mp hj
    rw [localCoeffs,ite_eq_left ⟨(mem_Icc.mp hj).2,hi⟩]

lemma bin_log_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ i ∈ logRange N, ∑ j ∈ Icc 1 N with Nat.log 2 j = i, f j) = ∑ j ∈ Icc 1 N, f j :=
  sum_fiberwise_of_maps_to (fun _ h => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp h).2))) _

lemma charPoly_bins {q : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (∑ i ∈ logRange N, charPoly (localCoeffs a N i) (binEnd i) χ t) = charPoly a N χ t := by
  unfold charPoly
  rw [← bin_log_sum N]
  exact sum_congr rfl (fun i _ => log_fiber_sum N i a
    (fun j z => z * χ (j:ZMod q) * imaginaryPower j t) (by simp))

lemma norm_sum_card {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i‖)

lemma continuous_iPower {j : ℕ} (hj : 1 ≤ j) : Continuous (imaginaryPower j) := by
  exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by
    rw [Complex.natCast_re]; exact_mod_cast (show 0 < j by omega)))

lemma continuous_charPoly {q : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous (charPoly a N χ) := by
  unfold charPoly
  exact continuous_finsetSum _ (fun j hj => continuous_const.mul
    (continuous_iPower (mem_Icc.mp hj).1))

lemma charPoly_interval {q : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (V : ℝ) :
    IntervalIntegrable (fun t => ‖charPoly a N χ t‖^2) volume (-V) V :=
  ((continuous_charPoly _ _ _).norm.pow 2).intervalIntegrable _ _

lemma bin_integral {q : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q)
    {V : ℝ} (hV : 0 ≤ V) :
    (∫ t in -V..V, ‖charPoly a N χ t‖^2) ≤
      ((logRange N).card:ℝ) * ∑ i ∈ logRange N,
        ∫ t in -V..V, ‖charPoly (localCoeffs a N i) (binEnd i) χ t‖^2 := by
  let f := fun i t => ‖charPoly (localCoeffs a N i) (binEnd i) χ t‖^2
  have hf (i : ℕ) : IntervalIntegrable (f i) volume (-V) V := charPoly_interval _ _ _ _
  rw [← intervalIntegral.integral_finsetSum (f := f) (fun i _ => hf i),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (neg_le_self hV) (charPoly_interval _ _ _ _)
  · simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum (logRange N) (fun i _ => hf i)).const_mul ((logRange N).card:ℝ)
  · intro t _
    dsimp only [f]
    rw [← charPoly_bins a N]
    exact norm_sum_card _ _

end B22V2
end
end UnitSieveBlocks

/- Source unit WeightedSieve.lean -/
section UnitWeightedSieve
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

def charEnergy (a : ℕ → ℂ) (N Q : ℕ) (V : ℝ) :=
   ∑ q ∈ Icc 1 Q, ∑ χ ∈ primList q, ∫ t in -V..V, ‖charPoly a N χ t‖^2

def coeffEnergy (a : ℕ → ℂ) (N : ℕ) (W : ℝ) :=
   ∑ j ∈ Icc 1 N, ((j:ℝ)+W) * ‖a j‖^2

lemma bin_cost (a : ℕ → ℂ) (N : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (∑ i ∈ logRange N, ((binEnd i:ℝ)+W) *
      ∑ j ∈ Icc 1 (binEnd i), ‖localCoeffs a N i j‖^2) ≤
      2 * coeffEnergy a N W := by
  have he (i : ℕ) := log_fiber_sum N i a (fun _ z => ‖z‖^2) (by simp)
  simp_rw [he]
  unfold coeffEnergy
  rw [← bin_log_sum N,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj,hi⟩ := mem_filter.mp hj
  rw [← mul_assoc,← hi]
  have h : (binEnd (Nat.log 2 j):ℝ) ≤ 2*j := by
    exact_mod_cast bin_lower (mem_Icc.mp hj).1
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

lemma bin_energy (a : ℕ → ℂ) (N Q : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    charEnergy a N Q V ≤ ((logRange N).card:ℝ) *
      ∑ i ∈ logRange N, charEnergy (localCoeffs a N i) (binEnd i) Q V := by
  unfold charEnergy
  rw [sum_comm (s := logRange N),mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm (s := logRange N),mul_sum]
  exact sum_le_sum fun χ _ => bin_integral a N χ hV

/-- Weighted hybrid large sieve for coefficients on an arbitrary subset
of [1,N]. The cost is one logarithm in the full upper bound. -/
theorem weighted_hybrid (a : ℕ → ℂ) (N Q : ℕ) {V : ℝ} (hV : 0 < V) :
    charEnergy a N Q V ≤
      4*Real.pi^3 * logs N * coeffEnergy a N ((Q:ℝ)^2*V) := by
  have hs (i : ℕ) : charEnergy (localCoeffs a N i) (binEnd i) Q V ≤
      Real.pi^3 * (((binEnd i:ℝ)+(Q:ℝ)^2*V) *
       ∑ j ∈ Icc 1 (binEnd i), ‖localCoeffs a N i j‖^2) := by
    rw [← mul_assoc]
    exact hybrid_sieve _ _ _ hV
  have h := sum_le_sum (s := logRange N) (fun i _ => hs i)
  rw [← mul_sum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (bin_cost a N (by positivity)) (by positivity))
  have hc : 0 ≤ coeffEnergy a N ((Q:ℝ)^2*V) :=
    sum_nonneg fun _ _ => by positivity
  refine (bin_energy a N Q hV.le).trans
    ((mul_le_mul_of_nonneg_left h' (by positivity)).trans ?_)
  exact (mul_le_mul_of_nonneg_right (logRange_size _) (by positivity)).trans (by ring_nf; exact le_rfl)

theorem weighted_hybrid_neg (a : ℕ → ℂ) (N Q : ℕ) {V : ℝ} (hV : 0 < V) :
    (∑ q ∈ Icc 1 Q, ∑ χ ∈ primList q, ∫ t in -V..V, ‖charPoly a N χ (-t)‖^2) ≤
      4*Real.pi^3 * logs N * coeffEnergy a N ((Q:ℝ)^2*V) := by
  apply le_trans _ (weighted_hybrid a N Q hV)
  apply le_of_eq
  refine sum_congr rfl fun q _ => sum_congr rfl fun χ _ => ?_
  simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -V) (b := V)
    (fun t => ‖charPoly a N χ t‖^2)

def plainPoly (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :=
  ∑ j ∈ Icc 1 N, a j * imaginaryPower j (-t)

theorem weighted_mean (a : ℕ → ℂ) (N : ℕ) {V : ℝ} (hV : 0 < V) :
    (∫ t in -V..V, ‖plainPoly a N t‖^2) ≤ 4*Real.pi^3 * logs N * coeffEnergy a N V := by
  have hp : (1 : DirichletCharacter ℂ 1) ∈ primList 1 :=
    mem_filter.mpr ⟨mem_univ _,DirichletCharacter.isPrimitive_one_level_one⟩
  have h := weighted_hybrid_neg a N 1 hV
  rw [Icc_self,sum_singleton,Nat.cast_one,one_pow,one_mul] at h
  have he (j : ℕ) : (1 : DirichletCharacter ℂ 1) (j : ZMod 1) = 1 := by
    rw [Subsingleton.elim (j:ZMod 1) 1,map_one]
  have h' := (single_le_sum (f := fun χ => ∫ t in -V..V, ‖charPoly a N χ (-t)‖^2)
    (fun χ _ => intervalIntegral.integral_nonneg (by linarith : -V ≤ V)
      (fun _ _ => sq_nonneg _)) hp).trans h
  simpa only [plainPoly,charPoly,he,mul_one] using h'

end B22V2
end
end UnitWeightedSieve

/- Source unit WeightedNorm.lean -/
section UnitWeightedNorm
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

/-- Majorant for a Dirichlet polynomial at Mellin real part one.
U may be smaller than one after extraction of a divisor. -/
structure SupportedDir (a : ℕ → ℂ) (N k : ℕ) (C U : ℝ) : Prop where
  C0 : 0 ≤ C
  U0 : 0 < U
  mag : ∀ j ∈ Icc 1 N, ‖a j‖ ≤ C*tau k j/j
  low : ∀ j ∈ Icc 1 N, a j ≠ 0 → U ≤ j

namespace SupportedDir

variable {a : ℕ → ℂ} {N k : ℕ} {C U : ℝ}

theorem mass (h : SupportedDir a N k C U) :
    (∑ j ∈ Icc 1 N, ‖a j‖) ≤ C * logs N ^ k := by
  refine (sum_le_sum h.mag).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harm k N) h.C0)
  simp_rw [mul_sum,← mul_div_assoc]
  exact le_rfl

theorem energy (h : SupportedDir a N k C U) {W : ℝ} (hw : 0 ≤ W) :
    coeffEnergy a N W ≤ (1+W/U) * C^2 * logs N ^ (k*k) := by
  have hu := h.U0
  have hc := h.C0
  have hh : 0 ≤ (1+W/U)*C^2 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harm (k*k) N) hh)
  rw [mul_sum,coeffEnergy]
  refine sum_le_sum fun j hj => ?_
  have hp : (0:ℝ)<j := by exact_mod_cast (mem_Icc.mp hj).1
  by_cases h0 : a j = 0
  · rw [h0,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg hh (div_nonneg (tau_nonneg _ _) hp.le)
  have hjw : (j:ℝ)+W ≤ (1+W/U)*j := by
    rw [add_mul,one_mul]
    exact add_le_add_right (by
      simpa using mul_le_mul_of_nonneg_left (h.low j hj h0)
        (div_nonneg hw hu.le) |>.trans' (le_of_eq (div_mul_cancel₀ _ hu.ne').symm)) _
  refine (mul_le_mul hjw (pow_le_pow_left₀ (norm_nonneg _) (h.mag j hj) 2)
    (sq_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (tau_pointwise k k j) hp.le) hh)
  apply le_of_eq
  field_simp

theorem hybrid (h : SupportedDir a N k C U) {V : ℝ} (hv : 0 < V) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, ∑ χ ∈ primList q, ∫ t in -V..V, ‖charPoly a N χ (-t)‖^2) ≤
      4*Real.pi^3 * (1+(Q:ℝ)^2*V/U) * C^2 * logs N ^ (k*k+1) := by
  have hl := logs_pos N
  refine (weighted_hybrid_neg a N Q hv).trans
    ((mul_le_mul_of_nonneg_left (h.energy (by positivity)) (by positivity)).trans ?_)
  exact le_of_eq (by rw [pow_succ]; ring)

theorem plain (h : SupportedDir a N k C U) {V : ℝ} (hv : 0 < V) :
    (∫ t in -V..V, ‖plainPoly a N t‖^2) ≤
      4*Real.pi^3 * (1+V/U) * C^2 * logs N ^ (k*k+1) := by
  have hl := logs_pos N
  refine (weighted_mean a N hv).trans
    ((mul_le_mul_of_nonneg_left (h.energy hv.le) (by positivity)).trans ?_)
  exact le_of_eq (by rw [pow_succ]; ring)

end SupportedDir
end B22V2
end
end UnitWeightedNorm

/- Source unit DirichletProduct.lean -/
section UnitDirichletProduct
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

def factPairs (M N j : ℕ) :=
  j.divisors.filter (fun d => d ≤ M ∧ j/d ≤ N)

lemma pairs_mem {M N j d : ℕ} (hj : 1 ≤ j) (hd : d ∈ factPairs M N j) :
    d ∈ Icc 1 M ∧ j/d ∈ Icc 1 N ∧ d*(j/d) = j := by
  obtain ⟨hd,hm,hn⟩ := mem_filter.mp hd
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hp := Nat.pos_of_mem_divisors hd
  exact ⟨mem_Icc.mpr ⟨hp,hm⟩,mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd hj (Nat.dvd_of_mem_divisors hd)) hp,hn⟩,he⟩

lemma pairs_sum {α : Type*} [AddCommMonoid α] (M N : ℕ) (F : ℕ → ℕ → α) :
    (∑ j ∈ Icc 1 (M*N), ∑ d ∈ factPairs M N j, F d (j/d)) =
      ∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 N, F d e := by
  rw [sum_sigma',← sum_product']
  apply sum_bij (fun x _ => (x.2,x.1/x.2))
  · intro x hx
    obtain ⟨hj,hd⟩ := mem_sigma.mp hx
    obtain ⟨ha,hb,_⟩ := pairs_mem (mem_Icc.mp hj).1 hd
    exact mem_product.mpr ⟨ha,hb⟩
  · rintro ⟨j,d⟩ hj ⟨k,e⟩ hk he
    obtain ⟨hj,hd⟩ := mem_sigma.mp hj
    obtain ⟨hk,he'⟩ := mem_sigma.mp hk
    have hj' := (pairs_mem (mem_Icc.mp hj).1 hd).2.2
    have hk' := (pairs_mem (mem_Icc.mp hk).1 he').2.2
    dsimp only at *
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    have : j = k := hj'.symm.trans (by rw [h,hk'])
    rw [this]
  · rintro ⟨d,e⟩ h
    obtain ⟨hd,he⟩ := mem_product.mp h
    obtain ⟨hd,hM⟩ := mem_Icc.mp hd
    obtain ⟨he,hN⟩ := mem_Icc.mp he
    have hj : 0 < d*e := Nat.mul_pos hd he
    have h := Nat.mul_div_cancel_left e hd
    refine ⟨⟨d*e,d⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hj,Nat.mul_le_mul hM hN⟩,?_⟩,?_⟩
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hj.ne'⟩,hM,by simpa only [h]⟩
    · exact Prod.ext rfl h
  · exact fun _ _ => rfl

lemma iPower_mul (i j : ℕ) (t : ℝ) :
    imaginaryPower (i*j) t = imaginaryPower i t * imaginaryPower j t := by
  simpa only [imaginaryPower,Nat.cast_mul,Complex.ofReal_natCast] using
    (Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Complex.I*(t:ℂ)))

def dirProd (a b : ℕ → ℂ) (M N j : ℕ) :=
  ∑ d ∈ factPairs M N j, a d * b (j/d)

lemma charPoly_product {q : ℕ} (a b : ℕ → ℂ) (M N : ℕ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    charPoly (dirProd a b M N) (M*N) χ t = charPoly a M χ t * charPoly b N χ t := by
  unfold charPoly
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← pairs_sum M N (fun d e => a d * χ d * imaginaryPower d t *
    (b e * χ e * imaginaryPower e t))]
  refine sum_congr rfl fun j hj => ?_
  rw [dirProd,sum_mul,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have he := (pairs_mem (mem_Icc.mp hj).1 hd).2.2
  have hc : χ d * χ (j/d:ℕ) = χ j := by rw [← map_mul,← Nat.cast_mul,he]
  have hi : imaginaryPower d t * imaginaryPower (j/d) t = imaginaryPower j t := by
      rw [← iPower_mul,he]
  rw [← hc,← hi]
  ring

end B22V2
end
end UnitDirichletProduct

/- Source unit DirichletMoment.lean -/
section UnitDirichletMoment
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

namespace SupportedDir
variable {a b : ℕ → ℂ} {M N i k : ℕ} {A C U W : ℝ}

theorem mul (h : SupportedDir a M i A U) (h' : SupportedDir b N k C W) :
    SupportedDir (dirProd a b M N) (M*N) (i+k) (A*C) (U*W) := by
  refine ⟨mul_nonneg h.C0 h'.C0,mul_pos h.U0 h'.U0,?_,?_⟩
  · intro j hj
    have hjp : (0:ℝ)<j := by exact_mod_cast (mem_Icc.mp hj).1
    rw [tau_add,mul_sum,sum_div]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show factPairs M N j ⊆ j.divisors from filter_subset _ _) ?_)
    · refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,he,hm⟩ := pairs_mem (mem_Icc.mp hj).1 hd
      rw [norm_mul]
      refine (mul_le_mul (h.mag _ hd) (h'.mag _ he) (norm_nonneg _)
        ((norm_nonneg _).trans (h.mag _ hd))).trans ?_
      rw [div_mul_div_comm,← Nat.cast_mul,hm]
      exact le_of_eq (by ring)
    · intro d _ _
      exact div_nonneg (mul_nonneg (mul_nonneg h.C0 h'.C0)
        (mul_nonneg (tau_nonneg _ _) (tau_nonneg _ _))) hjp.le
  · intro j hj hh
    obtain ⟨d,hd,he⟩ := exists_ne_zero_of_sum_ne_zero hh
    obtain ⟨hd,hd',hm⟩ := pairs_mem (mem_Icc.mp hj).1 hd
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp he
    have hl := mul_le_mul (h.low _ hd h1) (h'.low _ hd' h2) h'.U0.le (Nat.cast_nonneg _)
    rwa [← Nat.cast_mul,hm] at hl

theorem power (h : SupportedDir a N k C U) (l : ℕ) :
    ∃ c : ℕ → ℂ, SupportedDir c (N^l) (k*l) (C^l) (U^l) ∧
      ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ),
        charPoly c (N^l) χ t = charPoly a N χ t ^ l := by
  induction l with
  | zero =>
    refine ⟨fun _ => 1,?_,?_⟩
    · rw [pow_zero,Nat.mul_zero,pow_zero,pow_zero]
      refine ⟨zero_le_one,zero_lt_one,?_,?_⟩
      · intro j hj
        simp only [Icc_self,mem_singleton] at hj
        simp [hj,tau_zero]
      · intro j hj _
        exact_mod_cast (mem_Icc.mp hj).1
    · intro q χ t
      simp [charPoly,imaginaryPower]
  | succ l ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨dirProd c a (N^l) N,?_,?_⟩
    · rw [pow_succ,Nat.mul_succ,pow_succ,pow_succ]
      exact hc.mul h
    · intro q χ t
      rw [pow_succ,charPoly_product,he,pow_succ]

theorem moment (h : SupportedDir a N k C U) (l Q : ℕ) {V : ℝ} (hV : 0 < V) :
    (∑ q ∈ Icc 1 Q, ∑ χ ∈ primList q, ∫ t in -V..V, ‖charPoly a N χ (-t)‖^(2*l)) ≤
      4*Real.pi^3 * (1+(Q:ℝ)^2*V/U^l) * C^(2*l) * logs (N^l)^((k*l)*(k*l)+1) := by
  obtain ⟨c,hc,he⟩ := h.power l
  have h' := hc.hybrid hV Q
  rw [Nat.mul_comm 2 l]
  simp_rw [he,norm_pow,← pow_mul] at h'
  exact h'

end SupportedDir
end B22V2
end
end UnitDirichletMoment

/- Source unit DirichletVariation.lean -/
section UnitDirichletVariation
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

lemma iPower_exp {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    imaginaryPower j t = Complex.exp (Complex.I * ((t * Real.log j:ℝ):ℂ)) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [imaginaryPower,Complex.cpow_def_of_ne_zero (by exact_mod_cast (show j ≠ 0 by omega)),
    ← Complex.ofReal_natCast,← Complex.ofReal_log hp.le,Complex.ofReal_mul]
  congr 1
  ring

lemma iPower_norm {j : ℕ} (hj : 1 ≤ j) (t : ℝ) : ‖imaginaryPower j t‖ = 1 := by
  rw [iPower_exp hj,Complex.norm_exp_I_mul_ofReal]

lemma iPower_change {j : ℕ} (hj : 1 ≤ j) (s t : ℝ) :
    ‖imaginaryPower j (-s) - imaginaryPower j (-t)‖ ≤ Real.log j * |s-t| := by
  have he : imaginaryPower j (-s) - imaginaryPower j (-t) =
      imaginaryPower j (-t) * (imaginaryPower j (t-s) - 1) := by
    rw [mul_sub,mul_one, iPower_exp hj, iPower_exp hj, iPower_exp hj,← Complex.exp_add]
    push_cast
    ring_nf
  rw [he,norm_mul,iPower_norm hj,one_mul,iPower_exp hj]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_sub_comm,mul_comm]

lemma continuous_charPoly_neg {q : ℕ} (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous (fun t => charPoly a N χ (-t)) :=
  (continuous_charPoly _ _ _).comp continuous_neg

lemma continuous_plain (a : ℕ → ℂ) (N : ℕ) : Continuous (plainPoly a N) := by
  unfold plainPoly
  exact continuous_finsetSum _ (fun j hj => continuous_const.mul
    ((continuous_iPower (mem_Icc.mp hj).1).comp continuous_neg))

namespace SupportedDir

variable {a : ℕ → ℂ} {N k q : ℕ} {C U : ℝ}

theorem pointwise (h : SupportedDir a N k C U) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖charPoly a N χ t‖ ≤ C * logs N ^ k := by
  refine (norm_sum_le _ _).trans (le_trans ?_ h.mass)
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul,iPower_norm (mem_Icc.mp hj).1,mul_one,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

theorem variation (h : SupportedDir a N k C U) (χ : DirichletCharacter ℂ q) (s t : ℝ) :
    ‖charPoly a N χ (-s) - charPoly a N χ (-t)‖ ≤ C * logs N ^ (k+1) * |s-t| := by
  rw [charPoly,charPoly,← sum_sub_distrib,pow_succ,← mul_assoc,mul_assoc (C*logs N ^ k)]
  have hl := logs_pos N
  refine (norm_sum_le _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right h.mass (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj,hN⟩ := mem_Icc.mp hj
  rw [← mul_sub,norm_mul,norm_mul]
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  have hh : Real.log j ≤ logs N :=
    (Real.log_le_log hp (show (j:ℝ) ≤ N by exact_mod_cast hN)).trans (by unfold logs; linarith)
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _))
    ((iPower_change hj _ _).trans (mul_le_mul_of_nonneg_right hh (abs_nonneg _)))
    (norm_nonneg _) (norm_nonneg _)

end SupportedDir
end B22V2
end
end UnitDirichletVariation

/- Source unit LargePoints.lean -/
section UnitLargePoints
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

/-- A point just at an endpoint is included. The integral uses V+1. -/
lemma high_point_area {F : ℝ → ℂ} {H D δ V t : ℝ} (m : ℕ)
    (hc : Continuous F) (hl : ∀ s, ‖F t - F s‖ ≤ D * |t-s|)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (he : D*δ ≤ H/2) (ht : t ∈ Set.Icc (-V) V) (hp : H < ‖F t‖) :
    δ * (H/2)^m ≤ ∫ s in -(V+1)..V+1, ‖F s‖^m := by
  have hi : Continuous (fun s => ‖F s‖^m) := hc.norm.pow _
  have h₁ : t ≤ t+δ := by linarith
  have h₂ : -(V+1) ≤ t := by linarith [ht.1]
  have h₃ : t+δ ≤ V+1 := by linarith [ht.2]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval h₂ h₁ h₃
    (ae_of_all _ (fun s => pow_nonneg (norm_nonneg _) m)) (hi.intervalIntegrable _ _))
  have ha : δ*(H/2)^m = ∫ _s in t..t+δ, (H/2)^m := by
    rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul]
  rw [ha]
  refine intervalIntegral.integral_mono_on h₁ intervalIntegrable_const
    (hi.intervalIntegrable _ _) ?_
  intro s hs
  have hh : |t-s| ≤ δ := by rw [abs_of_nonpos (sub_nonpos.mpr hs.1)]; linarith [hs.2]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h := (hl s).trans ((mul_le_mul_of_nonneg_left hh hD).trans he)
  linarith [norm_sub_norm_le (F t) (F s)]

def largeList (a : ℕ → ℂ) (N r : ℕ) (V H : ℝ) :=
  (primList r).filter (fun χ => ∃ t ∈ Set.Icc (-V) V, H < ‖charPoly a N χ (-t)‖)

def window (N K : ℕ) := 1 / (2 * logs N ^ (K+3))

lemma window_info (N K : ℕ) :
    0 < window N K ∧ window N K ≤ 1 := by
  have hp := logs_pos N
  unfold window
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  linarith [one_le_pow₀ (logs_ge N) (n := K+3)]

lemma large_sum_le {a : ℕ → ℂ} {N r : ℕ} {C U V : ℝ} (h : SupportedDir a N 2 C U)
    (K m : ℕ) (hv : 0 < V) :
    ((largeList a N r V (C/logs N^K)).card:ℝ) *
      (window N K * ((C/logs N^K)/2)^m) ≤
    ∑ χ ∈ primList r, ∫ t in -(V+1)..V+1, ‖charPoly a N χ (-t)‖^m := by
  have hl := logs_pos N
  have hc := h.C0
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show largeList a N r V (C/logs N^K) ⊆ primList r from filter_subset _ _) (fun _ _ _ =>
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)))
  refine sum_le_sum fun χ hχ => ?_
  obtain ⟨t,ht,hp⟩ := (mem_filter.mp hχ).2
  have hd := window_info N K
  refine high_point_area m (continuous_charPoly_neg a N χ) (h.variation χ t)
    (by positivity) (by positivity) hd.1.le hd.2 ?_ ht hp
  rw [window,pow_add _ K 3]
  exact le_of_eq (by norm_num; field_simp)

lemma large_list_bound {a : ℕ → ℂ} {N r : ℕ} {C U V : ℝ} (h : SupportedDir a N 2 C U)
    (K l : ℕ) (hr : 1 ≤ r) (hv : 0 < V) :
    ((largeList a N r V (C/logs N^K)).card:ℝ) *
      (window N K * ((C/logs N^K)/2)^(2*l)) ≤
      4*Real.pi^3 * (1+(r:ℝ)^2*(V+1)/U^l) * C^(2*l) * logs (N^l)^((2*l)*(2*l)+1) := by
  have hh := h.moment l r (show 0 < V+1 by positivity)
  refine (large_sum_le h K (2*l) hv).trans (le_trans ?_ hh)
  exact single_le_sum (f := fun q => ∑ χ ∈ primList q,
    ∫ t in -(V+1)..V+1, ‖charPoly a N χ (-t)‖^(2*l))
    (fun _ _ => sum_nonneg fun _ _ => intervalIntegral.integral_nonneg
      (by linarith) (fun _ _ => by positivity)) (mem_Icc.mpr ⟨hr,le_rfl⟩)

end B22V2
end
end UnitLargePoints

/- Source unit TotientHarmonic.lean -/
section UnitTotientHarmonic
noncomputable section
namespace B22V2
open Finset
open scoped Classical

lemma divCount_pos {d : ℕ} (hd : 0 < d) : 0 < divCount d := by
  unfold divCount
  exact_mod_cast Finset.card_pos.mpr ⟨d,Nat.mem_divisors.mpr ⟨dvd_refl _,hd.ne'⟩⟩

lemma divCount_ge {d : ℕ} (hd : 0 < d) : 1 ≤ divCount d := by
  unfold divCount
  exact_mod_cast (show 1 ≤ d.divisors.card from
    Finset.card_pos.mpr ⟨d,Nat.mem_divisors.mpr ⟨dvd_refl _,hd.ne'⟩⟩)

lemma tot_pos {d : ℕ} (hd : 0 < d) : 0 < (d.totient:ℝ) := by
  exact_mod_cast Nat.totient_pos.mpr hd

lemma totient_divCount {d : ℕ} (hd : 0 < d) :
    (d:ℝ) ≤ divCount d * d.totient := by
  have h : ∑ j ∈ d.divisors, j.totient ≤ ∑ _j ∈ d.divisors, d.totient := by
    refine sum_le_sum fun j hj => Nat.le_of_dvd (Nat.totient_pos.mpr hd)
      (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hj))
  rw [Nat.sum_totient,sum_const,smul_eq_mul] at h
  unfold divCount
  exact_mod_cast h

/-- Elementary uniform loss. Summing over divisors costs at most L².
No Mertens estimate on primes is needed. -/
theorem totient_harmonic {q N : ℕ} (hq : 0 < q) (hN : q ≤ N) :
    (q:ℝ) / q.totient ≤ logs N ^ 2 := by
  have ht := tot_pos hq
  have he : (q:ℝ) = ∑ d ∈ q.divisors, ((q/d:ℕ).totient:ℝ) := by
    have h : (∑ d ∈ q.divisors, (q/d).totient) = q := by
      rw [← Nat.sum_divisorsAntidiagonal (fun _ d => d.totient),
        Nat.sum_divisorsAntidiagonal' (fun _ d => d.totient),Nat.sum_totient]
    exact_mod_cast h.symm
  refine le_trans (b := ∑ d ∈ q.divisors, divCount d/d) ?_
    (le_trans (sum_le_sum_of_subset_of_nonneg (t := Icc 1 N) ?_
      (fun d _ _ => div_nonneg (divCount_nonneg _) (Nat.cast_nonneg _))) (divCount_harm N))
  · conv => lhs; lhs; rw [he]
    rw [sum_div]
    refine sum_le_sum fun d hd => ?_
    have hp := Nat.pos_of_mem_divisors hd
    have hpd : (0:ℝ)<d := by exact_mod_cast hp
    have hs : ((q/d:ℕ).totient:ℝ) * d.totient ≤ q.totient := by
      have hm := Nat.totient_super_multiplicative (q/d) d
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)] at hm
      exact_mod_cast hm
    rw [div_le_div_iff₀ ht hpd]
    refine (mul_le_mul_of_nonneg_left (totient_divCount hp) (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs (divCount_nonneg _)
  · intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)).trans hN⟩

lemma totient_lift {r h N : ℕ} (hr : 0 < r) (hh : 0 < h) (hN : r*h ≤ N) :
    (r:ℝ)/(r*h).totient ≤ logs N^2 / h := by
  have he := totient_harmonic (Nat.mul_pos hr hh) hN
  rw [Nat.cast_mul,mul_div_right_comm] at he
  exact (le_div_iff₀ (by exact_mod_cast hh : (0:ℝ)<h)).mpr he

end B22V2
end
end UnitTotientHarmonic

/- Source unit FactorCut.lean -/
section UnitFactorCut
noncomputable section
namespace B22V2
open Finset B22Finite B22Mob
open scoped Classical

/-- The same coefficients are used at every primitive modulus and on the
entire frequency interval. The parameter v is k/l for the first factor
and 1 for the second. -/
def extracted (a : ℕ → ℂ) (N l v j : ℕ) : ℂ :=
  if l*j ≤ N ∧ j.Coprime v then (l:ℂ)*a (l*j) else 0

lemma SupportedDir.extract {a : ℕ → ℂ} {N l : ℕ} {C U : ℝ}
    (h : SupportedDir a N 2 C U) (hl : 0 < l) (v : ℕ) :
    SupportedDir (extracted a N l v) N 2 (C*divCount l) (U/l) := by
  have hp : (0:ℝ)<l := by exact_mod_cast hl
  have hc := h.C0
  refine ⟨mul_nonneg h.C0 (divCount_nonneg _),div_pos h.U0 hp,?_,?_⟩
  · intro j hj
    obtain ⟨hj,_⟩ := mem_Icc.mp hj
    rw [tau_two,extracted]
    split
    · next hd =>
      have he := h.mag _ (mem_Icc.mpr ⟨Nat.mul_pos hl hj,hd.1⟩)
      rw [tau_two,Nat.cast_mul] at he
      rw [norm_mul,Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left he hp.le).trans ?_
      rw [mul_div_assoc',mul_div_mul_left _ _ hp.ne']
      rw [mul_assoc C]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (divCount_mul _ _) hc) (Nat.cast_nonneg _)
    · rw [norm_zero]
      exact div_nonneg (mul_nonneg (mul_nonneg hc (divCount_nonneg _)) (divCount_nonneg _))
        (Nat.cast_nonneg _)
  · intro j hj h0
    rw [extracted] at h0
    split at h0
    · next he =>
      have ht := h.low _ (mem_Icc.mpr ⟨Nat.mul_pos hl (mem_Icc.mp hj).1,he.1⟩)
        (mul_ne_zero_iff.mp h0).2
      rw [div_le_iff₀ hp,mul_comm,← Nat.cast_mul]
      exact ht
    · contradiction

def portion {r : ℕ} (a : ℕ → ℂ) (l v : ℕ) (ξ : X r) (t : ℝ) (i : ℕ) : ℂ :=
  if l ∣ i ∧ (i/l).Coprime v then
    l * a i * ξ (↑(i/l):ZMod r) * imaginaryPower (i/l) t else 0

lemma portion_sum {r l : ℕ} (a : ℕ → ℂ) (N v : ℕ) (hl : 0 < l) (ξ : X r) (t : ℝ) :
    (∑ i ∈ Icc 1 N, portion a l v ξ t i) = charPoly (extracted a N l v) N ξ t := by
  let F i := if (i/l).Coprime v then l * a i * ξ (↑(i/l):ZMod r) * imaginaryPower (i/l) t else 0
  have he (i : ℕ) : portion a l v ξ t i = if l ∣ i then F i else 0 := by
    simp only [portion,F,ite_and]
  simp_rw [he]
  rw [multiples N l hl F,charPoly]
  refine sum_subset_zero_on_sdiff (Icc_subset_Icc_right (Nat.div_le_self _ _)) ?_ ?_
  · intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    have h : ¬ l*j ≤ N := fun h => hn (mem_Icc.mpr
      ⟨(mem_Icc.mp hj).1,(Nat.le_div_iff_mul_le hl).mpr (by rwa [mul_comm])⟩)
    simp [extracted,h]
  · intro j hj
    have h := (Nat.le_div_iff_mul_le hl).mp (mem_Icc.mp hj).2
    rw [mul_comm] at h
    dsimp only [F]
    rw [Nat.mul_div_cancel_left _ hl,extracted]
    by_cases ht : j.Coprime v <;> simp [h,ht]

end B22V2
end
end UnitFactorCut

/- Source unit FactorSplit.lean -/
section UnitFactorSplit
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

lemma portion_product {r k l : ℕ} (a b : ℕ → ℂ) (ξ : X r) (t : ℝ)
    (i j : ℕ) (hl : l ∈ k.divisors) :
    portion a l (k/l) ξ t i * portion b (k/l) 1 ξ t j * imaginaryPower k t =
      if l = i.gcd k ∧ k ∣ i*j then
        (k:ℂ) * (a i * b j) * ξ (↑(i*j/k):ZMod r) * imaginaryPower (i*j) t else 0 := by
  simp only [split_factor hl]
  by_cases hh : l ∣ i ∧ (i/l).Coprime (k/l) ∧ k/l ∣ j
  · rw [ite_eq_left hh,portion,portion,ite_eq_left ⟨hh.1,hh.2.1⟩,
      ite_eq_left ⟨hh.2.2,Nat.coprime_one_right _⟩]
    have hd : l*(k/l)=k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hl)
    have he : k*(i/l*(j/(k/l))) = i*j := by
      calc
        _ = l * (k/l) * (i/l * (j/(k/l))) := by rw [hd]
        _ = (l*(i/l))*((k/l)*(j/(k/l))) := by ring
        _ = i*j := by rw [Nat.mul_div_cancel' hh.1,Nat.mul_div_cancel' hh.2.2]
    have hp : 0 < k := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hl).2
    have hξ : ξ (↑(i*j/k):ZMod r) = ξ (↑(i/l):ZMod r) * ξ (↑(j/(k/l)):ZMod r) := by
      rw [← he,Nat.mul_div_cancel_left _ hp,Nat.cast_mul,map_mul]
    have hi : imaginaryPower (i*j) t = imaginaryPower k t *
        (imaginaryPower (i/l) t * imaginaryPower (j/(k/l)) t) := by
      rw [← iPower_mul,← iPower_mul,he]
    rw [hξ,hi,show (k:ℂ) = l * ((k/l:ℕ):ℂ) by exact_mod_cast hd.symm]
    ring
  · rw [ite_eq_right hh,portion,portion]
    by_cases ha : l ∣ i ∧ (i/l).Coprime (k/l)
    · have hc : ¬ k/l ∣ j := fun hj => hh ⟨ha.1,ha.2,hj⟩
      simp [hc]
    · rw [ite_eq_right ha,zero_mul,zero_mul]

def partProduct {r : ℕ} (a b : ℕ → ℂ) (N k l : ℕ) (ξ : X r) (t : ℝ) :=
  charPoly (extracted a N l (k/l)) N ξ t *
  charPoly (extracted b N (k/l) 1) N ξ t

def freqAtom (a b : ℕ → ℂ) (i j : ℕ) (t : ℝ) :=
  a i * b j * imaginaryPower (i*j) t

theorem portion_total {r k : ℕ} (a b : ℕ → ℂ) (N : ℕ) (ξ : X r) (t : ℝ) (hk : 0 < k) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, freqAtom a b i j t *
      (if k ∣ i*j then (k:ℂ) * ξ (↑(i*j/k):ZMod r) else 0)) =
    ∑ l ∈ k.divisors, partProduct a b N k l ξ t * imaginaryPower k t := by
  let G (l i j : ℕ) := portion a l (k/l) ξ t i * portion b (k/l) 1 ξ t j * imaginaryPower k t
  have he (i j : ℕ) : freqAtom a b i j t *
      (if k ∣ i*j then (k:ℂ) * ξ (↑(i*j/k):ZMod r) else 0) =
      ∑ l ∈ k.divisors, G l i j := by
    have hg : i.gcd k ∈ k.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hk.ne'⟩
    rw [sum_eq_single_of_mem (i.gcd k) hg]
    · unfold G freqAtom
      rw [portion_product _ _ _ _ _ _ hg]
      by_cases hd : k ∣ i*j <;> simp [hd]
      ring
    · intro l hl hn
      unfold G
      rw [portion_product _ _ _ _ _ _ hl]
      simp [hn]
  simp_rw [he]
  simp_rw [sum_comm (s := Icc 1 N) (t := k.divisors)]
  refine sum_congr rfl fun l hl => ?_
  have hl' := Nat.pos_of_mem_divisors hl
  have hkl : 0 < k/l := Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hl)) hl'
  rw [partProduct,← portion_sum _ _ _ hl',← portion_sum _ _ _ hkl]
  unfold G
  simp_rw [← sum_mul,← mul_sum]
  rw [← sum_mul]


end B22V2
end
end UnitFactorSplit

/- Source unit LiftFrequency.lean -/
section UnitLiftFrequency
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

lemma sum_out3 {α β γ M : Type*} [AddCommMonoid M]
    (A : Finset α) (B : Finset β) (C : Finset γ) (F : α → β → γ → M) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, F a b c := by
  rw [sum_comm (s := C)]
  exact sum_congr rfl fun _ _ => sum_comm

def freqRow (a b : ℕ → ℂ) (N q : ℕ) [NeZero q] (t : ℝ) (c : ZMod q) :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, freqAtom a b i j (-t) * ZMod.stdAddChar ((↑(i*j):ZMod q) * c)

def freqCoord (a b : ℕ → ℂ) (N q : ℕ) (χ : X q) (t : ℝ) :=
  if h : q ≠ 0 then
    let _ : NeZero q := ⟨h⟩
    uAn (freqRow a b N q t) χ
  else 0

lemma coord_eq (a b : ℕ → ℂ) (N q : ℕ) [NeZero q] (χ : X q) (t : ℝ) :
    freqCoord a b N q χ t = uAn (freqRow a b N q t) χ := by
  simp only [freqCoord,dite_eq_left (NeZero.ne q)]

lemma freq_gauss (a b : ℕ → ℂ) (N q : ℕ) [NeZero q] (χ : X q) (t : ℝ) :
    freqCoord a b N q χ t = (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
      freqAtom a b i j (-t) * af (⇑χ⁻¹) (↑(i*j):ZMod q)) / (Real.sqrt q.totient : ℂ) := by
  rw [coord_eq,uAn]
  unfold freqRow af
  congr 1
  simp_rw [sum_mul,mul_sum]
  rw [sum_out3 (Icc 1 N) (Icc 1 N) univ]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    by ring

lemma continuous_coord (a b : ℕ → ℂ) (N q : ℕ) (χ : X q) :
    Continuous (freqCoord a b N q χ) := by
  by_cases hq : q = 0
  · simp only [funext (fun t => show freqCoord a b N q χ t = 0 by simp [freqCoord,hq])]
    exact continuous_const
  let _ : NeZero q := ⟨hq⟩
  rw [funext (freq_gauss a b N q χ)]
  apply Continuous.div_const
  exact continuous_finsetSum _ (fun i hi => continuous_finsetSum _ (fun j hj =>
    (continuous_const.mul ((continuous_iPower (Nat.mul_pos
      (mem_Icc.mp hi).1 (mem_Icc.mp hj).1)).comp continuous_neg)).mul continuous_const))

def liftPhase {r : ℕ} (h k : ℕ) (ξ : X r) (t : ℝ) :=
  mob (h/k) * ξ⁻¹ (↑(h/k):ZMod r) * imaginaryPower k (-t)

lemma liftPhase_le {r : ℕ} (h : ℕ) {k : ℕ} (hk : 0 < k) (ξ : X r) (t : ℝ) :
    ‖liftPhase h k ξ t‖ ≤ 1 := by
  rw [liftPhase,norm_mul,norm_mul,iPower_norm hk,mul_one]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ξ⁻¹.norm_le_one _)).trans (mob_norm _)

/-- Exact normalized transform at every induced character. -/
theorem frequency_lift (a b : ℕ → ℂ) (N : ℕ) {r h : ℕ} [NeZero r] [NeZero h]
    {ξ : X r} (hξ : ξ.IsPrimitive) (t : ℝ) :
    freqCoord a b N (r*h) (DirichletCharacter.changeLevel (dvd_mul_right r h) ξ) t =
    (gaussSum ξ⁻¹ ZMod.stdAddChar / (Real.sqrt (r*h).totient : ℂ)) *
      ∑ k ∈ h.divisors, liftPhase h k ξ t * ∑ l ∈ k.divisors, partProduct a b N k l ξ (-t) := by
  rw [freq_gauss,div_mul_eq_mul_div]
  congr 1
  simp_rw [gauss_lift ξ hξ, mul_left_comm (freqAtom a b _ _ (-t)) (gaussSum _ _),
    ← mul_sum _ _ (gaussSum ξ⁻¹ ZMod.stdAddChar)]
  congr 1
  simp_rw [mul_sum _ _ (freqAtom a b _ _ (-t))]
  rw [sum_out3]
  refine sum_congr rfl fun k hk => ?_
  let z := mob (h/k) * ξ⁻¹ (↑(h/k):ZMod r)
  have he (i j : ℕ) :
      freqAtom a b i j (-t) *
        (if k ∣ i*j then (k:ℂ) * mob (h/k) * ξ⁻¹ (↑(h/k):ZMod r) *
          ξ (↑(i*j/k):ZMod r) else 0) =
      z * (freqAtom a b i j (-t) *
        (if k ∣ i*j then (k:ℂ) * ξ (↑(i*j/k):ZMod r) else 0)) := by
    unfold z
    split <;> ring
  simp_rw [he,← mul_sum _ _ z]
  rw [portion_total _ _ _ _ _ (Nat.pos_of_mem_divisors hk),← sum_mul]
  unfold z liftPhase
  ring

end B22V2
end
end UnitLiftFrequency

/- Source unit FrequencyEnergy.lean -/
section UnitFrequencyEnergy
noncomputable section
namespace B22V2
open Finset B22Finite MeasureTheory
open scoped Classical

def ShortControl (a : ℕ → ℂ) (N r h : ℕ) (ξ : X r) (V B : ℝ) : Prop :=
  ∀ k ∈ h.divisors, ∀ l ∈ k.divisors, ∀ t ∈ Set.Icc (-V) V,
    ‖charPoly (extracted a N l (k/l)) N ξ (-t)‖ ≤ divCount l * B

def longTerm (b : ℕ → ℂ) (N k l r : ℕ) (ξ : X r) (t : ℝ) :=
   ‖charPoly (extracted b N (k/l) 1) N ξ (-t)‖^2

lemma gauss_ratio {r h N : ℕ} [NeZero r] [NeZero h] {ξ : X r}
    (hξ : ξ.IsPrimitive) (hd : r*h ≤ N) :
    ‖gaussSum ξ⁻¹ ZMod.stdAddChar / (Real.sqrt (r*h).totient : ℂ)‖^2 ≤ logs N^2/h := by
  rw [norm_div,div_pow,primitive_gauss_sq _ hξ.inv,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact totient_lift (NeZero.pos _) (NeZero.pos _) hd

end B22V2
end
end UnitFrequencyEnergy

/- Source unit LongBudget.lean -/
section UnitLongBudget
noncomputable section
namespace B22V2
open Finset B22Finite MeasureTheory
open scoped Classical

def freqInt (a b : ℕ → ℂ) (N : ℕ) (V : ℝ) (q : ℕ) (χ : X q) :=
  ∫ t in -V..V, ‖freqCoord a b N q χ t‖^2

lemma freqInt_nonneg (a b : ℕ → ℂ) (N : ℕ) {V : ℝ} (hv : 0 ≤ V) (q : ℕ) (χ : X q) :
    0 ≤ freqInt a b N V q χ :=
  intervalIntegral.integral_nonneg (neg_le_self hv) fun _ _ => sq_nonneg _

lemma integral_sum_cont {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (h : ∀ i, Continuous (f i)) :
    (∑ i ∈ s, ∫ t in a..b, f i t) = ∫ t in a..b, ∑ i ∈ s, f i t :=
  (intervalIntegral.integral_finsetSum (fun i _ => (h i).intervalIntegrable _ _)).symm

lemma longTerm_cont (b : ℕ → ℂ) (N k l r : ℕ) (ξ : X r) :
    Continuous (longTerm b N k l r ξ) :=
  (continuous_charPoly_neg _ _ _).norm.pow _

end B22V2
end
end UnitLongBudget

end B22V3Proof
