import Conjectures.Goldbach.ZwsCentral.Part21
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- CubatureSort.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape

abbrev Triple := ℝ × ℝ × ℝ
def marks (r : Shape.Stream) : Triple := (r 0,r 1,r 2)
theorem marks_measurable : Measurable marks := by unfold marks; fun_prop

def simplex3 := (flat 3 1).map marks

def ab (p : Triple) : Triple := (p.2.1,p.1,p.2.2)
def bc (p : Triple) : Triple := (p.1,p.2.2,p.2.1)

theorem measurable_ab : Measurable ab := by unfold ab; fun_prop
theorem measurable_bc : Measurable bc := by unfold bc; fun_prop

theorem simplex3_eq {F : Triple → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ p, F p ∂simplex3) = simplex 3 1 (fun l => F (marks (pad l))) := by
  rw [simplex3, lintegral_map h marks_measurable]
  exact flat_eq 3 1 (h.comp marks_measurable)

theorem simplex3_swaps {F : Triple → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ p, F p ∂simplex3) = (∫⁻ p, F (ab p) ∂simplex3) ∧
    (∫⁻ p, F p ∂simplex3) = (∫⁻ p, F (bc p) ∂simplex3) := by
  let H := fun l => F (marks (pad l))
  have hr : Regular H := fun {_} _ {_} hl => h.comp (marks_measurable.comp (measurable_pad hl))
  rw [simplex3_eq h]
  constructor
  · rw [simplex3_eq (F := fun p => F (ab p)) (h.comp measurable_ab)]
    refine (simplex_adjacent 3 0 1 hr).trans ?_
    simp only [simplex, H, swapAt, swapFirst, pad, marks, push, ab]
  · rw [simplex3_eq (F := fun p => F (bc p)) (h.comp measurable_bc)]
    refine (simplex_adjacent 3 1 1 hr).trans ?_
    simp only [simplex, H, swapAt, swapFirst, pad, marks, push, bc]

def distinct (p : Triple) := p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

private theorem ne_ae (s t : ℝ) : ∀ᵐ x ∂seg s, t ≠ x := by
  rw [ae_iff]
  simp

theorem distinct_ae : ∀ᵐ p ∂simplex3, distinct p := by
  have hd : MeasurableSet {p : Triple | ¬ distinct p} := by
    change MeasurableSet {p : Triple | distinct p}ᶜ
    apply MeasurableSet.compl
    exact (measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)).compl.inter
      ((measurableSet_eq_fun measurable_fst (measurable_snd.comp measurable_snd)).compl.inter
        (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
          (measurable_snd.comp measurable_snd)).compl)
  rw [ae_iff, ← lintegral_indicator_one hd, simplex3_eq (measurable_one.indicator hd)]
  simp only [simplex, pad, marks, push]
  refine (lintegral_congr ?_).trans lintegral_zero
  intro x
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ne_ae (1-x) x] with y hy
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ne_ae (1-x-y) x, ne_ae (1-x-y) y] with z hz hz'
  apply indicator_of_notMem
  intro h
  exact h ⟨hy,hz,hz'⟩

def chamber : Set Triple := {p | p.1 < p.2.1 ∧ p.2.1 < p.2.2}

theorem measurable_chamber : MeasurableSet chamber :=
  (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))

def six {R : Type} [Add R] (F : Triple → R) (p : Triple) :=
  F p + F (ab p) + F (bc p) + F (ab (bc p)) + F (bc (ab p)) + F (ab (bc (ab p)))

theorem six_ab {R : Type} [AddCommMonoid R] (F : Triple → R) (p : Triple) :
    six F (ab p) = six F p := by
  rcases p with ⟨x,y,z⟩
  simp only [six,ab,bc]
  ac_rfl

theorem six_bc {R : Type} [AddCommMonoid R] (F : Triple → R) (p : Triple) :
    six F (bc p) = six F p := by
  rcases p with ⟨x,y,z⟩
  simp only [six,ab,bc]
  ac_rfl

theorem measurable_six {F : Triple → ℝ≥0∞} (h : Measurable F) :
    Measurable (six F) := by unfold six ab bc; fun_prop

theorem sum_six {F : Triple → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ p, six F p ∂simplex3) = 6 * ∫⁻ p, F p ∂simplex3 := by
  have ha : Measurable (fun p => F (ab p)) := h.comp measurable_ab
  have hb : Measurable (fun p => F (bc p)) := h.comp measurable_bc
  have hab : Measurable (fun p => F (ab (bc p))) := ha.comp measurable_bc
  have hba : Measurable (fun p => F (bc (ab p))) := hb.comp measurable_ab
  have haba : Measurable (fun p => F (ab (bc (ab p)))) := hab.comp measurable_ab
  unfold six
  rw [lintegral_add_right _ haba, lintegral_add_right _ hba, lintegral_add_right _ hab,
    lintegral_add_right _ hb, lintegral_add_right _ ha, ← (simplex3_swaps hab).1,
    ← (simplex3_swaps hb).1, ← (simplex3_swaps ha).2,
    ← (simplex3_swaps h).1, ← (simplex3_swaps h).2]
  ring

private theorem sorted_value (F : Triple → ℝ≥0∞) {p : Triple} (h : distinct p) :
    six (chamber.indicator (six F)) p = six F p := by
  rw [six]
  simp only [indicator, six_ab, six_bc]
  simp only [chamber, mem_ofPred_eq, ab, bc]
  obtain ⟨hxy,hxz,hyz⟩ := h
  rcases hxy.lt_or_gt with h₁|h₁ <;> rcases hxz.lt_or_gt with h₂|h₂ <;>
    rcases hyz.lt_or_gt with h₃|h₃
  all_goals first | linarith | simp [h₁,h₂,h₃,h₁.not_gt,h₂.not_gt,h₃.not_gt]

theorem sorted_integral {F : Triple → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ p, F p ∂simplex3) = ∫⁻ p in chamber, six F p ∂simplex3 := by
  rw [← lintegral_indicator measurable_chamber]
  have e : (6:ℝ≥0∞) * (∫⁻ p, F p ∂simplex3) =
      6 * (∫⁻ p, chamber.indicator (six F) p ∂simplex3) := by
    rw [← sum_six h, ← sum_six ((measurable_six h).indicator measurable_chamber)]
    exact lintegral_congr_ae (distinct_ae.mono fun _ hi => (sorted_value F hi).symm)
  have he := congrArg (fun t => (6:ℝ≥0∞)⁻¹ * t) e
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (6:ℝ≥0∞) ≠ 0)
    (by norm_num), one_mul] using he

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Shape Cubature

def orderedCharge (p : Triple) := six (fun q => ENNReal.ofReal (raw q.1 q.2.1 q.2.2)) p

theorem measurable_ordered : Measurable orderedCharge := by
  apply measurable_six
  exact (((show Measurable (fun p : Triple => 1 / ((1-p.1)*(1-p.1-p.2.1))) by fun_prop).mul
    (measurable_mean measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd))).ennreal_ofReal)

theorem high_sorted :
    ENNReal.ofReal high = ∫⁻ p in chamber, orderedCharge p ∂simplex3 := by
  let F := fun p : Triple => ENNReal.ofReal (raw p.1 p.2.1 p.2.2)
  have hm : Measurable F := (((show Measurable
    (fun p : Triple => 1 / ((1-p.1)*(1-p.1-p.2.1))) by fun_prop).mul
      (measurable_mean measurable_fst (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd))).ennreal_ofReal)
  refine Eq.trans ?_ (sorted_integral hm)
  rw [simplex3, lintegral_map hm marks_measurable]
  exact high_flat_positive

end SpectralChen.Endpoint
end
end

-- CubatureDensity.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature

def order : Fin 6 → Triple → Triple :=
  ![id, ab, bc, ab ∘ bc, bc ∘ ab, ab ∘ bc ∘ ab]

theorem sum_order {R : Type} [AddCommMonoid R] (F : Triple → R) (p : Triple) :
    (∑ k, F (order k p)) = six F p := by
  simp [Fin.sum_univ_succ, order, six, add_assoc]

def first (p : Triple) := 1 - p.1
def second (p : Triple) := 1 - p.1 - p.2.1
def residual (p : Triple) := 1 - p.1 - p.2.1 - p.2.2

def safe (p : Triple) :=
  ∀ k, 0 < first (order k p) ∧ 0 < second (order k p)

def density (p : Triple) := 1 / (first p * second p)

def W := six density

theorem W_pos {p : Triple} (h : safe p) : 0 < W p := by
  rw [W, ← sum_order]
  exact Finset.sum_pos (fun k _ => one_div_pos.mpr (mul_pos (h k).1 (h k).2))
    Finset.univ_nonempty

abbrev Vert := Fin 4

def point (v : Vert → Triple) (l : Vert → ℝ) : Triple :=
  (blend l (fun i => (v i).1), blend l (fun i => (v i).2.1), blend l (fun i => (v i).2.2))

theorem order_point (v : Vert → Triple) (l : Vert → ℝ) (k : Fin 6) :
    order k (point v l) = point (fun i => order k (v i)) l := by
  fin_cases k <;> rfl

theorem blend_const {l : Vert → ℝ} (h : Barycentric l) (c : ℝ) :
    blend l (fun _ => c) = c := by
  rw [blend, ← Finset.sum_mul, h.total, one_mul]

theorem blend_sub (l f g : Vert → ℝ) :
    blend l (fun i => f i - g i) = blend l f - blend l g := by
  simp only [blend, mul_sub, Finset.sum_sub_distrib]

theorem point_first (v : Vert → Triple) {l : Vert → ℝ} (h : Barycentric l) :
    first (point v l) = blend l (fun i => first (v i)) := by
  simp only [first, point, blend_sub, blend_const h]

theorem point_second (v : Vert → Triple) {l : Vert → ℝ} (h : Barycentric l) :
    second (point v l) = blend l (fun i => second (v i)) := by
  simp only [second, point, blend_sub, blend_const h]

theorem point_residual (v : Vert → Triple) {l : Vert → ℝ} (h : Barycentric l) :
    residual (point v l) = blend l (fun i => residual (v i)) := by
  simp only [residual, point, blend_sub, blend_const h]

theorem safe_point {v : Vert → Triple} (hv : ∀ i, safe (v i)) {l : Vert → ℝ}
    (h : Barycentric l) : safe (point v l) := by
  intro k
  rw [order_point, point_first _ h, point_second _ h]
  exact ⟨h.pos (fun i => (hv i k).1),h.pos (fun i => (hv i k).2)⟩

theorem W_upper {v : Vert → Triple} (hv : ∀ i, safe (v i)) {l : Vert → ℝ}
    (h : Barycentric l) (w : Vert → ℝ) (hw : ∀ i, W (v i) ≤ w i) :
    W (point v l) ≤ blend l w := by
  let P := fun k (j : Fin 2) (i : Vert) =>
    if j = 0 then first (order k (v i)) else second (order k (v i))
  have hp (k j i) : 0 < P k j i := by
    unfold P
    split
    · exact (hv i k).1
    · exact (hv i k).2
  have he (k i) : (∏ j, P k j i) = first (order k (v i)) * second (order k (v i)) := by
    simp [P, Fin.prod_univ_two]
  have hq (k) : (∏ j, blend l (P k j)) =
      first (order k (point v l)) * second (order k (point v l)) := by
    rw [order_point, point_first _ h, point_second _ h]
    simp [P, Fin.prod_univ_two]
  have H := upper_density h P hp w (fun i => by
    simp_rw [he]
    specialize hw i
    rw [W, ← sum_order] at hw
    exact hw)
  simp_rw [hq] at H
  rw [W, ← sum_order]
  exact H

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Wave Shape Cubature

def meanAt (p : Triple) := mean p.1 p.2.1 p.2.2

theorem mean_perm (x y z x' y' z' : ℝ)
    (h : ([x,y,z] : List ℝ).Perm [x',y',z']) :
    mean x y z = mean x' y' z' := by
  have he := h.sum_eq
  simp only [List.sum_cons, List.sum_nil, add_zero] at he
  unfold mean
  rw [show 1-x-y-z = 1-x'-y'-z' by linarith]
  apply integral_congr_ae
  filter_upwards with w
  have hp (l : List ℝ) : (x::y::z::l).Perm (x'::y'::z'::l) := h.append_right l
  simp only [fiberCharge, conditioned, markedWave, X, diff_perm _ (hp _)]

theorem mean_ab (p : Triple) : meanAt (ab p) = meanAt p :=
  mean_perm _ _ _ _ _ _ (List.Perm.swap _ _ _)

theorem mean_bc (p : Triple) : meanAt (bc p) = meanAt p :=
  mean_perm _ _ _ _ _ _ (List.Perm.cons _ (List.Perm.swap _ _ _))

theorem mean_order (k : Fin 6) (p : Triple) :
    meanAt (order k p) = meanAt p := by
  fin_cases k <;> simp [order,mean_ab,mean_bc]

theorem ordered_eq {p : Triple} (h : safe p) :
    orderedCharge p = ENNReal.ofReal (W p * meanAt p) := by
  rw [orderedCharge, ← sum_order, W, ← sum_order, Finset.sum_mul]
  have hp (k) : 0 ≤ density (order k p) * meanAt p :=
    mul_nonneg (one_div_pos.mpr (mul_pos (h k).1 (h k).2)).le (mean_nonneg _ _ _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hp k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mean_order k p]
  rfl

end SpectralChen.Endpoint
end
end

-- CubatureMatrix.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint
open Shape Wave Cubature

def linearOn (v : Vert → Triple) (f : Triple → ℝ) :=
  ∀ l, Barycentric l → f (point v l) = blend l (fun i => f (v i))

variable {v : Vert → Triple} {f g : Triple → ℝ}

theorem linearOn.add (hf : linearOn v f) (hg : linearOn v g) :
    linearOn v (fun p => f p + g p) := by
  intro l hl
  simp only [hf l hl, hg l hl, blend, mul_add, Finset.sum_add_distrib]

theorem linearOn.sub (hf : linearOn v f) (hg : linearOn v g) :
    linearOn v (fun p => f p - g p) := by
  intro l hl
  dsimp only
  rw [hf l hl,hg l hl,blend_sub]

theorem linearOn.scale (hf : linearOn v f) (c : ℝ) :
    linearOn v (fun p => c * f p) := by
  intro l hl
  dsimp only
  rw [hf l hl, blend, blend, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem linearOn.divide (hf : linearOn v f) (c : ℝ) :
    linearOn v (fun p => f p / c) := by
  simpa only [div_eq_inv_mul] using hf.scale c⁻¹

def len (p : Triple) := Cubature.residual p

def m (t : ℝ) (p : Triple) := massTable (len p) p.1 p.2.1 p.2.2 t
def G (t u : ℝ) (p : Triple) := gramTable (len p) p.1 p.2.1 p.2.2 t u
def R (t u : ℝ) (p : Triple) := reverseTable (len p) p.1 p.2.1 p.2.2 t u

structure AffineData (v : Vert → Triple) : Prop where
  ma : linearOn v (m a)
  mb : linearOn v (m b₀)
  Gaa : linearOn v (G a a)
  Gab : linearOn v (G a b₀)
  Gbb : linearOn v (G b₀ b₀)
  Raa : linearOn v (R a a)
  Rab : linearOn v (R a b₀)
  Rbb : linearOn v (R b₀ b₀)

def U (t : ℝ) := tangentU limitRatio t
def H (t : ℝ) := tangentH limitRatio t

def line (t u : ℝ) (p : Triple) :=
  H t * (U t ^ 2 * ((G a a p - R a a p) / (2*a)) +
    2 * U t * ((G a b₀ p - R a b₀ p) / (2*a)) + ((G b₀ b₀ p - R b₀ b₀ p) / (2*a))) +
  H u * (U u ^ 2 * ((G a a p + R a a p) / (2*a)) +
    2 * U u * ((G a b₀ p + R a b₀ p) / (2*a)) + ((G b₀ b₀ p + R b₀ b₀ p) / (2*a)))

def moment (u : ℝ) (p : Triple) := if u = 0 then 0 else U u * m a p + m b₀ p
def lengthScale (u : ℝ) (p : Triple) := a * len p / H u

theorem AffineData.line_eq (h : AffineData v) (t u : ℝ) : linearOn v (line t u) :=
  ((((((h.Gaa.sub h.Raa).divide _).scale _).add
    (((h.Gab.sub h.Rab).divide _).scale _)).add ((h.Gbb.sub h.Rbb).divide _)).scale _).add
  ((((((h.Gaa.add h.Raa).divide _).scale _).add
    (((h.Gab.add h.Rab).divide _).scale _)).add ((h.Gbb.add h.Rbb).divide _)).scale _)

theorem AffineData.moment_eq (h : AffineData v) (u : ℝ) : linearOn v (moment u) := by
  by_cases hu : u = 0
  · intro l hl
    simp only [moment,hu,ite_true,blend_const hl]
  intro l hl
  simp only [moment,hu,ite_false]
  exact ((h.ma.scale (U u)).add h.mb) l hl

theorem scale_eq (v : Vert → Triple) (u : ℝ) : linearOn v (lengthScale u) :=
  ((show linearOn v len from fun _ hl => point_residual v hl).scale a).divide (H u)

def cap (t u : ℝ) (p : Triple) :=
  supportAt limitRatio b₀ t (evenTable (len p) p.1 p.2.1 p.2.2) +
  supportAt limitRatio b₀ u (oddTable (len p) p.1 p.2.1 p.2.2)

theorem cap_eq (t u : ℝ) (p : Triple) :
    cap t u p = Cubature.gram (line t u p) (moment u p) (lengthScale u p) := by
  by_cases hu : u = 0
  · simp [hu,cap,supportAt,evenTable,Cubature.gram,line,moment,U,H,G,R,tangentH]
  unfold cap supportAt evenTable oddTable Cubature.gram line moment lengthScale U H G R m
  simp only [hu,ite_false]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

def onVertices (v : Vert → Triple) (F : Triple → ℝ) := fun i => F (v i)

theorem AffineData.cap_eq (h : AffineData v) (t u : ℝ)
    {l : Vert → ℝ} (hl : Barycentric l) :
    cap t u (point v l) = value l (onVertices v (line t u))
      (onVertices v (moment u)) (onVertices v (lengthScale u)) := by
  rw [Endpoint.cap_eq,h.line_eq t u l hl,h.moment_eq u l hl,scale_eq v u l hl]
  rfl

structure Active (v : Vert → Triple) (w : Vert → ℝ) : Prop extends AffineData v where
  denominators : ∀ i, safe (v i)
  rounding : ∀ i, W (v i) ≤ w i
  lengths : ∀ i, 0 ≤ len (v i)
  interior : ∃ i, 0 < len (v i)

variable {w : Vert → ℝ}

theorem Active.w_pos (h : Active v w) (i : Vert) : 0 < w i :=
  (W_pos (h.denominators i)).trans_le (h.rounding i)

theorem Active.positive (h : Active v w) {l : Vert → ℝ}
    (hl : Barycentric l) (hp : ∀ i, 0 < l i) : 0 < len (point v l) := by
  obtain ⟨i,hi⟩ := h.interior
  rw [len, point_residual v hl]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hl.nonneg j) (h.lengths j))
    ⟨i,Finset.mem_univ _,mul_pos (hp i) hi⟩

def tangentPlane (v : Vert → Triple) (w : Vert → ℝ) (t u : ℝ) (l : Vert → ℝ) :=
  Cubature.support w (onVertices v (line t u)) (onVertices v (moment u))
    (onVertices v (lengthScale u)) l

theorem Active.dominates (h : Active v w) {t u : ℝ} (hu : 0 ≤ u)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i)
    (hc : meanAt (point v l) ≤ cap t u (point v l)) :
    0 ≤ tangentPlane v w t u l ∧
    orderedCharge (point v l) ≤ ENNReal.ofReal (tangentPlane v w t u l) := by
  have hs := h.positive hl hp
  have hw := safe_point h.denominators hl
  have hw' := (W_pos hw).le
  rw [h.toAffineData.cap_eq t u hl] at hc
  have hm : 0 ≤ meanAt (point v l) := mean_nonneg _ _ _
  have hz : 0 ≤ blend l (onVertices v (lengthScale u)) ∧
      (blend l (onVertices v (lengthScale u)) = 0 → blend l (onVertices v (moment u)) = 0) := by
    unfold onVertices
    rw [← scale_eq v u l hl, ← h.toAffineData.moment_eq u l hl]
    rcases hu.eq_or_lt with he|he
    · simp [← he,lengthScale,H,tangentH,moment]
    have hh : 0 < lengthScale u (point v l) :=
      div_pos (mul_pos a_pos hs) (tangentH_pos limitRatio_ge he)
    exact ⟨hh.le,fun e => (hh.ne' e).elim⟩
  have hb : W (point v l) * meanAt (point v l) ≤ tangentPlane v w t u l :=
    (mul_le_mul_of_nonneg_left hc hw').trans
      (density_support _ _ _ _ _ _ hw' (W_upper h.denominators hl w h.rounding) hz.1 hz.2 (hm.trans hc))
  rw [ordered_eq hw]
  exact ⟨(mul_nonneg hw' hm).trans hb, ENNReal.ofReal_le_ofReal hb⟩

def bound (v : Vert → Triple) (w : Vert → ℝ) (t u : ℝ) :=
  ((∑ i, weights w i) / 20) * cap t u (point v (centroid w))

theorem Active.plane_integral (h : Active v w) (t u : ℝ) :
    Integrable (fun r => tangentPlane v w t u (coord 3 r)) (uniform 3) ∧
    (∫ r, tangentPlane v w t u (coord 3 r) ∂uniform 3) = bound v w t u := by
  have hp (i) : 0 < weights w i := add_pos (h.w_pos i) (Finset.sum_pos (fun j _ => h.w_pos j) Finset.univ_nonempty)
  have hq := Finset.sum_pos (s := Finset.univ) (fun i _ => hp i) Finset.univ_nonempty
  rw [bound, h.toAffineData.cap_eq t u (centroid_barycentric h.w_pos), ← centroid_formula _ _ _ _ _ hq.ne']
  exact tetrahedron_moments.support_mean _ _ _ _

def sampleCell (v : Vert → Triple) (r : Shape.Stream) := point v (coord 3 r)

theorem sampleCell_measurable (v : Vert → Triple) : Measurable (sampleCell v) := by
  unfold sampleCell point blend coord
  fun_prop

theorem Active.cell_bound_of_cap (h : Active v w) {t u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ l, Barycentric l → (∀ i, 0 < l i) → meanAt (point v l) ≤ cap t u (point v l)) :
    0 ≤ bound v w t u ∧
    (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) ≤ ENNReal.ofReal (bound v w t u) := by
  obtain ⟨hi,he⟩ := h.plane_integral t u
  have hd : ∀ᵐ r ∂uniform 3, 0 ≤ tangentPlane v w t u (coord 3 r) ∧
      orderedCharge (sampleCell v r) ≤ ENNReal.ofReal (tangentPlane v w t u (coord 3 r)) := by
    filter_upwards [coord_barycentric 3,uniform_inside 3] with r hr hr'
    exact h.dominates hu hr hr'.1 (hc _ hr hr'.1)
  have hn : 0 ≤ᵐ[uniform 3] (fun r => tangentPlane v w t u (coord 3 r)) := hd.mono fun _ hey => hey.1
  rw [← he, lintegral_map measurable_ordered (sampleCell_measurable v),
    ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ⟨integral_nonneg_of_ae hn, lintegral_mono_ae (hd.mono fun _ hey => hey.2)⟩

theorem Active.cell_bound (h : Active v w) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    0 ≤ bound v w t u ∧
    (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) ≤ ENNReal.ofReal (bound v w t u) :=
  h.cell_bound_of_cap hu.le fun _ hl hp => mean_bound (h.positive hl hp) ht hu

end SpectralChen.Endpoint
end
end

-- CubatureZero.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature

theorem gram_vanish {L M s c : Vert → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hm : ∀ i, s i = 0 → M i = 0)
    (hn : ∀ i, 0 ≤ gram (L i) (M i) (s i))
    (hc : ∀ i, 0 < c i) (hz : value c L M s = 0)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : 0 < blend l s) :
    value l L M s = 0 := by
  let k := blend c M / blend c s
  let P := fun i => plane k (L i) (M i) (s i)
  have hP (i) : 0 ≤ P i := (hn i).trans (gram_le_plane _ _ _ _ (hs i) (hm i))
  have he : blend c P = 0 := by
    unfold P k
    rw [blend_plane, plane_exact]
    exact hz
  have he' (i) : P i = 0 := by
    by_contra h
    have hpos : 0 < blend c P := Finset.sum_pos'
      (fun j _ => mul_nonneg (hc j).le (hP j))
      ⟨i,Finset.mem_univ _,mul_pos (hc i) ((hP i).lt_of_ne (Ne.symm h))⟩
    exact hpos.ne' he
  have hu : plane k (blend l L) (blend l M) (blend l s) = 0 := by
    rw [← blend_plane]
    change blend l P = 0
    simp [blend,he']
  exact le_antisymm ((gram_le_plane _ _ _ _ hp.le (fun e => (hp.ne' e).elim)).trans_eq hu)
    ((Finset.sum_nonneg (fun i _ => mul_nonneg (hl.nonneg i) (hn i))).trans
      (concave_gram hl.nonneg L M s hs hm))

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Shape Wave Cubature

inductive Part
  | full
  | even
  | odd

def Part.region : Part → Set Sample
  | .full => {w : Sample | 1 ≤ w.1}
  | .even => negativeParity
  | .odd => positiveTail

def Part.localMean (j : Part) (p : Triple) :=
  ∫ w in j.region, fiberCharge limitRatio b₀ (len p) p.1 p.2.1 p.2.2 w ∂law

def Part.quad (t : ℝ) : Part → Triple → ℝ
  | .full => G t t
  | .even => fun p => (G t t p - R t t p)/2
  | .odd => fun p => (G t t p + R t t p)/2

def Part.avg (t : ℝ) : Part → Triple → ℝ
  | .full => m t
  | .even => fun _ => 0
  | .odd => m t

def Part.diag (j : Part) (t : ℝ) (p : Triple) :=
  Cubature.gram (j.quad t p) (j.avg t p) (len p)

theorem Part.diag_integral (j : Part) (t : ℝ) {p : Triple} (hs : 0 < len p) :
    (∫ w in j.region, conditioned (len p) p.1 p.2.1 p.2.2 t w ^ 2 ∂law) = j.diag t p / a := by
  have he (w : Sample) : conditioned (len p) p.1 p.2.1 p.2.2 t w ^ 2 =
      markedProduct (len p) p.1 p.2.1 p.2.2 a t t w := by
    rw [conditioned,div_pow,Real.sq_sqrt a_pos.le, sq,markedProduct]
  simp_rw [he]
  cases j with
  | full =>
    rw [region, show {w : Sample | 1 ≤ w.1} = {w : Sample | w.1 ≠ 0}
      by ext w; exact Nat.one_le_iff_ne_zero, three_covariance hs]
    simp only [diag,quad,avg,G,m,Cubature.gram,sq]
  | even =>
    rw [region,three_even hs]
    simp only [diag,quad,avg,G,R,Cubature.gram,div_eq_mul_inv,mul_inv_rev]
    ring
  | odd =>
    rw [region,three_odd hs]
    simp only [diag,quad,avg,G,R,m,Cubature.gram,div_eq_mul_inv,mul_inv_rev]
    ring

theorem Part.boundary (j : Part) (t : ℝ) {p : Triple} (hs : len p = 0) :
    j.avg t p = 0 ∧ j.diag t p = 0 := by
  have hz (k : Mask) : cut 0 p.1 p.2.1 p.2.2 t k = 0 :=
    min_eq_left (le_max_right _ _)
  cases j <;> simp [diag,quad,avg,Cubature.gram,G,R,m,hs,massTable,gramTable,reverseTable,hz]

theorem Part.nonneg (j : Part) (t : ℝ) {p : Triple} (hs : 0 ≤ len p) :
    0 ≤ j.diag t p := by
  rcases hs.eq_or_lt with h|h
  · exact (j.boundary t h.symm).2.ge
  have he := j.diag_integral t h
  have hp : 0 ≤ j.diag t p / a := he ▸ integral_nonneg (fun _ => sq_nonneg _)
  simpa only [zero_mul] using (le_div_iff₀ a_pos).mp hp

theorem Part.mean_zero (j : Part) {p : Triple} (hs : 0 < len p) {t : ℝ}
    (ht : t = a ∨ t = b₀) (hz : j.diag t p = 0) : j.localMean p = 0 := by
  have he := j.diag_integral t hs
  rw [hz, zero_div] at he
  have hm := conditioned_mem hs p.1 p.2.1 p.2.2 t
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hn : (fun w => conditioned (len p) p.1 p.2.1 p.2.2 t w ^ 2) =ᵐ[law.restrict j.region] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi.integrableOn).mp he
  apply integral_eq_zero_of_ae
  filter_upwards [hn] with w hw
  have hx : conditioned (len p) p.1 p.2.1 p.2.2 t w = 0 := sq_eq_zero_iff.mp hw
  rcases ht with rfl|rfl <;> simp [fiberCharge,hx,charge,penalty,response]

variable {v : Vert → Triple}

theorem Part.affine (j : Part) {t : ℝ} (ht : t = a ∨ t = b₀) (h : AffineData v) :
    linearOn v (j.quad t) ∧ linearOn v (j.avg t) := by
  have hg : linearOn v (G t t) := by rcases ht with rfl|rfl; exact h.Gaa; exact h.Gbb
  have hr : linearOn v (R t t) := by rcases ht with rfl|rfl; exact h.Raa; exact h.Rbb
  have hm : linearOn v (m t) := by rcases ht with rfl|rfl; exact h.ma; exact h.mb
  cases j with
  | full => exact ⟨hg,hm⟩
  | even => exact ⟨(hg.sub hr).divide 2,fun _ hl => (blend_const hl 0).symm⟩
  | odd => exact ⟨(hg.add hr).divide 2,hm⟩

def Part.Vanish (j : Part) (v : Vert → Triple) (c : Vert → ℝ) :=
  ∃ t, (t = a ∨ t = b₀) ∧ j.diag t (point v c) = 0

theorem Part.Vanish.propagate {j : Part} {c : Vert → ℝ} (hz : j.Vanish v c)
    (hc : Barycentric c) (hp : ∀ i, 0 < c i) (h : AffineData v)
    (hv : ∀ i, 0 ≤ len (v i)) {l : Vert → ℝ} (hl : Barycentric l)
    (hs : 0 < len (point v l)) : j.localMean (point v l) = 0 := by
  obtain ⟨t,ht,he⟩ := hz
  obtain ⟨hg,hm⟩ := j.affine ht h
  have hr : linearOn v len := fun _ hh => point_residual v hh
  apply j.mean_zero hs ht
  rw [diag,hg l hl,hm l hl,hr l hl]
  rw [diag,hg c hc,hm c hc,hr c hc] at he
  rw [hr l hl] at hs
  exact gram_vanish hv (fun _ hy => (j.boundary t hy).1)
    (fun i => j.nonneg t (hv i)) hp he hl hs

theorem ordered_zero {p : Triple} (h : Part.localMean .full p = 0) :
    orderedCharge p = 0 := by
  change meanAt p = 0 at h
  rw [orderedCharge, ← sum_order]
  apply Finset.sum_eq_zero
  intro k _
  change ENNReal.ofReal (density (order k p) * meanAt (order k p)) = 0
  rw [mean_order,h,mul_zero,ENNReal.ofReal_zero]

def center : Vert → ℝ := fun _ => 1 / 4

theorem center_coords : Barycentric center := by
  exact ⟨fun i => by norm_num [center],by norm_num [center,Vert]⟩


theorem skip_cell (hz : Part.Vanish .full v center) (h : AffineData v)
    (hv : ∀ i, 0 ≤ len (v i)) (hp : ∃ i, 0 < len (v i)) :
    (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) = 0 := by
  rw [lintegral_map measurable_ordered (sampleCell_measurable v)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [coord_barycentric 3,uniform_inside 3] with r hr hr'
  apply ordered_zero
  apply hz.propagate center_coords (fun _ => by norm_num [center]) h hv hr
  obtain ⟨i,hi⟩ := hp
  rw [len, point_residual v hr]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hr.nonneg j) (hv j))
    ⟨i,Finset.mem_univ _,mul_pos (hr'.1 i) hi⟩



def Selected (j : Part) (v : Vert → Triple) (w : Vert → ℝ) (t : ℝ) :=
  0 < t ∨ (t = 0 ∧ j.Vanish v (centroid w))

variable {w : Vert → ℝ}

theorem Selected.nonneg {j : Part} {t : ℝ} (h : Selected j v w t) : 0 ≤ t :=
  h.elim (fun ht => ht.le) (fun ht => ht.1.ge)

theorem Active.center_pos (h : Active v w) (i : Vert) :
    0 < centroid w i := by
  have hp (i) : 0 < weights w i := add_pos (h.w_pos i) (Finset.sum_pos (fun j _ => h.w_pos j) Finset.univ_nonempty)
  exact div_pos (hp i) (Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty)

theorem Active.selected_bound (h : Active v w) {t u : ℝ}
    (ht : Selected .even v w t) (hu : Selected .odd v w u) :
    0 ≤ bound v w t u ∧
    (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) ≤ ENNReal.ofReal (bound v w t u) := by
  apply h.cell_bound_of_cap hu.nonneg
  intro l hl hp
  let p := point v l
  have hs : 0 < len p := h.positive hl hp
  have hz {j : Part} (he : j.Vanish v (centroid w)) : j.localMean p = 0 :=
    he.propagate (centroid_barycentric h.w_pos) h.center_pos h.toAffineData h.lengths hl hs
  have he : meanAt p = Part.localMean .even p + Part.localMean .odd p :=
    fiber_split (fiberCharge_integrable b₀ limitRatio_ge hs p.1 p.2.1 p.2.2)
  change meanAt p ≤ cap t u p
  rw [he,cap]
  apply add_le_add
  · rcases ht with ht|⟨rfl,ht⟩
    · exact tangent_average_at b₀ limitRatio_ge hs ht _ _ (three_even hs _ _ _ a)
    · simp [hz ht,supportAt,tangentH]
  · rcases hu with hu|⟨rfl,hu⟩
    · exact tangent_average_at b₀ limitRatio_ge hs hu _ _ (three_odd hs _ _ _ a)
    · simp [hz hu,supportAt,tangentH]

end SpectralChen.Endpoint
end
end

-- CubatureMesh.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint
open Cubature

inductive CellBound (v : Vert → Triple) (b : ℝ) : Prop
  | skip (h : AffineData v) (hv : ∀ i, 0 ≤ len (v i)) (hp : ∃ i, 0 < len (v i))
      (hz : Part.Vanish .full v center) (hb : 0 ≤ b)
  | active (w : Vert → ℝ) (t u : ℝ) (h : Active v w)
      (ht : Selected .even v w t) (hu : Selected .odd v w u)
      (hb : bound v w t u ≤ b)

theorem CellBound.upper {v : Vert → Triple} {b : ℝ} (h : CellBound v b) :
    0 ≤ b ∧ (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) ≤ ENNReal.ofReal b := by
  cases h with
  | skip h hv hp hz hb => exact ⟨hb,by rw [skip_cell hz h hv hp]; exact bot_le⟩
  | active w t u h ht hu hb =>
    obtain ⟨hn,he⟩ := h.selected_bound ht hu
    exact ⟨hn.trans hb,he.trans (ENNReal.ofReal_le_ofReal hb)⟩

variable {ι : Type} [Fintype ι]

def Covers (v : ι → Vert → Triple) (vol : ι → ℝ) :=
  simplex3.restrict chamber = ∑ i,
    ENNReal.ofReal (vol i) • (uniform 3).map (sampleCell (v i))

theorem mesh_upper {v : ι → Vert → Triple} {vol b : ι → ℝ}
    (hm : Covers v vol) (hv : ∀ i, 0 ≤ vol i) (hc : ∀ i, CellBound (v i) (b i)) :
    high ≤ ∑ i, vol i * b i := by
  have hn (i) : 0 ≤ vol i * b i := mul_nonneg (hv i) (hc i).upper.1
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun i _ => hn i))).mp
  rw [high_sorted,show simplex3.restrict chamber = _ from hm,
    lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
  apply Finset.sum_le_sum
  intro i _
  rw [lintegral_smul_measure,smul_eq_mul,ENNReal.ofReal_mul (hv i)]
  exact mul_le_mul_of_nonneg_left (hc i).upper.2 (bot_le)

theorem table_of_mesh {v : ι → Vert → Triple} {vol b : ι → ℝ}
    (hm : Covers v vol) (hv : ∀ i, 0 ≤ vol i) (hc : ∀ i, CellBound (v i) (b i))
    (hh : (∑ i, vol i * b i) ≤ 0.04311362)
    (ht : third ≤ 0.08448049) (h₂ : 0.831579237 ≤ massV 1) (h₃ : 0.252419037 ≤ massV 2) :
    Table := ⟨ht,(mesh_upper hm hv hc).trans hh,h₂,h₃⟩

end SpectralChen.Endpoint
end
end
