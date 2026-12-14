import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part042Complement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part023ShearDiskBound
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part034ColumnCosts
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part047LatticeOperations
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part048VolumeBounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Convexity
section

/-!
# Convexity under diagonal scaling

Rescale rows at a single site by prescribed real powers of a parameter.
For a convex combination of two parameter values, select one endpoint
on each row and assemble the tensor with local diagonal maps. Tensor
powers remove the fixed cost of summing the two contributions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

namespace NonarchimedeanPrice
variable {F X J : Type} [Field F] [UltrametricAbsoluteValue F] [Finite X] [Nonempty X]
  {t : ℝ} (P : NonarchimedeanPrice F t) {L : Layout Plane X}
  {c : Plane} {f : X → J}

private lemma piecewise {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hf : L.At c f)
    {x : X → F} (hx : x ≠ 0) (y : Bool → X → F) (r : Bool → ℝ) (g : Bool → J → F) (goal : ℝ)
    (e : ∀ b i, g b (f i) * y b i = x i)
    (ok : ∀ j, ∃ b, ν (g b j) ≤ Real.exp (r b))
    (h : ∀ b, r b * t + P.log L (y b) ≤ goal) :
    P.log L x ≤ width s * Real.log 2 + goal := by
  choose k hk using ok
  let m b j := if b = k j then g b j else 0
  let z b i := m b (f i) * y b i
  have zx : ∑ b, z b = x := by
    ext
    simp only [z,m,Finset.sum_apply,ite_mul,e,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← zx, ← show (Fintype.card Bool : ℝ) = 2 from by simp]
  refine P.log_sum_le hs hL (zx ▸ hx) ?_
  intro b hz
  have hy : y b ≠ 0 := fun h' => hz (by ext; simp [z,h'])
  refine le_trans ?_ (h b)
  rw [← Real.exp_le_exp,P.exp_log L hz,Real.exp_add,P.exp_log L hy]
  rw [show Real.exp (r b * t) = Real.exp (r b) ^ t by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]]
  refine P.mask_bound (hf.then_apply (m b)).pure ?_ _
  intro i
  by_cases h' : b = k (f i)
  · subst b; simpa [m] using hk (f i)
  · simp [m,h',(Real.exp_pos _).le]

private lemma defect {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hf : L.At c f)
    (x : ℝ → X → F) (hx : ∀ r, x r ≠ 0)
    (pitch : J → ℝ) (g : ℝ → ℝ → J → F)
    (e : ∀ u v i, g u v (f i) * x u i = x v i)
    (gn : ∀ u v j, ν (g u v j) = Real.exp ((v-u) * pitch j))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : ℝ) :
    P.log L (x (a*u+b*v)) ≤ width s * Real.log 2 + (a * P.log L (x u) + b * P.log L (x v)) := by
  let slope := (P.log L (x v) - P.log L (x u)) / t
  let node j := cond j u v
  refine P.piecewise hs hL hf (hx _) (fun j => x (node j))
    (fun j => cond j (b*slope) (-(a*slope))) (fun j => g (node j) _) _ (fun _ => e _ _) ?_ ?_
  · intro i
    simp only [gn,Real.exp_le_exp]
    rcases le_total ((v-u) * pitch i) slope with h|h
    · refine ⟨true, ?_⟩
      simp only [node,cond]
      linear_combination b * h + u * (pitch i) * hab
    · refine ⟨false, ?_⟩
      simp only [node,cond]
      linear_combination a * h + v * (pitch i) * hab
  · have eq : slope * t = _ := div_mul_cancel₀ _ P.tpos.ne'
    rintro (_ | _) <;> simp only [node,cond]
    · linear_combination - a * eq - P.log L (x v) * hab
    · linear_combination b * eq - P.log L (x u) * hab

lemma log_diag_convex (hf : L.At c f)
    (x : X → F) (pitch : J → ℝ) (d : ℝ → J → F)
    (hd : ∀ r j, ν (d r j) = Real.exp (r * pitch j)) :
    ConvexOn ℝ Set.univ (fun r => P.log L (fun i => d r (f i) * x i)) := by
  let y r i := d r (f i) * x i
  change ConvexOn ℝ Set.univ (fun r => P.log L (y r))
  by_cases hx : x = 0
  · have he r : y r = 0 := by ext; simp [y,hx]
    simp only [he]
    exact convexOn_const _ convex_univ
  have dn r j : d r j ≠ 0 := ν.pos_iff.mp (by rw [hd]; positivity)
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  simp only [smul_eq_mul]
  by_contra! h
  let s := insert 0 L.finite_supp.toFinset
  obtain ⟨n,hn⟩ := exists_nat_gt (width s * Real.log 2 /
      (P.log L (y (a*u+b*v)) - (a * P.log L (y u) + b * P.log L (y v))))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hn
  have loc : (L.pow n).At c (fun i j => f (i j)) :=
    fun i k r => funext fun j => hf _ _ (r j)
  have yn r : tpow (y r) n ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    intro hz
    have eq := congrFun hz (fun _ => i)
    change x i ≠ 0 at hi
    simp [tpow,y,dn,hi] at eq
  let g u v (k : Fin n → J) := ∏ j, d v (k j) / d u (k j)
  have act r r' i : g r r' (fun j => f (i j)) * tpow (y r) n i = tpow (y r') n i := by
    simp [tpow,y,g,-Finset.prod_div_distrib,← Finset.prod_mul_distrib, ← mul_assoc,dn]
  have cost r r' k : ν (g r r' k) = Real.exp ((r'-r) * ∑ j, pitch (k j)) := by
    simp [g,hd,Finset.mul_sum,Real.exp_sum,sub_mul,Real.exp_sub]
  have bound := P.defect (s := s) (by simp [s]) ((L.supp_pow n).trans (by simp [s])) loc
    _ yn (fun k => ∑ j, pitch (k j)) g act cost ha hb hab u v
  simp only [P.log_pow] at bound
  apply hn.not_ge
  linear_combination bound

end NonarchimedeanPrice

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.DiskFamilies
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# One-parameter shears on disks

These matrix families are used to compare the volumes of presentations.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Shear`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Matrix Classical

variable {X : Type}

namespace Sail
local instance (priority := 2000) (m : Bool → PortLayout) :
    Fintype (PortLayout.sigma m).port := (PortLayout.sigma m).fintype

variable (p q : PP X)

/-! On the boundary, the family (up to unimodular row operations) is
also obtainable by column operations from the tip. -/

lemma cost_spinₚ {E : Matrix q.portLayout.port p.portLayout.port ℂ} {t a : ℝ} (ht : 0 < t)
    (hc : ValuedColumnCost t p.portLayout q.portLayout E a) {z : ℂ} (hz : ν z = 1) :
    ValuedColumnCost t (portLayout p q) (portLayout p q) (spin p q E z)
      (a + (2 * (p.portLayout.rad + q.portLayout.rad) + t)) := by
  have h := (ValuedColumnCost.one t (portLayout p q)).add
    ((((ValuedColumnCost.tagIn t (legs p q) true).mul hc).mul (ValuedColumnCost.tagOut t (legs p q) false)).smul
      (show ν (z⁻¹) ≤ 1 by simp [hz])) ht
  rw [zero_add, add_zero, max_eq_right hc.nonneg, max_self] at h
  exact h.mono ht (by gcongr; exact rad_le p q)

variable [DecidableEq X]

variable [Fintype X]

set_option maxHeartbeats 900000 in
lemma boundaryₚ {E : Matrix q.portLayout.port p.portLayout.port ℂ} {t a : ℝ} (ht : 0 < t)
    (hc : ValuedColumnCost t p.portLayout q.portLayout E a) (h : p.Action q 1 E)
    {z : ℂ} (hz : ν z = 1) :
    ∃ turn : Matrix (Rows p q) (Rows p q) ℂ,
      Surj turn ∧ ν turn.det = 1 ∧
      ∃ spin, ValuedColumnCost t (portLayout p q) (portLayout p q) spin
        (a + (2 * (p.portLayout.rad + q.portLayout.rad) + t)) ∧
        tipMatrix p q * spin = turn * matrix p q z := by
  obtain ⟨C,hC⟩ := correction p q h
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  refine ⟨turn p q C z, ?_, by simp [det_turn,hz], spin p q E z,
    cost_spinₚ p q ht hc hz, spin_eq p q hC hz'⟩
  rw [Surj, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, det_turn]
  exact (isUnit_iff_ne_zero.mpr hz').inv.pow _

end Sail

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.OperationBounds
section

-- Reuse private shear algebra without duplication.

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Volume estimates for presentation operations

Finite volume estimates pass to the limit and give the volume-defect identity.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeLaws`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Matrix Classical OAI.Analysis Filter Topology

variable {ι : Type}

lemma PP.total_sum_estₚ [ValuedVolumeLaws] (b : ValuedVolumeData) {X Y : Type} [Fintype X] [Fintype Y]
    (p : PP X) (q : PP Y) {r : ℝ}
    (hp : p.portLayout.rad ≤ r) (hq : q.portLayout.rad ≤ r) :
    |(p.sum q).totalₚ b - (p.totalₚ b + q.totalₚ b)| ≤
      (p.size + q.size) * r * Real.log 2 := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => ‹Fintype X›
    | true => ‹Fintype Y›
  have h := ValuedVolumeLaws.sigma b (p.sides q) (r := r) (by rintro (_|_); exact hp; exact hq)
  rw [sum, ValuedVolumeLaws.reindex, add_comm, add_comm p.size]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at h
  exact h

private lemma rad_mildₚ {W : ValuedEnvironment ι} {d : Bulk ι} {X Y : Frame ι}
    (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    W.Mild (fun i => ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad) / W.eps i) := by
  simpa only [add_div] using p.rad.add q.rad

variable {W : ValuedEnvironment ι} {d : Bulk ι} {X Y Z : Frame ι}

namespace SoundProof

private lemma sizesₚ (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    W.Mild (fun i => ((p.pp i).size + (q.pp i).size) / d i) := by
  simpa only [add_div] using p.size.add q.size

private lemma vol_sumₚ [ValuedVolumeLaws] (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    (p.sum q).vol = p.vol + q.vol := by
  let r i := Real.log 2 * ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad)
  have hr : W.Mild (fun i => r i / W.eps i) := by
    simpa only [r,mul_div_assoc] using
      (rad_mildₚ p q).const_mul (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  simp only [ValuedPresentation.vol,ValuedPresentation.sum_pp,← trim_add,← add_div]
  apply Pace.trim_ratio_eq (sizesₚ p q)
    (fun _ => add_nonneg (PP.size_nonneg _) (PP.size_nonneg _)) hr
  exact .of_forall fun i => by
    dsimp only [r]
    rw [mul_comm (Real.log 2), ← mul_assoc]
    exact PP.total_sum_estₚ _ _ _ (le_add_of_nonneg_right (PortLayout.rad_nonneg _))
      (le_add_of_nonneg_left (PortLayout.rad_nonneg _))

private lemma vol_leₚ [ValuedVolumeLaws] {p q : ValuedPresentation W d X} (l : p.Lit q 1) :
    p.vol ≤ q.vol := by
  obtain ⟨a,ha,h⟩ := l
  let r i := 100 * ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad + W.t i + a i)
  have hr : W.Mild (fun i => r i / W.eps i) := by
    simpa only [r,mul_div_assoc,add_div] using
      (((rad_mildₚ p q).add W.mild_t).add ha).const_mul (by norm_num : (0:ℝ) ≤ 100)
  apply Pace.trim_ratio_le (sizesₚ p q)
    (fun _ => add_nonneg (PP.size_nonneg _) (PP.size_nonneg _)) hr
  refine h.mono ?_
  rintro i ⟨E,hc,hl⟩
  exact ValuedVolumeLaws.mono (W.bell i) hc hl

/-! Defect identity.

Apply a determinant-one shear to q ⊕ p, with rows acting by
(y,x) ↦ (y-Mx, x). Then take first projection and fiber over zero.
Their volumes add to the original volume. The two terms are the
merge and guard up to literal equivalence.
-/

private def firstₚ (p : ValuedPresentation W d (X.sum Y)) : ValuedPresentation W d X :=
  p.push X _ (fun _ => Surj.fst _ _)

private lemma vol_flagₚ [ValuedVolumeLaws] (p : ValuedPresentation W d (X.sum Y)) :
    (firstₚ p).vol + (ValuedPresentation.fiber p).vol = p.vol := by
  simp only [ValuedPresentation.vol, ← trim_add, ← add_div, firstₚ, ValuedPresentation.fiber, ValuedPresentation.push_pp, ValuedVolumeLaws.fiber]

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeLaws
section
variable {A B : Type} [DecidableEq A] [DecidableEq B] (M : Matrix B A ℂ)

private def shear : Matrix (B ⊕ A) (B ⊕ A) ℂ := fromBlocks 1 (-M) 0 1

variable [Fintype A] [Fintype B]

private lemma det_shear : (shear M).det = 1 := by
  simp [shear]

private lemma unit_shear : IsUnit (shear M) :=
  (isUnit_iff_isUnit_det _).mpr (by simp only [det_shear, isUnit_one])

private lemma surj_shear : Surj (shear M) :=
  mulVec_surjective_iff_isUnit.mpr (unit_shear M)

private lemma sol_fiber_shear (p : PP (B ⊕ A)) (v : p.portLayout.port → ℂ) (x : A → ℂ) :
    (p.push _ (surj_shear M)).fiber.Sol v x ↔ p.Sol v (fromRows M 1 *ᵥ x) := by
  have e : shear M *ᵥ fromRows M 1 *ᵥ x = PP.pad B x := by
    rw [mulVec_mulVec]
    simp [shear, fromBlocks_mul_fromRows, fromRows_mulVec, PP.pad]
  rw [PP.sol_fiber, PP.sol_push, ← e]
  simp [(mulVec_injective_iff_isUnit.mpr (unit_shear M)).eq_iff]

end

variable (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X)

/-- Sheared representative. -/

private def pairₚ : ValuedPresentation W d (Y.sum X) :=
  (q.sum p).push (Y.sum X) _ (fun i => surj_shear (M i))

private lemma vol_pairₚ [ValuedVolumeLaws] :
    (pairₚ p q M).vol = p.vol + q.vol := by
  rw [add_comm, ← vol_sumₚ]
  simp only [pairₚ, ValuedPresentation.vol, ValuedPresentation.push_pp, ValuedVolumeLaws.gl, det_shear, map_one,
    Real.log_one, mul_zero, add_zero]

variable [ValuedArrowLaws]

private lemma into_fiberₚ (r : ValuedPresentation W d X) :
    r.Lit (ValuedPresentation.fiber (pairₚ p q M)) 1 ↔ r.Lit (p.guardAlong q M) 1 := by
  rw [ValuedPresentation.lit_guardAlong, and_comm, ← ValuedPresentation.lit_rows]
  simp only [ValuedPresentation.Lit, ValuedPresentation.fiber, pairₚ, ValuedPresentation.push_pp, PP.Action, sol_fiber_shear, Pi.one_apply,
    Matrix.mul_one, one_mulVec]


private lemma out_firstₚ (r : ValuedPresentation W d Y) :
    (firstₚ (pairₚ p q M)).Lit r 1 ↔ (p.merge q M).Lit r 1 := by
  simp only [firstₚ, pairₚ, ValuedPresentation.push_lit, Pi.one_apply, Matrix.one_mul, shear,
    fromCols_mul_fromBlocks, Matrix.zero_mul, add_zero, ValuedPresentation.lit_cols, ValuedPresentation.merge_lit]
  change (q.Lit r 1 ∧ p.Lit r (-M)) ↔ (p.Lit r M ∧ q.Lit r 1)
  exact ⟨fun h => ⟨by simpa using h.2.neg,h.1⟩, fun h => ⟨h.2,h.1.neg⟩⟩

private lemma defectₚ [ValuedVolumeLaws] :
    (p.merge q M).vol + (p.guardAlong q M).vol = p.vol + q.vol := by
  rw [← vol_pairₚ p q M, ← vol_flagₚ]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact le_antisymm
      (vol_leₚ ((out_firstₚ ..).mp (ValuedPresentation.lit_one _)))
      (vol_leₚ ((out_firstₚ ..).mpr (ValuedPresentation.lit_one _)))
  · exact le_antisymm
      (vol_leₚ ((into_fiberₚ ..).mpr (ValuedPresentation.lit_one _)))
      (vol_leₚ ((into_fiberₚ ..).mp (ValuedPresentation.lit_one _)))

end SoundProof

theorem ValuedLatticeLaws.of_totals [ValuedArrowLaws] [ValuedVolumeLaws] : ValuedLatticeLaws where
  valid := {
    sum := SoundProof.vol_sumₚ
    mono := SoundProof.vol_leₚ
    defect p q M := SoundProof.defectₚ p q M
  }

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.UnitaryInvariance
section

-- For the private convex slope estimate slope_bounds.

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Volume under change of basis

Subtract the expected log-volume change along a path that scales the singular
values. The remaining function is convex and nearly bounded over long
intervals at large evaluation distance. This gives a uniform finite-distance
estimate and the determinant rule for the limiting volume.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen
-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic
private lemma slope_bounds {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {m C E r : ℝ} (hr : 1 ≤ r)
    (h0 : -C ≤ f 0)
    (hend : ∀ x : ℝ, |x| = r → f x ≤ x * m + E + C) :
    |f 1 - f 0 - m| ≤ (2 * C + E) / r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [abs_le]
  constructor
  · have h1 := hf.slope_mono_adjacent (Set.mem_univ (-r)) (Set.mem_univ 1)
      (neg_neg_of_pos hr0) zero_lt_one
    rw [sub_zero, div_one, zero_sub, neg_neg, div_le_iff₀ hr0] at h1
    rw [← neg_div, div_le_iff₀ hr0]
    linarith [hend (-r) (by rw [abs_neg, abs_of_pos hr0])]
  · have h1 := hf.slope_mono (Set.mem_univ 0) ⟨Set.mem_univ 1, one_ne_zero⟩
      ⟨Set.mem_univ _, hr0.ne'⟩ hr
    rw [slope_def_field, slope_def_field, sub_zero, sub_zero, div_one, le_div_iff₀ hr0] at h1
    rw [le_div_iff₀ hr0]
    linarith [hend r (abs_of_pos hr0)]



open Tensor ThermalPrice Spectrum Filter Topology
open scoped Matrix Classical

variable {X : Type} [Fintype X]

lemma fee_of_unitaryₚ (m : PortLayout) {M N : Matrix X m.port ℂ}
    (hM : Surj M) (hN : Surj N)
    {U : Matrix X X ℂ} (hu : ValuedOrthonormalRows U) (he : M = U * N) (b : ValuedVolumeData) (h : ℝ) :
    (mk m M hM).feeₚ b h = (mk m N hN).feeₚ b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_emptyₚ, fee_emptyₚ]
  rw [fee_eqₚ, fee_eqₚ]
  apply congrArg (· - _)
  apply congrArg Real.log
  subst M
  exact b.price.iso_left hu.transpose _ _ _

lemma vol_of_unitaryₚ (m : PortLayout) {M N : Matrix X m.port ℂ}
    (hM : Surj M) (hN : Surj N)
    {U : Matrix X X ℂ} (hu : ValuedOrthonormalRows U) (he : M = U * N) (b : ValuedVolumeData) :
    (mk m M hM).volₚ b = (mk m N hN).volₚ b :=
  iInf_congr (fee_of_unitaryₚ m hM hN hu he b)

variable [DecidableEq X]

section scaling

variable (g : Gen X) (s : ValuedSVD g.mat)

/-- Unit-row companion. -/
abbrev dryₚ : Gen X where
  portLayout := g.portLayout
  mat := s.right
  surj := (ValuedSVD.iso _ s.right_mul).surjective

private def scaledMatrix (z : ℝ) : Matrix X g.portLayout.port ℂ :=
  keysₚ (fun i => z * s.pitch i) * s.right

private def scaledDecomposition (z : ℝ) : ValuedSVD (scaledMatrix g s z) where
  pitch i := z * s.pitch i
  left := 1
  right := s.right
  right_mul := s.right_mul
  eq_mul := by rw [Matrix.one_mul]; rfl
  left_mul := .one

private def scaledGenerator (z : ℝ) : Gen X where
  portLayout := g.portLayout
  mat := scaledMatrix g s z
  surj := (scaledDecomposition g s z).surjective

private lemma scaledGenerator_zero :
    scaledGenerator g s (0:ℝ) = dryₚ g s := by
  have he : scaledMatrix g s (0:ℝ) = s.right := by
    rw [scaledMatrix]
    simp [keysₚ]
  unfold scaledGenerator dryₚ
  congr 1

private lemma logCost_eq_at_one (b : ValuedVolumeData) (h : ℝ) :
    g.feeₚ b h = (scaledGenerator g s (1:ℝ)).feeₚ b h := by
  refine fee_of_unitaryₚ g.portLayout g.surj (scaledGenerator g s (1:ℝ)).surj s.left_mul ?_ b h
  change g.mat = s.left * scaledMatrix g s (1:ℝ)
  simpa only [scaledMatrix, one_mul, ← Matrix.mul_assoc] using s.eq_mul

private lemma convex_logCost_scaledGenerator (b : ValuedVolumeData) (h : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => (scaledGenerator g s x).feeₚ b h) := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp only [fee_emptyₚ]; exact convexOn_const _ convex_univ
  let L := (Layout.atom (b.hub h) X).prod g.portLayout.bank
  let d r i := HasFullValueGroup.exp (r * s.pitch i)
  have k := b.price.log_diag_convex (show L.At (b.hub h) Prod.fst from
    (fun _ _ h => h.1 rfl)) (vec s.right) s.pitch d (fun _ _ => HasFullValueGroup.ν_exp _)
  have e x : (scaledGenerator g s x).feeₚ b h =
      b.price.log L (fun i => d x i.1 * vec s.right i) - h * Real.log (Fintype.card X) := by
    rw [fee_eqₚ]
    change b.price.log L (vec (scaledMatrix g s x)) - _ = _
    congr 2
    funext i
    simp [d, vec, scaledMatrix, keysₚ]
  simp only [e]
  exact k.sub (concaveOn_const _ convex_univ)

theorem normalization_bound (b : ValuedVolumeData) {K r h : ℝ}
    (hpitch : ∀ i, |b.t * s.pitch i| ≤ K) (hr : 1 ≤ r)
    (h_pos : 0 < h) (hm : r * K ≤ h) :
    |g.feeₚ b h - (g.dryₚ s).feeₚ b h - b.t * depthₚ g.mat / Fintype.card X| ≤
      (2 * g.portLayout.foldCost + (r * K)^2 / h) / r := by
  rw [logCost_eq_at_one g s b h, ← scaledGenerator_zero]
  apply slope_bounds (convex_logCost_scaledGenerator g s b h) hr
  · rw [scaledGenerator_zero]
    have hl := depth_le_feeₚ (g.dryₚ s) b h
    rw [depth_of_isoₚ (g.dryₚ s).mat s.right_mul, mul_zero, zero_div, zero_sub] at hl
    exact hl
  · intro x hx
    have sp (i) : (scaledDecomposition g s x).pitch i = x * s.pitch i := by
      simp [scaledDecomposition]
    have hx' (i) : |b.t * (scaledDecomposition g s x).pitch i| ≤ r * K := by
      rw [sp, mul_left_comm, abs_mul, ← hx]
      exact mul_le_mul_of_nonneg_left (hpitch i) (abs_nonneg _)
    have ed : depthₚ (scaledGenerator g s x).mat = x * depthₚ g.mat := by
      change depthₚ (scaledMatrix g s x) = _
      rw [(scaledDecomposition g s x).depth_eq, s.depth_eq, Finset.mul_sum]
      simp only [sp]
    have hu := fee_le_depthₚ (scaledGenerator g s x) b h (scaledDecomposition g s x) hx' h_pos hm
    rw [ed, mul_left_comm, mul_div_assoc] at hu
    exact hu

end scaling

/-- The finite-distance cost difference after normalizing the rows converges
to the scaled log singular value sum, uniformly at fixed port layout and
with bounded temperature-scaled log singular values. -/
theorem uniform_normalization_bound (X : Type) [Fintype X] [DecidableEq X]
    (m : PortLayout) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in atTop, ∀ (b : ValuedVolumeData) (g : Gen X), g.portLayout = m →
      ∀ s : ValuedSVD g.mat, (∀ i, |b.t * s.pitch i| ≤ K) →
      |g.feeₚ b h - (g.dryₚ s).feeₚ b h - b.t * depthₚ g.mat / Fintype.card X| ≤ ε := by
  let r := max 1 ((2 * m.foldCost + 1) / ε)
  have hr : 1 ≤ r := le_max_left ..
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (r * K),
    eventually_ge_atTop ((r*K)^2)] with h h_pos hm hq b g hg s hp
  apply (normalization_bound g s b hp hr h_pos hm).trans
  rw [hg, div_le_iff₀ (zero_lt_one.trans_le hr), mul_comm ε]
  have hu : (r*K)^2 / h ≤ 1 :=
    (div_le_one h_pos).mpr hq
  exact (add_le_add_right hu _).trans ((div_le_iff₀ hε).mp (le_max_right ..))

theorem vol_dryₚ (g : Gen X) (s : ValuedSVD g.mat) (b : ValuedVolumeData) :
    g.volₚ b = (g.dryₚ s).volₚ b + b.t * depthₚ g.mat / Fintype.card X := by
  obtain ⟨K, hk⟩ := (Set.finite_range (fun i => |b.t * s.pitch i|)).bddAbove
  rw [← sub_eq_zero, ← abs_eq_zero]
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add, ← sub_sub]
  apply le_of_tendsto
    (((g.tends_feeₚ b).sub ((g.dryₚ s).tends_feeₚ b)).sub_const _).abs
  filter_upwards [uniform_normalization_bound X g.portLayout K hε] with h hu
  exact hu b g rfl s (fun i => hk ⟨i,rfl⟩)

theorem total_dryₚ (g : Gen X) (s : ValuedSVD g.mat) (b : ValuedVolumeData) :
    g.totalₚ b = (g.dryₚ s).totalₚ b + b.t * depthₚ g.mat := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [s.depth_eq, total_emptyₚ]
  rw [totalₚ, totalₚ, vol_dryₚ g s, mul_add, mul_div_cancel₀ _ (by positivity)]

theorem total_pushₚ (g : Gen X) (A : Matrix X X ℂ) (h : Surj A) (b : ValuedVolumeData) :
    (g.push A h).totalₚ b = g.totalₚ b + b.t * Real.log (ν A.det) := by
  let s := ValuedSVD.choose _ g.surj
  let t := ValuedSVD.choose _ (g.push A h).surj
  obtain ⟨R, hR, he⟩ := s.right_change t (A := A) rfl
  have hv : ((g.push A h).dryₚ t).totalₚ b = (g.dryₚ s).totalₚ b :=
    congrArg ((Fintype.card X : ℝ) * ·)
      (vol_of_unitaryₚ g.portLayout _ _ hR he b)
  rw [total_dryₚ _ t, total_dryₚ g s, hv]
  have ed : depthₚ (g.push A h).mat = depthₚ A + depthₚ g.mat :=
    depth_mulₚ h g.surj
  rw [ed, depth_squareₚ A]
  ring

theorem vol_pushₚ (g : Gen X) (A : Matrix X X ℂ) (h : Surj A) (b : ValuedVolumeData) :
    (g.push A h).volₚ b = g.volₚ b + b.t * Real.log (ν A.det) / Fintype.card X := by
  rw [vol_eqₚ, vol_eqₚ, total_pushₚ, add_div]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.SectorBounds
section

-- Reuse Archimedean cut, of_cut, scene_supp and block (private; price-independent).

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Volume of generators with tagged sectors

When the matrix support separates the sectors at every site, the volume
decomposes as their sum with an entropy correction.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sector`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Tensor.Flat ThermalPrice Filter Topology Function
open scoped Classical

def ValuedVolumeData.band (b : ValuedVolumeData) (s : Finset ℝ) (h : ℝ) : ℝ :=
  Tensor.Flat.width (insert (b.hub h) (s.image wall))

namespace ValuedVolumeData

variable (b : ValuedVolumeData) {s : Finset ℝ} (hs : s.Nonempty)
include hs

lemma band_pos {h : ℝ} (hh : 0 < h) : 0 < b.band s h := by
  have : 0 ≤ Tensor.Flat.width (s.image wall) := width_wall_nonneg
  rw [band, hub, width_insert_wall hs, Side.dist_hub_wall]
  positivity

lemma tends_band_gap :
    Tendsto (fun h => b.band s h - h) atTop (𝓝 (Tensor.Flat.width (s.image wall) / 2)) := by
  exact b.side.tends_hub_width hs

lemma tends_band : Tendsto (b.band s) atTop atTop := by
  have ht : Tendsto (fun h : ℝ => h) atTop atTop :=
    tendsto_id
  simpa only [sub_add_cancel] using (b.tends_band_gap hs).add_atTop ht

end ValuedVolumeData

namespace Gen

variable {X I : Type} {A : I → Type}

namespace Tagged

variable {g : Gen X} {s : Finset ℝ} {e : Sigma A ≃ X}
  (tag : g.Tagged s (fun x => (e.symm x).1))

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sector
private def cut (g : Gen X) (e : Sigma A ≃ X) (i : I) (x : X × g.portLayout.port) : ℂ :=
  if (e.symm x.1).1 = i then g.mat x.1 x.2 else 0

private lemma of_cut {i : I} {x} (h : cut g e i x ≠ 0) :
    (e.symm x.1).1 = i ∧ g.mat x.1 x.2 ≠ 0 := by
  unfold cut at h
  split at h
  · exact ⟨‹_›, h⟩
  · exact False.elim (h rfl)

private lemma cut_priceₚ [Finite X] [Nonempty X] (i : I) [Finite (A i)]
    (b : ValuedVolumeData) (h : ℝ) :
    b.price.ρ (g.portLayout.scene (b.hub h) X) (cut g e i) = (g.slice e i).faceₚ b h := by
  let f : A i × g.portLayout.port → X × g.portLayout.port :=
    Prod.map (fun x => e ⟨i,x⟩) id
  have hz (z) (hn : z ∉ Set.range f) : cut g e i z = 0 := by
    by_contra hh
    obtain ⟨rfl,_⟩ := of_cut hh
    exact hn ⟨((e.symm z.1).2, z.2), Prod.ext (e.apply_symm_apply _) rfl⟩
  rcases isEmpty_or_nonempty (A i) with he | hn
  · rw [face_emptyₚ, show cut g e i = 0 from funext fun z => hz z (by simp),
      NonarchimedeanPrice.zero]
  have he : vec (g.slice e i).mat = cut g e i ∘ f := by
    ext ⟨x,p⟩
    simp only [comp_apply, f, Prod.map_apply, id_eq, cut, Equiv.symm_apply_apply, ↓reduceIte]
    rfl
  rw [face_eqₚ, he]
  symm
  refine b.price.pull_eq ?_ ?_ _ hz
  · rintro _ _ _ ⟨r,t⟩
    exact ⟨fun h => congrArg (fun z => e ⟨i,z⟩) (r h), t⟩
  · exact Injective.prodMap (fun _ _ h => by simpa using e.injective h) injective_id

include tag

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sector
private lemma scene_supp (p : Plane) :
    (g.portLayout.scene p X).supp ⊆ (↑(insert p (s.image wall)) : Set Plane) := by
  push_cast
  apply (Layout.supp_prod ..).trans
  refine Set.union_subset (fun a ha => .inl (Layout.supp_atom _ _ ha)) ?_
  rw [PortLayout.bank, Layout.supp_map]
  exact fun _ ha => .inr (Set.image_mono tag.supp ha)

private lemma block (p : Plane) :
    Profile.Block (insert p (s.image wall)) (g.portLayout.scene p X) (cut g e) := by
  intro a ha i j x y r hx hy
  obtain ⟨rfl, hhx⟩ := of_cut hx
  obtain ⟨rfl, hhy⟩ := of_cut hy
  rcases Finset.mem_insert.mp ha with he | ha
  · rw [r.1 he]
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
  exact tag.sep z hz ((PortLayout.bank_rel_wall ..).mp r.2) hhx hhy

variable [Fintype I] [Fintype X] [∀ i, Fintype (A i)]

theorem faceₚ (b : ValuedVolumeData) {h : ℝ} (hh : 0 < h) :
    g.faceₚ b h ^ (b.band s h)⁻¹ =
      ∑ i, (g.slice e i).faceₚ b h ^ (b.band s h)⁻¹ := by
  rcases isEmpty_or_nonempty X with he | hn
  · have : ∀ i, IsEmpty (A i) := fun i => ⟨fun x => isEmptyElim (e ⟨i,x⟩)⟩
    simp [face_emptyₚ, Real.zero_rpow, (b.band_pos tag.nonempty hh).ne']
  have he : vec g.mat = ∑ i, cut g e i := by
    ext ⟨x,p⟩
    simp [vec, cut]
  rw [face_eqₚ, he, ValuedVolumeData.band,
    b.price.direct (block tag _) (by simp) (scene_supp tag _) (b.band_pos tag.nonempty hh)]
  simp only [cut_priceₚ]

theorem totalₚ (b : ValuedVolumeData) :
    g.totalₚ b = ∑ i, (g.slice e i).totalₚ b +
      Tensor.Flat.width (s.image wall) / 2 * SumAsymptotics.income (fun i => Fintype.card (A i)) := by
  apply tendsto_nhds_unique (g.tends_totalₚ b)
  apply SumAsymptotics.tends (fun i => Nat.cast_nonneg _) _
    (fun i => (g.slice e i).tends_feeₚ b)
    (b.tends_band_gap tag.nonempty) (b.tends_band tag.nonempty)
  · refine (eventually_gt_atTop 0).mono (fun h hh => ?_)
    simp only [fee_massₚ _ _ _ (b.band_pos tag.nonempty hh)]
    exact tag.faceₚ b hh
  · rw [← Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]

end Tagged

namespace Injection

variable [Fintype X] {g g' : Gen X} (u : Injection g g') (b : ValuedVolumeData)
include u

theorem faceₚ (h : ℝ) : g'.faceₚ b h = g.faceₚ b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [face_emptyₚ, face_emptyₚ]
  have e : vec g.mat = vec g'.mat ∘ Prod.map id u.map :=
    funext (fun _ => (u.eq _ _).symm)
  rw [face_eqₚ, face_eqₚ, e]
  symm
  refine b.price.pull_eq ?_ (injective_id.prodMap u.inj) _ ?_
  · rintro _ _ _ ⟨r,t⟩
    exact ⟨r, (PortLayout.bank_rel ..).mpr (fun y hy =>
      u.loc _ ((PortLayout.bank_rel ..).mp t y hy))⟩
  · rintro ⟨x,p⟩ hz
    exact u.zero x p (by rintro ⟨q,rfl⟩; exact hz ⟨(x,q), rfl⟩)

theorem feeₚ (h : ℝ) : g'.feeₚ b h = g.feeₚ b h := by
  rw [Gen.feeₚ, Gen.feeₚ, u.faceₚ]

theorem volₚ : g'.volₚ b = g.volₚ b := by simp only [Gen.volₚ, u.feeₚ]

theorem totalₚ : g'.totalₚ b = g.totalₚ b := by rw [Gen.totalₚ, Gen.totalₚ, u.volₚ]

end Injection

variable [Fintype I] [Nonempty I] (g : ∀ i, Gen (A i))

variable [∀ i, Fintype (A i)] (b : ValuedVolumeData)

theorem face_sigmaₚ {h : ℝ} (hh : 0 < h) :
    (sigma g).faceₚ b h ^ (b.band (tagSites g) h)⁻¹ =
      ∑ i, (g i).faceₚ b h ^ (b.band (tagSites g) h)⁻¹ := by
  rw [Tagged.faceₚ (e := Equiv.refl _) (tagged_sigma g) b hh]
  simp only [(injectSigma g _).faceₚ]

theorem total_sigmaₚ :
    (sigma g).totalₚ b = ∑ i, (g i).totalₚ b +
      Tensor.Flat.width ((tagSites g).image wall) / 2 * SumAsymptotics.income (fun i => Fintype.card (A i)) := by
  rw [Tagged.totalₚ (e := Equiv.refl _) (tagged_sigma g)]
  simp only [(injectSigma g _).totalₚ]

theorem total_sigma_geₚ : ∑ i, (g i).totalₚ b ≤ (sigma g).totalₚ b := by
  rw [total_sigmaₚ]
  exact le_add_of_nonneg_right (mul_nonneg
    (div_nonneg width_wall_nonneg (by norm_num))
    (SumAsymptotics.income_nonneg (fun _ => Nat.cast_nonneg _)))

theorem total_sigma_leₚ {r : ℝ} (hr : ∀ i, (g i).portLayout.rad ≤ r) :
    (sigma g).totalₚ b ≤ ∑ i, (g i).totalₚ b +
      (∑ i, (Fintype.card (A i) : ℝ)) * r * Real.log (Fintype.card I) := by
  rw [total_sigmaₚ, mul_comm _ r, mul_assoc r]
  have hr0 : 0 ≤ r := le_trans (PortLayout.rad_nonneg _) (hr (Classical.ofNonempty))
  apply add_le_add_right
  refine mul_le_mul ?_ (SumAsymptotics.income_le (fun i => Nat.cast_nonneg _))
    (SumAsymptotics.income_nonneg (fun _ => Nat.cast_nonneg _)) hr0
  rw [div_le_iff₀ (by norm_num), mul_comm]
  apply width_wall_le_twice hr0
  intro y hy
  obtain ⟨i,hi⟩ := (PortLayout.mem_tagSites ..).mp hy
  exact ((g i).portLayout.le_rad hi).trans (hr i)

end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeComparison
section

-- reuse private auxiliary estimate & fiber algebra:

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

/-!
# Volume and monotonicity for presentations

The estimates for one-parameter shears compare the total volumes of
positive primitive presentations.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
variable [HasFullValueGroup]
open Matrix Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume
private lemma log_two : Real.log 2 ≤ 1 :=
  (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

namespace Gen

lemma total_duet_boundsₚ (g : Gen X) (h : Gen Y) (b : ValuedVolumeData)
    {r : ℝ} (hg : g.portLayout.rad ≤ r) (h_radius : h.portLayout.rad ≤ r) :
    (g.duet h).totalₚ b ∈ Set.Icc (g.totalₚ b + h.totalₚ b)
      (g.totalₚ b + h.totalₚ b + Fintype.card (X ⊕ Y) * r * Real.log 2) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => ‹Fintype X›
    | true => ‹Fintype Y›
  have h₁ := total_sigma_geₚ (g.duetPart h) b
  have h₂ := total_sigma_leₚ (g.duetPart h) b (r := r) (by rintro (_|_); exact hg; exact h_radius)
  simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at h₁ h₂
  rw [duet, total_reindexₚ, add_comm (g.totalₚ b), Fintype.card_sum, add_comm (Fintype.card X), Nat.cast_add]

  exact ⟨h₁, h₂⟩

lemma total_le_costₚ (b : ValuedVolumeData) {g g' : Gen X} {M} {a : ℝ}
    (hc : ValuedColumnCost b.t g.portLayout g'.portLayout M a)
    (eq : g.mat = g'.mat * M) :
    g.totalₚ b ≤ g'.totalₚ b + Fintype.card X * (2 * a) := by
  refine (total_leₚ b eq hc.tpBank hc.op).trans ?_
  gcongr
  rw [mul_div_cancel₀ _ b.tpos.ne', two_mul]
  gcongr
  exact mul_le_of_le_one_right hc.nonneg log_two

end Gen

namespace PP
local instance (priority := 2000) (m : Bool → PortLayout) :
    Fintype (PortLayout.sigma m).port := (PortLayout.sigma m).fintype

variable (b : ValuedVolumeData)

private lemma proof_ppₚ (g : Gen X) : g.pp.totalₚ b = g.totalₚ b := by
  have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
  rw [totalₚ, Gen.total_emptyₚ (g.pp.cond), sub_zero]
  exact g.total_reindexₚ b (Equiv.emptySum Empty X)

private lemma proof_emptyₚ [IsEmpty X] (p : PP X) : p.totalₚ b = 0 :=
  sub_eq_zero.mpr (p.gen.total_reindexₚ b (Equiv.sumEmpty _ X).symm).symm

private lemma proof_wireₚ (y : ℝ) [Nonempty X] : (PP.wire y X).totalₚ b = 0 := by
  rw [wire, proof_ppₚ, Gen.total_wireₚ]

private lemma proof_reindexₚ (p : PP X) (e : X ≃ Y) :
    (p.reindex e).totalₚ b = p.totalₚ b :=
  congrArg (· - p.cond.totalₚ b)
    (p.gen.total_reindexₚ b ((Equiv.refl _).sumCongr e.symm))

private lemma proof_glₚ [DecidableEq X] (p : PP X)
    (M : Matrix X X ℂ) (h : Surj M) :
    (p.push M h).totalₚ b = p.totalₚ b + b.t * Real.log (ν M.det) := by
  simp only [totalₚ, push_cond]
  simp [push, Gen.total_pushₚ]
  abel

private lemma proof_shiftₚ [DecidableEq X] (p : PP X) (s : ℝ) :
    (p.shiftₚ b.t s).totalₚ b = p.totalₚ b + s * Fintype.card X := by
  rw [shiftₚ, proof_glₚ b, dilationₚ, det_smul, det_one, mul_one, map_pow, Real.log_pow,
    HasFullValueGroup.ν_exp, Real.log_exp,
    mul_comm _ (s / b.t), ← mul_assoc, mul_div_cancel₀ _ b.tpos.ne']

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume
private lemma flag_gen [DecidableEq X] (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).gen = p.fiber.cond := by
  unfold push Gen.push cond fiber Gen.rows
  dsimp
  congr 1
  ext (k|x) c <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume
private lemma overhead {m n r t a : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    m * r * Real.log 2 + m * (2 * (a + (2*r + t))) ≤ n * (100 * (r + t + a)) := by
  rw [mul_assoc, ← mul_add]
  apply (mul_le_mul_of_nonneg_left _ hm).trans
    (mul_le_mul_of_nonneg_right hmn (by positivity))
  linarith [mul_le_of_le_one_right hr log_two]


private lemma proof_fiberₚ [DecidableEq X] (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).totalₚ b + p.fiber.totalₚ b = p.totalₚ b := by
  have e : p.fiber.gen.totalₚ b = p.gen.totalₚ b := p.gen.total_reindexₚ b (Equiv.sumAssoc ..)
  rw [totalₚ, totalₚ, totalₚ, push_cond, flag_gen, e]
  abel

private lemma proof_sigmaₚ {I : Type} [Fintype I] [Nonempty I]
    {A : I → Type} [∀ i, Fintype (A i)] (p : ∀ i, PP (A i))
    {r : ℝ} (hr : ∀ i, (p i).portLayout.rad ≤ r) :
    |(sigma p).totalₚ b - ∑ i, (p i).totalₚ b| ≤
      (∑ i, (p i).size) * r * Real.log (Fintype.card I) := by
  have e : (sigma p).gen.totalₚ b = (Gen.sigma fun i => (p i).gen).totalₚ b :=
    Gen.total_reindexₚ _ b (Equiv.sigmaSumDistrib _ _).symm
  simp only [totalₚ, e, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm, abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (sub_nonneg.mpr
      (Gen.total_sigma_geₚ (fun i => (p i).cond) b))).trans
        (sub_le_iff_le_add'.mpr (Gen.total_sigma_leₚ _ b hr))
  · refine ((sub_le_self _ (sub_nonneg.mpr (Gen.total_sigma_geₚ _ b))).trans
      (sub_le_iff_le_add'.mpr (Gen.total_sigma_leₚ (fun i => (p i).cond) b hr))).trans ?_
    have hr0 : 0 ≤ r := (PortLayout.rad_nonneg _).trans (hr Classical.ofNonempty)
    have hl := Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := I)))
    gcongr
    rw [size_eq]
    simp

open Sail

set_option maxHeartbeats 900000 in
/-- The disk estimate. -/
private lemma disk_estₚ [DecidableEq X] {p q : PP X} {E} {a}
    (hc : ValuedColumnCost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    (p.gen.duet q.cond).totalₚ b ≤ (p.cond.duet q.gen).totalₚ b +
      Fintype.card (Rows p q) * (2 * (a + (2 * (p.portLayout.rad + q.portLayout.rad) + b.t))) := by
  rw [← Gen.total_reindexₚ _ _ (zeroReorder p q), ← family_zero]
  have h₀ : (family p q 0).totalₚ b ≤ (family p q 1).totalₚ b := by
    rcases isEmpty_or_nonempty (Rows p q) with he|he
    · simp [Gen.total_emptyₚ]
    unfold Gen.totalₚ
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine le_ciInf fun u => (Gen.vol_leₚ _ _ u).trans ?_
    unfold Gen.feeₚ
    gcongr
    · exact Gen.face_posₚ ..
    · rw [Gen.face_eqₚ, Gen.face_eqₚ]
      exact b.price.shear_zero_le_one p q (b.hub u)
  refine h₀.trans ?_
  obtain ⟨T, hT, hd, S, hs, eq⟩ := boundaryₚ p q b.tpos hc h (z := 1) (by simp)
  have k : ((family p q 1).push T hT).totalₚ b ≤ (tip p q).totalₚ b + _ :=
    Gen.total_le_costₚ b hs eq.symm
  rw [Gen.total_pushₚ, hd, Real.log_one, mul_zero, add_zero] at k
  exact k

private lemma proof_monoₚ [DecidableEq X] {p q : PP X} {E} {a}
    (hc : ValuedColumnCost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    p.totalₚ b ≤ q.totalₚ b + (p.size + q.size) *
      (100 * (p.portLayout.rad + q.portLayout.rad + b.t + a)) := by
  have hp := le_add_of_nonneg_right (a := p.portLayout.rad) q.portLayout.rad_nonneg
  have hq := le_add_of_nonneg_left (a := q.portLayout.rad) p.portLayout.rad_nonneg
  rw [totalₚ, totalₚ, sub_add_eq_add_sub, le_sub_iff_add_le, sub_add_eq_add_sub,
    sub_le_iff_le_add', ← add_assoc]
  calc
    _ ≤ _ := (Gen.total_duet_boundsₚ p.gen q.cond b hp hq).1
    _ ≤ _ := disk_estₚ b hc h
    _ ≤ _ := add_le_add (Gen.total_duet_boundsₚ p.cond q.gen b hp hq).2 le_rfl
    _ ≤ _ := by
      rw [add_assoc]
      apply add_le_add le_rfl
      refine overhead (Nat.cast_nonneg _) ?_
        (p.portLayout.rad_nonneg.trans hp) b.tpos.le hc.nonneg
      simp [size]

end PP

theorem ValuedVolumeLaws.sound : ValuedVolumeLaws where
  pp b := PP.proof_ppₚ b
  empty b := PP.proof_emptyₚ b
  wire b y _ := PP.proof_wireₚ b y
  reindex b := PP.proof_reindexₚ b
  gl b := PP.proof_glₚ b
  shift b := PP.proof_shiftₚ b
  fiber b := PP.proof_fiberₚ b
  sigma b := PP.proof_sigmaₚ b
  mono b := PP.proof_monoₚ b

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel.Presentation

theorem ValuedLatticeTheory.holds : ValuedLatticeTheory where
  sound := by
    intro νinst
    have hk := ValuedArrowLaws.sound
    have ht := ValuedVolumeLaws.sound
    exact ValuedLatticeLaws.of_totals

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
end
