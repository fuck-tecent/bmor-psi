import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.G01

-- Rectangles
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable [Fintype J]
def order (k : J → ℕ) := ∑ j, k j
def expand {d : ℕ} (k : J → Fin d) (j : J) := (k j).val
def rectangle (J : Type) [Fintype J] (d : ℕ) : Finset (J → ℕ) := by
  classical
  exact univ.image (expand (J:=J) (d:=d))
omit [Fintype J] in
theorem expand_inj {d : ℕ} : Function.Injective (expand (J:=J) (d:=d)) :=
  fun _ _ h => funext fun j => Fin.ext (congrFun h j)
theorem rect_iff {d : ℕ} {k : J → ℕ} : k ∈ rectangle J d ↔ ∀ j, k j<d := by
  classical
  rw [rectangle,mem_image]
  constructor
  · rintro ⟨w,_,rfl⟩
    exact fun j => (w j).isLt
  exact fun h => ⟨fun j => ⟨k j,h j⟩,mem_univ _,rfl⟩
theorem index_le (k : J → ℕ) (j : J) : k j ≤ order k :=
  single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (mem_univ j)
theorem rect_limit : Tendsto (rectangle J) atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ h _ e => rect_iff.mpr
    fun j => lt_of_lt_of_le (rect_iff.mp e j) h)
    (fun k => ⟨order k+1,rect_iff.mpr fun j => Nat.lt_succ_of_le (index_le k j)⟩)
theorem proper_order : Proper (order (J:=J)) :=
  fun n => ⟨rectangle J (n+1),fun k h =>
    rect_iff.mpr fun j => Nat.lt_succ_of_le ((index_le k j).trans h)⟩
variable {E : Type} [NormedAddCommGroup E]
theorem rect_sum [DecidableEq J] (f : (J → ℕ) → E) (d : ℕ) :
    ∑ k ∈ rectangle J d, f k = ∑ k : J → Fin d, f (expand k) := by
  classical
  rw [rectangle,sum_image expand_inj.injOn]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext
  simp
theorem ultra_series [IsUltrametricDist E] [CompleteSpace E]
    {t : ℝ} {w : I → ℕ} (h : Proper w) (u : 1 < t) {f : I → E}
    (e : ∀ i, ‖f i‖ ≤ (t⁻¹)^(w i)) : Summable f := by
  classical
  have p := zero_lt_one.trans u
  rw [summable_iff_vanishing_norm]
  intro ε a
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr p.le)
    (inv_lt_one_of_one_lt₀ u) |>.eventually (gt_mem_nhds a)).exists
  obtain ⟨s,b⟩ := h n
  refine ⟨s,fun r er => lt_of_le_of_lt (ultra_sum r _ (by positivity) ?_) hn⟩
  intro i hi
  have z : n < w i := lt_of_not_ge fun y => disjoint_left.mp er hi (b _ y)
  exact (e _).trans (pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ u).le z.le)
end R44
end
end

-- Transport
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable [Fintype J]
variable {p : ℕ}
structure Flow (I J : Type) (p : ℕ) where
  rule : ℕ → (J → ℕ) → Slot I I
  initial : ∀ i j, (rule 0 0).hit i j ↔ i=j
  join : ∀ m (a b : J → ℕ) i j, (rule (m+1) (fun r => a r+p*b r)).hit i j ↔
    ∃ k, (rule 1 a).hit i k ∧ (rule m b).hit k j
structure Transport (K I J : Type) [NontriviallyNormedField K] [Fintype J] (p : ℕ) where
  flow : Flow I J p
  S : Slope K I
  cost : ∀ a i j, (flow.rule 1 a).hit i j → 2*S.degree j ≤ S.degree i+2*order a
  C : (J → ℕ) → K
  estimate : ∀ a, ‖C a‖*S.rate^(2*order a) ≤ 1
namespace Transport
variable (D : Transport K I J p)
def part (a : J → ℕ) : Op K I :=
  (D.S.exists_move (D.flow.rule 1 a) (D.estimate a) (D.cost a)).choose
theorem spec (a : J → ℕ) : Moves D.S.U (D.flow.rule 1 a) (D.C a) (D.part a) ∧
    Tight (D.part a) ∧ ‖D.part a‖ ≤ (D.S.rate⁻¹)^order a :=
  (D.S.exists_move (D.flow.rule 1 a) (D.estimate a) (D.cost a)).choose_spec
def cut (d : ℕ) : Op K I := ∑ a ∈ rectangle J d, D.part a
def total : Op K I := ∑' a, D.part a
variable [IsUltrametricDist K]
theorem tight_cut (d : ℕ) : Tight (D.cut d) :=
  Tight.sum _ D.part (fun a _ => (D.spec a).2.1)
variable [CompleteSpace K]
theorem summable : Summable D.part := by
  have := box_ultra (K:=K) (I:=I)
  have := op_ultra (K:=K) (E:=Box K I)
  exact ultra_series proper_order D.S.big fun a => (D.spec a).2.2
theorem limit : Tendsto D.cut atTop (𝓝 D.total) :=
  D.summable.hasSum.comp rect_limit
theorem tight : Tight D.total := Tight.limit D.tight_cut D.limit
theorem approx : Approx D.total := D.tight.outer.approx
theorem read_sum (x : Box K I) (i : I) :
    HasSum (fun a => D.C a*(D.flow.rule 1 a).row i (D.S.U.get x)) (D.S.U.get (D.total x) i) := by
  have h := (D.S.U.read i).hasSum ((ContinuousLinearMap.apply K (Box K I) x).hasSum
    D.summable.hasSum)
  convert h using 1
  funext a
  exact ((D.spec a).1 x i).symm
  rfl
end Transport
end R44
end
end

-- SeriesBound
section
noncomputable section
namespace R41
open PowerSeries Finset
variable {K : Type} [NormedField K] [IsUltrametricDist K]
def Bound (f : K⟦X⟧) (a : ℝ) : Prop := ∀ n : ℕ, ‖coeff n f‖ ≤ a
variable {f g : K⟦X⟧} {a b d : ℝ}
omit [IsUltrametricDist K] in
theorem Bound.nonneg (h : Bound f a) : 0 ≤ a := (norm_nonneg _).trans (h 0)
omit [IsUltrametricDist K] in
theorem Bound.weaken (h : Bound f a) (k : a ≤ b) : Bound f b :=
  fun n => (h n).trans k
theorem Bound.add (h : Bound f a) (k : Bound g a) : Bound (f+g) a := by
  intro n
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h n) (k n))
theorem Bound.sub (h : Bound f a) (k : Bound g a) : Bound (f-g) a := by
  intro n
  rw [map_sub,sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h n) (by rw [norm_neg];exact k n))
theorem finite_norm {I : Type} (s : Finset I) (q : I → K) (ha : 0 ≤ a)
    (e : ∀ i ∈ s, ‖q i‖ ≤ a) : ‖∑ i ∈ s, q i‖ ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e i (mem_insert_self _ _))
      (ih (fun j hj => e j (mem_insert_of_mem hj))))
theorem Bound.sum {I : Type} (s : Finset I) (q : I → K⟦X⟧) (ha : 0 ≤ a)
    (e : ∀ i ∈ s, Bound (q i) a) : Bound (∑ i ∈ s, q i) a := by
  intro n
  rw [map_sum]
  exact finite_norm _ _ ha (fun i hi => e i hi n)
theorem Bound.mul (h : Bound f a) (k : Bound g b) : Bound (f*g) (a*b) := by
  intro n
  rw [coeff_mul]
  apply finite_norm _ _ (mul_nonneg h.nonneg k.nonneg)
  intro i _
  rw [norm_mul]
  exact mul_le_mul (h _) (k _) (norm_nonneg _) h.nonneg
omit [IsUltrametricDist K] in
theorem unit_bound : Bound (1 : K⟦X⟧) 1 := by
  intro n
  rw [coeff_one]
  split <;> simp
omit [IsUltrametricDist K] in
theorem arg_bound : Bound (X : K⟦X⟧) 1 := by
  intro n
  rw [coeff_X]
  split <;> simp
omit [IsUltrametricDist K] in
theorem const_bound (x : K) : Bound (C x) ‖x‖ := by
  intro n
  rw [coeff_C]
  split <;> simp
theorem Bound.pow (h : Bound f a) (n : ℕ) : Bound (f^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact unit_bound
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h
theorem Bound.pow_unit (h : Bound f 1) (n : ℕ) : Bound (f^n) 1 := by
  simpa only [one_pow] using h.pow n
theorem Bound.times (h : Bound f a) (k : Bound g 1) : Bound (f*g) a := by
  simpa only [mul_one] using h.mul k
theorem Bound.scale {x : K} (hf : Bound f a) (hx : ‖x‖ ≤ b) :
    Bound (f*C x) (a*b) := hf.mul ((const_bound x).weaken hx)
omit [IsUltrametricDist K] in
theorem Bound.nat (n : ℕ) : Bound (n:K⟦X⟧) ‖(n:K)‖ := by
  rw [← map_natCast (C (R:=K)) n]
  exact const_bound _
end R41
end
end

-- Binom
section
noncomputable section
namespace R41
open PowerSeries Finset
variable {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ}
variable {u v : K⟦X⟧} {a : ℝ}
theorem cast_le {n : ℕ} (h : p ∣ n) : ‖(n:K)‖ ≤ ‖(p:K)‖ := by
  obtain ⟨l,rfl⟩ := h
  rw [Nat.cast_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
theorem binom_remainder (hp : p.Prime) (hu : Bound u a) (ha : a ≤ 1) (hv : Bound v 1) :
    Bound ((u+v)^p - (v^p + u*v^(p-1)*(p:K⟦X⟧) + u^p)) (a^2*‖(p:K)‖) := by
  have e : (u+v)^p - (v^p + u*v^(p-1)*(p:K⟦X⟧) + u^p) =
      ∑ i ∈ Ico 2 p, u^i*v^(p-i)*(p.choose i:K⟦X⟧) := by
    rw [add_pow,Finset.sum_range_succ,← Finset.sum_range_add_sum_Ico _ hp.two_le,
      Finset.sum_range_succ,Finset.sum_range_one]
    simp only [pow_zero,Nat.sub_zero,one_mul,Nat.choose_zero_right,Nat.cast_one,mul_one,
      pow_one,Nat.choose_one_right,tsub_self,Nat.choose_self]
    ring
  rw [e]
  apply Bound.sum _ _ (by positivity)
  intro i hi
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
  have hi' := pow_le_pow_of_le_one hu.nonneg ha lo
  exact (((hu.pow i).weaken hi').times (hv.pow_unit _)).mul
    ((Bound.nat _).weaken (cast_le (hp.dvd_choose_self (by omega) up)))
theorem small_power (hp : p.Prime) (hu : Bound u a) (ha : a ≤ 1)
    (h : a^p = a*‖(p:K)‖) (hv : Bound v 1) :
    Bound ((v+u)^p-v^p) (a*‖(p:K)‖) := by
  have i := (binom_remainder hp hu ha hv).weaken
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one hu.nonneg ha (by decide : 2 ≠ 0))
      (norm_nonneg _))
  have j := (hu.times (hv.pow_unit (p-1))).mul (Bound.nat (K:=K) p)
  have k := (hu.pow p).weaken h.le
  rw [add_comm v u,show (u+v)^p-v^p =
    ((u+v)^p-(v^p + u*v^(p-1)*(p:K⟦X⟧)+u^p))+(u*v^(p-1)*(p:K⟦X⟧)+u^p) by ring]
  exact i.add (j.add k)
end R41
end
end

-- Recover
section
noncomputable section
namespace R41
open PowerSeries Finset
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {f g : K⟦X⟧} {p n : ℕ} {a : ℝ}
omit [IsUltrametricDist K] in
theorem first_nonzero (f : K⟦X⟧) (h : ∀ i < n, coeff i g = 0) :
    coeff n (f*g) = constantCoeff f * coeff n g := by
  rw [coeff_mul,Finset.sum_eq_single (0,n),coeff_zero_eq_constantCoeff_apply]
  · intro b hb e
    rw [Finset.mem_antidiagonal] at hb
    have hn : b.2 < n := by
      by_contra! hk
      exact e (Prod.ext (by omega) (by omega))
    rw [h b.2 hn,mul_zero]
  simp
omit [IsUltrametricDist K] in
theorem initial_power (p : ℕ) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (h : ∀ i < n, coeff i f = coeff i g) :
    coeff n (f^p - g^p) = (p:K)*coeff n (f-g) := by
  rw [← geom_sum₂_mul,first_nonzero]
  · simp only [map_sum,map_mul,map_pow,hf,hg,one_pow,mul_one,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
  intro i hi
  rw [map_sub,h i hi,sub_self]
theorem recover_bound [CharZero K] (hp : p.Prime) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (v : Bound g 1) (ha : 0 ≤ a) (small : a ≤ 1)
    (eq : a^p = a*‖(p:K)‖) (e : Bound (f^p-g^p) (a*‖(p:K)‖)) : Bound (f-g) a := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,coeff_zero_eq_constantCoeff_apply,map_sub,hf,hg,sub_self,norm_zero]
      exact ha
    let h : K⟦X⟧ := PowerSeries.mk (fun i => if i < n then coeff i (f-g) else 0)
    have mh : Bound h a := by
      intro i
      rw [show coeff i h = if i < n then coeff i (f-g) else 0 from coeff_mk _ _]
      split
      · exact ih i (by assumption)
      rw [norm_zero]
      exact ha
    have same (i : ℕ) (hi : i < n) : coeff i f = coeff i (g+h) := by
      simp only [h,map_add,coeff_mk,ite_eq_left hi,map_sub]
      ring
    have init : constantCoeff (g+h) = 1 := by
      have k := same 0 (by omega)
      rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,hf] at k
      exact k.symm
    have hpow := e.sub (small_power hp mh small eq v) n
    rw [sub_sub_sub_cancel_right,initial_power p hf init same,norm_mul] at hpow
    have endpt : coeff n (f-(g+h)) = coeff n (f-g) := by simp [h]
    rw [endpt,mul_comm a] at hpow
    exact le_of_mul_le_mul_left hpow (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
end R41
end
end

-- FormalExp
section
noncomputable section
namespace R41
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K]
def ed (x : K) := rescale x (PowerSeries.exp K)
def theta (p : ℕ) [hp : Fact p.Prime] (π : K) :=
  ed π * expand p hp.out.ne_zero (ed (-π))
theorem ed_coeff (x : K) (n : ℕ) : coeff n (ed x) = x^n/(n.factorial:K) := by
  rw [ed,coeff_rescale,coeff_exp,map_div₀,map_one,map_natCast,one_div,div_eq_mul_inv]
theorem ed_const (x : K) : constantCoeff (ed x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,ed_coeff]
  simp
theorem ed_one (x : K) : coeff 1 (ed x) = x := by
  rw [ed_coeff];simp
theorem ed_pow (x : K) (n : ℕ) : (ed x)^n = ed ((n:K)*x) := by
  rw [ed,← map_pow,exp_pow_eq_rescale_exp,rescale_rescale,ed]
theorem ed_add (x y : K) : ed x * ed y = ed (x+y) :=
  exp_mul_exp_eq_exp_add _ _
omit [CharZero K] in
theorem rescale_expand {p : ℕ} (h : p ≠ 0) (x : K) (f : K⟦X⟧) :
    rescale x (expand p h f) = expand p h (rescale (x^p) f) := by
  ext n
  rw [coeff_rescale]
  by_cases hn : p ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [coeff_expand_mul,coeff_expand_mul,coeff_rescale,pow_mul]
  rw [coeff_expand_of_not_dvd p h _ hn,coeff_expand_of_not_dvd p h _ hn,mul_zero]
variable {p : ℕ} [hp : Fact p.Prime]
theorem theta_const (π : K) : constantCoeff (theta p π) = 1 := by
  rw [theta,map_mul,constantCoeff_expand,ed_const,ed_const,mul_one]
theorem theta_one (π : K) : coeff 1 (theta p π) = π := by
  rw [theta,coeff_one_mul]
  have h : ¬ p ∣ 1 := mt Nat.dvd_one.mp hp.out.ne_one
  rw [coeff_expand_of_not_dvd p hp.out.ne_zero _ h,constantCoeff_expand,ed_const,
    ed_const,ed_one,mul_one,mul_one,add_zero]
theorem theta_pow (π : K) (r : K) (hπ : π^(p-1) = -(p:K)) :
    (rescale r (theta p π))^p = ed ((p:K)*(π*r)) *
      expand p hp.out.ne_zero (ed ((π*r)^p)) := by
  rw [theta,map_mul,rescale_expand,mul_pow]
  have e : ∀ b d : K, rescale b (ed d) = ed (d*b) := by
    intro b d
    rw [ed,rescale_rescale,ed]
  rw [e,e,← map_pow,ed_pow,ed_pow]
  have t : (π*r)^p = (p:K)*(-π*r^p) := by
    rw [mul_pow]
    have step : π^p = π^(p-1)*π := by rw [← pow_succ,Nat.sub_add_cancel hp.out.pos]
    rw [step,hπ];ring
  rw [t]
omit [CharZero K] [Fact p.Prime] in
theorem Bound.expandBound {f : K⟦X⟧} {a : ℝ} (h : Bound f a) (e : p ≠ 0) :
    Bound (expand p e f) a := by
  intro n
  by_cases hn : p ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [coeff_expand_mul]
    exact h m
  rw [coeff_expand_of_not_dvd _ _ _ hn,norm_zero]
  exact h.nonneg
end R41
end
end

-- Tail
section
noncomputable section
namespace R41
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x y : K} {a b w : ℝ}
def FactBound (K : Type) [NormedField K] (w : ℝ) :=
  ∀ n : ℕ, ‖(n.factorial:K)⁻¹‖ ≤ (w⁻¹)^n
omit [IsUltrametricDist K] in
theorem ed_bound (s : FactBound K w) (x : K) (n : ℕ) :
    ‖coeff n (ed x)‖ ≤ (‖x‖/w)^n := by
  rw [ed_coeff,div_eq_mul_inv,div_eq_mul_inv,norm_mul,norm_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (s n) (by positivity)
omit [IsUltrametricDist K] in
theorem ed_tail (s : FactBound K w) (hw : 0 < w)
    (h : ‖x‖/w ≤ 1) (l : (‖x‖/w)^2 ≤ a) :
    Bound (ed x - (1+C x*X)) a := by
  have h0 := (sq_nonneg _).trans l
  intro n
  match n with
  | 0 =>
    rw [coeff_zero_eq_constantCoeff_apply,map_sub,map_add,map_mul,constantCoeff_X,
      mul_zero,add_zero,constantCoeff_one,ed_const,sub_self,norm_zero]
    exact h0
  | 1 =>
    rw [map_sub,map_add,coeff_one,ed_one,coeff_C_mul,coeff_one_X,ite_eq_right (by decide),
      mul_one,zero_add,sub_self,norm_zero]
    exact h0
  | n+2 =>
    rw [map_sub,map_add,coeff_one,coeff_C_mul,coeff_X,ite_eq_right (by omega),
      ite_eq_right (by omega),mul_zero,zero_add,sub_zero]
    exact (ed_bound s x (n+2)).trans
      ((pow_le_pow_of_le_one (by positivity) h (by omega : 2 ≤ n+2)).trans l)
omit [CharZero K] in
theorem constX (x : K) : Bound (C x*X) ‖x‖ := (const_bound x).times arg_bound
omit [CharZero K] in
theorem approx_mul {f g u v : K⟦X⟧}
    (h : Bound (f-(1+u)) a) (k : Bound (g-(1+v)) a)
    (ha : a ≤ 1) (hu : Bound u 1) (hv : Bound v 1) (cross : Bound (u*v) a) :
    Bound (f*g - (1+u+v)) a := by
  have g1 : Bound g 1 := by
    have r := (k.weaken ha).add (unit_bound.add hv)
    rwa [sub_add_cancel] at r
  have A := h.times g1
  have B := k.times (unit_bound.add hu)
  have r := (A.add B).add cross
  rw [show f*g - (1+u+v) = (f-(1+u))*g+(g-(1+v))*(1+u)+u*v by ring]
  exact r
theorem approx_ed (s : FactBound K w) (hw : 0 < w) (hw1 : w ≤ 1)
    (e : p ≠ 0) (ha1 : a ≤ 1)
    (l : (‖x‖/w)^2 ≤ a) (r : (‖y‖/w)^2 ≤ a) (cross : ‖x‖*‖y‖ ≤ a) :
    Bound (ed x*expand p e (ed y) - (1+C x*X+C y*X^p)) a := by
  have small {d : K} (h : (‖d‖/w)^2 ≤ a) : ‖d‖/w ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow];exact h.trans ha1) zero_le_one
  have less {d : K} (h : (‖d‖/w)^2 ≤ a) : ‖d‖ ≤ 1 :=
    ((div_le_one hw).mp (small h)).trans hw1
  have hh := (ed_tail s hw (small r) r).expandBound e
  rw [map_sub,map_add,map_one,map_mul,expand_C,expand_X] at hh
  have bb := (const_bound y).times ((arg_bound (K:=K)).pow_unit p)
  exact approx_mul (ed_tail s hw (small l) l) hh ha1
    ((constX _).weaken (less l)) (bb.weaken (less r)) (((constX _).mul bb).weaken cross)
end R41
end
end

-- PadicScale
section
noncomputable section
namespace R40.PAdic
variable (p : ℕ) [hp : Fact p.Prime]
theorem cp_nat (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]),norm_algebraMap,norm_one,mul_one]
theorem cp_pow {n : ℕ} (h : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = ((p:ℝ)^multiplicity p n)⁻¹ := by
  rw [cp_nat,Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast h),Padic.valuation_natCast,
    zpow_neg,zpow_natCast]
theorem cp_unit {n : ℕ} (h : 0 < n) (hn : n < p) :
    ‖(n : ℂ_[p])‖ = 1 := by
  rw [cp_pow p h.ne',multiplicity_eq_zero_of_not_dvd
    (show ¬p ∣ n from fun d => hn.not_ge (Nat.le_of_dvd h d)),pow_zero,inv_one]
theorem cp_norm : ‖(p : ℂ_[p])‖ = (p:ℝ)⁻¹ := by
  rw [cp_pow p hp.out.ne_zero,Nat.Prime.multiplicity_self,pow_one]
structure Scale where
  z : ℂ_[p]
  eq : z^(24*(p-1)) = -(p:ℂ_[p])
def chooseScale : Scale p := by
  have pos := hp.out.one_lt
  have h := IsAlgClosed.exists_pow_nat_eq (-(p:ℂ_[p])) (show 0 < 24*(p-1) by omega)
  exact ⟨h.choose,h.choose_spec⟩
variable {p}
namespace Scale
variable (D : Scale p)
def t := ‖D.z⁻¹‖
def pi := D.z^24
def c := D.pi⁻¹
theorem z_ne : D.z ≠ 0 := by
  intro h
  have g := D.eq
  have he := hp.out.one_lt
  rw [h,zero_pow (by omega),eq_comm,neg_eq_zero] at g
  exact hp.out.ne_zero (by exact_mod_cast g)
theorem pi_ne : D.pi ≠ 0 := pow_ne_zero _ D.z_ne
theorem c_ne : D.c ≠ 0 := inv_ne_zero D.pi_ne
theorem pi_root : D.pi^(p-1) = -(p:ℂ_[p]) := by rw [pi,← pow_mul,D.eq]
theorem c_norm : ‖D.c‖ = D.t^24 := by rw [c,pi,t,← inv_pow,norm_pow]
theorem scale_eq : D.t^(24*(p-1)) = (p:ℝ) := by
  rw [t,← norm_pow,inv_pow,D.eq,norm_inv,norm_neg,cp_norm,inv_inv]
theorem gt : 1 < D.t := by
  by_contra! h
  have e := pow_le_one₀ (norm_nonneg D.z⁻¹) h (n:=24*(p-1))
  change D.t^(24*(p-1)) ≤ 1 at e
  rw [D.scale_eq] at e
  exact hp.out.one_lt.not_ge (by exact_mod_cast e)
theorem pos : 0 < D.t := zero_lt_one.trans D.gt
end Scale
end R40.PAdic
end
end

-- Loss
section
namespace R40.PAdic
variable (p : ℕ) [hp : Fact p.Prime]
noncomputable def loss (p n : ℕ) := n - (p-1)*multiplicity p n.factorial
theorem cost_lower (n : ℕ) : (p-1)*multiplicity p n.factorial ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  exact (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p h.ne').le
theorem cost_upper (n : ℕ) : loss p n ≤ n / p + (p-1) := by
  have h := multiplicity_factorial_mul (p:=p) (n/p)
  rw [multiplicity_mul_div_factorial] at h
  have lower : n/p ≤ multiplicity p n.factorial := by omega
  have e := Nat.mul_le_mul_left (p-1) lower
  have he : p * (n/p) = (p-1)*(n/p)+n/p := by
    rw [← Nat.succ_mul, show (p-1).succ=p by have h0:=hp.out.pos;omega]
  have r := Nat.div_add_mod n p
  rw [he] at r
  have s := Nat.mod_lt n hp.out.pos
  apply Nat.sub_le_iff_le_add.mpr
  calc
    n = (p-1)*(n/p)+n/p+n % p := r.symm
    _ ≤ (p-1)*multiplicity p n.factorial+n/p+(p-1) :=
      Nat.add_le_add (Nat.add_le_add_right e _) (Nat.le_pred_of_lt s)
    _ = _ := by rw [Nat.add_assoc, Nat.add_comm ((p-1)*multiplicity p n.factorial)]
theorem cost_rate (n L : ℕ) (h : L ≤ p) : L * loss p n ≤ n + L*(p-1) := by
  have d := Nat.mul_le_mul_right (n/p) h
  have ht := Nat.div_add_mod n p
  have e := Nat.mul_le_mul_left L (cost_upper p n)
  rw [Nat.mul_add] at e
  omega
theorem gauss_rate (n : ℕ) (hp' : 48 ≤ p) :
    24 * loss p (2*n) ≤ n + 24*(p-1) ∧ 24 * loss p n ≤ n + 24*(p-1) := by
  have e := cost_rate p (2*n) 48 hp'
  exact ⟨by omega,cost_rate p n 24 (by omega)⟩
end R40.PAdic
end

-- Gaussian
section
noncomputable section
namespace R40.PAdic.Scale
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
def basis (n : ℕ) := D.c^n * (n.factorial : ℂ_[p])
def gauss (j : ℕ) := ((-4:ℂ_[p])^j)⁻¹ * D.basis (2*j) / D.basis j
def odd (j : ℕ) := (-2*D.pi)*D.gauss (j+1)
theorem basis_ne (n : ℕ) : D.basis n ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ D.c_ne) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
theorem gauss_ne (j : ℕ) : D.gauss j ≠ 0 := by
  exact div_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _
    (neg_ne_zero.mpr (by norm_num : (4:ℂ_[p]) ≠ 0)))) (D.basis_ne _)) (D.basis_ne j)
theorem odd_ne (j : ℕ) : D.odd j ≠ 0 :=
  mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) D.pi_ne) (D.gauss_ne _)
theorem gauss_zero : D.gauss 0 = 1 := by simp [gauss,basis]
theorem basis_succ (n : ℕ) : D.basis (n+1) = D.c*((n:ℂ_[p])+1)*D.basis n := by
  rw [basis,basis,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  ring
theorem odd_eq (j : ℕ) : D.odd j = (2*(j:ℂ_[p])+1)*D.gauss j := by
  rw [odd,gauss,gauss,show 2*(j+1)=2*j+1+1 by omega,pow_succ,
    D.basis_succ (2*j+1),D.basis_succ (2*j),D.basis_succ j,Nat.cast_succ,
    Nat.cast_mul,Nat.cast_ofNat,c]
  have e := D.pi_ne
  have f := D.basis_ne j
  have a : (j:ℂ_[p])+1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  field_simp
  ring
theorem basis_norm (n : ℕ) :
    ‖D.basis n‖ = D.t^(24*loss p n) := by
  have pos := hp.out.pos
  rw [basis,norm_mul,norm_pow,D.c_norm,cp_pow p (Nat.factorial_ne_zero n),
    ← div_eq_mul_inv,div_eq_iff (by positivity),← D.scale_eq,← pow_mul,← pow_mul,
    ← pow_add]
  have u : loss p n + (p-1)*multiplicity p n.factorial = n :=
    Nat.sub_add_cancel (cost_lower p n)
  rw [Nat.mul_assoc 24 (p-1),← Nat.mul_add,u]
theorem gauss_norm (large : 48 ≤ p) (n : ℕ) :
    ‖D.gauss n‖ ≤ D.t^(n+24*(p-1)) ∧ ‖(D.gauss n)⁻¹‖ ≤ D.t^(n+24*(p-1)) := by
  have e : ‖(4:ℂ_[p])‖ = 1 := by
    simpa using cp_unit p (n:=4) (by decide) (by omega)
  rw [gauss,norm_inv,norm_div,norm_mul,norm_inv,norm_pow,norm_neg,e,one_pow,inv_one,one_mul,
    D.basis_norm,D.basis_norm,inv_div]
  obtain ⟨a,b⟩ := gauss_rate p n large
  constructor
  · exact (div_le_self (pow_nonneg D.pos.le _) (one_le_pow₀ D.gt.le)).trans
      (pow_le_pow_right₀ D.gt.le a)
  exact (div_le_self (pow_nonneg D.pos.le _) (one_le_pow₀ D.gt.le)).trans
    (pow_le_pow_right₀ D.gt.le b)
theorem odd_norm (large : 48 ≤ p) (n : ℕ) :
    ‖D.odd n‖ ≤ D.t^(n+24*p+1) ∧ ‖(D.odd n)⁻¹‖ ≤ D.t^(n+24*p+1) := by
  have e : ‖(2:ℂ_[p])‖ = 1 := by
    simpa using cp_unit p (n:=2) (by decide) (by omega)
  have f : ‖D.pi‖⁻¹ = D.t^24 := by rw [← norm_inv];exact D.c_norm
  obtain ⟨u,v⟩ := D.gauss_norm large (n+1)
  constructor
  · rw [odd_eq,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    · exact (D.gauss_norm large n).1.trans (pow_le_pow_right₀ D.gt.le (by omega))
    rw [← Nat.cast_ofNat (R:=ℂ_[p]) (n:=2),← Nat.cast_mul,← Nat.cast_one,← Nat.cast_add]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  rw [odd,norm_inv,norm_mul,norm_mul,norm_neg,e,one_mul,mul_inv,f,← norm_inv]
  exact (mul_le_mul_of_nonneg_left v (pow_nonneg D.pos.le 24)).trans
    (by rw [← pow_add];exact pow_le_pow_right₀ D.gt.le (by omega))
end R40.PAdic.Scale
end
end

-- DworkScale
section
noncomputable section
namespace R41
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] {p : ℕ}
variable {b : K} {w : ℝ}
omit [CharZero K] in
theorem binom_at_X (hp : p.Prime) (hb : ‖b‖ ≤ 1) (hs : ‖b‖^2 ≤ w) :
    Bound ((1+C b*X)^p - (1+C ((p:K)*b)*X+C (b^p)*X^p)) (w*‖(p:K)‖) := by
  have h := (binom_remainder hp (constX b) hb unit_bound).weaken
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  rw [one_pow,one_pow,mul_one,mul_pow,← map_pow,add_comm (C b*X) 1] at h
  rw [map_mul,map_natCast,mul_assoc,mul_comm (p:K⟦X⟧)]
  exact h
theorem close_theta [hp : Fact p.Prime] {π r : K} (eq : π^(p-1) = -(p:K))
    (s : FactBound K w) (hw : 0 < w) (hw1 : w ≤ 1) (wp : w^p = w*‖(p:K)‖)
    (hb : ‖π*r‖ ≤ 1) (hs : ‖π*r‖^2 ≤ w)
    (l : (‖(p:K)*(π*r)‖/w)^2 ≤ w^p) (k : (‖(π*r)^p‖/w)^2 ≤ w^p) :
    Bound (rescale r (theta p π)-(1+C (π*r)*X)) w := by
  have cr : ‖(p:K)*(π*r)‖*‖(π*r)^p‖ ≤ w^p := by
    rw [norm_mul,norm_pow,wp,mul_comm w,mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hs) (norm_nonneg _)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hb hp.out.ne_zero)
      (norm_nonneg _)
  have h := approx_ed s hw hw1 hp.out.ne_zero (pow_le_one₀ hw.le hw1) l k cr
  rw [wp] at h
  have t := h.sub (binom_at_X hp.out hb hs)
  rw [sub_sub_sub_cancel_right,← theta_pow π r eq] at t
  refine recover_bound hp.out ?_ ?_ (unit_bound.add ((constX _).weaken hb)) hw.le hw1 wp t
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,theta_const]
  rw [map_add,map_mul,constantCoeff_one,constantCoeff_X,mul_zero,add_zero]
end R41
namespace R40.PAdic.Scale
open R41 PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
def small := ‖D.z‖
def radius := (D.z⁻¹)^6
def w := ‖D.pi‖
theorem small_pos : 0 < D.small := norm_pos_iff.mpr D.z_ne
theorem small_lt : D.small < 1 := by
  have h := D.gt
  rw [t,norm_inv,one_lt_inv₀ (norm_pos_iff.mpr D.z_ne)] at h
  exact h
theorem w_eq : D.w = D.small^24 := norm_pow _ _
theorem w_pos : 0 < D.w := norm_pos_iff.mpr D.pi_ne
theorem w_lt : D.w < 1 := by
  rw [w_eq]
  exact pow_lt_one₀ D.small_pos.le D.small_lt (by decide)
theorem norm_p : ‖(p:ℂ_[p])‖ = D.w^(p-1) := by
  rw [w,← norm_pow,D.pi_root,norm_neg]
theorem norm_p_mul : D.w^p = D.w*‖(p:ℂ_[p])‖ := by
  rw [D.norm_p,mul_comm,← pow_succ,Nat.sub_add_cancel hp.out.pos]
theorem factor_norm : FactBound ℂ_[p] D.w := by
  intro n
  rw [norm_inv,cp_pow p (Nat.factorial_ne_zero n),inv_inv,w,← norm_inv]
  change _ ≤ ‖D.c‖^n
  rw [D.c_norm,← D.scale_eq,← pow_mul,← pow_mul,Nat.mul_assoc]
  exact pow_le_pow_right₀ D.gt.le (Nat.mul_le_mul_left 24 (cost_lower p n))
theorem b_norm : ‖D.pi*D.radius‖ = D.small^18 := by
  have h : D.pi*D.radius=D.z^18 := by
    rw [pi,radius,inv_pow,show D.z^24=D.z^18*D.z^6 by rw [← pow_add],
      mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ D.z_ne),mul_one]
  rw [h,norm_pow]
  rfl
theorem first_error (large : 5 ≤ p) :
    (‖(p:ℂ_[p])*(D.pi*D.radius)‖/D.w)^2 ≤ D.w^p := by
  have pos := D.w_pos
  rw [norm_mul,D.norm_p,D.b_norm,div_pow,div_le_iff₀ (by positivity),w_eq,
    ← pow_mul,← pow_add,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  exact pow_le_pow_of_le_one D.small_pos.le D.small_lt.le (by omega)
theorem second_error (large : 5 ≤ p) :
    (‖(D.pi*D.radius)^p‖/D.w)^2 ≤ D.w^p := by
  have pos := D.w_pos
  rw [norm_pow,D.b_norm,div_pow,div_le_iff₀ (by positivity),w_eq,
    ← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  exact pow_le_pow_of_le_one D.small_pos.le D.small_lt.le (by omega)
theorem theta_norm (large : 5 ≤ p) :
    Bound (rescale D.radius (theta p D.pi)-(1+C (D.pi*D.radius)*X)) D.w := by
  apply close_theta D.pi_root D.factor_norm D.w_pos D.w_lt.le D.norm_p_mul _ _
    (D.first_error large) (D.second_error large)
  · rw [D.b_norm]
    exact pow_le_one₀ D.small_pos.le D.small_lt.le
  rw [D.b_norm,← pow_mul,D.w_eq]
  exact pow_le_pow_of_le_one D.small_pos.le D.small_lt.le (by decide)
theorem split_bound (large : 5 ≤ p) {n : ℕ} (hn : 2 ≤ n) :
    ‖coeff n (theta p D.pi)‖ * D.t^(6*n+24) ≤ 1 := by
  have h := D.theta_norm large n
  rw [map_sub,coeff_rescale,map_add,coeff_one,coeff_C_mul,coeff_X,
    ite_eq_right (by omega),ite_eq_right (by omega),mul_zero,add_zero,sub_zero,norm_mul,
    norm_pow,radius,norm_pow,← pow_mul,mul_comm] at h
  rw [pow_add,← mul_assoc,← D.c_norm,c,norm_inv]
  exact (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr D.w_pos.le)).trans
    (le_of_eq (mul_inv_cancel₀ D.w_pos.ne'))
end R40.PAdic.Scale
end
end

-- Eighth
section
noncomputable section
namespace R44
open Finset Filter Topology R42
open R40.PAdic R41 PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
variable {I J : Type} [Fintype J]
def eighth := (IsAlgClosed.exists_pow_nat_eq (D.z⁻¹) (show 0 < 8 by decide)).choose
def base := ‖eighth D‖
theorem eighth_power : eighth D ^ 8 = D.z⁻¹ :=
  (IsAlgClosed.exists_pow_nat_eq (D.z⁻¹) (show 0 < 8 by decide)).choose_spec
theorem base_power : base D ^ 8 = D.t := by
  rw [base,← norm_pow,eighth_power,Scale.t]
theorem base_large : 1 < base D := by
  by_contra! h
  have t := pow_le_one₀ (norm_nonneg (eighth D)) h (n:=8)
  rw [← show base D=‖eighth D‖ from rfl,base_power] at t
  exact D.gt.not_ge t
theorem base_pos : 0 < base D := zero_lt_one.trans (base_large D)
def digit (n : ℕ) := coeff n (theta p D.pi)
def piece (a : J → ℕ) := ∏ j, digit D (a j)
theorem digit_zero : digit D 0=1 := by
  rw [digit,coeff_zero_eq_constantCoeff_apply,theta_const]
theorem digit_one : digit D 1=D.pi := theta_one _
theorem digit_bound (large : 5 ≤ p) (n : ℕ) :
    ‖digit D n‖*base D^(2*n) ≤ 1 := by
  rcases n with _|(_|n)
  · simp only [digit_zero,norm_one,mul_zero,pow_zero,mul_one,le_refl]
  · rw [digit_one]
    apply le_trans _ (le_of_eq (show ‖D.pi‖*base D^(8*24) = 1 by
      rw [pow_mul,base_power,← D.c_norm,Scale.c,norm_inv,mul_inv_cancel₀
        (norm_pos_iff.mpr D.pi_ne).ne']))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_large D).le (by decide)) (norm_nonneg _)
  have h := D.split_bound large (n:=n+2) (by omega)
  rw [← base_power,← pow_mul] at h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_large D).le (by omega))
    (norm_nonneg _)).trans h
theorem piece_bound (large : 5 ≤ p) (a : J → ℕ) :
    ‖piece D a‖*base D^(2*order a) ≤ 1 := by
  rw [piece,norm_prod,order,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib]
  have h := base_pos D
  exact Finset.prod_le_one₀ (fun _ _ => by positivity) (fun j _ => digit_bound D large (a j))
end R44
end
end

-- Digits
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable [Fintype J]
variable {p : ℕ}
variable {m d : ℕ}
abbrev Word (J : Type) (d m : ℕ) := Fin m → J → Fin d
def collect (p : ℕ) (x : Word J d m) (j : J) :=
  ∑ i : Fin m, p^i.val*(x i j).val
omit [Fintype J] in
theorem succ_collect (x : Word J d (m+1)) :
    collect p x = fun j => expand (x 0) j + p*collect p (Fin.tail x) j := by
  funext j
  rw [collect,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,collect,Finset.mul_sum]
  simp only [Fin.val_succ,pow_succ',mul_assoc,expand,Fin.tail_def]
namespace Transport
variable (D : Transport K I J p)
def factor (x : Word J d m) := ∏ i : Fin m, D.C (expand (x i))
def shift {d : ℕ} : {m : ℕ} → Word J d m → Op K I
  | 0,_ => 1
  | _+1,x => D.part (expand (x 0))*shift (Fin.tail x)
theorem action (x : Word J d m) :
    Moves D.S.U (D.flow.rule m (collect p x)) (D.factor x) (D.shift x) := by
  induction m with
  | zero =>
    have z : collect p x=0 := by funext j;simp [collect]
    rw [z]
    intro y i
    have b := (D.flow.initial i i).mpr rfl
    rw [(D.flow.rule _ _).get b,factor,prod_of_isEmpty,one_mul,shift,one_apply_eq_self]
  | succ m ih =>
    have f : D.factor x = D.C (expand (x 0))*D.factor (Fin.tail x) := by
      rw [factor,Fin.prod_univ_succ]
      rfl
    rw [shift,f,succ_collect]
    exact (D.spec _).1.mul (ih _) (D.flow.join _ _ _)
theorem words [DecidableEq J] (d m : ℕ) :
    D.cut d ^ m = ∑ x : Word J d m, D.shift x := by
  induction m with
  | zero => rw [pow_zero,Fintype.sum_unique,shift]
  | succ m ih =>
    rw [pow_succ',ih,cut,rect_sum,Finset.sum_mul,← (Fin.consEquiv
      (fun _ : Fin (m+1) => J → Fin d)).sum_comp (fun x => D.shift x),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    rw [Fin.consEquiv_apply,shift,Fin.cons_zero,Fin.tail_cons]
end Transport
end R44
end
end

-- Masks
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
def Pull (T : Op K I) (σ : I ≃ I) (c : I → K) :=
  ∀ (x : Box K I) (i : I), T x i=c i*x (σ i)
theorem exists_pull (σ : I ≃ I) {c : I → K} (b : ∀ i, ‖c i‖ ≤ 1) :
    ∃ T : Op K I, Pull T σ c := by
  let f (i : I) := c i • atRow (K:=K) (σ i)
  have q (x : Box K I) (i : I) : ‖f i x‖ ≤ 1*‖x‖ := by
    change ‖c i*x (σ i)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (b i) (at_most _ _) (norm_nonneg _) zero_le_one
  exact ⟨create f zero_le_one q,fun _ _ => rfl⟩
variable {T S : Op K I} {σ τ : I ≃ I} {c a : I → K}
theorem Pull.mul (h : Pull T σ c) (g : Pull S τ a) :
    Pull (T*S) (σ.trans τ) (fun i => c i*a (σ i)) := by
  intro x i
  rw [mul_apply_eq_comp,h,g,mul_assoc]
  rfl
theorem Pull.power (h : Pull T (Equiv.refl _) c) (n : ℕ) :
    Pull (T^n) (Equiv.refl _) (fun i => c i^n) := by
  induction n with
  | zero => intro x i;simp only [pow_zero,one_apply_eq_self,one_mul,Equiv.refl_apply]
  | succ n ih => simp only [pow_succ];exact ih.mul h
theorem Pull.tight (h : Pull T σ c) (u : ∀ i, ‖c i‖ ≤ 1) (g : Tight S) : Tight (T*S) := by
  classical
  intro ε e
  obtain ⟨s,b⟩ := g ε e
  refine ⟨s ∪ s.image σ.symm,fun x i y => ?_⟩
  rw [mul_apply_eq_comp,h,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (u _)).trans
  apply b
  intro hi j hj
  exact y (mem_union_right _ (mem_image.mpr ⟨_,hi,σ.symm_apply_apply _⟩)) j (mem_union_left _ hj)
theorem Pull.outer (h : Pull T σ c) (u : ∀ i, ‖c i‖ ≤ 1) (g : Tail S) : Tail (T*S) := by
  classical
  intro ε e
  obtain ⟨s,b⟩ := g ε e
  refine ⟨s.image σ.symm,fun i hi x => ?_⟩
  rw [mul_apply_eq_comp,h,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (u _)).trans
  exact b _ (fun y => hi (mem_image.mpr ⟨_,y,σ.symm_apply_apply _⟩)) _
end R44
end
end

-- TraceClosure
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
variable {T S : E →L[K] E} {a b : K}
theorem trace_add (h : Traced T a) (g : Traced S b) : Traced (T+S) (a+b) := by
  obtain ⟨A,r,l,u,e⟩ := h
  obtain ⟨B,s,m,v,w⟩ := g
  exact ⟨_,_,l.add m,u.add v,fun i => record_add (e i) (w i)⟩
theorem trace_scale (h : Traced T a) (c : K) : Traced (c • T) (c*a) := by
  obtain ⟨A,r,l,u,e⟩ := h
  exact ⟨_,_,l.const_smul c,u.const_mul c,fun i => record_scale (e i) c⟩
theorem trace_sum (s : Finset I) (A : I → E →L[K] E) (u : I → K)
    (h : ∀ i ∈ s, Traced (A i) (u i)) :
    Traced (∑ i ∈ s, A i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact Records.limit (Records.via (W:=K) 0 0 (fun _ => rfl) (by simp))
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact trace_add (h _ (mem_insert_self _ _)) (ih fun _ g => h _ (mem_insert_of_mem g))
theorem trace_closed (T : E →L[K] E) (a : K) :
    Traced T a ↔ (T,a) ∈ closure {x : (E →L[K] E) × K | Records x.1 x.2} := by
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨A,r,l,u,e⟩
    exact ⟨fun i => (A i,r i),e,l.prodMk_nhds u⟩
  rintro ⟨A,e,l⟩
  exact ⟨_,_,(continuous_fst.tendsto _).comp l,(continuous_snd.tendsto _).comp l,e⟩
theorem trace_limit {A : ℕ → E →L[K] E} {u : ℕ → K}
    (t : Tendsto A atTop (𝓝 T)) (s : Tendsto u atTop (𝓝 a))
    (h : ∀ n, Traced (A n) (u n)) : Traced T a :=
  (trace_closed _ _).mpr (isClosed_closure.mem_of_tendsto (t.prodMk_nhds s)
    (.of_forall fun n => (trace_closed _ _).mp (h n)))
theorem trace_exists [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist K]
    {A : ℕ → E →L[K] E} {u : ℕ → K} (t : Tendsto A atTop (𝓝 T))
    (h : ∀ n, Traced (A n) (u n)) :
    ∃ a : K, Tendsto u atTop (𝓝 a) ∧ Traced T a := by
  have q : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε e
    obtain ⟨N,b⟩ := Metric.cauchySeq_iff.mp t.cauchySeq ε e
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact ((h i).control (h j)).trans_lt (by rw [← dist_eq_norm];exact b _ hi _ hj)
  obtain ⟨z,v⟩ := cauchySeq_tendsto_of_complete q
  exact ⟨z,v,trace_limit t v h⟩
end R44
end
end

-- Selected
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable {T S : Op K I} {U : Weight K I} {R : Slot I I} {c : K}
variable {σ : I ≃ I} {a : I → K}
theorem Pull.read (h : Pull T σ a) (U : Weight K I) (e : ∀ i, U.val (σ i) = U.val i)
    (x : Box K I) (i : I) : U.get (T x) i=a i*U.get x (σ i) := by
  rw [Weight.get,h,Weight.get,e,mul_left_comm]
theorem Moves.entry (m : Moves U R c S) (g : Pull T σ a)
    (e : ∀ i, U.val (σ i) = U.val i) (i : I) (h : R.hit (σ i) i) :
    R44.diag (T*S) i=a i*c := by
  classical
  apply mul_left_cancel₀ (U.nz i)
  change U.get _ _ = _
  rw [mul_apply_eq_comp,g.read _ e,m.hit h,Weight.get,point_apply,ite_eq_left rfl,mul_one]
  ac_rfl
theorem Moves.missing (m : Moves U R c S) (g : Pull T σ a)
    (e : ∀ i, U.val (σ i) = U.val i) (i : I) (h : ¬R.hit (σ i) i) :
    R44.diag (T*S) i=0 := by
  classical
  apply mul_left_cancel₀ (U.nz i)
  change U.get _ _ = _
  rw [mul_apply_eq_comp,g.read _ e,m,R.zero_if,mul_zero,mul_zero,mul_zero]
  intro j hj
  have ne : j ≠ i := by rintro rfl;exact h hj
  rw [Weight.get,point_apply,ite_eq_right ne,mul_zero]
def Selected (R : Slot I I) (σ : I ≃ I) (a : I → K) (b : K) :=
  ∃ s : Finset I, (∀ i, i ∈ s ↔ R.hit (σ i) i) ∧ ∑ i ∈ s, a i = b
theorem Moves.traced {u : K} (m : Moves U R c S) (g : Pull T σ a)
    (e : ∀ i, U.val (σ i) = U.val i) (b : ∀ i, ‖a i‖ ≤ 1)
    (k : Tail S) (z : Selected R σ a u) : Traced (T*S) (c*u) := by
  obtain ⟨s,r,eq⟩ := z
  have l := (g.outer b k).traced (s:=s)
    (fun i hi => m.missing g e i fun h => hi ((r i).mpr h))
  have y : ∑ i ∈ s, R44.diag (T*S) i = c*u := by
    rw [← eq,Finset.mul_sum]
    exact sum_congr rfl fun i hi => (m.entry g e i ((r i).mp hi)).trans (mul_comm _ _)
  rwa [y] at l
theorem Moves.comm (m : Moves U R c S) (g : Pull T (Equiv.refl _) a)
    (e : ∀ i j, R.hit i j → a i = a j) : Commute T S := by
  apply op_ext
  intro x i
  apply mul_left_cancel₀ (U.nz i)
  change U.get _ _ = U.get _ _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,g.read _ (fun _ => rfl),Equiv.refl_apply]
  by_cases k : ∃ j, R.hit i j
  · obtain ⟨j,hj⟩ := k
    rw [m.hit hj,m.hit hj,g.read _ (fun _ => rfl),Equiv.refl_apply,e _ _ hj,mul_left_comm]
  rw [m.off k,m.off k,mul_zero]
end R44
end
end

-- Pool
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable [Fintype J]
variable {p : ℕ}
variable {m d : ℕ}
namespace Transport
variable (D : Transport K I J p)
variable {A L : Op K I} {σ : I ≃ I} {c a : I → K}
theorem on_trace (x : Word J d m) (h : 0 < m) : Tail (D.shift x) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [shift]
  exact (D.spec _).2.1.outer.comp _
theorem cut_comm (g : Pull L (Equiv.refl _) c)
    (e : ∀ k i j, (D.flow.rule 1 k).hit i j → c i = c j) (d : ℕ) :
    Commute L (D.cut d) := by
  change L * D.cut d = D.cut d * L
  rw [cut,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun i _ => ((D.spec _).1.comm g (e i)).eq
variable [DecidableEq J]
def pool (u : (J → ℕ) → K) (m d : ℕ) :=
  ∑ x : Word J d m, D.factor x * u (collect p x)
theorem cut_trace {u : (J → ℕ) → K} (h : 0 < m)
    (g : Pull A σ a) (ga : ∀ i, ‖a i‖ ≤ 1) (w : ∀ i, D.S.U.val (σ i)=D.S.U.val i)
    (z : ∀ k, Selected (D.flow.rule m k) σ a (u k)) (d : ℕ) :
    Traced (A*D.cut d^m) (D.pool u m d) := by
  rw [words,Finset.mul_sum]
  exact trace_sum _ _ _ fun x _ => (D.action x).traced g w ga (D.on_trace x h) (z _)
theorem scaled_trace {u : (J → ℕ) → K} (h : 0 < m)
    (g : Pull A σ a) (ga : ∀ i, ‖a i‖ ≤ 1) (w : ∀ i, D.S.U.val (σ i)=D.S.U.val i)
    (l : Pull L (Equiv.refl _) c) (lc : ∀ i, ‖c i‖ ≤ 1)
    (e : ∀ k i j, (D.flow.rule 1 k).hit i j → c i = c j)
    (z : ∀ k, Selected (D.flow.rule m k) σ (fun i => a i*c (σ i)^m) (u k)) (d : ℕ) :
    Traced (A*(L*D.cut d)^m) (D.pool u m d) := by
  rw [(D.cut_comm l e d).mul_pow,← mul_assoc]
  exact D.cut_trace h (σ:=σ) (a:=fun i => a i*c (σ i)^m) (g.mul (l.power m))
    (fun i => by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (ga i)).trans
        (pow_le_one₀ (norm_nonneg _) (lc _))) w z d
variable [IsUltrametricDist K] [CompleteSpace K]
theorem traced {u : (J → ℕ) → K} {v : K} (h : 0 < m)
    (g : Pull A σ a) (ga : ∀ i, ‖a i‖ ≤ 1) (w : ∀ i, D.S.U.val (σ i)=D.S.U.val i)
    (l : Pull L (Equiv.refl _) c) (lc : ∀ i, ‖c i‖ ≤ 1)
    (e : ∀ k i j, (D.flow.rule 1 k).hit i j → c i = c j)
    (z : ∀ k, Selected (D.flow.rule m k) σ (fun i => a i*c (σ i)^m) (u k))
    (b : Tendsto (D.pool u m) atTop (𝓝 v)) :
    Traced (A*(L*D.total)^m) v :=
  trace_limit (((D.limit.const_mul L).pow m).const_mul A) b
    (D.scaled_trace h g ga w l lc e z)
end Transport
end R44
end
end

-- SeriesVal
section
noncomputable section
namespace R41
open PowerSeries Finset
variable {K : Type} [NormedField K]
def HasValue (f : K⟦X⟧) (x v : K) : Prop := HasSum (fun n => coeff n f * x^n) v
def total (f : K⟦X⟧) (x : K) := ∑' n, coeff n f * x^n
variable {f g : K⟦X⟧} {x v y : K}
theorem HasValue.eq (e : HasValue f x v) : total f x = v := HasSum.tsum_eq e
theorem HasValue.unique (h : HasValue f x y) (e : HasValue f x v) : y = v :=
  h.eq.symm.trans e.eq
theorem HasValue.add (h : HasValue f x v) (e : HasValue g x y) :
    HasValue (f+g) x (v+y) := by
  unfold HasValue at *
  simpa only [map_add,add_mul] using (h.add e)
theorem HasValue.sub (h : HasValue f x v) (e : HasValue g x y) :
    HasValue (f-g) x (v-y) := by
  unfold HasValue at *
  simpa only [map_sub,sub_mul] using (h.sub e)
theorem const_value (c x : K) : HasValue (C c) x c := by
  unfold HasValue
  convert! hasSum_single 0 (f := fun n : ℕ => coeff n (C c)*x^n)
    (fun i hi => by rw [coeff_C,ite_eq_right hi,zero_mul]) using 1
  simp
theorem one_value (x : K) : HasValue 1 x 1 := by simpa using const_value 1 x
theorem arg_value (x : K) : HasValue X x x := by
  unfold HasValue
  convert! hasSum_single 1 (f := fun n : ℕ => coeff n (X:K⟦X⟧)*x^n)
    (fun i hi => by rw [coeff_X,ite_eq_right hi,zero_mul]) using 1
  simp
theorem HasValue.expand {p : ℕ} (e : p ≠ 0) (h : HasValue f (x^p) v) :
    HasValue (PowerSeries.expand p e f) x v := by
  have inj : Function.Injective (fun n : ℕ => p*n) := fun _ _ => Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero e)
  unfold HasValue at *
  let F := fun n => coeff n (PowerSeries.expand p e f)*x^n
  have z (j : ℕ) (hj : j ∉ Set.range (fun n : ℕ => p*n)) : F j = 0 := by
    have h' : ¬p ∣ j := by rintro ⟨n,rfl⟩;exact hj ⟨n,rfl⟩
    unfold F
    rw [coeff_expand_of_not_dvd p e f h',zero_mul]
  apply (Function.Injective.hasSum_iff inj z).mp
  simpa only [F,Function.comp_def,coeff_expand_mul,pow_mul] using h
theorem HasValue.scaled (r : K) :
    HasValue (rescale r f) x v ↔ HasValue f (r*x) v := by
  simp only [HasValue,coeff_rescale,mul_pow]
  have e (a b c : K) : a*b*c = b*(a*c) := by ring
  simp only [e (r^_) (coeff _ f) (x^_)]
variable [IsUltrametricDist K]
theorem ultraRing (K : Type) [NormedField K] [IsUltrametricDist K] : NonarchimedeanRing K :=
  { (inferInstance : IsTopologicalRing K) with is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
theorem HasValue.mul (h : HasValue f x v) (e : HasValue g x y) :
    HasValue (f*g) x (v*y) := by
  unfold HasValue at *
  let hK := ultraRing K
  have hfg := h.summable.mul_of_nonarchimedean e.summable
  have eq (n : ℕ) : coeff n (f*g)*x^n =
      ∑ b ∈ antidiagonal n, (coeff b.1 f*x^b.1)*(coeff b.2 g*x^b.2) := by
    rw [coeff_mul,sum_mul]
    apply sum_congr rfl
    intro b hb
    rw [← Finset.mem_antidiagonal.mp hb,pow_add]
    ring
  simp_rw [eq]
  have q := summable_sum_mul_antidiagonal_of_summable_mul (f:=fun n => coeff n f * x^n)
    (g:=fun n => coeff n g * x^n) hfg
  have t := h.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal e.summable hfg
  rw [h.tsum_eq,e.tsum_eq] at t
  rw [t]
  exact q.hasSum
theorem HasValue.pow (h : HasValue f x v) (n : ℕ) : HasValue (f^n) x (v^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact one_value _
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h
end R41
end
end

-- SeriesApp
section
noncomputable section
namespace R41
open PowerSeries Filter Topology
variable {K : Type} [NormedField K] {f : K⟦X⟧} {v a : ℝ} {x y : K}
theorem HasValue.le [IsUltrametricDist K] (h : HasValue f x y) (e : 0 ≤ a)
    (l : ∀ n : ℕ, ‖coeff n f * x^n‖ ≤ a) : ‖y‖ ≤ a := by
  have t : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, coeff n f*x^n) atTop (𝓝 y) := h
  exact le_of_tendsto t.norm (Eventually.of_forall fun s => finite_norm s _ e fun n _ => l n)
theorem Bound.at_origin (h : Bound f v) [IsUltrametricDist K] (z : constantCoeff f=0)
    (hx : ‖x‖ ≤ 1) (g : HasValue f x y) : ‖y‖ ≤ v * ‖x‖ := by
  apply g.le (mul_nonneg h.nonneg (norm_nonneg _))
  intro n
  by_cases e : n=0
  · rw [e,coeff_zero_eq_constantCoeff_apply,z,zero_mul,norm_zero]
    exact mul_nonneg h.nonneg (norm_nonneg _)
  rw [norm_mul,norm_pow]
  exact mul_le_mul (h n) (pow_le_of_le_one (norm_nonneg _) hx e)
    (by positivity) h.nonneg
variable [CompleteSpace K]
theorem Bound.eval (h : Bound f a) (e : ‖x‖ < 1) : HasValue f x (total f x) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) e).mul_left a)
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (h n) (by positivity)
variable [CharZero K]
theorem ed_series (e : FactBound K v) (hv : 0 < v) (h : ‖x‖ < v) :
    HasValue (ed x) 1 (total (ed x) 1) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one
    (div_nonneg (norm_nonneg _) hv.le) ((div_lt_one hv).mpr h))
  intro n
  rw [one_pow,mul_one]
  exact ed_bound e _ _
omit [CompleteSpace K] in
theorem ed_value (x y z : K) :
    HasValue (ed x) y z ↔ HasValue (ed (x*y)) 1 z := by
  have h := HasValue.scaled (f:=ed x) (x:=1) (v:=z) y
  rw [mul_one] at h
  unfold ed at *
  rwa [rescale_rescale,iff_comm] at h
end R41
end
end

-- Evaluate
section
noncomputable section
namespace R40.PAdic.Scale
open R41 PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
def evaluate (x : ℂ_[p]) := total (theta p D.pi) x
theorem large_radius : 1 < ‖D.radius‖ := by
  rw [radius,norm_pow]
  exact one_lt_pow₀ D.gt (by decide)
theorem theta_at (large : 5 ≤ p) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    HasValue (theta p D.pi) x (D.evaluate x) ∧
      ‖D.evaluate x - (1+D.pi*x)‖ < D.w := by
  let r := D.radius
  let f := rescale r (theta p D.pi) - (1+C (D.pi*r)*X)
  have nf : Bound f D.w := D.theta_norm large
  have hr : 1 < ‖r‖ := D.large_radius
  have nz : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hr)
  let b := x/r
  have hb : ‖b‖ < 1 := by
    rw [show b=x/r from rfl,norm_div,div_lt_one (zero_lt_one.trans hr)]
    exact hx.trans_lt hr
  have h0 : constantCoeff f=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [f,map_sub,coeff_rescale,pow_zero,one_mul,map_add,coeff_zero_eq_constantCoeff_apply,
      theta_const,map_mul,constantCoeff_one,constantCoeff_X,mul_zero,add_zero,sub_self]
  have he := nf.eval hb
  have h1 : HasValue (1+C (D.pi*r)*X) b (1+D.pi*x) := by
    rw [show 1+D.pi*x=1+D.pi*r*b by unfold b;rw [mul_assoc,mul_div_cancel₀ _ nz]]
    exact (one_value b).add ((const_value _ b).mul (arg_value _))
  have h2 := he.add h1
  unfold f at h2
  rw [sub_add_cancel,HasValue.scaled,show r*b=x from mul_div_cancel₀ _ nz] at h2
  have heq : D.evaluate x = total f b + (1+D.pi*x) := h2.eq
  rw [heq,add_sub_cancel_right]
  exact ⟨h2,(nf.at_origin h0 hb.le he).trans_lt (mul_lt_of_lt_one_right D.w_pos hb)⟩
theorem ed_input {b : ℂ_[p]} (h : ‖b‖ ≤ 1) :
    ‖(p:ℂ_[p])*D.pi*b‖ < D.w := by
  have hp1 : ‖(p:ℂ_[p])‖ < 1 := by
    rw [D.norm_p]
    exact pow_lt_one₀ D.w_pos.le D.w_lt (by have e := hp.out.one_lt;omega)
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) h).trans_lt
    (mul_lt_of_lt_one_left D.w_pos hp1)
theorem take_power (large : 5 ≤ p) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    HasValue (ed ((p:ℂ_[p])*D.pi*(x-x^p))) 1 (D.evaluate x ^ p) := by
  have f := (D.theta_at large hx).1.pow p
  rw [theta,mul_pow,← map_pow,ed_pow,ed_pow] at f
  let u := (p:ℂ_[p])*D.pi*x
  let v := (p:ℂ_[p])*(-D.pi)*x^p
  have hu : ‖u‖ < D.w := D.ed_input hx
  have hv : ‖v‖ < D.w := by
    unfold v
    rw [mul_neg,neg_mul,norm_neg]
    exact D.ed_input (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hx)
  have a := ed_series D.factor_norm D.w_pos hu
  have b := ed_series D.factor_norm D.w_pos hv
  have A := (ed_value _ x _).mpr a
  have B := (ed_value _ (x^p) _).mpr b
  have e := f.unique (A.mul (B.expand hp.out.ne_zero))
  rw [e,show (p:ℂ_[p])*D.pi*(x-x^p)=u+v by unfold u v;ring,← ed_add]
  exact a.mul b
def cycle (x : ℂ_[p]) (m : ℕ) :=
  ∏ i ∈ Finset.range m, D.evaluate (x^(p^i))
theorem cycle_value (large : 5 ≤ p) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) (m : ℕ) :
    HasValue (ed ((p:ℂ_[p])*D.pi*(x-x^(p^m)))) 1 (D.cycle x m ^ p) := by
  induction m with
  | zero =>
    have z : ed (0:ℂ_[p]) = 1 := by rw [ed,rescale_zero_apply,constantCoeff_exp,map_one]
    rw [cycle,Finset.range_zero,Finset.prod_empty,one_pow,pow_zero,pow_one,
      sub_self,mul_zero,z]
    exact one_value _
  | succ m ih =>
    have h := D.take_power large (x:=x^(p^m))
      (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hx)
    have g := ih.mul h
    rw [ed_add,← pow_mul,show (p:ℂ_[p])*D.pi*(x-x^p^m) +
      (p:ℂ_[p])*D.pi*(x^(p^m)-x^(p^m*p))=(p:ℂ_[p])*D.pi*(x-x^(p^m*p)) by ring] at g
    rw [cycle,Finset.prod_range_succ,mul_pow,pow_succ p m]
    exact g
theorem cycle_root (large : 5 ≤ p) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1)
    {m : ℕ} (eq : x^(p^m) = x) : D.cycle x m ^ p = 1 := by
  have z : ed (0:ℂ_[p]) = 1 := by rw [ed,rescale_zero_apply,constantCoeff_exp,map_one]
  have e := D.cycle_value large hx m
  rw [eq,sub_self,mul_zero,z] at e
  exact e.unique (one_value _)
end R40.PAdic.Scale
end
end

-- ResidueK
section
noncomputable section
namespace R41
open IsLocalRing
variable (p : ℕ) [hp : Fact p.Prime]
abbrev O := ↥𝓞_ℂ_[p]
abbrev Resid := AlgebraicClosure (ResidueField (O p))
def send : O p →+* Resid p := (algebraMap _ _).comp (residue (O p))
def incl := (𝓞_ℂ_[p]).subtype
theorem in_ball (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x:=x)).symm
theorem incl_small (z : O p) : ‖incl p z‖ ≤ 1 :=
  (in_ball p _).mp z.property
theorem incl_inj : Function.Injective (incl p) := fun _ _ h => Subtype.ext h
theorem small_kernel (z : O p) : send p z = 0 ↔ ‖incl p z‖ < 1 := by
  rw [send,RingHom.comp_apply,map_eq_zero_iff
    (algebraMap (ResidueField (O p)) (Resid p)) (algebraMap (ResidueField (O p)) (Resid p)).injective,
    residue_eq_zero_iff,← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or,in_ball,norm_inv,not_le]
  change incl p z = 0 ∨ 1 < ‖incl p z‖⁻¹ ↔ _
  by_cases h : incl p z = 0
  · simp [h]
  rw [or_iff_right h,one_lt_inv₀ (norm_pos_iff.mpr h)]
theorem send_match (x y : O p) :
    send p x = send p y ↔ ‖incl p x - incl p y‖ < 1 := by
  rw [← sub_eq_zero,← map_sub,small_kernel,map_sub]
theorem residue_char : CharP (Resid p) p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  rw [← map_natCast (send p),small_kernel,map_natCast,R40.PAdic.cp_norm]
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  exact inv_lt_one_of_one_lt₀ h
theorem embed_exists (n : ℕ) : Nonempty (GaloisField p n →+* Resid p) := by
  let h := residue_char p
  let a := ZMod.algebra (Resid p) p
  exact ⟨(IsAlgClosed.lift (M:=Resid p) (S:=GaloisField p n) (R:=ZMod p)).toRingHom⟩
end R41
end
end

-- Teich
section
noncomputable section
namespace R41
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
theorem torsion_norm {x : ℂ_[p]} {k : ℕ} (hk : k ≠ 0) (h : x^k=1) :
    ‖x‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hk).mp
  rw [← norm_pow,h,norm_one,one_pow]
theorem torsion_one {x : O p} {k : ℕ} (hk : (k:Resid p) ≠ 0)
    (h : x^k = 1) (e : send p x = 1) : x = 1 := by
  have nz : ∑ i ∈ range k, x^i ≠ 0 := by
    intro bad
    apply hk
    simpa only [map_sum,map_pow,e,one_pow,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one,map_zero] using congrArg (send p) bad
  have w := geom_sum_mul x k
  rw [h,sub_self] at w
  exact sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left nz)
theorem torsion_eq {x y : O p} {k : ℕ} (hk : (k:Resid p) ≠ 0)
    (hx : x^k = 1) (hy : y^k = 1) (e : send p x = send p y) : x = y := by
  have nz : k ≠ 0 := by intro h;rw [h,Nat.cast_zero] at hk;exact hk rfl
  have m : y*y^(k-1) = 1 := by rw [← pow_succ',Nat.sub_add_cancel (by omega),hy]
  have f : x*y^(k-1) = 1 := by
    apply torsion_one hk
    · rw [mul_pow,hx,pow_right_comm,hy,one_pow,mul_one]
    rw [map_mul,e,← map_mul,m,map_one]
  calc
    x = x * (y*y^(k-1)) := by rw [m,mul_one]
    _ = (x*y^(k-1))*y := by ac_rfl
    _ = y := by rw [f,one_mul]
theorem lift_root {k : ℕ} (hk : (k:Resid p) ≠ 0) {y : Resid p} (hy : y^k = 1) :
    ∃ z : O p, z^k = 1 ∧ send p z = y := by
  have nz : k ≠ 0 := fun h => hk (by rw [h,Nat.cast_zero])
  have : NeZero k := ⟨nz⟩
  obtain ⟨s,hs⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] k
  let r : O p := ⟨s,(in_ball p _).mpr (torsion_norm nz hs.pow_eq_one).le⟩
  have hr : r^k = 1 := by
    apply incl_inj p
    rw [map_pow,map_one]
    exact hs.pow_eq_one
  have hr' : IsPrimitiveRoot (send p r) k := by
    refine ⟨by rw [← map_pow,hr,map_one],?_⟩
    intro l hl
    apply hs.dvd_of_pow_eq_one
    have he : r^l = 1 := by
      apply torsion_one hk
      · rw [pow_right_comm,hr,one_pow]
      rwa [map_pow]
    have q := congrArg (incl p) he
    rw [map_pow,map_one] at q
    exact q
  obtain ⟨i,_,e⟩ := hr'.eq_pow_of_pow_eq_one hy
  exact ⟨r^i,by rw [pow_right_comm,hr,one_pow],by rw [map_pow,e]⟩
variable {F : Type} [Field F] [Fintype F]
structure Lift (p : ℕ) [Fact p.Prime] (F : Type) [Field F] where
  e : F →+* Resid p
  z : F →*₀ O p
  back : ∀ x, send p (z x) = e x
theorem lift_exists (e : F →+* Resid p)
    (good : ((Fintype.card F-1:ℕ) : Resid p) ≠ 0) : Nonempty (Lift p F) := by
  classical
  have f (x : F) : ∃ z : O p, send p z = e x ∧
      (x = 0 → z = 0) ∧ (x ≠ 0 → z^(Fintype.card F-1) = 1) := by
    by_cases h : x = 0
    · exact ⟨0,by rw [h,map_zero,map_zero],fun _ => rfl,fun k => False.elim (k h)⟩
    have hx : (e x)^(Fintype.card F-1) = 1 := by
      rw [← map_pow,FiniteField.pow_card_sub_one_eq_one x h,map_one]
    obtain ⟨z,r,t⟩ := lift_root good hx
    exact ⟨z,t,fun k => False.elim (h k),fun _ => r⟩
  choose z hz using f
  have h0 := (hz 0).2.1 rfl
  have h1 : z 1 = 1 := torsion_one good ((hz 1).2.2 one_ne_zero)
    (by rw [(hz 1).1,map_one])
  have hm (x y : F) : z (x*y) = z x * z y := by
    by_cases h : x = 0
    · rw [h,zero_mul,h0,zero_mul]
    by_cases t : y = 0
    · rw [t,mul_zero,h0,mul_zero]
    exact torsion_eq good ((hz _).2.2 (mul_ne_zero h t))
      (by rw [mul_pow,(hz x).2.2 h,(hz y).2.2 t,mul_one])
      (by rw [(hz _).1,map_mul,map_mul,(hz x).1,(hz y).1])
  exact ⟨⟨e,{ toFun := z, map_one' := h1, map_mul' := hm, map_zero' := h0 },fun x => (hz x).1⟩⟩
theorem ordinary_lift (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    Nonempty (Lift p (GaloisField p n)) := by
  let := Fintype.ofFinite (GaloisField p n)
  apply lift_exists (embed_exists p n).some
  let h := residue_char p
  rw [Fintype.card_eq_nat_card,GaloisField.card p n hn.ne',
    Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos),Nat.cast_one,Nat.cast_pow,
    CharP.cast_eq_zero (Resid p) p,zero_pow hn.ne',zero_sub]
  exact neg_ne_zero.mpr one_ne_zero
end R41
end
end

-- LinearTerm
section
noncomputable section
namespace R40.PAdic.Scale
open R41 Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
def Near (a : ℂ_[p]) (x : O p) := ‖a-(1+D.pi*incl p x)‖ < D.w
theorem chart_le (x : O p) : ‖1+D.pi*incl p x‖ ≤ 1 := by
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_one,norm_mul]
  exact max_le le_rfl ((mul_le_of_le_one_right (norm_nonneg _) (incl_small p x)).trans D.w_lt.le)
theorem near_one : D.Near 1 0 := by
  unfold Near
  rw [map_zero,mul_zero,add_zero,sub_self,norm_zero]
  exact D.w_pos
variable {D}
variable {a b : ℂ_[p]} {x y : O p}
theorem Near.le (e : D.Near a x) : ‖a‖ ≤ 1 := by
  calc
    ‖a‖ = ‖(a-(1+D.pi*incl p x))+(1+D.pi*incl p x)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((show ‖a-(1+D.pi*incl p x)‖ < D.w from e).trans D.w_lt).le (D.chart_le _))
theorem Near.mul (e : D.Near a x) (g : D.Near b y) : D.Near (a*b) (x+y) := by
  have h := e.le
  unfold Near at *
  rw [map_add,show a*b-(1+D.pi*(incl p x+incl p y)) =
    (a*(b-(1+D.pi*incl p y))+(a-(1+D.pi*incl p x))*(1+D.pi*incl p y)) +
      D.pi*D.pi*incl p x*incl p y by ring]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
  apply max_lt
  · apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_mul,norm_mul]
    exact max_lt ((mul_le_of_le_one_left (norm_nonneg _) h).trans_lt g)
      ((mul_le_of_le_one_right (norm_nonneg _) (D.chart_le _)).trans_lt e)
  rw [norm_mul,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (incl_small p y)).trans_lt
    ((mul_le_of_le_one_right (by positivity) (incl_small p x)).trans_lt
      (mul_lt_of_lt_one_right D.w_pos D.w_lt))
theorem Near.pow (e : D.Near a x) (n : ℕ) : D.Near (a^n) (n • x) := by
  induction n with
  | zero => rw [pow_zero,zero_smul];exact D.near_one
  | succ n ih => rw [pow_succ,succ_nsmul];exact ih.mul e
theorem Near.agree (e : D.Near a x) (g : D.Near a y) : send p x = send p y := by
  apply (send_match p _ _).mpr
  apply lt_of_mul_lt_mul_left _ D.w_pos.le
  unfold Near w at *
  rw [mul_one,← norm_mul,show D.pi*(incl p x-incl p y) =
    a-(1+D.pi*incl p y) + -(a-(1+D.pi*incl p x)) by ring]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
  rw [norm_neg]
  exact max_lt g e
variable (D)
def unity := D.evaluate 1
theorem unity_near (large : 5 ≤ p) : D.Near D.unity 1 := by
  unfold Near unity
  rw [map_one]
  exact (D.theta_at large (norm_one (α:=ℂ_[p])).le).2
theorem unity_primitive (large : 5 ≤ p) : IsPrimitiveRoot D.unity p := by
  constructor
  · have e := D.cycle_root large (x:=1) (by rw [norm_one]) (m:=1) (one_pow _)
    simpa only [cycle,prod_range_one,pow_zero,pow_one,unity] using e
  intro n h
  let _ := residue_char p
  have v := (D.unity_near large).pow n
  rw [h,nsmul_eq_mul,mul_one] at v
  have m := v.agree D.near_one
  rw [map_zero,map_natCast] at m
  exact (CharP.cast_eq_zero_iff (Resid p) p n).mp m
theorem cycle_near (large : 5 ≤ p) (x : O p) (m : ℕ) :
    D.Near (D.cycle (incl p x) m) (∑ i ∈ range m, x^(p^i)) := by
  induction m with
  | zero => rw [cycle,range_zero,prod_empty,sum_empty];exact D.near_one
  | succ m ih =>
    rw [cycle,prod_range_succ,sum_range_succ]
    apply ih.mul
    unfold Near
    rw [map_pow]
    exact (D.theta_at large (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (incl_small p x))).2
end R40.PAdic.Scale
end
end

-- Absolute
section
noncomputable section
namespace R41
open AddChar Finset
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]
variable {z : K} (h : IsPrimitiveRoot z p) (F : Type) [Field F] [Finite F]
  [Algebra (ZMod p) F]
def absolute := (zmodChar p h.pow_eq_one).compAddMonoidHom
  (Algebra.trace (ZMod p) F).toAddMonoidHom
omit [Finite F] in
theorem absolute_apply (x : F) :
    absolute h F x = z^(Algebra.trace (ZMod p) F x).val := rfl
theorem absolute_primitive : (absolute h F).IsPrimitive := by
  apply IsPrimitive.of_ne_one
  obtain ⟨a,ha⟩ := Algebra.trace_surjective (ZMod p) F 1
  apply ne_one_iff.mpr
  refine ⟨a,?_⟩
  rw [absolute_apply,ha,ZMod.val_one,pow_one]
  exact h.ne_one hp.out.one_lt
theorem trace_sum {m : ℕ} (hsize : Module.finrank (ZMod p) F = m) (x : F) :
    ∑ i ∈ range m, x^(p^i) = ((Algebra.trace (ZMod p) F x).val : F) := by
  have e := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F x
  rw [hsize,Nat.card_eq_fintype_card,ZMod.card] at e
  rw [← e,← map_natCast (algebraMap (ZMod p) F),ZMod.natCast_zmod_val]
end R41
end
end

-- Splitting
section
noncomputable section
namespace R40.PAdic.Scale
open R41 Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (large : 5 ≤ p)
variable {F : Type} [Field F] [Finite F] [Algebra (ZMod p) F] (L : Lift p F)
variable {m : ℕ}
theorem cycle_trace (hsize : Module.finrank (ZMod p) F = m)
    (hcard : Nat.card F = p^m) (x : F) :
    D.cycle (incl p (L.z x)) m = absolute (D.unity_primitive large) F x := by
  let _ := Fintype.ofFinite F
  have fix : incl p (L.z x) ^ (p^m) = incl p (L.z x) := by
    rw [← map_pow,← map_pow,← hcard,Nat.card_eq_fintype_card,FiniteField.pow_card]
  have hm := D.cycle_root large (incl_small p _) fix
  obtain ⟨u,_,hu⟩ := (D.unity_primitive large).eq_pow_of_pow_eq_one hm
  have e := D.cycle_near large (L.z x) m
  rw [← hu] at e ⊢
  have a := e.agree ((D.unity_near large).pow u)
  simp only [map_sum,map_pow,L.back,nsmul_eq_mul,mul_one,map_natCast] at a
  have b : ∑ i ∈ range m, x^(p^i) = (u:F) := by
    apply L.e.injective
    rw [map_sum,map_natCast]
    simpa only [map_pow] using a
  rw [trace_sum F hsize] at b
  have hu' : ((Algebra.trace (ZMod p) F x).val : ZMod p) = (u:ZMod p) := by
    apply (algebraMap (ZMod p) F).injective
    rwa [map_natCast,map_natCast]
  rw [absolute_apply]
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp hu').symm (D.unity_primitive large).pow_eq_one
theorem split_sum (hsize : Module.finrank (ZMod p) F = m)
    (hcard : Nat.card F = p^m) {I : Type} (s : Finset I) (f : I → F) :
    (∏ i ∈ range m, ∏ j ∈ s, D.evaluate ((incl p (L.z (f j)))^(p^i))) =
      absolute (D.unity_primitive large) F (∑ j ∈ s, f j) := by
  classical
  rw [Finset.prod_comm]
  change ∏ j ∈ s, D.cycle (incl p (L.z (f j))) m = _
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,AddChar.map_add_eq_mul,ih,
      D.cycle_trace large L hsize hcard]
include large in
theorem actual_split {m : ℕ} (hm : 0 < m) :
    ∃ L : Lift p (GaloisField p m), ∃ ψ : AddChar (GaloisField p m) ℂ_[p],
      ψ.IsPrimitive ∧ ∀ {I : Type} (s : Finset I) (f : I → GaloisField p m),
      (∏ i ∈ range m, ∏ j ∈ s, D.evaluate ((incl p (L.z (f j)))^(p^i))) =
        ψ (∑ j ∈ s, f j) := by
  obtain ⟨L⟩ := ordinary_lift p m hm
  exact ⟨L,absolute (D.unity_primitive large) _,absolute_primitive _ _,
    fun s f => D.split_sum large L (GaloisField.finrank p hm.ne') (GaloisField.card p m hm.ne') s f⟩
end R40.PAdic.Scale
end
end

-- Orthogonality
section
noncomputable section
namespace R41
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Field F] (L : Lift p F)
namespace Lift
def rep : F →*₀ ℂ_[p] := (incl p).toMonoidWithZeroHom.comp L.z
theorem rep_inj : Function.Injective L.rep := by
  intro x y h
  have u : L.z x=L.z y := incl_inj p h
  apply L.e.injective
  rw [← L.back,← L.back,u]
theorem neg_one (two : ringChar F ≠ 2) : L.rep (-1) = -1 := by
  have hx : L.rep (-1)^2 = 1 := by rw [← map_pow,neg_sq,one_pow,map_one]
  rcases sq_eq_one_iff.mp hx with h|h
  · rw [← map_one L.rep] at h
    have n := L.rep_inj h
    have r : (2:F)=0 := by rw [one_add_one_eq_two.symm,← neg_eq_iff_add_eq_zero];exact n
    have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
      (by simpa only [Nat.cast_ofNat] using r)
    exact False.elim (two (ringChar.eq F 2))
  exact h
variable [Fintype F]
theorem quadratic [DecidableEq F] (two : ringChar F ≠ 2) (x : F) :
    (quadraticChar F x : ℂ_[p]) = L.rep x^(Fintype.card F/2) := by
  rw [← map_pow,← quadraticChar_eq_pow_of_char_ne_two' two]
  rcases quadraticChar_isQuadratic F x with h|h|h
  · rw [h,Int.cast_zero,Int.cast_zero,map_zero]
  · rw [h,Int.cast_one,Int.cast_one,map_one]
  rw [h,Int.cast_neg,Int.cast_one,Int.cast_neg,Int.cast_one,L.neg_one two]
theorem vanish {i : ℕ} (hf : ¬ Fintype.card F-1 ∣ i) :
    ∑ x : F, L.rep x^i = 0 := by
  rw [← FiniteField.forall_pow_eq_one_iff F] at hf
  obtain ⟨u,hu⟩ := not_forall.mp hf
  have n : L.rep (u:F)^i ≠ 1 := by
    rw [← map_pow,← map_one L.rep]
    exact fun h => hu (Units.ext (L.rep_inj h))
  have m : L.rep (u:F)^i * (∑ x : F, L.rep x^i) = ∑ x : F, L.rep x^i := by
    rw [Finset.mul_sum]
    exact Fintype.sum_bijective _ (Equiv.mulLeft₀ (u:F) u.ne_zero).bijective _ _
      (fun x => by simp only [Equiv.mulLeft₀_apply,map_mul,mul_pow])
  exact (mul_eq_zero.mp (show (L.rep (u:F)^i-1)*(∑ x : F, L.rep x^i)=0 by
    rw [sub_mul,m,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr n)
def weight (q i : ℕ) : ℂ_[p] :=
  if i=0 then q else if q-1 ∣ i then (q:ℂ_[p])-1 else 0
theorem orthogonal (i : ℕ) :
    ∑ x : F, L.rep x^i = weight (p:=p) (Fintype.card F) i := by
  classical
  unfold weight
  split
  · subst i; simp
  split
  next d =>
    have h (x : F) : L.rep x^i = 1-(if x=0 then 1 else 0) := by
      by_cases a : x = 0
      · rw [a,map_zero,zero_pow (by assumption),ite_eq_left rfl,sub_self]
      obtain ⟨k,hk⟩ := d
      rw [ite_eq_right a,sub_zero,← map_pow,hk,pow_mul,
        FiniteField.pow_card_sub_one_eq_one x a,one_pow,map_one]
    simp only [h,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
      sum_ite_eq',mem_univ,ite_true]
  next d => exact L.vanish d
end Lift
end R41
end
end

-- Indices
section
namespace R41
def Proj (d i j : ℕ) := ∃ a b r : ℕ, i=d*a ∧ j=d*b ∧ 2*a+b=3+6*r
theorem half_case {l h : ℕ} (hl : 0 < l) :
    2*l ∣ h+l ↔ ∃ r : ℕ, h=l+2*l*r := by
  constructor
  · rintro ⟨r,e⟩
    cases r with
    | zero => rw [mul_zero] at e;omega
    | succ r => rw [Nat.mul_succ] at e;exact ⟨r,by omega⟩
  rintro ⟨r,rfl⟩
  exact ⟨r+1,by ring⟩
theorem gauss_index {l h : ℕ} (hl : 0 < l) :
    (∃ a : ℕ, 2*h=2*l*(2*a+1)) ↔ 2*l ∣ h+l := by
  rw [half_case hl]
  apply exists_congr
  intro a
  rw [show 2*l*(2*a+1)=2*(l+2*l*a) by ring]
  omega
theorem curve_index {l i j h : ℕ} (hl : 0 < l) (e : 2*i+j=6*h) :
    Proj (2*l) i j ↔ 2*l ∣ i ∧ 2*l ∣ h+l := by
  rw [half_case hl]
  constructor
  · rintro ⟨a,b,r,rfl,rfl,eq⟩
    refine ⟨dvd_mul_right _ _,r,?_⟩
    rw [show 2*(2*l*a)+2*l*b=2*l*(2*a+b) by ring,eq,
      show 2*l*(3+6*r)=6*(l+2*l*r) by ring] at e
    omega
  rintro ⟨⟨a,rfl⟩,r,rfl⟩
  have u : 2*l*(2*a)+j = 2*l*(3+6*r) := by
    rw [show 2*l*(2*a)=2*(2*l*a) by ring,e]
    ring
  have v : 2*a ≤ 3+6*r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*l by omega)
    omega
  refine ⟨a,3+6*r-2*a,r,rfl,?_,by omega⟩
  rw [Nat.mul_sub]
  omega
theorem proj_pos {d i j : ℕ} (hd : 0 < d) (e : Proj d i j) : 0 < j := by
  obtain ⟨a,b,r,_,h,hb⟩ := e
  rw [h]
  exact Nat.mul_pos hd (by omega)
end R41
end

-- Projected
section
noncomputable section
namespace R41
namespace Lift
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : Lift p F)
theorem shifted (two : ringChar F ≠ 2) (h : ℕ) :
    ∑ t : F, L.rep t^h * (quadraticChar F t : ℂ_[p]) =
      if Fintype.card F-1 ∣ h+Fintype.card F/2 then (Fintype.card F : ℂ_[p])-1 else 0 := by
  simp only [L.quadratic two,← pow_add]
  have e : 0 < Fintype.card F/2 := Nat.div_pos Fintype.one_lt_card two_pos
  rw [L.orthogonal,weight,ite_eq_right (by omega)]
omit [DecidableEq F] in
theorem odd_size (two : ringChar F ≠ 2) :
    Fintype.card F-1 = 2*(Fintype.card F/2) := by
  have eq := FiniteField.odd_card_of_char_ne_two two
  omega
open Classical in
theorem gaussian (two : ringChar F ≠ 2) (h : ℕ) :
    ∑ t : F, L.rep t^h * (quadraticChar F t : ℂ_[p]) =
      if ∃ a : ℕ, 2*h=(Fintype.card F-1)*(2*a+1)
      then (Fintype.card F : ℂ_[p])-1 else 0 := by
  have hl : 0 < Fintype.card F/2 := Nat.div_pos Fintype.one_lt_card two_pos
  rw [L.shifted two,odd_size two]
  simp only [gauss_index hl]
open Classical in
theorem block (two : ringChar F ≠ 2) {i j h : ℕ} (deg : 2*i+j=6*h) :
    (∑ x : F, ∑ t : F, L.rep x^i * (L.rep t^h * (quadraticChar F t : ℂ_[p]))) =
      if Proj (Fintype.card F-1) i j
      then (if i=0 then (Fintype.card F:ℂ_[p]) else (Fintype.card F:ℂ_[p])-1) *
        ((Fintype.card F:ℂ_[p])-1) else 0 := by
  have hl : 0 < Fintype.card F/2 := Nat.div_pos Fintype.one_lt_card two_pos
  simp only [← Finset.mul_sum,← Finset.sum_mul,L.orthogonal,L.shifted two,weight,
    odd_size two,curve_index hl deg]
  by_cases z : i=0
  · simp [z]
  rw [ite_eq_right z]
  by_cases hi : 2*(Fintype.card F/2) ∣ i
  · simp only [hi,ite_true,true_and]
    split <;> simp
  simp [hi]
end Lift
end R41
end
end

-- Boxes
section
noncomputable section
namespace R40.PAdic.Scale
open R41 PowerSeries Finset Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (large : 5 ≤ p)
variable {F : Type} [Field F] (L : Lift p F)
variable {I : Type} [Fintype I]
def cut (d : ℕ) (a : ℂ_[p]) :=
  ∑ j : Fin d, coeff j.val (theta p D.pi)*a^j.val
include large in
theorem cut_lim {a : ℂ_[p]} (e : ‖a‖ ≤ 1) :
    Tendsto (fun d => D.cut d a) atTop (𝓝 (D.evaluate a)) := by
  have g := (D.theta_at large e).1
  unfold HasValue at g
  simpa only [cut,Finset.sum_range] using g.tendsto_sum_nat
def box (m d : ℕ) (f : I → F) :=
  ∏ v : Fin m × I, D.cut d (L.rep (f v.2)^(p^v.1.val))
def entry {m d : ℕ} (k : Fin m × I → Fin d) :=
  ∏ v, coeff (k v).val (theta p D.pi)
def mass {m d : ℕ} (k : Fin m × I → Fin d) (v : Fin m × I) :=
  p^v.1.val * (k v).val
def exponent {m d : ℕ} (k : Fin m × I → Fin d) (u : I → ℕ) :=
  ∑ v, u v.2 * mass (p:=p) k v
def mono {m d : ℕ} (k : Fin m × I → Fin d) (c : I → F) :=
  ∏ v, L.rep (c v.2) ^ mass (p:=p) k v
theorem box_expand [DecidableEq I] (m d : ℕ) (f : I → F) :
    D.box L m d f = ∑ k : Fin m × I → Fin d, D.entry k * mono L k f := by
  classical
  unfold box cut
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro k _
  simp only [entry,mono,prod_mul_distrib,← pow_mul,mass]
theorem mono_one {m d : ℕ} (k : Fin m × I → Fin d) (c : I → F) (u : I → ℕ) (x : F) :
    mono L k (fun j => c j*x^(u j)) = mono L k c * L.rep x ^ exponent (p:=p) k u := by
  simp only [mono,map_mul,mul_pow,prod_mul_distrib,exponent,Finset.prod_pow_eq_pow_sum,
    map_pow,← pow_mul]
variable [Finite F] [Algebra (ZMod p) F] {m : ℕ}
theorem box_lim (hsize : Module.finrank (ZMod p) F = m)
    (hcard : Nat.card F = p^m) (f : I → F) :
    Tendsto (fun d => D.box L m d f) atTop
      (𝓝 (absolute (D.unity_primitive large) F (∑ i, f i))) := by
  classical
  have e := D.split_sum large L hsize hcard univ f
  rw [Finset.prod_range] at e
  rw [← e,← Fintype.prod_prod_type']
  exact tendsto_finsetProd _ fun i _ => D.cut_lim large
    (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (incl_small p _))
end R40.PAdic.Scale
end
end

-- Words
section
noncomputable section
namespace R44
open Finset Filter Topology R42
open R40.PAdic R41 PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
variable {I J : Type} [Fintype J]
structure Layout (p : ℕ) (I J : Type) [Fintype J] where
  flow : Flow I J p
  w : I → ℕ
  finite : Proper w
  cost : ∀ a i j, (flow.rule 1 a).hit i j → 2*w j ≤ w i+2*order a
variable (G : Layout p I J) (large : 5 ≤ p)
def layout (large : 5 ≤ p) : Transport ℂ_[p] I J p where
  flow := G.flow
  S := Slope.powers G.w G.finite (eighth D) (base_large D)
  cost := G.cost
  C := piece D
  estimate := piece_bound D large
variable {m d : ℕ}
omit hp in
theorem mass_word (x : Fin m × J → Fin d) (u : J → ℕ) :
    ∑ j, u j * collect p (Function.curry x) j = Scale.exponent (p:=p) x u := by
  rw [Scale.exponent,Fintype.sum_prod_type]
  simp only [collect,Scale.mass,Finset.mul_sum,Function.curry_apply]
  rw [sum_comm]
theorem factor_word (x : Fin m × J → Fin d) :
    (layout D G large).factor (Function.curry x) = D.entry x := by
  rw [Scale.entry,Fintype.prod_prod_type]
  rfl
theorem convert_pool [DecidableEq J] (m d : ℕ) (u : (J → ℕ) → ℂ_[p]) :
    (layout D G large).pool u m d =
      ∑ x : Fin m × J → Fin d, D.entry x * u (collect p (Function.curry x)) := by
  unfold Transport.pool
  rw [← (Equiv.curry (Fin m) J (Fin d)).sum_comp (fun x =>
    (layout D G large).factor x * u (collect p x))]
  apply sum_congr rfl
  intro x _
  exact congrArg (· * u (collect p (Function.curry x))) (factor_word D G large x)
end R44
end
end

-- Depth
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable {T S : Op K I}
variable {d : I → ℕ} {x y : Box K I} {z : K}
def Hidden (d : I → ℕ) (x : Box K I) (n : ℕ) := ∀ i, d i ≤ n → x i=0
def Pushes (T : Op K I) (d : I → ℕ) :=
  ∀ n, ∀ u : Box K I, Hidden d u n → Hidden d (T u) (n+1)
theorem Hidden.smul {n : ℕ} (h : Hidden d x n) (c : K) : Hidden d (c • x) n :=
  fun i e => by change c*x i=0;rw [h _ e,mul_zero]
theorem Hidden.mono {m n : ℕ} (h : Hidden d x n) (k : m ≤ n) : Hidden d x m :=
  fun _ e => h _ (e.trans k)
theorem Pushes.smul (h : Pushes T d) (c : K) : Pushes (c • T) d :=
  fun n u e => (h n u e).smul c
theorem Pushes.kill (h : Pushes T d) (b : Hidden d x 0)
    (hz : z ≠ 0) (k : T x=z • x) : x=0 := by
  have a (n : ℕ) : Hidden d x n := by
    induction n with
    | zero => exact b
    | succ n ih =>
      have e := h n _ ih
      rw [k] at e
      intro i hi
      exact (mul_eq_zero.mp (show z*x i=0 from e i hi)).resolve_left hz
  exact box_ext (fun i => a _ i le_rfl)
theorem Pushes.power (h : Pushes T d) (b : Hidden d x 0) (n : ℕ) :
    Hidden d ((T^n) x) n := by
  induction n with
  | zero => rw [pow_zero,one_apply_eq_self];exact b
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact h n _ ih
theorem Tight.smul (h : Tight T) (z : K) : Tight (z • T) := by
  intro ε e
  obtain ⟨s,b⟩ := h (ε/(‖z‖+1)) (by positivity)
  refine ⟨s,fun x i q => ?_⟩
  change ‖z*T x i‖ ≤ _
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (b x i q) (norm_nonneg z)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_add ε,mul_comm ‖z‖,mul_one]
  exact le_add_of_nonneg_right e.le
theorem Pushes.summable [CompleteSpace K] (h : Pushes T d) (g : Tight T)
    (b : Hidden d x 0) : Summable (fun n : ℕ => (T^n) x) := by
  obtain ⟨s,k⟩ := g.inner one_half_pos
  refine summable_of_ratio_norm_eventually_le one_half_lt_one ?_
  filter_upwards [eventually_ge_atTop (s.sup d)] with n hn
  rw [pow_succ',mul_apply_eq_comp]
  exact k _ fun i hi => h.power b n i ((le_sup hi).trans hn)
end R44
end
end
