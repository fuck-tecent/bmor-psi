import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TeichmullerLift
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.MomentZeta
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.NuclearSpectral
import Conjectures.Goldbach.TgfqtShort.GradedCones

/-
Reduction of the differential operators on a graded cone.

The initial forms have a finite frame by the graded argument. We lift a
right inverse to two weighted spaces, keeping the same finite complement.
An alternating trace over subsets of the axes accounts for the Euler factors.
The resulting finite operator models the quotient on the smaller space.
-/

noncomputable section
namespace TgfqtShortProof

open Finset
open scoped Classical BigOperators
section
open Module HilbertStep

namespace Toric

/- Record the lattice, grading and finite list of exponents. -/

section

variable {I S : Type} [Fintype I] [Fintype S]

def castQ (I : Type) : (I → ℤ) →+ (I → ℚ) where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

omit [Fintype I] in
theorem coord_cast (x : I → ℤ) (i : I) : castQ I x i = x i := rfl

omit [Fintype I] in
theorem cast_inj : Function.Injective (castQ I) := by
  intro x y h
  funext i
  exact Int.cast_injective (α:=ℚ) (congrFun h i)

structure Fan (I S : Type) [Fintype I] where
  ray : S → I → ℤ
  linear : I → ℤ
  unit : ∀ e, ∑ i, linear i * ray e i = 1
  full : Submodule.span ℚ (Set.range (castQ I ∘ ray)) = ⊤

namespace Fan
variable (F : Fan I S)
def height : (I → ℤ) →+ ℤ where
  toFun x := ∑ i, F.linear i * x i
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add,sum_add_distrib]

def realDeg : (I → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, (F.linear i : ℚ) * x i
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' t x := by simp [Finset.mul_sum,mul_left_comm]

omit [Fintype S] in
theorem real_height (x : I → ℤ) : F.realDeg (castQ I x) = F.height x := by
  simp [realDeg,height,coord_cast]

omit [Fintype S] in
theorem height_ray (e : S) : F.height (F.ray e) = 1 := F.unit e

abbrev vectors := castQ I ∘ F.ray

def cone : AddSubmonoid (I → ℤ) :=
  ⟨⟨{x | Chart.Inner F.vectors (castQ I x)}, by
    intro x y hx hy f hf
    rw [map_add,map_add]
    exact add_nonneg (hx f hf) (hy f hf)⟩,fun f _ => by rw [map_zero,map_zero]⟩

def point (s : S) : F.cone := ⟨F.ray s,fun _ h => h s⟩

omit [Fintype S] in
theorem positive (x : F.cone) : 0 ≤ F.height x.val := by
  have h := x.property F.realDeg (fun s => by
    rw [vectors,Function.comp_apply,real_height,height_ray]; norm_num)
  rw [real_height] at h
  exact_mod_cast h
end Fan

end

section

variable {I S : Type} [Fintype I] [Fintype S]

namespace Fan
variable (F : Fan I S)

def degree : F.cone →+ ℕ where
  toFun x := (F.height x.val).toNat
  map_zero' := by simp
  map_add' x y := by
    rw [AddSubmonoid.coe_add,map_add,Int.toNat_add (F.positive x) (F.positive y)]

omit [Fintype S] in
theorem cast_degree (x : F.cone) : (F.degree x : ℤ) = F.height x.val :=
  Int.toNat_of_nonneg (F.positive x)

omit [Fintype S] in
theorem degree_point (s : S) : F.degree (F.point s) = 1 := by
  apply Nat.cast_injective (R:=ℤ)
  rw [F.cast_degree]
  exact F.height_ray s

def width (i : I) : ℤ := ∑ e, |F.ray e i|

theorem abs_ray_le (e : S) (i : I) : |F.ray e i| ≤ F.width i :=
  single_le_sum (fun e _ => abs_nonneg (F.ray e i)) (mem_univ e)

theorem below (x : F.cone) (i : I) :
    -(F.width i * F.degree x) ≤ x.val i ∧ x.val i ≤ F.width i * F.degree x := by
  let f : (I → ℚ) →ₗ[ℚ] ℚ := F.width i • F.realDeg
  let g : (I → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj i
  have hf (y : I → ℤ) : f (castQ I y) = ((F.width i * F.height y : ℤ) : ℚ) := by
    simp [f,real_height,zsmul_eq_mul]
  have hg (y : I → ℤ) : g (castQ I y) = (y i : ℚ) := rfl
  have h₁ := x.property (f+g) (fun e => by
    rw [LinearMap.add_apply,vectors,Function.comp_apply,hf,hg,F.height_ray,mul_one]
    exact_mod_cast neg_le_iff_add_nonneg'.mp (abs_le.mp (F.abs_ray_le e i)).1)
  have h₂ := x.property (f-g) (fun e => by
    rw [LinearMap.sub_apply,vectors,Function.comp_apply,hf,hg,F.height_ray,mul_one]
    exact_mod_cast sub_nonneg.mpr (abs_le.mp (F.abs_ray_le e i)).2)
  rw [LinearMap.add_apply,hf,hg] at h₁
  rw [LinearMap.sub_apply,hf,hg] at h₂
  rw [cast_degree]
  exact ⟨by exact_mod_cast neg_le_iff_add_nonneg'.mpr h₁,by exact_mod_cast sub_nonneg.mp h₂⟩
end Fan

end

section

variable {I S : Type} [Fintype I] [Fintype S]

namespace Fan
variable (F : Fan I S)

abbrev window (n : ℕ) := (i : I) →
  Set.Icc (-(F.width i * n)) (F.width i * n)

theorem sublevel (n : ℕ) : Finite {m // F.degree m ≤ n} := by
  have h (m : F.cone) (hm : F.degree m ≤ n) (i : I) :
      m.val i ∈ Set.Icc (-(F.width i * n)) (F.width i * n) := by
    have h0 : 0 ≤ F.width i := sum_nonneg fun _ _ => abs_nonneg _
    have hi := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hm) h0
    exact ⟨(neg_le_neg hi).trans (F.below m i).1,(F.below m i).2.trans hi⟩
  let f : {m // F.degree m ≤ n} → F.window n := fun m i => ⟨m.val.val i,h _ m.property i⟩
  exact Finite.of_injective f (fun _ _ he => Subtype.ext (Subtype.ext
    (funext fun i => congrArg Subtype.val (congrFun he i))))

theorem thin : Thin F.degree := by
  refine ⟨fun n => ?_⟩
  have := F.sublevel n
  exact Finite.of_injective (fun m : {m // F.degree m = n} =>
    (⟨m.val,m.property.le⟩ : {m // F.degree m ≤ n}))
    (fun _ _ he => Subtype.ext (congrArg (fun m : {m // F.degree m ≤ n} => m.val) he))

def lattice : HilbertStep.Lattice F.vectors F.point F.degree where
  x := (castQ I).comp F.cone.subtype
  inj := cast_inj.comp Subtype.val_injective
  lift _ := rfl
  one := F.degree_point
  inner m := m.property
  sub m e h := by
    refine ⟨⟨m.val - F.ray e,?_⟩,Subtype.ext (sub_add_cancel _ _).symm⟩
    change Chart.Inner F.vectors (castQ I _)
    rw [map_sub]
    exact h
  thin := F.thin
  deg := F.realDeg
  at_x m := by
    change F.realDeg (castQ I m.val) = _
    rw [F.real_height,← F.cast_degree]
    simp
end Fan

end

section

variable {I S : Type} [Fintype I] [Fintype S]

namespace Fan
variable (F : Fan I S)
variable {k : Type} [Field k]

def ND (c : S → k) : Prop :=
  ∀ χ : F.cone → k, χ 0 = 1 → (∀ x y, χ (x+y) = χ x * χ y) →
    (∀ i, ∑ e, ((F.ray e i : k) * c e) * χ (F.point e) = 0) → ∀ s, χ (F.point s) = 0

def deriv (c : S → k) (i : I) : AddMonoidAlgebra k F.cone :=
  ∑ e, ((F.ray e i : k) * c e) • mon k (F.point e)

theorem homogeneous (c : S → k) (i : I) :
    F.deriv c i ∈ slice (mon k) F.degree 1 := by
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
    (slice_basic (mon (M:=F.cone) k) F.degree (F.degree_point e))

theorem vanish {c : S → k} (h : F.ND c) (φ : AddMonoidAlgebra k F.cone →ₐ[k] k)
    (hφ : ∀ i, φ (F.deriv c i) = 0) (e : S) : φ (mon k (F.point e)) = 0 := by
  refine h (fun m => φ (mon k m)) ?_ ?_ ?_ e
  · rw [mon_zero,map_one]
  · intro x y
    rw [← mon_mul,map_mul]
  · intro i
    simpa only [deriv,map_sum,map_smul,smul_eq_mul] using hφ i

def bound : ℕ := Nat.card {m // F.degree m ≤ Fintype.card I}

theorem basis [IsAlgClosed k] [Infinite k] {c : S → k} (h : F.ND c) :
    ∃ (B : Type) (_ : Finite B) (r : B → F.cone), Nat.card B ≤ F.bound ∧
      Free (F.degree ∘ r) (F.deriv c) (mon k ∘ r) (F.thin.grading k F.degree) := by
  have hd : finrank ℚ (I → ℚ) = Fintype.card I := Module.finrank_pi ℚ
  have hC := Chart.exist F.vectors hd F.full
  obtain ⟨T⟩ := Scheme.nonempty (I:=I) (v:=F.vectors)
  obtain ⟨D⟩ := F.lattice.subdivision T
  obtain ⟨r,hr,he⟩ := D.basis (F.deriv c) (F.homogeneous c) (F.vanish h)
  refine ⟨F.lattice.Box T,F.lattice.finite_box T,r,?_,?_⟩
  · have := F.sublevel (Fintype.card I)
    let f : F.lattice.Box T → {m // F.degree m ≤ Fintype.card I} :=
      fun j => ⟨j.val,F.lattice.bounded T j.property⟩
    exact Nat.card_le_card_of_injective f (fun _ _ h' =>
      Subtype.ext (congrArg (fun m : {m // F.degree m ≤ Fintype.card I} => m.val) h'))
  · rw [show F.degree ∘ r = (fun j => F.degree j.val) from funext he]; exact hr
end Fan

end

end Toric

end

section
open Dwork Filter Module HilbertStep
open scoped Topology

namespace Toric

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {w : I → PosReal} {u : J → PosReal}

abbrev Space (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) := WeightedC0 p I w

def pt (w : I → PosReal) (i : I) : Space p w := WeightedC0.single i 1

theorem pt_apply [DecidableEq I] (i j : I) : pt w i j = if j = i then (1 : ℂ_[p]) else 0 :=
  WeightedC0.single_apply _ _ _

theorem pt_norm (i : I) : ‖pt (p:=p) w i‖ = (w i).val := by
  rw [pt,WeightedC0.norm_single,norm_one,one_mul]

theorem hasSum_points (x : Space p w) : HasSum (fun i => x i • pt w i) x := by
  convert WeightedC0.hasSum_single x using 1
  funext i
  apply WeightedC0.ext
  intro j
  rw [WeightedC0.smul_apply,pt_apply,WeightedC0.single_apply]
  split <;> simp

theorem eq_points {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    {T U : Space p w →L[ℂ_[p]] E} (h : ∀ i, T (pt w i) = U (pt w i)) : T = U := by
  refine ContinuousLinearMap.ext fun x => ?_
  have eq := (hasSum_points x).map T T.continuous
  have eq' := (hasSum_points x).map U U.continuous
  simp only [Function.comp_def,map_smul,h] at eq eq'
  exact eq.unique eq'

theorem mk_points (f : I → Space p u) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, ‖f i‖ ≤ C * (w i).val) (j : I) :
    WeightedC0.mkCLM f C hc h (pt w j) = f j := by
  change (∑' i, pt w j i • f i) = _
  rw [tsum_eq_single j,pt_apply,ite_eq_left rfl,one_smul]
  intro i hi
  rw [pt_apply,ite_eq_right hi,zero_smul]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

theorem unit_lift (x : padicValSubring p) (h : padicRed p x ≠ 0) : IsUnit x := by
  have hx : ‖(x:ℂ_[p])‖ = 1 :=
    le_antisymm x.property (not_lt.mp fun e => h ((padicRed_eq_zero_iff p x).mpr e))
  have hn : (x:ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  let y : padicValSubring p := ⟨(x:ℂ_[p])⁻¹,by
    rw [mem_padicValSubring,norm_inv,hx,inv_one]⟩
  exact ⟨⟨x,y,Subtype.ext (mul_inv_cancel₀ hn),Subtype.ext (inv_mul_cancel₀ hn)⟩,rfl⟩

theorem field_det {k : Type} [Field k] [Fintype I] [DecidableEq I] {A : Matrix I I k}
    (h : LinearIndependent k A.col) : A.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp h))

theorem block_unit [Fintype I] [DecidableEq I] (A : Matrix I I (padicValSubring p))
    (h : LinearIndependent (PadicResidueField p) ((padicRed p).mapMatrix A).col) :
    IsUnit A.det := by
  apply unit_lift
  rw [RingHom.map_det]
  exact field_det h

theorem inverse_cols [Fintype M] [DecidableEq M] (A B : Matrix M M (padicValSubring p))
    (h : B * A = 1) (V : Type) [AddCommGroup V] [Module ℂ_[p] V] (y : M → V) (j : M) :
    (∑ i, (A i j : ℂ_[p]) • (∑ l, (B l i : ℂ_[p]) • y l)) = y j := by
  simp_rw [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  have e (l : M) : (∑ i, (A i j : ℂ_[p]) * (B l i : ℂ_[p])) =
      if l = j then 1 else 0 := by
    have eq := congrArg (padicValSubring p).subtype
      (show ∑ i, B l i * A i j = if l = j then 1 else 0 from by
        rw [← Matrix.mul_apply,h,Matrix.one_apply])
    rw [map_sum,apply_ite (padicValSubring p).subtype,map_one,map_zero] at eq
    exact (sum_congr rfl fun i _ => mul_comm _ _).trans eq
  simp_rw [← Finset.sum_smul,e,ite_smul,one_smul,zero_smul]
  simp

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {w : I → PosReal} {u : J → PosReal}

theorem norm_matrix_col [Fintype M] (a : M → padicValSubring p)
    (y : M → Space p w) (c : PosReal) (h : ∀ i, ‖y i‖ = c.val) :
    ‖∑ i, (a i : ℂ_[p]) • y i‖ ≤ c.val := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg c.property.le fun i _ => ?_
  rw [norm_smul,h i]
  exact mul_le_of_le_one_left c.property.le (a i).property

theorem local_inverse [Fintype M] [DecidableEq M]
    (T : Space p w →L[ℂ_[p]] Space p u) (x : M → Space p w) (y : M → Space p u)
    (c : PosReal) (hx : ∀ i, ‖x i‖ = c.val)
    (A : Matrix M M (padicValSubring p)) (ha : IsUnit A.det)
    (ht : ∀ i, T (x i) = ∑ j, (A j i : ℂ_[p]) • y j) :
    ∃ V : M → Space p w, (∀ i, ‖V i‖ ≤ c.val) ∧ (∀ i, T (V i) = y i) ∧
      ∀ U : Space p u →L[ℂ_[p]] Space p w, (∀ j, U (y j) = V j) → ∀ i, U (T (x i)) = x i := by
  let B := A⁻¹
  refine ⟨fun i => ∑ l, (B l i : ℂ_[p]) • x l,fun i =>
    norm_matrix_col (fun l => B l i) x c hx,fun i => ?_,fun U hu i => ?_⟩
  · simp only [map_sum,map_smul,ht]
    exact inverse_cols B A (A.mul_nonsing_inv ha) _ y i
  · simp only [ht,map_sum,map_smul,hu]
    exact inverse_cols A B (A.nonsing_inv_mul ha) _ x i

theorem inverse_points (T : Space p w →L[ℂ_[p]] Space p u)
    (U : Space p u →L[ℂ_[p]] Space p w) (h : ∀ i, U (T (pt w i)) = pt w i) :
    Function.LeftInverse U T := by
  have he : U.comp T = ContinuousLinearMap.id ℂ_[p] (Space p w) := eq_points h
  exact fun x => DFunLike.congr_fun he x

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {b : I → ℕ} {d : J → ℕ} {R : PosReal}

abbrev weights (R : PosReal) (b : I → ℕ) (i : I) := PosReal.pow R (b i)
abbrev CW (p : ℕ) [Fact p.Prime] (R : PosReal) (b : I → ℕ) := Space p (weights R b)
abbrev tile (b : I → ℕ) (n : ℕ) := {i // b i = n}

def SectionInv (T : CW p R b →L[ℂ_[p]] CW p R d) (n : ℕ) : Prop :=
  ∃ V : tile d n → CW p R b, (∀ j, ‖V j‖ ≤ R.val ^ n) ∧
    (∀ j, T (V j) = pt _ j.val) ∧
    ∀ U : CW p R d →L[ℂ_[p]] CW p R b, (∀ j : tile d n, U (pt _ j.val) = V j) →
      ∀ i : tile b n, U (T (pt _ i.val)) = pt _ i.val

theorem assembly (T : CW p R b →L[ℂ_[p]] CW p R d)
    (h : ∀ n, SectionInv T n) :
    ∃ E : CW p R b ≃L[ℂ_[p]] CW p R d, E.toContinuousLinearMap = T ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ 1 := by
  unfold SectionInv at h
  choose V hv ht hr using h
  let f (j) := V (d j) ⟨j,rfl⟩
  have h0 (j) : ‖f j‖ ≤ 1 * (weights R d j).val := by rw [one_mul]; exact hv _ _
  let U := WeightedC0.mkCLM f 1 zero_le_one h0
  have hu (n) (j : tile d n) : U (pt _ j.val) = V n j := by
    obtain ⟨j,rfl⟩ := j
    exact mk_points f zero_le_one h0 j
  have h₁ := inverse_points T U (fun i => hr _ U (hu _) ⟨i,rfl⟩)
  have h₂ := inverse_points U T (fun j => by
    rw [mk_points f zero_le_one h0]
    exact ht _ _)
  exact ⟨ContinuousLinearEquiv.equivOfInverse T U h₁ h₂,rfl,WeightedC0.norm_mkCLM_le f 1 zero_le_one h0⟩

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {b : I → ℕ} {d : J → ℕ} {R : PosReal}

theorem assemble_matrix (T : CW p R b →L[ℂ_[p]] CW p R d)
    (n : ℕ) [Fintype (tile b n)] (e : tile b n ≃ tile d n)
    (A : Matrix (tile b n) (tile b n) (padicValSubring p)) (ha : IsUnit A.det)
    (ht : ∀ i : tile b n, T (pt _ i.val) =
      ∑ j, (A j i : ℂ_[p]) • pt (weights R d) (e j).val) : SectionInv T n := by
  have hx (i : tile b n) : ‖pt (p:=p) (weights R b) i.val‖ = (PosReal.pow R n).val := by
    rw [pt_norm,weights,i.property]
  obtain ⟨V,hv,hu,hr⟩ := local_inverse T (fun i : tile b n => pt _ i.val)
    (fun j => pt _ (e j).val) _ hx A ha ht
  refine ⟨V ∘ e.symm,fun j => hv _,fun j => ?_,fun U hU => hr U ?_⟩
  · rw [Function.comp_apply,hu,e.apply_symm_apply]
  · intro i
    simpa using hU (e i)

theorem over_support {r : M → J} [Fintype M] (hr : Function.Injective r)
    (y : Space p (weights R d)) (h : ∀ j, j ∉ Set.range r → y j = 0) :
    y = ∑ i, y (r i) • pt (weights R d) (r i) := by
  apply WeightedC0.ext
  intro j
  simp only [WeightedC0.sum_apply,WeightedC0.smul_apply,pt_apply,mul_ite,mul_one,mul_zero]
  by_cases hj : j ∈ Set.range r
  · obtain ⟨l,rfl⟩ := hj
    simp [hr.eq_iff]
  · rw [h j hj]
    exact (sum_eq_zero (fun i _ => ite_eq_right fun he => hj ⟨i,he.symm⟩)).symm

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {Y : Type} [AddCommGroup Y] [Module (PadicResidueField p) Y]
    {B : Basis J (PadicResidueField p) Y} {d : J → ℕ} {R : PosReal} {n : ℕ}
    {x x' : CW p R d} {y y' : Y}

structure Lift (B : Basis J (PadicResidueField p) Y) (n : ℕ) (x : CW p R d) (y : Y) : Prop where
  out : ∀ j, d j ≠ n → x j = 0
  res : ∀ j, ∃ c : padicValSubring p, x j = c.val ∧ B.coord j y = padicRed p c

theorem Lift.zero : Lift B n (0 : CW p R d) (0:Y) :=
  ⟨fun _ _ => rfl,fun _ => ⟨0,rfl,by simp⟩⟩

theorem Lift.seed (j : J) :
    Lift B (d j) (Toric.pt (weights R d) j) (B j) := by
  refine ⟨fun i hi => ?_,fun i => ?_⟩
  · rw [pt_apply,ite_eq_right]
    exact fun he => hi (congrArg _ he)
  · by_cases hi : j = i
    · subst i
      exact ⟨1,by rw [pt_apply,ite_eq_left rfl];rfl,by simp⟩
    · exact ⟨0,by rw [pt_apply,ite_eq_right (Ne.symm hi)];rfl,by simp [hi]⟩

theorem Lift.add (h : Lift B n x y) (h' : Lift B n x' y') :
    Lift B n (x+x') (y+y') := by
  refine ⟨fun i hi => ?_,fun i => ?_⟩
  · rw [WeightedC0.add_apply,h.out i hi,h'.out i hi,add_zero]
  · obtain ⟨c,hc,he⟩ := h.res i
    obtain ⟨c',hc',he'⟩ := h'.res i
    exact ⟨c+c',by rw [WeightedC0.add_apply,hc,hc'];rfl,by rw [map_add,map_add,he,he']⟩

theorem Lift.smul (h : Lift B n x y) (s : padicValSubring p) :
    Lift B n ((s:ℂ_[p]) • x) (padicRed p s • y) := by
  refine ⟨fun j hj => ?_,fun j => ?_⟩
  · rw [WeightedC0.smul_apply,h.out j hj,mul_zero]
  · obtain ⟨c,hc,he⟩ := h.res j
    exact ⟨s*c,by rw [WeightedC0.smul_apply,hc];rfl,by rw [map_smul,he,map_mul,smul_eq_mul]⟩

theorem Lift.sum (s : Finset M) {f : M → CW p R d} {g : M → Y}
    (h : ∀ j, Lift B n (f j) (g j)) : Lift B n (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  induction s using Finset.induction with
  | empty => rw [sum_empty,sum_empty]; exact Lift.zero
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (h i).add ih

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {Y : Type} [AddCommGroup Y] [Module (PadicResidueField p) Y]
    {B : Basis J (PadicResidueField p) Y} {d : J → ℕ} {R : PosReal} {n : ℕ}
    {x x' : CW p R d} {y y' : Y}

theorem expanded {k : Type} [Field k] {U : Type} [AddCommGroup U] [Module k U]
    (C : Basis J k U) (t : U) [Fintype I] (r : I → J) (hr : Function.Injective r)
    (c : I → k) (he : ∀ i, C.coord (r i) t = c i)
    (ho : ∀ j, j ∉ Set.range r → C.coord j t = 0) :
    t = ∑ i, c i • C (r i) := by
  apply C.ext_elem
  intro j
  rw [← C.coord_apply,← C.coord_apply,map_sum]
  have hu (i : I) : C.coord j (C (r i)) = if r i = j then 1 else 0 := C.repr_self_apply _ _
  simp only [map_smul,smul_eq_mul,hu,mul_ite,mul_one,mul_zero]
  by_cases hj : j ∈ Set.range r
  · obtain ⟨l,rfl⟩ := hj
    simp only [hr.eq_iff,he,sum_ite_eq',mem_univ,ite_true]
  · rw [ho j hj]
    exact (sum_eq_zero fun i _ => ite_eq_right (fun eq => hj ⟨i,eq⟩)).symm

theorem Lift.expansion (h : Lift B n x y) [Fintype I] (e : I ≃ tile d n) :
    ∃ c : I → padicValSubring p,
      x = ∑ i, (c i : ℂ_[p]) • pt (weights R d) (e i).val ∧
      y = ∑ i, padicRed p (c i) • B (e i).val := by
  let r : I → J := fun i => (e i).val
  have hr : Function.Injective r := Subtype.val_injective.comp e.injective
  have ho (j : J) (hj : j ∉ Set.range r) : x j = 0 := h.out j
    (fun he => hj ⟨e.symm ⟨j,he⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩)
  choose c hc he using fun i => h.res (r i)
  refine ⟨c,?_,?_⟩
  · rw [over_support hr x ho]
    exact sum_congr rfl fun i _ => by rw [hc]
  · apply expanded B y r hr (fun i => padicRed p (c i)) he
    intro j hj
    obtain ⟨s,hs,hq⟩ := h.res j
    have hz : s = 0 := Subtype.ext (hs.symm.trans (ho j hj))
    rw [hq,hz,map_zero]

theorem Lift.transport {V : Type} [AddCommGroup V] [Module (PadicResidueField p) V]
    {A : Basis M (PadicResidueField p) V} {w : M → ℕ} {n' : ℕ}
    [Finite (tile d n)] (h : Lift B n x y)
    (U : CW p R d →L[ℂ_[p]] CW p R w) (G : Y →ₗ[PadicResidueField p] V)
    (hu : ∀ j, d j = n → Lift A n' (U (pt _ j)) (G (B j))) : Lift A n' (U x) (G y) := by
  let _ := Fintype.ofFinite (tile d n)
  obtain ⟨c,hx,hy⟩ := h.expansion (Equiv.refl _)
  rw [hx,hy,map_sum,map_sum]
  simp only [map_smul,Equiv.refl_apply]
  exact Lift.sum _ fun i => (hu i.val i.property).smul (c i)

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {Y : Type} [AddCommGroup Y] [Module (PadicResidueField p) Y]
    {B : Basis J (PadicResidueField p) Y} {d : J → ℕ} {R : PosReal} {n : ℕ}
    {x x' : CW p R d} {y y' : Y}

theorem invert_lift {b : I → ℕ} (T : CW p R b →L[ℂ_[p]] CW p R d)
    [Fintype (tile b n)] (e : tile b n ≃ tile d n)
    (y : tile b n → Y) (hi : LinearIndependent (PadicResidueField p) y)
    (h : ∀ i : tile b n, Lift B n (T (pt _ i.val)) (y i)) : SectionInv T n := by
  choose c hx hy using fun i => (h i).expansion e
  let A : Matrix (tile b n) (tile b n) (padicValSubring p) := Matrix.of (fun i j => c j i)
  refine assemble_matrix T n e A (block_unit _ ?_) hx
  let U := Fintype.linearCombination (PadicResidueField p) (fun i => B (e i).val)
  apply LinearIndependent.of_comp U
  have he : U ∘ ((padicRed p).mapMatrix A).col = y := by
    funext i
    rw [Function.comp_apply,Fintype.linearCombination_apply]
    exact (hy i).symm
  rwa [he]

theorem change_of_basis {b : I → ℕ} (T : CW p R b →L[ℂ_[p]] CW p R d)
    (hf : ∀ n, Finite (tile b n))
    (he : ∀ n, Nat.card (tile b n) = Nat.card (tile d n))
    (hd : ∀ n, Finite (tile d n))
    (y : I → Y) (hi : ∀ n, LinearIndependent (PadicResidueField p) (fun i : tile b n => y i.val))
    (h : ∀ i, Lift B (b i) (T (pt _ i)) (y i)) :
    ∃ E : CW p R b ≃L[ℂ_[p]] CW p R d, E.toContinuousLinearMap = T ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ 1 := by
  apply assembly
  intro m
  let _ := @Fintype.ofFinite _ (hf m)
  let _ := @Fintype.ofFinite _ (hd m)
  have hm := he m
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hm
  refine invert_lift (B:=B) T (Fintype.equivOfCardEq hm) _ (hi m) fun i => ?_
  obtain ⟨i,rfl⟩ := i
  exact h i

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

structure Family (I A : Type) [Monoid A] where
  act : I → A
  comm : ∀ i j, Commute (act i) (act j)

namespace Family
variable [Fintype I] {A : Type} [Monoid A] (D : Family I A)

theorem compat (a : I → ℕ) : (↑(univ : Finset I) : Set I).Pairwise
    (Function.onFun Commute fun i => (D.act i) ^ a i) :=
  fun i _ j _ _ => ((D.comm i j).pow_left _).pow_right _

def action (a : I → ℕ) : A := univ.noncommProd (fun i => (D.act i) ^ a i)
  (D.compat a)

theorem act_zero : D.action 0 = 1 := by
  unfold action
  exact (noncommProd_eq_pow_card _ _ (D.compat 0) 1 (fun i _ => pow_zero _)).trans (one_pow _)

theorem act_add (a b : I → ℕ) : D.action (a+b) = D.action a * D.action b := by
  unfold action
  have he : (fun i => D.act i ^ (a+b) i) =
      (fun i => D.act i ^ a i) * (fun i => D.act i ^ b i) := funext fun _ => pow_add _ _ _
  exact (noncommProd_congr rfl (fun i _ => congrFun he i) _).trans
    (noncommProd_mul_distrib _ _ (D.compat a) (D.compat b)
      fun i _ j _ _ => ((D.comm i j).pow_left _).pow_right _)

theorem act_single (i : I) : D.action (Pi.single i 1) = D.act i := by
  unfold action
  rw [← noncommProd_erase_mul univ (mem_univ i) _ (D.compat (Pi.single i 1)),Pi.single_eq_same,pow_one]
  refine (congrArg (· * D.act i) ?_).trans (one_mul _)
  refine (noncommProd_eq_pow_card _ _ _ 1 ?_).trans (one_pow _)
  intro j hj
  rw [Pi.single_eq_of_ne (mem_erase.mp hj).1,pow_zero]

theorem act_step (i : I) (z : Frame I J) :
    D.action (step i z).1 = D.act i * D.action z.1 := by
  rw [step,D.act_add,D.act_single]
end Family

end

/- Lift the finite decomposition to complete weighted spaces. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {d : M → ℕ} {R : PosReal} [Fintype I] {B : Type}

abbrev Action (p : ℕ) [Fact p.Prime] (I : Type) (R : PosReal) (d : M → ℕ) :=
  Family I (CW p R d →L[ℂ_[p]] CW p R d)

variable (D : Action p I R d) (r : B → M)

def tower (z : Frame I B) := D.action z.1 (pt (weights R d) (r z.2))

theorem tower_base (j : B) : tower D r (0,j) = pt _ (r j) := by
  simp only [tower,D.act_zero,one_apply_eq_self]

theorem tower_step (z : Frame I B) (i : I) :
    tower D r (step i z) = D.act i (tower D r z) := by
  rw [tower,D.act_step]
  rfl

def Limited {p : ℕ} [Fact p.Prime] {I M : Type} {d : M → ℕ} {R : PosReal}
    (D : Action p I R d) : Prop := ∀ i, ‖D.act i‖ ≤ R.val

omit [Fintype I] in
theorem op_le (h : Limited D) (i : I) (x : CW p R d) :
    ‖D.act i x‖ ≤ R.val * ‖x‖ :=
  ((D.act i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

theorem tower_norm (h : Limited D) (z : Frame I B) :
    ‖tower D r z‖ ≤ (weights R (level (d ∘ r)) z).val := by
  revert z
  apply induct_frame
  · intro j; simp [tower_base,pt_norm,weights,level]
  · intro i z hz
    rw [tower_step]
    refine (op_le D h i _).trans ((mul_le_mul_of_nonneg_left hz R.property.le).trans ?_)
    simp only [weights,PosReal.pow_val,step_level,pow_succ']
    exact le_rfl

def change (h : Limited D) : CW p R (level (I:=I) (d ∘ r)) →L[ℂ_[p]] CW p R d :=
  WeightedC0.mkCLM (tower D r) 1 zero_le_one (fun z => by rw [one_mul]; exact tower_norm D r h z)

theorem change_pt (h : Limited D) (z : Frame I B) :
    change D r h (pt _ z) = tower D r z := by unfold change; apply mk_points

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {w : I → PosReal} {u : J → PosReal}

theorem bound_on_pt (T : Space p w →L[ℂ_[p]] Space p u) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, ‖T (pt _ i)‖ ≤ C * (w i).val) : ‖T‖ ≤ C := by
  let V := fun i => T (pt _ i)
  have he : WeightedC0.mkCLM V C hc h = T := eq_points fun i => mk_points V hc h i
  exact he ▸ WeightedC0.norm_mkCLM_le V C hc h

variable {d : M → ℕ} {R : PosReal} [Fintype I] {B : Type}

variable (D E : Action p I R d) (r : B → M) {t : ℝ}

theorem close_towers (hD : Limited D) (hE : Limited E) (ht : 0 ≤ t)
    (h : ∀ i, ‖D.act i - E.act i‖ ≤ t * R.val) (z : Frame I B) :
    ‖tower D r z - tower E r z‖ ≤ t * (weights R (level (d ∘ r)) z).val := by
  revert z
  apply induct_frame
  · intro j
    rw [tower_base,tower_base,sub_self,norm_zero]
    exact mul_nonneg ht (weights R (level (I:=I) (d ∘ r)) (0,j)).property.le
  · intro i z hz
    rw [tower_step,tower_step,show D.act i (tower D r z) - E.act i (tower E r z) =
        D.act i (tower D r z - tower E r z) + (D.act i - E.act i) (tower E r z) by
      rw [map_sub,sub_apply]; abel]
    refine (WeightedC0.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (op_le D hD i _).trans ((mul_le_mul_of_nonneg_left hz R.property.le).trans_eq ?_)
      simp only [weights,PosReal.pow_val,step_level,pow_succ']
      ring
    · refine ((D.act i - E.act i).le_opNorm _).trans
        ((mul_le_mul (h i) (tower_norm E r hE z) (norm_nonneg _) (mul_nonneg ht R.property.le)).trans_eq ?_)
      simp only [weights,PosReal.pow_val,step_level,pow_succ']
      ring

theorem change_near (hD : Limited D) (hE : Limited E) (ht : 0 ≤ t)
    (h : ∀ i, ‖D.act i - E.act i‖ ≤ t * R.val) :
    ‖change D r hD - change E r hE‖ ≤ t := by
  apply bound_on_pt _ ht
  intro i
  rw [sub_apply,change_pt,change_pt]
  exact close_towers D E r hD hE ht h _

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {b : I → ℕ} {d : J → ℕ} {R : PosReal}

theorem close_iso (T : CW p R b ≃L[ℂ_[p]] CW p R d)
    (U : CW p R b →L[ℂ_[p]] CW p R d) (hi : ‖T.symm.toContinuousLinearMap‖ ≤ 1)
    (hu : ‖U - T.toContinuousLinearMap‖ < 1) :
    ∃ E : CW p R b ≃L[ℂ_[p]] CW p R d, E.toContinuousLinearMap = U := by
  let Z := T.symm.toContinuousLinearMap.comp (U - T.toContinuousLinearMap)
  have hz : ‖Z‖ < 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) hi).trans_lt hu)
  obtain ⟨A,hA,_⟩ := neumann_isUnit Z hz
  refine ⟨A.trans T, ContinuousLinearMap.ext fun x => ?_⟩
  have h : A x = x + T.symm (U x - T x) := DFunLike.congr_fun hA x
  change T (A x) = _
  rw [h,map_add,T.apply_symm_apply,add_sub_cancel]

variable {q : M → ℕ} [Fintype I] {B : Type}

variable (D L : Action p I R q) (r : B → M)

theorem perturb_tower (hD : Limited D) (hL : Limited L)
    (hclose : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ i, ‖D.act i - L.act i‖ ≤ t * R.val)
    (h : ∃ T : CW p R (level (I:=I) (q ∘ r)) ≃L[ℂ_[p]] CW p R q,
      T.toContinuousLinearMap = change L r hL ∧ ‖T.symm.toContinuousLinearMap‖ ≤ 1) :
    ∃ E : CW p R (level (I:=I) (q ∘ r)) ≃L[ℂ_[p]] CW p R q,
      ∀ z, E (pt _ z) = tower D r z := by
  obtain ⟨t,ht,ht',hnear⟩ := hclose
  obtain ⟨T,hT,hi⟩ := h
  obtain ⟨E,he⟩ := close_iso T (change D r hD) hi (by
    rw [hT]; exact (change_near D L r hD hL ht hnear).trans_lt ht')
  exact ⟨E,fun z => (DFunLike.congr_fun he _).trans (change_pt _ _ _ z)⟩

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [Fintype I] {B A : Type} [Finite B] [CommRing A] {d : M → ℕ} {R : PosReal}

theorem cardinality {k : Type} [Field k] [Algebra k A] {G : Grading k A}
    (V : Basis M k A) (hc : ∀ n, G.layer n = slice V d n)
    {g : I → A} {s : B → A} {b : B → ℕ}
    (h : Free b g s G) (hf : ∀ n, Finite (tile d n)) (n : ℕ) :
    Nat.card (tile (level (I:=I) b) n) = Nat.card (tile d n) := by
  let _ := @Fintype.ofFinite _ (shell_finite b I n)
  let _ := @Fintype.ofFinite _ (hf n)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← count_slice V d n,← hc,← h.spans]
  exact (finrank_span_eq_card (h.indep n)).symm

variable [Algebra (PadicResidueField p) A] (V : Basis M (PadicResidueField p) A)
    (L : Action p I R d) (r : B → M) (g : I → A)

omit [Finite B] in
theorem towers_lift (hf : ∀ n, Finite (tile d n))
    (hl : ∀ i m, Lift V (d m + 1) (L.act i (pt _ m)) (g i * V m))
    (z : Frame I B) :
    Lift V (level (d ∘ r) z) (tower L r z) (raised g (V ∘ r) z) := by
  revert z
  apply induct_frame
  · intro j
    rw [tower_base]
    simpa [raised,level] using (Lift.seed (p:=p) (R:=R) (B:=V) (d:=d) (r j))
  · intro i z hz
    rw [tower_step,step_level,step_raised]
    exact hz.transport (L.act i) (LinearMap.mulLeft _ (g i))
      (fun j he => by rw [← he]; exact hl i j)

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [Fintype I] {B A : Type} [Finite B] [CommRing A] {d : M → ℕ} {R : PosReal}

variable [Algebra (PadicResidueField p) A] (V : Basis M (PadicResidueField p) A)
    (D L : Action p I R d) (r : B → M) (g : I → A)

theorem lift_tower {G : Grading (PadicResidueField p) A}
    (hc : ∀ n, G.layer n = slice V d n)
    (h : Free (d ∘ r) g (V ∘ r) G) (hf : ∀ n, Finite (tile d n))
    (hl : ∀ i m, Lift V (d m + 1) (L.act i (pt _ m)) (g i * V m))
    (hD : Limited D) (hL : Limited L)
    (hclose : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ i, ‖D.act i - L.act i‖ ≤ t * R.val) :
    ∃ E : CW p R (level (I:=I) (d ∘ r)) ≃L[ℂ_[p]] CW p R d,
      ∀ z, E (pt _ z) = tower D r z := by
  refine perturb_tower D L r hD hL hclose ?_
  refine change_of_basis (B:=V) (change L r hL) (shell_finite (d ∘ r) I)
    (cardinality V hc h hf) hf (raised g (V ∘ r)) h.indep (fun z => ?_)
  rw [change_pt]
  exact towers_lift V L r g hf hl z

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M] (p : ℕ) [Fact p.Prime] (R : PosReal) (d : M →+ ℕ)

abbrev Moves := CW p R d →L[ℂ_[p]] CW p R d
def shift (a : M) : Moves p R d :=
  WeightedC0.mkCLM (fun m => pt _ (a+m)) (R.val ^ d a) (pow_nonneg R.property.le _)
    (fun m => by rw [pt_norm];simp [weights,map_add,pow_add])

theorem shift_pt (a m : M) : shift p R d a (pt _ m) = pt _ (a+m) := by
  unfold shift; apply mk_points

theorem shift_norm (a : M) : ‖shift p R d a‖ ≤ R.val ^ d a := by
  unfold shift; apply WeightedC0.norm_mkCLM_le

theorem shift_add (a b : M) :
    shift p R d (a+b) = shift p R d a * shift p R d b := by
  apply eq_points
  intro i
  change _ = shift p R d a (shift p R d b _)
  rw [shift_pt,shift_pt,shift_pt,add_assoc]

theorem shift_zero : shift p R d 0 = 1 := by
  apply eq_points
  intro i
  rw [shift_pt,zero_add,one_apply_eq_self]

theorem shift_comm (a b : M) : Commute (shift p R d a) (shift p R d b) := by
  change _ * _ = _ * _
  rw [← shift_add,← shift_add,add_comm]

theorem shift_pow (a : M) (n : ℕ) :
    shift p R d (n • a) = shift p R d a ^ n := by
  induction n with
  | zero => rw [zero_smul,shift_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,shift_add,ih,pow_succ]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M] (p : ℕ) [Fact p.Prime] (R : PosReal) (d : M →+ ℕ)

def euler (f : M →+ ℤ) : Moves p R d :=
  WeightedC0.diagCLM (fun m => (f m : ℂ_[p])) 1 zero_le_one
    (fun _ => norm_intCast_padicComplex_le_one _)

theorem euler_norm (f : M →+ ℤ) : ‖euler p R d f‖ ≤ 1 := by
  unfold euler; apply WeightedC0.norm_diagCLM_le

theorem euler_pt (f : M →+ ℤ) (m : M) : euler p R d f (pt _ m) = (f m : ℂ_[p]) • pt _ m := by
  apply WeightedC0.ext
  intro j
  rw [WeightedC0.smul_apply]
  change (f j : ℂ_[p]) * pt _ m j = _
  rw [pt_apply]
  split
  · next h => rw [h]
  · rw [mul_zero,mul_zero]

theorem euler_comm (f g : M →+ ℤ) :
    euler p R d f * euler p R d g = euler p R d g * euler p R d f := by
  apply eq_points
  intro j
  change euler p R d f (euler p R d g _) = euler p R d g (euler p R d f _)
  rw [euler_pt,euler_pt,map_smul,map_smul,euler_pt,euler_pt,smul_comm]

theorem euler_shift (f : M →+ ℤ) (a : M) :
    euler p R d f * shift p R d a =
      shift p R d a * euler p R d f + (f a : ℂ_[p]) • shift p R d a := by
  apply eq_points
  intro j
  change euler p R d f (shift p R d a _) =
    shift p R d a (euler p R d f _) + (f a : ℂ_[p]) • shift p R d a _
  rw [shift_pt,euler_pt,euler_pt,map_smul,shift_pt,map_add,Int.cast_add,add_smul,add_comm]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

theorem prime_gt_one (p : ℕ) [Fact p.Prime] : (1:ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

def mainR (p : ℕ) [Fact p.Prime] : PosReal := ⟨(p:ℝ)^dworkB p,Real.rpow_pos_of_pos (zero_lt_one.trans (prime_gt_one p)) _⟩
def auxR (p : ℕ) [Fact p.Prime] : PosReal := ⟨(p:ℝ)^dworkC p,Real.rpow_pos_of_pos (zero_lt_one.trans (prime_gt_one p)) _⟩

theorem auxR_gt (p : ℕ) [Fact p.Prime] : 1 < (auxR p).val :=
  Real.one_lt_rpow (prime_gt_one p) dworkC_pos

theorem radii_lt (p : ℕ) [Fact p.Prime] : (auxR p).val < (mainR p).val :=
  Real.rpow_lt_rpow_of_exponent_lt (prime_gt_one p)
    (dworkC_lt_inv_sub_one.trans (show 1 / ((p:ℝ)-1) < dworkB p from
      lt_add_of_pos_right _ (by norm_num : (0:ℝ)<1/4)))

theorem gamma_main (p : ℕ) [Fact p.Prime] : 1 < ‖dworkGamma p‖ * (mainR p).val := by
  change 1 < ‖dworkGamma p‖ * (p:ℝ)^dworkB p
  rw [← dworkEtaCoeff_zero,norm_dworkEtaCoeff_zero_mul_rpow]
  exact Real.one_lt_rpow (prime_gt_one _) (by norm_num)

theorem gamma_aux (p : ℕ) [Fact p.Prime] : ‖dworkGamma p‖ * (auxR p).val < 1 := by
  change ‖dworkGamma p‖ * (p:ℝ)^dworkC p < 1
  rw [norm_dworkGamma,← Real.rpow_add (zero_lt_one.trans (prime_gt_one p)),neg_div]
  exact Real.rpow_lt_one_of_one_lt_of_neg (prime_gt_one _) (by
    linarith only [dworkC_lt_inv_sub_one (p:=p)])

theorem gamma_pos (p : ℕ) [Fact p.Prime] : 0 < ‖dworkGamma p‖ := by
  rw [norm_dworkGamma]; exact Real.rpow_pos_of_pos (zero_lt_one.trans (prime_gt_one p)) _

theorem gamma_ne (p : ℕ) [Fact p.Prime] : dworkGamma p ≠ 0 :=
  norm_pos_iff.mp (gamma_pos p)

theorem gapR (p : ℕ) [Fact p.Prime] : (mainR p).val < (auxR p).val ^ p := by
  change (p:ℝ)^dworkB p < ((p:ℝ)^dworkC p)^p
  rw [← Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_lt_rpow_of_exponent_lt (prime_gt_one _) (by
    rw [mul_comm]; linarith only [dworkB_add_quarter_le_p_mul_dworkC (p:=p)])

end

/- Compute commutators for the corrected differential operators. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M] (R : PosReal) (d : M →+ ℕ) (a : M) (c : padicValSubring p)

instance space_maps {w : I → PosReal} {u : J → PosReal} :
    IsUltrametricDist (Space p w →L[ℂ_[p]] Space p u) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm ?_
  intro U V
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _))
  intro x
  refine (WeightedC0.norm_add_le_max (U x) (V x)).trans ?_
  rw [max_mul_of_nonneg _ _ (norm_nonneg x)]
  exact max_le_max (U.le_opNorm _) (V.le_opNorm _)

def term (n : ℕ) : Moves p R d :=
  ((c:ℂ_[p]) ^ n) • shift p R d (n • a)

def etaTerm (m : ℕ) : Moves p R d :=
  dworkEtaCoeff p m • term R d a c (p^m)

def eta : Moves p R d := ∑' m : ℕ, etaTerm R d a c m

theorem term_norm (ha : d a = 1) (n : ℕ) :
    ‖term R d a c n‖ ≤ R.val ^ n := by
  rw [term,norm_smul,norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) c.property)).trans ?_
  simpa [map_nsmul,ha] using shift_norm p R d (n • a)

theorem eta_norm (ha : d a = 1) (hr : R.val ≤ (mainR p).val) (m : ℕ) :
    ‖etaTerm R d a c m‖ ≤ ‖dworkEtaCoeff p m‖ * (p:ℝ) ^ (dworkB p * (p^m : ℝ)) := by
  rw [etaTerm,norm_smul]
  refine mul_le_mul_of_nonneg_left ((term_norm R d a c ha _).trans ?_) (norm_nonneg _)
  refine (pow_le_pow_left₀ R.property.le hr _).trans_eq ?_
  change ((p:ℝ) ^ dworkB p) ^ (p^m : ℕ) = _
  rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_pow]

theorem eta_summable (ha : d a = 1) (hr : R.val ≤ (mainR p).val) :
    Summable (etaTerm R d a c) := by
  have hp := prime_gt_one p
  have hp0 := zero_lt_one.trans hp
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero,Nat.cofinite_eq_atTop]
  let t := (p:ℝ)^(-(3:ℝ)/4)
  have ht : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)
  have ht0 : 0 ≤ t := (Real.rpow_pos_of_pos hp0 _).le
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht).const_mul (p:ℝ)
  rw [mul_zero] at hg
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hg
  refine ((eta_norm R d a c ha hr n).trans (norm_dworkEtaCoeff_mul_rpow_le n)).trans ?_
  have hn : (n:ℝ) ≤ (p:ℝ)^n := by exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  unfold t
  rw [← Real.rpow_mul_natCast hp0.le]
  conv_rhs => lhs; rw [← Real.rpow_one (p:ℝ)]
  rw [← Real.rpow_add hp0]
  exact Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M] (R : PosReal) (d : M →+ ℕ) (a : M) (c : padicValSubring p)

theorem eta_remainder (ha : d a = 1) :
    ‖eta (mainR p) d a c - dworkGamma p • ((c:ℂ_[p]) • shift p (mainR p) d a)‖ ≤ 1 := by
  have h0 : etaTerm (mainR p) d a c 0 =
      dworkGamma p • ((c:ℂ_[p]) • shift p (mainR p) d a) := by
    rw [etaTerm,term,dworkEtaCoeff_zero,pow_zero,pow_one,one_smul]
  rw [← h0,eta,(eta_summable _ _ _ _ ha le_rfl).tsum_eq_zero_add,add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one (fun i => ?_)
  exact ((eta_norm _ d a c ha le_rfl (i+1)).trans
    (norm_dworkEtaCoeff_tail (Nat.succ_pos i))).trans
    (Real.rpow_lt_one_of_one_lt_of_neg (prime_gt_one _) (by norm_num)).le

theorem term_comm (b : M) (l : padicValSubring p) (s n : ℕ) :
    Commute (term R d a c s) (term R d b l n) :=
  ((shift_comm _ _ _ _ _).smul_left _).smul_right _

theorem eta_comm (b : M) (l : padicValSubring p) :
    Commute (eta R d a c) (eta R d b l) := by
  unfold eta
  exact Commute.tsum_left _ fun i => Commute.tsum_right _ fun j =>
    ((term_comm _ _ _ _ _ _ _ _).smul_left _).smul_right _

theorem euler_term (f : M →+ ℤ) (n : ℕ) :
    euler p R d f * term R d a c n - term R d a c n * euler p R d f =
      ((n:ℂ_[p]) * f a) • term R d a c n := by
  rw [term,mul_smul_comm,smul_mul_assoc,← smul_sub,euler_shift,add_sub_cancel_left,
    map_nsmul,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,smul_comm]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable [AddCommMonoid M] (R : PosReal) (d : M →+ ℕ) (a : M) (c : padicValSubring p)

def diff (f : M →+ ℤ) (T : Moves p R d) := euler p R d f * T - T * euler p R d f

theorem diff_smul (f : M →+ ℤ) (s : ℂ_[p]) (T : Moves p R d) :
    diff R d f (s • T) = s • diff R d f T := by
  rw [diff,mul_smul_comm,smul_mul_assoc,← smul_sub,diff]

theorem diff_sum {J : Type} [Fintype J] (f : M →+ ℤ) (T : J → Moves p R d) :
    diff R d f (∑ j, T j) = ∑ j, diff R d f (T j) := by
  simp only [diff,mul_sum,sum_mul,sum_sub_distrib]

theorem diff_tsum {J : Type} (f : M →+ ℤ) {T : J → Moves p R d} (h : Summable T) :
    diff R d f (∑' j, T j) = ∑' j, diff R d f (T j) := by
  simp only [diff]
  rw [(h.mul_left _).tsum_sub (h.mul_right _),h.tsum_mul_left,h.tsum_mul_right]

theorem cross_diff (f g : M →+ ℤ) (ha : d a = 1) (hr : R.val ≤ (mainR p).val) :
    diff R d f ((g a : ℂ_[p]) • eta R d a c) =
    diff R d g ((f a : ℂ_[p]) • eta R d a c) := by
  have hs := eta_summable R d a c ha hr
  rw [eta,← hs.tsum_const_smul,← hs.tsum_const_smul,
    diff_tsum R d f (hs.const_smul _),diff_tsum R d g (hs.const_smul _)]
  refine tsum_congr fun m => ?_
  simp only [diff_smul,etaTerm]
  unfold diff
  rw [euler_term,euler_term]
  simp only [smul_smul]
  congr 1
  ring

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype S] [AddCommMonoid M] (R : PosReal) (d : M →+ ℕ)
    (a : S → M) (c : S → padicValSubring p)

def leading (f : M →+ ℤ) : Moves p R d :=
  ∑ e, ((f (a e):ℂ_[p]) * (c e:ℂ_[p])) • shift p R d (a e)

def corrector (f : M →+ ℤ) : Moves p R d :=
  ∑ e, (f (a e):ℂ_[p]) • eta R d (a e) (c e)

def twisted (f : M →+ ℤ) := euler p R d f + corrector R d a c f

def connection (f : M →+ ℤ) := (dworkGamma p)⁻¹ • twisted R d a c f

theorem leading_comm (f g : M →+ ℤ) :
    Commute (leading R d a c f) (leading R d a c g) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    ((shift_comm _ _ _ _ _).smul_left _).smul_right _

theorem corrector_comm (f g : M →+ ℤ) :
    Commute (corrector R d a c f) (corrector R d a c g) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    ((eta_comm _ _ _ _ _ _).smul_left _).smul_right _

theorem connection_comm (f g : M →+ ℤ) (ha : ∀ e, d (a e) = 1) (hr : R.val ≤ (mainR p).val) :
    Commute (connection R d a c f) (connection R d a c g) := by
  suffices h : Commute (twisted R d a c f) (twisted R d a c g) from (h.smul_left _).smul_right _
  have h : diff R d f (corrector R d a c g) = diff R d g (corrector R d a c f) := by
    rw [corrector,corrector,diff_sum,diff_sum]
    exact sum_congr rfl fun e _ => cross_diff R d _ _ _ _ (ha e) hr
  unfold diff at h
  change _ * _ = _ * _
  rw [twisted,twisted,add_mul,add_mul,mul_add,mul_add,mul_add,mul_add,euler_comm,
    (corrector_comm R d a c f g).eq]
  rw [sub_eq_sub_iff_add_eq_add] at h
  linear_combination (norm:=abel) h

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype S] [AddCommMonoid M] (R : PosReal) (d : M →+ ℕ)
    (a : S → M) (c : S → padicValSubring p)

theorem leading_norm (f : M →+ ℤ) (ha : ∀ e, d (a e) = 1) :
    ‖leading R d a c f‖ ≤ R.val := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg R.property.le fun i _ => ?_
  rw [norm_smul,norm_mul]
  have h := shift_norm p R d (a i)
  rw [ha,pow_one] at h
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_padicComplex_le_one _)).trans (c i).property)).trans h

theorem corrector_bound (f : M →+ ℤ) (ha : ∀ e, d (a e) = 1) :
    ‖corrector (mainR p) d a c f - dworkGamma p • leading (mainR p) d a c f‖ ≤ 1 := by
  rw [corrector,leading,Finset.smul_sum,← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [← smul_smul,smul_comm (dworkGamma p),← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_padicComplex_le_one _)).trans
    (eta_remainder d (a i) (c i) (ha i))

theorem small_difference (f : M →+ ℤ) (ha : ∀ e, d (a e) = 1) :
    ‖connection (mainR p) d a c f - leading (mainR p) d a c f‖ ≤ ‖dworkGamma p‖⁻¹ := by
  let L := leading (mainR p) d a c f
  have h : connection (mainR p) d a c f - L = (dworkGamma p)⁻¹ •
      (euler p (mainR p) d f + (corrector (mainR p) d a c f - dworkGamma p • L)) := by
    rw [← add_sub_assoc,smul_sub,inv_smul_smul₀ (gamma_ne p)]
    rfl
  rw [h,norm_smul,norm_inv]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (euler_norm _ _ _ _) (corrector_bound d a c f ha))

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype S] [Fintype I]
namespace Fan
variable (F : Fan I S) (c : S → padicValSubring p)

def coord (i : I) : F.cone →+ ℤ where
  toFun m := m.val i
  map_zero' := rfl
  map_add' _ _ := rfl

def low : Action p I (mainR p) F.degree where
  act i := leading (mainR p) F.degree F.point c (F.coord i)
  comm _ _ := leading_comm _ _ _ _ _ _

def D : Action p I (mainR p) F.degree where
  act i := connection (mainR p) F.degree F.point c (F.coord i)
  comm _ _ := connection_comm _ _ _ _ _ _ F.degree_point le_rfl

theorem low_bound : Limited (F.low c) :=
  fun _ => leading_norm _ _ _ _ _ F.degree_point

theorem distance :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ i,
      ‖(F.D c).act i - (F.low c).act i‖ ≤ t * (mainR p).val := by
  have hr := (mainR p).property
  refine ⟨‖dworkGamma p‖⁻¹ / (mainR p).val,by positivity,?_,fun i => ?_⟩
  · rw [div_lt_iff₀ hr,one_mul,inv_lt_iff_one_lt_mul₀ (gamma_pos p)]
    rw [mul_comm]; exact gamma_main p
  rw [div_mul_cancel₀ _ hr.ne']
  exact small_difference F.degree F.point c _ F.degree_point

theorem boundD : Limited (F.D c) := by
  obtain ⟨t,_,ht,h⟩ := F.distance c
  intro i
  have he : (F.D c).act i = ((F.D c).act i - (F.low c).act i) + (F.low c).act i :=
    (sub_add_cancel _ _).symm
  rw [he]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((h i).trans (mul_le_of_le_one_left (mainR p).property.le ht.le)) (F.low_bound c i))
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype S] [Fintype I]
namespace Fan
variable (F : Fan I S) (c : S → padicValSubring p)

def residue (e : S) := padicRed p (c e)

theorem low_pt (i : I) (m : F.cone) :
    (F.low c).act i (pt _ m) =
      ∑ e, ((F.ray e i : ℂ_[p]) * (c e:ℂ_[p])) • pt (weights (mainR p) F.degree) (F.point e + m) := by
  change leading _ _ _ _ _ _ = _
  rw [leading,sum_apply]
  exact sum_congr rfl fun e _ => by rw [smul_apply,shift_pt]; rfl

theorem low_lift (i : I) (m : F.cone) :
    Lift (mon (PadicResidueField p)) (F.degree m + 1)
      ((F.low c).act i (pt _ m)) (F.deriv (residue c) i * mon _ m) := by
  rw [F.low_pt,deriv,Finset.sum_mul]
  apply Lift.sum
  intro e
  let s : padicValSubring p := F.ray e i * c e
  have hs : (s:ℂ_[p]) = (F.ray e i : ℂ_[p]) * (c e:ℂ_[p]) := by simp [s]
  have hr : padicRed p s = (F.ray e i : PadicResidueField p) * residue c e := by
    simp [s,residue]
  have h := (Lift.seed (p:=p) (d:=F.degree) (R:=mainR p)
    (B:=mon (PadicResidueField p)) (F.point e + m)).smul s
  rw [hs,hr,map_add,F.degree_point,Nat.add_comm] at h
  rw [smul_mul_assoc,mon_mul]
  exact h
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype S] [Fintype I]
namespace Fan
variable (F : Fan I S) (c : S → padicValSubring p)

abbrev space := CW p (mainR p) F.degree

theorem normal (h : F.ND (residue c)) :
    ∃ (B : Type) (_ : Fintype B) (r : B → F.cone)
      (E : CW p (mainR p) (level (I:=I) (F.degree ∘ r)) ≃L[ℂ_[p]] F.space (p:=p)),
      Fintype.card B ≤ F.bound ∧ ∀ z, E (pt _ z) = tower (F.D c) r z := by
  obtain ⟨B,hB,r,hc,hr⟩ := F.basis h
  have hb : ∃ E : CW p (mainR p) (level (I:=I) (F.degree ∘ r)) ≃L[ℂ_[p]] F.space (p:=p),
      ∀ z, E (pt _ z) = tower (F.D c) r z :=
    lift_tower (mon (M:=F.cone) (PadicResidueField p)) (F.D c) (F.low c) r (F.deriv (residue c))
      (G:=F.thin.grading _ F.degree) (fun _ => rfl) hr F.thin.small
      (F.low_lift c) (F.boundD c) (F.low_bound c) (F.distance c)
  let _ := Fintype.ofFinite B
  obtain ⟨E,hE⟩ := hb
  rw [Nat.card_eq_fintype_card] at hc
  exact ⟨B,inferInstance,r,E,hc,hE⟩
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

theorem frames_trace {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Fintype I] [DecidableEq I] (l : I → V →ₗ[k] k) (e v : I → V)
    (h : ∀ i j, l i (e j) = if i = j then 1 else 0)
    (hv : ∀ i, e i ∈ Submodule.span k (Set.range v))
    (T : V →ₗ[k] V) (A : Matrix I I k)
    (ht : ∀ i j, l i (T (v j)) = ∑ s, A s j * l i (v s)) :
    (∑ i, l i (T (e i))) = ∑ i, A i i := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (hv i)
  let C : Matrix I I k := Matrix.of fun i j => c j i
  let P : Matrix I I k := Matrix.of fun i j => l i (v j)
  have hp : P*C = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply,← h,← hc j,map_sum]
    exact sum_congr rfl fun s _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  have hh : C*P = 1 := mul_eq_one_comm.mp hp
  have he : (∑ i, l i (T (e i))) = (P*A*C).trace := by
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply,Matrix.mul_apply,← hc i,map_sum,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul,smul_eq_mul,ht,Matrix.mul_apply,mul_comm]
    exact congrArg (fun z => z * c i j) (sum_congr rfl fun s _ => mul_comm _ _)
  rw [he,Matrix.trace_mul_cycle,hh,one_mul]
  rfl

end

/- Pass to a finite complement of the relations. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {B : Type} [Fintype I] {R : PosReal} {b : B → ℕ}

abbrev Flat (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (R : PosReal) (b : B → ℕ) :=
  CW p R (level (I:=I) b)

abbrev OP (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (R : PosReal) (b : B → ℕ) :=
  Flat p I R b →L[ℂ_[p]] Flat p I R b

abbrev vec (R : PosReal) (b : B → ℕ) (z : Frame I B) : Flat p I R b := pt _ z

def axis (p : ℕ) [Fact p.Prime] (R : PosReal) (b : B → ℕ) (i : I) : OP p I R b :=
  WeightedC0.mkCLM (fun z => vec R b (step i z)) R.val R.property.le (fun z => by
    rw [vec,pt_norm]; simp only [weights,PosReal.pow_val,step_level,pow_succ']; exact le_rfl)

theorem axis_pt (i : I) (z : Frame I B) :
    axis p R b i (vec R b z) = vec R b (step i z) := by
  unfold axis; apply mk_points

theorem axis_comm (p : ℕ) [Fact p.Prime] (R : PosReal) (b : B → ℕ) (i j : I) :
    Commute (axis p R b i) (axis p R b j) := by
  change _ * _ = _ * _
  apply eq_points
  intro z
  change axis p R b i (axis p R b j (vec R b z)) =
    axis p R b j (axis p R b i (vec R b z))
  rw [axis_pt,axis_pt,axis_pt,axis_pt]
  exact congrArg (vec (p:=p) R b) (Prod.ext (add_left_comm _ _ _) rfl)

def depth (z : Frame I B) := ∑ i, z.1 i

theorem depth_step (i : I) (z : Frame I B) : depth (step i z) = depth z + 1 := by
  simpa [level,depth] using step_level (fun _ => 0) i z

theorem depth_zero (z : Frame I B) : depth z = 0 ↔ z.1 = 0 := by
  simp [depth,funext_iff]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {B : Type} [Fintype I] {R : PosReal} {b : B → ℕ}

def keep (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (R : PosReal) (b : B → ℕ) (n : ℕ) :
    OP p I R b :=
  WeightedC0.diagCLM (fun z => if depth z = n then 1 else 0) 1 zero_le_one
    (fun z => by split <;> simp)

theorem keep_apply (n : ℕ) (x : Flat p I R b) (z : Frame I B) :
    keep p I R b n x z = if depth z = n then x z else 0 := by
  change (if depth z = n then (1 : ℂ_[p]) else 0) * x z = _
  rw [ite_mul,one_mul,zero_mul]

theorem keep_pt (n : ℕ) (z : Frame I B) :
    keep p I R b n (vec R b z) = if depth z = n then vec R b z else 0 := by
  apply WeightedC0.ext
  intro u
  rw [keep_apply]
  by_cases h : u = z
  · subst u; split <;> rfl
  · have hz : vec (p:=p) R b z u = 0 := (pt_apply z u).trans (ite_eq_right h)
    rw [hz,ite_self]; split <;> first | exact hz.symm | rfl

theorem keep_axis (n : ℕ) (i : I) (x : Flat p I R b) :
    keep p I R b (n+1) (axis p R b i x) = axis p R b i (keep p I R b n x) := by
  have h : (keep p I R b (n+1)).comp (axis p R b i) =
      (axis p R b i).comp (keep p I R b n) := by
    apply eq_points
    intro z
    change keep p I R b (n+1) (axis p R b i (vec R b z)) = axis p R b i (keep p I R b n (vec R b z))
    rw [axis_pt,keep_pt,keep_pt ,depth_step]
    simp only [Nat.add_right_cancel_iff]
    split <;> simp only [axis_pt,map_zero]
  exact DFunLike.congr_fun h x

theorem keep_zero_axis (i : I) (x : Flat p I R b) :
    keep p I R b 0 (axis p R b i x) = 0 := by
  have h : (keep p I R b 0).comp (axis p R b i) = 0 := by
    apply eq_points
    intro z
    change keep p I R b 0 (axis p R b i (vec R b z)) = 0
    rw [axis_pt,keep_pt,depth_step,ite_eq_right (Nat.succ_ne_zero _)]
  exact DFunLike.congr_fun h x

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {B : Type} [Fintype I] {R : PosReal} {b : B → ℕ}

def floorMap (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (R : PosReal) (b : B → ℕ) :
    Flat p I R b →ₗ[ℂ_[p]] (B → ℂ_[p]) where
  toFun x j := x (0,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype B]

def sectionMap (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (R : PosReal) (b : B → ℕ) :
    (B → ℂ_[p]) →ₗ[ℂ_[p]] Flat p I R b :=
  Fintype.linearCombination _ fun j => vec R b (0,j)

theorem section_pi (j : B) :
    sectionMap p I R b (Pi.single j 1) = vec R b (0,j) := by
  rw [sectionMap,Fintype.linearCombination_apply]
  simp [Pi.single_apply,ite_smul]

theorem section_floor (x : Flat p I R b) :
    sectionMap p I R b (floorMap p I R b x) = keep p I R b 0 x := by
  rw [sectionMap,Fintype.linearCombination_apply]
  apply WeightedC0.ext
  rintro ⟨a,j⟩
  rw [keep_apply,WeightedC0.sum_apply]
  simp only [WeightedC0.smul_apply,vec,pt_apply,Prod.mk.injEq,mul_ite,mul_one,mul_zero,depth_zero]
  by_cases h : a = 0
  · subst a; simp [floorMap]
  · simp [h]

theorem floor_section (x : B → ℂ_[p]) :
    floorMap p I R b (sectionMap p I R b x) = x := by
  funext j
  change sectionMap p I R b x (0,j) = _
  rw [sectionMap,Fintype.linearCombination_apply,WeightedC0.sum_apply]
  simp [vec,pt_apply]

def bottom (T : OP p I R b) : End ℂ_[p] (B → ℂ_[p]) :=
  (floorMap p I R b).comp (T.toLinearMap.comp (sectionMap p I R b))

theorem bottom_pi (T : OP p I R b) (j l : B) :
    bottom T (Pi.single j 1) l = T (vec R b (0,j)) (0,l) := by
  change T (sectionMap p I R b (Pi.single j 1)) (0,l) = _
  rw [section_pi]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {B : Type} [Fintype I] {R : PosReal} {b : B → ℕ}

def Stable (T : OP p I R b) : Prop :=
  ∀ x, keep p I R b 0 (T x) = keep p I R b 0 (T (keep p I R b 0 x))

theorem stable_of_shift (T : OP p I R b)
    (h : ∀ i x, keep p I R b 0 (T (axis p R b i x)) = 0) : Stable T := by
  let K := keep p I R b 0
  have he : K.comp T = (K.comp T).comp K := by
    apply eq_points
    have hu (z : Frame I B) : K (T (vec R b z)) = K (T (K (vec R b z))) := by
      revert z
      apply induct_frame
      · intro j
        rw [show K (vec R b (0,j)) = vec R b (0,j) from (keep_pt _ _).trans
          (ite_eq_left ((depth_zero _).mpr rfl))]
      · intro i z _
        rw [← axis_pt,show K (axis p R b i (vec R b z)) = 0 from keep_zero_axis _ _,
          map_zero,map_zero]
        exact h _ _
    exact hu
  exact fun x => DFunLike.congr_fun he x

theorem stable_floor {T : OP p I R b} (h : Stable T) (x : Flat p I R b) :
    floorMap p I R b (T x) = floorMap p I R b (T (keep p I R b 0 x)) := by
  funext j
  have he := DFunLike.congr_fun (h x) ((0,j):Frame I B)
  rw [keep_apply,keep_apply,ite_eq_left ((depth_zero _).mpr rfl),
    ite_eq_left ((depth_zero _).mpr rfl)] at he
  exact he

variable [Fintype B]

theorem flat_intertwine {T : OP p I R b} (h : Stable T) (x : Flat p I R b) :
    floorMap p I R b (T x) = bottom T (floorMap p I R b x) := by
  rw [stable_floor h,← section_floor]
  rfl

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {B : Type} [Fintype I] {R : PosReal} {b : B → ℕ}

def direction (R : PosReal) (b : B → ℕ) : (I → ℂ_[p]) →ₗ[ℂ_[p]] OP p I R b :=
  Fintype.linearCombination _ (axis p R b)

theorem direct_apply (c : I → ℂ_[p]) (x : Flat p I R b) :
    direction R b c x = ∑ i, c i • axis p R b i x := by
  rw [direction,Fintype.linearCombination_apply,sum_apply]
  exact sum_congr rfl fun i _ => rfl

theorem direct_single (i : I) : direction (p:=p) (I:=I) R b (Pi.single i 1) = axis p R b i := by
  rw [direction,Fintype.linearCombination_apply]
  simp [Pi.single_apply,ite_smul]

theorem direct_comm (c l : I → ℂ_[p]) : Commute (direction R b c) (direction R b l) := by
  simp only [direction,Fintype.linearCombination_apply]
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    ((axis_comm _ _ _ _ _).smul_left _).smul_right _

theorem keep_direct (n : ℕ) (c : I → ℂ_[p]) (x : Flat p I R b) :
    keep p I R b (n+1) (direction R b c x) = direction R b c (keep p I R b n x) := by
  simp only [direct_apply,map_sum,map_smul,keep_axis]

theorem keep_zero_direct (c : I → ℂ_[p]) (x : Flat p I R b) :
    keep p I R b 0 (direction R b c x) = 0 := by
  simp only [direct_apply,map_sum,map_smul,keep_zero_axis,smul_zero,sum_const_zero]

def LinearStep (T : OP p I R b) (A : End ℂ_[p] (I → ℂ_[p])) : Prop :=
  ∀ c x, T (direction R b c x) = direction R b (A c) (T x)

theorem LinearStep.stable {T : OP p I R b} {A} (h : LinearStep T A) : Stable T := by
  apply stable_of_shift
  intro i x
  rw [← direct_single,h,keep_zero_direct]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {B : Type} [Fintype I] {R : PosReal} {b : B → ℕ}
variable (P : Basis I ℂ_[p] (I → ℂ_[p]))

def axes (R : PosReal) (b : B → ℕ) : Family I (OP p I R b) :=
  ⟨fun i => direction R b (P i),fun _ _ => direct_comm _ _⟩

def turned (R : PosReal) (b : B → ℕ) (z : Frame I B) : Flat p I R b :=
  (axes P R b).action z.1 (vec R b (0,z.2))

theorem turn_base (R : PosReal) (b : B → ℕ) (j : B) :
    turned P R b (0,j) = vec R b (0,j) := by
  simp only [turned,Family.act_zero,one_apply_eq_self]

theorem turn_step (R : PosReal) (b : B → ℕ) (i : I) (z : Frame I B) :
    turned P R b (step i z) = direction R b (P i) (turned P R b z) := by
  rw [turned,Family.act_step]
  rfl

def generated (R : PosReal) (b : B → ℕ) (n : ℕ) : Submodule ℂ_[p] (Flat p I R b) :=
  Submodule.span ℂ_[p] (Set.range fun z : tile (depth (I:=I) (B:=B)) n => turned P R b z.val)

theorem next_gen (c : I → ℂ_[p]) {n : ℕ} {x : Flat p I R b}
    (hx : x ∈ generated P R b n) : direction R b c x ∈ generated P R b (n+1) := by
  have h₁ (i : I) : direction R b (P i) x ∈ generated P R b (n+1) := by
    unfold generated at hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨z,rfl⟩ := h
      exact Submodule.subset_span ⟨⟨step i z.val,by rw [depth_step,z.property]⟩,turn_step _ _ _ _ _⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul _ _ _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ _ h₁
  rw [← P.sum_repr c,map_sum,sum_apply]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul,smul_apply]; exact Submodule.smul_mem _ _ (h₁ i)

theorem in_gen (R : PosReal) (b : B → ℕ) (z : Frame I B) :
    vec R b z ∈ generated P R b (depth z) := by
  revert z
  apply induct_frame
  · intro j; exact Submodule.subset_span ⟨⟨(0,j),rfl⟩,turn_base _ _ _ _⟩
  · intro i z hz
    rw [depth_step,← axis_pt,← direct_single]
    exact next_gen P _ hz

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {B : Type} [Fintype I] {R : PosReal} {b : B → ℕ}
variable (P : Basis I ℂ_[p] (I → ℂ_[p]))

def multi (u : I → ℂ_[p]) (a : I → ℕ) : ℂ_[p] := ∏ i, u i ^ a i

theorem multi_step (u : I → ℂ_[p]) (i : I) (z : Frame I B) :
    multi u (step i z).1 = u i * multi u z.1 := by
  simp only [multi,step,Pi.add_apply,pow_add,prod_mul_distrib]
  simp [Pi.single_apply,pow_ite]

variable {T : OP p I R b} {A : End ℂ_[p] (I → ℂ_[p])}
    (h : LinearStep T A) (u : I → ℂ_[p]) (he : ∀ i, A (P i) = u i • P i)
include h he

theorem turn_moved (i : I) (x : Flat p I R b) :
    T (direction R b (P i) x) = u i • direction R b (P i) (T x) := by
  rw [h,he,map_smul,smul_apply]

theorem turn_sum [Fintype B] (z : Frame I B) :
    keep p I R b (depth z) (T (turned P R b z)) =
      ∑ j, (multi u z.1 * bottom T (Pi.single z.2 1) j) • turned P R b (z.1,j) := by
  revert z
  apply induct_frame
  · intro l
    rw [turn_base,(depth_zero ((0,l):Frame I B)).mpr rfl,← section_floor]
    simp only [sectionMap,Fintype.linearCombination_apply,turn_base,bottom_pi,multi,
      Pi.zero_apply,pow_zero,prod_const_one,one_mul]
    rfl
  intro i z hz
  rw [depth_step,turn_step,turn_moved P h u he,map_smul,keep_direct,hz,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  change u i • direction R b (P i) _ = (_ : ℂ_[p]) • turned P R b (step i (z.1,j))
  rw [turn_step,map_smul,smul_smul,multi_step,mul_assoc]
  rfl

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {B : Type} [Fintype I] {R : PosReal} {b : B → ℕ}
variable (P : Basis I ℂ_[p] (I → ℂ_[p]))

abbrev Tier (I B : Type) [Fintype I] (n : ℕ) := tile (depth (I:=I) (B:=B)) n

theorem finite_tier [Finite B] (n : ℕ) : Finite (Tier I B n) := by
  have e : depth (I:=I) (B:=B) = level (fun _ => 0) := funext fun z => by simp [depth,level]
  rw [Tier,e]
  exact shell_finite _ _ _

variable [Fintype B] {T : OP p I R b} {A : End ℂ_[p] (I → ℂ_[p])}
    (h : LinearStep T A) (u : I → ℂ_[p]) (he : ∀ i, A (P i) = u i • P i)

def tierEntry (T : OP p I R b) (u : I → ℂ_[p]) (z y : Frame I B) : ℂ_[p] :=
  if z.1 = y.1 then multi u y.1 * bottom T (Pi.single y.2 1) z.2 else 0

include h he

theorem tier_eq (n : ℕ) [Fintype (Tier I B n)] (z : Tier I B n) :
    keep p I R b n (T (turned P R b z.val)) =
      ∑ j : Tier I B n, tierEntry T u j.val z.val • turned P R b j.val := by
  have hq := turn_sum P h u he z.val
  rw [z.property] at hq
  refine hq.trans ?_
  let e : B → Tier I B n := fun j => ⟨(z.val.1,j),z.property⟩
  refine Fintype.sum_of_injective e (fun _ _ ht => congrArg (fun z => z.val.2) ht) _ _ ?_ ?_
  · intro i hi
    have hn : i.val.1 ≠ z.val.1 := fun he => hi ⟨i.val.2,Subtype.ext (Prod.ext he.symm rfl)⟩
    rw [tierEntry,ite_eq_right hn,zero_smul]
  · intro j
    rw [tierEntry,ite_eq_left rfl]

theorem tier_trace (n : ℕ) [Fintype (Tier I B n)] :
    ∑ i : Tier I B n, matrixEntry T i.val i.val =
      ∑ i : Tier I B n, multi u i.val.1 * bottom T (Pi.single i.val.2 1) i.val.2 := by
  let L (i : Tier I B n) := (WeightedC0.coordCLM (p:=p)
    (w:=weights R (level (I:=I) b)) i.val).toLinearMap
  let H : Matrix (Tier I B n) (Tier I B n) ℂ_[p] := Matrix.of fun i j => tierEntry T u i.val j.val
  refine (frames_trace L (fun i => vec R b i.val) (fun i => turned P R b i.val)
    ?_ ?_ T.toLinearMap H ?_).trans ?_
  · intro i j
    change vec (p:=p) R b j.val i.val = _
    rw [pt_apply]
    simp only [Subtype.val_inj]
  · intro i
    have hh := in_gen P R b i.val
    rw [i.property] at hh
    exact hh
  · intro i j
    have hh := congrArg (L i) (tier_eq P h u he n j)
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    change keep p I R b n _ i.val = _ at hh
    rw [keep_apply,ite_eq_left i.property] at hh
    exact hh
  · exact sum_congr rfl fun i _ => by simp [H,tierEntry]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

theorem multi_bound [Fintype I] {u : I → ℂ_[p]} (hu : ∀ i, ‖u i‖ < 1) (a : I → ℕ) :
    ‖multi u a‖ ≤ 1 := by
  rw [multi,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hu i).le

theorem sum_multi [Fintype I] (u : I → ℂ_[p]) (hu : ∀ i, ‖u i‖ < 1) :
    HasSum (multi u) (∏ i, (1 - u i)⁻¹) := by
  revert u
  refine Fintype.induction_empty_option (P:=fun I _ =>
    ∀ u : I → ℂ_[p], (∀ i, ‖u i‖ < 1) → HasSum (multi u) (∏ i, (1 - u i)⁻¹)) ?_ ?_ ?_ I
  · intro I J _ e h u hu
    let _ := Fintype.ofEquiv J e.symm
    let g := Equiv.arrowCongr e (Equiv.refl ℕ)
    apply g.hasSum_iff.mp
    have hv := h (u ∘ e) (fun i => hu _)
    rw [← e.prod_comp (fun i => (1 - u i)⁻¹)]
    convert hv using 1
    funext a
    rw [Function.comp_apply,multi,← e.prod_comp]
    simp [multi,g]
    rfl
  · intro u _
    have h := hasSum_fintype (multi u)
    simpa [multi] using h
  · intro I _ h u hu
    let e := Equiv.piOptionEquivProd (β:=fun _ : Option I => ℕ)
    let h₁ := hasSum_geometric_of_norm_lt_one (hu none)
    let h₂ := h (fun i => u (some i)) (fun i => hu _)
    have h₃ := h₁.mul h₂ (summable_prod_mul h₁.summable h₂.summable zero_le_one
      (fun i => by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hu _).le)
      (multi_bound (fun i => hu (some i))))
    rw [Fintype.prod_option]
    convert e.hasSum_iff.mpr h₃ using 1
    funext a
    rw [multi,Fintype.prod_option]
    rfl

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {B : Type} [Fintype I] {R : PosReal} {b : B → ℕ}

variable [Fintype B]

theorem frame_sum {u : I → ℂ_[p]} (hu : ∀ i, ‖u i‖ < 1) (g : B → ℂ_[p]) :
    HasSum (fun z : Frame I B => multi u z.1 * g z.2)
      ((∏ i, (1 - u i)⁻¹) * ∑ j, g j) := by
  have ha := sum_multi u hu
  have hb := hasSum_fintype g
  let U := 1 + ∑ j, ‖g j‖
  have hp : 1 ≤ U := le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
  refine ha.mul hb (summable_prod_mul ha.summable hb.summable (zero_le_one.trans hp)
    (fun i => (multi_bound hu i).trans hp) ?_)
  intro j
  exact (single_le_sum (fun i _ => norm_nonneg (g i)) (mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem end_trace (G : End ℂ_[p] (B → ℂ_[p])) :
    LinearMap.trace ℂ_[p] _ G = ∑ j, G (Pi.single j 1) j := by
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ℂ_[p] B)]
  exact sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]

theorem flat_trace (T : OP p I R b) (ht : IsNuclear T)
    {A} (h : LinearStep T A) (P : Basis I ℂ_[p] (I → ℂ_[p])) (u : I → ℂ_[p])
    (he : ∀ i, A (P i) = u i • P i) (hu : ∀ i, ‖u i‖ < 1) :
    nuclearTrace T = (∏ i, (1 - u i)⁻¹) * LinearMap.trace ℂ_[p] _ (bottom T) := by
  rw [end_trace]
  have hx := (ht.summable_diag.hasSum.tsum_fiberwise depth).tsum_eq
  have hy := ((frame_sum hu (fun j => bottom T (Pi.single j 1) j)).tsum_fiberwise depth).tsum_eq
  refine hx.symm.trans (Eq.trans ?_ hy)
  refine tsum_congr fun n => ?_
  change (∑' i : Tier I B n, matrixEntry T i.val i.val) =
    ∑' i : Tier I B n, multi u i.val.1 * bottom T (Pi.single i.val.2 1) i.val.2
  let _ := @Fintype.ofFinite _ (finite_tier (I:=I) (B:=B) n)
  rw [tsum_fintype,tsum_fintype]
  exact tier_trace P h u he n

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Fintype I]

open Polynomial

theorem basis_end [IsAlgClosed k] [CharZero k] (A : End k V)
    {m : ℕ} (hm : 0 < m) (h : A^m = 1) (hd : finrank k V = Fintype.card I) :
    ∃ (P : Basis I k V) (u : I → k), ∀ i, A (P i) = u i • P i := by
  have hs : A.IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero
      ((separable_X_pow_sub_C (1:k) (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero).squarefree)
    simp [h]
  let Z := ⋃ t : k, (A.eigenspace t : Set V)
  have hz : Submodule.span k Z = ⊤ := by
    simp only [Z,Submodule.span_iUnion,Submodule.span_eq,hs.iSup_eigenspace_eq_top]
  obtain ⟨S,hS,hw,hl⟩ := exists_linearIndependent k Z
  rw [hz] at hw
  let B := Basis.mk hl (by rw [Subtype.range_coe]; exact hw.ge)
  let _ := @Fintype.ofFinite _ hl.finite
  let e : I ≃ S := Fintype.equivOfCardEq (hd.symm.trans (finrank_eq_card_basis B))
  have hb (i : I) : ∃ t : k, A ((B.reindex e.symm) i) = t • (B.reindex e.symm) i := by
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (hS (e i).property)
    simp only [Basis.reindex_apply,Equiv.symm_symm,B,Basis.mk_apply]
    exact ⟨t,End.mem_eigenspace_iff.mp ht⟩
  choose u hu using hb
  exact ⟨_,u,hu⟩

omit [FiniteDimensional k V] in
theorem eigen_det (A : End k V) (P : Basis I k V) (u : I → k) (h : ∀ i, A (P i) = u i • P i) :
    LinearMap.det (1 - A) = ∏ i, (1 - u i) := by
  have he : LinearMap.toMatrix P P (1 - A) = Matrix.diagonal (fun i => 1-u i) := by
    ext i j
    rw [LinearMap.toMatrix_apply,LinearMap.sub_apply,one_apply_eq_self,h,← P.coord_apply,
      map_sub,map_smul,smul_eq_mul,P.coord_apply,P.repr_self_apply]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij,Ne.symm hij]
  rw [← LinearMap.det_toMatrix P,he,Matrix.det_diagonal]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {B : Type} [Fintype I] {R : PosReal} {b : B → ℕ}

omit [Fintype I] in
theorem periodic_norm (A : End ℂ_[p] (I → ℂ_[p])) {m : ℕ}
    (hm : 0 < m) (h : A^m = 1) {v : I → ℂ_[p]} (hv : v ≠ 0)
    {u : ℂ_[p]} (he : A v = u • v) : ‖u‖ = 1 := by
  have hp (n : ℕ) : (A^n) v = u^n • v := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul,one_apply_eq_self]
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,he,smul_smul,pow_succ]
  have hw : u^m = 1 := by
    apply smul_left_injective ℂ_[p] hv
    dsimp only
    rw [← hp,h,one_apply_eq_self,one_smul]
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne' |>.mp
  rw [← norm_pow,hw,norm_one,one_pow]

theorem quotient_trace [Fintype B] (T : OP p I R b) (ht : IsNuclear T)
    (A : End ℂ_[p] (I → ℂ_[p])) {m : ℕ} (hm : 0 < m) (ha : A^m = 1)
    (q : ℂ_[p]) (hq : ‖q‖ < 1) (h : LinearStep T (q • A)) :
    LinearMap.det (1 - q • A) * nuclearTrace T = LinearMap.trace ℂ_[p] _ (bottom T) := by
  obtain ⟨P,u,hu⟩ := basis_end A hm ha (Module.finrank_pi ℂ_[p] (ι:=I))
  have he (i) : (q • A) (P i) = (q * u i) • P i := by
    rw [LinearMap.smul_apply,hu,smul_smul]
  have hlt (i) : ‖q * u i‖ < 1 := by
    rwa [norm_mul,periodic_norm A hm ha (P.ne_zero i) (hu i),mul_one]
  rw [eigen_det _ P _ he,flat_trace T ht h P _ he hlt,← mul_assoc,← prod_mul_distrib]
  have hn : ∀ i, 1 - q * u i ≠ 0 := fun i => sub_ne_zero.mpr fun e =>
    (hlt i).ne (by rw [← e,norm_one])
  simp [hn]

end

/- Compare the quotient trace with traces on the full spaces. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {d : M → ℕ} {R : PosReal} [Fintype I] {B : Type}
variable {D : Action p I R d}

structure Model (D : Action p I R d) (B : Type) where
  r : B → M
  E : Flat p I R (d ∘ r) ≃L[ℂ_[p]] CW p R d
  apply : ∀ z, E (vec R (d ∘ r) z) = tower D r z

def along (D : Action p I R d) : (I → ℂ_[p]) →ₗ[ℂ_[p]] (CW p R d →L[ℂ_[p]] CW p R d) :=
  Fintype.linearCombination _ D.act

def transports (D : Action p I R d) (T : CW p R d →L[ℂ_[p]] CW p R d)
    (A : End ℂ_[p] (I → ℂ_[p])) : Prop :=
  ∀ c x, T (along D c x) = along D (A c) (T x)

namespace Model
variable (N : Model D B)

theorem axis_eq (i : I) (x : Flat p I R (d ∘ N.r)) :
    N.E (axis p R (d ∘ N.r) i x) = D.act i (N.E x) := by
  have he : N.E.toContinuousLinearMap.comp (axis p R (d ∘ N.r) i) =
      (D.act i).comp N.E.toContinuousLinearMap := by
    apply eq_points
    intro z
    change N.E (axis p R (d ∘ N.r) i (vec R (d ∘ N.r) z)) =
      D.act i (N.E (vec R (d ∘ N.r) z))
    rw [axis_pt,N.apply,N.apply,tower_step]
  exact DFunLike.congr_fun he x

theorem turn_eq (c : I → ℂ_[p]) (x : Flat p I R (d ∘ N.r)) :
    N.E (direction R (d ∘ N.r) c x) = along D c (N.E x) := by
  rw [direct_apply,map_sum,along,Fintype.linearCombination_apply,sum_apply]
  exact sum_congr rfl fun i _ => by rw [map_smul,N.axis_eq,smul_apply]

def conjugate (T : CW p R d →L[ℂ_[p]] CW p R d) : OP p I R (d ∘ N.r) :=
  N.E.symm.toContinuousLinearMap.comp (T.comp N.E.toContinuousLinearMap)

theorem conjugate_eq (T : CW p R d →L[ℂ_[p]] CW p R d) (x : Flat p I R (d ∘ N.r)) :
    N.conjugate T x = N.E.symm (T (N.E x)) := rfl
end Model

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {d : M → ℕ} {R : PosReal} [Fintype I] {B : Type}
variable {D : Action p I R d}

namespace Model
variable (N : Model D B) {T : CW p R d →L[ℂ_[p]] CW p R d} {A : End ℂ_[p] (I → ℂ_[p])}

theorem carried (h : transports D T A) : LinearStep (N.conjugate T) A := by
  intro c x
  apply N.E.injective
  rw [N.conjugate_eq,N.conjugate_eq,N.turn_eq,N.turn_eq,N.E.apply_symm_apply,
    N.E.apply_symm_apply,h]

theorem conjugate_nuclear (ht : IsNuclear T) : IsNuclear (N.conjugate T) :=
  IsNuclear.comp_left _ (ht.comp_right _)

theorem conjugate_trace (ht : IsNuclear T) : nuclearTrace (N.conjugate T) = nuclearTrace T := by
  have he : (T.comp N.E.toContinuousLinearMap).comp N.E.symm.toContinuousLinearMap = T := by
    ext x
    change T (N.E (N.E.symm x)) = _
    rw [N.E.apply_symm_apply]
  rw [conjugate,← nuclearTrace_comp_comm (ht.comp_right _),he]

def project : CW p R d →ₗ[ℂ_[p]] (B → ℂ_[p]) :=
  (floorMap p I R (d ∘ N.r)).comp N.E.symm.toLinearEquiv.toLinearMap

theorem project_apply (x : CW p R d) (j : B) : N.project x j = N.E.symm x (0,j) := rfl

variable [Fintype B]
def includeBase : (B → ℂ_[p]) →ₗ[ℂ_[p]] CW p R d :=
  N.E.toLinearEquiv.toLinearMap.comp (sectionMap p I R (d ∘ N.r))

theorem split (y : B → ℂ_[p]) : N.project (N.includeBase y) = y := by
  change floorMap _ _ _ _ (N.E.symm (N.E _)) = _
  rw [N.E.symm_apply_apply,floor_section]

theorem onto : Function.Surjective N.project := fun x => ⟨_,N.split x⟩

def induced (T : CW p R d →L[ℂ_[p]] CW p R d) := bottom (N.conjugate T)

theorem intertwine (h : transports D T A) (x : CW p R d) :
    N.project (T x) = N.induced T (N.project x) := by
  have he := flat_intertwine (N.carried h).stable (N.E.symm x)
  rw [N.conjugate_eq,N.E.apply_symm_apply] at he
  exact he
end Model

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {d : M → ℕ} {R : PosReal} [Fintype I] {B : Type}
variable {D : Action p I R d}

theorem transports.pow {T : CW p R d →L[ℂ_[p]] CW p R d} {A : End ℂ_[p] (I → ℂ_[p])}
    (h : transports D T A) (s : ℕ) : transports D (T^s) (A^s) := by
  induction s with
  | zero => intro c x; rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self,one_apply_eq_self]
  | succ n ih =>
    intro c x
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,ih,h]

namespace Model
variable (N : Model D B) {T : CW p R d →L[ℂ_[p]] CW p R d} {A : End ℂ_[p] (I → ℂ_[p])}
    [Fintype B]

theorem power (h : transports D T A) (s : ℕ) : N.induced (T^s) = N.induced T ^ s := by
  have he (x : CW p R d) : N.project ((T^s) x) = (N.induced T ^ s) (N.project x) := by
    induction s with
    | zero => rfl
    | succ s ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,N.intertwine h,ih]
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := N.onto y
  exact (N.intertwine (h.pow s) _).symm.trans (he x)

theorem trace (ht : IsNuclear T) {m : ℕ} (hm : 0 < m) (ha : A^m = 1)
    (q : ℂ_[p]) (hq : ‖q‖ < 1) (h : transports D T (q • A)) :
    LinearMap.trace ℂ_[p] _ (N.induced T) = LinearMap.det (1 - q • A) * nuclearTrace T := by
  rw [induced,← quotient_trace _ (N.conjugate_nuclear ht) A hm ha q hq (N.carried h),
    N.conjugate_trace ht]
end Model

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {d : M → ℕ} {R : PosReal} [Fintype I] {B : Type}
variable {D : Action p I R d}

namespace Model
variable (N : Model D B) {T : CW p R d →L[ℂ_[p]] CW p R d} {A : End ℂ_[p] (I → ℂ_[p])}

theorem kill (i : I) (x : CW p R d) : N.project (D.act i x) = 0 := by
  obtain ⟨y,rfl⟩ := N.E.surjective x
  rw [← N.axis_eq]
  funext j
  rw [N.project_apply,N.E.symm_apply_apply]
  have hx := DFunLike.congr_fun (keep_zero_axis i y) ((0,j):Frame I B)
  rw [keep_apply,ite_eq_left ((depth_zero _).mpr rfl)] at hx
  exact hx

theorem factors [Fintype B] (H : CW p R d →L[ℂ_[p]] ℂ_[p])
    (h : ∀ i x, H (D.act i x) = 0) (x : CW p R d) :
    H (N.includeBase (N.project x)) = H x := by
  let K := keep p I R (d ∘ N.r) 0
  let U := H.comp N.E.toContinuousLinearMap
  have he : U.comp K = U := by
    apply eq_points
    have hs (z : Frame I B) : H (N.E (K (vec R (d ∘ N.r) z))) = H (N.E (vec R (d ∘ N.r) z)) := by
      revert z
      apply induct_frame
      · intro j
        rw [show K (vec R (d ∘ N.r) (0,j)) = vec R (d ∘ N.r) (0,j) from
          (keep_pt _ _).trans (ite_eq_left ((depth_zero _).mpr rfl))]
      · intro i z _
        rw [← axis_pt,show K (axis p R (d ∘ N.r) i (vec R (d ∘ N.r) z)) = 0 from
          keep_zero_axis _ _,map_zero,map_zero,N.axis_eq,h]
    exact hs
  change H (N.E (sectionMap p I R (d ∘ N.r) (floorMap p I R (d ∘ N.r) (N.E.symm x)))) = H x
  rw [section_floor]
  exact (DFunLike.congr_fun he (N.E.symm x)).trans
    (congrArg H (N.E.apply_symm_apply x))
end Model

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {d : M → ℕ} {R : PosReal} [Fintype I] {B : Type}
variable {D : Action p I R d}

namespace Model
variable (N : Model D B) {T : CW p R d →L[ℂ_[p]] CW p R d} {A : End ℂ_[p] (I → ℂ_[p])}
variable {B' : Type} [Fintype J] {d' : Type} {w : d' → ℕ} {G : Action p J R w}
    (Q : Model G B') (φ : CW p R d →L[ℂ_[p]] CW p R w) [Fintype B]

def through : (B → ℂ_[p]) →ₗ[ℂ_[p]] (B' → ℂ_[p]) :=
  Q.project.comp (φ.toLinearMap.comp N.includeBase)

theorem cover (h : ∀ i x, Q.project (φ (D.act i x)) = 0) (x : CW p R d) :
    N.through Q φ (N.project x) = Q.project (φ x) := by
  funext j
  let H := (WeightedC0.coordCLM (p:=p) (w:=weights R (level (I:=J) (w ∘ Q.r))) (0,j)).comp
    (Q.E.symm.toContinuousLinearMap.comp φ)
  have hH (i) (z) : H (D.act i z) = 0 := congrFun (h i z) j
  exact N.factors H hH x

variable [Fintype B']
theorem surject (h : ∀ i x, Q.project (φ (D.act i x)) = 0)
    (hs : Function.Surjective φ) : Function.Surjective (N.through Q φ) := by
  intro y
  obtain ⟨z,rfl⟩ := Q.onto y
  obtain ⟨x,rfl⟩ := hs z
  exact ⟨N.project x,N.cover Q φ h x⟩

theorem trace_cover {U : CW p R w →L[ℂ_[p]] CW p R w} {A' : End ℂ_[p] (J → ℂ_[p])}
    (hT : transports D T A) (hU : transports G U A')
    (h : ∀ i x, Q.project (φ (D.act i x)) = 0)
    (hs : Function.Surjective φ) (he : ∀ x, φ (T x) = U (φ x)) :
    ∃ π : (B → ℂ_[p]) →ₗ[ℂ_[p]] (B' → ℂ_[p]), Function.Surjective π ∧
      ∀ x, π (N.induced T x) = Q.induced U (π x) := by
  refine ⟨N.through Q φ,N.surject Q φ h hs, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := N.onto y
  rw [← N.intertwine hT,N.cover Q φ h,N.cover Q φ h,he,Q.intertwine hU]
end Model

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype S] [Fintype I]
namespace Fan
variable (F : Fan I S) (c : S → padicValSubring p)

theorem model (h : F.ND (residue c)) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ F.bound ∧ Nonempty (Model (F.D c) B) := by
  obtain ⟨B,hB,r,E,hc,hE⟩ := F.normal c h
  exact ⟨B,hB,hc,⟨⟨r,E,hE⟩⟩⟩
end Fan

end

end Toric

end

end TgfqtShortProof
