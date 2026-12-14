import Conjectures.Goldbach.TgfqtLong.Retraction

/-!
# Rational functions and logarithmic forms

Use Gauss bounds for the coefficients of rational forms and describe the
differential on the associated logarithmic complex.
-/

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

abbrev Pol (p : ℕ) [Fact p.Prime] (I : Type) := MvPolynomial I ℂ_[p]
abbrev FieldOf (p : ℕ) [Fact p.Prime] (I : Type) := FractionRing (Pol p I)

structure Tame (f : Pol p I) (a : ℝ) (n : ℕ) : Prop where
  pos : 0 ≤ a
  size : ∀ u, ‖f.coeff u‖ ≤ a
  deg : f.totalDegree ≤ n

namespace Tame
variable {f g : Pol p I} {a b : ℝ} {m n : ℕ}

theorem order (hf : Tame f a n) {x : I →₀ ℕ} (hx : x ∈ f.support) :
    Finsupp.degree x ≤ n :=
  (le_totalDegree hx).trans hf.deg

theorem mono (hf : Tame f a n) (ha : a ≤ b) (hn : n ≤ m) :
    Tame f b m := ⟨hf.pos.trans ha,fun i => (hf.size i).trans ha,hf.deg.trans hn⟩

theorem const {z : ℂ_[p]} (h : ‖z‖ ≤ a) :
    Tame (C z : Pol p I) a n := by
  have ha := (norm_nonneg _).trans h
  refine ⟨ha,fun i => ?_,by simp⟩
  rw [coeff_C]
  split <;> simp [ha,h]

theorem zero (ha : 0 ≤ a) : Tame (0 : Pol p I) a n :=
  ⟨ha,fun _ => by simpa using ha,by simp⟩

theorem one : Tame (1 : Pol p I) 1 n := by
  simpa using const (n:=n) (I:=I) (le_of_eq (norm_one (α:=ℂ_[p])))

theorem variable' (i : I) : Tame (X i : Pol p I) 1 1 := by
  refine ⟨zero_le_one,fun m => ?_,by simp⟩
  rw [coeff_X]
  split <;> simp

theorem add (hf : Tame f a n) (hg : Tame g a n) : Tame (f+g) a n := by
  refine ⟨hf.pos,fun i => ?_,(totalDegree_add ..).trans (max_le hf.deg hg.deg)⟩
  change ‖f.coeff i + g.coeff i‖ ≤ a
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hf.size _) (hg.size _))

theorem smul (hf : Tame f a n) (z : ℂ_[p]) : Tame (z • f) (‖z‖*a) n := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.pos,fun i => ?_,(totalDegree_smul_le ..).trans hf.deg⟩
  rw [coeff_smul,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hf.size i) (norm_nonneg _)

theorem tsum (s : Finset J) (u : J → Pol p I) (ha : 0 ≤ a)
    (hu : ∀ j ∈ s, Tame (u j) a n) : Tame (∑ j ∈ s, u j) a n := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero ha
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hu i (mem_insert_self ..)).add (ih fun j hj => hu j (mem_insert_of_mem hj))

theorem mul (hf : Tame f a n) (hg : Tame g b m) : Tame (f*g) (a*b) (n+m) := by
  refine ⟨mul_nonneg hf.pos hg.pos,fun i => ?_,(totalDegree_mul ..).trans (add_le_add hf.deg hg.deg)⟩
  rw [coeff_mul]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg hf.pos hg.pos) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hf.size _) (hg.size _) (norm_nonneg _) hf.pos

theorem prod (s : Finset J) (f : J → Pol p I) (d : J → ℕ)
    (hf : ∀ j ∈ s, Tame (f j) 1 (d j)) : Tame (∏ j ∈ s, f j) 1 (∑ j ∈ s, d j) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    simpa only [one_mul] using (hf i (mem_insert_self ..)).mul
      (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem pow (hf : Tame f 1 n) (k : ℕ) : Tame (f^k) 1 (n*k) := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih =>
    rw [pow_succ,mul_add,mul_one]
    simpa only [one_mul] using ih.mul hf

end Tame

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [Fintype I] {R : Type} [CommSemiring R]

def expn (x : I → ℕ) := Finsupp.equivFunOnFinite.symm x

theorem expn_at (x : I → ℕ) (i : I) : expn x i = x i := rfl

theorem expn_inj : Function.Injective (@expn I _) := Finsupp.equivFunOnFinite.symm.injective

def multi (L : I → R) (x : I → ℕ) := ∏ i, L i ^ x i

theorem multi_add (L : I → R) (x y : I → ℕ) :
    multi L (x+y) = multi L x * multi L y := by
  simp [multi,pow_add,prod_mul_distrib]

theorem multi_nonzero [Nontrivial R] [NoZeroDivisors R] {L : I → R} (h : ∀ i, L i ≠ 0)
    (x : I → ℕ) : multi L x ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)

theorem multi_dvd (L : I → R) (x : I → ℕ) (i : I) : L i ^ x i ∣ multi L x :=
  dvd_prod_of_mem _ (mem_univ i)

theorem multi_X (x : I → ℕ) : multi (X (R:=R)) x = monomial (expn x) 1 := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem multi_subst (L : I → Pol p J) (x : I → ℕ) :
    bind₁ L (multi X x) = multi L x := by simp [multi]

theorem sub_monomial (L : I → Pol p J) (m : I →₀ ℕ) (a : ℂ_[p]) :
    bind₁ L (monomial m a) = a • multi L m := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,bind₁_C_right,smul_eq_C_mul]
  simp [multi]

theorem sub_as_sum (L : I → Pol p J) (f : Pol p I) :
    bind₁ L f = ∑ m ∈ f.support, f.coeff m • multi L m := by
  conv_lhs => rw [f.as_sum,map_sum]
  exact sum_congr rfl fun _ _ => sub_monomial ..

theorem Tame.multi_good {L : I → Pol p J} (hL : ∀ i, Tame (L i) 1 1) (x : I → ℕ) :
    Tame (multi L x) 1 (∑ i, x i) := by
  apply Tame.prod
  intro i _
  simpa only [one_mul] using (hL i).pow (x i)

theorem Tame.subst {L : I → Pol p J} (hL : ∀ i, Tame (L i) 1 1)
    {f : Pol p I} {b : ℝ} {n : ℕ} (hf : Tame f b n) : Tame (bind₁ L f) b n := by
  rw [sub_as_sum]
  refine Tame.tsum _ _ hf.pos fun m hm => ?_
  refine ((multi_good hL m).smul _).mono (by rw [mul_one]; exact hf.size _) ?_
  rw [← Finsupp.degree_eq_sum]
  exact hf.order hm

theorem expand {L L' : I → Pol p I} (h : ∀ i, bind₁ L (L' i) = X i)
    (f : Pol p I) : f = ∑ m ∈ (bind₁ L' f).support, (bind₁ L' f).coeff m • multi L m := by
  rw [← sub_as_sum,bind₁_bind₁]
  have he : (fun i => bind₁ L (L' i)) = X := funext h
  rw [he, bind₁_X_left]
  rfl

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

def remove (S : Finset I) : Pol p I →ₐ[ℂ_[p]] Pol p I :=
  bind₁ fun i => if i ∈ S then 0 else X i

variable [Fintype I]

theorem remove_multi (S : Finset I) (x : I → ℕ) (h : ∀ i ∈ S, x i = 0) :
    remove S (multi (X (R:=ℂ_[p])) x) = multi X x := by
  rw [remove,multi_subst]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [h i hi,pow_zero,pow_zero]
  · simp [hi]

theorem remove_ne {S : Finset I} {f : Pol p I} (h : remove S f ≠ 0) :
    ∃ m ∈ f.support, ∀ i ∈ S, m i = 0 := by
  by_contra! he
  apply h
  rw [remove,sub_as_sum]
  refine sum_eq_zero fun m hm => ?_
  obtain ⟨i,hi,hn⟩ := he m hm
  have ht : multi (fun j => if j ∈ S then (0:Pol p I) else X j) m = 0 := by
    apply prod_eq_zero (mem_univ i)
    simp [hi,zero_pow hn]
  rw [ht,smul_zero]

omit [Fintype I] in
theorem coeff_vanish {f : Pol p I} {i : I} {n : ℕ} (h : X i ^ n ∣ f)
    {m : I →₀ ℕ} (hm : m i < n) : f.coeff m = 0 := by
  obtain ⟨g,rfl⟩ := h
  rw [X_pow_eq_monomial,coeff_mul]
  refine sum_eq_zero fun z hz => ?_
  have hn : Finsupp.single i n ≠ z.1 := by
    intro he
    have h' := DFunLike.congr_fun (HasAntidiagonal.mem_antidiagonal.mp hz) i
    rw [← he,Finsupp.add_apply,Finsupp.single_eq_same] at h'
    omega
  rw [coeff_monomial,ite_eq_right hn,zero_mul]

theorem detect {S : Finset I} {f : Pol p I} (k : I → ℕ) (h : remove S f ≠ 0)
    (s : Finset J) (g : J → Pol p I)
    (hg : ∀ j ∈ s, ∃ i ∈ S, X i ^ (k i+1) ∣ g j) :
    multi X k * f + ∑ j ∈ s, g j ≠ 0 := by
  obtain ⟨m,hm,he⟩ := remove_ne h
  intro h0
  have ha := congrArg (fun z : Pol p I => z.coeff (expn k + m)) h0
  change (multi X k * f).coeff (expn k + m) + (∑ j ∈ s, g j).coeff (expn k + m) = 0 at ha
  rw [multi_X,coeff_monomial_mul,one_mul,coeff_sum,sum_eq_zero,add_zero] at ha
  · exact mem_support_iff.mp hm ha
  · intro j hj
    obtain ⟨i,hi,hg'⟩ := hg j hj
    apply coeff_vanish hg'
    rw [Finsupp.add_apply,he i hi,expn_at,add_zero]
    exact Nat.lt_succ_self _

end Forms

end TgfqtLongProof.Polar
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

def put : Pol p I →ₐ[ℂ_[p]] FieldOf p I :=
  IsScalarTower.toAlgHom _ _ _

omit [LinearOrder I] [Fintype I] in
theorem put_inj : Function.Injective (@put p _ I) := IsFractionRing.injective _ _

omit [LinearOrder I] [Fintype I] in
theorem put_ne {f : Pol p I} (h : f ≠ 0) : put f ≠ 0 :=
  fun e => h (put_inj (e.trans (map_zero put).symm))

def active (d : J → ℕ) := univ.filter (fun j => d j ≠ 0)

omit [LinearOrder J] in
@[simp] theorem mem_active {d : J → ℕ} {j : J} : j ∈ active d ↔ d j ≠ 0 := by
  simp [active]

structure Locale (ℓ : J → Pol p I) (S : Finset J) where
  L : I → Pol p I
  back : I → Pol p I
  good : ∀ i, Tame (L i) 1 1
  rev : ∀ i, Tame (back i) 1 1
  left : ∀ i, bind₁ L (back i) = X i
  right : ∀ i, bind₁ back (L i) = X i
  place : J → I
  orig : I → J
  mono : StrictMonoOn place (S : Set J)
  valid : ∀ j ∈ S, orig (place j) = j
  corr : ∀ j ∈ S, L (place j) = ℓ j
  outer : ∀ j ∉ S, remove (S.image place) (bind₁ back (ℓ j)) ≠ 0

structure Atlas (p : ℕ) [Fact p.Prime] (I J : Type) [LinearOrder I] [LinearOrder J] where
  ℓ : J → Pol p I
  good : ∀ j, Tame (ℓ j) 1 1
  ne : ∀ j, ℓ j ≠ 0
  sets : Finset (Finset J)
  coord : ∀ S : ↥sets, Locale ℓ S.val
  reduce : ∀ S ∉ sets, ∃ c : J → ℂ_[p], (∀ j, ‖c j‖ ≤ 1) ∧ ∑ j ∈ S, c j • ℓ j = 1

namespace Atlas
variable (A : Atlas p I J)
abbrev Face := ↥A.sets
abbrev Cell := A.Face × (I → ℕ)

def axes (s : A.Face) := s.val.image (A.coord s).place

def pole (x : A.Cell) (j : J) : ℕ :=
  if j ∈ x.1.val then x.2 ((A.coord x.1).place j) + 1 else 0

def free (x : A.Cell) (i : I) : ℕ := if i ∈ A.axes x.1 then 0 else x.2 i

def num (x : A.Cell) := multi (A.coord x.1).L (A.free x)

def den (d : J → ℕ) := multi A.ℓ d

def frac (d : J → ℕ) (f : Pol p I) := put f / put (A.den d)
def atom (x : A.Cell) := A.frac (A.pole x) (A.num x)

omit [Fintype I] in
theorem den_ne (d : J → ℕ) : put (A.den d) ≠ 0 :=
  put_ne (multi_nonzero A.ne d)

omit [Fintype I] in
theorem pole_mem (x : A.Cell) : active (A.pole x) = x.1.val := by
  ext j
  simp [pole]

omit [Fintype I] [Fintype J] in
theorem place_mem {s : A.Face} {j : J} (hj : j ∈ s.val) :
    (A.coord s).place j ∈ A.axes s := mem_image_of_mem _ hj

omit [Fintype I] [Fintype J] in
theorem orig_at {s : A.Face} {i : I} (hi : i ∈ A.axes s) :
    (A.coord s).orig i ∈ s.val ∧ (A.coord s).place ((A.coord s).orig i) = i := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [(A.coord s).valid j hj]
  exact ⟨hj,rfl⟩

omit [Fintype I] [Fintype J] in
theorem free_zero (x : A.Cell) (i : I) (hi : i ∈ A.axes x.1) : A.free x i = 0 :=
  ite_eq_left hi

omit [Fintype I] in
theorem eq_of {x y : A.Cell} (he : A.pole x = A.pole y) (hf : A.free x = A.free y) : x = y := by
  have hs : x.1 = y.1 :=
    Subtype.ext (by rw [← A.pole_mem x,he,A.pole_mem])
  apply Prod.ext hs
  funext i
  by_cases hi : i ∈ A.axes x.1
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hh := congrFun he j
    unfold pole at hh
    rw [← hs,ite_eq_left hj,ite_eq_left hj] at hh
    exact Nat.add_right_cancel hh
  · have hh := congrFun hf i
    simpa only [free,← hs,hi,ite_false] using hh

end Atlas

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

def coordPow (s : A.Face) (d : J → ℕ) (i : I) :=
  if i ∈ A.axes s then d ((A.coord s).orig i) else 0

def out (s : A.Face) (d : J → ℕ) :=
  ∏ j ∈ s.valᶜ, A.ℓ j ^ d j

omit [Fintype I] [Fintype J] in
theorem at_place (s : A.Face) (d : J → ℕ) {j : J} (hj : j ∈ s.val) :
    A.coordPow s d ((A.coord s).place j) = d j := by
  rw [coordPow,ite_eq_left (A.place_mem hj),(A.coord s).valid _ hj]

omit [Fintype J] in
theorem axes_multi (s : A.Face) (d : J → ℕ) :
    multi (A.coord s).L (A.coordPow s d) = ∏ j ∈ s.val, A.ℓ j ^ d j := by
  rw [multi,← prod_subset (subset_univ (A.axes s)) (by intro i _ hi;rw [coordPow,ite_eq_right hi,pow_zero])]
  rw [axes,prod_image (A.coord s).mono.injOn]
  refine prod_congr rfl fun j hj => ?_
  rw [(A.coord s).corr _ hj,A.at_place _ _ hj]

theorem split_den (s : A.Face) (d : J → ℕ) :
    A.den d = multi (A.coord s).L (A.coordPow s d) * A.out s d := by
  rw [axes_multi,out,prod_mul_prod_compl]; rfl

theorem from_inside (s : A.Face) (d : J → ℕ) (h : active d ⊆ s.val) :
    A.den d = multi (A.coord s).L (A.coordPow s d) := by
  have ho : A.out s d = 1 := by
    refine prod_eq_one fun j hj => ?_
    rw [show d j = 0 from by_contra fun e => (mem_compl.mp hj) (h (mem_active.mpr e)),pow_zero]
  rw [A.split_den s,ho,mul_one]

omit [Fintype I] in
theorem out_ne (s : A.Face) (d : J → ℕ) :
    remove (A.axes s) (bind₁ (A.coord s).back (A.out s d)) ≠ 0 := by
  rw [out,map_prod,map_prod]
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  rw [map_pow,map_pow]
  exact pow_ne_zero _ ((A.coord s).outer j (mem_compl.mp hj))

omit [Fintype J] in
theorem back_multi (s : A.Face) (x : I → ℕ) :
    bind₁ (A.coord s).back (multi (A.coord s).L x) = multi X x := by
  simp [multi,(A.coord s).right]

theorem back_den (s : A.Face) (d : J → ℕ) :
    bind₁ (A.coord s).back (A.den d) =
      multi X (A.coordPow s d) * bind₁ (A.coord s).back (A.out s d) := by
  rw [A.split_den s,map_mul,back_multi]

theorem back_div (s : A.Face) (d : J → ℕ) {j : J} (hj : j ∈ s.val) :
    X ((A.coord s).place j) ^ d j ∣ bind₁ (A.coord s).back (A.den d) := by
  rw [A.back_den]
  apply dvd_mul_of_dvd_left
  simpa only [A.at_place s d hj] using multi_dvd (X (R:=ℂ_[p])) (A.coordPow s d) ((A.coord s).place j)

omit [Fintype J] in
theorem back_num (x : A.Cell) :
    bind₁ (A.coord x.1).back (A.num x) = multi X (A.free x) := A.back_multi ..

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

def padded (d : J → ℕ) (x : A.Cell) := A.den (d - A.pole x) * A.num x

omit [Fintype I] in
theorem den_add (d e : J → ℕ) : A.den (d+e) = A.den d * A.den e := multi_add _ _ _

theorem padded_put (d : J → ℕ) (x : A.Cell) (hx : A.pole x ≤ d) :
    put (A.padded d x) = put (A.den d) * A.atom x := by
  have he := A.den_add (d - A.pole x) (A.pole x)
  rw [tsub_add_cancel_of_le hx] at he
  rw [padded,map_mul,atom,frac,he,map_mul,mul_assoc,mul_div_cancel₀ _ (A.den_ne _)]

omit [Fintype I] in
theorem face_eq {x y : A.Cell} (he : A.pole y = A.pole x) : y.1 = x.1 :=
  Subtype.ext (by rw [← A.pole_mem y,he,A.pole_mem])

theorem back_padded {x y : A.Cell} (d : J → ℕ) (he : A.pole y = A.pole x) :
    bind₁ (A.coord x.1).back (A.padded d y) =
      multi X (A.coordPow x.1 (d - A.pole x)) *
        (bind₁ (A.coord x.1).back (A.out x.1 (d-A.pole x)) * multi X (A.free y)) := by
  rw [padded,map_mul,he,A.back_den,mul_assoc]
  have hh := A.back_num y
  rw [A.face_eq he] at hh
  rw [hh]

theorem principal {x : A.Cell} (s : Finset A.Cell) (a : A.Cell → ℂ_[p])
    (hs : ∀ y ∈ s, A.pole y = A.pole x) (hx : x ∈ s) (ha : a x ≠ 0) :
    remove (A.axes x.1) (∑ y ∈ s, a y • multi (X (R:=ℂ_[p])) (A.free y)) ≠ 0 := by
  intro h0
  have hh : (∑ y ∈ s, a y • multi (X (R:=ℂ_[p])) (A.free y)) = 0 := by
    rw [← h0,map_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [map_smul,remove_multi]
    exact fun i hi => A.free_zero y i (by rw [A.face_eq (hs y hy)];exact hi)
  apply ha
  have he := congrArg (fun f : Pol p I => f.coeff (expn (A.free x))) hh
  change (∑ y ∈ s, a y • multi (X (R:=ℂ_[p])) (A.free y)).coeff (expn (A.free x)) = 0 at he
  rw [coeff_sum,sum_eq_single_of_mem x hx] at he
  · simpa [multi_X,coeff_smul,coeff_monomial] using he
  · intro y hy hne
    have hn : expn (A.free y) ≠ expn (A.free x) :=
      fun e => hne (A.eq_of (hs y hy) (expn_inj e))
    rw [multi_X,coeff_smul,coeff_monomial,ite_eq_right hn,smul_zero]

omit [Fintype I] in
theorem drop_some {x y : A.Cell} (hle : ∑ j, A.pole y j ≤ ∑ j, A.pole x j)
    (hn : A.pole y ≠ A.pole x) : ∃ j ∈ x.1.val, A.pole y j < A.pole x j := by
  by_contra! hp
  have hs : ∀ j ∈ univ, A.pole x j ≤ A.pole y j := by
    intro j _
    by_cases hj : j ∈ x.1.val
    · exact hp _ hj
    · simp [pole,hj]
  exact hn (funext fun j => ((sum_eq_sum_iff_of_le hs).mp
    (le_antisymm (sum_le_sum hs) hle) j (mem_univ _)).symm)

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

theorem padded_dvd {x y : A.Cell} {d : J → ℕ}
    (h : A.pole x ≤ d) (hle : ∑ j, A.pole y j ≤ ∑ j, A.pole x j)
    (hn : A.pole y ≠ A.pole x) (a : ℂ_[p]) :
    ∃ i ∈ A.axes x.1, X i ^ (A.coordPow x.1 (d - A.pole x) i + 1) ∣
      a • bind₁ (A.coord x.1).back (A.padded d y) := by
  obtain ⟨j,hj,hlt⟩ := A.drop_some hle hn
  refine ⟨_,A.place_mem hj,?_⟩
  rw [A.at_place _ _ hj,padded,map_mul,smul_eq_C_mul]
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_left
  refine dvd_trans (pow_dvd_pow _ ?_) (A.back_div _ (d - A.pole y) hj)
  simp only [Pi.sub_apply]
  have hh : A.pole x j ≤ d j := h j
  omega

theorem padded_nonzero (s : Finset A.Cell) (a : A.Cell → ℂ_[p])
    (ha : ∀ x ∈ s, a x ≠ 0) (hs : s.Nonempty) (d : J → ℕ)
    (hd : ∀ y ∈ s, A.pole y ≤ d) :
    ∑ y ∈ s, a y • A.padded d y ≠ 0 := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image s (fun z => ∑ j, A.pole z j) hs
  let s' := s.filter (fun y => A.pole y = A.pole x)
  let s'' := s.filter (fun y => A.pole y ≠ A.pole x)
  have hy : ∀ y ∈ s', A.pole y = A.pole x := fun y h => (mem_filter.mp h).2
  let f := ∑ y ∈ s', a y • multi (X (R:=ℂ_[p])) (A.free y)
  let g := bind₁ (A.coord x.1).back (A.out x.1 (d-A.pole x))
  have hne : remove (A.axes x.1) (g*f) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (A.out_ne _ _) (A.principal s' a hy (mem_filter.mpr ⟨hx,rfl⟩) (ha x hx))
  let k := A.coordPow x.1 (d - A.pole x)
  let c := fun y => a y • bind₁ (A.coord x.1).back (A.padded d y)
  have he : ∑ y ∈ s', c y = multi X k * (g*f) := by
    unfold f
    rw [Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun y h => ?_
    dsimp only [c]
    rw [A.back_padded d (hy _ h),mul_smul_comm,mul_smul_comm]
  intro h0
  have hh := congrArg (bind₁ (A.coord x.1).back) h0
  rw [map_sum,map_zero] at hh
  simp only [map_smul] at hh
  change ∑ y ∈ s, c y = 0 at hh
  rw [← sum_filter_add_sum_filter_not s (fun y => A.pole y = A.pole x) c,he] at hh
  refine detect k hne s'' c ?_ hh
  intro y h
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  exact A.padded_dvd (hd x hx) (hmax y h1) h2 (a y)

theorem independent : LinearIndependent ℂ_[p] A.atom := by
  refine linearIndependent_iff.mpr fun a ha => ?_
  by_contra hn
  let d := a.support.sup A.pole
  have hd : ∀ x ∈ a.support, A.pole x ≤ d := fun x hx => le_sup hx
  apply A.padded_nonzero a.support a (fun _ => Finsupp.mem_support_iff.mp)
    (Finsupp.support_nonempty_iff.mpr hn) d hd
  apply put_inj
  rw [map_sum,map_zero]
  suffices ∑ y ∈ a.support, put (a y • A.padded d y) =
      put (A.den d) * Finsupp.linearCombination ℂ_[p] A.atom a by rw [this,ha,mul_zero]
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finset.mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [map_smul,A.padded_put d y (hd _ hy),mul_smul_comm]

end Atlas

end Forms

end TgfqtLongProof.Polar
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box

def join : Vec p A.Cell →ₗ[ℂ_[p]] FieldOf p I := Finsupp.linearCombination ℂ_[p] A.atom

theorem join_inj : Function.Injective A.join := A.independent

def read : FieldOf p I →ₗ[ℂ_[p]] Vec p A.Cell :=
  (A.join.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr A.join_inj)).choose

theorem read_join (v : Vec p A.Cell) : A.read (A.join v) = v :=
  DFunLike.congr_fun (A.join.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A.join_inj)).choose_spec v

theorem join_ket (x : A.Cell) : A.join (ket p x) = A.atom x := by
  rw [join,ket,Finsupp.linearCombination_single,one_smul]

theorem read_atom (x : A.Cell) : A.read (A.atom x) = ket p x := by
  rw [← A.join_ket,A.read_join]

structure Fits (f : FieldOf p I) (b : ℝ) (n : ℕ) (d : J → ℕ) : Prop where
  exact_eq : A.join (A.read f) = f
  bound : Room (unitWt _) (A.read f) b
  restricted : ∀ x ∈ (A.read f).support, A.pole x ≤ d ∧ ∑ i, A.free x i ≤ n

namespace Fits
variable {A} {f g : FieldOf p I} {a b : ℝ} {n m : ℕ} {d e : J → ℕ}

theorem mono (hf : A.Fits f a n d) (ha : a ≤ b) (hn : n ≤ m) (hd : d ≤ e) :
    A.Fits f b m e :=
  ⟨hf.exact_eq,hf.bound.mono ha, fun x hx =>
    ⟨(hf.restricted x hx).1.trans hd,(hf.restricted x hx).2.trans hn⟩⟩

theorem zero (hb : 0 ≤ b) : A.Fits 0 b n d := by
  constructor
  · rw [map_zero,map_zero]
  · rw [map_zero]; exact Room.zero hb
  · simp

theorem add (hf : A.Fits f a n d) (hg : A.Fits g a n d) : A.Fits (f+g) a n d := by
  constructor
  · rw [map_add,map_add,hf.exact_eq,hg.exact_eq]
  · rw [map_add]; exact hf.bound.add hg.bound
  · rw [map_add]
    intro x hx
    exact (mem_union.mp (Finsupp.support_add hx)).elim (hf.restricted x) (hg.restricted x)

theorem smul (hf : A.Fits f a n d) (z : ℂ_[p]) : A.Fits (z • f) (‖z‖*a) n d := by
  constructor
  · rw [map_smul,map_smul,hf.exact_eq]
  · rw [map_smul]; exact hf.bound.smul z
  · rw [map_smul]
    exact fun x hx => hf.restricted x (Finsupp.support_smul hx)

theorem sum (s : Finset U) (g : U → FieldOf p I) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, A.Fits (g i) b n d) : A.Fits (∑ i ∈ s, g i) b n d := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero hb
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem basis (x : A.Cell) (hd : A.pole x ≤ d) (hn : ∑ i, A.free x i ≤ n) :
    A.Fits (A.atom x) 1 n d := by
  constructor
  · rw [A.read_atom,A.join_ket]
  · rw [A.read_atom];exact Room.basis p (unitWt _) _
  · rw [A.read_atom,ket]
    intro y hy
    have he := mem_singleton.mp (Finsupp.support_single_subset hy)
    exact he.symm ▸ And.intro hd hn

end Fits

end Atlas

end Forms

end TgfqtLongProof.Polar

end

end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

def bit (j : J) : J → ℕ := Pi.single j 1

omit [Fintype J] in
theorem bit_at (j i : J) : bit j i = if i = j then 1 else 0 := Pi.single_apply ..

theorem multi_bit {R : Type} [CommSemiring R] (L : J → R) (j : J) :
    multi L (bit j) = L j := by
  rw [multi,prod_eq_single j]
  · simp [bit]
  · intro i _ hi;simp [bit_at,hi]
  · simp

omit [Fintype J] in
theorem bit_le {d : J → ℕ} {j : J} (h : d j ≠ 0) : bit j ≤ d := by
  intro i
  rw [bit_at]
  split
  next he => subst i;exact Nat.one_le_iff_ne_zero.mpr h
  next => exact Nat.zero_le _

theorem dec_sum {d : J → ℕ} {j : J} (h : d j ≠ 0) :
    ∑ i, (d - bit j) i < ∑ i, d i := by
  apply sum_lt_sum (fun _ _ => Nat.sub_le ..)
  refine ⟨j,mem_univ _,?_⟩
  rw [bit_at,ite_eq_left rfl]
  omega

theorem multi_dec {R : Type} [CommSemiring R] (L : J → R) {d : J → ℕ}
    {j : J} (h : d j ≠ 0) : multi L d = L j * multi L (d-bit j) := by
  nth_rw 1 [← add_tsub_cancel_of_le (bit_le h)]
  rw [multi_add,multi_bit]

namespace Atlas
variable (A : Atlas p I J)
omit [Fintype I] in
theorem frac_cancel {d : J → ℕ} {j : J} (h : d j ≠ 0) (f : Pol p I) :
    A.frac d (A.ℓ j * f) = A.frac (d - bit j) f := by
  have he : A.den d = A.ℓ j * A.den (d-bit j) := multi_dec _ h
  rw [frac,frac,he,map_mul,map_mul,mul_div_mul_left _ _ (put_ne (A.ne j))]

omit [Fintype I] in
theorem frac_comb (d : J → ℕ) (s : Finset U) (a : U → ℂ_[p]) (g : U → Pol p I) :
    A.frac d (∑ i ∈ s, a i • g i) = ∑ i ∈ s, a i • A.frac d (g i) := by
  simp [frac,map_sum,Finset.sum_div,smul_div_assoc]

omit [Fintype I] in
theorem lower_den {d : J → ℕ} (h : active d ∉ A.sets) (f : Pol p I) :
    ∃ c : J → ℂ_[p], (∀ j, ‖c j‖ ≤ 1) ∧
    A.frac d f = ∑ j ∈ active d, c j • A.frac (d-bit j) f := by
  obtain ⟨c,hc,he⟩ := A.reduce _ h
  have hn : f = ∑ j ∈ active d, c j • (A.ℓ j * f) := by
    conv_lhs => rw [← one_mul f,← he,Finset.sum_mul]
    simp
  refine ⟨c,hc,?_⟩
  conv_lhs => rw [hn,A.frac_comb]
  exact sum_congr rfl fun j hj => by rw [A.frac_cancel (mem_active.mp hj)]

end Atlas

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

def ready (s : A.Face) (d : J → ℕ) (m : I → ℕ) : A.Cell :=
  (s,fun i => if i ∈ A.axes s then d ((A.coord s).orig i) - 1 else m i)

omit [Fintype I] in
theorem pole_ready {s : A.Face} {d : J → ℕ} (hs : s.val = active d) (m : I → ℕ) :
    A.pole (A.ready s d m) = d := by
  funext j
  unfold ready
  dsimp only [pole]
  by_cases h : j ∈ s.val
  · rw [ite_eq_left h,ite_eq_left (A.place_mem h),(A.coord s).valid _ h]
    have he := mem_active.mp (hs ▸ h : j ∈ active d)
    omega
  · rw [ite_eq_right h]
    exact (by_contra fun e => h (hs.symm ▸ (mem_active.mpr (Ne.symm e) : j ∈ active d)))

omit [Fintype I] [Fintype J] in
theorem free_ready {s : A.Face} {m : I → ℕ} (hm : ∀ j ∈ s.val, m ((A.coord s).place j) = 0)
    (d : J → ℕ) : A.free (A.ready s d m) = m := by
  funext i
  unfold ready
  dsimp only [free]
  by_cases hi : i ∈ A.axes s
  · rw [ite_eq_left hi]
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hm _ hj).symm
  · rw [ite_eq_right hi,ite_eq_right hi]

theorem match_unit {s : A.Face} {m : I → ℕ} {n : ℕ} {d : J → ℕ}
    (hs : s.val = active d) (hn : ∑ i, m i ≤ n)
    (hm : ∀ j ∈ s.val, m ((A.coord s).place j) = 0) :
    A.Fits (A.frac d (multi (A.coord s).L m)) 1 n d := by
  have hp := A.pole_ready hs m
  have hf := A.free_ready hm d
  have hh := Fits.basis (A:=A) (n:=n) _ hp.le (by rw [hf];exact hn)
  rw [atom,hp,num,hf] at hh
  exact hh

def Smaller (n : ℕ) (d : J → ℕ) :=
  ∀ (j : J), d j ≠ 0 → ∀ (f : Pol p I), Tame f 1 n → A.Fits (A.frac (d-bit j) f) 1 n d

theorem match_smaller {s : A.Face} {m : I → ℕ} {n : ℕ} {d : J → ℕ}
    (hs : s.val = active d) (hn : ∑ i, m i ≤ n) (ih : A.Smaller n d) :
    A.Fits (A.frac d (multi (A.coord s).L m)) 1 n d := by
  by_cases hm : ∀ j ∈ s.val, m ((A.coord s).place j) = 0
  · exact A.match_unit hs hn hm
  push Not at hm
  obtain ⟨j,hj,h⟩ := hm
  have hd := mem_active.mp (show j ∈ active d from hs ▸ hj)
  rw [multi_dec _ h,(A.coord s).corr _ hj,A.frac_cancel hd]
  exact ih j hd _ ((Tame.multi_good (A.coord s).good _).mono le_rfl ((dec_sum h).le.trans hn))

theorem elementary (d : J → ℕ) (f : Pol p I) {n : ℕ} (hf : Tame f 1 n) :
    A.Fits (A.frac d f) 1 n d := by
  suffices ∀ r : ℕ, ∀ e : J → ℕ, ∑ j, e j = r → ∀ g : Pol p I, Tame g 1 n →
        A.Fits (A.frac e g) 1 n e from this _ _ rfl _ hf
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro e hr g hg
    have hi : A.Smaller n e := by
      intro j hj z hz
      exact (ih _ ((dec_sum hj).trans_eq hr) _ rfl z hz).mono le_rfl le_rfl (tsub_le_self)
    by_cases ha : active e ∈ A.sets
    · let s : A.Face := ⟨active e,ha⟩
      have hh := Tame.subst (A.coord s).rev hg
      rw [expand (A.coord s).left g,A.frac_comb]
      refine Fits.sum _ _ zero_le_one fun m hm => ?_
      have hle := hh.order hm
      rw [Finsupp.degree_eq_sum] at hle
      exact ((A.match_smaller (s:=s) rfl hle hi).smul _).mono
        (by rw [mul_one]; exact hh.size m) le_rfl le_rfl
    · obtain ⟨c,hc,he⟩ := A.lower_den ha g
      rw [he]
      refine Fits.sum _ _ zero_le_one fun j hj => ?_
      exact ((hi j (mem_active.mp hj) g hg).smul _).mono
        (by rw [mul_one]; exact hc j) le_rfl le_rfl

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box

theorem fractions (d : J → ℕ) (f : Pol p I) {n : ℕ} {b : ℝ} (hf : Tame f b n) :
    A.Fits (A.frac d f) b n d := by
  have he : f = ∑ u ∈ f.support, f.coeff u • multi X u := by
    rw [← sub_as_sum,bind₁_X_left];rfl
  rw [he,A.frac_comb]
  refine Fits.sum _ _ hf.pos fun m hm => ?_
  have hl := hf.order hm
  rw [Finsupp.degree_eq_sum] at hl
  exact ((A.elementary d _ ((Tame.multi_good Tame.variable' m).mono le_rfl hl)).smul _).mono
    (by rw [mul_one];exact hf.size _) le_rfl le_rfl

def excess (k : ℕ) (d : J → ℕ) := ∑ j, (d j - (k+1))

omit [LinearOrder J] in
theorem excess_mono (k : ℕ) {d e : J → ℕ} (h : d ≤ e) : excess k d ≤ excess k e :=
  sum_le_sum fun j _ => Nat.sub_le_sub_right (h j) _

theorem excess_bit (k : ℕ) (d : J → ℕ) (j : J) :
    excess k (d+bit j) ≤ excess k d + 1 := by
  have he : ∑ i, bit j i = 1 := by simp [bit_at]
  unfold excess
  rw [← he,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [Pi.add_apply]; omega

def score (k : ℕ) (x : A.Cell) := (∑ i, A.free x i) + excess k (A.pole x)

def gauge (k : ℕ) {t : ℝ} (ht : 1 ≤ t) (x : A.Cell) : PosReal :=
  ⟨t^(A.score k x),pow_pos (zero_lt_one.trans_le ht) _⟩

theorem score_chart (x : A.Cell) (k : ℕ) :
    A.score k x = ∑ i, (x.2 i - if i ∈ A.axes x.1 then k else 0) := by
  have he : excess k (A.pole x) = ∑ i ∈ A.axes x.1, (x.2 i - k) := by
    rw [axes,sum_image (A.coord x.1).mono.injOn,excess,← sum_subset (subset_univ x.1.val)
      (by intro j _ hj;simp [pole,hj])]
    refine sum_congr rfl fun j hj => ?_
    rw [pole,ite_eq_left hj]
    omega
  rw [score,he,← univ_inter (A.axes x.1),← sum_ite_mem,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [free];split <;> simp

theorem Fits.room {A : Atlas p I J} {f : FieldOf p I} {b t : ℝ} {n : ℕ} {d : J → ℕ}
    (hf : A.Fits f b n d) (k : ℕ) (ht : 1 ≤ t) :
    Room (A.gauge k ht) (A.read f) (b * t^(n + excess k d)) := by
  have ht' := zero_le_one.trans ht
  have hh := mul_nonneg hf.bound.pos (pow_nonneg ht' (n + excess k d))
  refine ⟨hh,fun x => ?_⟩
  by_cases h : x ∈ (A.read f).support
  · have ha := hf.bound.entry x
    change ‖A.read f x‖ * 1 ≤ b at ha
    rw [mul_one] at ha
    obtain ⟨hd,hn⟩ := hf.restricted _ h
    exact mul_le_mul ha (pow_le_pow_right₀ ht (show A.score k x ≤ _ from add_le_add hn (excess_mono k hd))) (A.gauge k ht x).2.le hf.bound.pos
  rw [Finsupp.notMem_support_iff.mp h,norm_zero,zero_mul]
  exact hh

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
variable {k : ℕ} {t : ℝ}

omit [Fintype I] in
theorem den_bit (j : J) : A.den (bit j) = A.ℓ j := multi_bit _ _

omit [Fintype I] in
theorem frac_div (f : Pol p I) (d : J → ℕ) (j : J) :
    A.frac (d+bit j) f = A.frac d f / put (A.ℓ j) := by
  rw [frac,frac,den_add,den_bit,map_mul]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc]

omit [Fintype J] in
theorem num_good (x : A.Cell) : Tame (A.num x) 1 (∑ i, A.free x i) :=
  Tame.multi_good (A.coord x.1).good _

theorem pad_good (d : J → ℕ) (x : A.Cell) :
    Tame (A.padded d x) 1 ((∑ j, d j) + ∑ i, A.free x i) := by
  have he := (Tame.multi_good A.good (d-A.pole x)).mul (A.num_good x)
  rw [one_mul] at he
  exact he.mono le_rfl (Nat.add_le_add_right (sum_le_sum fun j _ => Nat.sub_le ..) _)

theorem extra_good (j : J) (x : A.Cell) :
    A.Fits (A.atom x / put (A.ℓ j)) 1 (∑ i, A.free x i) (A.pole x + bit j) := by
  rw [atom,← frac_div]
  exact A.elementary _ _ (A.num_good x)

def more (j : J) : Op p A.Cell := build (fun x => A.read (A.atom x / put (A.ℓ j)))

theorem join_more (j : J) (v : Vec p A.Cell) :
    A.join (A.more j v) = A.join v / put (A.ℓ j) := by
  rw [on_each (A.more j),on_each A.join v,map_sum,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [more,build_ket,map_smul,(A.extra_good j x).exact_eq,A.join_ket,smul_div_assoc]

theorem more_cost (j : J) (k : ℕ) (ht : 1 ≤ t) :
    Cost (A.gauge k ht) (A.gauge k ht) (A.more j) t := by
  refine Cost.mk_build (zero_le_one.trans ht) fun x => ?_
  apply ((A.extra_good j x).room k ht).mono
  change 1 * _ ≤ t * t^A.score k x
  rw [one_mul,← pow_succ',score]
  exact pow_le_pow_right₀ ht (by have := excess_bit k (A.pole x) j;omega)

theorem clear_vec (v : Vec p A.Cell) (d : J → ℕ) {b : ℝ} {n : ℕ}
    (hv : Room (unitWt _) v b) (h : ∀ x ∈ v.support, A.pole x ≤ d ∧ ∑ i, A.free x i ≤ n) :
    ∃ f : Pol p I, Tame f b ((∑ j, d j) + n) ∧ put f = put (A.den d) * A.join v := by
  refine ⟨∑ x ∈ v.support, v x • A.padded d x,?_,?_⟩
  · refine Tame.tsum _ _ hv.pos fun x hx => ?_
    exact ((A.pad_good d x).smul _).mono (hv.entry x) (Nat.add_le_add_left (h x hx).2 _)
  · rw [map_sum,on_each A.join,Finset.mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [map_smul,A.padded_put _ x (h x hx).1,A.join_ket,mul_smul_comm]

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Ratio
variable (i : I) {f g : Pol p I} {z w : FieldOf p I}

theorem present (z : FieldOf p I) : ∃ a b : Pol p I, b ≠ 0 ∧ z * put b = put a := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (Pol p I) z
  exact ⟨a,b,nonZeroDivisors.ne_zero hb,
    (eq_div_iff (put_ne (nonZeroDivisors.ne_zero hb))).mp he.symm⟩

def Rule (z w : FieldOf p I) : Prop :=
  ∃ a b : Pol p I, b ≠ 0 ∧ z * put b = put a ∧
    w * put b + z * put (pderiv i b) = put (pderiv i a)

theorem have_rule (z : FieldOf p I) : ∃ w, Rule i z w := by
  obtain ⟨a,b,hb,he⟩ := present z
  refine ⟨(put (pderiv i a) - z*put (pderiv i b))/put b, a,b,hb,he,?_⟩
  rw [div_mul_cancel₀ _ (put_ne hb),sub_add_cancel]

def partialR (z : FieldOf p I) := (have_rule i z).choose

theorem main (z : FieldOf p I) : Rule i z (partialR i z) := (have_rule i z).choose_spec

theorem Rule.anywhere {i : I} (h : Rule i z w) (he : z * put g = put f) :
    w * put g + z * put (pderiv i g) = put (pderiv i f) := by
  obtain ⟨a,b,hb,ha,hd⟩ := h
  have hc : a*g = f*b := by
    apply put_inj
    rw [map_mul,map_mul,← ha,← he,mul_right_comm]
  have hh := congrArg (fun u => put (pderiv i u)) hc
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,← ha,← he,← hd] at hh
  apply mul_right_cancel₀ (put_ne hb)
  linear_combination hh

theorem Rule.val {i : I} (h : Rule i z w) : partialR i z = w := by
  obtain ⟨a,b,hb,ha,hd⟩ := main i z
  rw [← h.anywhere ha] at hd
  exact mul_right_cancel₀ (put_ne hb) (add_right_cancel hd)

theorem on_pol (f : Pol p I) : partialR i (put f) = put (pderiv i f) := by
  apply Rule.val
  exact ⟨f,1,one_ne_zero,by simp,by simp⟩

theorem plus (z w : FieldOf p I) : partialR i (z+w) = partialR i z + partialR i w := by
  obtain ⟨a,b,hb,ha,hd⟩ := main i z
  obtain ⟨c,d,hd',hc,hf⟩ := main i w
  apply Rule.val
  refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd',?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,← ha,← hc]; ring
  · simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,← hd,← hf,← ha,← hc]
    ring

theorem times (z w : FieldOf p I) :
    partialR i (z*w) = z * partialR i w + w * partialR i z := by
  obtain ⟨a,b,hb,ha,hd⟩ := main i z
  obtain ⟨c,d,hd',hc,hf⟩ := main i w
  apply Rule.val
  refine ⟨a*c,b*d,mul_ne_zero hb hd',?_,?_⟩
  · rw [map_mul,map_mul,← ha,← hc]; ring
  · simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,← hd,← hf,← ha,← hc]
    ring

theorem putC (a : ℂ_[p]) : put (C a : Pol p I) = algebraMap ℂ_[p] (FieldOf p I) a := by
  rw [C_eq_algebraMap,AlgHom.commutes]

theorem scal (a : ℂ_[p]) (z : FieldOf p I) : partialR i (a • z) = a • partialR i z := by
  rw [Algebra.smul_def,Algebra.smul_def,← putC,times,on_pol,pderiv_C,map_zero,mul_zero,add_zero]

def diff : Derivation ℂ_[p] (FieldOf p I) (FieldOf p I) :=
  Derivation.mk' {toFun := partialR i, map_add' := plus i, map_smul' := scal i} (times i)

theorem apply_put (f : Pol p I) : diff i (put f) = put (pderiv i f) := on_pol i f

theorem comm (j : I) (z : FieldOf p I) :
    diff i (diff j z) = diff j (diff i z) := by
  let D := ⁅diff (p:=p) i,diff (p:=p) j⁆
  have hd (a : Pol p I) : D (put a) = 0 := by
    dsimp only [D]
    rw [Derivation.commutator_apply]
    simp only [apply_put,pderiv_comm i j,sub_self]
  obtain ⟨a,b,hb,he⟩ := present z
  have hh := congrArg D he
  rw [Derivation.leibniz,hd,hd,smul_zero,zero_add,smul_eq_mul] at hh
  exact sub_eq_zero.mp ((Derivation.commutator_apply (D1:=diff i) (D2:=diff j) z).symm.trans
    ((mul_eq_zero.mp hh).resolve_left (put_ne hb)))

theorem prod_rule (s : Finset J) (u v : J → FieldOf p I)
    (h : ∀ j ∈ s, diff i (u j) = v j * u j) :
    diff i (∏ j ∈ s, u j) = (∑ j ∈ s, v j) * ∏ j ∈ s, u j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,Derivation.leibniz,h j (mem_insert_self ..),
      ih fun t ht => h t (mem_insert_of_mem ht),smul_eq_mul,smul_eq_mul]
    ring

theorem pow_rule (z : FieldOf p I) (hz : z ≠ 0) (n : ℕ) :
    diff i (z^n) = (n * (diff i z / z)) * z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Derivation.leibniz,ih,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
    field_simp
    ring

theorem multi_rule [Fintype J] (L : J → Pol p I) (hL : ∀ j, L j ≠ 0) (d : J → ℕ) :
    diff i (put (multi L d)) =
      (∑ j, d j * (put (pderiv i (L j)) / put (L j))) * put (multi L d) := by
  simp only [multi,map_prod,map_pow]
  apply prod_rule
  intro j _
  rw [pow_rule _ _ (put_ne (hL j)),apply_put]

end Ratio

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

def debt (x : A.Cell) := A.coordPow x.1 (A.pole x)

theorem den_pole (x : A.Cell) :
    A.den (A.pole x) = multi (A.coord x.1).L (A.debt x) :=
  A.from_inside _ _ (A.pole_mem x).subset

omit [Fintype I] [Fintype J] in
theorem debt_at (x : A.Cell) (i : I) : A.debt x i = if i ∈ A.axes x.1 then x.2 i + 1 else 0 := by
  rw [debt,coordPow]
  split
  next hi =>
    obtain ⟨hj,he⟩ := A.orig_at hi
    rw [pole,ite_eq_left hj,he]
  next => rfl

def nextIndex (x : A.Cell) (i : I) :=
  if i ∈ A.axes x.1 then x.2 i + 1 else x.2 i - 1

def shift (x : A.Cell) (i : I) : A.Cell :=
  (x.1,Function.update x.2 i (A.nextIndex x i))

omit [Fintype I] [Fintype J] in
theorem shift_exps (x : A.Cell) (i : I) (h : i ∈ A.axes x.1 ∨ x.2 i ≠ 0) :
    A.free x + A.debt (A.shift x i) =
      bit i + A.free (A.shift x i) + A.debt x := by
  funext j
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,A.debt_at,A.debt_at,bit_at]
  unfold free shift
  dsimp only
  by_cases hj : j = i
  · subst j
    rw [Function.update_self,nextIndex]
    split <;> simp
    next => exact Nat.add_comm _ _
    next he => exact (Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr (h.resolve_left he))).symm
  · rw [Function.update_of_ne hj,ite_eq_right hj,zero_add]

omit [Fintype I] [Fintype J] in
theorem L_ne (s : A.Face) (i : I) : (A.coord s).L i ≠ 0 := by
  intro hz
  have hh := (A.coord s).right i
  rw [hz,map_zero] at hh
  exact X_ne_zero _ hh.symm

theorem shift_atom (x : A.Cell) (i : I) (h : i ∈ A.axes x.1 ∨ x.2 i ≠ 0) :
    A.atom x / put ((A.coord x.1).L i) = A.atom (A.shift x i) := by
  let L := (A.coord x.1).L
  have hn := A.L_ne x.1 i
  rw [atom,atom,frac,frac,div_eq_iff (put_ne hn),div_eq_iff (A.den_ne _),
    div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff (A.den_ne _)]
  simp only [← map_mul]
  apply congrArg put
  rw [A.den_pole,A.den_pole,num,num]
  change multi L _ * multi L _ = multi L _ * L i * multi L _
  rw [mul_comm (multi L (A.free (A.shift x i))) (L i),← multi_bit L i,← multi_add,← multi_add,
    ← multi_add,A.shift_exps _ _ h]

end Atlas

end Forms

end TgfqtLongProof.Polar
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

theorem quot_rule {R F : Type} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) {a b c d : F} (hb : b ≠ 0)
    (ha : D a = c*a) (hd : D b = d*b) :
    D (a/b) = (c-d)*(a/b) := by
  rw [Derivation.leibniz_div,ha,hd,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  field_simp

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)
open Ratio

def coeffStep (x : A.Cell) (i : I) : ℂ_[p] :=
  if i ∈ A.axes x.1 then -((x.2 i:ℂ_[p])+1) else (x.2 i:ℂ_[p])

omit [Fintype I] [Fintype J] in
theorem coeff_step (x : A.Cell) (i : I) :
    A.coeffStep x i = (A.free x i:ℂ_[p]) - (A.debt x i:ℂ_[p]) := by
  rw [A.debt_at,coeffStep,free]
  split <;> simp

theorem step_term (x : A.Cell) (i : I) (c : ℂ_[p]) :
    ((A.free x i:FieldOf p I) * (put (C c) / put ((A.coord x.1).L i)) -
        (A.debt x i:FieldOf p I) * (put (C c) / put ((A.coord x.1).L i))) * A.atom x =
      (A.coeffStep x i * c) • A.atom (A.shift x i) := by
  by_cases h : i ∈ A.axes x.1 ∨ x.2 i ≠ 0
  · rw [← A.shift_atom x i h,← sub_mul,Algebra.smul_def,coeff_step,map_mul,map_sub,
      map_natCast,map_natCast,putC]
    simp only [div_eq_mul_inv]
    ac_rfl
  · push Not at h
    simp [coeffStep,free,A.debt_at,h.1,h.2]

theorem diff_atom (x : A.Cell) (i : I) (a : I → ℂ_[p])
    (hd : ∀ j, pderiv i ((A.coord x.1).L j) = C (a j)) :
    diff i (A.atom x) = ∑ j, (A.coeffStep x j * a j) • A.atom (A.shift x j) := by
  have hb : put (multi (A.coord x.1).L (A.debt x)) ≠ 0 :=
    put_ne (multi_nonzero (A.L_ne x.1) _)
  rw [atom,frac,num,den_pole,
    quot_rule _ hb (multi_rule _ _ (A.L_ne x.1) _) (multi_rule _ _ (A.L_ne x.1) _),
    ← Finset.sum_sub_distrib,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [hd]
  have hh := A.step_term x j (a j)
  rw [atom,frac,A.den_pole] at hh
  exact hh

end Atlas

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {w : X × Y → PosReal} {c : ℝ}

def enter (p : ℕ) [Fact p.Prime] (i : X) : Lin p Y (X × Y) := change p (Prod.mk i)

def pick (p : ℕ) [Fact p.Prime] (i : X) : Lin p (X × Y) Y :=
  build (fun z => if i = z.1 then ket p z.2 else 0)

theorem enter_ket (i : X) (x : Y) : enter p i (ket p x) = ket p (i,x) := change_ket ..

theorem pick_ket (i j : X) (y : Y) :
    pick p i (ket p (j,y)) = if i = j then ket p y else 0 := build_ket ..

theorem pick_enter (i j : X) (v : Vec p Y) :
    pick p i (enter p j v) = if i = j then v else 0 := by
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl]
    suffices (pick p j).comp (enter p j) = (1 : Op p Y) from DFunLike.congr_fun this v
    exact test fun x => by rw [LinearMap.comp_apply,enter_ket,pick_ket,ite_eq_left rfl];rfl
  rw [ite_eq_right h]
  suffices (pick p i).comp (enter p j) = (0 : Op p Y) from DFunLike.congr_fun this v
  exact test fun x => by rw [LinearMap.comp_apply,enter_ket,pick_ket,ite_eq_right h];rfl

theorem pick_val (i : X) (y : Y) (v : Vec p (X × Y)) : pick p i v y = v (i,y) := by
  suffices (Finsupp.lapply y).comp (pick p i) =
      (Finsupp.lapply (i,y) : Vec p (X × Y) →ₗ[ℂ_[p]] ℂ_[p]) from DFunLike.congr_fun this v
  apply test
  rintro ⟨j,x⟩
  change pick p i (ket p (j,x)) y = ket p (j,x) (i,y)
  by_cases h : i = j
  · subst j; simp [pick_ket,ket_at]
  · simp [pick_ket,ket_at,h,Ne.symm h]

theorem along_enter {M : Type} [AddCommMonoid M] [Module ℂ_[p] M]
    {F G : Vec p (X × Y) →ₗ[ℂ_[p]] M} (h : ∀ i v, F (enter p i v) = G (enter p i v)) :
    F = G := by
  apply test
  rintro ⟨i,y⟩
  rw [← enter_ket,h]

theorem enter_room (i : X) {v : Vec p Y} (h : Room (fun y => w (i,y)) v c) :
    Room w (enter p i v) c := by
  have hh : Cost (fun y => w (i,y)) w (enter p i) 1 :=
    Cost.rename p _ zero_le_one (fun _ => by simp)
  simpa only [one_mul] using hh.act h

theorem pick_room (i : X) {v : Vec p (X × Y)} (h : Room w v c) :
    Room (fun y => w (i,y)) (pick p i v) c :=
  ⟨h.pos,fun y => by rw [pick_val];exact h.entry (i,y)⟩

def blocks (B : X → Op p Y) : Op p (X × Y) :=
  build fun z => enter p z.1 (B z.1 (ket p z.2))

theorem blocks_at (B : X → Op p Y) (i : X) (v : Vec p Y) :
    blocks B (enter p i v) = enter p i (B i v) := by
  suffices (blocks B).comp (enter p i) = (enter p i).comp (B i) from DFunLike.congr_fun this v
  exact test fun y => by rw [LinearMap.comp_apply,enter_ket,blocks,build_ket];rfl

theorem blocks_cost {B : X → Op p Y} (hc : 0 ≤ c)
    (h : ∀ i, Cost (fun y => w (i,y)) (fun y => w (i,y)) (B i) c) :
    Cost w w (blocks B) c := by
  apply Cost.mk_build hc
  exact fun z => enter_room _ ((h z.1).col z.2)

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

theorem allowed_at (D : I → Piece p) (i : I) (x : Pos I) :
    allowed D i (ket p x) =
    if x.1 i < (if i ∈ x.2 then (D i).n else (D i).m) then ket p x else 0 := by
  rw [allowed,diag_on]
  have he : replace i x (x.1 i) = x := by simp [replace]
  by_cases hi : i ∈ x.2 <;> simp only [hi,ite_false,ite_true,along_at,trim_ket] <;>
    split <;> simp [he]

theorem absorb (D : I → Piece p) (i : I) :
    clip D * allowed D i = clip D ∧ allowed D i * clip D = clip D := by
  constructor <;> apply test <;> intro x <;> rw [mul_apply_eq_comp]
  · rw [allowed_at]
    by_cases hh : within D x
    · rw [ite_eq_left (hh i)]
    · split_ifs <;> simp [clip_ket,hh]
  · rw [clip_ket]
    split
    next h => rw [allowed_at,ite_eq_left (h i)]
    next => rw [map_zero]

omit [Fintype I] in
theorem wcw (p : ℕ) [Fact p.Prime] (i : I) :
    wedge p i * (cut p i * wedge p i) = wedge p i := by
  rw [← mul_assoc,cyc_wedge]

theorem compress_step (i : I) (m n : ℕ) (D : Op p ℕ) :
    let A := diag i (trim p m) (trim p n)
    A * step i D (wedge p i) * A = step i (clamp m n D) (wedge p i) := by
  dsimp only [diag]
  rw [add_mul,step_mul,step_mul,mul_assoc (cut p i),wedge_zero,mul_zero,
    cyc_wedge,add_mul, mul_add,mul_add,step_mul,step_mul,step_mul,step_mul,
    zero_mul,zero_mul,wcw,← mul_assoc (wedge p i),wedge_zero,zero_mul]
  have he (B : Op p ℕ) : step i B 0 = 0 := by
    apply test
    rintro ⟨u,S⟩
    rw [step,mul_apply_eq_comp,extra_at,LinearMap.zero_apply,map_zero,map_zero];rfl
  rw [he,he,he,add_zero,zero_add,add_zero,clamp]

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {L N : ℕ}

namespace Chart
variable (C : Chart p I)

variable {t ρ : ℝ} {u k : ℕ} (ht : 1 ≤ t)

def bare (i : I) := if i ∈ C.S then -jet (-C.a i) else grad (C.a i)
def full := ∑ i, step i (C.bare i) (wedge p i)

omit [Fintype I] in
theorem bare_cost (i : I) : Cost (C.wt k ht i) (C.wt k ht i) (C.bare i) t := by
  rw [bare,wt]
  split
  next =>
    apply Cost.neg
    exact jet_cost ht (by rw [norm_neg]; exact C.ha _)
  next => exact (grad_cost ht (C.ha _)).mono ht

theorem full_cost (k : ℕ) : Cost (C.W k ht) (C.W k ht) C.full t :=
  Cost.sum _ _ (zero_le_one.trans ht) fun i _ =>
    step_cost (C.bare_cost ht i) (wedge_short _ _)

omit [Fintype I] in
theorem clamp_bare (i : I) : clamp (C.D i).m (C.D i).n (C.bare i) = (C.D i).d := by
  rw [D,piece,bare]
  split
  next => simp only [singular,pole,clamp,neg_left,neg_right]
  next => split <;> rfl

theorem packed (i : I) :
    C.q * step i (C.bare i) (wedge p i) * C.q = C.q * riseD C.D i * C.q := by
  have hh := compress_step i (C.D i).m (C.D i).n (C.bare i)
  change allowed C.D i * _ * allowed C.D i = _ at hh
  rw [C.clamp_bare] at hh
  have h1 : C.q * allowed C.D i = C.q := (absorb _ _).1
  have h2 : allowed C.D i * C.q = C.q := (absorb _ _).2
  rw [riseD,← hh,← mul_assoc,← mul_assoc,h1,mul_assoc _ (allowed C.D i),h2]

theorem packed_all : C.q * C.full * C.q = C.q * C.d := by
  have hh : C.q * C.d * C.q = C.q * C.d := by rw [mul_assoc,C.qd.eq,← mul_assoc,C.q_sq]
  rw [← hh,full,d,totalD,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun i _ => C.packed i

theorem edge_cost (k : ℕ) (h : k+C.L ≤ C.N) :
    Cost (C.W k ht) (unitWt _) ((1:Grid p I) - C.q) (t^C.L)⁻¹ := by
  have ht' := zero_lt_one.trans_le ht
  refine ⟨by positivity,fun x => ?_⟩
  rw [LinearMap.sub_apply,one_apply_eq_self,q,clip_ket]
  split
  next =>
    rw [sub_self]
    exact Room.zero (mul_nonneg (by positivity) (C.W k ht x).2.le)
  next hx =>
    rw [sub_zero,C.W_eq]
    apply (Room.basis p (unitWt _) x).mono
    change 1 ≤ _
    rw [le_inv_mul_iff₀ (by positivity),mul_one]
    exact pow_le_pow_right₀ ht (C.beyond x hx h)

end Chart

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {L N : ℕ}

namespace Chart
variable (C : Chart p I)

variable {t ρ : ℝ} {u k : ℕ} (ht : 1 ≤ t)

def mag (u : I → ℕ) (i : I) : ℂ_[p] :=
  if i ∈ C.S then -((u i:ℂ_[p])+1) else (u i:ℂ_[p])

def idx (u : I → ℕ) (i : I) : ℕ :=
  if i ∈ C.S then u i + 1 else u i - 1

omit [Fintype I] in
theorem bare_ket (u : I → ℕ) (i : I) :
    C.bare i (ket p (u i)) =
      C.mag u i • ket p (C.idx u i) + (dworkGamma p * C.a i) • ket p (u i) := by
  rw [bare,mag,idx]
  split
  next => rw [LinearMap.neg_apply,jet_ket,mul_neg,neg_smul,neg_smul,neg_add,neg_neg]
  next => rw [grad_ket]

omit [Fintype I] in
theorem raw_along (u : I → ℕ) (S : Finset I) (i : I) :
    along i (C.bare i) (ket p (u,S)) =
      C.mag u i • ket p (Function.update u i (C.idx u i),S) +
        (dworkGamma p * C.a i) • ket p (u,S) := by
  rw [along_at,C.bare_ket u i,map_add,map_smul,map_smul,change_ket,change_ket]
  simp [replace]

theorem raw_tag (u : I → ℕ) (z : Sheet p I) (i : I) :
    along i (C.bare i) (tag p u z) =
      C.mag u i • tag p (Function.update u i (C.idx u i)) z +
        (dworkGamma p * C.a i) • tag p u z := by
  rw [tag_def,map_sum,tag_def,smul_sum,smul_sum,← Finset.sum_add_distrib]
  exact sum_congr rfl fun S _ => by
    rw [map_smul,C.raw_along,smul_add,smul_comm (z S),smul_comm (z S)]

theorem full_ket (u : I → ℕ) (S : Finset I) :
    C.full (ket p (u,S)) = ∑ i,
      (C.mag u i • tag p (Function.update u i (C.idx u i)) (wedge p i (Pi.single S 1)) +
        (dworkGamma p * C.a i) • tag p u (wedge p i (Pi.single S 1))) := by
  rw [full,LinearMap.sum_apply]
  exact sum_congr rfl fun _ _ => by rw [step,mul_apply_eq_comp,extra_at,C.raw_tag]

end Chart

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
variable {I : Type} [LinearOrder I] [Fintype I]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]

abbrev Form (I M : Type) := Finset I → M

def simple (z : Sheet p I) : M →ₗ[ℂ_[p]] Form I M where
  toFun x S := z S • x
  map_add' x y := by funext S; simp [smul_add]
  map_smul' a x := by funext S; exact smul_comm _ _ _

omit [LinearOrder I] [Fintype I] in
theorem simple_at (z : Sheet p I) (x : M) (S : Finset I) :
    simple z x S = z S • x := rfl

def directed (i : I) (D : Module.End ℂ_[p] M) : Module.End ℂ_[p] (Form I M) where
  toFun x S := if i ∈ S then sgn p S i • D (x (S.erase i)) else 0
  map_add' x y := by funext S;by_cases h : i ∈ S <;> simp [h,smul_add]
  map_smul' a x := by funext S;by_cases h : i ∈ S <;> simp [h,smul_comm a]

omit [Fintype I] in
theorem directed_simple (i : I) (D : Module.End ℂ_[p] M) (z : Sheet p I) (x : M) :
    directed i D (simple z x) = simple (wedge p i z) (D x) := by
  funext S
  change (if i ∈ S then sgn p S i • D (z (S.erase i) • x) else 0) = wedge p i z S • D x
  rw [wedge_def]
  split <;> simp [smul_smul]

def exterior (D : I → Module.End ℂ_[p] M) := ∑ i, directed i (D i)

theorem exterior_simple (D : I → Module.End ℂ_[p] M) (z : Sheet p I) (x : M) :
    exterior D (simple z x) = ∑ i, simple (wedge p i z) (D i x) := by
  simp only [exterior,LinearMap.sum_apply,directed_simple]

theorem exterior_twice (D : I → Module.End ℂ_[p] M)
    (h : ∀ i j x, D i (D j x) = D j (D i x)) (z : Sheet p I) (x : M) :
    exterior D (exterior D (simple z x)) = 0 := by
  simp only [exterior_simple,map_sum]
  let f := fun j i => simple (wedge p i (wedge p j z)) (D i (D j x))
  have hi (j i : I) : f j i = -(f i j) := by
    funext S
    dsimp only [f]
    rw [← mul_apply_eq_comp,ww,LinearMap.neg_apply,mul_apply_eq_comp,h i j x]
    simp [simple_at]
  change ∑ j, ∑ i, f j i = 0
  have hg : ∑ j, ∑ i, f j i = -(∑ j, ∑ i, f j i) := by
    conv_rhs => rw [sum_comm,← sum_neg_distrib];arg 2;ext j;rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hi j i
  have ha := eq_neg_iff_add_eq_zero.mp hg
  rw [← two_smul ℂ_[p]] at ha
  exact (smul_eq_zero.mp ha).resolve_left two_ne_zero

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
variable {I : Type} [LinearOrder I] [Fintype I]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]

omit [LinearOrder I] [Fintype I] in
theorem simple_smul (z : Sheet p I) (x : M) (a : ℂ_[p]) :
    simple (a • z) x = a • simple z x := by
  funext S
  simp [simple_at,smul_smul]

omit [LinearOrder I] [Fintype I] in
theorem simple_sum {U : Type} (s : Finset U) (z : U → Sheet p I) (x : M) :
    simple (∑ i ∈ s, z i) x = ∑ i ∈ s, simple (z i) x := by
  funext S
  simp [simple_at,Finset.sum_apply,sum_smul]

omit [LinearOrder I] [Fintype I] in
theorem simple_zero (x : M) : simple (0:Sheet p I) x = 0 := by
  funext S
  simp [simple_at]

omit [Fintype I] in
theorem simple_single (S T : Finset I) (x : M) :
    simple (Pi.single S (1:ℂ_[p])) x T = if T = S then x else 0 := by
  rw [simple_at,Pi.single_apply]
  split <;> simp

theorem simple_up (a : Row p I) (z : Sheet p I) (x : M) :
    simple (up a z) x = ∑ i, simple (wedge p i z) (a i • x) := by
  simp only [up,LinearMap.sum_apply,simple_sum,LinearMap.smul_apply,simple_smul,map_smul]

variable {N : Type} [AddCommMonoid N] [Module ℂ_[p] N]

theorem expand_simple (x : Form I M) :
    x = ∑ S, simple (Pi.single S (1:ℂ_[p])) (x S) := by
  funext S
  simp [Finset.sum_apply,simple_single]

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
variable {I : Type} [LinearOrder I] [Fintype I]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]

variable {F : Type} [CommRing F] [Algebra ℂ_[p] F]

def twist (D : Derivation ℂ_[p] F F) (a : F) : Module.End ℂ_[p] F where
  toFun x := D x + a*x
  map_add' x y := by simp only [map_add,mul_add];abel
  map_smul' c x := by rw [D.map_smul,mul_smul_comm,smul_add];rfl

theorem twist_at (D : Derivation ℂ_[p] F F) (a x : F) : twist D a x = D x + a*x := rfl

theorem twice {D E : Derivation ℂ_[p] F F} {a b : F} (h : ∀ x, D (E x) = E (D x))
    (he : D b = E a) (x : F) :
    twist D a (twist E b x) = twist E b (twist D a x) := by
  simp only [twist_at,map_add,Derivation.leibniz,smul_eq_mul,h,he]
  ring

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

theorem log_mixed {F : Type} [Field F] [Algebra ℂ_[p] F]
    {D E : Derivation ℂ_[p] F F} (h : ∀ x, D (E x) = E (D x))
    (a b c : ℂ_[p]) (x : F) :
    D (algebraMap ℂ_[p] F b + c • (E x / x)) =
    E (algebraMap ℂ_[p] F a + c • (D x / x)) := by
  rw [map_add,map_add,D.map_algebraMap,E.map_algebraMap,D.map_smul,E.map_smul,
    Derivation.leibniz_div,Derivation.leibniz_div,h,smul_eq_mul (E x),smul_eq_mul (D x),
    mul_comm (E x)]

open Ratio

def covariant (g : I → ℂ_[p]) (D : Pol p I) (a : ℂ_[p]) (i : I) :=
  twist (diff i) (algebraMap ℂ_[p] (FieldOf p I) (dworkGamma p * g i) +
    a • (diff i (put D) / put D))

theorem covariant_pair (g : I → ℂ_[p]) (D : Pol p I) (a : ℂ_[p]) (i j : I) (x : FieldOf p I) :
    covariant g D a i (covariant g D a j x) = covariant g D a j (covariant g D a i x) :=
  twice (Ratio.comm i j) (log_mixed (Ratio.comm i j) _ _ _ _) x

theorem covariant_at (g : I → ℂ_[p]) (D : Pol p I) (a : ℂ_[p]) (i : I) (x : FieldOf p I) :
    covariant g D a i x = diff i x + (dworkGamma p * g i) • x +
      a • ((put (pderiv i D) / put D) * x) := by
  rw [covariant,twist_at,apply_put,add_mul,smul_mul_assoc,← Algebra.smul_def,add_assoc]

variable [LinearOrder I] [Fintype I]

def connection (g : I → ℂ_[p]) (D : Pol p I) (a : ℂ_[p]) := exterior (p:=p) (M:=FieldOf p I) (I:=I) (covariant g D a)

theorem connection_zero (g : I → ℂ_[p]) (D : Pol p I) (a : ℂ_[p])
    (z : Sheet p I) (x : FieldOf p I) :
    connection g D a (connection g D a (simple z x)) = 0 :=
  exterior_twice (p:=p) (I:=I) (M:=FieldOf p I) (covariant g D a) (covariant_pair g D a) z x

end Forms

end TgfqtLongProof.Polar
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box

abbrev Address := A.Face × Pos I
abbrev All := Vec p A.Address
abbrev End := Op p A.Address

def chartCell (y : A.Address) : A.Cell := (y.1,y.2.1)

def mass (k : ℕ) {t : ℝ} (ht : 1 ≤ t) (y : A.Address) := A.gauge k ht (A.chartCell y)

def whole := ∏ j, A.ℓ j

structure Geometry where
  u : J → Row p I
  a : A.Face → I → Row p I
  b : A.Face → I → Row p I
  phase : Row p I
  slope : A.Face → Row p I
  norm_u : ∀ j, ‖u j‖ ≤ 1
  norm_a : ∀ s i, ‖a s i‖ ≤ 1
  norm_b : ∀ s i, ‖b s i‖ ≤ 1
  norm_slope : ∀ s i, ‖slope s i‖ ≤ 1
  dL : ∀ s i j, pderiv j ((A.coord s).L i) = MvPolynomial.C (a s i j)
  dell : ∀ i j, pderiv j (A.ℓ i) = MvPolynomial.C (u i j)
  dual : ∀ s, paired (a s) (b s) univ univ
  phase_eq : ∀ i s, phase i = ∑ j, slope s j * a s j i
  depend : ∀ s : A.Face, ∀ j, insert j s.val ∉ A.sets →
    u j ∈ Submodule.span ℂ_[p] (u '' (s.val : Set J))

namespace Geometry
variable {A} (G : A.Geometry)

def block (L N : ℕ) (s : A.Face) : Chart p I :=
  ⟨A.axes s,G.slope s,G.norm_slope s,L,N⟩

omit [Fintype J] in
theorem entry (s : A.Face) {j : J} (h : j ∈ s.val) :
    G.a s ((A.coord s).place j) = G.u j := by
  funext i
  apply MvPolynomial.C_injective (σ:=I)
  rw [← G.dL,(A.coord s).corr _ h,G.dell]

theorem mass_eq (k L N : ℕ) {t : ℝ} (ht : 1 ≤ t) (s : A.Face) :
    (fun y => A.mass k ht (s,y)) = (G.block L N s).W k ht := by
  funext y
  apply Subtype.ext
  rw [Chart.W_eq]
  change t^A.score k (s,y.1) = _
  rw [A.score_chart]
  rfl

omit [Fintype J] in
theorem word_eq (s : A.Face) : word (G.a s) (A.axes s) = word G.u s.val := by
  suffices ∀ S : Finset J, S ⊆ s.val →
      word (G.a s) (S.image (A.coord s).place) = word G.u S from this _ (Subset.refl _)
  intro S
  induction S using Finset.induction_on_min with
  | empty => simp [word,blade]
  | insert j S h ih =>
    intro hs
    have hj := hs (mem_insert_self ..)
    have he : ∀ i ∈ S.image (A.coord s).place, (A.coord s).place j < i := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact (A.coord s).mono hj (hs (mem_insert_of_mem hk)) (h k hk)
    unfold word
    rw [image_insert,blade_min _ he,blade_min _ h,G.entry _ hj]
    exact congrArg (up (G.u j)) (ih (Subset.trans (subset_insert ..) hs))

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

abbrev Output (p : ℕ) [Fact p.Prime] (I : Type) := Form I (FieldOf p I)

def showForm : A.All →ₗ[ℂ_[p]] Output p I :=
  Finsupp.linearCombination ℂ_[p] (fun y : A.Address =>
    simple (word (G.a y.1) y.2.2) (A.atom (A.chartCell y)))

theorem show_ket (s : A.Face) (u : I → ℕ) (S : Finset I) :
    G.showForm (ket p (s,u,S)) = simple (word (G.a s) S) (A.atom (s,u)) := by
  rw [showForm,ket,Finsupp.linearCombination_single,one_smul]
  rfl

theorem show_tag (s : A.Face) (u : I → ℕ) (z : Sheet p I) :
    G.showForm (enter p s (tag p u z)) = simple (assemble (G.a s) z) (A.atom (s,u)) := by
  rw [tag_def,map_sum,map_sum,assemble_def,simple_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [map_smul,map_smul,enter_ket,show_ket,simple_smul]

def reel (A : Atlas p I J) (x : A.Cell) : Output p I →ₗ[ℂ_[p]] Sheet p I where
  toFun f T := A.read (f T) x
  map_add' f g := by funext T;simp
  map_smul' c f := by funext T;simp

theorem reel_simple (A : Atlas p I J) (x : A.Cell) (z : Sheet p I) (f : FieldOf p I) :
    reel A x (simple z f) = A.read f x • z := by
  funext T
  change A.read (z T • f) x = A.read f x * z T
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]

theorem recover_ket (s : A.Face) (u : I → ℕ) (T : Finset I) (y : A.Address) :
    resolve (G.b s) (reel A (s,u) (G.showForm (ket p y))) T = ket p y (s,u,T) := by
  rcases y with ⟨s',u',S⟩
  rw [show_ket,reel_simple,A.read_atom,map_smul,ket_at,ket_at]
  by_cases he : (s',u') = (s,u)
  · have h1 := (Prod.mk.inj he).1
    have h2 := (Prod.mk.inj he).2
    subst s' u'
    rw [← assemble_single,dual_word _ _ (G.dual s),ite_eq_left rfl,one_smul]
    simp [Pi.single_apply,eq_comm]
  · rw [ite_eq_right he,zero_smul,ite_eq_right]
    · rfl
    · exact fun h => he (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)

theorem recover (s : A.Face) (u : I → ℕ) (T : Finset I) (v : A.All) :
    resolve (G.b s) (reel A (s,u) (G.showForm v)) T = v (s,u,T) := by
  rw [on_each G.showForm,map_sum,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,G.recover_ket]
  rw [sum_eq_single (s,u,T)]
  · simp [ket]
  · exact fun y _ hy => by rw [ket_ne hy,smul_zero]
  · exact fun h => by rw [Finsupp.notMem_support_iff.mp h,zero_smul]

theorem show_inj : Function.Injective G.showForm := by
  intro v w h
  apply Finsupp.ext
  rintro ⟨s,u,T⟩
  rw [← G.recover _ _ _ v,h,G.recover]

def castIn (z : Sheet p I) : Lin p A.Cell A.Address :=
  build (fun x => enter p x.1 (tag p x.2 (resolve (G.b x.1) z)))

omit [Fintype J] in
theorem cast_at (z : Sheet p I) (x : A.Cell) :
    G.castIn z (ket p x) = enter p x.1 (tag p x.2 (resolve (G.b x.1) z)) :=
  build_ket _ _

theorem show_cast (z : Sheet p I) (v : Vec p A.Cell) :
    G.showForm (G.castIn z v) = simple z (A.join v) := by
  suffices G.showForm.comp (G.castIn z) = (simple z).comp A.join from DFunLike.congr_fun this v
  apply test
  rintro ⟨s,u⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,cast_at,show_tag,word_dual _ _ (G.dual _) rfl,
    A.join_ket]

def adjoint : Output p I →ₗ[ℂ_[p]] A.All :=
  ∑ S, (G.castIn (Pi.single S 1)).comp (A.read.comp (LinearMap.proj S))

theorem adjoint_apply (f : Output p I) :
    G.adjoint f = ∑ S, G.castIn (Pi.single S 1) (A.read (f S)) := by
  rw [adjoint,LinearMap.sum_apply]
  rfl

theorem show_adjoint (f : Output p I) (h : ∀ S, A.join (A.read (f S)) = f S) :
    G.showForm (G.adjoint f) = f := by
  rw [adjoint_apply,map_sum]
  simpa only [show_cast,h] using (expand_simple (p:=p) f).symm

theorem cast_cost (z : Sheet p I) (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    Cost (A.gauge k ht) (A.mass k ht) (G.castIn z) ‖z‖ := by
  have he : ∀ s : A.Face, (fun y => A.mass k ht (s,y)) = (G.block 0 0 s).W k ht :=
    G.mass_eq _ _ _ _
  apply Cost.mk_build (norm_nonneg _)
  rintro ⟨s,u⟩
  apply enter_room
  rw [he]
  have hh := tag_room ((G.block 0 0 s).wt k ht) u (resolve (G.b s) z)
  apply hh.mono
  change ‖resolve (G.b s) z‖ * ((G.block 0 0 s).W k ht (u,∅)).1 ≤ _
  rw [← he]
  exact mul_le_mul_of_nonneg_right (resolve_bound _ (G.norm_b s) _) (A.gauge _ ht (s,u)).2.le

theorem adjoint_room (f : Output p I) {b t : ℝ} (k : ℕ) (ht : 1 ≤ t) (hb : 0 ≤ b)
    (h : ∀ S, Room (A.gauge k ht) (A.read (f S)) b) :
    Room (A.mass k ht) (G.adjoint f) b := by
  rw [adjoint_apply]
  refine Room.sum _ _ hb fun S _ => ?_
  apply ((G.cast_cost _ k ht).act (h S)).mono
  apply mul_le_of_le_one_left hb
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun T => by
    by_cases h : T = S <;> simp [h])

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

def alt (s : A.Face) (S : Finset I) := word (G.a s) S

def ordinary : A.End := blocks (fun s => (G.block 0 0 s).full)

def term (x : A.Cell) (i : I) :=
  A.coeffStep x i • A.atom (A.shift x i) +
    (dworkGamma p * G.slope x.1 i) • A.atom x

theorem show_ordinary (x : A.Cell) (S : Finset I) :
    G.showForm (G.ordinary (ket p (x.1,x.2,S))) =
      ∑ j, simple (up (G.a x.1 j) (G.alt x.1 S)) (G.term x j) := by
  rw [ordinary,← enter_ket,blocks_at,Chart.full_ket,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,show_tag,show_tag,
    assemble_wedge,assemble_single,term,map_add,map_smul,map_smul]
  rfl

omit [Fintype J] in
theorem ordinary_cost_aux (k : ℕ) {t : ℝ} (ht : 1 ≤ t) (s : A.Face) :
    Cost ((G.block 0 0 s).W k ht) ((G.block 0 0 s).W k ht) (G.block 0 0 s).full t :=
  Chart.full_cost _ _ _

theorem ordinary_cost (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    Cost (A.mass k ht) (A.mass k ht) G.ordinary t := by
  apply blocks_cost (zero_le_one.trans ht)
  intro s
  rw [G.mass_eq k 0 0 ht s]
  exact G.ordinary_cost_aux _ _ _

def termR (A : Atlas p I J) (x : A.Cell) (j : J) := A.atom x / put (A.ℓ j)

def logs (j : J) : A.End :=
  build fun y =>
    G.castIn (up (G.u j) (G.alt y.1 y.2.2)) (A.more j (ket p (A.chartCell y)))

def perturb : A.End := ∑ j, G.logs j

theorem show_logs (x : A.Cell) (S : Finset I) (j : J) :
    G.showForm (G.logs j (ket p (x.1,x.2,S))) =
      simple (up (G.u j) (G.alt x.1 S)) (termR A x j) := by
  rw [logs,build_ket,show_cast,join_more,A.join_ket]
  rfl

theorem logs_cost (k : ℕ) {t : ℝ} (ht : 1 ≤ t) (j : J) :
    Cost (A.mass k ht) (A.mass k ht) (G.logs j) t := by
  apply Cost.mk_build (zero_le_one.trans ht)
  intro y
  apply ((G.cast_cost _ k ht).act ((A.more_cost j k ht).col _)).mono
  exact mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans ht) (A.gauge k ht _).2.le)
    ((up_short (G.norm_u j) _).trans (norm_word _ (G.norm_a _) _))

theorem perturb_cost (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    Cost (A.mass k ht) (A.mass k ht) G.perturb t :=
  Cost.sum _ _ (zero_le_one.trans ht) (fun j _ => G.logs_cost _ _ j)

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

open Ratio

theorem term_sum (x : A.Cell) (i : I) :
    ∑ j, (G.a x.1 j i) • (G.term x j) =
    diff i (A.atom x) + (dworkGamma p * G.phase i) • A.atom x := by
  rw [A.diff_atom x i (fun j => G.a x.1 j i) (fun j => G.dL _ _ _),G.phase_eq i x.1,
    Finset.mul_sum,sum_smul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [term,smul_add,smul_smul,smul_smul,mul_comm (G.a x.1 j i),mul_comm (G.a x.1 j i),mul_assoc]

omit [Fintype I] in
theorem whole_ne (A : Atlas p I J) : put A.whole ≠ 0 :=
  put_ne (prod_ne_zero_iff.mpr (fun j _ => A.ne j))

theorem whole_log (i : I) :
    put (pderiv i A.whole) / put A.whole =
      ∑ j, put (MvPolynomial.C (G.u j i)) / put (A.ℓ j) := by
  rw [div_eq_iff (whole_ne _),← apply_put,whole,map_prod]
  refine prod_rule _ _ _ _ fun j _ => ?_
  rw [apply_put,G.dell,div_mul_cancel₀ _ (put_ne (A.ne j))]

theorem termR_sum (x : A.Cell) (i : I) :
    ∑ j, G.u j i • termR A x j =
      (put (pderiv i A.whole) / put A.whole) * A.atom x := by
  rw [G.whole_log,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [termR,putC,Algebra.smul_def,div_mul_eq_mul_div,← mul_div_assoc]

theorem collected {U : Type} [Fintype U] (a : U → Row p I) (z : Sheet p I)
    (x : U → FieldOf p I) : ∑ j, simple (up (a j) z) (x j) =
    ∑ i, simple (wedge p i z) (∑ j, a j i • x j) := by
  simp only [simple_up,map_sum]
  rw [sum_comm]

theorem ordinary_ext (x : A.Cell) (S : Finset I) :
    G.showForm (G.ordinary (ket p (x.1,x.2,S))) =
      ∑ i, simple (wedge p i (G.alt x.1 S))
        (diff i (A.atom x) + (dworkGamma p * G.phase i) • A.atom x) := by
  rw [show_ordinary,collected]
  exact sum_congr rfl fun _ _ => by rw [term_sum]

theorem perturb_ext (x : A.Cell) (S : Finset I) :
    G.showForm (G.perturb (ket p (x.1,x.2,S))) =
      ∑ i, simple (wedge p i (G.alt x.1 S))
        ((put (pderiv i A.whole) / put A.whole) * A.atom x) := by
  rw [perturb,LinearMap.sum_apply,map_sum]
  simp_rw [G.show_logs x S]
  rw [collected]
  exact sum_congr rfl fun _ _ => by rw [termR_sum]

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

namespace Atlas
variable (A : Atlas p I J)

open Box
namespace Geometry
variable {A} (G : A.Geometry)

def total (a : ℂ_[p]) : A.End := G.ordinary + a • G.perturb

theorem total_chain (a : ℂ_[p]) (v : A.All) :
    G.showForm (G.total a v) = connection G.phase A.whole a (G.showForm v) := by
  suffices G.showForm.comp (G.total a) = (connection G.phase A.whole a).comp G.showForm from
    DFunLike.congr_fun this v
  apply test
  rintro ⟨s,u,S⟩
  let x : A.Cell := (s,u)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,total,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,ordinary_ext G x,perturb_ext G x,show_ket,connection,exterior_simple,
      smul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [covariant_at,map_add,map_smul,x,alt]

theorem total_square (a : ℂ_[p]) : G.total a * G.total a = 0 := by
  apply test
  rintro ⟨s,u,S⟩
  apply G.show_inj
  rw [mul_apply_eq_comp,total_chain,total_chain,show_ket,connection_zero,
    LinearMap.zero_apply,map_zero]

theorem total_cost {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    Cost (A.mass k ht) (A.mass k ht) (G.total a) t :=
  (G.ordinary_cost k ht).add (((G.perturb_cost k ht).smul a).mono
    (mul_le_of_le_one_left (zero_le_one.trans ht) ha))

theorem mass_one (A : Atlas p I J) (k : ℕ) :
    A.mass k (le_refl (1:ℝ)) = unitWt _ := by
  funext x
  apply Subtype.ext
  change (1:ℝ)^_ = 1
  rw [one_pow]

theorem total_unit {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) :
    Cost (unitWt _) (unitWt _) (G.total a) 1 := by
  have hh := G.total_cost ha 0 (le_refl 1)
  rw [mass_one] at hh
  exact hh

end Geometry

end Atlas

end Forms

end TgfqtLongProof.Polar
end
