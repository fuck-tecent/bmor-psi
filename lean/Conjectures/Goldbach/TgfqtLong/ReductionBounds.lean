import Conjectures.Goldbach.TgfqtLong.Homotopy

/-!
# Quantitative estimates for the finite stages

Track the error through coefficient extraction and truncation. These estimates
supply the finite reduction required for the Frobenius power traces.
-/

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Slab
variable {f g : Slab p I} {b c : ℝ} {m n r d : ℕ}

variable {D : Pol p I} {k : ℕ}

theorem translate_coeff (p k j : ℕ) [Fact p.Prime] :
    rise p (j+1) * dworkGamma p =
    rise p j * (((k:ℂ_[p]) - 1/2) - ↑(k+j)) := by
  rw [mul_comm,rise_step,Nat.cast_add]
  ring

theorem shadow_step (hD : put D ≠ 0) (g : Row p I) (i : I)
    {j : ℕ} (hj : j < m) (f : Pol p I) :
    shadow D k m (horizontal D (g i) i (place j f)) =
      covariant g D ((k:ℂ_[p]) - 1/2) i (shadow D k m (place j f)) := by
  rw [horizontal_place,map_add,shadow_place _ hD hj.le,shadow_place _ hD (Nat.succ_le_of_lt hj),
    shadow_place _ hD hj.le,map_smul,map_smul,cov_quot _ hD,smul_div_assoc,smul_add,smul_smul,
    smul_smul,translate_coeff p k j,Nat.add_succ]

theorem shadow_diff (hD : put D ≠ 0) (g : Row p I) (i : I)
    (hf : Trunc f n) (hm : n < m) :
    shadow D k m (horizontal D (g i) i f) =
      covariant g D ((k:ℂ_[p]) - 1/2) i (shadow D k m f) := by
  rw [place_sum f hf,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun j hj => shadow_step hD g i ?_ _
  have := mem_range.mp hj
  omega

variable [Fintype J] [Fintype I] [LinearOrder J] [LinearOrder I] (A : Atlas p I J)
open Atlas Box

theorem shadow_read (k m : ℕ) (f : Slab p I) :
    A.join (A.read (shadow A.whole k m f)) = shadow A.whole k m f := by
  rw [shadow_at,← A.frac_const]
  obtain ⟨b,h⟩ := tame_some (accum A.whole m f)
  exact (A.fractions _ _ h).exact_eq

theorem shadow_fits (k : ℕ) (ho : Odd p) {l : ℕ} (h : 2*n < p^l) (hm : n ≤ m)
    (hf : Good f b n d) :
    A.Fits (shadow A.whole k m f) ((p:ℝ)^l*b) d (fun _ => k+n) := by
  rw [place_sum f hf.trunc,map_sum]
  refine Fits.sum _ _ (mul_nonneg (by positivity) hf.pos) fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [shadow_place _ (Geometry.whole_ne _) (by omega),← A.frac_const]
  apply ((A.fractions _ _ (hf.tame j)).smul _).mono
  · exact mul_le_mul_of_nonneg_right (rise_norm ho (k:=j) (by omega : 2*j < p^l)).1 hf.pos
  · exact le_rfl
  · exact fun _ => Nat.add_le_add_left (Nat.le_of_lt_succ hj') _

theorem shadow_room {t : ℝ} (ht : 1 ≤ t) (k : ℕ) (ho : Odd p) {l : ℕ}
    (h : 2*n < p^l) (hm : n ≤ m) (hf : Good f b n d) :
    Room (A.gauge (k+n) ht) (A.read (shadow A.whole k m f)) ((p:ℝ)^l*b * t^d) := by
  simpa [excess] using (shadow_fits A k ho h hm hf).room (k+n) ht

end Slab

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

open Slab
variable {n d m l k z : ℕ} {b c t : ℝ}

abbrev Page (p : ℕ) [Fact p.Prime] (I : Type) := Form I (Slab p I)
abbrev PageOp (p : ℕ) [Fact p.Prime] (I : Type) := Module.End ℂ_[p] (Page p I)

def Sized (x : Page p I) (b : ℝ) (n d : ℕ) := ∀ S, Good (x S) b n d

def onPage (F : Slab.Act p I) : PageOp p I where
  toFun x S := F (x S)
  map_add' x y := by funext S;simp
  map_smul' a x := by funext S;simp

def side (G : A.Geometry) : PageOp p I :=
  exterior (fun i => horizontal A.whole (G.phase i) i)

def vOp (A : Atlas p I J) := onPage (vertical A.whole)

def restore (A : Atlas p I J) (m : ℕ) := onPage (invert A.whole m)

def inject (S : Finset I) : Slab p I →ₗ[ℂ_[p]] Page p I :=
  simple (Pi.single S 1)

omit [Fintype I] in
theorem inject_at (f : Slab p I) (S T : Finset I) :
    inject S f T = if T = S then f else 0 := simple_single ..

omit [Fintype I] in
theorem inject_good {f : Slab p I} (hf : Good f b n d) (S : Finset I) :
    Sized (inject S f) b n d := by
  intro T
  rw [inject_at]
  split
  next => exact hf
  next => exact Good.zero hf.pos

omit [Fintype I] [LinearOrder I] in
theorem onPage_at (F : Slab.Act p I) (x : Page p I) (S : Finset I) :
    onPage F x S = F (x S) := rfl

omit [Fintype I] in
theorem inject_commute (F : Slab.Act p I) (S : Finset I) (f : Slab p I) :
    onPage F (inject S f) = inject S (F f) := by
  funext U
  by_cases he : U = S <;> simp [inject_at,onPage_at,he]

omit [Fintype J] in
theorem norm_phase (i : I) : ‖G.phase i‖ ≤ 1 := by
  have hs : ∅ ∈ A.sets := by
    by_contra h
    obtain ⟨c,_,he⟩ := A.reduce ∅ h
    simp at he
  let s : A.Face := ⟨∅,hs⟩
  rw [G.phase_eq i s]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (G.norm_slope _ _)).trans
    ((norm_le_pi_norm _ _).trans (G.norm_a _ _))

theorem side_at (x : Page p I) (S : Finset I) :
    G.side x S = ∑ i, if i ∈ S then sgn p S i •
      horizontal A.whole (G.phase i) i (x (S.erase i)) else 0 := by
  rw [side,exterior,LinearMap.sum_apply,Finset.sum_apply];rfl

theorem side_good {x : Page p I} (hx : Sized x b n d) :
    Sized (G.side x) b (n+1) (Fintype.card J+d) := by
  intro S
  rw [G.side_at]
  refine Good.sum _ _ (hx S).pos fun i _ => ?_
  split
  next => exact (horizontal_good A.whole_good (G.norm_phase i) i (hx _)).scale (sgn_norm ..).le
  next => exact Good.zero (hx S).pos

omit [Fintype I] in
theorem v_good (ho : Odd p) {x : Page p I} (hx : Sized x b n d) :
    Sized (vOp A x) b (n+1) (Fintype.card J+d) :=
  fun S => vertical_good ho A.whole_good (hx S)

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

open Slab
variable {n d m l k z : ℕ} {b c t : ℝ}

variable {x : Page p I}

def light (A : Atlas p I J) (k m : ℕ) : Page p I →ₗ[ℂ_[p]] Output p I where
  toFun x S := shadow A.whole k m (x S)
  map_add' x y := by funext S;simp
  map_smul' c x := by funext S;simp

def pass (k m : ℕ) := G.adjoint.comp (light A k m)

omit [Fintype I] in
theorem light_at (k m : ℕ) (x : Page p I) (S : Finset I) :
    light A k m x S = shadow A.whole k m (x S) := rfl

theorem show_pass (k m : ℕ) (x : Page p I) :
    G.showForm (G.pass k m x) = light A k m x :=
  G.show_adjoint _ (fun _ => shadow_read ..)

theorem pass_vanish (k : ℕ) (hx : ∀ S, Trunc (x S) n) (hm : n < m) :
    G.pass k m (vOp A x) = 0 := by
  apply G.show_inj
  rw [map_zero,show_pass]
  funext S
  exact shadow_vertical k (hx S) hm

theorem pass_side (k : ℕ) (hx : ∀ S, Trunc (x S) n) (hm : n < m) :
    G.pass k m (G.side x) = G.total ((k:ℂ_[p])-1/2) (G.pass k m x) := by
  apply G.show_inj
  rw [show_pass,total_chain,show_pass]
  funext S
  rw [light_at,side_at,map_sum,connection,exterior,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  change shadow _ _ _ _ = if i ∈ S then sgn p S i •
    covariant G.phase A.whole ((k:ℂ_[p])-1/2) i (shadow A.whole k m (x (S.erase i))) else 0
  split
  next => rw [map_smul,shadow_diff (whole_ne _) G.phase i (hx _) hm]
  next => rw [map_zero]

theorem pass_room (ht : 1 ≤ t) (k : ℕ) (ho : Odd p) (h : 2*n < p^l) (hm : n ≤ m)
    (hx : Sized x b n d) :
    Room (A.mass (k+n) ht) (G.pass k m x) ((p:ℝ)^l*b*t^d) := by
  apply G.adjoint_room
  · have := (hx ∅).pos
    have := zero_le_one.trans ht
    positivity
  exact fun S => shadow_room A ht k ho h hm (hx S)

theorem pass_unit (k : ℕ) (ho : Odd p) (h : 2*n < p^l) (hm : n ≤ m)
    (hx : Sized x b n d) :
    Room (unitWt _) (G.pass k m x) ((p:ℝ)^l*b) := by
  simpa only [mass_one,one_pow,mul_one] using G.pass_room (le_refl 1) k ho h hm hx

def relift (k M : ℕ) : A.All →ₗ[ℂ_[p]] Page p I where
  toFun v S := Slab.place M ((rise p M)⁻¹ • G.clear (k+M) v S)
  map_add' x y := by funext S;simp [smul_add]
  map_smul' c x := by funext S;simp [smul_comm c]

theorem relift_at (k M : ℕ) (v : A.All) (S : Finset I) :
    G.relift k M v S = Slab.place M ((rise p M)⁻¹ • G.clear (k+M) v S) := rfl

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

open Slab
variable {n d m l k z : ℕ} {b c t : ℝ}

open Family
variable {L N M : ℕ} {v : A.All} {x : Page p I}

theorem bound_exists {X : Type} (v : Vec p X) : ∃ b, Room (unitWt _) v b := by
  refine ⟨∑ i ∈ v.support, ‖v i‖,sum_nonneg (fun _ _ => norm_nonneg _),fun i => ?_⟩
  change ‖v i‖ * 1 ≤ _
  rw [mul_one]
  by_cases hi : i ∈ v.support
  · exact single_le_sum (f:=fun j => ‖v j‖) (fun _ _ => norm_nonneg _) hi
  rw [Finsupp.notMem_support_iff.mp hi,norm_zero]
  exact sum_nonneg fun _ _ => norm_nonneg _

theorem pass_relift (hm : M ≤ m) (hk : N+1 ≤ k+M) (hv : G.window L N v = v) :
    G.pass k m (G.relift k M v) = v := by
  obtain ⟨b,hb⟩ := bound_exists v
  apply G.show_inj
  rw [show_pass]
  funext S
  rw [light_at,relift_at,shadow_place _ (whole_ne A) hm,map_smul,smul_div_assoc,
    smul_inv_smul₀ (rise_ne p M),(G.clear_spec L N hk hv hb S).2,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (whole_ne A))]

theorem relift_good (ho : Odd p) (hM : 2*M < p^l) (hk : N+1 ≤ k+M)
    (hv : G.window L N v = v) (hb : Room (unitWt _) v b) :
    Sized (G.relift k M v) ((p:ℝ)^l*b) M (degreeCap I J (k+M) L) := by
  intro S
  rw [relift_at]
  exact Good.place _ (((G.clear_spec L N hk hv hb S).1.smul _).mono
    (mul_le_mul_of_nonneg_right (rise_norm ho hM).2 hb.pos) le_rfl)

theorem relift_low (k M L N : ℕ) {y : Sheet p J}
    (hy : lies (topSlots G.nodes (Fintype.card I)) y) {S : Finset I} (hs : S ≠ univ) :
    G.relift k M (G.supply L N y) S = 0 := by
  rw [relift_at]
  have he : G.clear (k+M) (G.supply L N y) S = 0 := by
    change strip _ = _
    rw [G.supply_top L N hy hs,mul_zero,map_zero]
  rw [he,smul_zero,map_zero]

theorem restore_error (ho : Odd p) (hm : 2*m < p^l)
    (hx : Sized x b m d) (hp : Room (unitWt _) (G.pass k m x) c) :
    Sized (x-vOp A (restore A m x)) ((p:ℝ)^l*c) m (Fintype.card J*m+d) := by
  intro S
  change Good (x S - vertical A.whole (invert A.whole m (x S))) _ _ _
  rw [invert_right _ (hx S).trunc]
  have he : put (accum A.whole m (x S)) = (put A.whole)^(k+m)*G.showForm (G.pass k m x) S := by
    rw [show_pass,light_at,shadow_at,mul_div_cancel₀ _ (pow_ne_zero _ (whole_ne A))]
  have ha : Tame (accum A.whole m (x S)) c (Fintype.card J*m+d) :=
    ⟨hp.pos,G.numerator_bound _ S hp he,(accum_good A.whole_good (hx S) ho hm).deg⟩
  exact Good.place _ ((ha.smul _).mono
    (mul_le_mul_of_nonneg_right (rise_norm ho hm).2 hp.pos) le_rfl)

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

namespace Size

def rim (p z : ℕ) := width p z+1
def fuel (p z : ℕ) : ℝ := (p:ℝ)^(depth p z+4)
def factorY (I J : Type) [Fintype I] [Fintype J] (p z : ℕ) :=
  Atlas.Geometry.degreeCap I J (add p z+width p z) (length z)
def rangeY (I J : Type) [Fintype I] [Fintype J] (p z : ℕ) :=
  Fintype.card J + factorY I J p z + z
def spanY (I J : Type) [Fintype I] [Fintype J] (p z : ℕ) :=
  Fintype.card J * rim p z + rangeY I J p z
def rate (p : ℕ) (I J : Type) [Fintype I] [Fintype J] :=
  (4+5*Fintype.card J+Fintype.card I)*(2*p^3)

variable (p z : ℕ) [Fact p.Prime]
theorem rim_lt : 2*rim p z < p^(depth p z+4) := by
  rw [pow_add _ (depth p z+2) 2]
  have h : width p z * 4 ≤ width p z * p^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2)
  change 2*(width p z+1) < width p z * p^2
  have := below_width p z
  omega

omit [Fact p.Prime] in
theorem fuel_mul : fuel p z = (width p z:ℝ)*(p:ℝ)^2 := by
  rw [fuel,width,Nat.cast_pow,pow_add _ (depth p z+2) 2]

theorem fuel_ge : 2*(width p z:ℝ) ≤ fuel p z := by
  have h := (Fact.out : p.Prime).two_le
  rw [fuel_mul,mul_comm]
  gcongr
  exact_mod_cast (le_trans h (Nat.le_self_pow (by decide) _ : p ≤ p^2))

theorem fuel_p : (p:ℝ) ≤ fuel p z :=
  le_self_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

theorem fuel_one : 1 ≤ fuel p z :=
  le_trans (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (fuel_p p z)

omit [Fact p.Prime] in
theorem fuel_bound : fuel p z ≤ (2*(p:ℝ)^5)*(z+1) := by
  rw [fuel_mul]
  have hh : (width p z:ℝ) ≤ 2*(p:ℝ)^3*(z+1) := by exact_mod_cast upper p z
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (p:ℝ)^2)).trans (by ring_nf; exact le_rfl)

theorem reach (I J : Type) [Fintype I] [Fintype J] :
    rim p z + spanY I J p z ≤ rate p I J * (z+1) := by
  have h := size_ge p z
  have h1 : rim p z ≤ 2*width p z := by unfold rim;omega
  have h2 : add p z + width p z ≤ 2*width p z := by have := (bounds p z).2.2;omega
  have h3 : length z ≤ width p z := by have := below_width p z;omega
  have h4 := Nat.mul_le_mul_left (Fintype.card J) h1
  have h5 := Nat.mul_le_mul_left (Fintype.card J) h2
  have h6 := Nat.mul_le_mul_left (Fintype.card I) h3
  have h7 := Nat.mul_le_mul_left (4+5*Fintype.card J+Fintype.card I) (upper p z)
  unfold rate spanY rangeY factorY Atlas.Geometry.degreeCap
  rw [mul_assoc _ (2*p^3)]
  apply le_trans _ h7
  have h8 : Fintype.card J ≤ Fintype.card J * width p z :=
    Nat.le_mul_of_pos_right _ (positive p z)
  nlinarith only [h,h1,h4,h5,h6,h8]

end Size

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
namespace Geometry
variable {A} (G : A.Geometry)

open Slab
variable {n d m l k z : ℕ} {b c t : ℝ}

open Family Size

structure Tower where
  W : G.Window
  B : G.Bundle
  odd : Odd p

namespace Tower
variable {G} (X : G.Tower) (z : ℕ)
variable {x : Page p I}

def solved := (X.W.solvable X.B X.odd z).some

def down (G : A.Geometry) (z : ℕ) := G.pass (Size.add p z) (rim p z)
def up (G : A.Geometry) (z : ℕ) := G.relift (Size.add p z) (Size.width p z)
def xi : PageOp p I := (up G z).comp ((X.solved z).H.comp (down G z))
def takeP := (X.solved z).P.comp (down G z)
def giveB (G : A.Geometry) (z : ℕ) := (up G z).comp (G.supply (Size.length z) (Size.cap p z))
def beta : PageOp p I := (giveB G z).comp (X.takeP z)
def diff : PageOp p I := 1 - G.side * X.xi z - X.xi z * G.side - X.beta z
def tau : PageOp p I := restore A (rim p z) * X.diff z

theorem enough : Size.cap p z + 1 ≤ Size.add p z + Size.width p z :=
  le_trans (Size.bounds p z).2.1 (Nat.le_add_left ..)

theorem down_side (G : A.Geometry) (ho : Odd p)
    (h : ∀ S, Trunc (x S) (Size.width p z)) :
    down G z (G.side x) = G.total (Size.tilt p z) (down G z x) := by
  rw [Size.tilt_eq _ _ ho]
  exact G.pass_side _ h (Nat.lt_succ_self _)

theorem down_unit (G : A.Geometry) (ho : Odd p) (hn : n ≤ rim p z) (h : Sized x b n d) :
    Room (unitWt _) (down G z x) (fuel p z*b) := by
  exact G.pass_unit _ ho ((Nat.mul_le_mul_left 2 hn).trans_lt (rim_lt p z)) hn h

theorem down_wt (h : Sized x 1 z z) :
    Room (A.mass (Size.start p z) X.W.lower.le) (down G z x) (fuel p z*X.W.t^z) := by
  have hn : z ≤ rim p z := le_trans (Nat.le_succ _) ((size_ge p z).trans (Nat.le_succ _))
  simpa only [mul_one,Size.start,down,fuel] using G.pass_room X.W.lower.le (Size.add p z) X.odd
    ((Nat.mul_le_mul_left 2 hn).trans_lt (rim_lt p z)) hn h

theorem up_good (G : A.Geometry) (ho : Odd p) {v : A.All}
    (hv : G.window (Size.length z) (Size.cap p z) v = v) (hb : Room (unitWt _) v b) :
    Sized (up G z v) (fuel p z*b) (Size.width p z) (factorY I J p z) :=
  G.relift_good ho ((Nat.mul_le_mul_left 2 (Nat.le_succ _)).trans_lt
    (rim_lt p z)) (enough z) hv hb

theorem down_xi (x : Page p I) : down G z (X.xi z x) = (X.solved z).H (down G z x) :=
  G.pass_relift (Nat.le_succ _) (enough z) ((X.solved z).range_h _)

theorem down_beta (x : Page p I) : down G z (X.beta z x) =
    G.supply (Size.length z) (Size.cap p z) (X.takeP z x) :=
  G.pass_relift (Nat.le_succ _) (enough z) (G.q_supply _ _ _)

end Tower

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

open Slab
variable {n d m l k z : ℕ} {b c t : ℝ}

open Family Size

namespace Tower
variable {G} (X : G.Tower) (z : ℕ)
variable {x : Page p I}

theorem xi_good (hn : n ≤ rim p z) (hx : Sized x 1 n d) :
    Sized (X.xi z x) (fuel p z^3) (Size.width p z) (factorY I J p z) := by
  have hu := (X.solved z).hc.act (down_unit z G X.odd hn hx)
  rw [mul_one] at hu
  have hi := up_good z G X.odd ((X.solved z).range_h _) hu
  intro S
  apply (hi S).mono _ le_rfl le_rfl
  have hf := (zero_le_one.trans (fuel_one p z))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fuel_ge p z) hf) hf).trans
    (by ring_nf;exact le_rfl)

theorem take_size (hn : n ≤ rim p z) (hx : Sized x 1 n d) :
    ‖X.takeP z x‖ ≤ fuel p z := by
  have he := (X.solved z).pc (down_unit z G X.odd hn hx)
  rw [mul_one] at he
  exact he

theorem give_size (G : A.Geometry) (ho : Odd p) (W : G.Window) {y : Sheet p J}
    (hy : ‖y‖ ≤ b) :
    Sized (giveB G z y) (fuel p z*b) (Size.width p z) (factorY I J p z) := by
  have h := W.limits z
  have h1 : G.Limits (Size.length z) (Size.cap p z) (Size.depth p z) 1 W.ρ :=
    ⟨le_rfl,h.nonneg,by simpa using (Box.Improve.grow h.lower h.nonneg).trans h.prod,
      h.small,h.low,h.high⟩
  have he := h1.supply 0 y
  rw [mass_one] at he
  exact up_good z G ho (G.q_supply _ _ _) (he.mono hy)

theorem give_low (G : A.Geometry) {y : Sheet p J}
    (hy : lies (topSlots G.nodes (Fintype.card I)) y) {S : Finset I} (hs : S ≠ univ) :
    giveB G z y S = 0 :=
  G.relift_low _ _ _ _ hy hs

theorem take_support (x : Page p I) :
    lies (topSlots G.nodes (Fintype.card I)) (X.takeP z x) :=
  (X.solved z).top _

theorem beta_low (x : Page p I) {S : Finset I} (hs : S ≠ univ) :
    X.beta z x S = 0 := give_low z G (X.take_support z x) hs

theorem diff_at (x : Page p I) : X.diff z x =
    x - G.side (X.xi z x) - X.xi z (G.side x) - X.beta z x := rfl

theorem diff_good (hx : Sized x 1 z z) :
    Sized (X.diff z x) (fuel p z^3) (rim p z) (rangeY I J p z) := by
  have hn : z ≤ rim p z := (Nat.le_succ _).trans ((size_ge p z).trans (Nat.le_succ _))
  have hd : z+1 ≤ rim p z := (size_ge p z).trans (Nat.le_succ _)
  have hn' := Nat.le_succ (Size.width p z)
  have hc := fuel_one p z
  have hh := G.side_good (X.xi_good z hn hx)
  have hv := X.xi_good z hd (G.side_good hx)
  have hb := give_size z G X.odd X.W (X.take_size z hn hx)
  rw [diff_at]
  intro S
  unfold rangeY
  exact ((((hx S).mono (one_le_pow₀ hc) hn (by omega)).sub
    ((hh S).mono le_rfl le_rfl (by omega))).sub
    ((hv S).mono le_rfl hn' (by omega))).sub
    ((hb S).mono (by rw [← sq];exact pow_le_pow_right₀ hc (by decide)) hn' (by omega))

theorem ratio (t : ℝ) (ht : 1 < t) :
    (t^Size.length z)⁻¹*(2*(Size.width p z:ℝ))^6*(fuel p z*t^z) ≤
      fuel p z^7*(t^z)⁻¹ := by
  have ht' := zero_lt_one.trans ht
  have h := fuel_ge p z
  have h1 := zero_le_one.trans (fuel_one p z)
  calc
    _ ≤ (t^(z+z))⁻¹*fuel p z^6*(fuel p z*t^z) := by
      gcongr
      · exact ht.le
      · unfold Size.length;omega
    _ = _ := by rw [pow_add];field_simp

theorem take_small (hx : Sized x 1 z z) :
    ‖X.takeP z (G.side x)‖ ≤ fuel p z^7*(X.W.t^z)⁻¹ := by
  rw [takeP,LinearMap.comp_apply,down_side z G X.odd (fun S =>
    (hx S).trunc.mono ((Nat.le_succ _).trans (size_ge p z)))]
  exact ((X.solved z).endc (X.down_wt z hx)).trans (ratio z _ X.W.lower)

theorem down_diff (hx : Sized x 1 z z) :
    Room (unitWt _) (down G z (X.diff z x)) (fuel p z^7*(X.W.t^z)⁻¹) := by
  have hn := (Nat.le_succ _).trans (size_ge p z)
  have hξ := X.xi_good z (hn.trans (Nat.le_succ _)) hx
  rw [diff_at,map_sub,map_sub,map_sub,down_beta,down_xi,
    down_side z G X.odd (fun S => (hx S).trunc.mono hn),
    down_side z G X.odd (fun S => (hξ S).trunc),down_xi]
  exact ((X.solved z).hom (X.down_wt z hx)).mono (ratio z _ X.W.lower)

theorem tau_good (hx : Sized x 1 z z) :
    Sized (X.tau z x) (fuel p z^6) (rim p z) (spanY I J p z) := by
  intro S
  have h := invert_good A.whole_good X.odd (rim_lt p z) (X.diff_good z hx S)
  apply h.mono _ le_rfl le_rfl
  change (p:ℝ)*fuel p z^2*fuel p z^3 ≤ _
  have h1 := zero_le_one.trans (fuel_one p z)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (fuel_p p z) (sq_nonneg _)) (pow_nonneg h1 3)).trans (by ring_nf;exact le_rfl)

theorem upper_error (hx : Sized x 1 z z) :
    Sized (x - G.side (X.xi z x) - X.xi z (G.side x) - X.beta z x - vOp A (X.tau z x))
      (fuel p z^8*(X.W.t^z)⁻¹) (rim p z) (spanY I J p z) := by
  have h := G.restore_error X.odd (rim_lt p z) (X.diff_good z hx) (X.down_diff z hx)
  rw [← mul_assoc,← show fuel p z = (p:ℝ)^(depth p z+4) from rfl,← pow_succ'] at h
  exact h

theorem down_v (G : A.Geometry) (hx : ∀ S, Trunc (x S) z) :
    down G z (vOp A x) = 0 :=
  G.pass_vanish _ hx ((size_ge p z).trans (Nat.le_succ _))

theorem take_v (hx : ∀ S, Trunc (x S) z) :
    X.takeP z (vOp A x) = 0 := by
  rw [takeP,LinearMap.comp_apply,down_v z G hx,map_zero]

theorem diff_v (hx : Sized x 1 z z) : X.diff z (vOp A x) = vOp A x := by
  have h := down_v z G (fun S => (hx S).trunc)
  have hh := down_side z G X.odd
    (fun S => ((v_good (A:=A) X.odd hx) S).trunc.mono (size_ge p z))
  rw [h,map_zero] at hh
  simp only [diff_at,xi,beta,takeP,LinearMap.comp_apply,h,hh,map_zero,sub_zero]

theorem lower_exact (hx : Sized x 1 z z) :
    X.tau z (vOp A x) = x := by
  rw [tau,mul_apply_eq_comp,X.diff_v z hx]
  funext S
  exact invert_left _ (hx S).trunc ((size_ge p z).trans (Nat.le_succ _))

end Tower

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

abbrev Word (I : Type) := Index (Option I)

def rest (u : Word I) := expn (fun i => u (some i))

def leaf (p : ℕ) [Fact p.Prime] (u : Word I) : Slab p I :=
  Slab.place (u none) (monomial (rest u) 1)

def line (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] :
    Slab p I →ₗ[ℂ_[p]] Word I → ℂ_[p] where
  toFun f u := (f (u none)).coeff (rest u)
  map_add' x y := by funext u;simp
  map_smul' a x := by funext u;simp

theorem line_at (f : Slab p I) (u : Word I) :
    line p I f u = (f (u none)).coeff (rest u) := rfl

def pair (j : ℕ) (u : I →₀ ℕ) : Word I := fun i => Option.elim i j u

theorem rest_pair (j : ℕ) (u : I →₀ ℕ) : rest (pair j u) = u := by ext; rfl

theorem pair_rest (u : Word I) : pair (u none) (rest u) = u := by
  funext i
  cases i <;> rfl

theorem line_inj : Function.Injective (line p I) := by
  intro x y h
  funext j
  ext u
  have e := congrFun h (pair j u)
  rw [line_at,line_at,rest_pair] at e
  exact e

theorem leaf_at (u v : Word I) : line p I (leaf p u) v = if v = u then 1 else 0 := by
  rw [line_at,leaf,Slab.place_at]
  split
  next hn =>
    rw [coeff_monomial]
    have h : rest u = rest v ↔ v = u := by
      refine ⟨fun he => ?_,fun e => by rw [e]⟩
      funext a
      cases a with
      | none => exact hn
      | some i => exact congrArg (fun a : I →₀ ℕ => a i) he.symm
    simp only [h]
  next hn =>
    rw [ite_eq_right (fun h => hn (congrFun h _))]; rfl

theorem length (u : Word I) :
    total u = u none + Finsupp.degree (rest u) := by
  rw [total,Fintype.sum_option,Finsupp.degree_eq_sum];rfl

theorem leaf_good (p : ℕ) [Fact p.Prime] (u : Word I) :
    Good (leaf p u) 1 (u none) (Finsupp.degree (rest u)) := by
  apply Good.place
  refine ⟨zero_le_one,fun j => ?_,?_⟩
  · rw [coeff_monomial]
    split <;> simp
  rw [totalDegree_monomial _ one_ne_zero]
  exact le_rfl

theorem leaf_low {u : Word I} (h : total u ≤ z) : Good (leaf p u) 1 z z := by
  rw [length] at h
  exact (leaf_good p u).mono le_rfl (by omega) (by omega)

theorem line_bounds (h : Good f b n d) (u : Word I) :
    ‖line p I f u‖ ≤ b ∧ (line p I f u ≠ 0 → total u ≤ n+d) := by
  refine ⟨(h.tame _).size _,fun hu => ?_⟩
  rw [length]
  apply Nat.add_le_add
  · exact le_of_not_gt fun hj => hu (by rw [line_at,h.trunc _ hj];rfl)
  exact (h.tame _).order (mem_support_iff.mpr hu)

def limit (I : Type) [Fintype I] (z : ℕ) : Finset (Word I) :=
  (Set.finite_Iic (fun _ : Option I => z)).toFinset.filter (fun u => total u ≤ z)

theorem mem_limit {u : Word I} : u ∈ limit I z ↔ total u ≤ z := by
  rw [limit,mem_filter,Set.Finite.mem_toFinset,Set.mem_Iic]
  exact and_iff_right_of_imp fun h i => (part_le _ _).trans h

theorem decompose (h : Good f b n d) (hz : n+d ≤ z) :
    f = ∑ u ∈ limit I z, line p I f u • leaf p u := by
  apply line_inj
  funext v
  rw [map_sum,Finset.sum_apply]
  have hh (u : Word I) (hu : u ∈ limit I z) (hu' : u ≠ v) :
      line p I (line p I f u • leaf p u) v = 0 := by
    rw [map_smul,Pi.smul_apply,leaf_at,ite_eq_right (Ne.symm hu'),smul_zero]
  rw [sum_eq_single v hh (fun hv => by
    rw [show line p I f v = 0 from by
      by_contra h0
      exact hv (mem_limit.mpr (((line_bounds h v).2 h0).trans hz)),zero_smul,map_zero];rfl)]
  rw [map_smul,Pi.smul_apply,leaf_at,ite_eq_left rfl,smul_eq_mul,mul_one]

def vals (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (r : Radius) :
    TSeries p (Option I) r →ₗ[ℂ_[p]] Word I → ℂ_[p] where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem from_vals (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (r : Radius) :
    ∃ g, g ∘ₗ vals p I r = LinearMap.id :=
  LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr
    (fun _ _ h => WeightedC0.ext (congrFun h)))

def pack (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (r : Radius) :=
  (from_vals p I r).choose.comp (line p I)

theorem pack_leaf (r : Radius) (u : Word I) :
    pack p I r (leaf p u) = basic p r u := by
  have he : line p I (leaf p u) = vals p I r (basic p r u) := by
    funext v
    rw [leaf_at]
    change _ = (WeightedC0.single (w:=rad p r) u (1:ℂ_[p])) v
    rw [WeightedC0.single_apply]
  rw [pack,LinearMap.comp_apply,he]
  exact DFunLike.congr_fun (from_vals p I r).choose_spec (basic p r u)

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable {w : J → PosReal} {v : U → PosReal}

theorem by_columns {F : Maps p w v} (hb : 0 ≤ b)
    (h : ∀ i, ‖F (WeightedC0.single i 1)‖ ≤ b * (w i).1) : ‖F‖ ≤ b := by
  let y i := F (WeightedC0.single i 1)
  have he : F = WeightedC0.mkCLM y b hb h :=
    on_basis fun i => (extend_basis y hb h i).symm
  rw [he]
  exact WeightedC0.norm_mkCLM_le ..

theorem one_rad (p : ℕ) (r : Radius) (u : Index I) : 1 ≤ (rad p r u).1 :=
  one_le_pow₀ r.hi.le

theorem column_bound {F : Maps p (rad p r (I:=Option I)) w}
    (hb : 0 ≤ b) (h : ∀ u, ‖F (basic p r u)‖ ≤ b) : ‖F‖ ≤ b :=
  by_columns hb fun i => (h i).trans (le_mul_of_one_le_right hb (one_rad ..))

def clipped (z : ℕ) (F : Slab p I →ₗ[ℂ_[p]] WeightedC0 p J w) (u : Word I) :=
  if total u ≤ z then F (leaf p u) else 0

theorem clip_bound (r : Radius) (z : ℕ) (F : Slab p I →ₗ[ℂ_[p]] WeightedC0 p J w) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ u, ‖clipped z F u‖ ≤ b * (rad p r u).1 := by
  let b := ∑ i ∈ limit I z, ‖F (leaf p i)‖
  have hb : 0 ≤ b := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨b,hb,fun u => le_trans ?_ (le_mul_of_one_le_right hb (one_rad ..))⟩
  rw [clipped]
  split
  next hu =>
    exact single_le_sum (f:=fun i => ‖F (leaf p i)‖)
      (fun _ _ => norm_nonneg _) (mem_limit.mpr hu)
  next => rw [norm_zero];exact hb

def cut (r : Radius) (z : ℕ) (F : Slab p I →ₗ[ℂ_[p]] WeightedC0 p J w) :
    Maps p (rad p r (I:=Option I)) w :=
  WeightedC0.mkCLM (clipped z F) _ (clip_bound r z F).choose_spec.1 (clip_bound r z F).choose_spec.2

theorem cut_at (r : Radius) (z : ℕ) (F : Slab p I →ₗ[ℂ_[p]] WeightedC0 p J w) (u : Word I) :
    cut r z F (basic p r u) = if total u ≤ z then F (leaf p u) else 0 :=
  extend_basis _ _ _ _

theorem cut_pack (r : Radius) (F : Slab p I →ₗ[ℂ_[p]] WeightedC0 p J w)
    (hf : Good f b n d) (hz : n+d ≤ z) :
    cut r z F (pack p I r f) = F f := by
  rw [decompose hf hz,map_sum,map_sum,map_sum]
  exact sum_congr rfl fun i hi => by
    rw [map_smul,map_smul,map_smul,pack_leaf,cut_at,ite_eq_left (mem_limit.mp hi)]

theorem cut_bound (F : Slab p I →ₗ[ℂ_[p]] WeightedC0 p J w) (hb : 0 ≤ b)
    (h : ∀ f, Good f 1 z z → ‖F f‖ ≤ b) :
    ‖cut r z F‖ ≤ b := by
  refine column_bound hb fun u => ?_
  rw [cut_at]
  split
  next hu => exact h _ (leaf_low hu)
  next => rw [norm_zero];exact hb

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

open Narrow

theorem sum_bound {w : J → PosReal} (s : Finset U) (x : U → WeightedC0 p J w) (hb : 0 ≤ b)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ b) : ‖∑ i ∈ s, x i‖ ≤ b := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (hx _ (mem_insert_self ..)) (ih fun i hi => hx i (mem_insert_of_mem hi)))

theorem pack_bound (r : Radius) (h : Good f b n d) (he : n+d ≤ m) :
    ‖pack p I r f‖ ≤ b * r.r^(p*m) := by
  have hr := r.pos
  rw [decompose h he,map_sum]
  refine sum_bound _ _ (mul_nonneg h.pos (by positivity)) fun i hi => ?_
  rw [map_smul,pack_leaf,norm_smul,norm_basic]
  exact mul_le_mul (line_bounds h i).1
    (pow_le_pow_right₀ r.hi.le (Nat.mul_le_mul_left p (mem_limit.mp hi)))
    (rad p r i).2.le h.pos

theorem include_pack (h : l.r ≤ r.r) (hf : Good f b n d) :
    includeMap p (Option I) h (pack p I r f) = pack p I l f := by
  rw [decompose hf le_rfl,map_sum,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,map_smul,pack_leaf,pack_leaf,inc_basic]

theorem cut_inc {w : J → PosReal} (h : l.r ≤ r.r)
    (F : Slab p I →ₗ[ℂ_[p]] WeightedC0 p J w) :
    cut r z F = (cut l z F).comp (includeMap p (Option I) h) := by
  apply on_basis
  intro i
  change cut r z F (basic p r i) = cut l z F (includeMap p (Option I) h (basic p r i))
  rw [inc_basic,cut_at,cut_at]

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

open Action

theorem packed (r : Radius) (n : ℕ) (s : I →₀ ℕ) (a : ℂ_[p]) :
    pack p I r (Slab.place n (monomial s a)) = a • basic p r (pair n s) := by
  rw [← pack_leaf,leaf,rest_pair,← map_smul,← map_smul,smul_monomial,smul_eq_mul,mul_one]
  rfl

theorem added (u : Word I) (s : I →₀ ℕ) :
    pair (u none + 1) (s + rest u) = u + pair 1 s := by
  funext i
  cases i with
  | none => rfl
  | some i => exact add_comm (s i) _

theorem sub_word (u : Word I) (i : I) :
    pair (u none) (rest u - Finsupp.single i 1) = u - coord (some i) := by
  funext j
  cases j with
  | none => simp [pair,coord]
  | some j =>
    simp [pair,Finsupp.single_apply,coord,rest,expn_at,eq_comm]

theorem cross_word (u : Word I) (s : I →₀ ℕ) (i : I) (hs : s i ≠ 0) :
    pair (u none + 1) (s - Finsupp.single i 1 + rest u) =
      u + pair 1 s - coord (some i) := by
  funext j
  cases j with
  | none => simp [pair,coord]
  | some j =>
    by_cases h : i = j
    · subst j; simp [pair,coord,rest,expn_at];omega
    · simp [pair,coord,rest,expn_at,Ne.symm h,add_comm]

variable [Fintype J]
def charges (g : I → ℂ_[p]) (a : J → ℂ_[p]) : I ⊕ J → ℂ_[p] := Sum.elim g a

def powers (w : J → I →₀ ℕ) : I ⊕ J → Word I :=
  Sum.elim (fun i => coord (some i)) (fun j => pair 1 (w j))

def poly (a : J → ℂ_[p]) (w : J → I →₀ ℕ) : Pol p I := ∑ j, monomial (w j) (a j)

def arrow (r : Radius) (g : I → ℂ_[p]) (a : J → ℂ_[p]) (w : J → I →₀ ℕ)
    (i : Option I) : Op p (Option I) r :=
  Action.simple r {none} (charges g a) (powers w) i

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

open Action
variable [Fintype J] (r : Radius) (g : I → ℂ_[p]) (a : J → ℂ_[p]) (w : J → I →₀ ℕ)
variable (u : Word I)

theorem expand_plain (i : Option I) :
    Action.plain r {none} (charges g a) (powers w) i (basic p r u) =
      (u i:ℂ_[p]) • basic p r u + Action.half p {none} i • basic p r u +
        ((∑ j, (coord (some j) i:ℂ_[p]) • ((dworkGamma p*g j) •
          basic p r (u+coord (some j)))) +
        ∑ j, (pair 1 (w j) i:ℂ_[p]) • ((dworkGamma p*a j) • basic p r (u+pair 1 (w j)))) := by
  simp only [Action.plain,shiftE,Action.point,add_apply,sum_apply,
    smul_apply,E_basic,mov_basic,Fintype.sum_sum_type]
  rfl

theorem arrow_v :
    arrow r g a w none (basic p r u) = pack p I r (vertical (poly a w) (leaf p u)) := by
  rw [arrow,Action.simple,ite_eq_left (mem_singleton_self _),expand_plain]
  have he : (∑ j : I, (coord (some j) none:ℂ_[p]) • ((dworkGamma p*g j) •
      basic p r (u+coord (some j)))) = 0 := by simp [coord]
  rw [he,zero_add,Action.half,ite_eq_left (mem_singleton_self _),← add_smul,
    leaf,vertical_place,map_add,map_smul,map_smul,packed,pair_rest,one_smul]
  congr 1
  rw [poly,sum_mul,Finset.smul_sum,map_sum,map_sum]
  exact sum_congr rfl fun j _ => by
    rw [map_smul,map_smul,monomial_mul_monomial,mul_one,packed,added,smul_smul,
      show pair 1 (w j) none = 1 from rfl,Nat.cast_one,one_mul,smul_smul]

theorem slope_part (i : I) :
    (∑ j : I, (coord (some j) (some i):ℂ_[p]) • ((dworkGamma p*g j) •
      basic p r (u+coord (some j)))) = (dworkGamma p*g i) • basic p r (u+coord (some i)) := by
  rw [sum_eq_single i]
  · simp [coord]
  · intro j _ hj
    simp [coord,Ne.symm hj]
  · simp

theorem arrow_y (i : I) :
    arrow r g a w (some i) (basic p r u) =
      pack p I r (horizontal (poly a w) (g i) i (leaf p u)) := by
  have ht : some i ∉ ({none}:Finset (Option I)) := by simp
  rw [arrow,Action.simple,ite_eq_right ht,mul_apply_eq_comp,expand_plain,slope_part,
    Action.half,ite_eq_right ht,zero_smul,add_zero,leaf,horizontal_place,pderiv_monomial,
    map_add,map_add,map_add,map_smul,map_smul,map_smul,down_basis,map_smul,down_basis, add_tsub_cancel_right,
    map_add,map_add,packed,one_mul,map_smul,map_smul,packed,sub_word,pair_rest,one_smul,
    ← add_assoc]
  congr 1
  rw [poly,map_sum,map_sum,sum_mul,map_sum,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pderiv_monomial,monomial_mul_monomial,mul_one,map_smul,map_smul,down_basis,
    packed,show pair 1 (w j) (some i) = w j i from rfl]
  by_cases he : w j i = 0
  · simp [he]
  rw [cross_word _ _ _ he,smul_smul,smul_smul]
  congr 1
  ring

def action (D : Pol p I) (g : I → ℂ_[p]) (i : Option I) : Slab.Act p I :=
  i.elim (vertical D) (fun j => horizontal D (g j) j)

theorem arrow_action (i : Option I) :
    arrow r g a w i (basic p r u) =
      pack p I r (action (poly a w) g i (leaf p u)) := by
  cases i with
  | none => exact arrow_v ..
  | some i => exact arrow_y ..

theorem arrow_pack (i : Option I) (h : Good f b n d) :
    arrow r g a w i (pack p I r f) = pack p I r (action (poly a w) g i f) := by
  rw [decompose h le_rfl,map_sum,map_sum,map_sum,map_sum]
  exact sum_congr rfl fun j _ => by
    rw [map_smul,map_smul,map_smul,map_smul,pack_leaf,arrow_action]

end Book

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

open EvalSum Slab

namespace Book
variable {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

abbrev Rows (I : Type) := Finset (Option I)
def floorR (S : Finset I) := S.image some
def roof (S : Finset I) := insertNone S

theorem mem_floorR (S : Finset I) : none ∉ floorR S := by simp [floorR]
omit [LinearOrder I] in
theorem mem_roof (S : Finset I) : none ∈ roof S := by simp [roof]

theorem row_cases (R : Rows I) :
    R = floorR (eraseNone R) ∨ R = roof (eraseNone R) := by
  by_cases h : none ∈ R
  · right;rw [roof,insertNone_eraseNone,insert_eq_of_mem h]
  left;ext (_|i) <;> simp [floorR,h]

variable [Fintype I]
theorem floor_ne_top (S : Finset I) : floorR S ≠ univ :=
  fun he => mem_floorR S (he.symm ▸ mem_univ _)

omit [LinearOrder I] in
theorem roof_top (S : Finset I) : roof S = univ ↔ S = univ := by
  have h : roof (univ : Finset I) = univ := by ext (_|i) <;> simp [roof]
  rw [← h]; exact insertNone.injective.eq_iff

def splitRows : Finset I ⊕ Finset I ≃ Rows I where
  toFun := Sum.elim floorR roof
  invFun R := if none ∈ R then .inr (eraseNone R) else .inl (eraseNone R)
  left_inv := by
    rintro (S|S)
    · simp [floorR]
    · simp [roof]
  right_inv := by
    intro R
    dsimp only
    rcases row_cases R with h|h
    · rw [ite_eq_right (show none ∉ R by rw [h];exact mem_floorR _)]
      exact h.symm
    · rw [ite_eq_left (show none ∈ R by rw [h];exact mem_roof _)]
      exact h.symm

theorem split_sum {Y : Type} [AddCommMonoid Y] (f : Rows I → Y) :
    ∑ i, f i = (∑ i, f (floorR i)) + ∑ i, f (roof i) := by
  rw [← Equiv.sum_comp splitRows f,Fintype.sum_sum_type]
  rfl

def signs (p : ℕ) [Fact p.Prime] (S : Rows I) (i : Option I) : ℂ_[p] :=
  i.elim 1 fun j => if none ∈ S then sgn p (eraseNone S) j else 0

omit [Fintype I] in
theorem signs_bound (p : ℕ) [Fact p.Prime] (S : Rows I) (i : Option I) :
    ‖signs p S i‖ ≤ 1 := by
  cases i with
  | none => exact (norm_one (α:=ℂ_[p])).le
  | some j => by_cases h : none ∈ S <;> simp [signs,h,sgn_norm]

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Action
variable (D : Pol p I) (g₀ : I → ℂ_[p])

def key (R S : Rows I) : Slab.Act p I := ∑ i, if i ∉ S ∧ R = insert i S then
  signs p S i • action D g₀ i else 0

def wire [Fintype J] (r : Radius) (g₀ : I → ℂ_[p]) (a : J → ℂ_[p]) (w : J → I →₀ ℕ)
    (R S : Rows I) := chainMap r (charges g₀ a) (powers w) {none} (signs p) R S

theorem key_at (R S : Rows I) (f : Slab p I) :
    key D g₀ R S f = ∑ i, if i ∉ S ∧ R = insert i S then signs p S i •
      action D g₀ i f else 0 := by
  rw [key,LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by split <;> rfl

variable [Fintype J] (a : J → ℂ_[p]) (w : J → I →₀ ℕ)

theorem wire_pack (r : Radius) (R S : Rows I) (h : Good f b n d) :
    wire r g₀ a w R S (pack p I r f) = pack p I r (key (poly a w) g₀ R S f) := by
  rw [wire,chainMap,sum_apply,key_at,map_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> split
  · rw [smul_apply,map_smul]
    exact congrArg (signs p S i • ·) (arrow_pack r g₀ a w i h)
  next h h' => exact (h' ⟨h.1,h.2.trans (by ext; simp)⟩).elim
  next h h' => exact (h ⟨h'.1,h'.2.trans (by ext; simp)⟩).elim
  · rw [map_zero];rfl

theorem wire_leaf (r : Radius) (R S : Rows I) (u : Word I) :
    wire r g₀ a w R S (basic p r u) =
      pack p I r (key (poly a w) g₀ R S (leaf p u)) := by
  rw [← pack_leaf,wire_pack _ _ _ _ _ _ (leaf_good _ _)]

theorem key_good (ho : Odd p) (hD : Tame D 1 m) (hg : ∀ i, ‖g₀ i‖ ≤ 1)
    (R S : Rows I) (h : Good f b n d) :
    Good (key D g₀ R S f) b (n+1) (m+d) := by
  rw [key_at]
  refine Good.sum _ _ h.pos fun i _ => ?_
  split
  next =>
    apply Good.scale _ (signs_bound ..)
    cases i with
    | none => exact vertical_good ho hD h
    | some j => exact horizontal_good hD (hg j) j h
  next => exact Good.zero h.pos

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

variable (D : Pol p I) (g₀ : I → ℂ_[p])

theorem key_ground (S : Finset I) (R : Rows I) (f : Slab p I) :
    key D g₀ R (floorR S) f = if R = roof S then vertical D f else 0 := by
  have hs : insert none (floorR S) = roof S := by ext (_|i) <;> simp [floorR,roof]
  rw [key_at,Fintype.sum_option]
  simp [mem_floorR,hs,signs,action]

omit [Fintype I] in
theorem step_iff (R S : Finset I) (i : I) :
    (some i ∉ roof S ∧ roof R = insert (some i) (roof S)) ↔
      i ∈ R ∧ R.erase i = S := by
  have he : insert (some i) (roof S) = roof (insert i S) := by
    ext (_|j) <;> simp [roof]
  rw [he,roof,roof,roof,insertNone.injective.eq_iff]
  simp only [some_mem_insertNone]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨mem_insert_self ..,erase_insert h⟩
  rintro ⟨h,rfl⟩
  exact ⟨notMem_erase _ _,(insert_erase h).symm⟩

open Atlas.Geometry
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} (G : A.Geometry)

theorem key_roof (R S : Finset I) (f : Slab p I) :
    key A.whole G.phase (roof R) (roof S) f = G.side (inject S f) R := by
  rw [key_at,Fintype.sum_option,ite_eq_right (fun h => h.1 (mem_roof _)),zero_add,G.side_at]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R
  · by_cases hs : R.erase i = S
    · rw [ite_eq_left ((step_iff ..).mpr ⟨hi,hs⟩),ite_eq_left hi,inject_at,ite_eq_left hs]
      change (if none ∈ roof S then sgn p (eraseNone (roof S)) i else 0) • _ = _
      rw [ite_eq_left (mem_roof _),roof,eraseNone_insertNone,← hs,sgn_erase];rfl
    rw [ite_eq_right (fun h => hs ((step_iff ..).mp h).2),ite_eq_left hi,inject_at,
      ite_eq_right hs,map_zero,smul_zero]
  rw [ite_eq_right (fun h => hi ((step_iff ..).mp h).1),ite_eq_right hi]

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Atlas Atlas.Geometry Atlas.Geometry.Tower
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} {G : A.Geometry}
variable (X : G.Tower) (z : ℕ)

def swing (R S : Rows I) : Slab.Act p I :=
  if none ∈ S then (LinearMap.proj (eraseNone R)).comp
    (((if none ∈ R then X.xi z else X.tau z) : PageOp p I).comp (inject (eraseNone S)))
  else 0

theorem swing_floor (R : Rows I) (S : Finset I) (f : Slab p I) :
    swing X z R (floorR S) f = 0 := by rw [swing,ite_eq_right (mem_floorR _)];rfl

theorem swing_cross (R S : Finset I) (f : Slab p I) :
    swing X z (floorR R) (roof S) f = X.tau z (inject S f) R := by
  rw [swing,ite_eq_left (mem_roof _),ite_eq_right (mem_floorR _),roof,eraseNone_insertNone,
    floorR,eraseNone_image_some];rfl

theorem swing_roof (R S : Finset I) (f : Slab p I) :
    swing X z (roof R) (roof S) f = X.xi z (inject S f) R := by
  rw [swing,ite_eq_left (mem_roof _),ite_eq_left (mem_roof _),roof,roof,eraseNone_insertNone,
    eraseNone_insertNone];rfl

theorem swing_good (R S : Rows I) (h : Good f 1 z z) :
    Good (swing X z R S f) (Size.fuel p z^6) (Size.rim p z) (Size.spanY I J p z) := by
  rcases row_cases S with hs|hs
  · rw [hs,swing_floor];exact Good.zero (by positivity)
  rcases row_cases R with hr|hr
  · rw [hr,hs,swing_cross]
    exact X.tau_good z (inject_good h _) _
  rw [hr,hs,swing_roof]
  exact (X.xi_good z (Nat.le_succ _ |>.trans ((Size.size_ge p z).trans
    (Nat.le_succ _))) (inject_good h _) _).mono
    (pow_le_pow_right₀ (Size.fuel_one p z) (by decide)) (Nat.le_succ _)
    (by unfold Size.spanY Size.rangeY;omega)

def traceTerm (S : Rows I) (f : Slab p I) : Slab p I :=
  ∑ R, (key A.whole G.phase S R (swing X z R S f) +
    swing X z S R (key A.whole G.phase R S f))

theorem low_sum (S : Finset I) (h : Good f 1 z z) :
    traceTerm X z (floorR S) f = f := by
  rw [traceTerm,split_sum]
  simp only [swing_floor,map_zero,zero_add,sum_const_zero,key_ground,
    show ∀ R : Finset I, roof R = roof S ↔ R = S from fun R => insertNone.injective.eq_iff]
  rw [sum_eq_single S]
  · rw [ite_eq_left rfl,swing_cross,← inject_commute]
    exact (congrFun (X.lower_exact z (inject_good h S)) S).trans
      (by rw [inject_at,ite_eq_left rfl])
  · exact fun T _ ht => by rw [ite_eq_right ht,map_zero]
  · simp

theorem page_split (F : PageOp p I) (x : Page p I) (S : Finset I) :
    ∑ T, F (inject T (x T)) S = F x S := by
  have he : ∑ T, inject T (x T) = x := by
    funext T
    simp [Finset.sum_apply,inject_at]
  rw [← Finset.sum_apply,← map_sum,he]

theorem hi_sum (S : Finset I) (f : Slab p I) :
    traceTerm X z (roof S) f =
      vOp A (X.tau z (inject S f)) S +
        (G.side (X.xi z (inject S f)) S + X.xi z (G.side (inject S f)) S) := by
  rw [traceTerm,split_sum]
  simp only [swing_floor,add_zero,key_ground,swing_cross,swing_roof,key_roof,
    show ∀ R : Finset I, roof S = roof R ↔ S = R from fun R => insertNone.injective.eq_iff]
  rw [Finset.sum_add_distrib,page_split,page_split]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rfl

def pageTerm (S : Rows I) (f : Slab p I) :=
  if S = univ then X.beta z (inject univ f) univ else 0

theorem diag (S : Rows I) (h : Good f 1 z z) :
    Good (f - (traceTerm X z S f + pageTerm X z S f))
      (Size.fuel p z^8*(X.W.t^z)⁻¹) (Size.rim p z) (Size.spanY I J p z) := by
  rcases row_cases S with hs|hs
  · rw [hs,low_sum _ _ _ h,pageTerm,ite_eq_right (floor_ne_top _),add_zero,sub_self]
    have ht := X.W.lower
    exact Good.zero (by have := zero_lt_one.trans ht;positivity)
  let R := eraseNone S
  have he : pageTerm X z (roof R) f = X.beta z (inject R f) R := by
    by_cases hR : R = univ
    · rw [pageTerm,ite_eq_left ((roof_top _).mpr hR),hR]
    rw [pageTerm,ite_eq_right (mt (roof_top _).mp hR),X.beta_low _ _ hR]
  have hh := X.upper_error z (inject_good h R) R
  rw [hs,hi_sum,he]
  simp only [Pi.sub_apply] at hh
  rw [inject_at,ite_eq_left rfl] at hh
  convert hh using 1
  abel

theorem side_level (G : A.Geometry) (R S : Finset I) (h : R.card ≠ S.card + 1) (f : Slab p I) :
    G.side (inject S f) R = 0 := by
  rw [G.side_at]
  refine sum_eq_zero fun i _ => ?_
  split
  next hi =>
    have he : R.erase i ≠ S := by
      intro he
      exact h (by rw [← he,← card_insert_of_notMem (notMem_erase i R),insert_erase hi])
    rw [inject_at,ite_eq_right he,map_zero,smul_zero]
  next => rfl

theorem side_limit (G : A.Geometry) (S : Finset I)
    (h : Fintype.card I = S.card+1) (f : Slab p I) :
    inject univ (G.side (inject S f) univ) = G.side (inject S f) := by
  funext T
  rw [inject_at]
  split
  next he => rw [he]
  next he => exact (side_level G T S (fun ht => he (eq_univ_of_card T (ht.trans h.symm))) f).symm

def door : Slab p I →ₗ[ℂ_[p]] Sheet p J := (X.takeP z).comp (inject univ)

theorem key_door (S : Rows I) (h : Good f 1 z z) :
    ‖door X z (key A.whole G.phase univ S f)‖ ≤ Size.fuel p z^7*(X.W.t^z)⁻¹ := by
  have h0 : 0 ≤ Size.fuel p z^7*(X.W.t^z)⁻¹ :=
    by have := zero_lt_one.trans X.W.lower;have := zero_lt_one.trans_le (Size.fuel_one p z);positivity
  rcases row_cases S with hs|hs
  · rw [hs,key_ground,door,LinearMap.comp_apply]
    split
    next =>
      rw [← inject_commute]
      have he := X.take_v z (fun T => (inject_good h univ T).trunc)
      rw [vOp] at he
      rw [he,norm_zero];exact h0
    next => rw [map_zero,map_zero,norm_zero]; exact h0
  rw [hs,← (roof_top (univ:Finset I)).mpr rfl,key_roof,door,LinearMap.comp_apply]
  by_cases he : Fintype.card I = (eraseNone S).card+1
  · rw [side_limit G _ he]
    exact X.take_small z (inject_good h _)
  rw [side_level _ _ _ (by rw [card_univ];exact he),map_zero,map_zero,norm_zero]
  exact h0

end Book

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

open EvalSum EvalSum.Reduction Family
namespace Book
variable [Fintype J]

abbrev Target (p k : ℕ) [Fact p.Prime] := WeightedC0 p (Fin k) (bands k)

variable (A : Finset (Finset J))

def rankTo : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)

def readTop : Sheet p J →ₗ[ℂ_[p]] Target p A.card where
  toFun y := ⟨fun i => y ((rankTo A).symm i).val,by rw [cofinite_eq_bot];exact tendsto_bot⟩
  map_add' x y := rfl
  map_smul' c x := rfl

def writeTop : Target p A.card →ₗ[ℂ_[p]] Sheet p J where
  toFun x s := if h : s ∈ A then x (rankTo A ⟨s,h⟩) else 0
  map_add' x y := by
    funext s
    by_cases h : s ∈ A
    · simp only [h,dite_eq_left,Pi.add_apply];rfl
    · simp [h]
  map_smul' c x := by
    funext s
    by_cases h : s ∈ A
    · simp only [h,dite_eq_left,Pi.smul_apply,RingHom.id_apply];rfl
    · simp [h]

omit [Fintype J] in
theorem writeTop_at (x : Target p A.card) (s : Finset J) :
    writeTop A x s = if h : s ∈ A then x (rankTo A ⟨s,h⟩) else 0 := rfl

omit [Fintype J] in
theorem write_read {y : Sheet p J} (h : lies A y) :
    writeTop A (readTop A y) = y := by
  funext s
  rw [writeTop_at]
  split
  next hs =>
    change y ((rankTo A).symm (rankTo A ⟨s,hs⟩)).val = y s
    rw [Equiv.symm_apply_apply]
  next hs => exact (h s hs).symm

theorem read_bound (y : Sheet p J) : ‖readTop A y‖ ≤ ‖y‖ := by
  refine (WeightedC0.norm_le_iff (norm_nonneg _)).mpr fun i => ?_
  change ‖y ((rankTo A).symm i).val‖ * 1 ≤ _
  rw [mul_one]
  exact norm_le_pi_norm ..

theorem write_bound (x : Target p A.card) : ‖writeTop A x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s => ?_
  rw [writeTop_at]
  split
  next hs =>
    have he := WeightedC0.term_le_norm x (rankTo A ⟨s,hs⟩)
    change ‖_‖ * 1 ≤ _ at he
    rw [mul_one] at he
    exact he
  next => rw [norm_zero];exact norm_nonneg _

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Atlas Atlas.Geometry Atlas.Geometry.Tower
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} {G : A.Geometry}
variable (X : G.Tower) (z : ℕ)

open Family Reduction Narrow Wide
open Size (fuel rim spanY rate reach fuel_one)

def seats (G : A.Geometry) := topSlots G.nodes (Fintype.card I)
abbrev quota (G : A.Geometry) := (seats G).card

theorem quota_le (G : A.Geometry) : quota G ≤ (Fintype.card J).choose (Fintype.card I) :=
  top_count ..

def budget (p : ℕ) (I J : Type) [Fintype I] [Fintype J] (l : Radius) (z : ℕ) :=
  fuel p z ^ 8 * l.r ^ (p * (rate p I J * (z+1)))

omit [LinearOrder I] [LinearOrder J] [Fact p.Prime] in
theorem budget_ge (l : Radius) : fuel p z ^ 8 ≤ budget p I J l z :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ l.hi.le)

omit [LinearOrder I] [LinearOrder J] in
theorem budget_one (l : Radius) : 1 ≤ budget p I J l z :=
  (one_le_pow₀ (fuel_one p z)).trans (budget_ge z l)

omit [LinearOrder I] [LinearOrder J] in
theorem budget_fuel (l : Radius) : fuel p z ≤ budget p I J l z :=
  (le_self_pow₀ (fuel_one p z) (by decide : (8:ℕ) ≠ 0)).trans (budget_ge z l)

def spread (G : A.Geometry) :
    Target p (quota G) →ₗ[ℂ_[p]] Slab p I :=
  (LinearMap.proj univ).comp ((giveB G z).comp (writeTop (seats G)))

theorem spread_good (G : A.Geometry) (ho : Odd p) (W : G.Window) (y : Target p (quota G)) :
    Good (spread z G y) (fuel p z*‖y‖) (rim p z) (spanY I J p z) :=
  (give_size z G ho W (write_bound _ y) univ).mono le_rfl (Nat.le_succ _)
    (by unfold Size.spanY Size.rangeY;omega)

include X in
theorem spread_bound (l : Radius) (y : Target p (quota G)) :
    ‖pack p I l (spread z G y)‖ ≤ budget p I J l z * ‖y‖ := by
  have hh := pack_bound l (spread_good z G X.odd X.W y) (reach p z I J)
  have hf := le_self_pow₀ (fuel_one p z) (by decide : (8:ℕ) ≠ 0)
  have hr := l.pos
  rw [budget,mul_right_comm (fuel p z ^ 8)]
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    (by positivity))

def beam (l : Radius) : Maps p (bands (quota G)) (rad p l (I:=Option I)) :=
  ((pack p I l).comp (spread z G)).mkContinuous _ (spread_bound X z l)

theorem beam_at (l : Radius) (y : Target p (quota G)) :
    beam X z l y = pack p I l (spread z G y) := rfl

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Atlas Atlas.Geometry Atlas.Geometry.Tower
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} {G : A.Geometry}
variable (X : G.Tower) (z : ℕ)

open Family Reduction Narrow Wide
open Size (fuel rim spanY rate reach fuel_one)

def selectP := (readTop (seats G)).comp (door X z)
def testP (r : Radius) : Maps p (rad p r (I:=Option I)) (bands (quota G)) :=
  cut r z (selectP X z)

def hStep (r l : Radius) (R S : Rows I) :=
  cut r z ((pack p I l).comp (swing X z R S))

def stage (r l : Radius) : Stage p (Option I) r l (quota G) :=
  ⟨hStep X z r l,testP X z r,beam X z l⟩

theorem select_bound (h : Good f 1 z z) : ‖selectP X z f‖ ≤ fuel p z :=
  (read_bound _ _).trans (X.take_size z ((Nat.le_succ _).trans
    ((Size.size_ge p z).trans (Nat.le_succ _))) (inject_good h _))

theorem testP_norm (r : Radius) : ‖testP X z r‖ ≤ fuel p z :=
  cut_bound _ (zero_le_one.trans (fuel_one p z)) fun _ => select_bound X z

theorem hStep_norm (r l : Radius) (R S : Rows I) : ‖hStep X z r l R S‖ ≤ budget p I J l z := by
  refine cut_bound _ (zero_le_one.trans (budget_one z l)) fun f hf => ?_
  exact (pack_bound l (swing_good X z R S hf) (reach p z I J)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (fuel_one p z) (by decide : 6 ≤ 8))
      (pow_nonneg l.pos.le _))

theorem beam_norm (l : Radius) : ‖beam X z l‖ ≤ budget p I J l z :=
  LinearMap.mkContinuous_norm_le _ (zero_le_one.trans (budget_one z l)) _

theorem beam_inc (h : l.r ≤ r.r) :
    beam X z l = (includeMap p (Option I) h).comp (beam X z r) := by
  ext1 y
  rw [ContinuousLinearMap.comp_apply,beam_at,beam_at,include_pack h
    (spread_good z G X.odd X.W y)]

theorem beam_select (l : Radius) (f : Slab p I) :
    beam X z l (selectP X z f) = pack p I l (X.beta z (inject univ f) univ) := by
  rw [beam_at,spread,selectP,door,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,write_read (seats G) (X.take_support z _)]
  rfl

theorem select_key (S : Rows I) (h : Good f 1 z z) :
    ‖selectP X z (key A.whole G.phase univ S f)‖ ≤ fuel p z^7*(X.W.t^z)⁻¹ :=
  (read_bound _ _).trans (key_door X z S h)

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Atlas Atlas.Geometry Atlas.Geometry.Tower
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} {G : A.Geometry}
variable (X : G.Tower) (z : ℕ)

open Family Reduction Narrow Wide
open Size (fuel rim spanY rate reach fuel_one)

variable [Fintype U] {a : U → ℂ_[p]} {w : U → I →₀ ℕ}
variable (ha : poly a w = A.whole)
variable {u : Word I}

include ha in
theorem cut_wire {Y : Type} {v : Y → PosReal} (r : Radius) (R S : Rows I)
    (F : Slab p I →ₗ[ℂ_[p]] WeightedC0 p Y v) (ho : Odd p) (hu : total u + Fintype.card J + 1 ≤ z) :
    cut r z F (wire r G.phase a w R S (basic p r u)) =
      F (key A.whole G.phase R S (leaf p u)) := by
  rw [wire_leaf,ha]
  exact cut_pack r F (key_good A.whole G.phase ho A.whole_good G.norm_phase _ _
    (leaf_good p u)) (by rw [length] at hu;omega)

theorem swing_low (r l : Radius) (R S : Rows I) (hu : total u ≤ z) :
    hStep X z r l R S (basic p r u) = pack p I l (swing X z R S (leaf p u)) := by
  rw [hStep,cut_at,ite_eq_left hu,LinearMap.comp_apply]

include ha in
theorem left_low (r l : Radius) (R S : Rows I) (hu : total u ≤ z) :
    wire l G.phase a w S R (hStep X z r l R S (basic p r u)) =
      pack p I l (key A.whole G.phase S R (swing X z R S (leaf p u))) := by
  rw [swing_low X z _ _ _ _ hu,wire_pack _ _ _ _ _ _ (swing_good X z R S (leaf_low hu)),ha]

include ha in
theorem right_low (r l : Radius) (R S : Rows I) (hu : total u + Fintype.card J + 1 ≤ z) :
    hStep X z r l S R (wire r G.phase a w R S (basic p r u)) =
      pack p I l (swing X z S R (key A.whole G.phase R S (leaf p u))) := by
  rw [hStep,cut_wire z ha _ _ _ _ X.odd hu,LinearMap.comp_apply]

include ha in
theorem end_low (r : Radius) (S : Rows I) (hu : total u + Fintype.card J + 1 ≤ z) :
    ‖testP X z r (wire r G.phase a w univ S (basic p r u))‖ ≤
      fuel p z^7*(X.W.t^z)⁻¹ := by
  rw [testP,cut_wire z ha _ _ _ _ X.odd hu]
  exact select_key X z _ (leaf_low (by omega))

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Atlas Atlas.Geometry Atlas.Geometry.Tower
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} {G : A.Geometry}
variable (X : G.Tower) (z : ℕ)

open Family Reduction Narrow Wide
open Size (fuel rim spanY rate reach fuel_one)

variable [Fintype U] {a : U → ℂ_[p]} {w : U → I →₀ ℕ}
variable (ha : poly a w = A.whole)
variable {u : Word I}

def delta (G : A.Geometry) (a : U → ℂ_[p]) (w : U → I →₀ ℕ) (r : Radius) :=
  wire r G.phase a w

def eps (a : U → ℂ_[p]) (w : U → I →₀ ℕ) (h : l.r ≤ r.r) (S : Rows I) :=
  (stage X z r l).error (includeMap p (Option I) h) (delta G a w l) (delta G a w r) univ S

def ledge (a : U → ℂ_[p]) (w : U → I →₀ ℕ) (r : Radius) (S : Rows I) :=
  (testP X z r).comp (delta G a w r univ S)

theorem eps_at (h : l.r ≤ r.r) (S : Rows I) (x : TSeries p (Option I) r) :
    eps X z a w h S x =
      includeMap p (Option I) h x -
        ((∑ R, (wire l G.phase a w S R (hStep X z r l R S x) +
          hStep X z r l S R (wire r G.phase a w R S x))) +
          if S = univ then beam X z l (testP X z r x) else 0) := by
  simp only [eps,Tail.Patch.error,stage,delta,sub_apply,add_apply,
    sum_apply,ContinuousLinearMap.comp_apply]
  split <;> rfl

theorem top_low (r l : Radius) (S : Rows I) (hu : total u ≤ z) :
    (if S = univ then beam X z l (testP X z r (basic p r u)) else 0) =
      pack p I l (pageTerm X z S (leaf p u)) := by
  rw [pageTerm,testP,cut_at,ite_eq_left hu,beam_select]
  split
  next => rfl
  next => rw [map_zero]

include ha in
theorem eps_low (h : l.r ≤ r.r) (S : Rows I) (hu : total u + Fintype.card J + 1 ≤ z) :
    ‖eps X z a w h S (basic p r u)‖ ≤ budget p I J l z * (X.W.t^z)⁻¹ := by
  have hz : total u ≤ z := by omega
  have he :
      eps X z a w h S (basic p r u) =
        pack p I l (leaf p u - (traceTerm X z S (leaf p u) + pageTerm X z S (leaf p u))) := by
    rw [eps_at,inc_basic,top_low X z r l S hz,map_sub,map_add,pack_leaf,traceTerm,map_sum]
    simp only [left_low X z ha r l _ S hz,right_low X z ha r l _ S hu,map_add]
  rw [he,budget,mul_right_comm]
  exact pack_bound l (diag X z S (leaf_low hz)) (reach p z I J)

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Atlas Atlas.Geometry Atlas.Geometry.Tower
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} {G : A.Geometry}
variable (X : G.Tower) (z : ℕ)

open Family Reduction Narrow Wide
open Size (fuel rim spanY rate reach fuel_one)

variable [Fintype U] {a : U → ℂ_[p]} {w : U → I →₀ ℕ}
variable (ha : poly a w = A.whole)
variable {u : Word I}

include ha in
theorem wire_inc (h : l.r ≤ r.r) (ho : Odd p) (R S : Rows I) (u : Word I) :
    includeMap p (Option I) h (wire r G.phase a w R S (basic p r u)) =
      wire l G.phase a w R S (basic p l u) := by
  rw [wire_leaf,wire_leaf,ha,include_pack h
    (key_good A.whole G.phase ho A.whole_good G.norm_phase R S (leaf_good p u))]

include ha in
theorem eps_inc (h : l.r ≤ r.r) (S : Rows I) (u : Word I) :
    eps X z a w h S (basic p r u) =
      eps X z a w (r:=l) (l:=l) le_rfl S (basic p l u) := by
  rw [eps_at,eps_at,inc_basic,inc_basic]
  have he (R : Rows I) : hStep X z r l S R (wire r G.phase a w R S (basic p r u)) =
      hStep X z l l S R (wire l G.phase a w R S (basic p l u)) := by
    rw [hStep,hStep,cut_inc (z:=z) h,ContinuousLinearMap.comp_apply,wire_inc ha h X.odd]
  simp only [he]
  simp only [hStep,testP,cut_at]

include ha in
theorem ledge_inc (h : l.r ≤ r.r) (S : Rows I) (u : Word I) :
    ledge X z a w r S (basic p r u) = ledge X z a w l S (basic p l u) := by
  simp only [ledge,ContinuousLinearMap.comp_apply,testP,delta]
  rw [cut_inc (z:=z) h,ContinuousLinearMap.comp_apply,wire_inc ha h X.odd]

omit [Fintype J] in
theorem wire_uniform (G : A.Geometry) (a : U → ℂ_[p]) (w : U → I →₀ ℕ) (l : Radius) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ R S, ‖wire l G.phase a w R S‖ ≤ c := by
  let c := ∑ R, ∑ S, ‖wire l G.phase a w R S‖
  have hh : 0 ≤ c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1+c,le_add_of_nonneg_right hh,fun R S => le_trans ?_
    (le_add_of_nonneg_left zero_le_one)⟩
  exact le_trans (single_le_sum (f:=fun j => ‖wire l G.phase a w R j‖)
    (fun _ _ => norm_nonneg _) (mem_univ S)) (single_le_sum
      (f:=fun i => ∑ j, ‖wire l G.phase a w i j‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ R))

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Atlas Atlas.Geometry Atlas.Geometry.Tower
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} {G : A.Geometry}
variable (X : G.Tower) (z : ℕ)

open Family Reduction Narrow Wide
open Size (fuel rim spanY rate reach fuel_one)

variable [Fintype U] {a : U → ℂ_[p]} {w : U → I →₀ ℕ}
variable (ha : poly a w = A.whole)
variable {u : Word I}

theorem twice {Y Y' Y'' : Type} {v : Y → PosReal} {v' : Y' → PosReal}
    {v'' : Y'' → PosReal} {F : Maps p v v'} {H : Maps p v' v''}
    (hF : ‖F‖ ≤ c) (hH : ‖H‖ ≤ c) (x : WeightedC0 p Y v) :
    ‖H (F x)‖ ≤ c^2 * ‖x‖ := by
  rw [sq,mul_assoc]
  exact (H.le_of_opNorm_le hH _).trans (mul_le_mul_of_nonneg_left
    (F.le_of_opNorm_le hF x) ((norm_nonneg _).trans hH))

variable (hc : 1 ≤ c) (hw : ∀ R S, ‖wire l G.phase a w R S‖ ≤ c)

include hc hw in
theorem rough (S : Rows I) (u : Word I) :
    ‖eps X z a w (r:=l) (l:=l) le_rfl S (basic p l u)‖ ≤
        (c * budget p I J l z)^2 * (rad p l u).1 ∧
    ‖ledge X z a w l S (basic p l u)‖ ≤
        (c * budget p I J l z)^2 * (rad p l u).1 := by
  have hb := budget_one (p:=p) (I:=I) (J:=J) z l
  have hb' := le_mul_of_one_le_left (zero_le_one.trans hb) hc
  have hd R T := (hw R T).trans (le_mul_of_one_le_right (zero_le_one.trans hc) hb)
  have hh R T := (hStep_norm X z l l R T).trans hb'
  have hp := (testP_norm X z l).trans ((budget_fuel z l).trans hb')
  rw [← norm_basic]
  constructor
  · rw [eps_at,inc_basic,sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hb.trans hb'))) ?_)
    rw [norm_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · refine sum_bound _ _ (by positivity) fun R _ => ?_
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le (twice (hh ..) (hd ..) _) (twice (hd ..) (hh ..) _))
    split
    next => exact twice hp ((beam_norm X z l).trans hb') _
    next => rw [norm_zero];positivity
  exact twice (hd ..) hp _

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Atlas Atlas.Geometry Atlas.Geometry.Tower
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} {G : A.Geometry}
variable (X : G.Tower) (z : ℕ)

open Family Reduction Narrow Wide
open Size (fuel rim spanY rate reach fuel_one)

variable [Fintype U] {a : U → ℂ_[p]} {w : U → I →₀ ℕ}
variable (ha : poly a w = A.whole)
variable {u : Word I}

variable {s : ℝ} (hs : 1 < s) (hr : s * l.r ≤ r.r) (ht : s ≤ X.W.t)
variable (hc : 1 ≤ c) (hw : ∀ R S, ‖wire l G.phase a w R S‖ ≤ c)

omit [LinearOrder I] in
include hs hr in
theorem gain (d : ℕ) (hu : z ≤ total u + d) :
    (rad p l u).1 ≤ s^d * (s^z)⁻¹ * (rad p r u).1 := by
  have hs' := zero_lt_one.trans hs
  have hl := l.pos
  change l.r^(p*total u) ≤ s^d * (s^z)⁻¹ * r.r^(p*total u)
  rw [mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ l.r^(p*total u) * s^(p*total u+d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ hs.le (hu.trans
        (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos) _))
    _ = s^d * (s*l.r)^(p*total u) := by rw [pow_add,mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)

def expense (p : ℕ) (I J : Type) [Fintype I] [Fintype J] (l : Radius) (c s : ℝ) (z : ℕ) :=
  (c * budget p I J l z)^2 * (s^Fintype.card J * (s^z)⁻¹)

include hs ht hc in
theorem small_bill (u : Word I) :
    budget p I J l z * (X.W.t^z)⁻¹ ≤ expense p I J l c s z * (rad p r u).1 := by
  have hs' := zero_lt_one.trans hs
  have hb := budget_one (p:=p) (I:=I) (J:=J) z l
  have hh := hb.trans (le_mul_of_one_le_left (zero_le_one.trans hb) hc)
  refine le_trans ?_ (le_mul_of_one_le_right (by unfold expense;positivity) (one_rad ..))
  exact mul_le_mul
    ((le_mul_of_one_le_left (zero_le_one.trans hb) hc).trans (le_self_pow₀ hh (by decide)))
    ((inv_anti₀ (pow_pos hs' _) (pow_le_pow_left₀ hs'.le ht _)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hs.le)))
    (inv_nonneg.mpr (pow_nonneg (hs'.le.trans ht) _)) (sq_nonneg _)

include ha hs hr ht hc hw in
theorem bill (S : Rows I) :
    ‖eps X z a w (l:=l) (r:=r) (le_trans (le_mul_of_one_le_left l.pos.le hs.le) hr) S‖ ≤ expense p I J l c s z ∧
    ‖ledge X z a w r S‖ ≤ expense p I J l c s z := by
  have h : l.r ≤ r.r := (le_mul_of_one_le_left l.pos.le hs.le).trans hr
  have hs' := zero_lt_one.trans hs
  have hz : 0 ≤ expense p I J l c s z := by unfold expense;positivity
  suffices ∀ u : Word I, ‖eps X z a w h S (basic p r u)‖ ≤
      expense p I J l c s z * (rad p r u).1 ∧
      ‖ledge X z a w r S (basic p r u)‖ ≤ expense p I J l c s z * (rad p r u).1 from
    ⟨by_columns hz (fun i => (this i).1),by_columns hz (fun i => (this i).2)⟩
  intro v
  by_cases hv : total v + Fintype.card J + 1 ≤ z
  · have he := small_bill X z (l:=l) (r:=r) hs ht hc v
    exact ⟨(eps_low X z ha h S hv).trans he,(end_low X z ha r S hv).trans
      ((mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (fuel_one p z) (by decide : 7 ≤ 8)).trans
        (budget_ge z l)) (inv_nonneg.mpr (pow_nonneg (hs'.le.trans ht) _))).trans he)⟩
  rw [eps_inc X z ha h,ledge_inc X z ha h]
  have he := rough X z hc hw S v
  have hh := mul_le_mul_of_nonneg_left
    (gain (p:=p) (u:=v) z hs hr (Fintype.card J) (by omega))
    (sq_nonneg (c*budget p I J l z))
  rw [← mul_assoc] at hh
  exact ⟨he.1.trans hh,he.2.trans hh⟩

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

open EvalSum.Tail Topology
open Size (fuel rate fuel_bound fuel_one)

theorem mild_fuel (p k : ℕ) [Fact p.Prime] : mild (fun z => fuel p z^k) := by
  have hi : mild (fun z => (z:ℝ)^k) := ⟨k,Eventually.of_forall fun _ => le_rfl⟩
  obtain ⟨a,ha⟩ := hi.scale ((4*(p:ℝ)^5)^k) (by positivity)
  refine ⟨a,?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with z hz hz'
  refine le_trans ?_ hz
  rw [← mul_pow]
  apply pow_le_pow_left₀ (zero_le_one.trans (fuel_one p z))
  have h : 1 ≤ (z:ℝ) := by exact_mod_cast hz'
  exact (fuel_bound p z).trans (by nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (p:ℝ)^5)])

theorem quick_fuel (p k : ℕ) [Fact p.Prime] (ha : 0 ≤ b) (hb : b < 1) :
    quick (fun z => fuel p z^k*b^z) := by
  obtain ⟨d,hd⟩ := mild_fuel p k
  intro j
  filter_upwards [hd,(tendsto_pow_const_mul_const_pow_of_lt_one (d+j) ha hb).eventually_le_const
    zero_lt_one] with z hz hz'
  rw [pow_add,mul_right_comm] at hz'
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (by positivity))
    (by positivity)).trans hz'

variable [Fintype J] {s : ℝ}

theorem fast (hs : 1 < s) (hl : (l.r^(p*rate p I J))^4 < s) (c : ℝ) :
    quick fun z => expense p I J l c s z * budget p I J l z ^ 2 := by
  let v := l.r^(p*rate p I J)
  have hs' := zero_lt_one.trans hs
  have h : quick (fun z => fuel p z^32*(v^4*s⁻¹)^z) :=
    quick_fuel p 32 (by positivity) (by rw [← div_eq_mul_inv];exact (div_lt_one hs').mpr hl)
  apply (h.scale (c^2*s^(Fintype.card J)*v^4) (by positivity)).dom
  intro z
  unfold expense budget
  rw [← mul_assoc p, pow_mul]
  change (c * (fuel p z ^ 8 * v ^ (z+1))) ^ 2 *
    (s ^ Fintype.card J * (s ^ z)⁻¹) * (fuel p z ^ 8 * v ^ (z+1)) ^ 2 ≤ _
  rw [pow_succ v z,mul_pow (v^4),inv_pow,← pow_mul v 4 z,Nat.mul_comm 4 z,pow_mul v z 4]
  exact le_of_eq (by ring)

theorem pick_radius (r : Radius) (m : ℕ) {t : ℝ} (ht : 1 < t) :
    ∃ (l : Radius) (s : ℝ), 1 < s ∧ s ≤ t ∧ s*l.r ≤ r.r ∧ (l.r^m)^4 < s := by
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min ht r.hi)
  have h1 : Continuous (fun l => s * (l:ℝ)) := by fun_prop
  have h2 : Continuous (fun l : ℝ => (l^m)^4) := by fun_prop
  have h3 : ∀ᶠ l in 𝓝[>] (1:ℝ), s*l < r.r :=
    h1.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hs'.trans_le (min_le_right _ _)))
  have h4 : ∀ᶠ l in 𝓝[>] (1:ℝ), (l^m)^4 < s :=
    h2.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hs))
  have h5 : ∀ᶠ l in 𝓝[>] (1:ℝ), 1 < l := self_mem_nhdsWithin
  obtain ⟨l,hl,hr,hl'⟩ := (h5.and (h3.and h4)).exists
  exact ⟨⟨l,hl⟩,s,hs,hs'.le.trans (min_le_left _ _),hr.le,hl'⟩

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Atlas Atlas.Geometry Atlas.Geometry.Tower
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} {G : A.Geometry}
variable (X : G.Tower) (z : ℕ)

open Family Reduction Narrow Wide
open Size (fuel rim spanY rate reach fuel_one)

theorem fine_radius (r : Radius) (m : ℕ) :
    ∃ u : Radius, u.r ≤ r.r ∧ u.r^m ≤ 2 := by
  obtain ⟨l,s,hs,hs',hl,hh⟩ := pick_radius r m (t:=2) (by norm_num)
  exact ⟨l,(le_mul_of_one_le_left l.pos.le hs.le).trans hl,
    (le_self_pow₀ (one_le_pow₀ l.hi.le) (by decide : (4:ℕ) ≠ 0)).trans (hh.le.trans hs')⟩

theorem taper_stage (h : l.r ≤ r.r) :
    Taper h (fun j => stage X j r l) := by
  choose u g hu using fun j => fine_radius r (p*(rate p I J*(j+1)))
  apply taper h (fun j => beam X j r) u g (fun j => testP X j (u j))
    (fun j => beam_inc X j h) (fun j => cut_inc (g j) _)
  refine ((mild_fuel p 9).scale 2 (by norm_num)).dom fun j => ?_
  rw [← beam_inc X j (g j)]
  have hf := zero_le_one.trans (fuel_one p j)
  refine (mul_le_mul (testP_norm X j (u j)) (beam_norm X j (u j))
    (norm_nonneg _) hf).trans ?_
  rw [budget]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu j) (by positivity))
    hf).trans (le_of_eq (by ring))

end Book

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

open EvalSum Slab

namespace Book
variable [Fintype I] {f g : Slab p I} {b c : ℝ} {m n d z : ℕ}
variable {r l : Radius}

variable [LinearOrder I]

open Atlas Atlas.Geometry Atlas.Geometry.Tower
variable [Fintype J] [LinearOrder J] {A : Atlas p I J} {G : A.Geometry}
variable (X : G.Tower) (z : ℕ)

open Family Reduction Narrow Wide
open Size (fuel rim spanY rate reach fuel_one)

variable [Fintype U] {a : U → ℂ_[p]} {w : U → I →₀ ℕ}
variable (ha : poly a w = A.whole)
variable {u : Word I}

variable {s : ℝ} (hs : 1 < s) (hr : s * l.r ≤ r.r) (ht : s ≤ X.W.t)
variable (hc : 1 ≤ c) (hw : ∀ R S, ‖wire l G.phase a w R S‖ ≤ c)

include ha hs hr ht in
theorem precise_stage (hl : (l.r^(p*rate p I J))^4 < s) (h : l.r ≤ r.r) :
    Tail.Precise (includeMap p (Option I) h) (delta G a w l) (delta G a w r) univ
      (fun j => stage X j r l) := by
  obtain ⟨C,hC,hD⟩ := wire_uniform G a w l
  have he := fast hs hl C
  have h1 (j) := budget_one (p:=p) (I:=I) (J:=J) j l
  have h0 (j) := zero_le_one.trans (h1 j)
  have hp (j) : ‖testP X j r‖ ≤ budget p I J l j :=
    (testP_norm X j r).trans (budget_fuel j l)
  have hb j i := bill X j ha hs hr ht hC hD i
  constructor
  · intro S
    exact he.dom fun j => ((hb j S).1).trans
      (le_mul_of_one_le_right ((norm_nonneg _).trans (hb j S).1) (one_le_pow₀ (h1 j)))
  · refine he.dom fun j => ?_
    rw [mul_comm ‖(stage X j r l).P‖,sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul (hb j univ).1 (hp j) (norm_nonneg _)
      ((norm_nonneg _).trans (hb j univ).1)) (beam_norm X j l) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans (hb j univ).1) (h0 j))
  · intro S
    refine he.dom fun j => ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul (hb j S).2 (hStep_norm X j r l S univ) (norm_nonneg _)
      ((norm_nonneg _).trans (hb j S).2)) (beam_norm X j l) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans (hb j S).2) (h0 j))

include X ha in
theorem reduction (r : Radius) :
    ∃ (l : Radius) (h : l.r ≤ r.r), HasReduction h (charges G.phase a) (powers w)
      {none} (quota G) := by
  obtain ⟨l,s,hs,ht,hr,hl⟩ := pick_radius r (p*rate p I J) X.W.lower
  have h := (le_mul_of_one_le_left l.pos.le hs.le).trans hr
  refine ⟨l,h,signs p,fun j => stage X j r l,taper_stage X h,?_⟩
  convert precise_stage X ha hs hr ht hl h using 1 <;> rfl

end Book

end Forms

end TgfqtLongProof.Polar
end
