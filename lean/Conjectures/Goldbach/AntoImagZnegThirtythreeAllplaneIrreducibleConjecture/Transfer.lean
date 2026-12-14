import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Oscillation
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Primes
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayPrimeTheorem
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayGeneratorUniform

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Shift.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

variable {I : Idl} {a : R}

theorem unit_red : IsUnit (red I a) ↔ IsCoprime (prin a) I :=
  MaynardFiniteRay.unit_residue (iso a)

namespace Residues
variable {s t : Finset Idl} {p : Idl} {x y z c : R}

theorem product_unit (hs : Primes s) (hx : Good s x) : IsUnit (red (md s) x) := by
  rw [unit_red]
  apply IsCoprime.prod_right
  intro p hp
  have hm := max_prime (hs p hp)
  let := Ideal.Quotient.field p
  rw [← unit_red,isUnit_iff_ne_zero]
  exact hx p hp

theorem exists_match (hs : Primes s) (hy : Good s y) (z : R) :
    ∃ b : R, ∀ p ∈ s, red p y * red p b = red p z := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (product_unit hs hy)
  obtain ⟨b,hb⟩ := red_surj (md s) (u * red (md s) z)
  refine ⟨b,fun p hp => ?_⟩
  have h : red (md s) (y*b) = red (md s) z := by rw [map_mul,hb,← mul_assoc,hu,one_mul]
  rw [← map_mul]
  exact red_lower (Ideal.dvd_iff_le.mp (dvd_prod_of_mem id hp)) h

def matchAt (s : Finset Idl) (z y : R) :=
  if h : Primes s ∧ Good s y then (exists_match h.1 h.2 z).choose else 0

theorem match_eq (hs : Primes s) (hy : Good s y) (z : R) (hp : p ∈ s) :
    red p y * red p (matchAt s z y) = red p z := by
  rw [matchAt,dite_eq_left ⟨hs,hy⟩]
  exact (exists_match hs hy z).choose_spec p hp

theorem match_good (hs : Primes s) (hy : Good s y) (hz : Good s z) :
    Good s (matchAt s z y) := by
  intro p hp e
  apply hz p hp
  rw [← match_eq hs hy _ hp,e,mul_zero]

theorem match_equal (hs : Primes s) (hy : Good s y) (hx : Good s x) (hz : Good s z)
    (hp : p ∈ s) :
    red p y = red p x ↔ red p (matchAt s z y) = red p (matchAt s z x) := by
  have hm := max_prime (hs p hp)
  have h := (match_eq hs hy z hp).trans (match_eq hs hx z hp).symm
  constructor
  · intro he
    rw [he] at h
    exact mul_left_cancel₀ (hx p hp) h
  · intro he
    rw [he] at h
    exact mul_right_cancel₀ (match_good hs hx hz p hp) h

def test (s : Finset Idl) (z a : R) : ℝ :=
  ∏ p ∈ s, ((if red p a = red p z then 1 else 0) - freq p)

theorem Good.mul (hs : Primes s) (hx : Good s x) (hy : Good s y) :
    Good s (x*y) := by
  intro p hp
  have hm := max_prime (hs p hp)
  rw [map_mul]
  exact mul_ne_zero (hx _ hp) (hy _ hp)

theorem test_kernel (hs : Primes s) (hx : Good s x) (hy : Good s y) (hc : Good s c)
    (htt : t ⊆ s) (h : x * y = c * a) (z : R) :
    test t z a = kernel t (matchAt s (c*z) y) x := by
  apply prod_congr rfl
  intro p hp
  have hm := max_prime (hs p (htt hp))
  rw [centred_at (hx p (htt hp))]
  have e : red p a = red p z ↔ red p x = red p (matchAt s (c*z) y) := by
    conv_rhs => rw [← mul_right_inj' (hy p (htt hp)),match_eq hs hy _ (htt hp)]
    rw [← mul_right_inj' (hc p (htt hp)),← map_mul,← map_mul,← map_mul, ← h,mul_comm y x]
  simp only [e]

theorem test_unit (_hs : Primes s) (ha : Good s a) (z : R) :
    test s z a = kernel s z a :=
  prod_congr rfl fun p hp => (centred_at (ha p hp) z).symm

end Residues
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Bridge.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open scoped nonZeroDivisors
open Residues

/-- Sum over all generators in one prescribed lattice class. -/
def inClass (H : Idl) (r : R) (I : Idl) (f : R → ℝ) :=
  ∑ a ∈ gens I, if red H a = red H r then f a else 0

def pairs (H : Idl) (r : R) (F : Idl) (P J : Finset Idl) (w : Idl → ℝ) (f : R → ℝ) :=
  ∑ p ∈ P, w p * ∑ j ∈ J, inClass H r (p*(F*j)) f

/-- A fixed integral representative for each class, with complement. -/
structure Bridge (C : Cl) where
  I : Idl
  D : Idl
  c : R
  ni : I ≠ 0
  nd : D ≠ 0
  cls : cl I = C
  relation : I * D = prin c

theorem bridge_exists (C : Cl) : Nonempty (Bridge C) := by
  obtain ⟨I,hi⟩ := ClassGroup.mk0_surjective C
  have hn := nonZeroDivisors.coe_ne_zero I
  obtain ⟨D,hd,h,_,_⟩ := complement hn
  exact ⟨⟨I,D,I.val.absNorm,hn,hd,(cl_eq hn).trans hi,by rw [prin,map_natCast];exact h⟩⟩

def bridge (C : Cl) : Bridge C := Classical.choice (bridge_exists C)

namespace Bridge

variable {C : Cl} (E : Bridge C) {p j H F : Idl} {s t : Finset Idl}
    {z r a b : R}

def left (p : Idl) := chosen (p*E.I)
def right (F j : Idl) := gens (F*j*E.D)
def usable (P : Finset Idl) := P.filter (fun p => hasGen (p*E.I))

theorem ne : E.c ≠ 0 :=
  ne_of_prin (E.relation ▸ mul_ne_zero E.ni E.nd)

theorem left_eq (h : hasGen (p*E.I)) : prin (E.left p) = p*E.I := chosen_eq h

theorem left_inj (P : Finset Idl) : Set.InjOn E.left (E.usable P) := by
  intro p hp q hq he
  apply mul_right_cancel₀ E.ni
  rw [← E.left_eq (mem_filter.mp hp).2,← E.left_eq (mem_filter.mp hq).2,he]

theorem right_inj (hF : F ≠ 0) (J : Finset Idl) :
    Set.InjOn (fun x : Σ _ : Idl, R => x.2) (J.sigma (E.right F)) := by
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj (he : u=v)
  subst v
  obtain ⟨_,hi⟩ := mem_sigma.mp hi
  obtain ⟨_,hj⟩ := mem_sigma.mp hj
  have h : i=j := mul_left_cancel₀ hF (mul_right_cancel₀ E.nd
    ((mem_gens.mp hi).symm.trans (mem_gens.mp hj)))
  subst j
  rfl

theorem needed (hp : p ≠ 0) (hj : F*j ≠ 0) (h : cl (F*j) = C)
    (ha : a ∈ gens (p*(F*j))) : hasGen (p*E.I) := by
  have ht := cl_mul hp hj
  rw [← mem_gens.mp ha,prin,cl_span,h] at ht
  have hh : cl (p*E.I) = 1 := by rw [cl_mul hp E.ni,E.cls,← ht]
  obtain ⟨b,hb⟩ := (cl_principal (mul_ne_zero hp E.ni)).mp hh
  exact ⟨b,hb.symm⟩

theorem space_cond {c : R} (hc : c ≠ 0) (H : Idl) (a r : R) :
    red H a = red H r ↔ red (prin c * H) (c*a) = red (prin c * H) (c*r) := by
  rw [prin_diff,prin_diff,← mul_sub,prin_mul,mul_dvd_mul_iff_left (prin_nz hc)]

theorem swap (hp : p ≠ 0) (hp' : hasGen (p*E.I)) (F j : Idl)
    (hs : Primes s) (hx : Good s (E.left p))
    (hy : ∀ y ∈ E.right F j, Good s y) (hc : Good s E.c) (ht : t ⊆ s)
    (H : Idl) (z r : R) :
    inClass H r (p*(F*j)) (Residues.test t z) =
      ∑ y ∈ E.right F j, if red (prin E.c * H) (E.left p * y) = red (prin E.c * H) (E.c*r)
        then kernel t (matchAt s (E.c*z) y) (E.left p) else 0 := by
  have h : prin E.c * (p*(F*j)) = prin (E.left p) * (F*j*E.D) := by
    rw [E.left_eq hp',← E.relation]; ring
  have hn : E.left p ≠ 0 := ne_of_prin ((E.left_eq hp').trans_ne (mul_ne_zero hp E.ni))
  apply gens_swap h E.ne hn
  intro a ha b hb he
  rw [space_cond E.ne H,he,test_kernel hs hx (hy b hb) hc ht he.symm]

end Bridge
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Factor.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Residues

namespace Bridge
variable {C : Cl} (E : Bridge C) {H F : Idl} {s t : Finset Idl}
    {P J : Finset Idl} {z r : R}

abbrev modH (H : Idl) : Idl := prin E.c * H
def A (P : Finset Idl) (H : Idl) (u : O ⧸ E.modH H) :=
  (E.usable P).filter fun p => red (E.modH H) (E.left p) = u

abbrev Index := Σ _ : Idl, R
def snd (i : Index) : R := i.2

def B (F : Idl) (J : Finset Idl) (H : Idl) (r : R) (u : O ⧸ E.modH H) :=
  (J.sigma (E.right F)).filter fun i =>
    u * red (E.modH H) i.2 = red (E.modH H) (E.c*r)

def dual (s : Finset Idl) (z : R) (i : Index) := matchAt s (E.c*z) i.2

theorem mod_ne (hH : H ≠ 0) : E.modH H ≠ 0 := mul_ne_zero (prin_nz E.ne) hH

theorem tidy (hp : ∀ p ∈ P, p ≠ 0) (hj : ∀ j ∈ J, F*j ≠ 0 ∧ cl (F*j) = C)
    (w : Idl → ℝ) (H : Idl) (r : R) (f : R → ℝ) :
    pairs H r F P J w f =
      ∑ p ∈ E.usable P, w p * ∑ j ∈ J, inClass H r (p*(F*j)) f := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro p hp' he
  have he' : ¬hasGen (p*E.I) := fun h => he (mem_filter.mpr ⟨hp',h⟩)
  rw [sum_eq_zero, mul_zero]
  intro j hj'
  exact sum_eq_zero fun a ha => (he' (E.needed (hp p hp') (hj j hj').1 (hj j hj').2 ha)).elim

theorem sigma_eval (w : Idl → ℝ) (H F : Idl) (r z : R) (t s : Finset Idl)
    (J : Finset Idl) {p : Idl} (u : O ⧸ E.modH H) (hu : red (E.modH H) (E.left p) = u) :
    (w p * ∑ j ∈ J, ∑ y ∈ E.right F j,
      if red (prin E.c * H) (E.left p * y) = red (prin E.c * H) (E.c*r)
      then kernel t (matchAt s (E.c*z) y) (E.left p) else 0) =
    w p * ∑ i ∈ E.B F J H r u, (1:ℝ) * kernel t (E.dual s z i) (E.left p) := by
  rw [B,sum_filter,sum_sigma]
  subst u
  simp only [dual,map_mul,one_mul]

theorem factor (hp : ∀ p ∈ P, p ≠ 0)
    (hj : ∀ j ∈ J, F*j ≠ 0 ∧ cl (F*j) = C)
    (hs : Primes s) (hx : ∀ p ∈ E.usable P, Good s (E.left p))
    (hy : ∀ j ∈ J, ∀ y ∈ E.right F j, Good s y) (hc : Good s E.c)
    (ht : t ⊆ s) (w : Idl → ℝ) (r z : R) [Fintype (O ⧸ E.modH H)] :
    pairs H r F P J w (Residues.test t z) =
     ∑ u : O ⧸ E.modH H,
      corr (E.A P H u) (E.B F J H r u) w (fun _ => 1) E.left (E.dual s z) t := by
  rw [E.tidy hp hj]
  have hu : ∀ p ∈ E.usable P, red (E.modH H) (E.left p) ∈ (univ : Finset (O ⧸ E.modH H)) :=
    fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hu]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro p hpu
  obtain ⟨hpp,he⟩ := mem_filter.mp hpu
  refine Eq.trans ?_ (E.sigma_eval w H F r z t s J u he)
  apply congrArg (w p * ·)
  exact sum_congr rfl fun j h => E.swap (hp p (mem_filter.mp hpp).1)
    (mem_filter.mp hpp).2 F j hs (hx p hpp) (hy j h) hc ht H z r

end Bridge

theorem sum_triangle {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : ι → ℝ)
    (f : ι → κ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * |∑ j ∈ t, f i j|) ≤ ∑ j ∈ t, ∑ i ∈ s, w i * |f i j| := by
  rw [sum_comm (s:=t)]
  apply sum_le_sum
  intro i hi
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hw i hi)

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Supports.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Residues Real

def Avoid (s : Finset Idl) (I : Idl) := ∀ p ∈ s, ¬ p ∣ I

variable {s : Finset Idl} {I J : Idl} {a : R}

theorem Avoid.mul (hs : Primes s) (hi : Avoid s I) (hj : Avoid s J) : Avoid s (I*J) :=
  fun p hp he => ((hs p hp).dvd_or_dvd he).elim (hi p hp) (hj p hp)

theorem Avoid.good (hi : Avoid s (prin a)) : Good s a :=
  fun p hp he => hi p hp ((red_iff_dvd _ _).mp he)

theorem Avoid.of_dvd (hi : Avoid s I) (h : J ∣ I) : Avoid s J :=
  fun p hp hd => hi p hp (hd.trans h)

theorem Avoid.of_small (hi : I ≠ 0) (h : ∀ p ∈ s, ell I < ell p) : Avoid s I :=
  fun p hp hd => (h p hp).not_ge (ell_mono hd hi)

theorem good_avoid (h : Good s a) : Avoid s (prin a) :=
  fun p hp hd => h p hp ((red_iff_dvd _ _).mpr hd)

theorem avoid_of_rough {B L : ℝ} (hi : Rough L I) : Avoid (band B L) I :=
  fun p hp hd => (hi.2 p (mem_band.mp hp).1 hd).not_ge (mem_band.mp hp).2.2

theorem primes_band (B L : ℝ) : Primes (band B L) := fun _ h => (mem_band.mp h).1

structure Grouped (s P : Finset Idl) (m : ℝ) : Prop where
  nz : ∀ p ∈ P, p ≠ 0
  avoid : ∀ p ∈ P, Avoid s p
  size : ∀ p ∈ P, mass p ≤ (exp m)^2

namespace Grouped
variable {P Q : Finset Idl} {m D : ℝ}

theorem sub (h : Grouped s P m) (he : Q ⊆ P) : Grouped s Q m :=
  ⟨fun p hp => h.nz p (he hp),fun p hp => h.avoid p (he hp),fun p hp => h.size p (he hp)⟩

theorem count (h : Grouped s P m) (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t) :
    (P.card:ℝ) ≤ D * (exp m)^2 := by
  refine le_trans ?_ (hb _ (sq_nonneg _))
  exact Nat.cast_le.mpr (card_le_card (fun p hp =>
      (mem_ball (sq_nonneg _)).mpr ⟨h.nz p hp,h.size p hp⟩))

end Grouped

namespace Bridge

variable {C : Cl} (E : Bridge C) {P T : Finset Idl} {H F : Idl}
    {x y L D : ℝ} {p : Idl} {w : Idl → ℝ} {r : R}

theorem left_good (hs : Primes s) (hc : Good s E.c) (hp : Grouped s P x) :
    ∀ p ∈ E.usable P, Good s (E.left p) := by
  intro p h
  have hd : E.I ∣ prin E.c := ⟨_,E.relation.symm⟩
  have hm := Avoid.mul hs (hp.avoid p (mem_filter.mp h).1) ((good_avoid hc).of_dvd hd)
  rw [← E.left_eq (mem_filter.mp h).2] at hm
  exact hm.good

theorem right_good (hs : Primes s) (hc : Good s E.c) (hf : Avoid s F) (hj : Grouped s T y) :
    ∀ j ∈ T, ∀ a ∈ E.right F j, Good s a := by
  intro j h a ha
  have hd : E.D ∣ prin E.c := ⟨_,by rw [← E.relation,mul_comm]⟩
  have hm := Avoid.mul hs (Avoid.mul hs hf (hj.avoid _ h)) ((good_avoid hc).of_dvd hd)
  rw [← mem_gens.mp ha] at hm
  exact hm.good

theorem left_short (u : O ⧸ E.modH H) (hd : 1 ≤ D) (hL : 1000 ≤ L)
    (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t)
    (hi : mass E.I ≤ (2*D)^2)
    (hu : 8*(2*D)^2*(10*L)^2 ≤ width L)
    (hx : 0 ≤ x) (hp : Grouped s P x) (hw : ∀ i ∈ P, 0 ≤ w i ∧ w i ≤ 10*L) :
    Short (E.A P H u) w E.left (exp x) (width L) := by
  have hs : E.A P H u ⊆ E.usable P := filter_subset _ _
  have ht : E.A P H u ⊆ P := hs.trans (filter_subset _ _)
  apply Short.of_pointwise (C:=2*D) (h:=10*L) (by linarith) (one_le_exp hx) (by linarith) hu
  · refine ((hp.sub ht).count hb).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · exact fun i h => hw i (ht h)
  · intro i h
    apply coords_bound _ (mul_nonneg (by linarith) (exp_pos _).le)
    rw [E.left_eq (mem_filter.mp (hs h)).2, mass_mul, mul_pow, mul_comm (mass i)]
    exact mul_le_mul hi (hp.size i (ht h)) (mass_pos (hp.nz i (ht h))).le (sq_nonneg _)
  · exact (E.left_inj P).mono hs

theorem right_short (u : O ⧸ E.modH H) (r : R) (hd : 1 ≤ D) (hL : 1000 ≤ L)
    (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t)
    (hi : mass F * mass E.D ≤ (2*D)^2) (hF : F ≠ 0)
    (hu : 8*(2*D)^2*(10*L)^2 ≤ width L)
    (hy : 0 ≤ y) (hj : Grouped s T y) :
    Short (E.B F T H r u) (fun _ => 1) snd (exp y) (width L) := by
  have hs : E.B F T H r u ⊆ T.sigma (E.right F) := filter_subset _ _
  apply Short.of_pointwise (C:=2*D) (h:=10*L) (by linarith) (one_le_exp hy) (by linarith) hu
  · have he : (E.B F T H r u).card ≤ T.card * 2 := by
      refine (card_le_card hs).trans ?_
      rw [card_sigma]
      simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=T)
        (fun j _ => show (E.right F j).card ≤ 2 from gens_card _)
    refine (Nat.cast_le (α:=ℝ)).mpr he |>.trans ?_
    push_cast
    linarith [hj.count hb]
  · exact fun _ _ => ⟨zero_le_one, by linarith⟩
  · intro i h
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp (hs h)
    apply coords_bound _ (mul_nonneg (by linarith) (exp_pos _).le)
    rw [snd,mem_gens.mp h₂, mass_mul, mass_mul, mul_pow, mul_right_comm (mass F)]
    exact mul_le_mul hi (hj.size i.1 h₁) (mass_pos (hj.nz _ h₁)).le (sq_nonneg _)
  · exact (E.right_inj hF T).mono hs

end Bridge
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, HighPairs.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Real Residues

namespace Bridge

variable {C : Cl} (E : Bridge C) {H F : Idl} {s P J : Finset Idl}
    {U : Finset (Finset Idl)} {w : Idl → ℝ} {z : R} {x y L D : ℝ}

theorem class_sum (r : R) (hH : H ≠ 0) (hF : F ≠ 0)
    (hs : Primes s) (hc : Good s E.c) (hf : Avoid s F) (hz : Good s z)
    (hh : High U L) (he : ∀ t ∈ U, t ⊆ s)
    (hp : Grouped s P x) (hj : Grouped s J y)
    (hcls : ∀ j ∈ J, cl (F*j) = C) (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 10*L)
    (hx : L/3 ≤ x) (hy : L/3 ≤ y) (hm : 395/100*L ≤ x+y)
    (hd : 1 ≤ D) (hL : 1000 ≤ L)
    (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t)
    (hi : mass E.I ≤ (2*D)^2) (ht : mass F * mass E.D ≤ (2*D)^2)
    (hu : 8*(2*D)^2*(10*L)^2 ≤ width L) (hd' : D ≤ width L) :
    (∑ t ∈ U, toll t * |pairs H r F P J w (Residues.test t z)|) ≤
        mass (E.modH H) * ((exp x)^2 * (exp y)^2 * loss L 1800) := by
  have := red_finite (E.mod_ne hH)
  let := Fintype.ofFinite (O ⧸ E.modH H)
  have h₁ := E.left_good hs hc hp
  have h₂ := E.right_good hs hc hf hj
  have h₃ := Good.mul hs hc hz
  let f (t : Finset Idl) (u : O ⧸ E.modH H) :=
    corr (E.A P H u) (E.B F J H r u) w (fun _ => 1) E.left (E.dual s z) t
  have hex (t : Finset Idl) (ht : t ∈ U) :
      pairs H r F P J w (Residues.test t z) = ∑ u, f t u :=
    E.factor hp.nz (fun j he => ⟨mul_ne_zero hF (hj.nz j he),hcls j he⟩)
      hs h₁ h₂ hc (he t ht) w r z
  rw [sum_congr rfl (show ∀ t ∈ U,
      toll t * |pairs H r F P J w (Residues.test t z)| = toll t * |∑ u, f t u| from
        fun t ht => by rw [hex t ht])]
  refine (sum_triangle U univ toll f (fun t _ => toll_nonneg t)).trans ?_
  have hbound (u : O ⧸ E.modH H) (_ : u ∈ univ) :
      (∑ t ∈ U, toll t * |f t u|) ≤ (exp x)^2 * (exp y)^2 * loss L 1800 := by
    have ha := E.left_short u hd hL hb hi hu (by linarith : 0 ≤ x) hp hw
    have hb' := E.right_short u r hd hL hb ht hF hu (by linarith : 0 ≤ y) hj
    have hg (i : Index) (h : i ∈ E.B F J H r u) : Good s (snd i) := by
      obtain ⟨a,b⟩ := mem_sigma.mp (mem_filter.mp h).1
      exact h₂ _ a _ b
    exact high_corr hh hL hd' hb hx hy hm
      (fun t h i hi => (h₁ i (mem_filter.mp hi).1).sub (he t h))
      (fun t h i hi => (hg i hi).sub (he t h))
      (fun t h i hi => (match_good hs (hg i hi) h₃).sub (he t h))
      (fun t h p hh i hi j hj => match_equal hs (hg i hi) (hg j hj) h₃ (he t h hh))
      ha hb'
  refine (sum_le_sum hbound).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,red_card,mass]

theorem constants (F : Idl) :
    ∃ D : ℝ, 1 ≤ D ∧ (∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t) ∧
      mass E.I ≤ (2*D)^2 ∧ mass F * mass E.D ≤ (2*D)^2 := by
  obtain ⟨A,hA,h⟩ := ball_count
  let D := max A (max (mass E.I) (mass F * mass E.D))
  have h₀ : A ≤ D := le_max_left _ _
  have h₁ : mass E.I ≤ D := le_max_of_le_right (le_max_left _ _)
  have h₂ : mass F * mass E.D ≤ D := le_max_of_le_right (le_max_right _ _)
  have h₃ : D ≤ (2*D)^2 := by nlinarith
  exact ⟨D,hA.trans h₀, fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right h₀ ht),
    h₁.trans h₃,h₂.trans h₃⟩

theorem room (hD : 1 ≤ D) :
    ∀ᶠ L : ℝ in atTop, 1000 ≤ L ∧ 8*(2*D)^2*(10*L)^2 ≤ width L ∧ D ≤ width L := by
  filter_upwards [eventually_ge_atTop (4000:ℝ),eventually_ge_atTop D] with L hL ha
  have hl : 1 ≤ L := by linarith
  have hu : 0 < L := by linarith
  have h : L^5 ≤ width L := by
    rw [width,← exp_log (pow_pos hu 5),log_pow]
    exact exp_le_exp.mpr (by push_cast; linarith [log_nonneg hl])
  refine ⟨by linarith,le_trans ?_ h, ha.trans ((le_self_pow₀ hl (by decide)).trans h)⟩
  have h₁ : 8 * (2*D)^2 * (10*L)^2 ≤ 8 * (2*L)^2 * (10*L)^2 := by
    have : 0 < D := by linarith
    gcongr
  refine h₁.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (show 3200 ≤ L by linarith) (by positivity : 0 ≤ L^4)]

end Bridge
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, AllClasses.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Real Residues

namespace Bridge

def Enough (F : Idl) (L : ℝ) : Prop :=
  ∀ C : Cl, ∃ D : ℝ, 1 ≤ D ∧ (∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t) ∧
    mass (bridge C).I ≤ (2*D)^2 ∧ mass F * mass (bridge C).D ≤ (2*D)^2 ∧
    8*(2*D)^2*(10*L)^2 ≤ width L ∧ D ≤ width L

theorem enough (F : Idl) : ∀ᶠ L in atTop, Enough F L := by
  unfold Enough
  apply eventually_all.mpr
  intro C
  obtain ⟨D,hD,hb,hi,ht⟩ := (bridge C).constants F
  filter_upwards [room hD] with L h
  exact ⟨D,hD,hb,hi,ht,h.2⟩

def mult (H : Idl) := ∑ C : Cl, mass ((bridge C).modH H)

def Base (B : ℝ) := 100000 ≤ B ∧ ∀ C : Cl, ell (prin (bridge C).c) ≤ B

theorem base : ∀ᶠ B : ℝ in atTop, Base B := by
  unfold Base
  exact (eventually_ge_atTop _).and (eventually_all.mpr fun C => eventually_ge_atTop _)

theorem Base.good {B : ℝ} (h : Base B) (L : ℝ) (C : Cl) : Good (band B L) (bridge C).c :=
  (Avoid.of_small (prin_nz (bridge C).ne)
    (fun _ hp => (h.2 C).trans_lt (mem_band.mp hp).2.1)).good

end Bridge

variable {P J : Finset Idl} {F H : Idl} {z r : R}
    {B L x y : ℝ} {U : Finset (Finset Idl)} {w : Idl → ℝ}

theorem class_split (H : Idl) (r : R) (F : Idl) (P J : Finset Idl)
    (w : Idl → ℝ) (f : R → ℝ) :
    pairs H r F P J w f =
      ∑ C : Cl, pairs H r F P (J.filter fun j => cl (F*j) = C) w f := by
  unfold pairs
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro p _
  rw [← Finset.mul_sum]
  exact congrArg (w p * ·) (sum_fiberwise_of_maps_to
    (fun j _ => mem_univ (cl (F*j))) _).symm

def HReady (F H : Idl) (L : ℝ) := 1000 ≤ L ∧ Bridge.Enough F L ∧ Bridge.mult H ≤ L

theorem hready (F H : Idl) : ∀ᶠ L in atTop, HReady F H L :=
  (eventually_ge_atTop _).and ((Bridge.enough F).and (eventually_ge_atTop _))

theorem high_all (h : HReady F H L) (hB : Bridge.Base B) (hH : H ≠ 0) (hF : F ≠ 0)
    (hf : Avoid (band B L) F) (hz : Good (band B L) z)
    (hh : High U L) (he : ∀ t ∈ U, t ⊆ band B L) (r : R)
    (hp : Grouped (band B L) P x) (hj : Grouped (band B L) J y)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 10*L)
    (hx : L/3 ≤ x) (hy : L/3 ≤ y) (hm : 395/100*L ≤ x+y) :
    (∑ t ∈ U, toll t * |pairs H r F P J w (Residues.test t z)|) ≤
      (exp x)^2 * (exp y)^2 * loss L 1799 := by
  let f (t : Finset Idl) (C : Cl) :=
    pairs H r F P (J.filter fun j => cl (F*j) = C) w (Residues.test t z)
  have h₁ (C : Cl) (_ : C ∈ univ) : (∑ t ∈ U, toll t * |f t C|) ≤
      mass ((bridge C).modH H) * (exp x^2 * exp y^2 * loss L 1800) := by
    obtain ⟨D,hd,hb,hi,ht,hu,hd'⟩ := h.2.1 C
    exact (bridge C).class_sum r hH hF (primes_band B L) (hB.good L C) hf hz
      hh he hp (hj.sub (filter_subset _ _)) (fun _ he => (mem_filter.mp he).2)
      hw hx hy hm hd h.1 hb hi ht hu hd'
  simp_rw [class_split H r F P J w]
  refine (sum_triangle U univ toll f (fun t _ => toll_nonneg t)).trans ((sum_le_sum h₁).trans ?_)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right h.2.2 (by have := loss_pos L 1800; positivity)).trans_eq ?_
  rw [mul_comm L,mul_assoc _ (loss L 1800),loss_rule L 1799 (by linarith [h.1])]

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Channel.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open scoped nonZeroDivisors
open MaynardFiniteRay NumberField

/-- A congruence class whose fixed ideal factor is F. -/
structure Channel (F D : Idl) (r : R) : Prop where
  fixed : F ≠ 0
  modulus : D ≠ 0
  common : F ∣ prin r
  exactness : ∀ p : Idl, Prime p → p ∣ D → ¬ F * p ∣ prin r
  distinguish : ¬ D ∣ prin 2

namespace Channel

variable {F D M E Q I J : Idl} {r x y a b c z : R}

theorem full (h : Channel F D r) : F*D ≠ 0 := mul_ne_zero h.fixed h.modulus

theorem lift (h : Channel F D r) (hQ : Q ≠ 0)
    (he : red (F*D) a = red (F*D) r) (ha : IsUnit (red Q a)) :
    Channel F (D * Q) a := by
  have lift_dvd (T : Idl) (ht : T ∣ F*D) : T ∣ prin a ↔ T ∣ prin r := by
    rw [← red_iff_dvd,← red_iff_dvd,red_lower (Ideal.dvd_iff_le.mp ht) he]
  refine ⟨h.fixed,mul_ne_zero h.modulus hQ,(lift_dvd F (dvd_mul_right ..)).mpr h.common,
    ?_,fun e => h.distinguish ((dvd_mul_right ..).trans e)⟩
  intro p hp hd hv
  rcases hp.dvd_or_dvd hd with h₁|h₂
  · exact h.exactness _ hp h₁ ((lift_dvd (F*p) (mul_dvd_mul_left _ h₁)).mp hv)
  · exact hp.not_isUnit ((unit_red.mp ha).isUnit_of_dvd' ((dvd_mul_left p F).trans hv) h₂)

theorem multiplier (h : Channel F D r) :
    ∃ E : Idl, ∃ x c : R, x ≠ 0 ∧ c ≠ 0 ∧ E ≠ 0 ∧ IsCoprime E (F*D) ∧
      prin x * F = prin c * E := by
  obtain ⟨E,hE,hc⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (cl F) h.full
  have he := nonZeroDivisors.coe_ne_zero E
  have hec : cl E.val = cl F := (cl_eq he).trans hE
  obtain ⟨J,hj,hm,_,hv⟩ := complement h.fixed
  have h₁ : cl (E.val*J) = 1 := by rw [cl_mul he hj,hec,hv]
  obtain ⟨x,hx⟩ := (cl_principal (mul_ne_zero he hj)).mp h₁
  have hy : F*J = prin F.absNorm := by rw [prin,map_natCast];exact hm
  refine ⟨E,x,F.absNorm,ne_of_prin (hx.symm.trans_ne (mul_ne_zero he hj)),
    ne_of_prin (hy.symm.trans_ne (mul_ne_zero h.fixed hj)),he,hc,?_⟩
  rw [← hx,← hy]
  ring

theorem transport (he : IsCoprime E (F*D)) (hf : F ≠ 0) (hc : c ≠ 0)
    (ht : prin x * F = prin c * E) (ha : x*a = c*b) (hr : x*r = c*y) :
    red (F*D) a = red (F*D) r ↔ red D b = red D y := by
  have hd : x*(a-r) = c*(b-y) := by rw [mul_sub,ha,hr,mul_sub]
  have hu : prin x * prin (a-r) = prin c * prin (b-y) := by rw [← prin_mul,hd,prin_mul]
  rw [prin_diff,prin_diff,← mul_dvd_mul_iff_left (prin_nz hc) (b:=D),
    ← hu, ← mul_dvd_mul_iff_left (b:=prin c * D) hf, ← mul_assoc F (prin x), mul_comm F (prin x),ht,
    ← mul_assoc F (prin c), mul_comm F (prin c), mul_assoc (prin c),mul_assoc (prin c),
    mul_dvd_mul_iff_left (prin_nz hc)]
  exact ⟨fun e => e.mul_left _,he.symm.dvd_of_dvd_mul_left⟩

theorem quotient (h : Channel F D r) :
    ∃ M : Idl, prin r = F * M ∧ IsCoprime M D := by
  obtain ⟨M,he⟩ := h.common
  refine ⟨M,he,IsCoprime.symm (coprime_test h.modulus ?_)⟩
  intro p hp hd hv
  apply h.exactness p hp hd
  rw [he]
  exact mul_dvd_mul_left _ hv

theorem unique (hd : ¬ D ∣ prin 2) (hy : IsUnit (red D y))
    (ha : red D a = red D y) (hb : red D b = red D y) (he : prin a = prin b) : a = b := by
  rcases pair_sign he with hu|hu
  · exact hu.symm
  apply False.elim
  apply hd
  rw [← red_iff_dvd]
  apply hy.mul_left_cancel
  rw [hu,map_neg,ha] at hb
  rw [mul_zero,map_ofNat,mul_two,← neg_eq_iff_add_eq_zero]
  exact hb

end Channel
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Lift.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open MaynardFiniteRay NumberField CMGold
open scoped nonZeroDivisors
namespace Channel
variable {F D I J : Idl} {r y : R}

theorem characteristic (hd : ¬ D ∣ prin 2) (hy : IsUnit (red D y))
    (J : (Ideal (𝓞 K))⁰) (p : Idl) :
    inClass D y (p*J.val) (fun _ => 1) =
      if generatorResidue J hy.unit p then 1 else 0 := by
  rw [inClass]
  split
  next h =>
    obtain ⟨w,hw,he⟩ := h
    let b := iso.symm w
    have hb : b ∈ gens (p*J.val) := by
      rw [mem_gens,prin,hw]
      simp only [b,RingEquiv.apply_symm_apply,spanI]
    have ht : red D b = red D y := by
      change Ideal.Quotient.mk D (iso (iso.symm w)) = _
      rw [RingEquiv.apply_symm_apply]
      exact he
    rw [sum_eq_single_of_mem b hb,ite_eq_left ht]
    intro a ha e
    exact ite_eq_right (fun h' => e (unique hd hy h' ht
      ((mem_gens.mp ha).trans (mem_gens.mp hb).symm)))
  next h =>
    apply sum_eq_zero
    intro a ha
    refine ite_eq_right ?_
    intro e
    exact h ⟨iso a,(mem_gens.mp ha).symm,e⟩

theorem transfer (h : Channel F D r) (hj : J ≠ 0) (hd : IsCoprime J D) :
    ∃ T : (Ideal (𝓞 K))⁰, IsCoprime T.val D ∧ ∃ u : (O ⧸ D)ˣ, ∀ p : Idl,
      inClass (F*D) r (p*(F*J)) (fun _ => 1) =
        if generatorResidue T u p then 1 else 0 := by
  obtain ⟨E,x,c,hx,hc,he,hE,ht⟩ := h.multiplier
  obtain ⟨M,hm,hM⟩ := h.quotient
  have h₁ : IsCoprime E D := hE.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  have h₂ (Q : Idl) : prin x * (F*Q) = prin c * (E*Q) := by
    rw [← mul_assoc,ht,mul_assoc]
  obtain ⟨y,hy,hr⟩ := gens_equiv (h₂ M) hc (mem_gens.mpr hm)
  have h₃ : IsUnit (red D y) := by
    rw [unit_red,mem_gens.mp hy]
    exact h₁.mul_left hM
  let T : (Ideal (𝓞 K))⁰ := ⟨E*J,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero he hj)⟩
  refine ⟨T,h₁.mul_left hd,h₃.unit,fun p => ?_⟩
  have eq : prin x * (p*(F*J)) = prin c * (p*T.val) := by
    change _ = prin c * (p*(E*J))
    rw [mul_left_comm (prin x),h₂,mul_left_comm p]
  rw [← characteristic h.distinguish h₃ T p]
  apply gens_swap eq hx hc
  intro a ha b hb hab
  rw [transport hE h.fixed hc ht hab hr]

def count (F D : Idl) (r : R) (J : Idl) (n : ℝ) :=
  ∑ p ∈ ball n, vm p * inClass (F*D) r (p*(F*J)) (fun _ => 1)

theorem control (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℝ in atTop, ∀ {F D : Idl} {r : R},
      Channel F D r → mass D ≤ (Real.log n)^B → ∀ {J : Idl}, J ≠ 0 → IsCoprime J D →
      |count F D r J n - residueDensity D*n| ≤ C*n/(Real.log n)^A := by
  obtain ⟨C,hC,h⟩ := generator_vm_polylog K A B hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro F D r hr hd J hj hco
  obtain ⟨T,ht,u,hu⟩ := transfer hr hj hco
  have hmain := hn D hr.modulus hd T ht u
  unfold count
  rw [sum_filter] at hmain
  simpa only [hu,mul_ite,mul_one,mul_zero,ball,idealBall] using hmain

end Channel
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, PowerTail.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Real Residues CMGold

namespace Residues
variable {L : ℝ} {r m : ℕ}

theorem loss_anti (hL : 1 ≤ L) (hr : m ≤ r) : loss L r ≤ loss L m := by
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hr)) (log_nonneg hL)

theorem loss_mul (h : 0 < L) (k n : ℕ) :
    L^k * loss L (n+k) = loss L n := by
  rw [loss,loss,← exp_log (pow_pos h k),log_pow,← exp_add]
  congr 1;push_cast;ring

theorem loss_small (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, exp (-c*L) ≤ loss L n := by
  have h := isLittleO_log_id_atTop.bound (show 0 < c / (n+1:ℝ) by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with L hL hn
  rw [Real.norm_of_nonneg (log_nonneg hn),id, Real.norm_of_nonneg (zero_le_one.trans hn),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hL
  exact exp_le_exp.mpr (by linarith [log_nonneg hn])

theorem loss_power (h : 0 < L) (r : ℕ) : loss L r = 1 / L^(r:ℝ) := by
  rw [loss,one_div,Real.rpow_def_of_pos h,← exp_neg,neg_mul,mul_comm]

end Residues

theorem ell_pow {p : Idl} (_hp : p ≠ 0) (k : ℕ) :
    ell (p^k) = k * ell p := by
  simp only [ell,mass,map_pow,Nat.cast_pow,Real.log_pow]

def higher (m : ℝ) := (ball (exp m)).filter fun p => IsPrimePow p ∧ ¬Prime p

theorem higher_count {m C : ℝ} (hm : 1 ≤ m)
    (hC : ∀ x : ℝ, 0 ≤ x → ((ball x).card:ℝ) ≤ C*x) :
    ((higher m).card:ℝ) ≤ C * exp (m/2) * (3*m) := by
  let V := ball (exp (m/2)) ×ˢ range (⌊2*m⌋₊+1)
  have hs : higher m ⊆ V.image (fun t : Idl × ℕ => t.1 ^ t.2) := by
    intro p hp
    obtain ⟨h₁,⟨q,k,hq,hk,rfl⟩,h₂⟩ := mem_filter.mp hp
    have he : 2 ≤ k := by
      have hk₁ : k ≠ 1 := by rintro rfl;rw [pow_one] at h₂;exact h₂ hq
      omega
    have hq₁ : 1/2 ≤ ell q := by
      have h := log_le_log (by norm_num) (show (2:ℝ) ≤ mass q by
        unfold mass
        exact_mod_cast (show 2 ≤ q.absNorm from prime_norm hq))
      exact le_trans (by linarith [log_two_gt_d9] : 1/2 ≤ log 2) h
    have hu := (ell_le (pow_ne_zero k hq.ne_zero)).mpr ((mem_ball (exp_pos m).le).mp h₁).2
    rw [ell_pow hq.ne_zero] at hu
    have hq₂ : ell q ≤ m/2 := by nlinarith [show (2:ℝ) ≤ k by exact_mod_cast he]
    have hk₂ : (k:ℝ) ≤ 2*m := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    exact mem_image.mpr ⟨(q,k),mem_product.mpr
      ⟨(mem_ball (exp_pos _).le).mpr ⟨hq.ne_zero,(ell_le hq.ne_zero).mp hq₂⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk₂))⟩,rfl⟩
  have ht := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hs).trans card_image_le)
  rw [show V = _ from rfl,card_product,card_range] at ht
  push_cast at ht
  refine ht.trans (mul_le_mul (hC _ (exp_pos _).le) ?_ (by positivity)
    ((Nat.cast_nonneg _).trans (hC _ (exp_pos _).le)))
  linarith [Nat.floor_le (by linarith : 0 ≤ 2*m)]

namespace Channel
variable {F D J : Idl} {r : R}

theorem simple_bound (H : Idl) (r : R) (I : Idl) :
    0 ≤ inClass H r I (fun _ => 1) ∧ inClass H r I (fun _ => 1) ≤ 2 := by
  unfold inClass
  constructor
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => ?_).trans ?_
  · split <;> norm_num
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast gens_card I

def theta (F D : Idl) (r : R) (J : Idl) (m : ℝ) :=
  ∑ p ∈ primes m, ell p * inClass (F*D) r (p*(F*J)) (fun _ => 1)

theorem prime_change {m C : ℝ} (hm : 1 ≤ m)
    (hC : ∀ x : ℝ, 0 ≤ x → ((ball x).card:ℝ) ≤ C*x) :
    |count F D r J (exp m) - theta F D r J m| ≤ 6*C*m^2 * exp (m/2) := by
  let v (p : Idl) := vm p * inClass (F*D) r (p*(F*J)) (fun _ => 1)
  have he : theta F D r J m = ∑ p ∈ primes m, v p := by
    exact sum_congr rfl fun p h => by unfold v; rw [vm_prime (mem_primes.mp h).1];rfl
  have hh : count F D r J (exp m) - theta F D r J m = ∑ p ∈ higher m, v p := by
    rw [he,sub_eq_iff_eq_add,count,higher,primes,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    change v p = _
    by_cases hp : Prime p
    · simp [hp]
    by_cases hq : IsPrimePow p
    · simp [hp,hq]
    simp [v,hp,hq,vm]
  rw [hh]
  have hu (p) (hp : p ∈ higher m) : |v p| ≤ m * 2 := by
    have hv := simple_bound (F*D) r (p*(F*J))
    have h := (mem_ball (exp_pos m).le).mp (mem_filter.mp hp).1
    rw [abs_of_nonneg (show 0 ≤ v p from mul_nonneg (vm_nonneg _) hv.1)]
    exact mul_le_mul ((vm_le_log_absNorm p).trans ((ell_le h.1).mpr h.2)) hv.2 hv.1 (by linarith)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hu).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (higher_count hm hC) (by linarith : 0 ≤ m*2)).trans_eq ?_
  ring

end Channel
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Ray.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Real Residues MaynardFiniteRay

namespace Residues

theorem loss_mono {L m : ℝ} (hL : 0 < L) (hm : L ≤ m) (n : ℕ) :
    loss m n ≤ loss L n :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left (log_le_log hL hm) (by simp))

theorem loss_pay {L w t : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (n : ℕ) (h : t ≤ L) :
    t * (w * loss L (n+1)) ≤ w * loss L n := by
  refine (mul_le_mul_of_nonneg_right h (mul_nonneg hw (loss_pos _ _).le)).trans_eq ?_
  rw [mul_comm L,mul_assoc w,loss_rule _ _ hL]

theorem loss_pair {L w : ℝ} (hL : 2 ≤ L) (hw : 0 ≤ w) (n : ℕ) :
    w * loss L (n+1) + w * loss L (n+1) ≤ w * loss L n := by
  rw [← two_mul]
  exact loss_pay (by linarith) hw n hL

end Residues

namespace Channel
variable {F D J : Idl} {r : R} {E m L : ℝ}

theorem theta_approx (n : ℕ) (hE : 0 ≤ E) :
    ∀ᶠ m in atTop, ∀ {F D : Idl} {r : R}, Channel F D r →
      mass D ≤ exp (E * log m) → ∀ {J : Idl}, J ≠ 0 → IsCoprime J D →
      |theta F D r J m - residueDensity D * exp m| ≤ exp m * loss m n := by
  obtain ⟨A,hA,h⟩ := control ((n+1+1:ℕ):ℝ) E (by positivity) hE
  obtain ⟨C,hC,hc⟩ := ball_count
  filter_upwards [tendsto_exp_atTop.eventually h,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop A,eventually_ge_atTop (6*C),loss_small (n+1+3) (1/2) (by norm_num)] with
    m hm hm₀ hm₁ hm₂ hm₃
  intro F D r hr hu J hj hco
  have hp : 0 < m := by linarith
  have ht : mass D ≤ log (exp m)^E := by
    rw [log_exp,rpow_def_of_pos hp,mul_comm]
    exact hu
  have hk := hm hr ht hj hco
  rw [log_exp] at hk
  have h₁ : |count F D r J (exp m) - residueDensity D * exp m| ≤ exp m * loss m (n+1) := by
    refine hk.trans ?_
    have hv := loss_pay hp (exp_pos m).le (n+1) hm₁
    rw [loss_power hp] at hv
    exact le_trans (le_of_eq (by ring)) hv
  have h₂ : |theta F D r J m - count F D r J (exp m)| ≤ exp m * loss m (n+1) := by
    rw [abs_sub_comm]
    refine (prime_change (by linarith : 1 ≤ m) hc).trans ?_
    calc
      _ ≤ m*m^2 * exp (m/2) := by gcongr
      _ = exp m * (m^3 * exp (-(1/2)*m)) := by
        rw [mul_left_comm (exp m),← exp_add,show m + -(1/2)*m = m/2 by ring]
        ring
      _ ≤ exp m * (m^3 * loss m (n+1+3)) := by gcongr
      _ = _ := by rw [loss_mul hp]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ h₁).trans (loss_pair hm₀ (exp_pos _).le n))

def window (F D : Idl) (r : R) (J : Idl) (L m : ℝ) :=
  ∑ p ∈ band L m, ell p * inClass (F*D) r (p*(F*J)) (fun _ => 1)

theorem win_sub (h : L ≤ m) (F D : Idl) (r : R) (J : Idl) :
    window F D r J L m = theta F D r J m - theta F D r J L := by
  have hb : band L m = primes m \ primes L := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff,mem_band,Irred33.mem_primes]
    constructor
    · rintro ⟨hp,h₁,h₂⟩
      exact ⟨⟨hp,h₂⟩,fun e => h₁.not_ge (Irred33.mem_primes.mp e).2⟩
    · rintro ⟨⟨hp,h₁⟩,h₂⟩
      exact ⟨hp,lt_of_not_ge fun e => h₂ (Irred33.mem_primes.mpr ⟨hp,e⟩),h₁⟩
  have hp : primes L ⊆ primes m := by
    intro p he
    obtain ⟨h₁,h₂⟩ := mem_primes.mp he
    exact mem_primes.mpr ⟨h₁,h₂.trans h⟩
  rw [window,hb,theta,theta,sum_sdiff_eq_sub hp]

def Accurate (L : ℝ) (n : ℕ) (E : ℝ) :=
  ∀ m : ℝ, L ≤ m → ∀ {F D : Idl} {r : R}, Channel F D r →
    mass D ≤ exp (E * log L) → ∀ {J : Idl}, J ≠ 0 → IsCoprime J D →
    |window F D r J L m - residueDensity D * (exp m - exp L)| ≤ exp m * loss L n

theorem accurate (n : ℕ) (hE : 0 ≤ E) :
    ∀ᶠ L in atTop, Accurate L n E := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (theta_approx (n+1) hE)
  filter_upwards [eventually_ge_atTop l,eventually_ge_atTop (2:ℝ)] with L h hl'
  intro m hm F D r hc hd J hj hco
  have hp : 0 < L := by linarith
  have h₁ := hl L h hc hd hj hco
  have h₂ := hl m (h.trans hm) hc
    (hd.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_le_log hp hm) hE))) hj hco
  rw [win_sub hm,mul_sub,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h₂ h₁).trans ?_)
  refine le_trans ?_ (loss_pair hl' (exp_pos m).le n)
  exact add_le_add (mul_le_mul_of_nonneg_left (loss_mono hp hm _) (exp_pos m).le)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hm) (loss_pos _ _).le)

end Channel
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Resolving.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Residues
namespace Residues
variable {s : Finset Idl} {p Q H : Idl} {r z a : R}

theorem kernel_zero (_hs : Primes s) (hz : Good s z) (ha : ¬ Good s a) :
    kernel s z a = 0 := by
  unfold Good at ha
  push Not at ha
  obtain ⟨p,hp,he⟩ := ha
  exact prod_eq_zero hp ((centred_based p z (he.trans (map_zero _).symm)).trans
    (centred_zero (hz _ hp)))

theorem kernel_support (hs : Primes s) (hz : Good s z) (ha : kernel s z a ≠ 0) :
    IsUnit (red (md s) a) := product_unit hs (by_contra fun e => ha (kernel_zero hs hz e))

theorem kernel_small (hs : Primes s) (hz : Good s z) (a : R) : |kernel s z a| ≤ 1 := by
  by_cases ha : Good s a
  · rw [kernel,abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro p hp
    have hx : 2 ≤ mass p := by unfold mass;exact_mod_cast (show 2 ≤ _ from prime_norm (hs p hp))
    have hl := freq_pos (hs p hp)
    have hu : freq p ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ mass p - 1)
    rw [centred_at (ha _ hp),abs_le]
    split <;> constructor <;> linarith
  rw [kernel_zero hs hz ha,abs_zero]
  exact zero_le_one

theorem kernel_null (hs : Primes s) (hne : s.Nonempty) (z : R)
    [Fintype (O ⧸ md s)] :
    ∑ u : O ⧸ md s, kernel s z (rep _ u) = 0 := by
  apply mul_left_cancel₀ (invN_pos hs.nz).ne'
  rw [mul_zero,← mean_eq hs.nz]
  unfold kernel
  rw [prod_means hs _ (fun p _ => centred_based p z)]
  obtain ⟨p,h⟩ := hne
  exact prod_eq_zero h (centred_mean (hs p h) z)

theorem join_exists (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) :
    ∃ w : R, ∀ a, red (H*Q) a = red (H*Q) w ↔ red H a = red H r ∧ red Q a = u := by
  obtain ⟨v,h⟩ := crt hc (red H r) u
  obtain ⟨w,hw⟩ := red_surj _ v
  exact ⟨w,by rw [hw];exact h⟩

def merge (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) : R := (join_exists hc r u).choose

theorem merge_iff (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) (a : R) :
    red (H*Q) a = red (H*Q) (merge hc r u) ↔ red H a = red H r ∧ red Q a = u :=
  (join_exists hc r u).choose_spec a

theorem merge_ok (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) :
    red H (merge hc r u) = red H r ∧ red Q (merge hc r u) = u :=
  (merge_iff hc r u _).mp rfl

theorem resolve (hc : IsCoprime H (md s)) (r z : R) (I : Idl)
    [Fintype (O ⧸ md s)] :
    inClass H r I (kernel s z) =
      ∑ u : O ⧸ md s, kernel s z (rep _ u) *
        inClass (H*md s) (merge hc r u) I (fun _ => 1) := by
  unfold inClass
  simp only [Finset.mul_sum]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single_of_mem (red (md s) a) (mem_univ _)]
  · simp only [merge_iff, and_true, (kernel_based s z (red_rep (md s) (red (md s) a))),
      mul_ite,mul_one,mul_zero]
  · intro u _ hu
    rw [ite_eq_right (fun he => hu ((merge_iff hc r u a).mp he).2.symm),mul_zero]

end Residues
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Cancellation.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Residues Real MaynardFiniteRay

namespace Channel

variable {s t : Finset Idl} {F D J : Idl} {r z : R} {L m B : ℝ} {n : ℕ}

def centre (F D : Idl) (r z : R) (J : Idl) (L m : ℝ) (s : Finset Idl) :=
  ∑ p ∈ band L m, ell p * inClass (F*D) r (p*(F*J)) (Residues.test s z)

theorem centre_eq (hc : IsCoprime (F*D) (md s))
    (hs : Primes s) (hf : Avoid s F) (hj : Avoid s J)
    (hp : ∀ p ∈ band L m, Avoid s p) (r z : R)
    [Fintype (O ⧸ md s)] :
    centre F D r z J L m s =
      ∑ u : O ⧸ md s, kernel s z (rep _ u) * window F (D*md s) (merge hc r u) J L m := by
  rw [centre]
  simp only [window,Finset.mul_sum]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro p h
  have he : inClass (F*D) r (p*(F*J)) (Residues.test s z) =
      inClass (F*D) r (p*(F*J)) (kernel s z) := by
    apply sum_congr rfl
    intro a ha
    have hg := Avoid.mul hs (hp _ h) (Avoid.mul hs hf hj)
    rw [← mem_gens.mp ha] at hg
    rw [test_unit hs hg.good]
  rw [he,resolve hc,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_left_comm, mul_assoc F D]

theorem cancellation (h : Channel F D r) (hs : Primes s) (hn : s.Nonempty)
    (hc : IsCoprime (F*D) (md s)) (hf : Avoid s F)
    (hj : IsCoprime J (D*md s)) (hj' : J ≠ 0) (ht : Avoid s J)
    (hp : ∀ p ∈ band L m, Avoid s p) (hz : Good s z)
    (ha : Accurate L n B) (hd : mass (D*md s) ≤ exp (B * log L)) (hm : L ≤ m) :
    |centre F D r z J L m s| ≤ mass (md s) * (exp m * loss L n) := by
  have := red_finite hs.nz
  let := Fintype.ofFinite (O ⧸ md s)
  let v := residueDensity (D*md s) * (exp m - exp L)
  let W (u : O ⧸ md s) := window F (D*md s) (merge hc r u) J L m
  let K (u : O ⧸ md s) := kernel s z (rep _ u)
  have hzero : ∑ u, K u = 0 := kernel_null hs hn z
  have he : centre F D r z J L m s = ∑ u, K u * (W u - v) := by
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hzero,zero_mul,sub_zero]
    exact centre_eq hc hs hf ht hp r z
  have hbound (u : O ⧸ md s) (_ : u ∈ univ) :
      |K u * (W u-v)| ≤ exp m * loss L n := by
    by_cases eq : K u = 0
    · rw [eq,zero_mul,abs_zero]
      exact mul_nonneg (exp_pos _).le (loss_pos _ _).le
    obtain ⟨h₁,h₂⟩ := merge_ok hc r u
    have hu : IsUnit (red (md s) (merge hc r u)) := by
      rw [h₂]
      simpa only [red_rep] using kernel_support hs hz (a:=rep _ u) eq
    have hw : |W u-v| ≤ exp m * loss L n :=
      ha m hm (h.lift hs.nz h₁ hu) hd hj' hj
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (kernel_small hs hz _)).trans hw
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,red_card,mass]

end Channel
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Low.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Real Residues

def Below (B : ℝ) (I : Idl) := ∀ p : Idl, Prime p → p ∣ I → ell p ≤ B

variable {I J F D : Idl} {r z : R} {B L m y : ℝ} {s : Finset Idl}

theorem Below.sub (hi : Below B I) (h : J ∣ I) : Below B J :=
  fun p hp hd => hi p hp (hd.trans h)

theorem Below.absent (hi : Below B I) (h : s ⊆ band B L) : Avoid s I :=
  fun p hp hd => (mem_band.mp (h hp)).2.1.not_ge (hi p (mem_band.mp (h hp)).1 hd)

theorem Below.coprime (hi : Below B I) (hj : Rough L J) (hl : B ≤ L) : IsCoprime J I :=
  coprime_test hj.1 fun p hp h₁ h₂ => (hj.2 p hp h₁).not_ge ((hi p hp h₂).trans hl)

theorem avoid_coprime (hi : I ≠ 0) (hs : Primes s) (hh : Avoid s I) :
    IsCoprime I (md s) :=
  coprime_test hi fun p hp hd he => hh p ((hs.mem hp).mp he) hd

theorem band_rough {p : Idl} (hp : p ∈ band L m) : Rough L p := by
  obtain ⟨hq,h,_⟩ := mem_band.mp hp
  refine ⟨hq.ne_zero,fun q ht hd => ?_⟩
  rwa [associated_iff_eq.mp ((ht.dvd_prime_iff_associated hq).mp hd)]

namespace Channel

def LowReady (D : Idl) (L : ℝ) :=
  1000 ≤ L ∧ mass D ≤ L ∧ Accurate L 4000000 1000001 ∧
    ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ L*t

theorem low_ready (D : Idl) : ∀ᶠ L in atTop, LowReady D L := by
  obtain ⟨C,hc,hh⟩ := ball_count
  filter_upwards [eventually_ge_atTop (1000:ℝ),eventually_ge_atTop (mass D),
    accurate 4000000 (by norm_num : (0:ℝ) ≤ 1000001),eventually_ge_atTop C] with L h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,fun t ht => (hh t ht).trans (mul_le_mul_of_nonneg_right h₄ ht)⟩

theorem tiny (h : Channel F D r) (ha : LowReady D L) (hb : B ≤ L)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : Rough L J) (hm : L ≤ m) (hs : s ⊆ band B L) (hn : s.Nonempty)
    (ht : ell (md s) ≤ threshold L) :
    |centre F D r z J L m s| ≤ exp (threshold L) * (exp m * loss L 4000000) := by
  have hp := (primes_band B L).sub hs
  have hq := (ell_le hp.nz).mp ht
  have h₁ : Avoid s J := fun q hq => avoid_of_rough hj q (hs hq)
  have h₂ : IsCoprime J (D * md s) :=
    ((hc.sub (dvd_mul_left D F)).coprime hj hb).mul_right (avoid_coprime hj.1 hp h₁)
  have h₃ : mass (D*md s) ≤ exp (1000001 * log L) := by
    have hL : 0 < L := by linarith [ha.1]
    rw [mass_mul]
    refine (mul_le_mul ha.2.1 hq (mass_pos hp.nz).le hL.le).trans_eq ?_
    conv_lhs => lhs; rw [← exp_log hL]
    rw [← exp_add,threshold]
    congr 1;ring
  have h₄ : ∀ p ∈ band L m, Avoid s p :=
    fun p he q hq => avoid_of_rough (band_rough he) q (hs hq)
  exact (cancellation h hp hn (avoid_coprime h.full hp (hc.absent hs))
    ((hc.sub (dvd_mul_right ..)).absent hs) h₂ hj.1 h₁ h₄ (hz.sub hs) ha.2.2.1 h₃ hm).trans
    (mul_le_mul_of_nonneg_right hq (mul_nonneg (exp_pos _).le (loss_pos _ _).le))

theorem decomposed (F D : Idl) (r z : R) (T : Finset Idl) (L m : ℝ) (s : Finset Idl) :
    pairs (F*D) r F (band L m) T ell (Residues.test s z) =
      ∑ j ∈ T, centre F D r z j L m s := by
  simp only [pairs,centre,Finset.mul_sum]
  rw [sum_comm]

end Channel
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, LowPairs.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Real Residues
namespace Channel
variable {F D : Idl} {r z : R} {B L n m : ℝ} {T : Finset Idl} {U : Finset (Finset Idl)}

theorem low_clean (hL : 1 ≤ L) (m n : ℝ) :
    L * exp (threshold L) *
      (exp (threshold L) * (L * exp n * (exp (threshold L) * (exp m * loss L 4000000)))) ≤
      exp m * exp n * loss L 1799 := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ha : L * exp (threshold L) *
      (exp (threshold L) * (L * exp (threshold L) * loss L 4000000)) = loss L 999998 := by
    unfold threshold loss
    conv_lhs => rw [← exp_log hp]
    simp only [log_exp,← exp_add]
    congr 1; push_cast;ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (loss_anti hL (by decide : 1799 ≤ 999998))
    (mul_pos (exp_pos m) (exp_pos n)).le)
  rw [← ha]
  exact le_of_eq (by ring)

theorem low_all (h : Channel F D r) (ha : LowReady D L) (hb : B ≤ L) (hB : Bridge.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m)
    (hs : ∀ s ∈ U, s ⊆ band B L) (hn : ∀ s ∈ U, s.Nonempty)
    (hh : ∀ s ∈ U, ell (md s) ≤ threshold L) :
    (∑ s ∈ U, toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)|) ≤
      exp m * exp n * loss L 1799 := by
  have hL : 1 ≤ L := by linarith [ha.1]
  have hp (s) (he : s ∈ U) := (primes_band B L).sub (hs s he)
  have hu : (U.card:ℝ) ≤ L * exp (threshold L) := by
    refine le_trans ?_ (ha.2.2.2 _ (exp_pos _).le)
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn md (fun s he => (mem_ball (exp_pos _).le).mpr
        ⟨(hp s he).nz,(ell_le (hp s he).nz).mp (hh s he)⟩)
      (fun s he t he' => md_inj (hp s he) (hp t he'))
  have hjc : (T.card:ℝ) ≤ L * exp n := by
    refine le_trans ?_ (ha.2.2.2 _ (exp_pos _).le)
    exact Nat.cast_le.mpr (card_le_card (fun j he => (mem_ball (exp_pos _).le).mpr
      ⟨(hj j he).1,ht j he⟩))
  have hp₁ (s) (he : s ∈ U) : toll s ≤ exp (threshold L) := by
    have he' (p) (h : p ∈ s) : 100000 ≤ ell p :=
      hB.1.trans (mem_band.mp (hs s he h)).2.1.le
    exact (toll_le (hp s he) he').trans (exp_le_exp.mpr
      (by linarith [ell_nonneg (hp s he).nz,hh s he]))
  let cost := exp (threshold L) * (exp m * loss L 4000000)
  have hc₀ : 0 ≤ cost := mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (loss_pos _ _).le)
  have h₁ (s) (he : s ∈ U) :
      toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)| ≤
        exp (threshold L) * (L * exp n * cost) := by
    rw [decomposed]
    refine mul_le_mul (hp₁ s he) ?_ (abs_nonneg _) (exp_pos _).le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h₂ := sum_le_sum (s:=T) (fun j he' =>
      tiny h ha hb hc hz (hj j he') hm (hs s he) (hn s he) (hh s he))
    rw [sum_const,nsmul_eq_mul] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right hjc hc₀)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hu (by have := zero_lt_one.trans_le hL; positivity)).trans
    (low_clean hL m n)

end Channel
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Switched.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Real Residues

namespace Channel

def Ready (F D : Idl) (L : ℝ) : Prop :=
  HReady F (F*D) L ∧ LowReady D L

theorem ready (F D : Idl) : ∀ᶠ L in atTop, Ready F D L :=
  (hready _ _).and (low_ready _)

variable {F D : Idl} {r z : R} {B L n m : ℝ} {T : Finset Idl} {U : Finset (Finset Idl)}

theorem upper (h : Channel F D r) (ha : Ready F D L) (_hb : B ≤ L) (hB : Bridge.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m) (hm' : m ≤ 10*L) (hn : L ≤ n) (hx : 790/100*L ≤ m+n)
    (hs : ∀ s ∈ U, s ⊆ band B L) (hh : High U L) :
    (∑ s ∈ U, toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)|) ≤
      exp m * exp n * loss L 1799 := by
  have hL := ha.1.1
  have gp : Grouped (band B L) (band L m) (m/2) := by
    refine ⟨fun _ hp => (band_rough hp).1,fun _ hp => avoid_of_rough (band_rough hp),?_⟩
    intro p hp
    rw [sq,← exp_add,add_halves]
    exact (ell_le (band_rough hp).1).mp (mem_band.mp hp).2.2
  have gj : Grouped (band B L) T (n/2) := by
    refine ⟨fun _ h => (hj _ h).1,fun _ h => avoid_of_rough (hj _ h),?_⟩
    intro j h
    rw [sq,← exp_add,add_halves]
    exact ht j h
  have hw (p) (hp : p ∈ band L m) : 0 ≤ ell p ∧ ell p ≤ 10*L :=
    ⟨ell_nonneg (band_rough hp).1, (mem_band.mp hp).2.2.trans hm'⟩
  have hf := (hc.sub (dvd_mul_right F D)).absent (Subset.rfl : band B L ⊆ band B L)
  have hh' := high_all ha.1 hB h.full h.fixed hf hz hh hs r gp gj hw
    (by linarith) (by linarith) (by linarith)
  rwa [sq,sq,← exp_add,← exp_add (n/2),add_halves,add_halves] at hh'

theorem switched (h : Channel F D r) (ha : Ready F D L) (hb : B ≤ L) (hB : Bridge.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m) (hm' : m ≤ 10*L) (hn : L ≤ n) (hx : 790/100*L ≤ m+n)
    (hs : ∀ s ∈ U, s ⊆ band B L)
    (he : ∀ s ∈ U, s.Nonempty)
    (htop : ∀ s ∈ U, ell (md s) ≤ 393/100*L) :
    (∑ s ∈ U, toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)|) ≤
      exp m * exp n * loss L 1798 := by
  let small (s : Finset Idl) := ell (md s) ≤ threshold L
  have hsub := filter_subset small U
  have hsub' := filter_subset (fun s => ¬ small s) U
  have lo := low_all h ha.2 hb hB hc hz hj ht hm (fun s e => hs s (hsub e))
    (fun s e => he s (hsub e)) (fun s e => (mem_filter.mp e).2)
  have hh : High (U.filter fun s => ¬ small s) L :=
    ⟨fun s e => (primes_band B L).sub (hs s (hsub' e)),
      fun s e => (lt_of_not_ge (mem_filter.mp e).2).le,
      fun s e => htop s (hsub' e),
      fun s e p hp => hB.1.trans (mem_band.mp (hs s (hsub' e) hp)).2.1.le⟩
  have hi := upper h ha hb hB hc hz hj ht hm hm' hn hx (fun s e => hs s (hsub' e)) hh
  rw [← sum_filter_add_sum_filter_not U small]
  exact (add_le_add lo hi).trans (loss_pair (by linarith [ha.1.1]) (by positivity) 1798)

def law (F D : Idl) (r : R) (T : Finset Idl) (L m : ℝ) : Weight R where
  val := {
    toFun := pairs (F*D) r F (band L m) T ell
    map_add' := by
      intro f g
      have eq (p : Prop) [Decidable p] (a b : ℝ) :
          (if p then a+b else 0) = (if p then a else 0) + (if p then b else 0) := by
        split <;> simp
      simp only [pairs,inClass,Pi.add_apply,eq,sum_add_distrib,mul_add]
    map_smul' := by
      intro c f
      simp only [pairs,inClass,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,← mul_ite_zero,
        ← Finset.mul_sum]
      rw [Finset.mul_sum _ _ c]
      exact sum_congr rfl fun _ _ => mul_left_comm .. }
  pos := by
    intro f hf
    exact sum_nonneg fun p hp => mul_nonneg (ell_nonneg (band_rough hp).1)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split;exact hf _;exact le_rfl)

end Channel
end Irred33
end
end
