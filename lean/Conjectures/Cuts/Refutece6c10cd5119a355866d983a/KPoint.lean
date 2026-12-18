import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KUnit

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
open Ideal

variable {x y z : M} {a b : O} {P : Place} {D : Prop}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Good (P : Place) (x : M) := (3:ℤ)∣P.ord x

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Good.of_U (h : P.U x) : Good P x := by unfold Good;rw [h.v.ord];exact dvd_zero _
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Good.cube (P : Place) (hx : x≠0) : Good P (x^3) := by
  unfold Good;rw [((P.val hx).pow 3).ord];exact ⟨_,rfl⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Good.mul (h : Good P x) (g : Good P y) (hx : x≠0) (hy : y≠0) : Good P (x*y) := by
  unfold Good;rw [((P.val hx).mul (P.val hy)).ord];exact dvd_add h g
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Good.remove (h : Good P (x*y)) (g : Good P y) (hx : x≠0) (hy : y≠0) : Good P x := by
  unfold Good at *
  rw [((P.val hx).mul (P.val hy)).ord] at h
  simpa using dvd_sub h g

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Exc (D : Prop) (P : Place) :=
  P.gen∣p ∨ P.gen∣q ∨ P.gen∣r ∨ (D ∧ P.gen∣L)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Supp (D : Prop) (x : M) := ∀ P : Place, ¬Exc D P → Good P x
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Built (D : Prop) (x : M) :=
  ∃ (a : Trio) (i j k l : ℕ), (¬D → l=0) ∧
    Cb x (combo a * p₀^i * π₁^j * π₂^k * ρ^l)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Supp.mul (h : Supp D x) (g : Supp D y) (hx : x≠0) (hy : y≠0) : Supp D (x*y) :=
  fun P hp => (h P hp).mul (g P hp) hx hy
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Supp.remove (h : Supp D (x*y)) (g : Supp D y) (hx : x≠0) (hy : y≠0) : Supp D x :=
  fun P hp => (h P hp).remove (g P hp) hx hy
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma supp_cube (D : Prop) (hx : x≠0) : Supp D (x^3) := fun P _ => Good.cube P hx
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma supp_generator (h : a=p ∨ a=q ∨ a=r ∨ (D ∧ a=L)) : Supp D (inc a) := by
  intro P he
  apply Good.of_U
  apply Place.u_inc
  intro d
  apply he
  rcases h with rfl|rfl|rfl|⟨h,rfl⟩
  · exact .inl d
  · exact .inr (.inl d)
  · exact .inr (.inr (.inl d))
  · exact .inr (.inr (.inr ⟨h,d⟩))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cb.of_eq (h : x=y) : Cb x y := h ▸ Cb.refl x
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Built.times (h : Built D x) (g : y=p₀ ∨ y=π₁ ∨ y=π₂ ∨ (D ∧ y=ρ)) :
    Built D (x*y) := by
  obtain ⟨a,i,j,k,l,u,r⟩ := h
  have h' := r.times y
  rcases g with rfl|rfl|rfl|⟨d,rfl⟩
  · refine ⟨a,i+1,j,k,l,u,h'.trans ?_⟩
    rw [pow_succ];apply Cb.of_eq;ring
  · refine ⟨a,i,j+1,k,l,u,h'.trans ?_⟩
    rw [pow_succ];apply Cb.of_eq;ring
  · refine ⟨a,i,j,k+1,l,u,h'.trans ?_⟩
    rw [pow_succ];apply Cb.of_eq;ring
  · refine ⟨a,i,j,k,l+1,fun ne => (ne d).elim,h'.trans ?_⟩
    rw [pow_succ];apply Cb.of_eq;ring
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Built.cb (h : Built D x) (e : Cb y x) : Built D y := by
  obtain ⟨a,i,j,k,l,u,r⟩ := h
  exact ⟨a,i,j,k,l,u,e.trans r⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma norm_lt (nz : a*b≠0) (nb : ¬IsUnit b) : absNorm (sp a)<absNorm (sp (a*b)) := by
  have ha : absNorm (sp a)≠0 := by
    rw [ne_eq,absNorm_eq_zero_iff,sp,span_singleton_eq_bot];exact left_ne_zero_of_mul nz
  have hb : absNorm (sp b)≠0 := by
    rw [ne_eq,absNorm_eq_zero_iff,sp,span_singleton_eq_bot];exact right_ne_zero_of_mul nz
  have hu : absNorm (sp b)≠1 := by
    rwa [ne_eq,absNorm_eq_one_iff,sp,span_singleton_eq_top]
  unfold sp at *
  rw [←span_singleton_mul_span_singleton,map_mul]
  have := Nat.mul_le_mul_left (absNorm (Ideal.span {a})) (show 2≤absNorm (Ideal.span {b}) by omega)
  omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma build_integral (ha : a≠0) (h : Supp D (inc a)) : Built D (inc a) := by
  induction u : absNorm (sp a) using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases un : IsUnit a
    · obtain ⟨z,hz⟩ := classify_unit un.unit
      rw [un.unit_spec] at hz
      exact ⟨z,0,0,0,0,fun _ => rfl,by simpa using hz⟩
    have go (b : O) (nb : ¬IsUnit b) (d : b∣a) (sb : Supp D (inc b))
        (w : ∀ x, Built D x → Built D (x*inc b)) : Built D (inc a) := by
      obtain ⟨c,r⟩ := d
      rw [mul_comm] at r
      rw [r] at ha u
      rw [r,map_mul] at h ⊢
      have nz := left_ne_zero_of_mul ha
      have g := h.remove sb (inc_nz nz) (inc_nz (right_ne_zero_of_mul ha))
      exact w _ (ih _ ((norm_lt ha nb).trans_eq u) nz g rfl)
    obtain ⟨d,hd,da⟩ := WfDvdMonoid.exists_irreducible_factor un ha
    let P : Place := ⟨d,hd.prime⟩
    have part {b : O} (hb : Prime b) (d : P.gen∣b) : b∣a :=
      ((P.pr.dvd_prime_iff_associated hb).mp d).symm.dvd.trans da
    by_cases bad : Exc D P
    · rcases bad with e|e|e|⟨l,e⟩
      · exact go p primep.not_isUnit (part primep e) (supp_generator (.inl rfl))
          (fun _ g => g.times (.inl rfl))
      · exact go q primeq.not_isUnit (part primeq e) (supp_generator (.inr (.inl rfl)))
          (fun _ g => g.times (.inr (.inl rfl)))
      · exact go r primer.not_isUnit (part primer e) (supp_generator (.inr (.inr (.inl rfl))))
          (fun _ g => g.times (.inr (.inr (.inl rfl))))
      · exact go L primeL.not_isUnit (part primeL e) (supp_generator (.inr (.inr (.inr ⟨l,rfl⟩))))
          (fun _ g => g.times (.inr (.inr (.inr ⟨l,rfl⟩))))
    have dv : (3:ℤ)∣P.ord (inc a) := h P bad
    have l := ((P.dv (a:=a)).mpr da).le (inc_nz ha)
    have three : (3:ℤ)≤P.ord (inc a) := by omega
    have de : d^3 ∣ a := Place.G.int_dvd 3 ((P.val (inc_nz ha)).g.mono three)
    apply go (d^3) (by simp [hd.not_isUnit]) de
    · rw [map_pow];exact supp_cube D (inc_nz hd.ne_zero)
    · intro x g;rw [map_pow];exact g.cb (Cb.drop (inc_nz hd.ne_zero) x)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem build (hx : x≠0) (h : Supp D x) : Built D x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective O x
  have v := inc_nz (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  change inc a/inc b=x at e
  have k : x*inc b^3=inc (a*b^2) := by rw [←e,map_mul,map_pow];field_simp
  have s := h.mul (supp_cube D v) hx (pow_ne_zero _ v)
  rw [k] at s
  have nz : a*b^2≠0 := by
    have u := mul_ne_zero hx (pow_ne_zero 3 v)
    rw [k,ne_eq,inc_iff] at u;exact u
  exact (build_integral nz s).cb (by rw [←k];exact (Cb.drop v x).symm)

end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Eeq (x y : M) := y^2=x^3+(3*x+1)^2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Deq (x y : M) := y^2=x^3+(w*(3*x-9))^2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def al (x y : M) := y+(3*x+1)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def be (x y : M) := y+w*(3*x-9)

variable {P : Place} {x y A B z u v : M} {k n m : ℤ} {D : Prop}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma good_lesser (c : P.U 2) (a : P.Reg A) (b : P.U B)
    (s : P.V x k) (e : u-v=2*(A*x+B))
    (h : P.V u n) (g : P.V v m) (l : n< m) (p : n+m=3*k) : n=0 := by
  have d := h.sub g.g l
  rw [e] at d
  by_cases r : 0<k
  · have j := b.v.add' (a.mul_g s.g) r
    exact d.unq (j.Umul c)
  have z := (a.mul_g s.g).add (b.reg.g.mono (by omega))
  have o := d.le (c.reg.mul_g z)
  omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma both_good (c : P.U 2) (a : P.Reg A) (b : P.U B) (hx : x≠0)
    (e : u-v=2*(A*x+B)) (p : u*v=x^3) : Good P u := by
  have hn : u*v≠0 := by rw [p];exact pow_ne_zero _ hx
  have i := P.val (left_ne_zero_of_mul hn)
  have j := P.val (right_ne_zero_of_mul hn)
  have d := P.val hx
  have k := i.mul j
  rw [p] at k
  have eq : P.ord u + P.ord v=3*P.ord x := k.unq (d.pow 3)
  unfold Good
  rcases lt_trichotomy (P.ord u) (P.ord v) with h|h|h
  · rw [good_lesser c a b d e i j h eq];exact dvd_zero _
  · omega
  · have r : v-u=2*((-A)*x+ -B) := by rw [←neg_sub,e];ring
    have z := good_lesser c a.neg b.neg d r j i h (by omega)
    omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem outside (e : ¬Exc D P) : P.U 2 := by
  have h₀ : P.U p₀ := Place.u_inc (a:=p) (fun s => e (.inl s))
  have h₁ : P.U π₁ := Place.u_inc (a:=q) (fun s => e (.inr (.inl s)))
  have h₂ : P.U π₂ := Place.u_inc (a:=r) (fun s => e (.inr (.inr (.inl s))))
  have u := ((h₀.mul h₁).mul h₂).div (unitf P)
  rwa [two,mul_div_cancel_right₀ _ fne] at u

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Eeq.prod (h : Eeq x y) : al x y*(y-(3*x+1))=x^3 := by
  rw [al,←sq_sub_sq,h];ring
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deq.prod (h : Deq x y) : be x y*(y-w*(3*x-9))=x^3 := by
  rw [be,←sq_sub_sq,h];ring
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Eeq.nz (h : Eeq x y) (hx : x≠0) : al x y≠0 :=
  left_ne_zero_of_mul (by rw [h.prod];exact pow_ne_zero _ hx : al x y*(y-(3*x+1))≠0)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deq.nz (h : Deq x y) (hx : x≠0) : be x y≠0 :=
  left_ne_zero_of_mul (by rw [h.prod];exact pow_ne_zero _ hx : be x y*(y-w*(3*x-9))≠0)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Eeq.built (h : Eeq x y) (hx : x≠0) : Built False (al x y) := by
  apply build (h.nz hx)
  intro P d
  exact both_good (outside d) (A:=3) (by simpa using P.rn 3) P.u1 hx (by unfold al;ring) h.prod

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deq.built (h : Deq x y) (hx : x≠0) : Built True (be x y) := by
  apply build (h.nz hx)
  intro P d
  have a : P.U ρ := Place.u_inc (a:=L) (fun s => d (.inr (.inr (.inr ⟨trivial,s⟩))))
  have b : P.U 3 := by simpa only [ρ6,neg_neg] using (a.pow 6).neg
  have c : P.U w := a.pow 3
  have g : P.U (-9*w) := by simpa [show (3:M)^2=9 by ring] using ((b.pow 2).neg.mul c)
  exact both_good (outside d) (A:=3*w) (b.mul c).reg g hx (by unfold be;ring) h.prod

end Next672.K6
end

end
