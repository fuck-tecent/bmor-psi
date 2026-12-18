import Mathlib

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Roots.lean -/
section
namespace BealWork.Cover

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {s i z w : K} {n : ℕ}

def phase (s i : K) := (s+i)/2

structure Axis (s i : K) : Prop where
  real_sq : s^2 = 3
  imag_sq : i^2 = -1

structure Point (i : K) (n : ℕ) (z : K) : Prop where
  imag_sq : i^2 = -1
  large : 1 < n
  eqn : z^12 - 2*i*(n:K)*z^6 - 1 = 0

lemma Axis.map (h : Axis s i) (σ : K →+* L) : Axis (σ s) (σ i) := by
  constructor
  · simpa [map_ofNat] using congrArg σ h.real_sq
  · simpa using congrArg σ h.imag_sq

lemma Point.map (h : Point i n z) (σ : K →+* L) : Point (σ i) n (σ z) := by
  refine ⟨by simpa using congrArg σ h.imag_sq,h.large,?_⟩
  simpa [map_ofNat] using congrArg σ h.eqn

lemma imag_ne_zero (h : i^2 = -1) : i ≠ 0 := by rintro rfl; simp at h

lemma Axis.phase_pair (h : Axis s i) : phase s i * phase s (-i) = 1 := by
  unfold phase
  linear_combination h.real_sq / 4 - h.imag_sq / 4

lemma Axis.phase_ne (h : Axis s i) : phase s i ≠ 0 :=
  left_ne_zero_of_mul_eq_one h.phase_pair

lemma Axis.phase_inv (h : Axis s i) : (phase s i)⁻¹ = phase s (-i) :=
  inv_eq_of_mul_eq_one_right h.phase_pair

lemma Axis.phase_cube (h : Axis s i) : phase s i ^ 3 = i := by
  unfold phase
  linear_combination ((s+3*i)/8)*h.real_sq + ((3*s+i)/8)*h.imag_sq

lemma Axis.phase_six (h : Axis s i) : phase s i ^ 6 = -1 := by
  rw [show 6 = 3*2 from rfl,pow_mul,h.phase_cube,h.imag_sq]

lemma Axis.phase_twelve (h : Axis s i) : phase s i ^ 12 = 1 := by
  rw [show 12 = 6*2 from rfl,pow_mul,h.phase_six]
  norm_num

lemma Axis.phase_four_ne (h : Axis s i) : phase s i ^ 4 ≠ 1 := by
  intro he
  rw [show 4 = 3+1 from rfl,pow_succ,h.phase_cube,phase] at he
  have hs : s = -3*i := by
    linear_combination -2*i*he + (s+i)*h.imag_sq
  have ht := h.real_sq
  rw [hs,mul_pow,h.imag_sq] at ht
  norm_num at ht

lemma Axis.phase_primitive (h : Axis s i) : IsPrimitiveRoot (phase s i) 12 := by
  let a := phase s i
  have hn : a^6 ≠ 1 := by dsimp [a]; rw [h.phase_six]; norm_num
  have hf : a^4 ≠ 1 := h.phase_four_ne
  have ht : a^12 = 1 := h.phase_twelve
  apply IsPrimitiveRoot.mk_of_lt a (by decide) ht
  intro j hj hlt h1
  have hdiv : a^(Nat.gcd j 12) = 1 := by
    have hnz : a ≠ 0 := h.phase_ne
    rw [← zpow_natCast,Nat.gcd_eq_gcd_ab,zpow_add₀ hnz,zpow_mul,zpow_mul,
      zpow_natCast,zpow_natCast,h1,ht,one_zpow,one_zpow,one_mul]
  have hd := Nat.gcd_dvd_right j 12
  have hj' := Nat.le_of_dvd hj (Nat.gcd_dvd_left j 12)
  generalize Nat.gcd j 12 = d at hdiv hd hj'
  have h0 : d ≠ 0 := by intro hh; subst d; norm_num at hd
  have hsmall : d ≤ 11 := by omega
  interval_cases d <;> norm_num at hd
  all_goals first
    | exact hf hdiv
    | exact hn hdiv
    | exact hn (by rw [show 6 = 1*6 from rfl,pow_mul,hdiv,one_pow])
    | exact hn (by rw [show 6 = 2*3 from rfl,pow_mul,hdiv,one_pow])
    | exact hn (by rw [show 6 = 3*2 from rfl,pow_mul,hdiv,one_pow])

lemma Point.ne (h : Point i n z) : z ≠ 0 := by
  intro he
  have hq := h.eqn
  simp [he] at hq

lemma Point.twelfth_ne (h : Point i n z) : z^12 ≠ 1 := by
  intro he
  have hq := h.eqn
  have hi := imag_ne_zero h.imag_sq
  have hn : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.large; omega)
  have hz := h.ne
  rw [he] at hq
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) hi) hn) (pow_ne_zero 6 hz))
    (by linear_combination -hq)

lemma Point.add_one_ne (h : Point i n z) : z+1 ≠ 0 := by
  intro he
  apply h.twelfth_ne
  rw [show z = -1 by linear_combination he]
  norm_num

lemma Point.sub_one_ne (h : Point i n z) : z-1 ≠ 0 := by
  intro he
  apply h.twelfth_ne
  rw [sub_eq_zero.mp he,one_pow]

lemma Point.equation (h : Point i n z) : z^6 - (z^6)⁻¹ = 2*i*(n:K) := by
  apply mul_left_cancel₀ (pow_ne_zero 6 h.ne)
  rw [mul_sub,mul_inv_cancel₀ (pow_ne_zero 6 h.ne)]
  linear_combination h.eqn

omit [CharZero K] in
lemma Point.of_eqn (hi : i^2 = -1) (hn : 1 < n) (hz : z ≠ 0)
    (he : z^6 - (z^6)⁻¹ = 2*i*(n:K)) : Point i n z := by
  refine ⟨hi,hn,?_⟩
  have hx := congrArg (fun y => z^6*y) he
  rw [mul_sub,mul_inv_cancel₀ (pow_ne_zero 6 hz)] at hx
  linear_combination hx

lemma Point.invert (h : Point i n z) : Point (-i) n z⁻¹ := by
  refine .of_eqn (by simpa using h.imag_sq) h.large (inv_ne_zero h.ne) ?_
  rw [inv_pow,inv_inv]
  linear_combination -h.equation

lemma Point.other (h : Point i n z) (a : Axis s i) : Point i n (phase s i/z) := by
  refine .of_eqn h.imag_sq h.large (div_ne_zero a.phase_ne h.ne) ?_
  rw [div_pow,a.phase_six,neg_div,one_div,inv_neg,inv_inv]
  linear_combination h.equation

lemma Point.either (h : Point i n z) (g : Point i n w) :
    w^6 = z^6 ∨ w^6 = -1/z^6 := by
  have h1 : (w^6-z^6)*(w^6*z^6+1) = 0 := by
    linear_combination z^6*g.eqn - w^6*h.eqn
  rcases mul_eq_zero.mp h1 with hh|hh
  · exact Or.inl (sub_eq_zero.mp hh)
  right
  apply (eq_div_iff (pow_ne_zero 6 h.ne)).mpr
  linear_combination hh

lemma orbit_of_six (a : Axis s i) (hz : z ≠ 0) (h : w^6 = z^6) :
    ∃ k : ℕ, k < 6 ∧ w = phase s i ^ (2*k) * z := by
  have hp : IsPrimitiveRoot (phase s i ^ 2) 6 :=
    a.phase_primitive.pow (by decide) (by decide)
  have he : (w/z)^6 = 1 := by rw [div_pow,h,div_self (pow_ne_zero 6 hz)]
  obtain ⟨k,hk,hp⟩ := hp.eq_pow_of_pow_eq_one he
  exact ⟨k,hk,by rw [pow_mul,hp,div_mul_cancel₀ _ hz]⟩

theorem Point.orbit (h : Point i n z) (a : Axis s i) (g : Point i n w) :
    (∃ k : ℕ, k < 6 ∧ w = phase s i ^ (2*k) * z) ∨
    (∃ k : ℕ, k < 6 ∧ w = phase s i ^ (2*k+1) * z⁻¹) := by
  rcases h.either g with e|e
  · exact Or.inl (orbit_of_six a h.ne e)
  right
  have he : w^6 = (phase s i/z)^6 := by rw [div_pow,a.phase_six,e]
  obtain ⟨k,hk,hp⟩ := orbit_of_six a (h.other a).ne he
  exact ⟨k,hk,by rw [hp,pow_succ,div_eq_mul_inv,mul_assoc]⟩

omit [CharZero K] in
lemma point_exists [IsAlgClosed K] (i : K) (hi : i^2 = -1) (hn : 1 < n) :
    ∃ z : K, Point i n z := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (1-(n:K)^2) (by decide : 0 < 2)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (i*n+x) (by decide : 0 < 6)
  refine ⟨z,hi,hn,?_⟩
  rw [show 12 = 6*2 from rfl,pow_mul,hz]
  linear_combination hx - (n:K)^2 * hi

end BealWork.Cover
end

/- Targets.lean -/
section
namespace BealWork.Cover

structure BasisRow (A : Type*) where
  x : A
  y : A
  u : A
  v : A

namespace BasisRow
variable {A B : Type*} [CommRing A] [CommRing B]

def det (b : BasisRow A) := b.x*b.v-b.y*b.u
def form (s : A) (b : BasisRow A) := b.x^2-s*b.x*b.y+b.y^2
def rotate (s : A) (b : BasisRow A) : BasisRow A :=
  ⟨b.y,s*b.y-b.x,b.v,s*b.v-b.u⟩

def map (f : A →+* B) (b : BasisRow A) : BasisRow B := ⟨f b.x,f b.y,f b.u,f b.v⟩

lemma rotate_det (s : A) (b : BasisRow A) : (rotate s b).det = b.det := by
  simp only [det,rotate]
  ring

lemma rotate_form (s : A) (b : BasisRow A) : (rotate s b).form s = b.form s := by
  simp only [form,rotate]
  ring

lemma map_rotate (s : A) (f : A →+* B) (b : BasisRow A) :
    (rotate s b).map f = rotate (f s) (b.map f) := by simp [map,rotate]

lemma primitive {b : BasisRow A} (hb : b.det = 1) : IsCoprime b.x b.y :=
  ⟨b.v,-b.u,by unfold det at hb; linear_combination hb⟩

end BasisRow
variable {A B : Type*} [CommRing A] [CommRing B]

def flag (s : A) : ℕ → BasisRow A
  | 0 => ⟨2,s,s,2⟩
  | 1 => ⟨1,s-1,0,1⟩
  | j+2 => (flag s j).rotate s

lemma map_flag (s : A) (f : A →+* B) : ∀ j, (flag s j).map f = flag (f s) j
  | 0 => by simp [flag,BasisRow.map,map_ofNat]
  | 1 => by simp [flag,BasisRow.map]
  | j+2 => by rw [flag,flag,BasisRow.map_rotate,map_flag s f j]

lemma flag_det {s : A} (hs : s^2 = 3) : ∀ j, (flag s j).det = 1
  | 0 => by simp only [flag,BasisRow.det]; linear_combination -hs
  | 1 => by simp [flag,BasisRow.det]
  | j+2 => by rw [flag,BasisRow.rotate_det,flag_det hs j]

lemma flag_form {s : A} (hs : s^2 = 3) :
    ∀ j, (flag s j).form s = 1 ∨ (flag s j).form s = 2-s
  | 0 => by left; simp only [flag,BasisRow.form]; linear_combination -hs
  | 1 => by right; simp only [flag,BasisRow.form]; ring
  | j+2 => by rw [flag,BasisRow.rotate_form]; exact flag_form hs j

lemma flag_form_unit {s : A} (hs : s^2 = 3) (j : ℕ) : IsUnit ((flag s j).form s) := by
  rcases flag_form hs j with e|e
  · rw [e]; exact isUnit_one
  rw [e]
  exact IsUnit.of_mul_eq_one (2+s) (by linear_combination -hs)

variable {K : Type*} [Field K] [CharZero K] {s i : K}

 
def Represents (s i t : K) (b : BasisRow K) : Prop :=
  b.y*(t+1) = b.x*(phase s i*t+phase s (-i))

lemma Axis.phase_sum (_a : Axis s i) : phase s i + phase s (-i) = s := by unfold phase; ring

lemma Axis.evolve (a : Axis s i) {b : BasisRow K} {t : K} (h : Represents s i t b) :
    Represents s i (phase s i ^ 2 * t) (b.rotate s) := by
  let u := phase s i
  let v := phase s (-i)
  have hp : u*v = 1 := a.phase_pair
  change b.y*(t+1) = b.x*(u*t+v) at h
  change (s*b.y-b.x)*(u^2*t+1) = b.y*(u*(u^2*t)+v)
  rw [← show u+v = s from a.phase_sum]
  linear_combination u * h + (b.y*u*t+b.x) * hp

lemma Axis.flag_rep (a : Axis s i) : ∀ j : ℕ, Represents s i (phase s i ^ j) (flag s j)
  | 0 => by simp only [Represents,flag,pow_zero,phase]; ring
  | 1 => by
    simp only [Represents,flag,pow_one,phase]
    linear_combination a.real_sq/4 - a.imag_sq/4
  | j+2 => by
    rw [flag,pow_add,mul_comm]
    exact a.evolve (a.flag_rep j)

theorem Axis.flag_of_root (a : Axis s i) {t : K} (ht : t^12 = 1) :
    ∃ j : ℕ, j < 12 ∧ Represents s i t (flag s j) ∧ (flag s j).det = 1 := by
  obtain ⟨j,hj,rfl⟩ := a.phase_primitive.eq_pow_of_pow_eq_one ht
  exact ⟨j,hj,a.flag_rep j,flag_det a.real_sq j⟩

end BealWork.Cover
end

/- Projective.lean -/
section
namespace BealWork.Cover
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {s i z w : K} {n : ℕ}

def cayley (i z : K) := i*(z-1)/(z+1)
def chart (s i z : K) := (phase s i * z + phase s (-i))/(z+1)

lemma Point.chart_eq (h : Point i n z) (s : K) :
    chart s i z = (s+cayley i z)/2 := by
  have h1 := h.add_one_ne
  unfold chart phase cayley
  field_simp
  ring

lemma Point.cayley_ne (h : Point i n z) : cayley i z ≠ 0 :=
  div_ne_zero (mul_ne_zero (imag_ne_zero h.imag_sq) h.sub_one_ne) h.add_one_ne

lemma Point.cayley_inj (h : Point i n z) (g : Point i n w)
    (he : cayley i z = cayley i w) : z = w := by
  have hi := imag_ne_zero h.imag_sq
  have hl := (div_eq_div_iff h.add_one_ne g.add_one_ne).mp he
  apply mul_left_cancel₀ (show 2*i ≠ 0 from mul_ne_zero (by norm_num) hi)
  linear_combination hl

lemma cayley_map (σ : K →+* L) (i z : K) : σ (cayley i z) = cayley (σ i) (σ z) := by
  simp [cayley]

omit [CharZero K] in
lemma cayley_neg (i z : K) : cayley (-i) z = -cayley i z := by
  simp [cayley,neg_div]

omit [CharZero K] in
lemma cayley_inv (i : K) (hz : z ≠ 0) : cayley i z⁻¹ = -cayley i z := by
  unfold cayley
  by_cases he : z+1 = 0
  · rw [show z = -1 by linear_combination he]
    simp
  have hin : z⁻¹+1 ≠ 0 := by
    intro h
    apply he
    have hx := congrArg (fun q : K => q*z) h
    rw [add_mul,inv_mul_cancel₀ hz,one_mul,zero_mul] at hx
    linear_combination hx
  have he' : 1+z ≠ 0 := by rwa [add_comm]
  field_simp
  ring

lemma cayley_mul (hi : i^2 = -1) (hz : z+1 ≠ 0) (hw : w+1 ≠ 0) :
    cayley i (z*w) = (cayley i z + cayley i w)/(1 - cayley i z*cayley i w) := by
  have num : cayley i z + cayley i w = 2*(i*(z*w-1))/((z+1)*(w+1)) := by
    unfold cayley
    field_simp
    ring
  have den : 1 - cayley i z*cayley i w = 2*(z*w+1)/((z+1)*(w+1)) := by
    unfold cayley
    rw [div_mul_div_comm]
    have he : i*(z-1)*(i*(w-1)) = -((z-1)*(w-1)) := by
      linear_combination ((z-1)*(w-1))*hi
    rw [he]
    field_simp
    ring
  rw [num,den,div_div_div_cancel_right₀ (mul_ne_zero hz hw),mul_div_mul_left _ _ (by norm_num)]
  rfl

lemma Axis.phase_add (h : Axis s i) : phase s i + 1 ≠ 0 := by
  intro he
  have hf := h.phase_four_ne
  rw [show phase s i = -1 by linear_combination he] at hf
  norm_num at hf

lemma Axis.cayley_phase (h : Axis s i) : cayley i (phase s i) = s-2 := by
  apply (div_eq_iff h.phase_add).mpr
  unfold phase
  linear_combination h.imag_sq / 2 - h.real_sq / 2

lemma Axis.rotate_mem (h : Axis s i) {F : IntermediateField ℚ K}
    (hs : s ∈ F) (hc : cayley i z ∈ F) (hz : z^12 ≠ 1) (k : ℕ) :
    cayley i (phase s i ^ k * z) ∈ F := by
  induction k with
  | zero => simpa using hc
  | succ j ih =>
    have hw : phase s i ^ j * z + 1 ≠ 0 := by
      intro he
      have he' : (phase s i ^ j * z)^12 = 1 := by
        rw [show phase s i ^ j * z = -1 by linear_combination he]
        norm_num
      rw [mul_pow,← pow_mul,mul_comm j 12,pow_mul,h.phase_twelve,one_pow,one_mul] at he'
      exact hz he'
    rw [pow_succ',mul_assoc,cayley_mul h.imag_sq h.phase_add hw,h.cayley_phase]
    have hm := F.sub_mem hs (show (2:K) ∈ F by norm_num)
    exact F.div_mem (F.add_mem hm ih) (F.sub_mem F.one_mem (F.mul_mem hm ih))

lemma Point.cayley_mem (h : Point i n z) (a : Axis s i) {F : IntermediateField ℚ K}
    (hs : s ∈ F) (hc : cayley i z ∈ F) (g : Point i n w) :
    cayley i w ∈ F := by
  rcases h.orbit a g with ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩
  · exact a.rotate_mem hs hc h.twelfth_ne _
  · apply a.rotate_mem hs _ h.invert.twelfth_ne
    rw [cayley_inv i h.ne]
    exact F.neg_mem hc

lemma Point.conjugate (h : Point i n z) (σ : K →+* L) {j : L} (hj : j^2 = -1) :
    ∃ y : L, Point j n y ∧ σ (cayley i z) = cayley j y := by
  have g := h.map σ
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans g.imag_sq.symm) with he|he
  · subst j; exact ⟨_,g,cayley_map σ i z⟩
  · subst j
    refine ⟨_,g.invert,?_⟩
    rw [cayley_map,cayley_neg,cayley_inv _ g.ne,neg_neg]

end BealWork.Cover
end

/- Twelve.lean -/
section
namespace BealWork.Cover
variable {K : Type*} [Field K] [CharZero K] {s i z : K} {n : ℕ}

abbrev Index := Bool × Fin 6

def turn (s i : K) (k : Fin 6) : K := (phase s i ^ 2) ^ (k:ℕ)

def rootAt (s i z : K) (j : Index) :=
  turn s i j.2 * (if j.1 then phase s i/z else z)

lemma Axis.turn_pow (a : Axis s i) (k : Fin 6) : turn s i k ^ 6 = 1 := by
  rw [turn,← pow_mul,mul_comm (k:ℕ) 6,pow_mul,← pow_mul (phase s i) 2 6,
    show 2*6 = 12 from rfl,a.phase_twelve,one_pow]

lemma Axis.turn_inj (a : Axis s i) : Function.Injective (turn s i) := by
  have hp : IsPrimitiveRoot (phase s i ^ 2) 6 :=
    a.phase_primitive.pow (by decide) (by decide)
  intro k l e
  exact Fin.ext (hp.pow_inj k.isLt l.isLt e)

lemma Point.turn (h : Point i n z) (a : Axis s i) (k : Fin 6) :
    Point i n (Cover.turn s i k * z) := by
  refine ⟨h.imag_sq,h.large,?_⟩
  rw [show 12 = 6*2 from rfl,pow_mul,mul_pow,a.turn_pow,one_mul,← pow_mul]
  exact h.eqn

lemma Point.branch_sep (h : Point i n z) (a : Axis s i) :
    (phase s i/z)^6 ≠ z^6 := by
  rw [div_pow,a.phase_six]
  intro e
  have h0 : z^6 ≠ 0 := pow_ne_zero _ h.ne
  have he : -(z^6)⁻¹ = z^6 := by simpa [div_eq_mul_inv] using e
  have ht : z^6 = i*(n:K) := by linear_combination h.equation / 2 - he / 2
  have hm := (div_eq_iff h0).mp e
  rw [ht,← sq,mul_pow,h.imag_sq] at hm
  have hx : (n:K)^2 = 1 := by linear_combination hm
  have hn : n^2 = 1 := by exact_mod_cast hx
  have := h.large
  nlinarith

lemma Point.enumerated (h : Point i n z) (a : Axis s i) (j : Index) :
    Point i n (rootAt s i z j) := by
  unfold rootAt
  apply Point.turn _ a
  split
  · exact h.other a
  exact h

lemma Point.rootAt_inj (h : Point i n z) (a : Axis s i) :
    Function.Injective (rootAt s i z) := by
  have he (k : Fin 6) (t : K) : (Cover.turn s i k * t)^6 = t^6 := by
    rw [mul_pow,a.turn_pow,one_mul]
  rintro ⟨b,k⟩ ⟨d,l⟩ eq
  cases b <;> cases d <;> simp only [rootAt,Bool.false_eq_true,ite_false,ite_true] at eq
  · rw [a.turn_inj (mul_right_cancel₀ h.ne eq)]
  · have ht := congrArg (fun x : K => x^6) eq
    rw [he,he] at ht
    exact (h.branch_sep a ht.symm).elim
  · have ht := congrArg (fun x : K => x^6) eq
    rw [he,he] at ht
    exact (h.branch_sep a ht).elim
  · rw [a.turn_inj (mul_right_cancel₀ (h.other a).ne eq)]

lemma Point.onto (h : Point i n z) (a : Axis s i) {w : K} (hw : Point i n w) :
    ∃ j : Index, rootAt s i z j = w := by
  rcases h.orbit a hw with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
  · exact ⟨⟨false,⟨k,hk⟩⟩,by simp only [rootAt,Cover.turn,Bool.false_eq_true,ite_false,pow_mul,he]⟩
  · refine ⟨⟨true,⟨k,hk⟩⟩,?_⟩
    simp only [rootAt,Cover.turn,ite_true,pow_mul,he,pow_succ,div_eq_mul_inv,mul_assoc]

noncomputable def Point.equiv (h : Point i n z) (a : Axis s i) : Index ≃ {w : K // Point i n w} :=
  Equiv.ofBijective (fun j => ⟨rootAt s i z j,h.enumerated a j⟩)
    ⟨fun _ _ he => h.rootAt_inj a (congrArg Subtype.val he),by
      rintro ⟨w,hw⟩
      obtain ⟨j,hj⟩ := h.onto a hw
      exact ⟨j,Subtype.ext hj⟩⟩

theorem Point.card (h : Point i n z) (a : Axis s i) :
    Nat.card {w : K // Point i n w} = 12 := by
  rw [← Nat.card_congr (h.equiv a),Nat.card_eq_fintype_card]
  decide

end BealWork.Cover
end

/- Free.lean -/
section
namespace BealWork.Cover

theorem card_dvd_of_free {G X : Type*} [Group G] [Finite G] [Finite X]
    (f : G → X → X) (one : ∀ x, f 1 x = x) (mul : ∀ g h x, f (g*h) x = f g (f h x))
    (free : ∀ x, Function.Injective (fun g => f g x)) :
    Nat.card G ∣ Nat.card X := by
  classical
  let : MulAction G X := {smul := f, one_smul := one, mul_smul := mul}
  let : Fintype G := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  let e (x : X) : G ≃ MulAction.orbit G x :=
    Equiv.ofBijective (fun g => ⟨g • x,g,rfl⟩)
      ⟨(fun _ _ he => free x (congrArg Subtype.val he)),by
        rintro ⟨_,g,rfl⟩
        exact ⟨g,rfl⟩⟩
  let : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofFinite _
  let (x : X) : Fintype (MulAction.orbit G x) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_congr (MulAction.selfEquivSigmaOrbits G X),Fintype.card_sigma]
  apply Finset.dvd_sum
  intro x _
  rw [Fintype.card_congr (e _).symm]

end BealWork.Cover
end
