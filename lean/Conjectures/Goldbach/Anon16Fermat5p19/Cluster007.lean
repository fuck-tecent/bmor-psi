import Mathlib.Tactic
import Mathlib.Algebra.Ring.GeomSum
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster004

section
namespace F519Profile
open Polynomial
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def Perturb (φ : R →+* S) (k n i : ℕ) (f g : R[X]) : Prop :=
  ∃ E : R[X], f = g + 2^k * E ∧ E.map φ ≠ 0 ∧ (E.map φ).natDegree + i = n

def Full (φ : R →+* S) (n : ℕ) (g : R[X]) : Prop :=
  g.map φ ≠ 0 ∧ (g.map φ).natDegree = n

variable {φ : R →+* S} {k n m i : ℕ} {f g t : R[X]}

theorem two_poly (ht : (2:S)=0) : (2:S[X]) = 0 := by
  rw [← map_ofNat (C : S →+* S[X]) 2,ht,map_zero]

theorem Perturb.eq_mod (h : Perturb φ k n i f g) (hk : 0 < k) (ht : (2:S)=0) :
    f.map φ = g.map φ := by
  obtain ⟨E,he,_,_⟩ := h
  rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
    two_poly ht,zero_pow hk.ne',zero_mul,add_zero]

theorem Full.left (h : Full φ n g) (he : Perturb φ k n i f g) (hk : 0 < k) (ht : (2:S)=0) :
    Full φ n f := by
  unfold Full;rw [he.eq_mod hk ht];exact h

section
variable [IsDomain S]

theorem Full.pow (h : Full φ n g) (r : ℕ) : Full φ (n*r) (g^r) := by
  unfold Full
  rw [Polynomial.map_pow,natDegree_pow,h.2,mul_comm r n]
  exact ⟨pow_ne_zero _ h.1,rfl⟩

theorem Full.mul (h : Full φ n g) (ht : Full φ m t) : Full φ (n+m) (g*t) := by
  unfold Full
  rw [Polynomial.map_mul,natDegree_mul h.1 ht.1,h.2,ht.2]
  exact ⟨mul_ne_zero h.1 ht.1,rfl⟩

theorem Perturb.mul_right (h : Perturb φ k n i f g) (ht : Full φ m t) :
    Perturb φ k (n+m) i (f*t) (g*t) := by
  obtain ⟨E,he,hE,hd⟩ := h
  refine ⟨E*t,by rw [he];ring,?_,?_⟩
  · rw [Polynomial.map_mul];exact mul_ne_zero hE ht.1
  · rw [Polynomial.map_mul,natDegree_mul hE ht.1,ht.2];omega

theorem Perturb.mul_left (h : Perturb φ k n i f g) (ht : Full φ m t) :
    Perturb φ k (m+n) i (t*f) (t*g) := by
  rw [add_comm,mul_comm t f,mul_comm t g];exact h.mul_right ht

theorem Perturb.odd_pow (h : Perturb φ k n i f g) (hf : Full φ n g)
    (hk : 0 < k) (ht : (2:S)=0) {r : ℕ} (hr : Odd r) :
    Perturb φ k (n*r) i (f^r) (g^r) := by
  have hfg := h.eq_mod hk ht
  obtain ⟨E,he,hE,hd⟩ := h
  let T := ∑ j ∈ Finset.range r, f^j*g^(r-1-j)
  have hm : T.map φ = (g.map φ)^(r-1) := by
    change mapRingHom φ (∑ j ∈ Finset.range r, f^j*g^(r-1-j)) = _
    rw [map_sum]
    simp only [map_mul,map_pow,show mapRingHom φ f = f.map φ from rfl,show mapRingHom φ g = g.map φ from rfl,hfg]
    rw [geom_sum₂_self]
    obtain ⟨s,rfl⟩ := hr
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_poly ht,zero_mul,zero_add,Nat.cast_one,one_mul]
  refine ⟨E*T,?_,?_,?_⟩
  · rw [← sub_eq_iff_eq_add',← mul_assoc,← sub_eq_iff_eq_add'.mpr he]
    exact (Commute.all f g).mul_geom_sum₂ r |>.symm
  · rw [Polynomial.map_mul,hm];exact mul_ne_zero hE (pow_ne_zero _ hf.1)
  · rw [Polynomial.map_mul,hm,natDegree_mul hE (pow_ne_zero _ hf.1),natDegree_pow,hf.2]
    have hp : 0 < r := hr.pos
    rw [Nat.sub_mul,one_mul,mul_comm r n]
    have hi := Nat.le_mul_of_pos_right n hp
    omega

theorem Perturb.square (h : Perturb φ k n i f g) (hf : Full φ n g)
    (hk : 0 < k) (hi : 0 < i) :
    Perturb φ (k+1) (n*2) i (f^2) (g^2) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨E,he,hE,hd⟩ := h
  have he' : (g*E+(2:R[X])^s*E^2).map φ ≠ 0 ∧
      ((g*E+(2:R[X])^s*E^2).map φ).natDegree+i = n*2 := by
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
      Polynomial.map_ofNat]
    have ht : ((2:S[X])^s*(E.map φ)^2).natDegree < (g.map φ * E.map φ).natDegree := by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_pow,natDegree_pow,natDegree_mul hf.1 hE,hf.2,
        ← map_ofNat (C : S →+* S[X]) 2,natDegree_C,mul_zero];omega
    have hd' := natDegree_add_eq_left_of_natDegree_lt ht
    rw [natDegree_mul hf.1 hE,hf.2] at hd'
    exact ⟨ne_zero_of_natDegree_gt (show 0 < _ by omega),by omega⟩
  refine ⟨g*E+2^s*E^2,?_,he'⟩
  rw [he,pow_succ (2:R[X]) (s+1),pow_succ (2:R[X]) s];ring

theorem Perturb.pow_two (h : Perturb φ k n i f g) (hf : Full φ n g)
    (hk : 0 < k) (hi : 0 < i) (r : ℕ) :
    Perturb φ (k+r) (n*2^r) i (f^(2^r)) (g^(2^r)) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,← mul_assoc,← Nat.add_assoc]
    exact ih.square (hf.pow _) (by omega) hi

end

end
end F519Profile
end

section
namespace F519Profile
open Polynomial F519BoundedPole
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
variable {k n m i j : ℕ} {f g t : R[X]}

def TopAgree (k n : ℕ) (f g : R[X]) : Prop :=
  ∀ j : ℕ, n ≤ j+9 → (2:R)^(k+1) ∣ f.coeff j - g.coeff j

theorem TopAgree.symm (h : TopAgree k n f g) : TopAgree k n g f := by
  intro j hj;rw [← neg_sub];exact dvd_neg.mpr (h j hj)

theorem TopAgree.trans (h : TopAgree k n f g) (h' : TopAgree k n g t) :
    TopAgree k n f t := by
  intro j hj
  simpa only [sub_add_sub_cancel] using dvd_add (h j hj) (h' j hj)

theorem top_of_deep {r : ℕ} (hr : k < r) {e : R[X]} (he : f = g + 2^r*e) :
    TopAgree k n f g := by
  intro j _
  rw [he,coeff_add,add_sub_cancel_left,← map_ofNat (C:R →+* R[X]) 2,
    ← map_pow,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _

theorem top_of_perturb {r : ℕ} (hr : k < r) (h : Perturb φ r n i f g) :
    TopAgree k n f g := by
  obtain ⟨e,he,_,_⟩ := h
  exact top_of_deep hr he

theorem norm_linear_top (a b u v P : R[X]) (hab : Bounded n a b) (huv : Bounded n u v)
    (hk : 0 < k) :
    TopAgree k n (normPoly P 1953125 (a+2^k*u) (b+2^k*v)) (normPoly P 1953125 a b) := by
  let l := 2^(k-1)*normPoly P 1953125 u v + a*u - P*b*v
  have he : normPoly P 1953125 (a+2^k*u) (b+2^k*v)-normPoly P 1953125 a b =
      2^(k+1)*l - 1953125 * 2^k * (a*v+u*b) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [l,normPoly,show r.succ-1=r by omega,pow_succ]
    ring
  intro j hj
  have hz : (a*v+u*b).coeff j = 0 := by
    have ht : Weight 19 (n+n) (a*v+u*b) := add_weight (mul_weight hab.1 huv.2) (mul_weight huv.1 hab.2)
    rcases ht with ht|ht
    · rw [ht,coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← coeff_sub,he,coeff_sub,← map_ofNat (C:R →+* R[X]) 1953125,← map_ofNat (C:R →+* R[X]) 2,
    ← map_pow,← map_pow,← map_mul,coeff_C_mul,coeff_C_mul,hz,mul_zero,sub_zero]
  exact dvd_mul_right _ _

section
variable [IsDomain R] [CharZero R]

theorem bounded_diff {a b c d u v : R[X]} (hab : Bounded n a b) (hcd : Bounded n c d)
    (hc : c = a+2^k*u) (hd : d = b+2^k*v) : Bounded n u v := by
  have step {x y z : R[X]} {r : ℕ} (hx : Weight r n x) (hy : Weight r n y)
      (hz : y=x+2^k*z) : Weight r n z := by
    have hh := add_weight hy (neg_weight hx)
    rw [hz,add_comm x,add_assoc,add_neg_cancel,add_zero,← map_ofNat (C:R →+* R[X]) 2,
      ← map_pow] at hh
    have hn := pow_ne_zero k (by norm_num : (2:R) ≠ 0)
    rcases hh with he|he
    · exact Or.inl ((mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr hn))
    · rw [natDegree_C_mul hn] at he;exact Or.inr he
  exact ⟨step hab.1 hcd.1 hc,step hab.2 hcd.2 hd⟩

theorem top_from_bounds {a b c d u v P q W : R[X]} (hab : Bounded n a b) (hcd : Bounded n c d)
    (hc : c = a+2^k*u) (hd : d = b+2^k*v)
    (hq : normPoly P 1953125 c d = q+2^(k+1)*W) (hk : 0 < k) :
    TopAgree k n q (normPoly P 1953125 a b) := by
  have huv := bounded_diff hab hcd hc hd
  exact (top_of_deep (k:=k) (by omega) hq).symm.trans
    (by rw [hc,hd]; exact norm_linear_top a b u v P hab huv hk)

theorem TopAgree.eq_residual {u v : R[X]} (h : TopAgree k n (g+2^k*u) (g+2^k*v))
    (ht : (2:S)=0) (j : ℕ) (hj : n ≤ j+9) :
    (u.map φ).coeff j = (v.map φ).coeff j := by
  have hh := h j hj
  rw [coeff_add,coeff_add,add_sub_add_left_eq_sub,← map_ofNat (C:R →+* R[X]) 2,
    ← map_pow,coeff_C_mul,coeff_C_mul,← mul_sub,pow_succ] at hh
  have hd : (2:R) ∣ u.coeff j - v.coeff j :=
    (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num : (2:R) ≠ 0))).mp hh
  obtain ⟨z,hz⟩ := hd
  rw [coeff_map,coeff_map,← sub_eq_zero,← map_sub,hz,map_mul,map_ofNat,ht,zero_mul]

theorem Perturb.no_top (h : Perturb φ k n i f g) (hi : i ≤ 9) (ht : (2:S) = 0) :
    ¬ TopAgree k n f g := by
  obtain ⟨u,rfl,hu,hd⟩ := h
  intro ha
  have he : TopAgree k n (g+2^k*u) (g+2^k*0) := by simpa using ha
  have hz := TopAgree.eq_residual (φ:=φ) he ht (u.map φ).natDegree (by omega)
  rw [Polynomial.map_zero,coeff_zero,← leadingCoeff,leadingCoeff_eq_zero] at hz
  exact hu hz

theorem Perturb.separate (h : Perturb φ k n i f g) (h' : Perturb φ k n j t g)
    (hi : i ≤ 9) (hij : i < j) (ht : (2:S) = 0) :
    ¬ TopAgree k n f t := by
  obtain ⟨u,rfl,hu,hdu⟩ := h
  obtain ⟨v,rfl,hv,hdv⟩ := h'
  intro ha
  have hz := TopAgree.eq_residual (φ:=φ) ha ht (u.map φ).natDegree (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (show (v.map φ).natDegree < _ by omega),
    ← leadingCoeff,leadingCoeff_eq_zero] at hz
  exact hu hz

theorem Perturb.separate_min (h : Perturb φ k n i f g) (h' : Perturb φ m n j t g)
    (hi : i ≤ 9) (hj : j ≤ 9) (hij : i ≠ j) (ht : (2:S) = 0) :
    ¬ TopAgree (min k m) n f t := by
  rcases lt_trichotomy k m with hm|rfl|hm
  · rw [min_eq_left hm.le]
    exact fun ha => h.no_top hi ht (ha.trans (top_of_perturb hm h'))
  · rw [min_self]
    rcases lt_or_gt_of_ne hij with he|he
    · exact h.separate h' hi he ht
    · exact fun ha => h'.separate h hj he ht ha.symm
  · rw [min_eq_right hm.le]
    exact fun ha => h'.no_top hj ht (ha.symm.trans (top_of_perturb hm h))

end

end
end F519Profile
end

section
namespace F519Half.LocalTwo
open Polynomial F519Half.GoodTwo F519Half.Overlap F519BoundedPole
noncomputable section

theorem fiber_unit {w : Fiber} (hu : IsUnit w) : w = 1 := by
  have hn := natDegree_eq_zero_of_isUnit (hu.map QuadraticAlgebra.norm)
  obtain ⟨hr,hi⟩ := (fiberBounds w 0).mp hn.le
  have hi' : w.im = 0 := hi.resolve_right (by omega)
  have hd : w.re.natDegree = 0 := by
    rcases hr with h|h
    · rw [h,natDegree_zero]
    · omega
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd
  have hc' : c ≠ 0 := by
    intro e
    apply hu.ne_zero
    apply QuadraticAlgebra.ext
    · change w.re = 0
      rw [←hc,e,map_zero]
    · exact hi'
  have hone : c = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc'
  apply QuadraticAlgebra.ext
  · change w.re = 1
    rw [←hc,hone,map_one]
  · exact hi'

end
end F519Half.LocalTwo
end
