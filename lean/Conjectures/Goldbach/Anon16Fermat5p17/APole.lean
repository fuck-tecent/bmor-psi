import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic
import Mathlib.Algebra.Ring.GeomSum
import Conjectures.Goldbach.Anon16Fermat5p17.AValuation
import Mathlib.Algebra.Polynomial.Lifts

section
/- Adapted from Anon16Fermat5p11.Part006 by bangbangcow. -/
namespace F517BoundedPole

open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

def Weight (i n : ℕ) (A : R[X]) : Prop := A = 0 ∨ 2*A.natDegree+i ≤ n

def Bounded (n : ℕ) (A B : R[X]) : Prop := Weight 0 n A ∧ Weight 17 n B

theorem add_weight {i n : ℕ} {a b : R[X]} (ha : Weight i n a) (hb : Weight i n b) :
    Weight i n (a+b) := by
  rcases ha with (rfl|ha)
  · simpa using hb
  rcases hb with (rfl|hb)
  · simpa [Weight] using (Or.inr ha : Weight i n a)
  right
  have hh := natDegree_add_le a b
  rcases le_total a.natDegree b.natDegree with h | h
  · rw [max_eq_right h] at hh; omega
  · rw [max_eq_left h] at hh; omega

theorem neg_weight {i n : ℕ} {a : R[X]} (ha : Weight i n a) : Weight i n (-a) := by
  rcases ha with (rfl|ha)
  · left; exact neg_zero
  · right; rwa [natDegree_neg]

theorem mul_weight {i j m n : ℕ} {a b : R[X]} (ha : Weight i m a) (hb : Weight j n b) :
    Weight (i+j) (m+n) (a*b) := by
  rcases ha with (rfl|ha)
  · left; exact zero_mul _
  rcases hb with (rfl|hb)
  · left; exact mul_zero _
  right
  have hh := natDegree_mul_le (p := a) (q := b)
  omega

theorem weaker_weight {i j m n : ℕ} {a : R[X]}
    (h : Weight i m a) (hk : j + m ≤ i + n) : Weight j n a := by
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem multiply_bounded {m n : ℕ} {a b c d f h : R[X]}
    (hf : f.natDegree ≤ 17) (hh : h.natDegree ≤ 8)
    (hu : Bounded m a b) (hv : Bounded n c d) :
    Bounded (m+n) (a*c+b*d*f) (a*d+b*c-b*d*h) := by
  have hac := mul_weight hu.1 hv.1
  have had := mul_weight hu.1 hv.2
  have hbc := mul_weight hu.2 hv.1
  have hbd := mul_weight hu.2 hv.2
  have hbdF : Weight 0 34 f := Or.inr (by omega)
  have hbdH : Weight 0 17 h := Or.inr (by omega)
  refine ⟨add_weight hac (weaker_weight (mul_weight hbd hbdF) (by omega)), ?_⟩
  rw [sub_eq_add_neg]
  exact add_weight (add_weight had hbc) (neg_weight (weaker_weight (mul_weight hbd hbdH) (by omega)))

section Division
variable [Nontrivial R]

theorem monic_div_bound {i n : ℕ} {a b : R[X]} (hb : b.Monic)
    (ha : Weight i n a) : Weight i (n-2*b.natDegree) (a /ₘ b) := by
  by_cases h : a /ₘ b = 0
  · exact Or.inl h
  have hd : b.degree ≤ a.degree :=
    le_of_not_gt (fun hlt => h ((divByMonic_eq_zero_iff hb).2 hlt))
  have hD : b.natDegree ≤ a.natDegree := natDegree_le_natDegree hd
  rcases ha with hz|ha
  · simp [hz] at h
  · right
    rw [natDegree_divByMonic a hb]
    omega

theorem monic_div_leading {a b : R[X]} (hb : b.Monic) (h : a /ₘ b ≠ 0) :
    (a /ₘ b).leadingCoeff = a.leadingCoeff :=
  leadingCoeff_divByMonic_of_monic hb
    (le_of_not_gt (fun hlt => h ((divByMonic_eq_zero_iff hb).2 hlt)))

omit [Nontrivial R] in
theorem monic_div_congr {S : Type*} [CommRing S] (φ : R →+* S)
    {a b : R[X]} (hb : b.Monic) (q : S[X])
    (h : a.map φ = b.map φ * q) : (a /ₘ b).map φ = q := by
  rw [map_divByMonic φ hb,h,mul_divByMonic_cancel_left q (hb.map φ)]

theorem pair_division {S : Type*} [CommRing S] (φ : R →+* S)
    {a b d : R[X]} {n : ℕ} (hd : d.Monic) (h : Bounded n a b)
    {x y : S[X]} (hx : a.map φ = d.map φ*x) (hy : b.map φ = d.map φ*y) :
    ∃ A B : R[X], Bounded (n-2*d.natDegree) A B ∧ A.map φ=x ∧ B.map φ=y := by
  exact ⟨a /ₘ d, b /ₘ d, ⟨monic_div_bound hd h.1,monic_div_bound hd h.2⟩,
    monic_div_congr φ hd x hx,monic_div_congr φ hd y hy⟩

end Division

theorem square_lift {A : Type*} [CommRing A] (I : Ideal A) {s r e : A} {n : ℕ}
    (hn : 0 < n) (hr : r ∈ I) (hs : s = r + (2:A)^n * e) :
    ∃ q ∈ I^2, ∃ c : A, s^2 = q+(2:A)^(n+1)*c := by
  have h : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  obtain ⟨k,rfl⟩ := h
  refine ⟨r^2,Ideal.pow_mem_pow hr 2,r*e+(2:A)^k*e^2,?_⟩
  rw [hs, pow_succ (2:A) k, pow_succ (2:A) (k+1),pow_succ (2:A) k]
  ring

section Domain
variable [IsDomain R]

def normPoly (f h a b : R[X]) : R[X] := a^2 - h*a*b - f*b^2

theorem norm_even {f h a b : R[X]} (hf : f.natDegree = 17) (hh : h.natDegree ≤ 8)
    (ha : a ≠ 0) (hab : b=0 ∨ 2*b.natDegree+17 < 2*a.natDegree) :
    (normPoly f h a b).natDegree = 2*a.natDegree ∧
      (normPoly f h a b).leadingCoeff = a.leadingCoeff^2 := by
  rcases hab with (rfl|hab)
  · simp [normPoly,natDegree_pow]
  have hcross : (h*a*b).natDegree ≤ h.natDegree+a.natDegree+b.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have hfbb : (f*b^2).natDegree ≤ f.natDegree + 2*b.natDegree := by
    rw [← natDegree_pow]
    exact natDegree_mul_le
  have hs := natDegree_add_le (h*a*b) (f*b^2)
  have ht : (h*a*b+f*b^2).natDegree < (a^2).natDegree := by
    rw [natDegree_pow]
    omega
  have hd : (h*a*b+f*b^2).degree < (a^2).degree := by
    rw [degree_eq_natDegree (pow_ne_zero _ ha)]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ht)
  have he : normPoly f h a b=a^2-(h*a*b+f*b^2) := by unfold normPoly; ring
  rw [he,natDegree_sub_eq_left_of_natDegree_lt ht,leadingCoeff_sub_of_degree_lt hd,
    natDegree_pow,leadingCoeff_pow]
  exact ⟨rfl,rfl⟩

theorem norm_odd {f h a b : R[X]} (hf : f.natDegree = 17) (hm : f.Monic)
    (hh : h.natDegree ≤ 8) (hb : b ≠ 0) (hab : a=0 ∨ 2*a.natDegree < 2*b.natDegree+17) :
    (normPoly f h a b).natDegree = 2*b.natDegree+17 ∧
      (normPoly f h a b).leadingCoeff = -(b.leadingCoeff^2) := by
  have hdF : (f*b^2).natDegree = 2*b.natDegree+17 := by
    rw [natDegree_mul hm.ne_zero (pow_ne_zero _ hb),hf,natDegree_pow,add_comm]
  have hLc : (f*b^2).leadingCoeff=b.leadingCoeff^2 := by rw [leadingCoeff_mul,hm.leadingCoeff,
    leadingCoeff_pow,one_mul]
  have ht : (a^2-h*a*b).natDegree < (f*b^2).natDegree := by
    rw [hdF]
    rcases hab with (rfl|hab)
    · simp
    have hcross : (h*a*b).natDegree ≤ h.natDegree+a.natDegree+b.natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
    have hs := natDegree_sub_le (a^2) (h*a*b)
    rw [natDegree_pow] at hs
    omega
  have hd : (a^2-h*a*b).degree < (f*b^2).degree := by
    rw [degree_eq_natDegree (mul_ne_zero hm.ne_zero (pow_ne_zero _ hb))]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ht)
  unfold normPoly
  rw [natDegree_sub_eq_right_of_natDegree_lt ht,leadingCoeff_sub_of_degree_lt' hd,hdF,hLc]
  exact ⟨rfl,rfl⟩

end Domain
end
end F517BoundedPole
end

section
/- Adapted from Anon16Fermat5p11.Part007 by bangbangcow. -/
namespace F517Profile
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
end F517Profile
end

section
/- Adapted from Anon16Fermat5p11.Part027 by bangbangcow. -/
namespace F517Profile
open Polynomial F517BoundedPole
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
variable {k n m i j : ℕ} {f g t : R[X]}

def TopAgree (k n : ℕ) (f g : R[X]) : Prop :=
  ∀ j : ℕ, n ≤ j+8 → (2:R)^(k+1) ∣ f.coeff j - g.coeff j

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
    TopAgree k n (normPoly P 390625 (a+2^k*u) (b+2^k*v)) (normPoly P 390625 a b) := by
  let l := 2^(k-1)*normPoly P 390625 u v + a*u - P*b*v
  have he : normPoly P 390625 (a+2^k*u) (b+2^k*v)-normPoly P 390625 a b =
      2^(k+1)*l - 390625 * 2^k * (a*v+u*b) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [l,normPoly,show r.succ-1=r by omega,pow_succ]
    ring
  intro j hj
  have hz : (a*v+u*b).coeff j = 0 := by
    have ht : Weight 17 (n+n) (a*v+u*b) := add_weight (mul_weight hab.1 huv.2) (mul_weight huv.1 hab.2)
    rcases ht with ht|ht
    · rw [ht,coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← coeff_sub,he,coeff_sub,← map_ofNat (C:R →+* R[X]) 390625,← map_ofNat (C:R →+* R[X]) 2,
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
    (hq : normPoly P 390625 c d = q+2^(k+1)*W) (hk : 0 < k) :
    TopAgree k n q (normPoly P 390625 a b) := by
  have huv := bounded_diff hab hcd hc hd
  exact (top_of_deep (k:=k) (by omega) hq).symm.trans
    (by rw [hc,hd]; exact norm_linear_top a b u v P hab huv hk)

theorem TopAgree.eq_residual {u v : R[X]} (h : TopAgree k n (g+2^k*u) (g+2^k*v))
    (ht : (2:S)=0) (j : ℕ) (hj : n ≤ j+8) :
    (u.map φ).coeff j = (v.map φ).coeff j := by
  have hh := h j hj
  rw [coeff_add,coeff_add,add_sub_add_left_eq_sub,← map_ofNat (C:R →+* R[X]) 2,
    ← map_pow,coeff_C_mul,coeff_C_mul,← mul_sub,pow_succ] at hh
  have hd : (2:R) ∣ u.coeff j - v.coeff j :=
    (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num : (2:R) ≠ 0))).mp hh
  obtain ⟨z,hz⟩ := hd
  rw [coeff_map,coeff_map,← sub_eq_zero,← map_sub,hz,map_mul,map_ofNat,ht,zero_mul]

theorem Perturb.no_top (h : Perturb φ k n i f g) (hi : i ≤ 8) (ht : (2:S) = 0) :
    ¬ TopAgree k n f g := by
  obtain ⟨u,rfl,hu,hd⟩ := h
  intro ha
  have he : TopAgree k n (g+2^k*u) (g+2^k*0) := by simpa using ha
  have hz := TopAgree.eq_residual (φ:=φ) he ht (u.map φ).natDegree (by omega)
  rw [Polynomial.map_zero,coeff_zero,← leadingCoeff,leadingCoeff_eq_zero] at hz
  exact hu hz

theorem Perturb.separate (h : Perturb φ k n i f g) (h' : Perturb φ k n j t g)
    (hi : i ≤ 8) (hij : i < j) (ht : (2:S) = 0) :
    ¬ TopAgree k n f t := by
  obtain ⟨u,rfl,hu,hdu⟩ := h
  obtain ⟨v,rfl,hv,hdv⟩ := h'
  intro ha
  have hz := TopAgree.eq_residual (φ:=φ) ha ht (u.map φ).natDegree (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (show (v.map φ).natDegree < _ by omega),
    ← leadingCoeff,leadingCoeff_eq_zero] at hz
  exact hu hz

theorem Perturb.separate_min (h : Perturb φ k n i f g) (h' : Perturb φ m n j t g)
    (hi : i ≤ 8) (hj : j ≤ 8) (hij : i ≠ j) (ht : (2:S) = 0) :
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
end F517Profile
end

section
/- Adapted from Anon16Fermat5p11.Part068 by bangbangcow. -/
namespace F517Half.Overlap
open Polynomial GoodTwo LocalTwo F517BoundedPole
noncomputable section

theorem qaBounds {D : Type*} [CommRing D] [IsDomain D] {f h : D[X]}
    (hf : f.natDegree=17) (hm : f.Monic) (hh : h.natDegree ≤ 8)
    (z : QuadraticAlgebra D[X] f h) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  have he : z.norm=normPoly f (-h) z.re z.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hh' : (-h).natDegree ≤ 8 := by rwa [natDegree_neg]
  rw [he]
  by_cases hb : z.im=0
  · simp [hb,normPoly,Bounded,Weight,natDegree_pow]
    rintro e; rw [e,natDegree_zero];omega
  by_cases ha : z.re=0
  · rw [(norm_odd hf hm hh' hb (Or.inl ha)).1]
    simp [ha,hb,Bounded,Weight]
  by_cases hl : 2*z.re.natDegree < 2*z.im.natDegree+17
  · rw [(norm_odd hf hm hh' hb (Or.inr hl)).1]
    simp [ha,hb,Bounded,Weight]
    omega
  · have hl' : 2*z.im.natDegree+17<2*z.re.natDegree := by omega
    rw [(norm_even hf hh' ha (Or.inr hl')).1]
    simp [ha,hb,Bounded,Weight]
    omega

theorem fiberBounds (z : Fiber) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  apply qaBounds CLocalTwo.chartSeventeen
  · rw [←map_one (C : K →+* K[X])]
    exact monic_X_pow_add_C _ (by decide)
  · rw [natDegree_one];decide

end
end F517Half.Overlap
end

section
/- Adapted from Anon16Fermat5p11.Part077 by bangbangcow. -/
namespace F517Half.LocalTwo
open Polynomial F517Half.GoodTwo F517Half.Overlap F517BoundedPole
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
end F517Half.LocalTwo
end

section
noncomputable section
namespace F517Half.COverlap
open Polynomial GoodTwo F517Profile
open LocalTwo (B down)

def Lo (n : ℕ) (p : K[X]) := p.degree < (n : WithBot ℕ)

variable {n m k : ℕ} {a b c t w : K[X]}

theorem Lo.add (ha : Lo n a) (hb : Lo n b) : Lo n (a+b) :=
  degree_add_le _ _ |>.trans_lt (max_lt ha hb)

theorem Lo.sub (ha : Lo n a) (hb : Lo n b) : Lo n (a-b) :=
  degree_sub_le _ _ |>.trans_lt (max_lt ha hb)

theorem Lo.mul (ha : Lo n a) (hb : b.natDegree ≤ m) : Lo (n+m) (a*b) := by
  unfold Lo
  rw [degree_mul,Nat.cast_add]
  exact lt_of_le_of_lt (add_le_add_right (degree_le_of_natDegree_le hb) _)
    (WithBot.add_lt_add_right (by simp) ha)

theorem Lo.shift (ha : Lo (n+5) (a*X^5)) : Lo n a := by
  rw [Lo,degree_lt_iff_coeff_zero] at ha ⊢
  intro i hi
  rw [←coeff_mul_X_pow a 5 i]
  exact ha _ (by omega)

theorem Lo.sq (ha : Lo n a) : Lo (n+n) (a^2) := by
  by_cases hz : a=0
  · simp [hz,Lo]
  rw [pow_two]
  exact ha.mul ((natDegree_lt_iff_degree_lt hz).mpr ha).le

theorem square_slice (ha : a.natDegree = n) (he : Lo n (b*X^5-a*t))
    (ht : Lo 5 (t*X^5+t^2-w*X^5)) : Lo (n*2) ((a*b+b^2)*X^5-a^2*w) := by
  have hs := (he.mul ha.le).mul (show (X^5:K[X]).natDegree ≤ 5 by rw [natDegree_X_pow])
  have hh := (hs.add (he.sq.mul (show (1:K[X]).natDegree ≤ 5 by simp))).add
    (show Lo (n+n+5) ((t*X^5+t^2-w*X^5)*a^2) by
      rw [add_comm (n+n)]
      exact ht.mul (by rw [natDegree_pow,ha,two_mul]))
  rw [mul_one,show (b*X^5-a*t)^2=(b*X^5)^2-(a*t)^2 by rw [CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.sub_eq_add]] at hh
  apply Lo.shift
  rw [mul_two]
  convert hh using 1
  ring

def Window (k n : ℕ) (f g : B[X]) (t : K[X]) : Prop :=
  ∃ E : B[X], f=g+2^k*E ∧ Lo n (E.map down*X^5-g.map down*t)

variable {f g p : B[X]}

theorem Window.mul_left (h : Window k n f g t) (hp : Full down m p) :
    Window k (m+n) (p*f) (p*g) t := by
  obtain ⟨E,he,ht⟩ := h
  refine ⟨p*E,by rw [he];ring,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_mul,add_comm m n]
  convert ht.mul hp.2.le using 1
  ring

theorem Window.odd (h : Window k n f g t) (hg : Full down n g)
    (hk : 0 < k) {r : ℕ} (hr : Odd r) : Window k (n*r) (f^r) (g^r) t := by
  obtain ⟨E,he,ht⟩ := h
  have hfg : f.map down=g.map down := by
    rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
      two_poly (by decide : (2:K)=0),zero_pow hk.ne',zero_mul,add_zero]
  let T := ∑ j ∈ Finset.range r, f^j*g^(r-1-j)
  have hm : T.map down = (g.map down)^(r-1) := by
    change mapRingHom down (∑ j ∈ Finset.range r, f^j*g^(r-1-j)) = _
    rw [map_sum]
    simp only [map_mul,map_pow,show mapRingHom down f = f.map down from rfl,
      show mapRingHom down g = g.map down from rfl,hfg]
    rw [geom_sum₂_self]
    obtain ⟨s,rfl⟩ := hr
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_poly (by decide : (2:K)=0),
      zero_mul,zero_add,Nat.cast_one,one_mul]
  refine ⟨E*T,?_,?_⟩
  · rw [← sub_eq_iff_eq_add',← mul_assoc,← sub_eq_iff_eq_add'.mpr he]
    exact (Commute.all f g).mul_geom_sum₂ r |>.symm
  rw [Polynomial.map_mul,hm,Polynomial.map_pow]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.pos.ne'
  rw [Nat.succ_sub_one,pow_succ (g.map down) s,Nat.mul_succ,add_comm]
  convert ht.mul (m:=n*s) (b:=(g.map down)^s) (by rw [natDegree_pow,hg.2,mul_comm]) using 1
  ring

end F517Half.COverlap
end
end

section
noncomputable section
namespace F517Half.COverlap
open Polynomial GoodTwo F517Profile
open LocalTwo (B down)

def Choice (t : K[X]) := t=X^4+X^2+1 ∨ t=X^4+X^2
def allBits : K[X] := X^4+X^3+X^2+X+1

variable {n m k : ℕ} {t w : K[X]} {f g p : B[X]}

theorem Window.sqOne (h : Window 1 n f g t) (hg : Full down n g)
    (ht : Lo 5 (t*X^5+t^2-w*X^5)) : Window 2 (n*2) (f^2) (g^2) w := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨g*E+E^2,by rw [he];ring,?_⟩
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow]
  exact square_slice hg.2 hs ht

theorem Window.sqHigh (h : Window (k+2) n f g t) (hg : Full down n g) :
    Window (k+2+1) (n*2) (f^2) (g^2) t := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨g*E+2^(k+1)*E^2,?_,?_⟩
  · rw [he,pow_succ (2:B[X]) (k+2),pow_succ (2:B[X]) (k+1)];ring
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,two_poly (by decide : (2:K)=0),zero_pow (Nat.succ_ne_zero _),
    zero_mul,add_zero,Polynomial.map_pow,mul_two]
  convert hs.mul hg.2.le using 1
  ring

theorem Window.high (h : Window 2 n f g t) (hg : Full down n g) (r : ℕ) :
    Window (r+2) (n*2^r) (f^(2^r)) (g^(2^r)) t := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,← mul_assoc]
    exact ih.sqHigh (hg.pow _)

theorem Window.rise (h : Window 1 n f g t) (hg : Full down n g)
    (ht : Lo 5 (t*X^5+t^2-w*X^5)) (r : ℕ) :
    Window (r+2) (n*2^(r+1)) (f^(2^(r+1))) (g^(2^(r+1))) w := by
  rw [pow_succ' (2:ℕ),←mul_assoc,pow_mul,pow_mul g]
  exact (h.sqOne hg ht).high (hg.pow _) r

end F517Half.COverlap
end
end
