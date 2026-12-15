import Conjectures.Goldbach.Anon16Fermat5p59.Part4Curve

/- Adapted from Anon16Fermat5p37, Part9Model. -/

/- Adapted to degree 59 from kkkkkkyle’s Anon16Fermat5p13 (01d27d29b),
including the exponent 11 ideal machinery by bangbangcow. -/

section
/- Adapted from Anon16Fermat5p11.Part005 by bangbangcow. -/
namespace F559Half.Saturation
variable {R k : Type*} [CommRing R] [CommRing k] [IsDomain k]

def Saturated (φ : R →+* k) (I : Ideal R) : Prop :=
  ∀ x ∈ I, φ x = 0 → x ∈ RingHom.ker φ * I

omit [IsDomain k] in
theorem factorMod {φ : R →+* k} (surj : Function.Surjective φ)
    {I : Ideal R} {C : Ideal k} {d : k}
    (hc : I.map φ*C=Ideal.span {d}) {c : k} (h : c ∈ C)
    {a : R} (ha : a ∈ I) : ∃ p : R, d*φ p=φ a*c := by
  have hh := Ideal.mul_mem_mul (Ideal.mem_map_of_mem φ ha) h
  rw [hc, Ideal.mem_span_singleton] at hh
  obtain ⟨y,hy⟩ := hh
  obtain ⟨p,rfl⟩ := surj y
  exact ⟨p,hy.symm⟩

theorem linearize {φ : R →+* k} (surj : Function.Surjective φ)
    {I J : Ideal R} (hi : Saturated φ I) {C : Ideal k} {d : k} (hd : d ≠ 0)
    (hc : I.map φ*C=Ideal.span {d}) {c : k} (h : c ∈ C)
    {a p : R} (ha : a ∈ I) (hp : d*φ p=φ a*c) {x : R} (hx : x ∈ I*J) :
    ∃ z ∈ J, d*φ z=φ x*c ∧ p*x-a*z ∈ RingHom.ker φ*(I*J) := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro i hi' j hj'
    obtain ⟨b,hb⟩ := factorMod surj hc h hi'
    refine ⟨b*j,J.mul_mem_left _ hj',?_,?_⟩
    · rw [map_mul,map_mul];linear_combination φ j*hb
    · have e : p*i-a*b ∈ RingHom.ker φ*I := by
        apply hi _ (I.sub_mem (I.mul_mem_left _ hi') (I.mul_mem_right _ ha))
        apply mul_left_cancel₀ hd
        rw [map_sub,map_mul,map_mul]
        linear_combination φ i*hp-φ a*hb
      rw [← mul_assoc p i,← mul_assoc a b,← sub_mul,← mul_assoc]
      exact Ideal.mul_mem_mul e hj'
  · intro x y ih ih'
    obtain ⟨s,hs,h1,h2⟩ := ih
    obtain ⟨t,ht,h3,h4⟩ := ih'
    refine ⟨s+t,J.add_mem hs ht,?_,?_⟩
    · rw [map_add,map_add];linear_combination h1+h3
    · rw [show p*(x+y)-a*(s+t) = (p*x-a*s)+(p*y-a*t) by ring]
      exact (RingHom.ker φ*(I*J)).add_mem h2 h4

theorem saturatedMul {φ : R →+* k} (surj : Function.Surjective φ)
    {I J : Ideal R} (hi : Saturated φ I) (hj : Saturated φ J)
    {C : Ideal k} {d : k} (hd : d ≠ 0) (hc : I.map φ*C=Ideal.span {d}) :
    Saturated φ (I*J) := by
  intro x hx hx0
  let P := RingHom.ker φ*(I*J)
  have hmem : d ∈ I.map φ*C := by rw [hc];exact Ideal.subset_span (by simp)
  have h1 : ∃ p : R, d*φ p=d ∧ p*x ∈ P := by
    refine Submodule.mul_induction_on (C:=fun y => ∃ p : R, d*φ p=y ∧ p*x ∈ P) hmem ?_ ?_
    · intro b hb c h
      obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective φ surj).mp hb
      obtain ⟨p,hp⟩ := factorMod surj hc h ha
      obtain ⟨z,hz,hz',he⟩ := linearize surj hi hd hc h ha hp hx
      have hz0 : φ z=0 := by apply mul_left_cancel₀ hd; rw [hz',hx0,zero_mul,mul_zero]
      have h2 : a*z ∈ P := by
        unfold P
        rw [← mul_assoc,mul_comm (RingHom.ker φ),mul_assoc]
        exact Ideal.mul_mem_mul ha (hj _ hz hz0)
      exact ⟨p,hp,by simpa using P.add_mem he h2⟩
    · intro a b ih ih'
      obtain ⟨u,hu,hu'⟩ := ih
      obtain ⟨v,hv,hv'⟩ := ih'
      exact ⟨u+v, by rw [map_add,mul_add,hu,hv],by rw [add_mul]; exact P.add_mem hu' hv'⟩
  obtain ⟨p,hp,hp'⟩ := h1
  have h2 : 1-p ∈ RingHom.ker φ := by
    have hp1 : φ p=1 := mul_left_cancel₀ hd (by rw [hp,mul_one])
    rw [RingHom.mem_ker,map_sub,map_one,hp1,sub_self]
  have hh := P.add_mem (Ideal.mul_mem_mul h2 hx) hp'
  rwa [sub_mul,one_mul,sub_add_cancel] at hh


section Away
variable {T : Type*} [CommRing T] [Algebra R T] {π : R} [IsLocalization.Away π T]
variable {φ : R →+* k}
omit [IsDomain k] in
theorem underSat (hφ : RingHom.ker φ = Ideal.span {π}) (I : Ideal T) :
    Saturated φ (I.under R) := by
  intro x hx hx0
  have h : x ∈ Ideal.span {π} := hφ ▸ (show x ∈ RingHom.ker φ from hx0)
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp h
  rw [hy,hφ,Ideal.mem_span_singleton_mul]
  refine ⟨y,?_,rfl⟩
  rw [Ideal.mem_under,hy,map_mul] at hx
  exact (I.unit_mul_mem_iff_mem (IsLocalization.Away.algebraMap_isUnit π)).mp hx

omit [IsDomain k] in
theorem cancelSat [IsDomain R] (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})
    {I : Ideal R} (hi : Saturated φ I) (x : R) (hx : π*x ∈ I) : x ∈ I := by
  have h : π*x ∈ RingHom.ker φ := by
    rw [hφ,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have hh := hi _ hx h
  rw [hφ,Ideal.mem_span_singleton_mul] at hh
  obtain ⟨y,hy,he⟩ := hh
  exact (mul_left_cancel₀ hπ he) ▸ hy

theorem underMul [IsDomain R] (surj : Function.Surjective φ)
    (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})
    (I J : Ideal T) {C : Ideal k} {d : k} (hd : d ≠ 0)
    (hc : (I.under R).map φ*C=Ideal.span {d}) :
    (I*J).under R = I.under R * J.under R := by
  have hs := saturatedMul surj (underSat hφ I) (underSat hφ J) hd hc
  have hm : Ideal.map (algebraMap R T) (I.under R * J.under R) = I*J := by
    rw [Ideal.map_mul,IsLocalization.map_under (.powers π),IsLocalization.map_under (.powers π)]
  rw [← hm]
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  obtain ⟨y,⟨n,rfl⟩,hy⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers π) T _ x).mp hx
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    change π^(n+1)*x ∈ I.under R * J.under R at hy
    rw [pow_succ',mul_assoc] at hy
    exact ih (cancelSat hπ hφ hs _ hy)

end Away
end F559Half.Saturation
end

section
/- Adapted from Anon16Fermat5p11.Part006 by bangbangcow. -/
namespace F559BoundedPole

open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

def Weight (i n : ℕ) (A : R[X]) : Prop := A = 0 ∨ 2*A.natDegree+i ≤ n

def Bounded (n : ℕ) (A B : R[X]) : Prop := Weight 0 n A ∧ Weight 59 n B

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
    (hf : f.natDegree ≤ 59) (hh : h.natDegree ≤ 29)
    (hu : Bounded m a b) (hv : Bounded n c d) :
    Bounded (m+n) (a*c+b*d*f) (a*d+b*c-b*d*h) := by
  have hac := mul_weight hu.1 hv.1
  have had := mul_weight hu.1 hv.2
  have hbc := mul_weight hu.2 hv.1
  have hbd := mul_weight hu.2 hv.2
  have hbdF : Weight 0 118 f := Or.inr (by omega)
  have hbdH : Weight 0 59 h := Or.inr (by omega)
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

theorem norm_even {f h a b : R[X]} (hf : f.natDegree = 59) (hh : h.natDegree ≤ 29)
    (ha : a ≠ 0) (hab : b=0 ∨ 2*b.natDegree+59 < 2*a.natDegree) :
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

theorem norm_odd {f h a b : R[X]} (hf : f.natDegree = 59) (hm : f.Monic)
    (hh : h.natDegree ≤ 29) (hb : b ≠ 0) (hab : a=0 ∨ 2*a.natDegree < 2*b.natDegree+59) :
    (normPoly f h a b).natDegree = 2*b.natDegree+59 ∧
      (normPoly f h a b).leadingCoeff = -(b.leadingCoeff^2) := by
  have hdF : (f*b^2).natDegree = 2*b.natDegree+59 := by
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
end F559BoundedPole
end

section
/- Adapted from Anon16Fermat5p11.Part007 by bangbangcow. -/
namespace F559Profile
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
end F559Profile
end

section
/- Adapted from Anon16Fermat5p11.Part026 by bangbangcow. -/
namespace F559Half.GoodTwo
open Polynomial Submodule.IsPrincipal

abbrev K := ZMod 2
abbrev Curve (f : K[X]) := QuadraticAlgebra K[X] f 1
noncomputable abbrev embed (f : K[X]) : K[X] →+* Curve f := algebraMap _ _
noncomputable def sectionY (f v : K[X]) : Curve f := ⟨-v,1⟩
noncomputable def pairIdeal (f u v : K[X]) : Ideal (Curve f) :=
  Ideal.span {embed f u, sectionY f v}

def imIdeal {f : K[X]} (I : Ideal (Curve f)) : Ideal K[X] := by
  refine { carrier := {b | ∃ z ∈ I, z.im = b}, zero_mem' := ⟨0,I.zero_mem,rfl⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,I.add_mem hz hw,rfl⟩
  · rintro a b ⟨z,hz,rfl⟩
    refine ⟨embed f a*z,I.mul_mem_left _ hz,?_⟩
    change a*z.im+0*z.re+1*0*z.im=a*z.im
    ring

theorem spanPairHNF {f : K[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (a b : K[X]) (z : Curve f), b ≠ 0 ∧ z.im = b ∧ b ∣ a ∧ b ∣ z.re ∧
      (∀ t, embed f t ∈ I ↔ a ∣ t) ∧ I = Ideal.span {embed f a,z} := by
  let a := generator (I.comap (embed f))
  let b := generator (imIdeal I)
  have ha : ∀ t, embed f t ∈ I ↔ a ∣ t :=
    fun _ => mem_iff_generator_dvd (I.comap (embed f))
  have hb : ∀ z ∈ I, b ∣ z.im :=
    fun z hz => (mem_iff_generator_dvd (imIdeal I)).mp ⟨z,hz,rfl⟩
  have hb' : ∀ z ∈ I, b ∣ z.re := by
    intro z hz
    have hh := hb _ (I.mul_mem_left (⟨0,1⟩ : Curve f) hz)
    change b ∣ 0*z.im+1*z.re+1*1*z.im at hh
    apply (dvd_add_left (hb z hz)).mp
    simpa using hh
  have h0 : b ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    apply QuadraticAlgebra.ext
    · exact zero_dvd_iff.mp ((congrArg (fun q : K[X] => q ∣ z.re) e).mp (hb' z hz))
    · exact zero_dvd_iff.mp ((congrArg (fun q : K[X] => q ∣ z.im) e).mp (hb z hz))
  obtain ⟨z,hz,hz'⟩ := (show ∃ z ∈ I, z.im = b from generator_mem (imIdeal I))
  have ha' := (ha a).mpr (dvd_refl _)
  refine ⟨a,b,z,h0,hz',hb' _ ha',hb' z hz,ha,?_⟩
  apply le_antisymm
  · intro t ht
    obtain ⟨c,hc⟩ := hb t ht
    let w := t - embed f c * z
    have hw : w ∈ I := I.sub_mem ht (I.mul_mem_left _ hz)
    have he : embed f w.re = w := by
      apply QuadraticAlgebra.ext
      · rfl
      · change 0=t.im-(c*z.im+0*z.re+1*0*z.im)
        rw [hc,hz'];ring
    have hw' := (ha w.re).mp (he.symm ▸ hw)
    obtain ⟨d,hd⟩ := hw'
    rw [hd,map_mul] at he
    exact Ideal.mem_span_pair.mpr ⟨embed f d,embed f c,by rw [mul_comm,he];unfold w;ring⟩
  · rw [Ideal.span_le]
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact ha'
    · exact hz

theorem normalPair {f : K[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ b u v : K[X], b ≠ 0 ∧ u ∣ f-(v^2-v) ∧
      I = Ideal.span {embed f b} * pairIdeal f u v := by
  obtain ⟨a,b,z,hb,hz,⟨u,hu⟩,⟨w,hw⟩,ha,hI⟩ := spanPairHNF I hi
  let v := -w
  have he : z = embed f b * sectionY f v := by
    apply QuadraticAlgebra.ext
    · change z.re=b*(-v)+f*0*1
      rw [hw];unfold v;ring
    · change z.im=b*1+0*(-v)+1*0*1
      rw [hz];ring
  refine ⟨b,u,v,hb,?_,?_⟩
  · have hl : (sectionY f v)*star (sectionY f v)=embed f (v^2-v-f) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      apply congrArg (embed f)
      rw [QuadraticAlgebra.norm_def]
      change (-v)*(-v)+1*(-v)*1-f*1*1=v^2-v-f
      ring
    have hz' : z ∈ I := by rw [hI]; exact Ideal.subset_span (by simp)
    have hh := I.mul_mem_right (star (sectionY f v)) hz'
    rw [he,mul_assoc,hl,← map_mul] at hh
    have hd := (ha _).mp hh
    rw [hu] at hd
    exact dvd_sub_comm.mp ((mul_dvd_mul_iff_left hb).mp hd)
  · rw [hI,he,hu,map_mul]
    unfold pairIdeal
    rw [Ideal.span_insert,Ideal.span_insert (embed f u),Ideal.mul_sup,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]


theorem ASNormNe {f : K[X]} (hd : f.natDegree=59) {z : Curve f} (hz : z ≠ 0) :
    QuadraticAlgebra.norm z ≠ 0 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2+z.re*z.im=f*z.im^2 := by linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by simpa [he] using hh)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hA := natDegree_pow z.re 2
  have hB := natDegree_mul_le (p:=z.re) (q:=z.im)
  have hC := natDegree_mul hf (pow_ne_zero 2 he)
  rw [hd,natDegree_pow] at hC
  have h0 := natDegree_add_le (z.re^2) (z.re*z.im)
  rw [hh] at h0
  have hlt : (z.re*z.im).natDegree < (z.re^2).natDegree := by omega
  have ht := congrArg natDegree hh
  rw [natDegree_add_eq_left_of_natDegree_lt hlt] at ht
  omega

theorem ASDomain {f : K[X]} (hd : f.natDegree = 59) : IsDomain (Curve f) := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b h
  by_contra! hh
  have hn := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hn
  exact mul_ne_zero (ASNormNe hd hh.1) (ASNormNe hd hh.2) hn

theorem ASInverse {f : K[X]} (hd : f.natDegree = 59) (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (J : Ideal (Curve f)) (d : Curve f), d ≠ 0 ∧ I*J = Ideal.span {d} := by
  obtain ⟨b,u,v,hb,hp,hI⟩ := normalPair I hi
  let l := sectionY f v
  let t := star l
  have hl : l ≠ 0 := fun e => one_ne_zero (show (1:K[X]) = 0 from congrArg QuadraticAlgebra.im e)
  have hn : QuadraticAlgebra.norm l = v^2-v-f := by
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v)+1*(-v)*1-f*1*1=v^2-v-f
    ring
  have hu : u ≠ 0 := by
    intro e
    apply ASNormNe hd hl
    rw [hn]
    exact zero_dvd_iff.mp (by simpa [e] using (dvd_sub_comm.mp hp))
  have hs : l+t=1 := by
    change (⟨-v,1⟩ : Curve f) + star (⟨-v,1⟩ : Curve f) = 1
    rw [QuadraticAlgebra.star_mk]
    apply QuadraticAlgebra.ext
    · change -v+(-v+1*1)=1
      have h0 : (2:K[X])=0 := by
        rw [← map_ofNat (C : K →+* K[X]) 2,show (2:K)=0 by decide,map_zero]
      linear_combination -v*h0
    · change (1:K[X])+(-1)=0
      ring
  have hh : embed f u ∣ l*t := by
    change embed f u ∣ l * star l
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn]
    exact map_dvd (embed f) (dvd_sub_comm.mp hp)
  have he := F513Half.Ideals.productPair hh (by rw [hs]; exact isUnit_one)
  refine ⟨Ideal.span {embed f u,t},embed f (b*u),?_,?_⟩
  · exact fun e => mul_ne_zero hb hu (congrArg QuadraticAlgebra.re e)
  · rw [hI,mul_assoc,show pairIdeal f u v * Ideal.span {embed f u,t}=Ideal.span {embed f u} from he,
      Ideal.span_singleton_mul_span_singleton,map_mul]

variable {R T : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing T] [Algebra R T] {π : R} [IsLocalization.Away π T]

theorem underNonzero {k : Type*} [CommRing k] [IsDomain k] {φ : R →+* k}
    (hφ : RingHom.ker φ = Ideal.span {π}) {I : Ideal T} (hi : I ≠ ⊥) :
    (I.under R).map φ ≠ ⊥ := by
  intro e
  have hl := (Ideal.map_eq_bot_iff_le_ker φ).mp e
  have hs := Saturation.underSat hφ I
  have hle : I.under R ≤ RingHom.ker φ * I.under R := fun x hx => hs x hx (hl hx)
  have hall : I.under R ≤ ⨅ n : ℕ, RingHom.ker φ ^ n := by
    apply le_iInf
    intro n
    induction n with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact le_top
    | succ n ih =>
      rw [pow_succ']
      exact hle.trans (Ideal.mul_mono le_rfl ih)
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top φ)] at hall
  apply hi
  rw [← IsLocalization.map_under (.powers π) T I,eq_bot_iff.mpr hall,Ideal.map_bot]

theorem underMulGoodTwo {f : K[X]} (hd : f.natDegree = 59) {φ : R →+* Curve f}
    (surj : Function.Surjective φ) (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})
    (I J : Ideal T) :
    (I*J).under R = I.under R * J.under R := by
  let _ := ASDomain hd
  by_cases hi : I = ⊥
  · rw [hi,Ideal.bot_mul]
    have h0 : (⊥ : Ideal T).under R = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      rw [Ideal.mem_under,Submodule.mem_bot] at hx
      rw [Submodule.mem_bot]
      obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff (.powers π) T x).mp hx
      obtain ⟨n,hn⟩ := m.prop
      rw [← hn] at hm
      exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero n hπ)
    rw [h0,Ideal.bot_mul]
  obtain ⟨C,d,hd0,hc⟩ := ASInverse hd _ (underNonzero hφ hi)
  exact Saturation.underMul surj hπ hφ I J hd0 hc


theorem underPowGoodTwo {f : K[X]} (hd : f.natDegree = 59) {φ : R →+* Curve f}
    (surj : Function.Surjective φ) (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})
    (I : Ideal T) (n : ℕ) : (I^n).under R = (I.under R)^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top,Ideal.one_eq_top]
    exact Ideal.comap_top
  | succ n ih => rw [pow_succ,pow_succ,underMulGoodTwo hd surj hπ hφ,ih]

end F559Half.GoodTwo
end

section
/- Adapted from Anon16Fermat5p11.Part027 by bangbangcow. -/
namespace F559Profile
open Polynomial F559BoundedPole
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
variable {k n m i j : ℕ} {f g t : R[X]}

def TopAgree (k n : ℕ) (f g : R[X]) : Prop :=
  ∀ j : ℕ, n ≤ j+29 → (2:R)^(k+1) ∣ f.coeff j - g.coeff j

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
    TopAgree k n (normPoly P 186264514923095703125 (a+2^k*u) (b+2^k*v)) (normPoly P 186264514923095703125 a b) := by
  let l := 2^(k-1)*normPoly P 186264514923095703125 u v + a*u - P*b*v
  have he : normPoly P 186264514923095703125 (a+2^k*u) (b+2^k*v)-normPoly P 186264514923095703125 a b =
      2^(k+1)*l - 186264514923095703125 * 2^k * (a*v+u*b) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [l,normPoly,show r.succ-1=r by omega,pow_succ]
    ring
  intro j hj
  have hz : (a*v+u*b).coeff j = 0 := by
    have ht : Weight 59 (n+n) (a*v+u*b) := add_weight (mul_weight hab.1 huv.2) (mul_weight huv.1 hab.2)
    rcases ht with ht|ht
    · rw [ht,coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← coeff_sub,he,coeff_sub,← map_ofNat (C:R →+* R[X]) 186264514923095703125,← map_ofNat (C:R →+* R[X]) 2,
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
    (hq : normPoly P 186264514923095703125 c d = q+2^(k+1)*W) (hk : 0 < k) :
    TopAgree k n q (normPoly P 186264514923095703125 a b) := by
  have huv := bounded_diff hab hcd hc hd
  exact (top_of_deep (k:=k) (by omega) hq).symm.trans
    (by rw [hc,hd]; exact norm_linear_top a b u v P hab huv hk)

theorem TopAgree.eq_residual {u v : R[X]} (h : TopAgree k n (g+2^k*u) (g+2^k*v))
    (ht : (2:S)=0) (j : ℕ) (hj : n ≤ j+29) :
    (u.map φ).coeff j = (v.map φ).coeff j := by
  have hh := h j hj
  rw [coeff_add,coeff_add,add_sub_add_left_eq_sub,← map_ofNat (C:R →+* R[X]) 2,
    ← map_pow,coeff_C_mul,coeff_C_mul,← mul_sub,pow_succ] at hh
  have hd : (2:R) ∣ u.coeff j - v.coeff j :=
    (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num : (2:R) ≠ 0))).mp hh
  obtain ⟨z,hz⟩ := hd
  rw [coeff_map,coeff_map,← sub_eq_zero,← map_sub,hz,map_mul,map_ofNat,ht,zero_mul]

theorem Perturb.no_top (h : Perturb φ k n i f g) (hi : i ≤ 29) (ht : (2:S) = 0) :
    ¬ TopAgree k n f g := by
  obtain ⟨u,rfl,hu,hd⟩ := h
  intro ha
  have he : TopAgree k n (g+2^k*u) (g+2^k*0) := by simpa using ha
  have hz := TopAgree.eq_residual (φ:=φ) he ht (u.map φ).natDegree (by omega)
  rw [Polynomial.map_zero,coeff_zero,← leadingCoeff,leadingCoeff_eq_zero] at hz
  exact hu hz

theorem Perturb.separate (h : Perturb φ k n i f g) (h' : Perturb φ k n j t g)
    (hi : i ≤ 29) (hij : i < j) (ht : (2:S) = 0) :
    ¬ TopAgree k n f t := by
  obtain ⟨u,rfl,hu,hdu⟩ := h
  obtain ⟨v,rfl,hv,hdv⟩ := h'
  intro ha
  have hz := TopAgree.eq_residual (φ:=φ) ha ht (u.map φ).natDegree (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (show (v.map φ).natDegree < _ by omega),
    ← leadingCoeff,leadingCoeff_eq_zero] at hz
  exact hu hz

theorem Perturb.separate_min (h : Perturb φ k n i f g) (h' : Perturb φ m n j t g)
    (hi : i ≤ 29) (hj : j ≤ 29) (hij : i ≠ j) (ht : (2:S) = 0) :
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
end F559Profile
end

section
/- Adapted from Anon16Fermat5p11.Part041 by bangbangcow. -/
namespace F559Half.LocalTwo
open Polynomial
open GoodTwo

noncomputable section
def primeTwo := RingHom.ker (Int.castRingHom K)
instance : primeTwo.IsPrime := RingHom.ker_isPrime _
abbrev M := primeTwo.primeCompl
abbrev B := Localization.AtPrime primeTwo

theorem oddUnit (m : M) : IsUnit (Int.castRingHom K m) :=
  isUnit_iff_ne_zero.mpr m.prop

theorem oddUnitQ (m : M) : IsUnit (Int.castRingHom ℚ m) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have e : m.val = 0 := Int.cast_eq_zero.mp h
  exact m.prop (by rw [e];exact primeTwo.zero_mem)

def down : B →+* K := IsLocalization.lift oddUnit
def up : B →+* ℚ := IsLocalization.lift oddUnitQ

theorem downSurj : Function.Surjective down := by
  intro x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨a,map_intCast _ a⟩

theorem downKer {b : B} : down b=0 ↔ 2 ∣ b := by
  constructor
  · intro h
    obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq M b
    have hs := (IsLocalization.lift_mk'_spec (S:=B) oddUnit a 0 s).mp h
    rw [mul_zero] at hs
    have h2 : (2:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp hs
    have hh := map_dvd (algebraMap ℤ B) h2
    rw [map_ofNat,← IsLocalization.mk'_spec B a s] at hh
    exact (IsLocalization.map_units B s).dvd_mul_right.mp hh
  · rintro ⟨c,rfl⟩
    rw [map_mul,map_ofNat,show (2:K)=0 by decide,zero_mul]

theorem upInj : Function.Injective up := by
  apply (IsLocalization.lift_injective_iff (S:=B) oddUnitQ).mpr
  intro a b
  constructor
  · intro h
    have hh := congrArg up h
    unfold up at hh
    rwa [IsLocalization.lift_eq,IsLocalization.lift_eq] at hh
  · intro h
    exact congrArg _ (Int.cast_injective (α:=ℚ) h)

theorem clearQ (x : ℚ) : ∃ (n : ℕ) (b : B), x*2^n=up b := by
  obtain ⟨n,m,hm,hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd x.den_ne_zero 2 (by decide)
  have hm' : (m : ℤ) ∈ M := by
    change (m:ℤ) ∉ RingHom.ker (Int.castRingHom K)
    rw [RingHom.mem_ker]
    change ¬ ((m:ℤ):ZMod 2)=0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hm
  let s : M := ⟨m,hm'⟩
  refine ⟨n,IsLocalization.mk' B x.num s,?_⟩
  symm
  apply (IsLocalization.lift_mk'_spec (S:=B) oddUnitQ _ _ _).mpr
  change (x.num:ℚ)=((m:ℤ):ℚ)*(x*2^n)
  have hx := Rat.num_div_den x
  rw [div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0), hd] at hx
  push_cast at hx ⊢
  rw [hx];ring

def upP : B[X] →+* ℚ[X] := Polynomial.mapRingHom up
def downP : B[X] →+* K[X] := Polynomial.mapRingHom down
theorem upPInj : Function.Injective upP := Polynomial.map_injective up upInj
theorem downPSurj : Function.Surjective downP := Polynomial.map_surjective down downSurj

theorem downPKer {p : B[X]} : downP p=0 ↔ 2 ∣ p := by
  rw [← map_ofNat (C : B →+* B[X]) 2, C_dvd_iff_dvd_coeff]
  change p.map down=0 ↔ _
  simp only [← downKer]
  constructor
  · intro h i
    rw [← coeff_map,h,coeff_zero]
  · intro h
    ext i
    rw [coeff_map,h,coeff_zero]

theorem clearP (p : ℚ[X]) : ∃ (n : ℕ) (b : B[X]), p*2^n=upP b := by
  let _ : Algebra B ℚ := up.toAlgebra
  have _ : IsLocalization.Away (2:B) ℚ := by
    apply IsLocalization.Away.mk
    · change IsUnit (up 2)
      rw [map_ofNat]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    · intro x
      change ∃ n : ℕ, ∃ b : B, x*up 2^n=up b
      rw [map_ofNat]
      exact clearQ x
    · intro a b h
      exact ⟨0,by rw [upInj (show up a=up b from h)]⟩
  let _ := Polynomial.algebra B ℚ
  have hp := Polynomial.isLocalization (Submonoid.powers (2:B)) ℚ
  rw [Submonoid.map_powers,map_ofNat] at hp
  have _ : IsLocalization.Away (2:B[X]) ℚ[X] := hp
  have he := IsLocalization.Away.surj (2:B[X]) p
  rw [map_ofNat] at he
  exact he

end
end F559Half.LocalTwo
end

section
/- Adapted from Anon16Fermat5p11.Part042 by bangbangcow. -/
namespace F559Residue.Special
open Polynomial F559Half F559Half.GoodTwo
open scoped nonZeroDivisors
noncomputable section

open FractionalIdeal in
theorem dedekind_of_inverses {R : Type*} [CommRing R] [IsDomain R]
    (hs : ∀ I : Ideal R, I ≠ ⊥ → ∃ (J : Ideal R) (d : R), d ≠ 0 ∧ I*J = Ideal.span {d}) :
    IsDedekindDomain R := by
  let L := FractionRing R
  apply (isDedekindDomain_iff_mul_inv_cancel (K := L)).mpr
  intro I hi
  apply (FractionalIdeal.mul_inv_cancel_iff_isUnit L).mpr
  obtain ⟨a,J,ha,hJ⟩ := exists_eq_spanSingleton_mul I
  have hj : J ≠ ⊥ := by
    intro h
    apply hi
    rw [hJ,h,coeIdeal_bot,mul_zero]
    rfl
  obtain ⟨Q,d,hd,he⟩ := hs J hj
  have hu (r : R) (hr : r ≠ 0) : IsUnit (algebraMap R L r) :=
    isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp hr)
  rw [hJ]
  refine IsUnit.mul (((hu a ha).inv).map (spanSingleton R⁰)) ?_
  apply isUnit_of_mul_isUnit_left (y := (Q : FractionalIdeal R⁰ L))
  rw [← coeIdeal_mul,he,coeIdeal_span_singleton]
  exact (hu d hd).map (spanSingleton R⁰)

abbrev f : K[X] := X^59 + 1
abbrev S := Curve f
abbrev e := embed f
abbrev Y := sectionY f
abbrev N (v : K[X]) := v^2 + v + f

theorem thirteenDegree : f.natDegree = 59 := by
  unfold f
  rw [← map_one (C : K →+* K[X]),natDegree_X_pow_add_C]

theorem domain : IsDomain S := ASDomain thirteenDegree
local instance : IsDomain S := domain
theorem dedekind : IsDedekindDomain S := dedekind_of_inverses (ASInverse thirteenDegree)
local instance : IsDedekindDomain S := dedekind

theorem monic_of_ne {p : K[X]} (hp : p ≠ 0) : p.Monic := by
  have h : ∀ c : K, c ≠ 0 → c = 1 := by decide
  exact h _ (leadingCoeff_ne_zero.mpr hp)

theorem Y_ne (v : K[X]) : Y v ≠ 0 :=
  fun h => one_ne_zero (show (1 : K[X]) = 0 from congrArg QuadraticAlgebra.im h)

theorem e_ne {u : K[X]} (hu : u ≠ 0) : e u ≠ 0 :=
  fun h => hu (congrArg QuadraticAlgebra.re h)

theorem N_eq (v : K[X]) : N v = QuadraticAlgebra.norm (Y v) := by
  rw [QuadraticAlgebra.norm_def]
  change v^2+v+f = (-v)*(-v)+1*(-v)*1-f*1*1
  rw [CharTwo.neg_eq, CharTwo.sub_eq_add]
  ring

theorem N_ne (v : K[X]) : N v ≠ 0 := N_eq v ▸ ASNormNe thirteenDegree (Y_ne v)

theorem e_N (v : K[X]) : e (N v) = Y v * star (Y v) := by
  rw [N_eq]
  exact QuadraticAlgebra.algebraMap_norm_eq_mul_star _

theorem star_Y (v : K[X]) : star (Y v) = Y (v+1) := by
  change star (⟨-v,1⟩ : S) = ⟨-(v+1),1⟩
  rw [QuadraticAlgebra.star_mk]
  apply QuadraticAlgebra.ext
  · change -v+1*1 = -(v+1)
    rw [CharTwo.neg_eq,CharTwo.neg_eq,mul_one]
  · exact CharTwo.neg_eq _

theorem Y_sum (v : K[X]) : Y v + Y (v+1) = 1 := by
  apply QuadraticAlgebra.ext
  · change -v + -(v+1) = 1
    rw [CharTwo.neg_eq,CharTwo.neg_eq,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  · exact CharTwo.add_self_eq_zero _

theorem N_shift (v : K[X]) : N (v+1) = N v := by
  rw [N_eq,N_eq, ← star_Y, QuadraticAlgebra.norm_star]

abbrev I (u v : K[X]) := pairIdeal f u v

theorem conjugate_pair {u v : K[X]} (h : u ∣ N v) :
    I u v * I u (v+1) = Ideal.span {e u} := by
  apply F513Half.Ideals.productPair
  · change e u ∣ Y v * Y (v+1)
    rw [← star_Y, ← e_N]
    exact map_dvd e h
  · rw [Y_sum]
    exact isUnit_one

set_option maxRecDepth 8192 in
theorem pair_drop {u g v : K[X]} (h : N v = u*g) :
    I u v * I g v = Ideal.span {Y v} := by
  have hl : e u * e g = Y v * Y (v+1) := by rw [← map_mul, ← h, e_N, star_Y]
  apply le_antisymm
  · unfold I pairIdeal
    rw [Ideal.span_pair_mul_span_pair,Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨_,hl⟩
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : e u * e g ∈ I u v * I g v :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have h2 : Y v * Y v ∈ I u v * I g v :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have ht := (I u v * I g v).add_mem h2 h1
    rwa [hl, ← mul_add, Y_sum, mul_one] at ht

theorem pair_congr {u v w : K[X]} (h : u ∣ v-w) : I u v = I u w := by
  obtain ⟨z,hz⟩ := h
  have he : Y v = Y w + e u * e (-z) := by
    rw [← map_mul]
    apply QuadraticAlgebra.ext
    · change -v = -w + u * (-z)
      linear_combination -hz
    · change (1:K[X]) = 1+0
      rw [add_zero]
  change Ideal.span {e u,Y v} = Ideal.span {e u,Y w}
  rw [he,Ideal.span_pair_add_left_mul]

theorem pair_ne (u v : K[X]) : I u v ≠ 0 := by
  intro h
  have h0 : Y v ∈ I u v := Ideal.subset_span (by simp)
  rw [h] at h0
  exact Y_ne v h0

def pair0 (u v : K[X]) : (Ideal S)⁰ :=
  ⟨I u v, mem_nonZeroDivisors_of_ne_zero (pair_ne u v)⟩

def cl (u v : K[X]) := ClassGroup.mk0 (pair0 u v)

theorem cl_congr {u v w : K[X]} (h : u ∣ v-w) : cl u v = cl u w :=
  congrArg ClassGroup.mk0 (Subtype.ext (pair_congr h))

theorem cl_drop {u g v : K[X]} (h : N v = u*g) : cl u v = (cl g v)⁻¹ :=
  ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨_,Y_ne v,pair_drop h⟩

theorem cl_shift {u v : K[X]} (h : u ∣ N v) : cl u v = (cl u (v+1))⁻¹ :=
  ClassGroup.mk0_eq_mk0_inv_iff.mpr
    ⟨_,e_ne (ne_zero_of_dvd_ne_zero (N_ne _) h),conjugate_pair h⟩

end
end F559Residue.Special
end

section
/- Adapted from Anon16Fermat5p11.Part052 by bangbangcow. -/
namespace F559Half.LocalTwo
open Polynomial GoodTwo
noncomputable section

def translate {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    {A B : D} {F G : E} (c : E)
    (ha : φ A = F+G*c-c^2) (hb : φ B = G-2*c) :
    QuadraticAlgebra D A B →+* QuadraticAlgebra E F G where
  toFun z := ⟨φ z.re-c*φ z.im,φ z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change φ 1-c*φ 0 = 1
      rw [map_one,map_zero,mul_zero,sub_zero]
    · exact map_zero _
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp; ring
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [ha,hb] <;> ring

abbrev Fiber := GoodTwo.Curve (X^59+1)
end
end F559Half.LocalTwo
end

section
/- Adapted from Anon16Fermat5p11.Part053 by bangbangcow. -/
namespace F559Residue.Mumford
open Polynomial
private abbrev F := ZMod 2
private abbrev P := Polynomial (ZMod 2)

def Reduced (A B : P) : Prop :=
  A.Monic ∧ A.natDegree ≤ 29 ∧ B.degree < (A.natDegree : WithBot ℕ) ∧
  A ∣ B^2 + B + (X^59+1)

abbrev Pairs := {t : P × P // Reduced t.1 t.2}

private noncomputable def code (A : P) : Fin 30 → F := fun i => A.coeff i.val
private theorem code_inj {A B : P} (ha : A.natDegree ≤ 29) (hb : B.natDegree ≤ 29)
    (h : code A = code B) : A=B := by
  ext i
  by_cases hi : i<30
  · exact congrFun h ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (show B.natDegree < i by omega)]

private theorem bound {A B : P} (h : Reduced A B) : B.natDegree ≤ 29 := by
  have hd : B.degree ≤ (29:WithBot ℕ) := h.2.2.1.le.trans (by exact_mod_cast h.2.1)
  exact natDegree_le_of_degree_le hd

theorem pairs_finite : Finite Pairs := by
  apply Finite.of_injective (fun p : Pairs => (code p.val.1, code p.val.2))
  rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩ h
  exact Subtype.ext (Prod.ext (code_inj ha.2.1 hc.2.1 (congrArg Prod.fst h))
    (code_inj (bound ha) (bound hc) (congrArg Prod.snd h)))
end F559Residue.Mumford


section
namespace F559Residue.Special
open Polynomial F559Half F559Half.GoodTwo Mumford
open scoped nonZeroDivisors
local instance : IsDomain S := domain
local instance : IsDedekindDomain S := dedekind

noncomputable def fromPair (t : Pairs) : ClassGroup S := cl t.val.1 t.val.2



theorem reduce (u v : K[X]) (h : u ∣ N v) :
    ∃ t : Pairs, fromPair t = cl u v := by
  have hu := ne_zero_of_dvd_ne_zero (N_ne v) h
  let r := v % u
  have hvr : u ∣ v-r := by
    unfold r
    rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  have hr : u ∣ N r := by
    rw [show N r = N v - (v-r)*(v+r+1) by unfold N; ring]
    exact dvd_sub h (dvd_mul_of_dvd_left hvr _)
  rw [cl_congr hvr]
  by_cases h3 : u.natDegree ≤ 29
  · have hr' : r.degree < (u.natDegree : WithBot ℕ) :=
      (degree_mod_lt v hu).trans_le degree_le_natDegree
    exact ⟨⟨(u,r),monic_of_ne hu,h3,hr',hr⟩,rfl⟩
  obtain ⟨g,hg⟩ := hr
  have hg' : g ∣ N r := by rw [hg]; exact dvd_mul_left _ _
  have hgd : g.natDegree < u.natDegree := by
    have hg0 := ne_zero_of_dvd_ne_zero (N_ne r) hg'
    have hrd : r.natDegree < u.natDegree := natDegree_mod_lt v (by omega)
    have ha := natDegree_add_le (r^2) r
    have hb : (N r).natDegree ≤ max (r^2+r).natDegree f.natDegree :=
      natDegree_add_le (r^2+r) f
    rw [natDegree_pow] at ha
    rw [hg, natDegree_mul hu hg0,thirteenDegree] at hb
    omega
  rw [cl_drop hg, cl_shift hg', inv_inv]
  exact reduce g (r+1) (by rw [N_shift]; exact hg')
termination_by u.natDegree

theorem normalize_nonzero (i : (Ideal S)⁰) :
    ∃ u v : K[X], u ∣ N v ∧ ClassGroup.mk0 i = cl u v := by
  obtain ⟨b,u,v,hb,hp,hi⟩ := normalPair (f:=f) (i : Ideal S) (nonZeroDivisors.coe_ne_zero i)
  have hN : f-(v^2-v) = N v := by
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
  rw [hN] at hp
  refine ⟨u,v,hp,?_⟩
  let j : (Ideal S)⁰ := ⟨Ideal.span {e b},mem_nonZeroDivisors_of_ne_zero
    (by rw [Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]; exact e_ne hb)⟩
  have hj : ClassGroup.mk0 j = 1 := by
    apply (ClassGroup.mk0_eq_one_iff j.prop).mpr
    exact ⟨e b,rfl⟩
  rw [show i = j * pair0 u v from Subtype.ext hi,map_mul,hj,one_mul]
  rfl

theorem surjective : Function.Surjective fromPair := by
  intro c
  obtain ⟨i,rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨u,v,h,he⟩ := normalize_nonzero i
  rw [he]
  exact reduce u v h

end F559Residue.Special
end

section
namespace F559Residue.Special
open Polynomial F559Half F559Half.GoodTwo Mumford
open scoped nonZeroDivisors
local instance : IsDomain S := domain
local instance : IsDedekindDomain S := dedekind
noncomputable section

abbrev σ : S ≃ₐ[K[X]] S := QuadraticAlgebra.starAlgEquiv

theorem map_I (u v : K[X]) : Ideal.map σ (I u v) = I u (v+1) := by
  change Ideal.map σ (Ideal.span {e u,Y v}) = Ideal.span {e u,Y (v+1)}
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    show σ (e u) = e u from σ.commutes _, show σ (Y v) = Y (v+1) from star_Y v]

theorem reflect_dvd {p q : K[X]} (h : e p ∣ e q) : p ∣ q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z.re, ?_⟩
  have hh : q = p*z.re + f*0*z.im := congrArg QuadraticAlgebra.re hz
  simpa using hh

theorem norm_prod {u v w z : K[X]} (hu : u ∣ N v) (hw : w ∣ N z)
    {g : S} (hg : I u v * I w (z+1) = Ideal.span {g}) :
    QuadraticAlgebra.norm g = u*w := by
  have hs := congrArg (Ideal.map σ) hg
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul, map_I, map_I] at hs
  rw [add_assoc z, CharTwo.add_self_eq_zero, add_zero] at hs
  have he : Ideal.span {e (QuadraticAlgebra.norm g)} = Ideal.span {e (u*w)} := by
    rw [show e (QuadraticAlgebra.norm g) = g * σ g from
      QuadraticAlgebra.algebraMap_norm_eq_mul_star g,← Ideal.span_singleton_mul_span_singleton,
      ← hg,← hs,map_mul,← Ideal.span_singleton_mul_span_singleton,
      ← conjugate_pair hu,← conjugate_pair hw]
    ring
  have h1 := reflect_dvd (Ideal.span_singleton_le_span_singleton.mp he.le)
  have h2 := reflect_dvd (Ideal.span_singleton_le_span_singleton.mp he.ge)
  have h3 : u*w ≠ 0 := mul_ne_zero (ne_zero_of_dvd_ne_zero (N_ne _) hu)
    (ne_zero_of_dvd_ne_zero (N_ne _) hw)
  have h4 := ne_zero_of_dvd_ne_zero h3 h2
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_of_ne h3) (monic_of_ne h4) h1
    ((monic_of_ne h4).natDegree_le_of_dvd h3 h2)



theorem im_zero {g : S} (h : (QuadraticAlgebra.norm g).natDegree ≤ 58) : g.im = 0 := by
  by_contra hn
  have hf : f ≠ 0 := by
    intro hh
    have h7 := thirteenDegree
    rw [hh,natDegree_zero] at h7
    omega
  have hs : g.re^2 + g.re*g.im = QuadraticAlgebra.norm g + f*g.im^2 := by
    rw [QuadraticAlgebra.norm_def]
    ring
  have hd := natDegree_mul hf (pow_ne_zero 2 hn)
  rw [thirteenDegree,natDegree_pow] at hd
  have he := congrArg natDegree hs
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega :
    (QuadraticAlgebra.norm g).natDegree < (f*g.im^2).natDegree)] at he
  have h1 := natDegree_mul_le (p := g.re) (q := g.im)
  have h2 := natDegree_add_le (g.re^2) (g.re*g.im)
  rw [natDegree_pow] at h2
  have h3 : (g.re*g.im).natDegree < (g.re^2).natDegree := by rw [natDegree_pow]; omega
  rw [natDegree_add_eq_left_of_natDegree_lt h3, natDegree_pow] at he
  omega

theorem im_dvd {g t : S} (h : g.im = 0) (ht : t ∈ Ideal.span {g}) : g.re ∣ t.im := by
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp ht
  refine ⟨s.im,?_⟩
  rw [hs, QuadraticAlgebra.im_mul, h]
  ring

theorem cross_dvd {u v w z : K[X]} {g : S} (h : g.im = 0)
    (hg : I u v * I w (z+1) = Ideal.span {g}) :
    g.re ∣ u ∧ g.re ∣ w ∧ g.re ∣ v-z := by
  have h1 : e u ∈ I u v := Ideal.subset_span (by simp)
  have h2 : e w ∈ I w (z+1) := Ideal.subset_span (by simp)
  have h3 : Y v ∈ I u v := Ideal.subset_span (by simp)
  have h4 : Y (z+1) ∈ I w (z+1) := Ideal.subset_span (by simp)
  have hm {a b : S} (ha : a ∈ I u v) (hb : b ∈ I w (z+1)) : g.re ∣ (a*b).im :=
    im_dvd h (by rw [← hg]; exact Ideal.mul_mem_mul ha hb)
  refine ⟨?_,?_,?_⟩
  · have he := hm h1 h4
    simpa [QuadraticAlgebra.im_mul, e, Y, embed, sectionY] using he
  · have he := hm h3 h2
    simpa [QuadraticAlgebra.im_mul, e, Y, embed, sectionY] using he
  · have he := hm h3 h4
    rw [QuadraticAlgebra.im_mul] at he
    change g.re ∣ -v*1 + 1*(-(z+1)) + 1*1*1 at he
    rw [show -v*1 + 1*(-(z+1)) + 1*1*1 = v-z by rw [CharTwo.neg_eq v];ring] at he
    exact he

theorem reduced_unique {u v w z : K[X]} (hu : Reduced u v) (hw : Reduced w z)
    (hc : cl u v = cl w z) : u = w ∧ v = z := by
  have he : cl u v = (cl w (z+1))⁻¹ := hc.trans (cl_shift hw.2.2.2)
  obtain ⟨g,hg0,hg⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp he
  change I u v * I w (z+1) = Ideal.span {g} at hg
  have hn := norm_prod hu.2.2.2 hw.2.2.2 hg
  have hi : g.im = 0 := im_zero (by
    rw [hn,natDegree_mul hu.1.ne_zero hw.1.ne_zero]
    exact Nat.add_le_add hu.2.1 hw.2.1)
  obtain ⟨h1,h2,h3⟩ := cross_dvd hi hg
  have hm := monic_of_ne (ne_zero_of_dvd_ne_zero hu.1.ne_zero h1)
  have hdu := hm.natDegree_le_of_dvd hu.1.ne_zero h1
  have hdw := hm.natDegree_le_of_dvd hw.1.ne_zero h2
  rw [QuadraticAlgebra.norm_def,hi,mul_zero,mul_zero,add_zero,sub_zero,←pow_two] at hn
  have hd := congrArg natDegree hn
  rw [natDegree_pow,natDegree_mul hu.1.ne_zero hw.1.ne_zero] at hd
  have he1 := eq_of_monic_of_dvd_of_natDegree_le hm hu.1 h1 (by omega)
  have he2 := eq_of_monic_of_dvd_of_natDegree_le hm hw.1 h2 (by omega)
  refine ⟨he1.trans he2.symm,?_⟩
  have hv := hu.2.2.1
  have hz := hw.2.2.1
  rw [he1] at hv
  rw [he2] at hz
  have hlt : (v-z).degree < g.re.degree := by
    rw [degree_eq_natDegree hm.ne_zero]
    exact (degree_sub_le _ _).trans_lt (max_lt hv hz)
  exact sub_eq_zero.mp (by by_contra h0; exact hlt.not_ge (degree_le_of_dvd h3 h0))

theorem injective : Function.Injective fromPair := by
  rintro ⟨⟨u,v⟩,hu⟩ ⟨⟨w,z⟩,hw⟩ hc
  obtain ⟨h1,h2⟩ := reduced_unique hu hw hc
  exact Subtype.ext (Prod.ext h1 h2)

def classEquiv : Pairs ≃ ClassGroup S := Equiv.ofBijective fromPair ⟨injective,surjective⟩

theorem no_two (c : ClassGroup S) (hc : c^2=1) : c=1 := by
  obtain ⟨⟨⟨u,v⟩,h⟩,rfl⟩ := surjective c
  change cl u v^2=1 at hc
  change cl u v=1
  by_cases hz : u.natDegree=0
  · have hu : u=1 := eq_one_of_monic_natDegree_zero h.1 hz
    apply (ClassGroup.mk0_eq_one_iff _).mpr
    change Submodule.IsPrincipal (I u v)
    rw [hu]
    unfold I pairIdeal
    rw [map_one,Ideal.span_insert,Ideal.span_singleton_eq_top.mpr isUnit_one,top_sup_eq]
    exact ⟨1,(Ideal.span_singleton_eq_top.mpr isUnit_one).symm⟩
  have hs : Reduced u (v+1) := by
    refine ⟨h.1,h.2.1,?_,?_⟩
    · apply lt_of_le_of_lt (degree_add_le _ _)
      apply max_lt h.2.2.1
      rw [degree_one]
      exact_mod_cast Nat.pos_of_ne_zero hz
    · change u ∣ N (v+1)
      rw [N_shift]
      exact h.2.2.2
  have he : cl u v = cl u (v+1) := by
    have hm := cl_shift (u:=u) (v:=v) h.2.2.2
    exact (eq_inv_of_mul_eq_one_right (by rw [←sq,hc] : cl u v*cl u v=1)).trans
      (by rw [hm,inv_inv])
  have h1 := (reduced_unique h hs he).2
  exact (one_ne_zero (show (1:K[X])=0 from add_left_cancel (h1.symm.trans (add_zero _).symm))).elim

theorem odd_card : Odd (Nat.card (ClassGroup S)) := by
  let _ := pairs_finite
  let _ := Finite.of_surjective fromPair surjective
  rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
  intro hd
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' (G:=ClassGroup S) 2 hd
  have he := no_two c (by simpa only [hc] using pow_orderOf_eq_one c)
  rw [he,orderOf_one] at hc
  contradiction

theorem odd_principal (i : Ideal S) (hi : i ≠ ⊥) :
    ∃ d : S, d ≠ 0 ∧ i ^ Nat.card (ClassGroup S) = Ideal.span {d} := by
  have hj : i ∈ (Ideal S)⁰ := mem_nonZeroDivisors_of_ne_zero hi
  have hp : (i ^ Nat.card (ClassGroup S)).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem hj _)).mp
    rw [← SubmonoidClass.mk_pow, map_pow]
    · exact pow_card_eq_one'
    · exact hj
  obtain ⟨d,hd⟩ := hp.principal
  refine ⟨d,?_,hd⟩
  intro h0
  rw [h0,Submodule.span_zero_singleton] at hd
  exact (pow_ne_zero _ (show i ≠ 0 from hi)) hd

end
end F559Residue.Special
end
end

section
/- Adapted from Anon16Fermat5p11.Part060 by bangbangcow. -/
namespace F559Half.Infinity
open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem principalMaxImpliesPIR {v : R} (hm : maximalIdeal R = Ideal.span {v}) :
    IsPrincipalIdealRing R := by
  apply IsPrincipalIdealRing.of_prime_ne_bot
  intro P hp hne
  have hle := IsLocalRing.le_maximalIdeal hp.ne_top
  rw [hm] at hle
  by_cases h : v ∈ P
  · exact ⟨v, le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).mpr h)⟩
  exfalso
  apply hne
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {v}) P (IsNoetherian.noetherian P)
  · intro x hx
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hle hx)
    change x ∈ Ideal.span {v}*P
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨y,(hp.mem_or_mem (hy ▸ hx)).resolve_left h,hy.symm⟩
  · rw [← hm,← Ideal.jacobson_bot]
    exact maximalIdeal_le_jacobson _

theorem specialPIR {π v : R} (hm : maximalIdeal R = Ideal.span {π,v}) :
    IsPrincipalIdealRing (R ⧸ Ideal.span {π}) := by
  let p := Ideal.span {π}
  have hp : p ≤ maximalIdeal R := by rw [hm];exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  have : p ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hp
  let _ : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr this
  let q := Ideal.Quotient.mk p
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  let _ := IsLocalRing.of_surjective' q hs
  let _ := IsLocalHom.of_surjective q hs
  change IsPrincipalIdealRing (R ⧸ p)
  apply principalMaxImpliesPIR (v:=q v)
  have hq : (maximalIdeal (R ⧸ p)).comap q = maximalIdeal R := by
    ext x
    simp only [Ideal.mem_comap,mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff]
  have h0 : q π=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [← (maximalIdeal (R ⧸ p)).map_comap_of_surjective q hs,hq,hm,Ideal.map_span,
      Set.image_insert_eq,Set.image_singleton,h0,Ideal.span_insert_zero]

theorem localPrincipal {π v : R} (hm : maximalIdeal R = Ideal.span {π,v})
    (L : Ideal R) (hsat : ∀ x : R, π*x ∈ L → x ∈ L) : L.IsPrincipal := by
  let _ := specialPIR hm
  let q := Ideal.Quotient.mk (Ideal.span {π})
  let y := Submodule.IsPrincipal.generator (L.map q)
  obtain ⟨a,ha,h⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
    (show y ∈ L.map q from Submodule.IsPrincipal.generator_mem _)
  refine ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson (I:=Ideal.span {π}) (IsNoetherian.noetherian L)
  · rw [← Ideal.jacobson_bot]
    apply le_trans _ (maximalIdeal_le_jacobson _)
    rw [hm]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  intro x hx
  obtain ⟨b,hb⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd (L.map q)).mp
    (Ideal.mem_map_of_mem q hx)
  obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) b
  have h0 : q (x-a*z)=0 := by rw [map_sub,map_mul,h]; exact sub_eq_zero.mpr hb
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hw' : w ∈ L := hsat w (by rw [← hw]; exact L.sub_mem hx (L.mul_mem_right _ ha))
  change x ∈ Ideal.span {a} ⊔ Ideal.span {π}*L
  exact Submodule.mem_sup.mpr ⟨a*z,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),π*w,
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hw', by linear_combination -hw⟩

end F559Half.Infinity
end

section
/- Adapted from Anon16Fermat5p11.Part061 by bangbangcow. -/
namespace F559Half.CLocalTwo
open Polynomial GoodTwo
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open LocalTwo (translate)
noncomputable section

abbrev Integral := QuadraticAlgebra B[X] (X^59+5^58) (-186264514923095703125)
abbrev Rational := QuadraticAlgebra ℚ[X] (X^59 - C (-(5^59/4))) 0
abbrev Fiber := LocalTwo.Fiber
def shift : ℚ[X] := C (186264514923095703125/2)

def red : Integral →+* Fiber := by
  refine translate downP 0 ?_ ?_
  · rw [map_add,map_pow,map_pow,map_ofNat]
    have h5 : (5:K[X])=1 := by
      rw [← map_ofNat (C : K →+* K[X]) 5,show (5:K)=1 by decide,map_one]
    rw [h5,show downP X=X from Polynomial.map_X _]
    ring
  · rw [map_neg,map_ofNat,← map_ofNat (C : K →+* K[X]) 186264514923095703125,← map_neg,
      show (-(186264514923095703125:K))=1 by decide,map_one]
    ring

def inc : Integral →+* Rational := by
  refine translate upP shift ?_ ?_
  · rw [map_add,map_pow,map_pow,map_ofNat,show upP X=X from Polynomial.map_X _]
    unfold shift
    rw [zero_mul,add_zero,← map_pow,sub_sub]
    rw [show (5:ℚ[X])=C 5 by rw [map_ofNat], ← map_pow,← map_add]
    have he : -(5^59/4:ℚ)+(186264514923095703125/2)^2 = -(5^58:ℚ) := by norm_num
    rw [he,map_neg];ring
  · rw [map_neg,map_ofNat,zero_sub]
    unfold shift
    rw [← map_ofNat (C : ℚ →+* ℚ[X]) 186264514923095703125,← map_ofNat (C : ℚ →+* ℚ[X]) 2,← map_mul]
    norm_num

theorem incInj : Function.Injective inc := by
  intro x y he
  have him : upP x.im = upP y.im := congrArg QuadraticAlgebra.im he
  have hre : upP x.re - shift * upP x.im = upP y.re - shift * upP y.im :=
    congrArg QuadraticAlgebra.re he
  rw [him] at hre
  exact QuadraticAlgebra.ext (upPInj (sub_left_inj.mp hre)) (upPInj him)

theorem redSurj : Function.Surjective red := by
  intro z
  obtain ⟨x,hx⟩ := downPSurj z.re
  obtain ⟨y,hy⟩ := downPSurj z.im
  refine ⟨⟨x,y⟩,QuadraticAlgebra.ext ?_ hy⟩
  change downP x - 0*downP y=z.re
  rw [zero_mul,sub_zero,hx]

theorem redKer : RingHom.ker red = Ideal.span {(2:Integral)} := by
  apply Ideal.ext
  intro z
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro h
    have he : downP z.re - 0*downP z.im=0 := congrArg QuadraticAlgebra.re h
    have hi : downP z.im=0 := congrArg QuadraticAlgebra.im h
    rw [zero_mul,sub_zero] at he
    obtain ⟨x,hx⟩ := downPKer.mp he
    obtain ⟨y,hy⟩ := downPKer.mp hi
    refine ⟨⟨x,y⟩,?_⟩
    apply QuadraticAlgebra.ext <;> simp [hx,hy,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  · rintro ⟨w,rfl⟩
    rw [map_mul,map_ofNat,show (2:Fiber)=0 by
      rw [←map_ofNat (algebraMap K[X] Fiber) 2,←map_ofNat (C : K →+* K[X]) 2,
        show (2:K)=0 by decide,map_zero,map_zero],zero_mul]


theorem denomChart (z : Rational) : ∃ (n : ℕ) (x : Integral), z*2^n=inc x := by
  obtain ⟨m,a,ha⟩ := clearP (z.re+shift*z.im)
  obtain ⟨n,b,hb⟩ := clearP z.im
  refine ⟨m+n,⟨a*2^n,b*2^m⟩,?_⟩
  rw [← map_ofNat (algebraMap ℚ[X] Rational) 2, ← map_pow]
  apply QuadraticAlgebra.ext
  · change z.re*2^(m+n)+(X^59-C (-(5^59/4)))*z.im*0=upP (a*2^n)-shift*upP (b*2^m)
    rw [map_mul,map_mul,map_pow,map_pow,map_ofNat,←ha,←hb,pow_add]
    ring
  · change z.re*0+z.im*2^(m+n)+0*z.im*0=upP (b*2^m)
    rw [map_mul,map_pow,map_ofNat,←hb,pow_add]
    ring

abbrev chartAlgebra : Algebra Integral Rational := inc.toAlgebra
local instance : Algebra Integral Rational := chartAlgebra

theorem awayChart : IsLocalization.Away (2:Integral) Rational := by
  apply IsLocalization.Away.mk
  · rw [map_ofNat,←map_ofNat (algebraMap ℚ[X] Rational) 2,←map_ofNat (C : ℚ →+* ℚ[X]) 2]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ)≠0)).map _).map _
  · intro x
    rw [map_ofNat]
    exact denomChart x
  · intro a b e
    exact ⟨0,by rw [incInj (show inc a=inc b from e)]⟩

theorem rationalNormNe {z : Rational} (hz : z ≠ 0) : QuadraticAlgebra.norm z ≠ 0 := by
  let f : ℚ[X] := X^59-C (-(5^59/4))
  have hd : f.natDegree=59 := natDegree_X_pow_sub_C _
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2=f*z.im^2 := by unfold f; linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by rw [hh,he];ring)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hh' := congrArg natDegree hh
  rw [natDegree_pow,natDegree_mul hf (pow_ne_zero 2 he),hd,natDegree_pow] at hh'
  omega

theorem rationalDomain : IsDomain Rational := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b h
  by_contra! hh
  have hn := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hn
  exact mul_ne_zero (rationalNormNe hh.1) (rationalNormNe hh.2) hn

theorem integralDomain : IsDomain Integral := by
  let _ := rationalDomain
  exact Function.Injective.isDomain inc incInj

theorem integralNoetherian : IsNoetherianRing Integral := by
  have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  have _ : IsScalarTower B[X] Integral Integral := by
    refine ⟨?_⟩
    intro r x y
    change (r • x)*y=r • (x*y)
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,smul_eq_mul] <;> ring
  exact IsNoetherianRing.of_finite B[X] Integral

theorem twoNe : (2:Integral) ≠ 0 := by
  intro h
  have hh := congrArg inc h
  rw [map_ofNat,map_zero] at hh
  have h2 : (2:ℚ[X])=0 := congrArg QuadraticAlgebra.re hh
  norm_num at h2

theorem chartThirteen : (X^59+1 : K[X]).natDegree = 59 := by
  rw [← map_one (C : K →+* K[X]),natDegree_X_pow_add_C]

theorem contractMul (I J : Ideal Rational) :
    (I*J).comap inc = I.comap inc * J.comap inc := by
  let _ := awayChart
  let _ := integralDomain
  let _ := integralNoetherian
  exact underMulGoodTwo chartThirteen redSurj twoNe redKer I J

theorem contractPow (I : Ideal Rational) (n : ℕ) :
    (I^n).comap inc = (I.comap inc)^n := by
  let _ := awayChart
  let _ := integralDomain
  let _ := integralNoetherian
  exact underPowGoodTwo chartThirteen redSurj twoNe redKer I n

end
end F559Half.CLocalTwo
end

section
/- Adapted from Anon16Fermat5p11.Part068 by bangbangcow. -/
namespace F559Half.Overlap
open Polynomial GoodTwo LocalTwo F559BoundedPole
noncomputable section

theorem qaBounds {D : Type*} [CommRing D] [IsDomain D] {f h : D[X]}
    (hf : f.natDegree=59) (hm : f.Monic) (hh : h.natDegree ≤ 29)
    (z : QuadraticAlgebra D[X] f h) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  have he : z.norm=normPoly f (-h) z.re z.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hh' : (-h).natDegree ≤ 29 := by rwa [natDegree_neg]
  rw [he]
  by_cases hb : z.im=0
  · simp [hb,normPoly,Bounded,Weight,natDegree_pow]
    rintro e; rw [e,natDegree_zero];omega
  by_cases ha : z.re=0
  · rw [(norm_odd hf hm hh' hb (Or.inl ha)).1]
    simp [ha,hb,Bounded,Weight]
  by_cases hl : 2*z.re.natDegree < 2*z.im.natDegree+59
  · rw [(norm_odd hf hm hh' hb (Or.inr hl)).1]
    simp [ha,hb,Bounded,Weight]
    omega
  · have hl' : 2*z.im.natDegree+59<2*z.re.natDegree := by omega
    rw [(norm_even hf hh' ha (Or.inr hl')).1]
    simp [ha,hb,Bounded,Weight]
    omega

theorem fiberBounds (z : Fiber) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  apply qaBounds CLocalTwo.chartThirteen
  · rw [←map_one (C : K →+* K[X])]
    exact monic_X_pow_add_C _ (by decide)
  · rw [natDegree_one];decide

end
end F559Half.Overlap
end

section
/- Adapted from Anon16Fermat5p11.Part069 by bangbangcow. -/
namespace F559Half.CInfinity
open Polynomial GoodTwo IsLocalRing
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open Infinity (localPrincipal)

noncomputable section
abbrev A := QuadraticAlgebra B[X] (X+5^58*X^60) (-186264514923095703125*X^30)
def base : B[X] →+* A := algebraMap _ _
def t : A := base X
def v : A := ⟨0,1⟩

theorem reverseEq : t*(1+5^58*t^59)=v*(v+186264514923095703125*t^30) := by
  have he : v*v=base (X+5^58*X^60)+base (-186264514923095703125*X^30)*v := by
    apply QuadraticAlgebra.ext
    · change 0*0+(X+5^58*X^60)*1*1=X+5^58*X^60+((-186264514923095703125*X^30)*0+(X+5^58*X^60)*0*1)
      ring
    · change 0*1+1*0+(-186264514923095703125*X^30)*1*1=0+((-186264514923095703125*X^30)*1+0*0+(-186264514923095703125*X^30)*0*1)
      ring
  simp only [map_add,map_mul,map_pow,map_neg,map_ofNat] at he
  unfold t
  linear_combination -he

def val : A →+* K where
  toFun z := down (z.re.eval 0)
  map_zero' := by change down ((0:B[X]).eval 0)=0; simp
  map_one' := by change down ((1:B[X]).eval 0)=1; simp
  map_add' x y := by simp
  map_mul' x y := by simp

theorem vt : val t=0 := by change down ((X:B[X]).eval 0)=0; simp
theorem vv : val v=0 := by change down ((0:B[X]).eval 0)=0; simp
theorem v2 : val 2=0 := by rw [map_ofNat];decide

def center := RingHom.ker val
instance : center.IsPrime := RingHom.ker_isPrime _
abbrev Stalk := Localization.AtPrime center
def j : A →+* Stalk := algebraMap _ _

theorem stalkNoetherian : IsNoetherianRing Stalk := by
  have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  have _ : IsScalarTower B[X] A A := by
    refine ⟨?_⟩
    intro r x y
    change (r • x)*y=r • (x*y)
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,smul_eq_mul] <;> ring
  have _ : IsNoetherianRing A := IsNoetherianRing.of_finite B[X] A
  exact IsLocalization.isNoetherianRing center.primeCompl Stalk inferInstance

theorem tDvd : j v ∣ j t := by
  have hu : IsUnit (j (1+5^58*t^59)) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff Stalk center _).mpr
    change val (1+5^58*t^59) ≠ 0
    rw [map_add,map_one,map_mul,map_pow,map_pow,vt,zero_pow (by decide : 59≠0),mul_zero,add_zero]
    exact one_ne_zero
  apply hu.dvd_mul_right.mp
  rw [← map_mul,reverseEq,map_mul]
  exact dvd_mul_right _ _

theorem closedPoint : maximalIdeal Stalk = Ideal.span {2,j v} := by
  have hm : maximalIdeal Stalk = center.map j := Localization.AtPrime.map_eq_maximalIdeal.symm
  rw [hm]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro z hz
    let P := Ideal.span {(2:Stalk),j v}
    change j z ∈ P
    have h2 : (2:Stalk) ∈ P := Ideal.subset_span (by simp)
    have hv : j v ∈ P := Ideal.subset_span (by simp)
    have ht : j t ∈ P := by
      obtain ⟨w,hw⟩ := tDvd
      rw [hw]
      exact P.mul_mem_right _ hv
    change down (z.re.eval 0)=0 at hz
    rw [← coeff_zero_eq_eval_zero] at hz
    obtain ⟨b,hb⟩ := downKer.mp hz
    obtain ⟨p,hp⟩ := X_dvd_sub_C (p:=z.re)
    have he : z=base (C (z.re.coeff 0))+t*base p+v*base z.im := by
      unfold t
      rw [← map_mul]
      apply QuadraticAlgebra.ext
      · change z.re=C (z.re.coeff 0)+X*p+(0*z.im+(X+5^58*X^60)*1*0)
        linear_combination hp
      · change z.im=0+0+(0*0+1*z.im+(-186264514923095703125*X^30)*1*0)
        ring
    rw [he,hb,map_add,map_add,map_mul,map_mul,map_mul,map_mul,map_mul,map_ofNat,map_ofNat,map_ofNat]
    exact P.add_mem (P.add_mem (P.mul_mem_right _ h2) (P.mul_mem_right _ ht)) (P.mul_mem_right _ hv)
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,SetLike.mem_coe] at hx ⊢
    rcases hx with rfl|rfl
    · rw [←map_ofNat j 2]
      exact Ideal.mem_map_of_mem j (show (2:A) ∈ center from v2)
    · exact Ideal.mem_map_of_mem j (show v ∈ center from vv)

theorem stalkPrincipal (L : Ideal Stalk) (hs : ∀ x : Stalk, 2*x ∈ L → x ∈ L) :
    L.IsPrincipal := by
  let _ := stalkNoetherian
  exact localPrincipal (R:=Stalk) (π:=2) (v:=j v) closedPoint L hs

theorem puncturedInfinityPIR (S : Type*) [CommRing S] [Algebra Stalk S]
    [IsLocalization.Away (2:Stalk) S] : IsPrincipalIdealRing S := by
  constructor
  intro I
  have hs : ∀ x : Stalk, 2*x ∈ I.under Stalk → x ∈ I.under Stalk := by
    intro x hx
    rw [Ideal.mem_under,map_mul] at hx
    exact (I.unit_mul_mem_iff_mem (IsLocalization.Away.algebraMap_isUnit 2)).mp hx
  have hh := stalkPrincipal _ hs
  have he := hh.map_ringHom (algebraMap Stalk S)
  rwa [IsLocalization.map_under (.powers (2:Stalk)) S I] at he

end
end F559Half.CInfinity
end

section
/- Adapted from Anon16Fermat5p11.Part077 by bangbangcow. -/
namespace F559Half.LocalTwo
open Polynomial F559Half.GoodTwo F559Half.Overlap F559BoundedPole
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
end F559Half.LocalTwo
end

section
/- Adapted from Anon16Fermat5p11.Part078 by bangbangcow. -/
section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section

def affine : B[X] →+* Integral := algebraMap _ _
def z : Integral := ⟨0,1⟩
def polyUnits : Submonoid B[X] where
  carrier := {p | down p.leadingCoeff ≠ 0}
  one_mem' := by simp
  mul_mem' {p q} hp hq := by
    change down (p*q).leadingCoeff ≠ 0
    rw [leadingCoeff_mul,map_mul]
    exact mul_ne_zero hp hq
def S := polyUnits.map affine
abbrev W := Localization S
def ρ : Integral →+* W := algebraMap _ _
def ψ := ρ.comp affine
def x : W := ψ X

theorem monicUnit (p : B[X]) (hp : p ∈ polyUnits) : IsUnit (ψ p) :=
  IsLocalization.map_units W (⟨affine p,p,hp,rfl⟩ : S)
theorem xUnit : IsUnit x := monicUnit X (by change down (X:B[X]).leadingCoeff ≠ 0; simp)
local instance ix : Invertible x := xUnit.invertible
def evalT : B[X] →+* W := eval₂RingHom (ψ.comp C) (⅟x)

theorem evalX (p : B[X]) : eval₂ (ψ.comp C) x p = ψ p := by
  have h : eval₂RingHom (ψ.comp C) x=ψ := by
    apply Polynomial.ringHom_ext
    · intro a
      change eval₂ (ψ.comp C) x (C a) = _
      rw [eval₂_C];rfl
    · change eval₂ (ψ.comp C) x X = _
      rw [eval₂_X];rfl
  exact DFunLike.congr_fun h p

theorem reflectX (p : B[X]) : evalT p.reverse*x^p.natDegree = ψ p := by
  rw [←evalX]
  exact eval₂_reverse_mul_pow (ψ.comp C) x p

theorem reflectT (p : B[X]) : ψ p.reverse*(⅟x)^p.natDegree=evalT p := by
  have h := eval₂_reverse_mul_pow (ψ.comp C) (⅟x) p
  rw [invOf_invOf,evalX] at h
  exact h

theorem evalTUnit (p : B[X]) (hp : down (p.coeff 0) ≠ 0) : IsUnit (evalT p) := by
  have h : p.reverse.coeff p.natDegree=p.coeff 0 := by
    rw [coeff_reverse,revAt_le le_rfl,tsub_self]
  have hne : p.reverse.coeff p.natDegree ≠ 0 := by intro e; exact hp (by rw [← h,e,map_zero])
  have hd := le_antisymm (reverse_natDegree_le p) (le_natDegree_of_ne_zero hne)
  have hg : p.reverse ∈ polyUnits := by
    change down p.reverse.leadingCoeff ≠ 0
    rw [leadingCoeff,hd,h]
    exact hp
  rw [←reflectT]
  exact (monicUnit _ hg).mul ((isUnit_of_invertible (⅟x)).pow _)

set_option maxRecDepth 8192 in
theorem zEquation : z*z=affine (X^59+5^58)-186264514923095703125*z := by
  apply QuadraticAlgebra.ext
  · change 0*0+(X^59+5^58)*1*1=X^59+5^58-(186264514923095703125*0+(X^59+5^58)*0*1)
    ring
  · change 0*1+1*0+(-186264514923095703125)*1*1=0-(186264514923095703125*1+0*0+(-186264514923095703125)*0*1)
    ring

def y := ρ z * (⅟x)^30

theorem yEquation : y*y=evalT (X+5^58*X^60)+evalT (-186264514923095703125*X^30)*y := by
  have h := congrArg ρ zEquation
  rw [map_mul,map_sub,map_mul,map_ofNat] at h
  change ρ z*ρ z= ψ (X^59+5^58)-186264514923095703125*ρ z at h
  rw [map_add,map_pow,map_pow,map_ofNat] at h
  change ρ z*ρ z=x^59+5^58-186264514923095703125*ρ z at h
  have hx : x^59*(⅟x)^59=1 := by rw [←mul_pow,mul_invOf_self,one_pow]
  simp only [map_add,map_mul,map_pow,map_ofNat,map_neg,
    show evalT X=⅟x from eval₂_X _ _]
  unfold y
  calc
    _ = (ρ z*ρ z)*(⅟x)^60 := by ring
    _ = (x^59*(⅟x)^59)*(⅟x)+5^58*(⅟x)^60 + -(186264514923095703125:W)*(⅟x)^30*(ρ z*(⅟x)^30) := by rw [h];ring
    _ = _ := by rw [hx];ring

def raw : A →+* W where
  toFun a := evalT a.re+evalT a.im*y
  map_zero' := by simp
  map_one' := by change evalT 1+evalT 0*y=1; simp
  map_add' a b := by simp;ring
  map_mul' a b := by
    have hy := yEquation
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul] at hy ⊢
    calc
      _ = evalT a.re * evalT b.re +
          (evalT a.re*evalT b.im+evalT a.im*evalT b.re)*y +
          evalT a.im*evalT b.im*(y*y) := by rw [hy];ring
      _ = _ := by ring

theorem rawBase (p : B[X]) : raw (base p)=evalT p := by
  change evalT p+evalT 0*y=evalT p
  simp

theorem rawUnit (a : center.primeCompl) : IsUnit (raw a) := by
  have ha : val a.val ≠ 0 := a.prop
  have h0 : down ((QuadraticAlgebra.norm a.val).coeff 0) ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, QuadraticAlgebra.norm_def]
    change down (a.val.re.eval 0) ≠ 0 at ha
    simp [ha]
  have hu := (rawBase (QuadraticAlgebra.norm a.val)).symm ▸ evalTUnit _ h0
  change IsUnit (raw (algebraMap B[X] A (QuadraticAlgebra.norm a.val))) at hu
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

def gluing : Stalk →+* W := IsLocalization.lift rawUnit
theorem glue (a : A) : gluing (j a)=raw a := IsLocalization.lift_eq rawUnit _

end
end F559Half.COverlap
end

section
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section
local instance : Invertible x := ix
local instance : Algebra Integral Rational := chartAlgebra

theorem homogenize (a : Integral) : ∃ (b : A) (n : ℕ), raw b*x^n=ρ a := by
  let m := a.re.natDegree
  let n := a.im.natDegree
  let p := a.re.reverse * X^(n+30)
  let q := a.im.reverse * X^m
  refine ⟨⟨p,q⟩,m+n+30,?_⟩
  have hr : a=affine a.re + affine a.im * z := by
    apply QuadraticAlgebra.ext
    · change a.re=a.re+(a.im*0+(X^59+5^58)*0*1)
      ring
    · change a.im=0+(a.im*1+0*0+(-186264514923095703125)*0*1)
      ring
  have hh : ρ a=ψ a.re + ψ a.im*ρ z := by
    change ρ a=ρ (affine a.re)+ρ (affine a.im)*ρ z
    rw [←map_mul,←map_add,←hr]
  change (evalT p+evalT q*y)*x^(m+n+30)=ρ a
  unfold p q y
  rw [map_mul,map_pow,map_mul,map_pow,show evalT X=⅟x from eval₂_X _ _]
  have h1 (k : ℕ) : (⅟x)^k*x^k=1 := by rw [←mul_pow,invOf_mul_self,one_pow]
  calc
    _ = (evalT a.re.reverse*x^m)*((⅟x)^(n+30)*x^(n+30)) +
         (evalT a.im.reverse*x^n)*ρ z*((⅟x)^(m+30)*x^(m+30)) := by simp only [pow_add];ring
    _ = ρ a := by rw [h1,h1, mul_one,mul_one,show evalT a.re.reverse*x^m=ψ a.re from reflectX _,
                       show evalT a.im.reverse*x^n=ψ a.im from reflectX _,hh]

theorem scaledCover (w : W) : ∃ (b : Stalk) (u : W), IsUnit u ∧ gluing b=w*u := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq S w
  obtain ⟨b,n,he⟩ := homogenize a
  have hn := xUnit.pow n
  obtain ⟨y,hy⟩ := hn.exists_right_inv
  refine ⟨j b,ρ s*y, (IsLocalization.map_units W s).mul (isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans hy⟩),?_⟩
  rw [glue,← mul_assoc]
  change raw b=IsLocalization.mk' W a s * algebraMap Integral W s * y
  rw [IsLocalization.mk'_spec]
  change raw b=ρ a*y
  rw [← he,mul_assoc,hy,mul_one]

theorem glueContraction (J : Ideal W) : (J.comap gluing).map gluing = J := by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl)
  intro w hw
  obtain ⟨b,u,hu,hb⟩ := scaledCover w
  apply (Ideal.mul_unit_mem_iff_mem _ hu).mp
  rw [←hb]
  exact Ideal.mem_map_of_mem _ (show gluing b ∈ J by rw [hb];exact J.mul_mem_right _ hw)

theorem satExtend {I : Ideal Integral} (hi : ∀ x : Integral, 2*x ∈ I → x ∈ I) :
    ∀ w : W, 2*w ∈ I.map ρ → w ∈ I.map ρ := by
  intro w hw
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq S w
  have hs : IsUnit (ρ s) := IsLocalization.map_units W s
  have he : IsLocalization.mk' W a s * ρ s=ρ a := IsLocalization.mk'_spec W a s
  have h := (I.map ρ).mul_mem_right (ρ s) hw
  rw [mul_assoc,he,←map_ofNat ρ 2,←map_mul] at h
  obtain ⟨b,hb,hh⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S W I (2*a)).mp h
  rw [mul_left_comm] at hh
  apply (Ideal.mul_unit_mem_iff_mem _ hs).mp
  rw [he]
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff S W I a).mpr ⟨b,hb,hi _ hh⟩

set_option maxRecDepth 8192 in
theorem onOverlap {I : Ideal Integral} (hi : ∀ x : Integral, 2*x ∈ I → x ∈ I) :
    (I.map ρ).IsPrincipal := by
  have hs : ∀ x : Stalk, 2*x ∈ (I.map ρ).comap gluing → x ∈ (I.map ρ).comap gluing := by
    intro x hx
    rw [Ideal.mem_comap,map_mul,map_ofNat] at hx
    exact satExtend hi _ hx
  have hh := (stalkPrincipal _ hs).map_ringHom gluing
  rwa [glueContraction] at hh

theorem principalAtInfinity (I : Ideal Rational) : ((I.comap inc).map ρ).IsPrincipal := by
  apply onOverlap
  intro x hx
  rw [Ideal.mem_comap,map_mul] at hx
  have h : IsUnit (inc 2) := by
    let _ := awayChart
    exact IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
  exact (I.unit_mul_mem_iff_mem h).mp hx

end
end F559Half.COverlap
end
end

section
/- Adapted from Anon16Fermat5p11.Part083 by bangbangcow. -/
namespace F559Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
noncomputable section
local instance : Algebra Integral Rational := chartAlgebra

theorem clearFinite (I L : Ideal Integral) (h : I.map ρ ≤ L.map ρ) :
    ∃ s : S, ∀ a ∈ I, s.val*a ∈ L := by
  let _ := integralNoetherian
  have hh : ∀ J : Ideal Integral, J.FG →
      (J.map ρ ≤ L.map ρ → ∃ s : S, ∀ a ∈ J, s.val*a ∈ L) := by
    apply Submodule.fg_induction
    · intro x hx
      have h1 : ρ x ∈ L.map ρ := hx (Ideal.mem_map_of_mem ρ
        (show x ∈ Ideal.span {x} from Ideal.subset_span (by simp)))
      obtain ⟨s,hs,h2⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S W L x).mp h1
      refine ⟨⟨s,hs⟩,?_⟩
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (show a ∈ Ideal.span {x} from ha)
      change s*(x*b) ∈ L
      rw [←mul_assoc]
      exact L.mul_mem_right _ h2
    · intro J K _ _ hJ hK hsup
      obtain ⟨s,hs⟩ := hJ ((Ideal.map_mono le_sup_left).trans hsup)
      obtain ⟨u,hu⟩ := hK ((Ideal.map_mono le_sup_right).trans hsup)
      refine ⟨s*u,?_⟩
      intro a ha
      obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
      change (s.val*u.val)*(b+c) ∈ L
      rw [mul_add,mul_comm s.val u.val, mul_assoc u.val s.val b,mul_comm u.val s.val,mul_assoc]
      exact L.add_mem (L.mul_mem_left _ (hs b hb)) (L.mul_mem_left _ (hu c hc))
  exact hh I (IsNoetherian.noetherian I) h

theorem clearGenerator (I : Ideal Integral) (h : (I.map ρ).IsPrincipal) :
    ∃ a ∈ I, ∃ p : B[X], p ∈ polyUnits ∧ ∀ b ∈ I, a ∣ affine p*b := by
  let y := Submodule.IsPrincipal.generator (I.map ρ)
  have hy : y ∈ I.map ρ := Submodule.IsPrincipal.generator_mem _
  obtain ⟨⟨⟨a,ha⟩,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff S W).mp hy
  have hI : I.map ρ = (Ideal.span {a}).map ρ := by
    rw [Ideal.map_span,Set.image_singleton]
    change y*ρ s=ρ a at he
    have hu : IsUnit (ρ s) := IsLocalization.map_units W s
    rw [←he,Ideal.span_singleton_mul_right_unit hu]
    exact (Ideal.span_singleton_generator _).symm
  obtain ⟨⟨b,⟨p,hp,rfl⟩⟩,hb⟩ := clearFinite I _ hI.le
  exact ⟨a,ha,p,hp,fun t ht => Ideal.mem_span_singleton.mp (hb t ht)⟩

theorem clearRational (I : Ideal Rational) :
    ∃ a ∈ I, ∃ p : B[X], p ∈ polyUnits ∧ ∀ x ∈ I, a ∣ inc (affine p)*x := by
  obtain ⟨b,hb,p,hp,hd⟩ := clearGenerator _ (principalAtInfinity I)
  refine ⟨inc b,hb,p,hp,?_⟩
  intro x hx
  obtain ⟨n,t,ht⟩ := denomChart x
  have ht' : t ∈ I.comap inc := by rw [Ideal.mem_comap,←ht];exact I.mul_mem_right _ hx
  have h := map_dvd inc (hd t ht')
  rw [map_mul,←ht,←mul_assoc] at h
  have hu : IsUnit (2:Rational) := by
    let _ := awayChart
    have he := IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
    rwa [map_ofNat] at he
  exact (hu.pow n).dvd_mul_right.mp h

theorem unitLC {b : B} (hb : down b ≠ 0) : IsUnit b := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq M b
  have ha : a ∈ M := by
    intro h
    apply hb
    apply (IsLocalization.lift_mk'_spec (S:=B) oddUnit a 0 s).mpr
    rw [mul_zero]
    exact h
  have hh : IsUnit (algebraMap ℤ B a) := IsLocalization.map_units B (⟨a,ha⟩ : M)
  rw [←IsLocalization.mk'_spec B a s] at hh
  exact isUnit_of_mul_isUnit_left hh

theorem clearMonic (I : Ideal Rational) :
    ∃ a ∈ I, ∃ p : B[X], p.Monic ∧ ∀ x ∈ I, a ∣ inc (affine p)*x := by
  obtain ⟨a,ha,p,hp,hd⟩ := clearRational I
  obtain ⟨c,hc⟩ := (unitLC (b:=p.leadingCoeff) hp).exists_right_inv
  refine ⟨a,ha,p*C c,?_,?_⟩
  · rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,hc]
  · intro t ht
    rw [map_mul,map_mul,mul_comm (inc (affine p)),mul_assoc]
    exact dvd_mul_of_dvd_right (hd t ht) _

theorem affineNe {p : B[X]} (hp : p.Monic) : inc (affine p) ≠ 0 := by
  intro h
  rw [←map_zero inc] at h
  exact hp.ne_zero (congrArg QuadraticAlgebra.re (incInj h))

theorem normalizeIdeal (I : Ideal Rational) (hi : I ≠ ⊥) :
    ∃ (J : Ideal Rational) (p : B[X]) (a : Rational),
      p.Monic ∧ inc (affine p) ∈ J ∧ a ≠ 0 ∧
      Ideal.span {a}*J = Ideal.span {inc (affine p)}*I := by
  let _ := rationalDomain
  obtain ⟨a,ha,p,hp,hd⟩ := clearMonic I
  let r := inc (affine p)
  have hn : a ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro t ht
    have hu := hd t ht
    rw [e,zero_dvd_iff] at hu
    exact (mul_eq_zero.mp hu).resolve_left (affineNe hp)
  let J := (Ideal.span {r}*I).colon {a}
  refine ⟨J,p,a,hp,?_,hn,?_⟩
  · exact Submodule.mem_colon_singleton.mpr (Ideal.mem_span_singleton_mul.mpr ⟨a,ha,rfl⟩)
  · apply Ideal.ext
    intro t
    rw [Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mul_comm a z]
      exact Submodule.mem_colon_singleton.mp hz
    · intro ht
      obtain ⟨x,hx,rfl⟩ := Ideal.mem_span_singleton_mul.mp ht
      obtain ⟨b,hb⟩ := hd x hx
      refine ⟨b,Submodule.mem_colon_singleton.mpr ?_,hb.symm⟩
      change b*a ∈ Ideal.span {inc (affine p)}*I
      rw [mul_comm b a,←hb]
      exact Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩

end
end F559Half.COverlap
end
