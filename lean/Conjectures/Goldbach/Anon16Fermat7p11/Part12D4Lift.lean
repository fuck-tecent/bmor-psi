import Conjectures.Goldbach.Anon16Fermat7p11.Part10LocalD4

noncomputable section
namespace F711.J4
open Polynomial LocalC Descent
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

section
variable {F : Type} [CommRing F] [IsDomain F] {f : F[X]}

theorem pole_iff (hf : f.natDegree = 11) (a : Ext f) (d : ℕ) :
    a.norm.natDegree ≤ d ↔ 2*a.re.natDegree ≤ d ∧
      (a.im ≠ 0 → 11+2*a.im.natDegree ≤ d) := by
  constructor
  · intro h
    exact ⟨(norm_bounds hf a).1.trans h, fun e => ((norm_bounds hf a).2 e).trans h⟩
  rintro ⟨h,g⟩
  rw [norm]
  apply (natDegree_sub_le _ _).trans
  refine max_le (by rw [natDegree_pow]; exact h) ?_
  by_cases e : a.im = 0
  · simp [e]
  apply natDegree_mul_le.trans
  rw [hf,natDegree_pow]
  exact g e

theorem pole_sub (hf : f.natDegree = 11) {a b : Ext f} {d : ℕ}
    (ha : a.norm.natDegree ≤ d) (hb : b.norm.natDegree ≤ d) :
    (a-b).norm.natDegree ≤ d := by
  rw [pole_iff hf] at ha hb ⊢
  simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]
  constructor
  · have := natDegree_sub_le a.re b.re
    omega
  intro hn
  by_cases ea : a.im = 0
  · rw [ea,zero_sub,natDegree_neg]
    exact hb.2 (by intro h; simp [h,ea] at hn)
  by_cases eb : b.im = 0
  · rw [eb,sub_zero]
    exact ha.2 ea
  have := natDegree_sub_le a.im b.im
  have := ha.2 ea
  have := hb.2 eb
  omega

def con (f : F[X]) : F →+* Ext f := (alg f).comp C

omit [IsDomain F] in
theorem norm_con (c : F) : (con f c).norm = C c ^ 2 := by
  rw [norm]
  change C c ^ 2 - f * 0 ^ 2 = _
  simp

theorem pole_con {c : F} (hc : c ≠ 0) (x : Ext f) :
    (con f c*x).norm.natDegree = x.norm.natDegree := by
  rw [map_mul,norm_con,← map_pow,natDegree_C_mul (pow_ne_zero _ hc)]

theorem pole_const (hf : f.natDegree = 11) {a : Ext f} (ha : a.norm.natDegree = 0) :
    ∃ c, a = con f c := by
  have ⟨h,g⟩ := (pole_iff hf a 0).mp ha.le
  refine ⟨a.re.coeff 0, QuadraticAlgebra.ext (eq_C_of_natDegree_eq_zero (by omega)) ?_⟩
  exact by_contra (fun h => by have := g h; omega)

theorem norm_nonzero (hf : f.natDegree = 11) {a : Ext f} (ha : a ≠ 0) : a.norm ≠ 0 := by
  rw [norm]
  intro h
  exact ha (QuadraticAlgebra.ext (sq_zero hf h).1 (sq_zero hf h).2)

end

def ϖ := con p rho

theorem rc (c : R) : r (con p c) = con p₀ (red c) := by
  unfold con
  rw [RingHom.comp_apply,rs,map_C]
  rfl

theorem rpi : r ϖ = 0 := by rw [ϖ,rc,red_rho,map_zero]

theorem rzero {a : A} (h : r a = 0) : ∃ b, a = ϖ*b := by
  obtain ⟨u,hu⟩ := (poly_red_zero a.re).mp (congrArg QuadraticAlgebra.re h)
  obtain ⟨v,hv⟩ := (poly_red_zero a.im).mp (congrArg QuadraticAlgebra.im h)
  refine ⟨⟨u,v⟩,QuadraticAlgebra.ext ?_ ?_⟩
  · exact hu.trans (scalar (C rho) (⟨u,v⟩ : A)).1.symm
  · exact hv.trans (scalar (C rho) (⟨u,v⟩ : A)).2.symm

theorem pole_red (x : A) : (r x).norm.natDegree ≤ x.norm.natDegree := by
  rw [← nmap red pr0]
  exact natDegree_map_le

theorem pole_pi (n : ℕ) (x : A) : (ϖ^n*x).norm.natDegree = x.norm.natDegree := by
  rw [ϖ,← map_pow,pole_con (pow_ne_zero _ rho_ne)]

theorem rcon_lift {a : A} (d : ℕ) (h : (r a).norm.natDegree ≤ d) :
    ∃ w y : A, a = w + ϖ*y ∧ w.norm.natDegree ≤ d := by
  let s : k → R := fun c => (c.val:R)
  have hs : s 0 = 0 := by simp [s]
  have hs' : ∀ c, red (s c) = c := fun c => by simp [s]
  let lift : k[X] → R[X] := fun g => g.sum fun i c => monomial i (s c)
  have hc (g : k[X]) (i : ℕ) : (lift g).coeff i = s (g.coeff i) := by
    simp only [lift,Polynomial.sum,finsetSum_coeff,coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hi; simp [notMem_support_iff.mp hi,hs]
  have hm (g : k[X]) : (lift g).map red = g := by ext; rw [coeff_map,hc,hs']
  have hd (g : k[X]) : (lift g).natDegree ≤ g.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by rw [hc,coeff_eq_zero_of_natDegree_lt hi,hs])
  let w : A := ⟨lift (r a).re,lift (r a).im⟩
  have hw : r w = r a := QuadraticAlgebra.ext (hm _) (hm _)
  obtain ⟨y,hy⟩ := rzero (a := a-w) (by rw [map_sub,hw,sub_self])
  refine ⟨w,y,(sub_eq_iff_eq_add'.mp hy),?_⟩
  rw [pole_iff degp]
  rw [pole_iff deg0] at h
  refine ⟨(Nat.mul_le_mul_left _ (hd _)).trans h.1,fun he =>
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd _)) _).trans (h.2 ?_)⟩
  intro h0
  apply he
  change lift (r a).im = 0
  rw [h0]
  ext; simp [hc,hs]

theorem ram_u : ∃ c : R, red c ≠ 0 ∧ (7:A) = ϖ^3*con p c := by
  let c := 3*tr^2+7*tr+3
  refine ⟨c,?_,?_⟩
  · simp only [c,map_mul,map_ofNat,map_add,map_pow,red_tr]; decide
  · rw [ϖ,← map_pow,← map_mul,← map_ofNat (con p) 7]
    apply congrArg (con p)
    apply inc_inj
    simp only [rho_eq,c,map_sub,map_ofNat,map_mul,map_pow,map_add,show inc tr = t from rfl]
    linear_combination (3*t^2-14*t+17)*cubic

theorem pi_cancel {x y : A} {n : ℕ} (h : ϖ^n*x = ϖ^n*y) : x = y := by
  rw [ϖ,← map_pow] at h
  have hn := C_ne_zero.mpr (pow_ne_zero n rho_ne)
  apply QuadraticAlgebra.ext
  · exact mul_left_cancel₀ hn (((scalar _ x).1.symm.trans
      (congrArg QuadraticAlgebra.re h)).trans (scalar _ y).1)
  · exact mul_left_cancel₀ hn (((scalar _ x).2.symm.trans
      (congrArg QuadraticAlgebra.im h)).trans (scalar _ y).2)

theorem split_const {z b w y : A} {d : ℕ}
    (hz : (r z).norm.natDegree = d) (hz' : z.norm.natDegree = d)
    (hz0 : r z ≠ 0) (hw : w.norm.natDegree ≤ d)
    (m : ℕ) (he : z*b = w+ϖ^m*y) :
    ∃ c : R, ∃ b' : A, b = con p c + ϖ^m*b' := by
  induction m generalizing b w with
  | zero => exact ⟨0,b,by simp⟩
  | succ m ih =>
    have hh : r z * r b = r w := by
      rw [← map_mul,he,map_add,map_mul,map_pow,rpi,zero_pow (by omega),zero_mul,add_zero]
    have hm : (r b).norm.natDegree = 0 := by
      by_cases hb : r b = 0
      · simp [hb]
      have hl := (pole_red w).trans hw
      rw [← hh,map_mul,natDegree_mul (norm_nonzero deg0 hz0) (norm_nonzero deg0 hb),hz] at hl
      omega
    obtain ⟨a,ha⟩ := pole_const deg0 hm
    obtain ⟨c,hc⟩ := sur a
    obtain ⟨u,hu⟩ := rzero (a := b - con p c) (by rw [map_sub,rc,hc,ha,sub_self])
    let v := z*u-ϖ^m*y
    have hv : ϖ*v = w - con p c*z := by
      rw [sub_eq_iff_eq_add'.mp hu,pow_succ] at he
      unfold v
      linear_combination he
    have hvd : v.norm.natDegree ≤ d := by
      have hc' : (con p c*z).norm.natDegree ≤ d := by
        by_cases e : c = 0
        · simp [e]
        rw [pole_con e,hz']
      have := pole_sub degp hw hc'
      rw [← hv,← pow_one ϖ,pole_pi] at this
      exact this
    obtain ⟨c',b',hb'⟩ := ih hvd (by unfold v; ring : z*u=v+ϖ^m*y)
    refine ⟨c+rho*c',b',?_⟩
    rw [sub_eq_iff_eq_add'.mp hu,hb',map_add,map_mul,pow_succ,ϖ]
    ring

set_option maxHeartbeats 900000 in
theorem bin7 {w y u : A} {n : ℕ} (hn : 0 < n) (hu : (7:A) = ϖ^3*u) :
    ∃ a : A, (w+ϖ^n*y)^7 = w^7 + ϖ^(n+3)*(u*w^6*y + ϖ*a) := by
  let t := ϖ^n
  have hd : ∃ a : A, t = ϖ*a := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨_,pow_succ' _ _⟩
  obtain ⟨a,ha⟩ := hd
  have h : (w+t*y)^7 = w^7 + t*(7*(w^6*y + t*(3*w^5*y^2+5*t*w^4*y^3+
      5*t^2*w^3*y^4+3*t^3*w^2*y^5+t^4*w*y^6)) + t^6*y^7) := by ring
  rw [pow_add]
  change ∃ b, (w+t*y)^7 = w^7 + t*ϖ^3*(u*w^6*y + ϖ*b)
  refine ⟨u*a*(3*w^5*y^2+5*t*w^4*y^3+5*t^2*w^3*y^4+3*t^3*w^2*y^5+t^4*w*y^6) +
    ϖ^2*a^6*y^7,?_⟩
  rw [h,hu,ha]
  ring

def Approx (I : Ideal B) (d n : ℕ) : Prop :=
  ∃ w y : A, j (w+ϖ^n*y) ∈ I ∧ w.norm.natDegree ≤ d ∧
    r w ≠ 0 ∧ (r w).norm.natDegree = d

set_option maxHeartbeats 1800000 in
theorem improve {I : Ideal B} {d n : ℕ} {z : A}
    (hz : (r z).norm.natDegree = 7*d) (hz' : z.norm.natDegree = 7*d)
    (hz0 : r z ≠ 0) (hd : ∀ x : A, j x ∈ I → z ∣ x^7)
    (hn : 0 < n) (ha : Approx I d n) : Approx I d (n+1) := by
  obtain ⟨w,y,hx,hw,hw0,hwr⟩ := ha
  obtain ⟨b,hb⟩ := hd _ hx
  obtain ⟨u,hu,hu'⟩ := ram_u
  obtain ⟨a,he⟩ := bin7 (w := w) (y := y) hn hu'
  have hw7 : (w^7).norm.natDegree ≤ 7*d := by
    rw [map_pow,natDegree_pow];omega
  obtain ⟨c,g,hc⟩ := split_const hz hz' hz0 hw7 (n+3) (hb.symm.trans he)
  have hr := congrArg r hb
  simp only [map_pow,map_add,map_mul,rpi,zero_pow hn.ne',zero_mul,add_zero,hc,rc,
    zero_pow (show n+3 ≠ 0 by omega)] at hr
  have hc' : red c ≠ 0 := by
    intro h0
    rw [h0,map_zero,mul_zero] at hr
    have h := congrArg QuadraticAlgebra.norm hr
    simp only [map_pow,QuadraticAlgebra.norm_zero] at h
    exact pow_ne_zero _ (norm_nonzero deg0 hw0) h
  let q := con p u*w^6*y + ϖ*a - z*g
  have hq : ϖ^(n+3)*q = con p c*z-w^7 := by
    rw [hc] at hb
    unfold q
    linear_combination hb - he
  have hqd : q.norm.natDegree ≤ 7*d := by
    rw [← pole_pi (n+3),hq]
    refine pole_sub degp ?_ hw7
    rw [pole_con (show c ≠ 0 by intro e; simp [e] at hc'),hz']
  let x := w+ϖ^n*y
  let s := con p (c*u)
  let v := s*y - g*x
  have hs : red (c*u) ≠ 0 := by rw [map_mul];exact mul_ne_zero hc' hu
  have hv : (r w)^6*r v = con p₀ (red c)*r q := by
    simp only [v,s,x,q,map_add,map_mul,map_sub,map_pow,rc,rpi,zero_pow hn.ne',zero_mul,add_zero]
    linear_combination -(r g)*hr
  have hvd : (r v).norm.natDegree ≤ d := by
    by_cases hv0 : r v = 0
    · simp [hv0]
    have ht : ((r w)^6*r v).norm.natDegree ≤ 7*d := by
      rw [hv,pole_con hc']
      exact (pole_red q).trans hqd
    rw [map_mul,map_pow,natDegree_mul (pow_ne_zero _ (norm_nonzero deg0 hw0))
      (norm_nonzero deg0 hv0),natDegree_pow,hwr] at ht
    omega
  obtain ⟨m,k,hm,hmd⟩ := rcon_lift _ hvd
  have hs0 : c*u ≠ 0 := by intro h; simp [h] at hs
  have hsm : (s*w).norm.natDegree ≤ d := by unfold s;rw [pole_con hs0]; exact hw
  have hmp : (ϖ^n*m).norm.natDegree ≤ d := by rw [pole_pi];exact hmd
  refine ⟨s*w+ϖ^n*m,k,?_,?_,?_,?_⟩
  · have hmem : j ((s-ϖ^n*g)*x) ∈ I := by rw [map_mul];exact I.mul_mem_left _ hx
    convert hmem using 2
    unfold v at hm
    unfold x at hm ⊢
    linear_combination -ϖ^n*hm
  · rw [← sub_neg_eq_add]
    apply pole_sub degp hsm
    simpa using hmp
  · rw [map_add,map_mul,map_mul,map_pow,rpi,zero_pow hn.ne',zero_mul,add_zero,show s = con p (c*u) from rfl,rc]
    intro h
    have := congrArg QuadraticAlgebra.norm h
    rw [map_mul,norm_con,QuadraticAlgebra.norm_zero] at this
    exact mul_ne_zero (pow_ne_zero _ (C_ne_zero.mpr hs)) (norm_nonzero deg0 hw0) this
  · rw [map_add,map_mul,map_mul,map_pow,rpi,zero_pow hn.ne',zero_mul,add_zero,show s = con p (c*u) from rfl,rc,pole_con hs,hwr]

/-- A residue calculation. Every nonzero ideal whose seventh power is
principal has an element of the exact norm degree after specialization. -/
def SeventhReduction : Prop :=
  ∀ (I : Ideal B) (D : R[X]), Good I D → cls (I^7) = 0 →
    ∃ g ∈ special I, g ≠ 0 ∧ g.norm.natDegree = D.natDegree

/-- Separation of bounded sections in the quotient by a monic ideal.
This condition is independent of the order of the class. -/
def HeadSeparated : Prop :=
  ∀ (I : Ideal B) (D : R[X]), Good I D →
    (∀ n : ℕ, Approx I D.natDegree (n+1)) → cls I = 0

theorem start {I : Ideal B} {D : R[X]} (h : Good I D)
    (he : cls (I^7) = 0) (hr : SeventhReduction) : Approx I D.natDegree 1 := by
  obtain ⟨g,hg,hg0,hgd⟩ := hr I D h he
  obtain ⟨x,hx,rfl⟩ := (special_mem I g).mp hg
  obtain ⟨w,y,hw,hwd⟩ := rcon_lift D.natDegree hgd.le
  have hrw : r x = r w := by rw [hw,map_add,map_mul,rpi,zero_mul,add_zero]
  exact ⟨w,y,by rw [pow_one,← hw];exact hx,hwd,hrw ▸ hg0,by rw [← hrw,hgd]⟩

theorem divides_section {I : Ideal B} {D : R[X]} (h : Good I D)
    {z : A} {c : R} (hc : IsUnit c) (hz : Test I D z (C c))
    (x : A) (hx : j x ∈ I) : z ∣ x := by
  obtain ⟨b,hb⟩ := h.cross hz.1 hx
  obtain ⟨a,ha⟩ := hc.exists_right_inv
  have e : alg p D*(con p c*x) = alg p D*(z*b) := by
    calc
      _ = alg p z.norm*x := by rw [hz.2,map_mul,mul_assoc];rfl
      _ = _ := by rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,mul_assoc,hb]; ring
  have e' : con p c*x = z*b := by
    apply QuadraticAlgebra.ext
    · exact mul_left_cancel₀ h.ne (((scalar _ _).1.symm.trans
        (congrArg QuadraticAlgebra.re e)).trans (scalar _ _).1)
    · exact mul_left_cancel₀ h.ne (((scalar _ _).2.symm.trans
        (congrArg QuadraticAlgebra.im e)).trans (scalar _ _).2)
  refine ⟨b*con p a,?_⟩
  rw [← mul_assoc,← e',mul_right_comm,← map_mul,ha,map_one,one_mul]

local instance : IsDedekindDomain B := dd

theorem no_seven (hres : SeventhReduction) (hsep : HeadSeparated)
    (P : Jac d4) (h : (7:ℤ) • P = 0) : P = 0 := by
  obtain ⟨I,D,hi,rfl⟩ := exists_good P
  have hp (n : ℕ) : cls (I^n) = n • cls I := by
    induction n with
    | zero => simpa using cls_principal (1:B)
    | succ n ih => rw [pow_succ,cls_mul (pow_ne_zero _ hi.nz) hi.nz,ih,succ_nsmul]
  have he : cls (I^7) = 0 := by rw [hp];exact_mod_cast h
  have hg (n : ℕ) : Good (I^(n+1)) (D^(n+1)) := by
    induction n with
    | zero => simpa using hi
    | succ n ih => rw [pow_succ I (n+1),pow_succ D (n+1)]; exact ih.mul hi
  have h7 : Good (I^7) (D^7) := hg 6
  obtain ⟨z,c,hc,hz,hzd⟩ := principal_test h7 he
  rw [natDegree_pow] at hzd
  have hc' := (hc.map red).ne_zero
  have hr : (r z).norm.natDegree = 7*D.natDegree := by
    rw [← nmap red pr0,hz.2,Polynomial.map_mul,map_C,mul_comm,natDegree_C_mul hc',
      Polynomial.map_pow,natDegree_pow,hi.mon.natDegree_map]
  have hr0 : r z ≠ 0 := by
    intro e
    have hn : (r z).norm ≠ 0 := by
      rw [← nmap red pr0,hz.2,Polynomial.map_mul,map_C]
      exact mul_ne_zero h7.prim (C_ne_zero.mpr hc')
    exact hn (by simp [e])
  have hd (x : A) (hx : j x ∈ I) : z ∣ x^7 :=
    divides_section h7 hc hz _ (by rw [map_pow]; exact Ideal.pow_mem_pow hx _)
  apply hsep I D hi
  intro n
  induction n with
  | zero => exact start hi he hres
  | succ n ih => exact improve hr hzd hr0 hd (by omega) ih

end F711.J4
end
