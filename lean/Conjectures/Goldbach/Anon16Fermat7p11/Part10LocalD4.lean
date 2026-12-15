import Conjectures.Goldbach.Anon16Fermat7p11.Part6LocalC
import Conjectures.Goldbach.Anon16Fermat7p11.Part5QZMap

/-!
Two jets of the D4 Abel map. We work over the ring R of Part6LocalC
and use the ideal presentation of Part5. An interpolation argument
moves every class into the affine chart with monic integral norm.

For a section z with norm D a, the odd part of its logarithmic derivative
is W(z)/(D a). The local numerators modulo D agree where their cofactors
a are units. Their common numerator of degree below that of D gives the
character by taking the coefficient of X⁻¹ at infinity. The pole bound on
the odd coordinate makes this coefficient vanish on principal ideals.

The dual number components record the linear coefficient and twice the
quadratic coefficient, after absorbing the variation of the leading unit.
-/

/- Integral model and the two polynomial coordinates of a section. -/
noncomputable section
namespace F711.J4
open Polynomial LocalC Descent
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev k := ZMod 7
def l : R := 4*(20*tr^2+11*tr-45)
def p : R[X] := 1-C l*X^11
def p₀ : k[X] := 1-4*X^11
abbrev A := Ext p
abbrev B := Coord d4
abbrev A₀ := Ext p₀

theorem lr : red l = 4 := by
  simp only [l,map_mul,map_add,map_sub,map_pow,map_ofNat,red_tr]
  decide

theorem li : inc l = 4*(20*t^2+11*t-45) := by
  simp only [l,map_mul,map_add,map_sub,map_pow,map_ofNat,show inc tr = t from rfl]

theorem pr0 : p.map red = p₀ := by simp only [p,p₀,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,lr,map_ofNat]
theorem pi4 : p.map inc = d4 := by simp only [p,d4,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,li]
theorem deg0 : p₀.natDegree = 11 := by
  have h : (4 : k[X]) ≠ 0 := by
    rw [← map_ofNat (C : k →+* k[X])]
    exact C_ne_zero.mpr (by decide)
  have he : (4*X^11 : k[X]).natDegree = 11 := by
    rw [natDegree_mul h (by simp),natDegree_X_pow,natDegree_ofNat,zero_add]
  rw [p₀,natDegree_sub_eq_right_of_natDegree_lt (by rw [he];simp),he]

theorem deg4 : d4.natDegree = 11 := by
  have h : inc l ≠ 0 := by
    intro he
    have e := (map_eq_zero_iff inc inc_inj).mp he
    have hh := lr
    rw [e,map_zero] at hh
    revert hh
    decide
  rw [d4,← li,natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_C_mul h];simp),
    natDegree_C_mul h,natDegree_X_pow]

theorem sf4 : Squarefree d4 := by
  apply Polynomial.Separable.squarefree
  refine ⟨1,C (-(11:K)⁻¹)*X,?_⟩
  have hu : C (-(11:K)⁻¹) * 11 = (-1:K[X]) := by
    rw [← map_ofNat (C : K →+* K[X]) 11,← map_mul]
    norm_num
  simp only [d4,derivative_sub,derivative_one,derivative_C_mul,derivative_pow,
    derivative_X,mul_one,show 11-1 = (10:ℕ) from rfl]
  push_cast
  rw [map_ofNat]
  linear_combination -C (4*(20*t^2+11*t-45))*X^11*hu

theorem sf0 : Squarefree p₀ := by
  apply Polynomial.Separable.squarefree
  refine ⟨1,C (-(11:k)⁻¹)*X,?_⟩
  have hu : C (-(11:k)⁻¹) * 11 = (-1:k[X]) := by
    rw [← map_ofNat (C : k →+* k[X]) 11,← map_mul,← map_one C,← map_neg]
    exact congrArg C (by rw [neg_mul,inv_mul_cancel₀ (by decide : (11:k) ≠ 0)])
  simp only [p₀,derivative_sub,derivative_one,derivative_mul,derivative_ofNat,derivative_pow,
    derivative_X,mul_one,show 11-1 = (10:ℕ) from rfl]
  push_cast
  rw [map_ofNat]
  linear_combination -4*X^11*hu

theorem dd : IsDedekindDomain B := coord_dedekind (by rw [deg4]; decide) sf4

theorem sur : Function.Surjective red := by
  intro x
  exact ⟨x.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩

theorem unit {z : R} (h : red z ≠ 0) : IsUnit z := by
  have hz : inc z ≠ 0 := fun e => h (by rw [(map_eq_zero_iff inc inc_inj).mp e,map_zero])
  obtain ⟨n,hn⟩ := clear (inc z)⁻¹
  suffices ∀ m : ℕ, ∀ w : R, z*w = rho^m → IsUnit z by
    apply this n ⟨_,hn⟩
    apply inc_inj
    rw [map_mul,map_pow]
    change inc z * (piC^n * (inc z)⁻¹) = piC^n
    field_simp
  intro m
  induction m with
  | zero => intro w hw; exact IsUnit.of_mul_eq_one w (by simpa using hw)
  | succ m ih =>
    intro w hw
    have he := congrArg red hw
    rw [map_mul,map_pow,red_rho,zero_pow (by omega)] at he
    obtain ⟨v,hv⟩ := (red_zero w).mp ((mul_eq_zero.mp he).resolve_left h)
    rw [hv,mul_left_comm,pow_succ'] at hw
    exact ih v (mul_left_cancel₀ rho_ne hw)

theorem scale (x y : K[X]) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ (c : K) (a b : R[X]), c ≠ 0 ∧ a.map inc = C c*x ∧ b.map inc = C c*y ∧
      (a.map red ≠ 0 ∨ b.map red ≠ 0) := by
  classical
  let P (n : ℕ) := ∃ (c : K) (a b : R[X]), c ≠ 0 ∧ a.map inc = C c*x ∧ b.map inc = C c*y ∧
    (¬ (C rho)^n ∣ a ∨ ¬ (C rho)^n ∣ b)
  obtain ⟨m,a,ha⟩ := poly_lift x
  obtain ⟨n,b,hb⟩ := poly_lift y
  let u := C rho^n*a
  let v := C rho^m*b
  have hc : piC^(m+n) ≠ 0 := pow_ne_zero _ pi_ne
  have hu : u.map inc = C (piC^(m+n))*x := by
    simp only [u,Polynomial.map_mul,Polynomial.map_pow,map_C,show inc rho = piC from rfl,ha,map_pow]
    ring
  have hv : v.map inc = C (piC^(m+n))*y := by
    simp only [v,Polynomial.map_mul,Polynomial.map_pow,map_C,show inc rho = piC from rfl,hb,map_pow]
    ring
  have sep (q : R[X]) (H : ∀ i : ℕ, C rho^i ∣ q) : q = 0 := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro j
    rw [coeff_zero]
    apply separated
    intro i
    have he : C (rho^i) ∣ q := by rw [map_pow];exact H i
    rw [C_dvd_iff_dvd_coeff] at he
    exact he j
  have hex : ∃ j, P j := by
    by_contra! hd
    have h1 : u = 0 := sep _ (fun i => by
      by_contra he
      exact hd i ⟨_,_,_,hc,hu,hv,Or.inl he⟩)
    have h2 : v = 0 := sep _ (fun i => by
      by_contra he
      exact hd i ⟨_,_,_,hc,hu,hv,Or.inr he⟩)
    rw [h1,Polynomial.map_zero] at hu
    rw [h2,Polynomial.map_zero] at hv
    exact h.elim (fun e => mul_ne_zero (C_ne_zero.mpr hc) e hu.symm)
      (fun e => mul_ne_zero (C_ne_zero.mpr hc) e hv.symm)
  obtain ⟨j,hj⟩ := hex
  induction j with
  | zero => obtain ⟨c,a,b,_,_,_,h'⟩ := hj; simp at h'
  | succ j ih =>
    obtain ⟨c,a,b,hc',ha',hb',h'⟩ := hj
    by_cases hr : a.map red ≠ 0 ∨ b.map red ≠ 0
    · exact ⟨_,_,_,hc',ha',hb',hr⟩
    push Not at hr
    obtain ⟨a',ea⟩ := (poly_red_zero _).mp hr.1
    obtain ⟨b',eb⟩ := (poly_red_zero _).mp hr.2
    rw [ea,Polynomial.map_mul,map_C,show inc rho = piC from rfl] at ha'
    rw [eb,Polynomial.map_mul,map_C,show inc rho = piC from rfl] at hb'
    apply ih
    refine ⟨c/piC,a',b',div_ne_zero hc' pi_ne,?_,?_,?_⟩
    · apply mul_left_cancel₀ (C_ne_zero.mpr pi_ne)
      rw [ha',← mul_assoc,← map_mul,mul_div_cancel₀ _ pi_ne]
    · apply mul_left_cancel₀ (C_ne_zero.mpr pi_ne)
      rw [hb',← mul_assoc,← map_mul,mul_div_cancel₀ _ pi_ne]
    · rwa [ea,eb,pow_succ',mul_dvd_mul_iff_left (C_ne_zero.mpr rho_ne),
        mul_dvd_mul_iff_left (C_ne_zero.mpr rho_ne)] at h'

theorem gauss {d x : R[X]} (hd : d.map red ≠ 0) (h : d.map inc ∣ x.map inc) : d ∣ x := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨n,a,ha⟩ := poly_lift q
  have he : C rho^n*x = d*a := by
    apply Polynomial.map_injective inc inc_inj
    simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,show inc rho = piC from rfl,hq,ha]
    ring
  clear ha
  induction n generalizing a with
  | zero => exact ⟨a,by simpa using he⟩
  | succ n ih =>
    have e := congrArg (Polynomial.map red) he
    simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,red_rho,map_zero,
      zero_pow (Nat.succ_ne_zero _),zero_mul] at e
    obtain ⟨b,hb⟩ := (poly_red_zero _).mp ((mul_eq_zero.mp e.symm).resolve_left hd)
    rw [hb,pow_succ',mul_assoc,mul_left_comm d] at he
    exact ih b (mul_left_cancel₀ (C_ne_zero.mpr rho_ne) he)

section
variable {S T : Type} [CommRing S] [CommRing T] {q : S[X]} {r : T[X]}

def changeA (f : S →+* T) (h : q.map f = r) : Ext q →+* Ext r where
  toFun z := ⟨z.re.map f,z.im.map f⟩
  map_zero' := by ext <;> simp
  map_one' := by apply QuadraticAlgebra.ext; exact Polynomial.map_one f; exact Polynomial.map_zero f
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [h]

def det (x y : Ext q) := x.re*y.im-x.im*y.re

theorem norm (z : Ext q) : z.norm = z.re^2-q*z.im^2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

theorem nmap (f : S →+* T) (h : q.map f = r) (z : Ext q) :
    z.norm.map f = (changeA f h z).norm := by
  rw [norm,norm,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,h]
  rfl

theorem dmap (f : S →+* T) (h : q.map f = r) (x y : Ext q) :
    (det x y).map f = det (changeA f h x) (changeA f h y) := by
  simp only [det,Polynomial.map_sub,Polynomial.map_mul]; rfl

theorem star_map (f : S →+* T) (h : q.map f = r) (x : Ext q) :
    changeA f h (star x) = star (changeA f h x) := by
  apply QuadraticAlgebra.ext <;> simp [changeA]

theorem scalar (u : S[X]) (z : Ext q) :
    (alg q u*z).re = u*z.re ∧ (alg q u*z).im = u*z.im := by
  simp [alg]

theorem detstar (x y : Ext q) : (star x*y).im = det x y := by
  simp [det,sub_eq_add_neg]

end

abbrev j := changeA inc pi4
abbrev r := changeA red pr0

theorem js (u : R[X]) : j (alg p u) = alg d4 (u.map inc) := by
  apply QuadraticAlgebra.ext <;> simp [j,changeA,alg]

theorem rs (u : R[X]) : r (alg p u) = alg p₀ (u.map red) := by
  apply QuadraticAlgebra.ext <;> simp [r,changeA,alg]

theorem jin : Function.Injective j := by
  intro x y e
  exact QuadraticAlgebra.ext (Polynomial.map_injective _ inc_inj (congrArg QuadraticAlgebra.re e))
    (Polynomial.map_injective _ inc_inj (congrArg QuadraticAlgebra.im e))

theorem sr : Function.Surjective r := by
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := Polynomial.map_surjective _ sur a
  obtain ⟨y,rfl⟩ := Polynomial.map_surjective _ sur b
  exact ⟨⟨x,y⟩,rfl⟩

theorem nz0 {x : A} (h : r x ≠ 0) : x.norm.map red ≠ 0 := by
  rw [nmap red pr0]
  intro e
  rw [norm] at e
  exact h (QuadraticAlgebra.ext (sq_zero deg0 e).1 (sq_zero deg0 e).2)

end F711.J4
end

noncomputable section
namespace F711.J4
open Polynomial LocalC Descent Submodule.IsPrincipal
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

section
variable {F : Type} [Field F] {q : F[X]}

structure Frame (I : Ideal (Ext q)) where
  a : F[X]
  b : F[X]
  v : F[X]
  ha : a ≠ 0
  hb : b ≠ 0
  mem : ∀ z : Ext q, z ∈ I ↔ b ∣ z.im ∧ a ∣ z.re-v*z.im

theorem frame (I : Ideal (Ext q)) (hi : I ≠ ⊥) (hq : q.natDegree = 11) :
    Nonempty (Frame I) := by
  let L : Ideal F[X] :=
    { carrier := {b | ∃ z ∈ I, z.im = b}, zero_mem' := ⟨0,I.zero_mem,rfl⟩, add_mem' := by
        rintro x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
        exact ⟨z+w,I.add_mem hz hw,rfl⟩
      smul_mem' := by
        rintro a b ⟨z,hz,rfl⟩
        exact ⟨alg q a*z,I.mul_mem_left _ hz,(scalar a z).2⟩ }
  let a := generator (I.comap (alg q))
  let b := generator L
  have ha (t : F[X]) : alg q t ∈ I ↔ a ∣ t := mem_iff_generator_dvd (I.comap (alg q))
  have hb (z : Ext q) (hz : z ∈ I) : b ∣ z.im :=
    (mem_iff_generator_dvd L).mp ⟨z,hz,rfl⟩
  have hb' (z : Ext q) (hz : z ∈ I) : b ∣ z.re := by
    have hh := hb _ (I.mul_mem_left (⟨0,1⟩ : Ext q) hz)
    change b ∣ 0*z.im+1*z.re+0*1*z.im at hh
    simpa using hh
  have h0 : b ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    exact QuadraticAlgebra.ext (by simpa [e] using hb' z hz) (by simpa [e] using hb z hz)
  obtain ⟨z,hz,hz'⟩ := (show ∃ z ∈ I, z.im = b from generator_mem L)
  obtain ⟨v,hv⟩ := hb' z hz
  have ha0 : a ≠ 0 := by
    intro e
    have h := I.mul_mem_right (star z) hz
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at h
    have hh := (ha _).mp h
    rw [e,zero_dvd_iff,norm] at hh
    exact h0 (hz'.symm.trans (sq_zero hq hh).2)
  refine ⟨a,b,v,ha0,h0,fun w => ?_⟩
  have aux (c : F[X]) (hc : w.im = b*c) :
      w ∈ I ↔ a ∣ w.re-v*w.im := by
    rw [← ha,show alg q (w.re-v*w.im) = w - alg q c*z by
      apply QuadraticAlgebra.ext
      · change w.re-v*w.im = w.re-(alg q c*z).re
        rw [(scalar c z).1,hc,hv];ring
      · change 0 = w.im-(alg q c*z).im
        rw [(scalar c z).2,hc,hz'];ring]
    exact (I.sub_mem_iff_left (I.mul_mem_left _ hz)).symm
  constructor
  · intro hw
    obtain ⟨c,hc⟩ := hb _ hw
    exact ⟨⟨_,hc⟩,(aux c hc).mp hw⟩
  · rintro ⟨⟨c,hc⟩,h⟩
    exact (aux c hc).mpr h

variable {I : Ideal (Ext q)}

theorem Frame.pair (f : Frame I) :
    ∃ x ∈ I, ∃ y ∈ I, det x y = f.a * f.b := by
  refine ⟨⟨f.a,0⟩,?_,⟨f.v*f.b,f.b⟩,?_,?_⟩ <;> simp [f.mem,det]

theorem Frame.dvd (f : Frame I) {x y : Ext q} (hx : x ∈ I) (hy : y ∈ I) :
    f.a*f.b ∣ det x y := by
  rw [f.mem] at hx hy
  rw [show det x y = (x.re-f.v*x.im)*y.im - (y.re-f.v*y.im)*x.im by unfold det;ring]
  exact dvd_sub (mul_dvd_mul hx.2 hy.1) (mul_dvd_mul hy.2 hx.1)

end

theorem det_iff {q : K[X]} (hs : Squarefree q) (I : Ideal (Coord q)) (f : Frame I) :
    I * conjIdeal I = Ideal.span {alg q (f.a*f.b)} := by
  obtain ⟨d,he⟩ := conjugate_principal hs I
  apply le_antisymm
  · apply Ideal.mul_le.mpr
    intro x hx y hy
    have hy' := conj_mem.mp hy
    have hi : f.a*f.b ∣ (x*y).im := by
      have h := f.dvd hy' hx
      rwa [← detstar,star_star,mul_comm y] at h
    have hr : f.a*f.b ∣ (x*y).re := by
      have h := f.dvd hy' (I.mul_mem_left (om q) hx)
      rw [← detstar,star_star,mul_left_comm,mul_comm y] at h
      simpa [om] using h
    obtain ⟨a,ha⟩ := hr
    obtain ⟨b,hb⟩ := hi
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨a,b⟩,QuadraticAlgebra.ext ?_ ?_⟩
    · rw [(scalar _ _).1];exact ha
    · rw [(scalar _ _).2];exact hb
  · obtain ⟨x,hx,y,hy,hxy⟩ := f.pair
    have hh := Ideal.mul_mem_mul hy (show star x ∈ conjIdeal I from
      conj_mem.mpr (by rwa [star_star]))
    rw [he,Ideal.mem_span_singleton,mul_comm] at hh
    obtain ⟨z,hz⟩ := hh
    rw [he,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton,← hxy,← detstar,hz,
      (scalar d z).2,map_mul]
    exact dvd_mul_right _ _

def special (I : Ideal B) := (I.comap j).map r

theorem special_mem (I : Ideal B) (x : A₀) :
    x ∈ special I ↔ ∃ y : A, j y ∈ I ∧ r y = x :=
  Ideal.mem_map_iff_of_surjective r sr

set_option maxHeartbeats 1200000 in
theorem section_scale {I : Ideal B} {x : B} (hx : x ∈ I) (hn : x ≠ 0) :
    ∃ (z : A) (c : K), j z ∈ I ∧ r z ≠ 0 ∧ c ≠ 0 ∧ j z = alg d4 (C c)*x := by
  obtain ⟨c,a,b,hc,ha,hb,h⟩ := scale x.re x.im (by
    by_contra! h; exact hn (QuadraticAlgebra.ext h.1 h.2))
  have e : j ⟨a,b⟩ = alg d4 (C c)*x := by
    apply QuadraticAlgebra.ext
    · rw [(scalar _ _).1]; exact ha
    · rw [(scalar _ _).2]; exact hb
  refine ⟨⟨a,b⟩,c,by rw [e];exact I.mul_mem_left _ hx,?_,hc,e⟩
  intro H
  exact h.elim
    (fun hh => hh (congrArg QuadraticAlgebra.re H))
    (fun hh => hh (congrArg QuadraticAlgebra.im H))

theorem special_ne {I : Ideal B} (h : I ≠ ⊥) : special I ≠ ⊥ := by
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨z,c,hz,h0,_⟩ := section_scale hx hn
  exact fun e => h0 (show r z ∈ (⊥ : Ideal A₀) from e ▸ (special_mem I _).mpr ⟨z,hz,rfl⟩)

end F711.J4
end

/- Interpolation in two separated blocks of pole orders. The low block
records a complement to the reduced ideal. The high block exactly accounts
for loss of degree at infinity. -/
noncomputable section
namespace F711.J4
open Polynomial LocalC Descent
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def Band {F : Type} [CommRing F] (x : F[X]) (a n m : ℕ) : Prop :=
  ∀ i, a ≤ i → (i < n ∨ n+m ≤ i) → x.coeff i = 0

theorem band {a n m : ℕ} (u : degreeLT K a) (v : degreeLT K m) :
    Band (u.val+v.val*X^n) a n m := by
  intro i hi h
  rw [coeff_add,coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp u.prop).trans_le (by exact_mod_cast hi)),
    zero_add,coeff_mul_X_pow']
  split
  · exact coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp v.prop).trans_le (by
      exact_mod_cast (show m ≤ i-n by omega)))
  · rfl

theorem split_zero {a n m : ℕ} (h : a ≤ n) (u : degreeLT K a) (v : degreeLT K m)
    (he : u.val+v.val*X^n = 0) : u = 0 ∧ v = 0 := by
  have hv : v.val = 0 := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    have hh := congrArg (fun f : K[X] => f.coeff (i+n)) he
    rw [coeff_add,coeff_mul_X_pow,coeff_zero,coeff_eq_zero_of_degree_lt
      ((mem_degreeLT.mp u.prop).trans_le (by exact_mod_cast (show a ≤ i+n by omega))),zero_add] at hh
    rw [coeff_zero,hh]
  exact ⟨Subtype.ext (by simpa [hv] using he),Subtype.ext hv⟩

theorem dimLT (n : ℕ) : Module.finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem fdLT (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
  FiniteDimensional.of_injective (degreeLTEquiv K n).toLinearMap (degreeLTEquiv K n).injective

theorem dimAR (q : K[X]) : Module.finrank K (AdjoinRoot q) = q.natDegree :=
  finrank_quotient_span_eq_natDegree (f := q)

set_option maxHeartbeats 800000 in
theorem interpolate {I : Ideal B} (f : Frame I) (a b n m l : ℕ)
    (ha : a ≤ n) (hb : b ≤ n-5)
    (hd : f.a.natDegree + f.b.natDegree < a+m+(b+l)) :
    ∃ z : A, j z ∈ I ∧ r z ≠ 0 ∧ Band z.re a n m ∧ Band z.im b (n-5) l := by
  let _ := fdLT a
  let _ := fdLT b
  let _ := fdLT m
  let _ := fdLT l
  let _ := (AdjoinRoot.powerBasis f.ha).finite
  let _ := (AdjoinRoot.powerBasis f.hb).finite
  let L : ((degreeLT K a × degreeLT K m) × degreeLT K b × degreeLT K l) →ₗ[K]
      (AdjoinRoot f.a × AdjoinRoot f.b) :=
    { toFun := fun z =>
        (AdjoinRoot.mkₐ f.a (z.1.1.val+z.1.2.val*X^n-f.v*(z.2.1.val+z.2.2.val*X^(n-5))),
          AdjoinRoot.mkₐ f.b (z.2.1.val+z.2.2.val*X^(n-5)))
      map_add' := by
        intro x y
        ext <;> simp [mul_add,add_mul] <;> ring
      map_smul' := by
        intro c x
        apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
          smul_mul_assoc,← smul_add,mul_smul_comm,← smul_sub,map_smul,RingHom.id_apply] }
  have hn : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod,dimAR,dimLT]
    exact hd
  obtain ⟨⟨⟨u,v⟩,w,t⟩,hk,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hz := LinearMap.mem_ker.mp hk
  let x : B := ⟨u.val+v.val*X^n,w.val+t.val*X^(n-5)⟩
  have hx : x ∈ I := (f.mem _).mpr ⟨AdjoinRoot.mk_eq_zero.mp (congrArg Prod.snd hz),
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.fst hz)⟩
  have h0 : x ≠ 0 := by
    intro e
    obtain ⟨hu,hv⟩ := split_zero ha u v (congrArg QuadraticAlgebra.re e)
    obtain ⟨hw,ht⟩ := split_zero hb w t (congrArg QuadraticAlgebra.im e)
    exact hne (by rw [hu,hv,hw,ht];rfl)
  obtain ⟨z,c,hj,hr,_,he⟩ := section_scale hx h0
  refine ⟨z,hj,hr,?_,?_⟩
  · have eq : z.re.map inc = C c*x.re := (congrArg QuadraticAlgebra.re he).trans (scalar _ _).1
    intro i hi h
    apply inc_inj
    rw [← coeff_map,eq,coeff_C_mul,show x.re.coeff i = 0 from band u v i hi h,mul_zero,map_zero]
  · have eq : z.im.map inc = C c*x.im := (congrArg QuadraticAlgebra.im he).trans (scalar _ _).2
    intro i hi h
    apply inc_inj
    rw [← coeff_map,eq,coeff_C_mul,show x.im.coeff i = 0 from band w t i hi h,mul_zero,map_zero]

theorem band_upper {x : R[X]} {a n m : ℕ} (ha : a ≤ n) (hn : 0 < n)
    (h : Band x a n m) : x.natDegree < n+m := by
  by_contra! e
  have hx : x ≠ 0 := fun h0 => by rw [h0,natDegree_zero] at e;omega
  exact (leadingCoeff_ne_zero.mpr hx) (h _ (by omega) (Or.inr e))

theorem band_low {x : R[X]} {a n m : ℕ} (h : Band x a n m)
    (hn : (x.map red).natDegree < n) {b : k[X]} (_hb : b ≠ 0) (hd : a = b.natDegree)
    (hdv : b ∣ x.map red) : x.map red = 0 := by
  by_contra e
  have he := natDegree_le_of_dvd hdv e
  apply leadingCoeff_ne_zero.mpr e
  rw [leadingCoeff,coeff_map,h _ (by omega) (Or.inl hn),map_zero]

theorem norm_bounds {F : Type} [CommRing F] [IsDomain F] {q : F[X]}
    (hq : q.natDegree = 11) (x : Ext q) :
    2*x.re.natDegree ≤ x.norm.natDegree ∧
    (x.im ≠ 0 → 11+2*x.im.natDegree ≤ x.norm.natDegree) := by
  rw [norm]
  by_cases hi : x.im = 0
  · simp [hi,natDegree_pow]
  have he : (q*x.im^2).natDegree = 11+x.im.natDegree*2 := by
    rw [natDegree_mul (by intro e; simp [e] at hq) (pow_ne_zero _ hi),hq,natDegree_pow,Nat.mul_comm 2]
  rcases lt_or_gt_of_ne (show (x.re^2).natDegree ≠ (q*x.im^2).natDegree by
    rw [he,natDegree_pow];omega) with h|h
  · rw [natDegree_sub_eq_right_of_natDegree_lt h,he]
    rw [he,natDegree_pow] at h
    constructor <;> intros <;> omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt h,natDegree_pow]
    rw [he,natDegree_pow] at h
    constructor <;> intros <;> omega

theorem degp : p.natDegree = 11 := by
  rw [← natDegree_map_eq_of_injective inc_inj,pi4,deg4]

set_option maxHeartbeats 800000 in
theorem min_loss {I : Ideal B} (f : Frame I) (g : Frame (special I)) :
    ∃ z : A, j z ∈ I ∧ r z ≠ 0 ∧
      z.norm.natDegree + (g.a.natDegree + g.b.natDegree) ≤
        (z.norm.map red).natDegree + (f.a.natDegree + f.b.natDegree) := by
  let d := f.a.natDegree + f.b.natDegree
  let e := g.a.natDegree + g.b.natDegree
  let n := e+8
  let s := d+1-e
  obtain ⟨z,hj,hr,ha,hb⟩ := interpolate f g.a.natDegree g.b.natDegree n ((s+1)/2) (s/2)
    (by unfold n e;omega) (by unfold n e;omega) (by unfold s d e;omega)
  have hu : z.norm.natDegree < 2*n+s := by
    have a := band_upper (by unfold n e;omega) (by unfold n;omega) ha
    have b := band_upper (by unfold n e;omega) (by unfold n;omega) hb
    rw [norm]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    have h := natDegree_mul_le (p := p) (q := z.im^2)
    rw [degp,natDegree_pow] at h
    have hn : 8 ≤ n := by unfold n;omega
    omega
  have hl : 2*n ≤ (z.norm.map red).natDegree := by
    rw [nmap red pr0]
    by_contra! h
    have hm := (g.mem _).mp ((special_mem I _).mpr ⟨z,hj,rfl⟩)
    have he' := norm_bounds deg0 (r z)
    change (r z).norm.natDegree < 2*n at h
    have hi : (r z).im = 0 := by
      by_contra hn
      have hh := he'.2 hn
      exact hn (band_low hb (show (r z).im.natDegree < n-5 by omega) g.hb rfl hm.1)
    rw [hi,mul_zero,sub_zero] at hm
    exact hr (QuadraticAlgebra.ext
      (band_low ha (show (r z).re.natDegree < n by omega) g.ha rfl hm.2) hi)
  refine ⟨z,hj,hr,?_⟩
  have hm := natDegree_map_le (f := red) (p := z.norm)
  change z.norm.natDegree + e ≤ (z.norm.map red).natDegree + d
  unfold s at hu
  omega

end F711.J4
end

noncomputable section
namespace F711.J4
open Polynomial LocalC Descent
open scoped nonZeroDivisors
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : IsDedekindDomain B := dd

structure Model (I : Ideal B) (D : R[X]) : Prop where
  prim : D.map red ≠ 0
  eq : I * conjIdeal I = Ideal.span {alg d4 (D.map inc)}

structure Good (I : Ideal B) (D : R[X]) : Prop extends Model I D where
  mon : D.Monic

variable {I J : Ideal B} {D E : R[X]}

theorem Model.ne (h : Model I D) : D ≠ 0 := by
  intro e;exact h.prim (by rw [e,Polynomial.map_zero])

theorem Model.nz (h : Model I D) : I ≠ 0 := by
  intro e
  have he := h.eq
  rw [e,zero_mul,eq_comm,show (0:Ideal B) = ⊥ from rfl,Ideal.span_singleton_eq_bot] at he
  exact h.ne (Polynomial.map_injective inc inc_inj (show D.map inc = (0:R[X]).map inc by
    rw [Polynomial.map_zero];exact congrArg QuadraticAlgebra.re he))

theorem Model.mul (h : Model I D) (g : Model J E) : Model (I*J) (D*E) := by
  constructor
  · rw [Polynomial.map_mul];exact mul_ne_zero h.prim g.prim
  · rw [conj_mul,mul_mul_mul_comm,h.eq,g.eq,Ideal.span_singleton_mul_span_singleton,
      Polynomial.map_mul,map_mul]

theorem Good.mul (h : Good I D) (g : Good J E) : Good (I*J) (D*E) :=
  ⟨h.toModel.mul g.toModel,h.mon.mul g.mon⟩

theorem model_exists (hi : I ≠ 0) : ∃ D, Model I D := by
  obtain ⟨q,he⟩ := conjugate_principal sf4 I
  have hq := generator_ne (by rw [deg4];decide) hi he
  obtain ⟨c,a,b,hc,ha,hb,hr⟩ := scale q 0 (Or.inl hq)
  rw [mul_zero] at hb
  have hb' : b = 0 := Polynomial.map_injective inc inc_inj (by rw [hb,Polynomial.map_zero])
  rw [hb',Polynomial.map_zero] at hr
  refine ⟨a,hr.resolve_right (not_not.mpr rfl),?_⟩
  rw [he,ha,map_mul,← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_top.mpr ((((isUnit_iff_ne_zero.mpr hc).map C).map (alg d4))),
    Ideal.top_mul]

theorem Model.degree (h : Model I D) (f : Frame I) :
    D.natDegree = f.a.natDegree+f.b.natDegree := by
  have e := h.eq.symm.trans (det_iff sf4 I f)
  have ha : Associated (D.map inc) (f.a*f.b) := by
    rw [← dvd_dvd_iff_associated]
    constructor
    · apply base_dvd (p := d4)
      rw [← Ideal.mem_span_singleton,show base d4 = alg d4 from rfl,e]
      exact Ideal.mem_span_singleton_self _
    · apply base_dvd (p := d4)
      rw [← Ideal.mem_span_singleton,show base d4 = alg d4 from rfl,← e]
      exact Ideal.mem_span_singleton_self _
  rw [← natDegree_map_eq_of_injective inc_inj,natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha),
    natDegree_mul f.ha f.hb]

theorem lift_div {x : A} (h : D.map red ≠ 0)
    (hx : alg d4 (D.map inc) ∣ j x) : ∃ z : A, x = alg p D*z := by
  obtain ⟨z,hz⟩ := hx
  have hr : x.re.map inc = D.map inc * z.re := by
    change (j x).re = _
    rw [hz,(scalar _ _).1]
  have hi : x.im.map inc = D.map inc * z.im := by
    change (j x).im = _
    rw [hz,(scalar _ _).2]
  obtain ⟨a,ha⟩ := gauss h (show D.map inc ∣ x.re.map inc from ⟨_,hr⟩)
  obtain ⟨b,hb⟩ := gauss h (show D.map inc ∣ x.im.map inc from ⟨_,hi⟩)
  refine ⟨⟨a,b⟩,QuadraticAlgebra.ext ?_ ?_⟩
  · rw [(scalar _ _).1];exact ha
  · rw [(scalar _ _).2];exact hb

theorem Model.cross (h : Model I D) {x y : A} (hx : j x ∈ I) (hy : j y ∈ I) :
    ∃ z : A, star x*y = alg p D*z := by
  apply lift_div h.prim
  rw [← Ideal.mem_span_singleton,← h.eq,map_mul,star_map inc pi4,mul_comm (star _)]
  exact Ideal.mul_mem_mul hy (conj_mem.mpr (by rwa [star_star]))

theorem Model.dv (h : Model I D) {x : A} (hx : j x ∈ I) : D ∣ x.norm := by
  obtain ⟨z,hz⟩ := h.cross hx hx
  rw [mul_comm,← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hz
  exact ⟨z.re,(congrArg QuadraticAlgebra.re hz).trans (scalar _ _).1⟩

theorem Model.red_dvd (h : Model I D) (g : Frame (special I)) : D.map red ∣ g.a*g.b := by
  obtain ⟨x,hx,y,hy,e⟩ := g.pair
  obtain ⟨u,hu,rfl⟩ := (special_mem I _).mp hx
  obtain ⟨v,hv,rfl⟩ := (special_mem I _).mp hy
  obtain ⟨z,hz⟩ := h.cross hu hv
  rw [← e,← dmap red pr0,← detstar,hz,(scalar _ _).2,Polynomial.map_mul]
  exact dvd_mul_right _ _

theorem Model.move (h : Model I D) :
    ∃ (x : A) (E : R[X]), j x ∈ I ∧ r x ≠ 0 ∧ x.norm = D*E ∧ IsUnit E.leadingCoeff := by
  obtain ⟨f⟩ := frame I h.nz deg4
  obtain ⟨g⟩ := frame (special I) (special_ne h.nz) deg0
  obtain ⟨x,hx,hr,hn⟩ := min_loss f g
  obtain ⟨E,he⟩ := h.dv hx
  have h0 := nz0 hr
  rw [he,Polynomial.map_mul] at h0
  have h1 := right_ne_zero_of_mul h0
  have h2 : E ≠ 0 := fun e => h1 (by rw [e,Polynomial.map_zero])
  have hm := natDegree_le_of_dvd (h.red_dvd g) (mul_ne_zero g.ha g.hb)
  rw [natDegree_mul g.ha g.hb] at hm
  rw [he,natDegree_mul h.ne h2,Polynomial.map_mul,natDegree_mul h.prim h1,h.degree f] at hn
  refine ⟨x,E,hx,hr,he,unit ?_⟩
  have hd : (E.map red).natDegree = E.natDegree := le_antisymm natDegree_map_le (by omega)
  have hle := leadingCoeff_ne_zero.mpr h1
  rwa [leadingCoeff,hd,coeff_map] at hle

set_option maxHeartbeats 1600000 in
theorem exists_good (P : Jac d4) : ∃ I D, Good I D ∧ cls I = P := by
  obtain ⟨L,hL⟩ := cls_surjective (-P)
  let I := L.val
  have hi : I ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp L.prop
  obtain ⟨D,h⟩ := model_exists hi
  obtain ⟨x,E,hx,hr,hN,hU⟩ := h.move
  have hx' : j x ≠ 0 := fun he => hr (by rw [(map_eq_zero_iff j jin).mp he,map_zero])
  obtain ⟨J,hJ⟩ := (show I ∣ Ideal.span {j x} by rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem];exact hx)
  have hj : J ≠ 0 := by
    intro e;rw [e,mul_zero] at hJ;exact hx' (Ideal.span_singleton_eq_bot.mp hJ)
  obtain ⟨c,hc⟩ := hU.exists_right_inv
  have hc0 : IsUnit c := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hc)
  have hmon : (E*C c).Monic := by rw [Monic,leadingCoeff_mul,leadingCoeff_C,hc]
  refine ⟨J,E*C c,⟨⟨(hmon.map red).ne_zero,?_⟩,hmon⟩,?_⟩
  · have H := principal_product (j x)
    rw [hJ,Descent.conj_mul,mul_mul_mul_comm,h.eq,← nmap inc pi4,hN,Polynomial.map_mul,
      map_mul,← Ideal.span_singleton_mul_span_singleton] at H
    have hne : Ideal.span {alg d4 (D.map inc)} ≠ 0 := by
      intro e
      exact h.ne (Polynomial.map_injective inc inc_inj (show D.map inc = (0:R[X]).map inc by
        rw [Polynomial.map_zero];exact congrArg QuadraticAlgebra.re (Ideal.span_singleton_eq_bot.mp e)))
    rw [Polynomial.map_mul,map_mul,← Ideal.span_singleton_mul_span_singleton,
      map_C,Ideal.span_singleton_eq_top.mpr (((hc0.map inc).map C).map (alg d4)),Ideal.mul_top]
    exact mul_left_cancel₀ hne H
  · have e := cls_mul hi hj
    rw [← hJ,cls_principal] at e
    change cls I = -P at hL
    rw [hL] at e
    exact sub_eq_zero.mp (by rw [sub_eq_neg_add];exact e.symm)

theorem Good.exact_deg (h : Good I D) (g : Frame (special I)) :
    (g.a*g.b).natDegree = D.natDegree := by
  obtain ⟨f⟩ := frame I h.nz deg4
  obtain ⟨x,_,_,hn⟩ := min_loss f g
  have hd := natDegree_le_of_dvd (h.red_dvd g) (mul_ne_zero g.ha g.hb)
  rw [h.mon.natDegree_map] at hd
  rw [natDegree_mul g.ha g.hb] at hd ⊢
  rw [h.degree f] at hd ⊢
  have he := natDegree_map_le (f := red) (p := x.norm)
  omega

end F711.J4
end

/- Taylor expansion modulo the cube of the uniformizer, recorded as a
dual number together with its derivative. -/
noncomputable section
namespace F711.J4
open Polynomial LocalC TrivSqZeroExt
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev S := DualNumber k
abbrev T := DualNumber S
def τ : T := ⟨⟨2,1⟩,⟨1,0⟩⟩

theorem tau_eq : τ^3+τ^2-2*τ-1 = 0 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> decide

theorem raw_mul {V : Type} [CommRing V] {u : V} (hu : u^3+u^2-2*u-1 = 0)
    (a b c d e f : ℤ) :
    ((a:V)+b*u+c*u^2)*((d:V)+e*u+f*u^2) =
      ((a*d + (b*f+c*e)-c*f:ℤ):V) + ((a*e+b*d+2*(b*f+c*e)-c*f:ℤ):V)*u +
        ((a*f+b*e+c*d-(b*f+c*e)+3*c*f:ℤ):V)*u^2 := by
  push_cast
  linear_combination ((b:V)*f+c*e+c*f*(u-1))*hu

theorem eval_rel (x : R) :
    ∃ w : T, ∀ (n a b c : ℤ), (n:K)*inc x = (a:K)+b*t+c*t^2 →
      (n:T)*w = (a:T)+b*τ+c*τ^2 := by
  obtain ⟨d,hd,u,v,z,hx⟩ := x.prop
  change (d:K)*inc x = (u:K)+v*t+z*t^2 at hx
  have h0 : (d:k) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
  have hu : IsUnit (d:T) := by
    have e : (d:T) = inl (inl (d:k)) := by
      change (d:T) = (inlHom S S) ((inlHom k k) (d:k))
      rw [map_intCast,map_intCast]
    rw [e]
    exact ((isUnit_iff_ne_zero.mpr h0).map (inlHom k k)).map (inlHom S S)
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  refine ⟨w*((u:T)+v*τ+z*τ^2),?_⟩
  intro n a b c he
  have H : ((n*u-d*a:ℤ):K)+((n*v-d*b:ℤ):K)*t+((n*z-d*c:ℤ):K)*t^2 = 0 := by
    push_cast
    linear_combination (d:K)*he-(n:K)*hx
  obtain ⟨ha,hb,hc⟩ := linInd _ _ _ H
  have hh : (n:T)*((u:T)+v*τ+z*τ^2) = (d:T)*((a:T)+b*τ+c*τ^2) := by
    rw [mul_add,mul_add,mul_add (d:T),mul_add (d:T)]
    simp only [← mul_assoc,← Int.cast_mul,sub_eq_zero.mp ha,sub_eq_zero.mp hb,sub_eq_zero.mp hc]
  linear_combination w*hh+((a:T)+b*τ+c*τ^2)*hw

def evT (x : R) := (eval_rel x).choose

theorem eval_cancel (d : ℤ) (hd : ¬ (7:ℤ) ∣ d) {x y : T}
    (he : (d:T)*x = (d:T)*y) : x = y := by
  have h0 : (d:k) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
  have hu := ((isUnit_iff_ne_zero.mpr h0).map (inlHom k k)).map (inlHom S S)
  rw [map_intCast,map_intCast] at hu
  exact hu.mul_right_inj.mp he

set_option maxHeartbeats 1000000 in
def taylor : R →+* T where
  toFun := evT
  map_zero' := by simpa [evT] using (eval_rel 0).choose_spec 1 0 0 0 (by simp)
  map_one' := by simpa [evT] using (eval_rel 1).choose_spec 1 1 0 0 (by simp)
  map_add' x y := by
    obtain ⟨m,hm,a,b,c,hx⟩ := x.prop
    obtain ⟨n,hn,d,e,f,hy⟩ := y.prop
    have h1 := (eval_rel x).choose_spec m a b c hx
    have h2 := (eval_rel y).choose_spec n d e f hy
    apply eval_cancel (m*n) (fun h => (prime_seven.dvd_or_dvd h).elim hm hn)
    rw [evT,(eval_rel _).choose_spec (m*n) (n*a+m*d) (n*b+m*e) (n*c+m*f) (by
      rw [map_add]
      push_cast
      change (m:K)*inc x = _ at hx
      change (n:K)*inc y = _ at hy
      linear_combination (n:K)*hx+(m:K)*hy)]
    unfold evT
    push_cast
    linear_combination -(n:T)*h1-(m:T)*h2
  map_mul' x y := by
    obtain ⟨m,hm,a,b,c,hx⟩ := x.prop
    obtain ⟨n,hn,d,e,f,hy⟩ := y.prop
    have h1 := (eval_rel x).choose_spec m a b c hx
    have h2 := (eval_rel y).choose_spec n d e f hy
    apply eval_cancel (m*n) (fun h => (prime_seven.dvd_or_dvd h).elim hm hn)
    unfold evT
    rw [Int.cast_mul,mul_mul_mul_comm (m:T) (n:T) (eval_rel x).choose,h1,h2,
      ← Int.cast_mul]
    refine Eq.trans ?_ (raw_mul (u := τ) tau_eq a b c d e f).symm
    apply (eval_rel _).choose_spec
    change (m:K)*inc x = _ at hx
    change (n:K)*inc y = _ at hy
    rw [map_mul,Int.cast_mul,mul_mul_mul_comm,hx,hy,raw_mul cubic]

theorem tt : taylor tr = τ := by
  change (eval_rel tr).choose = _
  simpa using (eval_rel tr).choose_spec 1 0 1 0 (by simp)

def q : R →+* S where
  toFun x := (taylor x).fst
  map_zero' := by rw [map_zero];rfl
  map_one' := by rw [map_one];rfl
  map_add' _ _ := by rw [map_add];rfl
  map_mul' _ _ := by rw [map_mul];rfl

def δ (x : R) := (taylor x).snd

theorem dmul (x y : R) : δ (x*y) = q x*δ y+δ x*q y := by
  unfold δ
  rw [map_mul];rfl

def res : S →+* k where
  toFun x := x.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem resq (x : R) : res (q x) = red x := by
  obtain ⟨d,hd,a,b,c,hx⟩ := x.prop
  have h : (d:R)*x = (a:R)+b*tr+c*tr^2 := by
    apply inc_inj
    simp only [map_add,map_mul,map_intCast,map_pow,show inc tr = t from rfl]
    exact hx
  have hq := congrArg (res.comp q) h
  have hr := congrArg red h
  have ht : res (q tr) = 2 := by change (taylor tr).fst.fst = _;rw [tt];rfl
  simp only [map_add,map_mul,map_intCast,map_pow,RingHom.comp_apply,ht,red_tr] at hq hr
  exact mul_left_cancel₀ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd) (hq.trans hr.symm)

theorem ql : q l = 4 := by
  change (taylor l).fst = _
  simp only [l,map_mul,map_add,map_sub,map_pow,map_ofNat,tt]
  apply TrivSqZeroExt.ext <;> decide

def w : S := ⟨0,4⟩

theorem dl : δ l + q l * 11 * w = 0 := by
  rw [δ,ql]
  simp only [l,map_mul,map_add,map_sub,map_pow,map_ofNat,tt]
  apply TrivSqZeroExt.ext <;> decide


def cc : R →+* DualNumber (S[X]) where
  toFun a := ⟨C (q a),C (δ a)⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp [δ]
  map_one' := by apply TrivSqZeroExt.ext <;> simp [δ]
  map_add' a b := by apply TrivSqZeroExt.ext <;> simp [δ] <;> rfl
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · change C (q (a*b)) = C (q a)*C (q b)
      rw [map_mul,map_mul]
    · change C (δ (a*b)) = C (q a)*C (δ b)+C (δ a)*C (q b)
      rw [dmul,map_add,map_mul,map_mul]

local instance : IsCentralScalar S[X] S[X] := ⟨fun a b => mul_comm b a⟩

def evD : R[X] →+* DualNumber (S[X]) := eval₂RingHom (S := DualNumber (S[X])) cc (⟨X,C w*X⟩ : DualNumber (S[X]))
def der (x : R[X]) := (evD x).snd

theorem evC (a : R) : evD (C a) = cc a := eval₂_C (S := DualNumber (S[X])) cc ⟨X,C w*X⟩
theorem evX : evD X = ⟨X,C w*X⟩ := eval₂_X (S := DualNumber (S[X])) cc ⟨X,C w*X⟩

theorem fstE (x : R[X]) : (evD x).fst = x.map q := by
  induction x using Polynomial.induction_on' with
  | add x y hx hy => rw [map_add,fst_add,hx,hy,Polynomial.map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,fst_mul,fst_pow,evC,evX,
      Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
    rfl

theorem der_mul (x y : R[X]) :
    der (x*y) = x.map q*der y+der x*y.map q := by
  rw [der,map_mul,snd_mul,op_smul_eq_mul,smul_eq_mul,fstE,fstE]
  rfl

theorem der_C (x : R) : der (C x) = C (δ x) := by rw [der,evC];rfl
theorem der_X : der X = C w * X := by rw [der,evX];rfl
theorem der_zero : der 0 = 0 := by rw [der,map_zero];rfl
theorem der_one : der 1 = 0 := by rw [der,map_one];rfl
theorem der_add (x y : R[X]) : der (x+y) = der x+der y := by rw [der,map_add];rfl
theorem der_sub (x y : R[X]) : der (x-y) = der x-der y := by rw [der,map_sub];rfl

theorem der_Xpow (n : ℕ) : der (X^n) = C ((n:S)*w)*X^n := by
  induction n with
  | zero => simp [der_one]
  | succ n ih =>
    rw [pow_succ,der_mul,ih,der_X,Polynomial.map_pow,map_X,Nat.cast_succ,map_mul,
      map_mul,map_add,map_one]
    ring

theorem der_p : der p = 0 := by
  rw [p,der_sub,der_one,der_mul,der_C,der_Xpow,map_C,Polynomial.map_pow,map_X]
  have he := congrArg (C : S →+* S[X]) dl
  simp only [map_add,map_mul,map_ofNat,map_zero] at he
  rw [map_mul,map_natCast]
  push_cast
  linear_combination -X^11*he

theorem der_degree (x : R[X]) : (der x).natDegree ≤ x.natDegree := by
  let L : R[X] →+ S[X] := ⟨⟨der,der_zero⟩,der_add⟩
  change (L x).natDegree ≤ _
  conv_lhs => rw [x.as_sum_range_C_mul_X_pow,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro n hn
  have h : n ≤ x.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  change (der (C (x.coeff n) * X^n)).natDegree ≤ _
  rw [der_mul,der_Xpow,der_C,map_C,Polynomial.map_pow,map_X,← mul_assoc,← map_mul,← add_mul,← map_add]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans h)

theorem nil {f : S[X]} (hf : f.map res = 0) : f^2 = 0 := by
  rw [sq]
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
  rw [coeff_mul,coeff_zero]
  apply Finset.sum_eq_zero
  intro x _
  have h (i : ℕ) : (f.coeff i).fst = 0 := by
    change res (f.coeff i) = _
    rw [← coeff_map,hf,coeff_zero]
  apply TrivSqZeroExt.ext <;> simp [h]

end F711.J4
end

noncomputable section
namespace F711.J4
open Polynomial LocalC Descent Submodule.IsPrincipal
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {I J : Ideal B} {D E : R[X]}

theorem det_dvd {L : Ideal A₀} {d : k[X]} (h : ∀ x ∈ L, d ∣ x.norm)
    {x y : A₀} (hx : x ∈ L) (hy : y ∈ L) : d ∣ det x y := by
  have hh : d ∣ 2*(x.re*y.re-p₀*x.im*y.im) := by
    rw [show 2*(x.re*y.re-p₀*x.im*y.im) = (x+y).norm-x.norm-y.norm by
      simp only [norm,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add];ring]
    exact dvd_sub (dvd_sub (h _ (L.add_mem hx hy)) (h _ hx)) (h _ hy)
  have hu : IsUnit (2:k[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by decide : (2:k) ≠ 0)).map C
  have hd : d ∣ x.re*y.re-p₀*x.im*y.im :=
    hh.trans (by simpa only [one_mul] using mul_dvd_mul (hu.dvd : (2:k[X]) ∣ 1) (dvd_refl (x.re*y.re-p₀*x.im*y.im)))
  apply cancel_squarefree sf0
  rw [show p₀*det x y^2 = (x.re*y.re-p₀*x.im*y.im)^2-x.norm*y.norm by
    rw [norm,norm,det];ring]
  exact dvd_sub (pow_dvd_pow_of_dvd hd 2) (by rw [sq];exact mul_dvd_mul (h _ hx) (h _ hy))

def Test (I : Ideal B) (D : R[X]) (x : A) (a : R[X]) := j x ∈ I ∧ x.norm = D*a

theorem Test.mul {x y : A} {a b : R[X]} (h : Test I D x a) (g : Test J E y b) :
    Test (I*J) (D*E) (x*y) (a*b) := by
  constructor
  · rw [map_mul]; exact Ideal.mul_mem_mul h.1 g.1
  · rw [map_mul,h.2,g.2,mul_mul_mul_comm]

theorem Good.cover0 (h : Good I D) (L : Ideal k[X])
    (H : ∀ x a, Test I D x a → a.map red ∈ L) : 1 ∈ L := by
  let d := generator L
  have hall : ∀ x ∈ special I, D.map red*d ∣ x.norm := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := (special_mem I _).mp hx
    obtain ⟨a,e⟩ := h.dv hz
    rw [← nmap red pr0,e,Polynomial.map_mul]
    exact mul_dvd_mul_left _ ((mem_iff_generator_dvd L).mp (H _ _ ⟨hz,e⟩))
  obtain ⟨g⟩ := frame (special I) (special_ne h.nz) deg0
  obtain ⟨x,hx,y,hy,he⟩ := g.pair
  have hd := det_dvd hall hx hy
  rw [he] at hd
  have hn := mul_ne_zero g.ha g.hb
  have hd0 := right_ne_zero_of_mul (ne_zero_of_dvd_ne_zero hn hd)
  have hle := natDegree_le_of_dvd hd hn
  rw [natDegree_mul h.prim hd0,h.mon.natDegree_map,h.exact_deg g] at hle
  apply (mem_iff_generator_dvd L).mpr
  change d ∣ 1
  have hu : IsUnit d := by
    rw [eq_C_of_natDegree_eq_zero (show d.natDegree = 0 by omega)]
    have hn := leadingCoeff_ne_zero.mpr hd0
    rw [leadingCoeff,show d.natDegree = 0 by omega] at hn
    exact (isUnit_iff_ne_zero.mpr hn).map C
  exact hu.dvd

theorem Good.cover (h : Good I D) (L : Ideal S[X])
    (H : ∀ x a, Test I D x a → a.map q ∈ L) : 1 ∈ L := by
  have h1 : Function.Surjective res := fun x => ⟨⟨x,0⟩,rfl⟩
  have h2 : Function.Surjective (mapRingHom res) := Polynomial.map_surjective _ h1
  have ht : (1:k[X]) ∈ L.map (mapRingHom res) := by
    apply h.cover0
    intro x a he
    have hh := Ideal.mem_map_of_mem (mapRingHom res) (H x a he)
    change (a.map q).map res ∈ _ at hh
    rw [Polynomial.map_map,show res.comp q = red from RingHom.ext resq] at hh
    exact hh
  obtain ⟨z,hz,he⟩ := (Ideal.mem_map_iff_of_surjective _ h2).mp ht
  have hn := nil (f := 1-z) (by rw [Polynomial.map_sub,Polynomial.map_one,
    show z.map res = 1 from he,sub_self])
  rw [show (1:S[X]) = (2-z)*z by linear_combination hn]
  exact L.mul_mem_left _ hz

theorem Good.cancel (h : Good I D) {u v : S[X]}
    (H : ∀ x a, Test I D x a → u ∣ v*a.map q) : u ∣ v := by
  let L : Ideal S[X] := {
    carrier := {z | u ∣ v*z}
    zero_mem' := by simp, add_mem' := by intro a b ha hb;change u ∣ v*(a+b);rw [mul_add];exact dvd_add ha hb
    smul_mem' := by
      intro a b hb
      change u ∣ v*(a*b)
      rw [show v*(a*b) = a*(v*b) by ring]
      exact dvd_mul_of_dvd_right (show u ∣ v*b from hb) a }
  have e : u ∣ v*1 := h.cover L H
  rwa [mul_one] at e

end F711.J4
end

/- The odd component of the logarithmic derivative of a local generator
is W divided by the norm. Its principal parts glue modulo the monic
polynomial cutting out the projected divisor. -/
noncomputable section
namespace F711.J4
open Polynomial LocalC Descent
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def W (x : A) : S[X] := x.re.map q * der x.im - x.im.map q * der x.re

theorem wm (x y : A) :
    W (x*y) = x.norm.map q * W y + y.norm.map q * W x := by
  simp only [W,norm,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero,
    der_mul,der_add,der_p,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_pow]
  ring

theorem ws (x : A) : W (star x) = -W x := by
  have hn (a : R[X]) : der (-a) = -der a := by rw [der,map_neg];rfl
  simp [W,hn]
  ring

theorem wc (d : R[X]) : W (alg p d) = 0 := by simp [W,alg,der_zero]
theorem nc (d : R[X]) : (alg p d).norm = d^2 := by simp [alg]

variable {I J : Ideal B} {D E a b : R[X]} {x y : A} {H G : S[X]}

theorem Good.ratio (h : Good I D) (hx : Test I D x a) (hy : Test I D y b) :
    D.map q ∣ W y * a.map q - W x * b.map q := by
  obtain ⟨z,hz⟩ := h.cross hx.1 hy.1
  have hh := congrArg W hz
  rw [wm,wm,ws,wc,nc,QuadraticAlgebra.norm_star,hx.2,hy.2,Polynomial.map_mul,
    Polynomial.map_mul,Polynomial.map_pow] at hh
  refine ⟨W z,(h.mon.map q).isRegular.left ?_⟩
  linear_combination hh

def Fits (I : Ideal B) (D : R[X]) (H : S[X]) : Prop :=
  ∀ x a, Test I D x a → D.map q ∣ H * a.map q - W x

theorem Good.fit (h : Good I D) : ∃ H, Fits I D H := by
  let L : Ideal S[X] :=
    { carrier := {c | ∃ U : S[X], ∀ x a, Test I D x a →
          D.map q ∣ U * a.map q - c * W x}
      zero_mem' := ⟨0,by intros; simp⟩, add_mem' := by
        rintro c e ⟨U,hU⟩ ⟨V,hV⟩
        refine ⟨U+V,fun x a hx => ?_⟩
        obtain ⟨u,hu⟩ := hU x a hx
        obtain ⟨v,hv⟩ := hV x a hx
        exact ⟨u+v,by linear_combination hu+hv⟩
      smul_mem' := by
        rintro c e ⟨U,hU⟩
        refine ⟨c*U,fun x a hx => ?_⟩
        obtain ⟨u,hu⟩ := hU x a hx
        exact ⟨c*u,by rw [smul_eq_mul];linear_combination c*hu⟩ }
  have hL : (1:S[X]) ∈ L := by
    apply h.cover
    intro y b hy
    refine ⟨W y,fun x a hx => ?_⟩
    rw [mul_comm (b.map q)]
    exact h.ratio hx hy
  obtain ⟨U,hU⟩ := hL
  exact ⟨U,fun x a hx => by simpa only [one_mul] using hU x a hx⟩

theorem Fits.mul (h : Good I D) (g : Good J E) (hu : Fits I D H) (hv : Fits J E G) :
    Fits (I*J) (D*E) (H*E.map q + G*D.map q) := by
  obtain ⟨U,hU⟩ := (h.mul g).fit
  have hd : (D*E).map q ∣ H*E.map q + G*D.map q - U := by
    apply h.cancel
    intro x a hx
    apply g.cancel
    intro y b hy
    obtain ⟨c,hc⟩ := hu _ _ hx
    obtain ⟨d,hd⟩ := hv _ _ hy
    obtain ⟨e,he⟩ := hU _ _ (hx.mul hy)
    rw [wm,hx.2,hy.2,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_mul] at he
    refine ⟨c*b.map q + d*a.map q-e,?_⟩
    rw [Polynomial.map_mul]
    linear_combination E.map q*b.map q*hc + D.map q*a.map q*hd - he
  intro x a hx
  rw [show (H*E.map q+G*D.map q)*a.map q-W x =
    (H*E.map q+G*D.map q-U)*a.map q+(U*a.map q-W x) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hd _) (hU _ _ hx)

end F711.J4
end

noncomputable section
namespace F711.J4
open Polynomial LocalC Descent
open scoped nonZeroDivisors
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : IsDedekindDomain B := dd

variable {I J : Ideal B} {D E : R[X]} {H G : S[X]}

def Short (H : S[X]) (n : ℕ) := H = 0 ∨ H.natDegree < n

theorem Short.join {n : ℕ} (a : Short H n) (b : Short G n) : Short (H+G) n := by
  rcases a with rfl|a
  · simpa using b
  rcases b with rfl|b
  · rw [add_zero];exact Or.inr a
  exact Or.inr ((natDegree_add_le _ _).trans_lt (max_lt a b))

theorem Short.times {m n : ℕ} (h : Short H m) (g : G.natDegree ≤ n) :
    Short (H*G) (m+n) := by
  rcases h with rfl|h
  · exact Or.inl (zero_mul _)
  exact Or.inr (natDegree_mul_le.trans_lt (by omega))

theorem Short.top {m : ℕ} (h : Short H m) :
    (X*H).natDegree ≤ m := by
  rcases h with rfl|h
  · simp
  exact natDegree_mul_le.trans (by rw [natDegree_X];omega)

theorem Short.kill {m : ℕ} (h : Short H m) (g : G.Monic) (d : G.natDegree = m)
    (e : G ∣ H) : H = 0 := by
  rcases h with h|h
  · exact h
  by_contra hn
  have := g.natDegree_le_of_dvd hn e
  omega

def Value (P : Jac d4) (s : S) :=
  ∃ (I : Ideal B) (D : R[X]) (H : S[X]), Good I D ∧ cls I = P ∧ Fits I D H ∧
    Short H D.natDegree ∧ (X*H).coeff D.natDegree = s

theorem has_value (P : Jac d4) : ∃ s, Value P s := by
  obtain ⟨I,D,h,rfl⟩ := exists_good P
  obtain ⟨U,hu⟩ := h.fit
  let H := U %ₘ D.map q
  refine ⟨_,I,D,H,h,rfl,?_,?_,rfl⟩
  · intro x a hx
    rw [show H*a.map q-W x = (H-U)*a.map q + (U*a.map q-W x) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_modByMonic_sub U _) _) (hu _ _ hx)
  · by_cases he : D.map q = 1
    · exact Or.inl (by simp [H,he])
    rw [← h.mon.natDegree_map q]
    exact Or.inr (natDegree_modByMonic_lt _ (h.mon.map q) he)

theorem top_mul {m : ℕ} (h : Short H m) (g : E.Monic) :
    (X*(H*E.map q)).coeff (m+E.natDegree) = (X*H).coeff m := by
  rw [← mul_assoc,← g.natDegree_map q,
    coeff_mul_add_eq_of_natDegree_le h.top le_rfl,coeff_natDegree,(g.map q).leadingCoeff,mul_one]

theorem Value.add {P Q : Jac d4} {s t : S} (a : Value P s) (b : Value Q t) :
    Value (P+Q) (s+t) := by
  obtain ⟨I,D,H,h,rfl,hh,hd,rfl⟩ := a
  obtain ⟨J,E,G,g,rfl,hg,ge,rfl⟩ := b
  refine ⟨I*J,D*E,_,h.mul g,cls_mul h.nz g.nz,hh.mul h g hg,?_,?_⟩
  · rw [h.mon.natDegree_mul g.mon]
    apply (hd.times natDegree_map_le).join
    rw [Nat.add_comm]
    exact ge.times natDegree_map_le
  · rw [h.mon.natDegree_mul g.mon,mul_add,coeff_add,top_mul hd g.mon,Nat.add_comm,
      top_mul ge h.mon]

theorem shortW (z : A) : X*W z = 0 ∨ (X*W z).natDegree < z.norm.natDegree := by
  by_cases he : z.im = 0
  · left; simp [W,he,der_zero]
  right
  have hb := norm_bounds degp z
  have h1 := hb.2 he
  have h2 := der_degree z.re
  have h3 := der_degree z.im
  have h4 := natDegree_map_le (f := q) (p := z.re)
  have h5 := natDegree_map_le (f := q) (p := z.im)
  have hw : (W z).natDegree ≤ z.re.natDegree+z.im.natDegree := by
    apply (natDegree_sub_le _ _).trans
    apply max_le <;> apply natDegree_mul_le.trans <;> omega
  exact natDegree_mul_le.trans_lt (by rw [natDegree_X];omega)

set_option maxHeartbeats 900000 in
theorem principal_test (h : Good I D) (e : cls I = 0) :
    ∃ (z : A) (c : R), IsUnit c ∧ Test I D z (C c) ∧ z.norm.natDegree = D.natDegree := by
  let L : (Ideal B)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero h.nz⟩
  change cls L.val = 0 at e
  have hc := congrArg toClass e
  rw [toClass_cls,map_zero,ofMul_eq_zero,ClassGroup.mk0_eq_one_iff] at hc
  obtain ⟨f,hf⟩ := hc.principal
  change I = Ideal.span {f} at hf
  have hf0 : f ≠ 0 := by intro he;apply h.nz;rw [hf,he,Ideal.span_singleton_zero];rfl
  obtain ⟨z,c,hz,hr,hc0,he⟩ := section_scale (show f ∈ I by rw [hf];exact Ideal.subset_span (by simp)) hf0
  obtain ⟨E,hE⟩ := h.dv hz
  have hI : I = Ideal.span {j z} := by
    rw [he,← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr (((isUnit_iff_ne_zero.mpr hc0).map C).map (alg d4)),
      Ideal.top_mul,hf]
  have hh := h.eq
  rw [hI,principal_product,← nmap inc pi4] at hh
  have hd : z.norm.map inc ∣ D.map inc := by
    apply base_dvd (p := d4)
    rw [← Ideal.mem_span_singleton,hh]
    exact Ideal.mem_span_singleton_self _
  have hn := natDegree_le_of_dvd hd (show D.map inc ≠ 0 from
    (h.mon.map inc).ne_zero)
  rw [natDegree_map_eq_of_injective inc_inj,h.mon.natDegree_map] at hn
  have he0 := nz0 hr
  rw [hE,Polynomial.map_mul] at he0
  have he1 : E ≠ 0 := fun e => right_ne_zero_of_mul he0 (by rw [e,Polynomial.map_zero])
  rw [hE,natDegree_mul h.ne he1] at hn
  have he2 := eq_C_of_natDegree_eq_zero (show E.natDegree = 0 by omega)
  rw [he2,map_C] at he0
  refine ⟨z,E.coeff 0,unit (C_ne_zero.mp (right_ne_zero_of_mul he0)),⟨hz,by rw [hE,he2,coeff_C_zero]⟩,?_⟩
  rw [hE,natDegree_mul h.ne he1];omega

theorem Value.zero {s : S} (a : Value 0 s) : s = 0 := by
  obtain ⟨I,D,H,h,he,hH,hs,rfl⟩ := a
  obtain ⟨z,c,hc,hz,hd⟩ := principal_test h he
  have ht := hH _ _ hz
  rw [map_C] at ht
  have hw := shortW z
  rw [hd] at hw
  have hw' : Short (W z) D.natDegree := by
    by_cases he : W z = 0
    · exact Or.inl he
    have hn : X*W z ≠ 0 := monic_X.mul_right_ne_zero he
    have hm := hw.resolve_left hn
    rw [monic_X.natDegree_mul' he] at hm
    exact Or.inr (by omega)
  have hh : Short (H*C (q c)) D.natDegree := by
    rcases hs with rfl|hs
    · exact Or.inl (zero_mul _)
    exact Or.inr ((natDegree_mul_C_le _ _).trans_lt hs)
  have hr : Short (H*C (q c)-W z) D.natDegree := by
    rw [sub_eq_add_neg]
    apply hh.join
    rcases hw' with e|e
    · exact Or.inl (by rw [e];ring)
    exact Or.inr (by rw [natDegree_neg];exact e)
  have hh' := sub_eq_zero.mp (hr.kill (h.mon.map q) (h.mon.natDegree_map q) ht)
  have h0 : (X*W z).coeff D.natDegree = 0 := by
    rcases hw with e|e
    · rw [e,coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt e
  rw [← hh',← mul_assoc,coeff_mul_C] at h0
  exact (hc.map q).mul_left_inj.mp (by rw [h0,zero_mul])

theorem Value.unique {P : Jac d4} {s t : S} (a : Value P s) (b : Value P t) : s = t := by
  obtain ⟨u,hu⟩ := has_value (-P)
  have e := a.add hu
  have f := b.add hu
  rw [add_neg_cancel] at e f
  exact add_right_cancel (e.zero.trans f.zero.symm)

def charD : Jac d4 →+ S where
  toFun P := (has_value P).choose
  map_zero' := (has_value 0).choose_spec.zero
  map_add' P Q := (has_value _).choose_spec.unique
    ((has_value P).choose_spec.add (has_value Q).choose_spec)

theorem charD_value (h : Good I D) :
    ∃ H : S[X], Fits I D H ∧ Short H D.natDegree ∧
      charD (cls I) = (X*H).coeff D.natDegree := by
  obtain ⟨U,hu⟩ := h.fit
  let H := U %ₘ D.map q
  have hf : Fits I D H := by
    intro x a hx
    rw [show H*a.map q-W x = (H-U)*a.map q + (U*a.map q-W x) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_modByMonic_sub U _) _) (hu _ _ hx)
  have hs : Short H D.natDegree := by
    by_cases he : D.map q = 1
    · exact Or.inl (by simp [H,he])
    rw [← h.mon.natDegree_map q]
    exact Or.inr (natDegree_modByMonic_lt _ (h.mon.map q) he)
  exact ⟨H,hf,hs,(has_value _).choose_spec.unique ⟨I,D,H,h,rfl,hf,hs,rfl⟩⟩

end F711.J4
end

noncomputable section
namespace F711.J4
open Polynomial LocalC Descent
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : IsDedekindDomain B := dd

/- Point ideal arithmetic follows the proof for the C model in Part6LocalC. -/
abbrev bc := alg d4
def lin (x : K) := bc (X-C x)
def vert (y : K) := om d4-bc (C y)
def pt (x y : K) : Ideal B := Ideal.span {lin x,vert y}

theorem pt_cls (x y : K) : cls (pt x y) = abel d4 x y := by
  have he : vert y = (⟨-C y,1⟩ : B) := by
    apply QuadraticAlgebra.ext <;> simp [vert,om,bc,alg]
  rw [pt,he]
  rfl

theorem lin_mem (x y : K) : lin x ∈ pt x y := Ideal.subset_span (by simp)
theorem vert_mem (x y : K) : vert y ∈ pt x y := Ideal.subset_span (by simp)

theorem pt_prod {x y : K} (h : OnD4 x y) (hy : y ≠ 0) :
    pt x y * pt x (-y) = Ideal.span {lin x} := by
  have hprod : vert y * vert (-y) = bc (d4-C (y^2)) := by
    have hsq : om d4 * om d4 = bc d4 := QuadraticAlgebra.omega_mul_omega_eq_mk
    unfold vert
    rw [map_neg,map_neg,map_sub,map_pow,map_pow]
    linear_combination hsq
  have hd : X-C x ∣ d4-C (y^2) := by
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_C,d4,eval_sub,eval_one,eval_mul,
      eval_C,eval_pow,eval_X,sub_eq_zero]
    exact h.symm
  apply le_antisymm
  · rw [pt,pt,Ideal.span_pair_mul_span_pair,Ideal.span_le]
    rintro z (rfl|rfl|rfl|hz)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    · rw [Set.mem_singleton_iff] at hz
      rw [hz,hprod,SetLike.mem_coe,Ideal.mem_span_singleton]
      exact map_dvd bc hd
  rw [Ideal.span_singleton_le_iff_mem]
  let I := pt x y * pt x (-y)
  have hm : lin x * vert (-y) - vert y * lin x ∈ I :=
    I.sub_mem (Ideal.mul_mem_mul (lin_mem x y) (vert_mem x (-y)))
      (Ideal.mul_mem_mul (vert_mem x y) (lin_mem x (-y)))
  have e : lin x * vert (-y) - vert y * lin x = bc (C (2*y))*lin x := by
    unfold vert
    rw [map_neg,map_neg,map_mul,map_mul,map_ofNat,map_ofNat]
    ring
  rw [e] at hm
  have hu : IsUnit (bc (C (2*y))) :=
    ((isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hy)).map C).map bc
  exact (I.unit_mul_mem_iff_mem hu).mp hm

theorem pt_bar (x y : K) : (pt x y).map starRingAut = pt x (-y) := by
  have he : starRingAut (vert y) = -vert (-y) := by
    change star (vert y) = _
    apply QuadraticAlgebra.ext <;> simp [vert,om,bc,alg]
  have hl : starRingAut (lin x) = lin x := by
    change star (lin x) = _
    apply QuadraticAlgebra.ext <;> simp [lin,bc,alg]
  rw [pt,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,he,hl,Ideal.span_pair_neg]
  rfl

theorem good_point {x y : R} (h : OnD4 (inc x) (inc y)) (hy : inc y ≠ 0) :
    Good (pt (inc x) (inc y)) (X-C x) := by
  refine ⟨⟨((monic_X_sub_C x).map red).ne_zero,?_⟩,monic_X_sub_C x⟩
  rw [conj_map,pt_bar,pt_prod h hy,Polynomial.map_sub,map_X,map_C]
  rfl

theorem point_value {x y : R} (h : OnD4 (inc x) (inc y)) (hy : inc y ≠ 0) :
    charD (abel d4 (inc x) (inc y)) * (q l * 11 * (q x)^10) = δ y := by
  let z : A := ⟨-C y,1⟩
  have hz : j z ∈ pt (inc x) (inc y) := by
    have e : j z = vert (inc y) := by
      apply QuadraticAlgebra.ext <;> simp [z,j,changeA,vert,om,bc,alg]
    rw [e]; exact vert_mem _ _
  have hg := good_point h hy
  obtain ⟨a,ha⟩ := hg.dv hz
  obtain ⟨H,hH,hs,hchar⟩ := charD_value hg
  have hw : W z = C (δ y) := by
    have hn : der (-C y) = -C (δ y) := by rw [der,map_neg,evC];rfl
    simp only [W,z,der_one,mul_zero,Polynomial.map_one,one_mul,hn]
    ring
  have he := hH z a ⟨hz,ha⟩
  rw [Polynomial.map_sub,map_X,map_C,hw,dvd_iff_isRoot,IsRoot.def,
    eval_sub,eval_mul,eval_C,sub_eq_zero] at he
  rw [natDegree_X_sub_C] at hs hchar
  have hh : H.natDegree = 0 := by
    rcases hs with rfl|e
    · exact natDegree_zero
    omega
  have eh : charD (abel d4 (inc x) (inc y)) = H.eval (q x) := by
    rw [← pt_cls,hchar,eq_C_of_natDegree_eq_zero hh,eval_C,coeff_X_mul,coeff_C_zero]
  have ea : (a.map q).eval (q x) = q l * 11 * (q x)^10 := by
    have e := congrArg (fun f : R[X] => (derivative f).eval x) ha
    have ez : z.norm = (-C y)^2-p*1^2 := norm z
    rw [ez,← map_neg,← map_pow,one_pow,mul_one,p] at e
    simp only [derivative_sub,derivative_C,derivative_one,derivative_mul,
      derivative_X_pow,derivative_X,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
      eval_add,zero_mul,one_mul,zero_add,add_zero,sub_zero,sub_self,
      zero_sub,neg_neg,show 11-1 = (10:ℕ) from rfl] at e
    rw [eval_map]
    rw [eval₂_at_apply,← e,map_mul,map_mul,map_pow,map_natCast]
    push_cast
    ring
  rw [eh,← ea,he]

end F711.J4
end

noncomputable section
namespace F711

def baseD4 := abel d4 1 (-(6*t^2+4*t-13))

namespace J4
open LocalC
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def linD : R →+ k where
  toFun x := res (δ x)
  map_zero' := by rw [δ,map_zero];rfl
  map_add' x y := by rw [δ,map_add];rfl

theorem lin_mul (x y : R) : linD (x*y) = red x*linD y+linD x*red y := by
  change res (δ (x*y)) = _
  rw [dmul,map_add,map_mul,map_mul,resq,resq]
  rfl

theorem lin_tr : linD tr = 1 := by
  change res (taylor tr).snd = _
  rw [tt];rfl

theorem lin_int (a : ℤ) : linD a = 0 := by
  change res (taylor a).snd = _
  rw [map_intCast,TrivSqZeroExt.snd_intCast,map_zero]

theorem lin_one : linD 1 = 0 := by simpa using lin_int 1

theorem lift_jet {Y : K} (hj : Jet Y) :
    ∃ y : R, inc y = Y ∧ red y = 2 ∧ linD y ≠ 0 := by
  obtain ⟨a,b,u,v,w,hd,hn,he,eq⟩ := hj
  let d : R := a+(1-tr-tr^2)*b
  let n : R := u+v*tr+w*tr^2
  have ht : (1-2-2^2:k) = 2 := by decide
  have hd' : red d ≠ 0 := by
    have e := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hd
    push_cast at e
    simpa only [d,map_add,map_intCast,map_mul,map_pow,map_sub,map_one,red_tr,ht] using
      (show (a:k)+2*b ≠ 0 from e)
  obtain ⟨c,hc⟩ := (unit hd').exists_right_inv
  let y := n*c
  have hy : y*d = n := by unfold y;rw [mul_assoc,mul_comm c,hc,mul_one]
  have hdy : inc y = Y := by
    have h0 := (map_ne_zero_iff inc inc_inj).mpr (show d ≠ 0 by
      intro e;apply hd';rw [e,map_zero])
    apply mul_right_cancel₀ h0
    rw [← map_mul,hy]
    simp only [n,d,map_add,map_mul,map_intCast,map_pow,map_sub,map_one,
      show inc tr = t from rfl]
    exact eq.symm
  have hr : red y = 2 := by
    apply mul_right_cancel₀ hd'
    rw [← map_mul,hy]
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr he
    push_cast at H
    simp only [n,d,map_add,map_mul,map_intCast,map_pow,map_sub,map_one,red_tr,ht]
    linear_combination H
  refine ⟨y,hdy,hr,?_⟩
  intro h0
  have H := congrArg linD hy
  rw [lin_mul,hr,h0] at H
  simp only [d,n,sq,map_add,map_sub,lin_mul,lin_int,lin_tr,lin_one,
    red_tr,map_intCast,map_one,map_mul] at H
  apply hn
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
  push_cast
  linear_combination -H

theorem lift_x {x : K} {y : R} (h : OnD4 x (inc y)) : ∃ a : R, inc a = x := by
  obtain ⟨m,hm⟩ := clear x
  suffices ∀ n : ℕ, ∀ z : R, inc z = piC^n*x → ∃ a : R, inc a = x from
    this m ⟨_,hm⟩ rfl
  intro n
  induction n with
  | zero => intro z hz; exact ⟨z,by simpa using hz⟩
  | succ n ih =>
    intro z hz
    have he : l*z^11 = (1-y^2)*(rho^(n+1))^11 := by
      apply inc_inj
      simp only [map_mul,map_sub,map_pow,map_one,hz,li,show inc rho = piC from rfl]
      unfold OnD4 at h
      linear_combination (piC^(n+1))^11*h
    have e := congrArg red he
    rw [map_mul,map_pow,lr,map_mul,map_pow,map_pow,red_rho,zero_pow (by omega),
      zero_pow (by decide : 11 ≠ 0),mul_zero] at e
    have h0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left (by decide : (4:k) ≠ 0))
    obtain ⟨u,hu⟩ := (red_zero _).mp h0
    rw [hu,map_mul,show inc rho = piC from rfl,pow_succ',mul_assoc] at hz
    exact ih u (mul_left_cancel₀ pi_ne hz)

def first := res.toAddMonoidHom.comp charD
def second : Jac d4 →+ k where
  toFun x := (charD x).snd
  map_zero' := by rw [map_zero];rfl
  map_add' _ _ := by rw [map_add];rfl

theorem detect {X Y : K} (h : OnD4 X Y) (hj : Jet Y) :
    first (abel d4 X Y) ≠ 0 := by
  obtain ⟨y,rfl,hr,hn⟩ := lift_jet hj
  obtain ⟨x,rfl⟩ := lift_x h
  have hy : inc y ≠ 0 := by
    intro he
    rw [(map_eq_zero_iff inc inc_inj).mp he,map_zero] at hr
    revert hr;decide
  intro e
  change res (charD _) = 0 at e
  apply hn
  change res (δ y) = 0
  rw [← point_value h hy,map_mul,e,zero_mul]

theorem base : first baseD4 = 0 ∧ second baseD4 ≠ 0 := by
  let y : R := -(6*tr^2+4*tr-13)
  have he : inc y = -(6*t^2+4*t-13) := by
    simp only [y,map_neg,map_sub,map_add,map_mul,map_pow,map_ofNat,show inc tr = t from rfl]
  have hy : inc y ≠ 0 := by
    intro h
    have e := congrArg red ((map_eq_zero_iff inc inc_inj).mp h)
    simp only [y,map_neg,map_sub,map_add,map_mul,map_pow,map_ofNat,red_tr,map_zero] at e
    revert e;decide
  have hd : δ y = (⟨0,2⟩ : S) := by
    simp only [δ,y,map_neg,map_sub,map_add,map_mul,map_pow,map_ofNat,tt]
    apply TrivSqZeroExt.ext <;> decide
  have hh := point_value (x := 1) (y := y) (by rw [map_one,he];exact knownD4) hy
  rw [hd,map_one,map_one,he,ql,one_pow,mul_one] at hh
  change charD baseD4 * (4*11) = (⟨0,2⟩ : S) at hh
  change (charD baseD4).fst = 0 ∧ (charD baseD4).snd ≠ 0
  have hf : (charD baseD4).fst = 0 := by
    have e := congrArg res hh
    rw [map_mul,map_mul,map_ofNat,map_ofNat] at e
    exact (mul_eq_zero.mp (show res (charD baseD4)*(4*11) = 0 from e)).resolve_right (by decide)
  refine ⟨hf,fun hs => ?_⟩
  have h0 : charD baseD4 = 0 := TrivSqZeroExt.ext hf hs
  rw [h0,zero_mul] at hh
  exact (by decide : (0:k) ≠ 2) (congrArg TrivSqZeroExt.snd hh)

end J4

/-- Reduce modulo (t-2)^3, trivialize the unit coefficient by an eleventh
root and use the first two infinitesimal coordinates of the Abel map. -/
theorem jetCharacters :
    ∃ L M : Jac d4 →+ ZMod 7, L baseD4 = 0 ∧ M baseD4 ≠ 0 ∧
      ∀ X Y : K, OnD4 X Y → Jet Y → L (abel d4 X Y) ≠ 0 := by
  exact ⟨J4.first,J4.second,J4.base.1,J4.base.2,fun _ _ => J4.detect⟩

theorem seven_of_character {G : Type} [AddCommGroup G] (L : G →+ ZMod 7)
    {P Q : G} {a b : ℤ} (hP : L P ≠ 0) (hQ : L Q = 0)
    (h : a • P + b • Q = 0) : (7 : ℤ) ∣ a := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he := congrArg L h
  rw [map_add, map_zsmul, map_zsmul, hQ, smul_zero, add_zero, map_zero, zsmul_eq_mul] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ((mul_eq_zero.mp he).resolve_right hP)

theorem jetIndependent {X Y : K} (h : OnD4 X Y) (hj : Jet Y)
    {a b : ℤ} (hab : a • abel d4 X Y + b • baseD4 = 0) :
    (7 : ℤ) ∣ a ∧ (7 : ℤ) ∣ b := by
  obtain ⟨L,M,hL,hM,hX⟩ := jetCharacters
  have ha := seven_of_character L (hX X Y h hj) hL hab
  have he := congrArg M hab
  rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
    (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mpr ha, zero_mul, zero_add, map_zero] at he
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨ha, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ((mul_eq_zero.mp he).resolve_right hM)⟩

end F711
end
