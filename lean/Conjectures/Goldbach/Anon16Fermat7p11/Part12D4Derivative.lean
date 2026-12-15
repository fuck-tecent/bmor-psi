import Conjectures.Goldbach.Anon16Fermat7p11.Part12D4Head

noncomputable section
namespace F711.J4
open Polynomial LocalC Descent
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem charA0 : CharP A₀ 7 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr
  rw [← map_natCast (con p₀),CharP.cast_eq_zero k 7,map_zero]

theorem domainA0 : IsDomain A₀ := by
  let : NoZeroDivisors A₀ := by
    constructor
    intro x y h
    by_contra! hn
    apply mul_ne_zero (norm_nonzero deg0 hn.1) (norm_nonzero deg0 hn.2)
    rw [← map_mul,h,QuadraticAlgebra.norm_zero]
  exact NoZeroDivisors.to_isDomain _

local instance : CharP A₀ 7 := charA0
local instance : IsDomain A₀ := domainA0

def vel (z : A₀) : A₀ :=
  ⟨p₀*derivative z.im + 4*derivative p₀*z.im,derivative z.re⟩

theorem vel_mul (x y : A₀) : vel (x*y) = vel x*y + x*vel y := by
  have h7 : (7 : k[X]) = 0 := CharP.cast_eq_zero _ 7
  apply QuadraticAlgebra.ext <;>
    simp only [vel,QuadraticAlgebra.re_mul,QuadraticAlgebra.re_add,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.im_add,zero_mul,add_zero,derivative_mul,map_add]
  · ring
  · linear_combination -derivative p₀*x.im*y.im*h7

theorem vel_seven (x : A₀) : vel (x^7) = 0 := by
  have he (n : ℕ) : vel (x^(n+1)) = (n+1:A₀)*x^n*vel x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ x (n+1),vel_mul,ih,pow_succ,Nat.cast_succ]
      ring
  have hn : ((6:ℕ):A₀)+1 = 0 := by rw [← Nat.cast_succ];exact CharP.cast_eq_zero _ 7
  rw [he 6,hn,zero_mul,zero_mul]

theorem pole_vel (x : A₀) : (vel x).norm.natDegree ≤ x.norm.natDegree+9 := by
  obtain ⟨hr,hi⟩ := norm_bounds deg0 x
  rw [pole_iff deg0]
  change 2*(p₀*derivative x.im + 4*derivative p₀*x.im).natDegree ≤ _ ∧
    (derivative x.re ≠ 0 → 11+2*(derivative x.re).natDegree ≤ _)
  constructor
  · by_cases he : x.im = 0
    · simp [he]
    have hh := hi he
    have h1 := natDegree_derivative_le x.im
    have h2 := natDegree_derivative_le p₀
    have h3 := deg0
    have h4 : (p₀*derivative x.im).natDegree ≤ 10+x.im.natDegree := by
      by_cases hz : x.im.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hz,derivative_C,mul_zero];simp
      apply natDegree_mul_le.trans;omega
    have h5 : (4*derivative p₀*x.im).natDegree ≤ 10+x.im.natDegree := by
      apply natDegree_mul_le.trans
      apply Nat.add_le_add_right
      apply natDegree_mul_le.trans
      rw [natDegree_ofNat];omega
    have := natDegree_add_le (p₀*derivative x.im) (4*derivative p₀*x.im)
    omega
  intro hd
  have h : x.re.natDegree ≠ 0 := by
    intro e
    rw [eq_C_of_natDegree_eq_zero e,derivative_C] at hd
    contradiction
  have := natDegree_derivative_lt h
  omega

theorem extract_log {z : A₀} (hz : z ≠ 0) (h : z ∣ vel z) :
    ∃ g : k[X], g.natDegree ≤ 4 ∧ derivative z.re = g*z.im ∧
      p₀*derivative z.im + 4*derivative p₀*z.im = g*z.re := by
  obtain ⟨a,ha⟩ := h
  have hl : a.norm.natDegree ≤ 9 := by
    by_cases e : a = 0
    · simp [e]
    have := pole_vel z
    rw [ha,map_mul,natDegree_mul (norm_nonzero deg0 hz) (norm_nonzero deg0 e)] at this
    omega
  rw [pole_iff deg0] at hl
  have hi : a.im = 0 := by by_contra h;have := hl.2 h;omega
  have he : vel z = alg p₀ a.re * z := by
    rw [ha,mul_comm]
    exact congrArg (· * z) (QuadraticAlgebra.ext rfl hi)
  refine ⟨a.re,by omega,?_,?_⟩
  · exact (congrArg QuadraticAlgebra.im he).trans (scalar _ _).2
  · exact (congrArg QuadraticAlgebra.re he).trans (scalar _ _).1

def tests (z w : A₀) : Ideal k[X] := {
  carrier := {u | z ∣ w * alg p₀ (u^7)}, add_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq,add_pow_char,map_add,mul_add]
    exact dvd_add ha hb,
  zero_mem' := by simp
  smul_mem' := by
    intro a b hb
    rw [Set.mem_ofPred_eq,smul_eq_mul,mul_pow,map_mul,mul_left_comm]
    exact dvd_mul_of_dvd_right hb _ }

theorem pow7_re (x : A₀) : (x^7).re = x.re^7 := by
  have e : x = alg p₀ x.re + alg p₀ x.im * om p₀ := by
    apply QuadraticAlgebra.ext <;> simp [alg,om]
  conv_lhs => rw [e,add_pow_char,mul_pow,← map_pow,← map_pow,QuadraticAlgebra.re_add,
    (scalar _ _).1]
  have ho : (om p₀ ^ 7).re = 0 := by
    rw [pow_succ,om_even p₀ 3,(scalar _ _).1];simp [om]
  rw [ho,mul_zero,add_zero]
  rfl

set_option maxHeartbeats 800000 in
theorem divide7 {a b : A₀} (ha : a ≠ 0) (h : a^7 ∣ b^7) : a ∣ b := by
  let v := star a*b
  have hd : alg p₀ a.norm ^ 7 ∣ v^7 := by
    unfold v
    rw [alg,QuadraticAlgebra.algebraMap_norm_eq_mul_star,mul_comm a,mul_pow,mul_pow]
    exact mul_dvd_mul_left _ h
  obtain ⟨q,hq⟩ := hd
  rw [← map_pow] at hq
  have hr : a.norm ∣ v.re := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 7) (by decide)).mp
    rw [← pow7_re,hq,(scalar _ _).1]
    exact dvd_mul_right _ _
  have hn : a.norm^2 ∣ v.norm := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 7) (by decide)).mp
    rw [← map_pow QuadraticAlgebra.norm v 7,hq,map_mul,show (alg p₀ (a.norm^7)).norm = (a.norm^7)^2 by simp [alg]; ring,← pow_mul,← pow_mul,Nat.mul_comm 2 7]
    exact dvd_mul_right _ _
  rw [norm v] at hn
  have hi : a.norm ∣ v.im := cancel_squarefree sf0 ((dvd_sub_right (pow_dvd_pow_of_dvd hr 2)).mp hn)
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hi
  have he : v = alg p₀ a.norm * ⟨x,y⟩ := by
    apply QuadraticAlgebra.ext
    · rw [(scalar _ _).1];exact hx
    · rw [(scalar _ _).2];exact hy
  unfold v at he
  rw [alg,QuadraticAlgebra.algebraMap_norm_eq_mul_star,mul_comm a,mul_assoc] at he
  exact ⟨_,mul_left_cancel₀ (star_ne_zero.mpr ha) he⟩

theorem test_deriv {z x b : A₀} (he : x^7 = z*b) :
    z ∣ vel z*alg p₀ b.norm := by
  have hh := vel_seven x
  rw [he,vel_mul] at hh
  rw [alg,QuadraticAlgebra.algebraMap_norm_eq_mul_star,← mul_assoc,eq_neg_of_add_eq_zero_left hh]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_right _ _)) _

variable {I : Ideal B} {D : R[X]} {z : A} {c : R}

theorem test_factor (_hi : Good I D) (h7 : Good (I^7) (D^7))
    (hz : Test (I^7) (D^7) z (C c)) (hc : IsUnit c) {x : A} {a : R[X]}
    (ht : Test I D x a) : ∃ b : A₀, (r x)^7 = r z*b ∧
      (a.map red)^7 = C (red c)*b.norm := by
  obtain ⟨b,hb⟩ := divides_section h7 hc hz (x^7) (by rw [map_pow];exact Ideal.pow_mem_pow ht.1 _)
  have he := congrArg QuadraticAlgebra.norm hb
  rw [map_pow,map_mul,ht.2,hz.2,mul_pow,mul_assoc] at he
  have hh := mul_left_cancel₀ h7.ne he
  refine ⟨r b,by rw [← map_pow,hb,map_mul],?_⟩
  rw [← nmap red pr0,← Polynomial.map_pow,hh,Polynomial.map_mul,map_C]

theorem vel_dvd (hi : Good I D) (h7 : Good (I^7) (D^7))
    (hz : Test (I^7) (D^7) z (C c)) (hc : IsUnit c) : r z ∣ vel (r z) := by
  suffices (1:k[X]) ∈ tests (r z) (vel (r z)) by
    change r z ∣ vel (r z) * alg p₀ ((1:k[X])^7) at this
    simpa using this
  apply hi.cover0
  intro x a ht
  obtain ⟨b,hb,hb'⟩ := test_factor hi h7 hz hc ht
  change r z ∣ vel (r z) * alg p₀ ((a.map red)^7)
  rw [hb',map_mul,mul_left_comm]
  exact dvd_mul_of_dvd_right (test_deriv hb) _

def testsMem (L : Ideal A₀) (w : A₀) : Ideal k[X] := {
  carrier := {u | w * alg p₀ (u^7) ∈ L}, add_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq,add_pow_char,map_add,mul_add]
    exact L.add_mem ha hb,
  zero_mem' := by simp
  smul_mem' := by
    intro a b hb
    rw [Set.mem_ofPred_eq,smul_eq_mul,mul_pow,map_mul,mul_left_comm]
    exact L.mul_mem_left _ hb }

theorem root_mem (hi : Good I D) (h7 : Good (I^7) (D^7))
    (hz : Test (I^7) (D^7) z (C c)) (hc : IsUnit c)
    {w : A₀} (hw : r z = w^7) (hw0 : w ≠ 0) : w ∈ special I := by
  suffices (1:k[X]) ∈ testsMem (special I) w by
    change w * alg p₀ ((1:k[X])^7) ∈ special I at this
    simpa using this
  apply hi.cover0
  intro x a ht
  obtain ⟨b,hb,hb'⟩ := test_factor hi h7 hz hc ht
  rw [hw] at hb
  obtain ⟨u,hu⟩ := divide7 hw0 (b := r x) ⟨b,hb⟩
  rw [hu,mul_pow] at hb
  have he := mul_left_cancel₀ (pow_ne_zero 7 hw0) hb
  change w * alg p₀ ((a.map red)^7) ∈ special I
  rw [hb',map_mul,mul_left_comm,alg,QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    ← mul_assoc w,← he,pow_succ' u 6,← mul_assoc w,← hu]
  apply Ideal.mul_mem_left
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_right
  exact (special_mem _ _).mpr ⟨x,ht.1,rfl⟩

theorem of_log (h : ∀ z : A₀, ∀ g : k[X], g.natDegree ≤ 4 →
    derivative z.re = g*z.im → p₀*derivative z.im + 4*derivative p₀*z.im = g*z.re →
    ∃ w : A₀, z = w^7) : SeventhReduction := by
  intro I D hi he
  have hg (n : ℕ) : Good (I^(n+1)) (D^(n+1)) := by
    induction n with
    | zero => simpa using hi
    | succ n ih => rw [pow_succ I (n+1),pow_succ D (n+1)]; exact ih.mul hi
  have h7 : Good (I^7) (D^7) := hg 6
  obtain ⟨z,c,hc,hz,_⟩ := principal_test h7 he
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
  obtain ⟨g,hg,h1,h2⟩ := extract_log hr0 (vel_dvd hi h7 hz hc)
  obtain ⟨w,hw⟩ := h _ g hg h1 h2
  have hw0 : w ≠ 0 := by intro e; simp [hw,e] at hr0
  rw [hw,map_pow,natDegree_pow] at hr
  exact ⟨w,root_mem hi h7 hz hc hw hw0,hw0,by omega⟩

end F711.J4
end
