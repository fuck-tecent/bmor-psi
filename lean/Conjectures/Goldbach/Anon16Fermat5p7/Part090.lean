import Conjectures.Goldbach.Anon16Fermat5p7.Part089
import Conjectures.Goldbach.Anon16Fermat5p7.Part018

noncomputable section
namespace F57Cubic
open Polynomial Fermat57.Descent
abbrev L := AlgebraicClosure ℚ
abbrev ι := algebraMap ℚ L

def pad (A : ℚ[X]) := A * X^(3-A.natDegree)
def curve (h k : ℤ) : ℚ[X] := C (k:ℚ)*(C (h:ℚ)+C 4*X^7)

theorem pad_monic {A : ℚ[X]} (hA : A.Monic) : (pad A).Monic :=
  hA.mul (monic_X_pow _)
theorem pad_deg {A : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3) : (pad A).natDegree = 3 := by
  unfold pad
  rw [natDegree_mul hA.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow]; omega

theorem rational_prod {P : ℚ[X]} (hP : P.Monic)
    {x y z : L} (roots : (P.map ι).roots = {x,y,z}) (Q : ℚ[X]) :
    (P.resultant Q : L) = (Q.map ι).eval x * (Q.map ι).eval y * (Q.map ι).eval z := by
  classical
  have hdeg (g : ℚ[X]) : (g.map ι).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective ι.injective g
  change ι (P.resultant Q) = _
  rw [← resultant_map_map, ← hdeg P, resultant_eq_prod_eval _ _ _
    (hdeg Q).le (IsAlgClosed.splits _), (hP.map ι).leadingCoeff, one_pow, one_mul,roots]
  simp [mul_assoc]

theorem rational_ratios {P : ℚ[X]} (hP : P.Monic)
    {x y z : L} (roots : (P.map ι).roots = {x,y,z}) {G H : ℚ[X]}
    (hx : (G.map ι).eval x ≠ 0) (hy : (G.map ι).eval y ≠ 0) (hz : (G.map ι).eval z ≠ 0) :
    RatMoments ((H.map ι).eval x / (G.map ι).eval x)
      ((H.map ι).eval y / (G.map ι).eval y) ((H.map ι).eval z / (G.map ι).eval z) := by
  intro u
  refine ⟨P.resultant (G+C u * H) / P.resultant G, ?_⟩
  rw [Rat.cast_div,rational_prod hP roots,rational_prod hP roots]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_add,eval_mul,eval_C]
  change ((_ + (u:L)*_) * (_ + (u:L)*_) * (_ + (u:L)*_))/_ = _
  field_simp

theorem ratio_square {A Y : ℚ[X]} {h k : ℤ} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hir : Irreducible (septic (h:ℚ))) (hk : Odd k) (hm : A ∣ Y^2 - curve h k)
    {x : L} (hx : x ∈ ((pad A).map ι).roots) :
    ((curve h k).map ι).eval x ≠ 0 ∧
    K1 x = (k:L)*K0 (h:L) x *
      (((C 2 * X^3 * Y).map ι).eval x / ((curve h k).map ι).eval x)^2 := by
  have hs := (mem_roots ((pad_monic hA).map ι).ne_zero).mp hx
  have hcop : IsCoprime (septic (h:ℚ)) (pad A) := by
    apply hir.coprime_iff_not_dvd.mpr
    intro hdiv
    have ht := natDegree_le_of_dvd hdiv (pad_monic hA).ne_zero
    rw [pad_deg hA hd,septic,natDegree_X_pow_sub_C] at ht
    omega
  have hn : ((septic (h:ℚ)).map ι).eval x ≠ 0 := by
    obtain ⟨U,V,he⟩ := hcop
    have he' := congrArg (fun p : ℚ[X] => (p.map ι).eval x) he
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,
      eval_mul,eval_one,show ((pad A).map ι).eval x = 0 from hs,mul_zero,add_zero] at he'
    intro h0
    rw [h0,mul_zero] at he';exact zero_ne_one he'
  have hk0 : (k:L) ≠ 0 := by
    have hj : k ≠ 0 := by intro he; rw [he] at hk; exact absurd hk (by simp)
    exact_mod_cast hj
  have he : ((curve h k).map ι).eval x = (k:L)*K0 (h:L) x := by
    simp [curve,K0,ι]
  have hz : ((curve h k).map ι).eval x ≠ 0 := by
    rw [he]
    refine mul_ne_zero hk0 ?_
    simp [septic,ι] at hn
    intro hm
    apply hn
    unfold K0 at hm
    linear_combination hm/4
  refine ⟨hz,?_⟩
  rw [← he]
  rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,eval_mul,eval_mul,eval_C,eval_pow,eval_X,map_ofNat,K1]
  by_cases hx0 : x = 0
  · simp [hx0]
  have hax : (A.map ι).IsRoot x := by
    simp only [IsRoot.def,pad,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      eval_mul,eval_pow,eval_X] at hs
    exact (mul_eq_zero.mp hs).resolve_right (pow_ne_zero _ hx0)
  have hy := hax.dvd (Polynomial.map_dvd ι hm)
  rw [IsRoot.def,Polynomial.map_sub,Polynomial.map_pow,eval_sub,eval_pow,sub_eq_zero] at hy
  field_simp
  rw [hy];ring

theorem root_vieta {P : ℚ[X]} (hP : P.Monic) {x y z : L}
    (roots : (P.map ι).roots = {x,y,z}) :
    ((P.coeff 2):L) = -(x+y+z) ∧ ((P.coeff 1):L) = x*y+y*z+z*x ∧
       ((P.coeff 0):L) = -(x*y*z) := by
  have he := (IsAlgClosed.splits (P.map ι)).eq_prod_roots_of_monic (hP.map ι)
  rw [roots] at he
  have hh : P.map ι = X^3 - C (x+y+z)*X^2 + C (x*y+y*z+z*x)*X - C (x*y*z) := by
    rw [he];simp;ring
  have h2 := congrArg (fun p : L[X] => p.coeff 2) hh
  have h1 := congrArg (fun p : L[X] => p.coeff 1) hh
  have h0 := congrArg (fun p : L[X] => p.coeff 0) hh
  simp [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,ι,-map_add,-map_mul] at h2 h1 h0
  exact ⟨by rw [h2];ring,h1,h0⟩

theorem capped_mumford {A Y : ℚ[X]} {a b c d h k : ℤ}
    (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hir : Irreducible (septic (h:ℚ))) (hk : Odd k) (hh : Odd h)
    (hm : A ∣ Y^2 - curve h k)
    (hprim : Primitive a b c d)
    (e2 : (b:ℚ) = (a:ℚ)*(pad A).coeff 2)
    (e1 : (c:ℚ) = (a:ℚ)*(pad A).coeff 1)
    (e0 : (d:ℚ) = (a:ℚ)*(pad A).coeff 0) :
    Capped a b c d := by
  classical
  have hcard : ((pad A).map ι).roots.card = 3 := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map_eq_of_injective
      ι.injective,pad_deg hA hd]
  obtain ⟨x,y,z,hxyz⟩ := Multiset.card_eq_three.mp hcard
  obtain ⟨hb,hc,hd'⟩ := root_vieta (pad_monic hA) hxyz
  have hs := @ratio_square A Y h k hA hd hir hk hm
  obtain ⟨hx,ex⟩ := hs (x:=x) (by rw [hxyz];simp)
  obtain ⟨hy,ey⟩ := hs (x:=y) (by rw [hxyz];simp)
  obtain ⟨hz,ez⟩ := hs (x:=z) (by rw [hxyz];simp)
  apply capped_of_roots hk hh hprim _ _ _ ex ey ez
    (rational_ratios (pad_monic hA) hxyz hx hy hz)
  · have e := congrArg (fun q : ℚ => (q:L)) e2
    simp only [Rat.cast_intCast,Rat.cast_mul,hb] at e
    rw [e,mul_neg,neg_mul]
  · have e := congrArg (fun q : ℚ => (q:L)) e1
    simpa only [Rat.cast_intCast,Rat.cast_mul,hc] using e
  · have e := congrArg (fun q : ℚ => (q:L)) e0
    simp only [Rat.cast_intCast,Rat.cast_mul,hd'] at e
    rw [e,mul_neg,neg_mul]

theorem reduce_common {u v w : ℚ} {a b c d : ℤ} (ha : a ≠ 0)
    (e2 : (b:ℚ) = (a:ℚ)*u) (e1 : (c:ℚ) = (a:ℚ)*v) (e0 : (d:ℚ) = (a:ℚ)*w) :
    ∃ a b c d : ℤ, a ≠ 0 ∧ Primitive a b c d ∧
      (b:ℚ) = (a:ℚ)*u ∧ (c:ℚ) = (a:ℚ)*v ∧ (d:ℚ) = (a:ℚ)*w := by
  induction a using WellFounded.induction (measure Int.natAbs).wf generalizing b c d with
  | h a ih =>
    by_cases hp : Primitive a b c d
    · exact ⟨a,b,c,d,ha,hp,e2,e1,e0⟩
    simp only [Primitive,not_or,Int.not_odd_iff_even] at hp
    obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩,⟨t,rfl⟩,⟨z,rfl⟩⟩ := hp
    push_cast at e2 e1 e0
    apply ih r (by change r.natAbs < (r+r).natAbs;omega) (b:=s) (c:=t) (d:=z) (by omega)
    · linear_combination e2/2
    · linear_combination e1/2
    · linear_combination e0/2

theorem primitive_common (u v w : ℚ) :
    ∃ a b c d : ℤ, a ≠ 0 ∧ Primitive a b c d ∧
      (b:ℚ) = (a:ℚ)*u ∧ (c:ℚ) = (a:ℚ)*v ∧ (d:ℚ) = (a:ℚ)*w := by
  apply reduce_common (a := u.den*(v.den:ℤ)*w.den)
     (b := u.num*v.den*w.den) (c := u.den*v.num*(w.den:ℤ)) (d := u.den*(v.den:ℤ)*w.num)
  · exact mul_ne_zero (mul_ne_zero (Int.ofNat_ne_zero.mpr u.den_ne_zero)
      (Int.ofNat_ne_zero.mpr v.den_ne_zero)) (Int.ofNat_ne_zero.mpr w.den_ne_zero)
  · push_cast;rw [← Rat.den_mul_eq_num u];ring
  · push_cast;rw [← Rat.den_mul_eq_num v];ring
  · push_cast;rw [← Rat.den_mul_eq_num w];ring

theorem exists_capped_mumford {A Y : ℚ[X]} {h k : ℤ} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hir : Irreducible (septic (h:ℚ))) (hk : Odd k) (hh : Odd h)
    (hm : A ∣ Y^2 - curve h k) :
    ∃ a b c d : ℤ, a ≠ 0 ∧ Capped a b c d ∧
      (b:ℚ) = (a:ℚ)*(pad A).coeff 2 ∧ (c:ℚ) = (a:ℚ)*(pad A).coeff 1 ∧
      (d:ℚ) = (a:ℚ)*(pad A).coeff 0 := by
  obtain ⟨a,b,c,d,ha,hp,e2,e1,e0⟩ :=
    primitive_common ((pad A).coeff 2) ((pad A).coeff 1) ((pad A).coeff 0)
  exact ⟨a,b,c,d,ha,capped_mumford hA hd hir hk hh hm hp e2 e1 e0,e2,e1,e0⟩

theorem C7_capped {A Y : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hm : A ∣ Y^2 - (C 20*X^7+5)) :
    ∃ a b c d : ℤ, a ≠ 0 ∧ Capped a b c d ∧
      (b:ℚ) = (a:ℚ)*(pad A).coeff 2 ∧ (c:ℚ) = (a:ℚ)*(pad A).coeff 1 ∧
      (d:ℚ) = (a:ℚ)*(pad A).coeff 0 := by
  apply exists_capped_mumford (Y:=Y) (h:=1) (k:=5) hA hd
    (by simpa using c7_irred) ⟨2,rfl⟩ ⟨0,rfl⟩
  rw [show curve 1 5 = C 20*X^7+5 by simp only [curve,Int.cast_one,Int.cast_ofNat,map_ofNat,map_one];ring]
  exact hm

theorem D7_capped {A Y : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hm : A ∣ Y^2 - (C 4*X^7+C (5^9:ℚ))) :
    ∃ a b c d : ℤ, a ≠ 0 ∧ Capped a b c d ∧
      (b:ℚ) = (a:ℚ)*(pad A).coeff 2 ∧ (c:ℚ) = (a:ℚ)*(pad A).coeff 1 ∧
      (d:ℚ) = (a:ℚ)*(pad A).coeff 0 := by
  apply exists_capped_mumford (Y:=Y) (h:=5^9) (k:=1) hA hd
    (by rw [Int.cast_pow,Int.cast_ofNat];exact d7_irred) ⟨0,rfl⟩ (Odd.pow (show Odd (5:ℤ) from ⟨2,rfl⟩))
  rw [show curve (5^9) 1 = C 4*X^7 + C (5^9:ℚ) by norm_num [curve];ring]
  exact hm

end F57Cubic
