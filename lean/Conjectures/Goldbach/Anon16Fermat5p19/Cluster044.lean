import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster028
import Mathlib.Algebra.Polynomial.RingDivision

section
/-! Genus-four interpolation, adapted from our verified 5p7 Part059. -/
section
namespace F519Half.Interp
open Polynomial
variable {K : Type*} [Field K]

private theorem small {n : ℕ} (hn : 0 < n) (g : degreeLT K n) :
    (g.val).natDegree < n := by
  by_cases h : g.val = 0
  · simpa [h] using hn
  exact (natDegree_lt_iff_degree_lt h).2 (mem_degreeLT.mp g.property)

private theorem ltFin (n : ℕ) :
    Module.finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private theorem aqFin (f : K[X]) : Module.finrank K (AdjoinRoot f) = f.natDegree :=
  finrank_quotient_span_eq_natDegree (f := f)

theorem interpolate {f u : K[X]} (hf : f.Monic) (hu : u.Monic) (s v : K[X])
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlt : f.natDegree + u.natDegree < a + (b + c)) :
    ∃ r q m : K[X], r.natDegree < a ∧ q.natDegree < b ∧ m.natDegree < c ∧
      f ∣ r - s * q ∧ u ∣ r - v * m ∧ ¬(r = 0 ∧ q = 0 ∧ m = 0) := by
  let _ := hf.finite_adjoinRoot
  let _ := hu.finite_adjoinRoot
  let _ := FiniteDimensional.of_injective (degreeLTEquiv K a).toLinearMap
    (degreeLTEquiv K a).injective
  let _ := FiniteDimensional.of_injective (degreeLTEquiv K b).toLinearMap
    (degreeLTEquiv K b).injective
  let _ := FiniteDimensional.of_injective (degreeLTEquiv K c).toLinearMap
    (degreeLTEquiv K c).injective
  let L : (degreeLT K a × degreeLT K b × degreeLT K c) →ₗ[K]
      (AdjoinRoot f × AdjoinRoot u) :=
    { toFun := fun z => (AdjoinRoot.mkₐ f (z.1.val - s * z.2.1.val),
                         AdjoinRoot.mkₐ u (z.1.val - v * z.2.2.val))
      map_add' := by
        intro x y
        ext <;> simp [mul_add] <;> ring
      map_smul' := by
        intro t x
        ext <;> simp [← smul_sub] }
  have hn : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod, aqFin, ltFin]
    exact hlt
  obtain ⟨⟨r,q,m⟩,hk,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hz := LinearMap.mem_ker.mp hk
  refine ⟨r.val,q.val,m.val,small ha r,small hb q,small hc m,
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.fst hz),
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.snd hz), ?_⟩
  rintro ⟨hr,hq,hm⟩
  exact hne (Prod.ext (Subtype.ext hr) (Prod.ext (Subtype.ext hq) (Subtype.ext hm)))

end F519Half.Interp
end

section
namespace F519Half.Interp
open Polynomial
variable {K : Type*} [Field K]


structure HalfData (f u v w : K[X]) where
  r : K[X]
  q : K[X]
  m : K[X]
  hq : q ≠ 0
  hrdeg : r.natDegree < (8 + u.natDegree)/2 + 1
  hqdeg : q.natDegree < 5
  hmdeg : m.natDegree < (u.natDegree-1)/2 + 1
  hpoint : u ∣ r - v*m
  hnorm : r^2 - w*q^2 = f*m^2

theorem halfFromSquare {f u v w : K[X]}
    (hf : f.Monic) (hd : f.natDegree = 9) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree)
    (hw : u ∣ w) (hwdeg : w.natDegree = u.natDegree)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f w)) :
    Nonempty (HalfData f u v w) := by
  obtain ⟨z,hz⟩ := hsq
  obtain ⟨s,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r,q,m,hr,hq,hm,hs,hv,hne⟩ :=
    interpolate hf hu s v ((8+u.natDegree)/2 + 1) 5 ((u.natDegree-1)/2 + 1)
      (by omega) (by decide) (by omega) (by omega)
  have hdv : f*u ∣ r^2 - w*q^2 - f*m^2 := by
    apply hcop.mul_dvd
    · rw [← AdjoinRoot.mk_eq_zero]
      have hh := AdjoinRoot.mk_eq_mk.mpr hs
      simp only [map_sub, map_pow, hh, map_mul, hz, AdjoinRoot.mk_self]
      ring
    · rw [← AdjoinRoot.mk_eq_zero]
      have hh := AdjoinRoot.mk_eq_mk.mpr hv
      have hh' := AdjoinRoot.mk_eq_mk.mpr hp
      simp only [map_sub, map_pow, hh, map_mul, AdjoinRoot.mk_eq_zero.mpr hw, hh']
      ring
  have hn : r^2 - w*q^2 = f*m^2 := by
    by_contra hz'
    have hbig := natDegree_le_of_dvd hdv (sub_ne_zero.mpr hz')
    rw [natDegree_mul hf.ne_zero hu.ne_zero, hd] at hbig
    have hh1 := natDegree_sub_le (r^2 - w*q^2) (f*m^2)
    have hh2 := natDegree_sub_le (r^2) (w*q^2)
    have hh3 := natDegree_mul_le (p := w) (q := q^2)
    have hh4 := natDegree_mul_le (p := f) (q := m^2)
    rw [natDegree_pow] at hh2
    rw [natDegree_pow, hwdeg] at hh3
    rw [natDegree_pow, hd] at hh4
    omega
  have hq0 : q ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hn
    by_cases hm0 : m = 0
    · rw [hm0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hn
      exact hne ⟨by by_contra hh; exact pow_ne_zero 2 hh hn, he, hm0⟩
    have ht := congrArg natDegree hn
    rw [natDegree_pow, natDegree_mul hf.ne_zero (pow_ne_zero _ hm0), hd, natDegree_pow] at ht
    omega
  exact ⟨⟨r,q,m,hq0,hr,hq,hm,hv,hn⟩⟩

end F519Half.Interp
end
end

section
namespace F519Half
open Polynomial

private theorem mul_lower {d p a:ℚ[X]} (hd:d≠0) (h:d*p=a) : p.natDegree ≤ a.natDegree := by
  by_cases hp : p = 0
  · rw [hp,natDegree_zero];omega
  rw [←h,natDegree_mul hd hp];omega

set_option maxHeartbeats 500000 in
theorem reduce_half {P Q M w : ℚ[X]} (hq:Q≠0)
    (hdp : P.natDegree≤6) (hdq : Q.natDegree≤4) (hdm:M.natDegree≤1)
    (h : P^2 - w*Q^2 = f*M^2) :
    ∃ p q m V:ℚ[X], q≠0 ∧ p.natDegree≤6 ∧ q.natDegree≤4 ∧ m.natDegree≤1 ∧
      p^2 - w*q^2 = f*m^2 ∧ q ∣ f - V^2 := by
  let d := GCDMonoid.gcd Q M
  have h1 : d ∣ Q := gcd_dvd_left _ _
  have h2 : d ∣ M := gcd_dvd_right _ _
  have h3 : d ∣ P := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2≠0)).mp
    rw [sub_eq_iff_eq_add.mp h]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h2 _) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h1 _) _)
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hq h1
  let p := P/d
  let q := Q/d
  let m := M/d
  have hg : IsCoprime q m := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hd
  have hp : d*p=P := EuclideanDomain.mul_div_cancel' hd h3
  have hm : d*m=M := EuclideanDomain.mul_div_cancel' hd h2
  have hq' : d*q=Q := EuclideanDomain.mul_div_cancel' hd h1
  have hn : p^2-w*q^2=f*m^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    calc
      _ = (d*p)^2-w*(d*q)^2 := by ring
      _ = f*(d*m)^2 := by rw [hp,hq',hm,h]
      _ = _ := by ring
  obtain ⟨a,b,hab⟩ := hg
  refine ⟨p,q,m,p*b,?_,?_,?_,?_,hn,?_⟩
  · intro e;exact hq (by rw [←hq',e,mul_zero])
  · exact (mul_lower hd hp).trans hdp
  · exact (mul_lower hd hq').trans hdq
  · exact (mul_lower hd hm).trans hdm
  · rw [← AdjoinRoot.mk_eq_zero]
    have hf := congrArg (AdjoinRoot.mk q) hn
    have hb := congrArg (AdjoinRoot.mk q) hab
    simp only [map_mul,map_add,map_sub,map_pow,map_one,AdjoinRoot.mk_self,
      zero_pow (by decide : 2≠0),mul_zero,sub_zero,zero_add] at hf hb ⊢
    rw [mul_pow,hf,mul_assoc,←mul_pow,mul_comm _ (AdjoinRoot.mk q b),hb,one_pow,mul_one,sub_self]

theorem halve {A B w : ℚ[X]} (hA : A.Monic)
    (hl : 1 ≤ A.natDegree) (hd : A.natDegree ≤ 4)
    (hw : A ∣ w) (hdw : w.natDegree = A.natDegree)
    (hb : A ∣ f-B^2) (hs : IsSquare (AdjoinRoot.mk f w)) :
    ∃ P Q M V:ℚ[X], Q≠0 ∧ P.natDegree≤6 ∧ Q.natDegree≤4 ∧ M.natDegree≤1 ∧
      P^2 - w*Q^2 = f*M^2 ∧ Q ∣ f - V^2 := by
  have hc : IsCoprime f A := f_irreducible.coprime_iff_not_dvd.mpr (by
    intro h
    have := natDegree_le_of_dvd h hA.ne_zero
    rw [f_deg] at this;omega)
  obtain ⟨⟨P,Q,M,hq,h1,h2,h3,_,he⟩⟩ :=
    Interp.halfFromSquare f_monic f_deg hA hl hw hdw hc hb hs
  exact reduce_half hq (by omega) (by omega) (by omega) he

end F519Half
end

section
namespace F519Half
open Polynomial Module

def Weighted (N k:ℕ) (p:ℤ[X]) : Prop := ∀ i:ℕ, (2:ℤ)^(min k (N*i)) ∣ p.coeff i

theorem Weighted.rem {N k:ℕ} {p:ℤ[X]} (h:Weighted N k p) (d:ℤ[X]) :
    Weighted N k (p %ₘ d) := by
  intro i
  change (2:ℤ)^(min k (N*i)) ∣ (modByMonicHom d p).coeff i
  rw [p.as_sum_range_C_mul_X_pow,map_sum,finsetSum_coeff]
  apply Finset.dvd_sum
  intro j _
  rw [C_mul',map_smul,←C_mul',coeff_C_mul]
  by_cases hij:i≤j
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow (2:ℤ)
      (min_le_min_left k (Nat.mul_le_mul_left N hij))).trans (h j)) _
  · have hd : (modByMonicHom d (X^j)).natDegree ≤ j :=
      natDegree_modByMonic_le_left.trans (by rw [natDegree_X_pow])
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega)),mul_zero]
    exact dvd_zero _

theorem Weighted.sq {N k:ℕ} {p:ℤ[X]} (h:Weighted N k p) (he:∀ i, 2 ∣ p.coeff i) :
    Weighted N (k+1) (p^2) := by
  intro i
  rw [pow_two p,coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨a,b⟩ hab
  have hi : a+b=i := Finset.mem_antidiagonal.mp hab
  have aux (j:ℕ) : (2:ℤ)^max 1 (min k (N*j)) ∣ p.coeff j := by
    rcases le_total 1 (min k (N*j)) with h1|h1
    · rw [max_eq_right h1];exact h j
    · rw [max_eq_left h1,pow_one];exact he j
  have hx : min (k+1) (N*i) ≤ max 1 (min k (N*a)) + max 1 (min k (N*b)) := by
    rw [←hi,Nat.mul_add]
    omega
  apply (pow_dvd_pow (2:ℤ) hx).trans
  rw [pow_add]
  exact mul_dvd_mul (aux a) (aux b)

theorem weighted_root {N:ℕ} {s:ℤ} {E G:ℤ[X]}
    (hs:Odd s) (hd:E.natDegree<9)
    (hg:∀ i, (2:ℤ)^(N*i) ∣ G.coeff i)
    (he:N>0 → ∀ i, (2:ℤ) ∣ E.coeff i)
    (h:G=C s*E + (E^2 %ₘ fZ)) :
    ∀ i, (2:ℤ)^(N*i) ∣ E.coeff i := by
  by_cases hN : N=0
  · simp [hN]
  have hsp : IsCoprime (2:ℤ) s := by
    obtain ⟨t,ht⟩ := hs
    exact ⟨-t,1,by rw [ht];ring⟩
  have hwt (k:ℕ) : Weighted N k E := by
    induction k with
    | zero => simp [Weighted]
    | succ k ih =>
      intro i
      apply (hsp.pow_left (m:=min (k+1) (N*i))).dvd_of_dvd_mul_left
      have hh := congrArg (fun p:ℤ[X] => p.coeff i) h
      simp only [coeff_add,coeff_C_mul] at hh
      rw [eq_sub_iff_add_eq.mpr hh.symm]
      exact dvd_sub ((pow_dvd_pow (2:ℤ) (min_le_right _ _)).trans (hg i))
        ((ih.sq (he (by omega))).rem fZ i)
  intro i
  simpa using hwt (N*i) i

theorem additive_root {E:ℤ[X]} (hd:E.natDegree<9) (h0:E.coeff 0=0)
    {c:ZMod 2} (h:fZ.map two ∣ (E.map two)^2+E.map two-C c) :
    ∀ i, (2:ℤ) ∣ E.coeff i := by
  let R := AdjoinRoot (fZ.map two)
  let _ : Fact (Irreducible (fZ.map two)) := ⟨irreducible_two⟩
  let _ : Module.Finite (ZMod 2) R :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (fZ_monic.map two).ne_zero).basis
  let _ : Finite R := Module.finite_of_finite (ZMod 2)
  let _ : Fintype R := Fintype.ofFinite _
  have hcard : Fintype.card R = 512 := by
    have hd' : finrank (ZMod 2) R = 9 :=
      (AdjoinRoot.powerBasis (fZ_monic.map two).ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim (fZ_monic.map two).ne_zero).trans
        ((fZ_monic.natDegree_map two).trans fZ_deg))
    rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,hd']
    decide
  let mk := AdjoinRoot.mk (fZ.map two)
  let e := mk (E.map two)
  have he : e^2+e=mk (C c) := by
    have he' := AdjoinRoot.mk_eq_zero.mpr h
    rw [map_sub,map_add,map_pow,sub_eq_zero] at he'
    exact he'
  have h2 : (2:R)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of (fZ.map two))
      (show (2:ZMod 2)=0 by decide)
  have he4 : e^4=e := by
    have hsq : (e^2+e)^2=e^2+e := by
      rw [he,←map_pow,←map_pow,show c^2=c from (by decide : ∀ t:ZMod 2, t^2=t) c]
    linear_combination hsq - e^3*h2
  have he2 : e^2=e := by
    have hh := FiniteField.pow_card (K:=R) e
    rw [hcard] at hh
    calc
      _ = e^(3*170+2) := by
        by_cases hne:e=0
        · simp [hne]
        have he3 : e^3=1 := mul_right_cancel₀ hne (by rw [←pow_succ,he4,one_mul])
        rw [pow_add,pow_mul,he3,one_pow,one_mul]
      _ = e := by rw [show (3*170+2:ℕ)=512 by decide];exact hh
  have hzero : mk (C c)=0 := by rw [←he,he2,←two_mul,h2,zero_mul]
  have he01 : e=0 ∨ e=1 := by
    have hprod : (e+1)*e=0 := by rw [add_mul,one_mul,←pow_two,he,hzero]
    rcases mul_eq_zero.mp hprod with h'|h'
    · right;linear_combination h'-h2
    · exact Or.inl h'
  have hdeg : (E.map two).natDegree < (fZ.map two).natDegree := by
    rw [fZ_monic.natDegree_map,fZ_deg];exact natDegree_map_le.trans_lt hd
  have e0 : E.map two=0 := by
    rcases he01 with h'|h'
    · exact eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.mp h') hdeg
    · have hdiv : fZ.map two ∣ E.map two-1 :=
        AdjoinRoot.mk_eq_mk.mp (h'.trans (map_one mk).symm)
      have hu := eq_zero_of_dvd_of_natDegree_lt hdiv
        ((natDegree_sub_le _ _).trans_lt (max_lt hdeg (by
          rw [natDegree_one,fZ_monic.natDegree_map,fZ_deg];decide)))
      have hcon := congrArg (fun p:(ZMod 2)[X] => p.coeff 0) (sub_eq_zero.mp hu)
      simp [h0] at hcon
  intro i
  have hcon := congrArg (fun p:(ZMod 2)[X] => p.coeff i) e0
  simp only [coeff_map,coeff_zero] at hcon
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcon

end F519Half
end
