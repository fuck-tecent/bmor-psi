import Conjectures.Goldbach.Anon16Fermat5p29.Part6Descent
import Conjectures.Goldbach.Anon16Fermat5p29.Part2Class
import Conjectures.Goldbach.Anon16Fermat5p29.Part7Class
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CUnits
import Conjectures.Goldbach.Anon16Fermat5p29.Part7DUnits

/- Degree 29 adaptation of bangbangcow’s verified Anon16Fermat5p11,
   following the arrangement of the exponent 23 draft. The two models
   share interpolation, but have different allowed local gap indices. -/

/- Adapted from Part001. -/
namespace F529C29
open Polynomial

theorem irreducible_twisted :
    Irreducible (X^29 - C (-(5^29/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 29)
  intro b hb
  have hval := congrArg (padicValRat 2) hb
  have htwo : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hfour : padicValRat 2 (4:ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, padicValRat.pow, htwo]
    norm_num
  have hfive : padicValRat 2 (5:ℚ) = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  rw [padicValRat.pow, padicValRat.neg,
    padicValRat.div (by norm_num : (5:ℚ)^29 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega

end F529C29

/- Adapted from Part003. -/
/-! Genus-fourteen interpolation, adapted from verified 5p7 Part059. -/
section
namespace F529Half.CInterp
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

end F529Half.CInterp
end

section
namespace F529Half.CInterp
open Polynomial
variable {K : Type*} [Field K]


structure HalfData (f u v w : K[X]) where
  r : K[X]
  q : K[X]
  m : K[X]
  hq : q ≠ 0
  hrdeg : r.natDegree < (28 + u.natDegree)/2 + 1
  hqdeg : q.natDegree < 15
  hmdeg : m.natDegree < (u.natDegree-1)/2 + 1
  hpoint : u ∣ r - v*m
  hnorm : r^2 - w*q^2 = f*m^2

theorem halfFromSquare {f u v w : K[X]}
    (hf : f.Monic) (hd : f.natDegree = 29) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree)
    (hw : u ∣ w) (hwdeg : w.natDegree = u.natDegree)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f w)) :
    Nonempty (HalfData f u v w) := by
  obtain ⟨z,hz⟩ := hsq
  obtain ⟨s,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r,q,m,hr,hq,hm,hs,hv,hne⟩ :=
    interpolate hf hu s v ((28+u.natDegree)/2 + 1) 15 ((u.natDegree-1)/2 + 1)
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

end F529Half.CInterp
end

/- Adapted from Part024. -/
namespace Fermat529.C29
open Polynomial
noncomputable section
variable {R D S : Type*} [CommRing R] [CommRing D] [CommRing S]
variable {b : D} {n i : ℕ} {E : R[X]}

def weighted (ι : R →+* D) (b : D) (n : ℕ) (E : R[X]) : D :=
  ∑ j ∈ Finset.range (n+1), ι (E.coeff j)*(-5)^j*b^(2*(n-j))

theorem weighted_eval {K : Type*} [CommRing K] (ι : R →+* D) (l : D →+* K) (t : K)
    (ht : (l b)^2*t= -5) (hd : E.natDegree ≤ n) :
    l (weighted ι b n E) = (l b)^(2*n)*E.eval₂ (l.comp ι) t := by
  rw [weighted,map_sum,eval₂_eq_sum_range' _ (show E.natDegree < n+1 by omega),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,RingHom.comp_apply,← ht,mul_pow,
    ← pow_mul,show 2*n=2*j+2*(n-j) by omega,pow_add]
  ring

structure Dyadic (ι : R →+* D) (φ : R →+* S) (b : D) : Prop where
  prime : Prime b
  two : b^29=2
  zero : ∀ x, φ x = 0 → 2 ∣ ι x
  unit : ∀ x, φ x ≠ 0 → ¬ b ∣ ι x

variable {ι : R →+* D} {φ : R →+* S}

theorem Dyadic.odd (h : Dyadic ι φ b) : ¬ b ∣ (-5:D) := by
  intro ht
  have h2 : b ∣ (2:D) := h.two ▸ dvd_pow_self b (by decide : 29 ≠ 0)
  have h1 : b ∣ (1:D) := by
    rw [show (1:D) = -5+2*3 by ring]
    exact dvd_add ht (dvd_mul_of_dvd_left h2 _)
  exact h.prime.not_isUnit (isUnit_of_dvd_one h1)

theorem Dyadic.high (h : Dyadic ι φ b)
    (hz : ∀ j, n ≤ j+14 → (E.map φ).coeff j = 0) :
    b^29 ∣ weighted ι b n E := by
  apply Finset.dvd_sum
  intro j _
  by_cases hj : n ≤ j+14
  · have hd := hz j hj
    rw [coeff_map] at hd
    rw [h.two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h.zero _ hd) _) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _

theorem Dyadic.low [IsDomain D] (h : Dyadic ι φ b) (hi : i ≤ 14)
    (hh : E.map φ ≠ 0) (hd : (E.map φ).natDegree+i=n) :
    ∃ d : D, weighted ι b n E = b^(2*i)*d ∧ ¬ b ∣ d := by
  let m := (E.map φ).natDegree
  let q (j : ℕ) := ι (E.coeff j)*(-5)^j*b^(2*(n-j))
  have hm : m+i=n := hd
  have hs : b^(2*i+1) ∣ ∑ j ∈ (Finset.range (n+1)).erase m, q j := by
    apply Finset.dvd_sum
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    unfold q
    rcases lt_or_gt_of_ne hj' with hlt|hgt
    · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _
    · have hz : φ (E.coeff j) = 0 := by
        rw [← coeff_map]
        exact coeff_eq_zero_of_natDegree_lt hgt
      have h2 := h.zero _ hz
      rw [← h.two] at h2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((pow_dvd_pow b (show 2*i+1 ≤ 29 by omega)).trans h2) _) _
  obtain ⟨u,hu⟩ := hs
  refine ⟨ι (E.coeff m)*(-5)^m+b*u,?_,?_⟩
  · change ∑ j ∈ Finset.range (n+1), q j = _
    rw [←Finset.add_sum_erase _ q (show m ∈ Finset.range (n+1) by
      exact Finset.mem_range.mpr (by omega)),hu]
    unfold q
    rw [show n-m=i by omega,pow_succ]
    ring
  · intro ht
    have ha : b ∣ ι (E.coeff m)*(-5)^m := by
      simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b u)
    rcases h.prime.dvd_or_dvd ha with h1|h2
    · apply h.unit _ _ h1
      rw [← coeff_map,show m = (E.map φ).natDegree from rfl,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hh
    · exact h.odd (h.prime.dvd_of_dvd_pow h2)

theorem Dyadic.profile [IsDomain D] (h : Dyadic ι φ b) (hE : E.natDegree ≤ n)
    {z x : D} (hz : z=x^2+2*weighted ι b n E) {r : ℕ}
    (hr : r<29) (hg : Gap b r z) :
    E.map φ ≠ 0 ∧ (E.map φ).natDegree+(r-14)=n ∧ 14 ≤ r := by
  by_cases ha : ∀ j, n ≤ j+14 → (E.map φ).coeff j=0
  · have hs : b^(2*r+2) ∣ x^2-z := by
      rw [hz,sub_add_cancel_left,←h.two]
      apply dvd_neg.mpr
      apply (pow_dvd_pow b (show 2*r+2 ≤ 29+29 by omega)).trans
      rw [pow_add]
      exact mul_dvd_mul_left _ (h.high ha)
    exact ((hg.shift hs).no_square h.prime h.two hr x rfl).elim
  push Not at ha
  obtain ⟨j,hj,hne⟩ := ha
  have hm : (E.map φ).natDegree ≤ n := natDegree_map_le.trans hE
  have hm' : j ≤ (E.map φ).natDegree := le_natDegree_of_ne_zero hne
  have hne' : E.map φ ≠ 0 := fun hh => hne (by rw [hh,coeff_zero])
  obtain ⟨d,hd,hnd⟩ := h.low (n:=n) (i:=n-(E.map φ).natDegree) (by omega) hne' (by omega)
  have hgap : Gap b (14+(n-(E.map φ).natDegree)) z := by
    refine ⟨x,d,?_,hnd⟩
    rw [hz,hd,←h.two,←mul_assoc,←pow_add]
    congr 3
    omega
  have := hg.unique hgap h.prime h.two hr (by omega)
  exact ⟨hne',by omega,by omega⟩

end
end Fermat529.C29

namespace Fermat529.C29
open Polynomial
noncomputable section
variable {R D S K : Type*} [CommRing R] [CommRing D] [CommRing S] [Field K]
variable {b : D} {n : ℕ} {t : K} {l : D →+* K}
variable {ι : R →+* D} {φ : R →+* S} {A B E q : R[X]}

theorem weighted_half (ι : R →+* D) (ht : (l b)^2*t= -5)
    {e : ℕ} (hd : A=0 ∨ 2*A.natDegree+e ≤ n) :
    ∃ u : D, l b ^ n*A.eval₂ (l.comp ι) t = (l b)^e*l u := by
  rcases hd with rfl|hd
  · exact ⟨0,by simp⟩
  refine ⟨∑ j ∈ Finset.range (A.natDegree+1),
    ι (A.coeff j)*(-5)^j*b^(n-(2*j+e)),?_⟩
  rw [map_sum,eval₂_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,RingHom.comp_apply,←ht,mul_pow,
    ←pow_mul]
  calc
    _ = l b ^ (2*j+e+(n-(2*j+e))) * (l (ι (A.coeff j))*t^j) := by
      rw [show 2*j+e+(n-(2*j+e))=n by omega]
    _ = _ := by rw [pow_add,pow_add];ring

theorem weighted_norm (ι : R →+* D) (hl : Function.Injective l) (ht : (l b)^2*t= -5)
    (he : b^29=2) (hq : q.natDegree ≤ n) (hE : E.natDegree ≤ n)
    (hA : A=0 ∨ 2*A.natDegree+0 ≤ n) (hB : B=0 ∨ 2*B.natDegree+29 ≤ n)
    (hn : q=A^2-5^14*A*B-(X^29+5^28)*B^2+2*E) :
    ∃ x : D, weighted ι b n q = x^2+2*weighted ι b n E := by
  obtain ⟨u,hu⟩ := weighted_half ι ht hA
  obtain ⟨v,hv⟩ := weighted_half ι ht hB
  have h2 : l b ^ 29 = 2 := by rw [←map_pow,he,map_ofNat]
  have hθ : 4*(t^29+5^28)+5^28=0 := by
    have hp := congrArg (fun x : K => x^29) ht
    simp only [mul_pow,←pow_mul,show 2*29=29*2 by decide,pow_mul (l b) 29 2,h2] at hp
    linear_combination hp
  rw [pow_zero,one_mul] at hu
  rw [h2] at hv
  refine ⟨u-5^14*v,hl ?_⟩
  rw [map_add,map_pow,map_sub,map_mul,map_pow,map_ofNat,map_mul,map_ofNat,
    weighted_eval _ _ _ ht hq,weighted_eval _ _ _ ht hE,hn]
  let f := eval₂RingHom (l.comp ι) t
  change l b ^ (2*n)*f _ = _ + 2*(l b ^ (2*n)* f E)
  change l b ^ n * f A = l u at hu
  change l b ^ n * f B = 2*l v at hv
  rw [map_add,map_sub,map_sub,map_pow,map_mul,map_mul,map_pow,map_ofNat,map_mul,
    map_add,map_pow,map_pow,map_ofNat,map_pow,map_mul,map_ofNat,
    show f X=t from eval₂_X _ _,mul_comm 2 n,pow_mul]
  calc
    _ = (l b^n*f A)^2-5^14*(l b^n*f A)*(l b^n*f B)-
        (t^29+5^28)*(l b^n*f B)^2+2*((l b^n)^2*f E) := by ring
    _ = _ := by rw [hu,hv];linear_combination -(l v)^2*hθ

end
end Fermat529.C29

/- Adapted from Part040. -/
namespace Fermat529.C29
open Polynomial
noncomputable section
variable {R D S K : Type*} [CommRing R] [CommRing D] [CommRing S]
  [Field K] [Algebra D K] [IsIntegrallyClosedIn D K]
variable {b : D} {n : ℕ} {t : K}
variable {ι : R →+* D} {φ : R →+* S} {A B E q : R[X]}

theorem class_to_local {z c : D}
    (hl : Function.Injective (algebraMap D K))
    (hu : ¬b ∣ z) (hc : IsUnit c)
    (hx : ∃ x : K, algebraMap D K z = algebraMap D K c*x^2) :
    ∃ x : D, z=c*x^2 ∧ ¬b ∣ x := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hc
  have hi : IsIntegral D (x^2) := by
    apply IsIntegrallyClosedIn.isIntegral_iff.mpr
    refine ⟨z*d,?_⟩
    rw [map_mul,hx,mul_right_comm,← map_mul,hd,map_one,one_mul]
  obtain ⟨a,ha⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0<2) hi
  have he : z=c*a^2 := hl (by rw [map_mul,map_pow,ha,hx])
  refine ⟨a,he,fun h => hu ?_⟩
  rw [he,sq]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _


end
end Fermat529.C29

/- Adapted from Part108. -/
noncomputable section
namespace Fermat529.C29
open F529Half NumberField
open LocalTwo (B M up down downKer)
open scoped NumberField nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

private theorem odd_int_unit {D : Type*} [CommRing D] {b : D}
    (hb : b^29=2) (hp : Prime b) (m : M) : ¬ b ∣ Int.castRingHom D m.val := by
  have hu : (m.val : ZMod 2) ≠ 0 := m.prop
  have he : (m.val : ZMod 2) = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hu
  have hd : (2:ℤ) ∣ m.val-1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub,he,Int.cast_one,sub_self])
  have hz := map_dvd (Int.castRingHom D) hd
  rw [map_sub,map_one,map_ofNat] at hz
  have h2 : b ∣ (2:D) := hb ▸ dvd_pow_self b (by decide : 29 ≠ 0)
  intro h
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  simpa only [sub_sub_cancel] using dvd_sub h (h2.trans hz)

variable {b : 𝓞 K} [(Ideal.span {b}).IsPrime]
abbrev RingAt (b : 𝓞 K) [(Ideal.span {b}).IsPrime] := Localization.AtPrime (Ideal.span {b})


theorem dyadic_at_prime (hb : b^29=2) (hp : Prime b) :
    ∃ (_alg : Algebra (RingAt b) K) (ι : B →+* (RingAt b)),
      IsScalarTower (𝓞 K) (RingAt b) K ∧ IsIntegrallyClosedIn (RingAt b) K ∧
      Dyadic ι down ((algebraMap (𝓞 K) (RingAt b)) b) ∧ Function.Injective (algebraMap (RingAt b) K) ∧
      (algebraMap (RingAt b) K).comp ι = (algebraMap ℚ K).comp up ∧
      (∀ d : (RingAt b), ¬(algebraMap (𝓞 K) (RingAt b)) b ∣ d → IsUnit d) ∧
      (∀ x : 𝓞 K, ¬ b ∣ x → ¬(algebraMap (𝓞 K) (RingAt b)) b ∣ (algebraMap (𝓞 K) (RingAt b)) x) := by
  let P : Ideal (𝓞 K) := Ideal.span {b}
  let S := P.primeCompl
  have hS : S ≤ (𝓞 K)⁰ := P.primeCompl_le_nonZeroDivisors
  have hunit (s : S) : IsUnit (algebraMap (𝓞 K) K s.val) :=
    isUnit_iff_ne_zero.mpr (map_ne_zero_iff _ (IsFractionRing.injective _ _)
      |>.mpr (nonZeroDivisors.ne_zero (hS s.property)))
  let j : (RingAt b) →+* K := IsLocalization.lift hunit
  let alg : Algebra (RingAt b) K := j.toAlgebra
  have ht : IsScalarTower (𝓞 K) (RingAt b) K :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq (S:=(RingAt b)) hunit x).symm)
  let _ := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S (RingAt b) K
  let _ := isIntegrallyClosed_of_isLocalization (RingAt b) S hS
  have hcl : IsIntegrallyClosedIn (RingAt b) K := inferInstance
  have hmax : Ideal.span {(algebraMap (𝓞 K) (RingAt b)) b} = IsLocalRing.maximalIdeal (RingAt b) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {b}) (RingAt b),
        Ideal.map_span,Set.image_singleton]
  have hprime : Prime ((algebraMap (𝓞 K) (RingAt b)) b) := by
    have hne := (map_ne_zero_iff _ (IsLocalization.injective (RingAt b) hS)).mpr hp.ne_zero
    rw [←Ideal.span_singleton_prime hne,hmax]
    infer_instance
  have hb' : ((algebraMap (𝓞 K) (RingAt b)) b)^29=2 := by rw [←map_pow,hb,map_ofNat]
  have hu (d : (RingAt b)) (hd : ¬(algebraMap (𝓞 K) (RingAt b)) b ∣ d) : IsUnit d := by
    rw [← IsLocalRing.notMem_maximalIdeal,←hmax,Ideal.mem_span_singleton]; exact hd
  let ι : B →+* (RingAt b) := IsLocalization.lift (fun m : M => hu _ (odd_int_unit hb' hprime m))
  have hι : Dyadic ι down ((algebraMap (𝓞 K) (RingAt b)) b) := by
    refine ⟨hprime,hb',?_,?_⟩
    · intro x hx
      simpa only [map_ofNat] using map_dvd ι (downKer.mp hx)
    · intro x hx hd
      have h1 : down x=1 := (show ∀ z : ZMod 2, z ≠ 0 → z=1 by decide) _ hx
      have h := map_dvd ι (downKer.mp (show down (x-1)=0 by rw [map_sub,map_one,h1,sub_self]))
      rw [map_ofNat,map_sub,map_one] at h
      have h2 : (algebraMap (𝓞 K) (RingAt b)) b ∣ (2:(RingAt b)) := hb' ▸ dvd_pow_self _ (by decide : 29 ≠ 0)
      apply hprime.not_isUnit
      apply isUnit_of_dvd_one
      simpa only [sub_sub_cancel] using dvd_sub hd (h2.trans h)
  refine ⟨alg,ι,ht,hcl,hι,IsFractionRing.injective _ _,?_,hu,?_⟩
  · exact IsLocalization.ringHom_ext M (RingHom.ext_int _ _)
  · intro x hx hd
    have h : IsUnit ((algebraMap (𝓞 K) (RingAt b)) x) := (IsLocalization.AtPrime.isUnit_to_map_iff (RingAt b) P x).mpr
      (show x ∉ Ideal.span {b} by rwa [Ideal.mem_span_singleton])
    exact hprime.not_isUnit (isUnit_of_dvd_one (hd.trans h.dvd))

end Fermat529.C29
end

/- Adapted from Part109. -/
/-! Extracting an ideal half, adapted from verified 5p7 Part060. -/
section
namespace F529Half.Ideals
open F511Half.Ideals
variable {R : Type*} [CommRing R]

theorem squareOfCoprime {H K Q : Ideal R} (hc : H ⊔ K = ⊤) (hp : H*K = Q^2) :
    (H ⊔ Q)^2 = H := by
  apply le_antisymm
  · rw [sq, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right)
      (sup_le Ideal.mul_le_left (by rw [← sq,← hp]; exact Ideal.mul_le_left))
  · calc
      H = H*(H ⊔ K) := by rw [hc,Ideal.mul_top]
      _ = H*H ⊔ Q^2 := by rw [Ideal.mul_sup,hp]
      _ ≤ (H ⊔ Q)^2 := by
        rw [sq,sq,Ideal.mul_sup,Ideal.sup_mul,Ideal.sup_mul]
        exact sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_right)

theorem quadSpan {u l t g a : R} (hc : IsCoprime u (l+t)) :
    Ideal.span {u*a,t*a,l*a,g*a} = Ideal.span {a} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> exact dvd_mul_left _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    let P := Ideal.span {u*a,t*a,l*a,g*a}
    change a ∈ P
    obtain ⟨c,d,he⟩ := hc
    have h1 : u*a ∈ P := Ideal.subset_span (by simp)
    have h2 : l*a ∈ P := Ideal.subset_span (by simp)
    have h3 : t*a ∈ P := Ideal.subset_span (by simp)
    rw [show a=c*(u*a)+d*(l*a+t*a) by linear_combination -a*he]
    exact P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ (P.add_mem h2 h3))

def aux (u g m w l t : R) : Ideal R := Ideal.span {m*l-u*w,m*g-w*t}

theorem auxLeft {u g l t : R} (h : l*t = u*g) (hc : IsCoprime u (l+t)) (m w : R) :
    Ideal.span {u,l} * aux u g m w l t = Ideal.span {m*l-u*w} := by
  unfold aux
  rw [Ideal.span_pair_mul_span_pair,
    show u*(m*g-w*t)=t*(m*l-u*w) by linear_combination -m*h,
    show l*(m*g-w*t)=g*(m*l-u*w) by linear_combination -w*h]
  exact quadSpan hc

theorem auxNorm {u g l t m w q : R} (h : l*t=u*g) (hc : IsCoprime u (l+t))
    (hn : g*m^2-(l+t)*m*w+u*w^2 = q^2) :
    aux u g m w l t * aux u g m w t l = Ideal.span {q}^2 := by
  unfold aux
  rw [Ideal.span_pair_mul_span_pair,Ideal.span_singleton_pow,← hn]
  let n := g*m^2-(l+t)*m*w+u*w^2
  rw [show (m*l-u*w)*(m*t-u*w)=u*n by unfold n;linear_combination m^2*h,
    show (m*l-u*w)*(m*g-w*l)=l*n by unfold n;linear_combination m*w*h,
    show (m*g-w*t)*(m*t-u*w)=t*n by unfold n;linear_combination m*w*h,
    show (m*g-w*t)*(m*g-w*l)=g*n by unfold n;linear_combination w^2*h]
  exact quadSpan (l:=t) (t:=l) (by rw [add_comm t];exact hc)

end F529Half.Ideals
end

section
namespace F529Half.Ideals
open F511Half.Ideals
open Polynomial

theorem vanishesTwice {f u r m q : ℚ[X]} {P : Ideal ℚ[X]}
    (hsep : IsCoprime f (derivative f)) (hn : r^2-u*q^2=f*m^2)
    (hr : r ∈ P) (hq : q ∈ P) (hm : f*m ∈ P) : m^2 ∈ P := by
  have hd := congrArg derivative hn
  simp only [map_sub, derivative_mul, derivative_pow,Nat.cast_ofNat,map_ofNat] at hd
  have h2 : derivative f * m^2 ∈ P := by
    rw [show derivative f*m^2 = (2*derivative r)*r -
        (derivative u*q+2*u*derivative q)*q - (2*derivative m)*(f*m)
      by linear_combination -hd]
    exact P.sub_mem (P.sub_mem (P.mul_mem_left _ hr) (P.mul_mem_left _ hq)) (P.mul_mem_left _ hm)
  obtain ⟨a,b,he⟩ := hsep
  rw [show m^2=(a*m)*(f*m)+b*(derivative f*m^2) by linear_combination -(m^2)*he]
  exact P.add_mem (P.mul_mem_left _ hm) (P.mul_mem_left _ h2)

theorem traceTop {f u v g m w q : ℚ[X]} (P : Ideal ℚ[X])
    (hf : f=v^2-u*g) (hsep : IsCoprime f (derivative f))
    (hp : IsCoprime m w) (hn : g*m^2+2*v*m*w+u*w^2=q^2)
    (hr : m*v+u*w ∈ P) (hk : m*g+v*w ∈ P) (hq : q^2 ∈ P) : P = ⊤ := by
  have hq' : q ∈ P.radical := ⟨2,hq⟩
  have hm : m ∈ P.radical := by
    apply Ideal.mem_radical_of_pow_mem (m:=2)
    apply vanishesTwice (u:=u) hsep _ (Ideal.le_radical hr) hq'
    · rw [show f*m = v*(m*v+u*w)-u*(m*g+v*w) by rw [hf];ring]
      exact Ideal.le_radical (P.sub_mem (P.mul_mem_left _ hr) (P.mul_mem_left _ hk))
    · rw [hf]; linear_combination u*hn
  have hw : w ∈ P.radical := by
    apply Ideal.mem_radical_of_pow_mem (m:=2)
    apply vanishesTwice (u:=g) hsep _ (Ideal.le_radical hk) hq'
    · rw [show f*w = v*(m*g+v*w)-g*(m*v+u*w) by rw [hf];ring]
      exact Ideal.le_radical (P.sub_mem (P.mul_mem_left _ hk) (P.mul_mem_left _ hr))
    · rw [hf]; linear_combination g*hn
  obtain ⟨a,b,h⟩ := hp
  rw [← Ideal.radical_eq_top,Ideal.eq_top_iff_one]
  exact h ▸ P.radical.add_mem (P.radical.mul_mem_left a hm) (P.radical.mul_mem_left b hw)

theorem traceAux {R : Type*} [CommRing R] (φ : ℚ[X] →+* R)
    {f u v g m w q : ℚ[X]} {l t : R} (hf : f=v^2-u*g)
    (hsep : IsCoprime f (derivative f)) (hp : IsCoprime m w)
    (hn : g*m^2+2*v*m*w+u*w^2=q^2)
    (hlt : l+t=φ (-2*v))
    (ha : aux (φ u) (φ g) (φ m) (φ w) l t * aux (φ u) (φ g) (φ m) (φ w) t l =
        Ideal.span {φ q}^2) :
    aux (φ u) (φ g) (φ m) (φ w) l t ⊔ aux (φ u) (φ g) (φ m) (φ w) t l = ⊤ := by
  let H := aux (φ u) (φ g) (φ m) (φ w) l t
  let K := aux (φ u) (φ g) (φ m) (φ w) t l
  let P := (H ⊔ K).comap φ
  have h2 : IsUnit (2:ℚ[X]) := by
    convert (isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
    rw [map_ofNat]
  obtain ⟨b,hb⟩ := h2.exists_left_inv
  have hr : m*v+u*w ∈ P := by
    have h1 : φ m*l-φ u*φ w ∈ H := Ideal.subset_span (by simp)
    have h3 : φ m*t-φ u*φ w ∈ K := Ideal.subset_span (by simp)
    have h4 : -(2*(m*v+u*w)) ∈ P := by
      change φ _ ∈ H ⊔ K
      rw [show φ (-(2*(m*v+u*w))) = (φ m*l-φ u*φ w)+(φ m*t-φ u*φ w) by
        simp only [map_mul,map_add,map_neg,map_ofNat] at hlt ⊢
        linear_combination -(φ m)*hlt]
      exact Submodule.mem_sup.mpr ⟨_,h1,_,h3,rfl⟩
    have h5 := P.mul_mem_left b (P.neg_mem h4)
    rwa [neg_neg,← mul_assoc,hb,one_mul] at h5
  have hk : m*g+v*w ∈ P := by
    have h1 : φ m*φ g-φ w*t ∈ H := Ideal.subset_span (by simp)
    have h3 : φ m*φ g-φ w*l ∈ K := Ideal.subset_span (by simp)
    have h4 : 2*(m*g+v*w) ∈ P := by
      change φ _ ∈ H ⊔ K
      rw [show φ (2*(m*g+v*w)) = (φ m*φ g-φ w*t)+(φ m*φ g-φ w*l) by
        simp only [map_mul,map_add,map_neg,map_ofNat] at hlt ⊢
        linear_combination (φ w)*hlt]
      exact Submodule.mem_sup.mpr ⟨_,h1,_,h3,rfl⟩
    have h5 := P.mul_mem_left b h4
    rwa [← mul_assoc,hb,one_mul] at h5
  have hq : q^2 ∈ P := by
    change φ (q^2) ∈ H ⊔ K
    rw [map_pow,← Ideal.span_singleton_le_iff_mem,← Ideal.span_singleton_pow, ← ha]
    exact Ideal.mul_le_left.trans le_sup_left
  have htop := traceTop P hf hsep hp hn hr hk hq
  have h1 := (Ideal.eq_top_iff_one P).mp htop
  change φ 1 ∈ H ⊔ K at h1
  rw [map_one] at h1
  exact (Ideal.eq_top_iff_one _).mpr h1
end F529Half.Ideals
end

section
namespace F529Half.Ideals
open F511Half.Ideals
open Polynomial

theorem primitiveHalf {u v g m w q : ℚ[X]} (hq : q ≠ 0)
    (hn : g*m^2 + 2*v*m*w + u*w^2 = q^2) :
    ∃ a b c : ℚ[X], c ≠ 0 ∧ IsCoprime a b ∧ g*a^2+2*v*a*b+u*b^2=c^2 := by
  let d := GCDMonoid.gcd m w
  have hm : d ∣ m := gcd_dvd_left _ _
  have hw : d ∣ w := gcd_dvd_right _ _
  have hd : d ∣ q := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← hn]
    obtain ⟨a,ha⟩ := hm
    obtain ⟨b,hb⟩ := hw
    rw [ha,hb]
    exact ⟨g*a^2 + 2*v*a*b + u*b^2,by ring⟩
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hq hd
  obtain ⟨c,hc⟩ := hd
  have hc0 : c ≠ 0 := by intro e; exact hq (by rw [hc,e,mul_zero])
  refine ⟨m/d,w/d,c,hc0,isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hd0,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hd0)
  calc
    _ = g*(d*(m/d))^2 + 2*v*(d*(m/d))*(d*(w/d)) + u*(d*(w/d))^2 := by ring
    _ = _ := by rw [EuclideanDomain.mul_div_cancel' hd0 hm, EuclideanDomain.mul_div_cancel' hd0 hw,
        hn,hc,mul_pow]

theorem primitiveForm {f u v : ℚ[X]} (hu : u ≠ 0) (hd : u ∣ f-v^2)
    {r m q : ℚ[X]} (hq : q ≠ 0) (hr : u ∣ r-v*m) (hn : r^2-u*q^2=f*m^2) :
    ∃ g m w q : ℚ[X], f=v^2-u*g ∧ q ≠ 0 ∧ IsCoprime m w ∧ g*m^2+2*v*m*w+u*w^2=q^2 := by
  obtain ⟨g,hg⟩ := (dvd_sub_comm.mp hd)
  have hf : f=v^2-u*g := by linear_combination -hg
  obtain ⟨w,hw⟩ := hr
  have he : r = v*m+u*w := by linear_combination hw
  rw [he,hf] at hn
  have hh : g*m^2+2*v*m*w+u*w^2=q^2 := by
    apply mul_left_cancel₀ hu
    linear_combination hn
  obtain ⟨a,b,c,hc,hcop,heq⟩ := primitiveHalf hq hh
  exact ⟨g,a,b,c,hf,hc,hcop,heq⟩

theorem halvePrimitive {f u v g m w q : ℚ[X]}
    (hu : u ≠ 0) (hcop : IsCoprime f u) (hsep : IsCoprime f (derivative f))
    (hf : f=v^2-u*g) (hq : q ≠ 0) (hp : IsCoprime m w) (hn : g*m^2+2*v*m*w+u*w^2=q^2) :
    ∃ (J : Ideal (Curve f)) (s : Curve f), s ≠ 0 ∧ pairIdeal f u v * J^2 = Ideal.span {s} := by
  let φ := embed f
  let l := sectionY f v
  let t := star l
  have hsum : l+t = φ (-2*v) := by
    change (⟨-v,1⟩ : Curve f) + star (⟨-v,1⟩ : Curve f) = (⟨-2*v,0⟩ : Curve f)
    rw [QuadraticAlgebra.star_mk]
    ext <;> simp;ring
  have hprod : l*t = φ u * φ g := by
    change l*star l = _
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,← map_mul]
    apply congrArg φ
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v) + 0*(-v)*1 - f*1*1 = u*g
    rw [hf];ring
  have hc : IsCoprime (φ u) (l+t) := by
    rw [hsum]
    apply IsCoprime.map
    have h2 : IsUnit (-2:ℚ[X]) := by
      convert (isUnit_iff_ne_zero.mpr (show (-2:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
      rw [map_neg,map_ofNat]
    apply IsCoprime.symm
    apply (isCoprime_mul_unit_left_left h2 _ _).mpr
    obtain ⟨a,b,he⟩ := hcop
    rw [hf] at he
    exact ⟨a*v,b-a*g,by linear_combination he⟩
  have hn' : φ g * φ m^2-(l+t)*φ m*φ w+φ u*φ w^2=φ q^2 := by
    rw [hsum]
    have hh := congrArg φ hn
    simp only [map_add,map_neg,map_mul,map_pow,map_ofNat] at hh ⊢
    linear_combination hh
  have he := auxNorm hprod hc hn'
  have ht := traceAux φ hf hsep hp hn hsum he
  have hs := squareOfCoprime ht he
  refine ⟨_,_,?_,hs ▸ auxLeft hprod hc (φ m) (φ w)⟩
  intro hz
  have hN : (φ m*l-φ u*φ w)*(φ m*t-φ u*φ w)=φ (u*q^2) := by
    rw [map_mul,map_pow,← hn']
    linear_combination (φ m)^2*hprod
  rw [hz,zero_mul] at hN
  have ho := congrArg QuadraticAlgebra.re hN
  exact mul_ne_zero hu (pow_ne_zero _ hq) (show 0=u*q^2 from ho).symm


theorem halveSmall {f u v : ℚ[X]} (hf : f.Monic) (hd : f.natDegree = 29)
    (hsep : IsCoprime f (derivative f)) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f ((-1)^u.natDegree*u))) :
    ∃ (J : Ideal (Curve f)) (s : Curve f), s ≠ 0 ∧ pairIdeal f u v * J^2 = Ideal.span {s} := by
  rcases Nat.even_or_odd u.natDegree with he|ho
  · rw [he.neg_one_pow,one_mul] at hsq
    obtain ⟨D⟩ := CInterp.halfFromSquare hf hd hu lo (dvd_refl u) rfl hcop hp hsq
    obtain ⟨g,m,w,q,hform,hq,hprim,hn⟩ := primitiveForm hu.ne_zero hp D.hq D.hpoint D.hnorm
    exact halvePrimitive hu.ne_zero hcop hsep hform hq hprim hn
  · rw [ho.neg_one_pow,neg_one_mul] at hsq
    obtain ⟨D⟩ := CInterp.halfFromSquare hf hd hu lo (dvd_neg.mpr (dvd_refl u))
      (natDegree_neg _) hcop hp hsq
    have hu' := neg_ne_zero.mpr hu.ne_zero
    obtain ⟨g,m,w,q,hform,hq,hprim,hn⟩ := primitiveForm hu' (neg_dvd.mpr hp)
      D.hq (neg_dvd.mpr D.hpoint) D.hnorm
    have hc : IsCoprime f (-u) := by
      obtain ⟨a,b,h⟩ := hcop
      exact ⟨a,-b, by rw [neg_mul_neg,h]⟩
    have hh := halvePrimitive hu' hc hsep hform hq hprim hn
    unfold pairIdeal at hh ⊢
    rw [map_neg,Ideal.span_insert_neg] at hh
    exact hh

end F529Half.Ideals
end

/- Adapted from Part115. -/
section
namespace F529Half.COverlap
open Polynomial GoodTwo CLocalTwo F529Profile F529BoundedPole
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

theorem leading_sign (G : Integral) :
    ∃ a : B, G.norm.leadingCoeff=(-1)^G.norm.natDegree*a^2 := by
  have hN : G.norm=normPoly (X^29+5^28) 6103515625 G.re G.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hf : (X^29+5^28 : B[X]).natDegree=29 := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  have hm : (X^29+5^28 : B[X]).Monic := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  have hh : (6103515625:B[X]).natDegree ≤ 14 := by
    rw [←map_ofNat (C : B →+* B[X]) 6103515625,natDegree_C];decide
  rw [hN]
  by_cases him : G.im=0
  · refine ⟨G.re.leadingCoeff,?_⟩
    simp [normPoly,him,leadingCoeff_pow,natDegree_pow,pow_mul]
  by_cases hv : G.re=0 ∨ 2*G.re.natDegree < 2*G.im.natDegree+29
  · obtain ⟨hd,hl⟩ := norm_odd hf hm hh him hv
    refine ⟨G.im.leadingCoeff,?_⟩
    rw [hl,hd,pow_add,pow_mul];ring
  push Not at hv
  obtain ⟨hd,hl⟩ := norm_even hf hh hv.1 (b:=G.im) (Or.inr (by omega))
  exact ⟨G.re.leadingCoeff,by rw [hl,hd,pow_mul];ring⟩

structure Ready (L : Ideal Rational) (p : B[X]) (G : Integral) (E : B[X]) : Prop where
  near : Near ((L.comap inc)^exponent) 1 G
  degree : G.norm.natDegree = (p^exponent).natDegree
  unit : IsUnit G.norm.leadingCoeff
  error : C G.norm.leadingCoeff*p^exponent = G.norm+2*E
  height : E.natDegree ≤ (p^exponent).natDegree
  vanish : E.coeff (p^exponent).natDegree=0

theorem Pinned.prepare {L : Ideal Rational} {p : B[X]} (hi : Pinned L p) (hp : p.Monic) :
    ∃ G E, Ready L p G E := by
  obtain ⟨g,hg,hg'⟩ := residuePrincipal L (hi.good hp)
  obtain ⟨G,hG,hD,t,ht,e,he⟩ := first _ _ hg hg'
  have hnear : Near ((L.comap inc)^exponent) 1 G := ⟨t,ht,e,he⟩
  have hr := hnear.fixed (by decide : 0 < 1) (by rw [Ideal.map_pow,hg']) hG hD
  have hmod : downP G.norm=downP (p^exponent) := by
    rw [←redNorm,hr,pin_fiber hi hp hg',map_pow];rfl
  have hdeg : (downP G.norm).natDegree=(p^exponent).natDegree := by
    rw [hmod];exact (hp.pow exponent).natDegree_map down
  have hn : G.norm.natDegree=(p^exponent).natDegree := by
    rw [←hr,redNorm] at hD
    rw [hdeg] at hD
    exact hD.antisymm (by rw [←hdeg];exact natDegree_map_le)
  have hl : down G.norm.leadingCoeff=1 := by
    rw [←coeff_natDegree,hn,←coeff_map]
    change (downP G.norm).coeff _=_
    rw [hmod,←hdeg,hmod,coeff_natDegree]
    exact ((hp.pow exponent).map down).leadingCoeff
  have hu := unitLC (by rw [hl];exact one_ne_zero)
  have hz : downP (C G.norm.leadingCoeff*p^exponent - G.norm)=0 := by
    rw [map_sub,map_mul,show downP (C G.norm.leadingCoeff) = C (down G.norm.leadingCoeff) from
      map_C _,hl,map_one,one_mul,hmod,sub_self]
  obtain ⟨E,hE⟩ := downPKer.mp hz
  have h2 : (2:B[X]) ≠ 0 := by norm_num
  refine ⟨G,E,hnear,hn,hu,by linear_combination hE,?_,?_⟩
  · by_cases hE' : E=0
    · simp [hE']
    have h := natDegree_sub_le (C G.norm.leadingCoeff*p^exponent) G.norm
    rw [hE,natDegree_mul h2 hE',natDegree_C_mul hu.ne_zero,hn,max_self] at h
    exact le_trans (Nat.le_add_left _ _) h
  · have h := congrArg (fun f : B[X] => f.coeff (p^exponent).natDegree) hE
    rw [coeff_sub,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one,←hn,
      coeff_natDegree,sub_self,←map_ofNat (C:B →+* B[X]) 2,coeff_C_mul,hn] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

end
end F529Half.COverlap

end

section
namespace F529Half.COverlap
open Polynomial CLocalTwo F529Profile Fermat529.C29
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

variable {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsIntegrallyClosedIn D K]
variable {b : D} {ι : B →+* D} {t : K} {p E : B[X]} {L : Ideal Rational} {G : Integral}

def Bad (b : D) (z : K) : Prop :=
  ∃ (c : D) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 14 ∨ 15 < r ∧ r < 28) ∧
    ∃ x : K, z=algebraMap D K c*x^2

omit [IsIntegrallyClosedIn D K] in
theorem signed_ne (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) (hp : p.Monic) :
    (-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro hz
  obtain ⟨u,he,hu⟩ := h.low (E:=p) (n:=p.natDegree) (i:=0) (by decide)
    (hp.map down).ne_zero (by rw [hp.natDegree_map,add_zero])
  rw [mul_zero,pow_zero,one_mul] at he
  have hw : weighted ι b p.natDegree p=0 := by
    apply hl
    rw [weighted_eval _ _ _ ht le_rfl,hz,mul_zero,map_zero]
  exact hu (by rw [←he,hw];exact dvd_zero _)

omit [IsDomain D] [IsIntegrallyClosedIn D K] in
theorem Ready.bad (a : Ready L p G E) (ι : B →+* D)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) :
    Bad b ((C G.norm.leadingCoeff*p^exponent).eval₂ ((algebraMap D K).comp ι) t) := by
  obtain ⟨c,r,hg,hu,hr,x,hx⟩ := hc
  obtain ⟨v,hv⟩ := leading_sign G
  let f := (algebraMap D K).comp ι
  have he : (C G.norm.leadingCoeff*p^exponent).eval₂ f t =
      (f v)^2*((-1:K)^p.natDegree*p.eval₂ f t)^exponent := by
    rw [eval₂_mul,eval₂_C,eval₂_pow,hv,a.degree,natDegree_pow,map_mul,map_pow,map_neg,map_one,
      map_pow,mul_comm exponent,pow_mul,mul_pow]
    ring
  obtain ⟨k,hk⟩ := exponent_odd
  refine ⟨c,r,hg,hu,hr,f v*(algebraMap D K c*x^2)^k*x,?_⟩
  unfold f at he
  rw [he,hx,hk,pow_succ _ (2*k),mul_comm 2 k,pow_mul]
  unfold f
  ring

theorem Ready.gap (a : Ready L p G E) (h : Dyadic ι down b)
    (hl : Function.Injective (algebraMap D K)) (ht : (algebraMap D K b)^2*t= -5)
    (hu : ∀ d : D, ¬ b ∣ d → IsUnit d) (hp : p.Monic)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) :
    E.map down ≠ 0 ∧ ∃ j : ℕ, (1 < j ∧ j < 14) ∧
      (E.map down).natDegree+j=(p^exponent).natDegree := by
  let q := C G.norm.leadingCoeff*p^exponent
  let n := (p^exponent).natDegree
  have hq : q.natDegree=n := natDegree_C_mul a.unit.ne_zero
  have hfull : Full down n q := by
    apply full_unit hq
    rw [show q=C G.norm.leadingCoeff*p^exponent from rfl,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one]
    exact a.unit
  obtain ⟨u,hz,hbu⟩ := h.low (E:=q) (n:=n) (i:=0) (by decide) hfull.1
    (by rw [hfull.2,add_zero])
  rw [mul_zero,pow_zero,one_mul] at hz
  have hw : ¬ b ∣ weighted ι b n q := by rw [hz];exact hbu
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := a.bad ι hc
  have hy : ∃ y : K, algebraMap D K (weighted ι b n q) = algebraMap D K c*y^2 := by
    refine ⟨(algebraMap D K b)^n*x,?_⟩
    rw [weighted_eval _ _ _ ht hq.le]
    unfold q
    rw [hx,mul_comm 2 n,pow_mul];ring
  obtain ⟨w,hw',hbw⟩ := class_to_local hl hw (hu _ hbc) hy
  have hgab : Gap b r (weighted ι b n q) := by rw [hw'];exact hg.mul_square h.prime hbw
  have hbound := (integralBounds G n).mp a.degree.le
  have hh : q=G.re^2-5^14*G.re*G.im-(X^29+5^28)*G.im^2+2*E := by
    unfold q
    rw [a.error,QuadraticAlgebra.norm_def]
    ring
  obtain ⟨s,hs⟩ := weighted_norm ι hl ht h.two hq.le a.height hbound.1 hbound.2 hh
  obtain ⟨hne,hd,hr5⟩ := h.profile a.height hs (by omega) hgab
  have hv : (E.map down).natDegree ≠ (p^exponent).natDegree := by
    intro he
    apply leadingCoeff_ne_zero.mpr hne
    rw [←coeff_natDegree,he,coeff_map,a.vanish,map_zero]
  exact ⟨hne,r-14,by omega,hd⟩

theorem Pinned.frontier {b : D} (hi : Pinned L p) (hp : p.Monic)
    (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) (hu : ∀ d : D, ¬ b ∣ d → IsUnit d)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) : Frontier L := by
  obtain ⟨G,E,a⟩ := hi.prepare hp
  obtain ⟨hne,j,hj,hd⟩ := a.gap h hl ht hu hp hc
  exact ⟨p,G,j,hp,hi,hj,by decide,by omega,a.near,a.degree,a.unit,
    E,by rw [pow_one];exact a.error,hne,hd⟩

end
end F529Half.COverlap

end

/- Adapted from Part116. -/
/-! A square signed norm gives an ideal-class half. Only the nonvanishing
of the signed norm is required; the principal factor is not cancelled in
the ideal semiring. -/
noncomputable section
namespace F529Half.COverlap
open Polynomial CLocalTwo Ideals
open F511Half.Ideals
open LocalTwo (B upP)

theorem signed_pin {b u : ℚ[X]} {p : B[X]} (hb : b ≠ 0) (hu : u.Monic)
    (hp : upP p=(normalize b)^2*u) :
    AdjoinRoot.mk c29f ((-1)^(upP p).natDegree*(upP p)) =
      AdjoinRoot.mk c29f ((-1)^u.natDegree*u) * (AdjoinRoot.mk c29f (normalize b))^2 := by
  rw [hp,natDegree_mul (pow_ne_zero _ (monic_normalize hb).ne_zero) hu.ne_zero,natDegree_pow,
    pow_add,pow_mul,neg_sq,one_pow,one_pow,one_mul,map_mul,map_mul,map_mul,map_pow _ (normalize b)]
  ring

theorem halve_of_square {I : Ideal Rational} {b u v : ℚ[X]} {p : B[X]}
    (hi : Irreducible c29f) (hb : b≠0) (hu : u.Monic) (hdiv : u ∣ c29f-v^2)
    (hI : I = Ideal.span {embed c29f b} * pairIdeal c29f u v)
    (hp : upP p=(normalize b)^2*u)
    (hn : AdjoinRoot.mk c29f ((-1)^(upP p).natDegree*(upP p)) ≠ 0)
    (hs : IsSquare (AdjoinRoot.mk c29f ((-1)^(upP p).natDegree*(upP p)))) :
    HasHalf I := by
  let : Fact (Irreducible c29f) := ⟨hi⟩
  rw [signed_pin hb hu hp] at hn hs
  have hb' : AdjoinRoot.mk c29f (normalize b) ≠ 0 := by
    intro h
    exact hn (by rw [h]; simp)
  have hcop : IsCoprime c29f u := by
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    exact hn (by rw [map_mul,AdjoinRoot.mk_eq_zero.mpr h,mul_zero,zero_mul])
  have hsq : IsSquare (AdjoinRoot.mk c29f ((-1)^u.natDegree*u)) := by
    obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hs
    refine (isSquare_iff_exists_sq _).mpr ⟨s/AdjoinRoot.mk c29f (normalize b),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hb'),hs]
  have hbe : embed c29f b ≠ 0 := by
    intro he
    exact hb (congrArg QuadraticAlgebra.re he)
  have hd : c29f.natDegree=29 := natDegree_X_pow_sub_C _
  rw [hI]
  by_cases hdeg : u.natDegree=0
  · have hpair : pairIdeal c29f u v = ⊤ := by
      rw [eq_one_of_monic_natDegree_zero hu hdeg,pairIdeal,map_one,Ideal.span_insert,
          Ideal.span_singleton_one,top_sup_eq]
    refine ⟨1,embed c29f b,hbe,?_⟩
    rw [hpair,←Ideal.one_eq_top,one_pow,mul_one,mul_one]
  have hm : c29f.Monic := monic_X_pow_sub_C _ (by decide)
  obtain ⟨J,s,hs',he⟩ := halveSmall hm hd sep29 hu (by omega) hcop hdiv hsq
  refine ⟨J,embed c29f b*s,curveMulNe hd hbe hs',?_⟩
  rw [mul_assoc,he,Ideal.span_singleton_mul_span_singleton]

end F529Half.COverlap
end

/- Application of the weighted square test to the ramified curve.
   Adapted from bangbangcow's Anon16Fermat5p11. -/
/- Adapted from Part115. -/
section
namespace F529Half.DOverlap
open Polynomial GoodTwo DLocalTwo F529Profile F529BoundedPole
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

set_option maxRecDepth 5000 in
theorem leading_sign (G : Integral) :
    ∃ a : B, G.norm.leadingCoeff=(-1)^G.norm.natDegree*a^2 := by
  have hN : G.norm=normPoly (X^29+5^52) 1490116119384765625 G.re G.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hf : (X^29+5^52 : B[X]).natDegree=29 := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  have hm : (X^29+5^52 : B[X]).Monic := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  have hh : (1490116119384765625:B[X]).natDegree ≤ 14 := by
    rw [←map_ofNat (C : B →+* B[X]) 1490116119384765625,natDegree_C];decide
  rw [hN]
  by_cases him : G.im=0
  · refine ⟨G.re.leadingCoeff,?_⟩
    simp [normPoly,him,leadingCoeff_pow,natDegree_pow,pow_mul]
  by_cases hv : G.re=0 ∨ 2*G.re.natDegree < 2*G.im.natDegree+29
  · obtain ⟨hd,hl⟩ := norm_odd hf hm hh him hv
    refine ⟨G.im.leadingCoeff,?_⟩
    rw [hl,hd,pow_add,pow_mul];ring
  push Not at hv
  obtain ⟨hd,hl⟩ := norm_even hf hh hv.1 (b:=G.im) (Or.inr (by omega))
  exact ⟨G.re.leadingCoeff,by rw [hl,hd,pow_mul];ring⟩

structure Ready (L : Ideal Rational) (p : B[X]) (G : Integral) (E : B[X]) : Prop where
  near : Near ((L.comap inc)^exponent) 1 G
  degree : G.norm.natDegree = (p^exponent).natDegree
  unit : IsUnit G.norm.leadingCoeff
  error : C G.norm.leadingCoeff*p^exponent = G.norm+2*E
  height : E.natDegree ≤ (p^exponent).natDegree
  vanish : E.coeff (p^exponent).natDegree=0

theorem Pinned.prepare {L : Ideal Rational} {p : B[X]} (hi : Pinned L p) (hp : p.Monic) :
    ∃ G E, Ready L p G E := by
  obtain ⟨g,hg,hg'⟩ := residuePrincipal L (hi.good hp)
  obtain ⟨G,hG,hD,t,ht,e,he⟩ := first _ _ hg hg'
  have hnear : Near ((L.comap inc)^exponent) 1 G := ⟨t,ht,e,he⟩
  have hr := hnear.fixed (by decide : 0 < 1) (by rw [Ideal.map_pow,hg']) hG hD
  have hmod : downP G.norm=downP (p^exponent) := by
    rw [←redNorm,hr,pin_fiber hi hp hg',map_pow];rfl
  have hdeg : (downP G.norm).natDegree=(p^exponent).natDegree := by
    rw [hmod];exact (hp.pow exponent).natDegree_map down
  have hn : G.norm.natDegree=(p^exponent).natDegree := by
    rw [←hr,redNorm] at hD
    rw [hdeg] at hD
    exact hD.antisymm (by rw [←hdeg];exact natDegree_map_le)
  have hl : down G.norm.leadingCoeff=1 := by
    rw [←coeff_natDegree,hn,←coeff_map]
    change (downP G.norm).coeff _=_
    rw [hmod,←hdeg,hmod,coeff_natDegree]
    exact ((hp.pow exponent).map down).leadingCoeff
  have hu := unitLC (by rw [hl];exact one_ne_zero)
  have hz : downP (C G.norm.leadingCoeff*p^exponent - G.norm)=0 := by
    rw [map_sub,map_mul,show downP (C G.norm.leadingCoeff) = C (down G.norm.leadingCoeff) from
      map_C _,hl,map_one,one_mul,hmod,sub_self]
  obtain ⟨E,hE⟩ := downPKer.mp hz
  have h2 : (2:B[X]) ≠ 0 := by norm_num
  refine ⟨G,E,hnear,hn,hu,by linear_combination hE,?_,?_⟩
  · by_cases hE' : E=0
    · simp [hE']
    have h := natDegree_sub_le (C G.norm.leadingCoeff*p^exponent) G.norm
    rw [hE,natDegree_mul h2 hE',natDegree_C_mul hu.ne_zero,hn,max_self] at h
    exact le_trans (Nat.le_add_left _ _) h
  · have h := congrArg (fun f : B[X] => f.coeff (p^exponent).natDegree) hE
    rw [coeff_sub,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one,←hn,
      coeff_natDegree,sub_self,←map_ofNat (C:B →+* B[X]) 2,coeff_C_mul,hn] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

end
end F529Half.DOverlap

end

section
namespace F529Half.DOverlap
open Polynomial DLocalTwo F529Profile Fermat529.D29
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

variable {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsIntegrallyClosedIn D K]
variable {b : D} {ι : B →+* D} {t : K} {p E : B[X]} {L : Ideal Rational} {G : Integral}

def Bad (b : D) (z : K) : Prop :=
  ∃ (c : D) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 14 ∨ 14 < r ∧ r < 28) ∧
    ∃ x : K, z=algebraMap D K c*x^2

omit [IsIntegrallyClosedIn D K] in
theorem signed_ne (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -125) (hp : p.Monic) :
    (-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro hz
  obtain ⟨u,he,hu⟩ := h.low (E:=p) (n:=p.natDegree) (i:=0) (by decide)
    (hp.map down).ne_zero (by rw [hp.natDegree_map,add_zero])
  rw [mul_zero,pow_zero,one_mul] at he
  have hw : weighted ι b p.natDegree p=0 := by
    apply hl
    rw [weighted_eval _ _ _ ht le_rfl,hz,mul_zero,map_zero]
  exact hu (by rw [←he,hw];exact dvd_zero _)

omit [IsDomain D] [IsIntegrallyClosedIn D K] in
theorem Ready.bad (a : Ready L p G E) (ι : B →+* D)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) :
    Bad b ((C G.norm.leadingCoeff*p^exponent).eval₂ ((algebraMap D K).comp ι) t) := by
  obtain ⟨c,r,hg,hu,hr,x,hx⟩ := hc
  obtain ⟨v,hv⟩ := leading_sign G
  let f := (algebraMap D K).comp ι
  have he : (C G.norm.leadingCoeff*p^exponent).eval₂ f t =
      (f v)^2*((-1:K)^p.natDegree*p.eval₂ f t)^exponent := by
    rw [eval₂_mul,eval₂_C,eval₂_pow,hv,a.degree,natDegree_pow,map_mul,map_pow,map_neg,map_one,
      map_pow,mul_comm exponent,pow_mul,mul_pow]
    ring
  obtain ⟨k,hk⟩ := exponent_odd
  refine ⟨c,r,hg,hu,hr,f v*(algebraMap D K c*x^2)^k*x,?_⟩
  unfold f at he
  rw [he,hx,hk,pow_succ _ (2*k),mul_comm 2 k,pow_mul]
  unfold f
  ring

theorem Ready.gap (a : Ready L p G E) (h : Dyadic ι down b)
    (hl : Function.Injective (algebraMap D K)) (ht : (algebraMap D K b)^2*t= -125)
    (hu : ∀ d : D, ¬ b ∣ d → IsUnit d) (hp : p.Monic)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) :
    E.map down ≠ 0 ∧ ∃ j : ℕ, (0 < j ∧ j < 14) ∧
      (E.map down).natDegree+j=(p^exponent).natDegree := by
  let q := C G.norm.leadingCoeff*p^exponent
  let n := (p^exponent).natDegree
  have hq : q.natDegree=n := natDegree_C_mul a.unit.ne_zero
  have hfull : Full down n q := by
    apply full_unit hq
    rw [show q=C G.norm.leadingCoeff*p^exponent from rfl,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one]
    exact a.unit
  obtain ⟨u,hz,hbu⟩ := h.low (E:=q) (n:=n) (i:=0) (by decide) hfull.1
    (by rw [hfull.2,add_zero])
  rw [mul_zero,pow_zero,one_mul] at hz
  have hw : ¬ b ∣ weighted ι b n q := by rw [hz];exact hbu
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := a.bad ι hc
  have hy : ∃ y : K, algebraMap D K (weighted ι b n q) = algebraMap D K c*y^2 := by
    refine ⟨(algebraMap D K b)^n*x,?_⟩
    rw [weighted_eval _ _ _ ht hq.le]
    unfold q
    rw [hx,mul_comm 2 n,pow_mul];ring
  obtain ⟨w,hw',hbw⟩ := class_to_local hl hw (hu _ hbc) hy
  have hgab : Gap b r (weighted ι b n q) := by rw [hw'];exact hg.mul_square h.prime hbw
  have hbound := (integralBounds G n).mp a.degree.le
  have hh : q=G.re^2-5^26*G.re*G.im-(X^29+5^52)*G.im^2+2*E := by
    unfold q
    rw [a.error,QuadraticAlgebra.norm_def]
    ring
  obtain ⟨s,hs⟩ := weighted_norm ι hl ht h.eq hq.le a.height hbound.1 hbound.2 hh
  obtain ⟨hne,hd,hr5⟩ := h.profile a.height hs (by omega) hgab
  have hv : (E.map down).natDegree ≠ (p^exponent).natDegree := by
    intro he
    apply leadingCoeff_ne_zero.mpr hne
    rw [←coeff_natDegree,he,coeff_map,a.vanish,map_zero]
  exact ⟨hne,r-14,by omega,hd⟩

theorem Pinned.frontier {b : D} (hi : Pinned L p) (hp : p.Monic)
    (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -125) (hu : ∀ d : D, ¬ b ∣ d → IsUnit d)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) : Frontier L := by
  obtain ⟨G,E,a⟩ := hi.prepare hp
  obtain ⟨hne,j,hj,hd⟩ := a.gap h hl ht hu hp hc
  exact ⟨p,G,j,hp,hi,hj,by decide,by omega,a.near,a.degree,a.unit,
    E,by rw [pow_one];exact a.error,hne,hd⟩

end
end F529Half.DOverlap

end

/- Adapted from Part116. -/
/-! A square signed norm gives an ideal-class half. Only the nonvanishing
of the signed norm is required; the principal factor is not cancelled in
the ideal semiring. -/
noncomputable section
namespace F529Half.DOverlap
open Polynomial DLocalTwo Ideals
open F511Half.Ideals
open LocalTwo (B upP)

theorem signed_pin {b u : ℚ[X]} {p : B[X]} (hb : b ≠ 0) (hu : u.Monic)
    (hp : upP p=(normalize b)^2*u) :
    AdjoinRoot.mk d29f ((-1)^(upP p).natDegree*(upP p)) =
      AdjoinRoot.mk d29f ((-1)^u.natDegree*u) * (AdjoinRoot.mk d29f (normalize b))^2 := by
  rw [hp,natDegree_mul (pow_ne_zero _ (monic_normalize hb).ne_zero) hu.ne_zero,natDegree_pow,
    pow_add,pow_mul,neg_sq,one_pow,one_pow,one_mul,map_mul,map_mul,map_mul,map_pow _ (normalize b)]
  ring

theorem halve_of_square {I : Ideal Rational} {b u v : ℚ[X]} {p : B[X]}
    (hi : Irreducible d29f) (hb : b≠0) (hu : u.Monic) (hdiv : u ∣ d29f-v^2)
    (hI : I = Ideal.span {embed d29f b} * pairIdeal d29f u v)
    (hp : upP p=(normalize b)^2*u)
    (hn : AdjoinRoot.mk d29f ((-1)^(upP p).natDegree*(upP p)) ≠ 0)
    (hs : IsSquare (AdjoinRoot.mk d29f ((-1)^(upP p).natDegree*(upP p)))) :
    HasHalf I := by
  let : Fact (Irreducible d29f) := ⟨hi⟩
  rw [signed_pin hb hu hp] at hn hs
  have hb' : AdjoinRoot.mk d29f (normalize b) ≠ 0 := by
    intro h
    exact hn (by rw [h]; simp)
  have hcop : IsCoprime d29f u := by
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    exact hn (by rw [map_mul,AdjoinRoot.mk_eq_zero.mpr h,mul_zero,zero_mul])
  have hsq : IsSquare (AdjoinRoot.mk d29f ((-1)^u.natDegree*u)) := by
    obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hs
    refine (isSquare_iff_exists_sq _).mpr ⟨s/AdjoinRoot.mk d29f (normalize b),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hb'),hs]
  have hbe : embed d29f b ≠ 0 := by
    intro he
    exact hb (congrArg QuadraticAlgebra.re he)
  have hd : d29f.natDegree=29 := natDegree_X_pow_sub_C _
  rw [hI]
  by_cases hdeg : u.natDegree=0
  · have hpair : pairIdeal d29f u v = ⊤ := by
      rw [eq_one_of_monic_natDegree_zero hu hdeg,pairIdeal,map_one,Ideal.span_insert,
          Ideal.span_singleton_one,top_sup_eq]
    refine ⟨1,embed d29f b,hbe,?_⟩
    rw [hpair,←Ideal.one_eq_top,one_pow,mul_one,mul_one]
  have hm : d29f.Monic := monic_X_pow_sub_C _ (by decide)
  obtain ⟨J,s,hs',he⟩ := halveSmall hm hd sep29 hu (by omega) hcop hdiv hsq
  refine ⟨J,embed d29f b*s,curveMulNe hd hbe hs',?_⟩
  rw [mul_assoc,he,Ideal.span_singleton_mul_span_singleton]

end F529Half.DOverlap
end

/- The leading correction 2 b^15 has even order 44 at exponent 29.
   Adding b^22 to the approximating square root removes that term. -/
namespace Fermat529.D29
open F529Half.LocalTwo (B down downKer)

variable {D : Type*} [CommRing D] {ι : B →+* D} {b : D}

theorem integral_gap (h : Dyadic ι down b) (u : B) (hu : down u ≠ 0) :
    (¬ b ∣ (125 + b^2*ι u)) ∧
      ((Gap b 15 (125 + b^2*ι u) ∧ ∃ t : B, u = 3 + 4*t) ∨
       (Gap b 22 (125 + b^2*ι u) ∧ ∃ t : B, u = 1 + 4*t)) := by
  have h4 : b^58 ∣ (4:D) := by
    rw [show 58=29+29 by decide,pow_add,show (4:D) = 2*2 by ring]
    exact mul_dvd_mul h.two h.two
  have hu1 : down u = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hu
  obtain ⟨t,ht⟩ := (downKer (b:=u-1)).mp (by rw [map_sub,map_one,hu1,sub_self])
  constructor
  · intro hd
    have hb : b ∣ b^2*ι u := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    exact h.odd (dvd_neg.mpr (by simpa only [add_sub_cancel_right] using dvd_sub hd hb))
  by_cases h0 : down t = 0
  · right
    obtain ⟨d,hd⟩ := downKer.mp h0
    have he : u = 1+4*d := by linear_combination ht+2*hd
    refine ⟨?_,d,he⟩
    have hm : ¬ b ∣ (-1:D) := by
      rw [dvd_neg]
      exact mt isUnit_of_dvd_one h.prime.not_isUnit
    apply (h.gapDisc (n:=16) (r:=22) (1+b+b^15+b^22) (-1) (by decide) hm).shift
    rw [he,map_add,map_one,map_mul,map_ofNat,show 2*22+2=46 by decide]
    have hid : 125 + b^2*(1+4*ι d) - ((1+b+b^15+b^22)^2+2*b^16*(-1)) =
        4*(31 - 381469726563*(b+b^15) + b^2*ι d) - 2*b^22*(1+b+b^15) := by
      linear_combination -(b+b^15)*h.eq
    rw [hid]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow b (by decide : 46 ≤ 58)).trans h4) _
    · apply dvd_mul_of_dvd_left
      rw [show 46=29+17 by decide,pow_add]
      exact mul_dvd_mul h.two (pow_dvd_pow b (by decide))
  · left
    have ht1 : down t = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ h0
    obtain ⟨d,hd⟩ := (downKer (b:=t-1)).mp (by rw [map_sub,map_one,ht1,sub_self])
    have he : u = 3+4*d := by linear_combination ht+2*hd
    refine ⟨?_,d,he⟩
    have hm : ¬ b ∣ (1:D) := mt isUnit_of_dvd_one h.prime.not_isUnit
    apply (h.gapDisc (n:=2) (r:=15) (1+b+b^15+b^22) 1 (by decide) hm).shift
    rw [he,map_add,map_ofNat,map_mul,map_ofNat,show 2*15+2=32 by decide]
    have hid : 125 + b^2*(3+4*ι d) - ((1+b+b^15+b^22)^2+2*b^2*1) =
        4*(31 - 381469726563*(b+b^15) + b^2*ι d) - 2*b^16*(1+b^6+b^7+b^21) := by
      linear_combination -(b+b^15)*h.eq
    rw [hid]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow b (by decide : 32 ≤ 58)).trans h4) _
    · apply dvd_mul_of_dvd_left
      rw [show 32=29+3 by decide,pow_add]
      exact mul_dvd_mul h.two (pow_dvd_pow b (by decide))

end Fermat529.D29

namespace Fermat529.D29
open F529Half.LocalTwo (B down)

theorem gap17_of_three {D : Type*} [CommRing D] {ι : B →+* D} {b c : D}
    (h : Dyadic ι down b) {u : B} (hu : ∃ t : B, u = 3 + 4*t)
    (hg : Gap b 17 ((125 + 3*b^2)*c)) :
    Gap b 17 ((125 + b^2*ι u)*c) := by
  obtain ⟨t,rfl⟩ := hu
  apply hg.shift
  have h4 : b^58 ∣ (4:D) := by
    rw [show 58=29+29 by decide,pow_add,show (4:D) = 2*2 by ring]
    exact mul_dvd_mul h.two h.two
  rw [map_add,map_ofNat,map_mul,map_ofNat,
    show (125 + b^2*(3+4*ι t))*c - (125 + 3*b^2)*c = 4*(b^2*ι t*c) by ring]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow b (by decide : 2*17+2 ≤ 58)).trans h4) _

end Fermat529.D29


/- Adapted from bangbangcow’s Anon16Fermat5p11 Parts 079, 084 and 089. -/
namespace Fermat529.UnitCert
open NumberField NumberField.InfinitePlace Fermat529.Cert
variable {K : Type*} [Field K] [NumberField K]

theorem unit_rank (hd : Module.finrank ℚ K = 29)
    {x : K} (hx : x^29=2) : NumberField.Units.rank K = 14 := by
  classical
  obtain ⟨pb,_,hgen⟩ := has_power_basis hd hx
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro f g
    apply Subtype.ext
    have he : f.2.embedding x = g.2.embedding x := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (29:ℕ))).injective
      change f.2.embedding x ^ 29 = g.2.embedding x ^ 29
      rw [← map_pow,← map_pow,hx,map_ofNat,map_ofNat]
    have hc : f.val.toRatAlgHom = g.val.toRatAlgHom := by
      apply pb.algHom_ext
      change f.val pb.gen = g.val pb.gen
      rw [hgen,←f.2.coe_embedding_apply,←g.2.coe_embedding_apply,he]
    exact congrArg AlgHom.toRingHom hc
  have hs := card_add_two_mul_card_eq_rank K
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

variable (K) in
abbrev Bucket := NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → Bool)

noncomputable local instance : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _

theorem bucket_card (hd : Module.finrank ℚ K = 29)
    (hr : NumberField.Units.rank K = 14) : Fintype.card (Bucket K) = 32768 := by
  classical
  have ht : Fintype.card (NumberField.Units.torsion K) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [hd];decide)
  rw [Fintype.card_prod,ht,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,hr]
  decide

noncomputable def bucketRep (c : Bucket K) : (𝓞 K)ˣ :=
  c.1.val * ∏ i, if c.2 i then NumberField.Units.fundSystem K i else 1

theorem zpow_parity {G : Type*} [CommGroup G] (a : G) (n : ℤ) :
    a^n = (if decide (n % 2 = 1) then a else 1) * (a^(n / 2))^2 := by
  have h : a^n = a^(n % 2) * (a^(n / 2))^2 := by
    rw [←zpow_natCast,←zpow_mul,←zpow_add]
    congr 1
    norm_num
    omega
  rw [h]
  split
  · rename_i hh
    rw [of_decide_eq_true hh,zpow_one]
  · rename_i hh
    have hh' : n % 2 ≠ 1 := by simpa using hh
    rw [show n % 2 = 0 by omega,zpow_zero]

theorem bucket_exists (u : (𝓞 K)ˣ) : ∃ c : Bucket K, ∃ v : (𝓞 K)ˣ, u = bucketRep c * v^2 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  refine ⟨(ζ,fun i => decide (e i % 2 = 1)),∏ i, NumberField.Units.fundSystem K i ^ (e i / 2),?_⟩
  change u = ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i) at hu
  rw [hu,bucketRep,mul_assoc,←Finset.prod_pow,←Finset.prod_mul_distrib]
  exact congrArg (ζ.val * ·) (Finset.prod_congr rfl (fun i _ => zpow_parity _ _))

theorem cover (hd : Module.finrank ℚ K = 29) (hr : NumberField.Units.rank K = 14)
    {I : Type*} [Fintype I] (hc : Fintype.card I = 32768) (f : I → (𝓞 K)ˣ)
    (hinj : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2)
    (u : (𝓞 K)ˣ) : ∃ i, ∃ v : (𝓞 K)ˣ, u = f i * v^2 := by
  classical
  choose t v hv using fun i => bucket_exists (f i)
  have hi : Function.Injective t := by
    intro i j he
    by_contra hh
    apply hinj i j hh (bucketRep (t j)*v i*v j)
    rw [hv i,hv j,he]
    simp only [sq]
    ac_rfl
  have hs := ((Fintype.bijective_iff_injective_and_card t).mpr
    ⟨hi,hc.trans (bucket_card hd hr).symm⟩).2
  obtain ⟨c,w,hw⟩ := bucket_exists u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,w/(v i),?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

end Fermat529.UnitCert
namespace Fermat529.UnitCert
open Fermat529.C29 NumberField

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem prime_root (hd : Module.finrank ℚ K = 29) (he : b^29=2) : Prime b := by
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (29:ℕ))).injective
    change (Algebra.norm ℤ b)^29 = (2:ℤ)^29
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,hn]
  exact Nat.prime_two.prime.irreducible

theorem unit_square_or_gap (hd : Module.finrank ℚ K = 29) (he : b^29=2) (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨ ∃ r, (r ≤ 11 ∨ r = 13 ∨ r = 14 ∨ r = 16) ∧ Gap b r (u : 𝓞 K) := by
  have hb := prime_root hd he
  have hx : (b:K)^29=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := family_full hb he
  have hi : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2 := by
    intro i j hij v hv
    obtain ⟨n,_,hn,g⟩ := hs i j hij
    apply g.no_square hb he (by omega) (v:𝓞 K)
    exact congrArg (fun t : (𝓞 K)ˣ => t.val) hv
  obtain ⟨i,v,h⟩ := cover hd (unit_rank hd hx) hc f hi u
  by_cases heq : i = i0
  · exact Or.inl ⟨v,by rw [h,heq,h0,one_mul]⟩
  obtain ⟨n,_,hn,g⟩ := hs i i0 heq
  rw [h0,Units.val_one,mul_one] at g
  refine Or.inr ⟨n,hn,?_⟩
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val]
  exact g.mul_square hb (unit_not_dvd hb v)

end Fermat529.UnitCert


/- At 5, the two nonlinear factors have residue degree 14.
   The finite field argument adapts bangbangcow’s Anon16Fermat5p11 Part090. -/
namespace Fermat529.UnitCert
open NumberField Fermat529.C29

set_option maxHeartbeats 3000000 in
theorem piC_gap {R : Type*} [CommRing R] {b : R} (hp : Prime b) (he : b^29=2) :
    Gap b 12 (piC b) := by
  refine ⟨b^11 + b^8 + b^7 + b^6 + b^5 + b^4 + b + 1,1+b*(-83*b^28 + 82*b^27 + 6*b^26 - 113*b^25 + 46*b^24 + 54*b^23 - 109*b^22 - 4*b^21 + 76*b^20 - 80*b^19 - 48*b^18 + 80*b^17 - 55*b^16 - 71*b^15 + 74*b^14 - 33*b^13 - 94*b^12 + 76*b^11 - 7*b^10 - 126*b^9 + 64*b^8 + 52*b^7 - 163*b^6 + 23*b^5 + 121*b^4 - 159*b^3 - 65*b^2 + 173*b - 95),?_,tail_not_dvd hp _⟩
  unfold piC
  linear_combination (83*b^25 - 82*b^24 - 6*b^23 + 113*b^22 - 46*b^21 - 54*b^20 + 109*b^19 + 4*b^18 - 76*b^17 + 80*b^16 + 48*b^15 - 80*b^14 + 55*b^13 + 71*b^12 - 74*b^11 + 33*b^10 + 94*b^9 - 76*b^8 + 7*b^7 + 126*b^6 - 64*b^5 - 52*b^4 + 163*b^3 - 23*b^2 - 121*b + 159) * he

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

private theorem pow_small (d : ℕ) (hp : 0 < d) (h : 29 ∣ 5^d-1) : 14 ≤ d := by
  by_contra! hd
  have : ∀ i : Fin 14, 0 < i.val → ¬ 29 ∣ 5^i.val-1 := by decide
  exact this ⟨d,hd⟩ hp h

private theorem high_degree (hb : b^29=2) {z : 𝓞 K} (hu : ¬IsUnit z)
    (hz : z ∣ ∑ i ∈ Finset.range 29, (-(b^2))^i) :
    5^14 ≤ (Algebra.norm ℤ z).natAbs ∧
      ((Algebra.norm ℤ z).natAbs = 5^14 → Prime z) := by
  classical
  let I := Ideal.span {z}
  have hi : I ≠ ⊤ := by
    exact fun h => hu (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I hi
  have hzP : z ∈ P := (Ideal.span_singleton_le_iff_mem P).mp hIP
  have hsum := Ideal.mem_of_dvd P hz hzP
  have hp5 : (5:𝓞 K) ∈ P := by
    have h := P.mul_mem_left (1+b^2) hsum
    rw [mul_comm, ← sub_neg_eq_add, geom_sum_mul_neg, Odd.neg_pow (by decide : Odd 29),
      ← pow_mul, Nat.mul_comm 2 29, pow_mul, hb] at h
    norm_num at h
    exact h
  have hnP : P ≠ ⊥ := fun h => (by norm_num : (5:𝓞 K) ≠ 0)
    (Ideal.mem_bot.mp (h ▸ hp5))
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hnP
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have h5 : (5 : 𝓞 K ⧸ P)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk P) 5]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp5
  let : CharP (𝓞 K ⧸ P) 5 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa using h5)
  let x := -(Ideal.Quotient.mk P b)^2
  have hx : x^29 = 1 := by
    unfold x
    rw [Odd.neg_pow (by decide : Odd 29),←pow_mul,Nat.mul_comm 2 29,pow_mul,←map_pow,hb,map_ofNat]
    linear_combination -h5
  have hxne : x ≠ 1 := by
    intro he
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr hsum
    simp only [map_sum,map_pow,map_neg] at hm
    change (∑ i ∈ Finset.range 29, x^i) = 0 at hm
    rw [he] at hm
    norm_num at hm
    apply one_ne_zero (α:=𝓞 K ⧸ P)
    linear_combination 6*h5-hm
  have h29 : 29 ∣ Fintype.card (𝓞 K ⧸ P)-1 := by
    let : Fact (Nat.Prime 29) := ⟨by decide⟩
    have ho : orderOf x = 29 := orderOf_eq_prime hx hxne
    rw [←ho, orderOf_dvd_iff_pow_eq_one]
    apply FiniteField.pow_card_sub_one_eq_one
    intro h
    rw [h,zero_pow (by decide : 29 ≠ 0)] at hx
    exact zero_ne_one hx
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨d,_,hd⟩ := FiniteField.card (𝓞 K ⧸ P) 5
  rw [hd] at h29 hq
  have hl : 5^14 ≤ P.absNorm := by
    rw [hq]
    exact Nat.pow_le_pow_right (by decide) (pow_small d d.pos h29)
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_dvd_iff] at hz
    have he := congrArg (fun y => y*(1+b^2)) hz
    rw [← sub_neg_eq_add, geom_sum_mul_neg, Odd.neg_pow (by decide : Odd 29),
      ← pow_mul, Nat.mul_comm 2 29, pow_mul, hb] at he
    norm_num at he
  have hnorm : I.absNorm = (Algebra.norm ℤ z).natAbs := Ideal.absNorm_span_singleton z
  have hp : 0 < I.absNorm := by
    rw [hnorm]
    exact Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hn)
  have hPi : P ∣ I := Ideal.dvd_iff_le.mpr hIP
  have hh := Nat.le_of_dvd hp (map_dvd Ideal.absNorm hPi)
  refine ⟨hnorm ▸ hl.trans hh,fun he => ?_⟩
  have hN : I.absNorm = P.absNorm := le_antisymm (by rw [hnorm,he]; exact hl) hh
  have heq : I = P := by
    obtain ⟨J,hJ⟩ := hPi
    rw [hJ,map_mul] at hN
    have ht : J.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.absNorm)
      (hN.trans (mul_one _).symm)
    rw [hJ,Ideal.absNorm_eq_one_iff.mp ht,Ideal.mul_top]
  apply (Ideal.span_singleton_prime hn).mp
  change I.IsPrime
  rw [heq]
  infer_instance

private theorem equal_norms {x y : ℕ} (hx : 5^14 ≤ x) (hy : 5^14 ≤ y)
    (h : x*y=5^28) : x=5^14 ∧ y=5^14 := by
  constructor
  · exact le_antisymm (by have := Nat.mul_le_mul_left x hy; omega) hx
  · exact le_antisymm (by have := Nat.mul_le_mul_right y hx; omega) hy

private theorem of_coverage (hd : Module.finrank ℚ K = 29) (hb : b^29=2)
    (hlin : Algebra.norm ℤ (1+b^2) = 5) (hp : Prime b)
    (hu : ∀ u : (𝓞 K)ˣ, (∃ v : (𝓞 K)ˣ, u = v^2) ∨
      ∃ r, (r ≤ 11 ∨ r = 13 ∨ r = 14 ∨ r = 16) ∧ Gap b r (u : 𝓞 K)) :
    Prime (epsilon b) ∧ Prime (piC b) ∧ (Algebra.norm ℤ (epsilon b)).natAbs = 5^14 ∧
      (Algebra.norm ℤ (piC b)).natAbs = 5^14 := by
  have hn (z : 𝓞 K) (hg : Gap b 12 z) : ¬IsUnit z := by
    rintro ⟨u,rfl⟩
    rcases hu u with ⟨v,rfl⟩ | ⟨r,hr,hg'⟩
    · exact hg.no_square hp hb (by decide) (v : 𝓞 K) (Units.val_pow_eq_pow_val v 2)
    · have := hg.unique hg' hp hb (by decide) (by omega)
      omega
  have heq : epsilon b * piC b = ∑ i ∈ Finset.range 29, (-(b^2))^i := by
    have hl : 1+b^2 ≠ 0 := fun h => by have h5 := five_split hb; rw [h,zero_mul,zero_mul] at h5; norm_num at h5
    apply mul_left_cancel₀ hl
    rw [←mul_assoc, five_split hb, mul_comm, ← sub_neg_eq_add, geom_sum_mul_neg,
      Odd.neg_pow (by decide : Odd 29), ← pow_mul, Nat.mul_comm 2 29, pow_mul, hb]
    norm_num
  obtain ⟨he,pe⟩ := high_degree hb (hn _ (epsilon_gap hp hb)) (by rw [←heq];exact dvd_mul_right _ _)
  obtain ⟨hc,pc⟩ := high_degree hb (hn _ (piC_gap hp hb)) (by rw [←heq];exact dvd_mul_left _ _)
  have h5 : Algebra.norm ℤ (5 : 𝓞 K) = 5^29 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 5)
  have h := congrArg (Algebra.norm ℤ) (five_split hb)
  rw [mul_assoc,map_mul,hlin,map_mul,h5] at h
  have h' : Algebra.norm ℤ (epsilon b)*Algebra.norm ℤ (piC b) = 5^28 := by omega
  have ha := congrArg Int.natAbs h'
  rw [Int.natAbs_mul, Int.natAbs_pow] at ha
  obtain ⟨he',hc'⟩ := equal_norms he hc ha
  exact ⟨pe he',pc hc',he',hc'⟩

theorem high_primes (hd : Module.finrank ℚ K = 29) {b : 𝓞 K} (hb : b^29=2) :
    Prime (epsilon b) ∧ Prime (piC b) ∧ (Algebra.norm ℤ (epsilon b)).natAbs = 5^14 ∧
      (Algebra.norm ℤ (piC b)).natAbs = 5^14 :=
  of_coverage hd hb (Fermat529.Cert.norm_linear hd hb) (prime_root hd hb) (unit_square_or_gap hd hb)

end Fermat529.UnitCert


/- The support argument uses the three primes of degrees 1, 14 and 14.
   Powers of the two high-degree factors are reduced using the identity
   for five, as in bangbangcow's Anon16Fermat5p11 Part099. -/
namespace Fermat529.Cert
open NumberField IsDedekindDomain Fermat529.UnitCert Fermat529.C29
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem detect (hd : Module.finrank ℚ K = 29) (hb : b^29=2)
    {P : Ideal (𝓞 K)} (hm : P.IsMaximal) (hp : (5:𝓞 K) ∈ P)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ epsilon b ∣ y) (hf : ¬ piC b ∣ y) : y ∉ P := by
  have ht {p : 𝓞 K} (hpr : Prime p) (h₁ : p ∈ P) (h₂ : ¬ p ∣ y) : y ∉ P := by
    have h := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
    have hk := (h.isMaximal (by simpa using hpr.ne_zero)).eq_of_le hm.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr h₁)
    rwa [←hk,Ideal.mem_span_singleton]
  rw [←five_split hb] at hp
  obtain ⟨hE,hC,_⟩ := high_primes hd hb
  rcases hm.isPrime.mem_or_mem hp with h|h
  · exact (hm.isPrime.mem_or_mem h).elim (fun h => ht (prime_linear hd hb) h hy)
      (fun h => ht hE h he)
  · exact ht hC h hf

theorem norm_free (hd : Module.finrank ℚ K = 29) (hb : b^29=2)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ epsilon b ∣ y) (hf : ¬ piC b ∣ y) :
    ¬5 ∣ (Algebra.norm ℤ y).natAbs := by
  rw [←Ideal.absNorm_span_singleton]
  intro h
  obtain ⟨P,hm,hP,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm'
    (by decide : Nat.Prime 5) _ h
  have h5 : (5:𝓞 K) ∈ P := by
    have hi : (5:ℤ) ∈ P.under ℤ := hP ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using (Ideal.mem_under ℤ P).mp hi
  exact detect hd hb hm h5 hy he hf ((Ideal.span_singleton_le_iff_mem P).mp
    (Ideal.dvd_iff_le.mp hdiv))

theorem even_linear (hd : Module.finrank ℚ K = 29) (hb : b^29=2)
    {y : 𝓞 K} (hy : ¬ (1+b^2) ∣ y) (he : ¬ epsilon b ∣ y) (hf : ¬ piC b ∣ y) {i j k : ℕ}
    (hn : IsSquare (Algebra.norm ℤ ((1+b^2)^i*(epsilon b)^j*(piC b)^k*y))) : Even i := by
  obtain ⟨m,hm⟩ := hn
  have hs : IsSquare (Algebra.norm ℤ ((1+b^2)^i*(epsilon b)^j*(piC b)^k*y)).natAbs :=
    ⟨m.natAbs,by rw [hm,Int.natAbs_mul]⟩
  obtain ⟨_,_,nE,nC⟩ := high_primes hd hb
  simp only [map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,norm_linear hd hb,nE,nC,
    show (5:ℤ).natAbs=5 by decide,←pow_mul,←pow_add] at hs
  have ht := Nat.isSquare_iff_even_factorization.mp hs 5 (by decide)
  have h5 := norm_free hd hb hy he hf
  have h0 : (Algebra.norm ℤ y).natAbs ≠ 0 := by intro h;exact h5 (h ▸ dvd_zero _)
  rw [Nat.factorization_mul (by positivity) h0,Finsupp.add_apply,
    Nat.factorization_pow_self (by decide : Nat.Prime 5), Nat.factorization_eq_zero_of_not_dvd h5] at ht
  rw [even_iff_two_dvd] at ht ⊢
  omega

theorem powers_parity {R : Type*} [CommRing R] (b : R) (i j : ℕ) :
    ∃ c y : R, (c=1 ∨ c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) ∧
      delta b^j * epsilon b^i = c*y^2 := by
  have h (n : ℕ) : ∃ m, n=m*2 ∨ n=m*2+1 := ⟨n/2,by omega⟩
  obtain ⟨d,hd⟩ := h j
  obtain ⟨e,he⟩ := h i
  rcases hd with rfl|rfl <;> rcases he with rfl|rfl
  · exact ⟨1,delta b^d * epsilon b^e,Or.inl rfl,by rw [one_mul,pow_mul,pow_mul,mul_pow]⟩
  · exact ⟨epsilon b,delta b^d * epsilon b^e,Or.inr (Or.inr (Or.inl rfl)),
      by rw [pow_succ,pow_mul,pow_mul,mul_pow];ring⟩
  · exact ⟨delta b,delta b^d * epsilon b^e,Or.inr (Or.inl rfl),
      by rw [pow_succ,pow_mul,pow_mul,mul_pow];ring⟩
  · exact ⟨delta b*epsilon b,delta b^d * epsilon b^e,Or.inr (Or.inr (Or.inr rfl)),
      by rw [pow_succ,pow_succ,pow_mul,pow_mul,mul_pow];ring⟩


omit [NumberField K] in
theorem clear_high (hb : b^29=2) (hp : Prime (1+b^2)) (he : Prime (epsilon b)) (i j k : ℕ) :
    ∃ (c : 𝓞 K) (x : K), (c=1 ∨ c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) ∧
      (((1+b^2 : 𝓞 K):K)^(i+i)*((epsilon b : 𝓞 K):K)^j*((piC b : 𝓞 K):K)^k)=(c:K)*x^2 := by
  obtain ⟨c,y,hc,hc'⟩ := powers_parity b (j+k) k
  let d : 𝓞 K := (1+b^2)*epsilon b
  have hd : (d:K) ≠ 0 := by
    have hz : d ≠ 0 := mul_ne_zero hp.ne_zero he.ne_zero
    simpa using hz
  have hid : (1+b^2)^(i+i)*epsilon b^j*piC b^k*(d^k)^2 =
      c*(y*(1+b^2)^i)^2 := by
    rw [mul_pow y,←mul_assoc,←hc',delta,←five_split hb]
    unfold d
    simp only [pow_add,mul_pow,sq]
    ring
  refine ⟨c,((y*(1+b^2)^i:𝓞 K):K)/(d:K)^k,hc,?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hd))]
  simp only [RingOfIntegers.coe_eq_algebraMap,←map_pow,←map_mul]
  exact congrArg (algebraMap (𝓞 K) K) hid

theorem integral_class (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    (hd : Module.finrank ℚ K = 29) (hb : b^29=2)
    {z : 𝓞 K} (hz : z ≠ 0)
    (he : ∀ w : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ w.asIdeal → IsSquare (w.valuation K (z:K)))
    (hn : IsSquare (Algebra.norm ℤ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K), (c=1 ∨ c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) ∧ z=(u.val:K)*(c:K)*x^2 := by
  have hp := prime_linear hd hb
  obtain ⟨r,hr,hrd⟩ := (FiniteMultiplicity.of_prime_left hp hz).exists_eq_pow_mul_and_not_dvd
  have hr0 : r ≠ 0 := by rintro rfl; exact hrd (dvd_zero _)
  obtain ⟨hE,hC,_⟩ := high_primes hd hb
  obtain ⟨s,hs,hsd⟩ :=
    (FiniteMultiplicity.of_prime_left hE hr0).exists_eq_pow_mul_and_not_dvd
  have hs0 : s ≠ 0 := by rintro rfl; exact hsd (dvd_zero _)
  obtain ⟨y,hy,hyc⟩ :=
    (FiniteMultiplicity.of_prime_left hC hs0).exists_eq_pow_mul_and_not_dvd
  have hye : ¬ epsilon b ∣ y := by
    intro h; apply hsd; rw [hy]; exact dvd_mul_of_dvd_right h _
  have hyd : ¬(1+b^2) ∣ y := by
    intro h; apply hrd; rw [hs,hy]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
  have hy0 : (y:K) ≠ 0 := by
    have h : y ≠ 0 := by rintro rfl; exact hye (dvd_zero _)
    simpa using h
  rw [hr,hs,hy,←mul_assoc,←mul_assoc] at hn
  obtain ⟨m,hm⟩ := even_linear hd hb hyd hye hyc hn
  have hval : ∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K (y:K)) := by
    intro w
    by_cases hw : (5:𝓞 K) ∈ w.asIdeal
    · rw [RingOfIntegers.coe_eq_algebraMap, (w.valuation_eq_one_iff_notMem (K:=K)).mpr
        (detect hd hb w.isMaximal hw hyd hye hyc)]
      exact ⟨1, by simp⟩
    have hnot {a : 𝓞 K} (h : a ∣ 5) : w.valuation K (algebraMap (𝓞 K) K a) = 1 :=
      w.valuation_eq_one_iff_notMem.mpr (fun h' => hw (w.asIdeal.mem_of_dvd h h'))
    have h1 := hnot (show 1+b^2 ∣ 5 from by rw [←five_split hb]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have h2 := hnot (show epsilon b ∣ 5 from by rw [←five_split hb]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have h3 := hnot (show piC b ∣ 5 from by rw [←five_split hb]; exact dvd_mul_left _ _)
    have h := he w hw
    rw [hr,hs,hy,RingOfIntegers.coe_eq_algebraMap] at h
    simp only [map_mul,map_pow,h1,h2,h3,one_pow,one_mul] at h
    exact h
  obtain ⟨u,x,hx⟩ := unit_square hodd hy0 hval
  obtain ⟨c,t,hc,ht⟩ := clear_high hb hp hE m (multiplicity (epsilon b) r) (multiplicity (piC b) s)
  refine ⟨u,t*x,c,hc,?_⟩
  rw [hr,hs,hy,hm,←mul_assoc,←mul_assoc,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow]
  simp only [RingOfIntegers.coe_eq_algebraMap] at ht hx
  rw [ht,hx]
  ring

theorem factor_class (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    (hd : Module.finrank ℚ K = 29) (hb : b^29=2)
    {z : K} (hz : z ≠ 0)
    (he : ∀ w : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ w.asIdeal → IsSquare (w.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K), (c=1 ∨ c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) ∧ z=(u.val:K)*(c:K)*x^2 := by
  obtain ⟨a,d,hdn,had⟩ := IsFractionRing.div_surjective (𝓞 K) z
  have hd' : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdn
  have hdk : (d:K) ≠ 0 := by simpa using hd'
  have ha : ((a*d:𝓞 K):K) = z*(d:K)^2 := by
    rw [←had,RingOfIntegers.coe_eq_algebraMap,map_mul]
    change (a:K)*(d:K)=(a:K)/(d:K)*(d:K)^2
    field_simp
  have hne : a*d ≠ 0 := fun e => (mul_ne_zero hz (pow_ne_zero _ hdk)) (by rw [←ha,e];simp)
  have hm : IsSquare (Algebra.norm ℤ (a*d)) := by
    apply Rat.isSquare_intCast_iff.mp
    rw [Algebra.coe_norm_int,ha,map_mul,map_pow]
    exact hn.mul (IsSquare.sq _)
  obtain ⟨u,x,c,hc,hx⟩ := integral_class hodd hd hb hne (by
    intro w hw
    rw [ha,map_mul,map_pow]
    exact (he w hw).mul (IsSquare.sq _)) hm
  refine ⟨u,x/(d:K),c,hc,?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ hdk),←ha,hx]

end Fermat529.Cert


noncomputable section
namespace Fermat529.D29
open NumberField IsDedekindDomain NumberField.InfinitePlace
open Fermat529.UnitCert (Code cover)

theorem rank_eq : NumberField.Units.rank K = 14 := by
  classical
  let pb := AdjoinRoot.powerBasis monic_f.ne_zero
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro g h
    apply Subtype.ext
    have he : g.2.embedding θ = h.2.embedding θ := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (29:ℕ))).injective
      change g.2.embedding θ ^ 29 = h.2.embedding θ ^ 29
      rw [← map_pow,← map_pow,theta_eq]
      simp only [map_neg,map_div₀,map_pow,map_ofNat]
    have hc : g.val.toRatAlgHom = h.val.toRatAlgHom := by
      apply pb.algHom_ext
      change g.val pb.gen = h.val pb.gen
      have hgen : pb.gen = θ := AdjoinRoot.powerBasis_gen monic_f.ne_zero
      rw [hgen,←g.2.coe_embedding_apply,←h.2.coe_embedding_apply,he]
    exact congrArg AlgHom.toRingHom hc
  have hs := card_add_two_mul_card_eq_rank K
  rw [field_degree] at hs
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

section
variable {D : Type} [CommRing D] {φ : 𝓞 K →+* D}
variable {I : Type*} [Fintype I] {r : ℕ}

def Family (φ : 𝓞 K →+* D) (r m : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ m ∧ ∃ f : I → (𝓞 K)ˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ (n ≤ 11 ∨ n = 14 ∨ n = 15 ∨ n = 16) ∧
      Gap (φ lambda) n (φ (f i).val * φ (f j).val)

theorem family_empty (φ : 𝓞 K →+* D) : Family φ 17 0 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add {s m : ℕ} (hp : Prime (φ lambda)) (h5 : IsUnit (5:D))
    (hr : r ≤ 11 ∨ r = 14 ∨ r = 15 ∨ r = 16) (hlt : r < s) (h : BasisGap r)
    (hf : Family φ s m I) : Family φ r (m+1) (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  have hg := hu φ hp h5
  obtain ⟨hc,g,⟨i0,h0⟩,hs⟩ := hf
  have hnd (a : (𝓞 K)ˣ) : ¬φ lambda ∣ φ a.val :=
    fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd (a.isUnit.map φ))
  have hh (i j : I) : Gap (φ lambda) r (φ u.val*(φ (g i).val*φ (g j).val)) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hg.mul_square hp (hnd (g j))
    obtain ⟨n,hn,_,hij⟩ := hs i j he
    have hab := hnd (g i*g j)
    rw [Units.val_mul,map_mul] at hab
    exact Fermat529.C29.Gap.mul_of_lt (r:=r) (s:=n) hg hij hp hab (by omega)
  refine ⟨?_,fun p => if p.1 then u * g p.2 else g p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,pow_succ']
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',hij⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap _ r (φ (g i).val*φ (u*(g j)).val)
    rw [Units.val_mul,map_mul,mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap _ r (φ (u*(g i)).val*φ (g j).val)
    rw [Units.val_mul,map_mul,mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap _ n (φ (u*g i).val*φ (u*g j).val)
    simp only [Units.val_mul,map_mul]
    rw [show φ u.val * φ (g i).val * (φ u.val * φ (g j).val) =
      φ (g i).val * φ (g j).val * (φ u.val)^2 by ring]
    exact hij.mul_square hp (hnd u)

theorem family_full (hp : Prime (φ lambda)) (h5 : IsUnit (5:D)) : Family φ 0 15 Code := by
  apply family_add (r:=0) (s:=1) hp h5 (by decide) (by decide) row0
  apply family_add (r:=1) (s:=2) hp h5 (by decide) (by decide) row1
  apply family_add (r:=2) (s:=3) hp h5 (by decide) (by decide) row2
  apply family_add (r:=3) (s:=4) hp h5 (by decide) (by decide) row3
  apply family_add (r:=4) (s:=5) hp h5 (by decide) (by decide) row4
  apply family_add (r:=5) (s:=6) hp h5 (by decide) (by decide) row5
  apply family_add (r:=6) (s:=7) hp h5 (by decide) (by decide) row6
  apply family_add (r:=7) (s:=8) hp h5 (by decide) (by decide) row7
  apply family_add (r:=8) (s:=9) hp h5 (by decide) (by decide) row8
  apply family_add (r:=9) (s:=10) hp h5 (by decide) (by decide) row9
  apply family_add (r:=10) (s:=11) hp h5 (by decide) (by decide) row10
  apply family_add (r:=11) (s:=14) hp h5 (by decide) (by decide) row11
  apply family_add (r:=14) (s:=15) hp h5 (by decide) (by decide) row14
  apply family_add (r:=15) (s:=16) hp h5 (by decide) (by decide) row15
  apply family_add (r:=16) (s:=17) hp h5 (by decide) (by decide) row16
  exact family_empty φ
end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem global_bad (hodd : NoTwo) {z : K} (hz : z ≠ 0) (hn : ¬ IsSquare z)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K z))
    (v : HeightOneSpectrum (𝓞 K))
    (hv2 : (2:𝓞 K) ∈ v.asIdeal) :
    let D := Localization.AtPrime v.asIdeal
    ∃ (c : 𝓞 K) (r : ℕ), Gap (algebraMap (𝓞 K) D lambda) r (algebraMap (𝓞 K) D c) ∧
      c ∉ v.asIdeal ∧ (r ≤ 11 ∨ r=14 ∨ r=15 ∨ r=16) ∧ ∃ x : K, z = (c:K)*x^2 := by
  let D := Localization.AtPrime v.asIdeal
  let φ := algebraMap (𝓞 K) D
  have hp : Prime (φ lambda) := local_prime v hv2
  have h5 : IsUnit (5:D) := five_unit v hv2
  have he : (φ lambda)^29 ∣ 2 := by
    rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]
    obtain ⟨d,hd⟩ := (h5.pow 17).exists_right_inv
    exact ⟨d,by rw [mul_assoc,hd,mul_one]⟩
  obtain ⟨hc,g,⟨i0,h0⟩,hs⟩ := family_full hp h5
  have hi : ∀ i j, i ≠ j → ∀ w : (𝓞 K)ˣ, g i * g j ≠ w^2 := by
    intro i j hij w hw
    obtain ⟨n,_,hn',hg⟩ := hs i j hij
    apply hg.no_square hp he (by omega) (φ w.val)
    rw [←map_mul,←Units.val_mul,hw,Units.val_pow_eq_pow_val,map_pow]
  obtain ⟨u,x,hu⟩ := unit_square hodd hz hv
  obtain ⟨i,w,hw⟩ := cover field_degree rank_eq hc g hi u
  have heq : z = ((g i).val:K)*((w.val:K)*x)^2 := by
    rw [hu,hw,Units.val_mul,Units.val_pow_eq_pow_val]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]
    ring
  have hne : i ≠ i0 := by
    rintro rfl
    apply hn
    rw [heq,h0,Units.val_one,RingOfIntegers.coe_eq_algebraMap,map_one,one_mul]
    exact IsSquare.sq _
  obtain ⟨n,_,hr,hg⟩ := hs i i0 hne
  rw [h0,Units.val_one,map_one,mul_one] at hg
  exact ⟨(g i).val,n,hg,fun h => v.isPrime.ne_top
    (v.asIdeal.eq_top_of_isUnit_mem h (g i).isUnit),hr,_,heq⟩

end Fermat529.D29
end


/- The two extra generators above five have indices 12 and 22.
   Neither occurs among the fifteen unit indices. -/
namespace Fermat529.C29
open NumberField Fermat529.UnitCert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem global_bad (hd : Module.finrank ℚ K = 29) (hb : b^29=2) {z : K}
    (hn : ¬ IsSquare z)
    (hc : ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      (c=1 ∨ c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) ∧ z=(u.val:K)*(c:K)*x^2) :
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 14 ∨ 15 < r ∧ r < 28) ∧
      ∃ x : K, z=(c:K)*x^2 := by
  have hp := prime_root hd hb
  have h5 : ¬ b ∣ (5:𝓞 K) := by
    intro hdv
    have ht : b ∣ (2:𝓞 K) := hb ▸ dvd_pow_self _ (by decide : 29 ≠ 0)
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [show (1 : 𝓞 K) = 5-2*2 by ring]
    exact dvd_sub hdv (dvd_mul_of_dvd_left ht _)
  have hd' : ¬ b ∣ delta b := by
    rw [delta,sq]
    exact fun h => (hp.dvd_or_dvd h).elim h5 (tail_not_dvd hp b)
  have he' : ¬ b ∣ epsilon b := by
    intro hh
    apply h5
    rw [←five_split hb]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _
  obtain ⟨u,x,c,hc,hz⟩ := hc
  have aux (h : c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) :
      ¬b ∣ c ∧ ∃ s, (s=12 ∨ s=22) ∧ Gap b s c := by
    rcases h with rfl|rfl|rfl
    · exact ⟨hd',22,Or.inr rfl,delta_gap hp hb⟩
    · exact ⟨he',12,Or.inl rfl,epsilon_gap hp hb⟩
    refine ⟨fun hh => (hp.dvd_or_dvd hh).elim hd' he',12,Or.inl rfl,?_⟩
    rw [mul_comm]
    exact (epsilon_gap hp hb).mul_of_lt (delta_gap hp hb) hp hd' (by decide)
  rcases unit_square_or_gap hd hb u with ⟨v,rfl⟩ | ⟨r,hr,hg⟩
  · have hw : z = (c:K)*((v.val:K)*x)^2 := by
      rw [hz,Units.val_pow_eq_pow_val]; simp only [RingOfIntegers.coe_eq_algebraMap,map_pow];ring
    rcases hc with rfl|hc
    · exfalso;apply hn
      exact ⟨(v.val:K)*x,by rw [hw];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,one_mul,sq]⟩
    obtain ⟨hbc,s,hs,gs⟩ := aux hc
    exact ⟨_,s,gs,hbc,by omega,_,hw⟩
  · have hu := unit_not_dvd hp u
    rcases hc with rfl|hc
    · exact ⟨u.val,r,hg,hu,by omega,x,by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,mul_one]⟩
    obtain ⟨hbc,s,hs,gs⟩ := aux hc
    have hnd : ¬b ∣ u.val*c := fun h => (hp.dvd_or_dvd h).elim hu hbc
    have he : z=((u.val*c:𝓞 K):K)*x^2 := by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]
    by_cases h : r < s
    · exact ⟨_,r,hg.mul_of_lt gs hp hbc h,hnd,by omega,x,he⟩
    exact ⟨_,s,by rw [mul_comm];exact gs.mul_of_lt hg hp hu (by omega),hnd,by omega,x,he⟩

end Fermat529.C29

/- Adapted from bangbangcow’s Anon16Fermat5p11 Parts 055, 117 and 118. -/
namespace Fermat529.Cert
theorem twist_roundtrip {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : x^29 = -(5^29/4)) : -5 / (2 * x^14 / 5^14)^2 = x := by
  have hx0 : x ≠ 0 := by intro h; rw [h,zero_pow (by decide : 29 ≠ 0)] at hx; norm_num at hx
  field_simp
  linear_combination -4*hx
end Fermat529.Cert
namespace F529Half.COverlap
open Polynomial CLocalTwo Fermat529.C29 Fermat529.Cert Fermat529.UnitCert
open LocalTwo (B up upP down upInj)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c29f) := ⟨F529C29.irreducible_twisted⟩

abbrev T := AdjoinRoot c29f
abbrev θ : T := AdjoinRoot.root c29f
def signed (p : B[X]) := AdjoinRoot.mk c29f ((-1)^(upP p).natDegree*upP p)

theorem cm : c29f.Monic := monic_X_pow_sub_C _ (by decide)
theorem cd : Module.finrank ℚ T = 29 :=
  (AdjoinRoot.powerBasis cm.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim cm.ne_zero).trans (natDegree_X_pow_sub_C _))

theorem pure_exists : ∃ b : 𝓞 T, b^29=2 ∧ (b:T)^2*θ= -5 := by
  have ht : θ^29 = -(5^29/4) := F529Good.twist_equality (F:=c29f) rfl
  have hβ := F529Good.twist_to_pure ht
  let b : 𝓞 T := ⟨_,integral_generator hβ⟩
  have hb : b^29=2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
    exact hβ
  have hne : (b:T) ≠ 0 := by
    intro h
    have hβ' : (b:T)^29=2 := hβ
    rw [h,zero_pow (by decide : 29 ≠ 0)] at hβ'
    norm_num at hβ'
  have hh : -5 / (b:T)^2=θ := twist_roundtrip ht
  exact ⟨b,hb,by rw [mul_comm];exact ((div_eq_iff (pow_ne_zero _ hne)).mp hh).symm⟩

theorem signed_eval (p : B[X]) :
    signed p=(-1:T)^p.natDegree*p.eval₂ ((algebraMap ℚ T).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:T)^(p.map up).natDegree*eval₂ (algebraMap ℚ T) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ c29f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 T), (5:𝓞 T) ∉ w.asIdeal → IsSquare (w.valuation T (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  rw [signed,signed_pin ha hu hp]
  constructor
  · intro w hw
    rw [map_mul,map_pow]
    obtain ⟨z,hz⟩ := F529Good.c29_parity_except_five (F:=c29f) rfl hu hdiv w hw
    rw [hz]
    exact (IsSquare.sq _).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (F511Norm.signed_norm_square cm hu hdiv).mul (IsSquare.sq _)

theorem mapped_gap {A D : Type*} [CommRing A] [CommRing D] {a c : A} {r : ℕ}
    (h : Gap a r c) (φ : A →+* D) (hn : ∀ x : A, ¬a ∣ x → ¬φ a ∣ φ x) :
    Gap (φ a) r (φ c) := by
  obtain ⟨x,y,e,hy⟩ := h
  exact ⟨φ x,φ y,by rw [e,map_add,map_mul,map_pow,map_pow],hn _ hy⟩

end
end F529Half.COverlap
namespace F529Half.COverlap
open Polynomial CLocalTwo Fermat529.C29 Fermat529.Cert Fermat529.UnitCert
open LocalTwo (B up upP down)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c29f) := ⟨F529C29.irreducible_twisted⟩

def NoTwo : Prop := ∀ c : ClassGroup (𝓞 T), c^2 = 1 → c = 1


theorem all_frontier (hodd : NoTwo) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
  obtain ⟨a,u,v,p,ha,hu,hdiv,hI,hp,hpin,heq⟩ := hL.normal
  obtain ⟨b,hb,hθ⟩ := pure_exists
  have hprime := prime_root cd hb
  let _ : (Ideal.span {b}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  let D := RingAt b
  let φ := algebraMap (𝓞 T) D
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ := dyadic_at_prime hb hprime
  have hθ' : (algebraMap D T (φ b))^2*θ= -5 := by
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
    exact hθ
  have hz : signed p ≠ 0 := by
    rw [signed_eval,←he]
    exact signed_ne hd hl hθ' hp
  have hns : ¬IsSquare (signed p) := fun hs =>
    hhalf (halve_of_square F529C29.irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := global_bad cd hb hns (factor_class hodd cd hb hz hv hnm)
  apply hpin.frontier hp hd hl hθ' hunit
  refine ⟨φ c,r,mapped_gap hg φ hn,hn _ hbc,hr,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
  exact hx

theorem c29 (hodd : NoTwo) {x y : ℚ} (hy : 5*y^2=4*x^29+1) : x=1 :=
  c29_of_frontier (all_frontier hodd) hy

end
end F529Half.COverlap


/- Adapted from bangbangcow's Anon16Fermat5p11 Parts 117 and 118,
   following the exponent 23 draft. A unit twist is used on the integral
   disc above 3 mod 4 to distinguish its gap from the global unit gaps. -/
noncomputable section
namespace F529D
open Polynomial F529Half F529Half.DOverlap F529Half.DLocalTwo
open F529Half.LocalTwo (B up upP upInj down)
open NumberField IsDedekindDomain Fermat529.D29

def signed (p : B[X]) := AdjoinRoot.mk f ((-1)^(upP p).natDegree*upP p)

theorem signed_eval (p : B[X]) :
    signed p=(-1:K)^p.natDegree*p.eval₂ ((algebraMap ℚ K).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:K)^(p.map up).natDegree*eval₂ (algebraMap ℚ K) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  change u ∣ d29f-v^2 at hdiv
  change (∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K
    (AdjoinRoot.mk d29f ((-1)^(upP p).natDegree*upP p)))) ∧
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk d29f ((-1)^(upP p).natDegree*upP p)))
  rw [signed_pin ha hu hp]
  constructor
  · intro w
    rw [map_mul,map_pow]
    exact (parity hu hdiv w).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (norm_square hu hdiv).mul (IsSquare.sq _)

theorem all_frontier (hodd : NoTwo) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
  obtain ⟨a,u,v,p,ha,hu,hdiv,hI,hp,hpin,heq⟩ := hL.normal
  obtain ⟨w,hw⟩ := place_exists
  let D := AtTwo w
  let φ := algebraMap (𝓞 K) D
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ :=
    dyadic_at_prime w hw lambda lambda_pow (local_prime w hw) (local_span w hw)
  have hθ : (algebraMap D K (φ lambda))^2*θ= -125 := by
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 K) D K]
    exact lambda_theta
  have hz : signed p ≠ 0 := by
    rw [signed_eval,←he]
    exact signed_ne hd hl hθ hp
  have hns : ¬IsSquare (signed p) := fun hs =>
    hhalf (halve_of_square irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,_⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := global_bad hodd hz hns hv w hw
  apply hpin.frontier hp hd hl hθ hunit
  refine ⟨φ c,r,hg,hn _ hbc,by omega,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 K) D K]
  exact hx

theorem no_integral (hodd : NoTwo) (u : B) (hu : down u ≠ 0) {y : ℚ} (hy : y^2 = 4*up u^29 + 5^53) : False := by
  obtain ⟨w,hw⟩ := place_exists
  let D := AtTwo w
  let φ := algebraMap (𝓞 K) D
  let b := φ lambda
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ :=
    dyadic_at_prime w hw lambda lambda_pow (local_prime w hw) (local_span w hw)
  let j := algebraMap D K
  let z := algebraMap ℚ K (up u) - θ
  let a := 125 + b^2*ι u
  obtain ⟨ha,hg⟩ := integral_gap hd u hu
  change ¬ b ∣ a at ha
  have hdiv : X-C (up u) ∣ f-C (y/2)^2 := by
    rw [dvd_iff_isRoot]
    change eval (up u) (X^29-C (-(5^53/4))-C (y/2)^2)=0
    rw [eval_sub,eval_sub,eval_pow,eval_X,eval_C,eval_pow,eval_C]
    linear_combination -hy/4
  have hv := parity (monic_X_sub_C _) hdiv
  have hz : AdjoinRoot.mk f ((-1)^(X-C (up u)).natDegree*(X-C (up u))) = z := by
    rw [natDegree_X_sub_C,pow_one,neg_one_mul,map_neg,map_sub,AdjoinRoot.mk_X,
      AdjoinRoot.mk_C,neg_sub]
    rfl
  rw [hz] at hv
  have ht' : j b = (lambda:K) :=
    (IsScalarTower.algebraMap_apply (𝓞 K) D K lambda).symm
  have hv' : j (ι u) = algebraMap ℚ K (up u) := DFunLike.congr_fun he u
  have hA : j a = z*(lambda:K)^2 := by
    unfold a z
    rw [map_add,map_ofNat,map_mul,map_pow,ht',hv']
    linear_combination lambda_theta
  have clash (Z : K) (A : D) (n : ℕ) (hgap : Gap b n A) (hnn : n = 17 ∨ n = 22)
      (hAz : j A = Z*(lambda:K)^2) (hba : ¬ b ∣ A)
      (hval : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K Z)) : False := by
    have h0 : Z ≠ 0 := by
      intro h0
      rw [h0,zero_mul] at hAz
      exact hba (by rw [hl (hAz.trans (map_zero j).symm)];exact dvd_zero _)
    have hns : ¬ IsSquare Z := by
      rintro ⟨x,hx⟩
      have heq : ∃ t : K, algebraMap D K A = algebraMap D K 1*t^2 := by
        refine ⟨x*(lambda:K),?_⟩
        change j A = _
        rw [hAz,hx,map_one,mul_pow,one_mul,sq x]
      obtain ⟨t,ht,_⟩ := class_to_local hl hba isUnit_one heq
      rw [one_mul] at ht
      exact hgap.no_square hd.prime hd.two (by omega) t ht
    obtain ⟨c,r,hgc,hbc,hr,x,hx⟩ := global_bad hodd h0 hns hval w hw
    have heq : ∃ t : K, algebraMap D K A = algebraMap D K (φ c)*t^2 := by
      refine ⟨x*(lambda:K),?_⟩
      change j A = _
      rw [hAz,hx,mul_pow,mul_assoc]
      exact congrArg (· * (x^2*(lambda:K)^2)) (IsScalarTower.algebraMap_apply (𝓞 K) D K c)
    obtain ⟨t,ht,hbt⟩ := class_to_local hl hba (hunit _ (hn _ hbc)) heq
    have hg' : Gap b r A := by rw [ht]; exact hgc.mul_square hd.prime hbt
    have := hgap.unique hg' hd.prime hd.two (by omega) (by omega)
    omega
  rcases hg with ⟨_,hu3⟩|⟨hg22,_⟩
  · obtain ⟨e,he⟩ := twist_gap
    have htw : Gap b 17 ((125 + 3*b^2)*φ e.val) := by
      rw [mul_comm (3:D)]
      exact he φ hd.prime (five_unit w hw)
    have hg17 : Gap b 17 (a*φ e.val) := gap17_of_three hd hu3 htw
    apply clash (z*(e.val:K)) _ 17 hg17 (Or.inl rfl)
    · have he' : j (φ e.val) = (e.val:K) :=
        (IsScalarTower.algebraMap_apply (𝓞 K) D K e.val).symm
      rw [map_mul,hA,he',mul_right_comm]
    · intro hmul
      rcases hd.prime.dvd_or_dvd hmul with h1|h2
      · exact ha h1
      · exact hd.prime.not_isUnit (isUnit_of_dvd_unit h2 (e.isUnit.map φ))
    · intro v
      have he1 : v.valuation K (e.val:K) = 1 :=
        v.valuation_eq_one_iff_notMem.mpr (fun h =>
          v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h e.isUnit))
      rw [map_mul,he1,mul_one]
      exact hv v
  · exact clash z a 22 hg22 (Or.inr rfl) hA ha hv

theorem noD29 (hodd : NoTwo) : ∀ x y : ℚ, y^2 = 4*x^29 + 5^53 → False := by
  intro x y hy
  have hh : ((y-1490116119384765625)/2)^2 + 1490116119384765625*((y-1490116119384765625)/2) =
      x^29+5^52 := by linear_combination hy/4
  by_cases hx : ∃ u : B, up u=x
  · obtain ⟨u,rfl⟩ := hx
    obtain ⟨l,_,hl⟩ := integral_y hh
    have hm := congrArg down hl
    simp only [map_add,map_mul,map_pow,map_ofNat] at hm
    have h : ∀ i j : ZMod 2, i^2+1490116119384765625*i=j^29+5^52 → j ≠ 0 := by decide
    exact no_integral hodd u (h _ _ hm) hy
  · obtain ⟨L,hL,hh',hf⟩ := exact_escape hh hx
    exact hf (all_frontier hodd L hL hh')

end F529D
end
