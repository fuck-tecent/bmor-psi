import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

-- Rank-one substitution argument from PlanarJacobian.RankOneNonlinearity, zhenlongyuan.
open MvPolynomial

namespace RankOneNonlinearityProof

private abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private noncomputable def directional {k : Type*} [Field k] (v : Fin 2 → k) (H : Plane k) :
    Plane k :=
  C (v 0) * pderiv 0 H + C (v 1) * pderiv 1 H

private noncomputable def line {k : Type*} [Field k] (v : Fin 2 → k) :
    Plane k →+* Polynomial (Plane k) :=
  eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (X i) + Polynomial.C (C (v i)) * Polynomial.X)

private theorem line_C {k : Type*} [Field k] (v : Fin 2 → k) (c : k) :
    line v (C c) = Polynomial.C (C c) := by simp [line]

private theorem line_X {k : Type*} [Field k] (v : Fin 2 → k) (i : Fin 2) :
    line v (X i) = Polynomial.C (X i) + Polynomial.C (C (v i)) * Polynomial.X := by
  simp [line]

private theorem derivative_line {k : Type*} [Field k] (v : Fin 2 → k) (H : Plane k) :
    (line v H).derivative = line v (directional v H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [line_C, directional]
  | add p q hp hq =>
    simp only [map_add, hp, hq, directional, map_mul]
    ring
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [directional, line_C, line_X, Polynomial.derivative_mul,
        show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide] <;> ring

private theorem eval_line {k : Type*} [Field k] (v : Fin 2 → k) (a H : Plane k) :
    (line v H).eval a = bind₁ (fun i => X i + C (v i) * a) H := by
  let f : Fin 2 → Plane k := fun i => X i + C (v i) * a
  change ((Polynomial.evalRingHom a).comp (line v)) H = (bind₁ f).toRingHom H
  have eq : (Polynomial.evalRingHom a).comp (line v) = (bind₁ f).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [line_C]
    · intro i
      simp [line_X, f]
  rw [eq]

private theorem bind₁_fixed_of_directional_zero {k : Type*} [Field k] [CharZero k]
    (v : Fin 2 → k) (H : Plane k) (h : directional v H = 0) (a : Plane k) :
    bind₁ (fun i => X i + C (v i) * a) H = H := by
  have hd : (line v H).derivative = 0 := by rw [derivative_line, h, map_zero]
  have hc : line v H = Polynomial.C ((line v H).coeff 0) := by
    apply AddMonoidAlgebra.ext
    ext n : 1
    change (line v H).coeff n = (Polynomial.C ((line v H).coeff 0)).coeff n
    cases n with
    | zero => simp
    | succ n =>
      have hcoeff := congrArg (fun p : Polynomial (Plane k) => p.coeff n) hd
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcoeff
      have hn : (n : Plane k) + 1 ≠ 0 := by
        intro he
        have hcast : ((n + 1 : ℕ) : k) = 0 := by
          have hk := congrArg (constantCoeff : Plane k →+* k) he
          simpa [Nat.cast_succ] using hk
        exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hcast
      rw [Polynomial.coeff_C_succ]
      exact (mul_eq_zero.mp hcoeff).resolve_right hn
  calc
    _ = (line v H).eval a := (eval_line v a H).symm
    _ = (line v H).eval 0 := by rw [hc, Polynomial.eval_C, Polynomial.eval_C]
    _ = H := by simpa [bind₁_X_left] using eval_line v 0 H

end RankOneNonlinearityProof

open RankOneNonlinearityProof in
private theorem sumFreeRankInverse : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (v : Fin 2 → k) (H : A),
    let F : Fin 2 → A := fun i => X i + MvPolynomial.C (v i) * H
    let G : Fin 2 → A := fun i => X i - MvPolynomial.C (v i) * H
    J (F 0) (F 1) = 1 →
    (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
      (fun i => MvPolynomial.bind₁ G (F i)) = X) := by
  classical
  intro k _ _ A X J v H F G h
  have hJ : J (F 0) (F 1) = 1 + directional v H := by
    simp [J, F, X, directional,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]
    ring
  have hz : directional v H = 0 := by
    calc
      directional v H = (1 + directional v H) - 1 := by ring
      _ = 0 := by rw [← hJ, h, sub_self]
  have hF : bind₁ F H = H := bind₁_fixed_of_directional_zero v H hz H
  have hG : bind₁ G H = H := by
    simpa [G, X, sub_eq_add_neg] using bind₁_fixed_of_directional_zero v H hz (-H)
  constructor
  · funext i
    change bind₁ F (X i - C (v i) * H) = X i
    rw [map_sub, map_mul, bind₁_X_right, bind₁_C_right, hF]
    exact add_sub_cancel_right _ _
  · funext i
    change bind₁ G (X i + C (v i) * H) = X i
    rw [map_add, map_mul, bind₁_X_right, bind₁_C_right, hG]
    exact sub_add_cancel _ _

namespace SumFreeProof

open MvPolynomial

private abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k

variable {k : Type*} [Field k]

private noncomputable def jac (P Q : A k) : A k :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

private theorem degree_drop (P : A k) (i : Fin 2) (hn : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  classical
  have bound (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i P).support) : s.degree < P.totalDegree := by
    rw [mem_support_iff, coeff_pderiv] at hs
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hs))
    change (s + Finsupp.single i 1).degree ≤ P.totalDegree at h
    simpa using h
  obtain ⟨s, hs⟩ := support_nonempty.mpr hn
  exact (Finset.sup_lt_iff (Nat.zero_lt_of_lt (bound s hs))).mpr bound

private theorem zero_of_dvd_diff (P : A k) (i : Fin 2) (h : P ∣ pderiv i P) :
    pderiv i P = 0 := by
  by_contra hn
  exact (degree_drop P i hn).not_ge (totalDegree_le_of_dvd_of_isDomain h hn)

-- Coefficient argument adapted from PlanarJacobian.HomogeneousCommonPower, zhupengshao-star.
private theorem constant_of_partials [CharZero k] (P : A k)
    (hz : ∀ i, pderiv i P = 0) : P = C (constantCoeff P) := by
  classical
  ext s
  by_cases hs : s = 0
  · simp [hs, constantCoeff_eq]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
    change s i ≠ 0 at hi
    have h := coeff_pderiv (i := i) P (s - Finsupp.single i 1)
    rw [hz, Finsupp.sub_add_single_one_cancel hi] at h
    change (0 : k) = _ at h
    have aux (t : ℕ) : (t : k) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
    simp [coeff_C, (mul_eq_zero.mp h.symm).resolve_right (aux _), Ne.symm hs]

private theorem separate (S : Finset ℕ) (H : ℕ → Fin 2 → A k)
    (free : ∀ u ∈ S, ∀ v ∈ S, u + v ∉ S)
    (hom : ∀ s ∈ S, ∀ i, (H s i).IsHomogeneous (1+s)) :
    let N := fun i => ∑ s ∈ S, H s i
    jac (X 0 + N 0) (X 1 + N 1) = 1 →
    pderiv 0 (N 0) + pderiv 1 (N 1) = 0 ∧ jac (N 0) (N 1) = 0 := by
  classical
  intro N h
  let t := fun u => pderiv 0 (H u 0) + pderiv 1 (H u 1)
  let d := fun u v => jac (H u 0) (H v 1)
  have hd (s) (hs : s ∈ S) (i j : Fin 2) : (pderiv j (H s i)).IsHomogeneous s := by
    simpa [Nat.add_comm 1 s] using (hom s hs i).pderiv (i := j)
  have ht (s) (hs : s ∈ S) : (t s).IsHomogeneous s := (hd s hs 0 0).add (hd s hs 1 1)
  have hb (u) (hu : u ∈ S) (v) (hv : v ∈ S) : (d u v).IsHomogeneous (u+v) :=
    ((hd u hu 0 0).mul (hd v hv 1 1)).sub ((hd u hu 0 1).mul (hd v hv 1 0))
  have traceSum : pderiv 0 (N 0) + pderiv 1 (N 1) = ∑ u ∈ S, t u := by
    simp [N,t,map_sum,Finset.sum_add_distrib]
  have detSum : jac (N 0) (N 1) = ∑ u ∈ S, ∑ v ∈ S, d u v := by
    simp only [N,d,jac,map_sum,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_sub_distrib]
  have total : pderiv 0 (N 0) + pderiv 1 (N 1) + jac (N 0) (N 1) = 0 := by
    simp [jac, pderiv_X] at h
    unfold jac
    linear_combination h
  have eqn := total
  rw [traceSum, detSum] at eqn
  have each (s) (hs : s ∈ S) : t s = 0 := by
    have hcomp := congrArg (homogeneousComponent (σ := Fin 2) (R := k) s) eqn
    simp only [map_add, map_sum, map_zero] at hcomp
    have zer (u) (hu : u ∈ S) (v) (hv : v ∈ S) :
        homogeneousComponent s (d u v) = 0 := by
      have ne : s ≠ u + v := fun e => free u hu v hv (e ▸ hs)
      simp [homogeneousComponent_of_mem (hb u hu v hv), ne]
    have first : ∑ u ∈ S, homogeneousComponent s (t u) = t s := by
      rw [Finset.sum_eq_single s]
      · exact homogeneousComponent_eq_self (ht s hs)
      · intro u hu hne
        simp [homogeneousComponent_of_mem (ht u hu), Ne.symm hne]
      · exact fun hn => (hn hs).elim
    simpa [first, Finset.sum_congr rfl (fun u hu =>
      Finset.sum_eq_zero (fun v hv => zer u hu v hv))] using hcomp
  have z := traceSum.trans (Finset.sum_eq_zero each)
  exact ⟨z, by simpa [z] using total⟩

private theorem index_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private noncomputable def transport (b a P : A k) : A k :=
  b * pderiv 0 P + a * pderiv 1 P

private theorem drift_zero [CharZero k] (b a c P : A k)
    (hx : pderiv 0 b = c) (hy : pderiv 1 a = c)
    (hbx : pderiv 1 b = 0) (hay : pderiv 0 a = 0)
    (hd : transport b a P = 0) (hP : pderiv 1 P ≠ 0) : c = 0 := by
  by_contra hc
  have dc (i : Fin 2) : pderiv i c = 0 := by
    rcases index_cases i with rfl | rfl
    · rw [← hy, pderiv_comm, hay, map_zero]
    · rw [← hx, pderiv_comm, hbx, map_zero]
  have diff (i : Fin 2) (f : A k) :
      pderiv i (transport b a f) = transport b a (pderiv i f) + c * pderiv i f := by
    unfold transport
    simp only [map_add, pderiv_mul]
    rcases index_cases i with rfl | rfl
    · rw [hx, hay, pderiv_comm 0 1]
      ring
    · rw [hy, hbx, pderiv_comm 1 0]
      ring
  have descend (d : ℕ) (f : A k) (deg : f.totalDegree = d) (n : ℕ) (hn : 0 < n)
      (he : transport b a f + C (n : k) * (c * f) = 0) : f = 0 := by
    induction d using Nat.strong_induction_on generalizing f n with
    | ind d ih =>
      have zero (i : Fin 2) : pderiv i f = 0 := by
        by_contra hi
        have de := congrArg (pderiv i (R := k)) he
        simp only [map_add, diff, pderiv_mul, pderiv_C, dc, zero_mul, zero_add,
          map_zero] at de
        apply hi
        apply ih _ (deg ▸ degree_drop f i hi) _ rfl (n+1) (Nat.succ_pos _)
        simp only [Nat.cast_succ, map_add, map_one]
        linear_combination de
      simpa [transport, zero, hn.ne', hc] using he
  have e := congrArg (pderiv 1 (R := k)) hd
  rw [diff, map_zero] at e
  exact hP (descend _ _ rfl 1 (by decide) (by simpa using e))

private theorem constant_direction [CharZero k] (a b g P Q : A k)
    (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime a b)
    (px : pderiv 0 P = -(g*a)) (py : pderiv 1 P = g*b)
    (qy : pderiv 1 Q = g*a) (qx : b * pderiv 0 Q = -(g*a^2)) :
    (∀ i, pderiv i a = 0) ∧ (∀ i, pderiv i b = 0) := by
  have pe := pderiv_comm 0 1 P
  rw [py, px, pderiv_mul, map_neg, pderiv_mul] at pe
  have qe := congrArg (pderiv 1 (R := k)) qx
  rw [pderiv_mul, pderiv_comm 1 0, qy, pderiv_mul, map_neg, pderiv_mul,
    pderiv_pow] at qe
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at qe
  have burgers : b^2 * pderiv 0 a - a*b*pderiv 0 b + a*b*pderiv 1 a -
      a^2*pderiv 1 b = 0 := by
    apply (mul_left_cancel₀ hg)
    linear_combination b * qe - (pderiv 1 b) * qx - a*b*pe
  have da : a ∣ b * (b * pderiv 0 a) := by
    refine ⟨b*pderiv 0 b-b*pderiv 1 a+a*pderiv 1 b, ?_⟩
    linear_combination burgers
  have db : b ∣ a * (a * pderiv 1 b) := by
    refine ⟨b*pderiv 0 a-a*pderiv 0 b+a*pderiv 1 a, ?_⟩
    linear_combination -burgers
  have ax := zero_of_dvd_diff a 0 (cop.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_left da))
  have byz := zero_of_dvd_diff b 1 (cop.symm.dvd_of_dvd_mul_left (cop.symm.dvd_of_dvd_mul_left db))
  have dxy : pderiv 0 b = pderiv 1 a := by
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    rw [ax, byz] at burgers
    linear_combination -burgers
  have hd : transport b a P = 0 := by
    rw [transport, px, py]
    ring
  have bx := drift_zero b a _ P rfl dxy.symm byz ax hd (py ▸ mul_ne_zero hg hb)
  exact ⟨fun i => by rcases index_cases i with rfl | rfl <;> first | exact ax | exact dxy ▸ bx,
    fun i => by rcases index_cases i with rfl | rfl <;> first | exact bx | exact byz⟩

private theorem dependent [CharZero k] (P Q : A k)
    (pzero : constantCoeff P = 0) (qzero : constantCoeff Q = 0)
    (trace : pderiv 0 P + pderiv 1 Q = 0) (det : jac P Q = 0) :
    ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ C a * P + C b * Q = 0 := by
  classical
  have vanish (R : A k) (h : constantCoeff R = 0)
      (hx : pderiv 0 R = 0) (hy : pderiv 1 R = 0) : R = 0 := by
    simpa [h] using constant_of_partials R (fun i => by
      rcases index_cases i with rfl | rfl <;> assumption)
  unfold jac at det
  have dyQ : pderiv 1 Q = -pderiv 0 P := by linear_combination trace
  by_cases h : pderiv 0 P = 0
  · rw [h, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at det
    rcases det with hy | hx
    · exact ⟨1,0,Or.inl one_ne_zero, by simp [vanish P pzero h hy]⟩
    · exact ⟨0,1,Or.inr one_ne_zero, by simp [vanish Q qzero hx (by simp [dyQ,h])]⟩
  have hy : pderiv 1 P ≠ 0 := by
    intro he
    simp [he, dyQ, h] at det
  let _ := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid (A k)))
  obtain ⟨a,b,hxa,hyb,hu⟩ := extract_gcd (-pderiv 0 P) (pderiv 1 P)
  let g := GCDMonoid.gcd (-pderiv 0 P) (pderiv 1 P)
  change -pderiv 0 P = g * a at hxa
  change pderiv 1 P = g * b at hyb
  have hg : g ≠ 0 := fun he => hy (by simp [hyb, he])
  have hb : b ≠ 0 := fun he => hy (by simp [hyb, he])
  have ha : a ≠ 0 := fun he => h (by simpa [he] using hxa)
  have cop : IsRelPrime a b := fun _ ha' hb' => isUnit_of_dvd_unit (dvd_gcd ha' hb') hu
  have px : pderiv 0 P = -(g*a) := by linear_combination -hxa
  have qy := dyQ.trans hxa
  have qx : b * pderiv 0 Q = -(g*a^2) := by
    apply mul_left_cancel₀ hg
    rw [px,hyb,qy] at det
    linear_combination -det
  obtain ⟨da,db⟩ := constant_direction a b g P Q ha hb hg cop px hyb qy qx
  have ca := constant_of_partials a da
  have cb := constant_of_partials b db
  have diff (i : Fin 2) : pderiv i (a * P - b * Q) = 0 := by
    simp only [map_sub,pderiv_mul,da,db,zero_mul,zero_add]
    rcases index_cases i with rfl | rfl
    · rw [px,qx]
      ring
    · rw [hyb,qy]
      ring
  have rel := constant_of_partials (a*P-b*Q) diff
  simp [map_sub,map_mul,pzero,qzero] at rel
  refine ⟨constantCoeff a, -constantCoeff b, Or.inl (fun he => ha (by simpa [he] using ca)), ?_⟩
  rw [map_neg, ← ca, ← cb]
  linear_combination rel

private theorem representation (N : Fin 2 → A k) (a b : k)
    (hn : a ≠ 0 ∨ b ≠ 0) (rel : C a * N 0 + C b * N 1 = 0) :
    ∃ (v : Fin 2 → k) (T : A k), ∀ i, N i = C (v i) * T := by
  by_cases ha : a = 0
  · have hb := hn.resolve_left (not_not.mpr ha)
    have z : N 1 = 0 := by simpa [ha,hb] using rel
    refine ⟨![1,0], N 0, fun i => ?_⟩
    rcases index_cases i with rfl | rfl <;> simp [z]
  · refine ⟨![-(a⁻¹*b),1], N 1, fun i => ?_⟩
    rcases index_cases i with rfl | rfl
    · change N 0 = C (-(a⁻¹*b)) * N 1
      have hr : C a * N 0 = -(C b * N 1) := by linear_combination rel
      calc
        N 0 = C a⁻¹ * (C a * N 0) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
        _ = _ := by rw [hr,map_neg,map_mul]; ring
    · simp

end SumFreeProof

open SumFreeProof MvPolynomial in
theorem Conjectures.PlanarJacobian.SumFreeLayerInverse : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (S : Finset ℕ) (H : ℕ → Fin 2 → A),
    (∀ s ∈ S, 0 < s) → (∀ u ∈ S, ∀ v ∈ S, u + v ∉ S) →
    (∀ s ∈ S, ∀ i, (H s i).IsHomogeneous (1+s)) →
    let N : Fin 2 → A := fun i => ∑ s ∈ S, H s i
    let F : Fin 2 → A := fun i => X i + N i
    let G : Fin 2 → A := fun i => X i - N i
    J (F 0) (F 1) = 1 →
      (∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ MvPolynomial.C a * N 0 + MvPolynomial.C b * N 1 = 0) ∧
      (fun i => MvPolynomial.bind₁ F (G i)) = X ∧ (fun i => MvPolynomial.bind₁ G (F i)) = X) := by
  classical
  intro k _ _ A X J S H _ free hom N F G h
  obtain ⟨trace,det⟩ := separate S H free hom h
  have zero (i : Fin 2) : constantCoeff (N i) = 0 := by
    change constantCoeff (∑ s ∈ S, H s i) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    have hh := homogeneousComponent_of_mem (m := 0) (hom s hs i)
    simpa [Nat.succ_ne_zero, Nat.add_comm 1 s, constantCoeff_eq] using hh
  obtain ⟨a,b,hn,rel⟩ := dependent (N 0) (N 1) (zero 0) (zero 1) trace det
  refine ⟨⟨a,b,hn,rel⟩, ?_⟩
  obtain ⟨v,T,rep⟩ := representation N a b hn rel
  have f : F = fun i => MvPolynomial.X i + C (v i) * T := funext fun i => by
    change MvPolynomial.X i + N i = _
    rw [rep]
  have g : G = fun i => MvPolynomial.X i - C (v i) * T := funext fun i => by
    change MvPolynomial.X i - N i = _
    rw [rep]
  rw [f] at h
  rw [f,g]
  exact sumFreeRankInverse k v T h
