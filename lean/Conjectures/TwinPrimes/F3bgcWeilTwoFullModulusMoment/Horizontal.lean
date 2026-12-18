import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Taylor
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.ExactX
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Window
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.PiTopology
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SignedSurface
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.ActionX

namespace FullMoment.Affine
open Polynomial Finset Filter Dwork
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace GermExpansion

open FullMoment.Kummer
variable {I : Type} {D : Polynomial K} {d : I → ℕ} (o : Center D) (hd : Mono D)
    {v : UVCore I D → K}

open FullMoment.Forms.Koszul

include hd in
lemma center_exists : Nonempty (Center D) := by
  obtain ⟨x,hx⟩ := (teich_bound D).exists
  have h := hx D.natDegree
  rw [hd.monic.coeff_natDegree,norm_one] at h
  have ht := norm_teichLift_le_one (p := 3) x
  exact ⟨⟨teichLift 3 x,ht,le_antisymm (Bound.eval_le hd.norm ht) h⟩⟩

include hd in
lemma asSer_components [Fintype I] (hv : OC (uvDeg d D) v)
    (w : I → UVCore I D → K) (hw : ∀ j, OC (uvDeg d D) (w j)) (i : I)
    (he : ∀ r z, v ((i,r),z) = ∑ j, w j ((j,r),z)) :
    asSer o v i = ∑ j, asSer o (w j) j := by
  simp only [asSer]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_sum]
  apply congrArg (fun a => expandAt o X^r.val * a)
  apply (line_sum o hd hv i r).unique
  simp only [he,sum_smul]
  suffices h : ∀ s : Finset I, HasSum (fun z : ℤ => ∑ j ∈ s, w j ((j,r),z) • zterm o z)
      (∑ j ∈ s, lineSer o (w j) j r) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (line_sum o hd (hw j) j r).add ih

lemma horizontal_series [Fintype I] {m : ℕ} {A : I → I → Polynomial K}
    (hv : OC (uvDeg d D) v) (h : PlainHorizontal hd m A v) (i : I) :
    expandAt o (D^m) * PowerSeries.derivative (asSer o v i) =
      ∑ j, expandAt o (A i j) * asSer o v j := by
  have hh := asSer_components o hd (oc_poly hd (D^m) (oc_deriv hd hv))
    (fun j => plainPoly hd (A i j) v) (fun j => oc_poly hd _ hv) i (h i)
  rw [asSer_poly o hd (oc_deriv hd hv),asSer_derivative o hd hv] at hh
  exact hh.trans (sum_congr rfl (fun j _ => asSer_poly o hd hv (A i j) j))

lemma coeff_mul_right (f g : S) (n : ℕ) (h : ∀ j < n, PowerSeries.coeff j g = 0) :
    PowerSeries.coeff n (f*g) = PowerSeries.coeff 0 f * PowerSeries.coeff n g := by
  rw [PowerSeries.coeff_mul,sum_eq_single_of_mem (0,n) (by simp)]
  intro p hp hne
  have := mem_antidiagonal.mp hp
  have hl : p.2 < n := by
    by_contra hh
    exact hne (Prod.ext (by simp; omega) (by simp; omega))
  rw [h p.2 hl,mul_zero]

lemma horizontal_zero [Fintype I] {m : ℕ} {A : I → I → Polynomial K}
    (hv : OC (uvDeg d D) v) (h : PlainHorizontal hd m A v)
    (h0 : ∀ i, PowerSeries.coeff 0 (asSer o v i) = 0) : v = 0 := by
  have hu : PowerSeries.coeff 0 (expandAt o (D^m)) ≠ 0 := by
    rw [expand_pow,PowerSeries.coeff_zero_eq_constantCoeff]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp ((expand_unit o).pow m)).ne_zero
  have hz (n : ℕ) : ∀ i, PowerSeries.coeff n (asSer o v i) = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i
      cases n with
      | zero => exact h0 i
      | succ n =>
        have hh := congrArg (PowerSeries.coeff n) (horizontal_series o hd hv h i)
        have hl : ∀ j < n, PowerSeries.coeff j (PowerSeries.derivative (asSer o v i)) = 0 := by
          intro j hj
          rw [PowerSeries.coeff_derivative,ih (j+1) (by omega) i,zero_mul]
        rw [map_sum,coeff_mul_right _ _ n hl,PowerSeries.coeff_derivative] at hh
        have hr : (∑ j, PowerSeries.coeff n (expandAt o (A i j) * asSer o v j)) = 0 := by
          refine sum_eq_zero fun j _ => ?_
          rw [coeff_mul_right _ _ n (fun t ht => ih t (by omega) j),ih n (by omega) j,mul_zero]
        exact (mul_eq_zero.mp ((mul_eq_zero.mp (hh.trans hr)).resolve_left hu)).resolve_right
          (by exact_mod_cast Nat.succ_ne_zero n)
  apply asSer_injective o hd hv
  exact fun i => PowerSeries.ext fun n => (hz n i).trans (map_zero _).symm

def evalLinear (d : I → ℕ) (hd : Mono D) :
    ↥(oc (uvDeg d D)) →ₗ[K] (I → K) where
  toFun f i := PowerSeries.coeff 0 (asSer o f.val i)
  map_add' f g := by
    funext i
    change PowerSeries.coeff 0 (asSer o (f.val+g.val) i) = _
    rw [asSer_add o hd (show OC (uvDeg d D) f.val from f.property) g.property,map_add]
    rfl
  map_smul' c f := by
    funext i
    change PowerSeries.coeff 0 (asSer o (c • f.val) i) = _
    rw [asSer_smul,PowerSeries.coeff_smul]
    rfl

end GermExpansion

open GermExpansion

theorem plain_horizontal_inj {I : Type} [Fintype I] {D : Polynomial K} (d : I → ℕ)
    (hd : Mono D) :
    ∃ J : (UVCore I D → K) →ₗ[K] (I → K), ∀ (m : ℕ) (A : I → I → Polynomial K)
      (v : UVCore I D → K), OC (uvDeg d D) v → PlainHorizontal hd m A v → J v = 0 → v = 0 := by
  obtain ⟨o⟩ := center_exists hd
  obtain ⟨J,hJ⟩ := (evalLinear o d hd).exists_extend
  refine ⟨J,fun m A v hv h hj => horizontal_zero o hd hv h ?_⟩
  have he := LinearMap.congr_fun hJ ⟨v,hv⟩
  change J v = fun i => PowerSeries.coeff 0 (asSer o v i) at he
  exact fun i => congrFun (he.symm.trans hj) i


end
end FullMoment.Affine

namespace FullMoment
open Polynomial Finset FullMoment.Germ FullMoment.Forms TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {ι I : Type} [Fintype ι] [Fintype I] {D : Polynomial K} {s : ℕ} {u : ι → Poly}

lemma expansion_exists (P : MvPolynomial I K) :
    ∃ (J : Type) (_ : Fintype J) (a : J → K) (W : J → Index I), phaseForm a W = P := by
  refine ⟨↥P.support,inferInstance,fun j => P.coeff j.val,extraIndices P,?_⟩
  have h : P = ∑ j : ↥P.support, MvPolynomial.monomial j.val (P.coeff j.val) := by
    rw [← Finset.attach_eq_univ,sum_attach (f := fun m => MvPolynomial.monomial m (P.coeff m))]
    exact P.as_sum
  refine Eq.trans ?_ h.symm
  rw [phaseForm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [show Finsupp.equivFunOnFinite.symm (extraIndices P j) = j.val by ext; rfl]

def weightFor (u : ι → Poly) := (∑ i, (u i).natDegree) + 1

lemma good_for (u : ι → Poly) (he : 0 < Fintype.card ι) (hd : Affine.Mono D) :
    Slots.Good (liftUni ∘ u) D (weightFor u) := by
  refine Slots.Good.of_lift he hd (Nat.succ_pos _) (fun i => ?_)
  exact (single_le_sum (f:=fun j => (u j).natDegree) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans (Nat.le_succ _)

lemma good_x (hu : Function.Injective u) (he : 1 < Fintype.card ι)
    (hd : Affine.Mono D) (hs : Connection.CompatibleDen (biRoots (liftUni ∘ u)) D) :
    Affine.ExactX Affine.noDeg (biRoots (liftUni ∘ u))
      (good_for u (by omega) hd).deg hd := by
  have h := good_for u (by omega) hd
  exact Window.exact_X hu (by rw [Connection.roots_degree]; exact he) hd h.weight h.bound rfl hs
    (Window.finite_tail _)

theorem six_clear_lift (hs : 1 ≤ s) {b : Fin (2*s) → Poly} (hb : Function.Injective b)
    {P : Poly} (hp : P.Monic) (ht : 0 < P.natDegree)
    (hd : ∀ i l, i ≠ l → ∃ m : ℕ, b i - b l ∣ P^m) :
    ∃ e, sixClear b P (sixPolynomial b P 1) e := by
  have hd' := liftUni_mono hp ht
  have he : 1 < Fintype.card (Fin (2*s)) := by rw [Fintype.card_fin]; omega
  have h := good_for b (by omega) hd'
  have hx := good_x hb he hd' (Connection.compatible_lift hb (by omega) hd)
  let e := Fintype.equivFin (Fin 6)
  refine ⟨e,?_⟩
  unfold sixClear
  refine (h.six_embedding e ?_ hx).1
  rw [padTarget_form,sixPolynomial,one_smul,fullSixForm_eq]
  rfl

end
end FullMoment

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {e a b : ℕ}

def tBack (z : StdCore I e D) : Fin D.natDegree :=
  ⟨z.1.2.val-1,by have := z.1.2.isLt; omega⟩

lemma plainLower_atom (z : StdCore I e D) :
    plainLower D (Pi.single z 1) =
      (z.1.2.val:K) • Pi.single (tSlot z (tBack z) 0) 1 := by
  funext w
  by_cases hu : z.1.2.val = 0
  · simp only [plainLower,hu,Nat.cast_zero,zero_smul,Pi.zero_apply]
    split
    · rename_i h
      have hn : ((w.1.1,⟨w.1.2.val+1,h⟩),w.2) ≠ z := by
        intro h'
        have hh := congrArg (fun j : StdCore I e D => j.1.2.val) h'
        dsimp only at hh
        omega
      simp [hn]
    rfl
  by_cases hw : w = tSlot z (tBack z) 0
  · subst w
    have hh : (tBack z).val+1 = z.1.2.val := by simp only [tBack]; omega
    simp only [plainLower,tSlot,add_zero,dite_eq_left z.1.2.isLt,hh,Pi.smul_apply,Pi.single_eq_same,
      smul_eq_mul,mul_one]
  rw [Pi.smul_apply,Pi.single_eq_of_ne hw,smul_zero,plainLower]
  split
  · rename_i h
    have hn : ((w.1.1,⟨w.1.2.val+1,h⟩),w.2) ≠ z := by
      intro h'
      apply hw
      simp only [tSlot,tBack,Prod.ext_iff,Fin.ext_iff,add_zero] at *
      obtain ⟨⟨h1,h2⟩,h3⟩ := h'
      exact ⟨⟨h1,by omega⟩,h3⟩
    rw [Pi.single_eq_of_ne hn,mul_zero]
  rfl

lemma plainLog_atom (z : StdCore I e D) :
    plainLog D (Pi.single z 1) = (z.2:K) • Pi.single z 1 := by
  funext w
  by_cases hw : w = z
  · subst w; simp [plainLog]
  simp [plainLog,hw]

lemma plainUnshift_atom (z : StdCore I e D) :
    plainUnshift D (Pi.single z 1) = Pi.single (tSlot z z.1.2 (-1)) 1 := by
  funext w
  simp [plainUnshift,Pi.single_apply,tSlot,Prod.ext_iff,eq_sub_iff_add_eq,← sub_eq_add_neg,
    eq_sub_iff_add_eq]

lemma Rep.unshiftT {f : StdCore I G.natDegree D → K} {p : I → BiPoly}
    (hf : Rep G D a b f p) : Rep G D a (b+1) (plainUnshift D f) p := by
  refine hf.by_atoms (band_plainUnshift (outDeg (fun _ : I => 0) G.natDegree) D)
    id (fun _ _ => rfl) (fun _ _ => rfl) (fun z hz => ?_)
  have h : ready a (b+1) (tSlot z z.1.2 (-1)) := by simp only [ready,tSlot] at *; omega
  have ht : term G D a b z = term G D a (b+1) (tSlot z z.1.2 (-1)) := by
    simp only [term,tSlot,show z.2+(-1)+(((b+1:ℕ):ℤ)) = z.2+(b:ℤ) by omega]
  rw [plainUnshift_atom,ht]
  exact .atom _ h

def kovT (G : BiPoly) (D : RingT) (a b : ℕ) (p : BiPoly) :=
  C D * (G * dt p + halfShift a • (dt G * p)) -
    (b:K) • (C (derivative D) * (G * p))

lemma dt_add (p q : BiPoly) : dt (p+q) = dt p + dt q := by
  ext n
  simp only [dt_coeff,coeff_add,map_add]

lemma dt_smul_K (s : K) (p : BiPoly) : dt (s • p) = s • dt p := by
  rw [← cc_mul,dt_mul,dt_C,derivative_C,map_zero,zero_mul,zero_add,cc_mul]

lemma kovT_add (G : BiPoly) (D : RingT) (a b : ℕ) (p q : BiPoly) :
    kovT G D a b (p+q) = kovT G D a b p + kovT G D a b q := by
  simp only [kovT,dt_add,mul_add,smul_add]
  abel

lemma kovT_smul (G : BiPoly) (D : RingT) (a b : ℕ) (s : K) (p : BiPoly) :
    kovT G D a b (s • p) = s • kovT G D a b p := by
  simp only [kovT,dt_smul_K,mul_smul_comm,smul_sub]
  rw [smul_comm (halfShift a) s,smul_comm (b:K) s,← smul_add,mul_smul_comm]

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

variable {I : Type} {D : RingT} {a b : ℕ}

lemma kovT_logT (D : RingT) (s m : ℕ) :
    C D * dt (C (X^s * D^m)) =
    (s:K) • (C (X^(s-1) * D^(m+1)) : BiPoly) +
    (m:K) • (C (derivative D) * C (X^s * D^m) : BiPoly) := by
  rw [dt_C,derivative_mul,derivative_X_pow,derivative_pow]
  cases m with
  | zero =>
    simp only [← cc_mul,pow_zero,zero_add,Nat.cast_zero,map_zero,zero_mul,mul_zero,add_zero,
      pow_one,map_mul,map_natCast,map_one]
    ring
  | succ m =>
    simp only [← cc_mul,Nat.add_sub_cancel,pow_succ,map_mul,map_natCast,map_add]
    ring

lemma kovT_logG (G : BiPoly) (n : ℕ) :
    G * dt (G^n) = (n:K) • (dt G * G^n) := by
  rw [dt_pow,← cc_mul,cc]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ]
    ring

lemma kovT_power (G : BiPoly) (D : RingT) (r s m n a b : ℕ) :
    kovT G D a b (C (X^s * D^m) * X^r * G^n) =
      (s:K) • (C (X^(s-1) * D^(m+1)) * X^r * G^(n+1)) +
      ((m:K)-b) • (C (derivative D) * (C (X^s * D^m) * X^r * G^(n+1))) +
      ((n:K)+halfShift a) • (dt G * (C (X^s * D^(m+1)) * X^r * G^n)) := by
  have ht := kovT_logT D s m
  have hx := kovT_logG G n
  rw [kovT,dt_mul,dt_mul,dt_X_pow,mul_zero,add_zero,
    mul_add G (dt _ * _ * _),mul_left_comm G (C _ * _) (dt _),hx,
    mul_add (C D),mul_add (C D),mul_left_comm (C D) G,
    ← mul_assoc (C D) (dt _ * _) (G^n),← mul_assoc (C D) (dt _) _,
    ht,add_smul,sub_smul]
  simp only [← cc_mul,map_mul,pow_succ]
  ring

lemma kovT_term (G : BiPoly) (z : StdCore I G.natDegree D) (hz : ready a b z) :
    kovT G D (a+1) b (term G D a b z) =
      (z.1.2.val:K) • term G D (a+1) (b+1) (tSlot z (tBack z) 0) +
      (z.2:K) • (C (derivative D) * term G D (a+1) b z) +
      ((z.1.1.2:K)-1/2) •
        (dt G * term G D (a+1) (b+1) (xSlot z z.1.1.1.2 (-1))) := by
  have hn := hz.1
  have hm := hz.2
  have hx : ((z.1.1.2+(a:ℤ)).toNat:K) + halfShift (a+1) = (z.1.1.2:K)-1/2 := by
    have hh : ((z.1.1.2+(a:ℤ)).toNat:K) = (z.1.1.2:K)+(a:K) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hn,Int.cast_add,Int.cast_natCast]
    rw [hh,halfShift,Nat.cast_add,Nat.cast_one]
    ring
  have ht : ((z.2+(b:ℤ)).toNat:K) - b = (z.2:K) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hm,Int.cast_add,Int.cast_natCast,add_sub_cancel_right]
  have hx' : (z.1.1.2+(((a+1:ℕ):ℤ))).toNat = (z.1.1.2+(a:ℤ)).toNat+1 := by omega
  have ht' : (z.2+(((b+1:ℕ):ℤ))).toNat = (z.2+(b:ℤ)).toNat+1 := by omega
  have hs : z.1.1.2+(-1)+(((a+1:ℕ):ℤ)) = z.1.1.2+(a:ℤ) := by omega
  simp only [term,tSlot,tBack,xSlot,add_zero,kovT_power,hx,ht,hx',ht',hs]

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

variable {I : Type} {D : RingT} {G : BiPoly} {a b c N : ℕ}

namespace Rep

variable {f : StdCore I G.natDegree D → K} {p : I → BiPoly}

theorem standardDT (hf : Rep G D a b f p) (he : 0 < G.natDegree) (hd : Mono D)
    (hm : G.Monic) (hG : GoodPoly c N G) :
    Rep G D (a+1) (b+1) (Affine.standardDT G he hd f) (fun i => kovT G D (a+1) b (p i)) := by
  refine hf.by_atoms (band_standardDT (fun _ : I => 0) he hd hG)
    (kovT G D (a+1) b) (kovT_add G D _ _) (kovT_smul G D _ _) (fun z hz => ?_)
  rw [Affine.standardDT,plainT,plainLower_atom,plainLog_atom,stdLog_atom,kovT_term G z hz]
  have h1 : ready (a+1) (b+1) (tSlot z (tBack z) 0) := by
    simp only [ready,tSlot] at *
    omega
  have h2 : ready (a+1) b z := by
    simp only [ready] at *
    omega
  have h3 : ready (a+1) (b+1) (xSlot z z.1.1.1.2 (-1)) := by
    simp only [ready,xSlot] at *
    omega
  have h := (((Rep.atom _ h1).smul (z.1.2.val:K)).add
    (((Rep.atom _ h2).smul (z.2:K)).polyT hd (derivative D)).unshiftT).add
    (((Rep.atom _ h3).smul ((z.1.1.2:K)-1/2)).bi he hd hm hG (dt G))
  simp only [mul_smul_comm,single_prod,single_smul,
    show (tSlot z (tBack z) 0).1.1.1.1 = z.1.1.1.1 from rfl,
    show (xSlot z z.1.1.1.2 (-1)).1.1.1.1 = z.1.1.1.1 from rfl,single_add] at h
  exact h

end Rep
end
end FullMoment.Window
