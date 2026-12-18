import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BandOp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.PiTopology
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Window

namespace FullMoment.Affine
open Polynomial Finset Filter Dwork
open scoped Classical PowerSeries.WithPiTopology
noncomputable section
def PlainHorizontal {I : Type} [Fintype I] {D : Polynomial K} (hd : Mono D)
    (m : ℕ) (A : I → I → Polynomial K) (v : UVCore I D → K) : Prop :=
  ∀ (i : I) (r : Fin D.natDegree) (z : ℤ),
    plainPoly hd (D^m) (plainT hd v) ((i,r),z) =
      ∑ j, plainPoly hd (A i j) v ((j,r),z)

namespace GermExpansion

open FullMoment.Kummer
abbrev S := PowerSeries K

def Bounded (s : S) (L : ℝ) := ∀ i, ‖PowerSeries.coeff i s‖ ≤ L

lemma Bounded.mul {s t : S} {L : ℝ} (hs : Bounded s 1) (ht : Bounded t L) :
    Bounded (s*t) L := by
  intro n
  rw [PowerSeries.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (ht 0))
  intro p _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hs _)).trans (ht _)

lemma Bounded.pow {s : S} (hs : Bounded s 1) (n : ℕ) : Bounded (s^n) 1 := by
  induction n with
  | zero => intro i; rw [pow_zero, PowerSeries.coeff_one]; split <;> simp
  | succ n ih => rw [pow_succ]; exact ih.mul hs

lemma Bounded.inverse {u : Sˣ} (hu : Bounded (u:S) 1)
    (hc : ‖PowerSeries.coeff 0 (u:S)‖ = 1) : Bounded ((u⁻¹:Sˣ):S) 1 := by
  intro n
  let k := n+1
  let P := PowerSeries.trunc k (u:S)
  let Q := PowerSeries.trunc k ((u⁻¹:Sˣ):S)
  have hp : Bound P 1 := by
    intro i
    unfold P
    rw [PowerSeries.coeff_trunc]
    split
    · exact hu i
    simp
  have hp0 : ‖P.coeff 0‖ = 1 := by
    unfold P
    rw [PowerSeries.coeff_trunc,ite_eq_left (show 0 < k by unfold k; omega)]
    exact hc
  have he : PowerSeries.trunc k ((P:S)*(Q:S)) = PowerSeries.trunc k (1:S) := by
    unfold P Q
    rw [PowerSeries.trunc_trunc_mul_trunc,Units.mul_inv]
  have hq : Jet (P*Q) k 1 := by
    intro i hi
    have hx := congrArg (fun p : Polynomial K => p.coeff i) he
    simp only [PowerSeries.coeff_trunc,ite_eq_left hi,← Polynomial.coe_mul,Polynomial.coeff_coe] at hx
    rw [hx,PowerSeries.coeff_one]
    split <;> simp
  have hh := hq.cancel_unit hp hp0 n (Nat.lt_succ_self n)
  unfold Q at hh
  rwa [PowerSeries.coeff_trunc,ite_eq_left (Nat.lt_succ_self n)] at hh

structure Center (D : Polynomial K) where
  c : K
  norm : ‖c‖ ≤ 1
  normD : ‖D.eval c‖ = 1

variable {D : Polynomial K} (o : Center D)

def expandAt (p : Polynomial K) : S := (taylor o.c p : S)

lemma expand_norm (p : Polynomial K) {L : ℝ} (hp : Bound p L) :
    Bounded (expandAt o p) L := by
  intro i
  rw [expandAt,Polynomial.coeff_coe]
  exact hp.translate o.norm i

lemma expand_mul (p q : Polynomial K) :
    expandAt o (p*q) = expandAt o p * expandAt o q := by
  rw [expandAt,taylor_mul,Polynomial.coe_mul]
  rfl

lemma expand_pow (p : Polynomial K) (n : ℕ) :
    expandAt o (p^n) = expandAt o p ^ n := by
  rw [expandAt,taylor_pow,Polynomial.coe_pow]
  rfl

lemma expand_deriv (p : Polynomial K) :
    PowerSeries.derivative (expandAt o p) = expandAt o (derivative p) := by
  rw [expandAt, PowerSeries.derivative_coe, expandAt,taylor_derivative]

lemma expand_coeff_zero : ‖PowerSeries.coeff 0 (expandAt o D)‖ = 1 := by
  rw [expandAt, Polynomial.coeff_coe,taylor_coeff_zero]
  exact o.normD

lemma expand_unit : IsUnit (expandAt o D) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero, ← PowerSeries.coeff_zero_eq_constantCoeff]
  exact norm_pos_iff.mp ((expand_coeff_zero o).symm ▸ zero_lt_one)

def zterm (z : ℤ) : S := ((expand_unit o).unit ^ z : Sˣ)

lemma zterm_add (i j : ℤ) : zterm o (i+j) = zterm o i * zterm o j := by
  rw [zterm, zpow_add, Units.val_mul]
  rfl

lemma zterm_nat (n : ℕ) : zterm o (n:ℤ) = expandAt o D ^ n := by
  rw [zterm, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]

lemma zterm_one : zterm o 1 = expandAt o D := by simpa using zterm_nat o 1

lemma zterm_norm (hd : Mono D) (z : ℤ) : Bounded (zterm o z) 1 := by
  have h : Bounded (expandAt o D) 1 := expand_norm o _ hd.norm
  rcases le_total 0 z with hz | hz
  · rw [← Int.toNat_of_nonneg hz,zterm_nat]
    exact h.pow _
  rw [show z = -↑(-z).toNat by omega,zterm,zpow_neg,zpow_natCast,← inv_pow,Units.val_pow_eq_pow_val]
  exact (Bounded.inverse (u := (expand_unit o).unit) h (expand_coeff_zero o)).pow _

lemma zterm_succ (z : ℤ) : zterm o (z+1) = expandAt o D * zterm o z := by
  rw [add_comm, zterm_add,zterm_one]

lemma zterm_deriv (z : ℤ) :
    PowerSeries.derivative (zterm o z) =
      (z:K) • (zterm o (z-1) * expandAt o (derivative D)) := by
  let P (z : ℤ) := PowerSeries.derivative (zterm o z) =
    (z:K) • (zterm o (z-1) * expandAt o (derivative D))
  have step (n : ℤ) : P (n+1) ↔ P n := by
    unfold P
    rw [zterm_succ, Derivation.leibniz, smul_eq_mul,smul_eq_mul,
      expand_deriv,add_sub_cancel_right,Int.cast_add,Int.cast_one,add_smul,one_smul,add_left_inj]
    conv_rhs => rw [← (expand_unit o).mul_right_inj]
    simp only [mul_smul_comm,← mul_assoc,← zterm_succ,sub_add_cancel]
  show P z
  induction z using Int.induction_on with
  | zero => simp [P,zterm]
  | succ i hi => exact (step _).mpr hi
  | pred i hi => exact (step _).mp (by rwa [sub_add_cancel])

lemma abs_proper : Tendsto Int.natAbs cofinite atTop := by
  rw [tendsto_atTop]
  intro n
  apply eventually_cofinite.mpr
  refine (Set.finite_Icc (-(n:ℤ)) (n:ℤ)).subset ?_
  intro z hz
  change ¬ n ≤ z.natAbs at hz
  exact ⟨by omega,by omega⟩

variable {I : Type} {d : I → ℕ} {v w : UVCore I D → K} (hd : Mono D)

def lineSer (v : UVCore I D → K) (i : I) (r : Fin D.natDegree) : S :=
  ∑' z : ℤ, v ((i,r),z) • zterm o z

def asSer (v : UVCore I D → K) (i : I) : S :=
  ∑ r : Fin D.natDegree, expandAt o X^r.val * lineSer o v i r

include hd in
lemma line_sum (hv : OC (uvDeg d D) v) (i : I) (r : Fin D.natDegree) :
    HasSum (fun z : ℤ => v ((i,r),z) • zterm o z) (lineSer o v i r) := by
  refine Summable.hasSum ?_
  apply (PowerSeries.WithPiTopology.summable_iff_summable_coeff K).mpr
  intro n
  refine OC.summable ?_ abs_proper
  obtain ⟨ρ,C,hρ,hρ',hC,hv⟩ := hv
  refine ⟨ρ,C,hρ,hρ',hC,fun z => ?_⟩
  dsimp only
  rw [PowerSeries.coeff_smul,smul_eq_mul,norm_mul]
  refine ((mul_le_of_le_one_right (norm_nonneg _) (zterm_norm o hd z n)).trans
    (hv ((i,r),z))).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ'.le
    (show z.natAbs ≤ uvDeg d D ((i,r),z) from Nat.le_add_left _ _)) hC

include hd in
lemma line_add (hv : OC (uvDeg d D) v) (hw : OC (uvDeg d D) w) (i : I)
    (r : Fin D.natDegree) :
    lineSer o (v+w) i r = lineSer o v i r + lineSer o w i r := by
  apply (line_sum o hd (hv.add hw) i r).unique
  simp only [add_smul]
  exact (line_sum o hd hv i r).add (line_sum o hd hw i r)

include hd in
lemma asSer_add (hv : OC (uvDeg d D) v) (hw : OC (uvDeg d D) w) (i : I) :
    asSer o (v+w) i = asSer o v i + asSer o w i := by
  simp only [asSer,line_add o hd hv hw, mul_add, sum_add_distrib]

lemma line_smul (c : K) (v : UVCore I D → K) (i : I) (r : Fin D.natDegree) :
    lineSer o (c • v) i r = c • lineSer o v i r := by
  simp only [lineSer,Pi.smul_apply,smul_eq_mul,mul_smul]
  rw [tsum_const_smul'']

lemma asSer_smul (c : K) (v : UVCore I D → K) (i : I) :
    asSer o (c • v) i = c • asSer o v i := by
  simp only [asSer,line_smul,mul_smul_comm,smul_sum]

lemma line_zero (i : I) (r : Fin D.natDegree) : lineSer o 0 i r = 0 := by simp [lineSer]

lemma asSer_zero (i : I) : asSer o 0 i = 0 := by simp [asSer,line_zero]

open FullMoment.Forms.Koszul

lemma oc_sum {J : Type} (s : Finset J) (u : J → UVCore I D → K)
    (h : ∀ j ∈ s, OC (uvDeg d D) (u j)) : OC (uvDeg d D) (∑ j ∈ s, u j) :=
  (oc (uvDeg d D)).sum_mem h

include hd in
lemma asSer_sum {J : Type} (s : Finset J) (u : J → UVCore I D → K)
    (h : ∀ j ∈ s, OC (uvDeg d D) (u j)) (i : I) :
    asSer o (∑ j ∈ s, u j) i = ∑ j ∈ s, asSer o (u j) i := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,asSer_zero]
  | @insert j s hj ih =>
    have hs : ∀ l ∈ s, OC (uvDeg d D) (u l) := fun l hl => h l (mem_insert_of_mem hl)
    rw [sum_insert hj, sum_insert hj, asSer_add o hd (h j (mem_insert_self _ _))
      (oc_sum s u hs), ih hs]

include hd in
lemma asSer_sub (hv : OC (uvDeg d D) v) (hw : OC (uvDeg d D) w) (i : I) :
    asSer o (v-w) i = asSer o v i - asSer o w i := by
  rw [sub_eq_add_neg, ← neg_one_smul K w, asSer_add o hd hv
    (show OC (uvDeg d D) ((-1:K) • w) from hw.const _), asSer_smul, neg_one_smul, sub_eq_add_neg]

lemma line_part (v : UVCore I D → K) (i : I) (r s t : Fin D.natDegree) :
    lineSer o (plainPart D r s v) i t =
      if t = r then lineSer o v i s else 0 := by
  by_cases h : t = r <;> simp [lineSer,plainPart,h]

lemma asSer_part (v : UVCore I D → K) (i : I) (r s : Fin D.natDegree) :
    asSer o (plainPart D r s v) i = expandAt o X ^ r.val * lineSer o v i s := by
  simp [asSer,line_part]

include hd in
lemma line_slide (hv : OC (uvDeg d D) v) (i : I) (r : Fin D.natDegree) (k : ℤ) :
    (∑' z : ℤ, v ((i,r),z-k) • zterm o z) = zterm o k * lineSer o v i r := by
  refine HasSum.tsum_eq ?_
  rw [← (Equiv.addRight k).hasSum_iff]
  simpa only [Equiv.coe_addRight,Function.comp_def,add_sub_cancel_right,zterm_add,mul_smul_comm,
    smul_mul_assoc,
    mul_comm (zterm o k)] using (line_sum o hd hv i r).mul_left (zterm o k)

include hd in
lemma asSer_shift (hv : OC (uvDeg d D) v) (i : I) :
    asSer o (plainShift D v) i = expandAt o D * asSer o v i := by
  rw [asSer,asSer,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_left_comm (expandAt o D), ← zterm_one, ← line_slide o hd hv]
  rfl

include hd in
lemma asSer_unshift (hv : OC (uvDeg d D) v) (i : I) :
    asSer o (plainUnshift D v) i = zterm o (-1) * asSer o v i := by
  rw [asSer,asSer,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_left_comm (zterm o (-1)), ← line_slide o hd hv]
  simp only [lineSer,plainUnshift,sub_neg_eq_add]

lemma expand_sum (p : Polynomial K) :
    expandAt o p = ∑ n ∈ Finset.range (p.natDegree+1), p.coeff n • expandAt o X^n := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [expandAt,map_sum,← Polynomial.coeToPowerSeries.ringHom_apply,map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply,taylor_mul,taylor_C,taylor_X_pow,Polynomial.C_mul',Polynomial.coe_smul,
    Polynomial.coe_pow,expandAt,taylor_X]

lemma expand_top (hd : Mono D) :
    expandAt o D = (∑ r : Fin D.natDegree, D.coeff r.val • expandAt o X^r.val) +
      expandAt o X^D.natDegree := by
  rw [expand_sum,sum_range_succ,hd.monic.coeff_natDegree,one_smul]
  exact congrArg (· + expandAt o X^D.natDegree)
    (Fin.sum_univ_eq_sum_range (fun i => D.coeff i • expandAt o X^i) D.natDegree).symm

lemma asSer_mulPart (hv : OC (uvDeg d D) v) (r : Fin D.natDegree) (i : I) :
    asSer o (plainMulPart hd r v) i =
      expandAt o X ^ (r.val+1) * lineSer o v i r := by
  unfold plainMulPart
  split
  · rw [asSer_part]
  · rename_i hr
    have h1 := (band_plainPart d D (firstFin hd) r).oc hv
    have h2 (s : Fin D.natDegree) (_ : s ∈ (univ : Finset (Fin D.natDegree))) :
        OC (uvDeg d D) (D.coeff s.val • plainPart D s r v) :=
      ((band_plainPart d D s r).oc hv).const _
    rw [asSer_sub o hd ((band_plainShift d D).oc h1) (oc_sum _ _ h2), asSer_shift o hd h1,
      asSer_part, asSer_sum o hd _ _ h2]
    simp only [firstFin,pow_zero,one_mul,asSer_smul,asSer_part]
    rw [show r.val+1 = D.natDegree by omega,expand_top o hd,add_mul,sum_mul]
    simp only [smul_mul_assoc]
    abel

lemma asSer_mul (hv : OC (uvDeg d D) v) (i : I) :
    asSer o (plainMulT hd v) i = expandAt o X * asSer o v i := by
  rw [plainMulT,asSer_sum o hd _ _ (fun j _ => (band_plainMulPart d hd j).oc hv)]
  conv_rhs => rw [asSer,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [asSer_mulPart o hd hv,pow_succ',mul_assoc]

lemma asSer_iter (hv : OC (uvDeg d D) v) (i : I) (n : ℕ) :
    asSer o ((plainMulT hd)^[n] v) i = expandAt o X^n * asSer o v i := by
  induction n with
  | zero => rw [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply',asSer_mul o hd (((band_plainMulT d hd).iter n).oc hv),
      ih,pow_succ',mul_assoc]

lemma oc_poly (p : Polynomial K) (hv : OC (uvDeg d D) v) :
    OC (uvDeg d D) (plainPoly hd p v) :=
  oc_sum _ _ (fun n _ => (((band_plainMulT d hd).iter n).oc hv).const _)

lemma asSer_poly (hv : OC (uvDeg d D) v) (p : Polynomial K) (i : I) :
    asSer o (plainPoly hd p v) i = expandAt o p * asSer o v i := by
  rw [plainPoly,asSer_sum o hd _ (fun n => p.coeff n • (plainMulT hd)^[n] v)
      (fun n _ => (((band_plainMulT d hd).iter n).oc hv).const _),
    expand_sum,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [asSer_smul,asSer_iter o hd hv,smul_mul_assoc]


end GermExpansion
end
end FullMoment.Affine

namespace FullMoment.Affine
open Polynomial Finset Filter Dwork
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace GermExpansion

open FullMoment.Kummer
variable {I : Type} {D : Polynomial K} {d : I → ℕ} (o : Center D) (hd : Mono D)
    {v : UVCore I D → K}

lemma oc_log (hv : OC (uvDeg d D) v) : OC (uvDeg d D) (plainLog D v) := by
  obtain ⟨ρ,C,hρ,hρ',hC,hv⟩ := hv
  refine ⟨ρ,C,hρ,hρ',hC,fun z => ?_⟩
  rw [plainLog, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_padicComplex_le_one z.2)).trans (hv z)

lemma oc_unshift (hv : OC (uvDeg d D) v) : OC (uvDeg d D) (plainUnshift D v) :=
  hv.select (e := uvDeg d D) (fun z => (z.1,z.2+1)) 1 (by intro z; simp only [uvDeg,laurentDeg]; omega)

lemma oc_lower (hv : OC (uvDeg d D) v) : OC (uvDeg d D) (plainLower D v) := by
  have h := BandOp.branch (d := uvDeg d D) (fun z => z.1.2.val+1 < D.natDegree)
    (fun z h => ((z.1.1,⟨z.1.2.val+1,h⟩),z.2)) (fun z => ((z.1.2.val+1:ℕ):K)) 1
    (fun z => IsUltrametricDist.norm_natCast_le_one K _)
    (by intro z h; simp only [uvDeg,laurentDeg,frontDeg]; omega)
  exact h.oc hv

lemma oc_deriv (hv : OC (uvDeg d D) v) : OC (uvDeg d D) (plainT hd v) :=
  (oc_lower hv).add (oc_unshift (oc_poly hd _ (oc_log hv)))

include hd in
lemma line_deriv (hv : OC (uvDeg d D) v) (i : I) (r : Fin D.natDegree) :
    PowerSeries.derivative (lineSer o v i r) =
      zterm o (-1) * lineSer o (plainLog D v) i r * expandAt o (derivative D) := by
  have h : HasSum (fun z : ℤ => PowerSeries.derivative (v ((i,r),z) • zterm o z))
      (PowerSeries.derivative (lineSer o v i r)) := by
    apply (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff K).mpr
    intro n
    simpa only [PowerSeries.coeff_derivative] using
      ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff K).mp
        (line_sum o hd hv i r) (n+1)).mul_right ((n:K)+1)
  refine h.unique ?_
  have hb := ((line_sum o hd (oc_log hv) i r).mul_left (zterm o (-1))).mul_right
    (expandAt o (derivative D))
  refine hb.congr_fun (fun z => ?_)
  rw [plainLog,Derivation.map_smul,zterm_deriv,smul_smul,mul_comm (z:K),mul_smul_comm,smul_mul_assoc,
    ← zterm_add,add_comm (-1),← sub_eq_add_neg]

lemma line_lower (v : UVCore I D → K) (i : I) (r : Fin D.natDegree) :
    lineSer o (plainLower D v) i r = if h : r.val+1 < D.natDegree then
      ((r.val+1:ℕ):K) • lineSer o v i ⟨r.val+1,h⟩ else 0 := by
  by_cases h : r.val+1 < D.natDegree
  · simp only [lineSer,plainLower,dite_eq_left h,mul_smul]
    rw [tsum_const_smul'']
  simp [lineSer,plainLower,h]

lemma expand_deriv_power (n : ℕ) :
    PowerSeries.derivative (expandAt o X ^ (n+1)) = ((n+1:ℕ):K) • (expandAt o X^n) := by
  rw [← expand_pow,expand_deriv,derivative_X_pow,Nat.add_sub_cancel,Polynomial.C_mul']
  rw [expandAt,map_smul,Polynomial.coe_smul,← expand_pow]
  rfl

lemma lower_sum {e : ℕ} (f g : Fin e → S)
    (h0 : ∀ i, i.val+1 ≥ e → f i = 0) (h1 : ∀ i, i.val = 0 → g i = 0)
    (h : ∀ i : Fin e, ∀ hi : i.val+1 < e, f i = g ⟨i.val+1,hi⟩) :
    ∑ i, f i = ∑ i, g i := by
  rw [← sum_filter_of_ne (p := fun i => i.val+1 < e) (fun i _ hn =>
    lt_of_not_ge (fun he => hn (h0 i he))),
    ← sum_filter_of_ne (p := fun i => i.val ≠ 0) (fun i _ hn hi => hn (h1 i hi))]
  refine sum_bij (fun i hi => (⟨i.val+1,(mem_filter.mp hi).2⟩ : Fin e))
    (fun i _ => mem_filter.mpr ⟨mem_univ _,by simp⟩) ?_ ?_ (fun i hi => h i _)
  · intro i hi j hj hij
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val hij))
  · intro j hj
    have hj' : j.val ≠ 0 := (mem_filter.mp hj).2
    refine ⟨⟨j.val-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,Fin.ext ?_⟩ <;> simp <;> omega

lemma asSer_lower (v : UVCore I D → K) (i : I) :
    asSer o (plainLower D v) i =
      ∑ r : Fin D.natDegree, PowerSeries.derivative (expandAt o X ^ r.val) * lineSer o v i r := by
  apply lower_sum
  · intro r hr
    rw [line_lower, dite_eq_right (not_lt.mpr hr), mul_zero]
  · intro r hr
    rw [hr,pow_zero, PowerSeries.derivative_one, zero_mul]
  · intro r hr
    simp only [line_lower,dite_eq_left hr, expand_deriv_power,mul_smul_comm,smul_mul_assoc]

lemma asSer_derivative (hv : OC (uvDeg d D) v) (i : I) :
    asSer o (plainT hd v) i = PowerSeries.derivative (asSer o v i) := by
  have h := oc_poly hd (derivative D) (oc_log hv)
  rw [plainT,asSer_add o hd (oc_lower hv) (oc_unshift h),asSer_lower,asSer_unshift o hd h,
    asSer_poly o hd (oc_log hv)]
  rw [asSer, asSer, map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, line_deriv o hd hv, mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  ring


end GermExpansion
end
end FullMoment.Affine

namespace FullMoment.Affine
open Polynomial Finset Filter Dwork
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace GermExpansion
open FullMoment.Kummer
variable {I : Type} {D : Polynomial K} {d : I → ℕ} (o : Center D) (hd : Mono D)
    {v : UVCore I D → K} {L : ℝ}

include hd in
lemma line_norm (hv : OC (uvDeg d D) v) (i : I) (r : Fin D.natDegree)
    (hl : 0 ≤ L) (h : ∀ z, ‖v ((i,r),z)‖ ≤ L) : Bounded (lineSer o v i r) L := by
  intro n
  rw [← ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff K).mp
    (line_sum o hd hv i r) n).tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hl
  intro z
  rw [PowerSeries.coeff_smul,smul_eq_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (zterm_norm o hd z n)).trans (h z)

include hd in
lemma asSer_norm (hv : OC (uvDeg d D) v) (i : I)
    (hl : 0 ≤ L) (h : ∀ r z, ‖v ((i,r),z)‖ ≤ L) : Bounded (asSer o v i) L := by
  intro n
  rw [asSer,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hl
  exact fun r _ => ((expand_norm o X Bound.var).pow r.val).mul
    (line_norm o hd hv i r hl (h r)) n

abbrev PairIndex (D : Polynomial K) := Fin D.natDegree × ℤ

def ip (D : Polynomial K) (i : I) (p : PairIndex D) : UVCore I D := ((i,p.1),p.2)

def atom (i : I) (p : PairIndex D) (c : K) : UVCore I D → K := Pi.single (ip D i p) c

lemma atom_oc (d : I → ℕ) (i : I) (p : PairIndex D) (c : K) :
    OC (uvDeg d D) (atom i p c) := by
  let R := (1/2:ℝ)^(uvDeg d D (ip D i p))
  have hr : 0 < R := by unfold R; positivity
  refine ⟨1/2,‖c‖/R,by norm_num,by norm_num,by positivity,fun z => ?_⟩
  by_cases hz : z = ip D i p
  · subst z
    rw [atom,Pi.single_eq_same]
    exact le_of_eq (div_mul_cancel₀ _ hr.ne').symm
  rw [atom,Pi.single_eq_of_ne hz, norm_zero]
  positivity

lemma asSer_atom (i : I) (p : PairIndex D) (c : K) :
    asSer o (atom i p c) i = c • (expandAt o X^p.1.val * zterm o p.2) := by
  rw [asSer,sum_eq_single_of_mem p.1 (mem_univ _)]
  · rw [lineSer,tsum_eq_single p.2,atom,ip,Pi.single_eq_same,mul_smul_comm]
    intro z hz
    rw [atom,Pi.single_eq_of_ne (by simp [ip,hz]),zero_smul]
  · intro r _ hr
    have h0 : lineSer o (atom i p c) i r = 0 := by
      rw [lineSer]
      refine Eq.trans (tsum_congr (g := fun _ => 0) (fun z => ?_)) (by simp)
      rw [atom,Pi.single_eq_of_ne (by simp [ip,hr]),zero_smul]
    rw [h0,mul_zero]

lemma large_finite (hv : OC (uvDeg d D) v) (i : I) (hl : 0 < L) :
    ∃ N : ℕ, ∃ s : Finset (PairIndex D),
      (∀ p, p ∈ s ↔ L < ‖v (ip D i p)‖) ∧ ∀ p ∈ s, 0 ≤ p.2 + (N:ℤ) := by
  obtain ⟨ρ,C,hρ,hρ',hC,hv⟩ := hv
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').const_mul C
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hl)).exists
  let s : Finset (PairIndex D) := univ ×ˢ Finset.Icc (-(N:ℤ)) (N:ℤ)
  refine ⟨N,s.filter (fun p => L < ‖v (ip D i p)‖),?_,?_⟩
  · intro p
    rw [mem_filter]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    have hc : p.2.natAbs < N := by
      by_contra hn
      have hd : N ≤ uvDeg d D (ip D i p) := (le_of_not_gt hn).trans (Nat.le_add_left _ _)
      exact h.not_ge (((hv _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ'.le hd) hC)).trans hN.le)
    exact mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · intro p hp
    have h := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).2).1
    omega

def shifted (D : Polynomial K) (N : ℕ) (p : PairIndex D) : Polynomial K :=
  X^p.1.val * D^(p.2+(N:ℤ)).toNat

include hd in
lemma shifted_monic (N : ℕ) (p : PairIndex D) : (shifted D N p).Monic :=
  (monic_X_pow _).mul (hd.monic.pow _)

include hd in
lemma shifted_deg (N : ℕ) (p : PairIndex D) :
    (shifted D N p).natDegree = p.1.val + (p.2+(N:ℤ)).toNat * D.natDegree := by
  rw [shifted,(monic_X_pow _).natDegree_mul (hd.monic.pow _), natDegree_X_pow, natDegree_pow]

include hd in
lemma shifted_inj {N : ℕ} {p q : PairIndex D} (hp : 0 ≤ p.2+(N:ℤ)) (hq : 0 ≤ q.2+(N:ℤ))
    (he : (shifted D N p).natDegree = (shifted D N q).natDegree) : p = q := by
  rw [shifted_deg hd,shifted_deg hd] at he
  have hr : p.1.val = q.1.val := by
    have hh := congrArg (· % D.natDegree) he
    rwa [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt p.1.isLt,
      Nat.mod_eq_of_lt q.1.isLt] at hh
  rw [hr] at he
  have hu := Nat.eq_of_mul_eq_mul_right hd.pos (Nat.add_left_cancel he)
  exact Prod.ext (Fin.ext hr) (by omega)

include hd in
lemma shifted_dominant {N : ℕ} (s : Finset (PairIndex D)) (hs : s.Nonempty)
    (hn : ∀ p ∈ s, 0 ≤ p.2 + (N:ℤ))
    (w : PairIndex D → K) (hl : ∀ p ∈ s, L < ‖w p‖) :
    ¬ Bound (∑ p ∈ s, w p • shifted D N p) L := by
  obtain ⟨p,hp,hmax⟩ := exists_max_image s (fun p => (shifted D N p).natDegree) hs
  let m := (shifted D N p).natDegree
  intro h
  have hh := h m
  have he : (∑ p ∈ s, w p • shifted D N p).coeff m =
      ∑ p ∈ s, (w p • shifted D N p).coeff m :=
    map_sum (lcoeff K m) (fun p => w p • shifted D N p) s
  rw [he,sum_eq_single_of_mem p hp] at hh
  · rw [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,
      (shifted_monic hd N p).coeff_natDegree,mul_one] at hh
    exact (hl p hp).not_ge hh
  · intro q hq hne
    have hqm : (shifted D N q).natDegree < m := lt_of_le_of_ne (hmax q hq)
      (fun he => hne (shifted_inj hd (hn q hq) (hn p hp) he))
    rw [AddMonoidAlgebra.coeff_smul_apply,coeff_eq_zero_of_natDegree_lt hqm,smul_zero]

lemma shifted_expand (N : ℕ) (p : PairIndex D) (hp : 0 ≤ p.2+(N:ℤ)) :
    expandAt o (shifted D N p) = expandAt o D^N * (expandAt o X^p.1.val * zterm o p.2) := by
  rw [shifted,expand_mul, expand_pow,expand_pow, ← zterm_nat o (p.2+(N:ℤ)).toNat, Int.toNat_of_nonneg hp,
    zterm_add, zterm_nat]
  ring

lemma expand_finite {J : Type} (s : Finset J) (w : J → K) (f : J → Polynomial K) :
    expandAt o (∑ j ∈ s, w j • f j) = ∑ j ∈ s, w j • expandAt o (f j) := by
  rw [expandAt,map_sum,← Polynomial.coeToPowerSeries.ringHom_apply,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply,map_smul,Polynomial.coe_smul]
  rfl

lemma expand_cancel (p : Polynomial K) (h : Bounded (expandAt o p) L) :
    Bound p L := by
  have ht : Bound (taylor o.c p) L := fun i => by
    simpa only [expandAt,Polynomial.coeff_coe] using h i
  have hf := ht.translate (show ‖-o.c‖ ≤ 1 by rw [norm_neg]; exact o.norm)
  rwa [taylor_taylor,neg_add_cancel,taylor_zero] at hf

include hd in
theorem asSer_injective (hv : OC (uvDeg d D) v) (h : ∀ i, asSer o v i = 0) : v = 0 := by
  funext z
  obtain ⟨⟨i,r⟩,k⟩ := z
  change v ((i,r),k) = 0
  by_contra hn
  let L := ‖v ((i,r),k)‖ / 2
  have hh := norm_pos_iff.mpr hn
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨N,s,hs,hN⟩ := large_finite hv i hl
  have hne : s.Nonempty := ⟨(r,k),(hs _).mpr (half_lt_self hh)⟩
  let w := fun p : PairIndex D => v (ip D i p)
  let f := fun p : PairIndex D => atom i p (w p)
  let u := ∑ p ∈ s, f p
  have hu : OC (uvDeg d D) u := oc_sum s f (fun p _ => atom_oc d i p _)
  have hsmall (r' : Fin D.natDegree) (k' : ℤ) :
      ‖(u-v) ((i,r'),k')‖ ≤ L := by
    let p : PairIndex D := (r',k')
    have he : u ((i,r'),k') = if p ∈ s then w p else 0 := by
      unfold u
      rw [Finset.sum_apply, ← Finset.sum_ite_eq' s p w]
      refine sum_congr rfl fun q _ => ?_
      by_cases heq : q = p
      · subst q
        simp [f,atom,ip,p]
      · rw [ite_eq_right heq, show f q ((i,r'),k') = 0 from Pi.single_eq_of_ne ?_ _]
        intro eq
        exact heq (Prod.ext (congrArg (fun z : UVCore I D => z.1.2) eq.symm)
          (congrArg (fun z : UVCore I D => z.2) eq.symm))
    rw [Pi.sub_apply,he]
    split
    · change ‖v ((i,r'),k') - v ((i,r'),k')‖ ≤ L
      rw [sub_self,norm_zero]
      exact hl.le
    · rename_i hp
      rw [zero_sub,norm_neg]
      exact le_of_not_gt (fun h => hp ((hs p).mpr h))
  have hm := asSer_norm o hd (show OC (uvDeg d D) (u-v) from hu.sub hv) i hl.le hsmall
  rw [asSer_sub o hd hu hv,h i,sub_zero] at hm
  apply shifted_dominant hd s hne hN w (fun p hp => (hs p).mp hp)
  apply expand_cancel o
  rw [expand_finite]
  have ha : asSer o u i = ∑ p ∈ s, w p • (expandAt o X^p.1.val * zterm o p.2) := by
    unfold u
    rw [asSer_sum o hd s f (fun p _ => atom_oc d i p _)]
    exact sum_congr rfl fun p _ => asSer_atom o i p _
  have hb := ((expand_norm o D hd.norm).pow N).mul hm
  rw [ha,mul_sum] at hb
  refine Eq.mp (congrArg (fun g => Bounded g L) ?_) hb
  exact sum_congr rfl (fun p hp => by rw [shifted_expand o N p (hN p hp), mul_smul_comm])


end GermExpansion
end
end FullMoment.Affine
