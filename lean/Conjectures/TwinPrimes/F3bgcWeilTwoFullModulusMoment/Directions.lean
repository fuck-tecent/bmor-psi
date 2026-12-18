import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.FirstBlock
import Mathlib.Algebra.Polynomial.Degree.Support
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Arrange

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {c : ℕ} {π : K} {P : BiPoly}
variable {q q' : Laurent (Core I P.natDegree)}

lemma redBi_mul (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) (A B : BiPoly) :
    redBi π P he (A*B) q = redBi π P he A (redBi π P he B q) := by
  conv_lhs =>
    rw [redBi,biMul_mul,sourceYProj_bi hc he hp hP hπ ((hq.repY he hp hP hπ).biMul B)]
  rfl

lemma redBi_add (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) (A B : BiPoly) :
    redBi π P he (A+B) q = redBi π P he A q + redBi π P he B q := by
  unfold redBi
  have h := hq.repY he hp hP hπ
  rw [biMul_add,sourceYProj_add hc he hp hP hπ (h.biMul A) (h.biMul B)]

lemma redBi_plus (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q)
    (hq' : OC (laurentDeg (coreDeg d P.natDegree)) q') (A : BiPoly) :
    redBi π P he A (q+q') = redBi π P he A q + redBi π P he A q' := by
  obtain ⟨f,hf,rfl⟩ := sourceY_surj hc he hp hP hπ hq
  obtain ⟨g,hg,rfl⟩ := sourceY_surj hc he hp hP hπ hq'
  have hs : OC (srcDeg d c) (f+g) := hf.add hg
  rw [← sourceYProj_add hc he hp hP hπ hf hg,← sourceYProj_bi hc he hp hP hπ hs,
    biMul_plus,sourceYProj_add hc he hp hP hπ (hf.biMul A) (hg.biMul A),
    sourceYProj_bi hc he hp hP hπ hf,sourceYProj_bi hc he hp hP hπ hg]

lemma redBi_C (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) (A : Polynomial K) :
    redBi π P he (C A) q = outMul A q := by
  rw [redBi,biMul_C,sourceYProj_base hc he hp hP hπ (hq.repY he hp hP hπ),
    repY_proj hc he hp hP hπ hq]

lemma redBi_one (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) :
    redBi π P he 1 q = q := by
  have h : biMul 1 (repY π P he q) = repY π P he q := by
    rw [← map_one (C : Polynomial K →+* BiPoly),biMul_C,baseMul_one]
  rw [redBi,h,repY_proj hc he hp hP hπ hq]

lemma redBi_self (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) :
    redBi π P he P q = shiftG q := by
  rw [redBi,sourceYProj_self hc he hp hP hπ (hq.repY he hp hP hπ),
    repY_proj hc he hp hP hπ hq]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {c e : ℕ} {π : K} {P : BiPoly}
variable {q : Laurent (Core I P.natDegree)}

def partX (r s : Fin e) (q : Laurent (Core I e)) : Laurent (Core I e) :=
  fun z => if z.1.2 = r then q ((z.1.1,s),z.2) else 0

lemma OC.partX {q : Laurent (Core I e)} (r s : Fin e)
    (hq : OC (laurentDeg (coreDeg d e)) q) :
    OC (laurentDeg (coreDeg d e)) (partX r s q) := by
  have h := hq.select (e := laurentDeg (coreDeg d e)) (fun z => ((z.1.1,s),z.2)) e
    (by intro z; have := z.1.2.isLt; simp only [laurentDeg,coreDeg]; omega)
  convert h.zero_if (fun z => z.1.2 ≠ r) using 1
  funext z
  by_cases hr : z.1.2 = r <;> simp [FullMoment.Affine.partX,hr]

def firstX (he : 0 < e) : Fin e := ⟨0,he⟩

def weaveX (r : Fin e) (k : IDX) : IDX := (k.1,weave r k.2)

lemma weaveX_inj (r : Fin e) : Function.Injective (weaveX r) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (weave_inj r h2)

lemma repY_partX (he : 0 < P.natDegree) (r s : Fin P.natDegree)
    (π : K) (q : Laurent (Core I P.natDegree)) (z : Src I) :
    repY π P he (partX r s q) z =
      ∑' k : IDX, ((X^r.val * (C (X^k.1) * P^k.2)).coeff z.2.2).coeff z.2.1 *
        yLift π q (((z.1.1,k.1),s),k.2,z.1.2) := by
  let F := fun n => basisM P z.2 n * expandX he (yLift π (partX r s q)) (z.1,n)
  have hs : Function.support F ⊆ Set.range (weaveX r) := by
    intro n hn
    by_cases h : (⟨n.2 % P.natDegree,Nat.mod_lt _ he⟩ : Fin P.natDegree) = r
    · refine ⟨(n.1,n.2/P.natDegree),Prod.ext rfl ?_⟩
      simp only [weaveX,weave,← h,Nat.mod_add_div]
    simp [F,Function.mem_support,expandX,groupX,yLift,Scale,yAxis,partX,fromAxis,h] at hn
  change (∑' n, F n) = _
  rw [← (weaveX_inj r).tsum_eq hs]
  refine tsum_congr fun k => ?_
  have hx : basisT P (weaveX r k) = X^r.val * (C (X^k.1) * P^k.2) := by
    simp only [basisT,basisX,weaveX,weave_mod,weave_div]
    ring
  simp only [F,basisM,hx]
  simp only [expandX,groupX,weaveX,yLift,Scale,yAxis,fromAxis,partX,
    weave_mod,weave_div,lastIdx,ite_true]

lemma repY_partX_pow (he : 0 < P.natDegree) (r s : Fin P.natDegree)
    (π : K) (q : Laurent (Core I P.natDegree)) :
    repY π P he (partX r s q) = biMul (X^r.val) (repY π P he (partX (firstX he) s q)) := by
  funext z
  rw [repY_partX,biMul_Xpow,delayX]
  by_cases h : z.2.2 < r.val
  · rw [ite_eq_left h]
    refine vanishingSum (fun k => ?_)
    have hh : (X^r.val * (C (X^k.1) * P^k.2)).coeff z.2.2 = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_X_pow,ite_eq_right (by omega),zero_mul]
    rw [hh,coeff_zero,zero_mul]
  rw [ite_eq_right h,repY_partX]
  refine tsum_congr fun k => ?_
  simp only [firstX,pow_zero,one_mul]
  have hc := coeff_X_pow_mul (C (X^k.1) * P^k.2) r.val (z.2.2-r.val)
  rw [Nat.sub_add_cancel (le_of_not_gt h)] at hc
  rw [hc]

theorem redBi_part_pow (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) (r s : Fin P.natDegree) :
    redBi π P he (X^r.val) (partX (firstX he) s q) = partX r s q := by
  rw [redBi,← repY_partX_pow,repY_proj hc he hp hP hπ (hq.partX r s)]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {P : BiPoly} {c : ℕ} {π : K}
variable {q : Laurent (Core I P.natDegree)}

lemma partX_sum (P : BiPoly) (q : Laurent (Core I P.natDegree)) :
    (∑ r : Fin P.natDegree, partX r r q) = q := by
  funext z
  rcases z with ⟨⟨⟨i,b⟩,r⟩,ℓ⟩
  simp [Finset.sum_apply,partX]

lemma redBi_input_sum (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (A : BiPoly) {L : Type} (s : Finset L) (f : L → Laurent (Core I P.natDegree))
    (h : ∀ i ∈ s, OC (laurentDeg (coreDeg d P.natDegree)) (f i)) :
    redBi π P he A (∑ i ∈ s, f i) = ∑ i ∈ s, redBi π P he A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz := redBi_plus hc he hp hP hπ (OC.zero (laurentDeg (coreDeg d P.natDegree))) (OC.zero _) A
    rw [add_zero] at hz
    exact add_eq_left.mp hz.symm
  | insert i s hi ih =>
    have ht : ∀ j ∈ s, OC (laurentDeg (coreDeg d P.natDegree)) (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      redBi_plus hc he hp hP hπ (h i (Finset.mem_insert_self _ _)) (OC.fsum ht) A,ih ht]

lemma redBi_poly_sum (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) {L : Type} (s : Finset L) (f : L → BiPoly) :
    redBi π P he (∑ i ∈ s, f i) q = ∑ i ∈ s, redBi π P he (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz := redBi_add hc he hp hP hπ hq 0 0
    rw [add_zero] at hz
    exact add_eq_left.mp hz.symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,redBi_add hc he hp hP hπ hq,ih]

lemma P_monic_expansion (hp : P.Monic) :
    P = (∑ r : Fin P.natDegree, C (P.coeff r.val)*X^r.val) + X^P.natDegree := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i)*X^i)]
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,Finset.sum_range_succ,hp.coeff_natDegree,
    map_one,one_mul]

lemma redBi_part_top (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) (s : Fin P.natDegree) :
    redBi π P he (X^P.natDegree) (partX (firstX he) s q) =
      shiftG (partX (firstX he) s q) - ∑ r : Fin P.natDegree, outMul (P.coeff r.val) (partX r s q) := by
  have hr := hq.partX (firstX he) s
  have hex := redBi_self hc he hp hP hπ hr
  have ht := congrArg (fun A => redBi π P he A (partX (firstX he) s q))
    (P_monic_expansion hp)
  rw [hex,redBi_add hc he hp hP hπ hr,redBi_poly_sum hc he hp hP hπ hr] at ht
  refine eq_sub_of_add_eq ?_
  rw [ht,add_comm]
  apply congrArg (fun v => v + redBi π P he (X^P.natDegree) (partX (firstX he) s q))
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [redBi_mul hc he hp hP hπ hr,redBi_part_pow hc he hp hP hπ hq,redBi_C hc he hp hP hπ (hq.partX r s)]

def mulXpart (P : BiPoly) (he : 0 < P.natDegree) (r : Fin P.natDegree) (q : Laurent (Core I P.natDegree)) : Laurent (Core I P.natDegree) :=
  if h : r.val+1 < P.natDegree then partX ⟨r.val+1,h⟩ r q else
    shiftG (partX (firstX he) r q) - ∑ s : Fin P.natDegree, outMul (P.coeff s.val) (partX s r q)

def mulXcoord (P : BiPoly) (he : 0 < P.natDegree) (q : Laurent (Core I P.natDegree)) : Laurent (Core I P.natDegree) :=
  ∑ r : Fin P.natDegree, mulXpart P he r q

lemma redBi_part_X (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) (r : Fin P.natDegree) :
    redBi π P he X (partX r r q) = mulXpart P he r q := by
  have h0 := hq.partX (firstX he) r
  rw [← redBi_part_pow hc he hp hP hπ hq r r,← redBi_mul hc he hp hP hπ h0,← pow_succ']
  unfold mulXpart
  split
  · rename_i h
    exact redBi_part_pow hc he hp hP hπ hq ⟨r.val+1,h⟩ r
  rename_i h
  rw [show r.val+1 = P.natDegree by omega,redBi_part_top hc he hp hP hπ hq]

theorem redBi_X (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) :
    redBi π P he X q = mulXcoord P he q := by
  have h := redBi_input_sum hc he hp hP hπ X Finset.univ (fun r => partX r r q)
    (fun r _ => hq.partX r r)
  rw [partX_sum] at h
  rw [h,mulXcoord]
  exact Finset.sum_congr rfl (fun r _ => redBi_part_X hc he hp hP hπ hq r)

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial Function

variable {I : Type} {d : I → ℕ} {P : BiPoly} {c : ℕ} {π : K}
variable {q : Laurent (Core I P.natDegree)}

def biAct (P : BiPoly) (he : 0 < P.natDegree) (A : BiPoly) (q : Laurent (Core I P.natDegree)) :
    Laurent (Core I P.natDegree) :=
  ∑ r ∈ Finset.range (A.natDegree+1), outMul (A.coeff r) ((mulXcoord P he)^[r] q)

lemma redBi_pow (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) (n : ℕ) :
    redBi π P he (X^n) q = (mulXcoord P he)^[n] q := by
  induction n with
  | zero => simpa using redBi_one hc he hp hP hπ hq
  | succ n ih =>
    rw [pow_succ',redBi_mul hc he hp hP hπ hq,
      redBi_X hc he hp hP hπ (hq.redBi hc he hp hP hπ _),ih,iterate_succ_apply']

theorem redBi_act (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) (A : BiPoly) :
    redBi π P he A q = biAct P he A q := by
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow,redBi_poly_sum hc he hp hP hπ hq]
  unfold biAct
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [redBi_mul hc he hp hP hπ hq,redBi_C hc he hp hP hπ (hq.redBi hc he hp hP hπ _),
    redBi_pow hc he hp hP hπ hq]

lemma OC.biAct (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) (A : BiPoly) :
    OC (laurentDeg (coreDeg d P.natDegree)) (biAct P he A q) := by
  rw [← redBi_act hc he hp hP hπ hq]
  exact hq.redBi hc he hp hP hπ A

lemma OC.laurentConn (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) {f : Laurent I} (hf : OC (laurentDeg d) f) :
    OC (laurentDeg d) (laurentConn f) := by
  have he := ((hf.yLift hπ).rawCross hπ).yProj hπ
  rw [yProj_cross hπ (hf.yLift hπ),yLift_proj hπ] at he
  exact he

def yDX (P : BiPoly) (he : 0 < P.natDegree) (q : Laurent (Core I P.natDegree)) :
    Laurent (Core I P.natDegree) :=
  outX q + biAct P he (derivative P) (laurentConn q)

def yDT (P : BiPoly) (he : 0 < P.natDegree) (q : Laurent (Core I P.natDegree)) :
    Laurent (Core I P.natDegree) :=
  outT q + biAct P he (dt P) (laurentConn q)

theorem sourceYProj_yDX (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {f : Src I → K} (hf : OC (srcDeg d c) f) :
    sourceYProj π P (horizSrc π (derivative P) sX Prod.snd f) =
      yDX P he (sourceYProj π P f) := by
  rw [sourceYProj_dx hc he hp hP hπ hf,redBi_act hc he hp hP hπ
    ((hf.sourceYProj hc he hp hP hπ).laurentConn hπ),yDX]

theorem sourceYProj_yDT (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {f : Src I → K} (hf : OC (srcDeg d c) f) :
    sourceYProj π P (horizSrc π (dt P) sT Prod.fst f) =
      yDT P he (sourceYProj π P f) := by
  rw [sourceYProj_dt hc he hp hP hπ hf,redBi_act hc he hp hP hπ
    ((hf.sourceYProj hc he hp hP hπ).laurentConn hπ),yDT]

end FullMoment.Affine
end

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {U I J L : Type} [Fintype U] [Fintype I] [Fintype J] [Fintype L]
variable (k : Option I ≃ U)
open MvPolynomial

def trimmedTest (f : PowerSeriesCoeffs I) (u : Index I) : MvPolynomial U K →ₗ[K] K :=
  polyTest (fun m => if trimIndex k m ≤ u then f (u-trimIndex k m) else 0)

omit [Fintype U] in
lemma trimmed_X (f : PowerSeriesCoeffs I) (u : Index I) (i : I) (P : MvPolynomial U K) :
    trimmedTest k f (u + coord i) (X (k (some i)) * P) = trimmedTest k f u P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add,map_add,map_add,hp,hq]
  | monomial m a =>
    rw [trimmedTest,trimmedTest,X,monomial_mul_monomial,one_mul,polyTest_monomial,polyTest_monomial]
    have he : trimIndex k (Finsupp.single (k (some i)) 1 + m : U →₀ ℕ) =
        trimIndex k m + coord i := by
      funext s
      by_cases hs : s = i <;> simp [trimIndex,coord,hs,add_comm]
    simp only [he,add_le_add_iff_right,add_tsub_add_eq_tsub_right]

lemma trimmed_shifted (T R : Finset U) (b : J → K) (W : J → Index U) (i : I)
    (ht : k (some i) ∉ T) (hr : k (some i) ∉ R)
    (f : PowerSeriesCoeffs I) (u : Index I) :
    rawMixed (trimMask k T) (trimMask k R) b (fun j => trimIndex k (W j)) i f u =
      ((u i + 1 : ℕ) : K) * f (u + coord i) +
        dworkGamma 3 * trimmedTest k f u (pderiv (k (some i)) (phaseForm b W)) := by
  rw [plain_shifted _ _ _ _ _ (by simpa [trimMask] using ht) (by simpa [trimMask] using hr)]
  rw [← trimmed_X k f u i,trimmedTest,← phase_test]
  rfl

variable (e : Grouping I L)

omit [Fintype U] [Fintype L] in
lemma trimmed_bi (f : PowerSeriesCoeffs I) (z : Affine.Src (Index L)) (P : Affine.BiPoly) :
    trimmedTest k f (srcIndex e z) (X (major (withZ k e)) * biForm (withZ k e) P) =
      if z.1.2 = 0 then 0 else Affine.mulBy P (fun j => asSrc e f ((z.1.1,z.1.2-1),j)) z.2 := by
  rw [trimmedTest,biForm_test]
  by_cases hz : z.1.2 = 0
  · simp [trim_exponent,src_le,hz]
  rw [ite_eq_right hz,← mulBy_support]
  simp only [trim_exponent,src_le,Nat.one_le_iff_ne_zero.mpr hz,true_and,src_sub,asSrc]

omit [Fintype U] [Fintype L] in
lemma trimmed_vw (f : PowerSeriesCoeffs I) (z : Affine.Src (Index L)) (D : Polynomial K) :
    trimmedTest k f (srcIndex e z) (X (major (withZ k e)) *
      (X (minor (withZ k e)) * Polynomial.aeval (X (base (withZ k e))) D)) =
      if z.1.2 = 0 ∨ z.2.2 = 0 then 0 else
        Affine.mulD D (fun n => asSrc e f ((z.1.1,z.1.2-1),n,z.2.2-1)) z.2.1 := by
  rw [trimmedTest,uniForm_test]
  by_cases hz : z.1.2 = 0 ∨ z.2.2 = 0
  · rcases hz with hz|hz <;> simp [trim_exponent,src_le,hz]
  rw [ite_eq_right hz,← mulD_support]
  obtain ⟨hv,hw⟩ := not_or.mp hz
  simp only [trim_exponent,src_le,Nat.one_le_iff_ne_zero.mpr hv,Nat.one_le_iff_ne_zero.mpr hw,
    true_and,and_true,src_sub,asSrc]

end
end FullMoment.Forms

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {U I J L Z : Type} [Fintype U] [Fintype I] [Fintype J] [Fintype L]
variable (k : Option I ≃ U) (e : FiveGroup I L) (r : Z ≃ Index L)
open MvPolynomial

omit [Fintype U] [Fintype L] in
lemma trimmed_bi_pack (f : PowerSeriesCoeffs I) (z : Affine.Src (Affine.Aux Z)) (A : Affine.BiPoly) :
    dworkGamma 3 * trimmedTest k f (srcIndex e (packAux r z))
      (X (major (withZ k e)) * biForm (withZ k e) A) =
      Affine.biMul A (dworkGamma 3 • Affine.byV (asFive e r f)) z := by
  rw [trimmed_bi,Affine.biMul_const,Pi.smul_apply,smul_eq_mul]
  congr 1
  by_cases hy : z.1.2 = 0
  · have h : (packAux r z).1.2 = 0 := hy
    rw [ite_eq_left h]
    simp [Affine.biMul,Affine.byV,hy,Affine.mulBy]
  have h : (packAux r z).1.2 ≠ 0 := hy
  rw [ite_eq_right h]
  simp only [Affine.biMul,Affine.byV,ite_eq_right hy]
  rfl

def timeExtra (D : Polynomial K) (f : Affine.Src (Affine.Aux Z) → K) :
    Affine.Src (Affine.Aux Z) → K := dworkGamma 3 • Affine.vPrev (Affine.wPrev (Affine.baseMul D f))

omit [Fintype U] [Fintype L] in
lemma trimmed_vw_pack (f : PowerSeriesCoeffs I) (z : Affine.Src (Affine.Aux Z)) (D : Polynomial K) :
    dworkGamma 3 * trimmedTest k f (srcIndex e (packAux r z))
      (X (major (withZ k (vwGroup e))) * (X (minor (withZ k (vwGroup e))) *
        Polynomial.aeval (X (base (withZ k (vwGroup e)))) D)) =
      timeExtra D (asFive e r f) z := by
  rw [← src_flipAux,trimmed_vw,timeExtra,Pi.smul_apply,smul_eq_mul]
  congr 1
  change (if z.1.1.1.2 = 0 ∨ z.1.1.2 = 0 then 0 else
    Affine.mulD D (fun n => asFive (vwGroup e) r f
      (((flipAux z).1.1,(flipAux z).1.2-1),n,(flipAux z).2.2-1)) z.2.1) = _
  rw [show asFive (vwGroup e) r f = _ from funext (asFive_swap e r f)]
  by_cases hv : z.1.1.1.2 = 0
  · simp [Affine.vPrev,hv]
  by_cases hw : z.1.1.2 = 0
  · simp [Affine.vPrev,Affine.wPrev,Affine.atVW,hv,hw]
  rw [ite_eq_right (not_or.mpr ⟨hv,hw⟩),Affine.vPrev,ite_eq_right hv,Affine.wPrev,
    ite_eq_right (show (Affine.atVW z (z.1.1.1.2-1) z.1.1.2).1.1.2 ≠ 0 from hw)]
  rfl

omit [Fintype I] [Fintype L] in
lemma plus_base (z : Affine.Src (Index (Option (Option L)))) :
    srcIndex e z + coord (base e) = srcIndex e (z.1,z.2.1+1,z.2.2) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  match j with
  | none | some none | some (some none) | some (some (some _)) =>
    simp [srcIndex,base,coord,srcCoord]

variable {T R : Finset U} {b : J → K} {W : J → Index U}

omit [Fintype L] in
theorem five_x (ht : k (some (minor e)) ∉ T) (hr : k (some (minor e)) ∉ R)
    (A : Affine.BiPoly)
    (h : pderiv (k (some (minor e))) (phaseForm b W) =
      X (major (withZ k e)) * biForm (withZ k e) A)
    (f : PowerSeriesCoeffs I) :
    asFive e r (rawMixed (trimMask k T) (trimMask k R) b (fun j => trimIndex k (W j))
      (minor e) f) =
      Affine.horizSrc (dworkGamma 3) A Affine.sX Prod.snd (asFive e r f) := by
  funext z
  rw [asFive,asSrc,trimmed_shifted k T R b W _ ht hr,h,trimmed_bi_pack,plus_minor,
    Affine.horizSrc,Pi.add_apply]
  have hx : srcIndex e (packAux r z) (minor e) = z.2.2 := by
    simp [srcIndex,minor,srcCoord,packAux]
  rw [hx]
  change ((z.2.2+1 : ℕ) : K) * asFive e r f (z.1,z.2.1,z.2.2+1) + _ = _
  rfl

omit [Fintype L] in
theorem five_t (ht : k (some (base e)) ∉ T) (hr : k (some (base e)) ∉ R)
    (A : Affine.BiPoly) (D : Polynomial K) (Q : MvPolynomial U K)
    (h : pderiv (k (some (base e))) (phaseForm b W) =
      X (major (withZ k e)) * biForm (withZ k e) A +
      X (major (withZ k (vwGroup e))) * (X (minor (withZ k (vwGroup e))) *
        Polynomial.aeval (X (base (withZ k (vwGroup e)))) D) + Q)
    (f : PowerSeriesCoeffs I) (z : Affine.Src (Affine.Aux Z)) :
    asFive e r (rawMixed (trimMask k T) (trimMask k R) b (fun j => trimIndex k (W j))
      (base e) f) z =
      (Affine.horizSrc (dworkGamma 3) A Affine.sT Prod.fst (asFive e r f) +
        timeExtra D (asFive e r f)) z +
        dworkGamma 3 * trimmedTest k f (srcIndex e (packAux r z)) Q := by
  rw [asFive,asSrc,trimmed_shifted k T R b W _ ht hr,h,map_add,map_add,mul_add,mul_add,
    trimmed_bi_pack,trimmed_vw_pack,plus_base,Affine.horizSrc,Pi.add_apply,Pi.add_apply]
  have hx : srcIndex e (packAux r z) (base e) = z.2.1 := by
    simp [srcIndex,base,srcCoord,packAux]
  rw [hx,← add_assoc,← add_assoc]
  change ((z.2.1+1 : ℕ) : K) * asFive e r f (z.1,z.2.1+1,z.2.2) + _ + _ + _ = _
  rfl

end
end FullMoment.Forms

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Polynomial K} {D : Polynomial K}
    {a : J → K} {W : J → Index (Fin 6)}

abbrev plainView (x : plainSource) := asFive (ytx Empty) noIndex x.val
abbrev onPlain (a : J → K) (W : J → Index (Fin 6)) :=
  reduced standalone sixMask ∅ a W

theorem plain_dx (he : phaseForm a W = sixOver b D) (x : plainSource) :
    plainView (onPlain a W 1 x) =
      Affine.horizSrc (dworkGamma 3) (Polynomial.derivative (biRoots b))
        Affine.sX Prod.snd (plainView x) := by
  have ht : standalone (some (minor (ytx Empty))) ∉ sixMask := by
    change (1 : Fin 6) ∉ sixMask
    simp [sixMask]
  have hh : MvPolynomial.pderiv (standalone (some (minor (ytx Empty)))) (phaseForm a W) =
      MvPolynomial.X (major (withZ standalone (ytx Empty))) *
        biForm (withZ standalone (ytx Empty)) (Polynomial.derivative (biRoots b)) := by
    rw [he]
    exact sixOver_x b D
  have hr : onPlain a W 1 =
      Koszul.direction (trimMask standalone sixMask) (trimMask standalone ∅) a
        (fun j => trimIndex standalone (W j)) (minor (ytx Empty)) :=
    trim_rest standalone sixMask ∅ a W (minor (ytx Empty))
  rw [hr]
  exact five_x standalone (ytx Empty) noIndex ht (notMem_empty _) _ hh x.val

theorem plain_dt (he : phaseForm a W = sixOver b D) (x : plainSource) :
    plainView (onPlain a W 0 x) =
      Affine.horizSrc (dworkGamma 3) (Affine.dt (biRoots b))
        Affine.sT Prod.fst (plainView x) +
      timeExtra (Polynomial.derivative D) (plainView x) := by
  have ht : standalone (some (base (ytx Empty))) ∉ sixMask := by
    change (0 : Fin 6) ∉ sixMask
    simp [sixMask]
  have hh := sixOver_t b D
  rw [← he,← add_zero (MvPolynomial.X 2 * biEval (dtBi (biRoots b)) + _)] at hh
  have hr : onPlain a W 0 =
      Koszul.direction (trimMask standalone sixMask) (trimMask standalone ∅) a
        (fun j => trimIndex standalone (W j)) (base (ytx Empty)) :=
    trim_rest standalone sixMask ∅ a W (base (ytx Empty))
  rw [hr]
  funext z
  have hs := five_t standalone (ytx Empty) noIndex ht (notMem_empty _)
    (Affine.dt (biRoots b)) (Polynomial.derivative D) 0 (b := a) (W := W) hh x.val z
  rw [map_zero,mul_zero,add_zero] at hs
  exact hs

end
end FullMoment.Forms.Slots

namespace FullMoment.Affine
open Dwork Polynomial FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {P : BiPoly} {c e : ℕ} {π : K}
    {f : Src (Aux I) → K}

lemma firstProj_vPrev (π : K) (P : BiPoly) (f : Src (Aux I) → K) :
    firstProj π P (vPrev f) = byV (firstProj π P f) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,ℓ⟩,v⟩,t,w⟩ := z
  rw [firstProj_cut,byV]
  by_cases hv : v = 0
  · have hh : cut i v w (vPrev f) = 0 := by funext z; simp [cut,vPrev,hv]
    simp only [hh,sourceYProj_zero,Pi.zero_apply,ite_eq_left hv]
  · have hh : cut i v w (vPrev f) = cut i (v-1) w f := by
      funext z
      simp only [cut,vPrev,ite_eq_right hv,atVW]
    rw [hh,ite_eq_right hv,firstProj_cut]

lemma firstProj_wPrev (π : K) (P : BiPoly) (f : Src (Aux I) → K) :
    firstProj π P (wPrev f) = byW (firstProj π P f) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,ℓ⟩,v⟩,t,w⟩ := z
  rw [firstProj_cut,byW]
  by_cases hw : w = 0
  · have hh : cut i v w (wPrev f) = 0 := by funext z; simp [cut,wPrev,hw]
    simp only [hh,sourceYProj_zero,Pi.zero_apply,ite_eq_left hw]
  · have hh : cut i v w (wPrev f) = cut i v (w-1) f := by
      funext z
      simp only [cut,wPrev,ite_eq_right hw,atVW]
    rw [hh,ite_eq_right hw,firstProj_cut]

lemma firstProj_baseMul (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg d) c) f) (D : Polynomial K) :
    firstProj π P (baseMul D f) = baseMul D (firstProj π P f) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,ℓ⟩,v⟩,t,w⟩ := z
  rw [firstProj_cut,show cut i v w (baseMul D f) = baseMul D (cut i v w f) from rfl,
    sourceYProj_base hc he hp hP hπ (hf.cut _ _ _)]
  rfl

lemma firstProj_timeExtra (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg d) c) f) (D : Polynomial K) :
    firstProj π P (timeExtra D f) = dworkGamma 3 • baseMul D (byV (byW (firstProj π P f))) := by
  rw [timeExtra,firstProj_const,firstProj_vPrev,firstProj_wPrev,
    firstProj_baseMul hc he hp hP hπ hf,baseMul_byV,baseMul_byW]

def firstAct (F : Laurent (Core (Aux I) e) → Laurent (Core (Aux I) e))
    (g : Src (Out I e) → K) : Src (Out I e) → K :=
  fun z => F (g ∘ unpackOut) (packOut z)

def firstDX (π : K) (P : BiPoly) (he : 0 < P.natDegree) (g : Src (Out I P.natDegree) → K) :=
  firstAct (fun y => outX y + redBi π P he (derivative P) (laurentConn y)) g

def firstDT (π : K) (P : BiPoly) (he : 0 < P.natDegree) (D : Polynomial K)
    (g : Src (Out I P.natDegree) → K) :=
  sourceT π D g + firstAct (fun y => redBi π P he (dt P) (laurentConn y)) g

theorem firstProj_dx (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg d) c) f) :
    firstProj π P (horizSrc π (derivative P) sX Prod.snd f) =
      firstDX π P he (firstProj π P f) := by
  funext z
  rw [firstProj,sourceYProj_dx hc he hp hP hπ hf]
  rfl

theorem firstProj_dt (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P)
    (hf : OC (srcDeg (AuxDeg d) c) f) (D : Polynomial K) :
    firstProj (dworkGamma 3) P
      (horizSrc (dworkGamma 3) (dt P) sT Prod.fst f + timeExtra (derivative D) f) =
      firstDT (dworkGamma 3) P he D (firstProj (dworkGamma 3) P f) := by
  have hπ := gamma_norm_three
  have ht : OC (srcDeg (AuxDeg d) c) (timeExtra (derivative D) f) :=
    ((hf.baseMul _).wPrev.vPrev).const _
  rw [firstProj_add hc he hp hP hπ (hf.horizSrc _ _ _ _) ht,
    firstProj_timeExtra hc he hp hP hπ hf]
  funext z
  rw [Pi.add_apply,firstProj,sourceYProj_dt hc he hp hP hπ hf,
    Pi.add_apply,add_right_comm]
  rfl

end
end FullMoment.Affine
