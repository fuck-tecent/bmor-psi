import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.ChainConnection
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Descent
import Mathlib.Algebra.Polynomial.Degree.Support
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Reduction

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K} {e : ℕ}

def fillT (r : Fin e) (f : Src I → K) : Src (I × Fin e) → K :=
  fun z => if z.1.1.2 = r then f ((z.1.1.1,z.1.2),z.2) else 0

def readT (r : Fin e) (f : Src (I × Fin e) → K) : Src I → K :=
  fun z => f (((z.1.1,r),z.1.2),z.2)

lemma OC.readT (r : Fin e) {f : Src (I × Fin e) → K}
    (hf : OC (srcDeg (frontDeg d e) 1) f) :
    OC (srcDeg d 1) (readT r f) :=
  hf.select (e := srcDeg d 1) (fun z => (((z.1.1,r),z.1.2),z.2)) 0
    (by intro z; simp only [srcDeg,pairWt,frontDeg,lineDeg]; omega)

lemma OC.fillT (r : Fin e) {f : Src I → K} (hf : OC (srcDeg d 1) f) :
    OC (srcDeg (frontDeg d e) 1) (fillT r f) := by
  have h := hf.select (e := srcDeg (frontDeg d e) 1)
    (fun z => ((z.1.1.1,z.1.2),z.2)) e (by
      intro z
      have := z.1.1.2.isLt
      simp only [srcDeg,pairWt,frontDeg,lineDeg]
      omega)
  convert h.zero_if (fun z => z.1.1.2 ≠ r) using 1
  funext z
  by_cases he : z.1.1.2 = r <;> simp [FullMoment.Affine.fillT,he]

def weave (r : Fin e) (k : ℕ) := r.val + e*k

lemma weave_inj (r : Fin e) : Function.Injective (weave r) := by
  intro a b h
  have he : 0 < e := (Nat.zero_le _).trans_lt r.isLt
  exact Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel h)

lemma weave_mod (r : Fin e) (k : ℕ) : weave r k % e = r.val := by
  rw [weave,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]

lemma weave_div (r : Fin e) (k : ℕ) : weave r k / e = k := by
  have he : 0 < e := (Nat.zero_le _).trans_lt r.isLt
  rw [weave,Nat.add_mul_div_left _ _ he,Nat.div_eq_of_lt r.isLt,zero_add]

lemma toT_fill (hd : Mono D) (r : Fin D.natDegree) (f : Src I → K) (z : Src I) :
    toT hd (fillT r f) z =
      ∑' k, (X^r.val * D^k).coeff z.2.1 * f (z.1,k,z.2.2) := by
  let F := fun n => monoMat D z.2.1 n * tRow (spread hd.pos (fillT r f)) z.1 z.2.2 n
  have hs : Function.support F ⊆ Set.range (weave r) := by
    intro n hn
    by_cases h : (⟨n % D.natDegree,Nat.mod_lt _ hd.pos⟩ : Fin D.natDegree) = r
    · refine ⟨n/D.natDegree,?_⟩
      rw [weave,← h]
      exact Nat.mod_add_div _ _
    simp [F,Function.mem_support,tRow,spread,groupT,fillT,h] at hn
  change (∑' n, F n) = _
  rw [← (weave_inj r).tsum_eq hs]
  refine tsum_congr fun k => ?_
  simp only [F,tRow,spread,groupT,fillT,ite_true,weave_div,monoMat,monoCol,weave_mod]

def firstFin (hd : Mono D) : Fin D.natDegree := ⟨0,hd.pos⟩

lemma toT_fill_pow (hd : Mono D) (r : Fin D.natDegree) (f : Src I → K) :
    toT hd (fillT r f) = baseMul (X^r.val) (toT hd (fillT (firstFin hd) f)) := by
  have he : (X^r.val : Polynomial K) = monomial r.val 1 := by
    rw [← C_mul_X_pow_eq_monomial,map_one,one_mul]
  funext z
  rw [toT_fill,he,baseMul_mono,one_smul,tDelay]
  by_cases h : z.2.1 < r.val
  · rw [ite_eq_left h]
    refine vanishingSum (fun k => ?_)
    rw [coeff_mul]
    have hh : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal z.2.1,
        (monomial r.val (1:K)).coeff p.1 * (D^k).coeff p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (by omega : r.val ≠ p.1),zero_mul]
    rw [hh,zero_mul]
  rw [ite_eq_right h,toT_fill]
  refine tsum_congr fun k => ?_
  simp only [← he,firstFin,pow_zero,one_mul]
  have h' := Nat.sub_add_cancel (le_of_not_gt h)
  have hc := coeff_X_pow_mul (D^k) r.val (z.2.1-r.val)
  rw [h'] at hc
  rw [hc]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}
variable {q : VTag I D → K}

def part (D : Polynomial K) (r s : Fin D.natDegree) (q : VTag I D → K) : VTag I D → K :=
  fun p => if p.1.1.2 = r then q (((p.1.1.1,s),p.1.2),p.2) else 0

lemma OC.part (r s : Fin D.natDegree) (hq : OC (tagDeg d D) q) :
    OC (tagDeg d D) (part D r s q) := by
  have h := hq.select (e := tagDeg d D) (fun p => (((p.1.1.1,s),p.1.2),p.2)) D.natDegree
    (by intro p; have := p.1.1.2.isLt
        simp only [tagDeg,gaugeDeg,laurentDeg,lineDeg,frontDeg]; omega)
  convert h.zero_if (fun p => p.1.1.2 ≠ r) using 1
  funext p
  by_cases hr : p.1.1.2 = r <;> simp [FullMoment.Affine.part,hr]

lemma part_proj (hd : Mono D) (π : K) (M : ℕ)
    {f : Src (I × ℕ) → K} (hf : OC (srcDeg (lineDeg d) 1) f)
    (r s : Fin D.natDegree) :
    chainVWProj π D M (toT hd (fillT r (readT s (toU D f)))) =
      part D r s (chainVWProj π D M f) := by
  have hg := ((hf.toU hd).readT s).fillT r
  funext z
  obtain ⟨⟨⟨i,t⟩,b⟩,ℓ⟩ := z
  by_cases ht : t = r
  · subst t
    simp only [part,ite_eq_left rfl]
    have hh := chainVWProj_component π D M (toT hd (fillT r (readT s (toU D f)))) f
      (i,r) (i,s) 1 (by
        intro h k u w
        rw [toU_toT hd hg]
        simp [fillT,readT]) b ℓ
    exact hh.trans (one_mul _)
  simp only [part,ite_eq_right ht]
  have hh := chainVWProj_component π D M (toT hd (fillT r (readT s (toU D f)))) f
    (i,t) (i,s) 0 (by
      intro h k u w
      rw [toU_toT hd hg]
      simp [fillT,ht]) b ℓ
  exact hh.trans (zero_mul _)

theorem redMul_part_pow (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (tagDeg d D) q) (r s : Fin D.natDegree) :
    redMul π hd M (X^r.val) (part D (firstFin hd) s q) = part D r s q := by
  obtain ⟨f,hf,rfl⟩ := chainVW_surj hd hπ M hq
  have hg := ((hf.toU hd).readT s).fillT (firstFin hd)
  rw [← part_proj hd π M hf,← chainVWProj_mul hd hπ M (hg.toT hd),
    ← toT_fill_pow,part_proj hd π M hf]

lemma redMul_input_add (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (A : Polynomial K) {q' : VTag I D → K} (hq : OC (tagDeg d D) q)
    (hq' : OC (tagDeg d D) q') :
    redMul π hd M A (q+q') = redMul π hd M A q + redMul π hd M A q' := by
  obtain ⟨f,hf,rfl⟩ := chainVW_surj hd hπ M hq
  obtain ⟨g,hg,rfl⟩ := chainVW_surj hd hπ M hq'
  have hs : OC (srcDeg (lineDeg d) 1) (f+g) := hf.add hg
  rw [← chainVWProj_add hd hπ M hf hg,← chainVWProj_mul hd hπ M hs,baseMul_plus,
    chainVWProj_add hd hπ M (hf.baseMul A) (hg.baseMul A),
    chainVWProj_mul hd hπ M hf,chainVWProj_mul hd hπ M hg]

lemma redMul_add (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (A C : Polynomial K) (hq : OC (tagDeg d D) q) :
    redMul π hd M (A+C) q = redMul π hd M A q + redMul π hd M C q := by
  unfold redMul
  have hs := hq.repChain hπ hd M
  rw [baseMul_add,chainVWProj_add hd hπ M (hs.baseMul A) (hs.baseMul C)]

lemma redMul_const (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (a : K) (hq : OC (tagDeg d D) q) : redMul π hd M (C a) q = a • q := by
  have h : (C a : Polynomial K) = monomial 0 a := by
    rw [← C_mul_X_pow_eq_monomial,pow_zero,mul_one]
  have ht (f : Src (I × ℕ) → K) : tDelay 0 f = f := by
    funext z
    simp [tDelay]
  rw [redMul,h,baseMul_mono,ht,chainVWProj_const,repChain_proj hπ hd M hq]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}
variable {q : VTag I D → K}

lemma part_sum (D : Polynomial K) (q : VTag I D → K) :
    (∑ r : Fin D.natDegree, part D r r q) = q := by
  funext z
  rcases z with ⟨⟨⟨i,r⟩,b⟩,ℓ⟩
  simp [Finset.sum_apply,part]

lemma OC.fsum {J L : Type} {e : J → ℕ} {s : Finset L} {f : L → J → K}
    (h : ∀ i ∈ s, OC e (f i)) : OC e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact OC.zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma redMul_input_sum (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (A : Polynomial K) {L : Type} (s : Finset L) (f : L → VTag I D → K)
    (h : ∀ i ∈ s, OC (tagDeg d D) (f i)) :
    redMul π hd M A (∑ i ∈ s, f i) = ∑ i ∈ s, redMul π hd M A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz := redMul_input_add hd hπ M A (OC.zero (tagDeg d D)) (OC.zero _)
    rw [add_zero] at hz
    exact add_eq_left.mp hz.symm
  | insert i s hi ih =>
    have ht : ∀ j ∈ s, OC (tagDeg d D) (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      redMul_input_add hd hπ M A (h i (Finset.mem_insert_self _ _)) (OC.fsum ht),ih ht]

lemma redMul_poly_sum (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (tagDeg d D) q) {L : Type} (s : Finset L) (f : L → Polynomial K) :
    redMul π hd M (∑ i ∈ s, f i) q = ∑ i ∈ s, redMul π hd M (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using redMul_const hd hπ M 0 hq
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,redMul_add hd hπ M _ _ hq,ih]

lemma D_monic_expansion (hd : Mono D) :
    D = (∑ r : Fin D.natDegree, C (D.coeff r.val)*X^r.val) + X^D.natDegree := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (D.coeff i)*X^i)]
  conv_lhs => rw [D.as_sum_range_C_mul_X_pow,Finset.sum_range_succ,hd.monic.coeff_natDegree,
    map_one,one_mul]

lemma redMul_part_top (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (tagDeg d D) q) (s : Fin D.natDegree) :
    redMul π hd M (X^D.natDegree) (part D (firstFin hd) s q) =
      shiftU (part D (firstFin hd) s q) - ∑ r : Fin D.natDegree, D.coeff r.val • part D r s q := by
  have hr := hq.part (firstFin hd) s
  have he := redMul_D hd hπ M hr
  have ht := congrArg (fun A => redMul π hd M A (part D (firstFin hd) s q))
    (D_monic_expansion hd)
  rw [he,redMul_add hd hπ M _ _ hr,redMul_poly_sum hd hπ M hr] at ht
  refine eq_sub_of_add_eq ?_
  rw [ht,add_comm]
  apply congrArg (fun v => v + redMul π hd M (X^D.natDegree) (part D (firstFin hd) s q))
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [redMul_mul hd hπ M hr,redMul_part_pow hd hπ M hq,redMul_const hd hπ M _ (hq.part r s)]

def mulTpart (hd : Mono D) (r : Fin D.natDegree) (q : VTag I D → K) : VTag I D → K :=
  if h : r.val+1 < D.natDegree then part D ⟨r.val+1,h⟩ r q else
    shiftU (part D (firstFin hd) r q) - ∑ s : Fin D.natDegree, D.coeff s.val • part D s r q

def mulTcoord (hd : Mono D) (q : VTag I D → K) : VTag I D → K :=
  ∑ r : Fin D.natDegree, mulTpart hd r q

lemma redMul_part_X (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (tagDeg d D) q) (r : Fin D.natDegree) :
    redMul π hd M X (part D r r q) = mulTpart hd r q := by
  have h0 := hq.part (firstFin hd) r
  rw [← redMul_part_pow hd hπ M hq r r,← redMul_mul hd hπ M h0,← pow_succ']
  unfold mulTpart
  split
  · rename_i h
    exact redMul_part_pow hd hπ M hq ⟨r.val+1,h⟩ r
  rename_i h
  rw [show r.val+1 = D.natDegree by omega,redMul_part_top hd hπ M hq]

theorem redMul_X (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (tagDeg d D) q) :
    redMul π hd M X q = mulTcoord hd q := by
  have h := redMul_input_sum hd hπ M X Finset.univ (fun r => part D r r q)
    (fun r _ => hq.part r r)
  rw [part_sum] at h
  rw [h,mulTcoord]
  exact Finset.sum_congr rfl (fun r _ => redMul_part_X hd hπ M hq r)

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial Function

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}
variable {q : VTag I D → K}

def polyAct (hd : Mono D) (A : Polynomial K) (q : VTag I D → K) : VTag I D → K :=
  ∑ r ∈ Finset.range (A.natDegree+1), (A.coeff r) • (mulTcoord hd)^[r] q

lemma redMul_pow (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (tagDeg d D) q) (n : ℕ) :
    redMul π hd M (X^n) q = (mulTcoord hd)^[n] q := by
  induction n with
  | zero => simpa using redMul_const hd hπ M 1 hq
  | succ n ih =>
    rw [pow_succ',redMul_mul hd hπ M hq,redMul_X hd hπ M (hq.redMul hπ hd M _),
      ih,iterate_succ_apply']

lemma redMul_polyAct (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (tagDeg d D) q) (A : Polynomial K) :
    redMul π hd M A q = polyAct hd A q := by
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow,redMul_poly_sum hd hπ M hq]
  unfold polyAct
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [redMul_mul hd hπ M hq,redMul_const hd hπ M _ (hq.redMul hπ hd M _),redMul_pow hd hπ M hq]

theorem chainVWProj_poly (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {f : Src (I × ℕ) → K} (hf : OC (srcDeg (lineDeg d) 1) f) (A : Polynomial K) :
    chainVWProj π D M (baseMul A f) = polyAct hd A (chainVWProj π D M f) := by
  rw [chainVWProj_mul hd hπ M hf,redMul_polyAct hd hπ M (hf.chainVWProj hd hπ M)]

def rationalT (π : K) (hd : Mono D) (M : ℕ) (q : VTag I D → K) : VTag I D → K :=
  redLower D q + unshiftU (polyAct hd (derivative D) (redLog π D M q))

theorem chainVWProj_rational (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {f : Src (I × ℕ) → K} (hf : OC (srcDeg (lineDeg d) 1) f) :
    chainVWProj π D M (sourceT π D f) = rationalT π hd M (chainVWProj π D M f) := by
  have hu : OC (tagDeg d D) (redLog π D M (chainVWProj π D M f)) := by
    rw [← chainVWProj_log hd hπ M hf]
    exact (hf.logPart π hd M).chainVWProj hd hπ M
  rw [chainVWProj_t hd hπ M hf,rationalT,reducedT,redMul_polyAct hd hπ M hu]

lemma OC.rationalT (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hq : OC (tagDeg d D) q) : OC (tagDeg d D) (rationalT π hd M q) := by
  obtain ⟨f,hf,rfl⟩ := chainVW_surj hd hπ M hq
  rw [← chainVWProj_rational hd hπ M hf]
  exact (hf.sourceT π D).chainVWProj hd hπ M

end FullMoment.Affine
end

namespace FullMoment.Affine
open FullMoment.Forms.Koszul
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {P : BiPoly} {π : K} {c n : ℕ} {D : Polynomial K}

def shuffleH : Src (Out I n × ℕ) ≃ Src (Out (I × ℕ) n) where
  toFun z := (((((z.1.1.1.1.1,z.1.1.2),z.1.1.1.1.2),z.1.1.1.2),z.1.2),z.2)
  invFun z := (((((z.1.1.1.1.1,z.1.1.1.2),z.1.1.2),z.1.1.1.1.2),z.1.2),z.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma shuffleH_deg (d : I → ℕ) (z : Src (Out I n × ℕ)) :
    srcDeg (outDeg (lineDeg d) n) 1 (shuffleH z) =
      srcDeg (lineDeg (outDeg d n)) 1 z := by
  simp only [srcDeg,pairWt,outDeg,lineDeg,xdeg,laurentDeg,frontDeg,shuffleH,Equiv.coe_fn_mk]
  omega

def shuffleMap (d : I → ℕ) (n : ℕ) :
    oc (srcDeg (outDeg (lineDeg d) n) 1) ≃ₗ[K] oc (srcDeg (lineDeg (outDeg d n)) 1) where
  toFun x := ⟨fun z => x.val (shuffleH z),
    Affine.OC.select x.property shuffleH 0
      (by intro z; rw [shuffleH_deg,add_zero])⟩
  invFun y := ⟨fun z => y.val (shuffleH.symm z),
    Affine.OC.select y.property shuffleH.symm 0
      (by intro z; rw [← shuffleH_deg,Equiv.apply_symm_apply,add_zero])⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def preHW (q : ℕ) (f : Src (Aux (I × ℕ)) → K) : Src (Aux (I × ℕ)) → K :=
  fun z => if z.1.1.1.1.2 = 0 ∨ z.1.1.2 < q then 0 else
    f (((((z.1.1.1.1.1,z.1.1.1.1.2-1),z.1.1.1.2),z.1.1.2-q),z.1.2),z.2)

def preChainW (π : K) (D : Polynomial K) (M : ℕ) (f : Src (Aux (I × ℕ)) → K) :
    Src (Aux (I × ℕ)) → K := preW π D f + (π * (M:K)) • preHW (M-1) f

variable {f : Src (Aux (I × ℕ)) → K}

lemma OC.preHW (hf : OC (srcDeg (AuxDeg (lineDeg d)) c) f) (q : ℕ) :
    OC (srcDeg (AuxDeg (lineDeg d)) c) (preHW q f) :=
  (hf.select (e := srcDeg (AuxDeg (lineDeg d)) c)
    (fun z => (((((z.1.1.1.1.1,z.1.1.1.1.2-1),z.1.1.1.2),z.1.1.2-q),z.1.2),z.2)) (q+1)
    (by intro z; simp only [srcDeg,pairWt,AuxDeg,lineDeg]; omega)).zero_if
      (fun z => z.1.1.1.1.2 = 0 ∨ z.1.1.2 < q)

lemma firstProj_preHW (π : K) (P : BiPoly) (q : ℕ) (f : Src (Aux (I × ℕ)) → K) :
    firstProj π P (preHW q f) ∘ shuffleH =
      shiftHW q (firstProj π P f ∘ shuffleH) := by
  funext z
  obtain ⟨⟨⟨⟨⟨i,r⟩,ℓ⟩,h⟩,v⟩,t,w⟩ := z
  by_cases hh : h = 0 ∨ w < q
  · have hz : cut (i,h) v w (preHW q f) = 0 := by funext z; simp [cut,preHW,hh]
    simp only [Function.comp_apply,shuffleH,Equiv.coe_fn_mk,firstProj_cut,hz,sourceYProj_zero,
      Pi.zero_apply,shiftHW,ite_eq_left hh]
  · have hz : cut (i,h) v w (preHW q f) = cut (i,h-1) v (w-q) f := by
      funext z
      simp only [cut,preHW,ite_eq_right hh]
    simp only [Function.comp_apply,shuffleH,Equiv.coe_fn_mk,firstProj_cut,hz,shiftHW,ite_eq_right hh]

lemma firstProj_preChainW (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg (lineDeg d)) c) f) (D : Polynomial K) (M : ℕ) :
    firstProj π P (preChainW π D M f) ∘ shuffleH =
      chainW π D M (firstProj π P f ∘ shuffleH) := by
  have hs : OC (srcDeg (AuxDeg (lineDeg d)) c) ((π * (M:K)) • preHW (M-1) f) :=
    (hf.preHW _).const _
  rw [preChainW,firstProj_add hc he hp hP hπ (hf.preW π D) hs,
    firstProj_W hc he hp hP hπ hf,chainW,← firstProj_preHW]
  have ht : firstProj π P ((π * (M:K)) • preHW (M-1) f) =
      (π * (M:K)) • firstProj π P (preHW (M-1) f) :=
    funext fun z => congrFun (sourceYProj_const π P _ _) (packOut z)
  rw [ht]
  rfl

end
end FullMoment.Affine

namespace FullMoment.Affine
open FullMoment.Forms.Koszul
open scoped Classical
noncomputable section

variable {I : Type} {d : I → ℕ} {P : BiPoly} {π : K} {c : ℕ} {D : Polynomial K}

def chainMapVW (d : I → ℕ) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) :
    oc (srcDeg (lineDeg d) 1) →ₗ[K] oc (tagDeg d D) where
  toFun x := ⟨chainVWProj π D M x.val,OC.chainVWProj hd hπ M x.property⟩
  map_add' x y := Subtype.ext (chainVWProj_add hd hπ M x.property y.property)
  map_smul' a x := Subtype.ext (chainVWProj_const π D M a x.val)

lemma chainMapVW_surj (d : I → ℕ) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ) :
    Function.Surjective (chainMapVW d hd hπ M) := by
  intro y
  obtain ⟨f,hf,hfy⟩ := chainVW_surj hd hπ M y.property
  exact ⟨⟨f,hf⟩,Subtype.ext hfy⟩

def chainProj (π : K) (P : BiPoly) (D : Polynomial K) (M : ℕ)
    (f : Src (Aux (I × ℕ)) → K) : VTag (Out I P.natDegree) D → K :=
  chainVWProj π D M (firstProj π P f ∘ shuffleH)

lemma OC.chainProj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hd : Mono D) {f : Src (Aux (I × ℕ)) → K} (hf : OC (srcDeg (AuxDeg (lineDeg d)) c) f)
    (M : ℕ) : OC (tagDeg (outDeg d P.natDegree) D) (chainProj π P D M f) :=
  OC.chainVWProj hd hπ M ((shuffleMap d P.natDegree)
    ⟨_,hf.firstProj hc he hp hP hπ⟩).property

end
end FullMoment.Affine

namespace FullMoment.Forms.Koszul
open FullMoment.Affine Dwork Finset
open scoped Classical
noncomputable section
variable {I L : Type} [Fintype I] {V : Type} [AddCommGroup V] [Module K V]
    {A : Finset I} {y v w : I} {D : I → Module.End K V} {e : Order I}
    {d : L → ℕ} {P : BiPoly} {π : K} {c : ℕ} {D₀ : Polynomial K}

theorem chain_pair (hf : Flat e A D) (hv : v ∈ A) (hw : w ∈ A.erase v)
    (hd : Mono D₀) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (M : ℕ) (q : V ≃ₗ[K] oc (srcDeg (lineDeg d) 1))
    (hV : ∀ x, (q (D v x)).val = sourceV π D₀ (q x).val)
    (hW : ∀ x, (q (D w x)).val = chainW π D₀ M (q x).val) :
    ∃ E, Pair A v w D E ((chainMapVW d hd hπ M).comp q.toLinearMap) := by
  let p := (chainMapVW d hd hπ M).comp q.toLinearMap
  have hs : Function.Surjective p := (chainMapVW_surj d hd hπ M).comp q.surjective
  refine ⟨_,induced_pair hf hv hw ?_ ?_ hs ?_⟩
  · intro x z hx
    apply q.injective
    refine Subtype.ext (sourceV_inj hd hπ (q x).property (q z).property ?_)
    rw [← hV,← hV,hx]
  · intro x z hx
    have hsum : sourceV π D₀ (q x).val + chainW π D₀ M (q z).val = 0 := by
      rw [← hV,← hW]
      exact congrArg Subtype.val ((map_add q _ _).symm.trans ((congrArg q hx).trans (map_zero q)))
    obtain ⟨a,ha,_,heq⟩ := chainVW_closed hd hπ M (q x).property (q z).property hsum
    obtain ⟨u,hu⟩ := q.surjective ⟨a,ha⟩
    refine ⟨u,q.injective (Subtype.ext ?_)⟩
    rw [hV,hu]
    exact heq.symm
  · intro x
    rw [Subtype.ext_iff]
    change chainVWProj π D₀ M (q x).val = 0 ↔ _
    rw [← chainVW_exact hd hπ M (q x).property]
    constructor
    · rintro ⟨a,b,ha,hb,heq⟩
      obtain ⟨u,hu⟩ := q.surjective ⟨a,ha⟩
      obtain ⟨z,hz⟩ := q.surjective ⟨b,hb⟩
      refine ⟨u,z,q.injective (Subtype.ext ?_)⟩
      rw [map_add,Submodule.coe_add,hV,hW,hu,hz]
      exact heq
    · rintro ⟨u,z,rfl⟩
      refine ⟨_,_,(q u).property,(q z).property,?_⟩
      rw [map_add,Submodule.coe_add,hV,hW]

theorem chain_reduces (hf : Flat e A D) (hy : y ∈ A) (hv : v ∈ A.erase y)
    (hw : w ∈ (A.erase y).erase v)
    (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D₀) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (M : ℕ) (q : V ≃ₗ[K] oc (srcDeg (AuxDeg (lineDeg d)) c))
    (hY : ∀ x, (q (D y x)).val = sourceY π P (q x).val)
    (hV : ∀ x, (q (D v x)).val = preV π D₀ (q x).val)
    (hW : ∀ x, (q (D w x)).val = preChainW π D₀ M (q x).val) :
    ∃ E : I → Module.End K (oc (tagDeg (outDeg d P.natDegree) D₀)),
      Reduces A D (((A.erase y).erase v).erase w) E 3 ∧
        ∀ i ∈ ((A.erase y).erase v).erase w, ∀ x,
          (E i ⟨chainProj π P D₀ M (q x).val,OC.chainProj hc he hp hP hπ hd (q x).property M⟩).val =
            chainProj π P D₀ M (q (D i x)).val := by
  obtain ⟨F,hF⟩ := first_step hf hy hc he hp hP hπ q hY
  let s := shuffleMap d P.natDegree
  have hV' : ∀ x, (s (F v x)).val = sourceV π D₀ (s x).val := by
    intro x
    obtain ⟨z,rfl⟩ := hF.surj x
    rw [← hF.commute _ hv]
    change firstProj π P (q (D v z)).val ∘ shuffleH =
      sourceV π D₀ (firstProj π P (q z).val ∘ shuffleH)
    rw [hV,firstProj_V hc he hp hP hπ (q z).property]
    rfl
  have hW' : ∀ x, (s (F w x)).val = chainW π D₀ M (s x).val := by
    intro x
    obtain ⟨z,rfl⟩ := hF.surj x
    rw [← hF.commute _ (mem_of_mem_erase hw)]
    change firstProj π P (q (D w z)).val ∘ shuffleH =
      chainW π D₀ M (firstProj π P (q z).val ∘ shuffleH)
    rw [hW,firstProj_preChainW hc he hp hP hπ (q z).property]
  obtain ⟨E,hE⟩ := chain_pair (hF.flat hf) hv hw hd hπ M s hV' hW'
  refine ⟨E,hF.reduces.trans hE.reduces,fun i hi x => ?_⟩
  let p := (firstMap (lineDeg d) hc he hp hP hπ).comp q.toLinearMap
  have h := hE.commute i hi (p x)
  rw [← hF.commute i (mem_of_mem_erase (mem_of_mem_erase hi))] at h
  exact congrArg Subtype.val h.symm

end
end FullMoment.Forms.Koszul

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I J L X : Type} [Fintype I] [Fintype L] [Fintype J]

abbrev Five (L : Type) := Triple (Option (Option L))
abbrev FiveGroup (I L : Type) := Five L ≃ I

def flipFive : Five L ≃ Five L where
  toFun
    | none => some (some (some (some none)))
    | some none => some none
    | some (some none) => some (some (some none))
    | some (some (some none)) => some (some none)
    | some (some (some (some none))) => none
    | some (some (some (some (some i)))) => some (some (some (some (some i))))
  invFun
    | none => some (some (some (some none)))
    | some none => some none
    | some (some none) => some (some (some none))
    | some (some (some none)) => some (some none)
    | some (some (some (some none))) => none
    | some (some (some (some (some i)))) => some (some (some (some (some i))))
  left_inv z := by
    match z with
    | none | some none | some (some none) | some (some (some none)) |
      some (some (some (some none))) | some (some (some (some (some _)))) => rfl
  right_inv z := by
    match z with
    | none | some none | some (some none) | some (some (some none)) |
      some (some (some (some none))) | some (some (some (some (some _)))) => rfl

variable (e : FiveGroup I L) (r : X ≃ Index L)

abbrev vwGroup : FiveGroup I L := flipFive.trans e

def stackAux : Affine.Aux X ≃ Index (Option (Option L)) :=
  (Equiv.prodCongr ((Equiv.prodCongr r (Equiv.refl _)).trans
    (lineIndex (Equiv.refl _))) (Equiv.refl _)).trans (lineIndex (Equiv.refl _))

def packAux : Affine.Src (Affine.Aux X) ≃ Affine.Src (Index (Option (Option L))) :=
  Equiv.prodCongr (Equiv.prodCongr (stackAux r) (Equiv.refl _)) (Equiv.refl _)

abbrev asFive (f : PowerSeriesCoeffs I) : Affine.Src (Affine.Aux X) → K :=
  fun z => asSrc e f (packAux r z)

lemma sum_stackAux {d : X → ℕ} (hr : ∀ x, total (r x) = d x) (z : Affine.Aux X) :
    total (stackAux r z) = Affine.AuxDeg d z := by
  change total (lineIndex (Equiv.refl _) (lineIndex (Equiv.refl _) (r z.1.1,z.1.2),z.2)) = _
  rw [total_line]
  change total (lineIndex (Equiv.refl _) (r z.1.1,z.1.2)) + z.2 = _
  rw [total_line]
  change total (r z.1.1) + z.1.2 + z.2 = _
  rw [hr]
  rfl

lemma deg_packAux {d : X → ℕ} (hr : ∀ x, total (r x) = d x)
    (z : Affine.Src (Affine.Aux X)) (c : ℕ) :
    Affine.srcDeg total c (packAux r z) = Affine.srcDeg (Affine.AuxDeg d) c z := by
  change total (stackAux r z.1.1) + z.1.2 + (z.2.1 + c*z.2.2) = _
  rw [sum_stackAux r hr]
  rfl

lemma oc_asFive {d : X → ℕ} (hr : ∀ x, total (r x) = d x) {c : ℕ} (hc : 0 < c)
    (f : PowerSeriesCoeffs I) :
    Affine.OC (Affine.srcDeg (Affine.AuxDeg d) c) (asFive e r f) ↔ Affine.OC total f := by
  rw [← src_oc e hc]
  constructor
  · intro hf
    have ht : Affine.OC (Affine.srcDeg total c) (fun i => asFive e r f ((packAux r).symm i)) :=
      hf.select _ 0 (by intro z; rw [← deg_packAux r hr,Equiv.apply_symm_apply,add_zero])
    simpa only [asFive,Equiv.apply_symm_apply] using ht
  · intro hf
    exact hf.select (packAux r) 0 (fun z => by rw [deg_packAux r hr,add_zero])

def fiveEquiv {d : X → ℕ} (hr : ∀ x, total (r x) = d x) {c : ℕ} (hc : 0 < c) :
    Koszul.OCV I ≃ₗ[K] Koszul.oc (Affine.srcDeg (Affine.AuxDeg d) c) := by
  let f : Koszul.OCV I →ₗ[K] Koszul.oc (Affine.srcDeg (Affine.AuxDeg d) c) :=
    { toFun := fun x => ⟨asFive e r x.val,(oc_asFive e r hr hc x.val).mpr x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply asSrc_injective e
    funext z
    obtain ⟨z,rfl⟩ := (packAux r).surjective z
    exact congrFun (congrArg Subtype.val hxy) z
  · intro y
    obtain ⟨g,hg⟩ := asSrc_surj e (fun z => y.val ((packAux r).symm z))
    have he : asFive e r g = y.val := funext fun z => by
      rw [asFive,hg]
      exact congrArg y.val ((packAux r).symm_apply_apply z)
    exact ⟨⟨g,(oc_asFive e r hr hc g).mp (he.symm ▸ (show Affine.OC _ y.val from y.property))⟩,
      Subtype.ext he⟩

def flipAux (z : Affine.Src (Affine.Aux X)) : Affine.Src (Affine.Aux X) :=
  ((((z.1.1.1.1,z.1.2),z.2.2),z.1.1.1.2),z.2.1,z.1.1.2)

omit [Fintype I] [Fintype L] in
lemma src_flipAux (z : Affine.Src (Affine.Aux X)) :
    srcIndex (vwGroup e) (packAux r (flipAux z)) = srcIndex e (packAux r z) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  match j with
  | none | some none | some (some none) | some (some (some none)) |
    some (some (some (some none))) | some (some (some (some (some _)))) =>
    simp [srcIndex,vwGroup,flipFive,packAux,stackAux,srcCoord,flipAux,lineIndex]

omit [Fintype I] [Fintype L] in
lemma asFive_swap (f : PowerSeriesCoeffs I) (z : Affine.Src (Affine.Aux X)) :
    asFive (vwGroup e) r f z = asFive e r f (flipAux z) :=
  congrArg f (src_flipAux e r (flipAux z))

omit [Fintype L] in
lemma five_y (T R : Finset I) (b : J → K) (W : J → Index I) (P : Affine.BiPoly)
    (ht : major e ∈ T) (hp : YData e b W P) (f : PowerSeriesCoeffs I) :
    asFive e r (rawMixed T R b W (major e) f) =
      Affine.sourceY (dworkGamma 3) P (asFive e r f) := by
  funext z
  rw [asFive,mixed_y e T R b W P ht hp]
  rfl

omit [Fintype L] in
lemma five_v (T R : Finset I) (b : J → K) (W : J → Index I) (D : Polynomial K)
    (ht : major (vwGroup e) ∉ T) (hr : major (vwGroup e) ∉ R)
    (hp : VData (vwGroup e) b W D) (f : PowerSeriesCoeffs I) :
    asFive e r (rawMixed T R b W (major (vwGroup e)) f) =
      Affine.preV (dworkGamma 3) D (asFive e r f) := by
  have h : asFive (vwGroup e) r (rawMixed T R b W (major (vwGroup e)) f) =
      Affine.sourceV (dworkGamma 3) D (asFive (vwGroup e) r f) := by
    funext z
    rw [asFive,mixed_v (vwGroup e) T R b W D ht hr hp]
    rfl
  funext z
  rw [show asFive (vwGroup e) r f = _ from funext (asFive_swap e r f)] at h
  have hh := congrFun h (flipAux z)
  rw [asFive_swap e r] at hh
  exact hh

omit [Fintype L] in
lemma five_w (T R : Finset I) (b : J → K) (W : J → Index I) (D : Polynomial K)
    (ht : minor (vwGroup e) ∉ T) (hr : minor (vwGroup e) ∉ R)
    (hp : WData (vwGroup e) b W D) (f : PowerSeriesCoeffs I) :
    asFive e r (rawMixed T R b W (minor (vwGroup e)) f) =
      Affine.preW (dworkGamma 3) D (asFive e r f) := by
  have h : asFive (vwGroup e) r (rawMixed T R b W (minor (vwGroup e)) f) =
      Affine.sourceW (dworkGamma 3) D (asFive (vwGroup e) r f) := by
    funext z
    rw [asFive,mixed_w (vwGroup e) T R b W D ht hr hp]
    rfl
  funext z
  rw [show asFive (vwGroup e) r f = _ from funext (asFive_swap e r f)] at h
  have hh := congrFun h (flipAux z)
  rw [asFive_swap e r] at hh
  refine Eq.trans hh ?_
  unfold Affine.sourceW Affine.preW
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Affine.vPrev]
  rw [mul_ite,mul_zero]
  rfl

end
end FullMoment.Forms

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I J L : Type} [Fintype I] [Fintype L] [Fintype J]

variable (e : FiveGroup I (Option L))

abbrev hLoc := e (some (some (some (some (some none)))))
abbrev residual : (Index L × ℕ) ≃ Index (Option L) := lineIndex (Equiv.refl _)
abbrev auxH (z : Affine.Src (Affine.Aux (Index L × ℕ))) := packAux residual z
abbrev termHW (q : ℕ) := coord (hLoc e) + q • coord (minor (vwGroup e))

omit [Fintype I] [Fintype L] in
lemma auxHW_le (q : ℕ) (z : Affine.Src (Affine.Aux (Index L × ℕ))) :
    termHW e q ≤ srcIndex e (auxH z) ↔ 1 ≤ z.1.1.1.1.2 ∧ q ≤ z.1.1.2 := by
  constructor
  · intro h
    simpa [termHW,hLoc,vwGroup,flipFive,minor,coord,srcIndex,auxH,packAux,stackAux,
      residual,lineIndex,srcCoord] using And.intro (h (hLoc e)) (h (minor (vwGroup e)))
  · rintro ⟨hh,hw⟩ i
    obtain ⟨j,rfl⟩ := e.surjective i
    match j with
    | none | some none | some (some none) | some (some (some none)) |
      some (some (some (some none))) | some (some (some (some (some none)))) |
      some (some (some (some (some (some _))))) =>
      simp [termHW,hLoc,vwGroup,flipFive,minor,coord,srcIndex,auxH,packAux,stackAux,
        residual,lineIndex,srcCoord,hh,hw]

omit [Fintype I] [Fintype L] in
lemma auxHW_sub (q : ℕ) (z : Affine.Src (Affine.Aux (Index L × ℕ))) :
    srcIndex e (auxH z) - termHW e q =
      srcIndex e (auxH (((((z.1.1.1.1.1,z.1.1.1.1.2-1),z.1.1.1.2),z.1.1.2-q),z.1.2),z.2)) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  match j with
  | none | some none | some (some none) | some (some (some none)) |
    some (some (some (some none))) | some (some (some (some (some none)))) |
    some (some (some (some (some (some _))))) =>
    simp [termHW,hLoc,vwGroup,flipFive,minor,coord,srcIndex,auxH,packAux,stackAux,
      residual,lineIndex,srcCoord]

omit [Fintype L] in
lemma asFive_perturb (M : ℕ) (f : PowerSeriesCoeffs I) :
    asFive e residual (wPerturb (vwGroup e) (hLoc e) M 1 f) =
      (dworkGamma 3 * (M:K)) • Affine.preHW (M-1) (asFive e residual f) := by
  funext z
  rw [wPerturb,mul_one]
  change (dworkGamma 3 * (M:K)) *
      (if termHW e (M-1) ≤ srcIndex e (auxH z)
        then f (srcIndex e (auxH z) - termHW e (M-1)) else 0) = _
  simp only [auxHW_sub,auxHW_le]
  by_cases h : z.1.1.1.1.2 = 0 ∨ z.1.1.2 < M-1
  · rw [ite_eq_right (by omega),Pi.smul_apply,Affine.preHW,ite_eq_left h]
    rfl
  · rw [ite_eq_left (by omega),Pi.smul_apply,Affine.preHW,ite_eq_right h]
    rfl

omit [Fintype L] in
theorem five_chainW (T R : Finset I) (b : J → K) (W : J → Index I) (D : Polynomial K)
    (M : ℕ) (hm : 0 < M) (ht : minor (vwGroup e) ∉ T) (hr : minor (vwGroup e) ∉ R)
    (hp : WDataChain (vwGroup e) b W D (hLoc e) M 1) (f : PowerSeriesCoeffs I) :
    asFive e residual (rawMixed T R b W (minor (vwGroup e)) f) =
      Affine.preChainW (dworkGamma 3) D M (asFive e residual f) := by
  have h : asFive (vwGroup e) residual (rawMixed T R b W (minor (vwGroup e)) f) =
      Affine.sourceW (dworkGamma 3) D (asFive (vwGroup e) residual f) +
      asFive (vwGroup e) residual (wPerturb (vwGroup e) (hLoc e) M 1 f) := by
    funext z
    rw [asFive,mixed_w_chain (vwGroup e) T R b W D _ M 1 hm ht hr hp]
    rfl
  rw [Affine.preChainW,← asFive_perturb]
  funext z
  rw [show asFive (vwGroup e) residual f = _ from funext (asFive_swap e residual f)] at h
  have hh := congrFun h (flipAux z)
  rw [asFive_swap e residual,Pi.add_apply,asFive_swap e residual] at hh
  refine Eq.trans hh ?_
  rw [Pi.add_apply]
  congr 1
  unfold Affine.sourceW Affine.preW
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Affine.vPrev]
  rw [mul_ite,mul_zero]
  rfl

end
end FullMoment.Forms
