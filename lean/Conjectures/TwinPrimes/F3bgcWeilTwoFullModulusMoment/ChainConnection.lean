import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Relative
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Abel

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {D : Polynomial K}

lemma pow_deriv_mul (D : Polynomial K) (q : ℕ) :
    D * derivative (D^q) = C (q:K) * (derivative D * D^q) := by
  cases q with
  | zero => simp
  | succ q =>
    rw [derivative_pow,Nat.succ_sub_one,pow_succ]
    ring

lemma monoCol_pred (hd : Mono D) (n : ℕ) :
    derivative (X^(n % D.natDegree)) * D^(n/D.natDegree) =
      C ((n % D.natDegree:ℕ):K) * monoCol D (n-1) := by
  rw [derivative_X_pow]
  by_cases h : n % D.natDegree = 0
  · simp [h]
  have he := Nat.mod_add_div n D.natDegree
  have ht : n % D.natDegree-1 < D.natDegree := by
    have := Nat.mod_lt n hd.pos
    omega
  have h₁ : (n-1) % D.natDegree = n % D.natDegree-1 := by
    rw [show n-1 = n % D.natDegree-1+D.natDegree*(n/D.natDegree) by omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  have h₂ : (n-1)/D.natDegree = n/D.natDegree := by
    rw [show n-1 = n % D.natDegree-1+D.natDegree*(n/D.natDegree) by omega,
      Nat.add_mul_div_left _ _ hd.pos,Nat.div_eq_of_lt ht,zero_add]
  rw [monoCol,h₁,h₂,mul_assoc]

lemma monoCol_chain (hd : Mono D) (n : ℕ) :
    D * derivative (monoCol D n) =
      C ((n % D.natDegree:ℕ):K) * (D * monoCol D (n-1)) +
      C ((n/D.natDegree:ℕ):K) * (derivative D * monoCol D n) := by
  conv_lhs => rw [monoCol,derivative_mul,mul_add,monoCol_pred hd,mul_left_comm D (X^_),
    pow_deriv_mul]
  conv_rhs => rhs; rhs; rhs; rw [monoCol]
  ring

def basisSlope (e : ℕ) (x : Seq) : Seq :=
  fun n => (((n+1) % e:ℕ):K) * x (n+1)

def basisEuler (e : ℕ) (x : Seq) : Seq :=
  fun n => ((n/e:ℕ):K) * x n

lemma OC.basisSlope {x : Seq} (hx : OC id x) (e : ℕ) : OC id (basisSlope e x) :=
  (hx.select (e := id) (fun n => n+1) 0 (by simp)).moves (fun n => (n+1) % e)

lemma OC.basisEuler {x : Seq} (hx : OC id x) (e : ℕ) : OC id (basisEuler e x) :=
  hx.moves (fun n => n/e)

lemma mulD_sum (D : Polynomial K) (a : ℕ → Polynomial K) (x y : Seq) (k : ℕ)
    (h : ∀ j, HasSum (fun n => (a n).coeff j * x n) (y j)) :
    HasSum (fun n => (D * a n).coeff k * x n) (mulD D y k) := by
  simp only [mulD,coeff_mul,Finset.sum_mul,mul_assoc]
  exact hasSum_sum (fun p _ => (h p.2).mul_left (D.coeff p.1))

lemma monoAct_sum (hd : Mono D) {x : Seq} (hx : OC id x) (j : ℕ) :
    HasSum (fun n => (monoCol D n).coeff j * x n) (act (monoMat D) x j) :=
  ((hd.tri.columns.row_oc hx j).summable nat_proper).hasSum

lemma monoSlope_sum (hd : Mono D) {x : Seq} (hx : OC id x) (j : ℕ) :
    HasSum (fun n => (derivative (monoCol D n)).coeff j * x n)
      (slope (act (monoMat D) x) j) := by
  have hs := (monoAct_sum hd hx (j+1)).mul_left ((j+1:ℕ):K)
  apply HasSum.congr_fun hs
  intro n
  rw [coeff_derivative,Nat.cast_succ]
  ring

lemma monoPred_sum (hd : Mono D) {x : Seq} (hx : OC id x) (j : ℕ) :
    HasSum (fun n => (C ((n % D.natDegree:ℕ):K) * (D * monoCol D (n-1))).coeff j * x n)
      (mulD D (act (monoMat D) (basisSlope D.natDegree x)) j) := by
  let H := fun n : ℕ =>
    (C ((n % D.natDegree:ℕ):K) * (D * monoCol D (n-1))).coeff j * x n
  have hi : Function.Injective (fun n : ℕ => n+1) := fun _ _ h => Nat.add_right_cancel h
  have hz (n : ℕ) (hn : n ∉ Set.range (fun n : ℕ => n+1)) : H n = 0 := by
    cases n with
    | zero => simp [H]
    | succ k => exact (hn ⟨k,rfl⟩).elim
  apply (hi.hasSum_iff hz).mp
  apply HasSum.congr_fun (mulD_sum D (monoCol D) _ _ j (monoAct_sum hd (hx.basisSlope _)))
  intro n
  simp only [Function.comp_apply,H,Nat.add_sub_cancel,coeff_C_mul,basisSlope]
  ring

theorem monoAct_chain (hd : Mono D) {x : Seq} (hx : OC id x) :
    mulD D (slope (act (monoMat D) x)) =
      mulD D (act (monoMat D) (basisSlope D.natDegree x)) +
      mulD (derivative D) (act (monoMat D) (basisEuler D.natDegree x)) := by
  funext j
  have h₁ := mulD_sum D (fun n => derivative (monoCol D n)) x _ j (monoSlope_sum hd hx)
  have h₂ := (monoPred_sum hd hx j).add (mulD_sum (derivative D) (monoCol D) _ _ j
    (monoAct_sum hd (hx.basisEuler D.natDegree)))
  apply h₁.unique
  apply HasSum.congr_fun h₂
  intro n
  rw [monoCol_chain hd,coeff_add,add_mul,coeff_C_mul,coeff_C_mul,basisEuler]
  ring

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {e : ℕ}

def byU (g : Src I → K) : Src I → K :=
  fun z => if z.2.1 = 0 then 0 else g (z.1,z.2.1-1,z.2.2)

def basisLower (g : Src (I × Fin e) → K) : Src (I × Fin e) → K :=
  fun z => if h : z.1.1.2.val+1 < e then
    ((z.1.1.2.val+1:ℕ):K)*g (((z.1.1.1,⟨z.1.1.2.val+1,h⟩),z.1.2),z.2) else 0

def derivT (g : Src I → K) : Src I → K :=
  fun z => ((z.2.1+1:ℕ):K) * g (z.1,z.2.1+1,z.2.2)

def degU (g : Src I → K) : Src I → K := fun z => (z.2.1:K) * g z

def degW (g : Src I → K) : Src I → K := fun z => (z.2.2:K) * g z

def relOrd (g : Src I → K) : Src I → K :=
  fun z => ((z.2.1:K) - (z.2.2:K) - 1) * g z

lemma OC.byU {g : Src I → K} (hg : OC (srcDeg d 1) g) : OC (srcDeg d 1) (byU g) :=
  (hg.select (e := srcDeg d 1) (fun z => (z.1,z.2.1-1,z.2.2)) 1
    (by intro z; simp only [srcDeg,pairWt,xdeg]; omega)).zero_if (fun z => z.2.1 = 0)

lemma OC.derivT {g : Src I → K} (hg : OC (srcDeg d 1) g) :
    OC (srcDeg d 1) (derivT g) :=
  (hg.select (e := srcDeg d 1) (fun z => (z.1,z.2.1+1,z.2.2)) 0
    (by intro z; simp only [srcDeg,pairWt,xdeg]; omega)).moves (fun z => z.2.1+1)

lemma OC.relOrd {g : Src I → K} (hg : OC (srcDeg d 1) g) :
    OC (srcDeg d 1) (relOrd g) := by
  have hh : FullMoment.Affine.relOrd g = fun z =>
      ((z.2.1:K)*g z - (z.2.2:K)*g z) - g z := by
    funext z
    simp [FullMoment.Affine.relOrd,sub_mul]
  rw [hh]
  exact ((hg.moves (fun z => z.2.1)).sub (hg.moves (fun z => z.2.2))).sub hg

lemma OC.basisLower {g : Src (I × Fin e) → K}
    (hg : OC (srcDeg (frontDeg d e) 1) g) :
    OC (srcDeg (frontDeg d e) 1) (basisLower g) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hg⟩ := hg
  refine ⟨ρ,C,hρ,hρ1,hC,fun z => ?_⟩
  unfold FullMoment.Affine.basisLower
  split
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K _)).trans ((hg _).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ.le hρ1.le (by
        simp only [srcDeg,pairWt,frontDeg,lineDeg]; omega)) hC
  rw [norm_zero]
  positivity

lemma spread_lower (he : 0 < e) (g : Src (I × Fin e) → K) (i : I × ℕ) (w : ℕ) :
    tRow (spread he (basisLower g)) i w = basisSlope e (tRow (spread he g) i w) := by
  funext n
  have h₀ := Nat.mod_add_div n e
  have h₁ := Nat.mod_lt n he
  by_cases h : n % e+1 < e
  · have hx : (n+1) % e = n % e+1 := by
      conv_lhs => rw [show n+1 = n % e+1 + e*(n/e) by omega]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    have hy : (n+1)/e = n/e := by
      conv_lhs => rw [show n+1 = n % e+1 + e*(n/e) by omega]
      rw [Nat.add_mul_div_left _ _ he,Nat.div_eq_of_lt h,zero_add]
    unfold basisSlope tRow spread groupT basisLower
    dsimp only
    rw [dite_eq_left h]
    simp only [hx,hy]
  have hx : (n+1) % e = 0 := by
    rw [show n+1 = e*(n/e+1) by rw [Nat.mul_add,Nat.mul_one]; omega,Nat.mul_mod_right]
  unfold basisSlope tRow spread groupT basisLower
  dsimp only
  rw [dite_eq_right h]
  simp only [hx,Nat.cast_zero,zero_mul]

lemma toT_mulD (hd : Mono D) {g : Src (I × Fin D.natDegree) → K}
    (hg : OC (srcDeg (frontDeg d D.natDegree) 1) g) :
    baseMul D (toT hd g) = toT hd (byU g) := by
  funext z
  have hs : tRow (spread hd.pos (byU g)) z.1 z.2.2 =
      shiftD D.natDegree (tRow (spread hd.pos g) z.1 z.2.2) := by
    funext n
    rw [spread_down hd.pos g z.1.1 z.1.2]
    rfl
  change mulD D (act (monoMat D) (tRow (spread hd.pos g) z.1 z.2.2)) z.2.1 =
    act (monoMat D) (tRow (spread hd.pos (byU g)) z.1 z.2.2) z.2.1
  rw [hs,hd.mul_act ((hg.spread hd.pos).tRow _ _)]

lemma toT_chain (hd : Mono D) {g : Src (I × Fin D.natDegree) → K}
    (hg : OC (srcDeg (frontDeg d D.natDegree) 1) g) :
    baseMul D (derivT (toT hd g)) =
      baseMul D (toT hd (basisLower g)) + baseMul (derivative D) (toT hd (degU g)) := by
  funext z
  let u := tRow (spread hd.pos g) z.1 z.2.2
  have hn : tRow (spread hd.pos (degU g)) z.1 z.2.2 = basisEuler D.natDegree u := rfl
  change mulD D (slope (act (monoMat D) u)) z.2.1 =
    mulD D (act (monoMat D) (tRow (spread hd.pos (basisLower g)) z.1 z.2.2)) z.2.1 +
    mulD (derivative D) (act (monoMat D) (tRow (spread hd.pos (degU g)) z.1 z.2.2)) z.2.1
  rw [hn,spread_lower]
  exact congrFun (monoAct_chain hd ((hg.spread hd.pos).tRow _ _)) z.2.1

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {f : Src I → K} {D : Polynomial K} {π : K}

lemma toU_base (hd : Mono D) (hf : OC (srcDeg d 1) f) :
    toU D (baseMul D f) = byU (toU D f) := by
  have h := toT_mulD hd (hf.toU hd)
  rw [toT_toU hd hf] at h
  rw [h,toU_toT hd (hf.toU hd).byU]

lemma ray_byU_pos (f : Src I → K) (i : I) (b : ℕ) {ℓ : ℤ} (h : 0 < ℓ) :
    ray (byU f) i b ℓ = ray f i b (ℓ-1) := by
  funext n
  have h₁ : (-(ℓ-1)).toNat = 0 := by omega
  have h₂ : (-ℓ).toNat = 0 := by omega
  unfold ray collect coord along toAxis byU
  dsimp only
  rw [h₁,h₂,ite_eq_right (by omega : ¬ (ℓ.toNat+n=0)),
    show ℓ.toNat+n-1 = (ℓ-1).toNat+n by omega]

lemma ray_byU_neg (f : Src I → K) (i : I) (b : ℕ) {ℓ : ℤ} (h : ℓ ≤ 0) :
    ray (byU f) i b ℓ = bump (ray f i b (ℓ-1)) := by
  funext n
  have h₁ : (-(ℓ-1)).toNat = (-ℓ).toNat+1 := by omega
  have h₂ : (ℓ-1).toNat = 0 := by omega
  have h₃ : ℓ.toNat = 0 := by omega
  simp only [ray,collect,coord,along,toAxis,byU,bump,h₁,h₂,h₃,zero_add]
  cases n with
  | zero => simp
  | succ n => rw [show (-ℓ).toNat+n.succ = (-ℓ).toNat+1+n by omega]; simp

lemma vProj_byU (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (srcDeg d 1) f)
    (i : I × Fin D.natDegree) (ℓ : ℤ) (n : ℕ) :
    vProj π (forward D 0 (baseMul D f)) ((i,ℓ),n) =
      if ℓ ≤ 0 then plus (fun j => vProj π (forward D 0 f) ((i,ℓ-1),j)) n
      else vProj π (forward D 0 f) ((i,ℓ-1),n) := by
  by_cases h : ℓ ≤ 0
  · rw [ite_eq_left h]
    have hu := hf.forward hd 0
    have eq (a b : ℕ) : forward D 0 (baseMul D f) ((i,ℓ),a,b) =
        (forward D 0 f + mulS (forward D 0 f)) ((i,ℓ-1),a,b) := by
      simp only [forward,toU_base hd hf,toPair_apply,add_zero,ray_byU_neg _ _ _ h,
        trans1_bump ((hf.toU hd).ray i b (ℓ-1)),bump,Pi.add_apply,mulS]
    rw [vProj_at π _ _ _ _ eq n,vProj_add hπ hu hu.mulS,Pi.add_apply,
      vProj_mulS hπ hu]
    rfl
  rw [ite_eq_right h]
  apply vProj_at
  intro a b
  simp only [forward,toU_base hd hf,toPair_apply,add_zero,ray_byU_pos _ _ _ (lt_of_not_ge h)]

lemma normal_byU (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (srcDeg d 1) f)
    (i : I × Fin D.natDegree) (ℓ : ℤ) :
    (fun n => normal π D 0 (baseMul D f) ((i,ℓ),n)) =
      (fun n => normal π D 0 f ((i,ℓ-1),n)) := by
  rw [normal_apply,normal_apply]
  simp_rw [vProj_byU hd hπ hf]
  by_cases h : ℓ ≤ 0
  · have h₁ : factor 0 (i,ℓ-1) = factor 0 (i,ℓ)+1 := by simp only [factor]; omega
    simp only [ite_eq_left h,h₁,pow_succ,mul_apply_eq_comp]
    rfl
  have h₁ : factor 0 (i,ℓ) = 0 := by simp only [factor]; omega
  have h₂ : factor 0 (i,ℓ-1) = 0 := by simp only [factor]; omega
  simp only [ite_eq_right h,h₁,h₂,pow_zero,one_apply_eq_self]

lemma normal_byU_one (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (srcDeg d 1) f)
    (i : I × Fin D.natDegree) (ℓ : ℤ) :
    (fun n => normal π D 1 (baseMul D f) ((i,ℓ),n)) =
      (fun n => normal π D 1 f ((i,ℓ-1),n)) := by
  rw [normal_one,normal_one,normal_byU hd hπ hf,add_sub_cancel_right,sub_add_cancel]

def shiftU (q : VTag I D → K) : VTag I D → K := fun p => q (p.1,p.2-1)
def unshiftU (q : VTag I D → K) : VTag I D → K := fun p => q (p.1,p.2+1)

lemma unshift_shift (q : VTag I D → K) : unshiftU (shiftU q) = q := by
  funext z
  simp [shiftU,unshiftU]

lemma shift_unshift (q : VTag I D → K) : shiftU (unshiftU q) = q := by
  funext z
  simp [shiftU,unshiftU]

theorem chainVWProj_base (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (M : ℕ) {g : Src (I × ℕ) → K} (hg : OC (srcDeg (lineDeg d) 1) g) :
    chainVWProj π D M (baseMul D g) = shiftU (chainVWProj π D M g) := by
  funext p
  unfold chainVWProj res0 twistV shiftU expTwist
  refine congrFun (Finset.sum_congr rfl (fun j _ => ?_)) 0
  rw [expTerm,expTerm]
  have hh : getS (vTag π D 1 (baseMul D g)) (slide M j p) =
      getS (vTag π D 1 g) (slide M j (p.1,p.2-1)) := by
    unfold getS vTag
    simp only [slide,byTag]
    rw [normal_byU_one hd hπ hg,show p.2+((M*j:ℕ):ℤ)-1 = p.2-1+((M*j:ℕ):ℤ) by omega]
  rw [hh]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}

def byV (f : Src I → K) : Src I → K :=
  fun z => if z.1.2 = 0 then 0 else f ((z.1.1,z.1.2-1),z.2)

def dv (f : Src I → K) : Src I → K :=
  fun z => ((z.1.2+1:ℕ):K)*f ((z.1.1,z.1.2+1),z.2)

def dw (f : Src I → K) : Src I → K :=
  fun z => ((z.2.2+1:ℕ):K)*f (z.1,z.2.1,z.2.2+1)

def sourceT (π : K) (D : Polynomial K) (f : Src I → K) : Src I → K :=
  derivT f + π • baseMul (derivative D) (byV (byW f))

lemma OC.byV {f : Src I → K} (hf : OC (srcDeg d 1) f) :
    OC (srcDeg d 1) (byV f) :=
  (hf.select (e := srcDeg d 1) (fun z => ((z.1.1,z.1.2-1),z.2)) 1
    (by intro z; simp only [srcDeg,pairWt,lineDeg]; omega)).zero_if (fun z => z.1.2 = 0)

lemma OC.sourceT (π : K) (D : Polynomial K) {f : Src I → K} (hf : OC (srcDeg d 1) f) :
    OC (srcDeg d 1) (sourceT π D f) :=
  hf.derivT.add ((hf.byW.byV.baseMul (derivative D)).const π)

lemma sourceV_aux (π : K) (D : Polynomial K) (f : Src I → K) :
    sourceV π D f = dv f + π • (byW (baseMul D f) - f) := rfl

lemma sourceW_aux (π : K) (D : Polynomial K) (f : Src I → K) :
    sourceW π D f = dw f + π • byV (baseMul D f) := by
  funext z
  simp only [sourceW,dw,byV,baseMul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_zero]

lemma baseMul_byV (A : Polynomial K) (f : Src I → K) :
    baseMul A (byV f) = byV (baseMul A f) := by
  funext z
  by_cases h : z.1.2 = 0 <;> simp [baseMul,byV,h,mulD]

lemma baseMul_byW (A : Polynomial K) (f : Src I → K) :
    baseMul A (byW f) = byW (baseMul A f) := by
  funext z
  by_cases h : z.2.2 = 0 <;> simp [baseMul,byW,h,mulD]

lemma baseMul_dv (A : Polynomial K) (f : Src I → K) :
    baseMul A (dv f) = dv (baseMul A f) := by
  funext z
  exact mulD_const A (fun n => f ((z.1.1,z.1.2+1),n,z.2.2)) ((z.1.2+1:ℕ):K) z.2.1

lemma baseMul_dw (A : Polynomial K) (f : Src I → K) :
    baseMul A (dw f) = dw (baseMul A f) := by
  funext z
  exact mulD_const A (fun n => f (z.1,n,z.2.2+1)) ((z.2.2+1:ℕ):K) z.2.1

lemma baseMul_shiftHW (A : Polynomial K) (M : ℕ) (f : Src (I × ℕ) → K) :
    baseMul A (shiftHW M f) = shiftHW M (baseMul A f) := by
  funext z
  by_cases h : z.1.1.2 = 0 ∨ z.2.2 < M <;> simp [baseMul,shiftHW,h,mulD]

lemma baseMul_srcV (A : Polynomial K) (π : K) (D : Polynomial K) (f : Src I → K) :
    baseMul A (sourceV π D f) = sourceV π D (baseMul A f) := by
  rw [sourceV_aux,sourceV_aux,baseMul_plus,baseMul_const,baseMul_minus,
    baseMul_dv,baseMul_byW,baseMul_comm A D]

lemma baseMul_srcW (A : Polynomial K) (π : K) (D : Polynomial K) (f : Src I → K) :
    baseMul A (sourceW π D f) = sourceW π D (baseMul A f) := by
  rw [sourceW_aux,sourceW_aux,baseMul_plus,baseMul_const,
    baseMul_dw,baseMul_byV,baseMul_comm A D]

lemma baseMul_chainW (A : Polynomial K) (π : K) (D : Polynomial K) (M : ℕ)
    (f : Src (I × ℕ) → K) :
    baseMul A (chainW π D M f) = chainW π D M (baseMul A f) := by
  rw [chainW,chainW,baseMul_plus,baseMul_const,baseMul_srcW,baseMul_shiftHW]

lemma srcW_byW (π : K) (D : Polynomial K) (f : Src I → K) :
    sourceW π D (byW f) = degW f + f + π • baseMul D (byV (byW f)) := by
  rw [sourceW_aux,← baseMul_byV]
  have he : dw (byW f) = degW f + f := by
    funext z
    simp [dw,byW,degW,add_mul]
  rw [he]

lemma shiftHW_byW (M : ℕ) (f : Src (I × ℕ) → K) :
    shiftHW M (byW f) = shiftHW (M+1) f := by
  funext z
  by_cases h : z.1.1.2 = 0
  · simp [shiftHW,h]
  rcases lt_trichotomy z.2.2 M with ht | ht | ht
  · simp [shiftHW,h,ht,show z.2.2 < M+1 by omega]
  · simp [shiftHW,h,ht,byW]
  simp [shiftHW,byW,h,show ¬ z.2.2 < M+1 by omega,show ¬ z.2.2 < M by omega,
    show ¬ z.2.2-M = 0 by omega,Nat.sub_sub]

lemma chainW_byW (π : K) (D : Polynomial K) (M : ℕ) (f : Src (I × ℕ) → K) :
    chainW π D M (byW f) = degW f + f + π • baseMul D (byV (byW f)) +
      (M:K) • (π • shiftHW M f) := by
  rw [chainW,srcW_byW,smul_smul,mul_comm (M:K) π]
  cases M with
  | zero => simp
  | succ M => rw [Nat.succ_sub_one,shiftHW_byW]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}

lemma normal_component (π : K) (D : Polynomial K) (f g : Src I → K)
    (i j : I × Fin D.natDegree) (ℓ : ℤ) (a : K)
    (h : ∀ b u w : ℕ, (u:ℤ) - w = ℓ+1 →
      toU D f ((i,b),u,w) = a * toU D g ((j,b),u,w)) :
    (fun n => normal π D 1 f ((i,ℓ),n)) = a • (fun n => normal π D 1 g ((j,ℓ),n)) := by
  have hr (b : ℕ) : ray (toU D f) i b (ℓ+1) = fun k => a * ray (toU D g) j b (ℓ+1) k := by
    funext k
    unfold ray collect coord along toAxis
    dsimp only
    exact h b _ _ (by omega)
  have ht (x b : ℕ) : forward D 1 f ((i,ℓ),x,b) = a * forward D 1 g ((j,ℓ),x,b) := by
    rw [forward,forward,toPair_apply,toPair_apply,hr,trans1_const]
  have hv (n : ℕ) : vProj π (forward D 1 f) ((i,ℓ),n) =
      a * vProj π (forward D 1 g) ((j,ℓ),n) := by
    simp only [vProj,tailD,Scale,along,ht,lastIdx]
    rw [← tsum_mul_left]
    exact tsum_congr fun k => mul_left_comm _ _ _
  rw [normal_apply,normal_apply,← map_smul]
  simp only [hv,factor]
  rfl

lemma chainVWProj_component (π : K) (D : Polynomial K) (M : ℕ)
    (f g : Src (I × ℕ) → K) (i j : I × Fin D.natDegree)
    (a : K) (h : ∀ h b u w : ℕ, toU D f ((((i.1,h),i.2),b),u,w) =
      a * toU D g ((((j.1,h),j.2),b),u,w)) (b : ℕ) (ℓ : ℤ) :
    chainVWProj π D M f ((i,b),ℓ) = a * chainVWProj π D M g ((j,b),ℓ) := by
  have hh (k : ℕ) : getS (vTag π D 1 f) (slide M k ((i,b),ℓ)) =
      a • getS (vTag π D 1 g) (slide M k ((j,b),ℓ)) :=
    normal_component π D f g ((i.1,b-k),i.2) ((j.1,b-k),j.2) (ℓ+((M*k:ℕ):ℤ)) a
      (fun x u w _ => h _ x u w)
  unfold chainVWProj res0 twistV expTwist
  rw [Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [expTerm,expTerm,hh,map_smul,smul_comm]
  rfl

def redLower (D : Polynomial K) (g : VTag I D → K) : VTag I D → K :=
  fun z => if h : z.1.1.2.val+1 < D.natDegree then
    ((z.1.1.2.val+1:ℕ):K)*g (((z.1.1.1,⟨z.1.1.2.val+1,h⟩),z.1.2),z.2) else 0

lemma chainVWProj_lower (hd : Mono D) (π : K) (M : ℕ)
    {f : Src (I × ℕ) → K} (hf : OC (srcDeg (lineDeg d) 1) f) :
    chainVWProj π D M (toT hd (basisLower (toU D f))) =
      redLower D (chainVWProj π D M f) := by
  funext z
  obtain ⟨⟨⟨i,r⟩,b⟩,ℓ⟩ := z
  unfold redLower
  dsimp only
  by_cases hr : r.val+1 < D.natDegree
  · rw [dite_eq_left hr]
    apply chainVWProj_component
    intro h k u w
    rw [toU_toT hd (hf.toU hd).basisLower]
    unfold basisLower
    dsimp only
    rw [dite_eq_left hr]
  rw [dite_eq_right hr]
  have hv := chainVWProj_component π D M (toT hd (basisLower (toU D f))) f
    (i,r) (i,r) 0 (by
      intro h k u w
      rw [toU_toT hd (hf.toU hd).basisLower,zero_mul]
      unfold basisLower
      dsimp only
      rw [dite_eq_right hr]) b ℓ
  exact hv.trans (zero_mul _)

lemma vTag_ord (hd : Mono D) (π : K)
    {f : Src (I × ℕ) → K} (hf : OC (srcDeg (lineDeg d) 1) f) :
    vTag π D 1 (toT hd (relOrd (toU D f))) =
      rowMap (eulerWeight (fun p => p.2)) (vTag π D 1 f) := by
  funext z
  obtain ⟨p,n⟩ := z
  refine congrFun (normal_component π D _ _ (byTag D p).1 (byTag D p).1 p.2
    (p.2:K) ?_) n
  intro b u w h
  rw [toU_toT hd (hf.toU hd).relOrd]
  have h' : (u:K) - (w:K) = (p.2:K) + 1 := by exact_mod_cast h
  simp only [relOrd,h',add_sub_cancel_right]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}
variable {f : Src (I × ℕ) → K}

def liftV (π : K) (q : Line I) : Row I :=
  Scale lastIdx (fun n => (vOut π n)⁻¹) (vAxis q)

lemma OC.liftV (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) {q : Line I} (hq : OC (lineDeg d) q) :
    OC (pairDeg d) (liftV π q) :=
  hq.vAxis.scale (vOut_regular hπ).inv (lastIdx_le d)

lemma liftV_proj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (q : Line I) :
    vProj π (liftV π q) = q := by
  have hs : Scale lastIdx (vOut π) (liftV π q) = vAxis q :=
    funext fun z => mul_inv_cancel_left₀ ((vOut_regular hπ).ne (lastIdx z)) _
  funext z
  simp [vProj,hs,tailD,along,vAxis]

def repNormal (π : K) (hd : Mono D) (q : Line (UVCore I D)) : Src I → K :=
  backward hd 1 (liftV π (fiberIter minus (factor 1) q))

lemma OC.repNormal (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hd : Mono D)
    {q : Line (UVCore I D)} (hq : OC (lineDeg (uvDeg d D)) q) :
    OC (srcDeg d 1) (repNormal π hd q) :=
  ((minus_bound.lift (factor 1) hq).liftV hπ).backward hd 1

lemma repNormal_proj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hd : Mono D)
    {q : Line (UVCore I D)} (hq : OC (lineDeg (uvDeg d D)) q) :
    normal π D 1 (repNormal π hd q) = q := by
  rw [normal,repNormal,forward_back hd 1 ((minus_bound.lift (factor 1) hq).liftV hπ),
    liftV_proj hπ,ppUnit_right _ hq]

def tagLift (D : Polynomial K) (q : Line (VTag I D)) : Line (UVCore (I × ℕ) D) :=
  fun z => q (unTag D z.1,z.2)

lemma OC.tagLift {q : Line (VTag I D)} (hq : OC (lineDeg (tagDeg d D)) q) :
    OC (lineDeg (uvDeg (lineDeg d) D)) (tagLift D q) :=
  hq.select (e := lineDeg (uvDeg (lineDeg d) D)) (fun z => (unTag D z.1,z.2)) 0
    (by intro z; simp only [lineDeg,tagDeg_eq,add_zero]; exact le_rfl)

def repChain (π : K) (hd : Mono D) (M : ℕ) (q : VTag I D → K) : Src (I × ℕ) → K :=
  repNormal π hd (tagLift D (expTwist (-π) M (incl0 q)))

lemma OC.repChain (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hd : Mono D) (M : ℕ)
    {q : VTag I D → K} (hq : OC (tagDeg d D) q) :
    OC (srcDeg (lineDeg d) 1) (repChain π hd M q) :=
  (hq.incl0.expTwist (π := -π) (by rwa [norm_neg]) M).tagLift.repNormal hπ hd

lemma repChain_proj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hd : Mono D) (M : ℕ)
    {q : VTag I D → K} (hq : OC (tagDeg d D) q) :
    chainVWProj π D M (repChain π hd M q) = q := by
  have h := (hq.incl0.expTwist (π := -π) (by rwa [norm_neg]) M).tagLift
  have hw : vTag π D 1 (repChain π hd M q) = expTwist (-π) M (incl0 q) := by
    unfold vTag repChain
    rw [repNormal_proj hπ hd h]
    rfl
  rw [chainVWProj,twistV,hw,expTwist_add,add_neg_cancel,expTwist_zero,res0_incl0]

def redMul (π : K) (hd : Mono D) (M : ℕ) (A : Polynomial K) (q : VTag I D → K) :
    VTag I D → K := chainVWProj π D M (baseMul A (repChain π hd M q))

lemma OC.redMul (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hd : Mono D) (M : ℕ)
    (A : Polynomial K) {q : VTag I D → K} (hq : OC (tagDeg d D) q) :
    OC (tagDeg d D) (redMul π hd M A q) :=
  ((hq.repChain hπ hd M).baseMul A).chainVWProj hd hπ M

lemma chainVWProj_base_zero (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hf : OC (srcDeg (lineDeg d) 1) f) (A : Polynomial K) (h : chainVWProj π D M f = 0) :
    chainVWProj π D M (baseMul A f) = 0 := by
  obtain ⟨a,b,ha,hb,he⟩ := (chainVW_exact hd hπ M hf).mpr h
  exact (chainVW_exact hd hπ M (hf.baseMul A)).mp
    ⟨_,_,ha.baseMul A,hb.baseMul A,by rw [← he,baseMul_plus,baseMul_srcV,baseMul_chainW]⟩

theorem chainVWProj_mul (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hf : OC (srcDeg (lineDeg d) 1) f) (A : Polynomial K) :
    chainVWProj π D M (baseMul A f) = redMul π hd M A (chainVWProj π D M f) := by
  have hq := hf.chainVWProj hd hπ M
  have hr := hq.repChain hπ hd M
  have he : OC (srcDeg (lineDeg d) 1) (f-repChain π hd M (chainVWProj π D M f)) := hf.sub hr
  have hx := chainVWProj_base_zero hd hπ M he A (by
    rw [chainVWProj_sub hd hπ M hf hr,repChain_proj hπ hd M hq,sub_self])
  rw [baseMul_minus,chainVWProj_sub hd hπ M (hf.baseMul A) (hr.baseMul A)] at hx
  exact sub_eq_zero.mp hx

lemma redMul_mul (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {q : VTag I D → K} (hq : OC (tagDeg d D) q) (A C : Polynomial K) :
    redMul π hd M (A*C) q = redMul π hd M A (redMul π hd M C q) := by
  conv_lhs => rw [redMul,← baseMul_mul,chainVWProj_mul hd hπ M ((hq.repChain hπ hd M).baseMul C)]
  rfl

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}
variable {f : Src (I × ℕ) → K}

def logPart (π : K) (hd : Mono D) (M : ℕ) (f : Src (I × ℕ) → K) : Src (I × ℕ) → K :=
  toT hd (relOrd (toU D f)) + (-(M:K)) • (π • shiftHW M f)

def redLog (π : K) (D : Polynomial K) (M : ℕ) (q : VTag I D → K) : VTag I D → K :=
  fun p => (p.2:K)*q p + if p.1.2 = 0 then 0 else π*(-(M:K)*q (slide M 1 p))

lemma OC.logPart (π : K) (hd : Mono D) (M : ℕ) (hf : OC (srcDeg (lineDeg d) 1) f) :
    OC (srcDeg (lineDeg d) 1) (logPart π hd M f) :=
  ((hf.toU hd).relOrd.toT hd).add (((hf.shiftHW _).const _).const _)

lemma chainVWProj_log (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hf : OC (srcDeg (lineDeg d) 1) f) :
    chainVWProj π D M (logPart π hd M f) = redLog π D M (chainVWProj π D M f) := by
  have hs : OC (srcDeg (lineDeg d) 1) ((-(M:K)) • (π • shiftHW M f)) :=
    ((hf.shiftHW _).const _).const _
  unfold chainVWProj twistV logPart
  rw [vTag_add hd hπ 1 ((hf.toU hd).relOrd.toT hd) hs,vTag_ord hd π hf,
    vTag_const,vTag_hShift hd hπ hf,← perturb_const,← twist_u]
  funext p
  by_cases h : p.1.2 = 0 <;> simp [res0,rowMap,eulerWeight,perturb,getS,redLog,h]

set_option maxHeartbeats 500000 in
lemma toT_degU (hd : Mono D) {g : Src (I × Fin D.natDegree) → K}
    (hg : OC (srcDeg (frontDeg d D.natDegree) 1) g) :
    toT hd (degU g) = toT hd (relOrd g) + degW (toT hd g) + toT hd g := by
  have ha : OC (srcDeg (frontDeg d D.natDegree) 1) (degW g) := hg.moves (fun z => z.2.2)
  funext z
  let X := tRow (spread hd.pos (relOrd g)) z.1 z.2.2
  let Y := tRow (spread hd.pos g) z.1 z.2.2
  let Z := tRow (spread hd.pos (degW g)) z.1 z.2.2
  have he : tRow (spread hd.pos (degU g)) z.1 z.2.2 = fun k => (X k + Z k) + Y k := by
    funext k
    simp only [X,Y,Z,tRow,spread,degU,degW,relOrd,groupT]
    ring
  have hx : OC id X := (hg.relOrd.spread hd.pos).tRow _ _
  have hy : OC id Y := (hg.spread hd.pos).tRow _ _
  have hz : OC id Z := (ha.spread hd.pos).tRow _ _
  change act (monoMat D) (tRow (spread hd.pos (degU g)) z.1 z.2.2) z.2.1 =
    act (monoMat D) X z.2.1 + (z.2.2:K) * act (monoMat D) Y z.2.1 + act (monoMat D) Y z.2.1
  rw [he,actN_add hd.tri.columns (hx.add hz) hy,actN_add hd.tri.columns hx hz]
  rw [show act (monoMat D) Z z.2.1 = (z.2.2:K)*act (monoMat D) Y z.2.1 from
    actN_mul (monoMat D) Y (z.2.2:K) z.2.1]

lemma logPart_eq (hd : Mono D) (π : K) (M : ℕ) (hf : OC (srcDeg (lineDeg d) 1) f) :
    logPart π hd M f + chainW π D M (byW f) =
      toT hd (degU (toU D f)) + π • baseMul D (byV (byW f)) := by
  rw [logPart,chainW_byW,toT_degU hd (hf.toU hd),toT_toU hd hf,neg_smul]
  abel

theorem sourceT_identity (hd : Mono D) (π : K) (M : ℕ)
    (hf : OC (srcDeg (lineDeg d) 1) f) :
    baseMul D (sourceT π D f) =
      baseMul D (toT hd (basisLower (toU D f))) +
      baseMul (derivative D) (logPart π hd M f) + chainW π D M (baseMul (derivative D) (byW f)) := by
  have hs := toT_chain hd (hf.toU hd)
  rw [toT_toU hd hf] at hs
  rw [add_assoc,← baseMul_chainW,← baseMul_plus,logPart_eq hd π M hf,sourceT,
    baseMul_plus D,hs,baseMul_const D,baseMul_comm D (derivative D),
    baseMul_plus (derivative D),baseMul_const,add_assoc]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}

def reducedT (π : K) (hd : Mono D) (M : ℕ) (q : VTag I D → K) : VTag I D → K :=
  redLower D q + unshiftU (redMul π hd M (derivative D) (redLog π D M q))

lemma chainVWProj_W_zero (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {f : Src (I × ℕ) → K} (hf : OC (srcDeg (lineDeg d) 1) f) :
    chainVWProj π D M (chainW π D M f) = 0 := by
  rw [chainVWProj,twistV_chainW hd hπ M hf]
  funext z
  simp [res0,ppDer]

theorem chainVWProj_t (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {f : Src (I × ℕ) → K} (hf : OC (srcDeg (lineDeg d) 1) f) :
    chainVWProj π D M (sourceT π D f) = reducedT π hd M (chainVWProj π D M f) := by
  have hx := (hf.toU hd).basisLower.toT hd
  have hy := hf.logPart π hd M
  have hz := hf.byW.baseMul (derivative D)
  have ha : OC (srcDeg (lineDeg d) 1)
      (baseMul D (toT hd (basisLower (toU D f))) + baseMul (derivative D) (logPart π hd M f)) :=
    (hx.baseMul D).add (hy.baseMul (derivative D))
  have hh := chainVWProj_base hd hπ M (hf.sourceT π D)
  rw [sourceT_identity hd π M hf,chainVWProj_add hd hπ M ha (hz.chainW hd π M),
    chainVWProj_W_zero hd hπ M hz,add_zero,
    chainVWProj_add hd hπ M (hx.baseMul D) (hy.baseMul (derivative D)),
    chainVWProj_base hd hπ M hx,chainVWProj_lower hd π M hf,
    chainVWProj_mul hd hπ M hy,chainVWProj_log hd hπ M hf] at hh
  have he := congrArg (unshiftU (I := I) (D := D)) hh.symm
  rw [unshift_shift] at he
  rw [he,reducedT]
  funext z
  simp [unshiftU,shiftU]

lemma redMul_D (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {q : VTag I D → K} (hq : OC (tagDeg d D) q) :
    redMul π hd M D q = shiftU q := by
  rw [redMul,chainVWProj_base hd hπ M (hq.repChain hπ hd M),repChain_proj hπ hd M hq]

lemma OC.reducedT (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {q : VTag I D → K} (hq : OC (tagDeg d D) q) : OC (tagDeg d D) (reducedT π hd M q) := by
  obtain ⟨f,hf,rfl⟩ := chainVW_surj hd hπ M hq
  rw [← chainVWProj_t hd hπ M hf]
  exact (hf.sourceT π D).chainVWProj hd hπ M

lemma OC.reducedH (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {q : VTag I D → K} (hq : OC (tagDeg d D) q) : OC (tagDeg d D) (reducedH π M q) := by
  obtain ⟨f,hf,rfl⟩ := chainVW_surj hd hπ M hq
  rw [← chainVWProj_h hd hπ hf M]
  exact (hf.chainH π M).chainVWProj hd hπ M

end FullMoment.Affine
end
