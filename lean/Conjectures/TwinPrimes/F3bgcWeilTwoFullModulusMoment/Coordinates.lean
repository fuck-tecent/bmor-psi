import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Cohomology

noncomputable section
namespace FullMoment.Affine

open Polynomial Filter Topology

def monoCol (D : Polynomial K) (n : ℕ) := X^(n % D.natDegree) * D^(n/D.natDegree)
def monoMat (D : Polynomial K) (j n : ℕ) := (monoCol D n).coeff j

def mulD (D : Polynomial K) (f : ℕ → K) (n : ℕ) :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, D.coeff p.1 * f p.2

def shiftD (e : ℕ) (f : ℕ → K) (n : ℕ) := if n < e then 0 else f (n-e)

structure Mono (D : Polynomial K) : Prop where
  pos : 0 < D.natDegree
  monic : D.Monic
  norm : ∀ n, ‖D.coeff n‖ ≤ 1

lemma mono_pow {D : Polynomial K} (hd : ∀ n, ‖D.coeff n‖ ≤ 1) (k n : ℕ) :
    ‖(D^k).coeff n‖ ≤ 1 := by
  induction k generalizing n with
  | zero => rw [pow_zero,coeff_one]; split <;> simp
  | succ k ih =>
    rw [pow_succ,coeff_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro p _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ih _)).trans (hd _)

lemma nat_proper : Tendsto (id : ℕ → ℕ) cofinite atTop := by
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_id

namespace Mono

variable {D : Polynomial K} {f : ℕ → K}

lemma col_monic (hd : Mono D) (n : ℕ) : (monoCol D n).Monic :=
  (monic_X_pow _).mul (hd.monic.pow _)

lemma col_deg (hd : Mono D) (n : ℕ) : (monoCol D n).natDegree = n := by
  rw [monoCol,(monic_X_pow _).natDegree_mul (hd.monic.pow _),
    natDegree_X_pow,natDegree_pow,Nat.mod_add_div']

lemma tri (hd : Mono D) : Tri id id (monoMat D) := by
  have hh (j i : ℕ) (h : monoMat D j i ≠ 0) : j ≤ i := by
    by_contra hij
    exact h (coeff_eq_zero_of_natDegree_lt ((hd.col_deg i).trans_lt (lt_of_not_ge hij)))
  refine ⟨?_,?_,hh,fun j i hn h => lt_of_le_of_ne (hh _ _ h) hn⟩
  · intro n
    have h := (hd.col_monic n).coeff_natDegree
    rwa [hd.col_deg] at h
  intro j n
  rw [monoMat,monoCol,coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro p _
  rw [coeff_X_pow]
  split
  · rw [one_mul]
    exact mono_pow hd.norm _ _
  simp

lemma col_next (hd : Mono D) (n : ℕ) :
    monoCol D (n+D.natDegree) = D * monoCol D n := by
  rw [monoCol,monoCol,Nat.add_mod_right,Nat.add_div_right _ hd.pos,pow_succ]
  ring

lemma mul_act (hd : Mono D) (hf : OC id f) :
    mulD D (act (monoMat D) f) = act (monoMat D) (shiftD D.natDegree f) := by
  funext j
  have hs : Function.support (fun n => monoMat D j n * shiftD D.natDegree f n) ⊆
      Set.range (fun n => n+D.natDegree) := by
    intro n h
    by_cases hn : n < D.natDegree
    · simp [Function.mem_support,shiftD,hn] at h
    exact ⟨n-D.natDegree,Nat.sub_add_cancel (le_of_not_gt hn)⟩
  have hi : Function.Injective (fun n => n+D.natDegree) := fun _ _ h => Nat.add_right_cancel h
  change mulD D (act (monoMat D) f) j = (∑' n, monoMat D j n * shiftD D.natDegree f n)
  rw [← hi.tsum_eq hs]
  symm
  apply HasSum.tsum_eq
  simp only [monoMat,hd.col_next,shiftD,Nat.not_lt.mpr (Nat.le_add_left _ _),
    ite_false,Nat.add_sub_cancel,coeff_mul,Finset.sum_mul,mul_assoc,mulD]
  refine hasSum_sum fun p _ => ?_
  exact (((hd.tri.columns.row_oc hf p.2).summable nat_proper).hasSum).mul_left _

end Mono

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ}

def sourceV (π : K) (D : Polynomial K) (g : Src I → K) : Src I → K :=
  fun z => ((z.1.2+1:ℕ):K) * g ((z.1.1,z.1.2+1),z.2) +
    π * ((if z.2.2 = 0 then 0 else mulD D (fun n => g (z.1,n,z.2.2-1)) z.2.1) - g z)

def sourceW (π : K) (D : Polynomial K) (g : Src I → K) : Src I → K :=
  fun z => ((z.2.2+1:ℕ):K)*g (z.1,z.2.1,z.2.2+1) +
    if z.1.2 = 0 then 0 else π * mulD D (fun n => g ((z.1.1,z.1.2-1),n,z.2.2)) z.2.1

def uV (π : K) (f : Src I → K) : Src I → K :=
  fun z => ((z.1.2+1:ℕ):K) * f ((z.1.1,z.1.2+1),z.2) +
    π * (mulUW f z - f z)

def uW (π : K) (f : Src I → K) : Src I → K :=
  fun z => ((z.2.2+1:ℕ):K)*f (z.1,z.2.1,z.2.2+1) +
    if z.1.2 = 0 ∨ z.2.1 = 0 then 0 else π * f ((z.1.1,z.1.2-1),z.2.1-1,z.2.2)

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {e : ℕ}

def frontDeg (d : I → ℕ) (e : ℕ) (z : I × Fin e) := d z.1 + z.2.val

def groupT (he : 0 < e) (z : Src I) : Src (I × Fin e) :=
  (((z.1.1,⟨z.2.1 % e,Nat.mod_lt _ he⟩),z.1.2),z.2.1/e,z.2.2)

def ungroupT (z : Src (I × Fin e)) : Src I :=
  ((z.1.1.1,z.1.2),z.1.1.2.val + e*z.2.1,z.2.2)

lemma ungroupT_group (he : 0 < e) (z : Src I) :
    ungroupT (groupT he z) = z := by
  simp [ungroupT,groupT,Nat.mod_add_div]

lemma groupT_ungroup (he : 0 < e) (z : Src (I × Fin e)) :
    groupT he (ungroupT z) = z := by
  obtain ⟨⟨⟨i,t⟩,a⟩,n,b⟩ := z
  simp [ungroupT,groupT,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt,
    Nat.add_mul_div_left _ _ he,Nat.div_eq_of_lt t.isLt]

def spread (he : 0 < e) (f : Src (I × Fin e) → K) : Src I → K :=
  fun z => f (groupT he z)

def bundle (e : ℕ) (g : Src I → K) : Src (I × Fin e) → K :=
  fun z => g (ungroupT z)

lemma spread_bundle (he : 0 < e) (g : Src I → K) : spread he (bundle e g) = g := by
  funext z
  simp only [spread,bundle,ungroupT_group]

lemma bundle_spread (he : 0 < e) (f : Src (I × Fin e) → K) :
    bundle e (spread he f) = f := by
  funext z
  simp only [spread,bundle,groupT_ungroup]

lemma OC.spread (he : 0 < e) {f : Src (I × Fin e) → K}
    (hf : OC (srcDeg (frontDeg d e) 1) f) : OC (srcDeg d 1) (spread he f) := by
  refine hf.dilate (e := srcDeg d 1) (groupT he) (M := e) he (fun z => ?_)
  simp only [srcDeg,pairWt,frontDeg,xdeg,groupT,lineDeg,one_mul,Nat.mul_add]
  have h := Nat.mod_add_div z.2.1 e
  have ha := Nat.le_mul_of_pos_left (d z.1.1) he
  have hb := Nat.le_mul_of_pos_left z.1.2 he
  have hc := Nat.le_mul_of_pos_left z.2.2 he
  have hd := Nat.le_mul_of_pos_left (z.2.1 % e) he
  omega

lemma OC.bundle (he : 0 < e) {g : Src I → K} (hg : OC (srcDeg d 1) g) :
    OC (srcDeg (frontDeg d e) 1) (bundle e g) := by
  refine hg.select (e := srcDeg (frontDeg d e) 1) ungroupT 0 (fun z => ?_)
  simp only [srcDeg,pairWt,frontDeg,xdeg,ungroupT,lineDeg,one_mul]
  have := Nat.le_mul_of_pos_left z.2.1 he
  omega

def tRow (g : Src I → K) (i : I × ℕ) (w : ℕ) := fun n => g (i,n,w)

lemma OC.tRow {g : Src I → K} (hg : OC (srcDeg d 1) g) (i : I × ℕ) (w : ℕ) :
    OC id (tRow g i w) :=
  hg.select (e := id) (fun n => (i,n,w)) 0
    (by intro n; simp only [id,srcDeg,pairWt,xdeg]; omega)

def actT (A : ℕ → ℕ → K) (g : Src I → K) : Src I → K :=
  fun z => act A (tRow g z.1 z.2.2) z.2.1

lemma Tri.ocT {A : ℕ → ℕ → K} (ha : Tri id id A) {g : Src I → K}
    (hg : OC (srcDeg d 1) g) : OC (srcDeg d 1) (actT A g) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hg⟩ := hg
  refine ⟨ρ,C,hρ,hρ1,hC,fun z => ?_⟩
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro n
  by_cases h : A z.2.1 n = 0
  · rw [h,zero_mul,norm_zero]
    positivity
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ha.norm _ _)).trans ((hg _).trans ?_)
  have ht : z.2.1 ≤ n := ha.weight _ _ h
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ.le hρ1.le (by simp only [srcDeg,pairWt,xdeg]; omega)) hC

def toT (hd : Mono D) (f : Src (I × Fin D.natDegree) → K) : Src I → K :=
  actT (monoMat D) (spread hd.pos f)
def toU (D : Polynomial K) (g : Src I → K) : Src (I × Fin D.natDegree) → K :=
  bundle D.natDegree (actT (triInv id (monoMat D)) g)

variable {f : Src (I × Fin D.natDegree) → K} {g : Src I → K}

lemma OC.toT (hd : Mono D) (hf : OC (srcDeg (frontDeg d D.natDegree) 1) f) :
    OC (srcDeg d 1) (toT hd f) :=
  hd.tri.ocT (hf.spread hd.pos)

lemma OC.toU (hd : Mono D) (hg : OC (srcDeg d 1) g) :
    OC (srcDeg (frontDeg d D.natDegree) 1) (toU D g) :=
  (hd.tri.inverse.ocT hg).bundle hd.pos

lemma toU_toT (hd : Mono D) (hf : OC (srcDeg (frontDeg d D.natDegree) 1) f) :
    toU D (toT hd f) = f := by
  have he : actT (triInv id (monoMat D)) (toT hd f) = spread hd.pos f := by
    funext z
    exact congrFun (hd.tri.act_left nat_proper ((hf.spread hd.pos).tRow z.1 z.2.2)) z.2.1
  rw [toU,he,bundle_spread]

lemma toT_toU (hd : Mono D) (hg : OC (srcDeg d 1) g) :
    toT hd (toU D g) = g := by
  unfold toT toU
  rw [spread_bundle]
  funext z
  exact congrFun (hd.tri.act_right nat_proper (hg.tRow z.1 z.2.2)) z.2.1

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {e : ℕ} {π : K}

lemma actN_add {A : ℕ → ℕ → K} (ha : Columns id id A) {x y : ℕ → K}
    (hx : OC id x) (hy : OC id y) (n : ℕ) :
    act A (fun k => x k + y k) n = act A x n + act A y n := by
  simp only [act,mul_add]
  exact ((ha.row_oc hx n).summable nat_proper).tsum_add
    ((ha.row_oc hy n).summable nat_proper)

lemma actN_sub {A : ℕ → ℕ → K} (ha : Columns id id A) {x y : ℕ → K}
    (hx : OC id x) (hy : OC id y) (n : ℕ) :
    act A (fun k => x k - y k) n = act A x n - act A y n := by
  simp only [act,mul_sub]
  exact ((ha.row_oc hx n).summable nat_proper).tsum_sub
    ((ha.row_oc hy n).summable nat_proper)

lemma actN_mul (A : ℕ → ℕ → K) (x : ℕ → K) (a : K) (n : ℕ) :
    act A (fun k => a*x k) n = a*act A x n := by
  unfold act
  rw [← tsum_mul_left]
  exact tsum_congr fun k => mul_left_comm _ _ _

lemma OC.const {J : Type} {r : J → ℕ} {f : J → K} (hf : OC r f) (a : K) :
    OC r (fun z => a*f z) := by
  refine hf.diag (fun _ => a) (B := ‖a‖) (norm_nonneg _) (fun z => ?_)
  exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left (by positivity))

lemma OC.shiftD {f : ℕ → K} (hf : OC id f) (e : ℕ) : OC id (shiftD e f) :=
  (hf.select (e := id) (fun n => n-e) e (by intro n; simp only [id]; omega)).zero_if
    (fun n => n < e)

lemma actN_shift (hd : Mono D) {x : ℕ → K} (hx : OC id x) (n : ℕ) :
    act (monoMat D) (shiftD D.natDegree x) n = mulD D (act (monoMat D) x) n :=
  congrFun (hd.mul_act hx).symm n

lemma spread_down (he : 0 < e) (f : Src (I × Fin e) → K) (i : I) (b w n : ℕ) :
    shiftD e (tRow (spread he f) (i,b) w) n =
      if n/e = 0 then 0 else
        f (((i,⟨n % e,Nat.mod_lt _ he⟩),b),n/e-1,w) := by
  rcases lt_or_ge n e with h | h
  · simp [shiftD,h,Nat.div_eq_of_lt h]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [shiftD,tRow,spread,groupT,Nat.add_div_right _ he,Nat.add_mod_right]

lemma spread_uV (he : 0 < e) (π : K) (f : Src (I × Fin e) → K) (i : I) (b w : ℕ) :
    tRow (spread he (uV π f)) (i,b) w =
      fun n => ((b+1:ℕ):K) * tRow (spread he f) (i,b+1) w n +
        π * (((if w = 0 then (0 : ℕ → K) else
          shiftD e (tRow (spread he f) (i,b) (w-1))) n) - tRow (spread he f) (i,b) w n) := by
  funext n
  by_cases hw : w = 0
  · simp [tRow,spread,groupT,uV,mulUW,hw]
  rw [ite_eq_right hw,spread_down]
  simp [tRow,spread,groupT,uV,mulUW,hw]

lemma spread_uW (he : 0 < e) (π : K) (f : Src (I × Fin e) → K) (i : I) (b w : ℕ) :
    tRow (spread he (uW π f)) (i,b) w =
      fun n => ((w+1:ℕ):K) * tRow (spread he f) (i,b) (w+1) n +
        π * ((if b = 0 then (0 : ℕ → K) else shiftD e
          (tRow (spread he f) (i,b-1) w)) n) := by
  funext n
  by_cases hb : b = 0
  · simp [tRow,spread,groupT,uW,hb]
  rw [ite_eq_right hb,spread_down]
  simp [tRow,spread,groupT,uW,hb,mul_ite]

variable {f : Src (I × Fin D.natDegree) → K}

theorem sourceV_toT (hd : Mono D) (π : K) (hf : OC (srcDeg (frontDeg d D.natDegree) 1) f) :
    sourceV π D (toT hd f) = toT hd (uV π f) := by
  funext z
  obtain ⟨⟨i,b⟩,n,w⟩ := z
  have hs := (hf.spread hd.pos).tRow
  let a := if w = 0 then (0 : ℕ → K)
    else shiftD D.natDegree (tRow (spread hd.pos f) (i,b) (w-1))
  have ha : OC id a := by
    unfold a
    split
    · exact OC.zero _
    exact (hs _ _).shiftD _
  unfold sourceV toT actT
  dsimp only
  rw [spread_uV,actN_add hd.tri.columns ((hs _ _).const _) ((ha.sub (hs _ _)).const _),
    actN_mul,actN_mul,actN_sub hd.tri.columns ha (hs _ _)]
  by_cases hw : w = 0
  · simp [a,hw,act]
  simp only [a,ite_eq_right hw,actN_shift hd (hs _ _)]

theorem sourceW_toT (hd : Mono D) (π : K) (hf : OC (srcDeg (frontDeg d D.natDegree) 1) f) :
    sourceW π D (toT hd f) = toT hd (uW π f) := by
  funext z
  obtain ⟨⟨i,b⟩,n,w⟩ := z
  have hs := (hf.spread hd.pos).tRow
  let a := if b = 0 then (0 : ℕ → K)
    else shiftD D.natDegree (tRow (spread hd.pos f) (i,b-1) w)
  have ha : OC id a := by
    unfold a
    split
    · exact OC.zero _
    exact (hs _ _).shiftD _
  unfold sourceW toT actT
  dsimp only
  rw [spread_uW,actN_add hd.tri.columns ((hs _ _).const _) (ha.const _),
    actN_mul,actN_mul]
  by_cases hb : b = 0
  · simp [a,hb,act]
  simp only [a,ite_eq_right hb,actN_shift hd (hs _ _)]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

variable {I : Type} {d : I → ℕ} {f : Src I → K} {g : Row (I × ℤ)}

lemma src_pair_iff : OC (srcDeg d 1) f ↔ OC (pairDeg (lineDeg d)) f := by
  have h : srcDeg d 1 = pairDeg (lineDeg d) := by
    funext z
    simp [srcDeg,pairWt,pairDeg,xdeg,Nat.add_assoc]
  rw [h]

def toPair (k : ℤ) (f : Src I → K) : Row (I × ℤ) :=
  fun z => toS f (((z.1.1,z.2.2),z.1.2+k),z.2.1)

def fromPair (k : ℤ) (g : Row (I × ℤ)) : Src I → K :=
  fromS (fun z => g ((z.1.1.1,z.1.2-k),z.2,z.1.1.2))

lemma OC.toPair (k : ℤ) (hf : OC (srcDeg d 1) f) :
    OC (pairDeg (laurentDeg d)) (toPair k f) := by
  refine (src_pair_iff.mp hf).toS.select (e := pairDeg (laurentDeg d))
    (fun z => (((z.1.1,z.2.2),z.1.2+k),z.2.1)) k.natAbs (fun z => ?_)
  simp only [pairDeg,laurentDeg,lineDeg]
  omega

lemma OC.fromPairAux (k : ℤ) (hg : OC (pairDeg (laurentDeg d)) g) :
    OC (lineDeg (laurentDeg (lineDeg d)))
      (fun z => g ((z.1.1.1,z.1.2-k),z.2,z.1.1.2)) := by
  refine hg.select (e := lineDeg (laurentDeg (lineDeg d)))
    (fun z => ((z.1.1.1,z.1.2-k),z.2,z.1.1.2)) k.natAbs (fun z => ?_)
  simp only [pairDeg,laurentDeg,lineDeg]
  omega

lemma OC.fromPair (k : ℤ) (hg : OC (pairDeg (laurentDeg d)) g) :
    OC (srcDeg d 1) (fromPair k g) :=
  src_pair_iff.mpr (hg.fromPairAux k).fromS

lemma fromPair_toPair (k : ℤ) (hf : OC (srcDeg d 1) f) : fromPair k (toPair k f) = f := by
  unfold fromPair toPair
  simp only [sub_add_cancel]
  exact fromS_toS (src_pair_iff.mp hf)

lemma toPair_fromPair (k : ℤ) (hg : OC (pairDeg (laurentDeg d)) g) :
    toPair k (fromPair k g) = g := by
  funext z
  unfold toPair fromPair
  rw [toS_fromS (hg.fromPairAux k)]
  simp

lemma toPair_inj (k : ℤ) {h : Src I → K} (hf : OC (srcDeg d 1) f)
    (hh : OC (srcDeg d 1) h) (he : toPair k f = toPair k h) : f = h := by
  rw [← fromPair_toPair k hf,← fromPair_toPair k hh,he]

lemma OC.moves {J : Type} {r : J → ℕ} {v : J → K} (hv : OC r v)
    (b : J → ℕ) : OC r (fun j => (b j:K)*v j) := by
  refine hv.diag (fun j => (b j:K)) (B := 1) zero_le_one (fun j => ?_)
  rw [one_mul]
  exact (IsUltrametricDist.norm_natCast_le_one K _).trans
    (le_add_of_nonneg_left (by positivity))

lemma OC.uV (π : K) (hf : OC (srcDeg d 1) f) : OC (srcDeg d 1) (uV π f) := by
  have h₁ := hf.select (e := srcDeg d 1) (fun z => ((z.1.1,z.1.2+1),z.2)) 0
    (by intro z; simp only [srcDeg,pairWt,lineDeg,xdeg]; omega)
  have h₂ := hf.select (e := srcDeg d 1) (fun z => (z.1,z.2.1-1,z.2.2-1)) 2
    (by intro z; simp only [srcDeg,pairWt,lineDeg,xdeg,one_mul]; omega)
  exact (h₁.moves (fun z => z.1.2+1)).add
    (((h₂.zero_if (fun z => z.2.1 = 0 ∨ z.2.2 = 0)).sub hf).const π)

lemma OC.uW (π : K) (hf : OC (srcDeg d 1) f) : OC (srcDeg d 1) (uW π f) := by
  have h₁ := hf.select (e := srcDeg d 1) (fun z => (z.1,z.2.1,z.2.2+1)) 0
    (by intro z; simp only [srcDeg,pairWt,lineDeg,xdeg,one_mul]; omega)
  have h₂ := hf.select (e := srcDeg d 1)
    (fun z => ((z.1.1,z.1.2-1),z.2.1-1,z.2.2)) 2
    (by intro z; simp only [srcDeg,pairWt,lineDeg,xdeg,one_mul]; omega)
  exact (h₁.moves (fun z => z.2.2+1)).add
    ((h₂.const π).zero_if (fun z => z.1.2 = 0 ∨ z.2.1 = 0))

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

variable {I : Type} {d : I → ℕ} {f : Src I → K}

def ray (f : Src I → K) (i : I) (b : ℕ) (ℓ : ℤ) : Seq :=
  fun n => collect f (((i,b),ℓ),n)

def trans1 (x : Seq) : Seq := act (shiftM 1) x

def bump (x : Seq) : Seq := fun n => if n = 0 then 0 else x (n-1)
def slope (x : Seq) : Seq := fun n => ((n+1:ℕ):K) * x (n+1)

lemma OC.ray (hf : OC (srcDeg d 1) f) (i : I) (b : ℕ) (ℓ : ℤ) :
    OC id (ray f i b ℓ) :=
  (src_pair_iff.mp hf).collect.line_fiber ((i,b),ℓ)

lemma OC.asLine {x : Seq} (hx : OC id x) :
    OC (lineDeg (fun _ : Unit => 0)) (fun z => x z.2) :=
  hx.select Prod.snd 0 (by simp [lineDeg])

lemma OC.bump {x : Seq} (hx : OC id x) : OC id (bump x) :=
  (hx.select (e := id) (fun n => n-1) 1 (by intro n; simp only [id]; omega)).zero_if
    (fun n => n = 0)

lemma OC.slope {x : Seq} (hx : OC id x) : OC id (slope x) :=
  (hx.select (e := id) (fun n => n+1) 0 (by intro n; simp)).moves (fun n => n+1)

lemma trans1_bump {x : Seq} (hx : OC id x) (n : ℕ) :
    trans1 (bump x) n = trans1 x n + bump (trans1 x) n := by
  have hh := congrFun (translate_mul hx.asLine (u := 1) (by simp)) ((),n)
  rw [one_mul] at hh
  exact hh

lemma trans1_slope {x : Seq} (hx : OC id x) (n : ℕ) :
    trans1 (slope x) n = slope (trans1 x) n :=
  congrFun (translate_der hx.asLine (u := 1) (by simp)) ((),n)

lemma trans1_add {x y : Seq} (hx : OC id x) (hy : OC id y) (n : ℕ) :
    trans1 (fun k => x k + y k) n = trans1 x n + trans1 y n :=
  actN_add (shiftM_cols (by simp : ‖(1:K)‖ ≤ 1)) hx hy n

lemma trans1_sub {x y : Seq} (hx : OC id x) (hy : OC id y) (n : ℕ) :
    trans1 (fun k => x k - y k) n = trans1 x n - trans1 y n :=
  actN_sub (shiftM_cols (by simp : ‖(1:K)‖ ≤ 1)) hx hy n

lemma trans1_const (x : Seq) (a : K) (n : ℕ) :
    trans1 (fun k => a*x k) n = a*trans1 x n :=
  actN_mul _ _ _ _

lemma toPair_apply (k : ℤ) (f : Src I → K) (i : I) (ℓ : ℤ) (a b : ℕ) :
    toPair k f ((i,ℓ),a,b) = trans1 (ray f i b (ℓ+k)) a := rfl

lemma ray_uV (π : K) (f : Src I → K) (i : I) (b : ℕ) (ℓ : ℤ) :
    ray (uV π f) i b ℓ = fun n =>
      ((b+1:ℕ):K) * ray f i (b+1) ℓ n +
        π * (bump (ray f i b ℓ) n - ray f i b ℓ n) := by
  funext n
  have he := congrFun (collect_mulUW f) (((i,b),ℓ),n)
  rw [← show collect (mulUW f) (((i,b),ℓ),n) = bump (ray f i b ℓ) n by exact he]
  rfl

theorem toPair_uV (π : K) (k : ℤ) (hf : OC (srcDeg d 1) f) :
    toPair k (uV π f) = rawV π (toPair k f) := by
  funext z
  obtain ⟨⟨i,ℓ⟩,a,b⟩ := z
  have hx := hf.ray i b (ℓ+k)
  have hy := hf.ray i (b+1) (ℓ+k)
  rw [toPair_apply,ray_uV,trans1_add (hy.const _) ((hx.bump.sub hx).const _),
    trans1_const,trans1_const,trans1_sub hx.bump hx,trans1_bump hx,add_sub_cancel_left]
  simp only [rawV,bump,toPair_apply,mul_ite,mul_zero]

end FullMoment.Affine
end

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

section Line
variable (e : Option L ≃ I)

def lineIndex : (Index L × ℕ) ≃ Index I where
  toFun z i := Option.elim (e.symm i) z.2 z.1
  invFun u := (fun j => u (e (some j)), u (e none))
  left_inv z := by simp
  right_inv u := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp

abbrev asLine (f : PowerSeriesCoeffs I) : Affine.Line (Index L) :=
  fun z => f (lineIndex e z)

omit [Fintype I] [Fintype L] in
lemma asLine_injective : Function.Injective (asLine e) :=
  fun _ _ h => funext fun i => by
    obtain ⟨z,rfl⟩ := (lineIndex e).surjective i
    exact congrFun h z

lemma total_line (z : Index L × ℕ) : total (lineIndex e z) = Affine.lineDeg total z := by
  rw [total, ← Equiv.sum_comp e]
  simp [Fintype.sum_option, lineIndex, Affine.lineDeg, total, add_comm]

lemma line_oc (f : PowerSeriesCoeffs I) :
    Affine.OC (Affine.lineDeg total) (asLine e f) ↔ Affine.OC total f := by
  constructor
  · intro hf
    have ht : Affine.OC total (fun i => asLine e f ((lineIndex e).symm i)) :=
      hf.dilate _ (M := 1) (by decide) (fun i => by rw [← total_line e,Equiv.apply_symm_apply,one_mul])
    simpa only [asLine,Equiv.apply_symm_apply] using ht
  · intro hf
    exact hf.dilate (lineIndex e) (M := 1) (by decide) (fun z => by rw [total_line,one_mul])

omit [Fintype I] [Fintype L] in
lemma line_remove (z : Index L × ℕ) :
    lineIndex e z - coord (e none) = lineIndex e (z.1,z.2-1) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [lineIndex,coord]

omit [Fintype I] [Fintype L] in
lemma line_has (z : Index L × ℕ) :
    coord (e none) ≤ lineIndex e z ↔ z.2 ≠ 0 := by
  constructor
  · intro h
    have hh := h (e none)
    simp only [lineIndex,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Option.elim_none,coord,
      ite_true] at hh
    omega
  · intro h
    apply coord_le
    simpa only [lineIndex,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Option.elim_none] using h

omit [Fintype L] in
lemma mixed_z (T R : Finset I) (b : J → K) (W : J → Index I)
    (ht : e none ∈ T) (j : J) (hw : W j = coord (e none)) (hb : b j = -1)
    (hs : ∀ l, l ≠ j → W l (e none) = 0) (f : PowerSeriesCoeffs I) :
    asLine e (rawMixed T R b W (e none) f) =
      Affine.rawZ (-(dworkGamma 3)) (asLine e f) := by
  have he : rawMixed T R b W (e none) = rawPlain T b W (e none) := by
    simp [rawMixed,ht]
  rw [he]
  funext z
  rw [asLine,rawPlain_apply,sum_eq_single_of_mem j (mem_univ j)]
  · have he' : lineIndex e z (e none) = z.2 := by simp [lineIndex]
    rw [hw,hb,he',line_remove,Affine.rawZ]
    simp only [line_has]
    by_cases hz : z.2 = 0 <;> simp [coord,half,ht,asLine,hz]
  · intro l _ hl
    simp [hs l hl]

omit [Fintype I] [Fintype L] in
lemma asLine_surj : Function.Surjective (asLine e) := by
  intro x
  exact ⟨fun i => x ((lineIndex e).symm i),funext fun z => congrArg x
    ((lineIndex e).symm_apply_apply z)⟩

lemma gamma_norm_three : ‖dworkGamma 3‖^2 = (3 : ℝ)⁻¹ := by
  simpa using norm_dworkGamma_pow (p := 3)

variable {T R : Finset I} {b : J → K} {W : J → Index I}
    (ht : e none ∈ T) (j : J) (hw : W j = coord (e none)) (hb : b j = -1)
    (hs : ∀ l, l ≠ j → W l (e none) = 0)

include ht hw hb hs in
theorem mixed_z_injective {f g : PowerSeriesCoeffs I} (hf : Affine.OC total f)
    (hg : Affine.OC total g) (he : rawMixed T R b W (e none) f = rawMixed T R b W (e none) g) :
    f = g := by
  have hm := congrArg (asLine e) he
  rw [mixed_z e T R b W ht j hw hb hs,mixed_z e T R b W ht j hw hb hs] at hm
  exact asLine_injective e (Affine.rawZ_inj (by rw [norm_neg,gamma_norm_three])
    ((line_oc e f).mpr hf) ((line_oc e g).mpr hg) hm)

include ht hw hb hs in
theorem mixed_z_exact (R : Finset I) {g : PowerSeriesCoeffs I} (hg : Affine.OC total g) :
    (∃ f, Affine.OC total f ∧ rawMixed T R b W (e none) f = g) ↔
      Affine.zProj (-(dworkGamma 3)) (asLine e g) = 0 := by
  rw [← Affine.zProj_exact (by rw [norm_neg,gamma_norm_three]) ((line_oc e g).mpr hg)]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,(line_oc e f).mpr hf,(mixed_z e T R b W ht j hw hb hs f).symm⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨f,rfl⟩ := asLine_surj e x
    exact ⟨f,(line_oc e f).mp hx,asLine_injective e ((mixed_z e T R b W ht j hw hb hs f).trans he)⟩

end Line

end
end FullMoment.Forms

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

abbrev Triple (L : Type) := Option (Option (Option L))
abbrev Grouping (I L : Type) := Triple L ≃ I

variable (e : Grouping I L)

abbrev major := e none
abbrev base := e (some none)
abbrev minor := e (some (some none))

def srcCoord (z : Affine.Src (Index L)) : Triple L → ℕ
  | none => z.1.2
  | some none => z.2.1
  | some (some none) => z.2.2
  | some (some (some i)) => z.1.1 i

def srcIndex : Affine.Src (Index L) ≃ Index I where
  toFun z i := srcCoord z (e.symm i)
  invFun u := ((fun j => u (e (some (some (some j)))),u (major e)),u (base e),u (minor e))
  left_inv z := by simp [major,base,minor,srcCoord]
  right_inv u := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [Equiv.symm_apply_apply]
    match j with
    | none | some none | some (some none) | some (some (some _)) => rfl

abbrev asSrc (f : PowerSeriesCoeffs I) : Affine.Src (Index L) → K :=
  fun z => f (srcIndex e z)

omit [Fintype I] [Fintype L] in
lemma asSrc_injective : Function.Injective (asSrc e) :=
  fun _ _ h => funext fun i => by
    obtain ⟨z,rfl⟩ := (srcIndex e).surjective i
    exact congrFun h z

omit [Fintype I] [Fintype L] in
lemma asSrc_surj : Function.Surjective (asSrc e) := by
  intro x
  exact ⟨fun i => x ((srcIndex e).symm i),funext fun z => congrArg x
    ((srcIndex e).symm_apply_apply z)⟩

lemma total_src (z : Affine.Src (Index L)) :
    total (srcIndex e z) = total z.1.1 + z.1.2 + z.2.1 + z.2.2 := by
  rw [total, ← Equiv.sum_comp e]
  simp only [Fintype.sum_option, srcIndex, Equiv.coe_fn_mk, Equiv.symm_apply_apply, srcCoord, total]
  omega

lemma src_oc {c : ℕ} (hc : 0 < c) (f : PowerSeriesCoeffs I) :
    Affine.OC (Affine.srcDeg total c) (asSrc e f) ↔ Affine.OC total f := by
  constructor
  · intro hf
    have ht : Affine.OC total (fun i => asSrc e f ((srcIndex e).symm i)) := by
      apply hf.dilate (M := 1) _ (by decide)
      intro u
      obtain ⟨z,rfl⟩ := (srcIndex e).surjective u
      rw [total_src,Equiv.symm_apply_apply,one_mul]
      simp only [Affine.srcDeg,Affine.pairWt,Affine.lineDeg,Affine.xdeg]
      have hh := Nat.le_mul_of_pos_left z.2.2 hc
      omega
    simpa only [asSrc,Equiv.apply_symm_apply] using ht
  · intro hf
    refine hf.dilate (srcIndex e) hc (fun z => ?_)
    rw [total_src]
    simp only [Affine.srcDeg,Affine.pairWt,Affine.lineDeg,Affine.xdeg]
    rw [mul_add]
    have hh := Nat.le_mul_of_pos_left (total z.1.1 + z.1.2 + z.2.1) hc
    omega

def srcExponent (b t x : ℕ) := srcIndex e ((0,b),t,x)

omit [Fintype I] [Fintype L] in
lemma src_le (b t x : ℕ) (z : Affine.Src (Index L)) :
    srcExponent e b t x ≤ srcIndex e z ↔ b ≤ z.1.2 ∧ t ≤ z.2.1 ∧ x ≤ z.2.2 := by
  constructor
  · intro h
    simpa only [major,base,minor,srcExponent,srcIndex,Equiv.coe_fn_mk,Equiv.symm_apply_apply,srcCoord]
      using And.intro (h (major e)) (And.intro (h (base e)) (h (minor e)))
  · rintro ⟨hb,ht,hx⟩ i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [srcExponent,srcIndex,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
    match j with
    | none => exact hb
    | some none => exact ht
    | some (some none) => exact hx
    | some (some (some i)) => exact Nat.zero_le _

omit [Fintype I] [Fintype L] in
lemma src_sub (b t x : ℕ) (z : Affine.Src (Index L)) :
    srcIndex e z - srcExponent e b t x =
      srcIndex e ((z.1.1,z.1.2-b),z.2.1-t,z.2.2-x) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  simp only [srcExponent,srcIndex,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Pi.sub_apply]
  match j with
  | none | some none | some (some none) => rfl
  | some (some (some i)) => exact Nat.sub_zero _

lemma support_shift {A : Type} [Semiring A] (P : Polynomial A) (n : ℕ)
    (F : A → ℕ → K) (hF : ∀ k, F 0 k = 0) :
    (∑ x ∈ P.support, if x ≤ n then F (P.coeff x) (n-x) else 0) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, F (P.coeff x.1) x.2 := by
  rw [← sum_filter,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => F (P.coeff k) l)]
  refine sum_subset (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)) ?_
  intro i hi h
  have hz : P.coeff i = 0 := by
    by_contra hn
    exact h (mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hn,Nat.le_of_lt_succ (mem_range.mp hi)⟩)
  rw [hz,hF]

lemma mulBy_support (P : Affine.BiPoly) (g : Affine.BSeq) (z : Affine.IDX) :
    (∑ x ∈ P.support, ∑ t ∈ (P.coeff x).support,
      (P.coeff x).coeff t * (if t ≤ z.1 ∧ x ≤ z.2 then g (z.1-t,z.2-x) else 0)) =
      Affine.mulBy P g z := by
  let F (Q : Polynomial K) (s : ℕ) :=
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal z.1, Q.coeff p.1 * g (p.2,s)
  rw [Affine.mulBy,← support_shift P z.2 F (by simp [F])]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ≤ z.2
  · rw [ite_eq_left hx]
    refine Eq.trans ?_ (support_shift (P.coeff x) z.1 (fun a n => a * g (n,z.2-x)) (by simp))
    exact sum_congr rfl fun t _ => by by_cases ht : t ≤ z.1 <;> simp [hx,ht]
  · simp [hx]

def YData (b : J → K) (W : J → Index I) (P : Affine.BiPoly) : Prop :=
  ∀ F : Index I → K, (∑ j, b j * ((W j (major e) : K) * F (W j))) =
    ∑ x ∈ P.support, ∑ t ∈ (P.coeff x).support, (P.coeff x).coeff t * F (srcExponent e 1 t x)

abbrev yTerms (P : Affine.BiPoly) := Σ x : ↥P.support, ↥(P.coeff x.val).support

abbrev yWeights (P : Affine.BiPoly) (j : yTerms P) : K := (P.coeff j.1.val).coeff j.2.val

abbrev yExponents (P : Affine.BiPoly) (j : yTerms P) : Index I :=
  srcExponent e 1 j.2.val j.1.val

omit [Fintype I] [Fintype L] in
lemma yData_sum (P : Affine.BiPoly) (b : J → K) (W : J → Index I)
    (hw : ∀ j, W j (major e) = 0) :
    YData e (Sum.elim (yWeights P) b) (Sum.elim (yExponents e P) W) P := by
  intro F
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  have h1 (j : yTerms P) : yExponents e P j (major e) = 1 := by
    simp [yExponents,major,srcExponent,srcIndex,srcCoord]
  simp only [Sum.elim_inl,Sum.elim_inr,hw,h1,Nat.cast_zero,Nat.cast_one,zero_mul,
    mul_zero,sum_const_zero,add_zero,one_mul]
  refine Eq.trans ?_ (sum_coe_sort P.support (fun x =>
    ∑ t ∈ (P.coeff x).support, (P.coeff x).coeff t * F (srcExponent e 1 t x)))
  exact sum_congr rfl fun x _ => sum_coe_sort (P.coeff x.val).support (fun t =>
    (P.coeff x.val).coeff t * F (srcExponent e 1 t x.val))

omit [Fintype L] in
lemma mixed_y (T R : Finset I) (b : J → K) (W : J → Index I) (P : Affine.BiPoly)
    (ht : major e ∈ T) (hp : YData e b W P) (f : PowerSeriesCoeffs I) :
    asSrc e (rawMixed T R b W (major e) f) =
      Affine.sourceY (dworkGamma 3) P (asSrc e f) := by
  have he : rawMixed T R b W (major e) = rawPlain T b W (major e) := by
    simp [rawMixed,ht]
  rw [he]
  funext z
  rw [asSrc,rawPlain_apply,Affine.sourceY]
  have h1 : srcIndex e z (major e) = z.1.2 := by simp [srcIndex,major,srcCoord]
  rw [h1,half,ite_eq_left ht]
  congr 1
  let F := fun m : Index I => if m ≤ srcIndex e z then f (srcIndex e z - m) else 0
  refine Eq.trans (b := dworkGamma 3 * (∑ j, b j * ((W j (major e) : K) * F (W j)))) ?_ ?_
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by dsimp only [F]; ring
  rw [hp F]
  by_cases hz : z.1.2 = 0
  · simp [F,src_le,hz]
  rw [ite_eq_right hz,← mulBy_support]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
  simp only [F,src_le,src_sub,Nat.one_le_iff_ne_zero.mpr hz,true_and,asSrc]

variable {T R : Finset I} {b : J → K} {W : J → Index I} {P : Affine.BiPoly}
    {c : ℕ} (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hg : Affine.GoodPoly c (c*P.natDegree) P)
    (ht : major e ∈ T) (ha : YData e b W P)

include hc he hp hg ht ha in
theorem mixed_y_injective {f g : PowerSeriesCoeffs I} (hf : Affine.OC total f)
    (hg' : Affine.OC total g)
    (heq : rawMixed T R b W (major e) f = rawMixed T R b W (major e) g) : f = g := by
  have hm := congrArg (asSrc e) heq
  rw [mixed_y e T R b W P ht ha,mixed_y e T R b W P ht ha] at hm
  exact asSrc_injective e (Affine.sourceY_inj hc he hp hg (by simpa using norm_dworkGamma_pow (p := 3))
    ((src_oc e hc f).mpr hf) ((src_oc e hc g).mpr hg') hm)

include hc he hp hg ht ha in
theorem mixed_y_exact (R : Finset I) {g : PowerSeriesCoeffs I} (hg' : Affine.OC total g) :
    (∃ f, Affine.OC total f ∧ rawMixed T R b W (major e) f = g) ↔
      Affine.sourceYProj (dworkGamma 3) P (asSrc e g) = 0 := by
  have hγ : ‖dworkGamma 3‖^2 = (3 : ℝ)⁻¹ := by simpa using norm_dworkGamma_pow (p := 3)
  rw [← Affine.sourceY_exact hc he hp hg hγ ((src_oc e hc g).mpr hg')]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,(src_oc e hc f).mpr hf,(mixed_y e T R b W P ht ha f).symm⟩
  · rintro ⟨x,hx,hf⟩
    obtain ⟨f,rfl⟩ := asSrc_surj e x
    exact ⟨f,(src_oc e hc f).mp hx,asSrc_injective e ((mixed_y e T R b W P ht ha f).trans hf)⟩

end
end FullMoment.Forms
