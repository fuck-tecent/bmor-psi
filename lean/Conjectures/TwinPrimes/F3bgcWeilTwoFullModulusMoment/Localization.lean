import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Coordinates


noncomputable section
namespace FullMoment.Affine

variable {I : Type} {d : I → ℕ} {f : Src I → K}

def negPart (z : I × ℤ) := (-z.2).toNat

def rayBelow (π : K) (f : Src I → K) (i : I) (b : ℕ) (ℓ : ℤ) : Seq :=
  if b = 0 then 0 else fun n => π*ray f i (b-1) ℓ n

def rayD (π : K) (f : Src I → K) (i : I) (b : ℕ) (ℓ : ℤ) : Seq :=
  fun n => slope (ray f i b ℓ) n + rayBelow π f i b ℓ n

lemma OC.rayBelow (hf : OC (srcDeg d 1) f) (π : K) (i : I) (b : ℕ) (ℓ : ℤ) :
    OC id (rayBelow π f i b ℓ) := by
  unfold FullMoment.Affine.rayBelow
  split
  · exact OC.zero _
  exact (hf.ray i _ _).const π

lemma OC.rayD (hf : OC (srcDeg d 1) f) (π : K) (i : I) (b : ℕ) (ℓ : ℤ) :
    OC id (rayD π f i b ℓ) :=
  (hf.ray i b ℓ).slope.add (hf.rayBelow π i b ℓ)

lemma ray_uW_pos (π : K) (f : Src I → K) (i : I) (b : ℕ) {ℓ : ℤ} (h : 0 ≤ ℓ) :
    ray (uW π f) i b (ℓ+1) = rayD π f i b ℓ := by
  funext n
  have h1 : (ℓ+1).toNat = ℓ.toNat+1 := by omega
  have h2 : (-1 + -ℓ).toNat = 0 := by omega
  have h3 : (-ℓ).toNat = 0 := by omega
  by_cases hb : b = 0 <;>
    simp [rayD,rayBelow,ray,slope,collect,coord,toAxis,along,uW,h1,h2,h3,hb,
      show ℓ.toNat+1+n = ℓ.toNat+(n+1) by omega]

lemma ray_uW_neg (π : K) (f : Src I → K) (i : I) (b : ℕ) {ℓ : ℤ} (h : ℓ < 0) :
    ray (uW π f) i b (ℓ+1) =
      fun n => bump (rayD π f i b ℓ) n + ((-ℓ).toNat:K) * ray f i b ℓ n := by
  funext n
  let m := (-(ℓ+1)).toNat
  have h1 : (ℓ+1).toNat = 0 := by omega
  have h2 : ℓ.toNat = 0 := by omega
  have h3 : (-ℓ).toNat = m+1 := by unfold m; omega
  have h4 : (-(ℓ+1)).toNat = m := rfl
  cases n with
  | zero =>
    simp only [ray,collect,coord,toAxis,along,uW,bump,h1,h2,h3,h4,add_zero,ite_true,
      or_true,zero_add]
  | succ n =>
    have hx : m+1+n = m+n.succ := by omega
    have hy : m+1+n.succ = m+n.succ+1 := by omega
    by_cases hb : b = 0 <;>
      simp only [rayD,rayBelow,ray,slope,bump,collect,coord,toAxis,along,uW,h1,h2,h3,h4,
        hb,zero_add,Nat.succ_ne_zero,or_false,ite_true,ite_false,Nat.succ_sub_one,
        hx,hy,Pi.zero_apply] <;>
      push_cast <;> ring

lemma trans1_rayD (π : K) (hf : OC (srcDeg d 1) f) (i : I) (b : ℕ) (ℓ : ℤ) (n : ℕ) :
    trans1 (rayD π f i b ℓ) n = rawCross π (toPair 0 f) ((i,ℓ),n,b) := by
  have hx := hf.ray i b ℓ
  unfold rayD
  rw [trans1_add hx.slope (hf.rayBelow _ _ _ _),trans1_slope hx]
  by_cases hb : b = 0
  · simp [rayBelow,hb,slope,rawCross,headTerm,toPair_apply]
    simp [trans1,act]
  simp only [rayBelow,ite_eq_right hb,trans1_const,slope,rawCross,headTerm,
    toPair_apply,add_zero,Nat.cast_succ]

theorem toPair_uW (π : K) (hf : OC (srcDeg d 1) f) :
    toPair 1 (uW π f) = rawW π negPart (toPair 0 f) := by
  funext z
  obtain ⟨⟨i,ℓ⟩,n,b⟩ := z
  rw [toPair_apply]
  by_cases h : 0 ≤ ℓ
  · rw [ray_uW_pos π f i b h,trans1_rayD π hf]
    simp [rawW,negPart,show (-ℓ).toNat = 0 by omega,not_lt.mpr h]
  have hm : (-ℓ).toNat ≠ 0 := by omega
  have ha := hf.rayD π i b ℓ
  rw [ray_uW_neg π f i b (lt_of_not_ge h),trans1_add ha.bump ((hf.ray i b ℓ).const _),
      trans1_const,trans1_bump ha,trans1_rayD π hf]
  simp only [rawW,Pi.add_apply,negPart,ite_eq_right hm,mulS,bump,
    trans1_rayD π hf,toPair_apply,add_zero,add_assoc]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {f g : Src I → K} {D : Polynomial K} {π : K}

abbrev UVCore (I : Type) (D : Polynomial K) := (I × Fin D.natDegree) × ℤ
def uvDeg (d : I → ℕ) (D : Polynomial K) := laurentDeg (frontDeg d D.natDegree)

def forward (D : Polynomial K) (k : ℤ) (f : Src I → K) : Row (UVCore I D) :=
  toPair k (toU D f)

def backward (hd : Mono D) (k : ℤ) (g : Row (UVCore I D)) : Src I → K :=
  toT hd (fromPair k g)

lemma OC.forward (hd : Mono D) (k : ℤ) (hf : OC (srcDeg d 1) f) :
    OC (pairDeg (uvDeg d D)) (forward D k f) :=
  (hf.toU hd).toPair k

lemma OC.backward (hd : Mono D) (k : ℤ) {h : Row (UVCore I D)}
    (hh : OC (pairDeg (uvDeg d D)) h) :
    OC (srcDeg d 1) (backward hd k h) :=
  (hh.fromPair k).toT hd

lemma forward_back (hd : Mono D) (k : ℤ) {h : Row (UVCore I D)}
    (hh : OC (pairDeg (uvDeg d D)) h) : forward D k (backward hd k h) = h := by
  unfold forward backward
  rw [toU_toT hd (hh.fromPair k),toPair_fromPair k hh]

lemma backward_fwd (hd : Mono D) (k : ℤ) (hf : OC (srcDeg d 1) f) :
    backward hd k (forward D k f) = f := by
  unfold forward backward
  rw [fromPair_toPair k (hf.toU hd),toT_toU hd hf]

lemma forward_inj (hd : Mono D) (k : ℤ) (hf : OC (srcDeg d 1) f)
    (hg : OC (srcDeg d 1) g) (he : forward D k f = forward D k g) : f = g := by
  rw [← backward_fwd hd k hf,← backward_fwd hd k hg,he]

lemma OC.sourceV (hd : Mono D) (π : K) (hf : OC (srcDeg d 1) f) :
    OC (srcDeg d 1) (sourceV π D f) := by
  rw [← toT_toU hd hf,sourceV_toT hd π (hf.toU hd)]
  exact ((hf.toU hd).uV π).toT hd

lemma OC.sourceW (hd : Mono D) (π : K) (hf : OC (srcDeg d 1) f) :
    OC (srcDeg d 1) (sourceW π D f) := by
  rw [← toT_toU hd hf,sourceW_toT hd π (hf.toU hd)]
  exact ((hf.toU hd).uW π).toT hd

lemma forward_sourceV (hd : Mono D) (π : K) (k : ℤ) (hf : OC (srcDeg d 1) f) :
    forward D k (sourceV π D f) = rawV π (forward D k f) := by
  have he := sourceV_toT hd π (hf.toU hd)
  rw [toT_toU hd hf] at he
  unfold forward
  rw [he,toU_toT hd ((hf.toU hd).uV π),toPair_uV π k (hf.toU hd)]

lemma forward_sourceW (hd : Mono D) (π : K) (hf : OC (srcDeg d 1) f) :
    forward D 1 (sourceW π D f) = rawW π negPart (forward D 0 f) := by
  have he := sourceW_toT hd π (hf.toU hd)
  rw [toT_toU hd hf] at he
  unfold forward
  rw [he,toU_toT hd ((hf.toU hd).uW π),toPair_uW π (hf.toU hd)]

lemma toU_add (hd : Mono D) (hf : OC (srcDeg d 1) f) (hg : OC (srcDeg d 1) g) :
    toU D (f+g) = toU D f + toU D g := by
  funext z
  exact actN_add hd.tri.inverse.columns (hf.tRow _ _) (hg.tRow _ _) _

lemma toPair_add (k : ℤ) (hf : OC (srcDeg d 1) f) (hg : OC (srcDeg d 1) g) :
    toPair k (f+g) = toPair k f + toPair k g := by
  funext z
  obtain ⟨⟨i,ℓ⟩,a,b⟩ := z
  exact trans1_add (hf.ray i b (ℓ+k)) (hg.ray i b (ℓ+k)) a

lemma forward_add (hd : Mono D) (k : ℤ) (hf : OC (srcDeg d 1) f)
    (hg : OC (srcDeg d 1) g) : forward D k (f+g) = forward D k f + forward D k g := by
  unfold forward
  rw [toU_add hd hf hg,toPair_add k (hf.toU hd) (hg.toU hd)]

lemma forward_neg (hd : Mono D) (k : ℤ) (hf : OC (srcDeg d 1) f) :
    forward D k (-f) = -forward D k f := by
  have hz : forward D k (0 : Src I → K) = 0 := by
    have h := forward_add hd k (OC.zero (srcDeg d 1)) (OC.zero _)
    rw [add_zero] at h
    exact (add_eq_left.mp h.symm)
  have hn : OC (srcDeg d 1) (-f) := hf.neg
  apply add_eq_zero_iff_eq_neg.mp
  rw [← forward_add hd k hn hf,neg_add_cancel,hz]

lemma forward_zero (hd : Mono D) (k : ℤ) :
    forward D k (0 : Src I → K) = 0 := by
  have h := forward_add hd k (OC.zero (srcDeg (fun _ : I => 0) 1)) (OC.zero _)
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {f g : Src I → K} {D : Polynomial K} {π : K}

theorem sourceV_inj (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg d 1) f) (hg : OC (srcDeg d 1) g)
    (eq : sourceV π D f = sourceV π D g) : f = g := by
  apply forward_inj hd 0 hf hg
  apply rawV_inj hπ (hf.forward hd 0) (hg.forward hd 0)
  rw [← forward_sourceV hd π 0 hf,← forward_sourceV hd π 0 hg,eq]

theorem sourceVW_closed (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg d 1) f) (hg : OC (srcDeg d 1) g)
    (he : sourceV π D f + sourceW π D g = 0) :
    ∃ a, OC (srcDeg d 1) a ∧ f = -sourceW π D a ∧ g = sourceV π D a := by
  have hs := congrArg (forward D 1) he
  rw [forward_add hd 1 (hf.sourceV hd π) (hg.sourceW hd π),forward_sourceV hd π 1 hf,
    forward_sourceW hd π hg,forward_zero hd] at hs
  obtain ⟨v,hv,hf',hg'⟩ := vw_closed hπ negPart (hf.forward hd 1) (hg.forward hd 0) hs
  have ha := hv.backward hd 0
  refine ⟨_,ha,?_,?_⟩
  · apply forward_inj hd 1 (g := -sourceW π D (backward hd 0 v)) hf (ha.sourceW hd π).neg
    rw [forward_neg hd 1 (ha.sourceW hd π),forward_sourceW hd π ha,forward_back hd 0 hv,hf']
  apply forward_inj hd 0 hg (ha.sourceV hd π)
  rw [forward_sourceV hd π 0 ha,forward_back hd 0 hv,hg']

def sourceVWProj (π : K) (D : Polynomial K) (f : Src I → K) : UVCore I D → K :=
  vwProj π negPart (forward D 1 f)

lemma OC.sourceVWProj (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg d 1) f) : OC (uvDeg d D) (sourceVWProj π D f) :=
  (hf.forward hd 1).vwProj hπ _

theorem sourceVW_surj (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {q : UVCore I D → K} (hq : OC (uvDeg d D) q) :
    ∃ f, OC (srcDeg d 1) f ∧ sourceVWProj π D f = q := by
  obtain ⟨h,hh,he⟩ := vwProj_surj hπ negPart hq
  exact ⟨_,hh.backward hd 1,by rw [sourceVWProj,forward_back hd 1 hh,he]⟩

theorem sourceVW_exact (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg d 1) f) :
    (∃ a b, OC (srcDeg d 1) a ∧ OC (srcDeg d 1) b ∧ sourceV π D a + sourceW π D b = f) ↔
      sourceVWProj π D f = 0 := by
  rw [sourceVWProj,← vwProj_exact hπ negPart (hf.forward hd 1)]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    rw [forward_add hd 1 (ha.sourceV hd π) (hb.sourceW hd π),
      forward_sourceV hd π 1 ha,forward_sourceW hd π hb]
    exact ⟨_,_,ha.forward hd 1,hb.forward hd 0,rfl⟩
  rintro ⟨a,b,ha,hb,he⟩
  have ha' := ha.backward hd 1
  have hb' := hb.backward hd 0
  refine ⟨_,_,ha',hb',?_⟩
  have hh : OC (srcDeg d 1) (sourceV π D (backward hd 1 a) + sourceW π D (backward hd 0 b)) :=
    (ha'.sourceV hd π).add (hb'.sourceW hd π)
  apply forward_inj hd 1 hh hf
  rw [forward_add hd 1 (ha'.sourceV hd π) (hb'.sourceW hd π),
    forward_sourceV hd π 1 ha',forward_sourceW hd π hb',
    forward_back hd 1 ha,forward_back hd 0 hb,he]

end FullMoment.Affine
end
