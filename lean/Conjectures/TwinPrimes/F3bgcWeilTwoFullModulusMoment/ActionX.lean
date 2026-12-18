import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Slabs
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Standard
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Representation
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BandOp
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Algebra
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.LocalPolynomials
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.FirstBlock

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter
open scoped Classical
noncomputable section
variable {I : Type} {G : BiPoly} {D : RingT} {d : I → ℕ} {a b c n : ℕ}
variable {f : Site I G D → K} {p : I → BiPoly}

lemma rank_bound (a b c : ℕ) (hc : 0 < c) (d : I → ℕ) (z : Site I G D) (hz : ready a b z) :
    stdDeg d G.natDegree D z ≤ d z.1.1.1.1 + (rt b z + c*rx a z) + a + b := by
  have hx := Nat.le_mul_of_pos_right (z.1.1.2+(a:ℤ)).toNat
    (Nat.zero_lt_of_lt z.1.1.1.2.isLt)
  have ht := Nat.le_mul_of_pos_right (z.2+(b:ℤ)).toNat
    (Nat.zero_lt_of_lt z.1.2.isLt)
  have hj := Nat.le_mul_of_pos_left (rx a z) hc
  obtain ⟨hl,hm⟩ := hz
  unfold rx at hj
  simp only [stdDeg,uvDeg,outDeg,frontDeg,laurentDeg,rx,rt]
  omega

lemma Rep.width (hf : Rep G D a b f p) (hm : G.Monic) (hd : Mono D)
    (hc : 0 < c) (hG : GoodPoly c (c*G.natDegree) G)
    {X T : ℕ} (hp : ∀ i, (n ≤ d i → p i = 0) ∧ (p i).natDegree ≤ X ∧ Height (p i) T) :
    Cut (stdDeg d G.natDegree D) (n+(T+c*X)+a+b) f := by
  have hh : ∀ i x t, n+(T+c*X) ≤ d i+(t+c*x) → ‖((p i).coeff x).coeff t‖ ≤ (0:ℝ) := by
    intro i x t he
    obtain ⟨hz,hx,ht⟩ := hp i
    by_cases h : n ≤ d i
    · simp [hz h]
    by_cases hu : X < x
    · simp [coeff_eq_zero_of_natDegree_lt (hx.trans_lt hu)]
    have htx := Nat.mul_le_mul_left c (le_of_not_gt hu)
    rw [coeff_eq_zero_of_natDegree_lt ((ht x).trans_lt (by omega)),norm_zero]
  intro z hz
  obtain ⟨s,hs⟩ := hf.expansion
  by_cases hzs : z ∈ s
  · exact norm_le_zero_iff.mp (hf.back hm hd hG d _ le_rfl hh z
      (by have := rank_bound a b c hc d z (hs.1 z hzs); omega))
  · exact hs.2.1 z hzs

lemma GoodPoly.enlarge {m : ℕ} (h : GoodPoly c (c*G.natDegree) G) :
    GoodPoly (c+m) ((c+m)*G.natDegree) G := by
  refine ⟨h.norm, fun x t hx => ?_⟩
  have hx' : x ≤ G.natDegree := le_natDegree_of_ne_zero (by
    intro he
    rw [he,coeff_zero] at hx
    exact hx rfl)
  have hh := Nat.mul_le_mul_left m hx'
  have ht := h.weight x t hx
  rw [Nat.add_mul,Nat.add_mul]
  omega

lemma Rep.low (hf : Rep G D 0 b f p) (hm : G.Monic) (hd : Mono D)
    (hG : GoodPoly c (c*G.natDegree) G) {T : ℕ}
    (hp : ∀ i, (p i).natDegree+1 < G.natDegree ∧ Height (p i) T)
    (z : Site I G D) (hz : f z ≠ 0) :
    z.1.1.1.2.val < G.natDegree-1 ∧ z.1.1.2 = 0 := by
  obtain ⟨s,hs⟩ := hf.expansion
  have hz' := hs.1 z (by by_contra h; exact hz (hs.2.1 z h))
  have hn := hz'.1
  have hc := GoodPoly.enlarge (m:=T+1) hG
  let l := c+(T+1)
  have hh : ∀ i x t, l*(G.natDegree-1) ≤ (0:ℕ)+(t+l*x) →
      ‖((p i).coeff x).coeff t‖ ≤ (0:ℝ) := by
    intro i x t h
    obtain ⟨hi,ht⟩ := hp i
    rcases Nat.lt_or_ge (p i).natDegree x with hx|hx
    · simp [coeff_eq_zero_of_natDegree_lt hx]
    · have hq := Nat.mul_le_mul_left l (by omega : x+1 ≤ G.natDegree-1)
      rw [Nat.mul_succ] at hq
      have hl : T < l := by unfold l; omega
      rw [coeff_eq_zero_of_natDegree_lt ((ht x).trans_lt (by omega)),norm_zero]
  have hdeg : rx 0 z < G.natDegree-1 := by
    by_contra! h
    have hr := Nat.mul_le_mul_left l h
    exact hz (norm_le_zero_iff.mp (hf.back hm hd hc (fun _ => 0) _ le_rfl hh z (by
      change _ ≤ 0 + (_ + l * _)
      omega)))
  rw [rx] at hdeg
  have hzero : z.1.1.2 = 0 := by
    by_contra hne
    have hh' := Nat.le_mul_of_pos_left G.natDegree
      (by omega : 0 < (z.1.1.2+(↑(0:ℕ):ℤ)).toNat)
    omega
  exact ⟨by omega,hzero⟩

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {e a b : ℕ}

def xBack (z : StdCore I e D) : Fin e :=
  ⟨z.1.1.1.2.val-1,by have := z.1.1.1.2.isLt; omega⟩

lemma stdOutX_atom (z : StdCore I e D) :
    stdOutX (Pi.single z 1) =
      (z.1.1.1.2.val:K) • Pi.single (xSlot z (xBack z) 0) 1 := by
  funext w
  by_cases hu : z.1.1.1.2.val = 0
  · simp only [stdOutX,hu,Nat.cast_zero,zero_smul,Pi.zero_apply]
    split
    · rename_i h
      have hn : ((((w.1.1.1.1,⟨w.1.1.1.2.val+1,h⟩),w.1.1.2),w.1.2),w.2) ≠ z := by
        intro h'
        have hh := congrArg (fun j : StdCore I e D => j.1.1.1.2.val) h'
        dsimp only at hh
        omega
      simp [hn]
    rfl
  by_cases hw : w = xSlot z (xBack z) 0
  · subst w
    have hh : (xBack z).val+1 = z.1.1.1.2.val := by simp only [xBack]; omega
    simp only [stdOutX,xSlot,add_zero,dite_eq_left z.1.1.1.2.isLt,hh,Pi.smul_apply,Pi.single_eq_same,
      smul_eq_mul,mul_one]
  rw [Pi.smul_apply,Pi.single_eq_of_ne hw,smul_zero,stdOutX]
  split
  · rename_i h
    have hn : ((((w.1.1.1.1,⟨w.1.1.1.2.val+1,h⟩),w.1.1.2),w.1.2),w.2) ≠ z := by
      intro h'
      apply hw
      simp only [xSlot,xBack,Prod.ext_iff,Fin.ext_iff,add_zero] at *
      obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h'
      exact ⟨⟨⟨⟨h1,by omega⟩,h3⟩,h4⟩,h5⟩
    rw [Pi.single_eq_of_ne hn,mul_zero]
  rfl

lemma kov_power (G : BiPoly) (A : RingT) (r m a : ℕ) :
    kov G a (C A * X^r * G^m) =
      (r:K) • (C A * X^(r-1) * G^(m+1)) +
      ((m:K) + halfShift a) • (derivative G * (C A * X^r * G^m)) := by
  have hp : G * derivative (G^m) = C (m:RingT) * (derivative G * G^m) := by
    cases m with
    | zero => simp
    | succ m =>
      rw [derivative_pow,Nat.add_sub_cancel,pow_succ]
      ring
  rw [kov,derivative_mul,derivative_mul,derivative_X_pow,derivative_C,zero_mul,zero_add,
    mul_add,mul_left_comm G (C A * X^r),hp,add_smul,pow_succ]
  simp only [← cc_mul,map_natCast]
  ring

lemma kov_term (G : BiPoly) (z : StdCore I G.natDegree D) (hz : ready a b z) :
    kov G (a+1) (term G D a b z) =
      (z.1.1.1.2.val:K) • (term G D (a+1) b (xSlot z (xBack z) 0)) +
      ((z.1.1.2:K)-1/2) • (derivative G * (term G D (a+1) b (xSlot z z.1.1.1.2 (-1)))) := by
  have hn := hz.1
  have hc : ((z.1.1.2+(a:ℤ)).toNat:K) + halfShift (a+1) = (z.1.1.2:K)-1/2 := by
    have hh : ((z.1.1.2+(a:ℤ)).toNat:K) = (z.1.1.2:K)+(a:K) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hn,Int.cast_add,Int.cast_natCast]
    rw [hh,halfShift,Nat.cast_add,Nat.cast_one]
    ring
  have ht : (z.1.1.2+(((a+1:ℕ):ℤ))).toNat = (z.1.1.2+(a:ℤ)).toNat+1 := by omega
  have hs : z.1.1.2+(-1)+(((a+1:ℕ):ℤ)) = z.1.1.2+(a:ℤ) := by omega
  simp only [term,xSlot,xBack,add_zero,kov_power,hc,ht,hs]

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {a b c M : ℕ}

lemma kov_smul_K (G : BiPoly) (a : ℕ) (s : K) (p : BiPoly) :
    kov G a (s • p) = s • kov G a p := by
  rw [← cc_mul,kov_const,cc_mul]

namespace Rep

variable {f : StdCore I G.natDegree D → K} {p : I → BiPoly}

theorem standardDX (hf : Rep G D a b f p) (he : 0 < G.natDegree) (hd : Mono D)
    (hm : G.Monic) (hG : GoodPoly c M G) :
    Rep G D (a+1) b (Affine.standardDX G he hd f) (fun i => kov G (a+1) (p i)) := by
  refine hf.by_atoms (band_standardDX (fun _ : I => 0) he hd hG)
    (kov G (a+1)) (kov_add G _) (kov_smul_K G _) (fun z hz => ?_)
  rw [Affine.standardDX,stdLog_atom,stdOutX_atom,kov_term G z hz]
  have h1 : ready (a+1) b (xSlot z (xBack z) 0) := by
    simp only [ready,xSlot] at *
    omega
  have h2 : ready (a+1) b (xSlot z z.1.1.1.2 (-1)) := by
    simp only [ready,xSlot] at *
    omega
  have h := ((Rep.atom _ h1).smul (z.1.1.1.2.val:K)).add
    (((Rep.atom _ h2).smul ((z.1.1.2:K)-1/2)).bi he hd hm hG (derivative G))
  simp only [mul_smul_comm,single_prod,single_smul,
    show (xSlot z (xBack z) 0).1.1.1.1 = z.1.1.1.1 from rfl,
    show (xSlot z z.1.1.1.2 (-1)).1.1.1.1 = z.1.1.1.1 from rfl,single_add] at h
  exact h

end Rep
end
end FullMoment.Window

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {F : Module.End K V} {ι : W →ₗ[K] V} {A : Finset I} {D : I → Module.End K V}
    {e : Order I} {i : I}

structure Complement (F : Module.End K V) (ι : W →ₗ[K] V) : Prop where
  onto : ∀ x, ∃ u v, F u + ι v = x
  zero : ∀ u v, F u + ι v = 0 → u = 0 ∧ v = 0

lemma Complement.bijective (h : Complement F ι) :
    Function.Bijective (F.coprod ι) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨u,v⟩ hx
    obtain ⟨hu,hv⟩ := h.zero u v hx
    exact Prod.ext hu hv
  · intro x
    obtain ⟨u,v,hx⟩ := h.onto x
    exact ⟨(u,v),hx⟩

def Complement.equiv (h : Complement F ι) : (V × W) ≃ₗ[K] V :=
  LinearEquiv.ofBijective (F.coprod ι) h.bijective

def Complement.push (h : Complement F ι) : V →ₗ[K] W :=
  (LinearMap.snd K V W).comp h.equiv.symm.toLinearMap

lemma Complement.push_eq (h : Complement F ι) (u : V) (v : W) :
    h.push (F u + ι v) = v :=
  congrArg Prod.snd (h.equiv.symm_apply_apply (u,v))

lemma Complement.retract (h : Complement F ι) (v : W) : h.push (ι v) = v := by
  simpa only [map_zero,zero_add] using h.push_eq 0 v

lemma Complement.exact (h : Complement F ι) (x : V) : h.push x = 0 ↔ ∃ u, F u = x := by
  constructor
  · obtain ⟨u,v,rfl⟩ := h.onto x
    rw [h.push_eq]
    intro hv
    exact ⟨u,by rw [hv,map_zero,add_zero]⟩
  · rintro ⟨u,rfl⟩
    simpa only [map_zero,add_zero] using h.push_eq u 0

lemma Complement.inj (h : Complement F ι) : Function.Injective F := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  exact (h.zero x 0 (by rw [hx,map_zero,add_zero])).1

lemma Complement.surj (h : Complement F ι) : Function.Surjective h.push :=
  fun v => ⟨ι v,h.retract v⟩

def reducedOp (D : I → Module.End K V) (h : Complement (D i) ι) (j : I) :
    Module.End K W := h.push.comp ((D j).comp ι)

lemma Complement.step (h : Complement (D i) ι) (hf : Flat e A D) (hi : i ∈ A) :
    Step A i D (reducedOp D h) h.push := by
  have hs := induced_step hf hi h.inj h.surj h.exact
  refine ⟨hi,h.inj,h.surj,h.exact,?_⟩
  intro j hj x
  change _ = h.push (D j (ι (h.push x)))
  rw [hs.commute j hj,hs.commute j hj,h.retract]

omit [Fintype I] in
lemma Complement.reducedOp_zero (h : Complement (D i) ι) (j : I) (v : W) :
    reducedOp D h j v = 0 ↔ ∃ u, D i u = D j (ι v) := h.exact _

end
end FullMoment.Forms.Koszul

namespace FullMoment.Affine
open Dwork Polynomial FullMoment.Forms.Koszul
open scoped Classical
noncomputable section
variable {I : Type} {e : ℕ} {D : Polynomial K}

def embedMap (d : I → ℕ) (e : ℕ) (D : Polynomial K) :
    oc (xDeg d e D) →ₗ[K] oc (stdDeg d e D) where
  toFun u := ⟨embed u.val,OC.embed u.property⟩
  map_add' u v := Subtype.ext (embed_add u.val v.val)
  map_smul' a u := Subtype.ext (embed_const a u.val)

variable {d : I → ℕ} {P : BiPoly} {he : 0 < P.natDegree} {hd : Mono D}

def XHorizontal (d : I → ℕ) (P : BiPoly) (he : 0 < P.natDegree) (hd : Mono D)
    (v : XCore I P.natDegree D → K) : Prop :=
  ∃ f, OC (stdDeg d P.natDegree D) f ∧
    standardDX P he hd f = standardDT P he hd (embed v)

lemma ExactX.complement (h : ExactX d P he hd)
    {F : Module.End K (oc (stdDeg d P.natDegree D))}
    (hF : ∀ x, (F x).val = standardDX P he hd x.val) :
    Complement F (embedMap d P.natDegree D) := by
  constructor
  · intro x
    obtain ⟨f,v,hf,hv,hx⟩ := h.onto x.val x.property
    refine ⟨⟨f,hf⟩,⟨v,hv⟩,Subtype.ext ?_⟩
    rw [Submodule.coe_add,hF]
    exact hx
  · intro x y hx
    have hs := congrArg Subtype.val hx
    rw [Submodule.coe_add,hF] at hs
    obtain ⟨h₁,h₂⟩ := h.zero x.val y.val x.property y.property hs
    exact ⟨Subtype.ext h₁,Subtype.ext h₂⟩

end
end FullMoment.Affine

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Polynomial K} {D : Polynomial K}
    {a : J → K} {W : J → Index (Fin 6)} {c : ℕ}

abbrev reducedSpace (b : ι → Polynomial K) (D : Polynomial K) :=
  ↥(Koszul.oc (Affine.xDeg Affine.noDeg (biRoots b).natDegree D))

theorem Good.six_embedding (h : Good b D c) (e : Order (Fin 6))
    (he : phaseForm a W = sixOver b D)
    (hx : Affine.ExactX Affine.noDeg (biRoots b) h.deg h.main) :
    ClearBelow sixMask ∅ a W e 5 ∧
      ∃ j : daggerH sixMask ∅ a W e 5 →ₗ[K] reducedSpace b D,
        Function.Injective j ∧ ∀ x, Affine.XHorizontal Affine.noDeg (biRoots b) h.deg h.main
          (j x).val := by
  obtain ⟨E,hE,hx',ht'⟩ := h.six_standard e he
  have hflat := hE.flat (Koszul.direction_flat sixMask ∅ a W e)
  have hc := hx.complement (F := E 1) hx'
  have hs := hc.step hflat (show (1 : Fin 6) ∈ ({0,1} : Finset (Fin 6)) by simp)
  have hr := hE.trans hs.reduces
  obtain ⟨j,hj⟩ := hr.horiz_inj e
  let k : daggerH sixMask ∅ a W e 5 →ₗ[K] reducedSpace b D :=
    { toFun x := (j x).val
      map_add' x y := congrArg Subtype.val (map_add j x y)
      map_smul' a x := congrArg Subtype.val (map_smul j a x) }
  refine ⟨hr.below_full e,k,fun _ _ h => hj (Subtype.ext h),?_⟩
  intro x
  have hh : Koszul.reducedOp E hc 0 (j x).val = 0 := (j x).property 0 (by simp)
  obtain ⟨u,hu⟩ := (hc.reducedOp_zero 0 _).mp hh
  refine ⟨u.val,u.property,?_⟩
  rw [← hx',hu,ht']
  rfl

theorem Good.six_rank (h : Good b D c) (e : Order (Fin 6))
    (he : phaseForm a W = sixOver b D)
    (hb : Function.Injective b) (hd : ∀ i, Connection.delta b i ∣ D)
    (hx : Affine.ExactX Affine.noDeg (biRoots b) h.deg h.main)
    {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (j : (Affine.XCore Unit (biRoots b).natDegree D → K) →ₗ[K] V)
    (hj : ∀ v, Affine.OC (Affine.xDeg Affine.noDeg (biRoots b).natDegree D) v →
      Affine.XHorizontal Affine.noDeg (biRoots b) h.deg h.main v → j v = 0 → v = 0)
    (hv : Module.finrank K V ≤ Fintype.card ι) :
    RanksFor (sixOver b D) (Fintype.card ι * (D.natDegree+1)) (Fintype.card ι) := by
  obtain ⟨hcl,f,hf,hh⟩ := h.six_embedding e he hx
  let g : daggerH sixMask ∅ a W e 5 →ₗ[K] V := j.comp
    ((Koszul.oc (Affine.xDeg Affine.noDeg (biRoots b).natDegree D)).subtype.comp f)
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun x hx => hf ?_
    rw [map_zero]
    exact Subtype.ext (hj _ (f x).property (hh x) hx)
  exact ranks_of_lower hb h.nonempty h.main.monic.ne_zero hd e he hcl
    (FiniteDimensional.of_injective g hg)
    ((LinearMap.finrank_le_finrank_of_injective hg).trans hv)

end
end FullMoment.Forms.Slots

namespace FullMoment.Connection
open Polynomial FullMoment.Affine
open scoped Classical
noncomputable section
variable {G : BiPoly} {S : RingT}

lemma reduce_dt (hm : G.Monic) (he : 1 < G.natDegree) (hs : Separator G S)
    (j : Fin (G.natDegree-1)) :
    ∃ q u : BiPoly, q.natDegree < G.natDegree ∧ u.natDegree < G.natDegree-1 ∧
      C S * (halfShift 1 • (dt G * X^j.val)) = kov G 1 q + G*u := by
  let p : BiPoly := halfShift 1 • (dt G * X^j.val)
  have ht : (dt G).natDegree ≤ G.natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [dt_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]
  have hp : p.natDegree ≤ G.natDegree + j.val :=
    (natDegree_smul_le _ _).trans (natDegree_mul_le.trans
      (Nat.add_le_add ht (natDegree_X_pow_le _)))
  have hd : (p /ₘ G).natDegree ≤ j.val := by
    rw [natDegree_divByMonic p hm]
    omega
  obtain ⟨M,hM⟩ := division_exists hm he hs
  obtain ⟨n,hn⟩ := Height.some (modByMonic p G)
  have hn1 : G ≠ 1 := by intro h; rw [h,natDegree_one] at he; omega
  obtain ⟨q,v,hqv,hq,hv,-,-⟩ := pole_step hM hn (natDegree_modByMonic_lt _ hm hn1) 1
  refine ⟨q,v+C S*(p /ₘ G),hq,?_,?_⟩
  · have hc : (C S * (p /ₘ G)).natDegree ≤ j.val := (natDegree_C_mul_le _ _).trans hd
    exact (natDegree_add_le _ _).trans_lt (max_lt (by omega) (hc.trans_lt j.isLt))
  · change C S*p = _
    calc
      _ = C S*(modByMonic p G + G*(p /ₘ G)) := by rw [modByMonic_add_div]
      _ = _ := by rw [mul_add,hqv]; ring

end
end FullMoment.Connection
