import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part014A

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part038.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzTypeIIReindex
open HinzVaughan HinzDivisorMoment HinzTypeIICoefficient HinzTypeIIBlock GoldenTypeI HinzBilinearIdeal
open scoped Classical BigOperators

theorem weighted_sign_split {ι : Type*} [Fintype ι] (F : Family ι) {r s : ℝ}
    (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r) (I : Finset (Ideal GI))
    (f : Finset (Ideal GI) → Index F → ℂ) (B : ℝ)
    (hadd : ∀ (P : Ideal GI → Prop) (p : Index F),
      f I p = f (I.filter P) p + f (I.filter (fun j => ¬P j)) p)
    (hb : ∀ (J : Finset (Ideal GI)), J ⊆ I → ∀ o : Bool,
      (∀ j∈J, axis o s (rep htr hnm hr j)=|σ s (rep htr hnm hr j)|) →
      (∑ p : Index F,(phi F p.1)⁻¹*‖f J p‖) ≤ B) :
    (∑ p : Index F,(phi F p.1)⁻¹*‖f I p‖) ≤ B+B := by
  let P (j : Ideal GI) := 0≤σ s (rep htr hnm hr j)
  have h₁ := hb (I.filter P) (Finset.filter_subset _ _) false (fun j hj =>
    (abs_of_nonneg (show 0≤σ s (rep htr hnm hr j) from (Finset.mem_filter.mp hj).2)).symm)
  have h₂ := hb (I.filter (fun j => ¬P j)) (Finset.filter_subset _ _) true (fun j hj =>
    (abs_of_neg (show σ s (rep htr hnm hr j)<0 from lt_of_not_ge (Finset.mem_filter.mp hj).2)).symm)
  apply le_trans _ (add_le_add h₁ h₂)
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun p _ => ?_)
  rw [hadd P p,←mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

noncomputable def aSupport {r s M : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (hM : 0<M) (I : Finset (Ideal GI)) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (o : Bool) (hsign : ∀ j∈I, axis o s (rep htr hnm hr j)=|σ s (rep htr hnm hr j)|) :
    Support r s where
  I := ⊤
  hI := top_ne_bot
  S := I.image (rep htr hnm hr)
  hmem := by simp
  X := 5*Real.sqrt M
  Y := 5*Real.sqrt M
  hx := by positivity
  hy := by positivity
  o := o
  inside := by
    intro a ha; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    have h := rep_spec htr hnm hr (hI j hj).1
    have h' := rep_band htr hnm hr hM (hI j hj).1 (hI j hj).2.1 (hI j hj).2.2
    rw [hsign j hj]
    exact ⟨h.2.1,h.2.2.1,h'.2.1,h'.2.2.2⟩

noncomputable def bSupport {r s M W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hM : 0<M) (hW : 0<W) (hH : 0<H) (o : Bool) : Support r s where
  I := ⊤
  hI := top_ne_bot
  S := oriented_cellPoints o htr hnm 0 0 (W:=10*W/Real.sqrt M) (H:=10*H/Real.sqrt M) (by positivity) (by positivity)
  hmem := by simp
  X := 10*W/Real.sqrt M
  Y := 10*H/Real.sqrt M
  hx := by positivity
  hy := by positivity
  o := o
  inside := by
    intro b hb
    have h := (mem_oriented_cellPoints ..).mp hb
    simp only [oriented_inCell,zero_add] at h
    exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩

set_option maxHeartbeats 700000 in
theorem raw_fiber {r s M W H ξ η : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (hM : 0<M) (hW : 0<W) (hH : 0<H) {i : Ideal GI}
    (hi : i≠⊥) (hlo : M/2≤normI i) (hhi : normI i≤M)
    (hξ : ξ≤W) (hη : η≤H)
    (o : Bool) (hsign : axis o s (rep htr hnm hr i)=|σ s (rep htr hnm hr i)|) (F : GI→ℂ) :
    (∑ n∈(cutoffPoints htr hnm 0 0 hW hH ξ η).filter (·∈i),F n) =
    ∑ b∈(bSupport htr hnm hM hW hH o).S,
      if σ r (rep htr hnm hr i*b)≤ξ ∧ |σ s (rep htr hnm hr i*b)|≤η then
        F (rep htr hnm hr i*b) else 0 := by
  let a := rep htr hnm hr i
  let B := bSupport htr hnm hM hW hH o
  let C := B.S.filter (fun b=>σ r (a*b)≤ξ ∧ |σ s (a*b)|≤η)
  let T := (cutoffPoints htr hnm 0 0 hW hH ξ η).filter (·∈i)
  have hspec := rep_spec htr hnm hr hi
  have hpr : prin a=i := hspec.1
  have har : 0<σ r a := hspec.2.1
  have has : 0 < |σ s a| := hspec.2.2.1
  have hband := rep_band htr hnm hr hM hi hlo hhi
  have ha1 : Real.sqrt M/10≤σ r a := hband.1
  have ha2 : Real.sqrt M/10 ≤ |σ s a| := hband.2.2.1
  have hsM : 0<Real.sqrt M := Real.sqrt_pos.mpr hM
  have hr' : r*r=2+6*r := by linear_combination r*htr-hnm
  have hs' : s*s=2+6*s := by linear_combination s*htr-hnm
  have hmul (b : GI) : σ s (a*b) = |σ s a| * axis o s b := by
    have H := HinzBilinearAux.axis_mul_factor o o s hs' a b
    have ho : HinzBilinearAux.prodOrient o o = false := by cases o <;> rfl
    rw [ho,show axis o s a=|σ s a| from hsign] at H
    exact H
  have hcut (n : GI) : n∈T ↔ (0<σ r n ∧ σ r n≤ξ ∧ 0<σ s n ∧ σ s n≤η) ∧ n∈i := by
    simp only [T,cutoffPoints,Finset.mem_filter,mem_cellPoints,inCell,zero_add]
    constructor
    · rintro ⟨⟨⟨a,_,b,_⟩,c,d⟩,e⟩; exact ⟨⟨a,c,b,d⟩,e⟩
    · rintro ⟨⟨a,c,b,d⟩,e⟩; exact ⟨⟨⟨a,c.trans hξ,b,d.trans hη⟩,c,d⟩,e⟩
  have hmaps : C.image (a*·)=T := by
    ext n; rw [Finset.mem_image,hcut]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨hb,hx,hy⟩ := Finset.mem_filter.mp hb
      have H := B.inside b hb
      have hpos : 0 < σ s (a*b) := by rw [hmul]; exact mul_pos has H.2.1
      rw [abs_of_pos hpos] at hy
      refine ⟨⟨?_,hx,hpos,hy⟩,?_⟩
      · rw [σ_mul hr']; exact mul_pos har H.1
      · rw [←hpr]; exact Ideal.mem_span_singleton.mpr (dvd_mul_right a b)
    · rintro ⟨⟨hx,hx',hy,hy'⟩,hni⟩
      have hdiv : a∣n := Ideal.mem_span_singleton.mp (show n∈prin a from hpr.symm ▸ hni)
      obtain ⟨b,hba⟩ := hdiv
      subst n
      have hbr : 0<σ r b := pos_of_mul_pos_right (by rwa [←σ_mul hr']) har.le
      have hbs : 0<axis o s b := pos_of_mul_pos_right (by rwa [←hmul]) has.le
      have hbr' : σ r b≤10*W/Real.sqrt M := by
        apply (le_div_iff₀ hsM).mpr
        rw [σ_mul hr'] at hx'
        nlinarith [mul_le_mul_of_nonneg_right ha1 hbr.le]
      have hbs' : axis o s b≤10*H/Real.sqrt M := by
        apply (le_div_iff₀ hsM).mpr
        rw [hmul] at hy'
        nlinarith [mul_le_mul_of_nonneg_right ha2 hbs.le]
      refine ⟨b,Finset.mem_filter.mpr ⟨?_,hx', by rwa [abs_of_pos hy]⟩,rfl⟩
      apply (mem_oriented_cellPoints o (L:=0) (V:=0) htr hnm (W:=10*W/Real.sqrt M) (H:=10*H/Real.sqrt M) (by positivity) (by positivity) b).mpr
      simpa only [oriented_inCell,zero_add] using And.intro hbr (And.intro hbr' (And.intro hbs hbs'))
  have ha0 : a≠0 := by rintro hzero; rw [hzero] at har; simp [σ] at har
  change (∑ n∈T,F n) = _
  rw [←hmaps,Finset.sum_image (fun _ _ _ _ he=>mul_left_cancel₀ ha0 he)]
  exact Finset.sum_filter ..

theorem quotient_prin {a b : GI} (ha : a≠0) : quotI (prin (a*b)) (prin a)=prin b := by
  have h : prin (a*b)=prin a*prin b := (Ideal.span_singleton_mul_span_singleton ..).symm
  have hd : prin (a*b)≤prin a := h ▸ Ideal.mul_le_left
  exact mul_left_cancel₀ (prin_ne ha) ((quotI_spec hd).symm.trans h)

noncomputable def rawBlock {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) (I : Finset (Ideal GI)) (U ξ η : ℝ) (χ : GI→ℂ) :=
  ∑ n∈cutoffPoints htr hnm 0 0 hW hH ξ η,
    ∑ j∈I,if n∈j then
      (lambdaI j:ℂ)*(betaCoeff U (quotI (prin n) j):ℂ)*χ n else 0

theorem factor_raw {ι : Type*} [Fintype ι] (F : Family ι) {r s W H M : ℝ}
    (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r) (hM : 0<M) (hW : 0<W) (hH : 0<H)
    (I : Finset (Ideal GI)) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (o : Bool) (hsign : ∀ j∈I, axis o s (rep htr hnm hr j)=|σ s (rep htr hnm hr j)|)
    (U ξ η : ℝ) (hξ : ξ≤W) (hη : η≤H) (p : Index F) :
    rawBlock htr hnm hW hH I U ξ η (char F p) =
    hypSum F (aSupport htr hnm hr hM I hI o hsign) (bSupport htr hnm hM hW hH o) aCoeff (bCoeff U) p (ξ,η) := by
  have hinj : Set.InjOn (rep htr hnm hr) I := by
    intro a ha b hb he
    rw [←(rep_spec htr hnm hr (hI a ha).1).1,←(rep_spec htr hnm hr (hI b hb).1).1,he]
  unfold rawBlock hypSum HinzBilinearAux.boxSum
  rw [Finset.sum_comm]
  change _ = ∑ a∈I.image (rep htr hnm hr), _
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.sum_filter]
  rw [raw_fiber htr hnm hr hM hW hH (hI j hj).1 (hI j hj).2.1 (hI j hj).2.2 hξ hη o (hsign j hj)]
  apply Finset.sum_congr rfl
  intro b hb
  let a := rep htr hnm hr j
  have hpr : prin a=j := (rep_spec htr hnm hr (hI j hj).1).1
  have ha0 : a≠0 := by
    have ha : 0<σ r a := (rep_spec htr hnm hr (hI j hj).1).2.1
    rintro h; rw [h] at ha; simp [σ] at ha
  have hq : quotI (prin (a*b)) j=prin b := by rw [←hpr,quotient_prin ha0]
  change (if σ r (a*b)≤ξ ∧ |σ s (a*b)|≤η then _ else _) =
    (if σ r (a*b)≤ξ ∧ |σ s (a*b)|≤η then _ else _)
  change (if σ r (a*b)≤ξ ∧ |σ s (a*b)|≤η then (lambdaI j:ℂ)*(betaCoeff U (quotI (prin (a*b)) j):ℂ)*char F p (a*b) else 0) =
    (if σ r (a*b)≤ξ ∧ |σ s (a*b)|≤η then aCoeff a*bCoeff U b*char F p (a*b) else 0)
  simp only [aCoeff,bCoeff,hq,hpr]
end Zsqrt3Chen.HinzTypeIIReindex

end

section
namespace Zsqrt3Chen.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce)
open HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment HinzTypeIICoefficient IncidenceAlgebra
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

def botDivWindow (t : GZ) : DivWindow t := ⟨Ideal.span {t}, Ideal.mem_span_singleton_self t⟩
def topDivWindow (t : GZ) : DivWindow t := ⟨⊤, trivial⟩
theorem le_topDivWindow (t : GZ) (k : DivWindow t) : k ≤ topDivWindow t :=
  (show k.val ≤ (⊤ : Ideal GZ) from le_top)
theorem botDivWindow_le (t : GZ) (k : DivWindow t) : botDivWindow t ≤ k :=
  (Ideal.span_singleton_le_iff_mem _).mpr k.property

@[simp] theorem quotI_top (a : Ideal GZ) : quotI a ⊤ = a := by
  simpa only [←Ideal.one_eq_top,one_mul] using (quotI_spec (show a≤⊤ from le_top)).symm

@[simp] theorem windowNorm_top (t : GZ) : windowNorm t (topDivWindow t) = 1 := by
  simp [windowNorm,topDivWindow,normI]

theorem s1_point_incidence (t : GZ) [NeZero t] (U : ℝ) :
    low (windowNorm t) U (mangoldt (windowNorm t)) (botDivWindow t) (topDivWindow t) =
      if normI (Ideal.span {t})≤U then lambdaI (Ideal.span {t}) else 0 := by
  have h := standard_mangoldt_apply t (botDivWindow_le t (topDivWindow t))
  change mangoldt (windowNorm t) (botDivWindow t) (topDivWindow t) =
    lambdaI (quotI (Ideal.span {t}) ⊤) at h
  simp only [quotI_top] at h
  change (if windowNorm t (botDivWindow t) ≤ U*windowNorm t (topDivWindow t) then
      mangoldt (windowNorm t) (botDivWindow t) (topDivWindow t) else 0) = _
  rw [windowNorm_top,mul_one,h]
  rfl

theorem s3_point_incidence (t : GZ) [NeZero t] (U : ℝ) (I : Finset (Ideal GZ))
    (hI : ∀ a, a∈I ↔ a≠⊥ ∧ normI a≤U) :
    (low (windowNorm t) U (mu ℝ)*logKernel (windowNorm t)) (botDivWindow t) (topDivWindow t) =
    ∑ d ∈ I with t∈d, muI d*(Real.log (normI (Ideal.span {t}))-Real.log (normI d)) := by
  let a := botDivWindow t
  let b := topDivWindow t
  let N := normI (Ideal.span {t})
  let f (d : Ideal GZ) := muI d*(Real.log N-Real.log (normI d))
  have a0 : a.val ≠ 0 := window_ne_zero t a
  have hab : a≤b := botDivWindow_le t b
  have hr (k : DivWindow t) :
      (low (windowNorm t) U (mu ℝ)) a k * logKernel (windowNorm t) k b =
        if normI (quotI a.val k.val)≤U then f (quotI a.val k.val) else 0 := by
    have ha : a≤k := botDivWindow_le t k
    have hb : k≤b := le_topDivWindow t k
    have hkN : 0<normI k.val := windowNorm_pos t k
    have hdN : 0<normI (quotI a.val k.val) := by
      have hd : quotI a.val k.val ≠ ⊥ := by
        intro hh; change quotI a.val k.val = 0 at hh; exact a0 (by rw [quotI_spec ha,hh,mul_zero])
      exact zero_lt_one.trans_le (normI_ge_one hd)
    have hN : normI a.val = normI k.val * normI (quotI a.val k.val) :=
      (congrArg normI (quotI_spec ha)).trans (normI_mul _ _)
    have hcut : windowNorm t a≤U*windowNorm t k ↔ normI (quotI a.val k.val)≤U := by
      dsimp [windowNorm]
      rw [hN,mul_comm U,mul_le_mul_iff_right₀ hkN]
    have hl : Real.log (windowNorm t k)=Real.log N-Real.log (normI (quotI a.val k.val)) := by
      change Real.log (normI k.val)=Real.log (normI a.val)-_
      rw [hN,Real.log_mul hkN.ne' hdN.ne',add_sub_cancel_right]
    have hb' : windowNorm t b = 1 := windowNorm_top t
    simp only [low,IncidenceAlgebra.coe_mk,hcut,incidence_mu_eq_scalar,scalarKernel,ite_eq_left ha,
      logKernel,ite_eq_left hb,hb',Real.log_one,sub_zero,hl,ite_mul,zero_mul,f]
  change (low (windowNorm t) U (mu ℝ)*logKernel (windowNorm t)) a b = ∑ d ∈ I with t∈d, f d
  rw [IncidenceAlgebra.mul_apply]
  simp only [hr]
  rw [left_divisor_sum t hab (fun d => if normI d≤U then f d else 0)]
  have hb : quotI a.val b.val = (Ideal.span {t}) := quotI_top _
  rw [hb,←Finset.sum_filter]
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d
  have hz : (Ideal.span ({t}:Set GZ))≠⊥ :=
    fun he => NeZero.ne t (Ideal.span_singleton_eq_bot.mp he)
  rw [Finset.mem_filter,Finset.mem_filter,mem_divs hz,hI]
  have hdr : d ∣ Ideal.span ({t}:Set GZ) ↔ t∈d :=
    Ideal.dvd_iff_le.trans (Ideal.span_singleton_le_iff_mem _)
  rw [hdr]
  exact ⟨fun ⟨hm,hU⟩ => ⟨⟨fun he => NeZero.ne t (Ideal.mem_bot.mp (he ▸ hm)),hU⟩,hm⟩,
    fun ⟨⟨_,hU⟩,hm⟩ => ⟨hm,hU⟩⟩

set_option maxHeartbeats 1600000 in

theorem s2_point_incidence (t : GZ) [NeZero t] (U : ℝ) (I : Finset (Ideal GZ))
    (hI : ∀ a, a∈I ↔ a≠⊥ ∧ normI a≤U) :
    (low (windowNorm t) U (mu ℝ) * zeta ℝ * low (windowNorm t) U (mangoldt (windowNorm t)) : IA (DivWindow t))
      (botDivWindow t) (topDivWindow t) =
    ∑ p ∈ I.product I with t∈p.1*p.2, lambdaI p.1 * muI p.2 := by
  let a := botDivWindow t
  let b := topDivWindow t
  let G := low (windowNorm t) U (mu ℝ)
  let L := low (windowNorm t) U (mangoldt (windowNorm t))
  let Z : IA (DivWindow t) := zeta ℝ
  let P := (Finset.Icc a b).sigma (fun k => Finset.Icc a k)
  let pair (p : (k : DivWindow t) × DivWindow t) : Ideal GZ × Ideal GZ :=
    (p.1.val,quotI a.val p.2.val)
  let good (p : (k : DivWindow t) × DivWindow t) := normI (pair p).1≤U ∧ normI (pair p).2≤U
  have hquot (j : DivWindow t) : quotI a.val j.val ≠ 0 := by
    intro h
    exact window_ne_zero t a (by rw [quotI_spec (botDivWindow_le t j),h,mul_zero])
  have hP (p : (k : DivWindow t) × DivWindow t) (hp : p∈P) :
      G a p.2 * Z p.2 p.1 * L p.1 b =
      if good p then lambdaI (pair p).1 * muI (pair p).2 else 0 := by
    obtain ⟨hk,hj⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_,hkb⟩ := Finset.mem_Icc.mp hk
    obtain ⟨haj,hjk⟩ := Finset.mem_Icc.mp hj
    have hN : normI a.val = normI p.2.val * normI (quotI a.val p.2.val) :=
      (congrArg normI (quotI_spec haj)).trans (normI_mul _ _)
    have hcut : windowNorm t a≤U*windowNorm t p.2 ↔ normI (quotI a.val p.2.val)≤U := by
      dsimp [windowNorm]; have hp : 0<normI p.2.val := windowNorm_pos t p.2
      rw [hN,mul_comm U,mul_le_mul_iff_right₀ hp]
    have hkB : windowNorm t b = 1 := windowNorm_top t
    have hm := standard_mangoldt_apply t hkb
    change mangoldt (windowNorm t) p.1 b = lambdaI (quotI p.1.val ⊤) at hm
    rw [quotI_top] at hm
    simp only [G,L,Z,low,IncidenceAlgebra.coe_mk,hcut,incidence_mu_eq_scalar,scalarKernel,
      ite_eq_left haj,IncidenceAlgebra.zeta_of_le hjk,mul_one,hkB,hm,good,pair]
    change ((if normI (quotI a.val p.2.val)≤U then muI (quotI a.val p.2.val) else 0) *
      (if normI p.1.val≤U then lambdaI p.1.val else 0)) = _
    by_cases h1 : normI p.1.val≤U <;> by_cases h2 : normI (quotI a.val p.2.val)≤U <;>
      simp [h1,h2,mul_comm]
  change (G*Z*L) a b = _
  rw [IncidenceAlgebra.mul_apply]
  simp_rw [IncidenceAlgebra.mul_apply (f:=G) (g:=Z),Finset.sum_mul]
  rw [←show (∑ p ∈ P, G a p.2 * Z p.2 p.1 * L p.1 b) = _ from
    Finset.sum_sigma (Finset.Icc a b) (fun k => Finset.Icc a k) _]
  rw [Finset.sum_congr rfl hP,←Finset.sum_filter]
  refine Finset.sum_nbij pair ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hk,hgood⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hj⟩ := Finset.mem_sigma.mp hk
    obtain ⟨haj,hjk⟩ := Finset.mem_Icc.mp hj
    have hm : Ideal.span ({t}:Set GZ) ≤ (pair p).1*(pair p).2 := by
      change a.val ≤ p.1.val * quotI a.val p.2.val
      calc
        a.val = p.2.val*quotI a.val p.2.val := quotI_spec haj
        _ ≤ _ := Ideal.mul_mono_left (show p.2.val ≤ p.1.val from hjk)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(hI _).mpr ⟨window_ne_zero t p.1,hgood.1⟩,(hI _).mpr ⟨hquot p.2,hgood.2⟩⟩,
      (Ideal.span_singleton_le_iff_mem _).mp hm⟩
  · intro p hp q hq he
    obtain ⟨⟨_,hpj⟩,_⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2
    obtain ⟨⟨_,hqj⟩,_⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hq).1,
      (Finset.mem_filter.mp hq).2
    have hk : p.1=q.1 := Subtype.ext (congrArg Prod.fst he)
    have hj : p.2=q.2 := by
      apply Subtype.ext
      have hh := congrArg Prod.snd he
      change quotI a.val p.2.val = quotI a.val q.2.val at hh
      apply mul_right_cancel₀ (hquot p.2)
      rw [←quotI_spec (Finset.mem_Icc.mp hpj).1,hh,
        ←quotI_spec (Finset.mem_Icc.mp hqj).1]
    have pp : (p.1,p.2) = (q.1,q.2) := Prod.ext hk hj
    exact congrArg (fun x : DivWindow t × DivWindow t => (⟨x.1,x.2⟩ : (k : DivWindow t) × DivWindow t)) pp
  · intro p hp
    obtain ⟨hpi,hpt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hpi
    have hle : a.val ≤ p.1*p.2 := (Ideal.span_singleton_le_iff_mem _).mpr hpt
    have hap2 : a.val ≤ p.2 := hle.trans Ideal.mul_le_right
    let jI := quotI a.val p.2
    have he : a.val = p.2*jI := quotI_spec hap2
    have hkj : jI≤p.1 := by
      obtain ⟨e,he'⟩ := Ideal.dvd_iff_le.mpr hle
      apply Ideal.dvd_iff_le.mp
      refine ⟨e,mul_left_cancel₀ ((hI _).mp hp2).1 ?_⟩
      calc _ = a.val := he.symm
           _ = (p.1*p.2)*e := he'
           _ = _ := by ring
    have haj : a.val≤jI := by rw [he]; exact Ideal.mul_le_right
    let j : DivWindow t := ⟨jI,haj a.property⟩
    let k : DivWindow t := ⟨p.1,hkj j.property⟩
    have hquot' : quotI a.val j.val = p.2 := by
      apply mul_left_cancel₀ (window_ne_zero t j)
      calc
        _ = a.val := (quotI_spec (botDivWindow_le t j)).symm
        _ = _ := by rw [he]; change p.2*jI=jI*p.2; ring
    have hmem : (⟨k,j⟩ : (i : DivWindow t) × DivWindow t)∈P :=
      Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨botDivWindow_le t k,le_topDivWindow t k⟩,
        Finset.mem_Icc.mpr ⟨botDivWindow_le t j,hkj⟩⟩
    exact ⟨⟨k,j⟩,Finset.mem_filter.mpr ⟨hmem,by
      change normI p.1≤U ∧ normI (quotI a.val j.val)≤U
      rw [hquot']
      exact ⟨((hI _).mp hp1).2,((hI _).mp hp2).2⟩⟩,Prod.ext rfl hquot'⟩
  · intro p _; rfl

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.HinzTypeIIPoint
open HinzVaughan HinzMobius HinzDivisorMoment HinzTypeIICoefficient GoldenTypeI IncidenceAlgebra
open scoped Classical BigOperators

theorem beta_zero_small {i : Ideal GI} (hi : i≠⊥) {U : ℝ} (hU : normI i≤U) :
    betaCoeff U i=0 := by
  rw [betaCoeff]
  have he : (∑ d∈divs i,if normI d≤U then muI d else 0) = ∑ d∈divs i,muI d :=
    Finset.sum_congr rfl fun d hd=>ite_eq_left ((normI_le_of_dvd hi ((mem_divs hi).mp hd)).trans hU)
  rw [he,muI_divisor_sum i hi (divs i) (fun d=>mem_divs hi),sub_self]

theorem vaughan_at_element (n : GI) [NeZero n] (U : ℝ) :
    ((low (windowNorm n) U (mu ℝ)*zeta ℝ-1 : IA (DivWindow n))*
      (mangoldt (windowNorm n)-low (windowNorm n) U (mangoldt (windowNorm n))))
      (botDivWindow n) (topDivWindow n) =
    ∑ j∈divs (prin n), if U<normI j then betaCoeff U (quotI (prin n) j)*lambdaI j else 0 := by
  let W := Finset.Icc (botDivWindow n) (topDivWindow n)
  have hI : (prin n)≠⊥ := prin_ne (NeZero.ne n)
  have hmap : W.image Subtype.val = divs (prin n) := by
    ext j
    rw [Finset.mem_image, mem_divs hI]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact Ideal.dvd_iff_le.mpr (Finset.mem_Icc.mp hk).1
    · intro hd
      have hle := Ideal.dvd_iff_le.mp hd
      have hj : n∈j := (Ideal.span_singleton_le_iff_mem _).mp hle
      exact ⟨⟨j,hj⟩,Finset.mem_Icc.mpr ⟨hle,le_topDivWindow n _⟩,rfl⟩
  have ht : windowNorm n (topDivWindow n)=1 := windowNorm_top n
  rw [IncidenceAlgebra.mul_apply,←hmap,Finset.sum_image Subtype.val_injective.injOn]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
  rw [actual_beta n U hk1, IncidenceAlgebra.sub_apply, standard_mangoldt_apply n hk2]
  change betaCoeff U (quotI (prin n) k.1)*(lambdaI (quotI k.1 ⊤)-_) = _
  rw [quotI_top]
  by_cases h : normI k.1 ≤ U
  · have hcut : windowNorm n k ≤ U*windowNorm n (topDivWindow n) := by rw [ht,mul_one]; exact h
    simp only [low,IncidenceAlgebra.coe_mk,ite_eq_left hcut,standard_mangoldt_apply n hk2,
      show quotI k.1 (topDivWindow n).1=k.1 from quotI_top k.1,sub_self,mul_zero,
      ite_eq_right (not_lt.mpr h)]
  · have hcut : ¬windowNorm n k ≤ U*windowNorm n (topDivWindow n) := by
      rw [ht,mul_one]; exact h
    simp only [low,IncidenceAlgebra.coe_mk,ite_eq_right hcut,sub_zero,ite_eq_left (lt_of_not_ge h)]

theorem beta_support {n : GI} (hn : n≠0) {j : Ideal GI} (hj : j∣prin n)
    {x U : ℝ} (hU : 0<U) (hx : normI (prin n)≤x) (hb : betaCoeff U (quotI (prin n) j)≠0) :
    normI j < x/U := by
  have hi := prin_ne hn
  have hj0 : j≠0 := by rintro rfl; exact hi (zero_dvd_iff.mp hj)
  have he := quotI_spec (Ideal.dvd_iff_le.mp hj)
  have hq : quotI (prin n) j≠0 := by intro h; exact hi (by rw [he,h,mul_zero]; rfl)
  have hnq : U<normI (quotI (prin n) j) := by
    by_contra! h; exact hb (beta_zero_small hq h)
  have hm : normI (prin n)=normI j*normI (quotI (prin n) j) :=
    (congrArg normI he).trans (normI_mul _ _)
  apply (lt_div_iff₀ hU).mpr
  exact (mul_lt_mul_of_pos_left hnq (zero_lt_one.trans_le (HinzDivisorEnergy.normI_ge_one hj0))).trans_le
    (hm ▸ hx)
end Zsqrt3Chen.HinzTypeIIPoint

end

section
namespace Zsqrt3Chen.HinzTypeIIBudget
open HinzVaughan HinzDivisorMoment HinzTypeIICoefficient HinzTypeIIBlock HinzTypeIIReindex
open GoldenTypeI HinzBilinearIdeal
open scoped Classical BigOperators

theorem size_bSupport {r s M W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hM : 0<M) (hW : 0<W) (hH : 0<H) (o : Bool) :
    let B:=bSupport htr hnm hM hW hH o
    B.X*B.Y=100*(W*H)/M := by
  dsimp only [bSupport]
  rw [div_mul_div_comm, Real.mul_self_sqrt hM.le]; ring

theorem raw_block_bound {ι : Type*} [Fintype ι] (F : Family ι) {r s W H M U : ℝ}
    (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r) (hM : 1≤M) (hW : 0<W) (hH : 0<H)
    (hU : 1≤U) (hmX : M≤W*H)
    (I : Finset (Ideal GI)) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (o : Bool) (hsign : ∀ j∈I, axis o s (rep htr hnm hr j)=|σ s (rep htr hnm hr j)|)
    (N : ℕ) [NeZero N] (hN : 2*(2500*(W*H))*Real.log (2500*(W*H))+4 ≤ (N:ℝ))
    (P : ℝ) (hP : 0<P) (hband : ∀ i,P≤absNorm F i)
    (ξ η : Index F→ℝ) (hξ : ∀ p,ξ p≤W) (hη : ∀ p,η p≤H) :
    let A:=aSupport htr hnm hr (zero_lt_one.trans_le hM) I hI o hsign
    let B:=bSupport htr hnm (zero_lt_one.trans_le hM) hW hH o
    (∑ p : Index F, (phi F p.1)⁻¹ *
      ‖rawBlock htr hnm hW hH I U (ξ p) (η p) (char F p)‖) ≤
     (2+Real.log N)^2 * (Real.sqrt (sieveK F A*((3*M+1)*(Real.log M)^2)) *
      Real.sqrt (sieveK F B*(2*(100*(W*H)/M)*(8*(3+1/Real.log 2)*(1+Real.log (100*(W*H)/M)))^3))) / P := by
  let hm := zero_lt_one.trans_le hM
  let A:=aSupport htr hnm hr hm I hI o hsign
  let B:=bSupport htr hnm hm hW hH o
  have hA : A.X*A.Y=25*M := by
    dsimp [A,aSupport]; rw [mul_mul_mul_comm,Real.mul_self_sqrt hm.le]; ring
  have hB : B.X*B.Y=100*(W*H)/M := size_bSupport htr hnm hm hW hH o
  have hkB : 1≤B.X*B.Y := by rw [hB]; apply (le_div_iff₀ hm).mpr; nlinarith
  have hrep : Set.InjOn prin A.S := by
    intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    have h1 := (rep_spec htr hnm hr (hI i hi).1).1
    have h2 := (rep_spec htr hnm hr (hI j hj).1).1
    exact congrArg _ (h1.symm.trans (he.trans h2))
  have ham (a : GI) (ha : a∈A.S) : normI (prin a) ≤ M := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    rw [(rep_spec htr hnm hr (hI j hj).1).1]; exact (hI j hj).2.2
  have hV : (A.X*B.X)*(A.Y*B.Y)=2500*(W*H) := by
    rw [show (A.X*B.X)*(A.Y*B.Y)=(A.X*A.Y)*(B.X*B.Y) by ring,hA,hB]
    field_simp; ring
  have hh := weighed_typeII_block F htr hnm hr hM hU A B hrep ham hkB N (by simpa only [hV] using hN) P hP hband
  rw [hB] at hh
  apply (Finset.sum_le_sum ?_).trans hh
  intro p _
  have he := factor_raw F htr hnm hr hm hW hH I hI o hsign U (ξ p) (η p) (hξ p) (hη p) p
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  change ‖hypSum F A B aCoeff (bCoeff U) p (ξ p,η p)‖ ≤ _
  have hbd : BddAbove (Set.range (fun z : ℝ×ℝ=>‖hypSum F A B aCoeff (bCoeff U) p z‖)) :=
    (HinzBilinearAux.finite_boxSum_norm _ _ _ _ _).bddAbove
  exact le_ciSup (f:=fun z : ℝ×ℝ=>‖hypSum F A B aCoeff (bCoeff U) p z‖) hbd (ξ p,η p)

theorem bilinear_geometry_budget {P M Y x T : ℝ} (hP : 0<P) (hM : 0<M) (hY : 0<Y)
    (hT : 0<T) (hx : M*Y=x) (hPl : T≤P) (hPh : P≤Real.sqrt x/T)
    (hMl : M*T^2≤2*x) (hYl : Y*T^2≤2*x) :
    Real.sqrt (M*(P^2+M))*Real.sqrt (Y*(P^2+Y))/P ≤ 6*x/T := by
  have hx0 : 0<x := hx ▸ mul_pos hM hY
  let S:=Real.sqrt x
  let m:=Real.sqrt M
  let y:=Real.sqrt Y
  have hs0 : 0<S := Real.sqrt_pos.mpr hx0
  have hm0 : 0<m := Real.sqrt_pos.mpr hM
  have hy0 : 0<y := Real.sqrt_pos.mpr hY
  have hs : S*S=x := Real.mul_self_sqrt hx0.le
  have hm : m*m=M := Real.mul_self_sqrt hM.le
  have hy : y*y=Y := Real.mul_self_sqrt hY.le
  have hmy : m*y=S := by dsimp [m,y,S]; rw [←Real.sqrt_mul hM.le,hx]
  have hmu : m*T≤2*S := by
    apply (sq_le_sq₀ (mul_nonneg hm0.le hT.le) (by positivity : 0≤2*S)).mp
    rw [mul_pow,show m^2=M by rw [sq,hm]]
    nlinarith
  have hyu : y*T≤2*S := by
    apply (sq_le_sq₀ (mul_nonneg hy0.le hT.le) (by positivity : 0≤2*S)).mp
    rw [mul_pow,show y^2=Y by rw [sq,hy]]
    nlinarith
  have hqM : Real.sqrt (P^2+M)≤P+m := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hP.le hm0.le)).mp
    rw [Real.sq_sqrt (by positivity)]; nlinarith [mul_nonneg hP.le hm0.le]
  have hqY : Real.sqrt (P^2+Y)≤P+y := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hP.le hy0.le)).mp
    rw [Real.sq_sqrt (by positivity)]; nlinarith [mul_nonneg hP.le hy0.le]
  have hPs : P*T≤S := (le_div_iff₀ hT).mp hPh
  have hgen : (P+m)*(P+y)/P ≤ 6*S/T := by
    have he : (P+m)*(P+y)/P=P+m+y+S/P := by rw [←hmy]; field_simp; ring
    rw [he]; apply (le_div_iff₀ hT).mpr
    have H : S/P*T ≤ S := by
      rw [div_mul_eq_mul_div]; exact (div_le_iff₀ hP).mpr (mul_le_mul_of_nonneg_left hPl hs0.le)
    linarith
  rw [Real.sqrt_mul hM.le,Real.sqrt_mul hY.le]
  change (m*Real.sqrt (P^2+M))*(y*Real.sqrt (P^2+Y))/P ≤ _
  calc
    _ ≤ (m*(P+m))*(y*(P+y))/P := by gcongr
    _ = S*((P+m)*(P+y)/P) := by rw [←hmy]; ring
    _ ≤ S*(6*S/T) := mul_le_mul_of_nonneg_left hgen hs0.le
    _ = _ := by rw [←hs]; ring

end Zsqrt3Chen.HinzTypeIIBudget

end

section
namespace Zsqrt3Chen.HinzTypeIILogSaving
open HinzVaughan HinzDivisorMoment HinzTypeIICoefficient HinzTypeIIBlock HinzTypeIIReindex HinzTypeIIBudget
open GoldenTypeI HinzBilinearIdeal
open scoped Classical BigOperators

theorem fourier_length {x : ℝ} (hx : 1≤x) :
    ∃ N : ℕ, N≠0 ∧ 2*(2500*x)*Real.log (2500*x)+4 ≤ (N:ℝ) ∧
      2+Real.log N ≤ (4+Real.log 15000000)*(1+Real.log x) := by
  have hxpos := zero_lt_one.trans_le hx
  let t := 2*(2500*x)*Real.log (2500*x)+4
  have hlog := Real.log_nonneg (show 1≤2500*x by linarith)
  have h0 : 0≤t := by dsimp [t]; positivity
  let N:=⌈t⌉₊ + 1
  have hN : (N:ℝ)≤15000000*x^2 := by
    have h := Nat.ceil_lt_add_one h0
    have he := Real.log_le_sub_one_of_pos (show 0<2500*x by positivity)
    have hp := mul_le_mul_of_nonneg_left he (show 0≤2*(2500*x) by positivity)
    dsimp [N,t] at *
    push_cast
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hx]
  have hNp : (0:ℝ)<N := by dsimp [N]; positivity
  have hf := Real.log_le_log hNp hN
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hxpos.ne'),Real.log_pow] at hf
  refine ⟨N,by dsimp [N]; omega,?_,?_⟩
  · have he:=Nat.le_ceil t
    change t ≤ (((⌈t⌉₊+1:ℕ):ℝ)); push_cast; linarith
  · norm_num only [Nat.cast_ofNat] at hf
    nlinarith [Real.log_nonneg hx,mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤15000000)) (Real.log_nonneg hx)]

theorem sieveK_le {ι : Type*} [Fintype ι] (F : Family ι) {r s P Z : ℝ} (A : Support r s)
    (hA : A.I=⊤) (hP : 0≤P) (hQ : (F.Q:ℝ)≤2*P) (hZ : 1≤Z) (hAZ : A.X*A.Y≤25*Z) :
    sieveK F A ≤ 10000000*(P^2+Z) := by
  have hQ0 : 0≤(F.Q:ℝ) := by exact_mod_cast (zero_le_one.trans F.hQ)
  have hQ2:= (sq_le_sq₀ hQ0 (by positivity)).mpr hQ
  have ha : 0≤50*(A.X*A.Y) := by have := A.hx; have := A.hy; positivity
  have hc := (Nat.ceil_lt_add_one ha).le
  have hmax : (((max 1 ⌈50*(A.X*A.Y)⌉₊:ℕ):ℝ)) ≤ 50*(A.X*A.Y)+1 := by
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) hc
  unfold sieveK
  rw [hA]
  have hone : (Nat.card (GI ⧸ (⊤:Ideal GI)):ℝ)=1 := by simp
  rw [hone,div_one,mul_assoc 50]
  nlinarith [sq_nonneg P]

theorem sieveK_large {ι : Type*} [Fintype ι] (F : Family ι) {r s P Z : ℝ} (A : Support r s)
    (hA : A.I=⊤) (hP : 0≤P) (hQ : (F.Q:ℝ)≤2*P) (hZ : 1≤Z) (hAZ : A.X*A.Y≤100*Z) :
    sieveK F A ≤ 40000000*(P^2+Z) := by
  have hQ0 : 0≤(F.Q:ℝ) := by exact_mod_cast (zero_le_one.trans F.hQ)
  have hQ2:= (sq_le_sq₀ hQ0 (by positivity)).mpr hQ
  have ha : 0≤50*(A.X*A.Y) := by have := A.hx; have := A.hy; positivity
  have hc := (Nat.ceil_lt_add_one ha).le
  have hmax : (((max 1 ⌈50*(A.X*A.Y)⌉₊:ℕ):ℝ)) ≤ 50*(A.X*A.Y)+1 := by
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) hc
  unfold sieveK
  rw [hA]
  have hone : (Nat.card (GI ⧸ (⊤:Ideal GI)):ℝ)=1 := by simp
  rw [hone,div_one,mul_assoc 50]
  nlinarith [sq_nonneg P]

noncomputable def C : ℝ := 40000000 + 2*(4+Real.log 15000000) + (200*(8*(3+1/Real.log 2)*(1+Real.log 100))^3)
theorem const_bounds : 1≤C ∧ 40000000≤C^2 ∧ 4+Real.log 15000000≤C/2 ∧
    200*(8*(3+1/Real.log 2)*(1+Real.log 100))^3≤C^2 := by
  have h0 : 0≤Real.log 15000000 := Real.log_nonneg (by norm_num)
  have h12 : 0≤Real.log 100 := Real.log_nonneg (by norm_num)
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hd : 0≤200*(8*(3+1/Real.log 2)*(1+Real.log 100))^3 := by positivity
  have hc : 1≤C := by dsimp [C]; linarith
  have hsq : C≤C^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (by linarith : 0≤C)]
  refine ⟨hc,?_,?_,?_⟩
  · apply le_trans _ hsq; dsimp [C]; linarith
  · dsimp [C]; linarith
  · apply le_trans _ hsq; dsimp [C]; linarith

theorem beta_mass_le {x Y : ℝ} (hY : 1≤Y) (hy : Y≤x) :
    2*(100*Y)*(8*(3+1/Real.log 2)*(1+Real.log (100*Y)))^3
      ≤ C^2*Y*(1+Real.log x)^4 := by
  let L:=1+Real.log x
  let d:=8*(3+1/Real.log 2)*(1+Real.log 100)
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h12 := Real.log_nonneg (by norm_num : (1:ℝ)≤100)
  have hl : 1≤L := by dsimp [L]; linarith [Real.log_nonneg (hY.trans hy)]
  have hy0 := zero_lt_one.trans_le hY
  have hyx := Real.log_le_log hy0 hy
  have hlog : 1+Real.log (100*Y) ≤ (1+Real.log 100)*L := by
    rw [Real.log_mul (by norm_num) hy0.ne']
    dsimp [L]
    nlinarith [mul_nonneg h12 (Real.log_nonneg (hY.trans hy))]
  have ht : 0 ≤ 8*(3+1/Real.log 2)*(1+Real.log (100*Y)) := by
    have := Real.log_nonneg (show 1≤100*Y by linarith); positivity
  have he : 8*(3+1/Real.log 2)*(1+Real.log (100*Y)) ≤ d*L := by
    dsimp [d]; rw [mul_assoc (8*(3+1/Real.log 2))]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht he 3) (show 0≤2*(100*Y) by positivity)
  calc
    _ ≤ 2*(100*Y)*(d*L)^3 := hp
    _ = (200*d^3)*Y*L^3 := by ring
    _ ≤ C^2*Y*L^4 := by
      gcongr
      · exact const_bounds.2.2.2
      · decide

set_option maxHeartbeats 700000 in
theorem normalize {P M Y x T L KA KB E1 E2 G : ℝ} (hP : 0<P) (hM : 0<M) (hY : 0<Y)
    (hT : 0<T) (hL : 1≤L) (hx : M*Y=x) (hPl : T≤P) (hPh : P≤Real.sqrt x/T)
    (hMl : M*T^2≤2*x) (hYl : Y*T^2≤2*x)
    (hKa : 0≤KA) (hKb : 0≤KB) (hEa : 0≤E1) (hEb : 0≤E2) (hg : 0≤G)
    (h1 : KA≤C^2*(P^2+M)) (h2 : KB≤C^2*(P^2+Y))
    (ha : E1≤C^2*M*L^2) (hb : E2≤C^2*Y*L^4) (hc : G≤C/2*L) :
    G^2*(Real.sqrt (KA*E1)*Real.sqrt (KB*E2))/P ≤ 3*C^6*L^5*x/T := by
  have hc0 : 0≤C := zero_le_one.trans const_bounds.1
  have hl0 : 0≤L := zero_le_one.trans hL
  have ha' : Real.sqrt (KA*E1) ≤ C^2*L*Real.sqrt (M*(P^2+M)) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (mul_nonneg hKa hEa),mul_pow,Real.sq_sqrt (by positivity)]
    apply (mul_le_mul h1 ha hEa (by positivity)).trans_eq; ring
  have hb' : Real.sqrt (KB*E2) ≤ C^2*L^2*Real.sqrt (Y*(P^2+Y)) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (mul_nonneg hKb hEb),mul_pow,Real.sq_sqrt (by positivity)]
    apply (mul_le_mul h2 hb hEb (by positivity)).trans_eq; ring
  have hh := bilinear_geometry_budget hP hM hY hT hx hPl hPh hMl hYl
  have hg2 : G^2 ≤ (C*L)^2/2 := by
    have hsq := (sq_le_sq₀ hg (hg.trans hc)).mpr hc
    linarith only [hsq,sq_nonneg (C*L)]
  calc
    _ ≤ ((C*L)^2/2)*((C^2*L*Real.sqrt (M*(P^2+M)))*(C^2*L^2*Real.sqrt (Y*(P^2+Y))))/P  := by
      apply div_le_div_of_nonneg_right _ hP.le
      exact mul_le_mul hg2 (mul_le_mul ha' hb' (Real.sqrt_nonneg _) (by positivity))
        (by positivity) (by positivity)
    _ = C^6/2*L^5*(Real.sqrt (M*(P^2+M))*Real.sqrt (Y*(P^2+Y))/P) := by ring
    _ ≤ C^6/2*L^5*(6*x/T) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem single_sign_raw_log_saving {ι : Type*} [Fintype ι] (F : Family ι) {r s W H M U T P : ℝ}
    (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r) (hM : 1≤M) (hW : 0<W) (hH : 0<H)
    (hU : 1≤U) (hmX : M≤W*H) (hT : 0<T)
    (hPl : T≤P) (hPh : P≤Real.sqrt (W*H)/T) (hQ : (F.Q:ℝ)≤2*P)
    (hMl : M*T^2≤2*(W*H)) (hYl : (W*H)/M*T^2≤2*(W*H))
    (hband : ∀ i,P≤absNorm F i)
    (I : Finset (Ideal GI)) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (o : Bool) (hsign : ∀ j∈I, axis o s (rep htr hnm hr j)=|σ s (rep htr hnm hr j)|)
    (ξ η : Index F→ℝ) (hξ : ∀ p,ξ p≤W) (hη : ∀ p,η p≤H) :
    (∑ p : Index F, (phi F p.1)⁻¹ *
      ‖rawBlock htr hnm hW hH I U (ξ p) (η p) (char F p)‖) ≤
    3*C^6*(1+Real.log (W*H))^5*(W*H)/T := by
  let x:=W*H
  let L:=1+Real.log x
  let Y:=x/M
  have hm:=zero_lt_one.trans_le hM
  let A:=aSupport htr hnm hr hm I hI o hsign
  let B:=bSupport htr hnm hm hW hH o
  have hP:=hT.trans_le hPl
  have hx1 : 1≤x := hM.trans hmX
  have hx0:=zero_lt_one.trans_le hx1
  have hy1 : 1≤Y := (one_le_div hm).mpr hmX
  have hyx : Y≤x := div_le_self hx0.le hM
  have hxy : M*Y=x := by dsimp [Y]; field_simp
  have hl : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx1]
  have haArea : A.X*A.Y=25*M := by dsimp [A,aSupport]; rw [mul_mul_mul_comm,Real.mul_self_sqrt hm.le]; ring
  have hbArea : B.X*B.Y=100*Y := by rw [size_bSupport]; dsimp [Y,x]; ring
  obtain ⟨N,hNn,hNb,hNl⟩ := fourier_length hx1
  letI : NeZero N := ⟨hNn⟩
  have hraw := raw_block_bound F htr hnm hr hM hW hH hU hmX I hI o hsign N hNb P hP hband ξ η hξ hη
  change _ ≤ (2+Real.log N)^2*(Real.sqrt (sieveK F A*((3*M+1)*(Real.log M)^2))*
    Real.sqrt (sieveK F B*(2*(100*x/M)*(8*(3+1/Real.log 2)*(1+Real.log (100*x/M)))^3)))/P at hraw
  rw [show 100*x/M=100*Y by dsimp [Y]; ring] at hraw
  apply hraw.trans
  have hk (S : Support r s) : 0≤sieveK F S := by unfold sieveK; positivity
  have hc := const_bounds
  have hct : 0≤C := zero_le_one.trans hc.1
  have hq1 := sieveK_large F A rfl hP.le hQ hM (by rw [haArea]; linarith)
  have hq2 := sieveK_large F B rfl hP.le hQ hy1 hbArea.le
  have heB : 0≤2*(100*Y)*(8*(3+1/Real.log 2)*(1+Real.log (100*Y)))^3 := by
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have h12 := Real.log_nonneg (show 1≤100*Y by linarith)
    positivity
  have hn1 : (1:ℝ)≤N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNn
  apply normalize hP hm (zero_lt_one.trans_le hy1) hT hl hxy hPl hPh hMl hYl
    (hk A) (hk B) (by positivity) heB (by linarith [Real.log_nonneg hn1])
  · exact hq1.trans (mul_le_mul_of_nonneg_right hc.2.1 (by positivity))
  · exact hq2.trans (mul_le_mul_of_nonneg_right hc.2.1 (by positivity))
  · have hlog := Real.log_le_log hm (show M≤x from hmX)
    have hcoef : 3*M+1≤C^2*M := by
      nlinarith [mul_le_mul_of_nonneg_right hc.2.1 hm.le]
    apply mul_le_mul hcoef _ (sq_nonneg _) (by positivity)
    exact (sq_le_sq₀ (Real.log_nonneg hM) (zero_le_one.trans hl)).mpr (by dsimp [L]; linarith)
  · exact beta_mass_le hy1 hyx
  · exact hNl.trans (mul_le_mul_of_nonneg_right hc.2.2.1 (zero_le_one.trans hl))

theorem raw_log_saving {ι : Type*} [Fintype ι] (F : Family ι) {r s W H M U T P : ℝ}
    (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r) (hM : 1≤M) (hW : 0<W) (hH : 0<H)
    (hU : 1≤U) (hmX : M≤W*H) (hT : 0<T)
    (hPl : T≤P) (hPh : P≤Real.sqrt (W*H)/T) (hQ : (F.Q:ℝ)≤2*P)
    (hMl : M*T^2≤2*(W*H)) (hYl : (W*H)/M*T^2≤2*(W*H))
    (hband : ∀ i,P≤absNorm F i)
    (I : Finset (Ideal GI)) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (ξ η : Index F→ℝ) (hξ : ∀ p,ξ p≤W) (hη : ∀ p,η p≤H) :
    (∑ p : Index F, (phi F p.1)⁻¹ *
      ‖rawBlock htr hnm hW hH I U (ξ p) (η p) (char F p)‖) ≤
    6*C^6*(1+Real.log (W*H))^5*(W*H)/T := by
  have h := weighted_sign_split F htr hnm hr I
    (fun J p => rawBlock htr hnm hW hH J U (ξ p) (η p) (char F p))
    (3*C^6*(1+Real.log (W*H))^5*(W*H)/T) (by
      intro P p
      unfold rawBlock
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun n _ => (Finset.sum_filter_add_sum_filter_not I P _).symm))
    (by
      intro J hJ o hsign
      exact single_sign_raw_log_saving F htr hnm hr hM hW hH hU hmX hT hPl hPh hQ hMl hYl
        hband J (fun j hj => hI j (hJ hj)) o hsign ξ η hξ hη)
  exact h.trans_eq (by ring)
end Zsqrt3Chen.HinzTypeIILogSaving

end

section
namespace Zsqrt3Chen.HinzTypeIIShells
open HinzVaughan HinzDivisorMoment HinzTypeIIReindex HinzTypeIIPoint HinzTypeIILogSaving HinzTypeIICoefficient
open HinzTypeIIBlock GoldenTypeI HinzBilinearIdeal
open scoped Classical BigOperators

noncomputable def pool (x U : ℝ) : Finset (Ideal GI) :=
  (bounded x).filter (fun j=>U<normI j ∧ normI j<x/U)
noncomputable def bin (j : Ideal GI) := (Nat.card (GI ⧸ j)).log2
noncomputable def shell (x U : ℝ) (k : ℕ) := (pool x U).filter (fun j=>bin j=k)
noncomputable def mass (n : GI) (U : ℝ) := ∑ j∈divs (prin n),
  if U<normI j then betaCoeff U (quotI (prin n) j)*lambdaI j else 0

theorem exact_pool (n : GI) (hn : n≠0) {x U : ℝ} (hU : 0<U) (hx : normI (prin n)≤x) :
    mass n U = ∑ j∈pool x U, if n∈j then lambdaI j*betaCoeff U (quotI (prin n) j) else 0 := by
  let D := (divs (prin n)).filter (fun j=>U<normI j)
  let E := (pool x U).filter (fun j=>n∈j)
  let f (j : Ideal GI) := lambdaI j*betaCoeff U (quotI (prin n) j)
  have h0 := prin_ne hn
  have hx0 := (zero_le_one.trans (HinzDivisorEnergy.normI_ge_one h0)).trans hx
  have hle : E⊆D := by
    intro j hj
    obtain ⟨hJP,hjn⟩ := Finset.mem_filter.mp hj
    obtain ⟨_,hju,_⟩ := Finset.mem_filter.mp hJP
    exact Finset.mem_filter.mpr ⟨(mem_divs h0).mpr
      (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hjn)),hju⟩
  have hz (j : Ideal GI) (hj : j∈D) (hnot : j∉E) : f j=0 := by
    obtain ⟨hd,hu⟩ := Finset.mem_filter.mp hj
    have hdiv := (mem_divs h0).mp hd
    have hni := (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdiv)
    have hj0 : j≠0 := by rintro rfl; exact h0 (zero_dvd_iff.mp hdiv)
    have hbound : j∈bounded x := (mem_bounded hx0).mpr ⟨hj0,(normI_le_of_dvd h0 hdiv).trans hx⟩
    by_cases hbet : betaCoeff U (quotI (prin n) j)=0
    · simp [f,hbet]
    · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hbound,hu,
        beta_support hn hdiv hU hx hbet⟩,hni⟩)).elim
  unfold mass
  rw [←Finset.sum_filter,←Finset.sum_filter]
  calc
    _ = ∑ j∈D,f j := Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
    _ = ∑ j∈E,f j := (Finset.sum_subset hle hz).symm

theorem bin_spec {j : Ideal GI} (hj : j≠⊥) :
    (2:ℝ)^bin j ≤ normI j ∧ normI j < (2:ℝ)^(bin j+1) := by
  have hN : Nat.card (GI ⧸ j) ≠ 0 := by
    rw [←Ideal.absNorm_eq_natCard]; exact Ideal.absNorm_eq_zero_iff.not.mpr hj
  obtain ⟨h1,h2⟩ := (Nat.log2_eq_iff hN).mp (rfl : (Nat.card (GI ⧸ j)).log2=bin j)
  constructor <;> dsimp only [normI] <;> assumption_mod_cast

theorem shell_cover {x U : ℝ} {K : ℕ} (hX : 0≤x) (hK : x<(2:ℝ)^K)
    (j : Ideal GI) (hj : j∈pool x U) : bin j∈Finset.range K := by
  obtain ⟨hbi,_,_⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj0,hjX⟩ := (mem_bounded hX).mp hbi
  apply Finset.mem_range.mpr
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp ((bin_spec hj0).1.trans_lt (hjX.trans_lt hK))

theorem split_raw {r s W H U ξ η : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hW : 0<W) (hH : 0<H)
    (χ : GI→ℂ) {K : ℕ} (hK : W*H<(2:ℝ)^K) :
    rawBlock htr hnm hW hH (pool (W*H) U) U ξ η χ =
      ∑ k∈Finset.range K,rawBlock htr hnm hW hH (shell (W*H) U k) U ξ η χ := by
  unfold rawBlock
  rw [Finset.sum_comm (s:=Finset.range K)]
  apply Finset.sum_congr rfl
  intro n _
  exact (Finset.sum_fiberwise_of_maps_to (shell_cover (mul_pos hW hH).le hK) _).symm

theorem mass_raw {r s W H U ξ η : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hW : 0<W) (hH : 0<H)
    (hU : 0<U) (χ : GI→ℂ) :
    (∑ n∈cutoffPoints htr hnm 0 0 hW hH ξ η, (mass n U:ℂ)*χ n) =
      rawBlock htr hnm hW hH (pool (W*H) U) U ξ η χ := by
  unfold rawBlock
  apply Finset.sum_congr rfl
  intro n hn
  have hbox := (mem_cellPoints ..).mp (Finset.mem_filter.mp hn).1
  simp only [inCell,zero_add] at hbox
  obtain ⟨a,b,c,d⟩ := hbox
  have hn0 : n≠0 := by rintro rfl; simp [σ] at a
  have hnx : normI (prin n)≤W*H := by
    rw [norm_prin htr hnm a.le c.le]; exact mul_le_mul b d c.le hW.le
  rw [exact_pool n hn0 hU hnx,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : n∈j <;> simp [h]

theorem shell_members {x U : ℝ} (hx : 0≤x) (k : ℕ) {j : Ideal GI} (hj : j∈shell x U k) :
    j≠⊥ ∧ (2:ℝ)^(k+1)/2 ≤ normI j ∧ normI j ≤ (2:ℝ)^(k+1) ∧
      U<normI j ∧ normI j<x/U := by
  obtain ⟨hP,hk⟩ := Finset.mem_filter.mp hj
  obtain ⟨hX,hu,hxU⟩ := Finset.mem_filter.mp hP
  have hj0 := ((mem_bounded hx).mp hX).1
  obtain ⟨h1,h2⟩ := bin_spec hj0
  rw [hk] at h1 h2
  exact ⟨hj0,by rw [pow_succ]; linarith,h2.le,hu,hxU⟩

theorem summed_s4_modulus_block {ι : Type*} [Fintype ι] (F : Family ι)
    {r s W H U T P : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (hW : 0<W) (hH : 0<H) (hX : 1≤W*H) (hU : 2≤U) (hT : 0<T) (hTU : T^2≤U)
    (hPl : T≤P) (hPh : P≤Real.sqrt (W*H)/T) (hQ : (F.Q:ℝ)≤2*P) (hband : ∀ i,P≤absNorm F i)
    (ξ η : Index F→ℝ) (hξ : ∀ p,ξ p≤W) (hη : ∀ p,η p≤H) :
    (∑ p : Index F, (phi F p.1)⁻¹ *
      ‖∑ n∈cutoffPoints htr hnm 0 0 hW hH (ξ p) (η p),
          (mass n U:ℂ)*char F p n‖) ≤
    (3+1/Real.log 2)*6*C^6*(1+Real.log (W*H))^6*(W*H)/T := by
  let x:=W*H
  let L:=1+Real.log x
  have h0 : 0<x := mul_pos hW hH
  have hl : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hX]
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hX
  let I (k:ℕ) := shell x U k
  let V (k:ℕ) (p:Index F) := rawBlock htr hnm hW hH (I k) U (ξ p) (η p) (char F p)
  let cost:=6*C^6*L^5*x/T
  have hcost : 0≤cost := by dsimp [cost]; have := zero_le_one.trans const_bounds.1; positivity
  have raw_bound (k : ℕ) : (∑ p : Index F, (phi F p.1)⁻¹ * ‖V k p‖) ≤ cost := by
    by_cases hne : (I k).Nonempty
    · obtain ⟨j,hj⟩ := hne
      let M:=(2:ℝ)^(k+1)
      have hm := shell_members h0.le k hj
      have hm1 : 1≤M := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
      have hmU : M≤2*(x/U) := by linarith [hm.2.1,hm.2.2.2.2]
      have hu0 : 0<U := by linarith
      have hxU := (le_div_iff₀ hu0).mp (show M/2≤x/U by linarith)
      have hmX : M≤x := by nlinarith [mul_le_mul_of_nonneg_left hU (zero_le_one.trans hm1)]
      have hMl : M*T^2 ≤ 2*x := by nlinarith [mul_le_mul_of_nonneg_left hTU (zero_le_one.trans hm1)]
      have hTm : T^2 ≤ M := hTU.trans (hm.2.2.2.1.le.trans hm.2.2.1)
      have hy : x/M*T^2 ≤ 2*x := by
        rw [div_mul_eq_mul_div]; apply (div_le_iff₀ (zero_lt_one.trans_le hm1)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hTm h0.le]
      exact raw_log_saving F htr hnm hr hm1 hW hH (by linarith) hmX hT hPl hPh hQ hMl hy hband (I k)
        (fun a ha=>let e:=shell_members h0.le k ha; ⟨e.1,e.2.1,e.2.2.1⟩) ξ η hξ hη
    · have hzero (p:Index F): V k p=0 := by simp [V,rawBlock,Finset.not_nonempty_iff_eq_empty.mp hne]
      simpa only [hzero,norm_zero,mul_zero,Finset.sum_const_zero] using hcost
  have he (p:Index F) := (mass_raw htr hnm hW hH (by linarith : 0<U) (char F p)
    (ξ:=ξ p) (η:=η p)).trans (split_raw htr hnm hW hH (char F p) hK)
  calc
    _ ≤ ∑ p : Index F, ∑ k∈Finset.range K,(phi F p.1)⁻¹*‖V k p‖ := by
      apply Finset.sum_le_sum
      intro p _; rw [he p,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ∑ k∈Finset.range K,∑ p : Index F,(phi F p.1)⁻¹*‖V k p‖ := Finset.sum_comm
    _ ≤ ∑ _k∈Finset.range K,cost := Finset.sum_le_sum (fun k _=>raw_bound k)
    _ = (K:ℝ)*cost := by simp
    _ ≤ ((3+1/Real.log 2)*L)*cost := mul_le_mul_of_nonneg_right (by linarith) hcost
    _ = _ := by dsimp [cost,L,x]; ring
end Zsqrt3Chen.HinzTypeIIShells

end
