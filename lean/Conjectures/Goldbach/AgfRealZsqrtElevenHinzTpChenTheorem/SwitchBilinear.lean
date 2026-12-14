import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part040
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part024

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/SwitchBilinear.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzBilinearIdeal HinzTypeIIBlock HinzTypeIIReindex HinzTypeIIBudget HinzTypeIILogSaving
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem strictBox_closed_cutoff {r s W H : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hW : 0<W) (hH : 0<H) :
    ∃ u v : ℝ, u≤W ∧ v≤H ∧ strictBox ht hn hW hH=cutoffPoints ht hn 0 0 hW hH u v := by
  let S := strictBox ht hn hW hH
  by_cases hS : S.Nonempty
  · let u := S.sup' hS (σ r)
    let v := S.sup' hS (σ s)
    obtain ⟨b,hb,hr⟩ := Finset.exists_mem_eq_sup' hS (σ r)
    obtain ⟨c,hc,hs⟩ := Finset.exists_mem_eq_sup' hS (σ s)
    have hu : u<W := by simpa only [u,hr] using (mem_strictBox ht hn hW hH |>.mp hb).2.1
    have hv : v<H := by simpa only [v,hs] using (mem_strictBox ht hn hW hH |>.mp hc).2.2.2
    refine ⟨u,v,hu.le,hv.le,?_⟩
    ext b
    rw [cutoffPoints,Finset.mem_filter,mem_cellPoints,inCell,zero_add,zero_add]
    constructor
    · intro hb
      obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hW hH).mp hb
      exact ⟨⟨h1,h2.le,h3,h4.le⟩, Finset.le_sup' _ hb,Finset.le_sup' _ hb⟩
    · rintro ⟨⟨h1,_,h2,_⟩,h3,h4⟩
      exact (mem_strictBox ht hn hW hH).mpr ⟨h1,h3.trans_lt hu,h2,h4.trans_lt hv⟩
  · refine ⟨0,0,hW.le,hH.le,?_⟩
    change S=_
    rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    symm
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun b hb=>?_ )
    have h := (Finset.mem_filter.mp hb)
    have h' := (mem_cellPoints ht hn hW hH b).mp h.1
    exact (not_lt_of_ge h.2.1) (by simpa [inCell] using h'.1)

set_option maxHeartbeats 1200000 in
noncomputable def switchPairBlock {r s W H : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hw : 0<W) (hh : 0<H) (I : Finset Id) (χ : GI→ℂ) : ℂ :=
  ∑ n∈strictBox ht hn hw hh,∑ j∈I,
    if j∣prin n then (lambdaI (quotI (prin n) j)/Real.log (W*H/normI j):ℝ)*(χ n:ℂ)
    else 0

set_option maxHeartbeats 1200000 in
noncomputable def switchPairCoeff (x : ℝ) (a : GI) : ℂ :=
  ((Real.log (x/normI (prin a)))⁻¹:ℝ)

set_option maxHeartbeats 1200000 in
theorem switchPairBlock_factor {ι : Type*} [Fintype ι] (F : Family ι)
    {r s W H M : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (hM : 0<M)
    (hW : 0<W) (hH : 0<H) (I : Finset Id) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (o : Bool) (hsign : ∀ j∈I, axis o s (rep ht hn hr j)=|σ s (rep ht hn hr j)|) :
    ∃ u v : ℝ, ∀ p : Index F,
      switchPairBlock ht hn hW hH I (char F p) =
      hypSum F (aSupport ht hn hr hM I hI o hsign) (bSupport ht hn hM hW hH o)
        (switchPairCoeff (W*H)) aCoeff p (u,v) := by
  obtain ⟨u,v,hu,hv,hBox⟩ := strictBox_closed_cutoff ht hn hW hH
  refine ⟨u,v,?_⟩
  intro p
  let rep := HinzTypeIIBlock.rep ht hn hr
  have hinj : Set.InjOn rep I := by
    intro a ha b hb he
    exact (rep_spec ht hn hr (hI a ha).1).1.symm.trans
      ((congrArg prin he).trans (rep_spec ht hn hr (hI b hb).1).1)
  unfold switchPairBlock hypSum HinzBilinearAux.boxSum
  rw [hBox,Finset.sum_comm]
  change (∑ j∈I, _) = ∑ a∈I.image rep, _
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun j hj=>?_ )
  obtain ⟨hj0,hj1,hj2⟩ := hI j hj
  have hpr : prin (rep j)=j := (rep_spec ht hn hr hj0).1
  have hA0 : rep j≠0 := by rintro h; rw [h] at hpr; exact hj0 (hpr.symm.trans (Ideal.span_singleton_eq_bot.mpr rfl))
  have hdiv (b : GI) : j∣prin b ↔ b∈j := by rw [Ideal.dvd_iff_le,prin,Ideal.span_singleton_le_iff_mem]
  simp_rw [hdiv]
  rw [←Finset.sum_filter]
  rw [raw_fiber ht hn hr hM hW hH hj0 hj1 hj2 hu hv o (hsign j hj)]
  refine Finset.sum_congr rfl (fun b _=>?_ )
  by_cases hB : σ r (rep j*b)≤u ∧ |σ s (rep j*b)|≤v
  · have he : quotI (prin (rep j*b)) j=prin b :=
      (congrArg (quotI (prin (rep j*b))) hpr).symm.trans (quotient_prin hA0)
    have hC : HinzBilinearAux.emb r (rep j*b)≤u ∧ |HinzBilinearAux.emb s (rep j*b)|≤v := hB
    change (if σ r (rep j*b)≤u ∧ |σ s (rep j*b)|≤v then
      (lambdaI (quotI (prin (rep j*b)) j)/Real.log (W*H/normI j):ℝ)*char F p (rep j*b) else 0)=_
    rw [ite_eq_left hB,he,ite_eq_left hC,switchPairCoeff,aCoeff,hpr]
    push_cast
    ring
  · have hC : ¬(HinzBilinearAux.emb r (rep j*b)≤u ∧ |HinzBilinearAux.emb s (rep j*b)|≤v) := hB
    change (if σ r (rep j*b)≤u ∧ |σ s (rep j*b)|≤v then
      (lambdaI (quotI (prin (rep j*b)) j)/Real.log (W*H/normI j):ℝ)*char F p (rep j*b) else 0)=_
    rw [ite_eq_right hB,ite_eq_right hC]

set_option maxHeartbeats 1200000 in
theorem switch_block_rhs_energy {r s W H M : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hW : 0<W) (hH : 0<H) (hM : 1≤M) (hL : M≤W*H) (o : Bool) :
    let Y := (W*H)/M
    let L := 1+Real.log (W*H)
    let B := bSupport ht hn (zero_lt_one.trans_le hM) hW hH o
    (∑ b∈B.S,‖aCoeff b‖^2)≤HinzTypeIILogSaving.C^2*Y*L^4 := by
  let x := W*H
  let Y := x/M
  let L := 1+Real.log x
  let hM₀ := zero_lt_one.trans_le hM
  let B := bSupport ht hn hM₀ hW hH o
  have hx := hM.trans hL
  have hY : 1≤Y := (one_le_div hM₀).mpr hL
  have hYx : Y≤x := div_le_self (zero_le_one.trans hx) hM
  have hLog : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx]
  have hArea : B.X*B.Y=100*Y := by rw [show B.X*B.Y=100*(W*H)/M from size_bSupport ht hn hM₀ hW hH o]; dsimp [Y,x]; ring
  have hCard : (B.S.card:ℝ)≤101*Y := by
    have h := oriented_rectangle_pack o (L:=0) (V:=0) ht hn (W:=B.X) (H:=B.Y) B.hx.le B.hy B.S (by
      intro b hb
      obtain ⟨hb1,hb2,hb3,hb4⟩ := B.inside b hb
      exact ⟨hb1.le,by rw [zero_add]; exact hb3,hb2.le,by rw [zero_add]; exact hb4⟩)
    rw [hArea] at h
    have hh : (B.S.card:ℝ)≤(⌊100*Y⌋₊:ℝ)+1 := by exact_mod_cast h
    linarith [Nat.floor_le (show 0≤100*Y by positivity)]
  have hN (b : GI) (hb : b∈B.S) : prin b≠⊥ ∧ normI (prin b)≤100*Y := by
    obtain ⟨hr,hs,hW,hH⟩ := B.inside b hb
    have hb0 : b≠0 := by rintro rfl; simp [HinzBilinearAux.emb] at hr
    refine ⟨prin_ne hb0,?_⟩
    rw [norm_prin_axis o ht hn hr.le hs.le,←hArea]
    exact mul_le_mul hW hH hs.le B.hx.le
  have h12 : Real.log (100*Y)≤100*L := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hY).ne']
    have hlog := Real.log_le_log (zero_lt_one.trans_le hY) hYx
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)
    dsimp [L]
    linarith [Real.log_nonneg hx]
  have hpt (b : GI) (hb : b∈B.S) : ‖aCoeff b‖≤100*L := by
    simp only [aCoeff,Complex.norm_real,Real.norm_eq_abs]
    exact ((abs_lambdaI_le_log (hN b hb).1).trans (Real.log_le_log
      (zero_lt_one.trans_le (normI_ge_one (hN b hb).1)) (hN b hb).2)).trans h12
  calc
    _ ≤ ∑ _b∈B.S,(100*L)^2 := Finset.sum_le_sum (fun b hb=>pow_le_pow_left₀ (norm_nonneg _) (hpt b hb) 2)
    _ = (B.S.card:ℝ)*(100*L)^2 := by simp
    _ ≤ (101*Y)*(100*L)^2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
    _ ≤ _ := by
      have hC := const_bounds.2.1
      have hl := pow_le_pow_right₀ hLog (show (2:ℕ)≤4 by norm_num)
      have hN : (1010000:ℝ)≤HinzTypeIILogSaving.C^2 := (by norm_num : (1010000:ℝ)≤40000000).trans hC
      have h := mul_le_mul (mul_le_mul_of_nonneg_right hN (zero_le_one.trans hY)) hl
        (sq_nonneg _) (by positivity : 0≤HinzTypeIILogSaving.C^2*Y)
      convert h using 1
      ring

set_option maxHeartbeats 1200000 in
theorem switch_block_lhs_energy {r s M x : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hM : 1≤M) (hx : M≤x)
    (I : Finset Id) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (o : Bool) (hsign : ∀ j∈I, axis o s (rep ht hn hr j)=|σ s (rep ht hn hr j)|)
    (hlog : ∀ j∈I,1≤Real.log (x/normI j)) :
    let A := aSupport ht hn hr (zero_lt_one.trans_le hM) I hI o hsign
    (∑ a∈A.S,‖switchPairCoeff x a‖^2)≤HinzTypeIILogSaving.C^2*M*(1+Real.log x)^2 := by
  let A := aSupport ht hn hr (zero_lt_one.trans_le hM) I hI o hsign
  have hCard : (A.S.card:ℝ)≤4*M := by
    have h1 : A.S.card≤I.card := Finset.card_image_le
    have h := nonzero_ideal_count_le ht hn hr (zero_lt_one.trans_le hM) I
      (fun j hj=>⟨(hI j hj).1,(hI j hj).2.2⟩)
    have hh : (A.S.card:ℝ)≤(⌊3*M⌋₊:ℝ)+1 := by exact_mod_cast h1.trans h
    linarith [Nat.floor_le (by positivity : 0≤3*M)]
  have hc (b : GI) (hb : b∈A.S) : ‖switchPairCoeff x b‖≤1 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    rw [switchPairCoeff,(rep_spec ht hn hr (hI j hj).1).1,Complex.norm_of_nonneg
      (inv_nonneg.mpr (zero_le_one.trans (hlog j hj)))]
    exact inv_le_one_of_one_le₀ (hlog j hj)
  have hL : 1≤1+Real.log x := by linarith [Real.log_nonneg (hM.trans hx)]
  calc
    _ ≤ ∑ _a∈A.S,(1:ℝ) := Finset.sum_le_sum (fun b hb=>by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hc b hb) 2)
    _ = A.S.card := by simp
    _ ≤ 4*M := hCard
    _ ≤ _ := by
      have hC : (4:ℝ)≤HinzTypeIILogSaving.C^2 := (by norm_num : (4:ℝ)≤40000000).trans const_bounds.2.1
      exact (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hM)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))

set_option maxHeartbeats 1200000 in
theorem single_sign_switch_pair_block_high_conductor {ι : Type*} [Fintype ι] (F : Family ι)
    {r s W H M P T : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hW : 0<W) (hH : 0<H) (hM : 1≤M) (hMX : M≤W*H) (hT : 0<T)
    (hPl : T≤P) (hPh : P≤Real.sqrt (W*H)/T) (hQ : (F.Q:ℝ)≤2*P)
    (hMl : M*T^2≤2*(W*H)) (hYl : (W*H)/M*T^2≤2*(W*H))
    (hBand : ∀ i,P≤HinzBilinearIdeal.absNorm F i)
    (I : Finset Id) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (o : Bool) (hsign : ∀ j∈I, axis o s (rep ht hn hr j)=|σ s (rep ht hn hr j)|)
    (hlog : ∀ j∈I,1≤Real.log (W*H/normI j)) :
    (∑ p : Index F, (HinzBilinearIdeal.phi F p.1)⁻¹*‖switchPairBlock ht hn hW hH I (char F p)‖)≤
      3*HinzTypeIILogSaving.C^6*(1+Real.log (W*H))^5*(W*H)/T := by
  let x:=W*H
  let L:=1+Real.log x
  let Y:=x/M
  let hm:=zero_lt_one.trans_le hM
  let A:=aSupport ht hn hr hm I hI o hsign
  let B:=bSupport ht hn hm hW hH o
  have hP := hT.trans_le hPl
  have hx1 := hM.trans hMX
  have hx0 := zero_lt_one.trans_le hx1
  have hy1 : 1≤Y := (one_le_div hm).mpr hMX
  have hxy : M*Y=x := by dsimp [Y]; field_simp
  have hl : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx1]
  have haArea : A.X*A.Y=25*M := by dsimp [A,aSupport]; rw [mul_mul_mul_comm,Real.mul_self_sqrt hm.le]; ring
  have hbArea : B.X*B.Y=100*Y := by rw [size_bSupport]; dsimp [Y,x]; ring
  have hV : (A.X*B.X)*(A.Y*B.Y)=2500*x := by
    rw [show (A.X*B.X)*(A.Y*B.Y)=(A.X*A.Y)*(B.X*B.Y) by ring,haArea,hbArea]
    linarith [congrArg (fun t:ℝ=>2500*t) hxy]
  obtain ⟨N,hNn,hNb,hNl⟩ := fourier_length hx1
  let : NeZero N := ⟨hNn⟩
  have hraw := dyadic_ideal_bilinear_max F ht hn hr A B (switchPairCoeff x) aCoeff N
    (by simpa only [hV] using hNb) P hP hBand
  obtain ⟨u,v,hfact⟩ := switchPairBlock_factor F ht hn hr hm hW hH I hI o hsign
  have hk (S : Support r s) : 0≤sieveK F S := by unfold sieveK; positivity
  have hc := const_bounds
  have hq1 := sieveK_large F A rfl hP.le hQ hM (by rw [haArea]; linarith)
  have hq2 := sieveK_large F B rfl hP.le hQ hy1 hbArea.le
  have hn1 : (1:ℝ)≤N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNn
  refine (Finset.sum_le_sum (fun p _=>?_)).trans (hraw.trans ?_)
  · rw [hfact p]
    apply mul_le_mul_of_nonneg_left _ (by unfold HinzBilinearIdeal.phi; positivity)
    exact le_ciSup (HinzBilinearAux.finite_boxSum_norm _ _ _ _ _).bddAbove (u,v)
  · unfold result
    apply normalize hP hm (zero_lt_one.trans_le hy1) hT hl hxy hPl hPh hMl hYl
      (hk A) (hk B) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
      (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (by linarith [Real.log_nonneg hn1])
    · exact hq1.trans (mul_le_mul_of_nonneg_right hc.2.1 (by positivity))
    · exact hq2.trans (mul_le_mul_of_nonneg_right hc.2.1 (by positivity))
    · exact switch_block_lhs_energy ht hn hr hM hMX I hI o hsign hlog
    · exact switch_block_rhs_energy ht hn hW hH hM hMX o
    · exact hNl.trans (mul_le_mul_of_nonneg_right hc.2.2.1 (zero_le_one.trans hl))

set_option maxHeartbeats 1200000 in
theorem switch_pair_block_high_conductor {ι : Type*} [Fintype ι] (F : Family ι)
    {r s W H M P T : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hW : 0<W) (hH : 0<H) (hM : 1≤M) (hMX : M≤W*H) (hT : 0<T)
    (hPl : T≤P) (hPh : P≤Real.sqrt (W*H)/T) (hQ : (F.Q:ℝ)≤2*P)
    (hMl : M*T^2≤2*(W*H)) (hYl : (W*H)/M*T^2≤2*(W*H))
    (hBand : ∀ i,P≤HinzBilinearIdeal.absNorm F i)
    (I : Finset Id) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (hlog : ∀ j∈I,1≤Real.log (W*H/normI j)) :
    (∑ p : Index F, (HinzBilinearIdeal.phi F p.1)⁻¹*‖switchPairBlock ht hn hW hH I (char F p)‖)≤
      6*HinzTypeIILogSaving.C^6*(1+Real.log (W*H))^5*(W*H)/T := by
  have h := weighted_sign_split F ht hn hr I
    (fun J p => switchPairBlock ht hn hW hH J (char F p))
    (3*HinzTypeIILogSaving.C^6*(1+Real.log (W*H))^5*(W*H)/T) (by
      intro P p
      unfold switchPairBlock
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun n _ => (Finset.sum_filter_add_sum_filter_not I P _).symm))
    (by
      intro J hJ o hsign
      exact single_sign_switch_pair_block_high_conductor F ht hn hr hW hH hM hMX hT hPl hPh hQ hMl hYl
        hBand J (fun j hj => hI j (hJ hj)) o hsign (fun j hj=> hlog j (hJ hj)))
  exact h.trans_eq (by ring)

end Zsqrt3Chen.HinzSwitch

end
