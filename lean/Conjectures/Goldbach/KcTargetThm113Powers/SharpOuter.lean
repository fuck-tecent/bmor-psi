import Conjectures.Goldbach.KcTargetThm113Powers.SharpPath
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.SevenBlocks
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorContr

/-! Translation between the sharpened moment statement and its finite memory
operator. The marking-family identities follow the project's Minor.Contr. -/
namespace GoldbachAppendixC
open Finset Classical KcThm26 KcThm26.CM
noncomputable section
local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

structure SevenModelData (L : ℝ) (P : KcThm26.CM.MomentParams) : Prop where
  logEq : L = ChowlaRUON.LL P.H
  marks : P.k = 7
  markRange : P.Jp = range 7
  window : P.η = bump0
  cutoff : P.ψ = cutoff0
  arc : P.A = (869/200:ℝ)
  hFour : 4 ≤ P.H
  scales : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r
  primeMass : ∀ j ∈ P.Jp, (1:ℝ)/30 ≤ Vj P.lam P.H j
  yCap : 4*P.Y ≤ P.H
  yLower : L^(2800:ℝ) ≤ 4*(P.Y:ℝ)
  logY : Real.log (P.Y:ℝ) ≤ 4*L^(1/1000:ℝ)
  firstLower : 2800*Real.log L ≤ P.firstScale
  separation : ∀ j<6, 7*P.logScale j ≤ P.logScale (j+1)
  jLow : L^(49/50:ℝ) ≤ (P.Jn:ℝ)+1
  jHigh : (P.Jn:ℝ) ≤ L^(49/50:ℝ)
  memory : ((P.k*(2*P.R):ℕ):ℝ) ≤ L
  rHigh : (P.R:ℝ) ≤ L^(99/100:ℝ)
  rLow : L^(99/100:ℝ)/2 ≤ (P.R:ℝ)

set_option maxHeartbeats 3500000 in
def SevenKernelBound : Prop := ∀ᶠ L : ℝ in Filter.atTop, ∀ (P : KcThm26.CM.MomentParams),
  SevenModelData L P → ChowlaRMC.weightedBound P.weight
    (restrictKernel (sharpSource P) (P.matrix (P.k*(2*P.R)))) (L^(-(669/200):ℝ))

set_option maxHeartbeats 3500000 in
private theorem weak_from_sharp (P : KcThm26.CM.MomentParams) (hY : 1≤P.Y) (c : ℕ) (ρ : ℝ)
    (h : ∀ b∈P.divisors c,∀ l∈Icc 1 ⌊(P.Y:ℝ)^(49/100:ℝ)⌋₊,
      (P.Y:ℝ)^(-(51/100):ℝ) < ChowlaRUON.distInt ((l:ℝ)*((c/b:ℕ):ℝ)*ρ)) :
    ∀ b∈P.divisors c,∀ l∈Icc 1 ⌊(P.Y:ℝ)^(1/5:ℝ)⌋₊,
      (P.Y:ℝ)^(-(7:ℝ)/10) < ChowlaRUON.distInt ((l:ℝ)*((c/b:ℕ):ℝ)*ρ) := by
  intro b hb l hl
  have hy : 1≤(P.Y:ℝ) := by exact_mod_cast hY
  apply lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (-(7:ℝ)/10) ≤ -(51/100:ℝ)))
  exact h b hb l (mem_Icc.mpr ⟨(mem_Icc.mp hl).1,(mem_Icc.mp hl).2.trans
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)))⟩)

set_option maxHeartbeats 3500000 in
theorem sevenMoment_of_kernel (hb : SevenKernelBound) : GoldbachPowers113.sevenMoment := by
  let k : ℕ := 7
  let θ₂ : ℝ := 1/1000
  let ϱ : ℝ := 99/100
  let ι : ℝ := 49/50
  let B₀ : ℝ := 91105/4
  have hϱ0 : 0 < ϱ := by norm_num [ϱ]
  have hk1 : 1 ≤ k := by decide
  intro δ _hδ _hδ'
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevx : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 20 ≤ x ∧ 2*(k:ℝ) ≤ x^(1-ϱ) ∧ 8≤x^(1-θ₂) :=
    (Filter.eventually_ge_atTop _).and (((tendsto_rpow_atTop (by norm_num [ϱ] : 0<1-ϱ)).eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by norm_num [θ₂] : 0<1-θ₂)).eventually_ge_atTop _))
  obtain ⟨Ne,hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually (hevx.and hb))
  refine ⟨1,one_pos,max Ne 4,le_max_right ..,?_⟩
  intro N hN lam hF
  have hN4 : 4≤N := (le_max_right ..).trans hN
  have hN3 : 3≤N := by omega
  obtain ⟨⟨hL20,hLϱ,hLθ⟩,hkernel⟩ := hNe N ((le_max_left ..).trans hN)
  have hB0 : 0<B₀ := by norm_num [B₀]
  have hB2 : (2:ℝ)≤B₀ := by norm_num [B₀]
  obtain ⟨h40, hlamk, hHsub⟩ := MinRed.family_large hF hB2 (by norm_num [θ₂]) hL20
  intro L J R P V_i V isProdCard M₁ M₂ Y D hM₁ hM₂ hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t₀ ht₀ r hr
    A_Y m_arc H_min_rel κ_J distInt isProdOn goodState W_bound C_set r_rel W_box relStates
    validLoop M_R
  have hLbig : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  -- the scales
  have hlam1 := MinRed.lam_one_pos hF hB0 hN3
  have hle1 := MinRed.lam_one_le hF hB0 hN3
  have h7 := MinRed.lam_seven_le hF hB0 hN3
  have hmono := MinRed.lam_mono hF hB0 hN3
  have hlamk' : lam k ≤ L ^ θ₂ := hF.2.1
  have hNexp : Real.exp L = (N : ℝ) := Real.exp_log (by positivity)
  have hg : GoodScale N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
        intro i hi
        have h7' := h7 (i + 1) (j + 1) (by omega) (by omega) (by omega)
        have hpos := lt_of_lt_of_le hlam1 (hle1 (i + 1) (by omega) (by omega))
        linarith
      unfold sc
      exact ite_eq_left hcond
    · rw [← hNexp]
      apply Real.exp_le_exp.mpr
      have := hmono (j + 1) k (by omega) (by omega) le_rfl
      linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hF hB0 hN3 hij
  have hv : ∀ j ∈ Finset.range k, (1 : ℝ) / 30 ≤ Vj lam N j := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have h := ((MinRed.Vi_bounds hF hB0 hN4 h40 hlamk hHsub).1 ⟨j, hjk⟩).1
    have h2 := Vj_eq hg ⟨j, hjk⟩
    simp only at h2
    rw [h2]
    exact h
  have hR : (R : ℝ) ≤ L ^ ϱ := R_le hL1 hϱ0.le
  have hsplitϱ : L ^ (1 - ϱ) * L ^ ϱ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hm : ((k * (2 * R) : ℕ) : ℝ) ≤ L := by
    push_cast
    calc (k : ℝ) * (2 * R) = 2 * k * R := by ring
      _ ≤ 2 * k * L ^ ϱ := by gcongr
      _ ≤ L ^ (1 - ϱ) * L ^ ϱ := by gcongr
      _ = L := hsplitϱ
  have hJ1 : L ^ ι ≤ (J : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  let PP : KcThm26.CM.MomentParams := ⟨lam,J,R,869/200,k,bump0,cutoff0,N,range k,M₁,M₂,Y,D,s,t₀,r⟩
  have hfs : lam 1 ≤ PP.firstScale := by
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold MomentParams.firstScale
    rw [dite_eq_left hne]
    apply Finset.le_inf'
    intro j hj
    have hjk := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hg.1 j hjk]
    exact hle1 (j + 1) (by omega) (by omega)
  have hfsB : B₀ * Real.log L ≤ PP.firstScale := hF.1.trans hfs
  obtain ⟨a, ha⟩ := hAYne
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hdisj a).mp haY.2
  have hfm : ∀ i : Fin k, (1 ≤ f i ∧ f i ≤ N) ∧ Nat.Prime (f i) ∧ ¬ (f i ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (f i : ℝ) ∧ (f i : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
    fun i => MinRed.mem_markSet.mp (hf i)
  have hapos : 0 < a := by
    rw [hfa]
    exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
  have hYlow : L ^ (B₀ - 2) ≤ (Y : ℝ) := by
    let i0 : Fin k := ⟨0, by omega⟩
    have hdvd : f i0 ∣ a := by rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hle : (f i0 : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f i0 : ℝ) := by simpa using (hfm i0).2.2.2.1
    have hexp : L ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have := hF.1
      change B₀ * Real.log L ≤ lam 1 at this
      linarith
    have ha4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
    have hsq : L ^ B₀ = L ^ (B₀ - 2) * L ^ (2 : ℝ) := by
      rw [← Real.rpow_add hLpos]; ring_nf
    have hL2 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have hpos : 0 ≤ L ^ (B₀ - 2) := Real.rpow_nonneg hLpos.le _
    have h4 := mul_le_mul_of_nonneg_left hL2 hpos
    linarith
  have hYup : (Y : ℝ) ≤ Real.exp (4 * L ^ θ₂) := by
    have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
    have hprod : (a : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]
      push_cast
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => (hfm i).2.2.2.2)
    rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum]
      at hprod
    have hsum := lam_sum_le hlam1.le hF.2.2 k hk1 le_rfl
    calc (Y : ℝ) ≤ a := hYa
      _ ≤ _ := hprod
      _ ≤ Real.exp (4 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
  have hθsplit : L ^ (1 - θ₂) * L ^ θ₂ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hθ8 : 8 * L ^ θ₂ ≤ L := by
    calc 8 * L ^ θ₂ ≤ L ^ (1 - θ₂) * L ^ θ₂ := by gcongr
      _ = L := hθsplit
  have hYH : 4 * Y ≤ N := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have : (4 : ℝ) * Y ≤ N := by
      calc (4 : ℝ) * Y ≤ Real.exp 2 * Real.exp (4 * L ^ θ₂) := by gcongr
        _ = Real.exp (2 + 4 * L ^ θ₂) := (Real.exp_add _ _).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
        _ = N := hNexp
    exact_mod_cast this
  have hsc : ScaleConditions lam N k (Finset.range k) M₁ M₂ Y D s t₀ r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  have hYlarge : L^(2800:ℝ) ≤ 4*(Y:ℝ) := by
    have hy := (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [B₀] : (2800:ℝ)≤B₀-2)).trans hYlow
    linarith
  have hfirst : 2800*Real.log L ≤ PP.firstScale := (mul_le_mul_of_nonneg_right
    (by norm_num [B₀] : (2800:ℝ)≤B₀) (Real.log_nonneg hL1)).trans hfsB
  have hsep (j : ℕ) (hj : j<6) : 7*PP.logScale j ≤ PP.logScale (j+1) := by
    change 7*sc lam j ≤ sc lam (j+1)
    rw [hg.1 j (by dsimp [k]; omega),hg.1 (j+1) (by dsimp [k]; omega)]
    exact hF.2.2 _ (by omega) (by omega)
  have hpower : L^ϱ/2 ≤ (R:ℝ) := by
    have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hfr := Nat.lt_floor_add_one (ϱ*Real.log L/Real.log 2)
    have hreal : L^ϱ = (2:ℝ)^(ϱ*Real.log L/Real.log 2) := by
      rw [Real.rpow_def_of_pos hLpos,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      congr 1; field_simp
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [hreal]
    calc _ ≤ (2:ℝ)^((⌊ϱ*Real.log L/Real.log 2⌋₊:ℝ)+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfr.le
         _ = (R:ℝ)*2 := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one,Real.rpow_natCast]; norm_cast
  have hlogY : Real.log (Y:ℝ) ≤ 4*L^θ₂ := by
    have hh := Real.log_le_log (by exact_mod_cast hY1 : 0<(Y:ℝ)) hYup
    rwa [Real.log_exp] at hh
  have hdata : SevenModelData L PP := ⟨rfl,rfl,rfl,rfl,rfl,rfl,hN4,hsc,hv,hYH,hYlarge,hlogY,hfirst,
    hsep,hJ1,Nat.floor_le (Real.rpow_nonneg hLpos.le _),hm,hR,hpower⟩
  have hbound := hkernel PP hdata
  have hAY : A_Y = PP.active := AY_eq hg hdisj Y
  have hVV : V = VV lam N (Finset.range k) := (VV_eq hg).symm
  have hκ : κ_J = PP.κ := by
    simp only [κ_J, MomentParams.κ]
    rw [hVV]
  have hZ : ∀ U : Finset (Fin k), (Finset.Icc 1 N).filter (isProdOn U) =
      PP.productsOn (U.map Fin.valEmbedding) := by
    intro U
    ext n
    simp only [Finset.mem_filter, MomentParams.productsOn]
    exact and_congr_right (fun _ => prodOn_iff hg U n)
  have hgood : ∀ cc ρ, goodState cc ρ ↔ PP.good cc ρ ∧
      (∀ b∈PP.divisors cc, ∀ l∈Icc 1 ⌊(PP.Y:ℝ)^(49/100:ℝ)⌋₊,
       (PP.Y:ℝ)^(-(51/100):ℝ) < ChowlaRUON.distInt ((l:ℝ)*((cc/b:ℕ):ℝ)*ρ)) := by
    intro cc ρ
    simp only [goodState, KcThm26.CM.MomentParams.good]
    rw [hAY]
    simp only [neg_div]
    refine (and_congr Iff.rfl ?_).trans (show (_ ∧ _) ↔ (_ ∧ _) ∧ _ from
      ⟨fun h => ⟨⟨by simpa only [neg_div] using weak_from_sharp PP hY1 cc ρ h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩)
    refine Iff.trans ?_ (forall_fin_subsets _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := max'_map_val I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = PP.logScale ((I.max' hI : Fin k) : ℕ) :=
      (hg.1 _ (I.max' hI).2).symm
    have hsd : PP.Jp \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
      (sdiff_map I).symm
    have hVo : VV PP.lam PP.H ((Finset.univ \ I).map Fin.valEmbedding) =
        ∏ i ∈ Finset.univ \ I, V_i i := VV_map hg _
    have her : (I.map Fin.valEmbedding).erase ((I.max' hI : Fin k) : ℕ) =
        (I.erase (I.max' hI)).map Fin.valEmbedding := (erase_map I _).symm
    rw [hmax, hsd, hVo, ← hlamI]
    apply iff_of_eq
    congr 2
    rw [hZ, hZ]
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [MomentParams.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hcset : ∀ cc, cc ∈ C_set ↔ cc ∈ PP.cset := by
    intro cc
    simp only [C_set, MomentParams.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iff hg (J + 1) cc)
  have hstates : relStates = sharpStates PP := by
    ext u
    simp only [relStates,sharpStates,KcThm26.CM.MomentParams.states,Finset.mem_filter,Finset.mem_product]
    rw [hcset u.2,hgood]
    exact and_assoc.symm
  have hmoment : M_R = sharpMoment PP (2*R) := by
    unfold M_R sharpMoment
    apply Finset.sum_congr
    · ext γ
      rw [Finset.mem_filter, Finset.mem_filter, hstates]
      refine and_congr_right (fun _ => ?_)
      simp only [validLoop, MomentParams.allowed, hAY]
      have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * R + 1)) = 0 := Fin.ext (by simp)
      rw [hzero]
      exact Iff.rfl
    intro γ _
    rw [hκ]
    apply congrArg (fun a : ℂ => (PP.κ : ℂ) *
      (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [MomentParams.edge, hVV]
    rfl
  have hRn : 0<R := by dsimp [R]; positivity
  have hV : 0 < VV PP.lam PP.H PP.Jp := prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hv _ hj)
  have hκenergy := PP.boundary_energy hN4 (by change (range 7).card=7; simp) hV
  rw [one_mul,hmoment,sharp_moment_pairing PP hN4 (by change (range 7).card=7; simp) (2*R) (by omega)]
  have hg := ChowlaRMC.pairing_iterate_bound PP.weight_nonneg
    (Real.rpow_nonneg hLpos.le (-(669/200):ℝ)) hbound PP.boundary (2*R)
  apply (hg.trans (mul_le_mul_of_nonneg_left hκenergy (by positivity))).trans
  rw [mul_one,←Real.rpow_natCast,←Real.rpow_mul hLpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hL1
  push_cast; nlinarith only [Nat.cast_nonneg (α:=ℝ) R]

end
end GoldbachAppendixC
