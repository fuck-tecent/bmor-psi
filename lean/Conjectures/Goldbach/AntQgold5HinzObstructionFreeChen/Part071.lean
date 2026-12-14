import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part070
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part040
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzBilinearIdeal HinzTypeIIShells HinzTypeIIConductors HinzTypeIILogSaving
open scoped Classical BigOperators

set_option maxHeartbeats 1100000 in
noncomputable def switchPairIdeals (ξ : GZ) (x : ℝ) : Finset Id := (paperPairs ξ x).image pairIdeal

set_option maxHeartbeats 1100000 in
noncomputable def switchPairShell (ξ : GZ) (x : ℝ) (k : ℕ) : Finset Id :=
  (switchPairIdeals ξ x).filter (fun j=>bin j=k)

set_option maxHeartbeats 1100000 in
theorem switchPairIdeals_spec {ξ : GZ} {x : ℝ} (hx : 1<x) {j : Id}
    (hj : j∈switchPairIdeals ξ x) :
    j≠⊥ ∧ x^(13/30:ℝ)≤normI j ∧ normI j<x^(2/3:ℝ) ∧
      Real.log x/3<Real.log (x/normI j) := by
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hj
  exact ⟨(pair_norm_lt hx hm).1,(paperPair_norm_power_band hx hm).1,
    (paperPair_norm_power_band hx hm).2,paperPair_log_third hx hm⟩

set_option maxHeartbeats 1100000 in
theorem switchPairBlock_whole {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hW : 0<σ r ξ) (hH : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {d : Id} (ψ : MulChar (GI ⧸ d) ℂ) :
    let x := σ r ξ*σ s ξ
    switchedCharSum ht hn ξ hW hH x ψ =
      switchPairBlock ht hn hW hH (switchPairIdeals ξ x) (fun b=>ψ (Ideal.Quotient.mk d b)) := by
  let x := σ r ξ*σ s ξ
  dsimp only
  unfold switchedCharSum switchPairBlock switchPairIdeals paperA₀
  refine Finset.sum_congr rfl (fun b hb=>?_ )
  rw [Finset.sum_image (pairIdeal_injOn hx),Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m hm=>?_ )
  by_cases h : pairIdeal m∣prin b <;> simp [rowWeight,h]

set_option maxHeartbeats 1100000 in
theorem switchPairBlock_split {r s W H : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hW : 0<W) (hH : 0<H) (hx : 1<W*H)
    (χ : GI→ℂ) {K : ℕ} (hK : W*H<(2:ℝ)^K) :
    switchPairBlock ht hn hW hH (switchPairIdeals ξ (W*H)) χ =
      ∑ k∈Finset.range K,switchPairBlock ht hn hW hH (switchPairShell ξ (W*H) k) χ := by
  have hCover (j : Id) (hj : j∈switchPairIdeals ξ (W*H)) : bin j∈Finset.range K := by
    have h := switchPairIdeals_spec hx hj
    have he : (W*H)^(2/3:ℝ)≤W*H := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le (show (2/3:ℝ)≤1 by norm_num)
    apply Finset.mem_range.mpr
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      ((bin_spec h.1).1.trans_lt ((h.2.2.1.trans_le he).trans hK))
  unfold switchPairBlock
  rw [Finset.sum_comm (s:=Finset.range K)]
  refine Finset.sum_congr rfl (fun n _=>?_ )
  exact (Finset.sum_fiberwise_of_maps_to hCover _).symm

set_option maxHeartbeats 1100000 in
noncomputable def switchHighConstant : ℝ := (3+1/Real.log 2)^2*6*HinzTypeIILogSaving.C^6

set_option maxHeartbeats 1100000 in
theorem switch_pair_modulus_block {ι : Type*} [Fintype ι] (F : Family ι)
    {r s W H P T : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (ξ : GZ) (hW : 0<W) (hH : 0<H) (hX : 1<W*H) (hLog : 3≤Real.log (W*H))
    (hCube : 2≤(W*H)^(1/3:ℝ)) (hT : 0<T) (hTband : T^2≤(W*H)^(1/3:ℝ))
    (hPl : T≤P) (hPh : P≤Real.sqrt (W*H)/T) (hQ : (F.Q:ℝ)≤2*P)
    (hBand : ∀ i,P≤HinzBilinearIdeal.absNorm F i) :
    (∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*
      ‖switchPairBlock ht hn hW hH (switchPairIdeals ξ (W*H)) (char F p)‖) ≤
      (3+1/Real.log 2)*6*HinzTypeIILogSaving.C^6*(1+Real.log (W*H))^6*(W*H)/T := by
  let x := W*H
  let L := 1+Real.log x
  let cost := 6*HinzTypeIILogSaving.C^6*L^5*x/T
  have hx0 := zero_lt_one.trans hX
  have hcost : 0≤cost := by
    have h1 := zero_le_one.trans const_bounds.1
    have h2 := Real.log_nonneg hX.le
    dsimp [cost,L,x]; positivity
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hX.le
  let I (k : ℕ) := switchPairShell ξ x k
  have hShell (k : ℕ) (j : Id) (hj : j∈I k) :
      j≠⊥ ∧ (2:ℝ)^(k+1)/2≤normI j ∧ normI j≤(2:ℝ)^(k+1) ∧
      x^(13/30:ℝ)≤normI j ∧ normI j<x^(2/3:ℝ) ∧ 1≤Real.log (x/normI j) := by
    obtain ⟨hI,hk⟩ := Finset.mem_filter.mp hj
    have h := switchPairIdeals_spec hX hI
    obtain ⟨hlo,hhi⟩ := bin_spec h.1
    rw [hk] at hlo hhi
    refine ⟨h.1,?_,hhi.le,h.2.1,h.2.2.1,?_⟩
    · rw [pow_succ]
      linarith
    · linarith [h.2.2.2]
  have hsub (k : ℕ) : (∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*
      ‖switchPairBlock ht hn hW hH (I k) (char F p)‖)≤cost := by
    by_cases hI : (I k).Nonempty
    · obtain ⟨j,hj⟩ := hI
      let M := (2:ℝ)^(k+1)
      have hM : 1≤M := one_le_pow₀ (by norm_num)
      have hm := hShell k j hj
      have hMhi : M≤2*x^(2/3:ℝ) := by linarith [hm.2.1,hm.2.2.2.2.1]
      have hMlo : x^(1/3:ℝ)≤M :=
        ((Real.rpow_le_rpow_of_exponent_le hX.le (show (1/3:ℝ)≤13/30 by norm_num)).trans hm.2.2.2.1).trans hm.2.2.1
      have hpow : x^(2/3:ℝ)*x^(1/3:ℝ)=x := by
        rw [←Real.rpow_add hx0,show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one]
      have hMx : M≤x := calc
        _ ≤ 2*x^(2/3:ℝ) := hMhi
        _ ≤ _ := ((mul_le_mul_of_nonneg_right hCube (Real.rpow_nonneg hx0.le (2/3:ℝ))).trans_eq
          ((mul_comm _ _).trans hpow))
      have hMT : M*T^2≤2*x := calc
        _ ≤ (2*x^(2/3:ℝ))*x^(1/3:ℝ) := mul_le_mul hMhi hTband (sq_nonneg _) (by positivity)
        _ = _ := by rw [mul_assoc,hpow]
      have hYT : x/M*T^2≤2*x := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (zero_lt_one.trans_le hM)).mpr
        have hh := mul_le_mul_of_nonneg_left (hTband.trans hMlo) hx0.le
        nlinarith
      exact switch_pair_block_high_conductor F ht hn hr hW hH hM hMx hT hPl hPh hQ hMT hYT hBand (I k)
        (fun j hj=>let h:=hShell k j hj;⟨h.1,h.2.1,h.2.2.1⟩)
        (fun j hj=>(hShell k j hj).2.2.2.2.2)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hI,switchPairBlock,Finset.sum_empty,
        Finset.sum_const_zero,norm_zero,mul_zero]
      exact hcost
  calc
    _ ≤ ∑ p : Index F,∑ k∈Finset.range K,(HinzBilinearIdeal.phi F p.1)⁻¹*
        ‖switchPairBlock ht hn hW hH (I k) (char F p)‖ := by
      refine Finset.sum_le_sum (fun p _=>?_ )
      rw [switchPairBlock_split ht hn ξ hW hH hX (char F p) hK,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by unfold HinzBilinearIdeal.phi; positivity)
    _ = ∑ k∈Finset.range K,∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*
        ‖switchPairBlock ht hn hW hH (I k) (char F p)‖ := Finset.sum_comm
    _ ≤ ∑ _k∈Finset.range K,cost := Finset.sum_le_sum (fun k _=>hsub k)
    _ = (K:ℝ)*cost := by simp
    _ ≤ ((3+1/Real.log 2)*L)*cost := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith only [hK']) hcost
    _ = _ := by dsimp [L,cost,x]; ring

set_option maxHeartbeats 1100000 in
theorem switch_pair_high_conductor_family {ι : Type*} [Fintype ι] (F : Family ι)
    {r s W H T : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (ξ : GZ) (hW : 0<W) (hH : 0<H) (hX : 1<W*H) (hLog : 3≤Real.log (W*H))
    (hCube : 2≤(W*H)^(1/3:ℝ)) (hT : 1≤T) (hTband : T^2≤(W*H)^(1/3:ℝ))
    (hBand : ∀ i,2*T≤HinzBilinearIdeal.absNorm F i ∧ HinzBilinearIdeal.absNorm F i≤Real.sqrt (W*H)/T) :
    (∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*
      ‖switchPairBlock ht hn hW hH (switchPairIdeals ξ (W*H)) (char F p)‖) ≤
      switchHighConstant*(1+Real.log (W*H))^7*(W*H)/T := by
  let x := W*H
  let L := 1+Real.log x
  let cost := (3+1/Real.log 2)*6*HinzTypeIILogSaving.C^6*L^6*x/T
  have hT0 := zero_lt_one.trans_le hT
  have hcost : 0≤cost := by
    have h1 := zero_le_one.trans const_bounds.1
    have h2 := Real.log_nonneg hX.le
    have h3 := Real.log_pos (by norm_num : (1:ℝ)<2)
    dsimp [cost,L,x]; positivity
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hX.le
  let V (i : ι) := ∑ χ : ↥(F.J i),(HinzBilinearIdeal.phi F i)⁻¹*
      ‖switchPairBlock ht hn hW hH (switchPairIdeals ξ x) (char F ⟨i,χ⟩)‖
  have hsub (k : ℕ) : (∑ i∈qSet F k,V i)≤cost := by
    by_cases hh : (qSet F k).Nonempty
    · obtain ⟨i,hi⟩ := hh
      let P := (2:ℝ)^k
      have hq {i : ι} (hi : i∈qSet F k) : P≤HinzBilinearIdeal.absNorm F i ∧
          HinzBilinearIdeal.absNorm F i<2*P := by
        obtain ⟨h1,h2⟩ := qspec F k hi
        have h1' : (2:ℝ)^k≤(qNat F i:ℝ) := by exact_mod_cast h1
        have h2' : (qNat F i:ℝ)<(2:ℝ)^(k+1) := by exact_mod_cast h2
        rw [pow_succ,mul_comm] at h2'
        exact ⟨h1',h2'⟩
      have hp1 : T≤P := by linarith [(hBand i).1,(hq hi).2]
      have hp2 : P≤Real.sqrt x/T := (hq hi).1.trans (hBand i).2
      let G := subFamily F k
      have hGB (i : ↥(qSet F k)) : P≤HinzBilinearIdeal.absNorm G i := (hq i.2).1
      have hQ : (G.Q:ℝ)≤2*P := by dsimp [G,subFamily,P]; push_cast; rw [pow_succ]; linarith
      have hG := switch_pair_modulus_block G ht hn hr ξ hW hH hX hLog hCube hT0 hTband hp1 hp2 hQ hGB
      rw [Fintype.sum_sigma] at hG
      exact (Finset.sum_coe_sort (qSet F k) V).symm.le.trans hG
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty]
      exact hcost
  have hCover (i : ι) (_ : i∈(Finset.univ:Finset ι)) : (qNat F i).log2∈Finset.range K := by
    have h0 : qNat F i≠0 := Int.natAbs_ne_zero.mpr (HinzBridge.norm_ne_zero (F.hd i))
    have hN : (qNat F i:ℝ)≤x := (hBand i).2.trans ((div_le_self (Real.sqrt_nonneg _) hT).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hX.le)))
    apply Finset.mem_range.mpr
    exact (Nat.log2_lt h0).mpr (by exact_mod_cast hN.trans_lt hK)
  rw [Fintype.sum_sigma]
  change (∑ i,V i)≤_
  rw [←Finset.sum_fiberwise_of_maps_to hCover V]
  calc
    _ ≤ ∑ _k∈Finset.range K,cost := Finset.sum_le_sum (fun k _=>hsub k)
    _ = (K:ℝ)*cost := by simp
    _ ≤ ((3+1/Real.log 2)*L)*cost := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith only [hK']) hcost
    _ = _ := by dsimp [cost,L,x,switchHighConstant]; ring

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzConductorGrouping
open GoldenDirectSieve HinzBilinearIdeal
open GoldenModulus (GMod)
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def switchIdealGenerator (q : Ideal GI) : GI :=
  (inferInstance : q.IsPrincipal).principal.choose

theorem switchIdealGenerator_prin (q : Ideal GI) : prin (switchIdealGenerator q)=q :=
  (inferInstance : q.IsPrincipal).principal.choose_spec.symm

noncomputable def switchPrimitiveFamily (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥) (Q : ℚ) (hQ : 1≤Q) (hN : ∀ q∈S,normI q≤(Q:ℝ)) : Family ↥S where
  D q := switchIdealGenerator q
  hd q := by
    intro he
    have h := switchIdealGenerator_prin q
    rw [he] at h
    exact (hS q q.2) (h.symm.trans Ideal.span_singleton_zero)
  hdis q p hne hass := hne (Subtype.ext (by
    have h := Ideal.span_singleton_eq_span_singleton.mpr hass
    exact (switchIdealGenerator_prin q).symm.trans (h.trans (switchIdealGenerator_prin p))))
  Q := Q
  hQ := hQ
  hN q := by
    have h := hN q q.2
    rw [←switchIdealGenerator_prin q] at h
    change (Nat.card (GMod (switchIdealGenerator q)):ℝ)≤(Q:ℝ) at h
    rw [GoldenModulus.golden_quotient_card] at h
    have he : ((QuadraticAlgebra.norm (switchIdealGenerator q)).natAbs:ℚ)≤Q := by exact_mod_cast h
    simpa only [Nat.cast_natAbs,Int.cast_abs] using he
  J q := prim (prin (switchIdealGenerator q))
  hJ q χ hχ := by
    exact (mem_prim (show prin (switchIdealGenerator q)≠⊥ by rw [switchIdealGenerator_prin]; exact hS q q.2) χ).mp hχ

theorem switchPrimitiveFamily_norm (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥) (Q : ℚ) (hQ : 1≤Q) (hN : ∀ q∈S,normI q≤(Q:ℝ)) (q : ↥S) :
    HinzBilinearIdeal.absNorm (switchPrimitiveFamily S hS Q hQ hN) q=normI (q:Ideal GI) := by
  rw [←switchIdealGenerator_prin q]
  change ((QuadraticAlgebra.norm (switchIdealGenerator q)).natAbs:ℝ)=Nat.card (GMod (switchIdealGenerator q))
  rw [GoldenModulus.golden_quotient_card]

theorem switchPrimitiveFamily_phi (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥) (Q : ℚ) (hQ : 1≤Q) (hN : ∀ q∈S,normI q≤(Q:ℝ)) (q : ↥S) :
    HinzBilinearIdeal.phi (switchPrimitiveFamily S hS Q hQ hN) q=(GoldenDirectSieve.phi (q:Ideal GI):ℝ) := by
  rw [←switchIdealGenerator_prin q]
  rfl

theorem switchPrimitiveFamily_sum (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥) (Q : ℚ) (hQ : 1≤Q) (hN : ∀ q∈S,normI q≤(Q:ℝ))
    (g : ∀ q : Ideal GI,Ch q→ℝ) :
    let F := switchPrimitiveFamily S hS Q hQ hN
    (∑ p : Index F,g (prin (F.D p.1)) p.2.1)=∑ q∈S,∑ χ∈prim q,g q χ := by
  let F := switchPrimitiveFamily S hS Q hQ hN
  change (∑ p : Index F,g (prin (F.D p.1)) p.2.1)=_
  rw [Fintype.sum_sigma,←Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl (fun q _=>?_ )
  change (∑ χ : ↥(prim (prin (switchIdealGenerator q))),g _ χ.1)=_
  rw [Finset.sum_coe_sort]
  exact congrArg (fun I : Ideal GI => ∑ χ∈prim I,g I χ) (switchIdealGenerator_prin q)

theorem switchPrimitive_card_le_phi {q : Ideal GI} (hq : q≠⊥) :
    (prim q).card≤GoldenDirectSieve.phi q := by
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (Ch q) := Fintype.ofFinite _
  unfold GoldenDirectSieve.phi
  rw [Nat.card_eq_fintype_card,←GoldenModulus.card_mulchar_eq_card_units]
  exact Finset.card_le_univ _

theorem switchPhi_le_norm {q : Ideal GI} (hq : q≠⊥) :
    (GoldenDirectSieve.phi q:ℝ)≤normI q := by
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  unfold GoldenDirectSieve.phi normI
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_le_of_injective _ Units.val_injective

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzConductorGrouping HinzBilinearIdeal GoldenDirectSieve Filter
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1000000 in
theorem switch_pair_high_conductor_ideals {r s T : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) (hLog : 3≤Real.log (σ r ξ*σ s ξ))
    (hCube : 2≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hT : 1≤T) (hTband : T^2≤(σ r ξ*σ s ξ)^(1/3:ℝ))
    (S : Finset (Ideal GI)) (hS : ∀ q∈S,q≠⊥ ∧ 2*T≤normI q ∧ normI q≤Real.sqrt (σ r ξ*σ s ξ)/T) :
    let x := σ r ξ*σ s ξ
    (∑ q∈S,(GoldenDirectSieve.phi q:ℝ)⁻¹*(∑ ψ∈prim q,‖switchedCharSum ht hn ξ hr hs x ψ‖))≤
      switchHighConstant*(1+Real.log x)^7*x/T := by
  let x := σ r ξ*σ s ξ
  let Q := (⌈x⌉₊:ℚ)
  have hQ : 1≤Q := by dsimp [Q]; exact_mod_cast (Nat.one_le_ceil_iff.mpr (zero_lt_one.trans hx))
  have hNS (q : Ideal GI) (hq : q∈S) : q≠⊥ := (hS q hq).1
  have hN (q : Ideal GI) (hq : q∈S) : normI q≤(Q:ℝ) := by
    exact ((hS q hq).2.2.trans ((div_le_self (Real.sqrt_nonneg _) hT).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hx.le)))).trans (by dsimp [Q]; rw [Rat.cast_natCast]; exact Nat.le_ceil x)
  let F := switchPrimitiveFamily S hNS Q hQ hN
  have hB (i : ↥S) : 2*T≤HinzBilinearIdeal.absNorm F i ∧
      HinzBilinearIdeal.absNorm F i≤Real.sqrt x/T := by
    rw [switchPrimitiveFamily_norm]
    exact (hS i i.2).2
  have h := switch_pair_high_conductor_family F ht hn hr1 ξ hr hs hx hLog hCube hT hTband hB
  have hEq : (∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*
      ‖switchPairBlock ht hn hr hs (switchPairIdeals ξ x) (char F p)‖) =
      ∑ q∈S,(GoldenDirectSieve.phi q:ℝ)⁻¹*(∑ ψ∈prim q,‖switchedCharSum ht hn ξ hr hs x ψ‖) := by
    simp_rw [Finset.mul_sum]
    calc
      _ = ∑ p : Index F,(GoldenDirectSieve.phi (prin (F.D p.1)):ℝ)⁻¹*
          ‖switchedCharSum ht hn ξ hr hs x (q:=prin (F.D p.1)) p.2.1‖ := by
        refine Finset.sum_congr rfl (fun p _=>?_ )
        let ψ : Ch (prin (F.D p.1)) := p.2.1
        have hp : switchedCharSum ht hn ξ hr hs x ψ =
            switchPairBlock ht hn hr hs (switchPairIdeals ξ x) (char F p) :=
          switchPairBlock_whole ht hn ξ hr hs hx ψ
        exact congrArg (fun z : ℂ => (HinzBilinearIdeal.phi F p.1)⁻¹*‖z‖) hp.symm
      _ = _ := switchPrimitiveFamily_sum S hNS Q hQ hN
        (fun q ψ=>(GoldenDirectSieve.phi q:ℝ)⁻¹*‖switchedCharSum ht hn ξ hr hs x ψ‖)
  change _≤switchHighConstant*(1+Real.log x)^7*x/T
  exact hEq ▸ h

set_option maxHeartbeats 1000000 in
theorem switch_pair_high_conductor_weighted_good {r s T V : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) (hLog : 3≤Real.log (σ r ξ*σ s ξ))
    (hCube : 2≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hT : 1≤T) (hTband : T^2≤(σ r ξ*σ s ξ)^(1/3:ℝ))
    (S : Finset (Ideal GI)) (hS : ∀ q∈S,q≠⊥ ∧ 2*T≤normI q ∧ normI q≤Real.sqrt (σ r ξ*σ s ξ)/T)
    (hV : 0≤V) (hWt : ∀ q∈S,GoldenDirectSieve.weight 3 q≤V) :
    let x := σ r ξ*σ s ξ
    (∑ q∈S,(GoldenDirectSieve.weight 3 q/(GoldenDirectSieve.phi q:ℝ))*
      (∑ ψ∈prim q,‖switchedCharSum ht hn ξ hr hs x ψ‖))≤
      V*(switchHighConstant*(1+Real.log x)^7*x/T) := by
  let x := σ r ξ*σ s ξ
  have h := switch_pair_high_conductor_ideals ht hn hr1 ξ hr hs hx hLog hCube hT hTband S hS
  calc
    _ ≤ ∑ q∈S,V*((GoldenDirectSieve.phi q:ℝ)⁻¹*(∑ ψ∈prim q,‖switchedCharSum ht hn ξ hr hs x ψ‖)) := by
      refine Finset.sum_le_sum (fun q hq=>?_ )
      rw [div_eq_mul_inv,mul_assoc]
      exact mul_le_mul_of_nonneg_right (hWt q hq) (by positivity)
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h hV

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem switch_row_weight_le_one {ξ b : GZ} {x : ℝ} (hx : 1<x)
    (hb : prin b≠⊥) (hN : normI (prin b)≤x) {m : Pair} (hm : m∈paperPairs ξ x) :
    rowWeight x m b≤1 := by
  unfold rowWeight
  split_ifs with hd
  · have hL := pair_log_pos hx hm
    have he := quotI_spec (Ideal.dvd_iff_le.mp hd)
    have heN : normI (prin b)=normI (pairIdeal m)*normI (quotI (prin b) (pairIdeal m)) :=
      (congrArg normI he).trans (normI_mul _ _)
    have hq : quotI (prin b) (pairIdeal m)≠⊥ := by
      intro h
      exact hb (he.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero]))
    have hM := zero_lt_one.trans_le (normI_ge_one (pair_norm_lt hx hm).1)
    have hB := (le_div_iff₀ hM).mpr (show normI (quotI (prin b) (pairIdeal m))*normI (pairIdeal m)≤x by
      rw [mul_comm,←heN]; exact hN)
    apply (div_le_one hL).mpr
    exact (le_abs_self _).trans ((abs_lambdaI_le_log hq).trans
      (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hq)) hB))
  · exact zero_le_one

set_option maxHeartbeats 900000 in
noncomputable def switchA0Max (x : ℝ) : ℝ := (Real.log x/Real.log 2)^2

set_option maxHeartbeats 900000 in
theorem switch_A0_pointwise {ξ b : GZ} {x : ℝ} (hx : 1<x)
    (hb : prin b≠⊥) (hN : normI (prin b)≤x) :
    0≤paperA₀ ξ x b ∧ paperA₀ ξ x b≤switchA0Max x := by
  refine ⟨Finset.sum_nonneg (fun m hm=>rowWeight_nonneg hx hm b),?_⟩
  let A := (paperPairs ξ x).filter (fun m=>pairIdeal m∣prin b)
  let D := (normalizedFactors (prin b)).toFinset
  have hD (p : Id) (hp : Prime p) (hd : p∣prin b) : p∈D :=
    Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hb).mpr
      ⟨Ideal.isPrime_of_prime hp,Ideal.dvd_iff_le.mp hd⟩)
  have hsub : A⊆D.product D := by
    intro m hm
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hm
    obtain ⟨hp,hq,_⟩ := (mem_paperPairs hx).mp h1
    exact Finset.mem_product.mpr
      ⟨hD _ hp ((dvd_mul_right _ _).trans h2),hD _ hq ((dvd_mul_left _ _).trans h2)⟩
  have hL2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hCount : (D.card:ℝ)≤Real.log x/Real.log 2 := by
    apply (le_div_iff₀ hL2).mpr
    calc
      _ = ∑ _p∈D,Real.log 2 := by simp
      _ ≤ ∑ p∈D,Real.log (normI p) := Finset.sum_le_sum (fun p hp=>by
        exact Real.log_le_log (by norm_num) (HinzBadPrimePowers.two_le_prime_norm
          (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp))))
      _ ≤ Real.log (normI (prin b)) := HinzImprimitiveError.prime_log_sum hb
      _ ≤ _ := Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hb)) hN
  have hs : paperA₀ ξ x b=∑ m∈A,rowWeight x m b := by
    unfold paperA₀
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m _=>?_ )
    by_cases h : pairIdeal m∣prin b <;> simp [rowWeight,h]
  rw [hs]
  calc
    _ ≤ ∑ _m∈A,(1:ℝ) := Finset.sum_le_sum (fun m hm=>switch_row_weight_le_one hx hb hN (Finset.mem_filter.mp hm).1)
    _ = A.card := by simp
    _ ≤ (D.card:ℝ)^2 := by
      have h := Finset.card_le_card hsub
      change A.card≤(D×ˢD).card at h
      rw [Finset.card_product] at h
      simpa only [pow_two,Nat.cast_mul] using (show (A.card:ℝ)≤(D.card*D.card:ℕ) by exact_mod_cast h)
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hCount 2

set_option maxHeartbeats 900000 in
theorem switch_A0_strictBox_pointwise {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {b : GZ} (hb : b∈strictBox ht hn hr hs) :
    0≤paperA₀ ξ (σ r ξ*σ s ξ) b ∧ paperA₀ ξ (σ r ξ*σ s ξ) b≤switchA0Max (σ r ξ*σ s ξ) := by
  obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hr hs).mp hb
  have hb₀ : b≠0 := by rintro rfl; simp [σ] at h1
  have hN : normI (prin b)≤σ r ξ*σ s ξ := by
    rw [norm_prin ht hn h1.le h3.le]
    exact mul_le_mul h2.le h4.le h3.le hr.le
  exact switch_A0_pointwise hx (prin_ne hb₀) hN

set_option maxHeartbeats 900000 in
theorem switch_A0_box_energy {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (∑ b∈strictBox ht hn hr hs,(paperA₀ ξ x b)^2)≤(x+1)*(switchA0Max x)^2 := by
  let x := σ r ξ*σ s ξ
  let B := strictBox ht hn hr hs
  have hCard : (B.card:ℝ)≤x+1 := by
    have h := rectangle_pack (L:=0) (V:=0) ht hn (W:=σ r ξ) (H:=σ s ξ) hr.le hs B (by
      intro b hb
      obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hr hs).mp hb
      exact ⟨h1.le,by simpa using h2.le,h3.le,by simpa using h4.le⟩)
    have hh : (B.card:ℝ)≤(⌊x⌋₊:ℝ)+1 := by exact_mod_cast h
    linarith [Nat.floor_le (zero_le_one.trans hx.le)]
  calc
    _ ≤ ∑ _b∈B,(switchA0Max x)^2 := Finset.sum_le_sum (fun b hb=>
      let h := switch_A0_strictBox_pointwise ht hn ξ hr hs hx hb
      pow_le_pow_left₀ h.1 h.2 2)
    _ = (B.card:ℝ)*(switchA0Max x)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)

set_option maxHeartbeats 900000 in
theorem switch_A0_restricted_energy {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr1 : 1<r) (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {z : ℝ} (hz : z≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hz2 : z^2≤σ r ξ*σ s ξ) {e : Id}
    (he : e∈selbergBigLevel ξ z) :
    let x := σ r ξ*σ s ξ
    (∑ b∈strictBox ht hn hr hs with ¬IsCoprime (prin b) e,(paperA₀ ξ x b)^2)≤
      switchA0Max x*(20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ))*(Real.log x/Real.log 2) := by
  let x := σ r ξ*σ s ξ
  let A := paperA₀ ξ x
  let B := (strictBox ht hn hr hs).filter (fun b=>¬IsCoprime (prin b) e)
  have hB (b : GZ) (hb : b∈B) := switch_A0_strictBox_pointwise ht hn ξ hr hs hx (Finset.mem_filter.mp hb).1
  have he' := selberg_big_squarefree he
  have hN := (mem_selbergBigLevel.mp he).2.trans hz2
  have hω := (squarefree_omega_log_le he'.1 he'.2).trans
    (div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one he'.1)) hN)
      (Real.log_nonneg (by norm_num)))
  have hM := principalNonunitMass_le ht hn hr1 ξ hr hs hx hz he
  calc
    _ ≤ ∑ b∈B,switchA0Max x*A b := Finset.sum_le_sum (fun b hb=>by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hB b hb).2 (hB b hb).1)
    _ = switchA0Max x*principalNonunitMass ht hn ξ hr hs x e := by
      change _=switchA0Max x*(∑ b∈B,A b)
      rw [Finset.mul_sum]
    _ ≤ _ := by
      have hK : 0≤20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ) := by
        have hL := Real.log_nonneg hx.le
        have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
        positivity
      have hh := hM.trans (mul_le_mul_of_nonneg_left hω hK)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzConductorGrouping HinzBilinearIdeal HinzTypeIILogSaving HinzConductorMultiplicity
open scoped Classical BigOperators

set_option maxHeartbeats 1100000 in
noncomputable def switchLinearCharSum (E : Finset GI) (A : GI→ℂ) {q : Ideal GI} (χ : Ch q) : ℂ :=
  ∑ b∈E,A b*χ (Ideal.Quotient.mk q b)

set_option maxHeartbeats 1100000 in
noncomputable def switchWeightedPrimitiveMean (S : Finset (Ideal GI)) (E : Finset GI) (A : GI→ℂ) : ℝ :=
  ∑ q∈S,(GoldenDirectSieve.weight 3 q/(GoldenDirectSieve.phi q:ℝ))*
    (∑ χ∈prim q,‖switchLinearCharSum E A χ‖)

set_option maxHeartbeats 1100000 in
theorem switch_primitives_weighted_L2_band {r s W H ρ : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) (hx : 1≤W*H) (hρ : 0≤ρ)
    (k : ℕ) (hP : (2:ℝ)^k≤Real.sqrt (W*H))
    (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥ ∧ GoldenDirectSieve.sf q ∧ (2:ℝ)^k≤normI q ∧
      normI q≤2*(2:ℝ)^k ∧ normI q≤W*H)
    (hWt : ∀ q∈S,(GoldenDirectSieve.weight 3 q)^2≤ρ*GoldenDirectSieve.weight 27 q)
    (E : Finset GI) (hE : E⊆strictBox ht hn hW hH) (A : GI→ℂ) :
    switchWeightedPrimitiveMean S E A≤
      Real.sqrt (ρ*4000000*(CΦ*(1+Real.log (W*H)))^27*(W*H)*(∑ b∈E,‖A b‖^2)) := by
  let x := W*H
  let P := (2:ℝ)^k
  let Q := (2:ℚ)^(k+1)
  let H0 := (CΦ*(1+Real.log x))^27
  let Wt (q : Ideal GI) := GoldenDirectSieve.weight 3 q
  let Φ (q : Ideal GI) : ℝ := GoldenDirectSieve.phi q
  let hNS (q : Ideal GI) (hq : q∈S) : q≠⊥ := (hS q hq).1
  have hQ : 1≤Q := one_le_pow₀ (by norm_num)
  have hPQ : (Q:ℝ)=2*P := by dsimp [Q,P]; push_cast; rw [pow_succ,mul_comm]
  have hN (q : Ideal GI) (hq : q∈S) : normI q≤(Q:ℝ) := hPQ.symm ▸ (hS q hq).2.2.2.1
  let F := switchPrimitiveFamily S hNS Q hQ hN
  let B : Support r s :=
    { I := ⊤
      hI := top_ne_bot
      S := E
      hmem := by simp
      X:=W
      Y:=H
      hx:=hW
      hy:=hH
      inside:=by
        intro b hb
        obtain ⟨hr,hbr,hs,hbs⟩ := (mem_strictBox ht hn hW hH).mp (hE hb)
        exact ⟨hr,hs,hbr.le,hbs.le⟩ }
  have hP0 : 0<P := by dsimp [P]; positivity
  have hK : sieveK F B ≤ 2000000*x := by
    have h₁ := sieveK_le F B rfl hP0.le hPQ.le hx (by change x≤12*x; nlinarith)
    have h₂ : P^2≤x := (Real.le_sqrt hP0.le (show 0≤x from zero_le_one.trans hx)).mp hP
    linarith
  let Z := S.sigma prim
  let w (p : (q:Ideal GI)×Ch q) := (Φ p.1)⁻¹
  let u (p : (q:Ideal GI)×Ch q) : ℂ := (Wt p.1:ℝ)
  let v (p : (q:Ideal GI)×Ch q) := switchLinearCharSum E A p.2
  let En := ∑ b∈E,‖A b‖^2
  have hNon (p : (q:Ideal GI)×Ch q) : 0≤w p := by dsimp [w,Φ]; positivity
  have hU : (∑ p∈Z,w p*‖u p‖^2)≤ρ*(2*P)*H0 := by
    have hrow (q : Ideal GI) (hq : q∈S) : (∑ χ∈prim q,(Φ q)⁻¹*‖(Wt q:ℂ)‖^2)≤
        ρ*(2*P)*(GoldenDirectSieve.weight 27 q/(Φ q)) := by
      have hφ : 0<Φ q := by dsimp [Φ]; exact_mod_cast GoldenDirectSieve.phi_pos (hNS q hq)
      have hCard : ((prim q).card:ℝ)≤Φ q := by dsimp [Φ]; exact_mod_cast switchPrimitive_card_le_phi (hNS q hq)
      have hφP : Φ q≤2*P := (switchPhi_le_norm (hNS q hq)).trans (hS q hq).2.2.2.1
      have hWq : 0≤Wt q := by dsimp [Wt,GoldenDirectSieve.weight]; positivity
      calc
        _ = (prim q).card*((Φ q)⁻¹*(Wt q)^2) := by simp [abs_of_nonneg hWq]
        _ ≤ (Wt q)^2 := by
          have h := mul_le_mul_of_nonneg_right hCard (mul_nonneg (inv_nonneg.mpr hφ.le) (sq_nonneg (Wt q)))
          exact h.trans_eq (by rw [←mul_assoc,mul_inv_cancel₀ hφ.ne',one_mul])
        _ ≤ ρ*GoldenDirectSieve.weight 27 q := hWt q hq
        _ ≤ _ := by
          have hh : GoldenDirectSieve.weight 27 q≤(2*P)*(GoldenDirectSieve.weight 27 q/Φ q) := by
            rw [←mul_div_assoc]
            apply (le_div_iff₀ hφ).mpr
            rw [mul_comm (GoldenDirectSieve.weight 27 q)]
            exact mul_le_mul_of_nonneg_right hφP (by unfold GoldenDirectSieve.weight; positivity)
          exact (mul_le_mul_of_nonneg_left hh hρ).trans_eq (by ring)
    have hSub : S⊆GoldenDirectSieve.sfBounded x := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨(mem_bounded (zero_le_one.trans hx)).mpr
        ⟨hNS q hq,(hS q hq).2.2.2.2⟩,(hS q hq).2.1⟩
    rw [Finset.sum_sigma S prim (fun p=>w p*‖u p‖^2)]
    calc
      _ ≤ ∑ q∈S,ρ*(2*P)*(GoldenDirectSieve.weight 27 q/(Φ q)) := Finset.sum_le_sum hrow
      _ = ρ*(2*P)*(∑ q∈S,GoldenDirectSieve.weight 27 q/(Φ q)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hSub
        (fun q _ _=>by dsimp [Φ,GoldenDirectSieve.weight]; positivity)).trans
        (sf_totient_color_log ht hn hr hx (m:=27) (by norm_num))) (by positivity)
  have hV : (∑ p∈Z,w p*‖v p‖^2)≤(2000000*x)*En/P := by
    have hF := ideal_linear F ht hn hr B A
    have hf (p : Index F) :
        (P*(HinzBilinearIdeal.phi F p.1)⁻¹)*‖∑ b∈B.S,A b*char F p b‖^2 ≤
          HinzBilinearIdeal.weight F p*‖∑ b∈B.S,A b*char F p b‖^2 := by
      have hs : P≤HinzBilinearIdeal.absNorm F p.1 := by
        rw [switchPrimitiveFamily_norm]
        exact (hS p.1 p.1.2).2.2.1
      unfold HinzBilinearIdeal.weight
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by unfold HinzBilinearIdeal.phi; positivity)) (sq_nonneg _)
    have hform : (∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*‖∑ b∈B.S,A b*char F p b‖^2)=
        ∑ p∈Z,w p*‖v p‖^2 := by
      rw [Finset.sum_sigma S prim (fun p=>w p*‖v p‖^2)]
      exact switchPrimitiveFamily_sum S hNS Q hQ hN
        (fun q ψ=>(Φ q)⁻¹*‖switchLinearCharSum E A ψ‖^2)
    rw [←hform]
    apply (le_div_iff₀ hP0).mpr
    calc
      _ = ∑ p : Index F,(P*(HinzBilinearIdeal.phi F p.1)⁻¹)*‖∑ b∈B.S,A b*char F p b‖^2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun p _=>by ring)
      _ ≤ _ := (Finset.sum_le_sum (fun p _=>hf p)).trans
        (hF.trans (mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg (fun b _=>sq_nonneg _))))
  have hCS := HinzBilinearAux.weighted_CS Z w (fun p _=>hNon p) u v hU hV
  have hEq : switchWeightedPrimitiveMean S E A = ∑ p∈Z,w p*‖u p‖*‖v p‖ := by
    rw [Finset.sum_sigma S prim (fun p=>w p*‖u p‖*‖v p‖)]
    unfold switchWeightedPrimitiveMean
    refine Finset.sum_congr rfl (fun q _=>?_ )
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ψ _=>?_ )
    have hWt0 : 0≤Wt q := by dsimp [Wt,GoldenDirectSieve.weight]; positivity
    dsimp only [w,u,v]
    rw [Complex.norm_of_nonneg hWt0]
    dsimp [Wt,Φ]
    ring
  rw [hEq]
  refine hCS.trans_eq ?_
  have hH : 0≤H0 := by
    have hL := Real.log_nonneg hx
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    dsimp [H0,CΦ,x]
    positivity
  rw [←Real.sqrt_mul (by positivity : 0≤ρ*(2*P)*H0)]
  congr 1
  field_simp [hP0.ne']
  ring


set_option maxHeartbeats 1100000 in
theorem switch_primitives_weighted_L2 {r s W H ρ : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) (hx : 1≤W*H) (hρ : 0≤ρ)
    (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥ ∧ GoldenDirectSieve.sf q ∧ normI q≤Real.sqrt (W*H))
    (hWt : ∀ q∈S,(GoldenDirectSieve.weight 3 q)^2≤ρ*GoldenDirectSieve.weight 27 q)
    (E : Finset GI) (hE : E⊆strictBox ht hn hW hH) (A : GI→ℂ) :
    switchWeightedPrimitiveMean S E A≤
      ((3+1/Real.log 2)*(1+Real.log (W*H)))*
        Real.sqrt (ρ*4000000*(CΦ*(1+Real.log (W*H)))^27*(W*H)*(∑ b∈E,‖A b‖^2)) := by
  let x := W*H
  let L := 1+Real.log x
  let f (q : Ideal GI) := (GoldenDirectSieve.weight 3 q/(GoldenDirectSieve.phi q:ℝ))*
    (∑ χ∈prim q,‖switchLinearCharSum E A χ‖)
  let D (i : ℕ) := S.filter (fun q=>HinzTypeIIShells.bin q=i)
  let C := Real.sqrt (ρ*4000000*(CΦ*L)^27*x*(∑ b∈E,‖A b‖^2))
  have hC : 0≤C := Real.sqrt_nonneg _
  have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr hx)
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hx
  have hCover (q : Ideal GI) (hq : q∈S) : HinzTypeIIShells.bin q∈Finset.range K := by
    have hh := HinzTypeIIShells.bin_spec (hS q hq).1
    apply Finset.mem_range.mpr
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      (hh.1.trans_lt (((hS q hq).2.2.trans hsqrt).trans_lt hK))
  have hBound (i : ℕ) : ∑ q∈D i,f q≤C := by
    by_cases h : (D i).Nonempty
    · obtain ⟨q,hq⟩ := h
      obtain ⟨hqS,hbin⟩ := Finset.mem_filter.mp hq
      have hp := (HinzTypeIIShells.bin_spec (hS q hqS).1).1
      rw [hbin] at hp
      have hi (d : Ideal GI) (hd : d∈D i) :
          d≠⊥ ∧ GoldenDirectSieve.sf d ∧ (2:ℝ)^i≤normI d ∧ normI d≤2*(2:ℝ)^i ∧ normI d≤x := by
        obtain ⟨hdS,hdBin⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd0,hds,hdN⟩ := hS d hdS
        obtain ⟨hlo,hhi⟩ := HinzTypeIIShells.bin_spec hd0
        rw [hdBin,pow_succ,mul_comm] at hhi
        rw [hdBin] at hlo
        exact ⟨hd0,hds,hlo,hhi.le,hdN.trans hsqrt⟩
      exact switch_primitives_weighted_L2_band ht hn hr hW hH hx hρ i (hp.trans (hS q hqS).2.2)
        (D i) hi (fun q hq=>hWt q (Finset.mem_filter.mp hq).1) E hE A
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
      exact hC
  change (∑ q∈S,f q)≤((3+1/Real.log 2)*L)*C
  rw [←Finset.sum_fiberwise_of_maps_to hCover f]
  calc
    _ ≤ ∑ _i∈Finset.range K,C := Finset.sum_le_sum (fun i _=>hBound i)
    _ = (K:ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith only [hK']) hC

set_option maxHeartbeats 1100000 in
theorem squared_switch_weight_le_27 (q : Ideal GI) :
    (GoldenDirectSieve.weight 3 q)^2≤GoldenDirectSieve.weight 27 q := by
  unfold GoldenDirectSieve.weight
  rw [←pow_mul,show GoldenDirectSieve.omegaI q*2 = 2*GoldenDirectSieve.omegaI q by omega, pow_mul]
  norm_num
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

set_option maxHeartbeats 1100000 in
theorem squared_switch_weight_truncation {L : ℝ} (hL : 0<L) (B : ℕ) {q : Ideal GI}
    (hq : L^B≤GoldenDirectSieve.weight 3 q) :
    (GoldenDirectSieve.weight 3 q)^2≤(L^B)⁻¹*GoldenDirectSieve.weight 27 q := by
  have hP := pow_pos hL B
  rw [←div_eq_inv_mul]
  apply (le_div_iff₀ hP).mpr
  calc
    _ ≤ (GoldenDirectSieve.weight 3 q)^2*GoldenDirectSieve.weight 3 q :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = _ := by
      unfold GoldenDirectSieve.weight
      rw [←pow_succ,←pow_mul,show GoldenDirectSieve.omegaI q*3=3*GoldenDirectSieve.omegaI q by omega,pow_mul]
      norm_num


end GoldbachDot.HinzSwitch

end
