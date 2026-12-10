import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCMixed
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure

open Finset ChowlaRMC ChowlaRUON KcThm26.CM KcThm26.CM.KSC Classical
noncomputable section
local instance (P : KcThm26.CM.KSC.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1400000 in
/-- Fix the shared divisor and the set of returning primes with specified memory lines.
The exact determinant fixes the second physical coordinate after the first is known. -/
theorem mixed_target_count (P : KcThm26.CM.KSC.SMP) (u : P.states) (S : Finset Vertex)
    (Q : Finset ℕ) (d : ℕ) (hY : 1 ≤ P.Y) (hs : 0 < P.s)
    (hprime : ∀ p ∈ Q, p.Prime) (hpc : ∀ p ∈ Q, ¬p ∣ u.val.2)
    (hS : ∀ v ∈ S, v ∈ P.states ∧ P.allowed u.val v ∧ KcThm26.CM.KSC.SMP.rawDet u.val v ∧ u.val.2.gcd v.2=d)
    (hdv : ∀ v ∈ S, ∀ p ∈ Q, p ∣ v.2/d)
    (hl : ∀ v ∈ S, ∀ v' ∈ S, ∀ p ∈ Q, line p v.1=line p v'.1) :
    let Z : ℝ := ∏ p ∈ Q,(p:ℝ)
    (S.card:ℝ) ≤ 4*10^12*P.Y/Z^2 + 4*10^12*(P.Y:ℝ)^(4/5:ℝ)/Z+1 := by
  intro Z
  have hZ : 0 < Z := Finset.prod_pos (fun p hp => by exact_mod_cast (hprime p hp).pos)
  obtain he | ⟨o,ho⟩ := S.eq_empty_or_nonempty
  · rw [he]; simp only [card_empty,Nat.cast_zero]; positivity
  let w := u.val.1
  let b := u.val.2/d
  let a (v : Vertex) := v.2/d
  let k (v : Vertex) : ℤ := (a v:ℤ)-(b:ℤ)
  let x (v : Vertex) : ℤ := coord w v.1
  let α := (d:ℝ)*rrel P.r w
  have hf := hS o ho
  have hb := (P.admissible_divisor u.property hf.2.1).1
  change u.val.2/(u.val.2.gcd o.2) ∈ P.divisors u.val.2 at hb
  rw [hf.2.2.2] at hb
  have hud : d ∣ u.val.2 := hf.2.2.2 ▸ Nat.gcd_dvd_left _ _
  have hbd : b*d=u.val.2 := Nat.div_mul_cancel hud
  have hb' : u.val.2/b=d := Nat.div_div_self hud (P.state_props u.property).2.1
  have hgood := (P.state_props u.property).2.2.2.2.1 b hb
  rw [hb'] at hgood
  have hg (l : ℕ) (hl : l ∈ Icc 1 ⌊(P.Y:ℝ)^((1:ℝ)/5)⌋₊) :
      (P.Y:ℝ)^(-(7:ℝ)/10) < distInt ((l:ℝ)*α) := by simpa only [α,mul_assoc] using hgood l hl
  obtain ⟨A,B,C,E,hmat,X,Y,hX,hY',hXY,hr⟩ := lattice_box P.Y hY α hg
  let F (v : Vertex) : Point := (A*k v+B*x v,C*k v+E*x v)
  have hw := (P.state_props u.property).1
  have htau (v : Vertex) (hv : v ∈ P.states) : P.s*tau P.r v.1 ∈ Set.Icc (1:ℝ) 16 :=
    P.wtau _ (P.state_props hv).2.2.1
  have hdata (v : Vertex) (hv : v ∈ S) : a v*d=v.2 ∧ det w v.1=(d:ℤ)*k v ∧
      |(F v).1| ≤ (X:ℤ) ∧ |(F v).2| ≤ (Y:ℤ) := by
    obtain ⟨hvs,ha,hrd,hgd⟩ := hS v hv
    have hvd : d ∣ v.2 := hgd ▸ Nat.gcd_dvd_right _ _
    have had : a v*d=v.2 := Nat.div_mul_cancel hvd
    have hdet : det w v.1=(d:ℤ)*k v := by
      change det w v.1=(v.2:ℤ)-(u.val.2:ℤ) at hrd
      rw [hrd,← had,← hbd]; dsimp only [k]; push_cast; ring
    have h₁ := mem_Icc.mp (mem_filter.mp ha.1).1
    have h₂ := mem_Icc.mp (mem_filter.mp ha.2.1).1
    rw [hgd] at h₁ h₂
    have hb₁ : (P.Y:ℝ) ≤ b ∧ (b:ℝ) ≤ 4*P.Y := by exact_mod_cast h₁
    have ha₁ : (P.Y:ℝ) ≤ a v ∧ (a v:ℝ) ≤ 4*P.Y := by exact_mod_cast h₂
    have hk : |(k v:ℝ)| ≤ 17280*(P.Y:ℝ) := by
      dsimp only [k]; push_cast; exact abs_le.mpr ⟨by linarith [hb₁.2,ha₁.1],by linarith [hb₁.1,ha₁.2]⟩
    have hτ := tau_ratio hw hs (htau _ u.property).1 (htau _ u.property).2 (htau v hvs).1 (htau v hvs).2
    have ht : (x v:ℝ)+(k v:ℝ)*α ∈ Set.Icc (1/16:ℝ) 16 := by
      change _ + (det w v.1:ℝ)*_ ∈ _ at hτ
      rw [hdet,Int.cast_mul,Int.cast_natCast] at hτ
      dsimp only [x,α,w]
      convert hτ using 2; ring
    exact ⟨had,hdet,hr _ _ hk ht.1 ht.2⟩
  have hi : Set.InjOn F (S : Set Vertex) := by
    intro v hv v' hv' heq
    have ha := LATOP_unimod_injective hmat (a₁ := (k v,x v)) (a₂ := (k v',x v')) heq
    have hk := congrArg Prod.fst ha
    have hx := congrArg Prod.snd ha
    change (a v:ℤ)-(b:ℤ)=(a v':ℤ)-(b:ℤ) at hk
    have hae : a v=a v' := by exact_mod_cast sub_left_injective hk
    have hdet := (hdata v hv).2.1.trans ((congrArg ((d:ℤ)*·) (congrArg Prod.fst ha)).trans (hdata v' hv').2.1.symm)
    exact Prod.ext (coord_injective hw hx hdet) (by rw [← (hdata v hv).1,← (hdata v' hv').1,hae])
  let M : ℤ := ∏ p ∈ Q,(p:ℤ)
  have hM : (M:ℝ)=Z := by dsimp [M,Z]; push_cast; rfl
  have hmod (v : Vertex) (hv : v∈S) : k v≡k o [ZMOD M] ∧ x v≡x o [ZMOD M] := by
    constructor
    · apply GoldbachAppendixC.returns_mod_product Q hprime
      intro p hp
      have hm (t : Vertex) (ht : t∈S) : (a t:ℤ)≡0 [ZMOD (p:ℤ)] := by
        apply Int.modEq_zero_iff_dvd.mpr; exact_mod_cast hdv t ht p hp
      exact ((hm v hv).trans (hm o ho).symm).sub_right _
    · apply GoldbachAppendixC.returns_mod_product Q hprime
      intro p hp
      let : Fact p.Prime := ⟨hprime p hp⟩
      have hdet := (line_eq_iff (P.state_props (hS o ho).1).1 (P.state_props (hS v hv).1).1).mp (hl o ho v hv p hp)
      have hd' (t : Vertex) (ht : t∈S) : p ∣ t.2 :=
        (hdv t ht p hp).trans (Nat.div_dvd_of_dvd ((hS t ht).2.2.2 ▸ Nat.gcd_dvd_right _ _))
      obtain ⟨n,hn⟩ := hd' o ho
      obtain ⟨n',hn'⟩ := hd' v hv
      apply Int.modEq_iff_dvd.mpr
      refine raw_coord_dvd (U₁ := n) (U₂ := n') hw (hpc p hp) ?_ ?_ hdet
      · have hh := (hS o ho).2.2.1
        change det w o.1=(o.2:ℤ)-(u.val.2:ℤ) at hh
        simpa only [hn,Nat.cast_mul] using hh
      · have hh := (hS v hv).2.2.1
        change det w v.1=(v.2:ℤ)-(u.val.2:ℤ) at hh
        simpa only [hn',Nat.cast_mul] using hh
  have hrct := GoldbachAppendixC.rectangle_card (S.image F) (X:ℝ) (Y:ℝ) (F o).1 (F o).2 M
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hM.symm ▸ hZ) (by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      have ⟨_,_,h₁,h₂⟩ := hdata v hv
      have ⟨hk,hx⟩ := hmod v hv
      exact ⟨⟨by exact_mod_cast h₁, (hk.mul_left A).add (hx.mul_left B)⟩,
        ⟨by exact_mod_cast h₂, (hk.mul_left C).add (hx.mul_left E)⟩⟩)
  rw [Finset.card_image_of_injOn hi,hM] at hrct
  apply hrct.trans
  have hyr : (1:ℝ) ≤ P.Y := by exact_mod_cast hY
  have hYle := hY'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hyr
    (by norm_num : (1:ℝ)/2 ≤ 4/5)) (by norm_num))
  have hXsum : (X:ℝ)+Y ≤ 2*10^12*(P.Y:ℝ)^(4/5:ℝ) := by linarith
  calc _ = 4*((X:ℝ)*Y)/Z^2 + 2*((X:ℝ)+Y)/Z+1 := by field_simp; ring
       _ ≤ _ := by
         apply add_le_add _ le_rfl
         apply add_le_add
         · apply div_le_div_of_nonneg_right _ (sq_nonneg Z); linarith only [hXY]
         · apply div_le_div_of_nonneg_right _ hZ.le; linarith only [hXsum]

set_option maxHeartbeats 1400000 in
/-- One tuple of matched returning lines and one shared divisor, summed over
all complementary products and all terminal memories. -/
theorem mixed_target_mass (P : KcThm26.CM.KSC.SMP) (u : P.states) (z : P.Memory)
    (S : Finset Vertex) (d : ℕ) (I : Finset ℕ) (p : ℕ → ℕ) (hI : I ⊆ P.Jp)
    (hi : I.Nonempty) (hc : (P.Jp\I).Nonempty) (hH : 4 ≤ P.H) (hJ : P.Jp.card=P.k)
    (hY : 1 ≤ P.Y) (hs : 0 < P.s)
    (hS : ∀ v ∈ S, v ∈ P.states ∧ P.allowed u.val v ∧ KcThm26.CM.KSC.SMP.rawDet u.val v ∧ u.val.2.gcd v.2=d)
    (hm : ∀ v ∈ S, P.returnIndices u.val z v=I ∧ ∀ i ∈ I, P.incomingFactor u.val v i=p i ∧ P.matchesLine u.val z v i) :
    ∑ v ∈ S,P.rowMass u.val z v ≤ 3^P.k*(10^13*(Real.exp (-P.firstScale)+(P.Y:ℝ)^(-(1/5):ℝ))) := by
  obtain hS₀ | ⟨o,ho⟩ := S.eq_empty_or_nonempty
  · rw [hS₀,Finset.sum_empty]; positivity
  let f := P.incomingFactor u.val o
  let Q := I.image f
  let Z := ∏ i ∈ I,f i
  let T (v : Vertex) := P.partProd u.val v (P.Jp\I)
  let a (v : Vertex) := KcThm26.CM.KSC.SMP.incoming u.val v
  have hact (v : Vertex) (hv : v ∈ S) := (P.allowed_arithmetic hH u.property (hS v hv).1 (hS v hv).2.1).1
  have hrel (v : Vertex) (hv : v ∈ S) (i : ℕ) (hj : i ∈ I) : P.incomingFactor u.val v i=f i :=
    ((hm v hv).2 i hj).1.trans ((hm o ho).2 i hj).1.symm
  have hfnow (v : Vertex) (hv : v∈S) : a v=T v*Z := by
    have hp : a v=∏ j∈P.Jp,P.incomingFactor u.val v j := (KcThm26.CM.KSC.factors_spec (hact v hv)).2
    rw [hp,← Finset.prod_sdiff hI]
    exact congrArg (T v*·) (Finset.prod_congr rfl (hrel v hv))
  have hfd (v : Vertex) (hv : v∈S) (i : ℕ) (hj : i∈I) : f i ∣ a v :=
    hrel v hv i hj ▸ KcThm26.CM.KSC.factor_dvd (hact v hv) (hI hj)
  have hq (q : ℕ) (hq : q∈Q) : q.Prime ∧ ¬q ∣ u.val.2 := by
    obtain ⟨i,hj,rfl⟩ := mem_image.mp hq
    have hpr := ((KcThm26.CM.KSC.factors_spec (hact o ho)).1 i (hI hj)).1
    have hcop := (P.allowed_arithmetic hH u.property (hS o ho).1 (hS o ho).2.1).2.2.1
    exact ⟨hpr,fun hp => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd (hfd o ho i hj) hp)⟩
  have hcoord := mixed_target_count P u S Q d hY hs (fun q hh => (hq q hh).1) (fun q hh => (hq q hh).2) hS (by
    intro v hv q hq'
    obtain ⟨i,hj,rfl⟩ := mem_image.mp hq'
    have h := hfd v hv i hj
    change f i ∣ v.2/(u.val.2.gcd v.2) at h
    simpa only [(hS v hv).2.2.2] using h) (by
    intro v hv v' hv' q hq'
    obtain ⟨i,hj,rfl⟩ := mem_image.mp hq'
    have hline (t : Vertex) (ht : t∈S) : P.atPrime z (f i)=some (line (f i) t.1) := by
      have h := ((hm t ht).2 i hj).2
      change P.atPrime z (P.incomingFactor u.val t i)=some (line (P.incomingFactor u.val t i) t.1) at h
      rwa [hrel t ht i hj] at h
    exact Option.some.inj ((hline v hv).symm.trans (hline v' hv')))
  have hzi : ∏ q ∈ Q,(q:ℝ) = (Z:ℝ) := by
    dsimp only [Q,Z]
    have hh : Set.InjOn f (I:Set ℕ) := (KcThm26.CM.KSC.factors_inj hH (hact o ho)).mono hI
    rw [Finset.prod_image hh,Nat.cast_prod]
  dsimp only at hcoord
  rw [hzi] at hcoord
  have hmark (v : Vertex) (hv : v∈S) (j) (hj : j∈P.Jp) : Real.exp P.firstScale ≤ (P.incomingFactor u.val v j:ℝ) :=
    (Real.exp_le_exp.mpr (P.firstScale_le hj)).trans ((KcThm26.CM.KSC.factors_spec (hact v hv)).1 j hj).2.2.1.le
  have hprodpos (v : Vertex) (hv : v∈S) (W : Finset ℕ) (hW : W ⊆ P.Jp) :
      0 < ∏ i ∈ W,P.incomingFactor u.val v i :=
    Finset.prod_pos (fun i hi => ((KcThm26.CM.KSC.factors_spec (hact v hv)).1 i (hW hi)).1.pos)
  have hZpos : 0 < Z := hprodpos o ho I hI
  have hZr : (0:ℝ) < Z := by exact_mod_cast hZpos
  have hYpos : (0:ℝ) < P.Y := by exact_mod_cast hY
  have hZlo : Real.exp P.firstScale ≤ (Z:ℝ) := by
    obtain ⟨j,hj⟩ := hi
    exact (hmark o ho j (hI hj)).trans (by exact_mod_cast Nat.le_of_dvd hZpos (Finset.dvd_prod_of_mem f hj))
  have hTlo (v : Vertex) (hv : v∈S) : Real.exp P.firstScale ≤ (T v:ℝ) := by
    obtain ⟨j,hj⟩ := hc
    have ht : P.incomingFactor u.val v j ≤ T v := Nat.le_of_dvd (hprodpos v hv _ Finset.sdiff_subset)
      (Finset.dvd_prod_of_mem _ hj)
    exact (hmark v hv j (mem_sdiff.mp hj).1).trans (by exact_mod_cast ht)
  have ha (v : Vertex) (hv : v∈S) : (P.Y:ℝ) ≤ a v ∧ (a v:ℝ) ≤ 4*P.Y := by
    exact_mod_cast mem_Icc.mp (mem_filter.mp (hS v hv).2.1.2.1).1
  have hwd (v : Vertex) (hv : v∈S) : P.rowMass u.val z v ≤ 3^P.k*((Z:ℝ)/P.Y) := by
    have h := P.basic_row_weight hH hJ u.property (hS v hv).1 (hS v hv).2.1 z
    change P.rowMass u.val z v ≤ _ at h
    rw [(hm v hv).1] at h
    apply h.trans
    change 3^P.k/(T v:ℝ) ≤ _
    have htpos := (Real.exp_pos P.firstScale).trans_le (hTlo v hv)
    have he : (a v:ℝ) = (T v:ℝ)*Z := by exact_mod_cast hfnow v hv
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← one_div,div_le_div_iff₀ htpos hYpos]; nlinarith only [he,(ha v hv).1]
  have hZE : 1/(Z:ℝ) ≤ Real.exp (-P.firstScale) := by
    rw [Real.exp_neg,← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hZlo
  have hZY : (Z:ℝ)/P.Y ≤ 4*Real.exp (-P.firstScale) := by
    have hh := mul_le_mul_of_nonneg_right (hTlo o ho) hZr.le
    have he : (a o:ℝ)=(T o:ℝ)*Z := by exact_mod_cast hfnow o ho
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ hYpos (Real.exp_pos _)]
    nlinarith only [hh,he,(ha o ho).2]
  have hy4 : (P.Y:ℝ)^(4/5:ℝ) / P.Y = (P.Y:ℝ)^(-(1/5):ℝ) := by
    rw [← Real.rpow_sub_one hYpos.ne']; norm_num
  have hsum := sum_le_sum hwd
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  apply hsum.trans
  calc _ = 3^P.k*((S.card:ℝ)*((Z:ℝ)/P.Y)) := by ring
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         apply (mul_le_mul_of_nonneg_right hcoord (by positivity : 0 ≤ (Z:ℝ)/P.Y)).trans
         have he : (4*10^12*(P.Y:ℝ)/(Z:ℝ)^2 + 4*10^12*(P.Y:ℝ)^(4/5:ℝ)/Z + 1)*((Z:ℝ)/P.Y) =
             4*10^12*(1/(Z:ℝ)) + 4*10^12*((P.Y:ℝ)^(4/5:ℝ)/P.Y)+(Z:ℝ)/P.Y := by field_simp
         rw [he,hy4]
         linarith [Real.exp_pos (-P.firstScale), Real.rpow_nonneg hYpos.le (-(1/5):ℝ)]

end
end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
