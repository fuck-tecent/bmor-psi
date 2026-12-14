import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series17
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series39
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series40
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series50
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series51
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series57
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Adapted for this bundle from SuperPolyChar2.Part63S94Ch1CornerRows. See entry for licenses and changes.
section Part63S94Ch1CornerRows
namespace SuperPolyChar2.Part63
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite59x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite59x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem corner_conv_monic_congr {a a' b b' : K[X]→ℤ} {F : K[X]} (fm : F.Monic)
    (ha : ∀ D, D.Monic → a D=a' D) (hb : ∀ D,D.Monic → b D=b' D) :
    Part53AdditiveVaughanArithmetic.convolution a b F = Part53AdditiveVaughanArithmetic.convolution a' b' F := by
  unfold Part53AdditiveVaughanArithmetic.convolution
  apply sum_congr rfl
  intro D hD
  obtain ⟨dm,G,he⟩ := (mem_monicDivisorsK fm.ne_zero).mp hD
  have gm : G.Monic := dm.of_mul_monic_left (he ▸ fm)
  have hEq : F/ₘ D=G := by rw [he,mul_divByMonic_cancel_left _ dm]
  rw [hEq,ha D dm,hb G gm]

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem corner_mobius_HB {F : K[X]} (fm : F.Monic) (fp : 0< F.natDegree) :
    muK F = -(Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution (cutWeight (F.natDegree/2) muK)
      (cutWeight (F.natDegree/2) muK)) (fun _ => 1) F) := by
  let n := F.natDegree
  let m (G : K[X]) := cutWeight (n/2) muK G
  let w (G : K[X]) := muK G-m G
  let I : K[X]→ℤ := fun _ => 1
  have hz (P : K[X]) (pm : P.Monic) (hp : P.natDegree≤ n) : Part53AdditiveVaughanArithmetic.convolution w w P=0 := by
    unfold Part53AdditiveVaughanArithmetic.convolution
    apply sum_eq_zero
    intro D hD
    obtain ⟨dm,G,hP⟩ := (mem_monicDivisorsK pm.ne_zero).mp hD
    have gm := dm.of_mul_monic_left (hP ▸ pm)
    have he : P/ₘ D=G := by rw [hP,mul_divByMonic_cancel_left _ dm]
    have hdeg : D.natDegree+G.natDegree≤ n := by
      rw [←dm.natDegree_mul gm,←hP]
      exact hp
    rw [he]
    by_cases hD : D.natDegree≤ n/2
    · have hwD : w D=0 := by simp [w,m,cutWeight,hD]
      rw [hwD,zero_mul]
    · have hG : G.natDegree≤ n/2 := by omega
      have hwG : w G=0 := by simp [w,m,cutWeight,hG]
      rw [hwG,mul_zero]
  have hz' : Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution w w) I F = 0 := by
    unfold Part53AdditiveVaughanArithmetic.convolution
    apply sum_eq_zero
    intro P hP
    obtain ⟨pm,pd⟩ := (mem_monicDivisorsK fm.ne_zero).mp hP
    change Part53AdditiveVaughanArithmetic.convolution w w P * I (F /ₘ P) = 0
    rw [hz P pm (natDegree_le_of_dvd pd fm.ne_zero),zero_mul]
  have hwI (D : K[X]) (dm : D.Monic) :
      Part53AdditiveVaughanArithmetic.convolution w I D = unitWeight D - Part53AdditiveVaughanArithmetic.convolution m I D := by
    rw [show w = fun P => muK P-m P from rfl,convolution_sub_left, convolution_mobius_one dm]
  have hx : Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution w w) I F =
      w F - Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution w m) I F := by
    rw [convolution_assoc w w I fm,corner_conv_monic_congr fm (fun _ _ => rfl) hwI,
      convolution_sub_right,convolution_comm w unitWeight fm,convolution_unit_left w fm,
      ←convolution_assoc w m I fm]
  have hmi : Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution muK m) I F = m F := by
    rw [corner_conv_monic_congr fm (fun D dm => convolution_comm muK m dm) (fun _ _ => rfl),
      convolution_assoc m muK I fm,corner_conv_monic_congr fm (fun _ _ => rfl)
        (fun D dm => convolution_mobius_one dm),convolution_comm m unitWeight fm,convolution_unit_left m fm]
  have hy : Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution w m) I F = m F-Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution m m) I F := by
    rw [corner_conv_monic_congr fm
      (fun D _ => convolution_sub_left muK m m D) (fun _ _ => rfl), convolution_sub_left,hmi]
  rw [hx,hy] at hz'
  have h0 : m F=0 := by
    dsimp only [m,cutWeight,n]
    rw [ite_eq_right (show ¬F.natDegree ≤ F.natDegree / 2 by omega)]
  change muK F-m F-(m F-Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution m m) I F)=0 at hz'
  rw [h0] at hz'
  linarith

set_option maxHeartbeats 4000000 in
theorem cornerMobiusRow_HB (h : K[X]) {E : K[X]} (em : E.Monic) (B : AdjoinRoot E)
    {i : ℕ} (hi : 0 < i) :
    let m := cutWeight (i/2) (muK (K:=K))
    let g (D : K[X]) := if IsCoprime D h then cornerInversePhase em B D else 0
    cornerMobiusRow h em B i =
      -(∑ u ∈ range (i+1), ∑ Z ∈ monics K (i-u),
        ∑ a ∈ range (u+1), ∑ P ∈ monics K a, ∑ Q ∈ monics K (u-a),
          (m P:ℝ)*(m Q:ℝ)*g ((P*Q)*Z)) := by
  let m := cutWeight (i/2) (muK (K:=K))
  let g (D : K[X]) := if IsCoprime D h then cornerInversePhase em B D else 0
  let I : K[X]→ℤ := fun _ => 1
  have hA : cornerMobiusRow h em B i = ∑ D ∈ monics K i,(muK D:ℝ)*g D := by
    unfold cornerMobiusRow
    exact sum_congr rfl fun D _ => by
      by_cases hc : IsCoprime D h <;> simp [g,hc]
  change _ = -(∑ u ∈ range (i+1), ∑ Z ∈ monics K (i-u),
    ∑ a ∈ range (u+1), ∑ P ∈ monics K a, ∑ Q ∈ monics K (u-a), (m P:ℝ)*(m Q:ℝ)*g ((P*Q)*Z))
  rw [hA]
  have hHB (D : K[X]) (hD : D∈ monics K i) : muK D=-(Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution m m) I D) := by
    obtain ⟨dm,dd⟩ := mem_monic_layer.mp hD
    simpa only [m,I,dd] using corner_mobius_HB dm (dd.symm ▸ hi)
  have hSumHB : (∑ D∈ monics K i,(muK D:ℝ)*g D) =
      -(∑ D∈ monics K i,(Part53AdditiveVaughanArithmetic.convolution
        (Part53AdditiveVaughanArithmetic.convolution m m) I D:ℝ)*g D) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun D hD => by rw [hHB D hD,Int.cast_neg,neg_mul]
  rw [hSumHB,phase_layer_convolution (Part53AdditiveVaughanArithmetic.convolution m m) I g]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro Z _
  simpa only [I,Int.cast_one,mul_one] using phase_layer_convolution m m (fun R => g (R*Z)) u

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part36b1b Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite59x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite59x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem corner_cofactor_congruence {E D C h : K[X]}
    (cm : C.Monic) (ch : C∣h) (ce : IsCoprime C E) (de : IsCoprime D E) (V : K[X]) :
    E∣(D*C)*V+h ↔ AdjoinRoot.mk E V =
      AdjoinRoot.mk E (h/ₘ C)*(↑((Part46l5.unit_mk_iff E D).mpr de).unit⁻¹ : AdjoinRoot E) := by
  let u := ((Part46l5.unit_mk_iff E D).mpr de).unit
  let a := AdjoinRoot.mk E (h/ₘ C)
  have hF : C*(h/ₘ C)=h := by
    have g := modByMonic_add_div h C
    rw [(modByMonic_eq_zero_iff_dvd cm).mpr ch,zero_add] at g
    exact g
  rw [show (D*C)*V+h = C*(D*V+h/ₘ C) by nth_rw 1 [←hF]; ring]
  rw [show E∣C*(D*V+h/ₘ C) ↔ E∣D*V+h/ₘ C from
    ⟨ce.symm.dvd_of_dvd_mul_left,fun e => dvd_mul_of_dvd_right e C⟩]
  rw [←sub_zero (D*V+h/ₘ C),←AdjoinRoot.mk_eq_mk,map_zero,map_add,map_mul]
  change (u:AdjoinRoot E)*AdjoinRoot.mk E V+a=0 ↔ AdjoinRoot.mk E V=a*(↑u⁻¹:AdjoinRoot E)
  have ha2 : a+a=0 := by
    dsimp only [a]
    rw [←map_add,CharTwo.add_self_eq_zero (h/ₘ C),map_zero]
  constructor
  · intro he
    have hh : (u:AdjoinRoot E)*AdjoinRoot.mk E V=a := by linear_combination he-ha2
    calc
      AdjoinRoot.mk E V = (↑u⁻¹:AdjoinRoot E)*((u:AdjoinRoot E)*AdjoinRoot.mk E V) := by
        rw [←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
      _ = a*(↑u⁻¹:AdjoinRoot E) := by rw [hh,mul_comm]
  · intro he
    rw [he, mul_left_comm (u:AdjoinRoot E) a,←Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    exact ha2

set_option maxHeartbeats 4000000 in
theorem corner_physical_cofactor_count {n : ℕ} {E D C h : K[X]}
    (dm : D.Monic) (cm : C.Monic) (ch : C∣h) (ce : IsCoprime C E) (de : IsCoprime D E)
    (hn : (D*C).natDegree≤ n) :
    (compactCRTLayer n (D*C) E h).card =
      ((univ : Finset (MonicDegK K (n-(D*C).natDegree))).filter (fun V =>
        AdjoinRoot.mk E V.val =
          AdjoinRoot.mk E (h/ₘ C)*(↑((Part46l5.unit_mk_iff E D).mpr de).unit⁻¹ : AdjoinRoot E))).card := by
  let A := D*C
  let s := n-A.natDegree
  have am : A.Monic := dm.mul cm
  have ha : A.natDegree≤ n := hn
  symm
  refine card_bij (fun V _ => (⟨A*V.val,am.mul V.property.1,by
    rw [am.natDegree_mul V.property.1,V.property.2]
    change A.natDegree+(n-A.natDegree)=n
    omega⟩ : MonicDegK K n)) ?_ ?_ ?_
  · intro V hv
    refine mem_compactCRTLayer.mpr ⟨dvd_mul_right .., ?_⟩
    exact (corner_cofactor_congruence cm ch ce de V.val).mpr (mem_filter.mp hv).2
  · intro V _ W _ he
    have e := congrArg Subtype.val he
    exact Subtype.ext (mul_left_cancel₀ am.ne_zero e)
  · rintro F hF
    obtain ⟨hd,hE⟩ := mem_compactCRTLayer.mp hF
    obtain ⟨V,hV⟩ := hd
    have hm : V.Monic := am.of_mul_monic_left (hV ▸ F.property.1)
    have hdg := F.property.2
    rw [hV,am.natDegree_mul hm] at hdg
    have he : V.natDegree=s := by dsimp only [s]; omega
    let W : MonicDegK K s := ⟨V,hm,he⟩
    refine ⟨W,mem_filter.mpr ⟨mem_univ _,?_⟩,Subtype.ext hV.symm⟩
    exact (corner_cofactor_congruence cm ch ce de V).mp (hV ▸ hE)

set_option maxHeartbeats 4000000 in
theorem corner_physical_nonzero_modes {n : ℕ} {E D C h : K[X]}
    (em : E.Monic) (dm : D.Monic) (cm : C.Monic) (ch : C∣h) (ce : IsCoprime C E)
    (de : IsCoprime D E) (hn : (D*C).natDegree≤ n)
    (hs : n-(D*C).natDegree < E.natDegree) :
    let s := n-(D*C).natDegree
    let b := E.natDegree-s
    ((compactCRTLayer n (D*C) E h).card:ℝ)-((qK K:ℝ)^b)⁻¹ =
      ((qK K:ℝ)^b)⁻¹ *
      ∑ η ∈ (univ : Finset (degreeLT K b)).erase 0,
        evenPrimePhase em (-(AdjoinRoot.mk E (η.val*X^s))) *
          cornerInversePhase em (AdjoinRoot.mk E (η.val*(h/ₘ C))) D := by
  let s := n-(D*C).natDegree
  let b := E.natDegree-s
  let u : AdjoinRoot E := AdjoinRoot.mk E (h/ₘ C) *
    (↑((Part46l5.unit_mk_iff E D).mpr de).unit⁻¹ : AdjoinRoot E)
  let g (η : degreeLT K b) := evenPrimePhase em (-(AdjoinRoot.mk E (η.val*X^s))) *
    cornerInversePhase em (AdjoinRoot.mk E (η.val*(h/ₘ C))) D
  have hq := qK_cast_pos (K:=K)
  dsimp only
  change ((compactCRTLayer n (D*C) E h).card:ℝ)-((qK K:ℝ)^b)⁻¹ =
    ((qK K:ℝ)^b)⁻¹ * ∑ η ∈ (univ : Finset (degreeLT K b)).erase 0,g η
  rw [corner_physical_cofactor_count dm cm ch ce de hn,corner_short_monic_card em u hs,
    Real.rpow_neg hq.le,Real.rpow_natCast]
  have hterm (η : degreeLT K b) : cornerBoxChar em (u-AdjoinRoot.mk E (X^s)) b η=g η := by
    unfold g cornerInversePhase
    rw [dite_eq_left de,←even_laurent_phase_add]
    change evenPrimePhase em (AdjoinRoot.mk E η.val*(u-AdjoinRoot.mk E (X^s))) =
      evenPrimePhase em (-(AdjoinRoot.mk E (η.val*X^s)) +
        AdjoinRoot.mk E (η.val*(h/ₘ C))*(↑((Part46l5.unit_mk_iff E D).mpr de).unit⁻¹ : AdjoinRoot E))
    congr 1
    dsimp only [u]
    rw [map_mul,map_mul]
    ring
  change ((qK K:ℝ)^b)⁻¹ * (∑ η : degreeLT K b, cornerBoxChar em (u-AdjoinRoot.mk E (X^s)) b η) -
    ((qK K:ℝ)^b)⁻¹ = ((qK K:ℝ)^b)⁻¹ * ∑ η ∈ (univ : Finset (degreeLT K b)).erase 0, g η
  rw [sum_congr rfl (fun η _ => hterm η)]
  have hz : g 0=1 := by
    simp only [g,Submodule.coe_zero,zero_mul,map_zero,neg_zero,cornerInversePhase,dite_eq_left de]
    simp [evenPrimePhase,evenResidueBit]
  rw [←sum_erase_add _ g (mem_univ (0:degreeLT K b)),hz]
  ring

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part36b1b Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite59x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem corner_inverse_twist_gcd_le {E a W b : K[X]} (em : E.Monic) (hw : IsCoprime W E)
    (hb : AdjoinRoot.mk E b = AdjoinRoot.mk E a *
        (↑((Part46l5.unit_mk_iff E W).mpr hw).unit⁻¹ : AdjoinRoot E)) :
    (gcd E b).natDegree ≤ (gcd E a).natDegree := by
  let U := ((Part46l5.unit_mk_iff E W).mpr hw).unit
  have he : AdjoinRoot.mk E (b*W)=AdjoinRoot.mk E a := by
    rw [map_mul,hb]
    change AdjoinRoot.mk E a*(↑U⁻¹ : AdjoinRoot E)*AdjoinRoot.mk E W=_
    rw [←((Part46l5.unit_mk_iff E W).mpr hw).unit_spec,mul_assoc,←Units.val_mul,inv_mul_cancel,
      Units.val_one,mul_one]
  have hd := AdjoinRoot.mk_eq_mk.mp he
  have gD : gcd E b ∣ a := by
    have hh₁ : gcd E b ∣ b*W := (gcd_dvd_right E b).trans (dvd_mul_right ..)
    have hh₂ : gcd E b ∣ b*W-a := (gcd_dvd_left ..).trans hd
    simpa using dvd_sub hh₁ hh₂
  exact natDegree_le_of_dvd (dvd_gcd (gcd_dvd_left ..) gD)
    (ne_zero_of_dvd_ne_zero em.ne_zero (gcd_dvd_left ..))

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem corner_factor_sum {C : K[X]} (cm : C.Monic) {s : ℕ} (hd : C.natDegree ≤ s)
    (f : K[X]→ℝ) :
    (∑ D∈ monics K s, if C∣D then f D else 0) = ∑ V∈ monics K (s-C.natDegree),f (C*V) := by
  rw [←sum_filter]
  symm
  refine sum_bij (fun V _ => C*V) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro V hv
    obtain ⟨vm,vd⟩ := mem_monic_layer.mp hv
    exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨cm.mul vm,by rw [cm.natDegree_mul vm,vd];omega⟩,
      dvd_mul_right ..⟩
  · intro V _ W _ e
    exact mul_left_cancel₀ cm.ne_zero e
  · intro D hd'
    obtain ⟨hd',V,rfl⟩ := mem_filter.mp hd'
    obtain ⟨dm,dd⟩ := mem_monic_layer.mp hd'
    have vm := cm.of_mul_monic_left dm
    exact ⟨V,mem_monic_layer.mpr ⟨vm,by rw [cm.natDegree_mul vm] at dd;omega⟩,rfl⟩

set_option maxHeartbeats 4000000 in
theorem corner_inverseBox_twisted_bound {E : K[X]} (em : E.Monic) (es : Squarefree E)
    [Fintype (AdjoinRoot E)ˣ] (a : K[X]) {C : K[X]} (ce : IsCoprime C E) (s : ℕ) :
    |cornerInverseBox em (AdjoinRoot.mk E a*(↑((Part46l5.unit_mk_iff E C).mpr ce).unit⁻¹ : AdjoinRoot E)) s| ≤
      (qK K:ℝ)^(s-E.natDegree) *
      ((2:ℝ)^(normalizedFactors E).toFinset.card*Real.sqrt ((qK K:ℝ)^E.natDegree)*
        Real.sqrt ((qK K:ℝ)^(gcd E a).natDegree)) := by
  let β := AdjoinRoot.mk E a*(↑((Part46l5.unit_mk_iff E C).mpr ce).unit⁻¹ : AdjoinRoot E)
  obtain ⟨r,hr⟩ := AdjoinRoot.mk_surjective β
  change |cornerInverseBox em β s| ≤ _
  rw [←hr]
  apply (corner_inverseBox_squarefree_bound em es r s).trans
  have hg := corner_inverse_twist_gcd_le em ce hr
  have hq : 1≤(qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  gcongr

set_option maxHeartbeats 4000000 in
theorem corner_case1_free_row {E : K[X]} (em : E.Monic) (es : Squarefree E)
    [Fintype (AdjoinRoot E)ˣ] {h : K[X]} (hh : h≠0) (heh : IsCoprime E h)
    (a U : K[X]) (s : ℕ) :
    |∑ Z∈ monics K s, if IsCoprime h (U*Z) then cornerInversePhase em (AdjoinRoot.mk E a) (U*Z) else 0| ≤
      ((monicDivisorsK h).card:ℝ)*(qK K:ℝ)^(s-E.natDegree) *
      ((2:ℝ)^(normalizedFactors E).toFinset.card*Real.sqrt ((qK K:ℝ)^E.natDegree)*
        Real.sqrt ((qK K:ℝ)^(gcd E a).natDegree)) := by
  let q : ℝ := qK K
  let M := monicDivisorsK h
  let L := (2:ℝ)^(normalizedFactors E).toFinset.card*Real.sqrt (q^E.natDegree)*
        Real.sqrt (q^(gcd E a).natDegree)
  let f (Z : K[X]) := cornerInversePhase em (AdjoinRoot.mk E a) (U*Z)
  have hq : 1≤ q := by dsimp only [q]; linarith [qK_cast_ge_two (K:=K)]
  have hL : 0≤ L := by dsimp only [L]; positivity
  change |∑ Z∈ monics K s, if IsCoprime h (U*Z) then f Z else 0| ≤ (M.card:ℝ)*q^(s-E.natDegree)*L
  by_cases hup : IsCoprime h U
  · have e : (∑ Z∈ monics K s, if IsCoprime h (U*Z) then f Z else 0) =
      ∑ R∈ M, (muK R:ℝ) * ∑ Z∈ monics K s,if R∣Z then f Z else 0 := by
      calc
        _ = ∑ Z∈ monics K s, (if IsCoprime h Z then (1:ℝ) else 0)*f Z := by
          apply sum_congr rfl
          intro Z _
          rw [IsCoprime.mul_right_iff]
          by_cases hz : IsCoprime h Z <;> simp [hup,hz]
        _ = _ := by
          simp_rw [compactLow_unit_expand hh,sum_mul]
          rw [sum_comm]
          apply sum_congr rfl
          intro R _
          rw [mul_sum]
          exact sum_congr rfl fun Z _ => by by_cases hz : R∣Z <;> simp [hz]
    rw [e]
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (g:=fun R => q^(s-E.natDegree)*L) (fun R hr => ?_)).trans_eq ?_
    · obtain ⟨rm,rh⟩ := (mem_monicDivisorsK hh).mp hr
      have re : IsCoprime R E := (heh.of_isCoprime_of_dvd_right rh).symm
      have hμ : |(muK R:ℝ)|≤1 := by exact_mod_cast abs_muK_le_one R
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) hμ).trans
      by_cases hd : R.natDegree ≤ s
      · rw [corner_factor_sum rm hd f]
        by_cases ue : IsCoprime U E
        · have ce : IsCoprime (U*R) E := ue.mul_left re
          have hef (V : K[X]) : f (R*V) = cornerInversePhase em
              (AdjoinRoot.mk E a*(↑((Part46l5.unit_mk_iff E (U*R)).mpr ce).unit⁻¹ : AdjoinRoot E)) V := by
            dsimp only [f]
            rw [←mul_assoc,corner_inverse_mul em _ ce]
          simp_rw [hef]
          refine (corner_inverseBox_twisted_bound em es a ce (s-R.natDegree)).trans ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (Nat.sub_le_sub_right (Nat.sub_le ..) _)) hL
        · have hz : (∑ V∈ monics K (s-R.natDegree), f (R*V))=0 := by
            apply sum_eq_zero
            intro V _
            unfold f cornerInversePhase
            exact dite_eq_right (fun h => ue (IsCoprime.mul_left_iff.mp h).1)
          rw [hz,abs_zero]
          positivity
      · have hz : (∑ Z∈ monics K s,if R∣Z then f Z else 0)=0 := by
          apply sum_eq_zero
          intro Z hz
          have hm := mem_monic_layer.mp hz
          rw [ite_eq_right (fun hh => hd (hm.2 ▸ natDegree_le_of_dvd hh hm.1.ne_zero))]
        rw [hz,abs_zero]
        positivity
    · rw [sum_const,nsmul_eq_mul,mul_assoc]
  · have hz : (∑ Z∈ monics K s, if IsCoprime h (U*Z) then f Z else 0)=0 := by
      apply sum_eq_zero
      intro Z _
      rw [ite_eq_right (fun h => hup (IsCoprime.mul_right_iff.mp h).1)]
    rw [hz,abs_zero]
    positivity

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part36b1b Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite59x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite59x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
def cornerModuli (h : K[X]) (j : ℕ) :=
  (monics K j).filter (fun E => Squarefree E ∧ IsCoprime E h)

set_option maxHeartbeats 4000000 in
def cornerModeRow (E η h C : K[X]) (i s : ℕ) : ℝ :=
  if em : E.Monic then (muK E:ℝ)*evenPrimePhase em (-(AdjoinRoot.mk E (η*X^s))) *
    cornerMobiusRow h em (AdjoinRoot.mk E (η*(h/ₘ C))) i else 0

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
def cornerCountDiff (h C : K[X]) (n i j : ℕ) : ℝ :=
  let b := j-(n-i-C.natDegree)
  ∑ E ∈ monics K j, ∑ D ∈ monics K i,
    if IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E then
      (muK D:ℝ)*(muK E:ℝ)*(((compactCRTLayer n (D*C) E h).card:ℝ)-((qK K:ℝ)^b)⁻¹)
    else 0

set_option maxHeartbeats 4000000 in
theorem corner_countDiff_fourier {h C : K[X]} (cm : C.Monic) (ch : C∣h)
    {n i j : ℕ} (room : i+C.natDegree ≤ n) (cross : n < i+C.natDegree+j) :
    let s := n-i-C.natDegree
    let b := j-s
    cornerCountDiff h C n i j = ((qK K:ℝ)^b)⁻¹ *
      ∑ η ∈ (univ : Finset (degreeLT K b)).erase 0,
        ∑ E∈ cornerModuli h j,cornerModeRow E η.val h C i s := by
  let s := n-i-C.natDegree
  let b := j-s
  change _ = ((qK K:ℝ)^b)⁻¹ *
    ∑ η ∈ (univ : Finset (degreeLT K b)).erase 0,∑ E∈ cornerModuli h j,cornerModeRow E η.val h C i s
  rw [sum_comm, mul_sum]
  simp only [cornerCountDiff,cornerModuli,sum_filter]
  apply sum_congr rfl
  intro E hE
  obtain ⟨em,ed⟩ := mem_monic_layer.mp hE
  by_cases hp : Squarefree E ∧ IsCoprime E h
  · rw [ite_eq_left hp,mul_sum]
    simp only [cornerModeRow,dite_eq_left em,cornerMobiusRow]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro D hD
    obtain ⟨dm,dd⟩ := mem_monic_layer.mp hD
    by_cases hc : IsCoprime D h ∧ IsCoprime D E
    · rw [ite_eq_left ⟨hc.1,hp.2,hc.2⟩]
      have ce : IsCoprime C E := (hp.2.of_isCoprime_of_dvd_right ch).symm
      have hdC : (D*C).natDegree=i+C.natDegree := by rw [dm.natDegree_mul cm,dd]
      have hsn : n-(D*C).natDegree=s := by rw [hdC]; dsimp [s]; omega
      have hsj : n-(D*C).natDegree< E.natDegree := by rw [hsn,ed]; dsimp [s]; omega
      have M := corner_physical_nonzero_modes em dm cm ch ce hc.2 (hdC.symm ▸ room) hsj
      dsimp only at M
      rw [hsn,ed] at M
      rw [M]
      simp only [ite_eq_left hc.1, mul_sum]
      apply sum_congr rfl
      intro η _
      ring
    · have hn : ¬(IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E) :=
        fun H => hc ⟨H.1,H.2.2⟩
      rw [ite_eq_right hn]
      by_cases Hd : IsCoprime D h
      · have He : ¬IsCoprime D E := fun He => hc ⟨Hd,He⟩
        simp [Hd,cornerInversePhase,He]
      · simp [Hd]
  · rw [ite_eq_right hp]
    by_cases eh : IsCoprime E h
    · have ne : ¬Squarefree E := fun es => hp ⟨es,eh⟩
      simp [muK_of_not_squarefree ne]
    · simp [eh]

set_option maxHeartbeats 4000000 in
theorem corner_modeRow_abs_le {E η h C : K[X]} (em : E.Monic) (i s : ℕ) :
    |cornerModeRow E η h C i s| ≤
      |cornerMobiusRow h em (AdjoinRoot.mk E (η*(h/ₘ C))) i| := by
  rw [cornerModeRow,dite_eq_left em,abs_mul,abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  have hm : |(muK E:ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one E
  have hψ : |evenPrimePhase em (-(AdjoinRoot.mk E (η*X^s)))| ≤ 1 := by
    change |if evenResidueBit em (-(AdjoinRoot.mk E (η*X^s)))=0 then (1:ℝ) else -1| ≤ 1
    split <;> norm_num
  calc
    _ ≤ 1*|evenPrimePhase em (-(AdjoinRoot.mk E (η*X^s)))| :=
      mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ ≤ 1 := by rwa [one_mul]

set_option maxHeartbeats 4000000 in
theorem corner_countDiff_abs_le {h C : K[X]} (cm : C.Monic) (ch : C∣h)
    {n i j : ℕ} (room : i+C.natDegree ≤ n) (cross : n < i+C.natDegree+j)
    {L : ℝ} (hL : 0 ≤ L)
    (hrow : ∀ η : K[X], η≠0 → η.natDegree < j-(n-i-C.natDegree) →
      (∑ E∈ cornerModuli h j,
        |if em : E.Monic then cornerMobiusRow h em (AdjoinRoot.mk E (η*(h/ₘ C))) i else 0|) ≤ L) :
    |cornerCountDiff h C n i j| ≤ L := by
  let b := j-(n-i-C.natDegree)
  let A := (univ : Finset (degreeLT K b)).erase 0
  let q : ℝ := qK K
  let g (η : degreeLT K b) := ∑ E∈ cornerModuli h j,cornerModeRow E η.val h C i (n-i-C.natDegree)
  have qb : 0< q^b := pow_pos (qK_cast_pos (K:=K)) _
  have B : ((A.card:ℕ):ℝ) ≤ q^b := by
    have H := Finset.card_le_card (erase_subset (0:degreeLT K b) univ)
    rw [card_univ,card_degreeLTK] at H
    dsimp only [q]
    exact_mod_cast H
  have H (η : degreeLT K b) (he : η∈ A) : |g η| ≤ L := by
    have hn : η.val≠0 := by
      intro hz
      exact (mem_erase.mp he).1 (Subtype.ext hz)
    have hd := mem_degreeLT.mp η.property
    rw [degree_eq_natDegree hn] at hd
    have hd' : η.val.natDegree< b := by exact_mod_cast hd
    dsimp only [g]
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (fun E hE => ?_)).trans (hrow η.val hn hd')
    obtain ⟨hE,_⟩ := mem_filter.mp hE
    have em := (mem_monic_layer.mp hE).1
    rw [dite_eq_left em]
    exact corner_modeRow_abs_le em i _
  have eq := corner_countDiff_fourier cm ch room cross
  dsimp only at eq
  change _ = (q^b)⁻¹ *∑ η∈ A,g η at eq
  rw [eq,abs_mul,abs_of_pos (inv_pos.mpr qb)]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum H)) (inv_nonneg.mpr qb.le)).trans
  rw [sum_const,nsmul_eq_mul]
  calc
    (q^b)⁻¹*((A.card:ℝ)*L) ≤ (q^b)⁻¹*(q^b*L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right B hL) (inv_nonneg.mpr qb.le)
    _ = L := by rw [←mul_assoc,inv_mul_cancel₀ qb.ne',one_mul]

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open Part32a Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite59x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite59x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def cornerHBTriple (E η h : K[X]) (i a b s : ℕ) : ℝ :=
  let m := cutWeight (i/2) (muK (K:=K))
  let g (D : K[X]) := if IsCoprime D h then
    if em : E.Monic then cornerInversePhase em (AdjoinRoot.mk E η) D else 0 else 0
  ∑ Z∈ monics K s,∑ P∈ monics K a,∑ Q∈ monics K b,(m P:ℝ)*(m Q:ℝ)*g ((P*Q)*Z)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem corner_card_monics (K : Type*) [Field K] [Fintype K] (s : ℕ) :
    (monics K s).card = qK K ^ s := by
  rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem corner_two_pow_factor_card_le {E : K[X]} (em : E.Monic) :
    (2:ℕ)^(normalizedFactors E).toFinset.card ≤ (monicDivisorsK E).card := by
  have eq : (normalizedFactors E).toFinset=irredSuppK E := by
    ext p
    rw [Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff em.ne_zero,mem_irredSuppK_iff em.ne_zero]
    tauto
  rw [eq,card_monicDivisorsK_eq_prod em,←Finset.prod_const]
  exact Finset.prod_le_prod fun p hp => by have := multK_pos_of_mem_irredSuppK hp; omega

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem corner_twist_gcd_deg {E h C η : K[X]} (cm : C.Monic) (ch : C∣h)
    (heh : IsCoprime E h) (hη : η≠0) :
    (gcd E (η*(h/ₘ C))).natDegree ≤ η.natDegree := by
  have M : C*(h/ₘ C)=h := by
    have v := modByMonic_add_div h C
    rwa [(modByMonic_eq_zero_iff_dvd cm).mpr ch,zero_add] at v
  have hd : h/ₘ C∣h := by
    simpa only [M] using (dvd_mul_left (h/ₘ C) C)
  have he : IsCoprime E (h/ₘ C) := heh.of_isCoprime_of_dvd_right hd
  have dg : IsCoprime (gcd E (η*(h/ₘ C))) (h/ₘ C) := he.of_isCoprime_of_dvd_left (gcd_dvd_left ..)
  have dη : gcd E (η*(h/ₘ C))∣η := dg.dvd_of_dvd_mul_right (gcd_dvd_right ..)
  exact natDegree_le_of_dvd dη hη

set_option maxHeartbeats 4000000 in
theorem corner_case1_budget {q : ℝ} (hq : 1≤ q) {n i j s d : ℕ}
    (hi : 499*n≤1000*i) (hj : 499*n≤1000*j) (hj' : 1000*j≤501*n)
    (hs : 3*i≤4*s) (hd : 400*d≤ n+800) (hn : 100≤ n) :
    q^(s-j)*Real.sqrt (q^j)*Real.sqrt (q^d) ≤ q^(s-n/10) := by
  have q0 : 0< q := by linarith
  have hx : 2*(s-j)+j+d ≤ 2*(s-n/10) := by
    by_cases c : s≤ j <;> omega
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (pow_nonneg q0.le _),Real.sq_sqrt (pow_nonneg q0.le _),
    ←pow_mul,←pow_add,←pow_add,←pow_mul]
  exact pow_le_pow_right₀ hq (by omega)

set_option maxHeartbeats 4000000 in
theorem corner_case1_triple_pointwise {n i j a b s d : ℕ} {E η h : K[X]}
    (em : E.Monic) (es : Squarefree E) (eh : IsCoprime E h) (hh : h≠0)
    (ed : E.natDegree=j) (ht : a+b+s=i)
    (hi : 499*n≤1000*i) (hj : 499*n≤1000*j) (hj' : 1000*j≤501*n)
    (hs : 3*i≤4*s) (hn : 100≤ n) (hη : (gcd E η).natDegree≤ d) (hd : 400*d≤ n+800) :
    |cornerHBTriple E η h i a b s| ≤
      ((monicDivisorsK h).card:ℝ)*((monicDivisorsK E).card:ℝ)*(qK K:ℝ)^(i-n/10) := by
  let _ : Fintype (AdjoinRoot E) := Part46l4.residueFintype em
  let _ : Fintype (AdjoinRoot E)ˣ := Fintype.ofFinite _
  let q : ℝ := qK K
  let m := cutWeight (i/2) (muK (K:=K))
  let G (P Q : K[X]) := ∑ Z∈ monics K s,if IsCoprime h ((P*Q)*Z) then
    cornerInversePhase em (AdjoinRoot.mk E η) ((P*Q)*Z) else 0
  let H : ℝ := (monicDivisorsK h).card
  let T : ℝ := (monicDivisorsK E).card
  have hq : 1 ≤ q := by linarith [qK_cast_ge_two (K:=K)]
  have eq : cornerHBTriple E η h i a b s =
      ∑ P∈ monics K a, ∑ Q∈ monics K b,(m P:ℝ)*(m Q:ℝ)*G P Q := by
    unfold cornerHBTriple
    simp only [dite_eq_left em]
    rw [sum_comm]
    apply sum_congr rfl
    intro P _
    rw [sum_comm]
    apply sum_congr rfl
    intro Q _
    rw [mul_sum]
    exact sum_congr rfl fun Z _ => by
      by_cases c : IsCoprime h ((P*Q)*Z)
      · simp [c,c.symm,m]
      · simp [c,show ¬IsCoprime ((P*Q)*Z) h from fun e => c e.symm,m]
  have hM (P : K[X]) : |(m P:ℝ)|≤1 := by
    unfold m cutWeight
    split
    · exact_mod_cast abs_muK_le_one P
    · norm_num
  have R (P Q : K[X]) : |G P Q|≤ H*T*q^(s-n/10) := by
    have h1 := corner_case1_free_row em es hh eh η (P*Q) s
    change |G P Q|≤ H*q^(s-E.natDegree)*
      ((2:ℝ)^(normalizedFactors E).toFinset.card*Real.sqrt (q^E.natDegree)*
        Real.sqrt (q^(gcd E η).natDegree)) at h1
    refine h1.trans ?_
    rw [ed]
    have hf : (2:ℝ)^(normalizedFactors E).toFinset.card ≤ T := by
      dsimp only [T]
      exact_mod_cast corner_two_pow_factor_card_le em
    calc
      _ ≤ H*T*(q^(s-j)*Real.sqrt (q^j)*Real.sqrt (q^d)) := by
        have hg := Real.sqrt_le_sqrt (pow_le_pow_right₀ hq hη)
        calc
          _ = H*((2:ℝ)^(normalizedFactors E).toFinset.card)*
                (q^(s-j)*Real.sqrt (q^j)*Real.sqrt (q^(gcd E η).natDegree)) := by ring
          _ ≤ _ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (corner_case1_budget hq hi hj hj' hs hd hn) (by positivity)
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (g:=fun P => ∑ Q∈ monics K b,H*T*q^(s-n/10)) (fun P _ => ?_)).trans_eq ?_
  · apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro Q _
    simp only [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (show |(m P:ℝ)| * |(m Q:ℝ)|≤1 by
      calc
        _ ≤ 1*|(m Q:ℝ)| := mul_le_mul_of_nonneg_right (hM P) (abs_nonneg _)
        _ ≤ 1 := by simpa only [one_mul] using hM Q)).trans (R P Q)
  · simp only [sum_const,nsmul_eq_mul,corner_card_monics,Nat.cast_pow]
    change q^a*(q^b*(H*T*q^(s-n/10)))=H*T*q^(i-n/10)
    calc
      _ = H*T*(q^a*q^b*q^(s-n/10)) := by ring
      _ = _ := by
        rw [←pow_add,←pow_add]
        have hh' : n/10 ≤ s := by omega
        congr 2
        omega

end
end SuperPolyChar2.Part63

end Part63S94Ch1CornerRows

-- Adapted for this bundle from SuperPolyChar2.Part63S94CornerActual. See entry for licenses and changes.
section Part63S94CornerActual
namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part36b1b Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite59x9 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite59x10 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem corner_tau_le_divMaximum {E : K[X]} (he : E≠0) {d : ℕ} (hd : E.natDegree ≤ d) :
    (monicDivisorsK E).card ≤ reciprocalDivisorMaximum K d := by
  let _ := reciprocal_divisors_finite he
  let code : ↥(monicDivisorsK E) → {D : K[X] // D∣E} :=
    fun D => ⟨D.val,((mem_monicDivisorsK he).mp D.property).2⟩
  have hcode : Function.Injective code := by
    intro x y hc
    exact Subtype.ext (congrArg (fun D : {D : K[X] // D∣E} => D.val) hc)
  have B : (monicDivisorsK E).card ≤ reciprocalDivisorCount E := by
    simpa only [reciprocalDivisorCount,Nat.card_eq_fintype_card,Fintype.card_coe]
      using Nat.card_le_card_of_injective code hcode
  exact B.trans (reciprocal_count_le_maximum he hd)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem corner_in_moduli {E h : K[X]} {j : ℕ} (he : E∈ cornerModuli h j) :
    (E.Monic ∧ E.natDegree=j) ∧ Squarefree E ∧ IsCoprime E h := by
  unfold cornerModuli at he
  exact ⟨mem_monic_layer.mp (mem_filter.mp he).1,(mem_filter.mp he).2⟩

set_option maxHeartbeats 4000000 in
theorem corner_signed_rows_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ {i j : ℕ} {η h C : K[X]},
      h≠0 → h.natDegree ≤ n → C.Monic → C∣h → η≠0 →
      400*η.natDegree ≤ n+800 → η.natDegree ≤ n →
      499*n ≤ 1000*i → 1000*i ≤ 501*n → 499*n ≤ 1000*j → 1000*j ≤ 501*n →
      (∑ E∈ cornerModuli h j,
        |if em : E.Monic then cornerMobiusRow h em (AdjoinRoot.mk E (η*(h/ₘ C))) i else 0|) ≤
          ((i:ℝ)+1)^2*(qK K:ℝ)^(i+j-305*(n/10000)) := by
  filter_upwards [S94Corner.balanced_triple K,S94Corner.divisor_budget K,
    eventually_ge_atTop 20000] with n BT DB hn
  intro i j η h C hh dh cm ch hη dη dη' hi hi' hj hj'
  let q : ℝ := qK K
  let S := cornerModuli h j
  let m := n/10000
  let G := η*(h/ₘ C)
  let T (a b s : ℕ) (E : K[X]) := cornerHBTriple E G h i a b s
  let W := q^(i+j-305*m)
  have q1 : 1≤ q := by linarith [qK_cast_ge_two (K:=K)]
  have B : ∀ E : K[X], E≠0 → E.natDegree ≤ n → ((monicDivisorsK E).card:ℝ)≤ q^(3*m) := by
    intro E ee de
    have D := DB n (by omega)
    have H : ((monicDivisorsK E).card:ℝ) ≤ (reciprocalDivisorMaximum K n:ℝ) := by
      exact_mod_cast corner_tau_le_divMaximum ee de
    have R : 0≤(reciprocalDivisorMaximum K n:ℝ) := by positivity
    exact H.trans (by change 1+2*(reciprocalDivisorMaximum K n:ℝ)≤ q^(3*m) at D; linarith)
  have cS : (S.card:ℝ)≤ q^j := by
    have v := (card_le_card (filter_subset (s:=monics K j) (p:=fun E => Squarefree E ∧ IsCoprime E h)))
    rw [S94Corner.monics_card] at v
    dsimp only [S,cornerModuli,q]
    exact_mod_cast v
  have hS : ∀ E∈ S,E.Monic ∧ E.natDegree=j := fun E he => (corner_in_moduli he).1
  have hc0 : h/ₘ C≠0 := by
    intro he
    have D := modByMonic_add_div h C
    rw [(modByMonic_eq_zero_iff_dvd cm).mpr ch,he,mul_zero,add_zero] at D
    exact hh D.symm
  have hG : G≠0 := mul_ne_zero hη hc0
  have dG : G.natDegree ≤ 2*n := by
    have D := natDegree_divByMonic h cm
    dsimp only [G]
    rw [natDegree_mul hη hc0]
    omega
  have hT (a b s : ℕ) (e : a+b+s=i) :
      (∑ E∈ S,|T a b s E|)≤ W := by
    by_cases Bnd : 4*s ≤ 3*i
    · have h := BT (i:=i) (j:=j) (a:=a) (b:=b) (s:=s) (η:=G) S h hS hG dG hi hi' hj hj' e Bnd
      exact h
    · have point (E : K[X]) (hE : E∈ S) : |T a b s E| ≤ q^(3*m)*q^(3*m)*q^(i-n/10) := by
        obtain ⟨⟨em,ed⟩,es,eh⟩ := corner_in_moduli hE
        have dg : (gcd E G).natDegree ≤ η.natDegree := corner_twist_gcd_deg cm ch eh hη
        apply (corner_case1_triple_pointwise (a:=a) (b:=b) (s:=s) em es eh hh ed e
          hi hj hj' (by omega) (by omega) dg dη).trans
        have Me := B E em.ne_zero (by rw [ed];omega)
        unfold q
        have Mh := B h hh dh
        gcongr
      refine (sum_le_sum point).trans ?_
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right cS (by positivity)).trans
      dsimp only [W]
      rw [←pow_add,←pow_add,←pow_add]
      apply pow_le_pow_right₀ q1
      dsimp only [m]
      omega
  have hi0 : 0 < i := by omega
  have Erow (E : K[X]) (he : E∈ S) :
      |if em : E.Monic then cornerMobiusRow h em (AdjoinRoot.mk E G) i else 0| =
        |∑ u∈ range (i+1),∑ a∈ range (u+1),T a (u-a) (i-u) E| := by
    have em := (hS E he).1
    rw [dite_eq_left em,cornerMobiusRow_HB h em _ hi0,abs_neg]
    dsimp only
    congr 1
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    unfold T cornerHBTriple
    simp only [dite_eq_left em]
  change (∑ E∈ S,_ ) ≤ _
  calc
    _ = ∑ E∈ S,|∑ u∈ range (i+1),∑ a∈ range (u+1),T a (u-a) (i-u) E| :=
      sum_congr rfl Erow
    _ ≤ ∑ E∈ S,∑ u∈ range (i+1),∑ a∈ range (u+1),|T a (u-a) (i-u) E| := by
      apply sum_le_sum
      intro E _
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
    _ = ∑ u∈ range (i+1),∑ a∈ range (u+1),∑ E∈ S,|T a (u-a) (i-u) E| := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ u∈ range (i+1),∑ _a∈ range (i+1), W := by
      apply sum_le_sum
      intro u hu
      have hu' := mem_range.mp hu
      refine (sum_le_sum (g:=fun _a => W) (fun a ha => hT a (u-a) (i-u) (by
        have ha' := mem_range.mp ha
        omega))).trans ?_
      apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      intro _ _ _
      dsimp only [W]
      positivity
    _ = ((i:ℝ)+1)^2*q^(i+j-305*m) := by
      simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,W]
      ring

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63
open Polynomial Finset Filter Asymptotics
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part36b1b Part46f Part46h1 S94Ch3
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite59x11 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite59x12 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem corner_tag_of_count {h C : K[X]} {n i j : ℕ}
    (room : i+C.natDegree ≤ n) (cross : n < i+C.natDegree+j) :
    tagDeviation n h i j C = cornerCountDiff h C n i j/(qK K:ℝ)^n := by
  let b := j-(n-i-C.natDegree)
  let q : ℝ := qK K
  have nz : q≠0 := (qK_cast_pos (K:=K)).ne'
  have ex : n+b=i+j+C.natDegree := by dsimp only [b];omega
  have Q : q^(i+j)*q^C.natDegree=q^n*q^b := by rw [←pow_add,←pow_add,ex]
  have R (F : K[X] → K[X] → ℝ) :
      (∑ D∈ monics K i,∑ E∈ monics K j,F D E) =
        ∑ E∈ monics K j,∑ D∈ monics K i,F D E := sum_comm
  unfold tagDeviation physicalTagMass pairMean
  rw [R,R,div_div]
  change ((∑ E∈ monics K j,∑ D∈ monics K i,
      legalWeight h D E * (compactCRTLayer n (D*C) E h).card)/q^n) -
    ((∑ E∈ monics K j,∑ D∈ monics K i,legalWeight h D E)/(q^(i+j)*q^C.natDegree)) = _
  rw [Q]
  unfold cornerCountDiff
  simp only [sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro E _
  apply sum_congr rfl
  intro D _
  unfold legalWeight Legal
  by_cases H : IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E
  · simp only [ite_eq_left H]
    change _ = _ * (((compactCRTLayer n (D*C) E h).card:ℝ)-(q^b)⁻¹)/q^n
    field_simp
  · simp only [ite_eq_right H,zero_mul,zero_div,sub_zero]

set_option maxHeartbeats 4000000 in
private theorem corner_hb_degrees_absorb {q : ℝ} (hq : 1< q) :
    ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^2*q^(-(1/100:ℝ)*n) ≤ q^(-(1/200:ℝ)*n) := by
  have q0 : 0< q := by linarith
  have hb : 0<(1/200:ℝ)*Real.log q := mul_pos (by norm_num) (Real.log_pos hq)
  have H := (isLittleO_pow_exp_pos_mul_atTop 2 hb).bound (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H] with n hn
  change ‖(n:ℝ)^2‖ ≤ (1/4:ℝ)*‖Real.exp ((1/200:ℝ)*Real.log q*n)‖ at hn
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  rw [Real.rpow_def_of_pos q0,Real.rpow_def_of_pos q0]
  refine (mul_le_mul_of_nonneg_right
    (show 4*(n:ℝ)^2 ≤ Real.exp ((1/200:ℝ)*Real.log q*n) by linarith) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
theorem s94_corner_fixed_tag_exp (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
    ∀ i j, 499*n ≤ 1000*i → 1000*i ≤ 501*n → 499*n ≤ 1000*j → 1000*j ≤ 501*n →
      ∀ C∈ compactLowShortTags h (n/2500), n < i+j+C.natDegree →
        |tagDeviation n h i j C| ≤ (qK K:ℝ)^(-(1/200:ℝ)*n) := by
  let q : ℝ := qK K
  have q1 : 1< q := by linarith [qK_cast_ge_two (K:=K)]
  have q0 : 0< q := by linarith
  filter_upwards [corner_signed_rows_uniform K,corner_hb_degrees_absorb q1,
    eventually_ge_atTop 20000] with n H A hn
  intro h ah i j hi hi' hj hj' C hc hh
  have hdeg := (natDegree_lt_iff_degree_lt ah.1).mpr ah.2.1
  obtain ⟨hcc,cdeg⟩ := mem_filter.mp hc
  obtain ⟨cm,cd⟩ := (mem_monicDivisorsK ah.1).mp (mem_filter.mp hcc).1
  have room : i+C.natDegree ≤ n := by omega
  have cr : n < i+C.natDegree+j := by omega
  let Q := ((i:ℝ)+1)^2 * q^(i+j-305*(n/10000))
  have B (η : K[X]) (ne : η≠0) (ed : η.natDegree < j-(n-i-C.natDegree)) :
      (∑ E∈ cornerModuli h j,
        |if em : E.Monic then cornerMobiusRow h em (AdjoinRoot.mk E (η*(h/ₘ C))) i else 0|) ≤ Q := by
    exact H ah.1 hdeg.le cm cd ne (by omega) (by omega) hi hi' hj hj'
  rw [corner_tag_of_count room cr,abs_div,abs_of_pos (pow_pos q0 _)]
  apply (div_le_div_of_nonneg_right (corner_countDiff_abs_le cm cd room cr (by positivity) B)
    (pow_nonneg q0.le n)).trans
  have Hpow : q^(i+j-305*(n/10000))/q^n ≤ q^(-(1/100:ℝ)*n) := by
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_sub q0]
    apply Real.rpow_le_rpow_of_exponent_le q1.le
    have ha : 100*(i+j-305*(n/10000))+n ≤ 100*n := by omega
    have HA : (100:ℝ)*((i+j-305*(n/10000):ℕ):ℝ)+n ≤ 100*n := by exact_mod_cast ha
    linarith
  have hpi : ((i:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by
    have In : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
    have N : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    calc
      _ ≤ (2*(n:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  dsimp only [Q]
  rw [mul_div_assoc]
  exact (mul_le_mul hpi Hpow (by positivity) (by positivity)).trans A

set_option maxHeartbeats 4000000 in
theorem s94_corner_tag_input (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C κ : ℝ, 0 ≤ C ∧ 71/200000 ≤ κ ∧
      ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
        ∀ i j, 499*n ≤ 1000*i → 1000*i ≤ 501*n → 499*n ≤ 1000*j → 1000*j ≤ 501*n →
        ∀ R∈ compactLowShortTags h (n/2500), n < i+j+R.natDegree →
          |tagDeviation n h i j R| ≤ C*(qK K:ℝ)^(-κ*n) := by
  refine ⟨1,1/200,by norm_num,by norm_num,?_⟩
  simpa only [one_mul] using s94_corner_fixed_tag_exp K

end
end SuperPolyChar2.Part63

end Part63S94CornerActual

-- Adapted for this bundle from SuperPolyChar2.Part64CornerGeometry. See entry for licenses and changes.
section Part64CornerGeometry
namespace SuperPolyChar2.Part64
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Splice
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite59x13 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite59x14 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem monic_add_full {n : ℕ} {H F : K[X]}
    (hH : H.Monic) (dH : H.natDegree = n) (dF : F.natDegree < n) :
    (F+H).Monic ∧ (F+H).natDegree = n := by
  have hd : F.natDegree < H.natDegree := by rwa [dH]
  have hdeg : F.degree < H.degree := degree_le_natDegree.trans_lt (by
    rw [degree_eq_natDegree hH.ne_zero]; exact_mod_cast hd)
  refine ⟨?_, ?_⟩
  · rw [add_comm]
    exact hH.add_of_left hdeg
  · rw [natDegree_add_eq_right_of_natDegree_lt hd, dH]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem equal_coprime_reflection (H F : K[X]) :
    IsCoprime H (F+H) ↔ IsCoprime H F := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a+b,b,by linear_combination h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a-b,b,by linear_combination h⟩

set_option maxHeartbeats 4000000 in
theorem affine_class_card (m : ℕ) {M : K[X]} (H R : K[X]) (mm : M.Monic)
    (md : M.natDegree ≤ m) :
    ((univ : Finset (MonicDegK K m)).filter fun F => M ∣ F.val+H-R).card =
      qK K^(m-M.natDegree) := by
  have c := Part33a.card_monicDegK_ap_dvd (N:=m) (Q:=(1:K[X])) (C:=H-R) mm
    isCoprime_one_left md
  simpa only [sub_eq_add_neg,add_assoc,one_mul] using c

set_option maxHeartbeats 4000000 in
theorem high_tag_empty {m : ℕ} {C : K[X]} (hc : m < C.natDegree) :
    ((univ : Finset (MonicDegK K m)).filter fun F => C ∣ F.val) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro F hf
  have hd := natDegree_le_of_dvd (mem_filter.mp hf).2 F.prop.1.ne_zero
  rw [F.prop.2] at hd
  omega

set_option maxHeartbeats 4000000 in
theorem corner_scale_transfer {n k d : ℕ} (hn : 5000 ≤ n)
    (hk : n-1 ≤ k ∧ k ≤ n)
    (lo : (4991:ℝ)/10000 < (d:ℝ)/k) (hi : (d:ℝ)/k < 5009/10000) :
    InCorner n d := by
  have kr : 0 < (k:ℝ) := by exact_mod_cast (show 0< k by omega)
  have nr : 0 < (n:ℝ) := by exact_mod_cast (show 0< n by omega)
  have kl : (n:ℝ) - 1 ≤ k := by
    have p : n ≤ k+1 := by omega
    have pp : (n:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast p
    linarith
  have ku : (k:ℝ) ≤ n := by exact_mod_cast hk.2
  have nl : (5000:ℝ) ≤ n := by exact_mod_cast hn
  have L := (lt_div_iff₀ kr).mp lo
  have U := (div_lt_iff₀ kr).mp hi
  exact ⟨(le_div_iff₀ nr).mpr (by linarith), (div_le_iff₀ nr).mpr (by linarith)⟩

set_option maxHeartbeats 4000000 in
theorem collar_in_corner {n k d : ℕ} {x : ℝ} (hx : 20000 < x) (hn : 5000 ≤ n)
    (hk : n-1 ≤ k ∧ k ≤ n) (hd : d ≤ k) (h : hWeight x k d ≠ 0) :
    InCorner n d := by
  have z := hWeight_support hx (show 0< k by omega) hd h
  exact corner_scale_transfer hn hk (by linarith only [z.1]) (by linarith only [z.2])

set_option maxHeartbeats 4000000 in
theorem remainder_in_corner {n k d : ℕ} {x : ℝ} (hx : 20000 < x) (hn : 5000 ≤ n)
    (hk : n-1 ≤ k ∧ k ≤ n) (h : uWeight x k d ≠ 0) :
    InCorner n d := by
  have z := uWeight_support hx (show 0< k by omega) h
  exact corner_scale_transfer hn hk z.1 (by linarith only [z.2])

set_option maxHeartbeats 4000000 in
theorem reversed_remainder_in_corner {n k d : ℕ} {x : ℝ}
    (hx : 20000 < x) (hn : 5000 ≤ n)
    (hk : n-1 ≤ k ∧ k ≤ n) (hd : d ≤ k) (h : reverseWeight k (uWeight x k) d ≠ 0) :
    InCorner n d := by
  have z := reverse_uWeight_support hx (show 0< k by omega) hd h
  exact corner_scale_transfer hn hk (by linarith only [z.1]) z.2

set_option maxHeartbeats 4000000 in
theorem collar_splice_pure {n k l i j : ℕ} {x : ℝ}
    (hx : 20000 < x) (hn : 5000 ≤ n)
    (hk : n-1 ≤ k ∧ k ≤ n) (hl : n-1 ≤ l ∧ l ≤ n)
    (hi : i ≤ k) (hI : hWeight x k i ≠ 0) (hJ : gWeight l j ≠ 0) :
    i+j+n/2500 ≤ n-1 := by
  have kr : 0 < (k:ℝ) := by exact_mod_cast (show 0< k by omega)
  have lr : 0 < (l:ℝ) := by exact_mod_cast (show 0< l by omega)
  have ku : (k:ℝ) ≤ n := by exact_mod_cast hk.2
  have lu : (l:ℝ) ≤ n := by exact_mod_cast hl.2
  have I := (div_lt_iff₀ kr).mp (hWeight_support hx (show 0< k by omega) hi hI).2
  have J := (div_lt_iff₀ lr).mp (gWeight_support hJ)
  have T : (2500:ℝ)*(n/2500:ℕ)≤ n := by exact_mod_cast (show 2500*(n/2500)≤ n by omega)
  have N : (5000:ℝ) ≤ n := by exact_mod_cast hn
  have z : (i:ℝ)+j+(n/2500:ℕ)+1 ≤ n := by linarith
  have zn : i+j+n/2500+1 ≤ n := by exact_mod_cast z
  omega

set_option maxHeartbeats 4000000 in
theorem unequal_corner_chamber {n i j r : ℕ} (hn : 5000 ≤ n)
    (_li : 499*n ≤ 1000*i) (ui : 1000*i ≤ 501*n)
    (lj : 499*n ≤ 1000*j) (uj : 1000*j ≤ 501*n)
    (sr : r ≤ n/2500) (cross : n-1 < i+j+r) :
    let s := n-1-i-r
    let b := j-s
    i+r ≤ n-1 ∧ 0 < s ∧ s < j ∧ 0 < b ∧ n-1+b = i+j+r ∧
      1250*b ≤ 3*n+1250 ∧ 400*b ≤ n+800 ∧ b ≤ n := by
  dsimp only
  omega

end
end SuperPolyChar2.Part64

end Part64CornerGeometry

-- Adapted for this bundle from SuperPolyChar2.Part64CornerActual. See entry for licenses and changes.
section Part64CornerActual
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Asymptotics
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite59x15 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite59x16 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
private theorem hb_budget {q : ℝ} (hq : 1< q) :
    ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^2*q^(-(1/100:ℝ)*n) ≤ q^(-(1/200:ℝ)*n) := by
  have q₀ : 0< q := by linarith
  have b₀ : 0<(1/200:ℝ)*Real.log q := mul_pos (by norm_num) (Real.log_pos hq)
  have H := (isLittleO_pow_exp_pos_mul_atTop 2 b₀).bound (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H] with n hn
  change ‖(n:ℝ)^2‖ ≤ (1/4:ℝ)*‖Real.exp ((1/200:ℝ)*Real.log q*n)‖ at hn
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  rw [Real.rpow_def_of_pos q₀,Real.rpow_def_of_pos q₀]
  refine (mul_le_mul_of_nonneg_right
    (show 4*(n:ℝ)^2 ≤ Real.exp ((1/200:ℝ)*Real.log q*n) by linarith) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
theorem unequal_corner_tag_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ i j : ℕ, 499*n ≤ 1000*i → 1000*i ≤ 501*n →
        499*n ≤ 1000*j → 1000*j ≤ 501*n →
        ∀ C ∈ compactLowShortTags H (n/2500), n-1 < i+j+C.natDegree →
          |tagDeviation (n-1) H i j C| ≤ (qK K:ℝ)^(-(1/200:ℝ)*n) := by
  let q : ℝ := qK K
  have q1 : 1< q := by linarith [qK_cast_ge_two (K:=K)]
  have q0 : 0< q := by linarith
  filter_upwards [corner_signed_rows_uniform K, hb_budget q1,
    eventually_ge_atTop 20000] with n Rows Abs hn
  intro H hH dh i j li ui lj uj C hc cross
  obtain ⟨hm,t⟩ := mem_filter.mp hc
  obtain ⟨cm,cd⟩ := (mem_monicDivisorsK hH.ne_zero).mp (mem_filter.mp hm).1
  have P := unequal_corner_chamber (show 5000≤ n by omega) li ui lj uj t cross
  dsimp only at P
  let Q := ((i:ℝ)+1)^2 * q^(i+j-305*(n/10000))
  have R (η : K[X]) (ne : η≠0) (ed : η.natDegree < j-(n-1-i-C.natDegree)) :
      (∑ E∈ cornerModuli H j,
        |if em : E.Monic then cornerMobiusRow H em (AdjoinRoot.mk E (η*(H/ₘ C))) i else 0|)≤ Q :=
    Rows hH.ne_zero dh.le cm cd ne (by omega) (by omega) li ui lj uj
  have cr : n-1 < i+C.natDegree+j := by omega
  rw [corner_tag_of_count P.1 cr, abs_div, abs_of_pos (pow_pos q0 _)]
  apply (div_le_div_of_nonneg_right (corner_countDiff_abs_le cm cd P.1 cr (by positivity) R)
    (pow_nonneg q0.le (n-1))).trans
  have powB : q^(i+j-305*(n/10000))/q^(n-1) ≤ q^(-(1/100:ℝ)*n) := by
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_sub q0]
    apply Real.rpow_le_rpow_of_exponent_le q1.le
    have N : 100*(i+j-305*(n/10000))+n ≤ 100*(n-1) := by omega
    have Nr : (100:ℝ)*((i+j-305*(n/10000):ℕ):ℝ)+n ≤ 100*((n-1:ℕ):ℝ) := by exact_mod_cast N
    linarith only [Nr]
  have ip : ((i:ℝ)+1)^2≤4*(n:ℝ)^2 := by
    have I : (i:ℝ)≤ n := by exact_mod_cast (show i≤ n by omega)
    have N : (1:ℝ)≤ n := by exact_mod_cast (show 1≤ n by omega)
    calc
      _ ≤ (2*(n:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith only [I,N]) 2
      _ = _ := by ring
  dsimp only [Q]
  rw [mul_div_assoc]
  exact (mul_le_mul ip powB (by positivity) (by positivity)).trans Abs

set_option maxHeartbeats 4000000 in
theorem unequal_gate_tail (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0< C ∧ ∀ {n i j : ℕ} {H : K[X]}, 2 ≤ n → H.Monic → H.natDegree=n →
      |errorCell (n-1) H i j-shortTagError (n-1) H i j (n/2500)| ≤
        C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by
  let η : ℝ := 1/200000
  have hη : 0<η := by unfold η; norm_num
  obtain ⟨C,c0,HC⟩ := tauK_le_const_mul_rpow (K:=K) hη
  let q : ℝ := qK K
  have q0 : 0< q := qK_cast_pos (K:=K)
  have q1 : 1≤ q := by linarith [qK_cast_ge_two (K:=K)]
  refine ⟨(C^2+1)*C*q,by positivity,?_⟩
  intro n i j h hn hm hd
  let p := q^(η*(n:ℝ))
  have p0 : 0< p := Real.rpow_pos_of_pos q0 _
  have p1 : 1≤ p := Real.one_le_rpow q1 (by positivity)
  have W (F : MonicDegK K (n-1)) : |legalRows h i j F.val|≤(C*p)^2 := by
    obtain ⟨gm,gd⟩ := monic_add_full hm hd (show F.val.natDegree< n by rw [F.prop.2]; omega)
    have f1 := HC F.val F.prop.1
    have f2 := HC (F.val+h) gm
    rw [gd] at f2
    have e : η*(F.val.natDegree:ℝ) ≤ η*n := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      exact_mod_cast (show F.val.natDegree≤ n by rw [F.prop.2]; omega)
    have h1 : ((monicDivisorsK F.val).card:ℝ) ≤ C*p :=
      f1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 e) c0.le)
    apply (legalRows_tau h i j F.prop.1.ne_zero gm.ne_zero).trans
    rw [pow_two]
    exact mul_le_mul h1 f2 (Nat.cast_nonneg _) (by positivity)
  have Hh : ((monicDivisorsK h).card:ℝ)≤ C*p := by simpa only [hd] using HC h hm
  have bound : (C*p)^2+1≤(C^2+1)*p^2 := by
    rw [mul_pow,add_mul,one_mul]
    exact add_le_add (le_refl _) (one_le_pow₀ p1)
  have pc : p^3=q^(3*η*n:ℝ) := by
    unfold p
    rw [←Real.rpow_mul_natCast q0.le]
    norm_num
    congr 1
    ring
  have nr : (n:ℝ)<2500*((n/2500:ℕ)+1:ℝ) := by exact_mod_cast
    (show n<2500*(n/2500+1) by omega)
  have el : 3*η*n-(n/2500:ℕ)≤1-(77/200000:ℝ)*n := by
    dsimp [η]
    linarith only [nr]
  change _ ≤ (C^2+1)*C*q*q^(-(77/200000:ℝ)*n)
  calc
    _ ≤ ((C*p)^2+1)*((monicDivisorsK h).card:ℝ)/q^(n/2500) :=
      actual_error_minus_short_tags (by omega) hm.ne_zero (by positivity) W
    _ ≤ ((C^2+1)*p^2)*(C*p)/q^(n/2500) :=
      div_le_div_of_nonneg_right (mul_le_mul bound Hh (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (C^2+1)*C*(p^3/q^(n/2500)) := by ring
    _ = (C^2+1)*C*q^(3*η*n-(n/2500:ℕ):ℝ) := by
      rw [pc,Real.rpow_sub q0,Real.rpow_natCast]
    _ ≤ (C^2+1)*C*q^(1-(77/200000:ℝ)*n) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 el) (by positivity)
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add q0,Real.rpow_one,←neg_mul,←mul_assoc]

set_option maxHeartbeats 4000000 in
theorem unequal_cell_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0< C ∧ ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ i j : ℕ, (i+j+n/2500 ≤ n-1 ∨
        (499*n ≤ 1000*i ∧ 1000*i ≤ 501*n ∧ 499*n ≤ 1000*j ∧ 1000*j ≤ 501*n)) →
      |errorCell (n-1) H i j| ≤ C*(qK K:ℝ)^(-(7/20000:ℝ)*n) := by
  obtain ⟨A,a₀,T⟩ := unequal_gate_tail K
  obtain ⟨B,b₀,D⟩ := tauK_le_const_mul_rpow (K:=K) (ε:=1/200000) (by norm_num)
  let q : ℝ := qK K
  have q₀ : 0< q := qK_cast_pos (K:=K)
  have q₁ : 1≤ q := by linarith [qK_cast_ge_two (K:=K)]
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [unequal_corner_tag_uniform K, eventually_ge_atTop 2] with n N HN
  intro H hm hd i j how
  let P := errorCell (n-1) H i j
  let U := shortTagError (n-1) H i j (n/2500)
  let Z := q^(-(7/20000:ℝ)*n)
  have Z0 : 0≤ Z := by unfold Z; positivity
  have t : |P-U| ≤ A*Z :=
    (T HN hm hd).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q₁ (by nlinarith only [Nat.cast_nonneg (α:=ℝ) n])) a₀.le)
  have part : |U| ≤ ((monicDivisorsK H).card:ℝ)*q^(-(1/200:ℝ)*n) := by
    apply shortTagError_le hm.ne_zero (by positivity)
    intro C hc hc'
    rcases how with pure | ⟨i1,i2,j1,j2⟩
    · have d := (mem_filter.mp hc).2
      omega
    · exact N H hm hd i j i1 i2 j1 j2 C hc hc'
  have part' : |U| ≤ B*Z := calc
    _ ≤ (B*q^((1/200000:ℝ)*n))*q^(-(1/200:ℝ)*n) :=
      part.trans (mul_le_mul_of_nonneg_right (by simpa only [hd] using D H hm) (by positivity))
    _ = B * q^((1/200000:ℝ)*n+(-(1/200:ℝ)*n)) := by rw [Real.rpow_add q₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q₁
      (by nlinarith only [Nat.cast_nonneg (α:=ℝ) n])) b₀.le
  change |P|≤(A+B)*Z
  rw [show P=(P-U)+U by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add t part')

end
end SuperPolyChar2.Part64

end Part64CornerActual

-- Adapted for this bundle from SuperPolyChar2.Part64CollarHeavyArithmetic. See entry for licenses and changes.
section Part64CollarHeavyArithmetic
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part46h1 SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part63.EulerRelative SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52LocalDensity
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite59x17 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def GoodPair (n : ℕ) (h F : K[X]) : Prop :=
  IsCoprime h F ∧ (F+h).Monic ∧ (F+h).natDegree ≤ n

set_option maxHeartbeats 4000000 in
private theorem pack_tags' {N : ℕ} {F : K[X]} (fm : F.Monic) (hN : F.natDegree ≤ N) (z : ℕ) (u : K[X]→ℝ)
    {B : ℝ} (hB : 1≤ B) (u0 : ∀ P,0≤ u P) (uB : ∀ P,u P≤ B) :
    ∃ T∈ tags K N z, tagPoly T∣F ∧
      (∏ P∈ irredSuppK F,u P) ≤
        B^(qK K+99)*(B^202)^T.card*(∏ P∈ primeBand K 2 z,divFactor u F P) := by
  obtain ⟨T,hTs,hTf,hTdeg,he⟩ := actual_pack_factor fm z u hB u0 uB
  refine ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,hTf,he⟩
  · intro P hp
    obtain ⟨j,hj,hP⟩ := mem_biUnion.mp (hTs hp)
    exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hN⟩,hP⟩
  have H (P : K[X]) (hp : P∈ T) : P.Monic := by
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp (hTs hp)
    exact (mem_monicIrredFinsetK_iff.mp hd).1
  have e := natDegree_prod_of_monic T id H
  simp only [id_eq] at e
  rw [←e]
  exact hTdeg.trans (Nat.div_le_div_right hN)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem primeBand_prime {L R : ℕ} {P : K[X]} (hp : P∈ primeBand K L R) : Prime P := by
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hp
  exact (mem_monicIrredFinsetK_iff.mp hd).2.1.prime

set_option maxHeartbeats 4000000 in
theorem unequal_pair_packing {n m : ℕ} {h : K[X]} (hmN : m ≤ n)
    (zF zY : ℕ) (f y : K[X]→ℝ) {B C : ℝ} (hB : 1≤ B) (hC : 1≤ C)
    (f0 : ∀ P,0≤ f P) (fB : ∀ P,f P≤ B) (y0 : ∀ P,0≤ y P) (yC : ∀ P,y P≤ C)
    (f1 : ∀ P∈ primeBand K 2 zF,f P≤1) (y1 : ∀ P∈ primeBand K 2 zY,y P≤1) :
    let L := primeBand K 2 zF
    let R := primeBand K 2 zY
    let f' := fun P => min 1 (f P)
    let y' := fun P => min 1 (y P)
    (∑ F : MonicDegK K m, if GoodPair n h F.val then
      (∏ P∈ irredSuppK F.val,f P)*(∏ P∈ irredSuppK (F.val+h),y P) else 0) ≤
      (B^(qK K+99)*C^(qK K+99)) *
        ∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY,
          if IsCoprime (tagPoly T) (tagPoly U) then
            ((B^202)^T.card*(C^202)^U.card) *
              ∑ F ∈ compactCRTLayer m (tagPoly T) (tagPoly U) h,
                prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val
          else 0 := by
  intro L R f' y'
  let Const := B^(qK K+99)*C^(qK K+99)
  let box (T U : Finset K[X]) (F : MonicDegK K m) :=
    if IsCoprime (tagPoly T) (tagPoly U) ∧ F∈ compactCRTLayer m (tagPoly T) (tagPoly U) h then
      ((B^202)^T.card*(C^202)^U.card) * prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val
    else 0
  have B0 : 0≤ B := by linarith only [hB]
  have C0 : 0≤ C := by linarith only [hC]
  have fn (P : K[X]) : 0≤ f' P := le_min (by norm_num) (f0 P)
  have yn (P : K[X]) : 0≤ y' P := le_min (by norm_num) (y0 P)
  have fU (P : K[X]) : f' P≤1 := min_le_left _ _
  have yU (P : K[X]) : y' P≤1 := min_le_left _ _
  have box0 (T U : Finset K[X]) (F : MonicDegK K m) : 0 ≤ box T U F := by
    unfold box
    split
    · exact mul_nonneg (by positivity) (prunedLocal_nonneg h L R f' y' fn fU yn yU _ _ _)
    · exact le_rfl
  have lowF (F : K[X]) : (∏ P∈ L,divFactor f F P)=(∏ P∈ L,divFactor f' F P) := by
    apply prod_congr rfl
    intro P hp
    unfold divFactor
    rw [show f' P=f P from min_eq_right (f1 P hp)]
  have lowY (F : K[X]) : (∏ P∈ R,divFactor y F P)=(∏ P∈ R,divFactor y' F P) := by
    apply prod_congr rfl
    intro P hp
    unfold divFactor
    rw [show y' P=y P from min_eq_right (y1 P hp)]
  have term (F : MonicDegK K m) :
      (if GoodPair n h F.val then
        (∏ P∈ irredSuppK F.val,f P)*(∏ P∈ irredSuppK (F.val+h),y P) else 0) ≤
      Const*∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY, box T U F := by
    by_cases fg : GoodPair n h F.val
    · rw [ite_eq_left fg]
      obtain ⟨T,hm,hT,HT⟩ := pack_tags' F.prop.1 (show F.val.natDegree ≤ n by rw [F.prop.2]; exact hmN) zF f hB f0 fB
      obtain ⟨U,um,hU,HU⟩ := pack_tags' fg.2.1 fg.2.2 zY y hC y0 yC
      have cop := pack_coprime fg.1 hT hU
      have mem : F ∈ compactCRTLayer m (tagPoly T) (tagPoly U) h :=
        mem_compactCRTLayer.mpr ⟨hT,hU⟩
      have loc := actual_low_factor_le (D:=tagPoly T) (M:=tagPoly U) (L:=L) (R:=R) fg.1
        (fun P hp => (mem_union.mp hp).elim primeBand_prime primeBand_prime) f' y' fn fU yn yU
      rw [←lowF,←lowY] at loc
      have positive : 0≤∏ P∈ irredSuppK (F.val+h),y P := prod_nonneg fun P _ => y0 P
      have HT0 : 0≤ B^(qK K+99)*(B^202)^T.card*(∏ P∈ L,divFactor f F.val P) :=
        mul_nonneg (by positivity) (prod_nonneg fun P _ => by unfold divFactor; split_ifs <;> simp [f0 P])
      calc
        _ ≤ (B^(qK K+99)*(B^202)^T.card*(∏ P∈ L,divFactor f F.val P))*
            (C^(qK K+99)*(C^202)^U.card*(∏ P∈ R,divFactor y (F.val+h) P)) :=
          mul_le_mul HT HU positive HT0
        _ = Const*(((B^202)^T.card*(C^202)^U.card)*
            ((∏ P∈ L,divFactor f F.val P)*(∏ P∈ R,divFactor y (F.val+h) P))) := by unfold Const; ring
        _ ≤ Const*box T U F := by
          rw [show box T U F = _ from ite_eq_left ⟨cop,mem⟩]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left loc (by positivity)) (by unfold Const; positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by unfold Const; positivity)
          apply (single_le_sum (fun V _ => box0 T V F) um).trans
          exact single_le_sum (fun V _ => sum_nonneg (fun W _ => box0 V W F)) hm
    · rw [ite_eq_right fg]
      exact mul_nonneg (by unfold Const; positivity) (sum_nonneg (fun T _ => sum_nonneg (fun U _ => box0 T U F)))
  apply (sum_le_sum (fun F _ => term F)).trans_eq
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro T _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  by_cases cop : IsCoprime (tagPoly T) (tagPoly U)
  · rw [ite_eq_left cop]
    unfold box
    simp only [cop,true_and,←sum_filter,←mul_sum,filter_mem_eq_inter,univ_inter]
  · simp [box,cop]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem tagCoefficient' {n m zF zY : ℕ} {T U : Finset K[X]}
    (hT : T∈ tags K n zF) (hU : U∈ tags K n zY)
    (B C : ℝ) (deg : (tagPoly T).natDegree+(tagPoly U).natDegree≤ m) :
    ((B^202)^T.card*(C^202)^U.card)*(qK K:ℝ)^(m-((tagPoly T).natDegree+(tagPoly U).natDegree))*
      (2:ℝ)^(T.card+U.card) =
    (qK K:ℝ)^m * tagMass (2*B^202) T * tagMass (2*C^202) U := by
  let q : ℝ := qK K
  have q0 : q ≠ 0 := by dsimp [q]; exact_mod_cast Fintype.card_ne_zero (α:=K)
  let d := (tagPoly T).natDegree
  let e := (tagPoly U).natDegree
  unfold tagMass
  rw [tagFactor hT,tagFactor hU,mul_pow,mul_pow,show (2:ℝ)^(T.card+U.card)=2^T.card*2^U.card from pow_add ..]
  change (B^202)^T.card*(C^202)^U.card*q^(m-(d+e))*(2^T.card*2^U.card) =
    q^m*(2^T.card*(B^202)^T.card*(q^d)⁻¹)*(2^U.card*(C^202)^U.card*(q^e)⁻¹)
  rw [show q^m=q^(m-(d+e))*q^d*q^e by rw [←pow_add,←pow_add]; congr 1; omega]
  field_simp

set_option maxHeartbeats 4000000 in
theorem unequal_frequency_bound {n m zF zY : ℕ} {h : K[X]}
    (hmN : m≤ n) (Nm : n≤2*m) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h)
    (cut : 1000*max zF zY≤ n) (f y : K[X]→ℝ) {B C : ℝ} (hB : 1≤ B) (hC : 1≤ C)
    (f0 : ∀ P,0≤ f P) (fB : ∀ P,f P≤ B) (y0 : ∀ P,0≤ y P) (yC : ∀ P,y P≤ C)
    (f1 : ∀ P∈ primeBand K 2 zF,f P≤1) (y1 : ∀ P∈ primeBand K 2 zY,y P≤1)
    (rbud : (∑ P∈ primeBand K 2 zF ∪ primeBand K 2 zY,
      relax h (primeBand K 2 zF) (primeBand K 2 zY)
        (fun P => min 1 (f P)) (fun P => min 1 (y P)) P)≤1/4) :
    let A := 2*B^202
    let E := 2*C^202
    let K0 := (B^(qK K+99)*C^(qK K+99))*(18*(1+rate 4 1)) *
      (2*Real.exp 4)^2 * Real.exp A * Real.exp E
    (∑ F : MonicDegK K m, if GoodPair n h F.val then
      (∏ P∈ irredSuppK F.val,f P)*(∏ P∈ irredSuppK (F.val+h),y P) else 0) /
      (qK K:ℝ)^m ≤
      K0 * movingSingular h / (((zF:ℝ)+1)*((zY:ℝ)+1)) *
        (((n:ℝ)+1)/((zF:ℝ)+1))^A * (((n:ℝ)+1)/((zY:ℝ)+1))^E := by
  intro A E K0
  let L := primeBand K 2 zF
  let R := primeBand K 2 zY
  let f' := fun P => min 1 (f P)
  let y' := fun P => min 1 (y P)
  let q : ℝ := qK K
  let K1 := B^(qK K+99)*C^(qK K+99)
  let V := (18*(1+rate 4 1))*(∏ P∈ L,(1-1/size P))*
      (∏ P∈ R,(1-1/size P))*movingSingular h
  let Z := ∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY,
    if IsCoprime (tagPoly T) (tagPoly U) then ((B^202)^T.card*(C^202)^U.card)*
      ∑ F ∈ compactCRTLayer m (tagPoly T) (tagPoly U) h,
        prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val else 0
  have B0 : 0≤ B := by linarith only [hB]
  have C0 : 0≤ C := by linarith only [hC]
  have A0 : 0≤ A := by dsimp [A]; positivity
  have E0 : 0≤ E := by dsimp [E]; positivity
  have q0 : 0< q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=K)
  have K10 : 0≤ K1 := by dsimp [K1]; positivity
  have S0 : 0≤ movingSingular h := (by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth hadm)
  have m0 (S : Finset K[X]) :
      0≤∏ P∈ S,(1-1/size P) := by
    apply prod_nonneg
    intro P hp
    have q2 : (2:ℝ)≤ q := qK_cast_ge_two
    have hP : (1:ℝ)≤ size P := one_le_pow₀ (by linarith only [q2])
    exact sub_nonneg.mpr ((div_le_one (by unfold size; positivity)).mpr hP)
  have XL (z : ℕ) : ∀ P∈ primeBand K 2 z, 2≤ P.natDegree := by
    intro P hp
    obtain ⟨d,hd,hm⟩ := mem_biUnion.mp hp
    exact (mem_monicIrredFinsetK_iff.mp hm).2.2 ▸ (mem_Icc.mp hd).1
  have V0 : 0≤ V := by
    unfold V
    have hL := m0 L
    have hR := m0 R
    unfold rate
    positivity
  have Zbound : Z ≤ q^m*V*(∑ T∈ tags K n zF,tagMass A T)*(∑ U∈ tags K n zY,tagMass E U) := by
    unfold Z
    conv_rhs =>
      rw [mul_assoc (q^m*V), sum_mul]
      simp only [mul_sum]
    apply sum_le_sum
    intro T hT
    apply sum_le_sum
    intro U hU
    by_cases cop : IsCoprime (tagPoly T) (tagPoly U)
    · rw [ite_eq_left cop]
      have dCap : (tagPoly T).natDegree≤ n/100 := (tagPoly_degree hT).trans_le (mem_filter.mp hT).2
      have mCap : (tagPoly U).natDegree≤ n/100 := (tagPoly_degree hU).trans_le (mem_filter.mp hU).2
      have bud : (tagPoly T).natDegree+(tagPoly U).natDegree+12*max zF zY≤ m := by omega
      have cert := actual_merged_sieve (tagPoly_monic hT) (tagPoly_monic hU) cop h0 hadm
        bud f' y' (fun P=> le_min (by norm_num) (f0 P)) (fun P=> min_le_left _ _)
          (fun P=> le_min (by norm_num) (y0 P)) (fun P=> min_le_left _ _) rbud
      dsimp only at cert
      rw [tagPoly_support hT,tagPoly_support hU] at cert
      have c := mul_le_mul_of_nonneg_left cert
        (show 0≤(B^202)^T.card*(C^202)^U.card by positivity)
      refine c.trans_eq ?_
      have factor := tagCoefficient' (m:=m) hT hU B C (by omega)
      calc
        _ = (((B^202)^T.card*(C^202)^U.card) *
            q^(m-((tagPoly T).natDegree+(tagPoly U).natDegree))*(2:ℝ)^(T.card+U.card))*V := by
          unfold V
          ring
        _ = _ := by rw [factor]; dsimp only [A,E]; ring
    · rw [ite_eq_right cop]
      exact mul_nonneg (mul_nonneg (by positivity) V0)
        (mul_nonneg (tagMass_nonneg A0 _) (tagMass_nonneg E0 _))
  have subF : tags K n zF ⊆ (primeBand K (zF+1) n).powerset := filter_subset _ _
  have M_F := (sum_le_sum_of_subset_of_nonneg subF (fun T _ _ => tagMass_nonneg A0 T)).trans
    (packed_tag_euler (K:=K) (n:=n) (z:=zF) (by omega) A0)
  have subY : tags K n zY ⊆ (primeBand K (zY+1) n).powerset := filter_subset _ _
  have M_Y := (sum_le_sum_of_subset_of_nonneg subY (fun T _ _ => tagMass_nonneg E0 T)).trans
    (packed_tag_euler (K:=K) (n:=n) (z:=zY) (by omega) E0)
  have mf := degreeTwo_mertens (K:=K) zF
  have my := degreeTwo_mertens (K:=K) zY
  have w0 : (0:ℝ)≤18*(1+rate 4 1) := by unfold rate; positivity
  have Vf : V ≤ (18*(1+rate 4 1))*
      ((2*Real.exp 4/((zF:ℝ)+1))*(2*Real.exp 4/((zY:ℝ)+1)))*movingSingular h := by
    unfold V
    rw [mul_assoc (18*(1+rate 4 1))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul mf my (m0 R) (by positivity)) w0) S0
  have H := unequal_pair_packing (h:=h) hmN zF zY f y hB hC f0 fB y0 yC f1 y1
  change _≤ K1*Z at H
  apply (div_le_div_of_nonneg_right H (show 0≤ q^m by positivity)).trans
  have R_F : 0≤∑ T∈ tags K n zF,tagMass A T := sum_nonneg fun T _ => tagMass_nonneg A0 T
  have R_Y : 0≤∑ T∈ tags K n zY,tagMass E T := sum_nonneg fun T _ => tagMass_nonneg E0 T
  have ZZ := Zbound.trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left Vf (show 0≤ q^m by positivity))
      M_F R_F (by positivity))
    M_Y R_Y (by positivity))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ZZ K10) (show 0≤ q^m by positivity)).trans_eq ?_
  unfold K0 K1
  field_simp

end
end SuperPolyChar2.Part64

end Part64CollarHeavyArithmetic

