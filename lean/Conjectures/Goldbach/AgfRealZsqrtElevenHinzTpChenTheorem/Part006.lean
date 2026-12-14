import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part004
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part006.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzDivisorMoment
open HinzVaughan HinzMobius HinzDivisorEnergy GoldenTypeI
open scoped Classical BigOperators
abbrev Id := Ideal GI
noncomputable def bounded (X : ℝ) : Finset Id :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S:=GI) ⌊X⌋₊).toFinset).filter (· ≠ ⊥)

theorem mem_bounded {X : ℝ} (hX : 0 ≤ X) {i : Id} :
    i∈bounded X ↔ i≠⊥ ∧ normI i ≤ X := by
  simp only [bounded,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  rw [Nat.le_floor_iff hX,Ideal.absNorm_eq_natCard]
  exact and_comm

theorem normI_le_of_dvd {a b : Id} (hb : b≠⊥) (h : a∣b) : normI a≤normI b := by
  dsimp only [normI]
  simp only [←Ideal.absNorm_eq_natCard,Nat.cast_le]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hb)) (map_dvd Ideal.absNorm h)

noncomputable def divs (i : Id) := (bounded (normI i)).filter (· ∣ i)
theorem mem_divs {i a : Id} (hi : i≠⊥) : a∈divs i ↔ a∣i := by
  rw [divs,Finset.mem_filter,mem_bounded (zero_le_one.trans (normI_ge_one hi))]
  refine ⟨fun h=>h.2,fun h=>⟨⟨?_,normI_le_of_dvd hi h⟩,h⟩⟩
  rintro rfl; exact hi (zero_dvd_iff.mp h)

theorem card_real {r s X : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (hX : 0<X) (S : Finset Id) (hS : ∀ i∈S, i≠⊥ ∧ normI i≤X) :
    (S.card:ℝ) ≤ 3*X+1 := by
  have h : (S.card:ℝ) ≤ (⌊3*X⌋₊:ℝ)+1 := by
    exact_mod_cast nonzero_ideal_count_le htr hnm hr hX S hS
  linarith [Nat.floor_le (show 0≤3*X by linarith)]


theorem harmonic_dyadic {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (k : ℕ) (S : Finset Id) (hS : ∀ i∈S, i≠⊥ ∧ normI i ≤ (2:ℝ)^k) :
    ∑ i∈S,(normI i)⁻¹ ≤ 8*((k:ℝ)+1) := by
  induction k generalizing S with
  | zero =>
    have hc := card_real htr hnm hr (by norm_num : (0:ℝ)<1) S (by simpa using hS)
    calc
      _ ≤ ∑ _i∈S,(1:ℝ) := Finset.sum_le_sum (fun i hi=>inv_le_one_of_one_le₀ (normI_ge_one (hS i hi).1))
      _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul,mul_one,Nat.cast_zero]; linarith
  | succ k ih =>
    let M := (2:ℝ)^k
    have hm : 1≤M := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    have hp : 0<M := zero_lt_one.trans_le hm
    let P (i : Id) := normI i ≤ M
    let T := S.filter fun i=>¬P i
    have hc : (T.card:ℝ)≤3*(M*2)+1 := card_real htr hnm hr (by positivity) T (by
      intro i hi; simpa [M,pow_succ] using hS i (Finset.mem_filter.mp hi).1)
    have htail : ∑ i∈T,(normI i)⁻¹ ≤ 8 := by
      calc
        _ ≤ ∑ _i∈T,M⁻¹ := Finset.sum_le_sum (by
          intro i hi; exact inv_anti₀ hp (le_of_not_ge (Finset.mem_filter.mp hi).2))
        _ = (T.card:ℝ)/M := by simp [div_eq_mul_inv]
        _ ≤ _ := (div_le_iff₀ hp).mpr (by linarith)
    have hhead := ih (S.filter P) (by
      intro i hi; exact ⟨(hS i (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩)
    rw [←Finset.sum_filter_add_sum_filter_not S P]
    change _ + (∑ i∈T,(normI i)⁻¹) ≤ _
    push_cast; linarith

theorem harmonic_ideal {r s X : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (hX : 1≤X) (S : Finset Id) (hS : ∀ i∈S, i≠⊥ ∧ normI i≤X) :
    ∑ i∈S,(normI i)⁻¹ ≤ 8*(3+1/Real.log 2)*(1+Real.log X) := by
  obtain ⟨k,hk,hk'⟩ := choose_dyadic_depth X hX
  have h := harmonic_dyadic htr hnm hr k S (by
    intro i hi; exact ⟨(hS i hi).1,(hS i hi).2.trans hk.le⟩)
  linarith


theorem ideal_box_pack (o : Bool) {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hW : 0<W) (hH : 0<H) (J : Id) (hJ : J≠⊥) (S : Finset GI)
    (hS : ∀ z∈S, z∈J ∧ 0≤σ r z ∧ σ r z≤W ∧ 0≤axis o s z ∧ axis o s z≤H) :
    S.card ≤ ⌊W*H/normI J⌋₊+1 := by
  obtain ⟨d,hd⟩ := (inferInstance : J.IsPrincipal).principal
  change J=Ideal.span ({d}:Set GI) at hd
  have hd0 : d≠0 := by rintro rfl; exact hJ (hd.trans Ideal.span_singleton_zero)
  obtain ⟨q,hq,hrq,hsq,harea,_,_⟩ := balanced_modulus_associate htr hnm hr1 hW hH hd0
  have hqJ : Ideal.span ({q}:Set GI)=J := hq.trans hd.symm
  let f (z : GI) := if h : q∣z then h.choose else 0
  have hf {z} (hz : z∈S) : z=q*f z := by
    have hdv := Ideal.mem_span_singleton.mp (hqJ ▸ (hS z hz).1)
    simpa only [f,dite_eq_left hdv] using hdv.choose_spec
  have hinj : Set.InjOn f S := by intro a ha b hb he; rw [hf ha,hf hb,he]
  have hr : r*r=2+6*r := by linear_combination r*htr-hnm
  have hs : s*s=2+6*s := by linear_combination s*htr-hnm
  have hcap := oriented_rectangle_pack (orient o (σ s q)) (L:=0) (V:=0) htr hnm (div_pos hW hrq).le (div_pos hH hsq) (S.image f) (by
    intro v hv; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    have hz' := (hS z hz).2
    rw [hf hz,σ_mul hr,axis_mul o hs] at hz'
    simp only [zero_add,le_div_iff₀ hrq,le_div_iff₀ hsq]
    exact ⟨nonneg_of_mul_nonneg_right hz'.1 hrq, by linarith [hz'.2.1],
      nonneg_of_mul_nonneg_right hz'.2.2.1 hsq, by linarith [hz'.2.2.2]⟩)
  rw [Finset.card_image_of_injOn hinj,harea] at hcap
  simpa only [normI,hd,GoldenModulus.GMod] using hcap

abbrev Triple := Id×Id×Id
noncomputable def joinCode (v : Id×Id) : Triple :=
  let g := v.1⊔v.2
  (g,quotI v.1 g,quotI v.2 g)
def prod₃ (h : Triple) := h.1*h.2.1*h.2.2

theorem code_rec (a b : Id) : a=(joinCode (a,b)).1*(joinCode (a,b)).2.1 ∧
    b=(joinCode (a,b)).1*(joinCode (a,b)).2.2 :=
  ⟨quotI_spec le_sup_left,quotI_spec le_sup_right⟩

theorem code_injective : Function.Injective joinCode := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  exact Prod.ext (by rw [(code_rec a b).1,(code_rec c d).1,he])
    (by rw [(code_rec a b).2,(code_rec c d).2,he])

theorem code_prod {i a b : Id} (hi : i≠⊥) (ha : a∣i) (hb : b∣i) :
    prod₃ (joinCode (a,b)) ∣ i := by
  let g := a⊔b
  let x := quotI a g
  let y := quotI b g
  have h0 : a≠0 := by rintro rfl; exact hi (zero_dvd_iff.mp ha)
  have hg0 : g≠0 := by
    intro h; exact h0 (le_bot_iff.mp (show a≤⊥ from (show a≤g from le_sup_left).trans h.le))
  have hax : a = g*x := quotI_spec le_sup_left
  have hby : b = g*y := quotI_spec le_sup_right
  have he : a⊓b = g*x*y := mul_left_cancel₀ hg0 (calc
    g*(a⊓b) = a*b := Ideal.sup_mul_inf a b
    _ = g*(g*x*y) := by rw [hax,hby]; ring)
  change g*x*y∣i
  rw [←he]
  exact Ideal.dvd_iff_le.mpr (le_inf (Ideal.dvd_iff_le.mp ha) (Ideal.dvd_iff_le.mp hb))

def prin (z : GI) : Id := Ideal.span ({z}:Set GI)
theorem prin_ne {z : GI} (hz : z≠0) : prin z≠⊥ := by
  exact mt Ideal.span_singleton_eq_bot.mp hz

theorem norm_prin {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) {z : GI}
    (hrz : 0≤σ r z) (hsz : 0≤σ s z) : normI (prin z)=σ r z*σ s z := by
  rw [normI,prin,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,
    σ_norm htr hnm,abs_of_nonneg (mul_nonneg hrz hsz)]

theorem norm_prin_abs {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (a : GI) :
    normI (prin a) = |σ r a| * |σ s a| := by
  rw [normI,prin,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,
    σ_norm ht hn,abs_mul]

theorem norm_prin_axis (o : Bool) {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) {a : GI}
    (hr : 0 ≤ σ r a) (hs : 0 ≤ axis o s a) : normI (prin a) = σ r a * axis o s a := by
  rw [norm_prin_abs ht hn,abs_of_nonneg hr]
  have he : |axis o s a| = |σ s a| := by cases o <;> simp [axis]
  rw [← he,abs_of_nonneg hs]

def triples (B : Finset Id) := B.product (B.product B)
theorem tau2_charge {z : GI} (hz : z≠0) {X : ℝ} (hX : 0≤X) (hzX : normI (prin z)≤X) :
    (((divs (prin z)).card : ℝ)^2) ≤
    ∑ v∈triples (bounded X), if z∈prod₃ v then (1:ℝ) else 0 := by
  let D := divs (prin z)
  let B := bounded X
  let P := (triples B).filter (fun v=>z∈prod₃ v)
  have maps : Set.MapsTo joinCode (D.product D) P := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have hdiv := code_prod (prin_ne hz) ((mem_divs (prin_ne hz)).mp ha) ((mem_divs (prin_ne hz)).mp hb)
    let v := joinCode (a,b)
    have hdx (j : Id) (hj : j∣prod₃ v) : j∈B := by
      have hd := dvd_trans hj hdiv
      have hj0 : j≠0 := by rintro rfl; exact prin_ne hz (zero_dvd_iff.mp hd)
      exact (mem_bounded hX).mpr ⟨hj0,(normI_le_of_dvd (prin_ne hz) hd).trans hzX⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hdx v.1 ?_,Finset.mem_product.mpr ⟨hdx v.2.1 ?_,hdx v.2.2 ?_⟩⟩,
      (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdiv)⟩
    · exact ⟨v.2.1*v.2.2,by simp [prod₃,mul_assoc]⟩
    · exact ⟨v.1*v.2.2,by simp [prod₃,mul_comm,mul_left_comm]⟩
    · exact ⟨v.1*v.2.1,by simp [prod₃,mul_comm]⟩
  have hcard := Finset.card_le_card_of_injOn joinCode maps code_injective.injOn
  change (D ×ˢ D).card ≤ P.card at hcard
  rw [Finset.card_product] at hcard
  rw [Finset.sum_boole]
  change (D.card:ℝ)^2 ≤ (P.card:ℝ)
  rw [sq]
  exact_mod_cast hcard


theorem triple_reciprocal (B : Finset Id) :
    (∑ v∈triples B,(normI (prod₃ v))⁻¹) = (∑ i∈B,(normI i)⁻¹)^3 := by
  change (∑ v∈B ×ˢ (B ×ˢ B),_) = _
  simp_rw [Finset.sum_product]
  simp only [prod₃,normI_mul,mul_inv_rev]
  rw [show (∑ i∈B,(normI i)⁻¹)^3 =
    (∑ i∈B,(normI i)⁻¹)*((∑ i∈B,(normI i)⁻¹)*(∑ i∈B,(normI i)⁻¹)) by ring]
  simp only [Finset.sum_mul, Finset.mul_sum]


theorem tau2_element_box (o : Bool) {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hW : 0<W) (hH : 0<H) (hX : 1≤W*H) (S : Finset GI)
    (hS : ∀ z∈S, z≠0 ∧ 0≤σ r z ∧ σ r z≤W ∧ 0≤axis o s z ∧ axis o s z≤H) :
    (∑ z∈S,((divs (prin z)).card : ℝ)^2) ≤
      2*(W*H)*(8*(3+1/Real.log 2)*(1+Real.log (W*H)))^3 := by
  let X := W*H
  let B := bounded X
  have hx : 0<X := mul_pos hW hH
  have hNx {z} (hz : z∈S) : normI (prin z) ≤ X := by
    have H := hS z hz
    rw [norm_prin_axis o htr hnm H.2.1 H.2.2.2.1]
    exact mul_le_mul H.2.2.1 H.2.2.2.2 H.2.2.2.1 hW.le
  have Hmass (v : Triple) (hv : v∈triples B) :
      (∑ z∈S, if z∈prod₃ v then (1:ℝ) else 0) ≤ 2*X*(normI (prod₃ v))⁻¹ := by
    let A := prod₃ v
    let T := S.filter (fun z=>z∈A)
    have hv1 := Finset.mem_product.mp hv
    have hv2 := Finset.mem_product.mp hv1.2
    have HA : A≠0 := mul_ne_zero (mul_ne_zero ((mem_bounded hx.le).mp hv1.1).1
      ((mem_bounded hx.le).mp hv2.1).1) ((mem_bounded hx.le).mp hv2.2).1
    have hAp : 0<normI A := zero_lt_one.trans_le (normI_ge_one HA)
    rw [Finset.sum_boole]
    change (T.card:ℝ) ≤ 2*X*(normI A)⁻¹
    by_cases hne : T.Nonempty
    · obtain ⟨w,hw⟩ := hne
      obtain ⟨hwS,hwA⟩ := Finset.mem_filter.mp hw
      have hd : A∣prin w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hwA)
      have hN := (normI_le_of_dvd (prin_ne (hS w hwS).1) hd).trans (hNx hwS)
      have hcap := ideal_box_pack o htr hnm hr1 hW hH A HA T (by
        intro z hz; obtain ⟨hzS,hzA⟩ := Finset.mem_filter.mp hz
        exact ⟨hzA,(hS z hzS).2⟩)
      have hreal : (T.card:ℝ) ≤ (⌊X/normI A⌋₊:ℝ)+1 := by exact_mod_cast hcap
      have hf := Nat.floor_le (show 0≤X/normI A from div_nonneg hx.le hAp.le)
      have hu : 1≤X/normI A := (one_le_div hAp).mpr hN
      rw [←div_eq_mul_inv,mul_div_assoc]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
  have hsum := harmonic_ideal htr hnm hr1 hX B (fun _ hi=>(mem_bounded hx.le).mp hi)
  calc
    _ ≤ ∑ z∈S,∑ v∈triples B, if z∈prod₃ v then (1:ℝ) else 0 :=
      Finset.sum_le_sum (fun z hz=>tau2_charge (hS z hz).1 hx.le (hNx hz))
    _ = ∑ v∈triples B,∑ z∈S,if z∈prod₃ v then (1:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ v∈triples B,2*X*(normI (prod₃ v))⁻¹ := Finset.sum_le_sum Hmass
    _ = 2*X*(∑ i∈B,(normI i)⁻¹)^3 := by rw [←Finset.mul_sum,triple_reciprocal]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun i hi=>
      inv_nonneg.mpr (zero_le_one.trans (normI_ge_one ((mem_bounded hx.le).mp hi).1))) hsum 3)
      (by positivity)
end Zsqrt3Chen.HinzDivisorMoment

end

namespace Zsqrt3Chen.HinzMitsuiUnweightedSector
noncomputable def idealDensity (r s : ℝ) := Real.log ((1+3*r)^2)/(r-s)
end Zsqrt3Chen.HinzMitsuiUnweightedSector

namespace Zsqrt3Chen.HinzMitsuiNormGrouping
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiUnweightedSector

open scoped Classical BigOperators
open Filter Asymptotics

theorem normI_eq_absNorm (J : Ideal GI) : normI J=(Ideal.absNorm J:ℝ) := by
  rw [normI,Ideal.absNorm_eq_natCard]

noncomputable def normFiber (n : ℕ) : Finset (Ideal GI) :=
  (bounded n).filter (fun J=>Ideal.absNorm J=n)

theorem mem_normFiber {n : ℕ} {J : Ideal GI} :
    J∈normFiber n ↔ J≠⊥ ∧ Ideal.absNorm J=n := by
  rw [normFiber,Finset.mem_filter,mem_bounded (Nat.cast_nonneg n),normI_eq_absNorm]
  constructor
  · exact fun ⟨⟨h₀,_⟩,he⟩=>⟨h₀,he⟩
  · rintro ⟨h₀,rfl⟩
    exact ⟨⟨h₀,le_rfl⟩,rfl⟩


theorem group_by_norm {X : ℝ} (hX : 0≤X) (f : Ideal GI→ℂ) :
    (∑ n∈Finset.Icc 1 ⌊X⌋₊, ∑ J∈normFiber n,f J) = ∑ J∈bounded X,f J := by
  have hmap (J : Ideal GI) (hJ : J ∈ bounded X) :
      Ideal.absNorm J ∈ Finset.Icc 1 ⌊X⌋₊ := by
    obtain ⟨h₀,hN⟩ := (mem_bounded hX).mp hJ
    have hN₁ := HinzDivisorEnergy.normI_ge_one h₀
    rw [normI_eq_absNorm] at hN hN₁
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hN₁,(Nat.le_floor_iff hX).mpr hN⟩
  have hF (n : ℕ) (hn : n∈Finset.Icc 1 ⌊X⌋₊) :
      normFiber n=(bounded X).filter (fun J=>Ideal.absNorm J=n) := by
    ext J; rw [mem_normFiber,Finset.mem_filter,mem_bounded hX,normI_eq_absNorm]
    constructor
    · rintro ⟨h₀,rfl⟩
      exact ⟨⟨h₀,(Nat.le_floor_iff hX).mp (Finset.mem_Icc.mp hn).2⟩,rfl⟩
    · rintro ⟨⟨h₀,_⟩,he⟩
      exact ⟨h₀,he⟩
  calc
    _ = ∑ n∈Finset.Icc 1 ⌊X⌋₊, ∑ J∈(bounded X).filter (fun J=>Ideal.absNorm J=n),f J := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hF n hn]
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap f

end Zsqrt3Chen.HinzMitsuiNormGrouping
