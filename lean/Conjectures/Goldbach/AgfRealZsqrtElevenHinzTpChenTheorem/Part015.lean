import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part006
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part013

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part015.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzAssociateBound
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy GoldenTypeI
open scoped Classical BigOperators

theorem associates_separated {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) {a b : GI}
    (ha : 0<σ r a) (has : 0<σ s a) (hb : 0<σ s b)
    (he : prin a=prin b) (hlt : σ r a<σ r b) :
    2*σ r a ≤ σ r b := by
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  have hr : r*r=2+6*r := by linear_combination r*htr-hnm
  have hs : s*s=2+6*s := by linear_combination s*htr-hnm
  have hx : σ r a*σ r (u:GI)=σ r b := (σ_mul hr a u).symm.trans (congrArg (σ r) hu)
  have hy : σ s a*σ s (u:GI)=σ s b := (σ_mul hs a u).symm.trans (congrArg (σ s) hu)
  have hru : 1<σ r (u:GI) := by
    apply lt_of_mul_lt_mul_left _ ha.le; rw [hx,mul_one]; exact hlt
  have hsu : 0<σ s (u:GI) := pos_of_mul_pos_right (hy.symm ▸ hb) has.le
  have hp := (HinzBridge.frozen_pos_iff (a:=((u:GI).re:ℝ)) (b:=((u:GI).im:ℝ)) htr hnm).mpr
    ⟨zero_lt_one.trans hru,hsu⟩
  have huT : 0<2*(u:GI).re+6 *(u:GI).im := by exact_mod_cast hp.1
  have huN : 0<QuadraticAlgebra.norm (u:GI) := by
    rw [QuadraticAlgebra.norm_def]
    exact_mod_cast hp.2
  have hh := HinzBridge.ordered_positive_units_double htr hnm (1:GIˣ) u
    (by change 0<(2:ℤ) ∧ 0<(1:ℤ); norm_num) ⟨huT,huN⟩
    (by change (1:ℤ)+(0:ℤ)*r<σ r (u:GI); push_cast; simpa using hru)
  change 2*((1:ℤ)+(0:ℤ)*r)<σ r (u:GI) at hh
  push_cast at hh
  have h2 : 2≤σ r (u:GI) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]


theorem equal_ideal_box_count {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hH : 0<H)
    (K : ℕ) (hK : W*H<(2:ℝ)^K) (A : Finset GI) (I : Ideal GI)
    (hA : ∀ a∈A,prin a=I ∧ 0<σ r a ∧ σ r a≤W ∧ 0<σ s a ∧ σ s a≤H) : A.card≤K := by
  by_cases hne : A.Nonempty
  · let T:=A.image (σ r)
    have hinj : Set.InjOn (σ r) A := by
      intro a ha b hb he
      by_contra hab
      have hs : |σ s a-σ s b|≤H := abs_le.mpr ⟨by linarith [(hA a ha).2.2.2.1,(hA b hb).2.2.2.2],
        by linarith [(hA b hb).2.2.2.1,(hA a ha).2.2.2.2]⟩
      have hsep:=golden_strip_separation htr hnm hH hab hs
      change 1/H ≤ |σ r a-σ r b| at hsep
      rw [he,sub_self,abs_zero] at hsep
      exact (not_lt_of_ge hsep) (by positivity)
    have hbounds (y : ℝ) (hy : y∈T) : 1/H≤y ∧ y≤W := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      have H:=hA a ha
      have ha0 : a≠0 := by rintro rfl; simpa [σ] using H.2.1
      have hp := normI_ge_one (prin_ne ha0)
      rw [norm_prin htr hnm H.2.1.le H.2.2.2.1.le] at hp
      exact ⟨(div_le_iff₀ hH).mpr (hp.trans (mul_le_mul_of_nonneg_left H.2.2.2.2 H.2.1.le)),H.2.2.1⟩
    have hsep (a : ℝ) (ha : a∈T) (b : ℝ) (hb : b∈T) (h : a<b) : 2*a≤b := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
      exact associates_separated htr hnm (hA u hu).2.1 (hA u hu).2.2.2.1 (hA v hv).2.2.2.1
        ((hA u hu).1.trans (hA v hv).1.symm) h
    have hh:=HinzBridge.finite_geometric_spacing T (hne.image _) hbounds hsep
    change (2:ℝ)^(A.image (σ r)).card.pred*(1/H)≤W at hh
    rw [Finset.card_image_of_injOn hinj,mul_one_div] at hh
    have he:=((div_le_iff₀ hH).mp hh).trans_lt hK
    have hct: A.card.pred<K := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp he
    change A.card - 1 < K at hct
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

end Zsqrt3Chen.HinzAssociateBound

end

section
namespace Zsqrt3Chen.HinzBadPrimePowers
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzAssociateBound GoldenTypeI
open UniqueFactorizationMonoid
open scoped Classical BigOperators

theorem nonunit_prime_support {q : Ideal GI} (hq : q≠⊥) {n : GI} {p : Ideal GI} (hp : Prime p)
    {k : ℕ} (he : prin n=p^(k+1)) (hn : ¬IsUnit (Ideal.Quotient.mk q n)) : p∣q := by
  let f:=Ideal.Quotient.mk q
  have hne : Ideal.span ({f n}:Set (GI ⧸ q))≠⊤ := mt Ideal.span_singleton_eq_top.mp hn
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ hne
  let m:=M.comap f
  have hmQ : q≤m := fun a ha=>by
    change f a∈M
    rw [show f a=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact M.zero_mem
  have hm0 : m≠⊥ := fun he'=> hq (le_bot_iff.mp (he' ▸ hmQ))
  letI : M.IsMaximal := hM
  have hm : Prime m := (Ideal.prime_iff_isPrime hm0).mpr (Ideal.comap_isPrime f M)
  have hmn : prin n≤m := (Ideal.span_singleton_le_iff_mem _).mpr (show f n∈M from (Ideal.span_singleton_le_iff_mem M).mp hle)
  have hmdiv : m∣p^(k+1) := he ▸ (Ideal.dvd_iff_le.mpr hmn)
  have hmm := associated_iff_eq.mp (hm.irreducible.associated_of_dvd hp.irreducible (hm.dvd_of_dvd_pow hmdiv))
  exact Ideal.dvd_iff_le.mpr (hmm ▸ hmQ)

theorem two_le_prime_norm {p : Ideal GI} (hp : Prime p) : 2≤normI p := by
  have h0 : Ideal.absNorm p ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have h1 : Ideal.absNorm p ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (fun h=>hp.not_isUnit (Ideal.isUnit_iff.mpr h))
  simp only [normI,←Ideal.absNorm_eq_natCard]
  exact_mod_cast (show 2≤Ideal.absNorm p by omega)

theorem normI_pow (p : Ideal GI) (k : ℕ) : normI (p^k)=(normI p)^k := by
  simp only [normI,←Ideal.absNorm_eq_natCard,map_pow,Nat.cast_pow]

theorem prime_power_exponent {p : Ideal GI} (hp : Prime p) {k K : ℕ}
    (h : normI (p^(k+1))<(2:ℝ)^K) : k+1<K := by
  rw [normI_pow] at h
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
    ((pow_le_pow_left₀ (by norm_num) (two_le_prime_norm hp) _).trans_lt h)

theorem fixed_prime_box_count {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hH : 0<H)
    (K : ℕ) (hK : W*H<(2:ℝ)^K) (A : Finset GI) (p : Ideal GI) (hp : Prime p)
    (hA : ∀ n∈A,(∃ k : ℕ,prin n=p^(k+1)) ∧ 0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H) :
    A.card≤K*K := by
  let f (k : ℕ) := A.filter (fun n=>prin n=p^(k+1))
  have hf (k : ℕ) : (f k).card≤K := by
    apply equal_ideal_box_count htr hnm hH K hK (f k) (p^(k+1))
    intro n hn
    obtain ⟨h,nhe⟩:= Finset.mem_filter.mp hn; exact ⟨nhe,(hA n h).2⟩
  have hsub : A⊆(Finset.range K).biUnion f := by
    intro n hn
    obtain ⟨⟨k,he⟩,hr,hrW,hs,hsH⟩:=hA n hn
    have hx : normI (prin n)≤W*H := (norm_prin htr hnm hr.le hs.le) ▸
      (mul_le_mul hrW hsH hs.le (hr.le.trans hrW))
    have hk:=prime_power_exponent hp (he ▸ hx.trans_lt hK)
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hn,he⟩⟩
  have hc := Finset.card_biUnion_le_card_mul (Finset.range K) f K (fun k _=>hf k)
  exact (Finset.card_le_card hsub).trans (by simpa using hc)
end Zsqrt3Chen.HinzBadPrimePowers

end
section
namespace Zsqrt3Chen.GoldenTypeI
open GoldenModulus (GMod)
open HinzVaughan (normI)
open scoped Classical BigOperators

noncomputable def typeIConstant (D : ℕ) : ℝ :=
  let F := 3+1/Real.log 2
  8*(2*(D:ℝ)*F+816*(D:ℝ)*F^2+204*(3+(D:ℝ))*F^2)


theorem hinz_typeI_quadratic {r s W H U Q : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H)
    (hU : 1≤U) (hQ : 1≤Q) (A B E : ℕ) (hB : 2*E+A+9≤B)
    (hU' : U≤(1+Real.log (W*H))^E) (hQ' : Q≤Real.sqrt (W*H)/(1+Real.log (W*H))^B)
    (D : Finset GZ) (hd : ∀ d∈D, d≠0 ∧ 1 < Nat.card (GMod d) ∧ normI (Ideal.span {d})≤Q)
    (hdist : (D : Set GZ).InjOn fun d => Ideal.span ({d} : Set GZ))
    (J : ∀ d : GZ, Finset (MulChar (GMod d) ℂ))
    (hJ : ∀ d∈D, ∀ χ∈J d, GoldenGauss.PrimitiveOnCongruenceKernels χ) :
    ∃ I : Finset (Ideal GZ),
      (∀ a, a∈I ↔ a≠⊥ ∧ normI a≤U) ∧
      let T (d : GZ) (χ : MulChar (GMod d) ℂ) (x y : ℝ) : ℂ :=
        actualS1 htr hnm hW hH U x y χ+actualS2 htr hnm hW hH I x y χ+
        actualS3 htr hnm hW hH I x y χ
      ∃ X Y : ∀ d : GZ, MulChar (GMod d) ℂ → ℝ,
        (∀ d χ x y, ‖T d χ x y‖ ≤ ‖T d χ (X d χ) (Y d χ)‖) ∧
        (∑ d ∈ D, charMean (J d) (fun χ => T d χ (X d χ) (Y d χ))) ≤
          typeIConstant E*(W*H)/(1+Real.log (W*H))^(A+3) := by
  obtain ⟨I,hI⟩ := exists_all_small_ideals htr hnm hr1 (zero_lt_one.trans_le hU)
  obtain ⟨K,hK,hbudget⟩ := actual_typeI_choose_range hWH hU hQ A B E hB hU' hQ'
  obtain ⟨X,Y,hXY,hM⟩ := actualS123_max_moduli htr hnm hr1 hW hH hWH hU hQ K hK D
    (fun d h => ⟨(hd d h).1,(hd d h).2.2⟩) hdist J
    (fun d h χ hc => genuine_primitive_ne_one (hd d h).1 (hd d h).2.1 (hJ d h χ hc))
    I (fun a ha => (hI a).mp ha)
  exact ⟨I,hI,X,Y,hXY,hM.trans hbudget⟩

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce)
open scoped Classical BigOperators


theorem residue_box_count {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d≠0) (a : GMod d) :
    fiberCount (cellPoints htr hnm L V hW hH) a ≤
      ⌊W*H/(Nat.card (GMod d) : ℝ)⌋₊+1 := by
  obtain ⟨q,hq,hrq,hsq⟩ := positive_modulus_associate htr hnm hd
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I:=Ideal.span {d}) a
  rw [fiber_count_cell htr hnm hW hH hq hrq hsq p]
  have hp : (Nat.card (GMod d) : ℝ) = σ r q*|σ s q| := by
    have ha : Nat.card (GMod d) = Nat.card (GMod q) := by unfold GMod; rw [hq]
    rw [ha,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
      abs_mul,abs_of_pos hrq]
  have he : W/σ r q*(H/|σ s q|) = W*H/(Nat.card (GMod d) : ℝ) := by rw [hp]; ring
  rw [←he]
  apply oriented_rectangle_pack (orient false (σ s q)) htr hnm (div_pos hW hrq).le (div_pos hH hsq)
  intro n hn
  obtain ⟨x0,x1,y0,y1⟩ := (mem_oriented_cellPoints ..).mp hn
  exact ⟨x0.le,x1,y0.le,y1⟩

end Zsqrt3Chen.GoldenTypeI

end
