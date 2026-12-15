import Conjectures.Goldbach.Anon16Fermat5p41.Part7Support

noncomputable section
namespace Fermat541.C41
open NumberField IsDedekindDomain Fermat541.Cert Fermat541.UnitCert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

abbrev Other (b : 𝓞 K) :=
  {v : HeightOneSpectrum (𝓞 K) // (5:𝓞 K) ∈ v.asIdeal ∧ 1+b^2 ∉ v.asIdeal}

local instance : Fintype (Other b) := by
  classical
  have h : Ideal.span {(5:𝓞 K)} ≠ 0 := by simp
  have hs : {v : HeightOneSpectrum (𝓞 K) | (5:𝓞 K) ∈ v.asIdeal ∧ 1+b^2 ∉ v.asIdeal}.Finite :=
    (Ideal.finite_factors h).subset (fun v hv => Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hv.1))
  exact hs.fintype

theorem degree_twenty (hb : b^41=2) (v : Other b) : 5^20 ≤ v.val.asIdeal.absNorm := by
  classical
  let P := v.val.asIdeal
  let _ : P.IsMaximal := v.val.isPrime.isMaximal v.val.ne_bot
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let _ : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient v.val.ne_bot
  let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have h5 : (5 : 𝓞 K ⧸ P)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk P) 5]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr v.property.1
  let _ : CharP (𝓞 K ⧸ P) 5 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa using h5)
  let x := -(Ideal.Quotient.mk P b)^2
  have hx : x^41 = 1 := by
    unfold x
    rw [Odd.neg_pow (by decide : Odd 41),←pow_mul,Nat.mul_comm 2 41,pow_mul,←map_pow,hb,map_ofNat]
    linear_combination -h5
  have hxne : x ≠ 1 := by
    intro he
    apply v.property.2
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=P)).mp
    rw [map_add,map_one,map_pow]
    unfold x at he
    linear_combination -he
  have h41 : 41 ∣ Fintype.card (𝓞 K ⧸ P)-1 := by
    let _ : Fact (Nat.Prime 41) := ⟨by decide⟩
    have ho : orderOf x = 41 := orderOf_eq_prime hx hxne
    rw [←ho, orderOf_dvd_iff_pow_eq_one]
    apply FiniteField.pow_card_sub_one_eq_one
    intro h
    rw [h,zero_pow (by decide : 41 ≠ 0)] at hx
    exact zero_ne_one hx
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨d,_,hd⟩ := FiniteField.card (𝓞 K ⧸ P) 5
  rw [hd] at h41 hq
  change 5^20 ≤ P.absNorm
  rw [hq]
  apply Nat.pow_le_pow_right (by decide)
  have hd' := d.pos
  by_contra! h
  have hl : 1 ≤ (d:ℕ) := hd'
  generalize (d:ℕ) = n at hl h41 h
  interval_cases n <;> norm_num at h41

theorem other_count (hd : Module.finrank ℚ K = 41) (hb : b^41=2) :
    Fintype.card (Other b) ≤ 2 := by
  classical
  have h : (∏ v : Other b, v.val.asIdeal) ∣ Ideal.span {(5:𝓞 K)} := by
    apply Fintype.prod_dvd_of_coprime
    · exact fun v w h => v.val.isCoprime_of_ne w.val (fun e => h (Subtype.ext e))
    · intro v
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr v.property.1)
  have hn := map_dvd Ideal.absNorm h
  have hq : Ideal.absNorm (Ideal.span {(5:𝓞 K)}) = 5^41 := by
    rw [show (5:𝓞 K) = ((5:ℕ):𝓞 K) by norm_num, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank,hd]
  rw [map_prod,hq] at hn
  have hl : (5^20)^Fintype.card (Other b) ≤ 5^41 := by
    apply le_trans _ (Nat.le_of_dvd (by decide) hn)
    simpa only [Finset.prod_const,Finset.card_univ] using
      (Finset.prod_le_prod (s:=Finset.univ) (fun v _ => degree_twenty hb v))
  rw [←pow_mul] at hl
  have := (pow_le_pow_iff_right₀ (by decide : 1 < (5:ℕ))).mp hl
  omega

open WithZero

theorem toggle {x : ℤᵐ⁰} (h : ¬ IsSquare x) : IsSquare (exp (-1:ℤ)*x) := by
  induction x using expRecOn with
  | zero => simp
  | exp a =>
    rw [←exp_add]
    by_cases ha : a % 2 = 0
    · exact (h ⟨exp (a/2), by rw [←exp_add]; congr 1; omega⟩).elim
    exact ⟨exp (a/2), by rw [←exp_add]; congr 1; omega⟩

theorem same_parity {x y : ℤᵐ⁰} (h : IsSquare x ↔ IsSquare y) : IsSquare (x*y) := by
  by_cases hx : IsSquare x
  · exact hx.mul (h.mp hx)
  have e := ((toggle hx).mul (toggle (mt h.mpr hx))).div (IsSquare.sq (exp (-1:ℤ)))
  rw [mul_mul_mul_comm,←sq,mul_div_cancel_left₀ _ (pow_ne_zero _ (by simp))] at e
  exact e

theorem abs_square {x : K} (hx : Supported x) : IsSquare |Algebra.norm ℚ x| := by
  rcases hx.norm with h|h
  · rwa [abs_of_nonneg h.nonneg]
  · rw [abs_of_nonpos (neg_nonneg.mp h.nonneg)]
    exact h

theorem patch (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    (hd : Module.finrank ℚ K = 41) (hb : b^41 = 2)
    {z : K} (hz : Supported z)
    (he : ∀ v : Other b, IsSquare (v.val.valuation K z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K), z=(u.val:K)*x^2 := by
  let a := 1+b^2
  have hp : Prime a := prime_linear hd hb
  have ha : (a:K) ≠ 0 := by simpa using hp.ne_zero
  by_cases hall : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K z)
  · exact unit_square hodd hz.nz hall
  push Not at hall
  obtain ⟨v,hv⟩ := hall
  have special (w : HeightOneSpectrum (𝓞 K)) (hw : ¬ IsSquare (w.valuation K z)) :
      a ∈ w.asIdeal := by
    by_contra h
    exact hw (he ⟨w,by_contra fun h5 => hw (hz.evenVal w h5),h⟩)
  have uniq (w : HeightOneSpectrum (𝓞 K)) (hw : a ∈ w.asIdeal) :
      w.asIdeal = Ideal.span {a} := by
    have hm := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
      (by simpa using hp.ne_zero)
    exact (hm.eq_of_le w.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hw)).symm
  have hall : ∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K ((a:K)*z)) := by
    intro w
    rw [map_mul,RingOfIntegers.coe_eq_algebraMap]
    by_cases hw : a ∈ w.asIdeal
    · have eq : w = v := HeightOneSpectrum.asIdeal_injective ((uniq w hw).trans (uniq v (special v hv)).symm)
      rw [w.valuation_of_algebraMap,w.intValuation_singleton hp.ne_zero (uniq w hw),eq]
      exact toggle hv
    rw [w.valuation_eq_one_iff_notMem.mpr hw,one_mul]
    exact of_not_not (fun hn => hw (special w hn))
  obtain ⟨u,x,hx⟩ := unit_square hodd (mul_ne_zero ha hz.nz) hall
  have hs : IsSquare |Algebra.norm ℚ ((a:K)*z)| := by
    rw [hx,map_mul,map_pow,abs_mul,abs_pow,NumberField.Units.norm K u,one_mul]
    exact IsSquare.sq _
  have hn : Algebra.norm ℚ (a:K) = 5 := by
    rw [←Algebra.coe_norm_int,norm_linear hd hb,Int.cast_ofNat]
  rw [map_mul,hn,abs_mul,abs_of_pos (by norm_num : (0:ℚ)<5)] at hs
  have hf := hs.div (abs_square hz)
  rw [mul_div_cancel_right₀ _ (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hz.nz))] at hf
  rw [show (5:ℚ)=((5:ℕ):ℚ) by norm_num,Rat.isSquare_natCast_iff] at hf
  obtain ⟨r,hr⟩ := hf
  rcases le_or_gt r 2 with hr'|hr' <;> exfalso <;> nlinarith


noncomputable local instance : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _

theorem classify (hodd : ∀ c : ClassGroup (𝓞 K), c^2 = 1 → c = 1)
    (hd : Module.finrank ℚ K = 41) (hb : b^41 = 2) :
    ∃ label : K → Fin (2^23), ∀ x y : K, Supported x → Supported y →
      label x = label y → ∃ z : K, x = y*z^2 := by
  classical
  let I := Other b → Bool
  let tag : K → I := fun x v => decide (IsSquare (v.val.valuation K x))
  have htag (i : I) : ∃ a : K, ∀ x : K, Supported x → tag x = i → Supported a ∧ tag a = i := by
    by_cases h : ∃ x, Supported x ∧ tag x = i
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ _ _ => hx⟩
    exact ⟨0,fun x hx he => (h ⟨x,hx,he⟩).elim⟩
  choose a ha using htag
  have hu (x : K) : ∃ c : Bucket K, Supported x →
      ∃ w : K, x*a (tag x) = ((bucketRep c).val:K)*w^2 := by
    by_cases hx : Supported x
    · obtain ⟨hs,he⟩ := ha (tag x) x hx rfl
      have hv (v : Other b) : IsSquare (v.val.valuation K (x*a (tag x))) := by
        rw [map_mul]
        apply same_parity
        have hj := congrFun he.symm v
        simp only [tag] at hj
        exact ⟨fun h => of_decide_eq_true (hj.symm.trans (decide_eq_true h)),
          fun h => of_decide_eq_true (hj.trans (decide_eq_true h))⟩
      obtain ⟨u,z,hz⟩ := patch hodd hd hb (hx.mul hs) hv
      obtain ⟨c,v,hv⟩ := bucket_exists u
      refine ⟨c,fun _ => ⟨(v.val:K)*z,?_⟩⟩
      rw [hz,hv,Units.val_mul,show (v^2).val = v.val^2 by rw [sq,Units.val_mul,sq]]
      simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,mul_pow,mul_assoc]
    exact ⟨(1,fun _ => false),fun hh => (hx hh).elim⟩
  choose c hc using hu
  have hpow : (b:K)^41=2 := by rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_ofNat]
  have bound : Fintype.card (I × Bucket K) ≤ Fintype.card (Fin (2^23)) := by
    unfold I
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,bucket_card hd (unit_rank hd hpow),
      Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (other_count hd hb))).trans
      (by decide)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  refine ⟨fun x => e (tag x,c x),?_⟩
  intro x y hx hy he
  obtain ⟨ht,hc'⟩ := Prod.mk.inj (e.injective he)
  obtain ⟨u,hu⟩ := hc x hx
  obtain ⟨v,hv⟩ := hc y hy
  rw [ht,hc'] at hu
  have hn := (ha (tag y) y hy rfl).1.nz
  have hv0 : v ≠ 0 := by
    intro hz
    apply mul_ne_zero hy.nz hn
    rw [hv,hz]
    ring
  refine ⟨u/v,mul_right_cancel₀ hn ?_⟩
  rw [mul_right_comm y,hv,hu,div_pow]
  field_simp

end Fermat541.C41
end
