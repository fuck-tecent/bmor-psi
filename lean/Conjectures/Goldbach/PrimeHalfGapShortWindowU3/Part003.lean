import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Mathlib.NumberTheory.SelbergSieve

/- SixSieveLocal.  -/
section
open Finset
namespace PrimeHalfGap.Dispersion.SixSieve

noncomputable def goodClasses (p:ℕ) [NeZero p] : Finset (ZMod p × ZMod p × ZMod p) := by
  classical
  exact univ.filter (fun t => t.2 ∈ HalfGapEuler.localPairs p t.1.val)

theorem mem_goodClasses {p:ℕ} [NeZero p] (t:ZMod p × ZMod p × ZMod p) :
    t∈goodClasses p ↔ t.2.1≠0 ∧ t.1-t.2.1≠0 ∧ t.1+t.2.1≠0 ∧
      t.2.2≠0 ∧ t.1-t.2.2≠0 ∧ t.1+t.2.2≠0 := by
  classical
  simp [goodClasses,HalfGapEuler.localPairs,HalfGapEuler.admissible,and_assoc]

private theorem good_fiber {p:ℕ} [NeZero p] (m:ZMod p) :
    ((goodClasses p).filter (fun t => t.1=m)) =
      {m} ×ˢ HalfGapEuler.localPairs p m.val := by
  classical
  ext ⟨u,x⟩
  simp only [goodClasses,mem_filter,mem_product,mem_singleton,mem_univ,true_and]
  by_cases h:u=m <;> simp [h]

theorem six_good_count {p:ℕ} [Fact p.Prime] (hp:5≤p) :
    (goodClasses p).card=(p-1)^2+(p-1)*(p-3)^2 := by
  classical
  rw [card_eq_sum_card_fiberwise (t:=univ) (f:=Prod.fst) (fun _ _ => mem_univ _)]
  simp_rw [good_fiber,card_product,card_singleton,one_mul,HalfGapEuler.localPairs_count _ _ (by omega : 3<p)]
  have hz (m:ZMod p) : p∣m.val ↔ m=0 := by rw [←ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
  simp_rw [hz]
  rw [←sum_erase_add _ _ (mem_univ (0:ZMod p))]
  simp only [ite_true]
  have hsum : (∑ m∈(univ:Finset (ZMod p)).erase 0,(p-(if m=0 then 1 else 3))^2) =
      (p-1)*(p-3)^2 := by
    calc
      _ = ∑ _ ∈ (univ:Finset (ZMod p)).erase 0, (p-3)^2 := by
        apply sum_congr rfl; intro m hm; simp [(mem_erase.mp hm).1]
      _ = _ := by simp [ZMod.card]
  rw [hsum,add_comm]

theorem six_bad_count {p:ℕ} [Fact p.Prime] (hp:5≤p) :
    (goodClasses p)ᶜ.card = p^3-((p-1)^2+(p-1)*(p-3)^2) := by
  rw [card_compl,six_good_count hp];simp [ZMod.card];ring_nf

noncomputable def badDensity (p:ℕ) : ℝ :=
  1-(((p:ℝ)-1)^2+((p:ℝ)-1)*((p:ℝ)-3)^2)/(p:ℝ)^3

theorem badDensity_actual {p:ℕ} [Fact p.Prime] (hp:5≤p) :
    ((goodClasses p)ᶜ.card:ℝ)/(p:ℝ)^3 = badDensity p := by
  have hcard : (p-1)^2+(p-1)*(p-3)^2 ≤ p^3 := by
    rw [←six_good_count hp]
    simpa only [Fintype.card_prod,ZMod.card,show p*(p*p)=p^3 by ring] using (card_le_univ (goodClasses p))
  rw [six_bad_count hp,Nat.cast_sub hcard]
  push_cast [Nat.cast_sub (by omega : 1≤p),Nat.cast_sub (by omega : 3≤p)]
  unfold badDensity
  have hn:(p:ℝ)≠0:=by exact_mod_cast (show p≠0 by omega)
  field_simp

theorem badDensity_formula {p:ℕ} (hp:5≤p) :
    badDensity p=6/(p:ℝ)-13/(p:ℝ)^2+8/(p:ℝ)^3 := by
  have hn:(p:ℝ)≠0:=by exact_mod_cast (show p≠0 by omega)
  unfold badDensity;field_simp;ring

theorem badDensity_le_six_div {p:ℕ} (hp:5≤p) : badDensity p≤6/(p:ℝ) := by
  have hn: (5:ℝ)≤p:=by exact_mod_cast hp
  have hpos:(0:ℝ)<p:=by linarith
  rw [badDensity_formula hp]
  field_simp
  linarith

theorem badDensity_mem_Ioo {p:ℕ} (hp:5≤p) : badDensity p∈Set.Ioo (0:ℝ) 1 := by
  have hn:(5:ℝ)≤p:=by exact_mod_cast hp
  have hpos:(0:ℝ)<p:=by linarith
  have hb : 0<((p:ℝ)-1)^2+((p:ℝ)-1)*((p:ℝ)-3)^2 := by
    have : 0<(p:ℝ)-1 := by linarith
    positivity
  constructor
  · rw [badDensity_formula hp]
    field_simp
    nlinarith [mul_nonneg (show (0:ℝ)≤p by linarith) (show (0:ℝ)≤6*p-13 by linarith)]
  · unfold badDensity
    linarith [div_pos hb (pow_pos hpos 3)]

theorem goodDensity_le_sixth {p:ℕ} (hp:5≤p) :
    1-badDensity p ≤ (1-1/(p:ℝ))^6 := by
  have hn : (5:ℝ)≤p := by exact_mod_cast hp
  have hpos : (0:ℝ)<p := by linarith
  unfold badDensity
  field_simp
  let t:ℝ:=(p:ℝ)-5
  have ht:0≤t:=sub_nonneg.mpr hn
  have hc : 0≤2*t^4+28*t^3+135*t^2+244*t+96 := by positivity
  dsimp only [t] at hc
  nlinarith only [hc]

end PrimeHalfGap.Dispersion.SixSieve
end

/- SixSieveFibers.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Dispersion.SixSieve

def rowModulus (z:ℕ) := ∏ p ∈ rowPrimes z,p

theorem row_modulus_primeFactors (z:ℕ) : (rowModulus z).primeFactors=rowPrimes z :=
  Nat.primeFactors_prod (fun _ hp => (mem_filter.mp hp).2)

theorem row_modulus_squarefree (z:ℕ) : Squarefree (rowModulus z) := by
  have h:=Nat.squarefree_prod_primeFactors (rowModulus z)
  rwa [row_modulus_primeFactors] at h

theorem row_dvd_iff {z p:ℕ} (hp:p.Prime) : p∣rowModulus z ↔ p∈rowPrimes z := by
  rw [←row_modulus_primeFactors,Nat.mem_primeFactors_of_ne_zero (row_modulus_squarefree z).ne_zero]
  simp [hp]

theorem density_at_prime {p:ℕ} (hp:p.Prime) : ArithmeticFunction.prodPrimeFactors badDensity p = badDensity p := by
  simp [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,hp.primeFactors]

noncomputable def imageSieve {α:Type*} (A:Finset α) (F:α→ℕ) (T:ℝ) (z:ℕ) : BoundingSieve where
  support:=A.image F
  prodPrimes:=rowModulus z
  prodPrimes_squarefree:=row_modulus_squarefree z
  weights:=fun n=>((A.filter (fun a=>F a=n)).card:ℝ)
  weights_nonneg:=fun _=>Nat.cast_nonneg _
  totalMass:=T
  nu:=ArithmeticFunction.prodPrimeFactors badDensity
  nu_mult:=ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime:=by
    intro p hp hd;rw [density_at_prime hp]
    exact (badDensity_mem_Ioo (mem_Icc.mp (mem_filter.mp ((row_dvd_iff hp).mp hd)).1).1).1
  nu_lt_one_of_prime:=by
    intro p hp hd;rw [density_at_prime hp]
    exact (badDensity_mem_Ioo (mem_Icc.mp (mem_filter.mp ((row_dvd_iff hp).mp hd)).1).1).2

theorem pushforward_count {α:Type*} (A:Finset α) (F:α→ℕ) (P:ℕ→Prop) [DecidablePred P] :
    (∑ n∈A.image F,if P n then ((A.filter (fun a=>F a=n)).card:ℝ) else 0)=((A.filter (fun a=>P (F a))).card:ℝ) := by
  classical
  rw [←sum_filter]
  set S:=(A.image F).filter P
  have h:=sum_card_fiberwise_eq_card_filter A S F
  have heq: (A.filter (fun a=>F a∈S))=A.filter (fun a=>P (F a)) := by
    apply filter_congr;intro a ha;simp [S,mem_image_of_mem F ha]
  rw [heq] at h
  exact_mod_cast h

theorem image_multSum {α:Type*} (A:Finset α) (F:α→ℕ) (T:ℝ) (z d:ℕ) :
    (imageSieve A F T z).multSum d=((A.filter (fun a=>d∣F a)).card:ℝ) :=
  pushforward_count A F (fun n=>d∣n)

theorem image_siftedSum {α:Type*} (A:Finset α) (F:α→ℕ) (T:ℝ) (z:ℕ) :
    (imageSieve A F T z).siftedSum=((A.filter (fun a=>∀p∈rowPrimes z,¬p∣F a)).card:ℝ) := by
  rw [BoundingSieve.siftedSum]
  change (∑ n∈A.image F,if (rowModulus z).Coprime n then ((A.filter (fun a=>F a=n)).card:ℝ) else 0)=_
  rw [pushforward_count]
  congr 2
  apply filter_congr;intro a _
  constructor
  · intro h p hp hd
    have hprime: p.Prime:=(mem_filter.mp hp).2
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,(row_dvd_iff hprime).mpr hp,hd⟩) h
  · intro h
    by_contra hn
    obtain ⟨p,hp,hd,hd'⟩:=Nat.Prime.not_coprime_iff_dvd.mp hn
    exact h p ((row_dvd_iff hp).mp hd) hd'

end PrimeHalfGap.Dispersion.SixSieve
end
