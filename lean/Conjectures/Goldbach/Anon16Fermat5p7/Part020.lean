import Conjectures.Goldbach.Anon16Fermat5p7.Part019

noncomputable section
namespace Fermat57.DSeptic.Residue
open NumberField Polynomial Fermat57.Descent
open scoped NumberField
local instance prime7 : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩
abbrev O := 𝓞 D7Field
abbrev I : Ideal O := Ideal.span {b,(2:O)}
abbrev modTwo := O ⧸ Ideal.span {(2:O)}
abbrev reduce : O →+* modTwo := Ideal.Quotient.mk _
abbrev F := ZMod 2
abbrev p : F[X] := X^7
abbrev B := AdjoinRoot p
abbrev root : B := AdjoinRoot.root p

theorem card_two : Nat.card modTwo = 128 := by
  unfold modTwo
  rw [← Ideal.absNorm_eq_natCard,Ideal.absNorm_span_singleton]
  have h : Algebra.norm ℤ (2:O) = 2^7 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,Fermat57.DSeptic.degree] using
      Algebra.norm_natCast (R:=ℤ) (S:=O) 2
  rw [h]; rfl

theorem card_B : Nat.card B = 128 := by
  let : Module.Finite F B := (AdjoinRoot.powerBasis' (monic_X_pow 7 : p.Monic)).finite
  rw [Module.natCard_eq_pow_finrank (K:=F), Nat.card_eq_fintype_card, ZMod.card]
  have h : Module.finrank F B = 7 := finrank_quotient_span_eq_natDegree.trans (natDegree_X_pow 7)
  rw [h]; rfl

local instance modTwoFinite : Finite modTwo := Nat.finite_of_card_ne_zero (by rw [card_two]; decide)
local instance modTwoNE : Nontrivial modTwo :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [card_two]; decide)

theorem reduce_two : reduce 2 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

local instance modTwoChar : CharP modTwo 2 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
  simpa only [map_ofNat, Nat.cast_ofNat] using reduce_two

theorem mu_nil : reduce b ^ 7 = 0 := by
  rw [← map_pow,b_power,show (31250:O) = 2*15625 by norm_num,map_mul,reduce_two,zero_mul]

theorem card_I : Nat.card (O ⧸ I) = 2 := by
  rw [← Ideal.absNorm_eq_natCard]
  have h2 : Ideal.absNorm I ∣ 128 := by
    rw [← card_two,← Ideal.absNorm_eq_natCard]
    apply Ideal.absNorm_dvd_absNorm_of_le
    exact Ideal.span_mono (by simp)
  have hμ : Algebra.norm ℤ b = 31250 := by
    apply (by decide : Odd 7).pow_injective
    change Algebra.norm ℤ b ^ 7 = (31250:ℤ)^7
    rw [← map_pow,b_power]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,Fermat57.DSeptic.degree] using
      Algebra.norm_natCast (R:=ℤ) (S:=O) 31250
  have h3 : Ideal.absNorm I ∣ 31250 := by
    have h := Ideal.absNorm_dvd_absNorm_of_le
      (show Ideal.span {b} ≤ I from Ideal.span_mono (by simp))
    rwa [Ideal.absNorm_span_singleton,hμ] at h
  have hd := Nat.dvd_gcd h2 h3
  rw [show Nat.gcd 128 31250 = 2 by decide] at hd
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h|h
  · have ht : (1:O) ∈ I := by rw [Ideal.absNorm_eq_one_iff.mp h]; trivial
    obtain ⟨x,y,he⟩ := Ideal.mem_span_pair.mp ht
    have hz := congrArg reduce he
    rw [map_add,map_mul,map_mul,reduce_two,mul_zero,add_zero,map_one] at hz
    have ha := congrArg (fun z : modTwo => z^7) hz
    simp only [mul_pow,mu_nil,mul_zero,one_pow] at ha
    exact (zero_ne_one ha).elim
  · exact h

theorem reduce_mul_of_mem {x : O} (hx : x ∈ I) :
    ∃ y : O, reduce x = reduce b * reduce y := by
  obtain ⟨y,z,he⟩ := Ideal.mem_span_pair.mp hx
  exact ⟨y,by rw [←he,map_add,map_mul,map_mul,reduce_two,mul_zero,add_zero,mul_comm]⟩

theorem digit (x : O) :
    (∃ y : O, reduce x = reduce b * reduce y) ∨
    (∃ y : O, reduce x = reduce b * reduce y + 1) := by
  let q : O →+* (O ⧸ I) := Ideal.Quotient.mk _
  let : Finite (O ⧸ I) := Nat.finite_of_card_ne_zero (by rw [card_I]; decide)
  let : Nontrivial (O ⧸ I) := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_I]; decide)
  have hx : q x = 0 ∨ q x = 1 := by
    by_cases h : q x = 0
    · exact Or.inl h
    exact Or.inr (((Nat.card_eq_two_iff' (0:O ⧸ I)).mp card_I).unique h one_ne_zero)
  rcases hx with h|h
  · exact Or.inl (reduce_mul_of_mem (Ideal.Quotient.eq_zero_iff_mem.mp h))
  · have hz : q (x-1) = 0 := by rw [map_sub,map_one,h,sub_self]
    obtain ⟨y,he⟩ := reduce_mul_of_mem (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    rw [map_sub,map_one] at he
    exact Or.inr ⟨y,sub_eq_iff_eq_add.mp he⟩

def phi : B →+* modTwo := AdjoinRoot.lift (ZMod.castHom (dvd_refl 2) modTwo)
  (reduce b) (by rw [p,eval₂_pow,eval₂_X,mu_nil])

theorem phi_root : phi root = reduce b := AdjoinRoot.lift_root _

theorem digits (x : O) (n : ℕ) :
    ∃ z : B, ∃ y : O, reduce x = phi z + reduce b ^ n * reduce y := by
  induction n generalizing x with
  | zero => exact ⟨0,x,by simp⟩
  | succ n ih =>
    rcases digit x with ⟨y,hy⟩|⟨y,hy⟩
    · obtain ⟨a,c,he⟩ := ih y
      exact ⟨root*a,c,by rw [hy,he,map_mul,phi_root,pow_succ (reduce b) n]; ring⟩
    · obtain ⟨a,c,he⟩ := ih y
      exact ⟨root*a+1,c,by rw [hy,he,map_add,map_mul,phi_root,pow_succ (reduce b) n,map_one]; ring⟩

theorem phi_bijective : Function.Bijective phi := by
  let : Finite B := Nat.finite_of_card_ne_zero (by rw [card_B]; decide)
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by rw [card_B,card_two]⟩
  intro z
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a,c,h⟩ := digits x 7
  rw [mu_nil,zero_mul,add_zero] at h
  exact ⟨a,h.symm.trans hx⟩

def residue : O →+* B := (RingEquiv.ofBijective phi phi_bijective).symm.toRingHom.comp reduce

theorem residue_mu : residue b = root := by
  apply phi_bijective.1
  rw [phi_root]
  exact (RingEquiv.ofBijective phi phi_bijective).apply_symm_apply _

end Fermat57.DSeptic.Residue
