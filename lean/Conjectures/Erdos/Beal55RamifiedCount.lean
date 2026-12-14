import Mathlib

/- SplitP to numP adapted from the verified Beal55KummerRealization (BK)
at CGandGameEngineLearner/goldbach-proofs, commit 04b5f1f26fc9e47106a6964542d654cc7511faa0.
The rest counts the split fibres and bounds the complementary product. -/
namespace BRam55
open Finset Module NumberField Ideal
open scoped NumberField Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def SplitP (K : Type) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∃ J : Fin (finrank ℚ K) → Ideal (𝓞 K),
    Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p

abbrev baseP (p : ℕ) := Ideal.span {(p : ℤ)}

lemma primeP {p : ℕ} (hp : p.Prime) : (baseP p).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp hp)

omit [NumberField K] in
lemma overP {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) [P.IsPrime] (hm : (p : 𝓞 K) ∈ P) :
    P.LiesOver (baseP p) := by
  rw [liesOver_iff]
  have hmax := (primeP hp).isMaximal (by simp [baseP, hp.ne_zero])
  apply hmax.eq_of_le (Ideal.IsPrime.under ℤ P).ne_top
  rw [baseP, Ideal.span_singleton_le_iff_mem, Ideal.mem_under, map_natCast]
  exact hm

lemma existsP (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ (p : 𝓞 K) ∈ P := by
  have := primeP hp
  obtain ⟨P,_,hP,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (baseP p) (⊥ : Ideal (𝓞 K)) (by rw [Ideal.under_bot]; exact bot_le)
  refine ⟨P,hP,?_⟩
  have hh : (p : ℤ) ∈ P.under ℤ := he.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  simpa [Ideal.mem_under] using hh

lemma numP [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    (cnt : finrank ℚ K ≤ ((baseP p).primesOver (𝓞 K)).ncard)
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (baseP p)] :
    P.absNorm = p ∧ P.ramificationIdx ℤ = 1 := by
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ K
  have := primeP hp
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (baseP p) (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank, ramificationIdxIn_eq_ramificationIdx (baseP p) P Gal(K/ℚ),
    inertiaDegIn_eq_inertiaDeg (baseP p) P Gal(K/ℚ)] at h
  have hn : 0 < finrank ℚ K := finrank_pos
  have h1 : P.ramificationIdx ℤ * P.inertiaDeg ℤ = 1 := by
    have hpos := hn.trans_le cnt
    have hle := Nat.le_of_mul_le_mul_left
      (show ((baseP p).primesOver (𝓞 K)).ncard * (P.ramificationIdx ℤ * P.inertiaDeg ℤ) ≤
        ((baseP p).primesOver (𝓞 K)).ncard * 1 by rw [h, mul_one]; exact cnt) hpos
    have hne : P.ramificationIdx ℤ * P.inertiaDeg ℤ ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at h
      omega
    omega
  have he : P.ramificationIdx ℤ = 1 := Nat.eq_one_of_dvd_one ⟨_,h1.symm⟩
  rw [he,one_mul] at h1
  refine ⟨?_,he⟩
  rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ) P, h1, pow_one, Int.natAbs_natCast]


variable [IsGalois ℚ K] {p X : ℕ}
def above (K : Type) [Field K] [NumberField K] (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) (baseP p)).toFinset

omit [IsGalois ℚ K] in
lemma mem_above {P : Ideal (𝓞 K)} :
    P ∈ above K p ↔ P.IsPrime ∧ P.LiesOver (baseP p) := by
  rw [above,Set.Finite.mem_toFinset]
  rfl

omit [IsGalois ℚ K] in
lemma card_above :
    (above K p).card = ((baseP p).primesOver (𝓞 K)).ncard := by
  exact (Set.ncard_eq_toFinset_card _
    (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) (baseP p))).symm

lemma ef (hp : p.Prime) {P : Ideal (𝓞 K)} (h : P ∈ above K p) :
    (above K p).card * (P.ramificationIdx ℤ * P.inertiaDeg ℤ) = finrank ℚ K ∧
      p ^ (P.inertiaDeg ℤ) = P.absNorm := by
  obtain ⟨hP,ho⟩ := mem_above.mp h
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ K
  have := primeP hp
  have hh := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (baseP p) (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank,ramificationIdxIn_eq_ramificationIdx (baseP p) P Gal(K/ℚ),
    inertiaDegIn_eq_inertiaDeg (baseP p) P Gal(K/ℚ)] at hh
  rw [card_above]
  exact ⟨hh,by rw [← Ideal.natAbs_pow_inertiaDeg (p:ℤ) P,Int.natAbs_natCast]⟩

lemma above_le (hp : p.Prime) :
    (above K p).card ≤ finrank ℚ K := by
  obtain ⟨P,hP,hm⟩ := existsP K hp
  have h := (ef hp (P:=P) (mem_above.mpr ⟨hP,overP hp P hm⟩)).1
  exact Nat.le_of_dvd finrank_pos ⟨_,h.symm⟩

lemma split_iff (hp : p.Prime) : SplitP K p ↔ (above K p).card = finrank ℚ K := by
  constructor
  · rintro ⟨J,hJ,h⟩
    refine le_antisymm (above_le hp) ?_
    have hs : Set.range J ⊆ (baseP p).primesOver (𝓞 K) := by
      rintro _ ⟨i,rfl⟩
      have := (h i).1
      exact ⟨this,overP hp _ (by rw [← (h i).2]; exact (J i).absNorm_mem)⟩
    have cnt := Set.ncard_le_ncard hs (Algebra.QuasiFinite.finite_primesOver _)
    rw [Set.ncard_range_of_injective hJ,Nat.card_fin] at cnt
    rwa [card_above]
  · intro hc
    let e : Fin (finrank ℚ K) ≃ ↥(above K p) := Fintype.equivOfCardEq
      (by rw [Fintype.card_fin,Fintype.card_coe,hc])
    refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => ?_⟩
    obtain ⟨hP,ho⟩ := mem_above.mp (e i).property
    exact ⟨hP,(numP hp (by rw [← card_above,hc]) (e i).val).1⟩

lemma bad_dvd (hp : p.Prime) (hn : ¬ SplitP K p) {P : Ideal (𝓞 K)} (h : P ∈ above K p)
    (hX : P.absNorm ≤ X) (hbig : X < p^2) :
    P.absNorm = p ∧ P ∣ differentIdeal ℤ (𝓞 K) := by
  obtain ⟨ha,hb⟩ := ef hp h
  have hf : P.inertiaDeg ℤ = 1 := by
    have hi : P.inertiaDeg ℤ ≠ 0 := by
      intro he
      rw [he,mul_zero,mul_zero] at ha
      exact finrank_pos.ne' ha.symm
    have hj : P.inertiaDeg ℤ < 2 := by
      by_contra! hge
      exact hbig.not_ge ((Nat.pow_le_pow_right hp.pos hge).trans (hb.trans_le hX))
    omega
  obtain ⟨hP,ho⟩ := mem_above.mp h
  refine ⟨by rwa [hf,pow_one,eq_comm] at hb,?_⟩
  rw [dvd_differentIdeal_iff]
  intro hU
  have he : P.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one_iff.mpr hU
  rw [he,hf,one_mul,mul_one] at ha
  exact hn ((split_iff hp).mpr ha)

end
end BRam55
open Finset Module NumberField Ideal BRam55
open scoped NumberField
theorem Conjectures.Erdos.Beal55RamifiedCount : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (X : ℕ),
    let n := Module.finrank ℚ K
    let split := fun p : ℕ => ∃ J : Fin n → Ideal (NumberField.RingOfIntegers K),
      Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p
    let S : Finset (Ideal (NumberField.RingOfIntegers K)) :=
      (Ring.HasFiniteQuotients.finite_absNorm_le X).toFinset
    let N := (S.filter (fun I => I ≠ ⊥ ∧ I.IsPrime ∧ I.absNorm.Prime)).card
    let R := ((Finset.Icc 2 X).filter (fun p => p.Prime ∧ split p)).card
    n * R ≤ N ∧ 2 ^ (N - n * R) ≤ (NumberField.discr K).natAbs) := by
  classical
  intro K _ _ _ X
  let S : Finset (Ideal (𝓞 K)) := (Ring.HasFiniteQuotients.finite_absNorm_le X).toFinset
  let A := S.filter (fun I => I ≠ ⊥ ∧ I.IsPrime ∧ I.absNorm.Prime)
  let R := (Icc 2 X).filter fun p => p.Prime ∧ SplitP K p
  let T := R.biUnion (above K)
  change finrank ℚ K * R.card ≤ A.card ∧ 2 ^ (A.card - finrank ℚ K * R.card) ≤ (discr K).natAbs
  have info {p : ℕ} {I : Ideal (𝓞 K)} (hp : p ∈ R) (hI : I ∈ above K p) :
      I.absNorm = p := by
    obtain ⟨_,hp,hs⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_above.mp hI
    exact (numP hp (by rw [← card_above,(split_iff hp).mp hs]) I).1
  have hd : (R : Set ℕ).PairwiseDisjoint (above K) := by
    intro p hp q hq hn
    rw [Function.onFun,Finset.disjoint_left]
    intro I hI hJ
    exact hn ((info hp hI).symm.trans (info hq hJ))
  have ht : T.card = finrank ℚ K * R.card := by
    unfold T
    rw [card_biUnion hd]
    calc
      _ = ∑ _p ∈ R, finrank ℚ K := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨_,h1,h2⟩ := mem_filter.mp hp
        exact (split_iff h1).mp h2
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  have hsub : T ⊆ A := by
    intro I hi
    obtain ⟨p,hp,hI⟩ := mem_biUnion.mp hi
    have hn := info hp hI
    obtain ⟨hX,hpr,_⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨?_,?_,(mem_above.mp hI).1,hn.symm ▸ hpr⟩
    · unfold S
      rw [Set.Finite.mem_toFinset]
      exact hn.trans_le (mem_Icc.mp hX).2
    · intro e
      rw [e] at hn
      exact hpr.ne_zero (by simpa using hn.symm)
  rw [← ht]
  refine ⟨card_le_card hsub,?_⟩
  rw [← card_sdiff_of_subset hsub]
  let B := A \ T
  have data (P : Ideal (𝓞 K)) (hP : P ∈ B) :
      P.IsPrime ∧ 2 ≤ P.absNorm ∧ P ∣ differentIdeal ℤ (𝓞 K) := by
    obtain ⟨hA,hT⟩ := mem_sdiff.mp hP
    obtain ⟨hS,_,hi,hp⟩ := mem_filter.mp hA
    have hab := mem_above.mpr ⟨hi,overP hp P P.absNorm_mem⟩
    have hx : P.absNorm ≤ X := (Set.Finite.mem_toFinset _).mp hS
    have hns : ¬ SplitP K P.absNorm := fun h => hT (mem_biUnion.mpr
      ⟨P.absNorm,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hx⟩,hp,h⟩,hab⟩)
    exact ⟨hi,hp.two_le,(bad_dvd hp hns hab le_rfl (by have := hp.two_le; nlinarith)).2⟩
  have hdiv : (∏ P ∈ B, P) ∣ differentIdeal ℤ (𝓞 K) := by
    apply Finset.prod_primes_dvd
    · intro P hP
      obtain ⟨h1,h2,_⟩ := data P hP
      apply (Ideal.prime_iff_isPrime _).mpr h1
      intro h
      simp [h] at h2
    · exact fun P hP => (data P hP).2.2
  have hdn := map_dvd Ideal.absNorm hdiv
  rw [map_prod,absNorm_differentIdeal K] at hdn
  have hpow : (2:ℕ)^B.card ≤ (discr K).natAbs := by
    refine le_trans ?_ (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) hdn)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun P hP => (data P hP).2.1
  exact hpow
