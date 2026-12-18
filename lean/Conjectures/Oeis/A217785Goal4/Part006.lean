import Conjectures.Oeis.A217785Goal4.Part005

section
open NumberField
open scoped nonZeroDivisors
open SunResultantProof
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

set_option maxRecDepth 4000 in
def good (p : ℕ) (G : Type) [Group G] [MulAction G A] (C : Set A) : Set A :=
  {i ∈ C | ¬p ∣ (C ∩ orbit G i).ncard}

set_option maxRecDepth 4000 in
lemma rest (hC : IsBlock G C) : p ∣ (C \ good p G C).ncard := by
  apply SunDeep.count (G := stabilizer G C)
  · intro σ k
    have he := preserves_set (show σ.val • C = C from σ.prop) k
    have ho : orbit G (σ.val • k) = orbit G k := orbit_eq_iff.mpr (mem_orbit k σ.val)
    change σ.val • k ∈ C \ good p G C ↔ _
    simp only [Set.mem_sdiff,good,Set.mem_ofPred_eq,ho,he]
  intro i hi
  rw [cap hC hi.1]
  exact not_not.mp fun h => hi.2 ⟨hi.1,h⟩

set_option maxHeartbeats 850000 in
set_option maxRecDepth 4000 in
lemma good_size (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i) :
    (good p G C).ncard = 0 ∨ (good p G C).ncard ∣ p-1 ∨ (good p G C).ncard = p := by
  let l := (orbit G C).ncard
  let D := good p G C
  let U := {i ∈ D | (orbit G i).ncard = p}
  let V := {i ∈ D | (orbit G i).ncard ≠ p}
  have he : D.ncard = U.ncard + V.ncard := by
    have hh : D = U ∪ V := by ext i; simp only [U,V,Set.mem_union,Set.mem_ofPred_eq]; tauto
    rw [hh,Set.ncard_union_eq (s := U) (t := V) (Set.disjoint_left.mpr (fun i (hu : i ∈ U) (hv : i ∈ V) => hv.2 hu.2))]
  have hU : U.ncard = 0 ∨ U.ncard = 1 ∧ l = p := by
    rcases U.eq_empty_or_nonempty with h|⟨i,hi,hio⟩
    · simp [h]
    have heq : U = C ∩ orbit G i := by
      ext j
      refine ⟨fun h => ⟨h.1.1,htwin _ hi.1 _ h.1.1 h.1.2 (h.2.trans hio.symm)⟩,?_⟩
      rintro ⟨hj,hj'⟩
      exact ⟨⟨hj,by rw [orbit_eq_iff.mpr hj'];exact hi.2⟩,by rw [orbit_eq_iff.mpr hj'];exact hio⟩
    have h₁ := mass hC hi.1
    have hl : l = p := Nat.dvd_antisymm (hio ▸ orbit_dvd hC hi.1) hs
    right
    refine ⟨?_,hl⟩
    rw [heq]
    change _ = l*_ at h₁
    rw [hl,hio] at h₁
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one];exact h₁.symm)
  have hV : V.ncard = 0 ∨ V.ncard ∣ p-1 ∧ l*V.ncard = p^(l.factorization p)*(p-1) := by
    have hhigh (i : A) (hi : i ∈ V) :
        (orbit G i).ncard = p^(l.factorization p)*(p-1) ∧ (C ∩ orbit G i).ncard ∣ p-1 := by
      obtain ⟨j,hj⟩ := ho i hi.1.1
      have hj' : j ≠ 0 := by rintro rfl;exact hi.2 hj
      simp only [size,if_neg hj'] at hj
      have hmass : l*(C ∩ orbit G i).ncard = p^j*(p-1) := (mass hC hi.1.1).symm.trans hj
      obtain ⟨he',hd⟩ := high hp hp3 hi.1.2 hmass
      exact ⟨by rw [he',hj],hd⟩
    rcases V.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    have heq : V = C ∩ orbit G i := by
      ext j
      refine ⟨fun h => ⟨h.1.1,htwin _ hi.1.1 _ h.1.1 h.1.2
        ((hhigh j h).1.trans (hhigh i hi).1.symm)⟩,?_⟩
      rintro ⟨hj,hj'⟩
      exact ⟨⟨hj,by rw [orbit_eq_iff.mpr hj'];exact hi.1.2⟩,by rw [orbit_eq_iff.mpr hj'];exact hi.2⟩
    right
    rw [heq]
    exact ⟨(hhigh i hi).2,(mass hC hi.1.1).symm.trans (hhigh i hi).1⟩
  change D.ncard = 0 ∨ D.ncard ∣ p-1 ∨ D.ncard = p
  rw [he]
  rcases hU with hu|⟨hu,hl⟩
  · rw [hu,zero_add]
    exact hV.imp_right (fun h => Or.inl h.1)
  rcases hV with hv|⟨_,hv⟩
  · rw [hu,hv,add_zero];exact Or.inr (Or.inl (one_dvd _))
  rw [hl,hp.factorization_self,pow_one] at hv
  have := Nat.eq_of_mul_eq_mul_left hp.pos hv
  omega
end SunFull
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

set_option maxRecDepth 4000 in
lemma possible (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i) (hc : ¬p ∣ C.ncard) :
    C.ncard % p ∣ p-1 := by
  have hd := rest (p := p) hC
  have he := Set.ncard_sdiff_add_ncard_of_subset (show good p G C ⊆ C from fun _ h => h.1)
  have hh : C.ncard % p = (good p G C).ncard % p := by
    rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
  have hn : ¬p ∣ (good p G C).ncard := fun h => hc (he ▸ dvd_add hd h)
  rcases good_size hp hp3 hC hs ho htwin with h|h|h
  · exact (hn (h ▸ dvd_zero p)).elim
  · have hl := Nat.le_of_dvd (by omega : 0 < p-1) h
    rwa [hh,Nat.mod_eq_of_lt (by omega : (good p G C).ncard < p)]
  exact (hn (dvd_of_eq h.symm)).elim

set_option maxRecDepth 4000 in
lemma impossible (hp3 : 3 < p) (ht : 1 < t)
    (h : t ∣ p-2 ∨ p ∣ t+2) (hmod : t % p ∣ p-1) : False := by
  have hcp : (p-1).Coprime (p-2) := by
    rw [show p-1 = p-2+1 by omega]
    simp [Nat.Coprime]
  rcases h with h|h
  · have hl := Nat.le_of_dvd (by omega : 0 < p-2) h
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    have := Nat.eq_one_of_dvd_coprimes hcp hmod h
    omega
  have he : t % p = p-2 := by
    have heq : t = (t+2-p)+(p-2) := by have := Nat.le_of_dvd (by omega : 0 < t+2) h; omega
    conv_lhs => rw [heq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h (dvd_refl _)),zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : p-2 < p)]
  rw [he] at hmod
  have := Nat.eq_one_of_dvd_coprimes hcp hmod (dvd_refl _)
  omega
end SunFull
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] [ht : IsPretransitive G A]
    {p : ℕ} {a : A}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma force (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I a).ncard = p-2) (hc : p-2 < Nat.card A) (hn : ¬p ∣ Nat.card A)
    (hor : ∀ i ∉ orbit I a, ∃ j, (orbit I i).ncard = size p j)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    (htwin : ∀ C : Set A, IsBlock I C → p ∣ (orbit I C).ncard → ∀ i ∈ C, ∀ j ∈ C,
      ¬p ∣ (C ∩ orbit I j).ncard → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hmain (j : A) (hj : j ∉ orbit I a) : p ∣ (orbit I j).ncard := by
    obtain ⟨r,hr⟩ := hor j hj
    rw [hr]
    exact (prime_size hp hp3 r).1
  have hdiv (T : Set A) (hT : IsBlock G T) (i : A) (hi : i ∈ T) : ¬p ∣ T.ncard :=
    fun h => hn (h.trans (hT.ncard_dvd_card ⟨i,hi⟩))
  have hfixed {T : Set A} (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : (orbit I T).ncard = 1 := by
    by_contra h
    have hnd := hdiv T hT i hi
    have hs := SunFull.moving hp hp3 ha (fun j hj => Or.inr (hor j hj)) hT.subgroup hnd hi hi' h
    have ho (j : A) (hj : j ∈ T) : ∃ r, (orbit I j).ncard = size p r := by
      apply hor
      intro he
      have hd := hs.trans (orbit_dvd hT.subgroup hj)
      rw [orbit_eq_iff.mpr he,ha] at hd
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
    exact impossible hp3 hb' (SunDeep.no_simple I hp (by omega) ha hmain hmix hT hb')
      (possible hp hp3 hT.subgroup hs ho (htwin T hT.subgroup hs) hnd)
  have all (T : Set A) (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : a ∈ T := by
    have hst := hfixed hT hb' hi hi'
    by_contra hnT
    have hdis (j : A) (hj : j ∈ T) : j ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact hnT ((stable hst σ _).mp hj)
    exact hdiv T hT i hi (SunDeep.count T (stable hst) (fun j hj => hmain j (hdis j hj)))
  have hx : ∃ i, i ∉ orbit I a := by
    by_contra! h
    rw [Set.eq_univ_of_forall h,Set.ncard_univ] at ha
    omega
  obtain ⟨i,hi⟩ := hx
  obtain ⟨T,hT,hiT,hcard⟩ := translate_to hB hb i
  have hbt : 1 < T.ncard := by omega
  have hst := hfixed hT hbt hiT hi
  have hat := all T hT hbt hiT hi
  have htall : T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    by_cases hj : j ∈ orbit I a
    · obtain ⟨σ,rfl⟩ := hj
      exact (stable hst σ a).mpr hat
    obtain ⟨g,hg⟩ := ht.exists_smul_eq i j
    have hj' : j ∈ g • T := ⟨i,hiT,hg⟩
    have hg' := all _ (hT.translate g) (by rw [Set.ncard_smul_set];exact hbt) hj' hj
    exact (hT.smul_eq_of_nonempty ⟨a,hg',hat⟩) ▸ hj'
  rw [htall,Set.ncard_univ] at hcard
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ];exact hcard.le)
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma blocks [IsPretransitive Gal(L/ℚ) A] (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m)
    (hN : n+2 = p^a*m) (hlt : p < n+2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {B : Set A} (hB : IsBlock Gal(L/ℚ) B) (ht : 1 < B.ncard) : B = Set.univ := by
  let I := Q.inertia Gal(L/ℚ)
  have hd : p ∣ n+2 := by rw [hN];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hn : ¬ p ∣ Nat.card A := by
    rw [Nat.card_eq_fintype_card,hc]
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((Nat.dvd_add_right h).mp hd)
  have hz (i : A) : x i ∉ Q := by
    intro hi
    have h1 := Ideal.pow_mem_of_mem Q hi (n+2) (by omega)
    rw [hr] at h1
    have h2 := Q.sub_mem (Ideal.mul_mem_left Q (((n+1 : ℕ) : 𝓞 L)+1) hi) h1
    rw [sub_sub_cancel] at h2
    exact hp.out.not_dvd_one ((Nat.dvd_add_right ((under_nat (p := p) Q).mp h2)).mp hd)
  obtain ⟨b,hb,_,hdiv,hmix⟩ := inertia_structure hp.out hp3 (Or.inr hd) Q hc x hx hu he hr
  refine SunFull.force I hp.out hp3 hb (by rw [Nat.card_eq_fintype_card,hc];omega) hn ?_ hmix ?_ hB ht
  · intro i hi
    have hne : (orbit I i).ncard ≠ p-2 := fun h =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hdiv i hi (hz i))
    obtain ⟨j,_,hj⟩ := (profile hp3 ha hm (Or.inr hN) hc x hx hu he hr i (hz i) hne).2.1
    exact ⟨j,hj⟩
  intro C hC hs i hi j hj
  exact SunFull.twins hp3 ha hm (Or.inr hN) hc x hx hu he hr hC hs hi hj
end SunFull
namespace SunFull
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem primitive {n p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hdv : p ∣ n+2) (hlt : p < n+2)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  change Irreducible f at hi
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have hn0 : n+2 ≠ 0 := by omega
  have ha : 0 < (n+2).factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hdv
  let m := (n+2) / p^((n+2).factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hN : n+2 = p^((n+2).factorization p)*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  exact hnt (Or.inr (blocks hp3 ha hm hN hlt hc x hx hu he hr Q hblock hb))

set_option maxRecDepth 4000 in
theorem conditional {n p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hd : p ∣ n+2)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) (hx : Nonexceptional n) :
    {q | Witness n q}.Infinite := by
  have hle := Nat.le_of_dvd (by omega : 0 < n+2) hd
  have hn : 1 ≤ n := by omega
  by_cases hM : (n+2).Prime
  · exact many hn (SunLift.prime_shift_cycle hn hM)
  have hl : 2*p ≤ n+2 := by
    obtain ⟨m,he⟩ := hd
    have hm : 2 ≤ m := by
      by_contra! h
      interval_cases m <;> simp_all
    simpa [he,mul_comm] using Nat.mul_le_mul_right p hm
  apply many hn
  apply SunEarlier.finish hn hx hi (primitive hp hp3 hd (by omega) hi)
  intro _
  obtain ⟨g,hg,hcy,hs⟩ := SunNewton.neighbor_cycle hp hp3 (Or.inr hd)
  refine ⟨g,hg,hcy,Or.inr ?_⟩
  rw [hs]
  omega
end SunFull
namespace SunFull
open scoped Classical
open Polynomial OeisA217785 MulAction
variable {n p : ℕ}

set_option maxRecDepth 4000 in
lemma nonprime_left (hn : 4 ≤ n) (ho : Odd n) : ¬ (n+1).Prime := by
  obtain ⟨a,ha⟩ := ho
  intro h
  have h2 : 2 ∣ n+1 := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp h2
  omega

set_option maxRecDepth 4000 in
lemma found (hn : 4 ≤ n) (ho : Odd n) (hc : ¬n.Prime) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) := by
  by_contra! h
  have h3 : ¬3 ∣ n+1 ∨ ¬3 ∣ n+2 := by omega
  have h2 : ¬2 ∣ n+2 := by obtain ⟨a,ha⟩ := ho;omega
  have ht : 3 ∣ n+2 := by
    have hp := Nat.minFac_prime (show n+2 ≠ 1 by omega)
    have hd := Nat.minFac_dvd (n+2)
    have hl := hp.two_le
    have hh : (n+2).minFac ≤ 3 := by
      by_contra! h'
      exact (h _ hp h').2 hd
    have he : (n+2).minFac = 3 := by
      by_contra h'
      rw [show (n+2).minFac = 2 by omega] at hd
      contradiction
    rwa [he] at hd
  let a := (n+1).primeFactorsList.length
  have he : n+1 = 2^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hp hd
    have := hp.two_le
    have hl : q ≤ 3 := by by_contra! h'; exact (h q hp h').1 hd
    have hh : q ≠ 3 := by rintro rfl; omega
    omega
  have ha : 1 < a := by
    by_contra! h'
    interval_cases a <;> norm_num at he <;> omega
  have hne : a ≠ 3 := by
    intro hh
    rw [hh] at he
    apply hc
    rw [show n = 7 by omega]
    decide
  obtain ⟨q,hp,hq,hd⟩ := SunIndex.two_neighbor ha hne
  rw [← he] at hd
  exact (h q hp hq).2 hd

set_option maxRecDepth 4000 in
lemma cofactor (hp : p.Prime) (hn : 4 ≤ n) (ho : Odd n) (hm : ¬(n+2).Prime)
    {m : ℕ} (he : n+1 = p*m ∨ n+2 = p*m) : 2 ≤ m := by
  by_contra! h
  interval_cases m
  · simp at he
  simp only [mul_one] at he
  rcases he with h|h
  · exact nonprime_left hn ho (h.symm ▸ hp)
  exact hm (h.symm ▸ hp)

set_option maxRecDepth 4000 in
lemma primitive_cycle (hn : 4 ≤ n) (ho : Odd n) (hc : ¬ n.Prime) (hm : ¬ (n+2).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f A hi hpr
  obtain ⟨q,hp,hq,hd⟩ := found hn ho hc
  obtain ⟨g,hg,hcy,hs⟩ := SunNewton.neighbor_cycle hp hq hd
  have hl : 2*q ≤ n+2 := by
    rcases hd with ⟨m,h⟩|⟨m,h⟩
    · have := Nat.mul_le_mul_left q (cofactor hp hn ho hm (Or.inl h))
      omega
    · have := Nat.mul_le_mul_left q (cofactor hp hn ho hm (Or.inr h))
      omega
  have hcard : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans
      ((natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n))
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hcard
  have ha := SunShort.half hpr hg hcy (by rw [hs,hnat];omega)
  obtain ⟨τ,ht,htc⟩ := SunCycles.full_cycle ha (by omega)
    (fun he => by obtain ⟨a,ha⟩ := he; obtain ⟨b,hb⟩ := ho;omega)
  exact SunCycles.lift_cycle ht htc
open SunFamilies

set_option maxRecDepth 4000 in
lemma odd_primitive (ho : Odd n) (hm : ¬(n+2).Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ n+2
  · obtain ⟨p,hp,h3,hd⟩ := h
    have hl := Nat.le_of_dvd (by omega : 0 < n+2) hd
    exact primitive hp h3 hd (lt_of_le_of_ne hl (fun he => hm (he ▸ hp))) hi
  push Not at h
  obtain ⟨a,ha⟩ := ho
  let e := (n+2).primeFactorsList.length
  have he : n+2 = 3^e := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hd
    have := hq.two_le
    have hl : q ≤ 3 := by by_contra! h'; exact h q hq h' hd
    have h2 : q ≠ 2 := by rintro rfl; omega
    omega
  have he' : 1 < e := by
    by_contra! hl
    interval_cases e
    · simp at he
    rw [pow_one] at he
    exact hm (he.symm ▸ Nat.prime_three)
  exact SunShift.shift_primitive Nat.prime_three (by decide) he' he hi

set_option maxRecDepth 4000 in
theorem odd_cycle (ho : Odd n)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Cycle n := by
  have hn : 1 ≤ n := by obtain ⟨a,ha⟩ := ho; omega
  by_cases hm : (n+2).Prime
  · exact SunLift.prime_shift_cycle hn hm
  by_cases hc : n.Prime
  · exact prime_degree hc hi
  have hn' : 4 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at *
  exact primitive_cycle hn' ho hc hm hi (odd_primitive ho hm hi)

set_option maxRecDepth 4000 in
theorem odd_many (ho : Odd n)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : {q | Witness n q}.Infinite :=
  many (by obtain ⟨a,ha⟩ := ho;omega) (odd_cycle ho hi)
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
set_option maxRecDepth 4000 in
lemma fresh (hp : p.Prime) (he : (p:R) ∈ Q^e) (j : ℕ) :
    x^(p^j)-y^(p^j)-(x-y)^(p^j) ∈ Q^e := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ p j,pow_mul x,pow_mul y,pow_mul (x-y)]
    have hh := near_pow hp he (by simp : x^(p^j)-y^(p^j) ∈ Q^0)
    simpa using (Q^e).add_mem hh (pow_close ih p)

set_option maxRecDepth 4000 in
lemma uniform (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hj : 0 < j) (hj' : j < a) (hw : 0 < w)
    (hx : Exact Q (x-1) w) (hidx : p^j*(p-1)*w = e)
    (hh : x^(p^a)-1 ∈ Q^(a*e)) :
    (x-1)^(p^j*(p-1))+(p:R) ∈ Q^(e+p^j*w) := by
  let D := p^j*w
  have hD : 0 < D := Nat.mul_pos (pow_pos hp.pos _) hw
  have hD' : (p-1)*D = e := by unfold D;rw [← mul_assoc,mul_comm (p-1),hidx]
  have hle : D < e := by have := Nat.mul_le_mul_right D (by omega : 2 ≤ p-1);omega
  have ht := travel hp he h0 hx (k := j) hle
  have hl : x^(p^j)-1-(x-1)^(p^j) ∈ Q^e := by simpa using fresh (x := x) (y := 1) hp he.1 j
  have hm := pow_improve ht.1 (mem_pow hx.1 (p^j)) hl (by omega : 2 ≤ p-1)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hj'
  have ha : (x^(p^j))^(p^(b+1))-1^(p^(b+1)) ∈ Q^((b+2)*e) := by
    rw [one_pow,← pow_mul,← pow_add,show j+(b+1)=a by omega]
    exact Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (by omega)) hh
  have hth := threshold hp hp3 he h0 hD le_rfl (by simp : (1:R)-1 ∈ Q^D) ht hD' ha
  rw [← pow_mul] at hm
  convert (Q^(e+D)).sub_mem hth hm using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

set_option maxRecDepth 4000 in
lemma scale {D : ℕ} (hp : p.Prime) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hD : (p-1)*D=e) (ht : d < e+D)
    (h : Exact Q (x^(p^j)-y^(p^j)) d) : ∃ t, Exact Q (x-y) t ∧ p^j*t = d := by
  induction j generalizing x y d with
  | zero => exact ⟨d,by simpa using h,by simp⟩
  | succ j ih =>
    rw [pow_succ p j,pow_mul x,pow_mul y] at h
    have hh : x^(p^j)-y^(p^j) ∉ Q^D := by
      intro h'
      apply h.2
      have he' : e+D = p*D := by rw [← hD,Nat.sub_mul,one_mul,Nat.sub_add_cancel
        (Nat.le_mul_of_pos_left D hp.pos)]
      exact Ideal.pow_le_pow_right ht (pow_error hp he.1 h' he'.le le_rfl)
    have hv := exact_ord Q (show x^(p^j)-y^(p^j) ≠ 0 from fun hz => hh (hz ▸ (Q^D).zero_mem))
    have hl : ord Q (x^(p^j)-y^(p^j)) < D := lt_of_not_ge fun h => hh (hv.lower h)
    obtain ⟨t,hx,ht'⟩ := ih (by omega) hv
    have hf := fast hp he h0 hv (by rw [← hD];exact Nat.mul_lt_mul_of_pos_left hl (Nat.sub_pos_of_lt hp.one_lt))
    exact ⟨t,hx,by rw [pow_succ',mul_assoc,ht']; exact hf.unique h⟩

set_option maxRecDepth 4000 in
lemma boost (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) {D r : ℕ} (hD : (p-1)*D=e) (hDe : D ≤ e) (ha : 0 < a)
    (hr : p*r=e) (hx : x-1 ∈ Q^r) {u : R}
    (hz : x^(p^a)-1-(p:R)^a*u ∈ Q^(a*e+D)) :
    (x-1)^p-(p:R)*(u-(x-1)) ∈ Q^(e+D) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h2 : D ≤ 2*r := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [mul_left_comm p 2,hr]
    rw [Nat.sub_mul,one_mul] at hD
    have := Nat.le_mul_of_pos_left D hp.pos
    omega
  have hxp : x^p-1 ∈ Q^e := by simpa using pow_error hp he.1 hx hr.ge (by omega)
  have ht := amplify hp hp3 he.1 hDe (by simp : (1:R)-1 ∈ Q^D) le_rfl hxp a
  rw [one_pow,← pow_mul,← pow_succ',← Nat.succ_mul] at ht
  have hh := (Q^((a+1)*e+D)).sub_mem hz ht
  have hf : x^p-1-(p:R)*u ∈ Q^(e+D) := by
    apply cancel h0 (he.pow h0 a)
    rw [← add_assoc,← Nat.succ_mul]
    convert hh using 1
    simp only [Nat.succ_eq_add_one,pow_succ (p:R)]
    ring
  obtain ⟨c,hc⟩ := SunLayer.shift hp x 1
  rw [one_pow,one_pow] at hc
  have hm := Ideal.pow_le_pow_right (Nat.add_le_add_left h2 e) (mem_mul he.1 (mem_pow hx 2))
  rw [hc] at hf
  convert (Q^(e+D)).sub_mem hf (Ideal.mul_mem_right c _ hm) using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxRecDepth 4000 in
def kept (Q : Ideal (𝓞 L)) {A : Type} [MulAction (Q.inertia Gal(L/ℚ)) A] (i : A) (x : 𝓞 L) : Prop :=
  ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x

set_option maxRecDepth 4000 in
def rep (Q : Ideal (𝓞 L)) {A : Type} [MulAction (Q.inertia Gal(L/ℚ)) A] (i : A)
    (p k d : ℕ) (x : 𝓞 L) : Prop :=
  ∃ y : 𝓞 L, kept Q i y ∧ x-y^(p^k) ∈ Q^d

omit [Finite A] in
set_option maxRecDepth 4000 in
lemma residue_power (b : 𝓞 L) (k : ℕ) :
    ∃ v : 𝓞 L, kept Q i v ∧ b-v^(p^k) ∈ Q := by
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
  have hs : Function.Surjective (fun z : K => z^(p^k)) := by
    apply Finite.surjective_of_injective
    intro a b h
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p^k)
    change a^(p^k) = b^(p^k) at h
    rw [sub_pow_char_pow,h,sub_self]
  obtain ⟨a,ha⟩ := hs (q b)
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,hv,hv'⟩ := lift_residue Q u
  refine ⟨v,fun σ _ => hv σ,Ideal.Quotient.eq.mp ?_⟩
  change q b = q _
  change (q u)^(p^k) = q b at ha
  rw [map_pow,← ha,show q u = q v from Ideal.Quotient.eq.mpr hv']

omit [Finite A] in
set_option maxRecDepth 4000 in
lemma represent {D : ℕ} (hD : D ≤ Q.ramificationIdx ℤ)
    (hπ : Exact Q x w) (hk : kept Q i x)
    (hl : ∀ z, kept Q i z → ∀ t < D, Exact Q (y-z^(p^k)) t → p^k*w ∣ t) :
    rep Q i p k D y := by
  induction D with
  | zero => exact ⟨0,fun σ _ => smul_zero _,by simp⟩
  | succ D ih =>
    obtain ⟨u,hu,hu'⟩ := ih (by omega) (fun z hz t ht => hl z hz t (by omega))
    by_cases h : y-u^(p^k) ∈ Q^(D+1)
    · exact ⟨u,hu,h⟩
    obtain ⟨r,hr⟩ := hl u hu D (by omega) ⟨hu',h⟩
    have ht : Exact Q ((x^r)^(p^k)) D := by
      rw [hr,show p^k*w*r=p^k*(r*w) by ring]
      exact (hπ.pow (over_ne p Q) r).pow (over_ne p Q) _
    obtain ⟨b,hb⟩ := expand ht hu' (over_ne p Q)
    obtain ⟨v,hv,hv'⟩ := residue_power (p := p) (i := i) b k (Q := Q)
    have hm := Ideal.mul_mem_mul ht.1 hv'
    rw [← pow_succ] at hm
    have hf := fresh (x := u+v*x^r) (y := u) hp.out (ram_exact (p := p) Q).1 k
    rw [show u+v*x^r-u=v*x^r by ring,mul_pow] at hf
    refine ⟨u+v*x^r,fun σ hσ => ?_,?_⟩
    · rw [smul_add,smul_mul',smul_pow',hu σ hσ,hv σ hσ,hk σ hσ]
    convert (Q^(D+1)).sub_mem ((Q^(D+1)).add_mem hb hm) (Ideal.pow_le_pow_right hD hf) using 1
    ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

set_option maxRecDepth 4000 in
def law {R : Type} [CommRing R] (m n : ℕ) (u t : R) :=
  (m:R)*(1-t^n*u)-(t^m-1)

omit [IsDedekindDomain R] hQ in
set_option maxRecDepth 4000 in
lemma tilt (ht : y-x ∈ Q^d) (hd : 0 < d) {r : ℕ} (hr : 0 < r) :
    x*(y^r-x^r)-(r:R)*x^r*(y-x) ∈ Q^(d+1) := by
  have hh := linear x ht r
  rw [add_sub_cancel] at hh
  have hf := Ideal.mul_mem_left _ x (Ideal.pow_le_pow_right (by omega : d+1 ≤ 2*d) hh)
  have h : x*x^(r-1)=x^r := by rw [← pow_succ',Nat.sub_add_cancel hr]
  convert hf using 1
  linear_combination (r:R)*(y-x)*h

set_option maxRecDepth 4000 in
lemma incline {u : R} {n : ℕ} (h0 : Q ≠ ⊥) (hd : 0 < d)
    (hm : 0 < m) (hn : 0 < n) (hm' : (m:R) ∉ Q) (hn' : (n:R)+1 ∈ Q)
    (hx : x^m-1 ∈ Q) (hu : 1-x^n*u ∉ Q) (ht : Exact Q (y-x) d) :
    Exact Q (law m n u y-law m n u x) d := by
  let b := (m:R)*(-(n:R)*x^n*u-x^m)
  have hb : b ∉ Q := by
    have hu' : -(n:R)*x^n*u-x^m ∉ Q := by
      intro h
      apply hu
      convert Q.neg_mem (Q.add_mem (Q.add_mem h hx) (Ideal.mul_mem_right (x^n*u) _ hn')) using 1
      ring
    exact hQ.isPrime.mul_notMem hm' hu'
  have hl : x*(law m n u y-law m n u x)-b*(y-x) ∈ Q^(d+1) := by
    have h1 := Ideal.mul_mem_left _ (-(m:R)*u) (tilt ht.1 hd hn)
    convert (Q^(d+1)).sub_mem h1 (tilt ht.1 hd hm) using 1
    unfold law b
    ring
  have hb' := (unit hb).mul ht h0
  rw [zero_add] at hb'
  have hh := hb'.add_hi hl
  rw [add_sub_cancel] at hh
  have hx' : x ∉ Q := by
    intro h
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using Q.sub_mem (Ideal.pow_mem_of_mem Q h m hm) hx))
  exact (hh.div (unit hx') h0).2
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] in
set_option maxRecDepth 4000 in
lemma fresh_law (hp : p.Prime) (he : (p:R) ∈ Q^e) (he' : 0 < e) (j m n : ℕ) :
    law m n (x^(p^j)) (y^(p^j)) - (law m n x y)^(p^j) ∈ Q^e := by
  let K := R ⧸ Q^e
  have hne : Q^e ≠ ⊤ := fun ht => hQ.isPrime.ne_top (top_unique
    (ht ▸ (show Q^e ≤ Q by simpa using Ideal.pow_le_pow_right (I := Q) he')))
  let : Nontrivial K := Ideal.Quotient.nontrivial_iff.mpr hne
  let q := Ideal.Quotient.mk (Q^e)
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  apply Ideal.Quotient.eq.mp
  have hr (z : R) : q (z^(p^j)) = iterateFrobenius K p j (q z) := map_pow q _ _
  rw [hr]
  simp only [law,map_sub,map_mul,map_one,map_natCast,map_pow,iterateFrobenius_def]
  rfl

omit [IsDedekindDomain R] hQ in
set_option maxRecDepth 4000 in
lemma power_delta (hp : p.Prime) (he : (p:R) ∈ Q^e) {D : ℕ} (hD : (p-1)*D=e)
    (hDe : D ≤ e) (h : x-y^(p^k) ∈ Q^D) (m : ℕ) :
    (x^m-1)^p-(y^m-1)^(p^(k+1)) ∈ Q^(e+D) := by
  have hm := pow_close h m
  rw [← pow_mul,mul_comm (p^k),pow_mul y] at hm
  have hf := fresh (x := y^m) (y := 1) hp he k
  rw [one_pow] at hf
  have hh : x^m-1-(y^m-1)^(p^k) ∈ Q^D := by
    convert (Q^D).add_mem hm (Ideal.pow_le_pow_right hDe hf) using 1
    ring
  rw [pow_succ p k,pow_mul (y^m-1)]
  apply pow_error hp he hh _ le_rfl
  rw [← hD,Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left D hp.pos)]
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma test (hp3 : 3 < p) {f : 𝓞 L} {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hk : p^(k+1) ∣ s)
    (h : (y^m-1)^p-(p:𝓞 L)*f ∈ Q^(Q.ramificationIdx ℤ+D))
    (hy : rep Q i p k D y) (hz : kept Q i z)
    (hd : d < D) (hf : Exact Q (z^(p^(k+1))-f) d) :
    p^(k+1)*w ∣ d := by
  let e := Q.ramificationIdx ℤ
  obtain ⟨r,hr⟩ := hk
  obtain ⟨v,hv,hv'⟩ := hy
  have he := ram_exact (p := p) Q
  have hv1 := power_delta hp.out he.1 hD hDe hv' m
  have ho : Odd (p^(k+1)) := (hp.out.odd_of_ne_two (by omega)).pow
  have h1 : (-(x^r*z))^(p^(k+1))-(p:𝓞 L)*z^(p^(k+1)) ∈ Q^(e+D) := by
    rw [ho.neg_pow,mul_pow,← pow_mul,mul_comm r,← hr]
    convert (Q^(e+D)).neg_mem (Ideal.mul_mem_right (z^(p^(k+1))) _ hπ') using 1
    ring
  have h2 := he.mul hf (over_ne p Q)
  have hv2 : Exact Q ((-(x^r*z))^(p^(k+1))-(v^m-1)^(p^(k+1))) (e+d) := by
    have hl := (Q^(e+D)).add_mem ((Q^(e+D)).sub_mem h1 h) hv1
    have hh := h2.add_hi (Ideal.pow_le_pow_right (Nat.add_le_add_left hd e) hl)
    convert hh using 1
    ring
  obtain ⟨t,ht,ht'⟩ := scale hp.out he (over_ne p Q) hD (by omega) hv2
  have hw := sub_order (p := p) hs hidx hs0 (fun σ hσ => by
    rw [smul_sub,smul_neg,smul_mul',smul_pow',smul_sub,smul_pow',smul_one,hπ σ hσ,hz σ hσ,hv σ hσ]) ht
  have hdiv : p^(k+1)*w ∣ e+d := ht' ▸ Nat.mul_dvd_mul_left _ hw
  exact (Nat.dvd_add_right (show p^(k+1)*w ∣ e by
    unfold e;rw [← hidx];exact Nat.mul_dvd_mul_right (show p^(k+1) ∣ s from ⟨r,hr⟩) _)).mp hdiv
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

omit [IsGalois ℚ L] [NumberField L] hQ in
set_option maxRecDepth 4000 in
lemma switch {t : ℕ} (h : Exact Q (x-y) t) : Exact Q (y-x) t := by
  rw [← neg_sub]
  simpa only [Exact,neg_mem_iff] using h

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
lemma step (hp3 : 3 < p) {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hx : Exact Q x w) (hm : 0 < m) (hn : 0 < n) (hm' : ¬p ∣ m)
    (hn' : p ∣ n+1) (hy : y^m-1 ∈ Q)
    (hk : p^(k+1) ∣ s) (hz : kept Q i z)
    (hu : 1-y^n*z^(p^(k+1)) ∉ Q)
    (h : (y^m-1)^p-(p:𝓞 L)*law m n (z^(p^(k+1))) y ∈ Q^(Q.ramificationIdx ℤ+D))
    (hv : rep Q i p k D y) :
    rep Q i p (k+1) D y := by
  apply represent hDe hx hπ
  intro b hb t ht hbt
  by_cases ht' : t = 0
  · rw [ht'];exact dvd_zero _
  have h0 := over_ne p Q
  have hnt : (n:𝓞 L)+1 ∈ Q := by rw [← Nat.cast_add_one];exact (under_nat (p := p) Q).mpr hn'
  have h1 := incline h0 (Nat.pos_of_ne_zero ht') hm hn (mt (under_nat (p := p) Q).mp hm')
    hnt hy hu (switch hbt)
  have he := ram_exact (p := p) Q
  have h2 := fresh_law (x := z) (y := b) hp.out he.1 (by omega) (k+1) m n
  have h3 := h1.add_hi (Ideal.pow_le_pow_right (ht.trans_le hDe) ((Q^_).neg_mem h2))
  have hf : Exact Q ((law m n z b)^(p^(k+1))-law m n (z^(p^(k+1))) y) t := by
    convert h3 using 1
    ring
  exact test hp3 hs hidx hs0 hD hDe hπ hπ' hk h hv (fun σ hσ => by
    simp only [law,smul_sub,smul_mul',smul_pow',smul_one,invariant_nat,hz σ hσ,hb σ hσ]) ht hf

set_option maxRecDepth 4000 in
lemma lift_power (hp3 : 3 < p) {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hx : Exact Q x w) (hm : 0 < m) (hn : 0 < n) (hm' : ¬p ∣ m)
    (hn' : p ∣ n+1) (hy : y^m-1 ∈ Q) (hy' : kept Q i y)
    (hk : p^k ∣ s) (hz : kept Q i z)
    (hu : 1-y^n*z^(p^k) ∉ Q)
    (h : (y^m-1)^p-(p:𝓞 L)*law m n (z^(p^k)) y ∈ Q^(Q.ramificationIdx ℤ+D)) :
    rep Q i p k D y := by
  induction k generalizing z with
  | zero => exact ⟨y,hy',by simp⟩
  | succ k ih =>
    refine step hp3 hs hidx hs0 hD hDe hπ hπ' hx hm hn hm' hn' hy hk hz hu h ?_
    apply ih ((pow_dvd_pow p (Nat.le_succ k)).trans hk) (z := z^p)
      (fun σ hσ => by rw [smul_pow',hz σ hσ])
    · rwa [← pow_mul,← pow_succ']
    rwa [← pow_mul,← pow_succ']
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

omit [Finite A] in
set_option maxRecDepth 4000 in
lemma deep_fixed (hf : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • x = x) (k : ℕ) :
    ∃ v, kept Q i v ∧ v^(p^k)-x ∈ Q^(Q.ramificationIdx ℤ) := by
  obtain ⟨u,_,hu⟩ := residue_power (p := p) (i := i) x k (Q := Q)
  obtain ⟨v,hv,hv'⟩ := lift_residue Q u
  refine ⟨v,fun σ _ => hv σ,fixed_high (p := p) (fun σ => ?_) ?_⟩
  · rw [smul_sub,smul_pow',hv σ,hf σ]
  · have h := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow u v (p^k)) hv'
    simpa using Q.neg_mem (Q.add_mem hu h)

set_option maxHeartbeats 900000 in
omit [Finite A] in
set_option maxRecDepth 4000 in
lemma offset {u : 𝓞 L} (hm : ¬p ∣ m) (hn : p ∣ n+1)
    (hy : y ∉ Q) (hd : 0 < d) (hd' : d < Q.ramificationIdx ℤ)
    (hw : Exact Q (y^m-1) d) (hu : u^(n+1)-1 ∈ Q^(d+1))
    (hδ : (y*u)^m-1 ∈ Q^(d+1)) (k : ℕ) :
    ∃ v, kept Q i v ∧ Exact Q (v^(p^k)-law m n u (y*u)) d := by
  obtain ⟨b,hb,hb'⟩ := lift_residue Q y
  have h0 := over_ne p Q
  have hb1 : b^m-1 ∈ Q := by
    have ht := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow y b m) hb'
    simpa using Q.sub_mem (hw.pos.mp hd) ht
  have hb2 := fixed_high (p := p) (x := b^m-1)
    (fun σ => by rw [smul_sub,smul_pow',hb σ,smul_one]) hb1
  have hdiff : Exact Q (y^m-b^m) d := by
    simpa using hw.add_hi ((Q^(d+1)).neg_mem (Ideal.pow_le_pow_right hd' hb2))
  have hx : Exact Q (y-b) d := by
    have ht := unit (slope hm hy hb')
    rw [← geom_sum₂_mul] at hdiff
    exact (hdiff.div ht h0).2
  have hn' : ¬p ∣ n := fun h => hp.out.not_dvd_one ((Nat.dvd_add_right h).mp hn)
  have ht := (unit (slope hn' hy hb')).mul hx h0
  rw [geom_sum₂_mul,zero_add] at ht
  have ht' := (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)).mul ht h0
  rw [zero_add] at ht'
  obtain ⟨v,hv,hv'⟩ := deep_fixed (p := p) (i := i) (Q := Q) (x := (m:𝓞 L)*(1-b^n))
    (fun σ => by rw [smul_mul',invariant_nat,smul_sub,smul_one,smul_pow',hb σ]) k
  have h1 := (Q^(d+1)).add_mem (Ideal.pow_le_pow_right hd' hv')
    (Ideal.mul_mem_left _ ((m:𝓞 L)*y^n) hu)
  refine ⟨v,hv,?_⟩
  convert ht'.add_hi ((Q^(d+1)).add_mem h1 hδ) using 1
  unfold law
  rw [mul_pow y u n,pow_succ u]
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
lemma conflict (hp3 : 3 < p) {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hx : Exact Q x w) (hm : ¬p ∣ m) (hn : 0 < n) (hn' : p ∣ n+1)
    (hk : p^(k+1) ∣ s)
    (hy : y ∉ Q) (hy1 : 1-y^n ∉ Q) (hy' : kept Q i y) (hz : kept Q i z)
    (hd : 0 < d) (hd' : d < D) (hd'' : d = p^k*w) (hw : Exact Q (y^m-1) d)
    (hu : (z^(p^k))^(n+1)-1 ∈ Q^(d+1))
    (hδ : (y*z^(p^k))^m-1 ∈ Q^(d+1))
    (h : ((y*z^(p^k))^m-1)^p-(p:𝓞 L)*law m n (z^(p^k)) (y*z^(p^k)) ∈ Q^(Q.ramificationIdx ℤ+D)) :
    False := by
  have hq : (z^(p^k))^(n+1)-1 ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ d+1 by omega) hu
  have hh : 1-(y*z^(p^k))^n*z^(p^k) ∉ Q := by
    intro hf
    apply hy1
    convert Q.add_mem hf (Ideal.mul_mem_left Q (y^n) hq) using 1
    rw [mul_pow,pow_succ]
    ring
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl;simp at hm)
  have hyy : (y*z^(p^k))^m-1 ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ d+1 by omega) hδ
  have hl := lift_power hp3 hs hidx hs0 hD hDe hπ hπ' hx hm' hn hm hn' hyy
    (fun σ hσ => by rw [smul_mul',smul_pow',hy' σ hσ,hz σ hσ])
    ((pow_dvd_pow p (Nat.le_succ k)).trans hk) hz hh h
  obtain ⟨v,hv,hv'⟩ := offset (i := i) hm hn' hy hd (hd'.trans_le hDe) hw hu hδ (k+1)
  have hdvd := test hp3 hs hidx hs0 hD hDe hπ hπ' hk h hl hv hd' hv'
  rw [pow_succ',mul_assoc,← hd''] at hdvd
  exact (show d < p*d by simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt hd).not_ge (Nat.le_of_dvd hd hdvd)
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
set_option maxRecDepth 4000 in
lemma rotate {r t : ℕ} (hp : p.Prime) (he : (p:R) ∈ Q^e)
    (ha : 0 < a) (ht : 0 < t) (hr : r ≤ e)
    (hx : (x^m)^(p^a)-1 ∈ Q^(a*e))
    (c : ℕ) (hc : y^m-((x^m)^(p^t))^c ∈ Q^r) :
    let z := x^(c*(p^a-1))
    let u := z^(p^t)
    (y*u)^m-1 ∈ Q^r ∧ (u^m)^(p^a)-1 ∈ Q^(a*e+e) := by
  intro z u
  have ha' := Nat.le_mul_of_pos_left e ha
  have hu : u^m = (((x^m)^(p^t))^c)^(p^a-1) := by
    unfold u z
    simp only [← pow_mul]
    ring_nf
  constructor
  · have h1 := Ideal.mul_mem_right (u^m) _ hc
    have h2 := unit_diff hx (p^t*c)
    rw [mul_pow]
    have h3 : ((x^m)^(p^t))^c*u^m-1 ∈ Q^r := by
      rw [hu,← pow_succ',Nat.sub_add_cancel (pow_pos hp.pos _),← pow_mul ((x^m)^(p^t)),← pow_mul (x^m),← mul_assoc,mul_comm _ (p^a),pow_mul (x^m)]
      exact Ideal.pow_le_pow_right (hr.trans ha') h2
    convert (Q^r).add_mem h1 h3 using 1
    ring
  obtain ⟨b,hb⟩ := dvd_pow_self p ht.ne'
  have h4 : ((x^m)^(p^a))^p-1 ∈ Q^(a*e+e) := by
    simpa using pow_error hp he hx (by have := Nat.mul_le_mul_right (a*e) hp.two_le;omega)
      (by omega : a*e+e ≤ e+a*e)
  rw [hu]
  convert unit_diff h4 (b*c*(p^a-1)) using 2
  simp only [← pow_mul,hb]
  ring_nf

omit [IsDedekindDomain R] hQ in
set_option maxRecDepth 4000 in
lemma law_value {u : R} {n D : ℕ} (hN : n+1 = p^a*m)
    (he : (p:R) ∈ Q^e) (hD : D ≤ a*e) (hD' : D ≤ e)
    (hu : (u^m)^(p^a)-1 ∈ Q^(a*e+e))
    (hy : y*((y^m)^(p^a)-1) = (p:R)^a*m*(y-1))
    (hy' : (y^m)^(p^a)-1 ∈ Q^(a*e)) :
    ((y*u)^m)^(p^a)-1-(p:R)^a*((m:R)*(1-(y*u)^n*u)) ∈ Q^(a*e+D) := by
  have hy0 : y^(n+1)-1 ∈ Q^(a*e) := by rw [hN,mul_comm (p^a),pow_mul y]; exact hy'
  have hy1 : y*(y^(n+1)-1) = (p:R)^a*m*(y-1) := by rw [hN,mul_comm (p^a),pow_mul y];exact hy
  have hu' : u^(n+1)-1 ∈ Q^(a*e+D) := by
    rw [hN,mul_comm (p^a),pow_mul u]
    exact Ideal.pow_le_pow_right (Nat.add_le_add_left hD' _) hu
  have ht := (Q^(a*e+D)).add_mem
    (Ideal.mul_mem_left _ (y^(n+1)+(p:R)^a*m*y^n) hu')
    ((Q^(a*e+D)).sub_mem (Ideal.mul_mem_left _ (y^n) (show
      y*(y^(n+1)-1)-(p:R)^a*m*(y-1) ∈ Q^(a*e+D) from by rw [hy1,sub_self];simp))
      (mem_mul hy0 (Ideal.pow_le_pow_right hD hy0)))
  have hv := mem_mul (mem_pow he a) (Ideal.mul_mem_left _ (m:R) (Ideal.pow_le_pow_right hD hy0))
  rw [← pow_mul,mul_comm m,← hN,mul_pow]
  convert (Q^(a*e+D)).add_mem ht hv using 1
  rw [mul_pow y u n,pow_succ y,pow_succ u]
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma unequal {t : ℕ} (hp3 : 3 < p) (ht : 0 < t) (htj : t < j) (hja : j < a)
    (hm : ¬p ∣ m) (hn : 0 < n) (hN : n+1 = p^a*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hr' : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hx0 : x ∉ Q) (hy0 : y ∉ Q) (hy1 : 1-y ∉ Q)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ) (hw : 0 < w)
    (hxk : kept Q i x) (hyk : kept Q i y)
    (hx : Exact Q (x^m-1) w) (hy : Exact Q (y^m-1) (p^t*w)) : False := by
  let e := Q.ramificationIdx ℤ
  let D := p^j*w
  let r := p^(j-1)*(p-1)*w
  let d := p^t*w
  have hD : (p-1)*D=e := by unfold D e;rw [← mul_assoc,mul_comm (p-1),hidx]
  have hDe : D ≤ e := (Nat.le_mul_of_pos_left D (by omega : 0 < p-1)).trans_eq hD
  have hrp : p*r=e := by
    unfold r e
    rw [← mul_assoc,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ j),hidx]
  have hre : r ≤ e := (Nat.le_mul_of_pos_left r hp.out.pos).trans_eq hrp
  have hd : 0 < d := Nat.mul_pos (pow_pos hp.out.pos _) hw
  have hdD : d < D := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.out.one_lt htj) hw
  have hdr : d < r := by
    have h1 := Nat.pow_le_pow_right hp.out.pos (show t ≤ j-1 by omega)
    have h2 : p^(j-1) < p^(j-1)*(p-1) := by
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) (pow_pos hp.out.pos (j-1))
    exact Nat.mul_lt_mul_of_pos_right (h1.trans_lt h2) hw
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  have ha : 0 < a := by omega
  have hpN : p ∣ n+1 := by rw [hN];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hx' := high_value (Or.inl hN) hr hx0
  have hy' := high_value (Or.inl hN) hr' hy0
  have hπ' := uniform hp.out hp3 he h0 (by omega) hja hw hx hidx hx'
  have hv := travel hp.out he h0 hx (k := t) (hdD.trans_le hDe)
  have hv' : ((x^m)^(p^t))^(p^a)-1 ∈ Q^(a*e) := by
    rw [← pow_mul,mul_comm (p^t),pow_mul (x^m)]
    exact unit_diff hx' _
  have hidx' : p^(j-t)*(p-1)*d=e := by
    unfold d e
    rw [← mul_assoc,mul_right_comm (p^(j-t)) (p-1),← pow_add,Nat.sub_add_cancel htj.le,hidx]
  obtain ⟨c,hc⟩ := exponent hp3 ha hd hv hy hidx' hv' hy' hdr.le hrp.le
  let z := x^(c*(p^a-1))
  let u := z^(p^t)
  obtain ⟨hδ,hu⟩ := rotate hp.out he.1 ha ht hre hx' c hc
  have hDe' : D ≤ a*e := hDe.trans (Nat.le_mul_of_pos_left e ha)
  have hv0 := law_value hN he.1 hDe' hDe hu ((equations hr').1 hN) hy'
  have hboost := boost hp.out hp3 he h0 hD hDe ha hrp hδ hv0
  have hys : y^(n+1)-1 ∈ Q := by
    rw [hN,mul_comm (p^a),pow_mul y]
    simpa using Ideal.pow_le_pow_right (show 1 ≤ a*e by omega) hy'
  have hys' : 1-y^n ∉ Q := by
    intro h
    exact hy1 (by convert Q.neg_mem (Q.add_mem hys (Ideal.mul_mem_left Q y h)) using 1
                  rw [pow_succ'];ring)
  have hsu : u^(n+1)-1 ∈ Q^(d+1) := by
    rw [hN,mul_comm (p^a),pow_mul u]
    exact Ideal.pow_le_pow_right (by omega : d+1 ≤ a*e+e) hu
  exact conflict hp3 hs hidx (by have := pow_pos hp.out.pos j;exact Nat.mul_pos this (by omega))
    hD hDe (fun σ hσ => by rw [smul_sub,smul_pow',smul_one,hxk σ hσ]) hπ'
    hx hm hn hpN (dvd_mul_of_dvd_left (pow_dvd_pow p htj) _) hy0 hys' hyk
    (z := z) (fun σ hσ => by unfold z;rw [smul_pow',hxk σ hσ])
    hd hdD rfl hy hsu (Ideal.pow_le_pow_right hdr hδ) hboost
end SunFull
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma pick (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i)
    (hc : p ∣ C.ncard+1) :
    ∃ i ∈ C, ¬p ∣ (C ∩ orbit G i).ncard ∧ 1 < (C ∩ orbit G i).ncard ∧
      ∃ k : ℕ, 0 < k ∧ (orbit G i).ncard = p^k*(p-1) ∧ p^k ∣ (orbit G C).ncard := by
  let D := good p G C
  have hD : p ∣ D.ncard+1 := by
    have hh := Set.ncard_sdiff_add_ncard_of_subset (show D ⊆ C from fun _ h => h.1)
    rw [← hh,add_assoc] at hc
    exact (Nat.dvd_add_right (rest hC)).mp hc
  let U := {i ∈ D | (orbit G i).ncard = p}
  let V := {i ∈ D | (orbit G i).ncard ≠ p}
  have he : D.ncard = U.ncard + V.ncard := by
    have hh : D = U ∪ V := by ext i; simp only [U,V,Set.mem_union,Set.mem_ofPred_eq]; tauto
    rw [hh,Set.ncard_union_eq (s := U) (t := V) (Set.disjoint_left.mpr (fun i (hu : i ∈ U) (hv : i ∈ V) => hv.2 hu.2))]
  have hU : U.ncard ≤ 1 := by
    rcases U.eq_empty_or_nonempty with h|⟨i,hi,hio⟩
    · simp [h]
    have heq : U ⊆ C ∩ orbit G i :=
      fun _ h => ⟨h.1.1,htwin _ hi.1 _ h.1.1 h.1.2 (h.2.trans hio.symm)⟩
    let : Fact p.Prime := ⟨hp⟩
    exact (Set.ncard_le_ncard heq).trans (Nat.le_of_dvd (by decide : 0<1)
      (small_cut hC hi.1 hs (by simpa)))
  have hV : 1 < V.ncard := by
    have := Nat.le_of_dvd (by omega : 0 < D.ncard+1) hD
    omega
  let l := (orbit G C).ncard
  have hhigh (i : A) (hi : i ∈ V) :
      (orbit G i).ncard = p^(l.factorization p)*(p-1) := by
    obtain ⟨j,hj⟩ := ho i hi.1.1
    have hj' : j ≠ 0 := by rintro rfl;exact hi.2 hj
    simp only [size,if_neg hj'] at hj
    have hmass : l*(C ∩ orbit G i).ncard = p^j*(p-1) := (mass hC hi.1.1).symm.trans hj
    rw [(high hp hp3 hi.1.2 hmass).1,hj]
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite V)).mp (by omega)
  have hsub : V ⊆ C ∩ orbit G i := fun j h => ⟨h.1.1,htwin _ hi.1.1 _ h.1.1 h.1.2
    ((hhigh j h).trans (hhigh i hi).symm)⟩
  have hpos : 0 < l := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  exact ⟨i,hi.1.1,hi.1.2,hV.trans_le (Set.ncard_le_ncard hsub),l.factorization p,
    (hp.dvd_iff_one_le_factorization hpos.ne').mp hs,hhigh i hi,Nat.ordProj_dvd l p⟩

set_option maxRecDepth 4000 in
lemma next_index (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k)
    (hC : IsBlock G C) (hs : p^k ∣ (orbit G C).ncard)
    (hi : i ∈ C) (hi' : p ∣ (C ∩ orbit G i).ncard)
    (ho : (orbit G i).ncard = size p j) : k < j := by
  have hl : p^(k+1) ∣ size p j := by
    rw [← ho,mass hC hi,pow_succ]
    exact Nat.mul_dvd_mul hs hi'
  by_contra! h
  have hh := (pow_dvd_pow p (Nat.succ_le_succ h)).trans hl
  rw [pow_succ] at hh
  by_cases hj : j = 0
  · change p^(k+1) ∣ _ at hl
    rw [hj] at hl
    exact (Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < k+1)).not_ge (by
      rw [pow_one];exact Nat.le_of_dvd hp.pos hl)
  rw [size,if_neg hj] at hh
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hh)
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
open Finset

set_option maxHeartbeats 700000 in
include p in
set_option maxRecDepth 4000 in
lemma power_action {u : 𝓞 L} {s t : ℕ} {S : Set A} {j : A}
    (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 0 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ k ∈ S, Exact Q (y k) w) (hj : j ∈ S)
    (hi : Exact Q u w) (hkept : kept Q i u) (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i)
    (hσ' : σ • j ∈ S) : σ • j = j := by
  have hd := inner (p := p) ht htp ht0 hsize hidx hs hw y he hy hj
  let T := S.toFinset.erase j
  have ht' : T.card = t-1 := by
    rw [card_erase_of_mem (Set.mem_toFinset.mpr hj),← ht,Set.ncard_eq_toFinset_card']
  rw [← ht'] at hd
  have hl (k : A) (hk : k ∈ T) : y j-y k ∈ Q^w :=
    (Q^w).sub_mem (hy j hj).1 (hy k (Set.mem_toFinset.mp (mem_erase.mp hk).2)).1
  by_contra hn
  apply tight T (fun k => y j-y k) hl hd (σ • j) (mem_erase.mpr ⟨hn,Set.mem_toFinset.mpr hσ'⟩)
  rw [he]
  exact first_order (p := p) hi (hy j hj).1 σ (hkept σ hσ)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma same_power {u : 𝓞 L} {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (htp : ¬p ∣ (C ∩ orbit (Q.inertia Gal(L/ℚ)) j).ncard)
    (hidx : (orbit (Q.inertia Gal(L/ℚ)) j).ncard*w = Q.ramificationIdx ℤ) (hw : 0 < w)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hxi : Exact Q u w) (hxj : Exact Q (x j^m-1) w)
    (hkept : kept Q i u)
    (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i) : σ • j = j := by
  let I := Q.inertia Gal(L/ℚ)
  let S := C ∩ orbit I j
  have hj' : j ∈ S := ⟨hj,mem_orbit_self _⟩
  have ht0 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hj'⟩
  have hs0 : 0 < (orbit I C).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  have he' (σ : I) (k : A) : x (σ • k)^m-1 = σ.val • (x k^m-1) := by
    rw [smul_sub,smul_pow',smul_one,show x (σ • k) = σ.val • x k from he _ _]
  rw [mass hC hj,mul_assoc] at hidx
  refine power_action (p := p) (S := S) rfl htp ht0 (cut hC hj).2 hidx
    hs0 hw (fun k => x k^m-1) he' ?_ hj' hxi hkept σ hσ ?_
  · rintro k ⟨_,τ,rfl⟩
    rw [he']
    exact exact_smul τ hxj
  · have hfix := hC.smul_eq_of_mem hi (by rw [hσ];exact hi)
    exact ⟨hfix ▸ (show σ • j ∈ σ • C from Set.smul_mem_smul_set hj),mem_orbit j σ⟩
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma outside (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C) (hi : i ∈ C)
    (hlt : 1 < (C ∩ orbit (Q.inertia Gal(L/ℚ)) i).ncard)
    (hk : 0 < k) (ho : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^k*(p-1))
    (hs : p^k ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) : 1-x i ∉ Q := by
  intro h
  have h2 : 2 < p := by omega
  have haf : ((n+2)*(n+2-1)).factorization p = a := by
    rw [show n+2-1=n+1 by omega]
    exact (arithmetic ha hm (Or.inl hN)).2
  have ht := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  obtain ⟨r,hr',hv⟩ := SunNewton.root_order h2 haf rfl (hr i) ht (ht.pos.mpr h)
  obtain ⟨b,hb,hb'⟩ := SunNewton.level_orbit h2 haf hc x hx hu he hr hr' Q
  have heq := orbit_eq_iff.mpr ((hb' i).mpr hv)
  have hh : width p k = width p r := by
    rw [← hb,← heq,ho]
    simp [width,hk.ne']
  have hkr : k = r := (show StrictMono (width p) from fun _ _ h => SunNewton.width_strict h2 h).injective hh
  subst r
  apply hlt.not_ge
  apply center_cut h2 haf hc x hx hu he hr hk hr' i ho _ hC hi hs
  intro j
  rw [heq,hb']
  simp [width,hk.ne']

set_option maxRecDepth 4000 in
lemma regular (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C) (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) (hi : i ∈ C) :
    let I := Q.inertia Gal(L/ℚ)
    x i ∉ Q ∧ (∃ j < a, (orbit I i).ncard = size p j) ∧
    ∃ w, 0 < w ∧ Exact Q (x i^m-1) w ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ := by
  intro I
  have hd := hs.trans (SunPartitions.orbit_dvd hC hi)
  have hz : x i ∉ Q := fun h => hp.out.not_dvd_one (by rwa [zero_size x hx he hr i h] at hd)
  have h2 : (orbit I i).ncard ≠ p-2 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hd)
  have hh := (profile hp3 ha hm hN hc x hx hu he hr i hz h2).2
  exact ⟨hz,hh.1,hh.2.1⟩
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
lemma limited (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) (hc' : p ∣ C.ncard+1) :
    let I := Q.inertia Gal(L/ℚ)
    C.ncard ≤ p ∧ ∀ j ∈ C, (orbit I j).ncard = p*(p-1) → 1-x j ∉ Q := by
  intro I
  have ho (i : A) (hi : i ∈ C) : ∃ j, (orbit I i).ncard = size p j := by
    obtain ⟨j,_,hh⟩ := (regular hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hi).2.1
    exact ⟨j,hh⟩
  have ht (i : A) (hi : i ∈ C) (j : A) (hj : j ∈ C) :=
    SunFull.twins hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hi hj
  obtain ⟨b,hb,hb',hb'',k,hk,hbk,hsk⟩ := pick hp.out hp3 hC hs ho ht hc'
  have hb0 := outside hp3 ha hm hN hc x hx hu he hr hC hb hb'' hk hbk hsk
  obtain ⟨hb1,_,v,hv,hbv,hidx'⟩ := regular hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hb
  have hall (i : A) (hi : i ∈ C) : ¬p ∣ (C ∩ orbit I i).ncard := by
    intro hdiv
    obtain ⟨hi0,⟨j,hja,hij⟩,w,hw,hxw,hidx⟩ := regular hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hi
    have hkj := next_index hp.out hp3 hk hC hsk hi hdiv hij
    simp only [size,if_neg (by omega : j ≠ 0)] at hij
    have hvw : v = p^(j-k)*w := by
      apply Nat.eq_of_mul_eq_mul_left (by have := pow_pos hp.out.pos k;exact Nat.mul_pos this (by omega) : 0 < p^k*(p-1))
      rw [hbk] at hidx'
      rw [hidx',← mul_assoc,mul_right_comm (p^k) (p-1),← pow_add,Nat.add_sub_of_le hkj.le,← hij,hidx]
    subst v
    have hpow := (hxw.pow (over_ne p Q) (p^(j-k)))
    have hfix := same_power hC hi hb hb' hidx' hv x he hpow hbv (by
      intro σ hσ
      rw [smul_pow',smul_sub,smul_pow',smul_one,← he,show σ.val • i = i from hσ])
    exact unequal (i := i) hp3 (by omega : 0 < j-k) (by omega) hja hm
      (by rw [← hc]; exact Fintype.card_pos_iff.mpr ⟨b⟩) hN (hr i) (hr b) hi0 hb1 hb0 hij
      (by rw [← hij];exact hidx) hw
      (fun σ hσ => by rw [← he,show σ.val • i = i from hσ])
      (fun σ hσ => by rw [← he,show σ.val • b = b from hfix σ hσ]) hxw hbv
  constructor
  · have heq : good p I C = C := Set.ext fun i => ⟨fun h => h.1,fun h => ⟨h,hall i h⟩⟩
    have hh := good_size hp.out hp3 hC hs ho ht
    rw [heq] at hh
    rcases hh with h|h|h
    · omega
    · have := Nat.le_of_dvd (by omega : 0 < p-1) h
      omega
    omega
  intro i hi hi'
  have heq : (orbit I i).ncard = (orbit I b).ncard := by
    have hi1 := (high hp.out hp3 (hall i hi) (j := 1)
      ((mass hC hi).symm.trans (by rw [pow_one];exact hi'))).1
    have hb1 := (high hp.out hp3 hb' ((mass hC hb).symm.trans hbk)).1
    rw [hi',hbk,← hb1,hi1,pow_one]
  have hmem := ht b hb i hi (hall i hi) heq
  exact fun h => hb0 (by simpa using Q.add_mem h (orbit_close x he hmem))
end SunFull
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma collapse [ht : IsPretransitive G A] {z : A} (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I b).ncard = p-2) (hn : p ∣ Nat.card A+1)
    (hz : (orbit I z).ncard = 1)
    (hor : ∀ i ∉ orbit I b, i ≠ z → ∃ j, (orbit I i).ncard = size p j)
    (hmix : ∀ C : Set A, IsBlock I C → b ∈ C → ¬ C ⊆ orbit I b → (orbit I C).ncard = 1)
    (hlarge : p < (orbit I i).ncard)
    (hl : ∀ C : Set A, IsBlock I C → p ∣ (orbit I C).ncard → p ∣ C.ncard+1 →
      C.ncard ≤ p ∧ i ∉ C)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hmain (j : A) (hj : j ∉ orbit I b) (hj' : j ≠ z) : p ∣ (orbit I j).ncard := by
    obtain ⟨r,hr⟩ := hor j hj hj'
    rw [hr]
    exact (prime_size hp hp3 r).1
  have hd := SunDeep.with_simple I hp hp3 ha hz hmain hmix hB hb
  have hle : B.ncard ≤ Nat.card A := by simpa using Set.ncard_le_ncard (Set.subset_univ B)
  have hcon : p ∣ B.ncard+1 := by
    rw [show B.ncard+1 = Nat.card A+1-(Nat.card A-B.ncard) by omega]
    exact Nat.dvd_sub hn hd
  have hm {T : Set A} (hT : IsBlock G T) (hc : T.ncard = B.ncard) {j : A} (hj : j ∈ T)
      (hj' : j ∉ orbit I b) (hs : (orbit I T).ncard ≠ 1) : p ∣ (orbit I T).ncard := by
    refine SunFull.moving hp hp3 ha ?_ hT.subgroup ?_ hj hj' hs
    · intro r hr
      by_cases h : r = z
      · exact Or.inl (h.symm ▸ hz)
      exact Or.inr (hor r hr h)
    rw [hc]
    exact fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hcon)
  obtain ⟨U,hU,hi,hc⟩ := translate_to hB hb i
  have hs : (orbit I U).ncard = 1 := by
    by_contra h
    have hne : i ∉ orbit I b := fun h => by rw [orbit_eq_iff.mpr h,ha] at hlarge;omega
    exact (hl U hU.subgroup (hm hU hc hi hne h) (hc ▸ hcon)).2 hi
  have hsub : orbit I i ⊆ U := by
    rintro _ ⟨σ,rfl⟩
    exact (stable hs σ i).mpr hi
  have hbig : p < B.ncard := hlarge.trans_le ((Set.ncard_le_ncard hsub).trans hc.le)
  have all (T : Set A) (hT : IsBlock G T) (hct : T.ncard = B.ncard) : z ∈ T := by
    have hne : ¬T ⊆ orbit I b := fun h => by have := Set.ncard_le_ncard h; omega
    obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hne
    have hs' : (orbit I T).ncard = 1 := by
      by_contra h
      have := (hl T hT.subgroup (hm hT hct hj hj' h) (hct ▸ hcon)).1
      omega
    by_contra h
    have hnt : b ∉ T := by
      intro hb'
      have hh := SunDeep.main_orbit (by omega : 2 < p) ha hb' hs'
        (fun k hk hk' => hmain k hk' (fun he => h (he ▸ hk)))
      rw [hct] at hh
      exact hp.not_dvd_one ((Nat.dvd_add_right hcon).mp hh)
    have hh : p ∣ T.ncard := by
      apply SunDeep.count T (stable hs')
      intro k hk
      refine hmain k ?_ (fun he => h (he ▸ hk))
      rintro ⟨σ,rfl⟩
      exact hnt ((stable hs' σ b).mp hk)
    rw [hct] at hh
    exact hp.not_dvd_one ((Nat.dvd_add_right hh).mp hcon)
  have hzB := all B hB rfl
  apply Set.eq_univ_of_forall
  intro j
  obtain ⟨g,hg⟩ := ht.exists_smul_eq z j
  have hj : j ∈ g • B := ⟨z,hzB,hg⟩
  exact (hB.smul_eq_of_nonempty ⟨z,all _ (hB.translate g) (Set.ncard_smul_set _ _),hzB⟩) ▸ hj
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma left_blocks [IsPretransitive Gal(L/ℚ) A] (ha' : 1 < a)
    (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hz : (∏ i, -x i) = ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {B : Set A} (hB : IsBlock Gal(L/ℚ) B) (ht : 1 < B.ncard) : B = Set.univ := by
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  have hd : p ∣ n+1 := by rw [hN];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have haf : ((n+2)*(n+2-1)).factorization p = a := by
    rw [show n+2-1=n+1 by omega]
    exact (arithmetic ha hm (Or.inl hN)).2
  have hNQ : ((n+1 : ℕ) : 𝓞 L) ∈ Q := (under_nat (p := p) Q).mpr hd
  obtain ⟨z,_,hz'⟩ := Ideal.IsPrime.prod_mem_iff.mp (hz.symm ▸ hNQ : (∏ i, -x i) ∈ Q)
  rw [neg_mem_iff] at hz'
  obtain ⟨b,hb,_,hdiv,hmix⟩ := inertia_structure hp.out hp3 (Or.inl hd) Q hc x hx hu he hr
  obtain ⟨i,hi,hi'⟩ := SunNewton.level_orbit hp2 haf hc x hx hu he hr ha' Q
  simp only [width,one_ne_zero,if_false,pow_one] at hi hi'
  have hil : p < (orbit I i).ncard := by
    rw [hi]
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) hp.out.pos
  refine collapse I hp.out hp3 hb (by rw [Nat.card_eq_fintype_card,hc];exact hd)
    (zero_size x hx he hr z hz') ?_ hmix hil ?_ hB ht
  · intro j hj hj'
    have h0 : x j ∉ Q := fun h => hj' (zero_unique x hx hr j z h hz')
    have hne : (orbit I j).ncard ≠ p-2 := fun h =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hdiv j hj h0)
    obtain ⟨r,_,hr'⟩ := (profile hp3 ha hm (Or.inl hN) hc x hx hu he hr j h0 hne).2.1
    exact ⟨r,hr'⟩
  intro C hC hs hc'
  have ht' := limited hp3 ha hm hN hc x hx hu he hr hC hs hc'
  refine ⟨ht'.1,fun hiC => ht'.2 i hiC hi ?_⟩
  have hv := (hi' i).mp (mem_orbit_self _)
  have he' := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  exact (exact_ord Q (sub_ne_zero.mpr (hu i).symm)).pos.mp
    (Nat.pos_of_mul_pos_left (hv.symm ▸ he'))
end SunFull
namespace SunFull
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem first_primitive {n p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hdv : p ∣ n+1)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  have hn0 : n+1 ≠ 0 := by omega
  have ha : 0 < (n+1).factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hdv
  let m := (n+1) / p^((n+1).factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hN : n+1 = p^((n+1).factorization p)*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  by_cases ha' : (n+1).factorization p = 1
  · rw [ha',pow_one] at hN
    have hl := Nat.le_of_dvd (Nat.succ_pos n) hdv
    exact SunSimple.primitive hp hp3 hm (Or.inl hN) (by omega) hi
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  change Irreducible f at hi
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  exact hnt (Or.inr (left_blocks (by omega) hp3 ha hm hN hc x hx hu he hr hz Q hblock hb))
end SunFull
namespace SunFull
open SunFamilies Polynomial OeisA217785
open scoped Classical
variable {n : ℕ}

set_option maxRecDepth 4000 in
lemma even_prime (hn : 4 ≤ n) (ho : Even n) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) := by
  by_contra! h
  obtain ⟨b,hb⟩ := ho
  let a := (n+1).primeFactorsList.length
  have he : n+1 = 3^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hd
    have := hq.two_le
    have hl : q ≤ 3 := by by_contra! h'; exact (h q hq h').1 hd
    have h2 : q ≠ 2 := by rintro rfl;omega
    omega
  have ha : 1 < a := by
    by_contra! h'
    interval_cases a <;> norm_num at he <;> omega
  obtain ⟨q,hq,h3,hd⟩ := SunIndex.three_neighbor ha
  rw [← he] at hd
  exact (h q hq h3).2 hd

set_option maxRecDepth 4000 in
theorem all_primitive (hm : ¬(n+2).Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  by_cases hn : n ≤ 10000
  · exact SunCensus.primitive hn hm hi
  rcases n.even_or_odd with ho|ho
  · obtain ⟨p,hp,h3,hd|hd⟩ := even_prime (by omega) ho
    · exact first_primitive hp h3 hd hi
    have hl := Nat.le_of_dvd (by omega : 0 < n+2) hd
    exact primitive hp h3 hd (lt_of_le_of_ne hl (fun he => hm (he ▸ hp))) hi
  exact odd_primitive ho hm hi

set_option maxRecDepth 4000 in
theorem composite (hn : 1 ≤ n) (hc : ¬(n+1).Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) (hx : Nonexceptional n) :
    {q | Witness n q}.Infinite := by
  rcases n.even_or_odd with ho|ho
  case inr => exact odd_many ho hi
  by_cases hm : (n+2).Prime
  · exact many hn (SunLift.prime_shift_cycle hn hm)
  have hn' : 4 ≤ n := by
    by_contra! hh
    interval_cases n <;> norm_num at *
  obtain ⟨p,hp,h3,hd⟩ := even_prime hn' ho
  have hle : 2*p ≤ n+2 := by
    have h (t : ℕ) (ht : 1 ≤ t) (h : p ∣ t) (hp' : ¬t.Prime) : 2*p ≤ t := by
      obtain ⟨m,rfl⟩ := h
      have hl : 2 ≤ m := by
        by_contra! hl
        interval_cases m <;> simp_all
      simpa [mul_comm] using Nat.mul_le_mul_right p hl
    rcases hd with h'|h'
    · exact (h _ (by omega) h' hc).trans (by omega)
    exact h _ (by omega) h' hm
  apply many hn
  apply SunEarlier.finish hn hx hi (all_primitive hm hi)
  intro _
  obtain ⟨g,hg,hcy,hs⟩ := SunNewton.neighbor_cycle hp h3 hd
  refine ⟨g,hg,hcy,Or.inr ?_⟩
  rw [hs]
  omega
end SunFull
namespace SunShort
open MulAction
open scoped Classical
variable {I A : Type} [Group I] [MulAction I A] [Fintype A]
end SunShort
namespace SunShort
open NumberField Polynomial MulAction OeisA217785
open scoped Classical
end SunShort
namespace SunShort
end SunShort
namespace SunJones
open Equiv
variable {K : Type} [Field K] {A : Type}
end SunJones
namespace SunJones
open MulAction Equiv
open scoped Classical
end SunJones
namespace SunJones
open SunFamilies MulAction Equiv Polynomial OeisA217785
open scoped Classical
variable {n : ℕ}

set_option maxRecDepth 4000 in
lemma prime_irr (hn : 2 ≤ n) (hN : (n+1).Prime) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) :=
  SunPower.power_irreducible (by decide : 0 < 1) (by decide : 0 < 1) hN
    (by norm_num;omega) (by simp)
end SunJones
end

/- SunPairs -/
section
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical

set_option maxRecDepth 4000 in
lemma two_order (a : ℕ) : orderOf (2 : ZMod (3^(a+1))) = 2 * 3^a := by
  let u : ZMod (3^(a+1)) := 2
  have h4 : orderOf (u^2) = 3^a := by
    have h := ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) 1 (by norm_num) a
    norm_num [u] at h ⊢
    exact h
  have hd : 3^a ∣ orderOf u := h4 ▸ orderOf_pow_dvd 2
  have he : u^(2*3^a) = 1 := by rw [pow_mul,← h4,pow_orderOf_eq_one]
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one he)
  apply (show Nat.Coprime 2 (3^a) from (by decide : Nat.Coprime 2 3).pow_right a).mul_dvd_of_dvd_of_dvd _ hd
  have hu : (2 : ℕ)^orderOf u ≡ 1 [MOD 3^(a+1)] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    exact pow_orderOf_eq_one u
  have h3 := hu.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero a))
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at h3
  have hh := orderOf_dvd_of_pow_eq_one h3
  rwa [show orderOf (2 : ZMod 3) = 2 by
    apply orderOf_eq_prime <;> decide] at hh

set_option maxRecDepth 4000 in
lemma rotation {A : Type} [Fintype A] [Zero A] (f : Perm A) (a : ℕ)
    (h : f^(3^(a+1)) = 1) (h0 : f 0 = 0) (h' : ∀ x, (f^(3^a)) x = x → x = 0) :
    3^(a+1) ∣ Fintype.card A - 1 := by
  have hs : f.support = univ.erase 0 := by
    ext x
    simp only [mem_support,mem_erase,mem_univ,and_true]
    constructor
    · rintro hx rfl;exact hx h0
    intro hx hy
    exact hx (h' x (pow_apply_eq_self_of_apply_eq_self hy _))
  rw [← card_univ,← card_erase_of_mem (mem_univ (0 : A)),← hs,← sum_cycleType]
  apply Multiset.dvd_sum
  intro n hn
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    ((dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one h))
  by_cases hh : a+1 ≤ i
  · exact pow_dvd_pow _ hh
  rw [cycleType,Multiset.mem_map] at hn
  obtain ⟨c,hc,hcard⟩ := hn
  have hc' := (mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < c.support.card from
    (two_le_card_support_of_ne_one hc'.ne_one).trans' (by decide : 0 < 2))
  have hcx := cycle_is_cycleOf hx hc
  have hf : c^(3^a) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    change c.support.card = 3^i at hcard
    rw [hc'.orderOf,hcard]
    exact pow_dvd_pow _ (by omega)
  have he : x = 0 := h' x (by rw [← cycleOf_pow_apply_self,← hcx,hf];rfl)
  subst x
  rw [hcx] at hc
  exact ((mem_support.mp (cycleOf_mem_cycleFactorsFinset_iff.mp hc)) h0).elim
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical

set_option maxRecDepth 4000 in
abbrev B := ZMod 2

set_option maxRecDepth 4000 in
abbrev Word := ℕ → B

set_option maxRecDepth 4000 in
def shift (u : Word) (k : ℕ) : Word := fun i => u (i+k)

set_option maxRecDepth 4000 in
def Rel (u : Word) (t : ℕ) : Prop := ∀ i, u i + u (i+t) = u (i+2*t)
variable {t a : ℕ} {u : Word}

set_option maxRecDepth 4000 in
lemma periodic (h : Rel u t) (i : ℕ) : u (i+3*t) = u i := by
  rw [show i+3*t = i+t+2*t by omega,← h,show i+t+t=i+2*t by omega,← h]
  exact (by decide : ∀ a b : B, b+(a+b)=a) _ _

set_option maxRecDepth 4000 in
lemma code {S : Submodule B Word} (ht : t = 3^a)
    (hr : ∀ u ∈ S, Rel u t) (hs : ∀ u ∈ S, shift u 1 ∈ S)
    (hu : u ∈ S) (hne : u ≠ 0) (w : Fin (2*t) → B) :
    ∃ v ∈ S, ∀ i : Fin (2*t), v i = w i := by
  have ht0 : 0 < t := ht ▸ by positivity
  let R : S → (Fin (2*t) → B) := fun v i => v.val i
  have hR : Function.Injective R := by
    intro x y he
    apply Subtype.ext
    funext i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < 2*t
      · exact congrFun he ⟨i,hi⟩
      let k := i-2*t
      have hx := hr _ x.prop k
      have hy := hr _ y.prop k
      rw [show k+2*t = i by omega] at hx hy
      rw [← hx,← hy,ih k (by omega),ih (k+t) (by omega)]
  let : Finite S := Finite.of_injective R hR
  let : Fintype S := Fintype.ofFinite _
  let f : S → S := fun v => ⟨shift v.val 1,hs _ v.prop⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    rw [← periodic (hr _ x.prop) i, ← periodic (hr _ y.prop) i,
      show i+3*t = (i+3*t-1)+1 by omega]
    exact congrFun (congrArg Subtype.val he) _
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hp (k : ℕ) (x : S) (i : ℕ) : ((σ^k) x).val i = x.val (i+k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change ((σ^k) x).val (i+1) = _
      rw [ih,show i+1+k = i+k.succ by omega]
  have h0 : σ^(3^(a+1)) = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    funext i
    rw [hp,pow_succ',← ht,periodic (hr _ x.prop)]
    rfl
  have h1 (x : S) (h : (σ^(3^a)) x = x) : x = 0 := by
    have eq (i : ℕ) : x.val (i+t) = x.val i := by rw [ht,← hp,h]
    apply Subtype.ext
    funext i
    have hx := hr _ x.prop i
    rw [show i+2*t=i+t+t by omega,eq (i+t),eq] at hx
    exact add_right_cancel (hx.trans (zero_add _).symm)
  let d := Module.finrank B S
  have hd : Fintype.card S = 2^d := by
    rw [Module.card_eq_pow_finrank (K := B),ZMod.card]
  have hp2 : 0 < d := by
    by_contra! hh
    have hc := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial S from
      ⟨⟨⟨u,hu⟩,0,fun h => hne (congrArg Subtype.val h)⟩⟩)
    rw [hd,show d = 0 by omega,pow_zero] at hc
    omega
  have hm := rotation σ a h0 rfl h1
  rw [hd,← Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by decide)),← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at hm
  have he := orderOf_dvd_of_pow_eq_one hm.symm
  rw [two_order,← ht] at he
  have he' := Nat.le_of_dvd hp2 he
  have hi := Fintype.card_le_of_injective R hR
  have hc : Fintype.card (Fin (2*t) → B) = 2^(2*t) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have hsur := (Fintype.bijective_iff_injective_and_card R).mpr
    ⟨hR,hi.antisymm (by rw [hc,hd];exact Nat.pow_le_pow_right (by decide) he')⟩
  obtain ⟨v,hv⟩ := hsur.2 w
  exact ⟨v,v.prop,fun i => congrFun hv i⟩
end SunPair
namespace SunPair
open Finset
open scoped Classical
variable {t a : ℕ}

set_option maxRecDepth 4000 in
lemma add_self (b : B) : b+b=0 := (by decide : ∀ a : B, a+a=0) b

set_option maxRecDepth 4000 in
theorem sparse (ht : t = 3^a) {C : Submodule B Word}
    (hs : ∀ u ∈ C, shift u 1 ∈ C) {v : Word} (hv : v ∈ C)
    (hn : v ≠ 0) (he : ∀ i, v i + v (i+2*t) = v (i+4*t)) :
    ∃ u ∈ C, u 0 = 1 ∧ ∀ k < 6*t, u k ≠ 0 → k ∈ ({0,2*t,3*t,5*t} : Finset ℕ) := by
  have ht0 : 0 < t := ht ▸ by positivity
  let D : Submodule B Word := {
    carrier := {u | u ∈ C ∧ Rel u t}
    zero_mem' := ⟨C.zero_mem,by intro i;simp⟩
    , add_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨C.add_mem hx hy, fun i => by
        simp only [Pi.add_apply,← hx' i,← hy' i];abel⟩
    smul_mem' := by
      rintro c x ⟨hx,hx'⟩
      exact ⟨C.smul_mem c hx, fun i => by
        simp only [Pi.smul_apply,← hx' i,smul_add]⟩ }
  have hD (u : Word) (hu : u ∈ D) : Rel u t := hu.2
  have hS (u : Word) (hu : u ∈ D) : shift u 1 ∈ D := by
    refine ⟨hs _ hu.1,fun i => ?_⟩
    simp only [shift,show i+t+1=i+1+t by omega,show i+2*t+1=i+1+2*t by omega]
    exact hD u hu (i+1)
  have hne : ∃ u ∈ D, u ≠ 0 := by
    have hC (k : ℕ) : shift v k ∈ C := by
      induction k with
      | zero => exact hv
      | succ k ih =>
        convert hs _ ih using 1
        funext i
        unfold shift
        rw [show i+k.succ = i+1+k by omega]
    by_cases h : Rel v t
    · exact ⟨v,⟨hv,h⟩,hn⟩
    let u := v + shift v (3*t)
    have he' (i : ℕ) : v (i+6*t) = v i := by
      have h' := he (i+2*t)
      rw [show i+2*t+2*t=i+4*t by omega,show i+2*t+4*t=i+6*t by omega,← he i] at h'
      rw [← h']
      exact (by decide : ∀ a b : B,b+(a+b)=a) _ _
    have hu (i : ℕ) : u (i+3*t) = u i := by
      simp only [u,shift,Pi.add_apply,show i+3*t+3*t=i+6*t by omega,he']
      exact add_comm _ _
    have hu' (i : ℕ) : u i + u (i+2*t) = u (i+4*t) := by
      simp only [u,shift,Pi.add_apply,show i+2*t+3*t=i+3*t+2*t by omega,
        show i+4*t+3*t=i+3*t+4*t by omega,← he i,← he (i+3*t)]
      abel
    have hrel : Rel u t := by
      intro i
      have h' := hu' i
      rw [show i+4*t=i+t+3*t by omega,hu] at h'
      rw [← h',← add_assoc,add_self,zero_add]
    refine ⟨u,⟨C.add_mem hv (hC _),hrel⟩,fun hz => ?_⟩
    apply h
    intro i
    have h' := congrFun hz (i+t)
    change v (i+t)+v (i+t+3*t) = 0 at h'
    rw [show i+t+3*t=i+4*t by omega,← he i] at h'
    exact (by decide : ∀ a b c : B,b+(a+c)=0 → a+b=c) _ _ _ h'
  obtain ⟨x,hx,hx'⟩ := hne
  obtain ⟨u,hu,hw⟩ := code ht hD hS hx hx' (fun i => if i.val = 0 then 1 else 0)
  have low (k : ℕ) (hk : k < 2*t) : u k = if k = 0 then 1 else 0 := hw ⟨k,hk⟩
  have mid (k : ℕ) (hk : k < 3*t) (hn : u k ≠ 0) : k = 0 ∨ k = 2*t := by
    by_cases h : k < 2*t
    · exact Or.inl (by by_contra hh;exact hn ((low k h).trans (if_neg hh)))
    right
    by_contra hh
    apply hn
    have hl := hD _ hu (k-2*t)
    rw [low _ (by omega), low (k-2*t+t) (by omega), if_neg (by omega), if_neg (by omega),
      show k-2*t+2*t=k by omega,add_zero] at hl
    exact hl.symm
  refine ⟨u,hu.1,(low 0 (by omega)).trans (if_pos rfl),fun k hk hn => ?_⟩
  simp only [mem_insert,mem_singleton]
  by_cases hl : k < 3*t
  · have := mid k hl hn;omega
  have heq : u k = u (k-3*t) := by
    have hy := periodic (hD _ hu) (k-3*t)
    rwa [Nat.sub_add_cancel (by omega : 3*t ≤ k)] at hy
  have := mid (k-3*t) (by omega) (fun h => hn (heq.trans h))
  omega
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A]
    {r : A → F} {f g h : Perm A} {i j : A}

set_option maxRecDepth 4000 in
def Pairs (r : A → F) := ∀ i, (univ.filter fun j => r j = r i).card = 2

set_option maxRecDepth 4000 in
def Holds (r : A → F) (g : Perm A) := ∀ i, r (g i) = r i

set_option maxRecDepth 4000 in
def bit (g : Perm A) (i : A) : B := if g i = i then 0 else 1

omit [Fintype A] in
set_option maxRecDepth 4000 in
lemma zero_bit : bit g i = 0 ↔ g i = i := by simp [bit]

set_option maxRecDepth 4000 in
lemma Pairs.third (hp : Pairs r) {x y z : A} (hy : r y = r x) (hz : r z = r x)
    (h1 : y ≠ x) (h2 : z ≠ x) : y = z := by
  by_contra h
  have he : ({x,y,z} : Finset A) ⊆ univ.filter fun i => r i = r x := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp_all
  have hl := card_le_card he
  rw [hp x] at hl
  simp [h1.symm,h2.symm,h] at hl

set_option maxRecDepth 4000 in
lemma same (hp : Pairs r) (hg : Holds r g) (hr : r j = r i) : bit g j = bit g i := by
  by_cases h : j = i
  · rw [h]
  have move {x y : A} (hxy : x ≠ y) (h' : r x = r y) (hy : g y = y) : g x = x := by
    by_contra hx
    have hh : g x = y := hp.third (hg x) h'.symm hx hxy.symm
    exact hxy (g.injective (hh.trans hy.symm))
  simp [bit,show g j = j ↔ g i = i from ⟨move (Ne.symm h) hr.symm,move h hr⟩]

set_option maxRecDepth 4000 in
lemma bit_mul (hp : Pairs r) (hg : Holds r g) (hh : Holds r h) (i : A) :
    bit (g*h) i = bit g i + bit h i := by
  by_cases hi : h i = i
  · simp [bit,hi]
  have hj : bit g (h i) = bit g i := same hp hg (hh i)
  by_cases hg' : g i = i
  · have hg'' := zero_bit.mp (hj.trans (zero_bit.mpr hg'))
    simp [bit,hg',hg'',hi]
  have hm : g (h i) = i := by
    by_contra ht
    have ha := hp.third ((hg _).trans (hh i)) (hh i) ht hi
    exact hg' (zero_bit.mp ((same hp hg (hh i)).symm.trans (zero_bit.mpr ha)))
  simp only [bit,mul_apply,hm,if_neg hi,if_neg hg']
  decide

set_option maxRecDepth 4000 in
def Rot (r : A → F) (f : Perm A) := ∀ i j, r (f i) = r (f j) ↔ r i = r j

omit [Fintype A] [DecidableEq A] in
set_option maxRecDepth 4000 in
lemma rot_pow (hf : Rot r f) (k : ℕ) : Rot r (f^k) := by
  induction k with
  | zero => simp [Rot]
  | succ k ih => intro i j;rw [pow_succ',mul_apply,mul_apply,hf,ih]

omit [Fintype A] [DecidableEq A] in
set_option maxRecDepth 4000 in
lemma rotate (hf : Rot r f) (hg : Holds r g) : Holds r (f⁻¹*g*f) := by
  intro i
  apply (hf _ _).mp
  simp [hg _]

omit [Fintype A] in
set_option maxRecDepth 4000 in
lemma bit_rotate (f g : Perm A) (i : A) : bit (f⁻¹*g*f) i = bit g (f i) := by
  simp only [bit,mul_apply,inv_eq_iff_eq]
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A]
    {r : A → F} {G : Subgroup (Perm A)} {f g : Perm A} {b : A} {a t : ℕ}

set_option maxHeartbeats 850000 in
set_option maxRecDepth 4000 in
theorem four_pairs (ht : t = 3^a) (hp : Pairs r) (hf : f ∈ G) (hf' : Rot r f)
    (hc : r ((f^(6*t)) b) = r b)
    (hcover : ∀ i, r ((f^(2*t)) i) = r i ∨ ∃ k < 6*t, r i = r ((f^k) b))
    (hg : g ∈ G) (hg' : Holds r g) (hb : g b = b) (hn : g ((f^(2*t)) b) ≠ (f^(2*t)) b) :
    ∃ u ∈ G, u ≠ 1 ∧ u.support.card ≤ 8 := by
  let low (i : A) := r ((f^(2*t)) i) = r i
  let seq (q : Perm A) : Word := fun k => bit q ((f^k) b)
  let C : Submodule B Word := {
    carrier := {v | ∃ q ∈ G, Holds r q ∧ (∀ i, low i → q i = i) ∧ seq q = v}
    zero_mem' := by
      refine ⟨1,G.one_mem,fun i => rfl,fun i _ => rfl,?_⟩
      funext k; exact zero_bit.mpr rfl
    , add_mem' := by
      rintro x y ⟨p,hp',hpr,hpl,rfl⟩ ⟨q,hq,hqr,hql,rfl⟩
      refine ⟨p*q,G.mul_mem hp' hq,fun i => (hpr _).trans (hqr i),?_,?_⟩
      · intro i hi; rw [mul_apply,hql i hi,hpl i hi]
      funext i; exact bit_mul hp hpr hqr _
    smul_mem' := by
      intro c x hx
      rcases (by decide : ∀ c : B, c = 0 ∨ c = 1) c with rfl|rfl
      · rw [zero_smul]
        refine ⟨1,G.one_mem,fun i => rfl,fun i _ => rfl,?_⟩
        funext k; exact zero_bit.mpr rfl
      rwa [one_smul] }
  have hS (u : Word) (hu : u ∈ C) : shift u 1 ∈ C := by
    obtain ⟨q,hq,hqr,hql,rfl⟩ := hu
    refine ⟨f⁻¹*q*f,G.mul_mem (G.mul_mem (G.inv_mem hf) hq) hf,rotate hf' hqr,?_,?_⟩
    · intro i hi
      have hli : low (f i) := by
        unfold low
        rw [← mul_apply,← pow_succ,pow_succ',mul_apply,hf']
        exact hi
      simp [hql _ hli]
    funext k
    simp only [shift,seq,bit_rotate,pow_succ',mul_apply]
  let v := seq (g*((f^(2*t))⁻¹*g*f^(2*t)))
  have hv : v ∈ C := by
    have hft := G.pow_mem hf (2*t)
    have hr := rotate (rot_pow hf' (2*t)) hg'
    refine ⟨_,G.mul_mem hg (G.mul_mem (G.mul_mem (G.inv_mem hft) hg) hft),
      fun i => (hg' _).trans (hr i),fun i hi => zero_bit.mp ?_,rfl⟩
    rw [bit_mul hp hg' hr,bit_rotate,same hp hg' (show r ((f^(2*t)) i) = r i from hi),add_self]
  have hv' (i : ℕ) : v i = seq g i + seq g (i+2*t) := by
    unfold v seq
    rw [bit_mul hp hg' (rotate (rot_pow hf' _) hg'),bit_rotate,← mul_apply,← pow_add,add_comm (2*t)]
  have hn' : v ≠ 0 := by
    intro h
    have h' := hv' 0
    rw [h,Pi.zero_apply,zero_add] at h'
    simp only [seq,pow_zero,one_apply,zero_bit.mpr hb,zero_add] at h'
    exact hn (zero_bit.mp h'.symm)
  have he (i : ℕ) : v i + v (i+2*t) = v (i+4*t) := by
    have hh : seq g (i+6*t) = seq g i := by
      unfold seq
      apply same hp hg'
      rw [pow_add,mul_apply]
      exact (rot_pow hf' i _ _).mpr hc
    rw [hv',hv',hv',show i+2*t+2*t=i+4*t by omega,show i+4*t+2*t=i+6*t by omega,hh]
    exact (by decide : ∀ x y z : B, x+y+(y+z)=z+x) _ _ _
  obtain ⟨w,hw,hw',htop⟩ := sparse ht hS hv hn' he
  obtain ⟨q,hq,hqr,hql,rfl⟩ := hw
  refine ⟨q,hq,?_,?_⟩
  · rintro rfl
    exact zero_ne_one ((zero_bit.mpr (by rfl : (1 : Perm A) ((f^0) b) = _)).symm.trans hw')
  let T : Finset ℕ := {0,2*t,3*t,5*t}
  let U (k : ℕ) := univ.filter fun i => r i = r ((f^k) b)
  have hsub : q.support ⊆ T.biUnion U := by
    intro i hi
    have hnq := mem_support.mp hi
    obtain ⟨k,hk,hki⟩ := (hcover i).resolve_left (fun h => hnq (hql i h))
    have hwk : seq q k ≠ 0 := fun h => hnq (zero_bit.mp ((same hp hqr hki).trans h))
    exact mem_biUnion.mpr ⟨k,htop k hk hwk,mem_filter.mpr ⟨mem_univ _,hki⟩⟩
  have hcT : T.card ≤ 4 := by
    have hp0 : 0 < t := ht ▸ by positivity
    simp [T,show 2*t ≠ 3*t by omega,show 2*t ≠ 5*t by omega,show 3*t ≠ 5*t by omega,hp0.ne']
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul T U 2 (fun k _ =>
    (hp ((f^k) b)).le)).trans (by omega))
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}
    {f g h : Perm A} {a : A}

set_option maxRecDepth 4000 in
lemma separate (hf : f.IsCycle) (T : Finset A) (ht : T ⊆ f.support)
    (hc : T.card * T.card < f.support.card) :
    ∃ k : ℕ, ∀ i ∈ T, (f^k) i ∉ T := by
  by_contra! hx
  choose y hy h using hx
  let F (i : Fin f.support.card) : T × T := (⟨_,hy i⟩,⟨_,h i⟩)
  have hi : Function.Injective F := by
    intro i j hij
    have he : y i = y j := congrArg (fun u => u.1.val) hij
    have he' : (f^(i:ℕ)) (y i) = (f^(j:ℕ)) (y j) := congrArg (fun u => u.2.val) hij
    rw [← he] at he'
    have hp := hf.pow_eq_pow_iff.mpr ⟨y i,mem_support.mp (ht (hy _)),he'⟩
    have hm := (pow_eq_pow_iff_modEq.mp hp)
    rw [hf.orderOf] at hm
    exact Fin.ext (hm.eq_of_lt_of_lt i.isLt j.isLt)
  have hl := Fintype.card_le_of_injective F hi
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at hl
  exact hc.not_ge hl

set_option maxRecDepth 4000 in
theorem three_cycle (hg : g ∈ G) (hh : h ∈ G) (ha : g a ≠ a) (hb : h a ≠ a)
    (hi : ∀ i, g i ≠ i → h i ≠ i → i = a) :
    ∃ k ∈ G, IsThreeCycle k := by
  have ga : h (g a) = g a := by
    by_contra h'
    exact ha (hi _ (fun e => ha (g.injective e)) h')
  have ha' : g (h a) = h a := by
    by_contra h'
    exact hb (hi _ h' (fun e => hb (h.injective e)))
  have hab : g a ≠ h a := by intro he;rw [he] at ga;exact hb (h.injective ga)
  let k := (h*g)⁻¹*(g*h)
  refine ⟨k,G.mul_mem (G.inv_mem (G.mul_mem hh hg)) (G.mul_mem hg hh),?_⟩
  have hm (i : A) : i ∈ k.support ↔ g (h i) ≠ h (g i) := by
    rw [mem_support,show k = _ from rfl,mul_apply,Ne,inv_eq_iff_eq]
    rfl
  let b := g⁻¹ a
  let c := h⁻¹ a
  have hba : b ≠ a := fun he => ha ((congrArg g he.symm).trans (by simp [b]))
  have hca : c ≠ a := fun he => hb ((congrArg h he.symm).trans (by simp [c]))
  have hgb : g b = a := by simp [b]
  have hhc : h c = a := by simp [c]
  have hhb : h b = b := by
    by_contra h'
    exact hba (hi _ (hgb ▸ hba.symm) h')
  have hgc : g c = c := by
    by_contra h'
    exact hca (hi _ h' (hhc ▸ hca.symm))
  have hbc : b ≠ c := by intro he;rw [he,hgc] at hgb;contradiction
  have heq : k.support = {a,b,c} := by
    ext i
    rw [hm,mem_insert,mem_insert,mem_singleton]
    constructor
    · intro he
      by_cases gi : g i = i
      · rw [gi] at he
        have hne : h i ≠ i := fun e => he (by rw [e,gi])
        have ht := hi (h i) he (fun e => hne (h.injective e))
        exact Or.inr (Or.inr (h.injective (ht.trans hhc.symm)))
      by_cases hj : h i = i
      · rw [hj] at he
        have ht := hi (g i) (fun e => gi (g.injective e)) (Ne.symm he)
        exact Or.inr (Or.inl (g.injective (ht.trans hgb.symm)))
      exact Or.inl (hi i gi hj)
    rintro (rfl|rfl|rfl)
    · rw [ha',ga];exact hab.symm
    · rw [hhb,hgb];exact hb.symm
    · rw [hgc,hhc];exact ha
  rw [← card_support_eq_three_iff,heq]
  simp [hba.symm,hca.symm,hbc]

set_option maxRecDepth 4000 in
theorem small (hpr : IsPreprimitive G A) (hf : f ∈ G) (hcy : f.IsCycle)
    (hl : f.support.card + 1 = Fintype.card A) (hg : g ∈ G) (hne : g ≠ 1)
    (hs : (g.support.card - 1) * (g.support.card - 1) < f.support.card) :
    alternatingGroup A ≤ G := by
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_support_of_ne_one hne))
  obtain ⟨b,hb⟩ := card_eq_one.mp (show f.supportᶜ.card = 1 by rw [card_compl];omega)
  have hb' : f b = b := notMem_support.mp (mem_compl.mp (by rw [hb];simp))
  obtain ⟨s,he⟩ := exists_smul_eq G a b
  have hsa : s.val a = b := he
  let T := (g.support.erase a).image s.val
  have ht : T ⊆ f.support := by
    intro i hi
    by_contra h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hm := mem_compl.mpr h
    rw [hb,mem_singleton,← hsa] at hm
    exact (mem_erase.mp hj).1 (s.val.injective hm)
  have hc : T.card = g.support.card - 1 :=
    (card_image_of_injective _ s.val.injective).trans (card_erase_of_mem ha)
  obtain ⟨k,hk⟩ := separate hcy T ht (by rwa [hc])
  let q := s.val⁻¹ * f^k * s.val
  have hq : q ∈ G := G.mul_mem (G.mul_mem (G.inv_mem s.prop) (G.pow_mem hf k)) s.prop
  have hqa : q a = a := by
    simp only [q,mul_apply,hsa,pow_apply_eq_self_of_apply_eq_self hb']
    rw [← hsa];exact s.val.symm_apply_apply a
  have hu := G.mul_mem (G.mul_mem hq hg) (G.inv_mem hq)
  have hmov (i : A) : (q*g*q⁻¹) i ≠ i ↔ g (q⁻¹ i) ≠ q⁻¹ i := by
    rw [mul_apply,mul_apply,Ne,eq_inv_iff_eq.symm]
  have ha' := mem_support.mp ha
  obtain ⟨v,hv,h3⟩ := three_cycle hg hu ha' ((hmov a).mpr (by rwa [inv_eq_iff_eq.mpr hqa.symm]))
    (by
      intro i hi hi'
      by_contra hia
      have hxi : q⁻¹ i ≠ a := fun h => hia ((inv_eq_iff_eq.mp h).trans hqa)
      have hmem : s.val (q⁻¹ i) ∈ T :=
        mem_image_of_mem _ (mem_erase.mpr ⟨hxi,mem_support.mpr ((hmov i).mp hi')⟩)
      apply hk _ hmem
      have heq : (f^k) (s.val (q⁻¹ i)) = s.val i := by
        have hiq := q.apply_symm_apply i
        change s.val⁻¹ ((f^k) (s.val (q⁻¹ i))) = i at hiq
        exact inv_eq_iff_eq.mp hiq
      rw [heq]
      exact mem_image_of_mem _ (mem_erase.mpr ⟨hia,mem_support.mpr hi⟩))
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hpr h3 hv
end SunPair
namespace SunPair
open Equiv Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {t a : ℕ}

set_option maxRecDepth 4000 in
lemma period (a : ℕ) {z : F} (hz : z^(3^(a+1)) = 1) :
    z^(2^(2*3^a)) = z := by
  have he : (2:ℕ)^(2*3^a) ≡ 1 [MOD 3^(a+1)] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      ← two_order a,pow_orderOf_eq_one]
  exact (pow_eq_pow_of_modEq he hz).trans (pow_one z)

set_option maxRecDepth 4000 in
lemma distinct {z : F} (hz : IsPrimitiveRoot z (3^(a+1)))
    {i j : ℕ} (hi : i < 2*3^a) (hj : j < 2*3^a) (h : z^(2^i) = z^(2^j)) : i = j := by
  have hz' := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,hz.pow_eq_one⟩
  rw [hz'.pow_eq_pow_iff_modEq,← hz.eq_orderOf,← ZMod.natCast_eq_natCast_iff,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at h
  have h2 : IsOfFinOrder (2:ZMod (3^(a+1))) := orderOf_pos_iff.mp (by rw [two_order];positivity)
  rw [h2.pow_eq_pow_iff_modEq,two_order] at h
  exact h.eq_of_lt_of_lt hi hj

set_option maxRecDepth 4000 in
lemma cover {z y : F} (hz : IsPrimitiveRoot z (3^(a+1))) (hy : IsPrimitiveRoot y (3^(a+1))) :
    ∃ k < 2*3^a, y = z^(2^k) := by
  let T := range (2*3^a)
  let f (i : ℕ) := z^(2^i)
  have hs : T.image f ⊆ primitiveRoots (3^(a+1)) F := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (mem_primitiveRoots (by positivity)).mpr (hz.pow_of_coprime _
      (((by decide : Nat.Coprime 2 3).pow_right _).pow_left _))
  have he := eq_of_subset_of_card_le hs (by
    rw [hz.card_primitiveRoots,Nat.totient_prime_pow_succ Nat.prime_three,card_image_of_injOn]
    · simp [T,mul_comm]
    intro i hi j hj
    exact distinct hz (mem_range.mp hi) (mem_range.mp hj))
  have hmem := (mem_primitiveRoots (by positivity)).mpr hy
  rw [← he] at hmem
  obtain ⟨k,hk,he⟩ := mem_image.mp hmem
  exact ⟨k,mem_range.mp hk,he.symm⟩

set_option maxRecDepth 4000 in
lemma top {z : F} (h : z^(3^(a+1)) = 1) (hn : z^(3^a) ≠ 1) :
    IsPrimitiveRoot z (3^(a+1)) := by
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h)
  have hh : i = a+1 := by
    by_contra h'
    exact hn (orderOf_dvd_iff_pow_eq_one.mp (he ▸ pow_dvd_pow _ (by omega : i ≤ a)))
  rw [hh] at he
  exact he ▸ IsPrimitiveRoot.orderOf z
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → F} {f : Perm A}

set_option maxRecDepth 4000 in
lemma primitive_point (ht : t = 3^a) (hp : Pairs r) (hn : 6*t < Fintype.card A) :
    ∃ i, r i ^ (3*t) ≠ 1 := by
  by_contra! h
  let S := univ.image r
  have hsub : S ⊆ nthRootsFinset (3*t) (1:F) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (mem_nthRootsFinset (ht ▸ by positivity) _).mpr (h i)
  have hc : S.card ≤ 3*t :=
    (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
  let U (z : F) := univ.filter fun i => r i = z
  have hh : (univ : Finset A) ⊆ S.biUnion U := by
    intro i hi
    exact mem_biUnion.mpr ⟨r i,mem_image_of_mem _ hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hl := (card_le_card hh).trans (card_biUnion_le_card_mul _ _ 2 (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (hp i).le))
  rw [card_univ] at hl
  omega
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A] [Field F] [CharP F 2]
    {r : A → F} {G : Subgroup (Perm A)} {f g : Perm A} {a t : ℕ}

set_option maxRecDepth 4000 in
theorem alternating (ht : t = 3^a) (hp : Pairs r) (hn : Fintype.card A + 2 = 18*t)
    (hl : 3 ≤ t) (hr : ∀ i, r i ^ (9*t) = 1)
    (hf : f ∈ G) (hf' : ∀ i, r (f i) = (r i)^2)
    (hd : ∀ i j, r i ≠ r j → ∃ q ∈ G, Holds r q ∧ q i = i ∧ q j ≠ j)
    (hpr : IsPreprimitive G A) (hg : g ∈ G) (hcy : g.IsCycle)
    (hcard : g.support.card + 1 = Fintype.card A) : alternatingGroup A ≤ G := by
  obtain ⟨b,hb⟩ := primitive_point ht hp (by omega)
  have h1 : 3*t = 3^(a+1) := by rw [pow_succ',ht]
  have h2 : 9*t = 3^(a+1+1) := by rw [pow_succ',← h1];ring
  have h3 : 6*t = 2*3^(a+1) := by rw [← h1];ring
  rw [h1] at hb
  simp only [h2] at hr
  have hz := top (hr b) hb
  have hrot : Rot r f := by
    intro i j
    rw [hf',hf']
    exact (frobenius_inj F 2).eq_iff
  have hit (k : ℕ) (i : A) : r ((f^k) i) = (r i)^(2^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_apply,hf',ih,← pow_mul,pow_succ]
  have hc : r ((f^(6*t)) b) = r b := by rw [hit,h3];exact period _ (hr b)
  have hne : r b ≠ r ((f^(2*t)) b) := by
    rw [hit]
    intro h
    have he : (r b)^(2^0) = (r b)^(2^(2*t)) := by simpa using h
    have := distinct hz (by omega : 0 < 2*3^(a+1)) (by omega : 2*t < 2*3^(a+1)) he
    omega
  have hcov (i : A) : r ((f^(2*t)) i) = r i ∨ ∃ k < 6*t, r i = r ((f^k) b) := by
    by_cases hi : r i ^ (3^(a+1)) = 1
    · left
      rw [hit,ht]
      exact period a hi
    obtain ⟨k,hk,he⟩ := cover hz (top (hr i) hi)
    exact Or.inr ⟨k,h3 ▸ hk,he.trans (hit k b).symm⟩
  obtain ⟨q,hq,hq',hx,hy⟩ := hd _ _ hne
  obtain ⟨u,hu,hu',hu8⟩ := four_pairs ht hp hf hrot hc hcov hq hq' hx hy
  apply small hpr hg hcy hcard hu hu'
  have hle : u.support.card-1 ≤ 7 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul hle hle) (by omega)
end SunPair

end
