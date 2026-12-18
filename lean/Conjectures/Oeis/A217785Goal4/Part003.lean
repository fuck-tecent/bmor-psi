import Conjectures.Oeis.A217785Goal4.Part002

section
open NumberField
open scoped nonZeroDivisors
namespace SunNewton
open NumberField MulAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n M : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma away_order {z : 𝓞 L} (hM : 0 < M) (hpM : p ∣ M)
    (hv : Exact Q (z^M-1) (M.factorization p * Q.ramificationIdx ℤ)) :
    ∃ m d l : ℕ, Exact Q (z^m-1) d ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
  let a := M.factorization p
  let m := M / p^a
  have hme : m*p^a = M := Nat.div_mul_cancel (Nat.ordProj_dvd M p)
  have ha : 0 < a := (hp.out.dvd_iff_one_le_factorization hM.ne').mp hpM
  have he := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hy : Exact Q ((z^m)^(p^a)-1) ((a+0)*Q.ramificationIdx ℤ) := by rw [← pow_mul,hme];exact hv
  have hz : z^m-1 ≠ 0 := fun h => hy.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
  have ht := exact_ord Q hz
  have hd : 0 < ord Q (z^m-1) := by
    apply ht.pos.mpr
    let : Fact p.Prime := hp
    let r := Ideal.Quotient.mk Q
    let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
    have hpf : (p : 𝓞 L ⧸ Q) = 0 := by
      rw [← map_natCast r]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl p))
    let : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
    apply hQ.isPrime.mem_of_pow_mem (p^a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,← map_pow,← map_one r,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hy.pos.mp (by rw [add_zero];exact Nat.mul_pos ha he))
  rcases power_order rfl he ht hd hy with h|h|⟨l,hp',hl⟩
  · rw [zero_mul] at h
    omega
  · omega
  exact ⟨m,_,l,ht,hd,hp',hl⟩

set_option maxRecDepth 4000 in
lemma away (hN : p ∣ n+1 ∨ p ∣ n+2)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hx : x i ∉ Q) (hu : 1-x i ∉ Q) :
    p ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard := by
  have hx1 : x i-1 ∉ Q := fun h => hu (by simpa using Q.neg_mem h)
  have hex : ∃ m d l : ℕ, Exact Q (x i^m-1) d ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
    rcases hN with hN|hN
    · apply away_order (by omega : 0 < n+1) hN
      have ht := (nat_exact (p := p) Q (show n+1 ≠ 0 by omega)).mul (unit hx1) (over_ne p Q)
      have heq : ((n+1 : ℕ) : 𝓞 L)*(x i-1) = x i*(x i^(n+1)-1) := by
        rw [mul_sub (x i),← pow_succ',hr];ring
      rw [heq,add_zero] at ht
      exact (ht.div (unit hx) (over_ne p Q)).2
    · apply away_order (by omega : 0 < n+2) hN
      rw [show x i^(n+2)-1 = ((n+2 : ℕ) : 𝓞 L)*(x i-1) by rw [hr];push_cast;ring]
      exact (nat_exact (p := p) Q (show n+2 ≠ 0 by omega)).mul (unit hx1) (over_ne p Q)
  obtain ⟨m,d,l,hd,hpos,hp',hl⟩ := hex
  have hh := orbit_order p Q (fun j => x j^m - 1) (by
    intro σ j;rw [he,smul_sub,smul_pow',smul_one]) i hd
  rw [← hl] at hh
  exact hp'.trans (Nat.dvd_of_mul_dvd_mul_right hpos hh)
end SunNewton
namespace SunDeep
open SunPartitions MulAction Equiv
open scoped Pointwise Classical
variable {G A : Type} [Group G] [Fintype A] [MulAction G A]

set_option maxRecDepth 4000 in
lemma fixed_pow {A : Type} [MulAction G A] {g : G} {x : A} (h : g • x = x) (k : ℕ) :
    g^k • x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_smul,h,ih]

set_option maxRecDepth 4000 in
lemma mixed (a : A) {M : ℕ}
    (hc : M.Coprime (orbit G a).ncard)
    (ht : ∃ σ : G, ∀ i j : orbit G a, ∃ k : ℕ, (σ ^ k) • i = j)
    (hk : ∀ (σ : G) (i : A), i ∉ orbit G a → (σ^M) • i = i)
    (C : Set A) (hC : IsBlock G C) (ha : a ∈ C) (h : ¬ C ⊆ orbit G a) :
    (orbit G C).ncard = 1 := by
  let S := orbit G a
  obtain ⟨σ,hσ⟩ := ht
  let ρ := toPermHom G S σ
  have hr : ρ.IsCycleOn (Finset.univ : Finset S) := by
    rw [Finset.coe_univ]
    refine ⟨ρ.bijOn (fun _ => by simp),fun i _ j _ => ?_⟩
    obtain ⟨k,hk⟩ := hσ i j
    refine ⟨k,?_⟩
    rw [zpow_natCast]
    unfold ρ
    rw [← map_pow]
    exact hk
  have hd : orderOf ρ ∣ (orbit G a).ncard := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext i : 1
    apply (hr.pow_apply_eq (Finset.mem_univ i)).mpr
    rw [Finset.card_univ,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.coprime_dvd_right hd)
  let τ := (σ^M)^m

  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp h
  have hfix : τ • i = i := by
    unfold τ
    exact fixed_pow (hk σ i hi') _
  have hτ : τ • C = C := hC.smul_eq_of_mem hi (by rw [hfix];exact hi)
  have ht' : toPermHom G S τ = ρ := by unfold τ; rw [map_pow,map_pow]; exact hm
  rw [Set.ncard_eq_one]
  refine ⟨C,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨k,hk'⟩ := hσ ⟨a,mem_orbit_self _⟩ ⟨g • a,mem_orbit _ _⟩
  have hv : (τ^k) • a = g • a := by
    have he : toPermHom G S (τ^k) ⟨a,mem_orbit_self _⟩ = ⟨g • a,mem_orbit _ _⟩ := by
      rw [map_pow,ht']
      unfold ρ
      rw [← map_pow]
      exact hk'
    exact congrArg Subtype.val he
  apply hC.smul_eq_of_mem ha
  rw [← hv]
  have hpow : (τ^k) • C = C := fixed_pow hτ k
  exact hpow ▸ (show (τ^k) • a ∈ (τ^k) • C from ⟨a,ha,rfl⟩)

set_option maxRecDepth 4000 in
lemma count {p : ℕ} (s : Set A)
    (hinv : ∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, p ∣ (orbit G i).ncard) : p ∣ s.ncard := by
  classical
  induction s using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hsub : orbit G a ⊆ s := by
      rintro _ ⟨σ,rfl⟩
      exact (hinv σ a).mpr ha
    have hlt : s \ orbit G a ⊂ s :=
      ⟨Set.sdiff_subset,fun h => (h ha).2 (mem_orbit_self _)⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub]
    apply dvd_add _ (hc a ha)
    apply ih _ (Set.ncard_lt_ncard hlt) _ (fun i hi => hc i hi.1)
    intro σ i
    have h : σ • i ∈ orbit G a ↔ i ∈ orbit G a := by
      rw [← orbit_eq_iff, orbit_smul,orbit_eq_iff]
    rw [Set.mem_sdiff,Set.mem_sdiff,hinv,h]

set_option maxRecDepth 4000 in
lemma main_orbit {p : ℕ} {a : A} (hp : 2 < p) (ha : (orbit G a).ncard = p-2)
    {B : Set A} (h : a ∈ B) (hs : (orbit G B).ncard = 1)
    (hc : ∀ i ∈ B, i ∉ orbit G a → p ∣ (orbit G i).ncard) :
    p ∣ B.ncard+2 := by
  have hsub : orbit G a ⊆ B := by
    rintro _ ⟨σ,rfl⟩
    exact (stable hs σ _).mpr h
  have hd : p ∣ (B \ orbit G a).ncard := by
    apply count (G := G) (B \ orbit G a) _ (fun i (hi : i ∈ B \ orbit G a) => hc i hi.1 hi.2)
    intro σ i
    rw [Set.mem_sdiff,Set.mem_sdiff,stable hs,← orbit_eq_iff,orbit_smul,orbit_eq_iff]
  rw [← Set.ncard_sdiff_add_ncard_of_subset hsub,ha,add_assoc,Nat.sub_add_cancel hp.le]
  exact dvd_add hd (dvd_refl _)

set_option maxRecDepth 4000 in
lemma no_simple [IsPretransitive G A] (I : Subgroup G) {p : ℕ} (_hp : p.Prime) (hp2 : 2 < p)
    {a : A} (ha : (orbit I a).ncard = p-2) (hc : ∀ i ∉ orbit I a, p ∣ (orbit I i).ncard)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) :
    B.ncard ∣ p-2 ∨ p ∣ B.ncard+2 := by
  obtain ⟨C,hC,h,h'⟩ := translate_to hB hb a
  rw [← h']
  have hsub : IsBlock I C := hC.subgroup
  by_cases hs : C ⊆ orbit I a
  · left
    let j : MulActionHom (@id I) (orbit I a) A := ⟨Subtype.val,fun _ _ => rfl⟩
    have hb' := hsub.preimage j
    have hcard := hb'.ncard_dvd_card (show (j ⁻¹' C).Nonempty from
      ⟨⟨a,mem_orbit_self _⟩,h⟩)
    have hinj : Function.Injective j := Subtype.val_injective
    have hres : C ⊆ Set.range j := fun x hx => ⟨⟨x,hs hx⟩,rfl⟩
    rwa [Set.ncard_preimage_of_injective_subset_range hinj hres,
      Nat.card_coe_set_eq, ha] at hcard
  · right
    have hst := hmix C hsub h hs
    exact main_orbit hp2 ha h hst (fun i _ => hc i)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4000 in
lemma with_simple [ht : IsPretransitive G A] (I : Subgroup G) {p : ℕ} (_hp : p.Prime)
    (hp3 : 3 < p) {a z : A} (ha : (orbit I a).ncard = p-2)
    (hz : (orbit I z).ncard = 1) (hc : ∀ i ∉ orbit I a, i ≠ z → p ∣ (orbit I i).ncard)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) :
    p ∣ Nat.card A - B.ncard := by
  have hp2 : 2 < p := by omega
  obtain ⟨T,hT,hzT,hcard⟩ := translate_to hB hb z
  rw [← hcard, ← Set.ncard_compl]
  have hst : (orbit I T).ncard = 1 := Nat.eq_one_of_dvd_one
    ((orbit_dvd hT.subgroup hzT).trans (dvd_of_eq hz))
  have haT : a ∈ T := by
    by_contra haT
    have hdis (i : A) (hi : i ∈ T) : i ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact haT ((stable hst σ a).mp hi)
    have hd : p ∣ (T \ {z}).ncard := by
      apply count (G := I) (T \ {z}) _ (fun i (hi : i ∈ T \ {z}) => hc i (hdis i hi.1) hi.2)
      intro σ i
      have hz' : σ • z = z := by
        obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp hz
        have he (k : A) (h : k ∈ orbit I z) : k = b := Set.mem_singleton_iff.mp (hb ▸ h)
        exact (he _ (mem_orbit z σ)).trans (he _ (mem_orbit_self z)).symm
      have hf : σ • i = z ↔ i = z := by
        conv_lhs => rhs; rw [← hz']
        exact (MulAction.injective σ).eq_iff
      simp only [Set.mem_sdiff,stable hst, Set.mem_singleton_iff,hf]
    have ht' := Set.ncard_sdiff_singleton_add_one hzT
    have hlarge : p-2 < T.ncard := by
      have := Nat.le_of_dvd (by omega : 0 < (T \ {z}).ncard) hd
      omega
    obtain ⟨g,hg⟩ := ht.exists_smul_eq z a
    let C := g • T
    have hC : IsBlock I C := (hT.translate g).subgroup
    have haC : a ∈ C := ⟨z,hzT,hg⟩
    have hzC : z ∉ C := by
      intro h
      have he : C = T := hT.smul_eq_of_nonempty ⟨z,h,hzT⟩
      exact haT (he ▸ haC)
    have hct : C.ncard = T.ncard := Set.ncard_smul_set _ _
    have hsc := hmix C hC haC (fun h =>
      hlarge.not_ge (hct ▸ (Set.ncard_le_ncard h).trans ha.le))
    have hd' := main_orbit hp2 ha haC hsc (fun i hi hi' =>
      hc i hi' (fun he => hzC (he ▸ hi)))
    have h3 : p ∣ 3 := by
      rw [show 3 = C.ncard+2 - (T \ {z}).ncard by omega]
      exact Nat.dvd_sub hd' hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 h3
  apply count (G := I)
  · intro σ i
    rw [Set.mem_compl_iff,Set.mem_compl_iff,stable hst]
  · intro i hi
    apply hc i
    · rintro ⟨σ,rfl⟩
      exact hi ((stable hst σ a).mpr haT)
    · exact fun h => hi (h.symm ▸ hzT)
end SunDeep
namespace SunNewton
open NumberField MulAction Polynomial OeisA217785
open scoped Classical Pointwise
variable {p a n : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma inertia_structure (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime]
    (hN : p ∣ n+1 ∨ p ∣ n+2)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) :
    let I := Q.inertia Gal(L/ℚ)
    ∃ b, (orbit I b).ncard = p-2 ∧ x b ∉ Q ∧
      (∀ i ∉ orbit I b, x i ∉ Q → p ∣ (orbit I i).ncard) ∧
      (∀ C : Set A, IsBlock I C → b ∈ C → ¬ C ⊆ orbit I b → (orbit I C).ncard = 1) := by
  intro I
  let a := ((n+2)*(n+2-1)).factorization p
  have ha : ((n+2)*(n+2-1)).factorization p = a := rfl
  have ha' : 1 ≤ a := by
    unfold a
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  have hp2 : 2 < p := by omega
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  rw [show width p 0 = p-2 from rfl] at hb hb'
  let M := (p*(p-1))^(Nat.card I)
  have hM : M.Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).pow_left _
  have hk (σ : I) (i : A) (hi : i ∉ orbit I b) : (σ^M) • i = i := by
    apply hx
    rw [show x ((σ^M) • i) = (σ^M).val • x i from he _ _]
    by_cases h0 : x i ∈ Q
    · exact zero_fixed _ _ (hr i) h0
    have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    apply ordinary_fixed (σ^M) hp2 ha ha' h0 (hr i) hw _
      (remove_primes _ σ (Nat.card I) orderOf_le_card)
    apply lt_of_le_of_ne _ (mt (hb' i).mpr hi)
    by_cases hd : ord Q (1-x i) = 0
    · simp [hd]
    obtain ⟨r,_,hv⟩ := root_order hp2 ha rfl (hr i) hw (Nat.pos_of_ne_zero hd)
    exact (Nat.mul_le_mul_right _ (width_mono hp2 (Nat.zero_le r))).trans hv.le
  have hlt : Fintype.card (orbit I b) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hb
    exact hb.trans_lt (by omega)
  have ht := SunLift.small_orbit Q (over_ne p Q) hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)

  refine ⟨b,hb,?_,?_,SunDeep.mixed b (hb.symm ▸ hM) ht hk⟩
  · intro hz
    have h1 : (orbit I b).ncard = 1 := by
      rw [Set.ncard_eq_one]
      refine ⟨b,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      rintro _ ⟨σ,rfl⟩
      apply hx
      rw [show x (σ • b) = σ.val • x b from he _ _]
      exact zero_fixed σ _ (hr b) hz
    have hh : p-2 = 1 := hb.symm.trans h1
    omega
  · intro i hi hz
    by_cases h : 1-x i ∈ Q
    · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
      obtain ⟨r,hr',hv⟩ := root_order hp2 ha rfl (hr i) hw (hw.pos.mpr h)
      have h0 : r ≠ 0 := by rintro rfl; exact hi ((hb' i).mpr hv)
      obtain ⟨j,hj,hj'⟩ := level_orbit hp2 ha hc x hx hu he hr hr' Q
      have hij : orbit I i = orbit I j := orbit_eq_iff.mpr ((hj' i).mpr hv)
      rw [hij,hj,width,if_neg h0]
      exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
    · exact away hN x he hr i hz h
end SunNewton
namespace SunFrobBlocks
open MulAction Equiv
open scoped Pointwise
variable {G A : Type} [Group G] [MulAction G A] [Finite A]

set_option maxRecDepth 4000 in
lemma union_dvd [IsPretransitive G A] {B : Set A} (hb : IsBlock G B)
    (hn : B.Nonempty) (S : Set A) (hs : ∀ g : G, ∀ x ∈ g • B, x ∈ S → g • B ⊆ S) :
    B.ncard ∣ S.ncard := by
  classical
  induction S using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · simp
    obtain ⟨b,hb'⟩ := hn
    obtain ⟨g,hg⟩ := exists_smul_eq G b a
    have ha' : a ∈ g • B := ⟨b,hb',hg⟩
    have hsub := hs g a ha' ha
    have hlt : S \ (g • B) ⊂ S := ⟨Set.sdiff_subset,fun h => (h ha).2 ha'⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub, Set.ncard_smul_set]
    apply dvd_add _ (dvd_refl _)
    apply ih _ (Set.ncard_lt_ncard hlt)
    rintro f x hx ⟨hxS,hxg⟩ y hy
    refine ⟨hs f x hx hxS hy, fun hyg => hxg ?_⟩
    have heq : (f*g⁻¹) • g • B = g • B :=
      (hb.translate g).smul_eq_of_nonempty ⟨y,by rw [← mul_smul,inv_mul_cancel_right];exact hy,hyg⟩
    rw [← mul_smul,inv_mul_cancel_right] at heq
    rwa [← heq]

set_option maxRecDepth 4000 in
lemma fixed_block {g : G} {B : Set A} (hg : g • B = B) {x : A} (hx : x ∈ B) :
    g^B.ncard.factorial • x = x := by
  have h : ∀ a, toPerm g a ∈ B ↔ a ∈ B := by
    intro a
    have ht : g • a ∈ g • B ↔ a ∈ B := Set.smul_mem_smul_set_iff
    rw [hg] at ht
    exact ht
  have hc : (toPerm g).subtypePerm h ^ B.ncard.factorial = 1 := by
    have he := pow_card_eq_one' (x := (toPerm g).subtypePerm h)
    rwa [Nat.card_perm,Nat.card_coe_set_eq] at he
  rw [Perm.subtypePerm_pow] at hc
  have hh := congrArg (fun u : Perm B => (u ⟨x,hx⟩).val) hc
  change ((toPermHom G A g)^B.ncard.factorial) x = x at hh
  rw [← map_pow] at hh
  exact hh

set_option maxRecDepth 4000 in
lemma pow_of_dvd {F : Type} [Monoid F] {x : F} {d m : ℕ} (hd : d ∣ m) (hx : x^d = 1) :
    x^m = 1 := by
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul,hx,one_pow]

set_option maxRecDepth 4000 in
lemma fixed_dvd [IsPretransitive G A] {F : Type} [Field F]
    {B : Set A} (hb : IsBlock G B) (hn : B.Nonempty)
    {m p d : ℕ} (hm : m ≠ 0) (hp : 0 < p) (hd : d ∣ p-1)
    (hper : m.gcd (p^B.ncard.factorial-1) ∣ d)
    (r : A → F) (hr : ∀ i, r i^m = 1)
    (hf : ∀ i, r i ^ p = r i → ∃ g : G, g • i = i ∧ ∀ j, r (g • j) = r j^p) :
    B.ncard ∣ {i | r i ^ d = 1}.ncard := by
  apply union_dvd hb hn
  intro g i hi hdi j hj
  change r i ^ d = 1 at hdi
  have hi' : r i ^ p = r i := by
    have he := pow_of_dvd hd hdi
    calc
      _ = r i^(p-1)*r i := by rw [← pow_succ,Nat.sub_add_cancel hp]
      _ = _ := by rw [he,one_mul]
  obtain ⟨σ,hσ,hf'⟩ := hf i hi'
  have hs : σ • g • B = g • B := (hb.translate g).smul_eq_of_mem hi (by rwa [hσ])
  have he (k : ℕ) : r (σ^k • j) = r j^(p^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' σ, mul_smul,hf',ih,pow_succ p,pow_mul]
  have hh := he B.ncard.factorial
  have hh' := fixed_block hs hj
  rw [Set.ncard_smul_set] at hh'
  rw [hh'] at hh
  have hr' : r j ≠ 0 := by
    intro hz
    have := hr j
    rw [hz,zero_pow hm] at this
    exact zero_ne_one this
  have hv : r j^(p^B.ncard.factorial-1) = 1 := by
    apply mul_right_cancel₀ hr'
    rw [← pow_succ,Nat.sub_add_cancel (pow_pos hp _),← hh,one_mul]
  exact pow_of_dvd ((Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one (hr j)) (orderOf_dvd_of_pow_eq_one hv)).trans hper)
    (pow_orderOf_eq_one (r j))
end SunFrobBlocks
namespace SunFrobBlocks
open Polynomial Finset NumberField MulAction
variable {A F : Type} [Fintype A] [Field F] {d p m : ℕ}

set_option maxRecDepth 4000 in
lemma roots_card [hp : Fact p.Prime] [CharP F p] (hd : d ∣ p-1) :
    (nthRootsFinset d (1 : F)).card = d := by
  have hf : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [hf] at hg
  have h : IsPrimitiveRoot (g : ZMod p) (p-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  let f := ZMod.castHom (dvd_refl p) F
  have h' := h.map_of_injective f.injective
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hprim := h'.pow (by have := hp.out.two_le;omega) hk
  exact hprim.card_nthRootsFinset
open scoped Classical in

set_option maxRecDepth 4000 in
lemma count_fixed [hp : Fact p.Prime] [CharP F p] (hp2 : 2 < p) (hmp : (m : F) ≠ 0)
    (hd : d ∣ p-1) (hm : d ∣ m)
    (r : A → F) {c : ℕ} (hf : (∏ i, (X - C (r i))) * (X - 1)^2 =
      X^c * ((X : F[X])^m - 1)^p) :
    {i | r i ^ d = 1}.ncard = p*d-2 := by
  let s := univ.filter fun i => r i ^ d = 1
  let t := nthRootsFinset d (1 : F)
  have hd' : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hmt : Set.MapsTo r s t := fun i hi =>
    (mem_nthRootsFinset hd' _).mpr (mem_filter.mp hi).2
  have he : {i | r i ^ d = 1} = (s : Set A) := by ext; simp [s]
  rw [he,Set.ncard_coe_finset,card_eq_sum_card_fiberwise hmt]
  have hc (b : F) (hb : b ∈ t) :
      (s.filter fun i => r i = b).card = if b = 1 then p-2 else p := by
    have hb' := (mem_nthRootsFinset hd' _).mp hb
    have hz : b ≠ 0 := fun h => zero_ne_one (α := F) (by rwa [h,zero_pow hd'.ne'] at hb')
    have h : s.filter (fun i => r i = b) = univ.filter (fun i => r i = b) := by
      ext i
      simp only [s,mem_filter,mem_univ,true_and]
      exact and_iff_right_of_imp (fun h => h.symm ▸ hb')
    rw [h]
    exact SunResidue.cluster_card hp2 hmp r hf b hz (pow_of_dvd hm hb')
  have h1 : (1 : F) ∈ t := (mem_nthRootsFinset hd' _).mpr (one_pow _)
  rw [← add_sum_erase _ _ h1,hc _ h1,if_pos rfl]
  have hsum : (∑ b ∈ t.erase 1, (s.filter fun i => r i = b).card) = (d-1)*p := by
    rw [sum_congr rfl (g := fun _ => p) (fun i hi =>
      (hc i (mem_erase.mp hi).2).trans (if_neg (mem_erase.mp hi).1)),
      sum_const,card_erase_of_mem h1,smul_eq_mul,show t.card = d from roots_card hd]
  rw [hsum,Nat.sub_mul,one_mul,mul_comm d p]
  have := Nat.le_mul_of_pos_right p hd'
  omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxRecDepth 4000 in
lemma lift_frob [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ σ : Gal(L/ℚ), ∀ x : 𝓞 L, Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x)^p := by
  have h : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← show Ideal.span {(p : ℤ)} = Q.under ℤ from Q.over_def _]
    rw [Nat.card_congr (Int.quotientSpanEquivZMod (p : ℤ)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card,Int.natAbs_natCast]
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) Q
  refine ⟨σ,fun x => ?_⟩
  rw [← map_pow,Ideal.Quotient.eq]
  have hh : σ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := hσ x
  rwa [h] at hh
end SunFrobBlocks
namespace SunFrobBlocks
open SunResidue SunNewton Polynomial NumberField MulAction Finset
open scoped Classical
variable {A F : Type} [Fintype A] [Field F] {p n m d : ℕ}
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] [IsPretransitive Gal(L/ℚ) A]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
lemma frob_test (hp : p.Prime) (hp2 : 2 < p) (hpm : ¬p ∣ m) (hN : n+2 = p*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L))
    {B : Set A} (hb : IsBlock Gal(L/ℚ) B) (hn : B.Nonempty)
    (hd : d ∣ p-1) (hm : d ∣ m) (hper : m.gcd (p^B.ncard.factorial-1) ∣ d) :
    B.ncard ∣ p*d-2 := by
  have hm' : m ≠ 0 := fun h => hpm (by rw [h];exact dvd_zero _)
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (i : A) := f (x i)
  let I := Q.inertia Gal(L/ℚ)
  have hpf : (p : K) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hmf : (m : K) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := p) Q).mp hpm)
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  have hx1 (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨c,hc'⟩ := mod_factor f hpf (Or.inr hN) hc x hx hx1 hr
  have hr' (i : A) : r i^m = 1 := by
    have heq : r i^(n+2) = 1 := by
      have h := congrArg f (hr i)
      have h0 : (((n+1 : ℕ) : K)+1) = 0 := by
        rw [← Nat.cast_succ,show (n+1).succ = n+2 from rfl,hN,Nat.cast_mul,hpf,zero_mul]
      rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,h0,zero_mul] at h
      change f (x i) ^ (n+2) = _
      linear_combination h - h0
    have hz : (r i^m-1)^p = 0 := by
      rw [sub_pow_char,one_pow,← pow_mul,mul_comm m p,← hN,heq,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have hne (i : A) : r i ≠ 0 := fun h => zero_ne_one (α := K) (by
    have := hr' i; rwa [h,zero_pow hm'] at this)
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  obtain ⟨a,ha,_,hother⟩ := clusters hp2 Q hpm (Or.inr hN) hc x hx he hr ho
  have hfiber (i : A) : {j | r j = r i} = orbit I i := by
    symm
    have hs : orbit I i ⊆ {j | r j = r i} := by
      rintro _ ⟨σ,rfl⟩;exact hinv σ i
    apply Set.eq_of_subset_of_ncard_le hs
    have heq : {j | r j = r i} = (↑(univ.filter fun j => r j = r i) : Set A) := by ext; simp
    rw [heq,Set.ncard_coe_finset,cluster_card hp2 hmf r hc' _ (hne i) (hr' i)]
    by_cases hi : i ∈ orbit I a
    · rw [orbit_eq_iff.mpr hi,ha]
      split
      · exact le_rfl
      · rename_i h
        have hh := cluster_card hp2 hmf r hc' 1 one_ne_zero (one_pow _)
        rw [if_pos rfl] at hh
        obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (univ.filter fun j => r j = 1).card by omega)
        have hb' := (mem_filter.mp hb).2
        have hba : b ∉ orbit I a := by
          intro hba
          have hbi : b ∈ orbit I i := by rw [orbit_eq_iff.mpr hi];exact hba
          exact h ((show r b = r i from hs hbi).symm.trans hb')
        have hb'' := (hother b hba).resolve_left (fun h => hne b (Ideal.Quotient.eq_zero_iff_mem.mpr h.1))
        have hsub : (orbit I b).toFinset ⊆ univ.filter fun j => r j = 1 := by
          intro j hj
          obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
          exact mem_filter.mpr ⟨mem_univ _,(hinv σ b).trans hb'⟩
        have hle := card_le_card hsub
        rw [← Set.ncard_eq_toFinset_card',hb'',hh] at hle
        omega
    · rw [(hother i hi).resolve_left (fun h => hne i (Ideal.Quotient.eq_zero_iff_mem.mpr h.1))]
      split <;> omega
  rw [← count_fixed hp2 hmf hd hm r hc']
  apply fixed_dvd hb hn hm' hp.pos hd hper r hr'
  intro i hi
  obtain ⟨σ,hσ⟩ := lift_frob (p := p) Q
  have ht (j : A) : r (σ • j) = r j ^ p := by unfold r;rw [he];exact hσ _
  have hs : i ∈ orbit I (σ • i) := by
    rw [← hfiber]
    exact ((ht i).trans hi).symm
  obtain ⟨τ,hτ⟩ := hs
  exact ⟨τ.val * σ, by rw [mul_smul];exact hτ,fun j => by
    rw [mul_smul];exact (hinv τ _).trans (ht j)⟩
end SunFrobBlocks
namespace SunDeep
open SunPartitions SunNewton
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
open SunBasic

set_option maxHeartbeats 850000 in
set_option maxRecDepth 4000 in
lemma strong_restrictions {n : ℕ} :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → ¬ IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧
      (∀ p : ℕ, p.Prime → 3 < p →
        (p ∣ n+1 → p ∣ b+1 ∧ p ∣ k-1) ∧ (p ∣ n+2 → b ∣ p-2 ∨ p ∣ b+2)) ∧
      (∀ p m d : ℕ, p.Prime → 2 < p → ¬p ∣ m → n+2 = p*m →
        d ∣ p-1 → d ∣ m → m.gcd (p^b.factorial-1) ∣ d → b ∣ p*d-2) := by
  intro f A hi h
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
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hc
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
  obtain ⟨k,hk⟩ := hB.ncard_dvd_card ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have hk' : 1 < k := by
    by_contra! he
    exact hnt (Or.inr (hB.eq_univ_of_card_lt (by
      rw [hk]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))))
  have hbk := hk.symm.trans hnat
  refine ⟨B.ncard,k,hb,hk',hbk,?_,?_⟩
  rotate_left
  ·
    intro p m d hp hp2 hm hN hd hm' hper
    obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
    exact SunFrobBlocks.frob_test hp hp2 hm hN hc x hx he hr ho hblock
      ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) hd hm' hper
  intro p hp hp3
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have hp2 : 2 < p := by omega
  constructor
  · intro hN
    obtain ⟨a,ha,ha',ho',hmix⟩ := inertia_structure hp hp3 (Or.inl hN) Q hc x hx hne he hr
    have hNQ : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      exact (under_nat (p := p) Q).mpr hN
    obtain ⟨z,_,hz'⟩ := Ideal.IsPrime.prod_mem_iff.mp (hz.symm ▸ hNQ : (∏ i, -x i) ∈ Q)
    rw [neg_mem_iff] at hz'
    have hu (i : A) (h : x i ∈ Q) : i = z :=
      hx (SunBlocks.unique_zero Q (Nat.succ_pos n) hNQ _ _ h hz' (hr i) (hr z))
    have hz1 : (orbit I z).ncard = 1 := by
      rw [Set.ncard_eq_one]
      refine ⟨z,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      rintro _ ⟨σ,rfl⟩
      apply hu
      rw [show x (σ • z) = σ.val • x z from he _ _]
      exact (SunBlocks.inertia_mem Q σ.val σ.prop _).mpr hz'
    apply block_congruences hp hN hb hk' hbk
    rw [← hnat]
    exact with_simple I hp hp3 ha hz1 (fun i hi hiz =>
      ho' i hi (fun h => hiz (hu i h))) hmix hblock hb
  · intro hN
    obtain ⟨a,ha,_,ho',hmix⟩ := inertia_structure hp hp3 (Or.inr hN) Q hc x hx hne he hr
    have hu (i : A) : x i ∉ Q := by
      intro h'
      have hpow := Ideal.pow_mem_of_mem Q h' (n+2) (by omega)
      rw [hr] at hpow
      have h1 := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) h') hpow
      rw [sub_sub_cancel] at h1
      have h2 : ((n+2 : ℕ) : 𝓞 L) ∈ Q := by
        exact (under_nat (p := p) Q).mpr hN
      have h3 : (1 : 𝓞 L) ∈ Q := by simpa [Nat.cast_succ] using Q.sub_mem h2 h1
      exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr h3)
    exact no_simple I hp hp2 ha (fun i hi => ho' i hi (hu i))
      hmix hblock hb
end SunDeep
namespace SunCensus

set_option maxRecDepth 4000 in
def test (b k : ℕ) : Bool :=
  let n := b*k
  (6*(b+1))^13 % (n+1) == 0 &&
    (n+2).minFac != n+2 &&
    (n+2).primeFactorsList.all (fun p => p ≤ 3 || Nat.mod (p-2) b == 0 || Nat.mod (b+2) p == 0)

set_option maxRecDepth 4000 in
def passes (b : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 2 (10000/b-1)).filter (test b)).map (fun k => (b,k))

set_option maxRecDepth 4000 in
def check (a len : ℕ) : List (ℕ × ℕ) :=
  (List.range' a len).flatMap passes

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b0 : check 2 20 = [(3,341)] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b1 : check 22 100 = [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b2 : check 122 500 = [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b3 : check 622 1000 = [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b4 : check 1622 1000 = [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b5 : check 2622 1000 = [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b6 : check 3622 1379 = [] := by decide +kernel
end SunCensus
namespace SunCensus
open Polynomial OeisA217785 MulAction
open scoped Classical

set_option maxRecDepth 4000 in
lemma power_bound {N D : ℕ} (hN : 0 < N) (h : N ≤ 10002) (hD : 0 < D)
    (hp : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ D) :
    N ∣ D^13 := by
  rw [← Nat.factorization_le_iff_dvd hN.ne' (by positivity),Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases h0 : N.factorization p = 0
  · simp [h0]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0)
  have hb := hp p hprime (Nat.dvd_of_factorization_pos h0)
  have hc := (hprime.dvd_iff_one_le_factorization hD.ne').mp hb
  have hle : N.factorization p ≤ 13 := by
    by_contra! he
    have h1 := Nat.le_of_dvd hN ((hprime.pow_dvd_iff_le_factorization hN.ne').mpr
      (show 14 ≤ N.factorization p from he))
    have h2 := Nat.pow_le_pow_left hprime.two_le 14
    norm_num at h2
    omega
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma found {b k : ℕ} (hb : 1 < b) (hk : 1 < k) (h : b*k ≤ 10000) (ht : test b k) :
    b = 3 ∧ k = 341 := by
  have hb' : b ≤ 5000 := by have := Nat.mul_le_mul_left b hk;omega
  have hk' : k ≤ 10000/b := by rw [Nat.le_div_iff_mul_le (by omega),mul_comm];exact h
  have he (a len : ℕ) (ha : a ≤ b) (hl : b < a+len) : (b,k) ∈ check a len := by
    apply List.mem_flatMap.mpr
    refine ⟨b,List.mem_range'.mpr ⟨b-a,by omega,by omega⟩,?_⟩
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨k-2,by omega,by omega⟩,ht⟩,rfl⟩
  by_cases h1 : b < 22
  · have hv := he 2 20 hb h1
    rw [b0] at hv
    simpa using hv
  by_cases h2 : b < 122
  · have hv := he 22 100 (by omega) h2; rw [b1] at hv;exact (List.not_mem_nil hv).elim
  by_cases h3 : b < 622
  · have hv := he 122 500 (by omega) h3; rw [b2] at hv;exact (List.not_mem_nil hv).elim
  by_cases h4 : b < 1622
  · have hv := he 622 1000 (by omega) h4; rw [b3] at hv;exact (List.not_mem_nil hv).elim
  by_cases h5 : b < 2622
  · have hv := he 1622 1000 (by omega) h5; rw [b4] at hv;exact (List.not_mem_nil hv).elim
  by_cases h6 : b < 3622
  · have hv := he 2622 1000 (by omega) h6; rw [b5] at hv;exact (List.not_mem_nil hv).elim
  have hv := he 3622 1379 (by omega) (by omega); rw [b6] at hv;exact (List.not_mem_nil hv).elim

set_option maxRecDepth 4000 in
theorem primitive {n : ℕ} (hn : n ≤ 10000) (hM : ¬ (n+2).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A := by
  intro f A hi
  by_contra h
  obtain ⟨b,k,hb,hk,hbk,ht,hf⟩ := SunDeep.strong_restrictions (n := n) hi h
  subst n
  have hp : b*k+1 ∣ (6*(b+1))^13 := by
    apply power_bound (by omega) (by omega) (by positivity)
    intro p hprime hd
    by_cases h3 : 3 < p
    · exact dvd_mul_of_dvd_right (((ht p hprime h3).1 hd).1) _
    have := hprime.two_le
    have h6 : p ∣ 6 := by interval_cases p <;> decide
    exact dvd_mul_of_dvd_left h6 _
  have hh : test b k := by
    have hm := (Nat.not_prime_iff_minFac_lt (show 2 ≤ b*k+2 by omega)).mp hM
    simp only [test,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Nat.mod_eq_zero_of_dvd hp,
      List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨trivial,hm.ne⟩,?_⟩
    intro p hmem
    by_cases h3 : p ≤ 3
    · exact Or.inl (Or.inl h3)
    rcases (ht p (Nat.prime_of_mem_primeFactorsList hmem) (by omega)).2
      (Nat.dvd_of_mem_primeFactorsList hmem) with h|h
    · exact Or.inl (Or.inr (Nat.mod_eq_zero_of_dvd h))
    · exact Or.inr (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨rfl,rfl⟩ := found hb hk hn hh
  have hbad := hf 41 25 5 (by decide) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide)
  exact (by decide : ¬ 3 ∣ 41*5-2) hbad
end SunCensus
namespace SunCensus
end SunCensus
namespace SunBinary
open SunNewton
variable {p a M i k : ℕ}

set_option maxRecDepth 4000 in
lemma node_pos (hp : 2 ≤ p) (i : ℕ) : 2 ≤ node p i := by
  unfold node
  split
  · exact le_rfl
  · exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)

set_option maxRecDepth 4000 in
lemma node_eq (hp : p.Prime) (hM : 2 ≤ M) (hi0 : 0 < i)
    (hi : i ≤ (M*(M-1)).factorization p) :
    (M.choose (node p i)).factorization p + i = (M*(M-1)).factorization p := by
  rw [node,if_neg hi0.ne']
  exact choose_node hp hi0 hM (split_pow hp hM hi)
end SunBinary
namespace SunBinary
open SunNewton
variable {p a e d i j w : ℕ}

set_option maxRecDepth 4000 in
lemma node_step (hp : 2 ≤ p) (i : ℕ) : node p (i+1) = node p i + width p i := by
  simp only [node,width,Nat.succ_ne_zero,if_false,pow_succ]
  split
  · subst i
    simp only [pow_zero,one_mul]
    omega
  · rw [Nat.mul_sub,mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

set_option maxRecDepth 4000 in
lemma width_mono (hp : 2 ≤ p) (h : i ≤ j) : width p i ≤ width p j := by
  unfold width
  split
  · split
    · exact le_rfl
    · exact (show p-2 ≤ p-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · rw [if_neg (by omega : j ≠ 0)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

set_option maxRecDepth 4000 in
lemma weight_step (hp : 2 ≤ p) (hi : i < a) :
    weight p a e d (i+1) + e = weight p a e d i + width p i*d := by
  unfold weight
  rw [node_step hp,add_mul,show a-i = a-(i+1)+1 by omega, add_mul,one_mul]
  omega

set_option maxRecDepth 4000 in
lemma two_low (hp : 2 ≤ p) (hi : Low p a e d i) (hj : Low p a e d j) (hij : i < j) :
    width p i*d = e := by
  have h₁ := hi.2 (i+1) (by have := hj.1; omega)
  have h₂ := hj.2 (j-1) (by have := hj.1; omega)
  have h₃ := weight_step (e := e) (d := d) hp (show i < a by have := hj.1; omega)
  have h₄ := weight_step (e := e) (d := d) hp (show j-1 < a by have := hj.1; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₄
  have h₅ := Nat.mul_le_mul_right d (width_mono hp (by omega : i ≤ j-1))
  omega

set_option maxRecDepth 4000 in
lemma two_slopes (hp : 2 ≤ p) (hi : Low p a e d i) (hj : Low p a e d j) (h : i ≠ j) :
    ∃ t < a, width p t*d = e := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,lt_of_lt_of_le h hj.1,two_low hp hi hj h⟩
  · exact ⟨j,lt_of_lt_of_le h hi.1,two_low hp hj hi h⟩
end SunBinary
namespace SunBinary
open SunNewton
open NumberField Finset
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x t : 𝓞 L} {M a d e i k : ℕ}

set_option maxRecDepth 4000 in
lemma term_le (_hp2 : 2 ≤ p) (ha : (M*(M-1)).factorization p = a)
    (hd : 0 < d) (hi : Low p a e d i) (hk : 2 ≤ k) (hk' : k ≤ M) :
    weight p a e d i ≤ (M.choose k).factorization p * e + k*d ∧
    ((M.choose k).factorization p * e + k*d = weight p a e d i →
      ∃ j, Low p a e d j ∧ k = node p j) := by
  obtain ⟨j,hj,hjk,hv⟩ := dominates hp.out hk hk'
  rw [ha] at hj hv
  have hle := hi.2 j hj
  have hm := Nat.mul_le_mul_right e hv
  have hm' := Nat.mul_le_mul_right d hjk
  have ht : weight p a e d j ≤ (M.choose k).factorization p * e + k*d :=
    Nat.add_le_add hm hm'
  refine ⟨hle.trans ht,fun he => ⟨j,⟨hj,fun r hr => ht.trans (he.symm ▸ hi.2 r hr)⟩,?_⟩⟩
  apply le_antisymm _ hjk
  by_contra! hn
  have hlt := Nat.mul_lt_mul_of_pos_right hn hd
  unfold weight at *
  omega

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
lemma minimum_terms (hp2 : 2 ≤ p) (ha0 : 0 < a) (he0 : 0 < e) (hM : 2 ≤ M) (hx : x ∉ P)
    (ha : (M*(M-1)).factorization p = a) (he : P.ramificationIdx ℤ = e)
    (ht : Exact P t d) (hd : 0 < d) (hi : Low p a e d i) :
    let S := (x+t)^M - x^M - M*x^(M-1)*t
    S ∈ P^(weight p a e d i) ∧
      (Exact P S (weight p a e d i) ∨ ∃ r < a, width p r*d = e) := by
  intro S
  let f := fun k => t^k*x^(M-k)*(M.choose k : 𝓞 L)
  have hf (k : ℕ) (hk : k ∈ Icc 2 M) : Exact P (f k) ((M.choose k).factorization p * e + k*d) :=
    he ▸ term_exact (p := p) hx ht (mem_Icc.mp hk).2
  have hS : S = ∑ k ∈ Icc 2 M, f k := (taylor x t hM).symm
  rw [hS]
  refine ⟨Ideal.sum_mem _ fun k hk => (hf k hk).lower
    (term_le hp2 ha hd hi (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1,?_⟩
  by_cases hc : ∃ r < a, width p r*d = e
  · exact Or.inr hc
  left
  have hi' : i ≤ (M*(M-1)).factorization p := ha.symm ▸ hi.1
  have hmem := mem_Icc.mpr ⟨node_pos hp2 i,node_le hp.out hM hi'⟩
  have hi0 : 0 < i ∨ 2 < p := by
    by_contra! h
    have hi0 := Nat.eq_zero_of_le_zero h.1
    have hp' : p = 2 := by omega
    have hh := hi.2 1 ha0
    rw [hi0,hp'] at hh
    simp only [weight,node, ↓reduceIte, one_ne_zero, pow_one, Nat.sub_zero] at hh
    rw [Nat.sub_mul,one_mul] at hh
    have := Nat.le_mul_of_pos_left e ha0
    omega
  have heq := hi0.elim (fun h => node_eq hp.out hM h hi') (fun h => SunNewton.node_eq hp.out h hM hi')
  rw [ha] at heq
  have ht' : Exact P (f (node p i)) (weight p a e d i) := by
    unfold weight
    rw [show a-i = (M.choose (node p i)).factorization p by omega]
    exact hf _ hmem
  rw [← add_sum_erase _ f hmem]
  apply ht'.add_hi
  apply Ideal.sum_mem
  intro k hk
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  obtain ⟨hle,hmin⟩ := term_le hp2 ha hd hi (mem_Icc.mp hk').1 (mem_Icc.mp hk').2
  apply (hf _ hk').lower
  by_contra! h
  obtain ⟨j,hj,rfl⟩ := hmin (by omega)
  exact hc (two_slopes hp2 hi hj (by rintro rfl; contradiction))
end SunBinary
namespace SunBinary
open SunNewton
variable {p a M j i k : ℕ}

set_option maxRecDepth 4000 in
lemma width_strict (hp : 2 ≤ p) (h : i < j) : width p i < width p j := by
  rw [width,width,if_neg (show j ≠ 0 by omega)]
  split
  · exact (show p-2 < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < p) h) (by omega)

set_option maxRecDepth 4000 in
lemma node_mono (hp : 2 ≤ p) (h : i ≤ j) : node p i ≤ node p j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [node_step hp]; exact ih.trans (Nat.le_add_right _ _)

set_option maxRecDepth 4000 in
lemma last_vertex (hp : 2 ≤ p) (hj : j < a) (hi : i ≤ a) :
    weight p a (width p j) 1 (j+1) ≤ weight p a (width p j) 1 i ∧
    (j+1 < i → weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i) := by
  rcases le_or_gt i (j+1) with h|h
  · refine ⟨?_,fun ht => (not_lt_of_ge h ht).elim⟩
    suffices aux : ∀ r, i ≤ r → r ≤ j+1 →
        weight p a (width p j) 1 r ≤ weight p a (width p j) 1 i from aux _ h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hl
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_mono hp (show r ≤ j by omega)
      exact le_trans (by omega) (ih (by omega))
  · suffices aux : weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i from
      ⟨aux.le,fun _ => aux⟩
    have hl : j+1 ≤ i := h.le
    suffices aux : ∀ r, j+1 ≤ r → r ≤ a → j+1 < r →
        weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 r from aux _ hl hi (by omega)
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      intro hle _
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_strict hp (show j < r by omega)
      rcases hr.eq_or_lt with he|he
      · rw [he]
        omega
      · exact (ih (by omega) he).trans (by omega)

set_option maxRecDepth 4000 in
lemma last_coeff (hp : p.Prime) (hp2 : 2 ≤ p) (ha : (M*(M-1)).factorization p = a)
    (hj : j < a) (hk : 2 ≤ k) (hk' : k ≤ M) :
    let f := fun t => (M.choose t).factorization p * width p j + t
    f (node p (j+1)) ≤ f k ∧ (node p (j+1) < k → f (node p (j+1)) < f k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have hi : Low p a (width p j) 1 (j+1) := ⟨hj, fun i hi => (last_vertex hp2 hj hi).1⟩
  have heq := node_eq hp (by omega : 2 ≤ M) (by omega) (by rw [ha]; exact hj : j+1 ≤ (M*(M-1)).factorization p)
  rw [ha] at heq
  have h : f (node p (j+1)) = weight p a (width p j) 1 (j+1) := by
    unfold f weight
    rw [show a-(j+1) = (M.choose (node p (j+1))).factorization p by omega,mul_one]
  rw [h]
  obtain ⟨hle,hm⟩ := term_le hp2 ha (show 0 < 1 by decide) hi hk hk'
  rw [mul_one] at hle hm
  refine ⟨hle,fun ht => hle.lt_of_ne fun he => ?_⟩
  obtain ⟨i,hii,rfl⟩ := hm he.symm
  have hgt : j+1 < i := lt_of_not_ge fun h => ht.not_ge (node_mono hp2 h)
  exact ((last_vertex hp2 hj hii.1).2 hgt).not_ge (hii.2 _ hj)
end SunBinary
namespace SunBinary
open SunNewton
open NumberField Finset Polynomial
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n p j a : ℕ}
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxRecDepth 4000 in
lemma count_layers (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (s : Finset A)
    (hs : ∀ i, i ∈ s ↔ width p j * ord P (1-x i) < P.ramificationIdx ℤ) :
    n-s.card+2 = p^(j+1) := by
  classical
  let w (i : A) := ord P (1-x i)
  let f (k : ℕ) := ((n+2).choose k).factorization p
  have hw (i : A) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have h0 := over_ne p P
  have he := ((ram_exact (p := p) P).pos).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      Exact P ((∏ i, (X + C (1-x i))).coeff k) (f (k+2)*P.ramificationIdx ℤ) := by
    rw [binomial_coeff hc x hx hu hr]
    exact nat_exact P (Nat.choose_pos (by omega)).ne'
  have hsmall := card_le_univ s
  rw [hc] at hsmall
  have hsum := threshold_exact h0 _ w hw s hs
  rw [hc] at hsum
  have hval := hsum.unique (hcoeff (n-s.card) (by omega))
  let b := node p (j+1)
  have hb : 2 ≤ b := node_pos hp2 _
  have hb' : b ≤ n+2 := node_le hp.out (by omega) (by rw [ha];exact hj)
  have ht := threshold_bound h0 _ w hw s hs (by rw [hc];omega : b-2 ≤ Fintype.card A)
    (hcoeff (b-2) (by omega))
  rw [hc,hval,Nat.sub_add_cancel hb] at ht
  have hh := count_at_vertex he f hb hb' (fun _ => last_coeff hp.out hp2 ha hj)
    (Nat.sub_le _ _) ht.1 ht.2
  simpa [b,node] using hh
end SunBinary
namespace SunBinary
open SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

set_option maxRecDepth 4000 in
lemma root_order (ha0 : 0 < a) (he0 : 0 < e) (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (ht : Exact P (1-x) d) (hd : 0 < d) :
    ∃ r < a, width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  have ht' : Exact P (x-1) d := by
    constructor
    · simpa using (P^d).neg_mem ht.1
    · exact fun h => ht.2 (by simpa using (P^(d+1)).neg_mem h)
  have h₁ : (1 : 𝓞 L) ∉ P := fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h := (minimum_terms hp2 ha0 he0 (by omega : 2 ≤ n+2) h₁ ha he ht' hd hi).2
  apply h.resolve_left
  intro h
  apply h.nz
  rw [add_sub_cancel,hr,one_pow,one_pow]
  push_cast
  ring
end SunBinary
namespace SunBinary
open SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

set_option maxRecDepth 4000 in
lemma level_count (hp : 2 ≤ p) (he : 0 < e) (w : A → ℕ)
    (hv : ∀ i, 0 < w i → ∃ r < a, width p r*w i = e)
    (hc : ∀ r < a, (univ.filter fun i => e ≤ width p r*w i).card + 2 = p^(r+1))
    (hj : j < a) :
    (univ.filter fun i => width p j*w i = e).card = width p j := by
  classical
  let S (r : ℕ) := univ.filter fun i => e ≤ width p r*w i
  have hm (r t : ℕ) (i : A) (h : r < t) (hi : 0 < w i) : width p r*w i < width p t*w i :=
    Nat.mul_lt_mul_of_pos_right (width_strict hp h) hi
  have hS (r i) : i ∈ S r ↔ e ≤ width p r*w i := by simp [S]
  have hC (r : ℕ) (h : r < a) : (S r).card + 2 = p^(r+1) := hc r h
  cases j with
  | zero =>
    have h : (univ.filter fun i => width p 0*w i = e) = S 0 := by
      ext i
      rw [hS,mem_filter]
      refine ⟨fun h => h.2.ge,fun h => ⟨mem_univ _,?_⟩⟩
      have hi : 0 < w i := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at h;omega
      obtain ⟨r,_,hr⟩ := hv i hi
      have hle := Nat.mul_le_mul_right (w i) (width_mono hp (Nat.zero_le r))
      omega
    have hh := hC 0 hj
    rw [pow_one] at hh
    rw [h,show width p 0 = p-2 from rfl]
    omega
  | succ j =>
    have hs : S j ⊆ S (j+1) := fun i hi =>
      (hS _ _).mpr (((hS _ _).mp hi).trans (Nat.mul_le_mul_right _ (width_mono hp (Nat.le_succ j))))
    have h : (univ.filter fun i => width p (j+1)*w i = e) = S (j+1) \ S j := by
      ext i
      rw [mem_sdiff,hS,hS,mem_filter]
      constructor
      · rintro ⟨_,ht⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        have := hm j (j+1) i (by omega) hi
        exact ⟨ht.ge,by omega⟩
      · rintro ⟨ht,ht'⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        obtain ⟨r,_,hr⟩ := hv i hi
        refine ⟨mem_univ _,le_antisymm ?_ ht⟩
        have hjr : j < r := by
          by_contra! h
          exact ht' (hr ▸ Nat.mul_le_mul_right _ (width_mono hp h))
        exact (Nat.mul_le_mul_right _ (width_mono hp hjr)).trans hr.le
    rw [h,card_sdiff_of_subset hs,width,if_neg (by omega : j+1 ≠ 0),Nat.mul_sub,mul_one]
    have h1 := hC j (by omega)
    have h2 := hC (j+1) hj
    rw [pow_succ p (j+1)] at h2
    omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {P : Ideal (𝓞 L)} [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    [MulAction Gal(L/ℚ) A]

set_option maxRecDepth 4000 in
lemma level_orbit (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj0 : 0 < j) (hj : j < a) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = width p j ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ width p j * ord P (1-x k) = P.ramificationIdx ℤ := by
  classical
  let w (i : A) := ord P (1-x i)
  let e := P.ramificationIdx ℤ
  have hpos : 0 < e := (ram_exact (p := p) P).pos.mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hw (i : A) : Exact P (1-x i) (w i) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have hv (i : A) (h : 0 < w i) := root_order (by omega : 0 < a) hpos hp2 ha rfl (hr i) (hw i) h
  let S := univ.filter fun i => width p j*w i = e
  have hcard : S.card = width p j := by
    refine level_count hp2 hpos w hv ?_ hj
    intro r h
    let t := univ.filter fun i => e ≤ width p r*w i
    have hh := count_layers (P := P) hp2 ha hc x hx hu hr h tᶜ (by
      intro i; simp [t,w,e])
    rw [card_compl,← hc,Nat.sub_sub_self (card_le_univ t)] at hh
    exact hh
  have hw' : 0 < width p j := by
    unfold width
    split
    · omega
    · exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (hcard.symm ▸ hw' : 0 < S.card)
  have hei := (mem_filter.mp hi).2
  let I := P.inertia Gal(L/ℚ)
  let T := (orbit I i).toFinset
  have he' (σ : Gal(L/ℚ)) (k : A) : 1-x (σ • k) = σ • (1-x k) := by rw [he,smul_sub,smul_one]
  have hd : e ∣ (orbit I i).ncard * w i := orbit_order p P (fun i => 1-x i) he' i (hw i)
  have hwi : 0 < w i := Nat.pos_of_ne_zero (fun h => by simp [h] at hei;omega)
  have hs : T ⊆ S := by
    intro k hk
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
    have ht : w (σ • i) = w i := by
      apply (hw _).unique
      rw [show 1-x (σ • i) = σ.val • (1-x i) from he' _ _]
      exact exact_smul σ (hw i)
    exact mem_filter.mpr ⟨mem_univ _,by rw [ht];exact hei⟩
  have hl := Nat.le_of_dvd (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr (show
      (orbit I i).Nonempty from ⟨i,mem_orbit_self i⟩)) hwi) hd
  have hec : T.card = (orbit I i).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hle : S.card ≤ T.card := by
    rw [hec,hcard]
    exact Nat.le_of_mul_le_mul_right (hei.le.trans hl) hwi
  have ht := eq_of_subset_of_card_le hs hle
  refine ⟨i,hec.symm.trans ((congrArg Finset.card ht).trans hcard),fun k => ?_⟩
  change k ∈ orbit I i ↔ width p j*w k = e
  rw [← Set.mem_toFinset,show (orbit I i).toFinset = S from ht]
  simp [S]
end SunBinary
namespace SunIndex
open Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [ht : IsPretransitive G A]

set_option maxRecDepth 4000 in
lemma labels (I : Subgroup G) {T : Set A} (hT : IsBlock G T) {z : A} (hz : z ∈ T) :
    ∃ f : A → Set (Set A), (∀ (g : I) (i : A), f (g • i) = f i) ∧
      (∀ i ∈ T, f i = orbit I T) ∧
      (∀ i, (f i).ncard ∣ (orbit I i).ncard) ∧
      ∀ i, {j | f j = f i}.ncard = T.ncard * (f i).ncard := by
  choose g hg using fun i : A => ht.exists_smul_eq z i
  let C (i : A) := g i • T
  have hi (i : A) : i ∈ C i := ⟨z,hz,hg i⟩
  have uniq (i : A) (σ : G) (h : i ∈ σ • T) : C i = σ • T :=
    isBlock_iff_smul_eq_smul_of_nonempty.mp hT ⟨i,hi i,h⟩
  let f (i : A) := orbit I (C i)
  refine ⟨f,?_,?_,fun i => orbit_dvd (hT.translate (g i)).subgroup (hi i),?_⟩
  · intro σ i
    have he : C (σ • i) = σ • C i := by
      change _ = σ.val • g i • T
      rw [← mul_smul]
      apply uniq
      rw [mul_smul]
      exact ⟨i,hi i,rfl⟩
    unfold f
    rw [he,orbit_smul]
  · intro i h
    have he := uniq i 1 (by simpa)
    rw [one_smul] at he
    simp [f,he]
  intro i
  have hc (S : Set A) (h : S ∈ f i) : ∃ g : G, S = g • T := by
    obtain ⟨σ,rfl⟩ := h
    exact ⟨σ.val*g i,(mul_smul σ.val (g i) T).symm⟩
  have hiff (j : A) : f j = f i ↔ ∃ S ∈ f i, j ∈ S := by
    constructor
    · intro he
      exact ⟨C j,he ▸ (show C j ∈ f j from mem_orbit_self _),hi j⟩
    · rintro ⟨S,hS,hj⟩
      obtain ⟨σ,rfl⟩ := hc _ hS
      apply orbit_eq_iff.mpr
      rw [uniq j σ hj]
      exact hS
  let W (S : Set A) := S.toFinset
  have hh : {j | f j = f i}.toFinset = (f i).toFinset.biUnion W := by
    ext j
    simp [W,hiff]
  have hdis : (↑(f i).toFinset : Set (Set A)).PairwiseDisjoint W := by
    intro S hS R hR hne
    obtain ⟨σ,rfl⟩ := hc S (Set.mem_toFinset.mp hS)
    obtain ⟨τ,rfl⟩ := hc R (Set.mem_toFinset.mp hR)
    apply Finset.disjoint_left.mpr
    exact fun _ h h' => Set.disjoint_left.mp (hT hne) (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp h')
  rw [Set.ncard_eq_toFinset_card',hh,card_biUnion hdis,
    Set.ncard_eq_toFinset_card' (f i),mul_comm,← smul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro S hS
  obtain ⟨σ,rfl⟩ := hc S (Set.mem_toFinset.mp hS)
  exact (Set.ncard_eq_toFinset_card' _).symm.trans (Set.ncard_smul_set _ _)
end SunIndex
namespace SunIndex
open Finset
variable {s t : Finset ℕ} {p a b j d : ℕ}
end SunIndex
namespace SunIndex
open Finset
open scoped Classical
variable {a p b : ℕ} {ι : Type}
end SunIndex
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G ι : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}
end SunIndex
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G ι : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}
end SunIndex
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [IsPretransitive G A] {p a b : ℕ}
end SunIndex
namespace SunIndex
open SunPartitions SunNewton SunDeep Finset
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
end SunIndex
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}
end SunIndex
namespace SunIndex
open Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [IsPretransitive G A] {p a : ℕ}
end SunIndex
namespace SunIndex
open SunPartitions SunNewton SunDeep Finset
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
end SunIndex
namespace SunIndex
variable {x a c : ℕ}
end SunIndex
namespace SunPower
open SunFamilies Polynomial OeisA217785
variable {r m b k n u v t : ℕ}
end SunPower
namespace SunPower
open SunFamilies Polynomial OeisA217785
variable {r m b k n u v t : ℕ}
end SunPower
namespace SunPower
open SunFamilies OeisA217785 Polynomial
open scoped Classical
open SunEarlier

set_option maxRecDepth 4000 in
lemma power_bounded {a m r L K : ℕ} (_ha : 0 < a) (hm : 0 < m) (hr : r.Prime) (hb : m^m+1 < r)
    (hL : 3 ≤ L) (hprod : L*K = m*r^a) (hnd : ¬ r ∣ L)
    (hs : (L : ZMod r)^(m*r^a) = 1 ∨ (L : ZMod r)^(m*r^a) = (-1)^(m*r^a)) : False := by
  let : Fact r.Prime := ⟨hr⟩
  have hc := (hr.coprime_iff_not_dvd.mpr hnd).symm
  have hd : L ∣ m := (hc.pow_right a).dvd_of_dvd_mul_right (hprod ▸ dvd_mul_right L K)
  have hu : L^m ≤ m^m := Nat.pow_le_pow_left (Nat.le_of_dvd hm hd) _
  have hv : 1 < L^m := Nat.one_lt_pow hm.ne' (by omega)
  have hF (x : ZMod r) (d : ℕ) : x^(r^d) = x := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  rw [mul_comm m,pow_mul,hF,pow_mul,hF] at hs
  have h : (L : ZMod r)^m = 1 ∨ (L : ZMod r)^m = -1 := by
    rcases m.even_or_odd with he|ho
    · rw [he.neg_one_pow,or_self] at hs
      exact Or.inl hs
    · rwa [ho.neg_one_pow] at hs
  rcases h with h|h
  · apply Nat.not_dvd_of_pos_of_lt (by omega : 0 < L^m-1) (by omega : L^m-1 < r)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hv.le,Nat.cast_pow,Nat.cast_one,h,sub_self]
  · apply Nat.not_dvd_of_pos_of_lt (by omega : 0 < L^m+1) (by omega : L^m+1 < r)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,h,neg_add_cancel]

set_option maxRecDepth 4000 in
lemma power_irreducible {a m r n : ℕ} (ha : 0 < a) (hm : 0 < m) (hr : r.Prime) (hb : m^m+1 < r)
    (he : n+1 = m*r^a) : Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  have hd : r ∣ m*r^a := dvd_mul_of_dvd_right (dvd_pow_self r ha.ne') _
  have hn : 1 ≤ n := by
    have := Nat.le_of_dvd (by omega : 0 < n+1) (he.symm ▸ hd : r ∣ n+1)
    have := hr.two_le
    omega
  by_contra h
  obtain ⟨A,B,hA,hB,hp,hc,hw⟩ := SunResultantProof.leading_obstruction hn h
  rw [he] at hp hw
  by_cases h' : r ∣ A
  · have hB' : ¬r ∣ B := fun hh => hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h' hh)
    exact power_bounded ha hm hr hb hB ((mul_comm B A).trans hp) hB'
      (hw B _ r (Or.inr rfl) (Or.inl rfl) hd
        (hr.coprime_iff_not_dvd.mpr hB').symm)
  · exact power_bounded ha hm hr hb hA hp h'
      (hw A _ r (Or.inl rfl) (Or.inl rfl) hd
        (hr.coprime_iff_not_dvd.mpr h').symm)
end SunPower
namespace SunPower
open SunFamilies OeisA217785 Polynomial
open scoped Classical
open SunEarlier
variable {n m r a : ℕ}

set_option maxRecDepth 4000 in
lemma classify (hn : 1 ≤ n) (h : Nonexceptional n → {p | Witness n p}.Infinite) :
    (∀ p : ℕ, p.Prime → ¬ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))) ↔
      ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
  refine ⟨fun hh => ?_,exceptional n hn⟩
  by_contra hx
  obtain ⟨p,hp,hv⟩ := (h hx).nonempty
  exact hh p hp hv
end SunPower
namespace SunPower
variable {r m b k n u v t l : ℕ}
end SunPower
namespace SunPower
open SunFamilies OeisA217785 Polynomial
variable {r m b k n u v : ℕ}
end SunPower
namespace SunPower
open SunFamilies OeisA217785 Polynomial
variable {r m b k n u v : ℕ}
end SunPower
namespace SunIndex
open SunFamilies OeisA217785 Polynomial SunPower
variable {p a n b k : ℕ}
end SunIndex
namespace SunIndex
variable {p a n : ℕ}

set_option maxRecDepth 4000 in
lemma three_neighbor (ha : 1 < a) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 3^a+1 := by
  have h8 : ¬ 8 ∣ 3^a+1 := by
    have h : 3^a % 8 = 1 ∨ 3^a % 8 = 3 := by
      clear ha
      induction a with
      | zero => decide
      | succ a ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with h|h <;> rw [h] <;> decide
    omega
  have h3 : ¬ 3 ∣ 3^a+1 := by
    intro h
    exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 3 (by omega : a ≠ 0))).mp h)
  by_contra! hn
  have he : 3^a+1 = 2^(3^a+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by positivity)
    intro q hp hd
    have := hp.two_le
    have hh : q ≠ 3 := by rintro rfl; contradiction
    by_contra hh'
    exact hn q hp (by omega) hd
  have hl := Nat.pow_le_pow_right (by decide : 0 < 3) ha
  have hlt : 3 ≤ (3^a+1).primeFactorsList.length := by
    by_contra! hh
    interval_cases h : (3^a+1).primeFactorsList.length <;> norm_num at he <;> omega
  apply h8
  conv_rhs => rw [he]
  exact pow_dvd_pow 2 hlt

set_option maxRecDepth 4000 in
lemma two_neighbor (ha : 1 < a) (hne : a ≠ 3) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 2^a+1 := by
  have h2 : ¬ 2 ∣ 2^a+1 := by
    intro h
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp h)
  by_contra! hn
  let m := (2^a+1).primeFactorsList.length
  have he : 2^a+1 = 3^m := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by positivity)
    intro q hp hd
    have := hp.two_le
    have hh : q ≠ 2 := by rintro rfl; contradiction
    by_contra hh'
    exact hn q hp (by omega) hd
  have hm : 0 < m := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,pow_zero] at he;have := Nat.two_pow_pos a;omega
  have hd : 3 ∣ 2^a+1 := by rw [he];exact dvd_pow_self _ hm.ne'
  have ho : Odd a := by
    rcases a.even_or_odd with h|h
    · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
        show (2:ZMod 3) = -1 by decide,h.neg_one_pow] at hd
      exact ((by decide : (1:ZMod 3)+1 ≠ 0) hd).elim
    exact h
  have h5 : 5 ≤ a := by obtain ⟨l,hl⟩ := ho;omega
  have hbig : 3*a < 2^a+1 := by
    clear he hd ho hm hn h2 ha hne m
    induction a,h5 using Nat.le_induction with
    | base => decide
    | succ a h ih => rw [pow_succ];omega
  have hv := padicValNat.pow_add_pow (by decide : Odd 3) (by decide : 3 ∣ 2+1)
    (by decide : ¬3 ∣ 2) ho
  rw [one_pow,he,← Nat.factorization_def _ Nat.prime_three,Nat.prime_three.factorization_pow,
    Finsupp.single_eq_same,show 2+1 = 3 from rfl,padicValNat.self (by decide : 1 < 3)] at hv
  have hle : 3^multiplicity 3 a ≤ a :=
    Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 3 a)
  rw [he,hv,pow_add,pow_one] at hbig
  omega
end SunIndex
namespace SunIndex
open SunFamilies Polynomial OeisA217785 SunPower
open SunEarlier
open scoped Classical
variable {p a n : ℕ}
end SunIndex
namespace SunIndex
open Finset
open scoped Classical
variable {p a b k : ℕ} {T U : Finset ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d r s m n : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {n k b q p a u g : ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies Polynomial OeisA217785 SunPower
variable {p n b k a r s : ℕ} {T U : Finset ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a : ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies Polynomial OeisA217785 SunPower
variable {p n b k a d m e l q : ℕ} {T U V W R S : Finset ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies Polynomial OeisA217785 SunPower
variable {p n b k a r : ℕ} {T U : Finset ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {p q b k n : ℕ}
end SunIndex
namespace SunIndex
open SunFamilies
variable {p n : ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies SunPower Polynomial OeisA217785
variable {n p : ℕ}
end SunIndex
namespace SunIndex
open Finset
end SunIndex
namespace SunTwelve
variable {R : Type} [CommRing R]
end SunTwelve
namespace SunIndex
open Finset SunTwelve
end SunIndex
namespace SunIndex
open Finset
end SunIndex
namespace SunIndex
open Finset SunFamilies SunPower Polynomial OeisA217785
variable {n p : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d m s t l : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {p a d s k : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {p q l d s : ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies SunPower Polynomial OeisA217785
variable {p n l : ℕ}
end SunIndex
namespace SunIndex
open Finset
end SunIndex
namespace SunIndex
variable {p x y : ℕ}
end SunIndex
namespace SunIndex
variable {q p d e : ℕ} {a b : ℤ}
end SunIndex
namespace SunIndex
variable {q p d e : ℕ} {a b : ℤ}
end SunIndex
namespace SunIndex
open Finset
variable {p d e f m l : ℕ} {R S : Finset ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies Polynomial OeisA217785 SunPower
variable {p n b k a : ℕ} {T U : Finset ℕ}
end SunIndex
namespace SunPowers
open SunIndex SunFamilies SunPower Polynomial OeisA217785
end SunPowers
namespace SunShift
open SunFamilies OeisA217785 Polynomial
variable {p n : ℕ}
end SunShift
namespace SunShift
open SunFamilies OeisA217785 Polynomial
open SunEarlier
variable {p n : ℕ}
end SunShift
namespace SunShift
open Polynomial OeisA217785 SunResultantProof
end SunShift
namespace SunShift
open Polynomial OeisA217785 SunResultantProof MulAction NumberField
open scoped Classical
open SunBasic
end SunShift
namespace SunShift
open Polynomial OeisA217785 SunResultantProof

set_option maxRecDepth 4000 in
lemma factor_pair {n : ℕ} (hn : 1 ≤ n)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ a b : ℤ[X], polyS n = a*b ∧ 0 < a.natDegree ∧ a.natDegree ≤ b.natDegree := by
  by_contra hex
  apply hi
  let f := polyS n
  have hd : f.natDegree = n := sunDegree n
  have hc : f.coeff 0 = 1 := by simp [f,polyS,finsetSum_coeff,coeff_X_pow]
  have hunit (a : ℤ[X]) (ha : a ∣ f) (h : a.natDegree = 0) : IsUnit a := by
    obtain ⟨b,hb⟩ := ha
    rw [eq_C_of_natDegree_eq_zero h]
    apply isUnit_C.mpr
    exact isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb,coeff_mul] using hc.symm⟩
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    exact isUnit_C.mp (hunit _ hr (natDegree_C _))
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨fun hu => (show 0 < n from hn).ne' (hd ▸ natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b hab
  by_contra! hu
  have ha := Nat.pos_of_ne_zero (fun h => hu.1 (hunit a ⟨b,hab⟩ h))
  have hb := Nat.pos_of_ne_zero (fun h => hu.2 (hunit b ⟨a,hab.trans (mul_comm ..)⟩ h))
  rcases le_total a.natDegree b.natDegree with he|he
  · exact hex ⟨a,b,hab,ha,he⟩
  · exact hex ⟨b,a,hab.trans (mul_comm ..),hb,he⟩
end SunShift
namespace SunShift
open Polynomial OeisA217785
variable {n p a : ℕ}

set_option maxRecDepth 4000 in
lemma final_level (hp : p.Prime) (ha : 0 < a) (he : n+2 = p^a) :
    ((n+2)*(n+2-1)).factorization p = a := by
  have hd : p ∣ n+2 := by rw [he];exact dvd_pow_self _ ha.ne'
  have hn : ¬ p ∣ n+1 := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    show n+2-1 = n+1 by omega,Nat.factorization_eq_zero_of_not_dvd hn,add_zero,
    he,hp.factorization_pow,Finsupp.single_eq_same]
end SunShift
namespace SunShift
open Finset
variable {p b a j : ℕ} {s : Finset ℕ}

set_option maxRecDepth 4000 in
lemma upper_digits (hp : 2 < p) (hs : s.Nonempty)
    (_hj : j ∈ s) (hle : ∀ i ∈ s, j ≤ i)
    (he : b*p^j = ∑ i ∈ s, p^i) :
    ∃ r : ℕ, p^r ≤ b ∧ b*(p-1) < p^(r+1) := by
  let m := s.max' hs
  have hm : m ∈ s := max'_mem _ _
  have hsub : s ⊆ range (m+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' s i hi))
  have ht : (∑ i ∈ s, p^i)*(p-1) < p^(m+1) := by
    have hu := Nat.mul_le_mul_right (p-1)
      (sum_le_sum_of_subset_of_nonneg (f := fun i => p^i) hsub (fun _ _ _ => by omega))
    rw [geom_sum_mul_of_one_le (by omega : 1 ≤ p)] at hu
    have : 0 < p^(m+1) := by positivity
    omega
  have hpos : 0 < p^j := by positivity
  refine ⟨m-j,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hpos
    rw [he,← pow_add,Nat.sub_add_cancel (hle m hm)]
    exact single_le_sum (f := fun i => p^i) (fun _ _ => by omega) hm
  · apply lt_of_mul_lt_mul_right _ hpos.le
    rw [mul_right_comm,he,← pow_add,show m-j+1+j = m+1 by have := hle m hm;omega]
    exact ht

set_option maxRecDepth 4000 in
lemma low_width {i : ℕ} (hp : 2 < p) :
    SunNewton.width p i + (if i = 0 then 1 else 0) = p^i*(p-1) := by
  by_cases hi : i = 0
  · subst i;simp [SunNewton.width];omega
  · simp [SunNewton.width,hi]

set_option maxRecDepth 4000 in
lemma low_count (hp : 2 < p) (hs : 0 ∈ s) :
    (∑ i ∈ s, SunNewton.width p i) + 1 = (∑ i ∈ s, p^i)*(p-1) := by
  rw [sum_mul]
  simp_rw [← low_width hp]
  simp [sum_add_distrib,hs]

set_option maxRecDepth 4000 in
lemma low_digits (hp : 2 < p) (hs : 0 ∈ s)
    (he : b = ∑ i ∈ s, SunNewton.width p i) (h : ∃ j ∈ s, 0 < j) :
    ∃ m : ℕ, p^m*(p-1) ≤ b ∧ b < p^(m+1) := by
  let m := s.max' ⟨0,hs⟩
  have hm : m ∈ s := max'_mem _ _
  obtain ⟨j,hj,hj'⟩ := h
  have hm0 : m ≠ 0 := (hj'.trans_le (le_max' s j hj)).ne'
  have hsub : s ⊆ range (m+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' s i hi))
  refine ⟨m,?_,?_⟩
  · rw [he,← show SunNewton.width p m = p^m*(p-1) by simp [SunNewton.width,hm0]]
    exact single_le_sum (f := SunNewton.width p) (fun _ _ => by omega) hm
  · have hu := Nat.mul_le_mul_right (p-1)
      (sum_le_sum_of_subset_of_nonneg (f := fun i => p^i) hsub (fun _ _ _ => by omega))
    rw [geom_sum_mul_of_one_le (by omega : 1 ≤ p),← low_count hp hs,← he] at hu
    omega

set_option maxRecDepth 4000 in
lemma digit_conflict (hp : 2 < p) (hlo : ∃ m : ℕ, p^m*(p-1) ≤ b ∧ b < p^(m+1))
    (hup : ∃ r : ℕ, p^r ≤ b ∧ b*(p-1) < p^(r+1)) : False := by
  obtain ⟨m,hm,hm'⟩ := hlo
  obtain ⟨r,hr,hr'⟩ := hup
  have hle : r ≤ m := by
    by_contra! h
    exact (Nat.pow_le_pow_right (by omega : 0 < p) (show m+1 ≤ r by omega)).not_gt (hr.trans_lt hm')
  have hx : p ≤ (p-1)*(p-1) := by nlinarith [show p-1+1=p by omega]
  have ht := Nat.mul_le_mul_right (p-1) hm
  rw [mul_assoc] at ht
  have hu := (Nat.mul_le_mul_left (p^m) hx).trans ht
  rw [← pow_succ] at hu
  exact (Nat.pow_le_pow_right (by omega : 0 < p) (Nat.succ_le_succ hle)).not_gt (hu.trans_lt hr')
end SunShift
namespace SunShift
open Finset SunNewton
variable {p b a c k : ℕ} {s : Finset ℕ}

set_option maxRecDepth 4000 in
lemma coprime_width (hp : p.Prime) (h2 : 2 < p) (ha : 0 < a)
    (hbk : b*k+2 = p^a) (j : ℕ) : b.Coprime (p^j*(p-1)) := by
  have hbp : p.Coprime b := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have ht := dvd_pow_self p ha.ne'
    rw [← hbk] at ht
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) h2
      ((Nat.dvd_add_right (dvd_mul_of_dvd_left hd k)).mp ht))
  refine (hbp.symm.pow_right j).mul_right ?_
  apply Nat.coprime_of_dvd'
  intro q _ hq hq'
  have hd : q ∣ p^a-1 := hq'.trans ⟨_, (geom_sum_mul_of_one_le (by omega : 1 ≤ p) a).symm.trans (mul_comm ..)⟩
  rw [← hbk,show b*k+2-1 = b*k+1 by omega] at hd
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hq k)).mp hd

set_option maxRecDepth 4000 in
lemma other_fiber (hp : p.Prime) (h2 : 2 < p) (ha : 0 < a)
    (hbk : b*k+2 = p^a) (hs : s.Nonempty) (hs0 : 0 ∉ s)
    (hd : ∀ i ∈ s, c ∣ width p i)
    (he : b*c = ∑ i ∈ s, width p i) :
    ∃ r : ℕ, p^r ≤ b ∧ b*(p-1) < p^(r+1) := by
  let j := s.min' hs
  have hj : j ∈ s := min'_mem _ _
  have hl : ∀ i ∈ s, j ≤ i := fun i hi => min'_le _ i hi
  have hw (i : ℕ) (hi : i ∈ s) : width p i = p^i*(p-1) := by
    exact if_neg (by rintro rfl;contradiction)
  have hc : c = p^j*(p-1) := by
    apply Nat.dvd_antisymm ((hw _ hj) ▸ hd j hj)
    apply (coprime_width hp h2 ha hbk j).symm.dvd_of_dvd_mul_left
    rw [he]
    apply dvd_sum
    intro i hi
    rw [hw i hi]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow p (hl i hi)) _
  apply upper_digits h2 hs hj hl
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < p-1)
  rw [mul_assoc,← hc,he,sum_mul]
  exact sum_congr rfl hw

set_option maxRecDepth 4000 in
lemma central_fiber (hp : p.Prime) (h2 : 2 < p) (hs : 0 ∈ s)
    (hd : ∀ i ∈ s, c ∣ width p i)
    (he : b*c = ∑ i ∈ s, width p i) :
    b ≤ p-2 ∨ (c = 1 ∧ ∃ m : ℕ, p^m*(p-1) ≤ b ∧ b < p^(m+1)) := by
  by_cases h : ∃ j ∈ s, 0 < j
  · right
    obtain ⟨j,hj,hj'⟩ := h
    have hc0 : c ∣ p-2 := hd 0 hs
    have hcj := hd j hj
    rw [width,if_neg hj'.ne'] at hcj
    have hcp : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hcp' : (p-2).Coprime (p-1) := by
      rw [show p-1=p-2+1 by omega,Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    have hc := Nat.eq_one_of_dvd_coprimes ((hcp.symm.pow_right j).mul_right hcp') hc0 hcj
    rw [hc,mul_one] at he
    exact ⟨hc,low_digits h2 hs he ⟨j,hj,hj'⟩⟩
  · left
    have h0 : s = {0} := by
      ext i
      simp only [mem_singleton]
      exact ⟨fun hi => by by_contra hn;exact h ⟨i,hi,by omega⟩,by rintro rfl;exact hs⟩
    rw [h0,sum_singleton] at he
    exact Nat.le_of_dvd (by omega : 0 < p-2) ⟨c,he.symm⟩
end SunShift
namespace SunShift
open Finset MulAction SunPartitions SunNewton SunIndex
open scoped Classical Pointwise
variable {A G ι : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}

set_option maxRecDepth 4000 in
lemma width_sum (hp : 2 < p) (ha : 0 < a) :
    (∑ i ∈ range a, width p i) + 2 = p^a := by
  have h := low_count hp (mem_range.mpr ha)
  rw [geom_sum_mul_of_one_le (by omega : 1 ≤ p)] at h
  omega

set_option maxRecDepth 4000 in
lemma fiber_count (hp : 2 < p) (ha : 0 < a) (hc : Fintype.card A + 2 = p^a)
    (x : ℕ → A) (hx : ∀ i < a, (orbit G (x i)).ncard = width p i)
    (f : A → ι) (hf : ∀ (g : G) (i : A), f (g • i) = f i) (y : ι) :
    {i | f i = y}.ncard = ∑ j ∈ (range a).filter (fun j => f (x j) = y), width p j := by
  let L (i : ℕ) := (orbit G (x i)).toFinset
  have hL (i : ℕ) (hi : i < a) : (L i).card = width p i := by
    unfold L
    rw [← Set.ncard_eq_toFinset_card',hx i hi]
  have hdis (s : Finset ℕ) (hs : s ⊆ range a) : (↑s : Set ℕ).PairwiseDisjoint L := by
    intro i hi j hj hij
    have hi' := mem_range.mp (hs hi)
    have hj' := mem_range.mp (hs hj)
    have hne : Disjoint (orbit G (x i)) (orbit G (x j)) := by
      apply (orbit.eq_or_disjoint _ _).resolve_left
      intro he
      have hw := hx i hi'
      rw [he,hx _ hj'] at hw
      rcases lt_or_gt_of_ne hij with hl|hl
      · exact (width_strict (by omega : 2 < p) hl).ne hw.symm
      · exact (width_strict (by omega : 2 < p) hl).ne hw
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    exact Set.disjoint_left.mp hne (Set.mem_toFinset.mp hk) (Set.mem_toFinset.mp hk')
  have hcnt (s : Finset ℕ) (hs : s ⊆ range a) :
      (s.biUnion L).card = ∑ i ∈ s, width p i := by
    rw [card_biUnion (hdis _ hs)]
    exact sum_congr rfl fun i hi => hL i (mem_range.mp (hs hi))
  have hall : (range a).biUnion L = univ := by
    rw [← card_eq_iff_eq_univ,hcnt _ (Subset.refl _)]
    exact Nat.add_right_cancel ((width_sum hp ha).trans hc.symm)
  have hf' (j : ℕ) (i : A) (hi : i ∈ L j) : f i = f (x j) := by
    obtain ⟨g,rfl⟩ := Set.mem_toFinset.mp hi
    exact hf _ _
  let s := (range a).filter (fun j => f (x j) = y)
  rw [Set.ncard_eq_toFinset_card',← hcnt s (filter_subset _ _)]
  congr 1
  ext i
  rw [Set.mem_toFinset,Set.mem_ofPred,mem_biUnion]
  constructor
  · intro he
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp (show i ∈ (range a).biUnion L by rw [hall]; simp)
    exact ⟨j,mem_filter.mpr ⟨hj,(hf' j i hij).symm.trans he⟩,hij⟩
  · rintro ⟨j,hj,hi⟩
    exact (hf' j i hi).trans (mem_filter.mp hj).2
end SunShift
namespace SunShift
open Finset MulAction SunPartitions SunNewton SunIndex
open scoped Classical Pointwise
variable {A G ι : Type} [Group G] [MulAction G A] [Fintype A] {p a b k : ℕ}

set_option maxRecDepth 4000 in
lemma impossible_fibers (hp : p.Prime) (h2 : 2 < p) (ha : 1 < a)
    (hb : 1 < b) (hk : 1 < k) (hbk : b*k+2 = p^a) (F : ℕ → ι) (D : ι → ℕ)
    (hd : ∀ i < a, D (F i) ∣ width p i)
    (he : ∀ i, b*D (F i) = ∑ j ∈ (range a).filter (fun j => F j = F i), width p j) :
    False := by
  let S (i : ℕ) := (range a).filter (fun j => F j = F i)
  have h0 : 0 ∈ S 0 := mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩
  have hd' (i : ℕ) : ∀ j ∈ S i, D (F i) ∣ width p j := by
    intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    rw [← hji]
    exact hd j (mem_range.mp hj)
  have hc := central_fiber hp h2 h0 (hd' 0) (he 0)
  by_cases h : ∀ j < a, F j = F 0
  · have hs : S 0 = range a := filter_true_of_mem (fun j hj => h _ (mem_range.mp hj))
    have hl : b*D (F 0) = ∑ j ∈ S 0, width p j := he 0
    rw [hs] at hl
    have hh := width_sum h2 (by omega : 0 < a)
    rw [← hl] at hh
    have hk' : D (F 0) = k := Nat.eq_of_mul_eq_mul_left (by omega) (by omega : b*D (F 0) = b*k)
    have h1 := hd 1 ha
    rw [h 1 ha,hk',width,if_neg (by decide : 1 ≠ 0)] at h1
    have hcp := coprime_width hp h2 (by omega : 0 < a)
      (show k*b+2 = p^a by rw [mul_comm,hbk]) 1
    have hk1 := Nat.eq_one_of_dvd_coprimes hcp (dvd_refl k) h1
    omega
  · push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    have hsj : (S j).Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,rfl⟩⟩
    have hs0 : 0 ∉ S j := fun hs => hj' (mem_filter.mp hs).2.symm
    have hu := other_fiber hp h2 (by omega : 0 < a) hbk hsj hs0 (hd' j) (he j)
    rcases hc with hc|⟨_,hc⟩
    · obtain ⟨r,hr,hr'⟩ := hu
      by_cases hz : r = 0
      · subst r
        rw [zero_add,pow_one] at hr'
        have := Nat.mul_le_mul_right (p-1) (show 2 ≤ b by omega)
        omega
      · have := Nat.le_self_pow hz p
        omega
    · exact digit_conflict h2 hc hu

set_option maxRecDepth 4000 in
lemma no_blocks [IsPretransitive G A] (I : Subgroup G)
    (hp : p.Prime) (h2 : 2 < p) (ha : 1 < a) (hc : Fintype.card A + 2 = p^a)
    (hl : ∀ j < a, ∃ i : A, (orbit I i).ncard = width p j)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) (hk : 1 < k)
    (hbk : B.ncard*k = Fintype.card A) : False := by
  obtain ⟨z,hz⟩ := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
  obtain ⟨f,hf,_,hfD,hfC⟩ := labels I hB hz
  let x (i : ℕ) := if h : i < a then (hl i h).choose else z
  have hx (i : ℕ) (hi : i < a) : (orbit I (x i)).ncard = width p i := by
    rw [show x i = _ from dif_pos hi]
    exact (hl i hi).choose_spec
  apply impossible_fibers hp h2 ha hb hk (hbk ▸ hc : B.ncard*k + 2 = p^a) (fun i => f (x i)) Set.ncard
  · intro i hi
    rw [← hx i hi]
    exact hfD _
  · intro i
    exact (hfC _).symm.trans (fiber_count h2 (by omega : 0 < a) hc x hx f hf _)
end SunShift
namespace SunShift
open SunNewton NumberField Polynomial MulAction OeisA217785 SunFamilies
open scoped Classical Pointwise

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem shift_primitive {p n a : ℕ} (hp : p.Prime) (h2 : 2 < p) (ha : 1 < a)
    (he : n+2 = p^a) (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    Primitive n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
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
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hc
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
  obtain ⟨k,hk⟩ := hB.ncard_dvd_card ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have hk' : 1 < k := by
    by_contra! he
    exact hnt (Or.inr (hB.eq_univ_of_card_lt (by
      rw [hk]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))))
  have hbk := hk.symm.trans hnat
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he',hr,_,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have hl (j : ℕ) (hj : j < a) : ∃ i : A, (orbit I i).ncard = width p j := by
    obtain ⟨i,hi,_⟩ := level_orbit h2 (final_level hp (by omega) he) hc x hx hne he' hr hj Q
    exact ⟨i,hi⟩
  exact no_blocks I hp h2 ha (by rw [hc,he]) hl hblock hb hk' (hbk.trans hc.symm)
end SunShift
namespace SunShift
variable {p a : ℕ}
end SunShift
namespace SunFrob
open NumberField MulAction Polynomial OeisA217785 SunNewton Finset Equiv
open SunBasic
open scoped Classical
variable {n p : ℕ} {A R K : Type} [CommRing R] [IsDomain R] [Field K]

set_option maxRecDepth 4000 in
lemma different (f : R →+* K) (x : A → R) (hx : Function.Injective x)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R))
    (hN : ((n+1 : ℕ) : K) ≠ 0) (hM : ((n+2 : ℕ) : K) ≠ 0)
    (hu : ∀ i, f (x i) ≠ 1) : Function.Injective (fun i => f (x i)) := by
  intro i j hij
  change f (x i) = f (x j) at hij
  by_contra h
  have hs : (∑ k ∈ range (n+2), x i^k * x j^(n+2-1-k)) = ((n+2 : ℕ) : R) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hx.ne h))
    rw [geom_sum₂_mul,hr,hr]
    push_cast;ring
  have ht := congrArg f hs
  simp only [map_sum,map_mul,map_pow,← hij,map_natCast,geom_sum₂_self] at ht
  have ht' : f (x i)^(n+1) = 1 := by
    apply mul_left_cancel₀ hM
    rwa [mul_one]
  have hv := congrArg f (hr i)
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,pow_succ,ht'] at hv
  apply hu i
  apply mul_left_cancel₀ hN
  linear_combination -hv

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
theorem lift (hp : p.Prime) (hpN : ¬p ∣ n+1) (hpM : ¬p ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Fintype.card A = n ∧
    ∃ (σ : Perm A), σ ∈ (toPermHom f.Gal A).range ∧
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (r : A → K),
      Function.Injective r ∧ (∀ i, r i ≠ 1) ∧
      (∀ i, r i ^ (n+2) = ((n+2 : ℕ) : K)*r i - ((n+1 : ℕ) : K)) ∧
      ∀ d i, r ((σ^d) i) = r i ^ (p^d) := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  have hN : ((n+1 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hpN
  have hM : ((n+2 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hpM
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  let r (i : A) := q (x i)
  have hu (i : A) : r i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-r i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    have h := congrArg q ho
    simp only [map_mul,map_prod,map_sub,map_one,map_natCast] at h
    rw [ht,mul_zero] at h
    exact mul_ne_zero hN hM h.symm
  obtain ⟨τ,hτ⟩ := SunFrobBlocks.lift_frob (p := p) Q
  let σ : Perm A := toPermHom f.Gal A τ
  refine ⟨hc,σ,⟨τ,rfl⟩,K,inferInstance,inferInstance,r,different q x hx hr hN hM hu,hu,?_,?_⟩
  · intro i
    have h := congrArg q (hr i)
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,← Nat.cast_succ] at h
    exact h
  · intro d i
    induction d with
    | zero => simp
    | succ d ih =>
      have h (j : A) : r (σ j) = r j ^ p := by
        change q (x (τ • j)) = _
        rw [he]; exact hτ _
      rw [pow_succ',Perm.mul_apply,h,ih,← pow_mul,pow_succ]
end SunFrob
namespace SunFrob
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction SunFamilies
open scoped Classical

set_option maxRecDepth 4000 in
lemma six_root {K : Type} [Field K] [CharP K 3] (x : K)
    (hx : x ≠ 1) (he : x^8 = ((8 : ℕ) : K)*x - ((7 : ℕ) : K)) :
    x^9 ≠ x ∧ x^27 ≠ x := by
  have h3 : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hf : x^8 + x + 1 = 0 := by
    norm_num at he
    linear_combination he + (3*x-2)*h3
  have hn : x ≠ 0 := by rintro rfl;simp at hf
  constructor
  · intro h
    have h₁ : x^8 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ,one_mul,h])
    apply hx
    linear_combination hf - h₁ - h3
  · intro h
    have h₁ : x^26 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ,one_mul,h])
    have ht : x^5+x^2+1 = 0 := by
      have h₂ : x^8 = -(x+1) := by linear_combination hf
      rw [show 26 = 8*3+2 by decide,pow_add,pow_mul,h₂,neg_pow,add_pow_char,one_pow] at h₁
      linear_combination -h₁
    apply hx
    linear_combination (x^2+x-1)*hf + (-x^5-x^4+x^3+x^2+x)*ht - (x^3+x^2)*h3

set_option maxRecDepth 4000 in
lemma six_perm {A : Type} [Fintype A] (hc : Fintype.card A = 6) (σ : Perm A)
    (h : ∀ i, (σ^2) i ≠ i ∧ (σ^3) i ≠ i) :
    σ.IsCycleOn (univ : Finset A) := by
  have hf (i : A) : σ i ≠ i := fun e => (h i).1 (pow_apply_eq_self_of_apply_eq_self e 2)
  have hmem (i : A) : i ∈ (σ.cycleOf i).support :=
    (mem_support_cycleOf_iff' (hf i)).mpr (SameCycle.refl _ _)
  have hl (i : A) : 4 ≤ (σ.cycleOf i).support.card := by
    have hv := (σ.isCycleOn_support_cycleOf i).pow_card_apply (hmem i)
    have hh := card_pos.mpr (show (σ.cycleOf i).support.Nonempty from ⟨_,hmem i⟩)
    by_contra! ht
    interval_cases hn : (σ.cycleOf i).support.card
    · exact hf i (by simpa [hn] using hv)
    · exact (h i).1 (by simpa [hn] using hv)
    · exact (h i).2 (by simpa [hn] using hv)
  refine ⟨by simp,fun i _ j _ => ?_⟩
  have ha := card_union_add_card_inter (σ.cycleOf i).support (σ.cycleOf j).support
  have hb := card_le_univ ((σ.cycleOf i).support ∪ (σ.cycleOf j).support)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((σ.cycleOf i).support ∩ (σ.cycleOf j).support).card
    by have := hl i;have := hl j;omega)
  exact ((mem_support_cycleOf_iff' (hf i)).mp (mem_inter.mp hk).1).trans
    ((mem_support_cycleOf_iff' (hf j)).mp (mem_inter.mp hk).2).symm

set_option maxRecDepth 4000 in
theorem six : Cycle 6 := by
  obtain ⟨hc,σ,hσ,K,hK,hpK,x,_,hu,hx,hf⟩ := lift (n := 6) (p := 3) (by decide) (by decide) (by decide)
  apply SunCycles.lift_cycle hσ
  apply six_perm hc
  intro i
  obtain ⟨h2,h3⟩ := six_root (x i) (hu i) (hx i)
  constructor
  · intro h;exact h2 ((hf 2 i).symm.trans (congrArg x h))
  · intro h;exact h3 ((hf 3 i).symm.trans (congrArg x h))
end SunFrob
namespace SunShift
open Polynomial OeisA217785 SunFamilies
open SunEarlier
variable {p n a : ℕ}
end SunShift
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof

set_option maxRecDepth 4000 in
lemma radial (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ < 1) :
    t * ‖1-z‖ < ‖(t:ℂ)+1 - (t:ℂ)*z‖ := by
  have h : z.re < 1 := (Complex.re_le_norm z).trans_lt hz
  suffices (t * ‖1-z‖)^2 < ‖(t:ℂ)+1 - (t:ℂ)*z‖^2 by
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  rw [mul_pow,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr h.le)]

set_option maxRecDepth 4000 in
lemma root {n : ℕ} (z : ℂ) (hz : aeval z (polyS n) = 0) :
    ((n:ℝ)+1) * ‖1-z‖ * ‖z‖^(n+1) < 1 := by
  have hz' : aeval z ((polyS n).map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_def,eval₂_map,show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by ext;simp]
    exact hz
  have he := SunBlocks.reciprocal_eq z hz'
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,inv_zero,zero_pow (by omega : n+2 ≠ 0),mul_zero,zero_sub] at he
    exact (Nat.cast_ne_zero.mpr (by omega : n+1 ≠ 0)) (neg_eq_zero.mp he.symm)
  have h1 : (1 : ℂ) = ((n:ℂ)+1+1 - ((n:ℂ)+1)*z)*z^(n+1) := by
    push_cast at he
    rw [inv_pow] at he
    field_simp at he
    apply mul_left_cancel₀ hz0
    linear_combination he
  have h := congrArg norm h1
  rw [norm_one,norm_mul,norm_pow] at h
  apply lt_of_lt_of_eq _ h.symm
  apply mul_lt_mul_of_pos_right _ (pow_pos (norm_pos_iff.mpr hz0) _)
  simpa using radial ((n:ℝ)+1) (by positivity) z (root_norm_lt_one n z hz)

set_option maxRecDepth 4000 in
lemma product {n : ℕ} (s : Multiset ℂ) (hs : s ≠ 0)
    (h : ∀ z ∈ s, aeval z (polyS n) = 0) :
    ((n:ℝ)+1)^s.card * ‖(s.map (1 - ·)).prod‖ * ‖s.prod‖^(n+1) < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z t ih =>
    have hz := root z (h z (Multiset.mem_cons_self _ _))
    have ht : ((n:ℝ)+1)^t.card * ‖(t.map (1 - ·)).prod‖ * ‖t.prod‖^(n+1) ≤ 1 := by
      by_cases h0 : t = 0
      · simp [h0]
      exact (ih h0 (fun x hx => h x (Multiset.mem_cons_of_mem hx))).le
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      norm_mul,norm_mul,mul_pow ‖z‖,pow_succ _ t.card]
    have hu := mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ ((n:ℝ)+1) * ‖1-z‖ * ‖z‖^(n+1))
    rw [mul_one] at hu
    exact lt_of_eq_of_lt (by ring) (hu.trans_lt hz)
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof

set_option maxRecDepth 4000 in
theorem value {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (hd : 0 < a.natDegree) :
    (n+1)^a.natDegree * (a.eval 1).natAbs < a.leadingCoeff.natAbs^(n+2) := by
  obtain ⟨b,hb⟩ := ha
  have hc0 : (polyS n).coeff 0 = 1 := by simp [polyS, finsetSum_coeff,coeff_X_pow]
  have hunit : IsUnit (a.coeff 0) := isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb, coeff_mul] using hc0.symm⟩
  let j := Int.castRingHom ℂ
  let A := a.map j
  have hsplit : A.Splits := IsAlgClosed.splits _
  have had : A.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hsmall : ((n:ℝ)+1)^a.natDegree * ‖(A.roots.map (1 - ·)).prod‖ * ‖A.roots.prod‖^(n+1) < 1 := by
    rw [← had,hsplit.natDegree_eq_card_roots]
    apply product
    · intro hz
      rw [← had,hsplit.natDegree_eq_card_roots,hz,Multiset.card_zero] at hd
      omega
    intro z hz
    rw [hb,map_mul]
    have he := (mem_roots'.mp hz).2
    have hev : aeval z a = 0 := by simpa [A,j,IsRoot.def,eval_map,aeval_def] using he
    simp [hev]
  have habs : ‖j (a.coeff 0)‖ = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [j,h]
  have he := congrArg norm hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_injective Int.cast_injective a
  have hc : A.coeff 0 = j (a.coeff 0) := coeff_map ..
  rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,hlead,hc,habs] at he
  have hl : ‖j a.leadingCoeff‖ = (a.leadingCoeff.natAbs : ℝ) := by
    simp [j,Complex.norm_intCast]
  have hp : 0 < ‖j a.leadingCoeff‖ := by
    apply norm_pos_iff.mpr
    intro hz
    rw [hz,norm_zero,zero_mul] at he
    norm_num at he
  have hv : ((a.eval 1).natAbs : ℝ) = ‖j a.leadingCoeff‖ * ‖(A.roots.map (1 - ·)).prod‖ := by
    have ht := congrArg norm (hsplit.eval_eq_prod_roots 1)
    have hv : A.eval 1 = j (a.eval 1) := by simp [A,j,eval_map]
    rw [hv,norm_mul,hlead] at ht
    simpa [j,Complex.norm_intCast] using ht
  have hr : ((n:ℝ)+1)^a.natDegree * ((a.eval 1).natAbs : ℝ) < (a.leadingCoeff.natAbs : ℝ)^(n+2) := by
    rw [hv,← hl,pow_succ]
    have ht := mul_lt_mul_of_pos_right hsmall (mul_pos (pow_pos hp (n+1)) hp)
    rw [one_mul] at ht
    refine lt_of_eq_of_lt ?_ ht
    have ht1 : ‖A.roots.prod‖^(n+1)*‖j a.leadingCoeff‖^(n+1) = 1 := by
      rw [← mul_pow,mul_comm,← he,one_pow]
    conv_lhs => rw [← mul_one (((n:ℝ)+1)^a.natDegree * _)];rhs;rw [← ht1]
    ring
  exact_mod_cast hr

set_option maxRecDepth 4000 in
lemma lower {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) (hd : 0 < a.natDegree) :
    (n+1)^a.natDegree < a.leadingCoeff.natAbs^(n+2) := by
  have h : a.eval 1 ≠ 0 := by
    intro h0
    have hz : aeval (1:ℂ) (polyS n) = 0 := by
      obtain ⟨b,hb⟩ := ha
      have hv : aeval (1:ℂ) a = 0 := by
        have hh := congrArg (Int.castRingHom ℂ) h0
        simpa [aeval_def,← eval_map,eval_map_apply] using hh
      rw [hb,map_mul,hv,zero_mul]
    simpa using root_norm_lt_one n 1 hz
  exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr h)).trans_lt (value ha hd)
end SunWindow
namespace SunWindow
open Polynomial NumberField OeisA217785 SunNewton
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime]
    {Q : Ideal (𝓞 L)} [Q.LiesOver (Ideal.span {(p : ℤ)})]

omit [Fact p.Prime] in
set_option maxRecDepth 4000 in
lemma misses (a : ℤ[X]) (hl : ¬ p ∣ a.leadingCoeff.natAbs)
    (z : L) (hz : z ≠ 0) (ha : aeval z (a.map (Int.castRingHom ℚ)) = 0)
    (x : 𝓞 L) (hx : (x : L) = z⁻¹) : x ∉ Q := by
  have ha' : eval₂ (Int.castRingHom L) z a = 0 := by
    rwa [aeval_def,eval₂_map,show (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L by ext;simp] at ha
  let : Invertible z := invertibleOfNonzero hz
  have hv := (eval₂_reverse_eq_zero_iff _ _ _).mpr ha'
  rw [invOf_eq_inv,← hx] at hv
  have hr : aeval x a.reverse = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_zero,aeval_def,hom_eval₂]
    rw [show (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) = Int.castRingHom L by ext;simp]
    exact hv
  intro hq
  have ht := congrArg (Ideal.Quotient.mk Q) hr
  rw [map_zero,aeval_def,hom_eval₂,Ideal.Quotient.eq_zero_iff_mem.mpr hq,eval₂_at_zero,
    coeff_zero_reverse,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem] at ht
  apply hl
  apply (under_nat (p := p) Q).mp
  rcases Int.natAbs_eq a.leadingCoeff with h|h
  · rw [h] at ht
    simpa using ht
  · rw [h] at ht
    simpa using ht
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunNewton NumberField MulAction SunBlocks
open scoped Classical
open SunBasic

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
lemma divisor_set {f g : ℚ[X]} (hs : f.Separable) (hdv : g ∣ f) :
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ S : Finset A, S.card = g.natDegree ∧
      (∀ i ∈ S, aeval i.val g = 0) ∧
      (∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S) := by
  intro L A
  have hf := hs.ne_zero
  have hg := hs.of_dvd hdv
  have hsp : (g.map (algebraMap ℚ L)).Splits :=
    (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf) (Polynomial.map_dvd _ hdv)

  let S := Finset.univ.filter (fun i : A => i.val ∈ g.rootSet L)
  have hs' (i : A) : i ∈ S ↔ i.val ∈ g.rootSet L := by simp [S]
  have heq : S.card = g.natDegree := by
    let e : ↑S → g.rootSet L := fun i => ⟨i.val.val,(hs' _).mp i.prop⟩
    have hinj : Function.Injective e := fun i j h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : g.rootSet L => z.val) h))
    have hsur : Function.Surjective e := by
      intro z
      let u : A := ⟨z.val,mem_rootSet.mpr ⟨hf,by
        obtain ⟨q,hq⟩ := hdv
        exact (congrArg (aeval z.val) hq).trans (by rw [map_mul,(mem_rootSet.mp z.prop).2,zero_mul])⟩⟩
      exact ⟨⟨u,(hs' u).mpr z.prop⟩,rfl⟩
    have hh := Fintype.card_congr (Equiv.ofBijective e ⟨hinj,hsur⟩)
    rwa [Fintype.card_coe,card_rootSet_eq_natDegree hg hsp] at hh
  refine ⟨S,heq,fun i hi => (mem_rootSet.mp ((hs' i).mp hi)).2,?_⟩
  intro σ i
  rw [hs',hs',mem_rootSet,mem_rootSet]
  change (_ ∧ aeval (σ i.val) g = 0) ↔ _
  rw [aeval_algHom_apply,← map_zero σ,σ.injective.eq_iff,map_zero]

set_option maxRecDepth 4000 in
lemma reciprocal_identified (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ x : A → 𝓞 L, Function.Injective x ∧ (∀ i, (x i : L) = i.val⁻¹) ∧
      (∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i) ∧
      (∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) ∧
      2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) := by
  classical
  intro f L A
  have he (i : A) := reciprocal_eq (n := n) i.val (mem_rootSet.mp i.prop).2
  let x (i : A) : 𝓞 L := ⟨i.val⁻¹, integral_recip _ (Nat.succ_pos n) (he i)⟩
  refine ⟨x,fun i j h => Subtype.ext (inv_injective (congrArg Subtype.val h)),fun _ => rfl,?_,?_,?_⟩
  · intro σ i
    apply Subtype.ext
    change (σ i.val)⁻¹ = σ i.val⁻¹
    exact (map_inv₀ σ i.val).symm
  · intro i
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one]
    exact he i
  · apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul,map_ofNat,map_prod,map_mul,map_natCast,map_natCast]
    simp only [map_sub,map_one]
    change 2 * (∏ i : A, (1 - i.val⁻¹)) = _
    rw [SunTame.translated_product n (SplittingField.splits f)]
    push_cast
    ring
end SunWindow

end
