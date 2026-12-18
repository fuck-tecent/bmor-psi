import Conjectures.Oeis.A217785Goal4.Part006

section

namespace SunPair
open SunResidue SunNewton SunTower SunSimple NumberField Polynomial Finset MulAction
open scoped Classical
variable {A F : Type} [Fintype A] [Field F]

set_option maxRecDepth 4000 in
lemma cluster [DecidableEq F] {p m d : ℕ} (hp : 2 ≤ p) (hm : (m : F) ≠ 0)
    (x : A → F) (h : (∏ i, (X - C (x i))) * (X - 1)^2 =
      X^d * ((X : F[X])^m - 1)^p) (b : F) (hb : b ≠ 0) (hr : b^m = 1) :
    (univ.filter fun i => x i = b).card = if b = 1 then p-2 else p := by
  have hm0 : m ≠ 0 := by intro he; simp [he] at hm
  have hne : (X : F[X])^m - 1 ≠ 0 := by
    intro hz
    have ht := congrArg (eval 0) hz
    simp [zero_pow hm0] at ht
  have hsep : ((X : F[X])^m - 1).Separable := by
    simpa using separable_X_pow_sub_C (1 : F) hm one_ne_zero
  have hrt : IsRoot ((X : F[X])^m - 1) b := by simp [IsRoot.def,hr]
  have h1 : rootMultiplicity b ((X : F[X])^m - 1) = 1 :=
    (rootMultiplicity_le_one_of_separable hsep b).antisymm (rootMultiplicity_pos hne |>.mpr hrt)
  have hzero : rootMultiplicity b X = 0 := rootMultiplicity_eq_zero (by simpa [IsRoot.def])
  have hn : (∏ i, (X - C (x i))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have hx : (X : F[X])-1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : F)
  have hc := congrArg (rootMultiplicity b) h
  rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ hx)),fiber_card,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero d X_ne_zero) (pow_ne_zero _ hne)),
    power_count b X_ne_zero,hzero,mul_zero,
    power_count b hne, h1, zero_add, mul_one, power_count b hx] at hc
  have hv : rootMultiplicity b (X - 1) = if b = 1 then 1 else 0 := by
    rw [← C_1, rootMultiplicity_X_sub_C]
  rw [hv] at hc
  by_cases he : b = 1
  · rw [if_pos he] at hc ⊢; omega
  · rw [if_neg he] at hc ⊢; omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {m n : ℕ}

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem paired [Fact (Nat.Prime 2)] (hm : ¬ 2 ∣ m) (hN : n+2 = 2*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((2:ℕ):ℤ)})] :
    let r (i : A) := Ideal.Quotient.mk Q (x i)
    let G := (toPermHom Gal(L/ℚ) A).range
    Pairs r ∧ (∀ i, r i ^ m = 1) ∧
      ∀ i j, r i ≠ r j → ∃ q ∈ G, Holds r q ∧ q i = i ∧ q j ≠ j := by
  intro r G
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let I := Q.inertia Gal(L/ℚ)
  have hpf : ((2:ℕ) : K) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  have hmf : (m : K) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := 2) Q).mp hm)
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr hpf
  obtain ⟨d,hfac⟩ := mod_factor f hpf (Or.inr hN) hc x hx hu hr
  have hr' (i : A) : r i^m = 1 := by
    have heq : r i^(n+2) = 1 := by
      have h := congrArg f (hr i)
      have h0 : (((n+1 : ℕ) : K)+1) = 0 := by
        rw [← Nat.cast_succ,show (n+1).succ = n+2 from rfl,hN,Nat.cast_mul,hpf,zero_mul]
      rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,h0,zero_mul] at h
      change f (x i) ^ (n+2) = _
      linear_combination h - h0
    have hz : (r i^m-1)^2 = 0 := by
      rw [sub_pow_char,one_pow,← pow_mul,mul_comm m 2,← hN,heq,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have hne (i : A) : r i ≠ 0 := by
    intro h
    have h' := hr' i
    rw [h,zero_pow (show m ≠ 0 by rintro rfl;simp at hm)] at h'
    exact zero_ne_one h'
  have hnr (i : A) : r i ≠ 1 := by
    intro h
    have h1 := cluster le_rfl hmf r hfac 1 one_ne_zero (one_pow _)
    have h2 := card_pos.mpr (show (univ.filter fun j => r j = 1).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    rw [h1,if_pos rfl] at h2
    omega
  have hp : Pairs r := fun i => (cluster le_rfl hmf r hfac _ (hne i) (hr' i)).trans (if_neg (hnr i))
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  have hx0 (i : A) : x i ∉ Q := mt Ideal.Quotient.eq_zero_iff_mem.mpr (hne i)
  have hx1 (i : A) : 1-x i ∉ Q := mt Ideal.Quotient.eq.mpr
    (show Ideal.Quotient.mk Q 1 ≠ Ideal.Quotient.mk Q (x i) by rw [map_one];exact (hnr i).symm)
  refine ⟨hp,hr',fun i j hij => ?_⟩
  have hs : (orbit I i).ncard = 2 := by
    have hsub : (orbit I i).toFinset ⊆ univ.filter fun k => r k = r i := by
      intro k hk
      obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
      exact mem_filter.mpr ⟨mem_univ _,hinv σ i⟩
    have hle := card_le_card hsub
    rw [hp i,← Set.ncard_eq_toFinset_card'] at hle
    by_contra h
    have hss := Set.ncard_le_one_iff_subsingleton.mp (show (orbit I i).ncard ≤ 1 by omega)
    have hfix (σ : I) : σ.val • x i = x i := by
      rw [← he]
      exact congrArg x (hss (mem_orbit i σ) (mem_orbit_self _))
    obtain ⟨w,hw,he',hd⟩ := uniform hm (Or.inr hN) (hr i) (hx0 i) (hx1 i)
    have hl := fixed_dvd 2 Q (fun σ => by rw [smul_sub,smul_one,smul_pow',hfix σ]) hd
    have := Nat.le_of_dvd hw hl
    omega
  by_contra! hh
  have he' := twins hm (Or.inr hN) x (fun σ i => he σ.val i) hr i j
    (hx0 i) (hx1 i) (hx0 j) (hx1 j) hs (fun σ hσ =>
      hh _ ⟨σ.val,rfl⟩ (hinv σ) hσ)
  exact hij (Ideal.Quotient.eq.mpr he')
end SunPair
namespace SunPair
open Polynomial NumberField MulAction OeisA217785 SunFamilies
open scoped Classical
variable {n a t : ℕ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem cycle (ht : t = 3^a) (hl : 3 ≤ t) (hm : n+2 = 18*t)
    (hN : (n+1).Prime) (h : Nonexceptional n) : Cycle n := by
  have hi := SunJones.prime_irr (by omega) hN
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (toPermHom f.Gal A).range
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h2 : ¬ 2 ∣ 9*t := by
    have ho : Odd (9*t) := (by decide : Odd 9).mul (by rw [ht];exact (by decide : Odd 3).pow)
    exact ho.not_two_dvd_nat
  have heq : n+2 = 2*(9*t) := by omega
  obtain ⟨hp,hu',hd⟩ := paired h2 heq hc x hx he hr hu Q
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field _
  let r (i : A) := Ideal.Quotient.mk Q (x i)
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((SunNewton.under_nat (p := 2) Q).mpr (dvd_refl _)))
  obtain ⟨σ,hσ⟩ := SunFrobBlocks.lift_frob (p := 2) Q
  have hr' (i : A) : r (σ • i) = (r i)^2 := by unfold r;rw [he];exact hσ _
  have hprim : IsPreprimitive G A := SunFull.first_primitive hN (by omega) (dvd_refl _) hi
  obtain ⟨g,hg,hcy,hcard⟩ := SunNewton.neighbor_cycle (n := n) hN (by omega) (Or.inl (dvd_refl _))
  have halt := alternating (G := G) (r := r) ht hp (by omega) hl hu' (f := toPermHom f.Gal A σ)
    ⟨σ,rfl⟩ hr' hd hprim hg hcy (by omega)
  have hsign := SunEarlier.sign_obstruction
    (by omega : 1 ≤ n) (even_iff_two_dvd.mpr (by omega)) h
  obtain ⟨g,hg,hcy⟩ := SunCycles.full_cycle halt (by omega) (fun _ => hsign)
  exact SunCycles.lift_cycle hg hcy

set_option maxRecDepth 4000 in
theorem smooth (_hn : 1 ≤ n) (h4 : 4 ∣ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n+2 → p = 2 ∨ p = 3) :
    ∃ b : ℕ, n+2 = 2*3^b := by
  obtain ⟨m,hm⟩ := (show 2 ∣ n+2 by omega)
  have he : m = 3^m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp hd
    have hh := hs p hp (by rw [hm];exact dvd_mul_of_dvd_right hd _)
    rcases hh with rfl | rfl
    · omega
    rfl
  exact ⟨_,hm.trans (congrArg (2*·) he)⟩

set_option maxRecDepth 4000 in
theorem prime_many (hn : 1 ≤ n) (h4 : 4 ∣ n) (hN : (n+1).Prime) (hx : Nonexceptional n) :
    {p | Witness n p}.Infinite := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ n+2
  · obtain ⟨p,hp,h3,hd⟩ := h
    exact SunFull.conditional hp h3 hd (SunJones.prime_irr (by omega) hN) hx
  obtain ⟨b,hb⟩ := smooth hn h4 (by
    intro p hp hd
    have := hp.two_le
    by_contra hh
    exact h ⟨p,hp,by omega,hd⟩)
  apply many hn
  by_cases hsmall : b ≤ 2
  · interval_cases b <;> norm_num at hb
    · omega
    · rw [show n = 4 by omega];exact SunFrob.four
    exact (hx ⟨1,by decide,by omega⟩).elim
  have he : n+2 = 18*3^(b-2) := by
    rw [hb,show 18*3^(b-2) = 2*(3^2 * 3^(b-2)) by ring,← pow_add,show 2+(b-2) = b by omega]
  exact cycle rfl (Nat.le_self_pow (by omega : b-2 ≠ 0) 3) he hN hx
end SunPair
end

/- SunQuart -/
section
namespace SunQuart
open SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}

set_option maxRecDepth 4000 in
lemma coeff_orders (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : Exact Q (1-x i) w) (hxi : x i ∉ Q) :
    let F := ∏ j, (X+C (diff x i j))
    Exact Q (∏ j, diff x i j) (a*e+w) ∧
      ∀ k, 0 < k → k ≤ n+1 → Exact Q (F.coeff k) (((n+2).choose (k+1)).factorization 2*e) := by
  intro F
  have h0 := over_ne 2 Q
  constructor
  · have hn := nat_exact (p := 2) Q (by positivity : (n+2)*(n+1) ≠ 0)
    rw [show n+2-1 = n+1 by omega] at ha
    rw [ha,he,← identity hc x hx hu hr i] at hn
    have hh := hn.mul (flip hi) h0
    rw [show x i*(x i-1)*(∏ j ∈ univ.erase i, (x i-x j))*(x i-1) =
        x i * ∏ j, diff x i j by
      rw [augmented x i (fun r => r)]
      ring] at hh
    exact (hh.div (unit hxi) h0).2
  · intro k hk hk'
    have hh := ((unit hxi).pow h0 (n+2-(k+1))).mul
      (nat_exact (p := 2) Q (Nat.choose_pos (by omega : k+1 ≤ n+2)).ne') h0
    rw [he,mul_zero,zero_add,← centered hc x hx hu hr i k hk] at hh
    exact hh

set_option maxHeartbeats 650000 in
set_option maxRecDepth 4000 in
lemma ball_stats (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a) (hl : l < a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : Exact Q (1-x i) w) (hxi : x i ∉ Q)
    (s : Finset (Option A)) (hs : ∀ k, k ∈ s ↔ 2^l*ord Q (diff x i k) < e) :
    sᶜ.card+1 = 2^(l+1) ∧
    Exact Q (∏ k ∈ sᶜ, diff x i k) ((l+1)*e+w) ∧
    ∀ k ∈ s, 2^(l+1)*ord Q (diff x i k) ≤ e := by
  obtain ⟨ht,hk⟩ := coeff_orders hc x hx hu hr ha he i hi hxi
  have hw' (k : Option A) := exact_ord Q (diff_ne x hx hu i k)
  have he' : 0 < e := he ▸ (ram_exact (p := 2) Q).pos.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  have hp := Nat.prime_two
  have hnode : node 2 (l+1) = 2^(l+1) := by simp [node]
  have hbound := node_le hp (by omega : 2 ≤ n+2) (by rw [ha];omega : l+1 ≤ _)
  have hv := SunBinary.node_eq hp (by omega : 2 ≤ n+2) (Nat.succ_pos l)
    (by rw [ha];omega)
  rw [ha,hnode] at hv
  rw [hnode] at hbound
  have hpos : 1 < 2^(l+1) := one_lt_pow₀ (by decide) (by omega)
  have hm := hk (2^(l+1)-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hpos.le,show ((n+2).choose (2^(l+1))).factorization 2 = a-(l+1) by omega] at hm
  have hc' : Fintype.card (Option A) = n+1 := by simp [hc]
  have h0 := over_ne 2 Q
  obtain ⟨hc'',hv',hout⟩ := closest h0 he' (by rw [hc'] : Fintype.card (Option A)+1 = n+2)
    ha hl (diff x i) (fun k => ord Q (diff x i k)) hw' (by
      intro k hnk v hv
      constructor
      · rintro rfl
        rw [coeff_zero_eq_eval_zero,eval_prod] at hv
        simp only [eval_add,eval_X,eval_C,zero_add] at hv
        rw [hv.unique ht]
        omega
      · intro hk'
        exact (hv.unique (hk k hk' (by omega))).symm.le) hm s hs
  rw [← card_compl] at hc''
  refine ⟨hc'',?_,hout⟩
  have hprod := exact_prod h0 (diff x i) _ hw' s
  rw [hv'] at hprod
  rw [← prod_mul_prod_compl s] at ht
  have hh := (ht.div hprod h0).2
  rw [show a*e+w-(a-(l+1))*e = (l+1)*e+w by
    have h := congrArg (· * e) (Nat.sub_add_cancel hl : a-(l+1)+(l+1) = a)
    rw [add_mul] at h
    omega] at hh
  exact hh
end SunQuart
namespace SunQuart
open SunWild
open SunTower SunNewton NumberField Polynomial Finset MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}

set_option maxHeartbeats 650000 in
set_option maxRecDepth 4000 in
lemma ball (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a) (hl : l < a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : Exact Q (1-x i) w)
    (hxi : x i ∉ Q) (hlt : 2^l*w < e) :
    ∃ B : Finset A, i ∈ B ∧ B.card = 2^(l+1) ∧
      Exact Q (∏ k ∈ B.erase i, (x i-x k)) ((l+1)*e+w) ∧
      (∀ k, k ∈ B ↔ k = i ∨ e ≤ 2^l*ord Q (x i-x k)) ∧
      (∀ k ∉ B, 2^(l+1)*ord Q (x i-x k) ≤ e) ∧
      ∀ k ∈ B, ord Q (1-x k) = w := by
  let s := univ.filter fun k => 2^l*ord Q (diff x i k) < e
  have hs (k : Option A) : k ∈ s ↔ 2^l*ord Q (diff x i k) < e := by simp [s]
  obtain ⟨hcard,ht,hout⟩ := ball_stats hc x hx hu hr ha hl he i hi hxi s hs
  let B := univ.filter fun k => k = i ∨ e ≤ 2^l*ord Q (x i-x k)
  have hB (k : A) : k ∈ B ↔ k = i ∨ e ≤ 2^l*ord Q (x i-x k) := by simp [B]
  have hBi := (hB i).mpr (Or.inl rfl)
  have heq : sᶜ = (B.erase i).image some := by
    ext k
    cases k with
    | none => simp [hs,diff,(flip hi).eq,hlt]
    | some k =>
      by_cases h : k = i
      · subst k; simp [hs,diff,(flip hi).eq,hlt]
      · simp [hs,hB,diff,h]
  rw [heq,card_image_of_injective _ (Option.some_injective A),card_erase_add_one hBi] at hcard
  rw [heq,prod_image (Option.some_injective A).injOn] at ht
  refine ⟨B,hBi,hcard,?_,hB,?_,?_⟩
  · convert ht using 1
    apply prod_congr rfl
    intro k hk
    simp [diff,(mem_erase.mp hk).1]
  · intro k hk
    have hne : k ≠ i := fun h => hk (h.symm ▸ hBi)
    have hm : some k ∈ s := by
      rw [hs]
      simpa [diff,hne] using lt_of_not_ge (fun h => hk ((hB k).mpr (Or.inr h)))
    simpa [diff,hne] using hout (some k) hm
  · intro k hk
    rcases (hB k).mp hk with rfl|hk
    · exact hi.eq
    by_cases h : k = i
    · rw [h];exact hi.eq
    have hlt' : w < ord Q (x i-x k) := by
      exact lt_of_not_ge fun h => hlt.not_ge (hk.trans (Nat.mul_le_mul_left _ h))
    have hd := exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm h)))
    have h1 := hi.add_hi (hd.lower hlt')
    rw [sub_add_sub_cancel] at h1
    exact h1.eq
end SunQuart
namespace SunQuart
open SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {m n e : ℕ} {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2:ℤ)})] {x : 𝓞 L}

omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma high (he : Q.ramificationIdx ℤ = e) (h : x^2-1 ∈ Q^(2*e)) : x-1 ∈ Q^e := by
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  by_contra hn
  have hx := exact_ord Q (show x-1 ≠ 0 by intro hz;rw [hz] at hn;simp at hn)
  have hl : ord Q (x-1) < e := lt_of_not_ge fun h' => hn (hx.lower h')
  have h0 := over_ne 2 Q
  have h2 := (hx.pow h0 2).add_hi ((hh.mul hx h0).lower (by omega))
  rw [show (x-1)^2+(2:𝓞 L)*(x-1) = x^2-1 by ring] at h2
  exact h2.2 (Ideal.pow_le_pow_right (by omega : 2*ord Q (x-1)+1 ≤ 2*e) h)

omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma deeper (he : Q.ramificationIdx ℤ = e) (h : x ∈ Q^e)
    (σ : Q.inertia Gal(L/ℚ)) : σ.val • x - x ∈ Q^(e+1) := by
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  obtain ⟨c,hc⟩ := expand hh h (over_ne 2 Q)
  have ht := SunLift.preserves σ _ hc
  rw [smul_sub,smul_mul',show σ.val • (2:𝓞 L) = 2 by rw [one_add_one_eq_two.symm,smul_add,smul_one]] at ht
  have hm := Ideal.mul_mem_mul hh.1 (σ.prop c)
  rw [← pow_succ] at hm
  convert (Q^(e+1)).add_mem ((Q^(e+1)).sub_mem ht hc) hm using 1
  ring

omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma close (he : Q.ramificationIdx ℤ = e) (hm : ¬2 ∣ m) (hn : n+2 = 4*m)
    (hx : x ∉ Q) (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (σ : Q.inertia Gal(L/ℚ)) (hne : σ.val • x ≠ x) :
    e < 2*ord Q (σ.val • x - x) := by
  have h0 := over_ne 2 Q
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  have hsq : (x^m)^2-1 ∈ Q^e := by
    apply high he
    rw [← pow_mul,← pow_mul,show m*(2*2) = n+2 by omega,hr,
      show (((n+1:ℕ):𝓞 L)+1)*x-((n+1:ℕ):𝓞 L)-1 = (2:𝓞 L)^2 * (m*(x-1)) by
        have h : ((n+2:ℕ):𝓞 L) = 4*m := by exact_mod_cast hn
        push_cast at h ⊢
        linear_combination (x-1)*h]
    exact Ideal.mul_mem_right _ _ (hh.pow h0 2).1
  have h := deeper he hsq σ
  rw [smul_sub,smul_one,smul_pow',smul_pow',sub_sub_sub_cancel_right] at h
  have ht : (σ.val • x)^m-x^m ∈ Q := by rw [← smul_pow'];exact σ.prop _
  have hm' := Ideal.mul_mem_mul hh.1 ht
  rw [← pow_succ] at hm'
  have hs : ((σ.val • x)^m-x^m)^2 ∈ Q^(e+1) := by
    convert (Q^(e+1)).sub_mem h (Ideal.mul_mem_right (x^m) _ hm') using 1
    ring
  have hx' : σ.val • x ∉ Q := by
    intro h'
    exact hx (by simpa using Q.sub_mem h' (σ.prop x))
  have hd := SunLayer.slope (p := 2) hm hx' (σ.prop x)
  have hm2 : (σ.val • x-x)^2 ∈ Q^(e+1) := by
    apply SunSimple.cancel h0 ((unit hd).pow h0 2)
    rw [mul_zero,zero_add,← mul_pow,geom_sum₂_mul]
    exact hs
  exact lt_of_not_ge (fun h' => ((exact_ord Q (sub_ne_zero.mpr hne)).pow h0 2).2
    (Ideal.pow_le_pow_right (Nat.succ_le_succ h') hm2))
end SunQuart
namespace SunQuart
open SunTower SunNewton NumberField Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

set_option maxRecDepth 4000 in
def Eigen (Q : Ideal (𝓞 L)) (y : 𝓞 L) :=
  ∀ σ : Q.inertia Gal(L/ℚ), σ.val • y = y ∨ σ.val • y = -y

set_option maxRecDepth 4000 in
lemma separate {A : Type} (S : Finset A) (z : A → 𝓞 L)
    (hv : ∀ i ∈ S, Exact Q (z i) (Q.ramificationIdx ℤ)) (hz : ∀ i ∈ S, Eigen Q (z i))
    {d : ℕ} {y : 𝓞 L} (he : Exact Q y d) (hd : ¬Q.ramificationIdx ℤ ∣ d)
    (hy : Eigen Q y) :
    ∃ σ : Q.inertia Gal(L/ℚ), σ.val • y ≠ y ∧ ∀ i ∈ S, σ.val • z i = z i := by
  induction S using Finset.induction_on generalizing d y with
  | empty =>
    by_contra! h
    apply hd (fixed_dvd 2 Q _ he)
    intro σ
    by_contra hh
    simpa using h σ hh
  | @insert i S hi ih =>
    have hz' := hz i (mem_insert_self i _)
    have ht := hv i (mem_insert_self i _)
    have hv0 (j) (hj : j ∈ S) := hv j (mem_insert_of_mem hj)
    have hz0 (j) (hj : j ∈ S) := hz j (mem_insert_of_mem hj)
    obtain ⟨σ,hσ,hσ'⟩ := ih hv0 hz0 he hd hy
    by_cases hs : σ.val • z i = z i
    · exact ⟨σ,hσ,by simpa only [forall_mem_insert] using And.intro hs hσ'⟩
    have hp : Eigen Q (y*z i) := by
      intro τ
      rw [smul_mul']
      rcases hy τ with h|h <;> rcases hz' τ with h'|h' <;> simp [h,h']
    obtain ⟨τ,hτ,hτ'⟩ := ih hv0 hz0 (he.mul ht (over_ne 2 Q))
      (fun h => hd (by simpa using Nat.dvd_sub h (dvd_refl (Q.ramificationIdx ℤ)))) hp
    by_cases ht' : τ.val • z i = z i
    · refine ⟨τ,fun h => hτ (by rw [smul_mul',h,ht']),?_⟩
      simpa only [forall_mem_insert] using And.intro ht' hτ'
    have hty : τ.val • y = y := (hy τ).resolve_right (fun h =>
      hτ (by rw [smul_mul',h,(hz' τ).resolve_left ht',neg_mul_neg]))
    refine ⟨σ*τ,?_,?_⟩
    · rw [Subgroup.coe_mul,mul_smul,hty];exact hσ
    rw [forall_mem_insert]
    constructor
    · rw [Subgroup.coe_mul,mul_smul,(hz' τ).resolve_left ht',smul_neg,
        (hz' σ).resolve_left hs,neg_neg]
    intro j hj
    rw [Subgroup.coe_mul,mul_smul,hτ' j hj,hσ' j hj]
end SunQuart
namespace SunQuart
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype A] [MulAction Gal(L/ℚ) A]
    {m n w : ℕ} {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

set_option maxHeartbeats 950000 in
omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
theorem mate (hm : ¬ 2 ∣ m) (hn : n+2 = 4*m)
    (ha : ((n+2)*(n+2-1)).factorization 2 = 2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (i : A) (hi : Exact Q (1-x i) w)
    (hlt : w < Q.ramificationIdx ℤ) (hxi : x i ∉ Q) :
    ∃ z, Exact Q z (Q.ramificationIdx ℤ + w) ∧ Eigen Q z ∧
      ∀ σ : Q.inertia Gal(L/ℚ), σ.val • z = z ↔ σ.val • i = i := by
  let e := Q.ramificationIdx ℤ
  obtain ⟨T,hiT,hcT,ht,hT,hout,_⟩ := ball hc x hx hu hr ha (by decide : 0 < 2)
    rfl i hi hxi (by simpa using hlt)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (T.erase i).card = 1 by rw [card_erase_of_mem hiT,hcT];decide)
  have hij : i ≠ j := (mem_erase.mp (show j ∈ T.erase i by rw [hj];simp)).1.symm
  have heT : T = {i,j} := by rw [← insert_erase hiT,hj]
  rw [hj,prod_singleton,zero_add,one_mul] at ht
  let I := Q.inertia Gal(L/ℚ)
  have hc' (σ : I) : σ.val • i ∈ T := by
    by_contra h
    have hne : σ.val • i ≠ i := fun h' => h (h'.symm ▸ hiT)
    have h' := close rfl hm hn hxi (hr i) σ (by rw [← he];exact hx.ne hne)
    have hh := hout _ h
    have hd := exact_ord Q (sub_ne_zero.mpr (hx.ne hne))
    have hh' : ord Q (x i-x (σ.val • i)) = ord Q (x (σ.val • i)-x i) := by
      apply Exact.eq
      constructor
      · simpa using (Q^_).neg_mem hd.1
      intro h''
      exact hd.2 (by simpa using (Q^_).neg_mem h'')
    rw [hh',he] at hh
    norm_num at hh
    omega
  have hmem (l : A) (h : x i-x l ∈ Q^e) : l ∈ T := by
    apply (hT l).mpr
    by_cases hl : l = i
    · exact Or.inl hl
    right
    rw [pow_zero,one_mul]
    exact le_of_not_gt (fun h' => (exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm hl)))).2
      (Ideal.pow_le_pow_right h' h))
  have hd (σ : I) : σ.val • j ∈ T := by
    have hx' : x i-x (σ.val • i) ∈ Q^e := by
      rcases (hT _).mp (hc' σ) with h|h
      · rw [h,sub_self];exact Ideal.zero_mem _
      rw [pow_zero,one_mul] at h
      by_cases hl : σ.val • i = i
      · simp [hl]
      exact (exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm hl)))).lower h
    have hxy := SunLift.preserves σ e (ht.lower (Nat.le_add_right _ _))
    rw [smul_sub,← he,← he] at hxy
    apply hmem
    simpa using (Q^e).add_mem hx' hxy
  have hnz : x j-x i ≠ x i-x j := by
    intro hh
    have h2 : (2 : 𝓞 L)*(x i-x j) = 0 := by linear_combination -hh
    exact ht.nz ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  refine ⟨_,ht,?_,?_⟩
  all_goals
    intro σ
    have hh := hc' σ
    have hk := hd σ
    have hn' := (MulAction.injective σ.val).ne hij
    rw [heT,mem_insert,mem_singleton] at hh hk
    rw [smul_sub,← he,← he]
    rcases hh with hi'|hi' <;> rcases hk with hj'|hj' <;>
      simp [hi',hj',hnz,hij.symm] at hn' ⊢
end SunQuart
namespace SunQuart
open SunTower SunNewton NumberField Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype A] [MulAction Gal(L/ℚ) A] {n m : ℕ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem transposition (hm : ¬ 2 ∣ m) (hn : n+2 = 4*m)
    (ha : ((n+2)*(n+2-1)).factorization 2 = 2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] :
    ∃ g ∈ (toPermHom Gal(L/ℚ) A).range, g.IsSwap := by
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  have hx0 (i : A) : x i ∉ Q := by
    intro h
    have h' := Q.sub_mem (Ideal.mul_mem_left _ (((n+1:ℕ):𝓞 L)+1) h)
      (Ideal.mem_of_dvd Q (dvd_pow_self _ (by omega : n+2 ≠ 0)) h)
    rw [hr,sub_sub_cancel] at h'
    have := (under_nat (p := 2) Q).mp h'
    omega
  have he0 : 0 < e := (ram_exact (p := 2) Q).pos.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p := 2) le_rfl ha hc x hx hu he hr
    (by decide : 0 < 1) (by decide) Q
  change (orbit I b).ncard = 2 at hb
  change ∀ i, i ∈ orbit I b ↔ 2*ord Q (1-x i) = e at hb'
  have hb0 := (hb' b).mp (mem_orbit_self _)
  have hval (i : A) := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  have hlt : ord Q (1-x b) < e := by omega
  obtain ⟨y,hy,hy',hby⟩ := mate hm hn ha hc x hx he hr hu b (hval b) hlt (hx0 b)
  let S := (orbit I b).toFinsetᶜ
  have hall (i : A) (hi : i ∈ S) :
      ∃ z, Exact Q z e ∧ Eigen Q z ∧ ∀ σ : I, σ.val • z = z ↔ σ.val • i = i := by
    have hn0 : i ∉ orbit I b := fun h => (mem_compl.mp hi) (Set.mem_toFinset.mpr h)
    have hz : ord Q (1-x i) = 0 := by
      by_contra! h'
      obtain ⟨j,hj,hj'⟩ := SunBinary.root_order (p := 2) (by decide : 0 < 2) he0
        le_rfl ha rfl (hr i) (hval i) (Nat.pos_of_ne_zero h')
      interval_cases j
      · change 0*ord Q (1-x i) = e at hj';omega
      exact hn0 ((hb' i).mpr hj')
    have hv := hval i
    rw [hz] at hv
    simpa only [add_zero] using mate hm hn ha hc x hx he hr hu i hv he0 (hx0 i)
  choose! z hz using hall
  have hnd : ¬ e ∣ e + ord Q (1-x b) := by
    intro h
    have hd : e ∣ ord Q (1-x b) := by simpa using Nat.dvd_sub h (dvd_refl e)
    have := Nat.le_of_dvd (by omega : 0 < ord Q (1-x b)) hd
    omega
  obtain ⟨σ,hσ,hfix⟩ := separate S z (fun i h => (hz i h).1)
    (fun i h => (hz i h).2.1) hy hnd hy'
  let g := toPermHom Gal(L/ℚ) A σ.val
  have hg : g b ≠ b := fun h => hσ ((hby σ).mpr h)
  have hsub : g.support ⊆ (orbit I b).toFinset := by
    intro i hi
    by_contra h
    have hh : i ∈ S := mem_compl.mpr h
    exact mem_support.mp hi (((hz i hh).2.2 σ).mp (hfix i hh))
  refine ⟨g,⟨σ.val,rfl⟩,card_support_eq_two.mp ?_⟩
  have h2 := two_le_card_support_of_ne_one (show g ≠ 1 by rintro h;exact hg (by rw [h];rfl))
  exact le_antisymm ((card_le_card hsub).trans (by rw [← Set.ncard_eq_toFinset_card',hb])) h2
end SunQuart
namespace SunQuart
open Polynomial NumberField MulAction OeisA217785 SunFamilies Equiv Equiv.Perm
open scoped Classical
variable {n : ℕ}

set_option maxRecDepth 4000 in
lemma force {A : Type} [Fintype A] (G : Subgroup (Perm A))
    (h : IsPreprimitive G A) (g : Perm A) (hs : g.IsSwap) (hg : g ∈ G) : G = ⊤ :=
  subgroup_eq_top_of_isPreprimitive_of_isSwap_mem h g hs hg

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem symmetric (h8 : n % 8 = 2) (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    (toPermHom f.Gal A).range = ⊤ := by
  obtain ⟨m,hm⟩ := (show 4 ∣ n+2 by omega)
  have hmo : ¬ 2 ∣ m := by omega
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (toPermHom f.Gal A).range
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have ha : ((n+2)*(n+2-1)).factorization 2 = 2 := by
    rw [show n+2-1 = n+1 by omega]
    exact (SunLayer.arithmetic (n := n) hmo (Or.inr hm)).2
  have hQ2 : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [P] using hQP
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := hQ2
  obtain ⟨g,hg,hg'⟩ := transposition hmo hm ha hc x hx he hr hu Q
  have hm' : ¬(n+2).Prime := by
    intro hp
    have hd := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by omega)
    omega
  exact force G (SunFull.all_primitive hm' hi) g hg' hg

set_option maxRecDepth 4000 in
theorem infinite (h8 : n % 8 = 2) (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    {p | Witness n p}.Infinite := by
  apply many (by omega : 1 ≤ n)
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  have h := symmetric h8 hi
  obtain ⟨g,hg,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset A)
  exact SunCycles.lift_cycle (B := f.Gal) (by rw [h];trivial) hg
end SunQuart
end

/- SunSupport -/
section
namespace SunLinear
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}
    {f g h : Perm A} {a : A}

set_option maxRecDepth 4000 in
lemma visits (hf : f.IsCycle) (T : Finset A) (ht : T ⊆ f.support) (x : A) :
    (∑ k ∈ range f.support.card, if x ∈ T.image (⇑(f^k)) then 1 else 0) ≤ T.card := by
  let S := (range f.support.card).filter fun k => x ∈ T.image (⇑(f^k))
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hit (k : S) : ∃ y ∈ T, (f^k.val) y = x :=
    mem_image.mp (mem_filter.mp k.prop).2
  choose y hy he using hit
  let F : S → T := fun k => ⟨y k,hy k⟩
  have hi : Function.Injective F := by
    intro i j hij
    have h : y i = y j := congrArg Subtype.val hij
    have hp := hf.pow_eq_pow_iff.mpr ⟨y i,mem_support.mp (ht (hy _)),
      (he i).trans (by rw [h];exact (he j).symm)⟩
    have hm := pow_eq_pow_iff_modEq.mp hp
    rw [hf.orderOf] at hm
    exact Subtype.ext (hm.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp i.prop).1)
      (mem_range.mp (mem_filter.mp j.prop).1))
  simpa [S] using Fintype.card_le_of_injective F hi

set_option maxRecDepth 4000 in
lemma shift (hf : f.IsCycle) (T : Finset A) (ht : T ⊆ f.support) (hy : a ∈ T)
    (hs : 6 ≤ T.card) (hl : 4*T.card+1 ≤ f.support.card)
    (hmul : 3 ∣ T.card+1 → 4*T.card+5 ≤ f.support.card) :
    ∃ k : ℕ, a ∉ T.image (⇑(f^k)) ∧
      3*((T ∩ T.image (⇑(f^k))).card+1) < T.card+1 := by
  let R := range f.support.card
  let w (x : A) (k : ℕ) : ℕ := if x ∈ T.image (⇑(f^k)) then 1 else 0
  let u (k : ℕ) := ∑ x ∈ T.erase a, w x k
  have hu : ∑ k ∈ R, u k ≤ (T.card-1)*T.card := by
    unfold u
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ T.erase a, T.card := sum_le_sum fun x _ => visits hf T ht x
      _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem hy]
  have hw : ∑ k ∈ R, w a k ≤ T.card := visits hf T ht a
  by_contra! h
  let c := 3*(T.card/3)
  have low (k : ℕ) : c ≤ c*w a k + 3*u k := by
    by_cases hk : a ∈ T.image (⇑(f^k))
    · simp only [w,if_pos hk,mul_one];omega
    have he : u k = (T ∩ T.image (⇑(f^k))).card := by
      unfold u w
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext x
      simp only [mem_filter,mem_erase,mem_inter]
      grind
    rw [he]
    have := h k hk
    unfold c
    omega
  have hh := sum_le_sum (s := R) (fun k _ => low k)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hh
  have hr : R.card = f.support.card := card_range _
  rw [hr] at hh
  have hm := hh.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hw) (Nat.mul_le_mul_left _ hu))
  have h1 : T.card-1+1 = T.card := by omega
  by_cases h3 : 3 ∣ T.card+1
  · have h2 : c+2 = T.card := by unfold c;omega
    have hm' := (Nat.mul_le_mul_right c (hmul h3)).trans hm
    nlinarith
  have h2 : T.card ≤ c+1 := by unfold c;omega
  have hm' := (Nat.mul_le_mul_right c hl).trans hm
  nlinarith [Nat.mul_le_mul_right T.card h2]

set_option maxRecDepth 4000 in
lemma comm (hg : g ∈ G) (hh : h ∈ G) (ha : h a ≠ a) (hb : h (g a) = g a) :
    ∃ k ∈ G, k ≠ 1 ∧ k.support.card ≤ 3*(g.support ∩ h.support).card := by
  let k := (h*g)⁻¹*(g*h)
  have hm (i : A) : i ∈ k.support ↔ g (h i) ≠ h (g i) := by
    rw [mem_support,show k = _ from rfl,mul_apply,Ne,inv_eq_iff_eq]
    rfl
  have hk : a ∈ k.support := (hm a).mpr (by rw [hb]; exact g.injective.ne ha)
  refine ⟨k,G.mul_mem (G.inv_mem (G.mul_mem hh hg)) (G.mul_mem hg hh),
    fun e => by rw [e] at hk;simp at hk,?_⟩
  let D := g.support ∩ h.support
  have hs : k.support ⊆ D ∪ (D.image (⇑g⁻¹) ∪ D.image (⇑h⁻¹)) := by
    intro i hi
    have he := (hm i).mp hi
    by_cases hgi : g i = i
    · rw [hgi] at he
      have hhi : h i ≠ i := fun e => he (by rw [e,hgi])
      have hd : h i ∈ D := mem_inter.mpr ⟨mem_support.mpr he,mem_support.mpr (h.injective.ne hhi)⟩
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hd,h.symm_apply_apply i⟩))
    by_cases hhi : h i = i
    · rw [hhi] at he
      have hd : g i ∈ D := mem_inter.mpr ⟨mem_support.mpr (g.injective.ne hgi),mem_support.mpr he.symm⟩
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_,hd,g.symm_apply_apply i⟩))
    exact mem_union_left _ (mem_inter.mpr ⟨mem_support.mpr hgi,mem_support.mpr hhi⟩)
  have hcard := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  exact hcard.trans (by unfold D;omega)

set_option maxRecDepth 4000 in
lemma shrink (hpr : IsPreprimitive G A) (hf : f ∈ G) (hcy : f.IsCycle)
    (hl : f.support.card + 1 = Fintype.card A) (hg : g ∈ G) (hne : g ≠ 1)
    (hs : 7 ≤ g.support.card) (hd : 4*g.support.card ≤ Fintype.card A + 2)
    (hmul : 3 ∣ g.support.card → 4*g.support.card+2 ≤ Fintype.card A) :
    ∃ k ∈ G, k ≠ 1 ∧ k.support.card < g.support.card := by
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
  have ha' := mem_support.mp ha
  have hga : s.val (g a) ∈ T :=
    mem_image_of_mem _ (mem_erase.mpr ⟨ha',mem_support.mpr (g.injective.ne ha')⟩)
  obtain ⟨k,hk,hk'⟩ := shift hcy T ht hga (by omega) (by omega) (by omega)
  let q := s.val⁻¹ * f^k * s.val
  have hq : q ∈ G := G.mul_mem (G.mul_mem (G.inv_mem s.prop) (G.pow_mem hf k)) s.prop
  have hqa : q a = a := by
    simp only [q,mul_apply,hsa,pow_apply_eq_self_of_apply_eq_self hb']
    rw [← hsa];exact s.val.symm_apply_apply a
  have hu := G.mul_mem (G.mul_mem hq hg) (G.inv_mem hq)
  have hmov (i : A) : (q*g*q⁻¹) i ≠ i ↔ g (q⁻¹ i) ≠ q⁻¹ i := by
    rw [mul_apply,mul_apply,Ne,eq_inv_iff_eq.symm]
  have hit (i : A) (hi : i ≠ a) (hm : (q*g*q⁻¹) i ≠ i) :
      s.val i ∈ T.image (⇑(f^k)) := by
    have hxi : q⁻¹ i ≠ a := fun h => hi ((inv_eq_iff_eq.mp h).trans hqa)
    have hmem : s.val (q⁻¹ i) ∈ T :=
      mem_image_of_mem _ (mem_erase.mpr ⟨hxi,mem_support.mpr ((hmov i).mp hm)⟩)
    refine mem_image.mpr ⟨_,hmem,?_⟩
    have hiq := q.apply_symm_apply i
    change s.val⁻¹ ((f^k) (s.val (q⁻¹ i))) = i at hiq
    exact inv_eq_iff_eq.mp hiq
  have hfix : (q*g*q⁻¹) (g a) = g a := by
    by_contra hn
    exact hk (hit _ ha' hn)
  obtain ⟨v,hv,hv',hv''⟩ := comm hg hu ((hmov a).mpr
    (by rwa [inv_eq_iff_eq.mpr hqa.symm])) hfix
  refine ⟨v,hv,hv',hv''.trans_lt ?_⟩
  let D := g.support ∩ (q*g*q⁻¹).support
  have sub : (D.erase a).image s.val ⊆ T ∩ T.image (⇑(f^k)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hne,hd⟩ := mem_erase.mp hi
    obtain ⟨gi,qi⟩ := mem_inter.mp hd
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_erase.mpr ⟨hne,gi⟩),
      hit i hne (mem_support.mp qi)⟩
  have haD : a ∈ D := mem_inter.mpr ⟨ha,mem_support.mpr
    ((hmov a).mpr (by rwa [inv_eq_iff_eq.mpr hqa.symm]))⟩
  have hc' := card_le_card sub
  rw [card_image_of_injective _ s.val.injective,card_erase_of_mem haD] at hc'
  change 3*D.card < _
  omega

set_option maxRecDepth 4000 in
theorem sharp {g : Perm A} (hn : 30 ≤ Fintype.card A) (hpr : IsPreprimitive G A) (hf : f ∈ G) (hcy : f.IsCycle)
    (hl : f.support.card + 1 = Fintype.card A) (hg : g ∈ G) (hne : g ≠ 1)
    (hd : 4*g.support.card ≤ Fintype.card A + 2)
    (hmul : 3 ∣ g.support.card → 4*g.support.card+2 ≤ Fintype.card A) :
    alternatingGroup A ≤ G := by
  by_cases hs : 7 ≤ g.support.card
  · obtain ⟨v,hv,hv',hv''⟩ := shrink hpr hf hcy hl hg hne hs hd hmul
    exact sharp (g := v) hn hpr hf hcy hl hv hv' (by omega) (by omega)
  apply SunPair.small hpr hf hcy hl hg hne
  have h := two_le_card_support_of_ne_one hne
  have hb := Nat.mul_le_mul (show g.support.card - 1 ≤ 5 by omega)
    (show g.support.card - 1 ≤ 5 by omega)
  omega
termination_by g.support.card
decreasing_by exact hv''
end SunLinear
namespace SunLinear
open OeisA217785 Polynomial MulAction
open scoped Classical

set_option maxRecDepth 4000 in
theorem cycle {n : ℕ} (hn22 : 22 ≤ n) (h8 : 8 ∣ n+2) (hp : (n+1).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (toPermHom f.Gal A).range
    Irreducible f → IsPreprimitive G A →
    (∃ g ∈ G, g ≠ 1 ∧ 4*g.support.card ≤ n+2 ∧
      (3 ∣ g.support.card → 4*g.support.card+2 ≤ n)) →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f A G hi hpr hs
  obtain ⟨g,hg,hn,hg',h3⟩ := hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  obtain ⟨q,hq,hcy,hcard⟩ :=
    SunNewton.neighbor_cycle (n := n) hp (by omega) (Or.inl (dvd_refl _))
  have halt : alternatingGroup A ≤ G := by
    by_cases h30 : 30 ≤ n
    · exact sharp (by omega) hpr hq hcy (by omega) hg hn (by omega) (by omega)
    apply SunPair.small hpr hq hcy (by omega) hg hn
    have hs : g.support.card ≤ 5 := by omega
    have hle := Nat.mul_le_mul (show g.support.card-1 ≤ 4 by omega)
      (show g.support.card-1 ≤ 4 by omega)
    omega
  have hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
    rintro ⟨k,_,he⟩
    rw [mul_assoc] at he
    omega
  have ho := SunEarlier.sign_obstruction (by omega : 1 ≤ n) (even_iff_two_dvd.mpr (by omega)) hx
  obtain ⟨v,hv,hv'⟩ := SunCycles.full_cycle halt (by omega) (fun _ => ho)
  exact SunCycles.lift_cycle hv hv'
end SunLinear
namespace SunLinear
open Polynomial OeisA217785 MulAction
open scoped Classical
open SunFamilies

set_option maxRecDepth 4000 in
def Pure : Prop :=
  ∀ n a : ℕ, 5 ≤ a → a.Prime → n+2 = 2^a → (n+1).Prime →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (toPermHom f.Gal A).range
    Irreducible f → IsPreprimitive G A →
    ∃ g ∈ G, g ≠ 1 ∧ 4*g.support.card ≤ n+2

set_option maxRecDepth 4000 in
def Mixed : Prop :=
  ∀ n a b : ℕ, 3 ≤ a → 0 < b → a.Coprime b → n+2 = 2^a*3^b → (n+1).Prime →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (toPermHom f.Gal A).range
    Irreducible f → IsPreprimitive G A →
    ∃ g ∈ G, g ≠ 1 ∧ 4*g.support.card < n+2

set_option maxRecDepth 4000 in
theorem pure (hs : Pure) (n a : ℕ) (ha : 5 ≤ a) (hpa : a.Prime)
    (he : n+2 = 2^a) (hp : (n+1).Prime) : Cycle n := by
  have hd : 32 ∣ n+2 := he.symm ▸ (pow_dvd_pow 2 ha)
  have hn := Nat.le_of_dvd (by omega : 0 < n+2) hd
  have hi := SunJones.prime_irr (by omega) hp
  have hpr := SunFull.first_primitive hp (by omega) (dvd_refl _) hi
  obtain ⟨g,hg,hne,hb⟩ := hs n a ha hpa he hp hi hpr
  refine cycle (by omega) (by omega) hp hi hpr ⟨g,hg,hne,hb,?_⟩
  intro h3
  by_contra! h
  have heq : n+2 = 4*g.support.card := by omega
  have hpow : 3 ∣ 2^a := he ▸ (heq.symm ▸ dvd_mul_of_dvd_right h3 4)
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hpow)

set_option maxRecDepth 4000 in
theorem mixed (hs : Mixed) (n a b : ℕ) (ha : 3 ≤ a) (hb : 0 < b) (hcop : a.Coprime b)
    (he : n+2 = 2^a*3^b) (hp : (n+1).Prime) : Cycle n := by
  have hd : 24 ∣ n+2 := by
    rw [he]
    exact mul_dvd_mul (pow_dvd_pow 2 ha) (dvd_pow_self 3 hb.ne')
  have hn := Nat.le_of_dvd (by omega : 0 < n+2) hd
  have hi := SunJones.prime_irr (by omega) hp
  have hpr := SunFull.first_primitive hp (by omega) (dvd_refl _) hi
  obtain ⟨g,hg,hne,hg'⟩ := hs n a b ha hb hcop he hp hi hpr
  exact cycle (by omega) (by omega) hp hi hpr ⟨g,hg,hne,by omega,by omega⟩

set_option maxRecDepth 4000 in
def Support : Prop := Pure ∧ Mixed

set_option maxRecDepth 4000 in
theorem last (hs : Support) (n a b : ℕ) (ha : 3 ≤ a) (he : n+2 = 2^a*3^b)
    (hp : (n+1).Prime) (hc : (b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b)) :
    Cycle n := by
  rcases hc with ⟨rfl,hpa⟩ | ⟨hb,hcop⟩
  · rw [pow_zero,mul_one] at he
    by_cases h5 : 5 ≤ a
    · exact pure hs.1 n a h5 hpa he hp
    have h3 : a = 3 := by
      have h4 : a ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hpa
      omega
    subst a
    rw [show n = 6 by norm_num at he;omega]
    exact SunFrob.six
  exact mixed hs.2 n a b ha hb hcop he hp
end SunLinear
end

/- Numeric -/
section
namespace SunGap
open Real

set_option maxRecDepth 4000 in
lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + x / y - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith

set_option maxRecDepth 4000 in
lemma log5 : 1.607 < log 5 ∧ log 5 < 1.613 := by
  have h1 := tangent (x := (2:ℝ)^4/3) (y := 5) (by positivity) (by norm_num)
  have h2 := tangent (x := 5) (y := (2:ℝ)^4/3) (by positivity) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

set_option maxRecDepth 4000 in
lemma log7 : 1.94 < log 7 ∧ log 7 < 1.948 := by
  have h1 := tangent (x := (3:ℝ)^3/2^2) (y := 7) (by positivity) (by norm_num)
  have h2 := tangent (x := 7) (y := (3:ℝ)^3/2^2) (by positivity) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

set_option maxRecDepth 4000 in
lemma log11 : 2.39 < log 11 := by
  have h := tangent (x := (3:ℝ)^4/2^3) (y := 11) (by positivity) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9,log_three_gt_d9]

set_option maxRecDepth 4000 in
lemma log10 : 2.30 < log 10 ∧ log 10 < 2.31 := by
  rw [show (10:ℝ)=2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log5.1,log5.2]

set_option maxRecDepth 4000 in
lemma logbig {N : ℝ} (hN : 10000 ≤ N) :
    9.2 < log N ∧ log (N+1) ≤ log N + 0.0001 ∧ 2*log (N+1) ≤ 0.0021*N ∧
    log (2*N+1) ≤ log N + 0.70 := by
  have h : 0 < N := by linarith
  have h10 := Real.log_le_log (by norm_num : (0:ℝ) < 10^4) (by linarith : (10:ℝ)^4 ≤ N)
  rw [Real.log_pow] at h10
  norm_num at h10
  have ht := tangent (y := 10000) (x := N+1) (by positivity) (by norm_num)
  rw [show (10000:ℝ)=10^4 by norm_num,Real.log_pow] at ht
  norm_num at ht
  have ht' := tangent (y := N) (x := N+1) (by positivity) h
  have h2 := tangent (y := 2*N) (x := 2*N+1) (by positivity) (by positivity)
  rw [Real.log_mul (by norm_num) h.ne'] at h2
  refine ⟨by linarith [log10.1],?_,by linarith [log10.2],?_⟩
  · have : (N+1)/N ≤ 1.0001 := (div_le_iff₀ h).mpr (by linarith)
    linarith
  · have : (2*N+1)/(2*N) ≤ 1.0001 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [log_two_lt_d9]
end SunGap
end

/- Compare -/
section
namespace SunGap
open Real
variable {t x u r : ℝ}

set_option maxRecDepth 4000 in
noncomputable def G (t x : ℝ) := x*(t-log x-(t+0.70)*x)

set_option maxRecDepth 4000 in
lemma wide (ht : 9.2 ≤ t) (hx : 0.36 ≤ x) (hx' : x ≤ 0.5) :
    1.45 + 0.1*t < G t x := by
  have hx0 : 0 < x := by linarith
  have h := tangent hx0 (by norm_num : (0:ℝ)<1/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
  have hl : log x ≤ 2*x-1.69 := by linarith [log_two_gt_d9]
  have hp : 0 ≤ x*(1-x)-0.1 := by nlinarith
  unfold G
  linarith only [mul_le_mul_of_nonneg_left hl hx0.le, mul_nonneg (sub_nonneg.mpr ht) hp,
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'),hx,hx']

set_option maxRecDepth 4000 in
lemma narrow (hx : 0 < x) (t : ℝ) :
    (t+0.70)*x*(1-x)+1.68*x-4*x^2 ≤ G t x := by
  have h := tangent hx (by norm_num : (0:ℝ)<1/2^2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_pow] at h
  norm_num at h
  have hl : log x ≤ 4*x-2.38 := by linarith [log_two_gt_d9]
  unfold G
  linarith only [mul_le_mul_of_nonneg_left hl hx.le]

set_option maxRecDepth 4000 in
lemma substantial (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.36)
    (hu : 2.39 ≤ (t+0.70)*x) :
    1.50 + 0.2*((t+0.70)*x) < G t x := by
  have hl := narrow hx t
  by_cases h : x ≤ 0.24
  · have hp := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 0.8-x)
    linarith only [hl,hp,mul_nonneg hx.le (sub_nonneg.mpr h),h]
  have h' : 9.9*x ≤ (t+0.70)*x := by nlinarith
  have hp := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 0.8-x)
  linarith only [hl,hp,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hx'),hx',h]

set_option maxRecDepth 4000 in
lemma medium (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.36)
    (hu : 1.94 ≤ (t+0.70)*x) : 1.66 < G t x := by
  have hl := narrow hx t
  by_cases h : x ≤ 0.19
  · have hp := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1-x)
    linarith only [hl,hp,mul_nonneg hx.le (sub_nonneg.mpr h),h]
  have h' : 9.9*x ≤ (t+0.70)*x := by nlinarith
  have hp := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 1-x)
  linarith only [hl,hp,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hx'),hx',h]

set_option maxRecDepth 4000 in
lemma modest (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.36)
    (hu : 1.60 ≤ (t+0.70)*x) : 1.26 < G t x := by
  have hl := narrow hx t
  by_cases h : x ≤ 0.16
  · have hp := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1-x)
    linarith only [hl,hp,mul_nonneg hx.le (sub_nonneg.mpr h),h,hx]
  have h' : 9.9*x ≤ (t+0.70)*x := by nlinarith
  have hp := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 1-x)
  linarith only [hl,hp,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hx'),hx',h]

set_option maxRecDepth 4000 in
lemma incompatible {A : ℕ} (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.5)
    (ha : 5 ≤ A) (hu : log A ≤ (t+0.70)*x)
    (hl : G t x ≤ r+0.0021) (hr : r ≤ 1.44+0.1*(t+0.0001))
    (hr' : r ≤ 1.44+0.1*(2*log A+0.51))
    (h6 : A ≤ 6 → r ≤ 1.25) (h10 : A ≤ 10 → r ≤ 1.65) : False := by
  rcases le_total 0.36 x with h|h
  · linarith [wide ht h hx']
  by_cases hh : A ≤ 6
  · have hm := Real.log_le_log (by norm_num : (0:ℝ) < 5) (by exact_mod_cast ha : (5:ℝ) ≤ A)
    linarith [modest ht hx h (by linarith [log5.1]),h6 hh]
  by_cases hs : A ≤ 10
  · have hm := Real.log_le_log (by norm_num : (0:ℝ) < 7)
      (by exact_mod_cast (by omega : 7 ≤ A) : (7:ℝ) ≤ A)
    linarith [medium ht hx h (by linarith [log7.1]),h10 hs]
  have hm := Real.log_le_log (by norm_num : (0:ℝ) < 11)
    (by exact_mod_cast (by omega : 11 ≤ A) : (11:ℝ) ≤ A)
  linarith [substantial ht hx h (by linarith [log11])]
end SunGap
end

/- Cost -/
section
namespace SunGap
open Real Finset
variable {R p : ℕ}

set_option maxRecDepth 4000 in
noncomputable def price (p : ℕ) : ℝ := log p / (p-1 : ℝ)

set_option maxRecDepth 4000 in
lemma price_bound (hp : Nat.Prime p) :
    price p ≤ 0.1*log p +
      (if p=2 then 0.625 else 0) + (if p=3 then 0.44 else 0) +
      (if p=5 then 0.242 else 0) + (if p=7 then 0.130 else 0) := by
  unfold price
  by_cases h : p < 11
  · have he : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
      interval_cases p <;> first | omega | norm_num at hp
    rcases he with rfl|rfl|rfl|rfl <;> norm_num <;>
      linarith [log_two_lt_d9,log_three_lt_d9,log5.2,log7.2]
  have h11 : (11:ℝ) ≤ p := by exact_mod_cast (by omega : 11 ≤ p)
  rw [if_neg (by omega : p≠2),if_neg (by omega : p≠3),if_neg (by omega : p≠5),
    if_neg (by omega : p≠7),add_zero,add_zero,add_zero,add_zero,div_le_iff₀ (by linarith)]
  nlinarith [log_nonneg (by linarith : (1:ℝ) ≤ p)]

set_option maxRecDepth 4000 in
lemma price_tiny (hp : Nat.Prime p) :
    price p ≤ 0.405 + (if p=2 then 0.289 else 0) + (if p=3 then 0.145 else 0) := by
  unfold price
  by_cases h : p < 5
  · have he : p=2 ∨ p=3 := by interval_cases p <;> first | omega | norm_num at hp
    rcases he with rfl|rfl <;> norm_num <;> linarith [log_two_lt_d9,log_three_lt_d9]
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast (by omega : 5 ≤ p)
  rw [if_neg (by omega : p≠2),if_neg (by omega : p≠3),add_zero,add_zero,div_le_iff₀ (by linarith)]
  linarith [tangent (by linarith : 0 < (p:ℝ)) (by norm_num : (0:ℝ) < 5),log5.2]

set_option maxRecDepth 4000 in
lemma single (s : Finset ℕ) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ p ∈ s, if p=k then c else 0) ≤ c := by
  rw [sum_ite_eq']
  split <;> first | assumption | simp

set_option maxRecDepth 4000 in
lemma prices (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, price p) ≤ 1.44+0.1*log (∏ p ∈ s, p : ℕ) := by
  have h := sum_le_sum (s := s) (fun p h => price_bound (hp p h))
  simp only [sum_add_distrib,← mul_sum] at h
  rw [Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero)]
  linarith only [h,single s 2 (by norm_num : (0:ℝ) ≤ 0.625),
    single s 3 (by norm_num : (0:ℝ) ≤ 0.44),single s 5 (by norm_num : (0:ℝ) ≤ 0.242),
    single s 7 (by norm_num : (0:ℝ) ≤ 0.130)]

set_option maxRecDepth 4000 in
lemma tiny (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, price p) ≤ 0.405*s.card+0.434 := by
  have h := sum_le_sum (s := s) (fun p h => price_tiny (hp p h))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  linarith only [h,single s 2 (by norm_num : (0:ℝ) ≤ 0.289),
    single s 3 (by norm_num : (0:ℝ) ≤ 0.145)]

set_option maxRecDepth 4000 in
lemma sum_cost {N : ℕ} (h : ∀ p ∈ R.primeFactors, R.factorization p * (p-1) ≤ N) :
    log R ≤ (∑ p ∈ R.primeFactors, price p) * N := by
  rw [log_nat_eq_sum_factorization,Finsupp.sum,Finset.sum_mul]
  refine sum_le_sum fun p hp => ?_
  have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
  have hh : (R.factorization p : ℝ) * ((p:ℝ)-1) ≤ N := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ p)]
    exact_mod_cast h p hp
  have h2' : (2:ℝ) ≤ p := by exact_mod_cast h2
  rw [price,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left hh (log_nonneg (by linarith : 1 ≤ (p:ℝ)))]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma counts {q : ℕ} (hq : q < 210) :
    q.primeFactors.card ≤ 3 ∧ (q < 30 → q.primeFactors.card ≤ 2) := by
  have h : ∀ i : Fin 210, i.val.primeFactors.card ≤ 3 ∧
      (i.val < 30 → i.val.primeFactors.card ≤ 2) := by decide +kernel
  exact h ⟨q,hq⟩
end SunGap
end

/- Radical -/
section
namespace SunGap
open Finset Real
variable {A B M R W : ℕ}

set_option maxRecDepth 4000 in
def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

set_option maxRecDepth 4000 in
lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

set_option maxRecDepth 4000 in
lemma rad_set (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors h

set_option maxRecDepth 4000 in
lemma dvd_rad {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) : p ∣ rad n :=
  dvd_prod_of_mem (fun p => p) (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)

set_option maxRecDepth 4000 in
lemma rad_square (hw : 0 < W) (hsq : ∀ p ∈ R.primeFactors, p^2 ∣ W) :
    rad R ^ 2 ∣ W := by
  have hrad : Squarefree (rad R) := by
    refine squarefree_prod_of_pairwise_isCoprime ?_ (fun p h => (Nat.prime_of_mem_primeFactors h).squarefree)
    intro p hp q hq hne
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  have hpos := rad_pos R
  rw [Nat.factorization_le_iff_dvd (by positivity : rad R ^ 2 ≠ 0) hw.ne' |>.symm]
  rw [Nat.factorization_pow]
  intro p
  simp only [Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hp : p ∈ R.primeFactors
  · have hg := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hw.ne').mp (hsq p hp)
    have := hrad.natFactorization_le_one p
    omega
  have hz : (rad R).factorization p = 0 := by
    by_contra hh
    have h : p ∈ (rad R).primeFactors := Finsupp.mem_support_iff.mpr hh
    exact hp (rad_set _ ▸ h)
  simp [hz]

set_option maxRecDepth 4000 in
lemma two_bounds (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (hsq : ∀ p ∈ R.primeFactors, p^2 ∣ A*B*M) :
    rad R ^ 2 ≤ A*B*M ∧ rad R ^ 2 ≤ A*(rad B*rad M)^2 ∧
    (Squarefree A → rad R ≤ rad B*rad M) := by
  have h (p : ℕ) (hp : p ∈ R.primeFactors) : p^2 ∣ A ∨ p ∣ rad B*rad M := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases hd : p ∣ B*M
    · right
      rcases hpr.dvd_mul.mp hd with h|h
      · exact dvd_mul_of_dvd_left (dvd_rad hpr hb h) _
      exact dvd_mul_of_dvd_right (dvd_rad hpr hm h) _
    have hh := hsq p hp
    rw [mul_assoc] at hh
    exact Or.inl (((hpr.coprime_iff_not_dvd.mpr hd).pow_left 2).dvd_of_dvd_mul_right hh)
  have hbp := rad_pos B
  have hmp := rad_pos M
  refine ⟨Nat.le_of_dvd (by positivity) (rad_square (by positivity) hsq),
    Nat.le_of_dvd (by positivity) (rad_square (by positivity) ?_),?_⟩
  · intro p hp
    rcases h p hp with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _
  intro hs
  apply Nat.le_of_dvd (by positivity)
  refine prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
  intro p hp
  exact (h p hp).resolve_left fun hd => (Nat.squarefree_iff_prime_squarefree.mp hs p
    (Nat.prime_of_mem_primeFactors hp)) (by rwa [← sq])

set_option maxRecDepth 4000 in
lemma four (ha : 3 ≤ A) (hb : 3 ≤ B) (hm : 3 ≤ M) (hab : A.Coprime B)
    (ham : A.Coprime M) (hbm : B.Coprime M)
    (hr : ((rad B*rad M : ℕ) : ℝ) ≤ 2.25*A*log A) : 5 ≤ A := by
  let p := B.minFac
  let q := M.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hp' : p ∣ B := Nat.minFac_dvd _
  have hq' : q ∣ M := Nat.minFac_dvd _
  have hne := (Nat.coprime_primes hp hq).mp ((hbm.coprime_dvd_left hp').coprime_dvd_right hq')
  have hpr := Nat.le_of_dvd (rad_pos B) (dvd_rad hp (by omega) hp')
  have hqr := Nat.le_of_dvd (rad_pos M) (dvd_rad hq (by omega) hq')
  have ht : ((p*q:ℕ):ℝ) ≤ 2.25*A*log A := le_trans (by exact_mod_cast Nat.mul_le_mul hpr hqr) hr
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpA := hp.coprime_iff_not_dvd.mp (hab.coprime_dvd_right hp').symm
  have hqA := hq.coprime_iff_not_dvd.mp (ham.coprime_dvd_right hq').symm
  by_contra! h
  have ht' (k : ℕ) (hk : 2.25*A*log A < k) : p*q < k := by exact_mod_cast lt_of_le_of_lt ht hk
  rcases (by omega : A=3 ∨ A=4) with rfl|rfl
  · have hl := ht' 10 (by norm_num;linarith [log_three_lt_d9])
    have f (r : ℕ) (h : r.Prime) (hd : ¬ r ∣ 3) : r = 2 ∨ 5 ≤ r := by
      by_cases he : r ≤ 4
      · interval_cases r <;> first | omega | (exfalso; revert h; decide)
      omega
    rcases f p hp hpA with hP|hP <;> rcases f q hq hqA with hQ|hQ <;> first | omega | nlinarith
  have hl := ht' 15 (by
    norm_num
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9])
  have f (r : ℕ) (h : r.Prime) (hd : ¬ r ∣ 4) : r = 3 ∨ 5 ≤ r := by
    by_cases he : r ≤ 4
    · interval_cases r <;> first | omega | (exfalso; revert h; decide)
    omega
  rcases f p hp hpA with hP|hP <;> rcases f q hq hqA with hQ|hQ <;> first | omega | nlinarith
end SunGap
end

/- Budget -/
section
namespace SunGap
open Real Finset
variable {A B M N R : ℕ}

set_option maxRecDepth 4000 in
lemma logQ {V : ℕ} (hA : 5 ≤ A) (hV : 0 < V)
    (ht : (V:ℝ) ≤ 2.25*A*log A) (h : rad R ^ 2 ≤ A*V^2) :
    log (rad R) ≤ 2*log A + 0.51 := by
  have hA' : 0 < (A:ℝ) := by positivity
  have hpos : 0 < log A := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hq : 0 < (rad R : ℝ) := by exact_mod_cast rad_pos R
  have hh := Real.log_le_log (sq_pos_of_pos hq) (by exact_mod_cast h :
    (rad R : ℝ)^2 ≤ (A:ℝ)*V^2)
  rw [Real.log_pow, Real.log_mul hA'.ne' (by positivity), Real.log_pow] at hh
  norm_num at hh
  have hV' := Real.log_le_log (by positivity) ht
  rw [Real.log_mul (by positivity) hpos.ne',Real.log_mul (by norm_num) hA'.ne'] at hV'
  have h225 : log 2.25 = 2*log 3 - 2*log 2 := by
    rw [show (2.25:ℝ) = 3^2/2^2 by norm_num,Real.log_div (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow]
    norm_num
  linarith [tangent hpos (by norm_num : (0:ℝ) < 2),log_three_lt_d9,log_two_gt_d9]

set_option maxRecDepth 4000 in
lemma smallQ {V : ℕ} (hA : 5 ≤ A)
    (ht : (V:ℝ) ≤ 2.25*A*log A) (h : rad R ^ 2 ≤ A*V^2)
    (hs : Squarefree A → rad R ≤ V) :
    (A ≤ 6 → rad R < 30) ∧ (A ≤ 10 → rad R < 210) := by
  constructor
  · intro ha
    have hv : (V:ℝ) < 30 := by
      have hh : log A ≤ 2 := by
        have hle := Real.log_le_log (by positivity : 0 < (A:ℝ)) (by exact_mod_cast ha : (A:ℝ) ≤ 6)
        rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at hle
        linarith [log_two_lt_d9,log_three_lt_d9]
      have ha' : (A:ℝ) ≤ 6 := by exact_mod_cast ha
      nlinarith
    exact lt_of_le_of_lt (hs (by interval_cases A <;> (rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide)];decide +kernel))) (by exact_mod_cast hv)
  intro ha
  have hh := Real.log_le_log (by positivity : 0 < (A:ℝ)) (by exact_mod_cast ha : (A:ℝ) ≤ 10)
  have ha' : (A:ℝ) ≤ 10 := by exact_mod_cast ha
  have hv : V ≤ 52 := by
    have : (V:ℝ) < 53 := by nlinarith [log10.2]
    exact Nat.le_of_lt_succ (by exact_mod_cast this : V < 53)
  have hh' := h.trans (Nat.mul_le_mul ha (Nat.pow_le_pow_left hv 2))
  nlinarith

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma budget (hn : 10000 ≤ N) (ha : 3 ≤ A) (hb : 3 ≤ B) (hab : A.Coprime B) (he : A*B=N)
    (hm : M=N+1)
    (ht : ((rad B*rad M : ℕ) : ℝ) ≤ 2.25*A*log A)
    (hsq : ∀ p ∈ R.primeFactors, p^2 ∣ N*M)
    (hv : ∀ p ∈ R.primeFactors, R.factorization p * (p-1) ≤ N)
    (x : ℝ) (hx : 0 < x) (hx' : x ≤ 0.5) (hu : log A ≤ (log N+0.70)*x)
    (hl : G (log N) x * N ≤ log R + 2*log M) : False := by
  have hN : 0 < N := by omega
  have hp : (0:ℝ) < N := by positivity
  have hm' : 3 ≤ M := by omega
  have hco : N.Coprime M := by rw [hm];exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have ham := hco.coprime_dvd_left (show A ∣ N by rw [← he];exact dvd_mul_right _ _)
  have hbm := hco.coprime_dvd_left (show B ∣ N by rw [← he];exact dvd_mul_left _ _)
  have h5 := four ha hb hm' hab ham hbm ht
  obtain ⟨h1,h2,h3⟩ := two_bounds (R := R) (by omega : 0 < A) (by omega : 0 < B)
    (by omega : 0 < M) (by rw [he];exact hsq)
  rw [he] at h1
  have hs := smallQ h5 ht h2 h3
  have hq := logQ h5 (Nat.mul_pos (rad_pos _) (rad_pos _)) ht h2
  have hq' : rad R ≤ M := by nlinarith
  have hlog := Real.log_le_log (by exact_mod_cast rad_pos R : (0:ℝ) < rad R)
    (by exact_mod_cast hq' : (rad R:ℝ) ≤ M)
  have hfc := fun p (h : p ∈ R.primeFactors) => Nat.prime_of_mem_primeFactors h
  have hcost := prices _ hfc
  have htiny := tiny _ hfc
  change _ ≤ 1.44+0.1*log (rad R) at hcost
  obtain ⟨ht0,hM,hM',_⟩ := logbig (by exact_mod_cast hn : (10000:ℝ) ≤ N)
  have hM0 : log (M:ℝ) = log ((N:ℝ)+1) := by rw [hm,Nat.cast_add,Nat.cast_one]
  rw [← hM0] at hM hM'
  refine incompatible (r := ∑ p ∈ R.primeFactors, price p) ht0.le hx hx' h5 hu ?_ ?_ ?_ ?_ ?_
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hl,hM',sum_cost hv]
  · linarith only [hcost,hlog,hM]
  · linarith only [hcost,hq]
  · intro h
    have hc := (counts (hs.2 (by omega))).2 (hs.1 h)
    rw [rad_set] at hc
    have hh : (R.primeFactors.card:ℝ) ≤ 2 := by exact_mod_cast hc
    linarith
  intro h
  have hc := (counts (hs.2 h)).1
  rw [rad_set] at hc
  have hh : (R.primeFactors.card:ℝ) ≤ 3 := by exact_mod_cast hc
  linarith
end SunGap
end

/- Column -/
section
namespace SunGap
open Matrix Real Finset
open scoped ComplexOrder
variable {d : ℕ}

set_option maxRecDepth 4000 in
lemma mean (hd : 0 < d) (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i)
    (ht : ∑ i, f i ≤ (d:ℝ)^2) : ∏ i, f i ≤ (d:ℝ)^d := by
  have hd' : (0:ℝ) < d := by positivity
  have hi (i : Fin d) : f i ≤ exp (f i / d - 1)*d := by
    rw [← div_le_iff₀ hd']
    linarith [add_one_le_exp (f i / d - 1)]
  calc
    _ ≤ ∏ i : Fin d, exp (f i / d - 1)*d :=
      prod_le_prod₀ (fun i _ => hf i) (fun i _ => hi i)
    _ = exp ((∑ i, f i) / d - d)*d^d := by
      rw [prod_mul_distrib,← exp_sum,sum_sub_distrib,← sum_div,sum_const,prod_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one]
    _ ≤ (d:ℝ)^d := by
      have ht' : (∑ i, f i) / d ≤ (d:ℝ) := (div_le_iff₀ hd').mpr (by rwa [← sq])
      exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by linarith))

set_option maxRecDepth 4000 in
lemma column (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℂ) (hv : ∀ i j, ‖V i j‖ ≤ 1) :
    ‖V.det‖ ^ 2 ≤ (d:ℝ)^d := by
  have h := posSemidef_conjTranspose_mul_self V
  let f := h.isHermitian.eigenvalues
  have he : ‖V.det‖^2 = ∏ i, f i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod,Complex.ofReal_pow,← Complex.conj_mul']
    have hd := h.isHermitian.det_eq_prod_eigenvalues
    rw [det_mul,det_conjTranspose] at hd
    exact hd
  rw [he]
  apply mean hd f h.eigenvalues_nonneg
  have ht : ∑ i, f i = ∑ i, ∑ j, ‖V j i‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul']
    have ht := h.isHermitian.trace_eq_sum_eigenvalues
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply] at ht
    exact ht.symm
  rw [ht]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (1:ℝ) := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        pow_le_one₀ (norm_nonneg _) (hv j i)
    _ = _ := by simp [sq]

set_option maxRecDepth 4000 in
lemma disk (hd : 0 < d) (v : Fin d → ℂ) {t : ℝ} (ht : 0 < t)
    (hv : ∀ i, ‖v i‖ ≤ t) : ‖(vandermonde v).det‖ ^ 2 ≤ (d:ℝ)^d * t^(d*(d-1)) := by
  let u (i) := v i / (t:ℂ)
  have he : vandermonde v = vandermonde u * diagonal (fun j : Fin d => (t:ℂ)^j.val) := by
    ext i j
    rw [mul_diagonal,vandermonde_apply,vandermonde_apply,← mul_pow]
    unfold u
    rw [div_mul_cancel₀ _ (by exact_mod_cast ht.ne')]
  have hu (i j) : ‖vandermonde u i j‖ ≤ 1 := by
    rw [vandermonde_apply,norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_one ht]
    exact hv i
  rw [he,det_mul,det_diagonal,prod_pow_eq_pow_sum,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht,mul_pow,← pow_mul,← sum_range_id_mul_two]
  rw [← Finset.sum_range (f := fun k => k)]
  exact mul_le_mul_of_nonneg_right (column hd _ hu) (by positivity)
end SunGap
end

/- Energy -/
section
namespace SunGap
open Real Matrix
variable {d N M A R : ℕ}

set_option maxRecDepth 4000 in
noncomputable def radius (N : ℕ) := exp ((log N + 0.70) / N)

set_option maxRecDepth 4000 in
lemma bound_root (hn : 10000 ≤ N) (z : ℂ)
    (hz : z^(N+1) = ((N:ℂ)+1)*z - N) : ‖z‖ ≤ radius N := by
  have hp : (0:ℝ)<N := by positivity
  obtain ⟨ht,_,_,hl⟩ := logbig (by exact_mod_cast hn : (10000:ℝ) ≤ N)
  by_cases h : ‖z‖ ≤ 1
  · exact h.trans (one_le_exp_iff.mpr (div_nonneg (by linarith) hp.le))
  have hz' := norm_sub_le (((N:ℂ)+1)*z) (N:ℂ)
  rw [← hz,norm_pow,pow_succ,norm_mul,show (N:ℂ)+1=((N+1:ℕ):ℂ) by push_cast;rfl,
    Complex.norm_natCast,Complex.norm_natCast,Nat.cast_add,Nat.cast_one] at hz'
  have hu : ‖z‖^N ≤ 2*N+1 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < ‖z‖)
    nlinarith
  apply le_of_not_gt
  intro hg
  have hh := pow_lt_pow_left₀ hg (le_of_lt (exp_pos _)) (by omega : N≠0)
  unfold radius at hh
  rw [← exp_nat_mul,mul_div_cancel₀ _ hp.ne'] at hh
  exact (not_lt_of_ge (exp_le_exp.mpr hl)) (by rw [exp_log (by positivity)];exact hh.trans_le hu)

set_option maxRecDepth 4000 in
lemma log_radius : log (radius N) = (log N+0.70)/N := log_exp _

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma energy (hn : 0 < N) (hm : M=N+1) (ha : 0 < A) (hd : 0 < d) (hr : 0 < R)
    (hu : (A:ℝ) ≤ radius N ^ d)
    (h : ((M:ℝ)*N)^d ≤ (A:ℝ)*((M:ℝ)*N)*R*((d:ℝ)^d * radius N ^ (d*(d-1)))) :
    log A ≤ (log N+0.70)*((d:ℝ)/N) ∧
    G (log N) ((d:ℝ)/N) * N ≤ log R + 2*log M := by
  have hmp : 0 < M := by omega
  have hp : (0:ℝ)<N := by positivity
  have ht : 0 < radius N := exp_pos _
  have hlu := log_le_log (by positivity) hu
  rw [log_pow,log_radius] at hlu
  refine ⟨by convert hlu using 1;ring,?_⟩
  have hl := log_le_log (by positivity) h
  rw [log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_radius,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_one] at hl
  have hnm := log_le_log hp (by exact_mod_cast (by omega : N ≤ M) : (N:ℝ) ≤ M)
  have hG : G (log N) ((d:ℝ)/N) * N =
      d*(2*log N - log d - d*((log N+0.70)/N)) := by
    unfold G
    rw [log_div (by positivity) hp.ne']
    field_simp
    ring
  rw [hG]
  linarith only [hlu,hl,hnm,mul_le_mul_of_nonneg_left hnm (Nat.cast_nonneg (α := ℝ) d)]

set_option maxRecDepth 4000 in
lemma tighter (n : ℕ) (hn : 10000 ≤ n+1) :
    (1.25:ℝ)⁻¹^(n+1)*(2*(n:ℝ)+3) ≤ 1 := by
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  suffices he : ∀ k : ℕ, 30 ≤ k → 2*(k:ℝ)+3 ≤ (1.25:ℝ)^(k+1) from he n (by omega)
  intro k hk
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have h30 : (30:ℝ) ≤ k := by exact_mod_cast h
    rw [pow_succ]
    push_cast
    linarith
end SunGap
end

/- Cross -/
section
namespace SunGap
open NumberField Finset MulAction
open scoped Classical
variable {L I : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype I] [MulAction Gal(L/ℚ) I] {s : Finset I} {x : I → 𝓞 L}

set_option maxRecDepth 4000 in
noncomputable def cross {R : Type} [CommRing R] (x : I → R) (s : Finset I) :=
  ∏ i ∈ s, ∏ j ∈ sᶜ, (x i-x j)

set_option maxRecDepth 4000 in
def Stable (L : Type) [Field L] [NumberField L] [MulAction Gal(L/ℚ) I] (s : Finset I) :=
  ∀ (σ : Gal(L/ℚ)) i, σ • i ∈ s ↔ i ∈ s

omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma Stable.compl (hs : Stable L s) : Stable L sᶜ := by
  intro σ i
  rw [mem_compl,mem_compl,hs]

omit [Fintype I] in
set_option maxRecDepth 4000 in
lemma integer (hs : Stable L s) (he : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i) :
    ∃ z : ℤ, ∏ i ∈ s, x i = (z : 𝓞 L) := by
  let : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  have h (σ : Gal(L/ℚ)) : σ • ∏ i ∈ s, x i = ∏ i ∈ s, x i := by
    rw [smul_prod']
    exact prod_equiv (toPerm σ) (fun i => (hs σ i).symm) (fun i _ => (he σ i).symm)
  obtain ⟨z,hz⟩ := Algebra.IsInvariant.isInvariant (A := ℤ) _ h
  exact ⟨z,by rw [← hz];simp⟩

set_option maxRecDepth 4000 in
lemma resultant (hs : Stable L s) (he : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i) :
    ∃ z : ℤ, cross x s = (z : 𝓞 L) := by
  apply integer hs (x := fun i => ∏ j ∈ sᶜ, (x i-x j))
  intro σ i
  rw [smul_prod']
  symm
  exact prod_equiv (toPerm σ) (fun j => (hs.compl σ j).symm)
    (fun j _ => by change σ • (x i-x j) = x (σ • i)-x (σ • j);rw [he,he,smul_sub])

omit [NumberField L] [IsGalois ℚ L] [MulAction Gal(L/ℚ) I] in
set_option maxRecDepth 4000 in
lemma cross_ne (hx : Function.Injective x) (s : Finset I) : cross x s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (hx.ne (by rintro rfl;exact mem_compl.mp hj hi))

set_option maxRecDepth 4000 in
lemma at_one {n : ℕ} (hs : Stable L s)
    (he : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L)) :
    ∃ z : ℤ, (∏ i ∈ s, (1-x i)) = (z:𝓞 L) ∧ z.natAbs ≤ (n+2)*(n+1) := by
  have h (σ : Gal(L/ℚ)) (i : I) : 1-x (σ • i) = σ • (1-x i) := by rw [he,smul_sub,smul_one]
  obtain ⟨z,hz⟩ := integer (x := fun i => 1-x i) hs h
  obtain ⟨w,hw⟩ := integer (x := fun i => 1-x i) hs.compl h
  rw [← prod_mul_prod_compl s,hz,hw] at ho
  have ht : 2*(z*w) = ((n+1 : ℕ) : ℤ)*((n+2 : ℕ) : ℤ) := by exact_mod_cast ho
  refine ⟨z,hz,Nat.le_of_dvd (by positivity) ?_⟩
  have hd : z ∣ ((n+1 : ℕ) : ℤ)*((n+2 : ℕ) : ℤ) := by
    rw [← ht];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [mul_comm]
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
end SunGap
end

/- Inner -/
section
namespace SunGap
open Finset Matrix
open scoped Classical
variable {I : Type} [Fintype I] {n d : ℕ} {s : Finset I}

omit [Fintype I] in
set_option maxRecDepth 4000 in
lemma internal (hc : s.card = d) (hd : 0 < d) {t : ℝ} (ht : 0 < t) (v : I → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ t) :
    ‖∏ i ∈ s, ∏ j ∈ s.erase i, (v i - v j)‖ ≤ (d:ℝ)^d*t^(d*(d-1)) := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hc)).symm
  let r (i : Fin d) := v (e i)
  have h : ∏ i : Fin d, ∏ j ∈ ({i}ᶜ : Finset (Fin d)), (r i-r j) =
       ∏ i ∈ s, ∏ j ∈ s.erase i, (v i-v j) := by
    refine prod_bij (fun i _ => (e i).val) (fun i _ => (e i).prop)
      (fun _ _ _ _ he => e.injective (Subtype.ext he)) ?_ ?_
    · intro i hi
      exact ⟨e.symm ⟨i,hi⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
    intro i _
    refine prod_bij (fun j _ => (e j).val) ?_
      (fun _ _ _ _ he => e.injective (Subtype.ext he)) ?_ (fun _ _ => rfl)
    · intro j hj
      have hne : j ≠ i := by simpa using hj
      exact mem_erase.mpr ⟨fun he => hne (e.injective (Subtype.ext he)),(e j).prop⟩
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have he : e.symm ⟨j,hj⟩ ≠ i := fun ht => hne (by rw [← ht,e.apply_symm_apply])
    exact ⟨_,by simpa using he,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hh := congrArg norm (SunSign.vandermonde_square r)
  rw [norm_pow,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,h] at hh
  rw [← hh]
  exact disk hd r ht (fun i => hv (e i))

set_option maxRecDepth 4000 in
lemma derivative_product (hc : Fintype.card I = n) (v : I → ℂ)
    (hx : Function.Injective v) (hu : ∀ i, v i ≠ 1)
    (hr : ∀ i, v i ^ (n+2) = (((n+1 : ℕ) : ℂ)+1)*v i - ((n+1 : ℕ) : ℂ))
    (s : Finset I) :
    (((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ))^s.card =
    ‖∏ i ∈ s, v i‖ * ‖∏ i ∈ s, (1-v i)‖ * ‖cross v s‖ *
    ‖∏ i ∈ s, ∏ j ∈ s.erase i, (v i-v j)‖ := by
  have ht (i : I) (hi : i ∈ s) :
      ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ) = ‖v i‖*‖1-v i‖ *
        ‖∏ j ∈ sᶜ, (v i-v j)‖ * ‖∏ j ∈ s.erase i, (v i-v j)‖ := by
    have h := congrArg norm (SunTower.identity hc v hx hu hr i)
    have hu' : univ.erase i = sᶜ ∪ s.erase i := by
      ext j
      by_cases hj : j = i
      · simp [hj,hi]
      by_cases h : j ∈ s <;> simp [hj,h]
    have hdis : Disjoint sᶜ (s.erase i) := disjoint_left.mpr (fun j hj h =>
      mem_compl.mp hj (mem_erase.mp h).2)
    rw [hu',prod_union hdis,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Nat.cast_mul,
      norm_sub_rev (v i) 1,← mul_assoc] at h
    exact h.symm
  unfold cross
  rw [← prod_const,norm_prod,norm_prod,norm_prod,norm_prod,← prod_mul_distrib,
    ← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl ht
end SunGap
end

/- Height -/
section
namespace SunGap
open NumberField Polynomial OeisA217785 Finset
open scoped Classical
variable {L I : Type} [Field L] [NumberField L]

set_option maxRecDepth 4000 in
lemma abs_cast (z : ℤ) : ‖(z:ℂ)‖ = (z.natAbs:ℝ) := by
  rw [Complex.norm_intCast,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

set_option maxRecDepth 4000 in
def emb (φ : L →ₐ[ℚ] ℂ) : 𝓞 L →+* ℂ :=
  φ.toRingHom.comp (algebraMap (𝓞 L) L)

set_option maxRecDepth 4000 in
lemma emb_inj (φ : L →ₐ[ℚ] ℂ) : Function.Injective (emb φ) :=
  φ.injective.comp RingOfIntegers.coe_injective

set_option maxRecDepth 4000 in
lemma height (φ : L →ₐ[ℚ] ℂ) {a : ℤ[X]} (ha : a ≠ 0) (hu : IsUnit (a.coeff 0))
    (s : Finset I) (hc : s.card = a.natDegree)
    (z : I → L) (hz : Function.Injective z)
    (h : ∀ i ∈ s, aeval (z i) (a.map (Int.castRingHom ℚ)) = 0)
    (x : I → 𝓞 L) (hxi : ∀ i, (x i : L) = (z i)⁻¹) :
    ‖∏ i ∈ s, emb φ (x i)‖ = (a.leadingCoeff.natAbs:ℝ) := by
  have he (i : I) (hi : i ∈ s) : aeval (z i) a = 0 := by
    have hh := h i hi
    rwa [aeval_def,eval₂_map,show (algebraMap ℚ L).comp (Int.castRingHom ℚ) =
      Int.castRingHom L by ext;simp] at hh
  let f := a.map (Int.castRingHom L)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr ha
  have hd : f.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hh : s.val.map z = f.roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Multiset.Nodup.map hz s.nodup)).mpr
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hu
      apply (mem_roots hf).mpr
      simpa [IsRoot.def,f,eval_map,aeval_def] using he i hi
    · rw [Multiset.card_map,← Finset.card_def,hc,← hd]
      exact card_roots' _
  have hsp : f.Splits := splits_iff_card_roots.mpr (by
    rw [← hh,Multiset.card_map,← Finset.card_def,hc,hd])
  have hlead : f.leadingCoeff = (a.leadingCoeff : L) :=
    leadingCoeff_map_of_injective Int.cast_injective a
  have hcoeff (k) : f.coeff k = (a.coeff k : L) := coeff_map ..
  have hp := hsp.coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [hcoeff,hlead,← hh,show (s.val.map z).prod = ∏ i ∈ s, z i from rfl] at hp
  have ht := congrArg norm (congrArg φ hp)
  have h0 : ‖(a.coeff 0 : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp hu with h|h <;> simp [h]
  rw [map_intCast,h0,map_mul,map_mul,map_intCast,map_pow,map_neg,map_one,norm_mul,norm_mul,
    norm_pow,norm_neg,norm_one,one_pow,one_mul,abs_cast] at ht
  have hprod : (∏ i ∈ s, emb φ (x i)) = (φ (∏ i ∈ s, z i))⁻¹ := by
    rw [map_prod,← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    change φ (x i : L) = _
    rw [hxi,map_inv₀]
  rw [hprod,norm_inv]
  exact (eq_inv_of_mul_eq_one_left ht.symm).symm
end SunGap
end

/- Measure -/
section
namespace SunGap
open Real NumberField Polynomial Finset OeisA217785
open scoped Classical
variable {I L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  [Fintype I] [MulAction Gal(L/ℚ) I] {n A : ℕ} {s : Finset I} {x : I → 𝓞 L}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem lower (φ : L →ₐ[ℚ] ℂ) (hs : Stable L s)
    (hc : Fintype.card I = n) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : I), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L))
    (hn : 10000 ≤ n+1) (hd : 0 < s.card) (ha : 0 < A)
    (ha' : ‖∏ i ∈ s, emb φ (x i)‖ = (A:ℝ))
    (z : ℤ) (hz : cross x s = (z : 𝓞 L)) :
    log A ≤ (log ((n+1:ℕ):ℝ)+0.70)*((s.card:ℝ)/((n+1:ℕ):ℝ)) ∧
    G (log ((n+1:ℕ):ℝ)) ((s.card:ℝ)/((n+1:ℕ):ℝ)) * ((n+1:ℕ):ℝ) ≤
      log z.natAbs + 2*log ((n+2:ℕ):ℝ) := by
  let v := emb φ ∘ x
  have hv (i : I) : v i ^ (n+2) = (((n+1 : ℕ) : ℂ)+1)*v i - ((n+1 : ℕ) : ℂ) := by
    simpa only [v,Function.comp_apply,map_pow,map_sub,map_mul,map_add,map_natCast,map_one]
      using congrArg (emb φ) (hr i)
  have hv' (i) : v i ≠ 1 := fun h => hu i ((emb_inj φ) (h.trans (map_one _).symm))
  have hb (i) := bound_root hn _ (hv i)
  have hw : ‖∏ i ∈ s, (1 - v i)‖ ≤ ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ) := by
    obtain ⟨w,hw,hw'⟩ := at_one hs he ho
    have h := congrArg (emb φ) hw
    simp only [map_prod,map_sub,map_one,map_intCast] at h
    unfold v
    simp only [Function.comp_apply,h,abs_cast]
    exact_mod_cast hw'
  have hcr : ‖cross v s‖ = (z.natAbs : ℝ) := by
    have h := congrArg (emb φ) hz
    simp only [cross,map_prod,map_sub,map_intCast] at h
    exact (congrArg norm h).trans (abs_cast z)
  have hz' : 0 < z.natAbs := Int.natAbs_pos.mpr fun h =>
    cross_ne hx s (by rw [hz,h,Int.cast_zero])
  apply energy (by positivity) rfl ha hd hz'
  · rw [← ha',norm_prod,← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i)
  rw [derivative_product hc v ((emb_inj φ).comp hx) hv' hv s,hcr]
  change ‖∏ i ∈ s, emb φ (x i)‖ * _ * _ * _ ≤ _
  rw [ha']
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (internal rfl hd (exp_pos _) v hb)
    (norm_nonneg _) (by positivity)
end SunGap
end

/- Exclude -/
section
namespace SunGap
open Real NumberField Polynomial Finset OeisA217785 SunWindow SunResultantProof
open SunBasic
open scoped Classical

set_option maxRecDepth 4000 in
def Local : Prop :=
  ∀ (n : ℕ) (I L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype I] [MulAction Gal(L/ℚ) I], Fintype.card I = n →
    ∀ (x : I → 𝓞 L), Function.Injective x → (∀ i, x i ≠ 1) →
    (∀ (σ : Gal(L/ℚ)) (i : I), x (σ • i) = σ • x i) →
    (∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) →
    ∀ (s : Finset I), Stable L s → ∀ z : ℤ, cross x s = (z : 𝓞 L) →
    ∀ p ∈ z.natAbs.primeFactors, p^2 ∣ (n+1)*(n+2) ∧ z.natAbs.factorization p * (p-1) ≤ n+1

set_option maxRecDepth 4000 in
lemma trace_limit {n : ℕ} {a b : ℤ[X]} (hn : 10000 ≤ n+1) (hab : polyS n = a*b)
    (ha : 3 ≤ a.leadingCoeff.natAbs) (hb : 3 ≤ b.leadingCoeff.natAbs)
    (hAB : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1)
    (hc : a.leadingCoeff.natAbs.Coprime b.leadingCoeff.natAbs) :
    ((rad b.leadingCoeff.natAbs*rad (n+2):ℕ):ℝ) ≤ 2.25*a.leadingCoeff.natAbs*log a.leadingCoeff.natAbs := by
  obtain ⟨hd,hpos,_⟩ := SunTrace.necessary (by omega) hab ha hb hAB hc
  have h := Nat.le_of_dvd hpos hd
  have hl := SunTrace.trace_natAbs_le_log (a := a) (n := n) ⟨b,hab⟩ 1.25 (by norm_num) (tighter n hn)
  rw [show (1:ℝ)+1.25 = 2.25 by norm_num] at hl
  exact le_trans (by exact_mod_cast h) hl

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4000 in
theorem exclude (hlocal : Local) {n : ℕ} (hn : 10000 ≤ n+1) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  by_contra h
  obtain ⟨a,b,hab,ha,hdeg⟩ := SunShift.factor_pair (by omega : 1 ≤ n) h
  obtain ⟨hA,hB,hAB,hc,_⟩ := constraints n a b hab ha (ha.trans_le hdeg)
  have ht := trace_limit hn hab hA hB hAB hc
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let I := f.rootSet L
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨x,hx,hxi,he,hr,ho⟩ := reciprocal_identified n
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (sunDegree n)
  have hcard : Fintype.card I = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  have hu (i : I) : x i ≠ 1 := by
    intro hi
    have hh : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [hh,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h0 : (polyS n).coeff 0 = 1 := by simp [polyS,finsetSum_coeff,coeff_X_pow]
  have hu0 : IsUnit (a.coeff 0) := isUnit_of_dvd_one
    ⟨b.coeff 0, by simpa [hab, coeff_mul] using h0.symm⟩
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hdeg;omega
  obtain ⟨s,hc',hroot,hstab⟩ := divisor_set hs (Polynomial.map_dvd _ (show a ∣ polyS n from ⟨b,hab⟩))
  rw [natDegree_map_eq_of_injective Int.cast_injective] at hc'
  have hh := height φ ha0 hu0 s hc' (fun i : I => i.val) Subtype.val_injective hroot x hxi
  have hs' : Stable L s := hstab
  obtain ⟨z,hz⟩ := resultant hs' he
  have hv := hlocal n I L hcard x hx hu he hr s hs' z hz
  obtain ⟨hl,hg⟩ := lower φ hs' hcard hx hu he hr ho hn (by omega)
    (by omega : 0 < a.leadingCoeff.natAbs) hh z hz
  have hsum := sunDegree n
  rw [hab,natDegree_mul ha0 hb0] at hsum
  refine budget hn hA hB hc hAB rfl ht (R := z.natAbs)
    (fun p h => (hv p h).1) (fun p h => (hv p h).2) _ ?_ ?_ hl hg
  · exact div_pos (by exact_mod_cast (by omega : 0 < s.card)) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hle : 2*(s.card:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 2*s.card ≤ n+1)
  linarith
end SunGap
end

/- Knot -/
section
namespace SunPacket
open SunNewton
variable {p a i j k M : ℕ}

set_option maxRecDepth 4000 in
def size (p i : ℕ) := if i=0 then 0 else p^i

set_option maxRecDepth 4000 in
def span (p i : ℕ) := if i=0 then p else p^i*(p-1)

set_option maxRecDepth 4000 in
lemma step (hp : 2 ≤ p) (i : ℕ) : size p (i+1) = size p i + span p i := by
  by_cases h : i=0
  · simp [h,size,span]
  simp only [size,span,if_neg h,if_neg (Nat.succ_ne_zero i),pow_succ,Nat.mul_sub,mul_one]
  have h : p^i ≤ p^i*p := Nat.le_mul_of_pos_right _ (by omega)
  omega

set_option maxRecDepth 4000 in
lemma span_pos (hp : 2 ≤ p) (j : ℕ) : 0 < span p j := by
  unfold span
  split
  · omega
  have : 0 < p-1 := by omega
  positivity

set_option maxRecDepth 4000 in
lemma mono (hp : 2 ≤ p) (h : i ≤ j) : span p i ≤ span p j := by
  unfold span
  by_cases hi : i=0
  · rw [if_pos hi]
    split
    · exact le_rfl
    exact le_trans (Nat.le_self_pow (by omega) _) (Nat.le_mul_of_pos_right _ (by omega))
  rw [if_neg hi,if_neg (by omega : j ≠ 0)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

set_option maxRecDepth 4000 in
lemma size_mono (hp : 2 ≤ p) : StrictMono (size p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [step hp]
  exact Nat.lt_add_of_pos_right (span_pos hp i)

set_option maxRecDepth 4000 in
lemma strict (hp : 2 ≤ p) (hj : 0 < j ∨ 2 < p) : span p j < span p (j+1) := by
  by_cases hz : j=0
  · simp [hz,span]
    exact lt_mul_of_one_lt_right (by omega) (by omega)
  rw [span,span,if_neg hz,if_neg (by omega : j+1 ≠ 0)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) (by omega)) (by omega)

set_option maxRecDepth 4000 in
lemma left (hp : 2 ≤ p) (hj : j < a) (hi : i ≤ j+1) :
    (a-(j+1))*span p j+size p (j+1) ≤ (a-i)*span p j+size p i := by
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i h ih =>
    rw [step hp i] at ih
    have h1 := mono hp (show i ≤ j by omega)
    rw [show a-i=a-(i+1)+1 by omega,add_mul,one_mul]
    omega

set_option maxRecDepth 4000 in
lemma right (hp : 2 ≤ p) (_hj : j < a) (hj' : 0 < j ∨ 2 < p ∨ j+1=a)
    (hi : j+1 < i) (hia : i ≤ a) :
    (a-(j+1))*span p j+size p (j+1) < (a-i)*span p j+size p i := by
  have hs := strict hp (show 0 < j ∨ 2 < p by omega)
  induction i,hi using Nat.le_induction with
  | base =>
    rw [step hp (j+1),show a-(j+1) = (a-(j+1+1))+1 by omega,add_mul,one_mul]
    rw [Nat.succ_eq_add_one]
    omega
  | succ i hi ih =>
    specialize ih (by omega)
    rw [step hp i]
    rw [show a-i = a-(i+1)+1 by omega,add_mul,one_mul] at ih
    have := mono hp (show j ≤ i by omega)
    omega

set_option maxRecDepth 4000 in
lemma vertex (hp : p.Prime) (ha : (M*(M-1)).factorization p = a) (hj : j < a)
    (hj' : 0 < j ∨ 2 < p ∨ j+1=a)
    {t : ℕ} (h : (k ≤ 1 → a ≤ t) ∧ (2 ≤ k → (M.choose k).factorization p ≤ t)) (hk : k ≤ M) :
    (a-(j+1))*span p j+p^(j+1) ≤ t*span p j+k ∧
    (p^(j+1) < k → (a-(j+1))*span p j+p^(j+1) < t*span p j+k) := by
  obtain ⟨i,hi,hi',hi''⟩ : ∃ i ≤ a, size p i ≤ k ∧ a-i ≤ t := by
    by_cases h2 : 2 ≤ k
    · obtain ⟨i,hi,hk,ht⟩ := dominates hp h2 hk
      rw [ha] at hi ht
      refine ⟨i,hi,?_,ht.trans (h.2 h2)⟩
      unfold size node at *
      split_ifs at * <;> omega
    exact ⟨0,by omega,by simp [size],by simpa using h.1 (by omega)⟩
  have h1 := Nat.mul_le_mul_right (span p j) hi''
  rw [← show size p (j+1) = p^(j+1) by simp [size]]
  rcases le_or_gt i (j+1) with h'|h'
  · have h2 := left hp.two_le hj h'
    have h3 := (size_mono hp.two_le).monotone h'
    by_cases he : i = j+1
    · subst i;omega
    have h4 := (size_mono hp.two_le) (lt_of_le_of_ne h' he)
    omega
  have h2 := right hp.two_le hj hj' h' hi
  omega
end SunPacket
end

/- Threshold -/
section
namespace SunPacket
open SunNewton Finset Polynomial
open scoped Classical
variable {I R : Type} [Fintype I] [CommRing R] [IsDedekindDomain R]
  {Q : Ideal R} [Q.IsMaximal] {M p a j e : ℕ}

set_option maxRecDepth 4000 in
lemma threshold (h0 : Q ≠ ⊥) (he : 0 < e) (hc : Fintype.card I = M)
    (hp : p.Prime) (hM : 2 ≤ M) (ha : (M*(M-1)).factorization p = a) (hj : j < a)
    (hj' : 0 < j ∨ 2 < p ∨ j+1=a)
    (x : I → R) (w : I → ℕ) (hw : ∀ i, Exact Q (x i) (w i))
    (hlo : ∀ k ≤ M, ∀ v, Exact Q ((∏ i, (X+C (x i))).coeff k) v →
      (k ≤ 1 → a*e ≤ v) ∧ (2 ≤ k → (M.choose k).factorization p*e ≤ v))
    (hv : Exact Q ((∏ i, (X+C (x i))).coeff (p^(j+1))) ((a-(j+1))*e))
    (s : Finset I) (hs : ∀ i, i ∈ s ↔ span p j * w i < e) :
    sᶜ.card = p^(j+1) ∧ (∑ i ∈ s, w i) = (a-(j+1))*e := by
  let b := p^(j+1)
  have ht : b ≤ M := split_bound hp hM (by rw [ha];exact hj)
  let k := Fintype.card I - s.card
  have hk : k ≤ M := hc ▸ Nat.sub_le _ _
  have hv' := threshold_exact h0 x w hw s hs
  have ht' := threshold_bound h0 x w hw s hs (ht.trans_eq hc.symm) hv
  have hc' := hlo k hk _ hv'
  let t := if k ≤ 1 then a else (M.choose k).factorization p
  have ht0 : t*e ≤ ∑ i ∈ s, w i := by
    unfold t
    split
    · exact hc'.1 (by assumption)
    exact hc'.2 (by omega)
  have hdom := vertex hp ha hj hj' (t := t)
    ⟨fun h => by simp [t,h],fun h => by simp [t,show ¬k ≤ 1 by omega]⟩ hk
  have his : (t*span p j+k)*e ≤ span p j*(∑ i ∈ s, w i) + k*e := by
    rw [add_mul,mul_right_comm t,mul_comm (t*e)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ht0) _
  have hr : ((a-(j+1))*span p j+b)*e = span p j*((a-(j+1))*e)+b*e := by ring
  have hcard : k = b := by
    rcases lt_trichotomy k b with h|h|h
    · have hlt := lt_of_le_of_lt his (ht'.2 h)
      rw [← hr] at hlt
      exact ((Nat.mul_le_mul_right e hdom.1).not_gt hlt).elim
    · exact h
    have hle := his.trans ht'.1
    rw [← hr] at hle
    exact (hle.not_gt (Nat.mul_lt_mul_of_pos_right (hdom.2 h) he)).elim
  rw [card_compl]
  refine ⟨hcard,?_⟩
  change Exact Q _ (∑ i ∈ s, w i) at hv'
  rw [show Fintype.card I - s.card = p^(j+1) from hcard] at hv'
  exact hv'.unique hv
end SunPacket
end

/- Center -/
section
namespace SunPacket
open NumberField Finset SunNewton
variable {L : Type} [Field L] [NumberField L] {p m a n e : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {x y : 𝓞 L}

omit hp in
set_option maxRecDepth 4000 in
lemma exponents (hp : p.Prime) (hm : ¬p ∣ m) (a : ℕ) :
    ∃ u t : ℕ, p^(a+1)*u = m*t+1 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hm (h.symm ▸ dvd_zero _))
  have hpc := (hp.coprime_iff_not_dvd.mpr hm).pow_left (a+1)
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hm0).ne'
  have hv : (p^(a+1))^m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient hpc
  have h1 : 1 ≤ (p^(a+1))^m.totient :=
    (Nat.one_le_pow _ _ (Nat.pow_pos hp.pos))
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' h1).mp hv.symm
  refine ⟨(p^(a+1))^b,t,?_⟩
  rw [hb,pow_succ'] at ht h1
  omega

omit [NumberField L] hp hQ in
set_option maxRecDepth 4000 in
lemma lift_power (he : 0 < e) (h : y-1 ∈ Q^e) : y^p-1 ∈ Q^(e+1) := by
  let f := Ideal.Quotient.mk Q
  have hy : Ideal.Quotient.mk Q y = 1 := by
    rw [← map_one f]
    exact Ideal.Quotient.eq.mpr (Ideal.pow_le_self he.ne' h)
  have hs : ∑ k ∈ range p, y^k ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sum]
    simp only [map_pow,hy,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,← map_natCast (Ideal.Quotient.mk Q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  rw [← geom_sum_mul,pow_succ' Q]
  exact Ideal.mul_mem_mul hs h

omit [NumberField L] in
set_option maxRecDepth 4000 in
lemma lift_center (hm : ¬p ∣ m) (ha : 0 < a) (he : 0 < e)
    (h : (x^m)^(p^a)-1 ∈ Q^(a*e)) :
    ∃ c : 𝓞 L, c-x ∈ Q ∧ c^m-1 ∈ Q^(a*e+1) := by
  have hx : x^m-1 ∈ Q := by
    let K := 𝓞 L ⧸ Q
    let f := Ideal.Quotient.mk Q
    let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk Q)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _)))
    apply hQ.isPrime.mem_of_pow_mem (p^a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh : f ((x^m)^(p^a)-1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (by positivity) h)
    rw [map_sub,map_pow,map_one] at hh
    change f _ = _
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,hh]
  obtain ⟨u,t,ht⟩ := exponents hp.out hm a
  refine ⟨x^(p^(a+1)*u),?_,?_⟩
  · rw [ht,pow_succ,pow_mul,← sub_one_mul]
    apply Ideal.mul_mem_right
    simpa using Q.mem_of_dvd (sub_dvd_pow_sub_pow (x^m) 1 t) hx
  have h' := lift_power (p := p) (by positivity) h
  rw [← pow_mul,mul_comm _ m,pow_mul x,pow_mul (x^m),pow_succ p,pow_mul (x^m)]
  simpa using (Q^(a*e+1)).mem_of_dvd (sub_dvd_pow_sub_pow (((x^m)^(p^a))^p) 1 u) h'
end SunPacket
end

/- Taylor -/
section
namespace SunPacket
open NumberField Polynomial SunNewton Finset
variable {L : Type} [Field L] [NumberField L] {p m a n e k : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {c : 𝓞 L}

set_option maxRecDepth 4000 in
lemma values (hm : ¬p ∣ m) (he : Q.ramificationIdx ℤ = e)
    (hN : n+1 = p^a*m ∨ n+2 = p^a*m) (hc : 1-c ∉ Q) (ht : c^m-1 ∈ Q^(a*e+1)) :
    Exact Q (c^(n+2)+(((n+1:ℕ):𝓞 L)-((n+2:ℕ):𝓞 L)*c)) (a*e) ∧
    ((n+2:ℕ):𝓞 L)*(c^(n+1)-1) ∈ Q^(a*e) := by
  have h0 := over_ne p Q
  have hb := ((ram_exact (p := p) Q).pow h0 a).mul
    (unit (mt (under_nat (p := p) Q).mp hm)) h0
  rw [he,add_zero,← Nat.cast_pow,← Nat.cast_mul] at hb
  have h := hb.mul (unit hc) h0
  rw [add_zero] at h
  have hd : c^(p^a*m)-1 ∈ Q^(a*e+1) := by
    rw [mul_comm (p^a),pow_mul]
    simpa using (Q^(a*e+1)).mem_of_dvd (sub_dvd_pow_sub_pow (c^m) 1 (p^a)) ht
  rcases hN with hn|hn <;> rw [← hn] at h hd hb
  · refine ⟨?_,Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_succ _) hd)⟩
    convert h.add_hi (Ideal.mul_mem_left _ c hd) using 1
    rw [pow_succ c (n+1)]
    push_cast
    ring
  refine ⟨?_,Ideal.mul_mem_right _ _ hb.1⟩
  convert h.add_hi hd using 1
  push_cast
  ring

set_option maxRecDepth 4000 in
def aug {A R : Type} [One R] (x : A → R) : Option (Option A) → R
  | some (some i) => x i
  | _ => 1
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R]

set_option maxRecDepth 4000 in
lemma taylor (hd : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R))
    (c : R) :
    ∏ i, (X+C (c-aug x i)) =
    (X+C c)^(n+2)+(C ((n+1:ℕ):R)-C ((n+2:ℕ):R)*(X+C c)) := by
  have h := congrArg (fun f : R[X] => f.comp (X + C c)) (SunResidue.sparse_factor hd x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,pow_comp,add_comp] at h
  rw [← h,Fintype.prod_option,Fintype.prod_option]
  simp only [aug,map_sub,map_one,← add_sub_assoc]
  ring

set_option maxRecDepth 4000 in
lemma coeffs (hc : c ∉ Q) (he : Q.ramificationIdx ℤ = e)
    (h : ((n+2:ℕ):𝓞 L)*(c^(n+1)-1) ∈ Q^(a*e)) :
    let f : (𝓞 L)[X] := (X+C c)^(n+2)+(C ((n+1:ℕ):𝓞 L)-C ((n+2:ℕ):𝓞 L)*(X+C c))
    f.coeff 1 ∈ Q^(a*e) ∧ ∀ k, 2 ≤ k → k ≤ n+2 →
      Exact Q (f.coeff k) (((n+2).choose k).factorization p*e) := by
  dsimp only
  constructor
  · rw [coeff_add,coeff_X_add_C_pow,coeff_sub,coeff_C,coeff_C_mul,coeff_add,coeff_X,coeff_C]
    simp only [Nat.choose_one_right,if_true,if_neg (by decide : (1:ℕ) ≠ 0),add_zero,mul_one,
      show n+2-1=n+1 by omega]
    convert h using 1
    ring
  intro k hk hk'
  rw [coeff_add,coeff_X_add_C_pow,coeff_sub,coeff_C,coeff_C_mul,coeff_add,coeff_X,coeff_C]
  simp only [if_neg (by omega : k ≠ 0),if_neg (by omega : 1 ≠ k),add_zero,mul_zero,sub_zero]
  have h0 := over_ne p Q
  have ht := ((unit hc).pow h0 (n+2-k)).mul
    (nat_exact (p := p) Q (Nat.choose_pos hk').ne') h0
  rwa [mul_zero,zero_add,he] at ht
end SunPacket
end

/- Shells -/
section
namespace SunPacket
open NumberField Polynomial SunNewton Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {p m a n e k : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {c : 𝓞 L} {A : Type} [Fintype A]

set_option maxRecDepth 4000 in
def near (b e : ℕ) (v : A → ℕ) := univ.filter (fun i => e ≤ b*v i)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
lemma shells (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : Q.ramificationIdx ℤ = e) (h0e : 0 < e)
    (hN : n+1 = p^a*m ∨ n+2 = p^a*m) (hc : 1-c ∉ Q) (hc0 : c ∉ Q)
    (ht : c^m-1 ∈ Q^(a*e+1)) :
    ∃ v : A → ℕ, (∀ i, Exact Q (c-x i) (v i)) ∧ (∑ i, v i) = a*e ∧
      ∀ j < a, 0 < j ∨ 2 < p ∨ j+1 = a →
      (near (span p j) e v).card = p^(j+1) ∧
      ∑ i ∈ near (span p j) e v, v i = (j+1)*e := by
  obtain ⟨hval,hl⟩ := values hm he hN hc ht
  let d := fun i => c-aug x i
  let w := fun i => ord Q (d i)
  have hh : Exact Q (∏ i, d i) (a*e) := by
    have h := congrArg (eval (0:𝓞 L)) (taylor hd x hx hu hr c)
    simp only [eval_prod,eval_add,eval_X,eval_C,zero_add,eval_pow,eval_mul,eval_sub] at h
    unfold d
    rw [h]
    exact hval
  have hw (i) : Exact Q (d i) (w i) := by
    apply exact_ord
    intro hz
    exact hh.2 (by rw [prod_eq_zero (mem_univ i) hz]; exact Ideal.zero_mem _)
  have h0 := over_ne p Q
  have hsum := (exact_prod h0 d w hw univ).unique hh
  have h1 : c-1 ∉ Q := fun h => hc (by simpa using Q.neg_mem h)
  let v := fun i => ord Q (c-x i)
  have hsum' : (∑ i, v i) = a*e := by
    rw [Fintype.sum_option,Fintype.sum_option] at hsum
    simpa only [w,d,aug,(unit h1).eq,zero_add] using hsum
  refine ⟨v,fun i => hw (some (some i)),hsum',?_⟩
  intro j hj hj'
  have hp' := hp.out
  have hc' : Fintype.card (Option (Option A)) = n+2 := by simp [hd]
  have hl' := coeffs (p := p) hc0 he hl
  have hlo : ∀ k ≤ n+2, ∀ t, Exact Q ((∏ i, (X+C (d i))).coeff k) t →
      (k ≤ 1 → a*e ≤ t) ∧ (2 ≤ k → ((n+2).choose k).factorization p*e ≤ t) := by
    intro k hk t hg
    constructor
    · intro hk'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk' with rfl|rfl
      · rw [coeff_zero_eq_eval_zero,eval_prod] at hg
        simp only [eval_add,eval_X,eval_C,zero_add] at hg
        exact (hh.unique hg).le
      unfold d at hg
      rw [taylor hd x hx hu hr] at hg
      exact le_of_not_gt fun h => hg.2 (Ideal.pow_le_pow_right h hl'.1)
    intro hk'
    unfold d at hg
    rw [taylor hd x hx hu hr] at hg
    exact ((hl'.2 k hk' hk).unique hg).le
  have hm2 : 2 ≤ n+2 := by omega
  have hj'' : j+1 ≤ ((n+2)*(n+2-1)).factorization p := ha.symm ▸ hj
  have hv : Exact Q ((∏ i, (X+C (d i))).coeff (p^(j+1))) ((a-(j+1))*e) := by
    unfold d
    rw [taylor hd x hx hu hr]
    have h := choose_node hp' (by omega : 1 ≤ j+1) hm2 (split_pow hp' hm2 hj'')
    rw [ha] at h
    rw [show a-(j+1) = ((n+2).choose (p^(j+1))).factorization p by omega]
    exact hl'.2 _ (hp'.two_le.trans (Nat.le_self_pow (by omega) _)) (split_bound hp' hm2 hj'')
  let S := near (span p j) e w
  obtain ⟨hcard,hs⟩ := threshold h0 h0e hc' hp' hm2 ha hj hj' d w hw hlo hv Sᶜ
    (by simp [S,near])
  have hcard : S.card = p^(j+1) := by
    convert hcard using 2
    ext i; simp

  have hsub := sum_add_sum_compl S w
  rw [hsum,hs,Nat.sub_mul] at hsub
  have hh' : (∑ i ∈ S, w i) = (j+1)*e := by
    have : (j+1)*e ≤ a*e := Nat.mul_le_mul_right e hj
    omega
  have hEq : S = (near (span p j) e v).image (fun i => some (some i)) := by
    have hmem (k) : k ∈ S ↔ e ≤ span p j*w k := (mem_filter.trans (and_iff_right (mem_univ k)))
    ext i
    rcases i with _|(_|i) <;> simp [hmem,near,w,d,aug,v,(unit h1).eq,h0e.not_ge]
  have hi : Function.Injective (fun i : A => some (some i)) := by simp [Function.Injective]
  rw [hEq,card_image_of_injective _ hi] at hcard
  rw [hEq,sum_image hi.injOn] at hh'
  exact ⟨hcard,hh'⟩
end SunPacket
end

