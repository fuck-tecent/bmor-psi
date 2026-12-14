import Mathlib

open Finset
open scoped Classical
noncomputable section
namespace PCSupport

def count {α : Type} (T : Finset α) (f : α → ℕ) (d : ℕ) : ℝ :=
  ((T.filter fun z => f z = d).card : ℝ)

lemma count_nn {α : Type} (T : Finset α) (f : α → ℕ) (d : ℕ) : 0 ≤ count T f d :=
  Nat.cast_nonneg _

lemma count_sum {α : Type} (T : Finset α) (f : α → ℕ) (D : Finset ℕ) (g : ℕ → ℝ) :
    (∑ d ∈ D, count T f d * g d) =
      ∑ z ∈ T, if f z ∈ D then g (f z) else 0 := by
  have h (d : ℕ) : count T f d * g d =
      ∑ z ∈ T, if f z=d then g d else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul];rfl
  simp_rw [h]
  rw [sum_comm]
  simp

lemma count_div {α : Type} (T : Finset α) (f : α → ℕ) (v : ℕ) (hv : 0 < v) :
    (∑ d ∈ v.divisors, count T f d) = ((T.filter fun z => f z ∣ v).card : ℝ) := by
  simpa [Nat.mem_divisors,hv.ne',← sum_filter] using count_sum T f v.divisors (fun _ => 1)

lemma count_cost {α : Type} (T : Finset α) (f : α → ℕ) (D : Finset ℕ) :
    (∑ d ∈ D, count T f d / d) ≤ ∑ z ∈ T, (1 : ℝ) / f z := by
  have h := count_sum T f D (fun d => 1 / d)
  simp only [mul_one_div] at h
  rw [h]
  exact sum_le_sum fun z _ => by split <;> first | exact le_rfl | positivity

lemma simple (S : Finset ℕ) (d : ℕ) : count S id d ≤ 1 := by
  unfold count
  have h : S.filter (fun z => id z = d) ⊆ {d} := by simp [subset_iff]
  exact_mod_cast (card_le_card h).trans_eq (card_singleton _)

def pairs (S P : Finset ℕ) := (S ×ˢ P).filter fun z => z.1 ≠ z.2
def val (z : ℕ × ℕ) := z.1*z.2
def N (S : Finset ℕ) (v : ℕ) : ℝ := (S.filter fun p => p ∣ v).card

variable {S P : Finset ℕ}

lemma pairs_prop (hs : S ⊆ P) (hp : ∀ p ∈ P, p.Prime)
    {z : ℕ × ℕ} (hz : z ∈ pairs S P) :
    z.1.Prime ∧ z.2.Prime ∧ z.1.Coprime z.2 := by
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  obtain ⟨hu,hv⟩ := mem_product.mp hz
  exact ⟨hp _ (hs hu),hp _ hv,(Nat.coprime_primes (hp _ (hs hu)) (hp _ hv)).mpr hn⟩

lemma twice (hs : S ⊆ P) (hp : ∀ p ∈ P, p.Prime) (d : ℕ) :
    2*count {1} id d + count (pairs S P) val d ≤ 2 := by
  let T := (pairs S P).filter fun z => val z=d
  by_cases h : T.Nonempty
  · obtain ⟨⟨u,v⟩,hz⟩ := h
    obtain ⟨huv,he⟩ := mem_filter.mp hz
    obtain ⟨hu,hv,_⟩ := pairs_prop hs hp huv
    change u.Prime at hu
    change v.Prime at hv
    change u*v=d at he
    have hd : d ≠ 1 := by nlinarith [hu.two_le,hv.two_le]
    have hz0 : count {1} id d = 0 := by simp [count,Ne.symm hd]
    have ht : T ⊆ {(u,v),(v,u)} := by
      rintro ⟨a,b⟩ hc
      obtain ⟨hab,hab'⟩ := mem_filter.mp hc
      obtain ⟨ha,hb,_⟩ := pairs_prop hs hp hab
      change a.Prime at ha
      change a*b=d at hab'
      have had : a ∣ u*v := by rw [he,← hab'];exact dvd_mul_right _ _
      rcases ha.dvd_mul.mp had with h1|h1
      · have heq := (Nat.prime_dvd_prime_iff_eq ha hu).mp h1
        subst a
        have hb' := Nat.eq_of_mul_eq_mul_left hu.pos (hab'.trans he.symm)
        simp [hb']
      · have heq := (Nat.prime_dvd_prime_iff_eq ha hv).mp h1
        subst a
        have hb' := Nat.eq_of_mul_eq_mul_left hv.pos (hab'.trans (he.symm.trans (mul_comm _ _)))
        simp [hb']
    rw [hz0,mul_zero,zero_add]
    change (T.card:ℝ) ≤ 2
    exact_mod_cast (card_le_card ht).trans (card_le_two)
  · have hz : count (pairs S P) val d = 0 := by
      change (T.card:ℝ) = 0
      simp [not_nonempty_iff_eq_empty.mp h]
    linarith [simple {1} d]

lemma pair_count (hs : S ⊆ P) (hp : ∀ p ∈ P, p.Prime) (v : ℕ) :
    (((pairs S P).filter fun z => val z ∣ v).card : ℝ) + N S v = N S v * N P v := by
  let U := S.filter fun p => p ∣ v
  let V := P.filter fun p => p ∣ v
  have he : ((pairs S P).filter fun z => val z ∣ v) =
      (U ×ˢ V).filter fun z => z.1 ≠ z.2 := by
    ext ⟨a,b⟩
    simp only [pairs,mem_filter,mem_product,U,V]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hn⟩,hd⟩
      change a*b ∣ v at hd
      exact ⟨⟨⟨ha,(dvd_mul_right _ _).trans hd⟩,⟨hb,(dvd_mul_left _ _).trans hd⟩⟩,hn⟩
    · rintro ⟨⟨⟨ha,hd⟩,⟨hb,hd'⟩⟩,hn⟩
      exact ⟨⟨⟨ha,hb⟩,hn⟩,((Nat.coprime_primes (hp a (hs ha)) (hp b hb)).mpr hn).mul_dvd_of_dvd_of_dvd hd hd'⟩
  have hd : ((U ×ˢ V).filter fun z => ¬ z.1 ≠ z.2) = U.image (fun p => (p,p)) := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,not_not,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,_⟩,rfl⟩
      exact ⟨a,ha,rfl,rfl⟩
    · rintro ⟨p,hp,rfl,rfl⟩
      exact ⟨⟨hp,mem_filter.mpr ⟨hs (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩⟩,rfl⟩
  have h := card_filter_add_card_filter_not (s:=U ×ˢ V) (fun z => z.1 ≠ z.2)
  rw [hd,card_image_of_injective _ (by intro a b he;exact congrArg Prod.fst he),card_product] at h
  rw [he]
  change (((U ×ˢ V).filter fun z => z.1 ≠ z.2).card : ℝ) + U.card = (U.card:ℝ)*V.card
  exact_mod_cast h

def w (S P : Finset ℕ) (d : ℕ) :=
  count {1} id d + count (pairs S P) val d / 2 - (count S id d + count P id d)/2

lemma w_bound (hs : S ⊆ P) (hp : ∀ p ∈ P, p.Prime) (d : ℕ) :
    |w S P d| ≤ 1 := by
  rw [abs_le,w]
  constructor
  · linarith only [count_nn {1} id d,count_nn (pairs S P) val d,simple S d,simple P d]
  · linarith only [twice hs hp d,count_nn S id d,count_nn P id d]

lemma w_zero {A B d : ℕ} (ha : 1 ≤ A) (hab : A ≤ B)
    (hs : S ⊆ P) (hp : ∀ p ∈ P, p.Prime) (hu : ∀ p ∈ S, p ≤ A)
    (hv : ∀ p ∈ P, p ≤ B) (hd : ¬ Squarefree d ∨ A*B < d) : w S P d = 0 := by
  have h {α : Type} (T : Finset α) (f : α → ℕ)
      (he : ∀ z ∈ T, Squarefree (f z) ∧ f z ≤ A*B) : count T f d = 0 := by
    have ht : T.filter (fun z => f z=d) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hz1,rfl⟩ := mem_filter.mp hz
      exact hd.elim (fun h => h (he z hz1).1) (fun h => h.not_ge (he z hz1).2)
    simp [count,ht]
  have hb : B ≤ A*B := Nat.le_mul_of_pos_left B ha
  have hm (p : ℕ) (h : p ∈ P) : Squarefree (id p) ∧ id p ≤ A*B :=
    ⟨(hp p h).prime.squarefree,(hv p h).trans hb⟩
  unfold w
  rw [h {1} id (by intro z hz;obtain rfl := mem_singleton.mp hz;exact ⟨squarefree_one,ha.trans (hab.trans hb)⟩),
    h S id (fun p h => hm p (hs h)),h P id hm,h (pairs S P) val]
  · norm_num
  · intro z hz
    obtain ⟨hp,hq,hc⟩ := pairs_prop hs hp hz
    obtain ⟨hu',hv'⟩ := mem_product.mp (mem_filter.mp hz).1
    exact ⟨(Nat.squarefree_mul hc).mpr ⟨hp.prime.squarefree,hq.prime.squarefree⟩,
      Nat.mul_le_mul (hu _ hu') (hv _ hv')⟩

lemma w_sum {M : Finset ℕ} (hs : S ⊆ P) (hp : ∀ p ∈ P, p.Prime)
    (he : P=S ∪ M) (hd : Disjoint S M) (v : ℕ) (hv : 0 < v) :
    (∑ d ∈ v.divisors, w S P d) = (N S v-1)*(N S v-2+N M v)/2 := by
  have hh : N P v = N S v + N M v := by
    rw [he,N,N,N,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),Nat.cast_add]
  have h1 : (∑ d ∈ v.divisors, count {1} id d) = 1 := by
    rw [count_div _ _ _ hv]
    simp [filter_singleton]
  have h := pair_count hs hp v
  rw [hh] at h
  simp only [w,sum_sub_distrib,sum_add_distrib,← sum_div,h1,count_div _ _ _ hv]
  change 1 + _/2 - (N S v + N P v)/2 = _
  rw [hh]
  linarith only [h]

def mass (S : Finset ℕ) := ∑ p ∈ S, (1:ℝ)/p

lemma w_cost {M : Finset ℕ} (he : P=S ∪ M) (hd : Disjoint S M) (D : Finset ℕ) :
    (∑ d ∈ D, |w S P d|/d) ≤ 1+mass S+mass M/2+(mass S^2+mass S*mass M)/2 := by
  have hh : mass P = mass S + mass M := by rw [he,mass,mass,mass,sum_union hd]
  have h1 : (∑ d ∈ D, count {1} id d / d) ≤ 1 := by
    simpa using count_cost {1} id D
  have h2 : (∑ d ∈ D, count (pairs S P) val d / d) ≤ mass S * mass P := by
    apply (count_cost _ _ _).trans
    apply (sum_le_sum_of_subset_of_nonneg (show pairs S P ⊆ S ×ˢ P from filter_subset _ _)
      (fun _ _ _ => by positivity)).trans_eq
    rw [sum_product,mass,mass,sum_mul_sum]
    simp [val,mul_comm]
  have h3 : (∑ d ∈ D, count S id d / d) ≤ mass S := count_cost S id D
  have h4 : (∑ d ∈ D, count P id d / d) ≤ mass P := count_cost P id D
  rw [hh] at h2 h4
  have hu (d : ℕ) : |w S P d|/d ≤ count {1} id d / d + (count (pairs S P) val d / d)/2 +
      (count S id d/d + count P id d/d)/2 := by
    have ht : |w S P d| ≤ count {1} id d + count (pairs S P) val d/2 +
        (count S id d + count P id d)/2 := by
      rw [abs_le,w]
      constructor <;> linarith only [count_nn {1} id d,count_nn (pairs S P) val d,
        count_nn S id d,count_nn P id d]
    exact (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)).trans_eq (by ring)
  apply (sum_le_sum (s:=D) fun d _ => hu d).trans
  simp only [sum_add_distrib,← sum_div]
  linarith only [h1,h2,h3,h4]

lemma prime_count (v : ℕ) (hv : 0<v) (hp : ∀ p ∈ S, p.Prime) :
    (S.filter fun p => p ∣ v) = v.primeFactors.filter fun p => p ∈ S := by
  ext p
  rw [mem_filter,mem_filter,Nat.mem_primeFactors]
  exact ⟨fun h => ⟨⟨hp _ h.1,h.2,hv.ne'⟩,h.1⟩,fun h => ⟨h.2,h.1.2.1⟩⟩

lemma positive {M : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (hm : ∀ p ∈ M, p.Prime)
    (v : ℕ) (t : ℕ → ℝ) (hv : 0<v)
    (ht : ∀ p ∈ v.primeFactors, (p ∈ S → 0.098 ≤ t p ∧ t p ≤ 0.151) ∧
        (p ∈ M → 0.274 ≤ t p ∧ t p ≤ 0.301) ∧
        (p ∉ S → p ∉ M → 0.424 ≤ t p))
    (hl : 0.903 < (∑ p ∈ v.primeFactors, t p))
    (hu : (∑ p ∈ v.primeFactors, t p) < 1.096) :
    0 ≤ (N S v-1)*(N S v-2+N M v)/2 ∧
      (v.Prime → (N S v-1)*(N S v-2+N M v)/2 = 1) := by
  unfold N
  rw [prime_count v hv hs,prime_count v hv hm]
  constructor
  · let U := v.primeFactors.filter (fun p => p ∈ S)
    let V := v.primeFactors.filter (fun p => p ∈ M)
    change 0 ≤ ((U.card:ℝ)-1)*(U.card-2+(V.card:ℝ))/2
    rcases lt_trichotomy U.card 1 with h|h|h
    · have hU : U.card = 0 := by omega
      let L := v.primeFactors \ V
      have hsub : V ⊆ v.primeFactors := filter_subset _ _
      have he : (∑ p ∈ L, t p) + (∑ p ∈ V, t p) = ∑ p ∈ v.primeFactors, t p :=
        sum_sdiff hsub
      have hv1 : (V.card:ℝ)*0.274 ≤ ∑ p ∈ V, t p := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun p hp => ((ht p (hsub hp)).2.1 (mem_filter.mp hp).2).1
      have hv2 : (∑ p ∈ V, t p) ≤ (V.card:ℝ)*0.301 := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun p hp => ((ht p (hsub hp)).2.1 (mem_filter.mp hp).2).2
      have hL : (L.card:ℝ)*0.424 ≤ ∑ p ∈ L, t p := by
        rw [← nsmul_eq_mul,← sum_const]
        apply sum_le_sum
        intro p hp
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
        refine (ht p h1).2.2 (fun h => ?_) (fun h => h2 (mem_filter.mpr ⟨h1,h⟩))
        exact (Nat.ne_of_gt (card_pos.mpr (show U.Nonempty from ⟨p,mem_filter.mpr ⟨h1,h⟩⟩))) hU
      have hV : (V.card:ℝ) ≤ 2 := by
        by_contra! hn
        have h3 : (3:ℝ) ≤ V.card := by
          have : 2 < V.card := by exact_mod_cast hn
          exact_mod_cast Nat.succ_le_of_lt this
        have h4 : (V.card:ℝ) < 4 := by
          linarith only [hL,he,hu,hv1,Nat.cast_nonneg (α:=ℝ) L.card]
        have hle : V.card < 4 := by exact_mod_cast h4
        have hle' : (V.card:ℝ) ≤ 3 := by exact_mod_cast (show V.card ≤ 3 by omega)
        have hne : 0 < L.card := by
          by_contra! hh
          have hem := card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
          rw [hem,sum_empty] at he
          linarith only [he,hv2,hle',hl]
        have hh : (1:ℝ) ≤ L.card := by exact_mod_cast hne
        linarith only [hL,hv1,he,hu,h3,hh]
      rw [hU,Nat.cast_zero]
      linarith only [hV]
    · rw [h]
      norm_num
    · have hu' : (2:ℝ) ≤ U.card := by exact_mod_cast Nat.succ_le_of_lt h
      exact div_nonneg (mul_nonneg (by linarith)
        (add_nonneg (by linarith) (Nat.cast_nonneg _))) (by norm_num)
  · intro h
    have hx := ht v (by rw [h.primeFactors];simp)
    rw [h.primeFactors,sum_singleton] at hl
    have h1 : v ∉ S := fun a => by linarith only [hl,(hx.1 a).2]
    have h2 : v ∉ M := fun a => by linarith only [hl,(hx.2.1 a).2]
    rw [h.primeFactors]
    norm_num [filter_singleton,h1,h2]

end PCSupport
open PCSupport

theorem Conjectures.Goldbach.FixedEvenPrimeCountPolynomialDivisorSupport : (by
  classical
  exact ∀ (S M : Finset ℕ) (A B : ℕ), 1 ≤ A → A ≤ B → Disjoint S M →
    (∀ p ∈ S, p.Prime ∧ p ≤ A) → (∀ p ∈ M, p.Prime ∧ p ≤ B) →
    let N := fun (P : Finset ℕ) (v : ℕ) =>
      ((P.filter (fun p => p ∣ v)).card : ℝ)
    let H := fun v : ℕ => (N S v-1) * (N S v-2+N M v) / 2
    let s := ∑ p ∈ S, (1 : ℝ) / p
    let m := ∑ p ∈ M, (1 : ℝ) / p
    (∃ w : ℕ → ℝ,
      (∀ d : ℕ, |w d| ≤ 1 ∧ ((¬ Squarefree d ∨ A*B < d) → w d = 0)) ∧
      (∀ v : ℕ, 0 < v → (∑ d ∈ v.divisors, w d) = H v) ∧
      (∑ d ∈ Finset.Icc 1 (A*B), |w d| / (d : ℝ)) ≤
        1+s+m/2+(s^2+s*m)/2) ∧
    (∀ (v : ℕ) (t : ℕ → ℝ), 0 < v → Squarefree v →
      (∀ p ∈ v.primeFactors, (p ∈ S → 0.098 ≤ t p ∧ t p ≤ 0.151) ∧
        (p ∈ M → 0.274 ≤ t p ∧ t p ≤ 0.301) ∧
        (p ∉ S → p ∉ M → 0.424 ≤ t p)) →
      0.903 < (∑ p ∈ v.primeFactors, t p) →
      (∑ p ∈ v.primeFactors, t p) < 1.096 →
      0 ≤ H v ∧ (v.Prime → H v = 1))) := by
  classical
  intro S M A B ha hab hd hs hm
  let P := S ∪ M
  have hsub : S ⊆ P := subset_union_left
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≤ B := by
    rcases mem_union.mp h with h|h
    · exact ⟨(hs p h).1,(hs p h).2.trans hab⟩
    · exact hm p h
  have hpr : ∀ p ∈ P, p.Prime := fun p h => (hp p h).1
  constructor
  · refine ⟨w S P,fun d => ⟨w_bound hsub hpr d, w_zero ha hab hsub hpr
      (fun p h => (hs p h).2) (fun p h => (hp p h).2)⟩,?_,?_⟩
    · exact w_sum hsub hpr rfl hd
    · exact w_cost (P:=P) rfl hd _
  · intro v t hv _ ht hl hu
    exact positive (fun p h => (hs p h).1) (fun p h => (hm p h).1) v t hv ht hl hu
