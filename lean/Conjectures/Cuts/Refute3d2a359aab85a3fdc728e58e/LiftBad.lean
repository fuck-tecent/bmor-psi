import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftBase
open Finset
namespace LiftTail

private def line (Q p a : ℕ) := (range Q).filter fun r => Nat.mod r p = Nat.mod a p

private lemma line_mem {Q p a r : ℕ} : r ∈ line Q p a ↔ r<Q ∧ r ≡ a [MOD p] := by
  rw [line,mem_filter,mem_range]
  rfl

private lemma line_lb {Q p : ℕ} (hp : 0<p) (hd : p ∣ Q) (a : ℕ) :
    Q ≤ p*(line Q p a).card := by
  have u : (range (Q/p)).card ≤ (line Q p a).card := by
    apply card_le_card_of_injOn (fun j => a % p + p*j)
    · intro i hi
      have l := mem_range.mp hi
      apply line_mem.mpr
      constructor
      · calc
          _ < p+p*i := Nat.add_lt_add_right (Nat.mod_lt a hp) _
          _ = p*(i+1) := by ring
          _ ≤ p*(Q/p) := Nat.mul_le_mul_left _ l
          _ = Q := Nat.mul_div_cancel' hd
      have t : p*i ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa using (Nat.mod_modEq a p).add t
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel e)
  rw [card_range] at u
  exact (Nat.mul_div_cancel' hd).symm.le.trans (Nat.mul_le_mul_left _ u)

private lemma cross_ub {Q p q : ℕ} (hp : p ∣ Q) (hq : q ∣ Q)
    (cop : Nat.Coprime p q) (pos : 0<p*q) (a b : ℕ) :
    (p*q)*(line Q p a ∩ line Q q b).card ≤ Q := by
  have d := cop.mul_dvd_of_dvd_of_dvd hp hq
  have u : (line Q p a ∩ line Q q b).card ≤ (range (Q/(p*q))).card := by
    apply card_le_card_of_injOn (fun i => i/(p*q))
    · intro i hi
      have h := (line_mem.mp (mem_inter.mp hi).1).1
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul pos,Nat.div_mul_cancel d]
      exact h
    intro i hi j hj e
    obtain ⟨ip,iq⟩ := mem_inter.mp hi
    obtain ⟨jp,jq⟩ := mem_inter.mp hj
    have r : i ≡ j [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨(line_mem.mp ip).2.trans (line_mem.mp jp).2.symm,
        (line_mem.mp iq).2.trans (line_mem.mp jq).2.symm⟩
    change i/(p*q)=j/(p*q) at e
    change i % (p*q)=j % (p*q) at r
    have x := Nat.mod_add_div i (p*q)
    rw [e,r,Nat.mod_add_div] at x
    exact x.symm
  rw [card_range] at u
  exact (Nat.mul_le_mul_left _ u).trans (Nat.mul_div_cancel' d).le

private def halfRes (p A : ℕ) := ((p+1)/2)*A

private lemma double_half {p : ℕ} (odd : Nat.mod p 4 = 1) (A : ℕ) :
    2*halfRes p A ≡ A [MOD p] := by
  change p % 4=1 at odd
  have h : p + 1 ≡ 0 + 1 [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right 1
  rw [halfRes,← mul_assoc,show 2*((p+1)/2)=p+1 by omega]
  simpa using h.mul_right A

private def clump (Q A p q : ℕ) :=
  let V := line Q p (halfRes p A)
  (V ∩ line Q q 0) ∪ (V ∩ line Q q A) ∪ (V ∩ line Q q (halfRes q A))

private def kept (Q A : ℕ) (P : Finset ℕ) (p : ℕ) :=
  line Q p (halfRes p A) \ (P.erase p).biUnion (clump Q A p)

private lemma divQ {t Q : ℕ} {P : Finset ℕ} (h : Params t Q P) {p : ℕ}
    (hp : p∈P) : p ∣ Q := by
  rw [h.2.2.1]
  exact dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) (dvd_prod_of_mem _ hp)

private lemma clump_ub {t Q : ℕ} {P : Finset ℕ} (h : Params t Q P)
    {p q : ℕ} (hp : p∈P) (hq : q∈P.erase p) (A : ℕ) :
    p*(4*t^4)*(clump Q A p q).card ≤ 3*Q := by
  obtain ⟨ne,hq⟩ := mem_erase.mp hq
  obtain ⟨pp,_,_,_⟩ := h.2.2.2 p hp
  obtain ⟨pq,_,lo,_⟩ := h.2.2.2 q hq
  have cop := (Nat.coprime_primes pp pq).mpr ne.symm
  have f := cross_ub (divQ h hp) (divQ h hq) cop (Nat.mul_pos pp.pos pq.pos) (halfRes p A)
  let S := fun b => line Q p (halfRes p A) ∩ line Q q b
  have c : (clump Q A p q).card ≤ (S 0).card + (S A).card + (S (halfRes q A)).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left p lo) c).trans ?_
  rw [mul_add,mul_add]
  exact (Nat.add_le_add (Nat.add_le_add (f 0) (f A)) (f (halfRes q A))).trans (by omega)

private lemma kept_lb {t Q : ℕ} {P : Finset ℕ} (h : Params t Q P)
    {p : ℕ} (hp : p∈P) (A : ℕ) : Q ≤ 16*t^4*(kept Q A P p).card := by
  let V := line Q p (halfRes p A)
  let W := (P.erase p).biUnion (clump Q A p)
  let K := (kept Q A P p).card
  have ht := h.1
  have bound : p*(4*t^4)*W.card ≤ t^3*(3*Q) := by
    calc
      _ ≤ p*(4*t^4)*(∑ q ∈ P.erase p, (clump Q A p q).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _q ∈ P.erase p, 3*Q := by
        rw [Finset.mul_sum]
        exact sum_le_sum fun q hq => clump_ub h hp hq A
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← h.2.1]
        exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
  have psize : Q ≤ p*(K+W.card) :=
    (line_lb (h.2.2.2 p hp).1.pos (divQ h hp) (halfRes p A)).trans
      (Nat.mul_le_mul_left _ (card_le_card_sdiff_add_card (s:=V) (t:=W)))
  have ub : t^3*(3*Q) ≤ 2*t^4*Q := by
    have v := Nat.mul_le_mul_right (t^3*Q) (show 3 ≤ 2*t by omega)
    nlinarith only [v]
  have lw : Q ≤ 2*p*K := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*t^4)
    have u := Nat.mul_le_mul_left (4*t^4) psize
    nlinarith only [u,bound,ub]
  exact lw.trans (Nat.mul_le_mul_right K (by have := (h.2.2.2 p hp).2.2.2;omega))


private lemma avoids {Q A p q r : ℕ} {P : Finset ℕ} (hr : r∈kept Q A P p)
    (hq : q∈P) (ne : q≠p) :
    ¬ (r ≡ 0 [MOD q] ∨ r ≡ A [MOD q] ∨ r ≡ halfRes q A [MOD q]) := by
  obtain ⟨u,v⟩ := mem_sdiff.mp hr
  intro bad
  apply v
  refine mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨ne,hq⟩,?_⟩
  simp only [clump,mem_union,mem_inter,line_mem] at *
  tauto

private lemma clean {Q A p r t : ℕ} {P : Finset ℕ} (h : Params t Q P)
    (ha : Root P A) (hp : p∈P) (hr : r∈kept Q A P p) :
    r<Q ∧ Nat.Coprime r Q ∧ Nat.Coprime (A+Q-r) Q ∧ ∃ p ∈ P, 2*r ≡ A [MOD p] := by
  obtain ⟨lr,mr⟩ := line_mem.mp (mem_sdiff.mp hr).1
  have two := (mr.mul_left 2).trans (double_half (h.2.2.2 p hp).2.1 A)
  have nd : ¬p ∣ A := by
    intro d
    have a : p ∣ A^2+4 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) (ha p hp)
    have b := (Nat.dvd_add_right (dvd_pow d (by decide : 2 ≠ 0))).mp a
    have c := Nat.le_of_dvd (by decide : 0<4) b
    have ht := h.1
    have l := (h.2.2.2 p hp).2.2.1
    have v := Nat.pow_le_pow_left ht 4
    omega
  have ok {q} (hq : q∈P) : ¬ (r ≡ 0 [MOD q] ∨ r ≡ A [MOD q]) := by
    intro bad
    by_cases ne : q≠p
    · exact avoids hr hq ne (bad.imp_right Or.inl)
    have e := not_ne_iff.mp ne
    subst q
    apply nd
    apply Nat.modEq_zero_iff_dvd.mp
    rcases bad with z | z
    · simpa using two.symm.trans (z.mul_left 2)
    rw [two_mul] at two
    have eq : r ≡ 0 [MOD p] := z.add_right_cancel (by simpa using two)
    exact z.symm.trans eq
  refine ⟨lr,?_,?_,p,hp,two⟩
  · rw [h.2.2.1,Nat.coprime_prod_right_iff]
    intro q hq
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (h.2.2.2 q hq).1.coprime_iff_not_dvd.mpr
    exact fun d => ok hq (Or.inl (Nat.modEq_zero_iff_dvd.mpr d))
  rw [h.2.2.1,Nat.coprime_prod_right_iff]
  intro q hq
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply (h.2.2.2 q hq).1.coprime_iff_not_dvd.mpr
  rw [← h.2.2.1]
  intro d
  have v := (Nat.modEq_zero_iff_dvd.mpr d).add_right r
  rw [Nat.sub_add_cancel (by omega),zero_add] at v
  have x : A+Q ≡ A [MOD q] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (divQ h hq)).add_left A
  exact ok hq (Or.inr (v.symm.trans x))

theorem residues {t Q A : ℕ} {P : Finset ℕ} (hp : Params t Q P) (ha : Root P A) :
    ∃ B : Finset ℕ, Good t Q P A B := by
  refine ⟨P.biUnion (kept Q A P),?_,?_⟩
  · have dis : (P : Set ℕ).PairwiseDisjoint (kept Q A P) := by
      intro p _ q hq ne
      apply disjoint_left.mpr
      intro r h1 h2
      exact avoids h1 hq ne.symm (Or.inr (Or.inr (line_mem.mp (mem_sdiff.mp h2).1).2))
    rw [card_biUnion dis]
    have c : (∑ _p ∈ P, Q) ≤ ∑ p ∈ P, 16*t^4*(kept Q A P p).card :=
      sum_le_sum fun _ h => kept_lb hp h A
    rw [sum_const,nsmul_eq_mul,hp.2.1,← Finset.mul_sum] at c
    have ht := hp.1
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^3)
    exact c.trans_eq (by ring)
  intro r hr
  obtain ⟨p,hp',hr⟩ := mem_biUnion.mp hr
  exact clean hp ha hp' hr

end LiftTail
