import Mathlib

open Finset
open scoped Classical
namespace RectangleGapGraph


def visits (A B : Finset ℤ) (p h d : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter
    (fun v => v.1.1 - v.1.2 = d ∧ v.2.1 ≠ v.2.2 ∧
      v.2.1 ≠ p ∧ v.2.2 ≠ p ∧ v.1.1 * v.2.1 - v.1.2 * v.2.2 = p*h)

def df (A : Finset ℤ) (d : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun t => t.1-t.2=d)

theorem no_small_multiple {m x : ℤ} (hm : 0 < m) (hx : |x| < m) (hd : m ∣ x) : x=0 := by
  by_contra hne
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hd)
  have hh : (m.natAbs:ℤ) ≤ (x.natAbs:ℤ) := by exact_mod_cast h
  rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hm] at hh
  exact (not_le_of_gt hx) hh


theorem resolve_pair {a c b q b' q' rhs : ℤ}
    (ha : 0 < a) (hc : IsCoprime a c) (hspan : |q-q'| < a)
    (h₁ : a*b-c*q=rhs) (h₂ : a*b'-c*q'=rhs) : b=b' ∧ q=q' := by
  have hdiv : a∣c*(q-q') := ⟨b-b',by linear_combination h₂-h₁⟩
  have he : q=q' := sub_eq_zero.mp (no_small_multiple ha hspan (hc.dvd_of_dvd_mul_left hdiv))
  rw [he] at h₁
  have hmul : a*b=a*b' := by linarith only [h₁,h₂]
  exact ⟨mul_left_cancel₀ (ne_of_gt ha) hmul,he⟩

theorem pin_A_projection (A B : Finset ℤ) (K : ℤ) (p h d : ℤ)
    (hd : d≠0) (hk : 0 ≤ K)
    (hA : ∀ a∈A, ∃ n : ℕ, n.Prime ∧ a=(n:ℤ) ∧ K<a)
    (hB : ∀ b∈B, ∀ q∈B, |b-q|≤K) :
    (visits A B p h d).card ≤ (df A d).card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro v hv
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm).1,he.1⟩
  · rintro ⟨⟨a,c⟩,b,q⟩ h₁ ⟨⟨a',c'⟩,b',q'⟩ h₂ hxy
    change (a,c)=(a',c') at hxy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
    obtain ⟨hm,de,_,_,_,he⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hm',_,_,_,_,he'⟩ := Finset.mem_filter.mp h₂
    obtain ⟨ha,hc⟩ := Finset.mem_product.mp (Finset.mem_product.mp hm).1
    have hq := (Finset.mem_product.mp (Finset.mem_product.mp hm).2).2
    have hq' := (Finset.mem_product.mp (Finset.mem_product.mp hm').2).2
    obtain ⟨na,hna,ea,haK⟩ := hA a ha
    obtain ⟨nc,hnc,ec,hcK⟩ := hA c hc
    have hne : a≠c := by
      intro hh
      exact hd (de.symm.trans (sub_eq_zero.mpr hh))
    have hnc' : na≠nc := by
      intro hn
      exact hne (by rw [ea,ec,hn])
    have hcop : IsCoprime a c := by
      rw [ea,ec,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact (Nat.coprime_primes hna hnc).mpr hnc'
    have ⟨e₁,e₂⟩ := resolve_pair (lt_of_le_of_lt hk haK) hcop
      ((hB q hq q' hq').trans_lt haK) he he'
    exact Prod.ext rfl (Prod.ext e₁ e₂)


theorem pin_B_projection (A B : Finset ℤ) (K : ℤ) (p h d e : ℤ)
    (hk : 0 ≤ K)
    (hB : ∀ b∈B, ∃ n : ℕ, n.Prime ∧ b=(n:ℤ) ∧ K<b)
    (hA : ∀ a∈A, ∀ c∈A, |a-c|≤K) :
    ((visits A B p h d).filter (fun t => t.2.1-t.2.2=e)).card ≤ (df B e).card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro v hv
    obtain ⟨hv,he⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hv).1).2,he⟩
  · rintro ⟨⟨a,c⟩,b,q⟩ hv ⟨⟨a',c'⟩,b',q'⟩ hw hxy
    change (b,q)=(b',q') at hxy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
    obtain ⟨hm,_,hbq,_,_,he⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hv).1
    obtain ⟨hm',_,_,_,_,he'⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hw).1
    obtain ⟨hb,hq⟩ := Finset.mem_product.mp (Finset.mem_product.mp hm).2
    have hc := (Finset.mem_product.mp (Finset.mem_product.mp hm).1).2
    have hc' := (Finset.mem_product.mp (Finset.mem_product.mp hm').1).2
    obtain ⟨nb,hnb,eb,hbK⟩ := hB b hb
    obtain ⟨nq,hnq,eq,hqK⟩ := hB q hq
    have hneq : nb≠nq := by
      intro hn
      exact hbq (by rw [eb,eq,hn])
    have hcop : IsCoprime b q := by
      rw [eb,eq,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact (Nat.coprime_primes hnb hnq).mpr hneq
    have ⟨e₁,e₂⟩ := resolve_pair (lt_of_le_of_lt hk hbK) hcop
      ((hA c hc c' hc').trans_lt hbK)
      (show b*a-q*c=p*h by linear_combination he)
      (show b*a'-q*c'=p*h by linear_combination he')
    exact Prod.ext (Prod.ext e₁ e₂) rfl


theorem weighted_degrees {I J : Type*} [DecidableEq I] [DecidableEq J] (S : Finset (I × J)) (X : Finset I) (Y : Finset J)
    (w : I→ℝ) (v : J→ℝ) (R C : ℕ)
    (hm : S ⊆ X ×ˢ Y)
    (hr : ∀ i∈X,(S.filter (fun z : I × J => z.1=i)).card≤R)
    (hc : ∀ j∈Y,(S.filter (fun z : I × J => z.2=j)).card≤C) :
    (∑ z∈S,w z.1*v z.2)^2 ≤ (R:ℝ)*C*(∑ i∈X,(w i)^2)*(∑ j∈Y,(v j)^2) := by
  classical
  have h₁ : ∑ z∈S,(w z.1)^2 ≤ (R:ℝ)*∑ i∈X,(w i)^2 := by
    rw [←Finset.sum_fiberwise_of_maps_to (g:=Prod.fst)
      (t:=X) (fun z hz => (Finset.mem_product.mp (hm hz)).1)]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ = ∑ _z∈ S.filter (fun z : I × J => z.1=i),(w i)^2 := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
      _ = ((S.filter (fun z : I × J => z.1=i)).card:ℝ)*(w i)^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr i hi) (sq_nonneg _)
  have h₂ : ∑ z∈S,(v z.2)^2 ≤ (C:ℝ)*∑ j∈Y,(v j)^2 := by
    rw [←Finset.sum_fiberwise_of_maps_to (g:=Prod.snd)
      (t:=Y) (fun z hz => (Finset.mem_product.mp (hm hz)).2)]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    calc
      _ = ∑ _z∈ S.filter (fun z : I × J => z.2=j),(v j)^2 := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
      _ = ((S.filter (fun z : I × J => z.2=j)).card:ℝ)*(v j)^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc j hj) (sq_nonneg _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun z=>w z.1) (fun z=>v z.2)
  calc
    _ ≤ _ := hCS
    _ ≤ ((R:ℝ)*∑ i∈X,(w i)^2)*((C:ℝ)*∑ j∈Y,(v j)^2) :=
      mul_le_mul h₁ h₂ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by ring


theorem majorized_family {I J : Type*} [DecidableEq I] [DecidableEq J] (S : Finset (I×J)) (X : Finset I) (Y : Finset J)
    (w : I→ℝ) (v : J→ℝ) (m : I×J→ℝ) (R C : ℕ)
    (hm : S ⊆ X ×ˢ Y)
    (hr : ∀ i∈X,(S.filter (fun z : I × J => z.1=i)).card≤R)
    (hc : ∀ j∈Y,(S.filter (fun z : I × J => z.2=j)).card≤C)
    (hw : ∀ z∈S,0 ≤ w z.1)
    (hn : ∀ z∈S,0 ≤ m z) (hcap : ∀ z∈S,m z≤v z.2) :
    (∑ z∈S,w z.1*m z)^2 ≤ (R:ℝ)*C*(∑ i∈X,(w i)^2)*(∑ j∈Y,(v j)^2) := by
  have he : ∑ z∈S,w z.1*m z ≤ ∑ z∈S,w z.1*v z.2 :=
    Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hcap z hz) (hw z hz))
  exact (pow_le_pow_left₀ (Finset.sum_nonneg (fun z hz => mul_nonneg (hw z hz) (hn z hz)))
    he 2).trans (weighted_degrees S X Y w v R C hm hr hc)



theorem combine_pins {I : Type*} (B : Finset I) (S D : I → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hs : ∀ p ∈ B, 0 ≤ S p) (hd : ∀ p ∈ B, 0 ≤ D p)
    (hcap : ∀ p ∈ B, (S p)^2 ≤ (D p)^2 * X * Y) :
    (∑ p ∈ B,S p)^2 ≤ (∑ p ∈ B,D p)^2 * X * Y := by
  let t := Real.sqrt (X*Y)
  have ht : t^2=X*Y := Real.sq_sqrt (mul_nonneg hx hy)
  have hp (p : I) (hp' : p ∈ B) : S p ≤ D p*t := by
    apply (pow_le_pow_iff_left₀ (hs p hp') (mul_nonneg (hd p hp')
      (by dsimp [t]; exact Real.sqrt_nonneg _)) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,ht,←mul_assoc]
    exact hcap p hp'
  have hu := Finset.sum_le_sum hp
  rw [←Finset.sum_mul] at hu
  calc
    _ ≤ ((∑ p ∈ B,D p)*t)^2 := pow_le_pow_left₀ (Finset.sum_nonneg hs) hu 2
    _ = _ := by rw [mul_pow,ht,mul_assoc]


theorem cover_degree {I J L : Type*} [DecidableEq I] [DecidableEq J] (S : Finset (I × J)) (list : Finset L)
    (R : L → I → J → Prop)
    (hcov : ∀ z ∈ S, ∃ label ∈ list, R label z.1 z.2)
    (hrow : ∀ k ∈ list, ∀ a b b', R k a b → R k a b' → b=b')
    (hcol : ∀ k ∈ list, ∀ a a' b, R k a b → R k a' b → a=a') :
    (∀ a,(S.filter (fun z : I × J => z.1=a)).card ≤ list.card) ∧
    (∀ b,(S.filter (fun z : I × J => z.2=b)).card ≤ list.card) := by
  classical
  constructor
  · intro a
    let X := S.filter (fun z : I × J => z.1=a)
    have hs : X ⊆ list.biUnion (fun k => X.filter (fun z => R k z.1 z.2)) := by
      intro z hz
      obtain ⟨k,hk,hr⟩ := hcov z (Finset.mem_filter.mp hz).1
      exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr ⟨hz,hr⟩⟩
    calc
      _ ≤ (list.biUnion (fun k => X.filter (fun z => R k z.1 z.2))).card := Finset.card_le_card hs
      _ ≤ ∑ k ∈ list, (X.filter (fun z => R k z.1 z.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ list, 1 := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.card_le_one.mpr
        intro z hz z' hz'
        obtain ⟨hz₀,hz₁⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz₀',hz₁'⟩ := Finset.mem_filter.mp hz'
        have e := (Finset.mem_filter.mp hz₀).2.trans (Finset.mem_filter.mp hz₀').2.symm
        exact Prod.ext e (hrow k hk z.1 z.2 z'.2 hz₁ (e.symm ▸ hz₁'))
      _ = list.card := by simp
  · intro b
    let X := S.filter (fun z : I × J => z.2=b)
    have hs : X ⊆ list.biUnion (fun k => X.filter (fun z => R k z.1 z.2)) := by
      intro z hz
      obtain ⟨k,hk,hr⟩ := hcov z (Finset.mem_filter.mp hz).1
      exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr ⟨hz,hr⟩⟩
    calc
      _ ≤ (list.biUnion (fun k => X.filter (fun z => R k z.1 z.2))).card := Finset.card_le_card hs
      _ ≤ ∑ k ∈ list, (X.filter (fun z => R k z.1 z.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ list, 1 := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.card_le_one.mpr
        intro z hz z' hz'
        obtain ⟨hz₀,hz₁⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz₀',hz₁'⟩ := Finset.mem_filter.mp hz'
        have e := (Finset.mem_filter.mp hz₀).2.trans (Finset.mem_filter.mp hz₀').2.symm
        exact Prod.ext (hcol k hk z.1 z'.1 z.2 hz₁ (e.symm ▸ hz₁')) e
      _ = list.card := by simp

end RectangleGapGraph
