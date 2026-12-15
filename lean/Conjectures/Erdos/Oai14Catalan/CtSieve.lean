import Conjectures.Erdos.Oai14Catalan.CtHeight

namespace CatalanFour
namespace Sieve

private lemma cap {p r k u S M : ℕ} (lt : S < M)
    (eq : S=2^k*r^(p-1)*u^p) (N : ℕ) (bound : M ≤ 2^k*r^(p-1)*N^p) : u < N := by
  by_contra! big
  apply lt.not_ge
  rw [eq]
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big p))

set_option maxRecDepth 6000 in
private lemma admissible {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p < 65) :
    p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 := by
  have tab : ∀ i : Fin 65, i.val.Prime → 5 ≤ i.val →
      i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  exact tab ⟨p,hi⟩ hp lo

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private lemma gauss_cases {p S r U : ℕ}
    (hp : p.Prime) (lo : 5 ≤ p) (hi : p < 65)
    (rr : r=1 ∨ r=p) (up : 0 < U) (size : S < limit true p)
    (hs : S=2^0*r^(p-1)*U^p) :
    Screen true p S 0 (limit true p) 1 := by
  rcases admissible hp lo hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases rr with rfl|rfl
    · have h := cap size hs 14 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row0
      · exact row1
      · exact row2
      · exact row3
      · exact row4
      · exact row5
      · exact row6
      · exact row7
      · exact row8
      · exact row9
      · exact row10
      · exact row11
      · exact row12
    · have h := cap size hs 4 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row13
      · exact row14
      · exact row15
  · rcases rr with rfl|rfl
    · have h := cap size hs 3 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row32
      · exact row33
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row37
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row39
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row41
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row43
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row45
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row47
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row49
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row51
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row53
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row55
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row57
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row59
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row61
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row63
    · have h := cap size hs 1 (by decide +kernel)
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private lemma real_cases {p S r U k : ℕ}
    (hp : p.Prime) (lo : 5 ≤ p) (hi : p < 65) (kk : k=1 ∨ k=p-2)
    (rr : r=1 ∨ r=p) (up : 0 < U) (size : S < 2*limit false p)
    (hs : S=2^k*r^(p-1)*U^p) :
    Screen false p S k (limit false p) (S/2+1) := by
  rcases admissible hp lo hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 8 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row16
      · exact row17
      · exact row18
      · exact row19
      · exact row20
      · exact row21
      · exact row22
    · have h := cap size hs 3 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row23
      · exact row24
    · have h := cap size hs 7 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row25
      · exact row26
      · exact row27
      · exact row28
      · exact row29
      · exact row30
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row31
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 3 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row34
      · exact row35
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row36
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row38
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row40
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row42
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row44
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row46
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row48
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row50
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row52
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row54
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row56
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row58
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row60
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row62
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
  · rcases kk with rfl|rfl <;> rcases rr with rfl|rfl
    · have h := cap size hs 2 (by decide +kernel)
      interval_cases U <;> subst S
      · exact row64
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega
    · have h := cap size hs 1 (by decide +kernel)
      omega


end Sieve
open Sieve

theorem real_empty {A S C p k r U : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p < 65)
    (_ap : 0 < A) (al : A < limit false p) (sm : S < 2*A)
    (kk : k=1 ∨ k=p-2) (rr : r=1 ∨ r=p) (up : 0 < U)
    (hs : S=2^k*r^(p-1)*U^p)
    (he : (A:ℤ)^p+((S:ℤ)-A)^p=2^k*(C:ℤ)^p) : False :=
  real_cases (S:=S) hp lo hi kk rr up (by omega) hs A (by omega) al C he

theorem gauss_empty {p a b U r : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p < 65)
    (ap : 0 < a) (al : a < limit true p) (bl : b < limit true p)
    (rr : r=1 ∨ r=p) (up : 0 < U)
    (hb : b=r^(p-1)*U^p)
    (he : ∃z:ℤ, ((⟨(a:ℤ),(b:ℤ)⟩ : GaussianInt)^p).im=z^p) : False := by
  obtain ⟨z,e⟩ := he
  refine gauss_cases hp lo hi rr up bl (by simpa using hb) a ap al z ?_
  simpa [poly] using e

end CatalanFour
