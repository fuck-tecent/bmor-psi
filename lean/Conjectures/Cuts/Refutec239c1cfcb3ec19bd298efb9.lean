import Mathlib

namespace Gn05Counter

def good (p : ℕ) : Prop := Nat.Prime p ∧ Nat.Prime (67448-p)
instance (p : ℕ) : Decidable (good p) := by unfold good; infer_instance

def compositeBy (d p : ℕ) : Bool := d != 1 && d != p && p % d == 0

theorem primeCheck {p : ℕ} (hp : Nat.Prime p) (d : ℕ) : compositeBy d p = false := by
  unfold compositeBy
  by_cases h : p % d = 0
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with rfl | rfl <;> simp
  · simp [h]

-- Each base 512 digit supplies a proper factor of one of the four numbers.
def checkPair (c k p s x : ℕ) : Bool :=
  let d := c / 512^k % 512
  let q := s - p
  p == x || compositeBy d p || compositeBy d (67448-p) ||
    compositeBy d q || compositeBy d (67448-q)

theorem checkSound {c k p s x : ℕ} (h : checkPair c k p s x = true)
    (hp : good p) (hq : good (s-p)) : p = x := by
  simp [checkPair, primeCheck hp.1, primeCheck hp.2, primeCheck hq.1, primeCheck hq.2] at h
  exact h

def smallCert : ℕ := 0x381c52070881c1a07038f40e0b038ac0e070581c92070681c0e0d039240e0b0381c56070581c7a07038340e11038a40e070581c1a070981c0e1d03afc0e0b0381c1a070581c1a070382c0e13039c40e070681c22070581c0e1d0384c0e430381c26070581c22070382c0e13038340e070981c1a070581c0e110382c0e0d0381c1a071581c2e070382c0e0d038440e070681d6a070581c0e4f0382c0e110381c16070e81c6a07038340e1f0382c0e070881c22070b81c0e0d0382c0e0d0381c16072981c2207039940e0d0382c0e071581c16070681c0e11038340e130381c16070981c1a07038340e110382c0e073f81c16071281c0e0b0387c0e130381c22070681c16070384c0e67039240e070681c16070681c0e0b03b8c0e170381c1a070b81c1607038440e0b03a540e071a81c1a072781c0e0b038440e0d0381c3a070681c1607038740e0b038340e070581c2e073081c0e4f038340e0b0381c1a070881c2607039240e0b0385c0e070581c22070881c0e0d0384c0e0b0381ca6070581c2607038340e13038340e070581ce2070981c0e97038340e0b0381c26070581c1a070382c0e0d038440e070881c4a070581c0e0d0385c0e2f0381c22070581c3a070382c0e4f038740e070b81c1a070581c0ea70382c0e1f0381c1a071781c1a070382c0e11039640e070681c3e070581c0e2b0382c0e110381c16070681c2e07038740e170382c0e070881c1a072381c0e2f0382c0e0d0381c16070881c22070384c0e0d0382c0e070681c16070881c0e11038340e2b0381c16070981d2a07038340e110382c0e072381c16071d81c0e0b038a40e0d0381c92072481c1607038940e0d038bc0e070881c16070681c0e0b038340e2f0381c3e070881c1607038340e0b0385c0e071481c1a070981c0e0b0387c0e530381c56070681c16070385c0e0b038440e070581c5e070681c0e290384c0e0b0381c1a070b81c1a070390c0e0b038d40e070581c1a070f81c0e2f0384c0e0b0381c26070581c2207038740e1f038340e070581c52071d81c0e11038340e0b0381c1a070581c3e070382c0e0d038440e070b81c3e070581c0e0d038940e0d0381c22070581c5e070382c0e17038340e070b81c22070581c0e250382c0e130381c2e070981c1a070382c0e0d0384c0e071481c26070581c0e0d0382c0e130381c16070681c2e07038340e2f0382c0e070001c1a070b81c0e1f

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem smallCheck : ∀ i : Fin 30, ∀ j : Fin 26,
    checkPair smallCert (26*i.val+j.val) (19 + 30*(26*i.val+j.val)) 45488 229 = true := by
  decide +kernel

theorem small (i : Fin 30) (j : Fin 26) :
    good (19 + 30*(26*i.val+j.val)) → good (45488 - (19 + 30*(26*i.val+j.val))) →
    19 + 30*(26*i.val+j.val) = 229 :=
  checkSound (smallCheck i j)

def largeCert : ℕ := 0x381c0e0b058340e070381d46250b81c0e07038bc1a0b0381c0e071582c16070381c0e0b068340e070381c22000881c0e07038341a0b0381c0e070582c56070381c0e0b068bc0e070381c2e255181c0e0703834160b0381c0e070582c6a070381c0e111d8440e070381c26490581c0e0703874160b0381c0e07058341a070381c0e2b0e84c0e070381c1a0d0581c0e070382c161f0381c0e07058341a070381c0e650885c0e070381c1a0b0581c0e070382c16110381c0e070684d6a070381c0e4f0882c0e070381c220b0581c0e070382c2e0d0381c0e071e8443a070381c0e710682c0e070381c160b0881c0e070382c1a0d0381c0e07238ac26070381c0e0d0582c0e070381c160b0981c0e07038341abf0381c0e073f87c16070381c0e0d0582c0e070381c16111581c0e070384c4a4f0381c0e07088f416070381c0e0b058ec0e070381c160d0681c0e0703844262f0381c0e070682c16070381c0e0b058bc0e070381c1a0d0681c0e0703844260b0381c0e070682c16070381c0e0b7484c0e070381c1a170881c0e07039243a0b0381c0e070582c3a070381c0e0b0e8340e070381c26170881c0e070387c160b0381c0e070582c5e070381c0e0d068340e070381c26170581c0e0703834160b0381c0e070584c3e070381c0e0d0699c0e070381cd6110581c0e070382c16170381c0e070584c22070381c0e9d148d40e070381cc20b0581c0e070382c16110381c0e070b8341a070381c0e2b0882c0e070381c1a0b0581c0e070382c92110381c0e07068341a070381c0e130b82c0e070381c160b0881c0e070382c3a3b0381c0e0706845de070381c0e110582c0e070381c160b6081c0e070385c220d0381c0e072187416070381c0e110582c0e070381c161d0b81c0e07038341a0d0381c0e070889416070381c0e0b058340e070381c16110b81c0e07038341a130381c0e071a82c16070381c0e0b0584c0e070381c261f0b81c0e0703845be0b0381c0e070982c16070381c0e0b0884c0e070381c220d0681c0e07038a5460b0381c0e070582c1a070381c0e0b1d8940e070381c1a0d0681c0e070387c160b0381c0e070582c52070381c0e111e8440e070381c1a130581c0e07038ac160b0381c0e070584cfe070381c0e1d808340e070381c2e110581c0e070382c160d0381c0e070587c22070381c0e0d068340e070381c2e0b0581c0e070382c160d0381c0e02

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem largeCheck : ∀ i : Fin 30, ∀ j : Fin 26,
    checkPair largeCert (26*i.val+j.val) (23059 + 30*(26*i.val+j.val)) 90518 45259 = true := by
  decide +kernel

theorem large (i : Fin 30) (j : Fin 26) :
    good (23059 + 30*(26*i.val+j.val)) → good (90518 - (23059 + 30*(26*i.val+j.val))) →
    23059 + 30*(26*i.val+j.val) = 45259 :=
  checkSound (largeCheck i j)

def allowed (p : ℕ) : Prop := good p ∧ p % 30 = 19

def trapped (p : ℕ) : Prop := p = 229 ∨ p = 45259

theorem sortedPair {p q : ℕ} (hp : allowed p) (hq : allowed q) (hle : p ≤ q)
    (hs : p + q = 45488 ∨ p + q = 90518) : trapped p ∧ trapped q := by
  obtain ⟨hp, hr⟩ := hp
  obtain ⟨hq, -⟩ := hq
  have hb := hq.2.two_le
  have hd := Nat.mod_add_div p 30
  unfold trapped
  rcases hs with h | h
  · let k := p / 30
    have hk : k < 780 := by unfold k; omega
    have he : 19 + 30 * (26 * (k / 26) + k % 26) = p := by unfold k; omega
    have H := small ⟨k / 26, by omega⟩ ⟨k % 26, by omega⟩
    dsimp only at H
    rw [he, show 45488 - p = q by omega] at H
    have := H hp hq
    omega
  · let k := p / 30 - 768
    have hk : k < 780 := by unfold k; omega
    have he : 23059 + 30 * (26 * (k / 26) + k % 26) = p := by unfold k; omega
    have H := large ⟨k / 26, by omega⟩ ⟨k % 26, by omega⟩
    dsimp only at H
    rw [he, show 90518 - p = q by omega] at H
    have := H hp hq
    omega

theorem pair {p q : ℕ} (hp : allowed p) (hq : allowed q)
    (hs : p + q = 45488 ∨ p + q = 90518) : trapped p ∧ trapped q := by
  rcases le_total p q with h | h
  · exact sortedPair hp hq h hs
  · exact (sortedPair hq hp h (by rw [Nat.add_comm]; exact hs)).symm

def valid (f : Fin 3 → ℕ) : Prop := (∑ i, f i) = 90747 ∧ ∀ i, allowed (f i)
def edge (f g : Fin 3 → ℕ) : Prop := valid f ∧ valid g ∧ ∃ i, f i = g i

theorem closure {f g : Fin 3 → ℕ} (h : edge f g) (hf : ∀ i, trapped (f i)) :
    ∀ i, trapped (g i) := by
  obtain ⟨-, ⟨hs, hg⟩, i, hi⟩ := h
  rw [Fin.sum_univ_three] at hs
  have ht := hf i
  rw [hi] at ht
  unfold trapped at ht
  fin_cases i
  · change g 0 = 229 ∨ g 0 = 45259 at ht
    obtain ⟨ha, hb⟩ := pair (hg 1) (hg 2) (by omega)
    intro j
    fin_cases j
    · exact ht
    · exact ha
    · exact hb
  · change g 1 = 229 ∨ g 1 = 45259 at ht
    obtain ⟨ha, hb⟩ := pair (hg 0) (hg 2) (by omega)
    intro j
    fin_cases j
    · exact ha
    · exact ht
    · exact hb
  · change g 2 = 229 ∨ g 2 = 45259 at ht
    obtain ⟨ha, hb⟩ := pair (hg 0) (hg 1) (by omega)
    intro j
    fin_cases j
    · exact ha
    · exact hb
    · exact ht

def first : Fin 3 → ℕ := ![229, 45259, 45259]
def last : Fin 3 → ℕ := ![19, 25309, 65419]

instance (p : ℕ) : Decidable (allowed p) := by unfold allowed; infer_instance

set_option maxHeartbeats 2000000 in
theorem firstValid : valid first := by
  constructor
  · rw [Fin.sum_univ_three]; rfl
  · intro i
    fin_cases i <;> norm_num [allowed, good, first, last]

set_option maxHeartbeats 2000000 in
theorem lastValid : valid last := by
  constructor
  · rw [Fin.sum_univ_three]; rfl
  · intro i
    fin_cases i <;> norm_num [allowed, good, first, last]

theorem reachable {f : Fin 3 → ℕ} (h : Relation.ReflTransGen edge first f) :
    ∀ i, trapped (f i) := by
  induction h with
  | refl =>
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  | tail _ step ih => exact closure step ih

end Gn05Counter

open Gn05Counter

theorem Conjectures.Cuts.Refutec239c1cfcb3ec19bd298efb9 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := fun p : ℕ => Nat.Prime p ∧ Nat.Prime (n-p)
      ∀ s : ℕ, 5*n ≤ 4*s → 4*s ≤ 7*n →
        ∀ r : Fin 3 → ℕ,
          let ok := fun f : Fin 3 → ℕ =>
            (∑ i, f i) = s ∧ ∀ i : Fin 3, P (f i) ∧ f i % 30 = r i
          let step := fun f g : Fin 3 → ℕ => ok f ∧ ok g ∧ ∃ i : Fin 3, f i = g i
          ∀ f g : Fin 3 → ℕ, ok f → ok g → Relation.ReflTransGen step f g) := by
  intro h
  have path : Relation.ReflTransGen edge Gn05Counter.first Gn05Counter.last :=
    h 67448 (by decide) ⟨33724, rfl⟩ 90747 (by decide) (by decide)
      (fun _ => 19) Gn05Counter.first Gn05Counter.last firstValid lastValid
  have bad : 19 = 229 ∨ 19 = 45259 := reachable path 0
  omega
