import Conjectures.Goldbach.Anon13Common.SzLists
import Conjectures.Goldbach.Anon13Common.SzActive

/- For two recurrences, after both individual thresholds the product of
   the two periods works for both sequences. The search then needs one
   additional period. -/

namespace Sm13
open SkolemLists SkolemPeriod Primrec AP.Q

def threshold (C : ℕ → ℕ) (x : Input) := (size x + 1) ^ (C x.1.length)

theorem uniform (C : ℕ → ℕ) (h :
  ∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ M : ℕ, 2 ≤ M → (∀ i, (c i).natAbs ≤ M) → (∀ i < k, (u i).natAbs ≤ M) →
  ∀ j : ℕ, (M+1)^(C k) < j → (u j = 0 ↔ u (j+L) = 0))
    (c v : List ℤ) (u : ℕ → ℤ) (hk : 0 < c.length) (hv : v.length = c.length)
    (hi0 : ∀ i < c.length, u i = v.getD i 0)
    (hr0 : ∀ n, u (n+c.length) = ∑ i ∈ Finset.range c.length, c.getD i 0 * u (n+i)) :
    ∀ j, threshold C (c,v) < j → (u j = 0 ↔ u (j+multiple c.length) = 0) := by
  let M := size (c,v)
  have hm : 2 ≤ M := by unfold M size; omega
  have bd (l : List ℤ) (i : ℕ) (hi : i < l.length) : (l.getD i 0).natAbs ≤ weight l := by
    rw [List.getD_eq_getElem _ _ hi]
    exact weight_bound l _ (List.getElem_mem hi)
  have hr (n : ℕ) : u (n+c.length) =
      ∑ i : Fin c.length, c.getD i.val 0 * u (n+i.val) := by
    rw [hr0, ← Fin.sum_univ_eq_sum_range]
  have hp' := h c.length hk (fun i => c.getD i.val 0) u hr M hm
    (fun i => (bd c i i.isLt).trans (by unfold M size; dsimp; omega))
    (fun i hi => by rw [hi0 i hi]; exact (bd v i (by omega)).trans (by unfold M size; dsimp; omega))
  let L := (Finset.Icc 1 (2 * c.length.factorial^2)).lcm id
  have hd : L ∣ multiple c.length := by
    apply Finset.lcm_dvd
    intro i hi
    exact Nat.dvd_factorial (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  exact period_multiple u _ _ _ hd hp'

abbrev Two := Input × Input

def cap (C : ℕ → ℕ) (x : Two) : ℕ :=
  threshold C x.1 + threshold C x.2 + multiple x.1.1.length * multiple x.2.1.length + 1

theorem cap_comp {C : ℕ → ℕ} (hc : Computable C) : Computable (cap C) := by
  have hs : Primrec size :=
    nat_add.comp (nat_add.comp (const 2) (pr_weight.comp fst)) (pr_weight.comp snd)
  have hm : Primrec multiple :=
    pr_fact.comp (nat_mul.comp (const 2) (pr_pow.comp pr_fact (const 2)))
  have hk : Primrec (fun x : Input => x.1.length) := list_length.comp fst
  have ht : Computable (threshold C) :=
    pr_pow.to_comp.comp (succ.comp hs).to_comp (hc.comp hk.to_comp)
  have hp := hm.comp hk
  exact succ.to_comp.comp (nat_add.to_comp.comp
    (nat_add.to_comp.comp (ht.comp fst.to_comp) (ht.comp snd.to_comp))
    (nat_mul.comp (hp.comp fst) (hp.comp snd)).to_comp)

def cost (x : Two) (i : ℕ) :=
  term x.1 i * term x.1 i + term x.2 i * term x.2 i

def scan (x : Two × ℕ) :=
  if (List.range x.2).filter (fun i => cost x.1 i == 0) = [] then false else true

theorem scan_pr : Primrec scan := by
  have h1 : Primrec (fun t : (Two × ℕ) × ℕ => term t.1.1.1 t.2) :=
    pr_term.comp (fst.comp (fst.comp fst)) snd
  have h2 : Primrec (fun t : (Two × ℕ) × ℕ => term t.1.1.2 t.2) :=
    pr_term.comp (snd.comp (fst.comp fst)) snd
  have h := pr_select (α := Two × ℕ) (list_range.comp snd) (g := fun x i => cost x.1 i)
    (pr_zadd.comp (pr_zmul.comp h1 h1) (pr_zmul.comp h2 h2)).to₂
  exact Primrec.ite (Primrec.eq.comp h (const [])) (const false) (const true)

theorem scan_spec (x : Two) (b : ℕ) :
    scan (x,b) = true ↔ ∃ i, i < b ∧ term x.1 i = 0 ∧ term x.2 i = 0 := by
  let ls := (List.range b).filter (fun i => cost x i == 0)
  have he : scan (x,b) = true ↔ ls ≠ [] := by simp [scan,ls]
  rw [he]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ h
    have hd : i < b ∧ cost x i = 0 := by simpa [ls] using hi
    have hz := hd.2
    unfold cost at hz
    refine ⟨i,hd.1,?_,?_⟩
    · nlinarith [mul_self_nonneg (term x.2 i)]
    · nlinarith [mul_self_nonneg (term x.1 i)]
  · rintro ⟨i,hi,h1,h2⟩ h
    have hm : i ∈ ls := by simp [ls,hi,cost,h1,h2]
    simp [h] at hm

theorem cut (u z : ℕ → ℤ) (a b p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ n, a < n → (u n = 0 ↔ u (n+p) = 0))
    (hz : ∀ n, b < n → (z n = 0 ↔ z (n+q) = 0)) :
    (∃ i, i < a+b+p*q+1 ∧ u i = 0 ∧ z i = 0) ↔ ∃ i, u i = 0 ∧ z i = 0 := by
  refine ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,?_⟩
  rintro ⟨i,hi⟩
  have h1 := period_multiple u a p (p*q) (dvd_mul_right _ _) hu
  have h2 := period_multiple z b q (p*q) (dvd_mul_left _ _) hz
  have hm : 0 < p*q := Nat.mul_pos hp hq
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < a+b+p*q+1
    · exact ⟨i,h,hi⟩
    have e : i-p*q+p*q = i := by omega
    apply ih (i-p*q) (by omega)
    rw [h1 _ (by omega), h2 _ (by omega), e]
    exact hi

end Sm13
