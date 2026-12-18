import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Lower
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Middle
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.W66

theorem Ref939.impossible {a b c : ℕ} (s : Ref939.Sum a b c) : False :=
  Ref939.Middle.exclude s (Ref939.Low.High.lower s) s.lt66

theorem Conjectures.Cuts.Refutee6aef9989b948088a6d2560d : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let powerful (r n : ℕ) := 0<n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^r ∣ n;
let sums (r : ℕ) := {S : Finset ℕ | S.card=r-2 ∧ S.gcd id=1 ∧
  (∀ a ∈ S, powerful r a) ∧ powerful r (∑ a ∈ S, a)};
(∀ r : ℕ, 4 ≤ r → (sums r).Nonempty) ∧
  (∀ r : ℕ, 6 ≤ r → (sums r).Infinite) ∧
  {t : ℕ × ℕ × ℕ | t.1.Coprime t.2.1 ∧ t.1+t.2.1=t.2.2 ∧
    powerful 3 t.1 ∧ powerful 3 t.2.1 ∧ powerful 3 t.2.2}.Infinite
)) := by
  intro h
  obtain ⟨s, hs, hg, hf, ht⟩ := h.1 4 le_rfl
  change s.card = 2 at hs
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hs
  rw [Finset.sum_pair hab] at ht
  simp only [Finset.gcd_insert, Finset.gcd_singleton, id_eq, normalize_eq] at hg
  exact Ref939.impossible (a:=a) (b:=b) (c:=a+b)
    ⟨hf a (by simp),hf b (by simp),ht,hg,rfl⟩
