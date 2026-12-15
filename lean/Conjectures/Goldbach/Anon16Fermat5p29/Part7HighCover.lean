import Conjectures.Goldbach.Anon16Fermat5p29.Part7HighSieve
import Conjectures.Goldbach.Anon16Fermat5p29.Part7HighRows

namespace Fermat529.Cert.High
open NumberField Ideal Fermat529.Certificate
open scoped nonZeroDivisors

set_option maxHeartbeats 1200000 in
theorem cover4 : ∀ p ∈ fourth.filter (eligible 4), Certified p 4 := by
  rw [sieve4]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨row41, row157, row191, row307, row331, row389, row563, row829,
    row853, row887, row911, row1061, row1201, row1259, row1409, row1433,
    row1549, row1583, row1607, row1699, row1723, row1873, row1931, row2129,
    row2221, row2477, row2593, row2767, row2801, row2917, row2999, row3323,
    row3347, row3463, row3613, row3637, row3671, row4019, row4159, row4217,
    row4391, row4483, row4507, row4657, row4831, row4889, row5087, row5179,
    row5237, row5261, row5527, row5701, row5783, row6073, row6131, row6247,
    row6397, row6421, row6571, row6653, row6803, row6827, row6977, row7001,
    row7151⟩

set_option maxHeartbeats 1200000 in
theorem cover7 : ∀ p ∈ (List.range 160).filter (eligible 7), Certified p 7 := by
  rw [sieve7]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨row7, row23, row53, row83, row103, row107, row139⟩

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}
variable {P : (Ideal (𝓞 K))⁰} {p f : ℕ}

theorem reduced (hk : Module.finrank ℚ K = 29) (hb : b^29 = 2)
    (h : Extremal P) (hp : Nat.Prime p) (hm : (p:𝓞 K) ∈ (P:Ideal (𝓞 K)))
    (he : absNorm (P:Ideal (𝓞 K)) = p^f)
    (hf : f=1 ∨ f=2 ∨ f=4 ∨ f=7 ∨ f=14)
    (hd : ∀ d : ℕ, 29 ∣ p^d-1 → f ∣ d*29)
    (hc : (p^f-1).Coprime 29 → f ∣ 1)
    (hl : 500000 < p^f) (hu : p^f ≤ 2660292872242386) :
    f = 1 ∨ (f = 2 ∧ p % 29 = 28 ∧ 708 ≤ p ∧ p ≤ 51578027) := by
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · have he2 : 1 = (p % 29)^2 % 29 := by
      apply (mod_test hp).mp
      by_contra hn
      have hv := (by decide : Nat.Prime 29).coprime_iff_not_dvd.mpr hn
      exact (by decide : ¬ 2 ∣ 1) (hc hv.symm)
    have hn1 : p % 29 ≠ 1 := by
      intro he1
      exact (by decide : ¬ 2 ∣ 1*29)
        (hd 1 ((mod_test hp).mpr (by rw [he1]; decide)))
    have hlt : p % 29 < 29 := by omega
    have hp28 : p % 29 = 28 := by
      generalize p % 29 = r at he2 hn1 hlt ⊢
      interval_cases r <;> first | decide | contradiction
    refine Or.inr ⟨rfl,hp28,?_,?_⟩
    · exact lt_of_not_ge fun hle : p ≤ 707 =>
        hl.not_ge ((Nat.pow_le_pow_left hle 2).trans (by decide))
    · exact le_of_not_gt fun hgt =>
        (by decide : 2660292872242386 < 51578028^2).not_ge ((Nat.pow_le_pow_left hgt 2).trans hu)
  · have hlst := mem_list (n:=7182) hp (by decide : 2 < 4) (by decide) hl hu hd hc (by decide)
    exact False.elim ((cover4 p (in_fourth hp hlst)).excludes hk hb hp (by decide) h hm he)
  · have hlst := mem_list (n:=160) hp (by decide : 2 < 7) (by decide) hl hu hd hc (by decide)
    exact False.elim ((cover7 p hlst).excludes hk hb hp (by decide) h hm he)
  · have hlst := mem_list (n:=13) hp (by decide : 2 < 14) (by decide) hl hu hd hc (by decide)
    rw [sieve14] at hlst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlst
    rcases hlst with rfl | rfl
    · exact False.elim (row5.excludes hk hb hp (by decide) h hm he)
    · exact False.elim ((by decide : ¬ 14 ∣ 7*29) (hd 7 (by decide)))

end Fermat529.Cert.High
