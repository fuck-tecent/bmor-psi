import Conjectures.Goldbach.Anon16Fermat7p11.Part12Bounds

/- A finite coverage criterion. At q = p^f the ideal below vanishes
in each residue field of cardinality q. A product in the ideal
therefore detects every prime of norm q without enumerating ideals
in the ring of integers. -/
noncomputable section
namespace F711.Short
open NumberField Ideal Fermat529.Certificate
open scoped nonZeroDivisors

variable (E : Type) [Field E] [NumberField E]

def frobIdeal (p q : ℕ) : Ideal (𝓞 E) :=
  Ideal.span (insert (p : 𝓞 E) (Set.range (fun x : 𝓞 E => x^q - x)))

def Products (n b : ℕ) : Prop :=
  ∀ p f : ℕ, p.Prime → ¬ p ∣ b → 0 < f → p^f ≤ n →
    ∃ l : List (𝓞 E), l.prod ∈ frobIdeal E p (p^f) ∧
      ∀ a ∈ l, a ≠ 0 ∧ (Algebra.norm ℤ a).natAbs < (p^f)^2

variable {E}

theorem frob_le {p q : ℕ} (P : (Ideal (𝓞 E))⁰) (hp : P.val.IsPrime)
    (hc : (p : 𝓞 E) ∈ P.val) (hq : Ideal.absNorm P.val = q) :
    frobIdeal E p q ≤ P.val := by
  have : P.val.IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero P)
  let _ := Ideal.Quotient.field P.val
  let _ : Finite (𝓞 E ⧸ P.val) := (Ideal.absNorm_ne_zero_iff _).mp
    (Ideal.absNorm_pos_of_nonZeroDivisors P).ne'
  let _ := Fintype.ofFinite (𝓞 E ⧸ P.val)
  apply Ideal.span_le.mpr
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨x,rfl⟩
  · exact hc
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,map_pow,sub_eq_zero,← hq,Ideal.absNorm_eq_natCard,
    Nat.card_eq_fintype_card,FiniteField.pow_card]

theorem rows_of_products {n b : ℕ} (h : Products E n b) : Rows E n b := by
  intro P hP hb hN
  have hp := Ideal.isPrime_of_prime hP
  have : P.val.IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero P)
  obtain ⟨p,f,hf,hm,pr,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.val
  have hpb : ¬ p ∣ b := by
    rintro ⟨k,rfl⟩
    exact hb (by rw [Nat.cast_mul]; exact P.val.mul_mem_right _ hm)
  obtain ⟨l,hl,H⟩ := h p f pr hpb hf (he ▸ hN)
  have he' : l.prod ∈ P.val := frob_le P hp hm he hl
  have hex : ∃ a ∈ l, a ∈ P.val := by
    clear hl H
    induction l with
    | nil => exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (show (1:𝓞 E) ∈ P.val by simpa using he') isUnit_one)).elim
    | cons x xs ih =>
      rw [List.prod_cons] at he'
      rcases hp.mem_or_mem he' with hx|hx
      · exact ⟨x,by simp,hx⟩
      obtain ⟨a,ha,hpa⟩ := ih hx
      exact ⟨a,List.mem_cons_of_mem _ ha,hpa⟩
  obtain ⟨a,ha,hpa⟩ := hex
  refine Or.inr ⟨1,a,(H a ha).1,?_,?_⟩
  · simpa only [OneMemClass.coe_one,one_pow,mul_one] using hpa
  · simpa only [OneMemClass.coe_one,map_one,one_pow,mul_one,he] using (H a ha).2

end F711.Short
end
