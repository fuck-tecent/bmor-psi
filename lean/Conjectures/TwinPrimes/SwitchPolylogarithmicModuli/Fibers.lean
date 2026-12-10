import Conjectures.TwinPrimes.SwitchPolylogarithmicModuli.PrimeCounts

open Finset Real

namespace ChenSwitch

def interval (X r : ℕ) : Finset ℕ :=
  (Ioc (max r (X / (2*r))) (X/r)).filter Nat.Prime

def cls (X r d a : ℕ) : Finset ℕ :=
  (interval X r).filter fun q => q % d = a % d

def target (X r d : ℕ) : Finset ℕ :=
  (interval X r).filter fun q => (r*q) % d = 2 % d

def reduced (X r d : ℕ) : Finset ℕ :=
  (interval X r).filter fun q => (r*q).Coprime d

private theorem class_card (X r d a : ℕ) :
    ((cls X r d a).card : ℝ) =
      (primes d a (X/r)).card - (primes d a (min (X/r) (max r (X/(2*r))))).card := by
  have hs : primes d a (min (X/r) (max r (X/(2*r)))) ⊆ primes d a (X/r) := by
    intro q hq
    simp only [primes, mem_filter, mem_range] at hq ⊢
    exact ⟨by have := hq.1; omega, hq.2⟩
  have he : cls X r d a = primes d a (X/r) \ primes d a (min (X/r) (max r (X/(2*r)))) := by
    ext q
    simp only [cls, interval, primes, mem_filter, mem_sdiff, mem_range, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hlo,hhi⟩,hp⟩,hm⟩
      exact ⟨⟨by omega, hp, hm⟩, fun h => by have := h.1; omega⟩
    · rintro ⟨⟨hhi,hp,hm⟩,hn⟩
      have hlt : ¬ q < min (X/r) (max r (X/(2*r))) + 1 := fun h => hn ⟨h,hp,hm⟩
      exact ⟨⟨⟨by omega, by omega⟩,hp⟩,hm⟩
  rw [he, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]

private theorem cop_mod (a d : ℕ) : (a % d).Coprime d ↔ a.Coprime d := by
  change (a % d).gcd d = 1 ↔ a.gcd d = 1
  rw [← Nat.gcd_rec d a, Nat.gcd_comm d a]

private theorem cop_congr {a b d : ℕ} (h : a % d = b % d) : a.Coprime d ↔ b.Coprime d := by
  rw [← cop_mod a d, h, cop_mod]

private theorem residue {r d : ℕ} (hd : 0 < d) (hr : r.Coprime d) (hodd : Odd d) :
    ∃ a, a.Coprime d ∧ ∀ q, (r*q) % d = 2 % d ↔ q % d = a % d := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime r d).mpr hr
  let a := ((↑u⁻¹ : ZMod d) * 2).val
  have h2 : r*a ≡ 2 [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [a, Nat.cast_mul, ← hu, ← mul_assoc]
  have ha := (Nat.coprime_mul_iff_left.mp ((cop_congr h2).mpr (Nat.coprime_two_left.mpr hodd))).2
  exact ⟨a, ha, fun _ => ⟨fun h => Nat.ModEq.cancel_left_of_coprime hr.symm (Nat.ModEq.trans h h2.symm),
    fun h => (Nat.ModEq.mul_left r h).trans h2⟩⟩

private theorem reduced_card (X r d : ℕ) (hd : 0 < d) (hr : r.Coprime d) :
    ((reduced X r d).card : ℝ) =
      ∑ a ∈ (range d).filter (fun a => d.Coprime a), ((cls X r d a).card : ℝ) := by
  let S := (range d).filter fun a => d.Coprime a
  have hm : Set.MapsTo (fun q : ℕ => q % d) (reduced X r d) S := by
    intro q hq
    obtain ⟨_,hq'⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),
      ((cop_mod q d).mpr (Nat.coprime_mul_iff_left.mp hq').2).symm⟩
  have he (a : ℕ) (ha : a ∈ S) :
      ((reduced X r d).filter fun q => q % d = a) = cls X r d a := by
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha
    have hlt := mem_range.mp ha'
    ext q
    simp only [cls, reduced, mem_filter, Nat.mod_eq_of_lt hlt, Nat.coprime_mul_iff_left]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hr,(cop_mod q d).mp (h.2 ▸ ha''.symm)⟩, h.2⟩⟩
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact sum_congr rfl fun a ha => by rw [he a ha]

-- Average both endpoints of the interval over the reduced classes modulo d.
theorem row_discrepancy :
    ∃ K : ℝ, 0 < K ∧ ∀ X r d : ℕ, 0 < d → d ≤ X → Odd d →
      |((target X r d).card : ℝ) - (reduced X r d).card / d.totient| ≤
        K * Real.sqrt (X/r : ℕ) * (1 + Real.log (2*(X:ℝ)*X)^2) := by
  classical
  obtain ⟨K,hK,h⟩ := prime_discrepancy
  refine ⟨2*K, by positivity, ?_⟩
  intro X r d hd hdX hodd
  by_cases hr : r.Coprime d
  · obtain ⟨a,ha,he⟩ := residue hd hr hodd
    have ht : target X r d = cls X r d a := by ext q; simp [target, cls, he]
    let N := X / r
    let T := min N (max r (X/(2*r)))
    have hTX : T ≤ N := min_le_left _ _
    have hNX : N ≤ X := Nat.div_le_self _ _
    let L := Real.sqrt (N:ℝ) * (1 + Real.log (2*(X:ℝ)*X)^2)
    have hc (b : ℕ) (hb : b.Coprime d) :
        |((cls X r d a).card : ℝ) - (cls X r d b).card| ≤ 2*K*L := by
      rw [class_card, class_card]
      have h1 := h d a b N N X hd hdX ha hb le_rfl hNX
      have h2 := h d a b T N X hd hdX ha hb hTX hNX
      have h3 := abs_sub ( ((primes d a N).card:ℝ) - (primes d b N).card )
        ( ((primes d a T).card:ℝ) - (primes d b T).card )
      convert h3.trans (add_le_add h1 h2) using 1 <;> dsimp [T,N,L] <;> ring_nf
    let S := (range d).filter (fun b => d.Coprime b)
    have hS : (S.card : ℝ) = d.totient := by rw [Nat.totient_eq_card_coprime]
    have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
    rw [ht, reduced_card X r d hd hr]
    change |((cls X r d a).card : ℝ) - (∑ b ∈ S, ((cls X r d b).card : ℝ)) / _| ≤ _
    rw [sub_div' hφ.ne', abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
    have hh : ∑ b ∈ S, (((cls X r d a).card : ℝ) - (cls X r d b).card) =
        (cls X r d a).card * (d.totient : ℝ) - ∑ b ∈ S, ((cls X r d b).card : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hS, mul_comm]
    have hs := (abs_sum_le_sum_abs (fun b => ((cls X r d a).card : ℝ) - (cls X r d b).card) S).trans
      (sum_le_sum fun b hb => hc b (mem_filter.mp hb).2.symm)
    rw [hh, sum_const, nsmul_eq_mul, hS] at hs
    convert hs using 1
    dsimp [L,N]
    ring
  · have ht : target X r d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hr (Nat.coprime_mul_iff_left.mp ((cop_congr (mem_filter.mp hq).2).mpr
        (Nat.coprime_two_left.mpr hodd))).1
    have hc : reduced X r d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hr (Nat.coprime_mul_iff_left.mp (mem_filter.mp hq).2).1
    rw [ht,hc]; simp; positivity

end ChenSwitch
