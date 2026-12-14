import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs

/-!
For primes not dividing the target, the two prohibited residues are
distinct. Each prime summand divisible by a sieving prime must itself be
that prime, so the exceptions lie in two short intervals.
-/

noncomputable section
namespace ProbeSieve
open Finset Filter

private def ends (N p : ℕ) : Finset ℕ := {0, N % p}

private theorem ends_valid (N : ℕ) : Valid (ps N N) (ends N) 2 := by
  intro p hp
  obtain ⟨ha,_,hb⟩ := mem_filter.mp hp
  have hpos := (Nat.mem_primesLE.mp ha).2.pos
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_range.mpr hpos
    · rw [mem_singleton.mp hx]
      exact mem_range.mpr (Nat.mod_lt _ hpos)
  · exact card_pair (fun h => hb (Nat.dvd_of_mod_eq_zero h.symm))

private theorem pair_sift (N : ℕ) :
    ((pairs N).card:ℝ) ≤ (sift N (ps N N) (ends N)).card + 12 * cut N := by
  classical
  let P := Icc 1 ⌊cut N⌋₊
  let S := sift N (ps N N) (ends N)
  let Q := P.image (fun y => N-y)
  have hs : pairs N ⊆ S ∪ (P ∪ Q) := by
    intro x hx
    obtain ⟨ha,hx,hy⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp ha
    have hxn : x < N := by omega
    rw [mem_union]
    by_cases h : x ∈ P ∪ Q
    · exact Or.inr h
    refine Or.inl (mem_filter.mpr ⟨mem_range.mpr hxn, ?_⟩)
    intro p hp he
    obtain ⟨hb,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    have hm : p ∈ P := mem_Icc.mpr ⟨hp'.pos,hb⟩
    apply h
    rcases mem_insert.mp he with h₀|h₁
    · have hd : p ∣ x := Nat.dvd_of_mod_eq_zero h₀
      have heq := ((Nat.dvd_prime hx).mp hd).resolve_left hp'.ne_one
      exact mem_union.mpr (Or.inl (heq ▸ hm))
    · have hd : p ∣ N - x := (Nat.modEq_iff_dvd' hxn.le).mp (mem_singleton.mp h₁)
      have heq := ((Nat.dvd_prime hy).mp hd).resolve_left hp'.ne_one
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨p,hm,by omega⟩))
  have hq : Q.card ≤ P.card := card_image_le
  have hn : (pairs N).card ≤ S.card + (P.card + P.card) :=
    (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left hq _)) _))
  have hp : P.card = ⌊cut N⌋₊ := by simp [P,Nat.card_Icc]
  have hc : 0 ≤ cut N := (Real.exp_pos _).le
  rw [hp] at hn
  have hf := Nat.floor_le hc
  change ((pairs N).card : ℝ) ≤ (S.card : ℝ) + 12 * cut N
  have hk : ((pairs N).card : ℝ) ≤ (S.card : ℝ) + (⌊cut N⌋₊ + (⌊cut N⌋₊ : ℝ)) := by
    exact_mod_cast hn
  linarith

theorem pair_bound (hu : Upper) : ∀ᶠ N : ℕ in Filter.atTop,
    ((pairs N).card:ℝ) * Real.log (N:ℝ)^2 ≤ (N:ℝ) * Real.log (N:ℝ) ^ (1/4:ℝ) := by
  filter_upwards [hu,eventually_gt_atTop 0] with N h hN
  exact h N N 2 (ends N) (pairs N) (Nat.le_pow (by decide)) le_rfl hN
    (Nat.le_pow (by decide)) (by decide) (by decide) (ends_valid N) (pair_sift N)

end ProbeSieve
