import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverCleanup
import Mathlib.Combinatorics.Hall.Finite

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators Classical


noncomputable def punctureHoles (P : Finset ℕ) (V : Finset ℤ) (b : ℤ) : Finset ℤ :=
  V.filter (fun v => v ≠ 0 ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ b + v)



def puncturePatchPrimes (R : Finset ℕ) (N v : ℤ) : Finset ℕ :=
  R.filter (fun r => ¬ (r : ℤ) ∣ v ∧ ¬ (r : ℤ) ∣ N + v)

private theorem exists_puncturePatch_assignment (A₁ A₂ : Finset ℤ) (allowed : ℤ → Finset ℕ)
    (hcard : ∀ v ∈ A₁ ∪ A₂, A₁.card + A₂.card ≤ (allowed v).card) :
    ∃ f : (A₁ : Type) ⊕ (A₂ : Type) → ℕ, Function.Injective f ∧
      (∀ v : A₁, f (Sum.inl v) ∈ allowed v) ∧ (∀ v : A₂, f (Sum.inr v) ∈ allowed v) := by
  classical
  let A := (A₁ : Type) ⊕ (A₂ : Type)
  let row : A → Finset ℕ := Sum.elim (fun v : A₁ => allowed v) (fun v : A₂ => allowed v)
  have hrow (i : A) : Fintype.card A ≤ (row i).card := by
    simp only [A, Fintype.card_sum, Fintype.card_coe]
    cases i with
    | inl v => exact hcard v (mem_union_left _ v.property)
    | inr v => exact hcard v (mem_union_right _ v.property)
  have hHall (s : Finset A) : s.card ≤ (s.biUnion row).card := by
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      exact (Finset.card_le_univ s).trans <| (hrow i).trans <| card_le_card <|
        fun p hp => mem_biUnion.mpr ⟨i, hi, hp⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' row).mp hHall
  exact ⟨f, hf, fun v => hmem (Sum.inl v), fun v => hmem (Sum.inr v)⟩

private theorem puncture_congruence {p : ℕ} {B b N v : ℤ} (h : (p : ℤ) ∣ B - b) :
    ((p : ℤ) ∣ B + v ↔ (p : ℤ) ∣ b + v) ∧
      ((p : ℤ) ∣ N - B + v ↔ (p : ℤ) ∣ N - b + v) := by
  constructor <;> apply dvd_iff_dvd_of_dvd_sub
  · convert h using 1
    ring
  · convert dvd_sub_comm.mp h using 1
    ring





theorem exists_punctured_cover_patch (P R : Finset ℕ) (V : Finset ℤ) (b N : ℤ)
    (hPR : Disjoint P R) (hprime : ∀ p ∈ P ∪ R, p.Prime)
    (hcenters : ∀ p ∈ P, ¬ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ N - b)
    (hrows : ∀ v ∈ V, v ≠ 0 →
      (punctureHoles P V b).card + (punctureHoles P V (N - b)).card ≤
        (puncturePatchPrimes R N v).card) :
    ∃ S ⊆ R, S.card = (punctureHoles P V b).card + (punctureHoles P V (N - b)).card ∧
      ∃ a : ℕ, a < ∏ p ∈ P ∪ S, p ∧
        ∀ k : ℤ, let B := (a : ℤ) + k * (↑(∏ p ∈ P ∪ S, p) : ℤ)
          (∀ p ∈ P, (p : ℤ) ∣ B - b) ∧
          (∀ p ∈ P ∪ S, ¬ (p : ℤ) ∣ B ∧ ¬ (p : ℤ) ∣ N - B) ∧
          (∀ v ∈ V, v ≠ 0 → (∃ p ∈ P ∪ S, (p : ℤ) ∣ B + v) ∧
            (∃ p ∈ P ∪ S, (p : ℤ) ∣ N - B + v)) := by
  classical
  let A₁ := punctureHoles P V b
  let A₂ := punctureHoles P V (N - b)
  let A := (A₁ : Type) ⊕ (A₂ : Type)
  have hmemHole {v c : ℤ} (hv : v ∈ punctureHoles P V c) : v ∈ V ∧ v ≠ 0 :=
    ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  obtain ⟨f, hf, hf₁, hf₂⟩ := exists_puncturePatch_assignment A₁ A₂ (puncturePatchPrimes R N)
    (fun v hv => ((mem_union.mp hv).elim hmemHole hmemHole).elim (hrows v))
  let S := (univ : Finset A).image f
  let U := P ∪ S
  let value : A → ℤ := Sum.elim (fun v : A₁ => -(v : ℤ)) (fun v : A₂ => N + (v : ℤ))
  have hfR (i : A) : f i ∈ R := by
    cases i with
    | inl v => exact (mem_filter.mp (hf₁ v)).1
    | inr v => exact (mem_filter.mp (hf₂ v)).1
  have hS : S ⊆ R := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hfR i
  have hScard : S.card = A₁.card + A₂.card := by
    simp only [S, card_image_of_injective _ hf, card_univ, A, Fintype.card_sum, Fintype.card_coe]
  have hfS (i : A) : f i ∈ S := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hvalues (i : A) : ¬ (f i : ℤ) ∣ value i ∧ ¬ (f i : ℤ) ∣ N - value i := by
    cases i with
    | inl v =>
      simpa [value, sub_eq_add_neg] using (mem_filter.mp (hf₁ v)).2
    | inr v =>
      have hs : N - (N + (v : ℤ)) = -(v : ℤ) := by ring
      simpa [value, hs, and_comm] using (mem_filter.mp (hf₂ v)).2
  let residueValue (p : U) : ℤ :=
    if hp : (p : ℕ) ∈ P then b
    else value (Classical.choose (mem_image.mp ((mem_union.mp p.property).resolve_left hp)))
  let residue : ResidueChoices U := fun p => (residueValue p : ZMod (p : ℕ))
  have hprimeU (p : ℕ) (hp : p ∈ U) : p.Prime :=
    hprime p ((mem_union.mp hp).elim (mem_union_left _) (fun hp' => mem_union_right _ (hS hp')))
  obtain ⟨a, ha, hares⟩ := exists_prime_residue_representative U residue hprimeU
  refine ⟨S, hS, hScard, a, ha, fun k => ?_⟩
  let B := (a : ℤ) + k * (↑(∏ p ∈ U, p) : ℤ)
  have hB (p : U) : (B : ZMod (p : ℕ)) = (residueValue p : ZMod (p : ℕ)) := by
    have hz : ((∏ q ∈ U, q : ℕ) : ZMod (p : ℕ)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_prod_of_mem id p.property)
    simp only [B, Int.cast_add, Int.cast_mul, Int.cast_natCast, hz, mul_zero, add_zero]
    exact hares p
  have hkeep (p : ℕ) (hp : p ∈ P) : (p : ℤ) ∣ B - b := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub b B p).mp
    symm
    simpa only [residueValue, dite_eq_left hp] using hB ⟨p, mem_union_left _ hp⟩
  have hpatch (i : A) : (f i : ℤ) ∣ B - value i := by
    let p : U := ⟨f i, mem_union_right _ (hfS i)⟩
    have hnot : (p : ℕ) ∉ P := fun hp => disjoint_left.mp hPR hp (hfR i)
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub (value i) B (f i)).mp
    symm
    have hres : residueValue p = value i := by
      unfold residueValue
      rw [dite_eq_right hnot]
      apply congrArg value
      apply hf
      exact (Classical.choose_spec (mem_image.mp ((mem_union.mp p.property).resolve_left hnot))).2
    exact (hB p).trans (congrArg (fun v : ℤ => (v : ZMod (p : ℕ))) hres)
  refine ⟨hkeep, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · have hcong := puncture_congruence (N := N) (v := 0) (hkeep p hp)
      simp only [add_zero] at hcong
      exact ⟨fun h => (hcenters p hp).1 (hcong.1.mp h), fun h => (hcenters p hp).2 (hcong.2.mp h)⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      have hcong := puncture_congruence (N := N) (v := 0) (hpatch i)
      simp only [add_zero] at hcong
      exact ⟨fun h => (hvalues i).1 (hcong.1.mp h), fun h => (hvalues i).2 (hcong.2.mp h)⟩
  · intro v hv hv₀
    constructor
    · by_cases h : ∃ p ∈ P, (p : ℤ) ∣ b + v
      · obtain ⟨p, hp, hd⟩ := h
        exact ⟨p, mem_union_left _ hp, (puncture_congruence (N := N) (hkeep p hp)).1.mpr hd⟩
      · let i : A := Sum.inl ⟨v, mem_filter.mpr ⟨hv, hv₀, fun p hp hd => h ⟨p, hp, hd⟩⟩⟩
        refine ⟨f i, mem_union_right _ (hfS i), (puncture_congruence (N := N) (hpatch i)).1.mpr ?_⟩
        change (f i : ℤ) ∣ -v + v
        simp
    · by_cases h : ∃ p ∈ P, (p : ℤ) ∣ N - b + v
      · obtain ⟨p, hp, hd⟩ := h
        exact ⟨p, mem_union_left _ hp, (puncture_congruence (hkeep p hp)).2.mpr hd⟩
      · let i : A := Sum.inr ⟨v, mem_filter.mpr ⟨hv, hv₀, fun p hp hd => h ⟨p, hp, hd⟩⟩⟩
        refine ⟨f i, mem_union_right _ (hfS i), (puncture_congruence (hpatch i)).2.mpr ?_⟩
        change (f i : ℤ) ∣ N - (N + v) + v
        rw [show N - (N + v) + v = 0 by ring]
        exact dvd_zero _



theorem exists_int_residue_in_bracket (a L M : ℤ) (hM : 0 < M) :
    ∃ k : ℤ, L ≤ a + k*M ∧ a + k*M < L + M := by
  refine ⟨-((a - L) / M), ?_⟩
  have h : a + (-((a - L) / M))*M = L + (a - L) % M := by
    rw [Int.emod_def]
    ring
  rw [h]
  exact ⟨le_add_of_nonneg_right (Int.emod_nonneg _ hM.ne'),
    by linarith only [Int.emod_lt_of_pos (a - L) hM]⟩


theorem int_gcd_prime_product_eq_one (P : Finset ℕ) (c : ℤ)
    (hprime : ∀ p ∈ P, p.Prime) (h : ∀ p ∈ P, ¬ (p : ℤ) ∣ c) :
    Int.gcd c (↑(∏ p ∈ P, p) : ℤ) = 1 := by
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
  apply Nat.Coprime.prod_right
  intro p hp
  exact ((hprime p hp).coprime_iff_not_dvd.mpr (fun hd => h p hp (Int.natCast_dvd.mpr hd))).symm


theorem one_lt_int_gcd_prime_product (P : Finset ℕ) (c : ℤ)
    (hprime : ∀ p ∈ P, p.Prime) (h : ∃ p ∈ P, (p : ℤ) ∣ c) :
    1 < Int.gcd c (↑(∏ p ∈ P, p) : ℤ) := by
  obtain ⟨p, hp, hd⟩ := h
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  have hpos : 0 < ∏ q ∈ P, q := prod_pos (fun q hq => (hprime q hq).pos)
  have hg := Nat.dvd_gcd (Int.natCast_dvd.mp hd) (dvd_prod_of_mem id hp)
  exact (hprime p hp).one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hpos) hg)

end Goldbach.IsolatedLoggap
