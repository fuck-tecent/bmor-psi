import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Conjectures.QuadraticPrimes.FiConicAux

private lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
  omega

private lemma four_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp : 2 < p) : (4 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod p hp
  have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

private lemma card_filter_sq_eq (p : ℕ) [Fact p.Prime] (hp : 2 < p) (c : ZMod p) :
    ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = c)).card : ℤ) =
      1 + quadraticChar (ZMod p) c := by
  rw [quadraticChar_apply, quadraticCharFun]
  by_cases hc : c = 0
  · subst hc
    rw [if_pos rfl]
    have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = 0) = {0} := by
      ext t
      simp
    rw [hset]
    simp
  · rw [if_neg hc]
    by_cases hsq : IsSquare c
    · rw [if_pos hsq]
      rcases hsq with ⟨r, hr⟩
      have hr2 : r ^ 2 = c := by rw [sq, hr]
      have hr0 : r ≠ 0 := by
        intro h0
        apply hc
        rw [← hr2, h0]
        ring
      have hne : r ≠ -r := by
        intro hneg
        have h2r : (2 : ZMod p) * r = 0 := by
          calc (2 : ZMod p) * r = r + r := by ring
          _ = r + (-r) := by rw [← hneg]
          _ = 0 := by ring
        rcases mul_eq_zero.mp h2r with h2 | hr'
        · exact two_ne_zero_zmod p hp h2
        · exact hr0 hr'
      have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = c) = {r, -r} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hr2, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hne]
      norm_num
    · rw [if_neg hsq]
      have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = c) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ht
        exact hsq ⟨t, by rw [← ht, sq]⟩
      rw [hset]
      simp

private lemma abs_quadraticChar_le_one (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    |((quadraticChar (ZMod p) c : ℤ) : ℝ)| ≤ 1 := by
  rw [quadraticChar_apply, quadraticCharFun]
  split_ifs <;> norm_num

private lemma exists_sq_add_sq_zmod (p : ℕ) [Fact p.Prime] (hp : 2 < p) (b : ZMod p) :
    ∃ s₁ s₂ : ZMod p, s₁ ^ 2 + s₂ ^ 2 = b := by
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let T : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => b - y ^ 2)
  have hS0 : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
  have hfib : (Finset.univ : Finset (ZMod p)).card =
      ∑ c ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = c)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod p => x ^ 2) (t := S)]
    intro x _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have h0card : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0)).card = 1 := by
    have hset : Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0) = {0} := by
      ext x; simp
    rw [hset]; simp
  have hle2 : ∀ c ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = c)).card ≤ 2 := by
    intro c hc
    have hcard := card_filter_sq_eq p hp c
    have hq : quadraticChar (ZMod p) c ≤ 1 := by
      rw [quadraticChar_apply, quadraticCharFun]
      split_ifs <;> omega
    omega
  have hp_le : p ≤ 1 + 2 * (S.erase 0).card := by
    have hfib' : p = 1 + ∑ c ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = c)).card := by
      calc p = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
      _ = ∑ c ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = c)).card := hfib
      _ = 1 + ∑ c ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = c)).card := by
          rw [← Finset.add_sum_erase _ _ hS0, h0card]
    have hsum : ∑ c ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = c)).card ≤
        ∑ _c ∈ S.erase 0, 2 := Finset.sum_le_sum hle2
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    omega
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, hS0⟩
  have hSerase : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem hS0
  have h2S : p < 2 * S.card := by omega
  have hTcard : T.card = S.card := by
    have hTeq : T = S.image (fun z => b - z) := by
      ext z
      simp [S, T]
    rw [hTeq, Finset.card_image_of_injective]
    intro x y hxy
    exact sub_right_inj.mp hxy
  have hinter : 0 < (S ∩ T).card := by
    have hu : (S ∪ T).card ≤ p := by
      calc (S ∪ T).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
      _ = p := ZMod.card p
    have hinc := Finset.card_union_add_card_inter S T
    omega
  rcases Finset.card_pos.mp hinter with ⟨z, hz⟩
  rw [Finset.mem_inter] at hz
  rcases Finset.mem_image.mp hz.1 with ⟨s₁, _, hs₁⟩
  rcases Finset.mem_image.mp hz.2 with ⟨s₂, _, hs₂⟩
  refine ⟨s₁, s₂, ?_⟩
  have heq : s₁ ^ 2 = b - s₂ ^ 2 := by rw [hs₁, ← hs₂]
  linear_combination heq

private lemma card_norm_eq (p : ℕ) [Fact p.Prime] (hp : 2 < p) (b : ZMod p) (hb : b ≠ 0) :
    ((Finset.univ.filter (fun u : ZMod p × ZMod p => u.1 ^ 2 + u.2 ^ 2 = b)).card : ℤ) =
      (p : ℤ) - quadraticChar (ZMod p) (-1) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
  rcases exists_sq_add_sq_zmod p hp b with ⟨s₁, s₂, hs⟩
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun u : ZMod p × ZMod p => u.1 ^ 2 + u.2 ^ 2 = b)
  let T : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p => 1 + t ^ 2 ≠ 0)
  let φ : ZMod p → ZMod p × ZMod p := fun t =>
    (s₁ - 2 * (s₁ + t * s₂) / (1 + t ^ 2), s₂ - 2 * t * (s₁ + t * s₂) / (1 + t ^ 2))
  have hnotmem : (s₁, -s₂) ∉ T.image φ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, ht, hφ⟩
    have ht0 : 1 + t ^ 2 ≠ 0 := (Finset.mem_filter.mp ht).2
    have h1 : s₁ - 2 * (s₁ + t * s₂) / (1 + t ^ 2) = s₁ := congrArg Prod.fst hφ
    have h2' : s₂ - 2 * t * (s₁ + t * s₂) / (1 + t ^ 2) = -s₂ := congrArg Prod.snd hφ
    have hlin : s₁ + t * s₂ = 0 := by
      have hdiv : 2 * (s₁ + t * s₂) / (1 + t ^ 2) = 0 := sub_eq_self.mp h1
      have hmul : 2 * (s₁ + t * s₂) = 0 := (div_eq_zero_iff.mp hdiv).resolve_right ht0
      exact (mul_eq_zero.mp hmul).resolve_left h2
    rw [hlin] at h2'
    have hs2 : s₂ = 0 := by
      have : (2 : ZMod p) * s₂ = 0 := by
        have hsub : s₂ = -s₂ := by simpa using h2'
        calc (2 : ZMod p) * s₂ = s₂ + s₂ := by ring
        _ = s₂ + (-s₂) := by rw [← hsub]
        _ = 0 := by ring
      exact (mul_eq_zero.mp this).resolve_left h2
    have hs1 : s₁ = 0 := by rw [hs2] at hlin; simpa using hlin
    apply hb
    rw [← hs, hs1, hs2]
    ring
  have hinj : Set.InjOn φ T := by
    intro t₁ ht₁ t₂ ht₂ hφ
    have h10 : 1 + t₁ ^ 2 ≠ 0 := (Finset.mem_filter.mp ht₁).2
    have h20 : 1 + t₂ ^ 2 ≠ 0 := (Finset.mem_filter.mp ht₂).2
    have hf1 : s₁ - 2 * (s₁ + t₁ * s₂) / (1 + t₁ ^ 2) = s₁ - 2 * (s₁ + t₂ * s₂) / (1 + t₂ ^ 2) :=
      congrArg Prod.fst hφ
    have hf2 : s₂ - 2 * t₁ * (s₁ + t₁ * s₂) / (1 + t₁ ^ 2) =
        s₂ - 2 * t₂ * (s₁ + t₂ * s₂) / (1 + t₂ ^ 2) := congrArg Prod.snd hφ
    have hd1 : 2 * (s₁ + t₁ * s₂) / (1 + t₁ ^ 2) = 2 * (s₁ + t₂ * s₂) / (1 + t₂ ^ 2) :=
      sub_right_inj.mp hf1
    have hd2 : 2 * t₁ * (s₁ + t₁ * s₂) / (1 + t₁ ^ 2) =
        2 * t₂ * (s₁ + t₂ * s₂) / (1 + t₂ ^ 2) := sub_right_inj.mp hf2
    by_cases hlin1 : s₁ + t₁ * s₂ = 0
    · have hlin2 : s₁ + t₂ * s₂ = 0 := by
        rw [hlin1] at hd1
        have hdiv : 2 * (s₁ + t₂ * s₂) / (1 + t₂ ^ 2) = 0 := by simpa using hd1.symm
        exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right h20)).resolve_left h2
      have hs2 : s₂ ≠ 0 := by
        intro h0
        have hs1 : s₁ = 0 := by rw [h0] at hlin1; simpa using hlin1
        exact hb (by rw [← hs, hs1, h0]; ring)
      have : (t₁ - t₂) * s₂ = 0 := by linear_combination hlin1 - hlin2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs2)
    · have hne0 : 2 * (s₁ + t₁ * s₂) / (1 + t₁ ^ 2) ≠ 0 :=
        div_ne_zero (mul_ne_zero h2 hlin1) h10
      have hmul : t₁ * (2 * (s₁ + t₁ * s₂) / (1 + t₁ ^ 2)) =
          t₂ * (2 * (s₁ + t₁ * s₂) / (1 + t₁ ^ 2)) := by
        calc t₁ * (2 * (s₁ + t₁ * s₂) / (1 + t₁ ^ 2))
            = 2 * t₁ * (s₁ + t₁ * s₂) / (1 + t₁ ^ 2) := by ring
        _ = 2 * t₂ * (s₁ + t₂ * s₂) / (1 + t₂ ^ 2) := hd2
        _ = t₂ * (2 * (s₁ + t₂ * s₂) / (1 + t₂ ^ 2)) := by ring
        _ = t₂ * (2 * (s₁ + t₁ * s₂) / (1 + t₁ ^ 2)) := by rw [← hd1]
      exact mul_right_cancel₀ hne0 hmul
  have hSeq : S = insert (s₁, -s₂) (T.image φ) := by
    ext u
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hu
      by_cases hneg : u = (s₁, -s₂)
      · exact Or.inl hneg
      · right
        by_cases hpos : u = (s₁, s₂)
        · have hs2 : s₂ ≠ 0 := by
            intro h0
            apply hneg
            rw [hpos, h0]
            simp
          refine ⟨-s₁ / s₂, ?_, ?_⟩
          · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1t : 1 + (-s₁ / s₂) ^ 2 = b / s₂ ^ 2 := by
              field_simp [hs2]
              linear_combination hs
            rw [h1t]
            exact div_ne_zero hb (pow_ne_zero 2 hs2)
          · have hlin : s₁ + (-s₁ / s₂) * s₂ = 0 := by field_simp [hs2]; ring
            rw [hpos]
            ext <;> dsimp [φ] <;> rw [hlin] <;> simp
        · have hu1 : u.1 - s₁ ≠ 0 := by
            intro h0
            have heq1 : u.1 = s₁ := sub_eq_zero.mp h0
            have hsq2 : u.2 ^ 2 = s₂ ^ 2 := by
              linear_combination hu - hs - (heq1 |> fun e => by rw [e]; ring : u.1 ^ 2 - s₁ ^ 2 = 0)
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with h2p | h2n
            · exact hpos (Prod.ext heq1 h2p)
            · exact hneg (Prod.ext heq1 h2n)
          let t : ZMod p := (u.2 - s₂) / (u.1 - s₁)
          have ht0 : 1 + t ^ 2 ≠ 0 := by
            intro h0
            have hnv : (u.1 - s₁) ^ 2 + (u.2 - s₂) ^ 2 = 0 := by
              have hmul : (1 + t ^ 2) * (u.1 - s₁) ^ 2 = 0 := by rw [h0, zero_mul]
              dsimp [t] at hmul
              field_simp [hu1] at hmul
              linear_combination hmul
            have hdot : s₁ * (u.1 - s₁) + s₂ * (u.2 - s₂) = 0 := by
              have h2dot : (2 : ZMod p) * (s₁ * (u.1 - s₁) + s₂ * (u.2 - s₂)) = 0 := by
                linear_combination hu - hs - hnv
              exact (mul_eq_zero.mp h2dot).resolve_left h2
            have hzero : (u.1 - s₁) ^ 2 * b = 0 := by
              calc (u.1 - s₁) ^ 2 * b
                  = (u.1 - s₁) ^ 2 * (s₁ ^ 2 + s₂ ^ 2) := by rw [hs]
              _ = (s₁ * (u.1 - s₁)) ^ 2 + s₂ ^ 2 * (u.1 - s₁) ^ 2 := by ring
              _ = (-s₂ * (u.2 - s₂)) ^ 2 + s₂ ^ 2 * (u.1 - s₁) ^ 2 := by
                    have : s₁ * (u.1 - s₁) = -s₂ * (u.2 - s₂) := by linear_combination hdot
                    rw [this]
              _ = s₂ ^ 2 * ((u.1 - s₁) ^ 2 + (u.2 - s₂) ^ 2) := by ring
              _ = 0 := by rw [hnv, mul_zero]
            exact mul_ne_zero (pow_ne_zero 2 hu1) hb hzero
          refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht0⟩, ?_⟩
          have hnv : (u.1 - s₁) ^ 2 + (u.2 - s₂) ^ 2 ≠ 0 := by
            intro h0
            apply ht0
            dsimp [t]
            field_simp [hu1]
            linear_combination h0
          have hrel : (u.1 - s₁) ^ 2 + (u.2 - s₂) ^ 2 =
              -2 * (s₁ * (u.1 - s₁) + s₂ * (u.2 - s₂)) := by
            linear_combination hu - hs
          have ht_eq : 1 + t ^ 2 = ((u.1 - s₁) ^ 2 + (u.2 - s₂) ^ 2) / (u.1 - s₁) ^ 2 := by
            dsimp [t]
            field_simp [hu1]
          ext
          · dsimp [φ]
            rw [ht_eq]
            dsimp [t]
            field_simp [hnv, hu1]
            linear_combination -(u.1 - s₁) * hrel
          · dsimp [φ]
            rw [ht_eq]
            dsimp [t]
            field_simp [hnv, hu1]
            linear_combination -(u.2 - s₂) * hrel
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · dsimp; linear_combination hs
      · have ht0 : 1 + t ^ 2 ≠ 0 := (Finset.mem_filter.mp ht).2
        dsimp [φ]
        field_simp [ht0]
        linear_combination (1 + t ^ 2) ^ 2 * hs
  have hScard : S.card = T.card + 1 := by
    rw [hSeq, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj]
  have hTcomp : T.card + (Finset.univ.filter (fun t : ZMod p => t ^ 2 = -1)).card = p := by
    have hcompl : Finset.univ.filter (fun t : ZMod p => t ^ 2 = -1) =
        Finset.univ.filter (fun t : ZMod p => ¬ (1 + t ^ 2 ≠ 0)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      constructor
      · intro h; rw [h]; ring
      · intro h; linear_combination h
    rw [hcompl]
    dsimp [T]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∑ t : ZMod p, ((if 1 + t ^ 2 ≠ 0 then 1 else 0) +
        (if ¬ (1 + t ^ 2 ≠ 0) then 1 else 0)) = ∑ _t : ZMod p, 1 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : 1 + t ^ 2 ≠ 0 <;> simp [ht]
    rw [h1]
    simp [ZMod.card]
  have hsq1 := card_filter_sq_eq p hp (-1)
  have hTcast : (T.card : ℤ) + ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = -1)).card : ℤ) =
      (p : ℤ) := by exact_mod_cast hTcomp
  have hScast : (S.card : ℤ) = (T.card : ℤ) + 1 := by exact_mod_cast hScard
  linarith

private lemma card_norm_zero_le (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ((Finset.univ.filter (fun u : ZMod p × ZMod p => u.1 ^ 2 + u.2 ^ 2 = 0)).card : ℝ) ≤
      2 * (p : ℝ) := by
  have hsum : (Finset.univ.filter (fun u : ZMod p × ZMod p => u.1 ^ 2 + u.2 ^ 2 = 0)).card =
      ∑ u₁ : ZMod p, (Finset.univ.filter (fun u₂ : ZMod p => u₂ ^ 2 = -(u₁ ^ 2))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    have hiff : u₁ ^ 2 + u₂ ^ 2 = 0 ↔ u₂ ^ 2 = -(u₁ ^ 2) := by
      constructor <;> intro h <;> linear_combination h
    simp [hiff]
  have hle : (Finset.univ.filter (fun u : ZMod p × ZMod p => u.1 ^ 2 + u.2 ^ 2 = 0)).card ≤
      2 * p := by
    rw [hsum]
    calc ∑ u₁ : ZMod p, (Finset.univ.filter (fun u₂ : ZMod p => u₂ ^ 2 = -(u₁ ^ 2))).card
        ≤ ∑ _u₁ : ZMod p, 2 := by
          refine Finset.sum_le_sum fun u₁ _ => ?_
          have hcard := card_filter_sq_eq p hp (-(u₁ ^ 2))
          have hq : quadraticChar (ZMod p) (-(u₁ ^ 2)) ≤ 1 := by
            rw [quadraticChar_apply, quadraticCharFun]
            split_ifs <;> omega
          omega
    _ = 2 * p := by simp [ZMod.card, mul_comm]
  exact_mod_cast hle

private lemma card_circle_inter_shifted (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (w : ZMod p × ZMod p) (b₁ b₂ : ZMod p) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    ((Finset.univ.filter (fun u : ZMod p × ZMod p =>
        u.1 ^ 2 + u.2 ^ 2 = b₁ ∧ (u - w).1 ^ 2 + (u - w).2 ^ 2 = b₂)).card : ℤ) =
      if w = 0 then (if b₁ = b₂ then (p : ℤ) - quadraticChar (ZMod p) (-1) else 0)
      else if w.1 ^ 2 + w.2 ^ 2 = 0 then (if b₁ = b₂ then 0 else 1)
      else 1 + quadraticChar (ZMod p) (4 * b₁ * b₂ - ((w.1 ^ 2 + w.2 ^ 2) - b₁ - b₂) ^ 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod p hp
  by_cases hw0 : w = 0
  · subst hw0
    rw [if_pos rfl]
    by_cases hbb : b₁ = b₂
    · subst hbb
      rw [if_pos rfl]
      have hset : Finset.univ.filter (fun u : ZMod p × ZMod p =>
          u.1 ^ 2 + u.2 ^ 2 = b₁ ∧ (u - 0).1 ^ 2 + (u - 0).2 ^ 2 = b₁) =
          Finset.univ.filter (fun u : ZMod p × ZMod p => u.1 ^ 2 + u.2 ^ 2 = b₁) := by
        ext u; simp
      rw [hset]
      exact card_norm_eq p hp b₁ hb₁
    · rw [if_neg hbb]
      have hset : Finset.univ.filter (fun u : ZMod p × ZMod p =>
          u.1 ^ 2 + u.2 ^ 2 = b₁ ∧ (u - 0).1 ^ 2 + (u - 0).2 ^ 2 = b₂) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, Finset.notMem_empty,
          iff_false]
        rintro ⟨h1, h2'⟩
        exact hbb (h1.symm.trans h2')
      rw [hset]; simp
  · rw [if_neg hw0]
    by_cases hnw : w.1 ^ 2 + w.2 ^ 2 = 0
    · rw [if_pos hnw]
      have hw1 : w.1 ≠ 0 := by
        intro h0
        have hw2 : w.2 = 0 := sq_eq_zero_iff.mp (by rw [h0] at hnw; simpa using hnw)
        exact hw0 (Prod.ext h0 hw2)
      have hw2 : w.2 ≠ 0 := by
        intro h0
        have hw1' : w.1 = 0 := sq_eq_zero_iff.mp (by rw [h0] at hnw; simpa using hnw)
        exact hw0 (Prod.ext hw1' h0)
      by_cases hbb : b₁ = b₂
      · subst hbb
        rw [if_pos rfl]
        have hset : Finset.univ.filter (fun u : ZMod p × ZMod p =>
            u.1 ^ 2 + u.2 ^ 2 = b₁ ∧ (u - w).1 ^ 2 + (u - w).2 ^ 2 = b₁) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_sub, Prod.snd_sub,
            Finset.notMem_empty, iff_false]
          rintro ⟨hu1, hu2⟩
          have hdot : u.1 * w.1 + u.2 * w.2 = 0 := by
            have h2d : (2 : ZMod p) * (u.1 * w.1 + u.2 * w.2) = 0 := by
              linear_combination hu1 + hnw - hu2
            exact (mul_eq_zero.mp h2d).resolve_left h2
          have hzero : w.1 ^ 2 * b₁ = 0 := by
            calc w.1 ^ 2 * b₁ = w.1 ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by rw [hu1]
            _ = (u.1 * w.1) ^ 2 + w.1 ^ 2 * u.2 ^ 2 := by ring
            _ = (-u.2 * w.2) ^ 2 + w.1 ^ 2 * u.2 ^ 2 := by
                  have : u.1 * w.1 = -u.2 * w.2 := by linear_combination hdot
                  rw [this]
            _ = u.2 ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by ring
            _ = 0 := by rw [hnw, mul_zero]
          exact mul_ne_zero (pow_ne_zero 2 hw1) hb₁ hzero
        rw [hset]; simp
      · rw [if_neg hbb]
        have hdiff : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hbb
        let u₂₀ : ZMod p := ((b₁ - b₂) ^ 2 - 4 * b₁ * w.1 ^ 2) / (4 * (b₁ - b₂) * w.2)
        let u₁₀ : ZMod p := ((b₁ - b₂) - 2 * w.2 * u₂₀) / (2 * w.1)
        have hset : Finset.univ.filter (fun u : ZMod p × ZMod p =>
            u.1 ^ 2 + u.2 ^ 2 = b₁ ∧ (u - w).1 ^ 2 + (u - w).2 ^ 2 = b₂) = {(u₁₀, u₂₀)} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_sub, Prod.snd_sub,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hu1, hu2⟩
            have hlin : 2 * (u.1 * w.1 + u.2 * w.2) = b₁ - b₂ := by
              linear_combination hu1 + hnw - hu2
            have hu2eq : u.2 = u₂₀ := by
              have hnum : 4 * (b₁ - b₂) * w.2 * u.2 = (b₁ - b₂) ^ 2 - 4 * b₁ * w.1 ^ 2 := by
                have h2u1 : 2 * w.1 * u.1 = (b₁ - b₂) - 2 * w.2 * u.2 := by
                  linear_combination hlin
                have hsq := congrArg (fun z => z ^ 2) h2u1
                linear_combination hsq - 4 * w.1 ^ 2 * hu1 + 4 * u.2 ^ 2 * hnw
              have hden : 4 * (b₁ - b₂) * w.2 ≠ 0 := mul_ne_zero (mul_ne_zero h4 hdiff) hw2
              dsimp [u₂₀]
              exact eq_div_of_mul_eq hden (by linear_combination hnum)
            have hu1eq : u.1 = u₁₀ := by
              have hden : 2 * w.1 ≠ 0 := mul_ne_zero h2 hw1
              dsimp [u₁₀]
              rw [← hu2eq]
              exact eq_div_of_mul_eq hden (by linear_combination hlin)
            exact Prod.ext hu1eq hu2eq
          · rintro rfl
            have hden2 : 4 * (b₁ - b₂) * w.2 ≠ 0 := mul_ne_zero (mul_ne_zero h4 hdiff) hw2
            have hden1 : 2 * w.1 ≠ 0 := mul_ne_zero h2 hw1
            have hmul2 : 4 * (b₁ - b₂) * w.2 * u₂₀ = (b₁ - b₂) ^ 2 - 4 * b₁ * w.1 ^ 2 := by
              dsimp [u₂₀]; field_simp [hden2]
            have hmul1 : 2 * w.1 * u₁₀ = (b₁ - b₂) - 2 * w.2 * u₂₀ := by
              dsimp [u₁₀]; field_simp [hden1]
            have hsq1 : (2 * w.1) ^ 2 * (u₁₀ ^ 2 + u₂₀ ^ 2 - b₁) = 0 := by
              have hsq := congrArg (fun z => z ^ 2) hmul1
              linear_combination hsq + 4 * u₂₀ ^ 2 * hnw - hmul2
            have hu1' : u₁₀ ^ 2 + u₂₀ ^ 2 = b₁ := by
              exact sub_eq_zero.mp ((mul_eq_zero.mp hsq1).resolve_left (pow_ne_zero 2 hden1))
            refine ⟨hu1', ?_⟩
            linear_combination hu1' + hnw - hmul1
        rw [hset]; simp
    · rw [if_neg hnw]
      let W : ZMod p := w.1 ^ 2 + w.2 ^ 2
      let s : ZMod p := (W + b₁ - b₂) / 2
      let D : ZMod p := 4 * b₁ * b₂ - (W - b₁ - b₂) ^ 2
      let A := Finset.univ.filter (fun v : ZMod p => v ^ 2 = D)
      let B := Finset.univ.filter (fun u : ZMod p × ZMod p =>
        u.1 ^ 2 + u.2 ^ 2 = b₁ ∧ (u - w).1 ^ 2 + (u - w).2 ^ 2 = b₂)
      have hcard : B.card = A.card := by
        refine Finset.card_bij
          (fun (u : ZMod p × ZMod p) _ => 2 * (u.2 * w.1 - u.1 * w.2)) ?_ ?_ ?_
        · intro u hu
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_sub,
            Prod.snd_sub] at hu
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, D, W]
          have hdot : 2 * (u.1 * w.1 + u.2 * w.2) = (w.1 ^ 2 + w.2 ^ 2) + b₁ - b₂ := by
            linear_combination hu.1 - hu.2
          have hbf : (2 * (u.1 * w.1 + u.2 * w.2)) ^ 2 + (2 * (u.2 * w.1 - u.1 * w.2)) ^ 2 =
              4 * (w.1 ^ 2 + w.2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := by ring
          rw [hdot, hu.1] at hbf
          linear_combination hbf
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_sub,
            Prod.snd_sub] at hu₁ hu₂
          have hdot1 : 2 * (u₁.1 * w.1 + u₁.2 * w.2) = W + b₁ - b₂ := by
            dsimp [W]; linear_combination hu₁.1 - hu₁.2
          have hdot2 : 2 * (u₂.1 * w.1 + u₂.2 * w.2) = W + b₁ - b₂ := by
            dsimp [W]; linear_combination hu₂.1 - hu₂.2
          have hd : u₁.1 * w.1 + u₁.2 * w.2 = u₂.1 * w.1 + u₂.2 * w.2 :=
            mul_left_cancel₀ h2 (hdot1.trans hdot2.symm)
          have hc : u₁.2 * w.1 - u₁.1 * w.2 = u₂.2 * w.1 - u₂.1 * w.2 :=
            mul_left_cancel₀ h2 heq
          have h1 : W * (u₁.1 - u₂.1) = 0 := by
            dsimp [W]
            linear_combination w.1 * hd - w.2 * hc
          have h2' : W * (u₁.2 - u₂.2) = 0 := by
            dsimp [W]
            linear_combination w.2 * hd + w.1 * hc
          exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hnw))
            (sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hnw))
        · intro v hv
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, D, W] at hv
          let t : ZMod p := v / 2
          let u : ZMod p × ZMod p := ((s * w.1 - t * w.2) / W, (s * w.2 + t * w.1) / W)
          refine ⟨u, ?_, ?_⟩
          · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_sub,
              Prod.snd_sub]
            have h2s : 2 * s = W + b₁ - b₂ := by dsimp [s]; field_simp [h2]
            have h2t : 2 * t = v := by dsimp [t]; field_simp [h2]
            have hst : 4 * (s ^ 2 + t ^ 2) = 4 * W * b₁ := by
              have h1 : (2 * s) ^ 2 + (2 * t) ^ 2 = (W + b₁ - b₂) ^ 2 + D := by
                rw [h2s, h2t, hv]
              dsimp [D, W] at h1 ⊢
              linear_combination h1
            have hst' : s ^ 2 + t ^ 2 = W * b₁ := by
              have : (4 : ZMod p) * (s ^ 2 + t ^ 2 - W * b₁) = 0 := by linear_combination hst
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h4)
            have hW_ne : W ≠ 0 := hnw
            have hu1 : u.1 ^ 2 + u.2 ^ 2 = b₁ := by
              dsimp [u]
              rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hW_ne)]
              have hW : w.1 ^ 2 + w.2 ^ 2 = W := rfl
              calc (s * w.1 - t * w.2) ^ 2 + (s * w.2 + t * w.1) ^ 2
                  = (w.1 ^ 2 + w.2 ^ 2) * (s ^ 2 + t ^ 2) := by ring
              _ = W * (W * b₁) := by rw [hW, hst']
              _ = b₁ * W ^ 2 := by ring
            have hdot : u.1 * w.1 + u.2 * w.2 = s := by
              dsimp [u]
              have hcomb : (s * w.1 - t * w.2) / W * w.1 + (s * w.2 + t * w.1) / W * w.2 =
                  ((s * w.1 - t * w.2) * w.1 + (s * w.2 + t * w.1) * w.2) / W := by ring
              rw [hcomb, div_eq_iff hW_ne]
              have hW : w.1 ^ 2 + w.2 ^ 2 = W := rfl
              calc (s * w.1 - t * w.2) * w.1 + (s * w.2 + t * w.1) * w.2
                  = s * (w.1 ^ 2 + w.2 ^ 2) := by ring
              _ = s * W := by rw [hW]
            refine ⟨hu1, ?_⟩
            have hW : w.1 ^ 2 + w.2 ^ 2 = W := rfl
            linear_combination hu1 + hW - 2 * hdot - h2s
          · have hW_ne : W ≠ 0 := hnw
            dsimp [u, t]
            have hcomb : 2 * ((s * w.2 + v / 2 * w.1) / W * w.1 - (s * w.1 - v / 2 * w.2) / W * w.2) =
                (2 * ((s * w.2 + v / 2 * w.1) * w.1 - (s * w.1 - v / 2 * w.2) * w.2)) / W := by ring
            rw [hcomb, div_eq_iff hW_ne]
            have hW : w.1 ^ 2 + w.2 ^ 2 = W := rfl
            have h2v : 2 * (v / 2) = v := by field_simp [h2]
            calc 2 * ((s * w.2 + v / 2 * w.1) * w.1 - (s * w.1 - v / 2 * w.2) * w.2)
                = (2 * (v / 2)) * (w.1 ^ 2 + w.2 ^ 2) := by ring
            _ = v * W := by rw [h2v, hW]
      rw [hcard]
      exact card_filter_sq_eq p hp D

private lemma part1_circle_inter (p : ℕ) [Fact p.Prime] (a : ZMod p) (hp : 2 < p) (ha : a ≠ 0) :
    let V := ZMod p × ZMod p
    let N := fun x : V => x.1 ^ 2 + x.2 ^ 2
    let U := Finset.univ.filter (fun x => N x ≠ 0)
    let b := fun x => a / N x
    let D := fun x z => 4 * b x * b z - (N (x - z) - b x - b z) ^ 2
    let χ := quadraticChar (ZMod p)
    ∀ x ∈ U, ∀ z ∈ U,
      ((Finset.univ.filter (fun y : V => N (y - x) = b x ∧ N (y - z) = b z)).card : ℤ) =
        if x = z then (p : ℤ) - χ (-1)
        else if N (x - z) = 0 then (if b x = b z then 0 else 1)
        else 1 + χ (D x z) := by
  intro V N U b D χ x hx z hz
  have hNx : N x ≠ 0 := (Finset.mem_filter.mp hx).2
  have hNz : N z ≠ 0 := (Finset.mem_filter.mp hz).2
  have hbx : b x ≠ 0 := div_ne_zero ha hNx
  have hbz : b z ≠ 0 := div_ne_zero ha hNz
  have hshift :
      (Finset.univ.filter (fun y : V => N (y - x) = b x ∧ N (y - z) = b z)).card =
      (Finset.univ.filter (fun u : V => N u = b x ∧ N (u - (z - x)) = b z)).card := by
    refine Finset.card_bij (fun y _ => y - x) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have heq : y - x - (z - x) = y - z := by abel
      rw [heq]
      exact hy.2
    · intro y₁ _ y₂ _ h
      exact sub_left_inj.mp h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨u + x, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : u + x - x = u := by abel
      have h2 : u + x - z = u - (z - x) := by abel
      rw [h1, h2]
      exact hu
  rw [hshift]
  have hmain := card_circle_inter_shifted p hp (z - x) (b x) (b z) hbx hbz
  have hNsymm : (z - x).1 ^ 2 + (z - x).2 ^ 2 = N (x - z) := by
    have h1 : (z - x).1 = z.1 - x.1 := rfl
    have h2 : (z - x).2 = z.2 - x.2 := rfl
    have h3 : (x - z).1 = x.1 - z.1 := rfl
    have h4 : (x - z).2 = x.2 - z.2 := rfl
    dsimp [N]
    rw [h1, h2, h3, h4]
    ring
  have hw_iff : z - x = 0 ↔ x = z := by
    constructor
    · intro h; exact (sub_eq_zero.mp h).symm
    · intro h; rw [h, sub_self]
  rw [hmain]
  by_cases hxz : x = z
  · rw [if_pos (hw_iff.mpr hxz), if_pos hxz, if_pos (congrArg b hxz)]
  · rw [if_neg (mt hw_iff.mp hxz), if_neg hxz, hNsymm]

private lemma l2_add_le {α : Type*} [Fintype α] (u v : α → ℂ) :
    Real.sqrt (∑ x, ‖u x + v x‖ ^ 2) ≤
      Real.sqrt (∑ x, ‖u x‖ ^ 2) + Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
  have h1 : 0 ≤ ∑ x, ‖u x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrhs : 0 ≤ Real.sqrt (∑ x, ‖u x‖ ^ 2) + Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs, ?_⟩
  have hcs : ∑ x, ‖u x‖ * ‖v x‖ ≤ Real.sqrt (∑ x, ‖u x‖ ^ 2) * Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖)
      (fun x => ‖v x‖))
  calc ∑ x, ‖u x + v x‖ ^ 2
      ≤ ∑ x, (‖u x‖ + ‖v x‖) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        have htri : ‖u x + v x‖ ≤ ‖u x‖ + ‖v x‖ := norm_add_le _ _
        nlinarith [norm_nonneg (u x + v x), norm_nonneg (u x), norm_nonneg (v x)]
  _ = (∑ x, ‖u x‖ ^ 2) + 2 * (∑ x, ‖u x‖ * ‖v x‖) + ∑ x, ‖v x‖ ^ 2 := by
        simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  _ ≤ (∑ x, ‖u x‖ ^ 2) + 2 * (Real.sqrt (∑ x, ‖u x‖ ^ 2) * Real.sqrt (∑ x, ‖v x‖ ^ 2)) +
        ∑ x, ‖v x‖ ^ 2 := by linarith
  _ = (Real.sqrt (∑ x, ‖u x‖ ^ 2) + Real.sqrt (∑ x, ‖v x‖ ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
        ring

private lemma schur_quad_form {α : Type*} (s : Finset α) (M : α → α → ℝ)
    (hMsym : ∀ x ∈ s, ∀ z ∈ s, M x z = M z x) (C : ℝ)
    (hC : ∀ x ∈ s, ∑ z ∈ s, |M x z| ≤ C) (g : α → ℂ) :
    ‖∑ x ∈ s, ∑ z ∈ s, (M x z : ℂ) * g x * starRingEnd ℂ (g z)‖ ≤
      C * ∑ x ∈ s, ‖g x‖ ^ 2 := by
  have h1 : ‖∑ x ∈ s, ∑ z ∈ s, (M x z : ℂ) * g x * starRingEnd ℂ (g z)‖ ≤
      ∑ x ∈ s, ∑ z ∈ s, |M x z| * (‖g x‖ * ‖g z‖) := by
    calc ‖∑ x ∈ s, ∑ z ∈ s, (M x z : ℂ) * g x * starRingEnd ℂ (g z)‖
        ≤ ∑ x ∈ s, ‖∑ z ∈ s, (M x z : ℂ) * g x * starRingEnd ℂ (g z)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ s, ∑ z ∈ s, ‖(M x z : ℂ) * g x * starRingEnd ℂ (g z)‖ :=
          Finset.sum_le_sum fun x _ => norm_sum_le _ _
    _ = ∑ x ∈ s, ∑ z ∈ s, |M x z| * (‖g x‖ * ‖g z‖) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
          ring
  have h2 : 2 * ∑ x ∈ s, ∑ z ∈ s, |M x z| * (‖g x‖ * ‖g z‖) ≤
      (∑ x ∈ s, ∑ z ∈ s, |M x z| * ‖g x‖ ^ 2) + (∑ x ∈ s, ∑ z ∈ s, |M x z| * ‖g z‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have hab : 2 * (‖g x‖ * ‖g z‖) ≤ ‖g x‖ ^ 2 + ‖g z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g x‖ - ‖g z‖)]
    nlinarith [abs_nonneg (M x z)]
  have hrow : ∑ x ∈ s, ∑ z ∈ s, |M x z| * ‖g x‖ ^ 2 ≤ C * ∑ x ∈ s, ‖g x‖ ^ 2 := by
    calc ∑ x ∈ s, ∑ z ∈ s, |M x z| * ‖g x‖ ^ 2
        = ∑ x ∈ s, (∑ z ∈ s, |M x z|) * ‖g x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ x ∈ s, C * ‖g x‖ ^ 2 :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hC x hx) (sq_nonneg _)
    _ = C * ∑ x ∈ s, ‖g x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  have hcol : ∑ x ∈ s, ∑ z ∈ s, |M x z| * ‖g z‖ ^ 2 ≤ C * ∑ x ∈ s, ‖g x‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ z ∈ s, ∑ x ∈ s, |M x z| * ‖g z‖ ^ 2
        = ∑ z ∈ s, ∑ x ∈ s, |M z x| * ‖g z‖ ^ 2 := by
          refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun x hx => ?_
          rw [hMsym x hx z hz]
    _ ≤ C * ∑ z ∈ s, ‖g z‖ ^ 2 := by
          calc ∑ z ∈ s, ∑ x ∈ s, |M z x| * ‖g z‖ ^ 2
              = ∑ z ∈ s, (∑ x ∈ s, |M z x|) * ‖g z‖ ^ 2 := by
                refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ z ∈ s, C * ‖g z‖ ^ 2 :=
                Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hC z hz) (sq_nonneg _)
          _ = C * ∑ z ∈ s, ‖g z‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  linarith

private lemma sum_norm_sq_eq_re_double {α β : Type*} (s : Finset α) (t : Finset β)
    (M : α → β → ℝ) (g : β → ℂ) :
    ∑ y ∈ s, ‖∑ x ∈ t, (M y x : ℂ) * g x‖ ^ 2 =
      (∑ x ∈ t, ∑ z ∈ t, ((∑ y ∈ s, M y x * M y z : ℝ) : ℂ) * g x * starRingEnd ℂ (g z)).re := by
  have hterm : ∀ y ∈ s,
      (‖∑ x ∈ t, (M y x : ℂ) * g x‖ ^ 2 : ℝ) =
        ((∑ x ∈ t, ∑ z ∈ t, ((M y x * M y z : ℝ) : ℂ) * g x * starRingEnd ℂ (g z))).re := by
    intro y _
    have hns : (‖∑ x ∈ t, (M y x : ℂ) * g x‖ ^ 2 : ℝ) =
        Complex.normSq (∑ x ∈ t, (M y x : ℂ) * g x) := (Complex.normSq_eq_norm_sq _).symm
    have hmc : ((Complex.normSq (∑ x ∈ t, (M y x : ℂ) * g x) : ℝ) : ℂ) =
        (∑ x ∈ t, (M y x : ℂ) * g x) * starRingEnd ℂ (∑ z ∈ t, (M y z : ℂ) * g z) :=
      (Complex.mul_conj _).symm
    have hre := congrArg Complex.re hmc
    rw [Complex.ofReal_re] at hre
    rw [hns, hre]
    congr 1
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]

private lemma part2_spectral_bound (p : ℕ) [Fact p.Prime] (a : ZMod p) (hp : 2 < p) (ha : a ≠ 0) :
    let V := ZMod p × ZMod p
    let N := fun x : V => x.1 ^ 2 + x.2 ^ 2
    let U := Finset.univ.filter (fun x => N x ≠ 0)
    let b := fun x => a / N x
    let D := fun x z => 4 * b x * b z - (N (x - z) - b x - b z) ^ 2
    let χ := quadraticChar (ZMod p)
    let K := fun (f : V → ℂ) (x : V) =>
      (∑ y : V, if N x * N (y - x) = a then f y else 0) / (p : ℂ)
    let J := fun f : V → ℂ => (∑ y, f y) / (p : ℂ) ^ 2
    let L := fun f : V → ℂ => Real.sqrt ((∑ x, ‖f x‖ ^ 2) / (p : ℝ) ^ 2)
    ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      (∀ x ∈ U, ∃ bad : Finset V, (bad.card : ℝ) ≤ B * p ∧
        ∀ y ∈ U, y ∉ bad → |(((∑ z ∈ U, χ (D x z * D y z)) : ℤ) : ℝ)| ≤ A * p * Real.sqrt p) →
      ∀ f : V → ℂ, L (fun x => K f x - J f) ≤
        (10 + A + B) * (p : ℝ) ^ (-(1 : ℝ) / 8) * L f := by
  intro V N U b D χ K J L A B hA hB hweil f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hcardV : (Fintype.card V : ℝ) = (p : ℝ) ^ 2 := by
    simp [V, Fintype.card_prod, ZMod.card, sq]
  have hcardU_le : (U.card : ℝ) ≤ (p : ℝ) ^ 2 := by
    calc (U.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ U
    _ = (p : ℝ) ^ 2 := hcardV
  have hpart1 := part1_circle_inter p a hp ha
  -- Step 1: Zero rows (x not in U)
  have hzero_rows :
      ∑ x ∈ Finset.univ.filter (fun x : V => ¬ (N x ≠ 0)), ‖K f x - J f‖ ^ 2 ≤
        (2 / (p : ℝ)) * ∑ y : V, ‖f y‖ ^ 2 := by
    have hJ_le : ‖J f‖ ^ 2 ≤ (1 / (p : ℝ) ^ 2) * ∑ y : V, ‖f y‖ ^ 2 := by
      have hnormJ : ‖J f‖ = ‖∑ y : V, f y‖ / (p : ℝ) ^ 2 := by
        dsimp [J]
        rw [norm_div, norm_pow, Complex.norm_natCast]
      rw [hnormJ, div_pow]
      have hcs : ‖∑ y : V, f y‖ ^ 2 ≤ (p : ℝ) ^ 2 * ∑ y : V, ‖f y‖ ^ 2 := by
        have htri : ‖∑ y : V, f y‖ ≤ ∑ y : V, 1 * ‖f y‖ := by
          simpa using (norm_sum_le (Finset.univ : Finset V) f)
        have hsq : ‖∑ y : V, f y‖ ^ 2 ≤ (∑ y : V, (1 : ℝ) * ‖f y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
          (fun _ => (1 : ℝ)) (fun y => ‖f y‖)
        have hone : ∑ _y : V, (1 : ℝ) ^ 2 = (p : ℝ) ^ 2 := by
          simpa [Finset.sum_const] using hcardV
        rw [hone] at hcs'
        linarith
      have hp4 : (0 : ℝ) < ((p : ℝ) ^ 2) ^ 2 := by positivity
      rw [div_le_iff₀ hp4]
      have hsimp : (1 / (p : ℝ) ^ 2 * ∑ y : V, ‖f y‖ ^ 2) * ((p : ℝ) ^ 2) ^ 2 =
          (p : ℝ) ^ 2 * ∑ y : V, ‖f y‖ ^ 2 := by field_simp [hp_ne]
      rw [hsimp]
      exact hcs
    have hcomp_eq : ∀ x ∈ Finset.univ.filter (fun x : V => ¬ (N x ≠ 0)),
        ‖K f x - J f‖ ^ 2 = ‖J f‖ ^ 2 := by
      intro x hx
      have hNx0 : N x = 0 := not_not.mp (Finset.mem_filter.mp hx).2
      have hKx0 : K f x = 0 := by
        dsimp [K]
        have hsum0 : ∑ y : V, (if N x * N (y - x) = a then f y else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          rw [hNx0, zero_mul, if_neg ha.symm]
        rw [hsum0, zero_div]
      rw [hKx0, zero_sub, norm_neg]
    rw [Finset.sum_congr rfl hcomp_eq, Finset.sum_const, nsmul_eq_mul]
    have hcard0 : ((Finset.univ.filter (fun x : V => ¬ (N x ≠ 0))).card : ℝ) ≤ 2 * (p : ℝ) := by
      have heq : Finset.univ.filter (fun x : V => ¬ (N x ≠ 0)) =
          Finset.univ.filter (fun x : V => x.1 ^ 2 + x.2 ^ 2 = 0) := by
        ext x; simp [N]
      rw [heq]
      exact card_norm_zero_le p hp
    have hJnn : 0 ≤ ‖J f‖ ^ 2 := sq_nonneg _
    calc ((Finset.univ.filter (fun x : V => ¬ (N x ≠ 0))).card : ℝ) * ‖J f‖ ^ 2
        ≤ (2 * (p : ℝ)) * ((1 / (p : ℝ) ^ 2) * ∑ y : V, ‖f y‖ ^ 2) :=
          mul_le_mul hcard0 hJ_le hJnn (by positivity)
    _ = (2 / (p : ℝ)) * ∑ y : V, ‖f y‖ ^ 2 := by field_simp [hp_ne]
  -- Step 2: Nonzero rows (x in U) via T T* = (R + H) / p^2
  let M : V → V → ℝ := fun x y => if N x * N (y - x) = a then 1 else 0
  let T : V → V → ℝ := fun x y => M x y / (p : ℝ) - 1 / (p : ℝ) ^ 2
  let g : V → ℂ := fun x => K f x - J f
  have hg_eq : ∀ x ∈ U, g x = ∑ y : V, (T x y : ℂ) * f y := by
    intro x _
    dsimp [g, K, J, T, M]
    rw [div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> push_cast <;> ring
  have hM_iff : ∀ x ∈ U, ∀ y : V, N x * N (y - x) = a ↔ N (y - x) = b x := by
    intro x hx y
    have hNx : N x ≠ 0 := (Finset.mem_filter.mp hx).2
    dsimp [b]
    constructor
    · intro h; exact eq_div_of_mul_eq hNx (by rw [mul_comm]; exact h)
    · intro h; rw [h, mul_div_cancel₀ _ hNx]
  have hrowM : ∀ x ∈ U, ∑ y : V, M x y = (p : ℝ) - ((χ (-1) : ℤ) : ℝ) := by
    intro x hx
    have h1 : ∑ y : V, M x y =
        ((Finset.univ.filter (fun y : V => N (y - x) = b x ∧ N (y - x) = b x)).card : ℝ) := by
      dsimp [M]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : N (y - x) = b x
      · have hm : N x * N (y - x) = a := (hM_iff x hx y).mpr h
        rw [if_pos hm, if_pos ⟨h, h⟩]
        norm_num
      · have hm : ¬ (N x * N (y - x) = a) := mt (hM_iff x hx y).mp h
        rw [if_neg hm, if_neg (fun hp' => h hp'.1)]
        norm_num
    rw [h1]
    have hp1 := hpart1 x hx x hx
    rw [if_pos rfl] at hp1
    exact_mod_cast hp1
  have hgram : ∀ x ∈ U, ∀ z ∈ U,
      (p : ℝ) ^ 2 * ∑ y : V, T x y * T z y =
        (if x = z then (p : ℝ) - ((χ (-1) : ℤ) : ℝ)
         else if N (x - z) = 0 then (if b x = b z then 0 else 1)
         else 1 + ((χ (D x z) : ℤ) : ℝ)) - 1 + 2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ) := by
    intro x hx z hz
    have hexp : ∀ y : V, (p : ℝ) ^ 2 * (T x y * T z y) =
        M x y * M z y - (1 / (p : ℝ)) * M x y - (1 / (p : ℝ)) * M z y + 1 / (p : ℝ) ^ 2 := by
      intro y
      dsimp [T]
      field_simp [hp_ne]
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun y _ => hexp y)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hMM : ∑ y : V, M x y * M z y =
        if x = z then (p : ℝ) - ((χ (-1) : ℤ) : ℝ)
        else if N (x - z) = 0 then (if b x = b z then 0 else 1)
        else 1 + ((χ (D x z) : ℤ) : ℝ) := by
      have hcard : ∑ y : V, M x y * M z y =
          ((Finset.univ.filter (fun y : V => N (y - x) = b x ∧ N (y - z) = b z)).card : ℝ) := by
        dsimp [M]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : N (y - x) = b x <;> by_cases h2 : N (y - z) = b z
        · have h1m := (hM_iff x hx y).mpr h1
          have h2m := (hM_iff z hz y).mpr h2
          rw [if_pos h1m, if_pos h2m, if_pos ⟨h1, h2⟩]
          norm_num
        · have h1m := (hM_iff x hx y).mpr h1
          have h2m := mt (hM_iff z hz y).mp h2
          rw [if_pos h1m, if_neg h2m, if_neg (fun hp' => h2 hp'.2)]
          norm_num
        · have h1m := mt (hM_iff x hx y).mp h1
          have h2m := (hM_iff z hz y).mpr h2
          rw [if_neg h1m, if_pos h2m, if_neg (fun hp' => h1 hp'.1)]
          norm_num
        · have h1m := mt (hM_iff x hx y).mp h1
          have h2m := mt (hM_iff z hz y).mp h2
          rw [if_neg h1m, if_neg h2m, if_neg (fun hp' => h1 hp'.1)]
          norm_num
      rw [hcard]
      have hp1 := hpart1 x hx z hz
      have hp1R : ((Finset.univ.filter (fun y : V => N (y - x) = b x ∧ N (y - z) = b z)).card : ℝ) =
          (((if x = z then (p : ℤ) - χ (-1)
             else if N (x - z) = 0 then (if b x = b z then 0 else 1)
             else 1 + χ (D x z)) : ℤ) : ℝ) := by exact_mod_cast hp1
      rw [hp1R]
      split_ifs <;> push_cast <;> rfl
    have hconst : ∑ _y : V, (1 : ℝ) / (p : ℝ) ^ 2 = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardV]
      field_simp [hp_ne]
    rw [hMM, hrowM x hx, hrowM z hz, hconst]
    field_simp [hp_ne]
    ring
  let H : V → V → ℝ := fun x z => ((χ (D x z) : ℤ) : ℝ)
  let R : V → V → ℝ := fun x z => (p : ℝ) ^ 2 * (∑ y : V, T x y * T z y) - H x z
  have hDsym : ∀ x z : V, D x z = D z x := by
    intro x z
    have h1 : (x - z).1 = x.1 - z.1 := rfl
    have h2 : (x - z).2 = x.2 - z.2 := rfl
    have h3 : (z - x).1 = z.1 - x.1 := rfl
    have h4 : (z - x).2 = z.2 - x.2 := rfl
    dsimp [D, b, N]
    rw [h1, h2, h3, h4]
    ring
  have hHsym : ∀ x ∈ U, ∀ z ∈ U, H x z = H z x := by
    intro x _ z _
    dsimp [H]
    rw [hDsym x z]
  have hRsym : ∀ x ∈ U, ∀ z ∈ U, R x z = R z x := by
    intro x hx z hz
    dsimp [R]
    rw [hHsym x hx z hz]
    congr 2
    refine Finset.sum_congr rfl fun y _ => mul_comm _ _
  -- Schur bound on R: row sum <= 11 * p
  have hR_schur : ∀ x ∈ U, ∑ z ∈ U, |R x z| ≤ 11 * (p : ℝ) := by
    intro x hx
    have hχ1 : |((χ (-1) : ℤ) : ℝ)| ≤ 1 := abs_quadraticChar_le_one p (-1)
    have h2p : |2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ)| ≤ 2 / (p : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hp_pos]
      exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
    have h2p_le1 : 2 / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]; linarith
    have hterm : ∀ z ∈ U, |R x z| ≤
        (if z = x then 3 * (p : ℝ) else 0) +
        (if N (x - z) = 0 then 3 else 0) +
        2 / (p : ℝ) := by
      intro z hz
      dsimp [R, H]
      rw [hgram x hx z hz]
      have hχD : |((χ (D x z) : ℤ) : ℝ)| ≤ 1 := abs_quadraticChar_le_one p (D x z)
      by_cases hxz : x = z
      · subst hxz
        rw [if_pos rfl, if_pos rfl]
        have hN0 : N (x - x) = 0 := by
          have h1 : (x - x).1 = x.1 - x.1 := rfl
          have h2 : (x - x).2 = x.2 - x.2 := rfl
          dsimp [N]
          rw [h1, h2]
          ring
        rw [if_pos hN0]
        have h1 : |(p : ℝ) - ((χ (-1) : ℤ) : ℝ) - 1 + 2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ) -
            ((χ (D x x) : ℤ) : ℝ)| ≤ (p : ℝ) + |((χ (-1) : ℤ) : ℝ)| + 1 +
            |2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ)| + |((χ (D x x) : ℤ) : ℝ)| := by
          have := abs_sub ((p : ℝ) - ((χ (-1) : ℤ) : ℝ) - 1 + 2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ))
            ((χ (D x x) : ℤ) : ℝ)
          have := abs_add_le ((p : ℝ) - ((χ (-1) : ℤ) : ℝ) - 1) (2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ))
          have := abs_sub ((p : ℝ) - ((χ (-1) : ℤ) : ℝ)) 1
          have := abs_sub (p : ℝ) ((χ (-1) : ℤ) : ℝ)
          rw [abs_of_pos hp_pos, abs_of_pos (by norm_num : (0 : ℝ) < 1)] at *
          linarith
        have hpos2 : 0 ≤ 2 / (p : ℝ) := by positivity
        linarith
      · have hzx : z ≠ x := Ne.symm hxz
        rw [if_neg hxz, if_neg hzx]
        by_cases hN0 : N (x - z) = 0
        · rw [if_pos hN0, if_pos hN0]
          split_ifs
          · have h1 : |0 - 1 + 2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ) - ((χ (D x z) : ℤ) : ℝ)| ≤
                1 + |2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ)| + |((χ (D x z) : ℤ) : ℝ)| := by
              have := abs_sub (-1 + 2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ)) ((χ (D x z) : ℤ) : ℝ)
              have := abs_add_le (-1 : ℝ) (2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ))
              norm_num at *
              linarith
            linarith
          · have h1 : |1 - 1 + 2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ) - ((χ (D x z) : ℤ) : ℝ)| ≤
                |2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ)| + |((χ (D x z) : ℤ) : ℝ)| := by
              have hsimp : (1 : ℝ) - 1 + 2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ) - ((χ (D x z) : ℤ) : ℝ) =
                  2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ) - ((χ (D x z) : ℤ) : ℝ) := by ring
              rw [hsimp]
              exact abs_sub _ _
            linarith
        · rw [if_neg hN0, if_neg hN0]
          have hsimp : (1 : ℝ) + ((χ (D x z) : ℤ) : ℝ) - 1 + 2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ) -
              ((χ (D x z) : ℤ) : ℝ) = 2 * ((χ (-1) : ℤ) : ℝ) / (p : ℝ) := by ring
          rw [hsimp]
          linarith
    calc ∑ z ∈ U, |R x z|
        ≤ ∑ z ∈ U, ((if z = x then 3 * (p : ℝ) else 0) +
            (if N (x - z) = 0 then 3 else 0) + 2 / (p : ℝ)) := Finset.sum_le_sum hterm
    _ = (∑ z ∈ U, if z = x then 3 * (p : ℝ) else 0) +
          (∑ z ∈ U, if N (x - z) = 0 then (3 : ℝ) else 0) +
          (∑ _z ∈ U, (2 : ℝ) / (p : ℝ)) := by
          simp only [Finset.sum_add_distrib]
    _ ≤ 3 * (p : ℝ) + 6 * (p : ℝ) + 2 * (p : ℝ) := by
          have hs1 : (∑ z ∈ U, if z = x then 3 * (p : ℝ) else 0) ≤ 3 * (p : ℝ) := by
            simp [hx]
          have hs2 : (∑ z ∈ U, if N (x - z) = 0 then (3 : ℝ) else 0) ≤ 6 * (p : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hcf : ((U.filter (fun z => N (x - z) = 0)).card : ℝ) ≤ 2 * (p : ℝ) := by
              have hsub : (U.filter (fun z => N (x - z) = 0)).card ≤
                  (Finset.univ.filter (fun u : V => u.1 ^ 2 + u.2 ^ 2 = 0)).card := by
                refine Finset.card_le_card_of_injOn (fun z => x - z) ?_ ?_
                · intro z hz
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                  exact hz.2
                · intro z₁ _ z₂ _ h
                  exact sub_right_inj.mp h
              have hsubR : ((U.filter (fun z => N (x - z) = 0)).card : ℝ) ≤
                  ((Finset.univ.filter (fun u : V => u.1 ^ 2 + u.2 ^ 2 = 0)).card : ℝ) := by
                exact_mod_cast hsub
              exact hsubR.trans (card_norm_zero_le p hp)
            linarith
          have hs3 : (∑ _z ∈ U, (2 : ℝ) / (p : ℝ)) ≤ 2 * (p : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            calc (U.card : ℝ) * (2 / (p : ℝ)) ≤ (p : ℝ) ^ 2 * (2 / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcardU_le (by positivity)
            _ = 2 * (p : ℝ) := by field_simp [hp_ne]
          linarith
    _ = 11 * (p : ℝ) := by ring
  -- Schur bound on H^2: row sum <= (A + B) * p^3 * sqrt p
  let H2 : V → V → ℝ := fun x y => ∑ z ∈ U, H x z * H y z
  have hH2sym : ∀ x ∈ U, ∀ y ∈ U, H2 x y = H2 y x := by
    intro x _ y _
    dsimp [H2]
    refine Finset.sum_congr rfl fun z _ => mul_comm _ _
  have hH2_schur : ∀ x ∈ U, ∑ y ∈ U, |H2 x y| ≤ (A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ) := by
    intro x hx
    rcases hweil x hx with ⟨bad, hbad_card, hgood⟩
    have hsplit : ∑ y ∈ U, |H2 x y| =
        (∑ y ∈ U.filter (fun y => y ∈ bad), |H2 x y|) +
        (∑ y ∈ U.filter (fun y => y ∉ bad), |H2 x y|) :=
      (Finset.sum_filter_add_sum_filter_not U (fun y => y ∈ bad) (fun y => |H2 x y|)).symm
    rw [hsplit]
    have hbad_sum : ∑ y ∈ U.filter (fun y => y ∈ bad), |H2 x y| ≤ B * (p : ℝ) ^ 3 := by
      have hterm : ∀ y ∈ U.filter (fun y => y ∈ bad), |H2 x y| ≤ (p : ℝ) ^ 2 := by
        intro y _
        dsimp [H2, H]
        calc |∑ z ∈ U, ((χ (D x z) : ℤ) : ℝ) * ((χ (D y z) : ℤ) : ℝ)|
            ≤ ∑ z ∈ U, |((χ (D x z) : ℤ) : ℝ) * ((χ (D y z) : ℤ) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z ∈ U, (1 : ℝ) := by
              refine Finset.sum_le_sum fun z _ => ?_
              rw [abs_mul]
              have h1 := abs_quadraticChar_le_one p (D x z)
              have h2 := abs_quadraticChar_le_one p (D y z)
              nlinarith [abs_nonneg ((χ (D x z) : ℤ) : ℝ), abs_nonneg ((χ (D y z) : ℤ) : ℝ)]
        _ = (U.card : ℝ) := by simp
        _ ≤ (p : ℝ) ^ 2 := hcardU_le
      calc ∑ y ∈ U.filter (fun y => y ∈ bad), |H2 x y|
          ≤ ∑ _y ∈ U.filter (fun y => y ∈ bad), (p : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = ((U.filter (fun y => y ∈ bad)).card : ℝ) * (p : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (bad.card : ℝ) * (p : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact_mod_cast Finset.card_le_card (fun y hy => (Finset.mem_filter.mp hy).2)
      _ ≤ (B * (p : ℝ)) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hbad_card (sq_nonneg _)
      _ = B * (p : ℝ) ^ 3 := by ring
    have hgood_sum : ∑ y ∈ U.filter (fun y => y ∉ bad), |H2 x y| ≤
        A * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ) := by
      have hterm : ∀ y ∈ U.filter (fun y => y ∉ bad), |H2 x y| ≤ A * (p : ℝ) * Real.sqrt (p : ℝ) := by
        intro y hy
        rw [Finset.mem_filter] at hy
        have hH2eq : H2 x y = (((∑ z ∈ U, χ (D x z * D y z)) : ℤ) : ℝ) := by
          dsimp [H2, H]
          push_cast
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [map_mul]
          push_cast
          rfl
        rw [hH2eq]
        exact hgood y hy.1 hy.2
      calc ∑ y ∈ U.filter (fun y => y ∉ bad), |H2 x y|
          ≤ ∑ _y ∈ U.filter (fun y => y ∉ bad), (A * (p : ℝ) * Real.sqrt (p : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = ((U.filter (fun y => y ∉ bad)).card : ℝ) * (A * (p : ℝ) * Real.sqrt (p : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ 2 * (A * (p : ℝ) * Real.sqrt (p : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ U) :
              ((U.filter (fun y => y ∉ bad)).card : ℝ) ≤ (U.card : ℝ)).trans hcardU_le
      _ = A * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ) := by ring
    have hsqrt1 : 1 ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hp_pos.le]
      linarith
    have hBp : B * (p : ℝ) ^ 3 ≤ B * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ) := by
      have hnn : 0 ≤ B * (p : ℝ) ^ 3 := by positivity
      nlinarith
    linarith
  -- Step 3: Bound ||T* g||_2^2 on U
  have hTstar : ∑ y : V, ‖∑ x ∈ U, (T x y : ℂ) * g x‖ ^ 2 ≤
      (11 / (p : ℝ) + Real.sqrt ((A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ 2) *
        ∑ x ∈ U, ‖g x‖ ^ 2 := by
    have hdecomp := sum_norm_sq_eq_re_double Finset.univ U (fun y x => T x y) g
    rw [hdecomp]
    have hsplit : ∑ x ∈ U, ∑ z ∈ U, ((∑ y : V, T x y * T z y : ℝ) : ℂ) * g x * starRingEnd ℂ (g z) =
        ((1 / (p : ℝ) ^ 2 : ℝ) : ℂ) *
          ((∑ x ∈ U, ∑ z ∈ U, (R x z : ℂ) * g x * starRingEnd ℂ (g z)) +
           (∑ x ∈ U, ∑ z ∈ U, (H x z : ℂ) * g x * starRingEnd ℂ (g z))) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hG : (∑ y : V, T x y * T z y) = (1 / (p : ℝ) ^ 2) * (R x z + H x z) := by
        dsimp [R]; field_simp [hp_ne]; ring
      rw [hG]
      push_cast
      ring
    rw [hsplit, Complex.re_ofReal_mul]
    have hR_bound : (∑ x ∈ U, ∑ z ∈ U, (R x z : ℂ) * g x * starRingEnd ℂ (g z)).re ≤
        11 * (p : ℝ) * ∑ x ∈ U, ‖g x‖ ^ 2 :=
      (Complex.re_le_norm _).trans (schur_quad_form U R hRsym (11 * (p : ℝ)) hR_schur g)
    have hH_bound : (∑ x ∈ U, ∑ z ∈ U, (H x z : ℂ) * g x * starRingEnd ℂ (g z)).re ≤
        Real.sqrt ((A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ)) * ∑ x ∈ U, ‖g x‖ ^ 2 := by
      have hHg_sq : ∑ z ∈ U, ‖∑ x ∈ U, (H z x : ℂ) * g x‖ ^ 2 ≤
          (A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ) * ∑ x ∈ U, ‖g x‖ ^ 2 := by
        rw [sum_norm_sq_eq_re_double U U H g]
        have hH2eq : ∀ x ∈ U, ∀ z ∈ U, (∑ y ∈ U, H y x * H y z) = H2 x z := by
          intro x hx z hz
          dsimp [H2]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [hHsym y hy x hx, hHsym y hy z hz]
        have hsum_eq : ∑ x ∈ U, ∑ z ∈ U, ((∑ y ∈ U, H y x * H y z : ℝ) : ℂ) * g x *
            starRingEnd ℂ (g z) =
            ∑ x ∈ U, ∑ z ∈ U, (H2 x z : ℂ) * g x * starRingEnd ℂ (g z) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun z hz => by
            rw [hH2eq x hx z hz]
        rw [hsum_eq]
        exact (Complex.re_le_norm _).trans
          (schur_quad_form U H2 hH2sym ((A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ)) hH2_schur g)
      have hHrew : ∑ x ∈ U, ∑ z ∈ U, (H x z : ℂ) * g x * starRingEnd ℂ (g z) =
          ∑ z ∈ U, (∑ x ∈ U, (H z x : ℂ) * g x) * starRingEnd ℂ (g z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hHsym x hx z hz]
      have hcs : ‖∑ z ∈ U, (∑ x ∈ U, (H z x : ℂ) * g x) * starRingEnd ℂ (g z)‖ ≤
          Real.sqrt (∑ z ∈ U, ‖∑ x ∈ U, (H z x : ℂ) * g x‖ ^ 2) *
            Real.sqrt (∑ z ∈ U, ‖g z‖ ^ 2) := by
        have htri : ‖∑ z ∈ U, (∑ x ∈ U, (H z x : ℂ) * g x) * starRingEnd ℂ (g z)‖ ≤
            ∑ z ∈ U, ‖∑ x ∈ U, (H z x : ℂ) * g x‖ * ‖g z‖ := by
          calc ‖∑ z ∈ U, (∑ x ∈ U, (H z x : ℂ) * g x) * starRingEnd ℂ (g z)‖
              ≤ ∑ z ∈ U, ‖(∑ x ∈ U, (H z x : ℂ) * g x) * starRingEnd ℂ (g z)‖ := norm_sum_le _ _
          _ = ∑ z ∈ U, ‖∑ x ∈ U, (H z x : ℂ) * g x‖ * ‖g z‖ := by
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [norm_mul, Complex.norm_conj]
        have hnn1 : 0 ≤ ∑ z ∈ U, ‖∑ x ∈ U, (H z x : ℂ) * g x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [← Real.sqrt_mul hnn1]
        exact htri.trans (Real.le_sqrt_of_sq_le
          (Finset.sum_mul_sq_le_sq_mul_sq U (fun z => ‖∑ x ∈ U, (H z x : ℂ) * g x‖)
            (fun z => ‖g z‖)))
      have hnnG : 0 ≤ ∑ x ∈ U, ‖g x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hCnn : 0 ≤ (A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ) := by positivity
      calc (∑ x ∈ U, ∑ z ∈ U, (H x z : ℂ) * g x * starRingEnd ℂ (g z)).re
          = (∑ z ∈ U, (∑ x ∈ U, (H z x : ℂ) * g x) * starRingEnd ℂ (g z)).re := by rw [hHrew]
      _ ≤ ‖∑ z ∈ U, (∑ x ∈ U, (H z x : ℂ) * g x) * starRingEnd ℂ (g z)‖ := Complex.re_le_norm _
      _ ≤ Real.sqrt (∑ z ∈ U, ‖∑ x ∈ U, (H z x : ℂ) * g x‖ ^ 2) *
            Real.sqrt (∑ z ∈ U, ‖g z‖ ^ 2) := hcs
      _ ≤ Real.sqrt ((A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ) * ∑ x ∈ U, ‖g x‖ ^ 2) *
            Real.sqrt (∑ z ∈ U, ‖g z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hHg_sq) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ)) *
            (Real.sqrt (∑ x ∈ U, ‖g x‖ ^ 2) * Real.sqrt (∑ x ∈ U, ‖g x‖ ^ 2)) := by
            rw [Real.sqrt_mul hCnn]; ring
      _ = Real.sqrt ((A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ)) * ∑ x ∈ U, ‖g x‖ ^ 2 := by
            rw [Real.mul_self_sqrt hnnG]
    rw [Complex.add_re]
    have hp2_pos : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
    calc (1 / (p : ℝ) ^ 2) *
            ((∑ x ∈ U, ∑ z ∈ U, (R x z : ℂ) * g x * starRingEnd ℂ (g z)).re +
             (∑ x ∈ U, ∑ z ∈ U, (H x z : ℂ) * g x * starRingEnd ℂ (g z)).re)
        ≤ (1 / (p : ℝ) ^ 2) *
            (11 * (p : ℝ) * ∑ x ∈ U, ‖g x‖ ^ 2 +
             Real.sqrt ((A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ)) * ∑ x ∈ U, ‖g x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hR_bound hH_bound) hp2_pos
    _ = (11 / (p : ℝ) + Real.sqrt ((A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ 2) *
          ∑ x ∈ U, ‖g x‖ ^ 2 := by field_simp [hp_ne]
  -- Step 4: Transfer from ||T* g||_2^2 to ||g||_2^2 on U
  let C_U : ℝ := 11 / (p : ℝ) + Real.sqrt ((A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ 2
  have hU_bound : ∑ x ∈ U, ‖g x‖ ^ 2 ≤ C_U * ∑ y : V, ‖f y‖ ^ 2 := by
    have hnnG : 0 ≤ ∑ x ∈ U, ‖g x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnnF : 0 ≤ ∑ y : V, ‖f y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hG0 : ∑ x ∈ U, ‖g x‖ ^ 2 = 0
    · rw [hG0]
      have hCU : 0 ≤ C_U := by dsimp [C_U]; positivity
      exact mul_nonneg hCU hnnF
    · have hGpos : 0 < ∑ x ∈ U, ‖g x‖ ^ 2 := lt_of_le_of_ne hnnG (Ne.symm hG0)
      have hinner : ∑ x ∈ U, ‖g x‖ ^ 2 =
          (∑ y : V, f y * starRingEnd ℂ (∑ x ∈ U, (T x y : ℂ) * g x)).re := by
        have h1 : ∑ x ∈ U, ‖g x‖ ^ 2 = (∑ x ∈ U, g x * starRingEnd ℂ (g x)).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [h1]
        congr 1
        have h2 : ∑ x ∈ U, g x * starRingEnd ℂ (g x) =
            ∑ x ∈ U, (∑ y : V, (T x y : ℂ) * f y) * starRingEnd ℂ (g x) :=
          Finset.sum_congr rfl fun x hx => by rw [hg_eq x hx]
        rw [h2]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        ring
      have hcs : (∑ x ∈ U, ‖g x‖ ^ 2) ^ 2 ≤
          (∑ y : V, ‖f y‖ ^ 2) * ∑ y : V, ‖∑ x ∈ U, (T x y : ℂ) * g x‖ ^ 2 := by
        have hle : ∑ x ∈ U, ‖g x‖ ^ 2 ≤
            ∑ y : V, ‖f y‖ * ‖∑ x ∈ U, (T x y : ℂ) * g x‖ := by
          rw [hinner]
          calc (∑ y : V, f y * starRingEnd ℂ (∑ x ∈ U, (T x y : ℂ) * g x)).re
              ≤ ‖∑ y : V, f y * starRingEnd ℂ (∑ x ∈ U, (T x y : ℂ) * g x)‖ :=
                Complex.re_le_norm _
          _ ≤ ∑ y : V, ‖f y * starRingEnd ℂ (∑ x ∈ U, (T x y : ℂ) * g x)‖ := norm_sum_le _ _
          _ = ∑ y : V, ‖f y‖ * ‖∑ x ∈ U, (T x y : ℂ) * g x‖ := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [norm_mul, Complex.norm_conj]
        exact (pow_le_pow_left₀ hnnG hle 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖f y‖)
            (fun y => ‖∑ x ∈ U, (T x y : ℂ) * g x‖))
      have hcomb : (∑ x ∈ U, ‖g x‖ ^ 2) ^ 2 ≤
          (C_U * ∑ y : V, ‖f y‖ ^ 2) * ∑ x ∈ U, ‖g x‖ ^ 2 := by
        calc (∑ x ∈ U, ‖g x‖ ^ 2) ^ 2
            ≤ (∑ y : V, ‖f y‖ ^ 2) * ∑ y : V, ‖∑ x ∈ U, (T x y : ℂ) * g x‖ ^ 2 := hcs
        _ ≤ (∑ y : V, ‖f y‖ ^ 2) * (C_U * ∑ x ∈ U, ‖g x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hTstar hnnF
        _ = (C_U * ∑ y : V, ‖f y‖ ^ 2) * ∑ x ∈ U, ‖g x‖ ^ 2 := by ring
      nlinarith
  -- Step 5: Combine U and U^c and simplify powers of p
  have htotal : ∑ x : V, ‖K f x - J f‖ ^ 2 ≤
      ((10 + A + B) * (p : ℝ) ^ (-(1 : ℝ) / 8)) ^ 2 * ∑ y : V, ‖f y‖ ^ 2 := by
    have hsplit : ∑ x : V, ‖K f x - J f‖ ^ 2 =
        (∑ x ∈ U, ‖g x‖ ^ 2) +
        (∑ x ∈ Finset.univ.filter (fun x : V => ¬ (N x ≠ 0)), ‖K f x - J f‖ ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V => N x ≠ 0)
        (fun x => ‖K f x - J f‖ ^ 2)).symm
    have hcoeff : C_U + 2 / (p : ℝ) ≤ ((10 + A + B) * (p : ℝ) ^ (-(1 : ℝ) / 8)) ^ 2 := by
      have hp_pow : ((p : ℝ) ^ (-(1 : ℝ) / 8)) ^ 2 = (p : ℝ) ^ (-(1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        norm_num
      rw [mul_pow, hp_pow]
      have h13 : 13 / (p : ℝ) ≤ 13 * (p : ℝ) ^ (-(1 : ℝ) / 4) := by
        have h1 : (p : ℝ) ^ (-(1 : ℝ)) ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2 : 1 / (p : ℝ) = (p : ℝ) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one, one_div]
        have h3 : 13 / (p : ℝ) = 13 * (1 / (p : ℝ)) := by ring
        rw [h3, h2]
        nlinarith
      have hsqrt_pow :
          Real.sqrt ((A + B) * (p : ℝ) ^ 3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ 2 =
            Real.sqrt (A + B) * (p : ℝ) ^ (-(1 : ℝ) / 4) := by
        have hAB : 0 ≤ A + B := by linarith
        have hp3 : (p : ℝ) ^ 3 * Real.sqrt (p : ℝ) = (p : ℝ) ^ ((7 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_add hp_pos]
          norm_num
        rw [mul_assoc, hp3, Real.sqrt_mul hAB, Real.sqrt_eq_rpow ((p : ℝ) ^ ((7 : ℝ) / 2)),
          ← Real.rpow_mul hp_pos.le]
        have hdiv : (p : ℝ) ^ (((7 : ℝ) / 2) * (1 / 2)) / (p : ℝ) ^ 2 =
            (p : ℝ) ^ (-(1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_sub hp_pos]
          norm_num
        rw [mul_div_assoc, hdiv]
      have hsqrtAB : Real.sqrt (A + B) ≤ A + B := by
        have hAB1 : 1 ≤ A + B := by linarith
        calc Real.sqrt (A + B) ≤ Real.sqrt ((A + B) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
        _ = A + B := Real.sqrt_sq (by linarith)
      have hp4_pos : 0 ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
      have hconst_le : 13 + (A + B) ≤ (10 + A + B) ^ 2 := by nlinarith
      dsimp [C_U]
      rw [hsqrt_pow]
      calc 11 / (p : ℝ) + Real.sqrt (A + B) * (p : ℝ) ^ (-(1 : ℝ) / 4) + 2 / (p : ℝ)
          = 13 / (p : ℝ) + Real.sqrt (A + B) * (p : ℝ) ^ (-(1 : ℝ) / 4) := by ring
      _ ≤ 13 * (p : ℝ) ^ (-(1 : ℝ) / 4) + (A + B) * (p : ℝ) ^ (-(1 : ℝ) / 4) := by
            linarith [mul_le_mul_of_nonneg_right hsqrtAB hp4_pos]
      _ = (13 + (A + B)) * (p : ℝ) ^ (-(1 : ℝ) / 4) := by ring
      _ ≤ (10 + A + B) ^ 2 * (p : ℝ) ^ (-(1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hconst_le hp4_pos
    rw [hsplit]
    have hnnF : 0 ≤ ∑ y : V, ‖f y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ x ∈ U, ‖g x‖ ^ 2) +
            (∑ x ∈ Finset.univ.filter (fun x : V => ¬ (N x ≠ 0)), ‖K f x - J f‖ ^ 2)
        ≤ C_U * ∑ y : V, ‖f y‖ ^ 2 + (2 / (p : ℝ)) * ∑ y : V, ‖f y‖ ^ 2 := by
          exact add_le_add hU_bound hzero_rows
    _ = (C_U + 2 / (p : ℝ)) * ∑ y : V, ‖f y‖ ^ 2 := by ring
    _ ≤ ((10 + A + B) * (p : ℝ) ^ (-(1 : ℝ) / 8)) ^ 2 * ∑ y : V, ‖f y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hnnF
  dsimp [L]
  have hCnn : 0 ≤ (10 + A + B) * (p : ℝ) ^ (-(1 : ℝ) / 8) := by positivity
  have hLnn : 0 ≤ (∑ x : V, ‖f x‖ ^ 2) / (p : ℝ) ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  calc Real.sqrt ((∑ x : V, ‖K f x - J f‖ ^ 2) / (p : ℝ) ^ 2)
      ≤ Real.sqrt (((10 + A + B) * (p : ℝ) ^ (-(1 : ℝ) / 8)) ^ 2 *
          ((∑ x : V, ‖f x‖ ^ 2) / (p : ℝ) ^ 2)) := by
        refine Real.sqrt_le_sqrt ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right htotal (sq_nonneg _)
  _ = (10 + A + B) * (p : ℝ) ^ (-(1 : ℝ) / 8) *
        Real.sqrt ((∑ x : V, ‖f x‖ ^ 2) / (p : ℝ) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCnn]

private lemma tensor_op_bound {α β : Type*} [Fintype α] [Fintype β]
    (A : α → α → ℂ) (B : β → β → ℂ) (cA cB : ℝ)
    (hA : ∀ f : α → ℂ, ∑ x, ‖∑ y, A x y * f y‖ ^ 2 ≤ cA ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (hB : ∀ f : β → ℂ, ∑ x, ‖∑ y, B x y * f y‖ ^ 2 ≤ cB ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (f : α × β → ℂ) :
    ∑ p : α × β, ‖∑ q : α × β, (A p.1 q.1 * B p.2 q.2) * f q‖ ^ 2 ≤
      (cA * cB) ^ 2 * ∑ p : α × β, ‖f p‖ ^ 2 := by
  let h : α → β → ℂ := fun y₁ x₂ => ∑ y₂ : β, B x₂ y₂ * f (y₁, y₂)
  have hfac : ∀ x₁ : α, ∀ x₂ : β,
      ∑ q : α × β, (A x₁ q.1 * B x₂ q.2) * f q = ∑ y₁ : α, A x₁ y₁ * h y₁ x₂ := by
    intro x₁ x₂
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    dsimp [h]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => by ring
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ x₂ : β, ∑ x₁ : α, ‖∑ q : α × β, (A x₁ q.1 * B x₂ q.2) * f q‖ ^ 2
      = ∑ x₂ : β, ∑ x₁ : α, ‖∑ y₁ : α, A x₁ y₁ * h y₁ x₂‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => ?_
        rw [hfac x₁ x₂]
  _ ≤ ∑ x₂ : β, cA ^ 2 * ∑ y₁ : α, ‖h y₁ x₂‖ ^ 2 :=
        Finset.sum_le_sum fun x₂ _ => hA (fun y₁ => h y₁ x₂)
  _ = cA ^ 2 * ∑ y₁ : α, ∑ x₂ : β, ‖∑ y₂ : β, B x₂ y₂ * f (y₁, y₂)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
  _ ≤ cA ^ 2 * ∑ y₁ : α, cB ^ 2 * ∑ y₂ : β, ‖f (y₁, y₂)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y₁ _ => hB (fun y₂ => f (y₁, y₂)))
          (sq_nonneg _)
  _ = (cA * cB) ^ 2 * ∑ p : α × β, ‖f p‖ ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        ring

private lemma op_add_bound {α : Type*} [Fintype α] (A B : α → α → ℂ) (cA cB : ℝ)
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hA : ∀ f : α → ℂ, ∑ x, ‖∑ y, A x y * f y‖ ^ 2 ≤ cA ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (hB : ∀ f : α → ℂ, ∑ x, ‖∑ y, B x y * f y‖ ^ 2 ≤ cB ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (f : α → ℂ) :
    ∑ x, ‖∑ y, (A x y + B x y) * f y‖ ^ 2 ≤ (cA + cB) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hFnn : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_eq : ∀ x, ∑ y, (A x y + B x y) * f y = (∑ y, A x y * f y) + ∑ y, B x y * f y := by
    intro x
    simp_rw [add_mul, Finset.sum_add_distrib]
  simp_rw [hsum_eq]
  have htri := l2_add_le (fun x => ∑ y, A x y * f y) (fun x => ∑ y, B x y * f y)
  have hA' : Real.sqrt (∑ x, ‖∑ y, A x y * f y‖ ^ 2) ≤ cA * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
    calc Real.sqrt (∑ x, ‖∑ y, A x y * f y‖ ^ 2)
        ≤ Real.sqrt (cA ^ 2 * ∑ x, ‖f x‖ ^ 2) := Real.sqrt_le_sqrt (hA f)
    _ = cA * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcA]
  have hB' : Real.sqrt (∑ x, ‖∑ y, B x y * f y‖ ^ 2) ≤ cB * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
    calc Real.sqrt (∑ x, ‖∑ y, B x y * f y‖ ^ 2)
        ≤ Real.sqrt (cB ^ 2 * ∑ x, ‖f x‖ ^ 2) := Real.sqrt_le_sqrt (hB f)
    _ = cB * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcB]
  have hle : Real.sqrt (∑ x, ‖(∑ y, A x y * f y) + ∑ y, B x y * f y‖ ^ 2) ≤
      (cA + cB) * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, Real.sq_sqrt hFnn] at hsq
  exact hsq

private def piFinSuccEquiv {k : ℕ} (n : Fin (k + 1) → ℕ) :
    (∀ i : Fin (k + 1), Fin (n i)) ≃ Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)) where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext
    · simp
    · simp

private lemma part3_tensor_ind (k : ℕ) :
    ∀ (n : Fin k → ℕ) (K J : ∀ i, Fin (n i) → Fin (n i) → ℂ) (δ : Fin k → ℝ),
      (∀ i, 0 ≤ δ i ∧ ∀ f : Fin (n i) → ℂ,
        (∑ x, ‖∑ y, J i x y * f y‖ ^ 2) ≤ (∑ x, ‖f x‖ ^ 2) ∧
        (∑ x, ‖∑ y, (K i x y - J i x y) * f y‖ ^ 2) ≤ δ i ^ 2 * ∑ x, ‖f x‖ ^ 2) →
      (∀ f : (∀ i, Fin (n i)) → ℂ,
        (∑ x : (∀ i, Fin (n i)), ‖∑ y : (∀ i, Fin (n i)), (∏ i, K i (x i) (y i)) * f y‖ ^ 2) ≤
          (∏ i, (1 + δ i)) ^ 2 * ∑ x : (∀ i, Fin (n i)), ‖f x‖ ^ 2) ∧
      (∀ f : (∀ i, Fin (n i)) → ℂ,
        (∑ x : (∀ i, Fin (n i)),
          ‖∑ y : (∀ i, Fin (n i)), ((∏ i, K i (x i) (y i)) - (∏ i, J i (x i) (y i))) * f y‖ ^ 2) ≤
          ((∏ i, (1 + δ i)) - 1) ^ 2 * ∑ x : (∀ i, Fin (n i)), ‖f x‖ ^ 2) := by
  induction k with
  | zero =>
    intro n K J δ _
    constructor
    · intro f
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, one_pow]
      refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
      rw [Finset.sum_eq_single x (fun y _ hy => absurd (Subsingleton.elim y x) hy)
        (fun h => absurd (Finset.mem_univ x) h)]
    · intro f; simp
  | succ k ih =>
    intro n K J δ h
    rcases ih (fun i => n i.succ) (fun i => K i.succ) (fun i => J i.succ) (fun i => δ i.succ)
      (fun i => h i.succ) with ⟨hK_tail, hD_tail⟩
    have hδ0 : 0 ≤ δ 0 := (h 0).1
    have hJ0 : ∀ f : Fin (n 0) → ℂ,
        ∑ x, ‖∑ y, J 0 x y * f y‖ ^ 2 ≤ (1 : ℝ) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
      intro f; simpa using ((h 0).2 f).1
    have hD0 : ∀ f : Fin (n 0) → ℂ,
        ∑ x, ‖∑ y, (K 0 x y - J 0 x y) * f y‖ ^ 2 ≤ δ 0 ^ 2 * ∑ x, ‖f x‖ ^ 2 :=
      fun f => ((h 0).2 f).2
    have hK0 : ∀ f : Fin (n 0) → ℂ,
        ∑ x, ‖∑ y, K 0 x y * f y‖ ^ 2 ≤ (1 + δ 0) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
      intro f
      have hsum : ∀ x, ∑ y, K 0 x y * f y = ∑ y, (J 0 x y + (K 0 x y - J 0 x y)) * f y :=
        fun x => Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hsum]
      exact op_add_bound (J 0) (fun x y => K 0 x y - J 0 x y) 1 (δ 0) (by norm_num) hδ0 hJ0 hD0 f
    let e := piFinSuccEquiv n
    let P : ℝ := ∏ i : Fin k, (1 + δ i.succ)
    have hP_ge1 : 1 ≤ P := by
      have hgen : ∀ s : Finset (Fin k), 1 ≤ ∏ i ∈ s, (1 + δ i.succ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha]
          have ha1 : 1 ≤ 1 + δ a.succ := by linarith [(h a.succ).1]
          nlinarith
      exact hgen Finset.univ
    have hP_nn : 0 ≤ P := by linarith
    have hprod_eq : (∏ i : Fin (k + 1), (1 + δ i)) = (1 + δ 0) * P :=
      Fin.prod_univ_succ (fun i => 1 + δ i)
    have hprodK : ∀ x y : ∀ i : Fin (k + 1), Fin (n i),
        (∏ i : Fin (k + 1), K i (x i) (y i)) =
          K 0 (e x).1 (e y).1 * (∏ i : Fin k, K i.succ ((e x).2 i) ((e y).2 i)) := by
      intro x y
      exact Fin.prod_univ_succ (fun i => K i (x i) (y i))
    have hprodJ : ∀ x y : ∀ i : Fin (k + 1), Fin (n i),
        (∏ i : Fin (k + 1), J i (x i) (y i)) =
          J 0 (e x).1 (e y).1 * (∏ i : Fin k, J i.succ ((e x).2 i) ((e y).2 i)) := by
      intro x y
      exact Fin.prod_univ_succ (fun i => J i (x i) (y i))
    constructor
    · intro f
      let f' : Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)) → ℂ := fun p => f (e.symm p)
      have h1 := @tensor_op_bound (Fin (n 0)) (∀ i : Fin k, Fin (n i.succ)) _ _ (K 0)
        (fun x y => ∏ i : Fin k, K i.succ (x i) (y i)) (1 + δ 0) P hK0 hK_tail f'
      rw [hprod_eq]
      have hL : ∑ x : ∀ i : Fin (k + 1), Fin (n i),
            ‖∑ y : ∀ i : Fin (k + 1), Fin (n i), (∏ i, K i (x i) (y i)) * f y‖ ^ 2 =
          ∑ p : Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)),
            ‖∑ q : Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)),
              (K 0 p.1 q.1 * (∏ i : Fin k, K i.succ (p.2 i) (q.2 i))) * f' q‖ ^ 2 := by
        refine Fintype.sum_equiv e _ _ fun x => ?_
        congr 2
        refine Fintype.sum_equiv e _ _ fun y => ?_
        dsimp [f']
        rw [Equiv.symm_apply_apply, hprodK x y]
      have hR : ∑ x : ∀ i : Fin (k + 1), Fin (n i), ‖f x‖ ^ 2 =
          ∑ p : Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)), ‖f' p‖ ^ 2 := by
        refine Fintype.sum_equiv e _ _ fun x => ?_
        dsimp [f']
        rw [Equiv.symm_apply_apply]
      rw [hL, hR]
      exact h1
    · intro f
      let f' : Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)) → ℂ := fun p => f (e.symm p)
      let A1 : (Fin (n 0) × (∀ i : Fin k, Fin (n i.succ))) →
          (Fin (n 0) × (∀ i : Fin k, Fin (n i.succ))) → ℂ :=
        fun p q => (K 0 p.1 q.1 - J 0 p.1 q.1) * (∏ i : Fin k, K i.succ (p.2 i) (q.2 i))
      let A2 : (Fin (n 0) × (∀ i : Fin k, Fin (n i.succ))) →
          (Fin (n 0) × (∀ i : Fin k, Fin (n i.succ))) → ℂ :=
        fun p q => J 0 p.1 q.1 *
          ((∏ i : Fin k, K i.succ (p.2 i) (q.2 i)) - (∏ i : Fin k, J i.succ (p.2 i) (q.2 i)))
      have hA1 : ∀ g : Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)) → ℂ,
          ∑ p, ‖∑ q, A1 p q * g q‖ ^ 2 ≤ (δ 0 * P) ^ 2 * ∑ p, ‖g p‖ ^ 2 :=
        fun g => @tensor_op_bound (Fin (n 0)) (∀ i : Fin k, Fin (n i.succ)) _ _
          (fun x y => K 0 x y - J 0 x y)
          (fun x y => ∏ i : Fin k, K i.succ (x i) (y i)) (δ 0) P hD0 hK_tail g
      have hA2 : ∀ g : Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)) → ℂ,
          ∑ p, ‖∑ q, A2 p q * g q‖ ^ 2 ≤ (1 * (P - 1)) ^ 2 * ∑ p, ‖g p‖ ^ 2 :=
        fun g => @tensor_op_bound (Fin (n 0)) (∀ i : Fin k, Fin (n i.succ)) _ _ (J 0)
          (fun x y => (∏ i : Fin k, K i.succ (x i) (y i)) - (∏ i : Fin k, J i.succ (x i) (y i)))
          1 (P - 1) hJ0 hD_tail g
      have hcomb := @op_add_bound (Fin (n 0) × (∀ i : Fin k, Fin (n i.succ))) _
        A1 A2 (δ 0 * P) (1 * (P - 1)) (mul_nonneg hδ0 hP_nn) (by linarith) hA1 hA2 f'
      have hconst : δ 0 * P + 1 * (P - 1) = (∏ i : Fin (k + 1), (1 + δ i)) - 1 := by
        rw [hprod_eq]; ring
      rw [hconst] at hcomb
      have hL : ∑ x : ∀ i : Fin (k + 1), Fin (n i),
            ‖∑ y : ∀ i : Fin (k + 1), Fin (n i),
              ((∏ i, K i (x i) (y i)) - (∏ i, J i (x i) (y i))) * f y‖ ^ 2 =
          ∑ p : Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)),
            ‖∑ q : Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)), (A1 p q + A2 p q) * f' q‖ ^ 2 := by
        refine Fintype.sum_equiv e _ _ fun x => ?_
        congr 2
        refine Fintype.sum_equiv e _ _ fun y => ?_
        dsimp [f', A1, A2]
        rw [Equiv.symm_apply_apply, hprodK x y, hprodJ x y]
        ring
      have hR : ∑ x : ∀ i : Fin (k + 1), Fin (n i), ‖f x‖ ^ 2 =
          ∑ p : Fin (n 0) × (∀ i : Fin k, Fin (n i.succ)), ‖f' p‖ ^ 2 := by
        refine Fintype.sum_equiv e _ _ fun x => ?_
        dsimp [f']
        rw [Equiv.symm_apply_apply]
      rw [hL, hR]
      exact hcomb

end Conjectures.QuadraticPrimes.FiConicAux

theorem Conjectures.QuadraticPrimes.FiConicOperatorSpectralNorm : ((∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), 2 < p → a ≠ 0 →
  let V := ZMod p × ZMod p
  let N := fun x : V => x.1^2+x.2^2
  let U := Finset.univ.filter (fun x => N x ≠ 0)
  let b := fun x => a / N x
  let D := fun x z => 4*b x*b z - (N (x-z)-b x-b z)^2
  let χ := quadraticChar (ZMod p)
  let K := fun (f : V → ℂ) (x : V) =>
    (∑ y : V, if N x * N (y-x) = a then f y else 0) / (p : ℂ)
  let J := fun f : V → ℂ => (∑ y, f y) / (p : ℂ)^2
  let L := fun f : V → ℂ => Real.sqrt ((∑ x, ‖f x‖^2) / (p : ℝ)^2)
  (∀ x ∈ U, ∀ z ∈ U,
    ((Finset.univ.filter (fun y : V => N (y-x) = b x ∧ N (y-z) = b z)).card : ℤ) =
      if x = z then (p : ℤ) - χ (-1)
      else if N (x-z) = 0 then (if b x = b z then 0 else 1)
      else 1 + χ (D x z)) ∧
  (∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
    (∀ x ∈ U, ∃ bad : Finset V, (bad.card : ℝ) ≤ B*p ∧
      ∀ y ∈ U, y ∉ bad → |(((∑ z ∈ U, χ (D x z * D y z)) : ℤ) : ℝ)| ≤ A*p*Real.sqrt p) →
    ∀ f : V → ℂ, L (fun x => K f x - J f) ≤
      (10+A+B) * (p : ℝ)^(-(1:ℝ)/8) * L f)) ∧
(∀ (k : ℕ) (n : Fin k → ℕ) (K J : ∀ i, Fin (n i) → Fin (n i) → ℂ) (δ : Fin k → ℝ),
  1 ≤ k → (∀ i, 0 < n i ∧ 0 ≤ δ i ∧ ∀ f : Fin (n i) → ℂ,
    (∑ x, ‖∑ y, J i x y * f y‖^2) ≤ (∑ x, ‖f x‖^2) ∧
    (∑ x, ‖∑ y, (K i x y - J i x y) * f y‖^2) ≤ δ i^2 * ∑ x, ‖f x‖^2) →
  let V := ∀ i, Fin (n i)
  ∀ f : V → ℂ,
    (∑ x : V, ‖∑ y : V, ((∏ i, K i (x i) (y i)) - (∏ i, J i (x i) (y i))) * f y‖^2)
      ≤ ((∏ i, (1+δ i))-1)^2 * ∑ x, ‖f x‖^2)) := by
  refine ⟨?_, ?_⟩
  · intro p _ a hp ha
    exact ⟨Conjectures.QuadraticPrimes.FiConicAux.part1_circle_inter p a hp ha,
      Conjectures.QuadraticPrimes.FiConicAux.part2_spectral_bound p a hp ha⟩
  · intro k n K J δ _ h
    exact (Conjectures.QuadraticPrimes.FiConicAux.part3_tensor_ind k n K J δ
      (fun i => ⟨(h i).2.1, (h i).2.2⟩)).2
