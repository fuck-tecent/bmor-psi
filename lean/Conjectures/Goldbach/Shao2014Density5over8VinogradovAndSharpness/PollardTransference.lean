import Mathlib
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Transference

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

open Finset
open scoped ComplexConjugate BigOperators

noncomputable section

/-- Number of representations x = a + b with a in A and b in B. -/
def repCount {M : ℕ} (A B : Finset (ZMod M)) (x : ZMod M) : ℕ :=
  (A.filter (fun a => x - a ∈ B)).card

private lemma repCount_comm {M : ℕ} (A B : Finset (ZMod M)) (x : ZMod M) :
    repCount A B x = repCount B A x := by
  classical
  unfold repCount
  refine Finset.card_bij (fun a _ => x - a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.2, by simpa [sub_sub_cancel] using ha.1⟩
  · intro a₁ _ a₂ _ h
    exact sub_right_injective h
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact ⟨x - b, Finset.mem_filter.mpr ⟨hb.2, by simpa [sub_sub_cancel] using hb.1⟩,
      sub_sub_cancel x b⟩

private lemma repCount_le_card_right {M : ℕ} (A B : Finset (ZMod M)) (x : ZMod M) :
    repCount A B x ≤ B.card := by
  rw [repCount_comm]
  exact Finset.card_filter_le B _

private lemma sum_repCount {M : ℕ} [NeZero M] (A B : Finset (ZMod M)) :
    ∑ x : ZMod M, repCount A B x = A.card * B.card := by
  classical
  unfold repCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ a ∈ A, ∑ x : ZMod M, (if x - a ∈ B then 1 else 0)
      = ∑ a ∈ A, B.card := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have heq : ∑ x : ZMod M, (if x - a ∈ B then 1 else 0) =
            ∑ y : ZMod M, (if y ∈ B then 1 else 0) :=
          Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
        rw [heq, ← Finset.card_filter]
        simp
    _ = A.card * B.card := by simp

private lemma repCount_translate_right {M : ℕ} (A B : Finset (ZMod M)) (t x : ZMod M) :
    repCount A (B.image (fun b => b + t)) (x + t) = repCount A B x := by
  classical
  unfold repCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨ha, b, hb, hbt⟩
    refine ⟨ha, ?_⟩
    have hba : b = x - a := by
      have : b + t = (x - a) + t := by
        calc b + t = x + t - a := hbt
          _ = (x - a) + t := by ring
      exact add_right_cancel this
    rwa [← hba]
  · rintro ⟨ha, hxa⟩
    exact ⟨ha, x - a, hxa, by ring⟩

private lemma sum_min_repCount_translate {M : ℕ} [NeZero M]
    (A B : Finset (ZMod M)) (t : ZMod M) (r : ℕ) :
    ∑ x : ZMod M, min (repCount A (B.image (fun b => b + t)) x) r =
      ∑ x : ZMod M, min (repCount A B x) r := by
  calc ∑ x : ZMod M, min (repCount A (B.image (fun b => b + t)) x) r
      = ∑ x : ZMod M, min (repCount A (B.image (fun b => b + t)) (x + t)) r :=
        (Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)).symm
    _ = ∑ x : ZMod M, min (repCount A B x) r := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [repCount_translate_right]

private lemma repCount_disjoint_left {M : ℕ} {A₁ A₂ B : Finset (ZMod M)}
    (hd : Disjoint A₁ A₂) (x : ZMod M) :
    repCount (A₁ ∪ A₂) B x = repCount A₁ B x + repCount A₂ B x := by
  classical
  unfold repCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hd

private lemma repCount_disjoint_right {M : ℕ} {A B₁ B₂ : Finset (ZMod M)}
    (hd : Disjoint B₁ B₂) (x : ZMod M) :
    repCount A (B₁ ∪ B₂) x = repCount A B₁ x + repCount A B₂ x := by
  rw [repCount_comm, repCount_disjoint_left hd, repCount_comm B₁ A, repCount_comm B₂ A]

private lemma repCount_dyson_eq {M : ℕ} (A B : Finset (ZMod M)) (x : ZMod M) :
    repCount A B x = repCount (A ∪ B) (A ∩ B) x + repCount (A \ B) (B \ A) x := by
  classical
  have hA : A = (A ∩ B) ∪ (A \ B) := by
    ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hB : B = (A ∩ B) ∪ (B \ A) := by
    ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hAB : A ∪ B = ((A ∩ B) ∪ (A \ B)) ∪ (B \ A) := by
    ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdA : Disjoint (A ∩ B) (A \ B) := Finset.disjoint_left.mpr fun u h1 h2 => by
    simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto
  have hdB : Disjoint (A ∩ B) (B \ A) := Finset.disjoint_left.mpr fun u h1 h2 => by
    simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto
  have hdAB : Disjoint ((A ∩ B) ∪ (A \ B)) (B \ A) := Finset.disjoint_left.mpr fun u h1 h2 => by
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto
  calc repCount A B x
      = repCount ((A ∩ B) ∪ (A \ B)) ((A ∩ B) ∪ (B \ A)) x := by rw [← hA, ← hB]
    _ = repCount (A ∩ B) ((A ∩ B) ∪ (B \ A)) x + repCount (A \ B) ((A ∩ B) ∪ (B \ A)) x :=
        repCount_disjoint_left hdA x
    _ = (repCount (A ∩ B) (A ∩ B) x + repCount (A ∩ B) (B \ A) x) +
        (repCount (A \ B) (A ∩ B) x + repCount (A \ B) (B \ A) x) := by
        rw [repCount_disjoint_right hdB, repCount_disjoint_right hdB]
    _ = ((repCount (A ∩ B) (A ∩ B) x + repCount (A \ B) (A ∩ B) x) +
        repCount (B \ A) (A ∩ B) x) + repCount (A \ B) (B \ A) x := by
        rw [repCount_comm (A ∩ B) (B \ A)]; omega
    _ = repCount (((A ∩ B) ∪ (A \ B)) ∪ (B \ A)) (A ∩ B) x + repCount (A \ B) (B \ A) x := by
        rw [repCount_disjoint_left hdAB, repCount_disjoint_left hdA]
    _ = repCount (A ∪ B) (A ∩ B) x + repCount (A \ B) (B \ A) x := by rw [← hAB]

private lemma exists_step_out_zmod {M : ℕ} [Fact M.Prime] (A : Finset (ZMod M))
    (hAne : A.Nonempty) (hAlt : A.card < M) {d : ZMod M} (hd : d ≠ 0) :
    ∃ a ∈ A, a + d ∉ A := by
  by_contra hno
  push Not at hno
  obtain ⟨a₀, ha₀⟩ := hAne
  have hmem : ∀ k : ℕ, a₀ + (k : ZMod M) * d ∈ A := by
    intro k
    induction k with
    | zero => simpa using ha₀
    | succ k ih =>
      have h1 : a₀ + ((k + 1 : ℕ) : ZMod M) * d = (a₀ + (k : ZMod M) * d) + d := by
        push_cast; ring
      rw [h1]
      exact hno _ ih
  have huniv : A = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro y
    have hunit : IsUnit d := isUnit_iff_ne_zero.mpr hd
    obtain ⟨u, hu⟩ := hunit
    set c : ZMod M := (y - a₀) * (u⁻¹ : (ZMod M)ˣ)
    have hc : a₀ + (c.val : ZMod M) * d = y := by
      rw [ZMod.natCast_zmod_val, ← hu]
      dsimp only [c]
      rw [mul_assoc, Units.inv_mul, mul_one, add_sub_cancel]
    rw [← hc]
    exact hmem c.val
  rw [huniv, Finset.card_univ, ZMod.card] at hAlt
  exact lt_irrefl M hAlt

/-- Pollard's theorem in ZMod M for prime M:
    sum_x min(repCount A B x, r) >= r * min(M, |A| + |B| - r) for 1 <= r <= min(|A|, |B|). -/
theorem pollard_zmod {M : ℕ} [Fact M.Prime] [NeZero M] :
    ∀ (k : ℕ) (A B : Finset (ZMod M)) (r : ℕ),
      B.card = k → 1 ≤ r → r ≤ A.card → r ≤ B.card →
      r * min M (A.card + B.card - r) ≤ ∑ x : ZMod M, min (repCount A B x) r := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A B r hBk hr hrA hrB
    have hMpos : 0 < M := (Fact.out : M.Prime).pos
    have hA_leM : A.card ≤ M := by
      calc A.card ≤ (Finset.univ : Finset (ZMod M)).card := Finset.card_le_univ A
        _ = M := ZMod.card M
    have hB_leM : B.card ≤ M := by
      calc B.card ≤ (Finset.univ : Finset (ZMod M)).card := Finset.card_le_univ B
        _ = M := ZMod.card M
    by_cases hAM : A.card = M
    · have hAuniv : A = Finset.univ :=
        Finset.eq_univ_of_card A (by rw [ZMod.card, hAM])
      have hrep : ∀ x : ZMod M, repCount A B x = B.card := by
        intro x
        rw [repCount_comm]
        unfold repCount
        have hf : B.filter (fun b => x - b ∈ A) = B := by
          rw [hAuniv]; simp
        rw [hf]
      simp_rw [hrep]
      have hmin : min B.card r = r := Nat.min_eq_right hrB
      simp_rw [hmin]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      exact (Nat.mul_le_mul_left r (min_le_left _ _)).trans_eq (mul_comm r M)
    · by_cases hBM : B.card = M
      · have hBuniv : B = Finset.univ :=
          Finset.eq_univ_of_card B (by rw [ZMod.card, hBM])
        have hrep : ∀ x : ZMod M, repCount A B x = A.card := by
          intro x
          unfold repCount
          have hf : A.filter (fun a => x - a ∈ B) = A := by
            rw [hBuniv]; simp
          rw [hf]
        simp_rw [hrep]
        have hmin : min A.card r = r := Nat.min_eq_right hrA
        simp_rw [hmin]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
        exact (Nat.mul_le_mul_left r (min_le_left _ _)).trans_eq (mul_comm r M)
      · by_cases hB1 : B.card ≤ 1
        · have hr1 : r = 1 := by omega
          have hBeq1 : B.card = 1 := by omega
          subst hr1
          have hrep1 : ∀ x : ZMod M, min (repCount A B x) 1 = repCount A B x := fun x =>
            Nat.min_eq_left ((repCount_le_card_right A B x).trans hB1)
          simp_rw [hrep1]
          rw [sum_repCount, hBeq1, mul_one, one_mul]
          exact le_trans (min_le_right _ _) (by omega)
        · -- 2 <= |B| < M and 1 <= |A| < M.
          have hAlt : A.card < M := lt_of_le_of_ne hA_leM hAM
          have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
          have hB2 : 1 < B.card := by omega
          obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp hB2
          have hd : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hne.symm
          obtain ⟨a, haA, had⟩ := exists_step_out_zmod A hAne hAlt hd
          set t : ZMod M := a - b₁
          set B' : Finset (ZMod M) := B.image (fun b => b + t)
          have hB'_card : B'.card = B.card :=
            Finset.card_image_of_injective B (add_left_injective t)
          have haB' : a ∈ B' := Finset.mem_image.mpr ⟨b₁, hb₁, by simp [t]⟩
          have hadB' : a + (b₂ - b₁) ∈ B' := Finset.mem_image.mpr ⟨b₂, hb₂, by
            dsimp only [t]; ring⟩
          set A₁ : Finset (ZMod M) := A ∪ B'
          set B₁ : Finset (ZMod M) := A ∩ B'
          set A₂ : Finset (ZMod M) := A \ B'
          set B₂ : Finset (ZMod M) := B' \ A
          have hB₁_pos : 1 ≤ B₁.card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haA, haB'⟩⟩
          have hB₁_lt : B₁.card < B.card := by
            rw [← hB'_card]
            refine Finset.card_lt_card ⟨Finset.inter_subset_right, ?_⟩
            intro hsub
            exact had (Finset.mem_inter.mp (hsub hadB')).1
          have hsum_card : A₁.card + B₁.card = A.card + B.card := by
            rw [← hB'_card]; exact Finset.card_union_add_card_inter A B'
          have hA₁_ge : A.card ≤ A₁.card := Finset.card_le_card Finset.subset_union_left
          have hA₁_leM : A₁.card ≤ M := by
            calc A₁.card ≤ (Finset.univ : Finset (ZMod M)).card := Finset.card_le_univ A₁
              _ = M := ZMod.card M
          rw [← sum_min_repCount_translate A B t r]
          by_cases hrB1 : r ≤ B₁.card
          · -- Subcase A: r <= |B₁|.
            have hih := ih B₁.card (by omega) A₁ B₁ r rfl hr (le_trans hrA hA₁_ge) hrB1
            rw [hsum_card] at hih
            refine le_trans hih (Finset.sum_le_sum fun x _ => ?_)
            rw [repCount_dyson_eq A B']
            exact min_le_min_right r (Nat.le_add_right _ _)
          · -- Subcase B: 1 <= |B₁| < r.
            push Not at hrB1
            set r₁ : ℕ := B₁.card
            set r₂ : ℕ := r - r₁
            have hr2_pos : 1 ≤ r₂ := by omega
            have hA2_card : A₂.card = A.card - B₁.card := by
              have h := Finset.card_sdiff_add_card_inter A B'
              change A₂.card + B₁.card = A.card at h
              omega
            have hB2_card : B₂.card = B.card - B₁.card := by
              have h := Finset.card_sdiff_add_card_inter B' A
              rw [Finset.inter_comm] at h
              change B₂.card + B₁.card = B'.card at h
              omega
            have hB2_lt : B₂.card < k := by omega
            have hr2A2 : r₂ ≤ A₂.card := by omega
            have hr2B2 : r₂ ≤ B₂.card := by omega
            have h1 : ∑ x : ZMod M, min (repCount A₁ B₁ x) r₁ = r₁ * A₁.card := by
              have heq : ∀ x : ZMod M, min (repCount A₁ B₁ x) r₁ = repCount A₁ B₁ x := fun x =>
                Nat.min_eq_left (repCount_le_card_right A₁ B₁ x)
              simp_rw [heq]
              rw [sum_repCount, mul_comm]
            have h2 := ih B₂.card hB2_lt A₂ B₂ r₂ rfl hr2_pos hr2A2 hr2B2
            have hmin2 : min M (A₂.card + B₂.card - r₂) = A₁.card - r := by
              have hle : A₂.card + B₂.card - r₂ = A₁.card - r := by omega
              rw [hle]
              exact Nat.min_eq_right (by omega)
            rw [hmin2] at h2
            have hpt : ∀ x : ZMod M,
                min (repCount A₁ B₁ x) r₁ + min (repCount A₂ B₂ x) r₂ ≤
                  min (repCount A B' x) r := by
              intro x
              rw [repCount_dyson_eq A B']
              have hrr : r₁ + r₂ = r := by omega
              rw [← hrr]
              exact le_min (Nat.add_le_add (min_le_left _ _) (min_le_left _ _))
                (Nat.add_le_add (min_le_right _ _) (min_le_right _ _))
            have hsum_le : r₁ * A₁.card + r₂ * (A₁.card - r) ≤
                ∑ x : ZMod M, min (repCount A B' x) r := by
              calc r₁ * A₁.card + r₂ * (A₁.card - r)
                  ≤ (∑ x : ZMod M, min (repCount A₁ B₁ x) r₁) +
                      (∑ x : ZMod M, min (repCount A₂ B₂ x) r₂) := by linarith
                _ = ∑ x : ZMod M, (min (repCount A₁ B₁ x) r₁ + min (repCount A₂ B₂ x) r₂) :=
                      (Finset.sum_add_distrib).symm
                _ ≤ ∑ x : ZMod M, min (repCount A B' x) r := Finset.sum_le_sum fun x _ => hpt x
            have halg : r * (A.card + B.card - r) = r₁ * A₁.card + r₂ * (A₁.card - r) := by
              zify [show r ≤ A.card + B.card by omega, show r ≤ A₁.card by omega,
                show r₁ ≤ r by omega]
              have hA1z : (A₁.card : ℤ) = (A.card : ℤ) + (B.card : ℤ) - (r₁ : ℤ) := by omega
              have hr2z : (r₂ : ℤ) = (r : ℤ) - (r₁ : ℤ) := by omega
              rw [hA1z, hr2z]
              ring
            exact le_trans (Nat.mul_le_mul_left r (min_le_right _ _)) (halg ▸ hsum_le)

/-- Quantitative 3-set Cauchy-Davenport in ZMod M (prime M). -/
lemma three_set_cauchy_davenport_quant {M : ℕ} [Fact M.Prime] [NeZero M]
    (A₁ A₂ A₃ : Finset (ZMod M)) (α : ℝ) (hα : 0 < α) (hM : 2 / α ≤ (M : ℝ))
    (h1 : α * (M : ℝ) ≤ (A₁.card : ℝ))
    (h2 : α * (M : ℝ) ≤ (A₂.card : ℝ))
    (h3 : α * (M : ℝ) ≤ (A₃.card : ℝ))
    (hsum : (1 + α) * (M : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) + (A₃.card : ℝ))
    (n : ZMod M) :
    (α ^ 2 / 8) * (M : ℝ) ^ 2 ≤
      (((A₁ ×ˢ A₂).filter (fun p => n - p.1 - p.2 ∈ A₃)).card : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Fact.out : M.Prime).pos
  have hαM_ge2 : (2 : ℝ) ≤ α * (M : ℝ) := by
    have := (div_le_iff₀ hα).mp hM
    linarith
  set r : ℕ := ⌊(α / 2) * (M : ℝ)⌋₊
  have hr_ge1 : 1 ≤ r := Nat.le_floor (by linarith)
  have hr_le : (r : ℝ) ≤ (α / 2) * (M : ℝ) := Nat.floor_le (by positivity)
  have hr_ge_half : (α / 4) * (M : ℝ) ≤ (r : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((α / 2) * (M : ℝ))
    by_cases hbig : (4 : ℝ) ≤ α * (M : ℝ)
    · linarith
    · have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      linarith
  have hrA1 : r ≤ A₁.card := by
    have : (r : ℝ) ≤ (A₁.card : ℝ) := by linarith
    exact_mod_cast this
  have hrA2 : r ≤ A₂.card := by
    have : (r : ℝ) ≤ (A₂.card : ℝ) := by linarith
    exact_mod_cast this
  set S : Finset (ZMod M) := A₃.image (fun z => n - z)
  have hS_card : S.card = A₃.card :=
    Finset.card_image_of_injective A₃ (sub_right_injective)
  have hcount_eq : ((A₁ ×ˢ A₂).filter (fun p => n - p.1 - p.2 ∈ A₃)).card =
      ∑ x ∈ S, repCount A₁ A₂ x := by
    refine (Finset.card_eq_sum_card_fiberwise (f := fun p : ZMod M × ZMod M => p.1 + p.2) (t := S) ?_).trans ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe]
      exact Finset.mem_image.mpr ⟨n - p.1 - p.2, hp.2, by ring⟩
    · refine Finset.sum_congr rfl fun x hx => ?_
      unfold repCount
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
        rw [Finset.mem_filter]
        refine ⟨hp.1.1.1, ?_⟩
        have hpx : x - p.1 = p.2 := by rw [← hp.2]; ring
        rw [hpx]; exact hp.1.1.2
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_filter] at hp₁ hp₂
        have h2eq : p₁.2 = p₂.2 := by
          have := hp₁.2.trans hp₂.2.symm
          rw [heq] at this
          exact add_left_cancel this
        exact Prod.ext heq h2eq
      · intro a ha
        rw [Finset.mem_filter] at ha
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨(a, (n - z) - a), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨⟨ha.1, ha.2⟩, ?_⟩, by ring⟩
        have hz' : n - a - (n - z - a) = z := by ring
        rw [hz']; exact hz
  have hpol := pollard_zmod A₂.card A₁ A₂ r rfl hr_ge1 hrA1 hrA2
  have hsplit : ∑ x : ZMod M, min (repCount A₁ A₂ x) r =
      (∑ x ∈ S, min (repCount A₁ A₂ x) r) + (∑ x ∈ Sᶜ, min (repCount A₁ A₂ x) r) :=
    (Finset.sum_add_sum_compl S _).symm
  have hcompl_le : ∑ x ∈ Sᶜ, min (repCount A₁ A₂ x) r ≤ (M - S.card) * r := by
    calc ∑ x ∈ Sᶜ, min (repCount A₁ A₂ x) r
        ≤ ∑ _x ∈ Sᶜ, r := Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = Sᶜ.card * r := by simp
      _ = (M - S.card) * r := by rw [Finset.card_compl, ZMod.card]
  have hS_min_le : ∑ x ∈ S, min (repCount A₁ A₂ x) r ≤ ∑ x ∈ S, repCount A₁ A₂ x :=
    Finset.sum_le_sum fun _ _ => min_le_left _ _
  have hR_bound : (r : ℝ) * ((min M (A₁.card + A₂.card - r) : ℕ) : ℝ) -
      ((M - A₃.card : ℕ) : ℝ) * (r : ℝ) ≤ ((∑ x ∈ S, repCount A₁ A₂ x : ℕ) : ℝ) := by
    have h1R : (r : ℝ) * ((min M (A₁.card + A₂.card - r) : ℕ) : ℝ) ≤
        ((∑ x : ZMod M, min (repCount A₁ A₂ x) r : ℕ) : ℝ) := by exact_mod_cast hpol
    have h2R : ((∑ x : ZMod M, min (repCount A₁ A₂ x) r : ℕ) : ℝ) =
        ((∑ x ∈ S, min (repCount A₁ A₂ x) r : ℕ) : ℝ) +
          ((∑ x ∈ Sᶜ, min (repCount A₁ A₂ x) r : ℕ) : ℝ) := by exact_mod_cast hsplit
    have h3R : ((∑ x ∈ Sᶜ, min (repCount A₁ A₂ x) r : ℕ) : ℝ) ≤
        ((M - A₃.card : ℕ) : ℝ) * (r : ℝ) := by
      rw [← hS_card]; exact_mod_cast hcompl_le
    have h4R : ((∑ x ∈ S, min (repCount A₁ A₂ x) r : ℕ) : ℝ) ≤
        ((∑ x ∈ S, repCount A₁ A₂ x : ℕ) : ℝ) := by exact_mod_cast hS_min_le
    linarith
  have hA3_leM : A₃.card ≤ M := by
    calc A₃.card ≤ (Finset.univ : Finset (ZMod M)).card := Finset.card_le_univ A₃
      _ = M := ZMod.card M
  have hfactor : (α / 2) * (M : ℝ) ≤
      ((min M (A₁.card + A₂.card - r) : ℕ) : ℝ) - ((M - A₃.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub hA3_leM, Nat.cast_min, Nat.cast_sub (by omega : r ≤ A₁.card + A₂.card),
      Nat.cast_add]
    rcases le_total (M : ℝ) ((A₁.card : ℝ) + (A₂.card : ℝ) - (r : ℝ)) with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]; linarith
  rw [hcount_eq]
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hmul : (α ^ 2 / 8) * (M : ℝ) ^ 2 ≤
      (r : ℝ) * (((min M (A₁.card + A₂.card - r) : ℕ) : ℝ) - ((M - A₃.card : ℕ) : ℝ)) := by
    calc (α ^ 2 / 8) * (M : ℝ) ^ 2
        = ((α / 4) * (M : ℝ)) * ((α / 2) * (M : ℝ)) := by ring
      _ ≤ (r : ℝ) * (((min M (A₁.card + A₂.card - r) : ℕ) : ℝ) - ((M - A₃.card : ℕ) : ℝ)) :=
          mul_le_mul hr_ge_half hfactor (by positivity) hr_nn
  linarith [show (r : ℝ) * (((min M (A₁.card + A₂.card - r) : ℕ) : ℝ) - ((M - A₃.card : ℕ) : ℝ)) =
    (r : ℝ) * ((min M (A₁.card + A₂.card - r) : ℕ) : ℝ) - ((M - A₃.card : ℕ) : ℝ) * (r : ℝ) by ring]

/-- Dense 3-function lower bound in ZMod M (prime M) via Pollard's theorem. -/
lemma conv3_dense_lower {M : ℕ} [Fact M.Prime] [NeZero M]
    (g₁ g₂ g₃ : G M → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 8 / δ ≤ (M : ℝ))
    (hg1_nn : ∀ x, 0 ≤ g₁ x) (hg2_nn : ∀ x, 0 ≤ g₂ x) (hg3_nn : ∀ x, 0 ≤ g₃ x)
    (hg1_le : ∀ x, g₁ x ≤ 1 + δ / 20) (hg2_le : ∀ x, g₂ x ≤ 1 + δ / 20)
    (hg3_le : ∀ x, g₃ x ≤ 1 + δ / 20)
    (hE1 : δ ≤ E g₁) (hE2 : δ ≤ E g₂) (hE3 : δ ≤ E g₃)
    (hEsum : 1 + δ ≤ E g₁ + E g₂ + E g₃) (n : G M) :
    δ ^ 5 / 65536 ≤ conv3 g₁ g₂ g₃ n := by
  classical
  let c : ℝ := 1 + δ / 20
  have hc_pos : 0 < c := by positivity
  have hc_ge1 : 1 ≤ c := by dsimp only [c]; linarith
  let h₁ : G M → ℝ := fun x => g₁ x / c
  let h₂ : G M → ℝ := fun x => g₂ x / c
  let h₃ : G M → ℝ := fun x => g₃ x / c
  have hh_le1 : ∀ (g : G M → ℝ), (∀ x, g x ≤ c) → ∀ x, g x / c ≤ 1 := fun g hg x =>
    (div_le_one hc_pos).mpr (hg x)
  have hh1_nn : ∀ x, 0 ≤ h₁ x := fun x => div_nonneg (hg1_nn x) hc_pos.le
  have hh2_nn : ∀ x, 0 ≤ h₂ x := fun x => div_nonneg (hg2_nn x) hc_pos.le
  have hh3_nn : ∀ x, 0 ≤ h₃ x := fun x => div_nonneg (hg3_nn x) hc_pos.le
  have hEh_eq : ∀ g : G M → ℝ, E (fun x => g x / c) = E g / c := fun g => by
    simp_rw [div_eq_mul_inv, mul_comm (g _), Emul]; ring
  let t : ℝ := δ / 8
  have ht_pos : 0 < t := by positivity
  let A₁ : Finset (G M) := Finset.univ.filter (fun x => t ≤ h₁ x)
  let A₂ : Finset (G M) := Finset.univ.filter (fun x => t ≤ h₂ x)
  let A₃ : Finset (G M) := Finset.univ.filter (fun x => t ≤ h₃ x)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Fact.out : M.Prime).pos
  have hlevel : ∀ (h : G M → ℝ), (∀ x, h x ≤ 1) →
      (E h - t) * (M : ℝ) ≤ (((Finset.univ.filter (fun x => t ≤ h x)).card : ℕ) : ℝ) := by
    intro h hh1
    set A := Finset.univ.filter (fun x => t ≤ h x)
    have hsum_le : ∑ x : G M, h x ≤ (A.card : ℝ) + t * (M : ℝ) := by
      have hpt : ∀ x : G M, h x ≤ (if x ∈ A then (1 : ℝ) else 0) + t := by
        intro x
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceIte]; linarith [hh1 x]
        · simp only [hx, ↓reduceIte, zero_add]
          have : ¬ (t ≤ h x) := by
            intro ht; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ht⟩)
          linarith
      calc ∑ x : G M, h x
          ≤ ∑ x : G M, ((if x ∈ A then (1 : ℝ) else 0) + t) := Finset.sum_le_sum fun x _ => hpt x
        _ = (∑ x : G M, if x ∈ A then (1 : ℝ) else 0) + ∑ _x : G M, t := Finset.sum_add_distrib
        _ = (A.card : ℝ) + t * (M : ℝ) := by
            simp [Finset.sum_ite_mem, ZMod.card, mul_comm]
    have hEdef : E h * (M : ℝ) = ∑ x : G M, h x := by
      unfold E; exact div_mul_cancel₀ _ hMpos.ne'
    linarith
  have hEh1 : (3 / 4) * δ ≤ E h₁ := by
    rw [hEh_eq, le_div_iff₀ hc_pos]; dsimp only [c]; nlinarith
  have hEh2 : (3 / 4) * δ ≤ E h₂ := by
    rw [hEh_eq, le_div_iff₀ hc_pos]; dsimp only [c]; nlinarith
  have hEh3 : (3 / 4) * δ ≤ E h₃ := by
    rw [hEh_eq, le_div_iff₀ hc_pos]; dsimp only [c]; nlinarith
  have hEhsum : 1 + (3 / 4) * δ ≤ E h₁ + E h₂ + E h₃ := by
    rw [hEh_eq, hEh_eq, hEh_eq, ← add_div, ← add_div, le_div_iff₀ hc_pos]
    dsimp only [c]; nlinarith
  have hA1 : (δ / 4) * (M : ℝ) ≤ (A₁.card : ℝ) := by
    have := hlevel h₁ (hh_le1 g₁ hg1_le); dsimp only [t, A₁] at this ⊢; nlinarith
  have hA2 : (δ / 4) * (M : ℝ) ≤ (A₂.card : ℝ) := by
    have := hlevel h₂ (hh_le1 g₂ hg2_le); dsimp only [t, A₂] at this ⊢; nlinarith
  have hA3 : (δ / 4) * (M : ℝ) ≤ (A₃.card : ℝ) := by
    have := hlevel h₃ (hh_le1 g₃ hg3_le); dsimp only [t, A₃] at this ⊢; nlinarith
  have hAsum : (1 + δ / 4) * (M : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) + (A₃.card : ℝ) := by
    have l1 := hlevel h₁ (hh_le1 g₁ hg1_le)
    have l2 := hlevel h₂ (hh_le1 g₂ hg2_le)
    have l3 := hlevel h₃ (hh_le1 g₃ hg3_le)
    dsimp only [t, A₁, A₂, A₃] at l1 l2 l3 ⊢
    nlinarith
  have hCD := three_set_cauchy_davenport_quant A₁ A₂ A₃ (δ / 4) (by positivity)
    (by linarith [show 2 / (δ / 4) = 8 / δ by ring]) hA1 hA2 hA3 hAsum n
  -- Lower bound conv3 h₁ h₂ h₃ n by t^3 * count / M^2.
  have hconv3_h : t ^ 3 * (((A₁ ×ˢ A₂).filter (fun p => n - p.1 - p.2 ∈ A₃)).card : ℝ) /
      (M : ℝ) ^ 2 ≤ conv3 h₁ h₂ h₃ n := by
    unfold conv3 conv2 E
    have hrew : (∑ x : G M, h₁ x * ((∑ y : G M, h₂ y * h₃ (n - x - y)) / (M : ℝ))) / (M : ℝ) =
        (∑ p : G M × G M, h₁ p.1 * h₂ p.2 * h₃ (n - p.1 - p.2)) / (M : ℝ) ^ 2 := by
      calc (∑ x : G M, h₁ x * ((∑ y : G M, h₂ y * h₃ (n - x - y)) / (M : ℝ))) / (M : ℝ)
          = (∑ x : G M, (∑ y : G M, h₁ x * h₂ y * h₃ (n - x - y)) / (M : ℝ)) / (M : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← mul_div_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ x : G M, ∑ y : G M, h₁ x * h₂ y * h₃ (n - x - y)) / (M : ℝ) / (M : ℝ) := by
            rw [← Finset.sum_div]
        _ = (∑ p : G M × G M, h₁ p.1 * h₂ p.2 * h₃ (n - p.1 - p.2)) / (M : ℝ) ^ 2 := by
            rw [div_div, ← sq, Fintype.sum_prod_type]
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    calc t ^ 3 * (((A₁ ×ˢ A₂).filter (fun p => n - p.1 - p.2 ∈ A₃)).card : ℝ)
        = ∑ _p ∈ (A₁ ×ˢ A₂).filter (fun p => n - p.1 - p.2 ∈ A₃), t ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ (A₁ ×ˢ A₂).filter (fun p => n - p.1 - p.2 ∈ A₃),
            h₁ p.1 * h₂ p.2 * h₃ (n - p.1 - p.2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_filter, Finset.mem_product] at hp
          have hp1 : t ≤ h₁ p.1 := (Finset.mem_filter.mp hp.1.1).2
          have hp2 : t ≤ h₂ p.2 := (Finset.mem_filter.mp hp.1.2).2
          have hp3 : t ≤ h₃ (n - p.1 - p.2) := (Finset.mem_filter.mp hp.2).2
          have h12 : t * t ≤ h₁ p.1 * h₂ p.2 := mul_le_mul hp1 hp2 ht_pos.le (hh1_nn p.1)
          calc t ^ 3 = (t * t) * t := by ring
            _ ≤ (h₁ p.1 * h₂ p.2) * h₃ (n - p.1 - p.2) :=
                mul_le_mul h12 hp3 ht_pos.le (mul_nonneg (hh1_nn p.1) (hh2_nn p.2))
      _ ≤ ∑ p : G M × G M, h₁ p.1 * h₂ p.2 * h₃ (n - p.1 - p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
            mul_nonneg (mul_nonneg (hh1_nn p.1) (hh2_nn p.2)) (hh3_nn _)
  have hconv3_mono : conv3 h₁ h₂ h₃ n ≤ conv3 g₁ g₂ g₃ n := by
    have hle : ∀ (g : G M → ℝ), (∀ x, 0 ≤ g x) → ∀ x, g x / c ≤ g x := fun g hg x =>
      div_le_self (hg x) hc_ge1
    unfold conv3 conv2
    refine Emono fun x => ?_
    refine mul_le_mul (hle g₁ hg1_nn x) ?_ (Enonneg fun y => mul_nonneg (hh2_nn y) (hh3_nn _))
      (hg1_nn x)
    exact Emono fun y => mul_le_mul (hle g₂ hg2_nn y) (hle g₃ hg3_nn _) (hh3_nn _) (hg2_nn y)
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hstep : δ ^ 5 / 65536 ≤
      t ^ 3 * (((A₁ ×ˢ A₂).filter (fun p => n - p.1 - p.2 ∈ A₃)).card : ℝ) / (M : ℝ) ^ 2 := by
    rw [le_div_iff₀ hM2_pos]
    have hmul : t ^ 3 * (((δ / 4) ^ 2 / 8) * (M : ℝ) ^ 2) ≤
        t ^ 3 * (((A₁ ×ˢ A₂).filter (fun p => n - p.1 - p.2 ∈ A₃)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hCD (by positivity)
    have hconst : δ ^ 5 / 65536 * (M : ℝ) ^ 2 = t ^ 3 * (((δ / 4) ^ 2 / 8) * (M : ℝ) ^ 2) := by
      dsimp only [t]; ring
    linarith
  linarith

private lemma triple_holder_tail' {ι : Type*} [Fintype ι] (d a b : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {p η Ma Mb : ℝ} (hp2 : 2 < p) (hp3 : p < 3) (hη : 0 ≤ η) (_hMa : 0 ≤ Ma) (_hMb : 0 ≤ Mb)
    (hsup : ∀ i, d i ≤ η)
    (hLp_d : (∑ i, (d i) ^ p) ≤ Ma)
    (hLp_a : (∑ i, (a i) ^ p) ≤ Mb)
    (hLp_b : (∑ i, (b i) ^ p) ≤ Mb) :
    (∑ i, d i * a i * b i) ≤ η ^ (3 - p) * (((p - 2) / p) * Ma + (2 / p) * Mb) := by
  have hp0 : 0 < p := by linarith
  have h3p : 0 < 3 - p := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  have hpt : ∀ i : ι, d i * a i * b i ≤
      η ^ (3 - p) * (((p - 2) / p) * (d i) ^ p + (1 / p) * (a i) ^ p + (1 / p) * (b i) ^ p) := by
    intro i
    have hdi := hd i
    have hai := ha i
    have hbi := hb i
    have hd_split : d i ≤ η ^ (3 - p) * (d i) ^ (p - 2) := by
      by_cases h0 : d i = 0
      · rw [h0, Real.zero_rpow hp2_pos.ne', mul_zero]
      · have hpos : 0 < d i := lt_of_le_of_ne hdi (Ne.symm h0)
        have h1 : d i = (d i) ^ (3 - p) * (d i) ^ (p - 2) := by
          rw [← Real.rpow_add hpos]; norm_num
        conv_lhs => rw [h1]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hdi (hsup i) h3p.le) (Real.rpow_nonneg hdi _)
    have hyoung : (d i) ^ (p - 2) * a i * b i ≤
        ((p - 2) / p) * (d i) ^ p + (1 / p) * (a i) ^ p + (1 / p) * (b i) ^ p := by
      have hpow_d : ((d i) ^ (p - 2)) ^ (p / (p - 2)) = (d i) ^ p := by
        rw [← Real.rpow_mul hdi, mul_div_cancel₀ p hp2_pos.ne']
      have hy1 : (d i) ^ (p - 2) * (a i * b i) ≤
          ((d i) ^ (p - 2)) ^ (p / (p - 2)) / (p / (p - 2)) +
            (a i * b i) ^ (p / 2) / (p / 2) := by
        have hconj : Real.HolderConjugate (p / (p - 2)) (p / 2) := by
          rw [Real.holderConjugate_iff]
          refine ⟨by rw [one_lt_div hp2_pos]; linarith, ?_⟩
          field_simp [hp0.ne', hp2_pos.ne']
          ring
        exact Real.young_inequality_of_nonneg (Real.rpow_nonneg hdi _)
          (mul_nonneg hai hbi) hconj
      have hy2 : (a i * b i) ^ (p / 2) ≤ ((a i) ^ p + (b i) ^ p) / 2 := by
        rw [Real.mul_rpow hai hbi]
        have hsq : 0 ≤ ((a i) ^ (p / 2) - (b i) ^ (p / 2)) ^ 2 := sq_nonneg _
        have ha2 : ((a i) ^ (p / 2)) ^ 2 = (a i) ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hai]; norm_num
        have hb2 : ((b i) ^ (p / 2)) ^ 2 = (b i) ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbi]; norm_num
        nlinarith
      rw [hpow_d] at hy1
      have hdiv1 : (d i) ^ p / (p / (p - 2)) = ((p - 2) / p) * (d i) ^ p := by
        field_simp [hp0.ne', hp2_pos.ne']
      have hdiv2 : ((a i) ^ p + (b i) ^ p) / 2 / (p / 2) =
          (1 / p) * (a i) ^ p + (1 / p) * (b i) ^ p := by
        field_simp [hp0.ne']
      have hdiv3 : (a i * b i) ^ (p / 2) / (p / 2) ≤ ((a i) ^ p + (b i) ^ p) / 2 / (p / 2) :=
        div_le_div_of_nonneg_right hy2 (by positivity)
      linarith [show (d i) ^ (p - 2) * a i * b i = (d i) ^ (p - 2) * (a i * b i) by ring]
    calc d i * a i * b i
        = d i * (a i * b i) := by ring
      _ ≤ (η ^ (3 - p) * (d i) ^ (p - 2)) * (a i * b i) :=
          mul_le_mul_of_nonneg_right hd_split (mul_nonneg hai hbi)
      _ = η ^ (3 - p) * ((d i) ^ (p - 2) * a i * b i) := by ring
      _ ≤ η ^ (3 - p) * (((p - 2) / p) * (d i) ^ p + (1 / p) * (a i) ^ p + (1 / p) * (b i) ^ p) :=
          mul_le_mul_of_nonneg_left hyoung (Real.rpow_nonneg hη _)
  calc ∑ i, d i * a i * b i
      ≤ ∑ i, η ^ (3 - p) * (((p - 2) / p) * (d i) ^ p + (1 / p) * (a i) ^ p + (1 / p) * (b i) ^ p) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = η ^ (3 - p) * (((p - 2) / p) * (∑ i, (d i) ^ p) +
          (1 / p) * (∑ i, (a i) ^ p) + (1 / p) * (∑ i, (b i) ^ p)) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ η ^ (3 - p) * (((p - 2) / p) * Ma + (2 / p) * Mb) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hη _)
        have h1 : ((p - 2) / p) * (∑ i, (d i) ^ p) ≤ ((p - 2) / p) * Ma :=
          mul_le_mul_of_nonneg_left hLp_d (by positivity)
        have h2 : (1 / p) * (∑ i, (a i) ^ p) ≤ (1 / p) * Mb :=
          mul_le_mul_of_nonneg_left hLp_a (by positivity)
        have h3 : (1 / p) * (∑ i, (b i) ^ p) ≤ (1 / p) * Mb :=
          mul_le_mul_of_nonneg_left hLp_b (by positivity)
        linarith [show (1 / p) * Mb + (1 / p) * Mb = (2 / p) * Mb by ring]

/-- Shao (2014) Proposition 4.1: three-variable transference with Pollard's theorem in ZMod M. -/
theorem ternary_transference_shao
    (p K δ : ℝ) (hp2 : 2 < p) (hp3 : p < 3) (hK : 0 < K) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (M : ℕ) [Fact M.Prime] [NeZero M],
        (8 / δ : ℝ) ≤ (M : ℝ) →
        ∀ (f₁ f₂ f₃ u₁ u₂ u₃ : G M → ℝ),
          (∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ u₁ x ∧
                0 ≤ f₂ x ∧ f₂ x ≤ u₂ x ∧
                0 ≤ f₃ x ∧ f₃ x ≤ u₃ x) →
          δ ≤ E f₁ → δ ≤ E f₂ → δ ≤ E f₃ →
          1 + δ ≤ E f₁ + E f₂ + E f₃ →
          (∑ r : G M, ‖F f₁ r‖ ^ p) ≤ K ^ p →
          (∑ r : G M, ‖F f₂ r‖ ^ p) ≤ K ^ p →
          (∑ r : G M, ‖F f₃ r‖ ^ p) ≤ K ^ p →
          (∀ r : G M, ‖F (fun x => u₁ x - 1) r‖ ≤ ε ∧
                      ‖F (fun x => u₂ x - 1) r‖ ≤ ε ∧
                      ‖F (fun x => u₃ x - 1) r‖ ≤ ε) →
          ∀ n : G M, 0 < conv3 f₁ f₂ f₃ n := by
  classical
  have hp0 : 0 < p := by linarith
  have h3p : 0 < 3 - p := by linarith
  let target : ℝ := δ ^ 5 / 131072
  have htarget_pos : 0 < target := by positivity
  let C_tr : ℝ := 3 * (2 * K) ^ p + 1
  have hCtr_pos : 0 < C_tr := by positivity
  let η : ℝ := min 1 ((target / C_tr) ^ (1 / (3 - p)))
  have hη_pos : 0 < η := lt_min one_pos (Real.rpow_pos_of_pos (div_pos htarget_pos hCtr_pos) _)
  have hη_bound : η ^ (3 - p) * C_tr ≤ target := by
    have hη_le : η ≤ (target / C_tr) ^ (1 / (3 - p)) := min_le_right _ _
    calc η ^ (3 - p) * C_tr
        ≤ ((target / C_tr) ^ (1 / (3 - p))) ^ (3 - p) * C_tr := by gcongr
      _ = (target / C_tr) * C_tr := by
          rw [← Real.rpow_mul (div_pos htarget_pos hCtr_pos).le, one_div_mul_cancel h3p.ne',
            Real.rpow_one]
      _ = target := div_mul_cancel₀ target hCtr_pos.ne'
  let K_div : ℕ := max 1 ⌈8 * Real.pi / η⌉₊
  have hKdiv_pos : 1 ≤ K_div := le_max_left _ _
  have hKdiv_bound : 8 * Real.pi / (K_div : ℝ) ≤ η := by
    have hKdiv_ge : 8 * Real.pi / η ≤ (K_div : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈8 * Real.pi / η⌉₊)
    have hKdivR : (0 : ℝ) < (K_div : ℝ) := by exact_mod_cast hKdiv_pos
    rw [div_le_iff₀ hKdivR]
    have := (div_le_iff₀ hη_pos).mp hKdiv_ge
    linarith
  let d_max : ℕ := ⌈3 * K ^ p / η ^ p⌉₊
  let ε : ℝ := min (1 / 2) ((δ / 20) / ((K_div : ℝ) ^ d_max))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  refine ⟨ε, hε_pos, ?_⟩
  intro M _ _ hM f₁ f₂ f₃ u₁ u₂ u₃ hdom hE1 hE2 hE3 hEsum hL1 hL2 hL3 hdec n
  have hE_le_two : ∀ (f u : G M → ℝ), (∀ x, f x ≤ u x) → ‖F (fun x => u x - 1) 0‖ ≤ ε → E f ≤ 2 := by
    intro f u hfu h0
    rw [Fzero, Complex.norm_real, Real.norm_eq_abs, Esub, Econst] at h0
    have hu1 : E u ≤ 1 + ε := by linarith [(abs_le.mp h0).2]
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    linarith [Emono hfu]
  have hEf1_le2 : E f₁ ≤ 2 := hE_le_two f₁ u₁ (fun x => (hdom x).2.1) (hdec 0).1
  have hEf2_le2 : E f₂ ≤ 2 := hE_le_two f₂ u₂ (fun x => (hdom x).2.2.2.1) (hdec 0).2.1
  have hEf3_le2 : E f₃ ≤ 2 := hE_le_two f₃ u₃ (fun x => (hdom x).2.2.2.2.2) (hdec 0).2.2
  let S : Finset (G M) :=
    univ.filter (fun r => η ≤ ‖F f₁ r‖ ∨ η ≤ ‖F f₂ r‖ ∨ η ≤ ‖F f₃ r‖)
  have hS_card : S.card ≤ d_max := by
    have hS_bound : (S.card : ℝ) * η ^ p ≤ 3 * K ^ p := by
      have hterm : ∀ r ∈ S, η ^ p ≤ ‖F f₁ r‖ ^ p + ‖F f₂ r‖ ^ p + ‖F f₃ r‖ ^ p := by
        intro r hr
        have hmem := (Finset.mem_filter.mp hr).2
        have h1nn : 0 ≤ ‖F f₁ r‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        have h2nn : 0 ≤ ‖F f₂ r‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        have h3nn : 0 ≤ ‖F f₃ r‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        rcases hmem with h1 | h2 | h3
        · have := Real.rpow_le_rpow hη_pos.le h1 hp0.le; linarith
        · have := Real.rpow_le_rpow hη_pos.le h2 hp0.le; linarith
        · have := Real.rpow_le_rpow hη_pos.le h3 hp0.le; linarith
      calc (S.card : ℝ) * η ^ p
          = ∑ _r ∈ S, η ^ p := by simp
        _ ≤ ∑ r ∈ S, (‖F f₁ r‖ ^ p + ‖F f₂ r‖ ^ p + ‖F f₃ r‖ ^ p) := Finset.sum_le_sum hterm
        _ ≤ ∑ r : G M, (‖F f₁ r‖ ^ p + ‖F f₂ r‖ ^ p + ‖F f₃ r‖ ^ p) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun r _ _ => by positivity
        _ = (∑ r : G M, ‖F f₁ r‖ ^ p) + (∑ r : G M, ‖F f₂ r‖ ^ p) + (∑ r : G M, ‖F f₃ r‖ ^ p) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ 3 * K ^ p := by linarith
    have hle : (S.card : ℝ) ≤ 3 * K ^ p / η ^ p :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hη_pos p)).mpr hS_bound
    exact_mod_cast (hle.trans (Nat.le_ceil _))
  obtain ⟨B, hB_ne, hB_size, hB_ch⟩ := exists_bohr_set (N := M) S K_div hKdiv_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_ne.card_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  let β : G M → ℝ := fun x => if x ∈ B then (M : ℝ) / (B.card : ℝ) else 0
  let φ : G M → ℝ := conv2 β (fun x => β (-x))
  have hβ_nn : ∀ x, 0 ≤ β x := fun x => by dsimp only [β]; split_ifs <;> positivity
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => conv2_nonneg hβ_nn (fun y => hβ_nn (-y)) x
  have hEβ : E β = 1 := by
    unfold E
    simp only [β, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hBpos.ne', hMpos.ne']
  have hEφ : E φ = 1 := by
    have hneg : E (fun x => β (-x)) = E β := by
      unfold E; congr 1; exact Fintype.sum_equiv (Equiv.neg (G M)) _ _ fun _ => rfl
    rw [show φ = conv2 β (fun x => β (-x)) from rfl, E_conv2, hneg, hEβ, mul_one]
  have hFφ_eq : ∀ r : G M, F φ r = ((‖F β r‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [show φ = conv2 β (fun x => β (-x)) from rfl, F_conv2, F_neg_eq_conj, Complex.mul_conj']
    push_cast; rfl
  have hFβ_le1 : ∀ r : G M, ‖F β r‖ ≤ 1 := fun r => by
    have := boundF β hβ_nn r; rwa [hEβ] at this
  have hFφ_norm : ∀ r : G M, ‖F φ r‖ = ‖F β r‖ ^ 2 := fun r => by
    rw [hFφ_eq r, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hFφ_le1 : ∀ r : G M, ‖F φ r‖ ≤ 1 := fun r => by
    rw [hFφ_norm r]; nlinarith [norm_nonneg (F β r), hFβ_le1 r]
  have hFφ_l1 : ∑ r : G M, ‖F φ r‖ ≤ (K_div : ℝ) ^ d_max := by
    have hsum_eq : ∑ r : G M, ‖F φ r‖ = E (fun x => (β x) ^ 2) := by
      simp_rw [hFφ_norm]; exact parseF β
    rw [hsum_eq]
    have hEβ2 : E (fun x => (β x) ^ 2) = (M : ℝ) / (B.card : ℝ) := by
      unfold E
      have hsq : ∀ x : G M, (β x) ^ 2 = if x ∈ B then ((M : ℝ) / (B.card : ℝ)) ^ 2 else 0 := by
        intro x; dsimp only [β]; split_ifs <;> simp
      simp_rw [hsq]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp [hBpos.ne', hMpos.ne']
    rw [hEβ2]
    have h1 : (M : ℝ) / (B.card : ℝ) ≤ (K_div : ℝ) ^ S.card := (div_le_iff₀ hBpos).mpr (by linarith)
    exact h1.trans (pow_le_pow_right₀ (by exact_mod_cast hKdiv_pos) hS_card)
  have hFφ_near_one : ∀ r ∈ S, ‖1 - F φ r‖ ≤ 4 * Real.pi / (K_div : ℝ) := by
    intro r hr
    have hβ_near : ‖F β r - 1‖ ≤ 2 * Real.pi / (K_div : ℝ) := by
      have hsub : F β r - 1 = C (fun x => (β x : ℂ) * (ch r x - 1)) := by
        unfold F
        have h1 : (1 : ℂ) = C (fun x => (β x : ℂ)) := by rw [Cof, hEβ, Complex.ofReal_one]
        conv_lhs => rw [h1]
        rw [← Csub]; congr 1; funext x; ring
      rw [hsub]
      unfold C
      rw [norm_div, Complex.norm_natCast]
      refine (div_le_div_of_nonneg_right (norm_sum_le _ _) hMpos.le).trans ?_
      have hterm : ∑ x : G M, ‖(β x : ℂ) * (ch r x - 1)‖ ≤
          ∑ x : G M, β x * (2 * Real.pi / (K_div : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ_nn x)]
        by_cases hx : x ∈ B
        · exact mul_le_mul_of_nonneg_left (hB_ch x hx r hr) (hβ_nn x)
        · simp [β, hx]
      calc (∑ x : G M, ‖(β x : ℂ) * (ch r x - 1)‖) / (M : ℝ)
          ≤ (∑ x : G M, β x * (2 * Real.pi / (K_div : ℝ))) / (M : ℝ) :=
            div_le_div_of_nonneg_right hterm hMpos.le
        _ = E β * (2 * Real.pi / (K_div : ℝ)) := by unfold E; rw [← Finset.sum_mul, mul_div_right_comm]
        _ = 2 * Real.pi / (K_div : ℝ) := by rw [hEβ, one_mul]
    have hnorm_ge : 1 - ‖F β r‖ ≤ 2 * Real.pi / (K_div : ℝ) := by
      have hrev : ‖(1 : ℂ)‖ - ‖F β r‖ ≤ ‖(1 : ℂ) - F β r‖ := norm_sub_norm_le _ _
      rw [norm_one, norm_sub_rev] at hrev
      exact hrev.trans hβ_near
    rw [hFφ_eq r]
    have hreal : (1 : ℂ) - ((‖F β r‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖F β r‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ 1 - ‖F β r‖ ^ 2 := by nlinarith [norm_nonneg (F β r), hFβ_le1 r]
    rw [abs_of_nonneg hnn, show 1 - ‖F β r‖ ^ 2 = (1 - ‖F β r‖) * (1 + ‖F β r‖) by ring]
    have h1plus : 1 + ‖F β r‖ ≤ 2 := by linarith [hFβ_le1 r]
    calc (1 - ‖F β r‖) * (1 + ‖F β r‖)
        ≤ (2 * Real.pi / (K_div : ℝ)) * 2 := mul_le_mul hnorm_ge h1plus (by positivity) (by positivity)
      _ = 4 * Real.pi / (K_div : ℝ) := by ring
  let g₁ := conv2 f₁ φ
  let g₂ := conv2 f₂ φ
  let g₃ := conv2 f₃ φ
  have hg1_nn : ∀ x, 0 ≤ g₁ x := fun x => conv2_nonneg (fun y => (hdom y).1) hφ_nn x
  have hg2_nn : ∀ x, 0 ≤ g₂ x := fun x => conv2_nonneg (fun y => (hdom y).2.2.1) hφ_nn x
  have hg3_nn : ∀ x, 0 ≤ g₃ x := fun x => conv2_nonneg (fun y => (hdom y).2.2.2.2.1) hφ_nn x
  have hg_le : ∀ (f u : G M → ℝ), (∀ x, f x ≤ u x) →
      (∀ r, ‖F (fun x => u x - 1) r‖ ≤ ε) → ∀ x, conv2 f φ x ≤ 1 + δ / 20 := by
    intro f u hfu hu x
    have h1 : conv2 f φ x ≤ conv2 u φ x := conv2_mono_left hfu hφ_nn x
    have h2 : conv2 u φ x - 1 = conv2 (fun y => u y - 1) φ x := by
      unfold conv2
      have h1eq : (1 : ℝ) = E (fun y => φ (x - y)) := by rw [Eshift, hEφ]
      calc E (fun y => u y * φ (x - y)) - 1
          = E (fun y => u y * φ (x - y)) - E (fun y => φ (x - y)) := by rw [← h1eq]
        _ = E (fun y => u y * φ (x - y) - φ (x - y)) := (Esub _ _).symm
        _ = E (fun y => (u y - 1) * φ (x - y)) := by congr 1; funext y; ring
    have h3 : |conv2 (fun y => u y - 1) φ x| ≤ ε * (K_div : ℝ) ^ d_max := by
      have hnorm : |conv2 (fun y => u y - 1) φ x| = ‖(conv2 (fun y => u y - 1) φ x : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, conv2_eq_fourier]
      calc ‖∑ r : G M, F (fun y => u y - 1) r * F φ r * ch r (-x)‖
          ≤ ∑ r : G M, ‖F (fun y => u y - 1) r * F φ r * ch r (-x)‖ := norm_sum_le _ _
        _ = ∑ r : G M, ‖F (fun y => u y - 1) r‖ * ‖F φ r‖ := by
            refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, norm_mul, cn, mul_one]
        _ ≤ ∑ r : G M, ε * ‖F φ r‖ :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hu r) (norm_nonneg _)
        _ = ε * ∑ r : G M, ‖F φ r‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ ε * (K_div : ℝ) ^ d_max := mul_le_mul_of_nonneg_left hFφ_l1 hε_pos.le
    have hε_prod : ε * (K_div : ℝ) ^ d_max ≤ δ / 20 := by
      have hle : ε ≤ (δ / 20) / ((K_div : ℝ) ^ d_max) := min_le_right _ _
      exact (le_div_iff₀ (by positivity)).mp hle
    linarith [(abs_le.mp h3).2]
  have hg1_le : ∀ x, g₁ x ≤ 1 + δ / 20 := hg_le f₁ u₁ (fun x => (hdom x).2.1) (fun r => (hdec r).1)
  have hg2_le : ∀ x, g₂ x ≤ 1 + δ / 20 := hg_le f₂ u₂ (fun x => (hdom x).2.2.2.1) (fun r => (hdec r).2.1)
  have hg3_le : ∀ x, g₃ x ≤ 1 + δ / 20 := hg_le f₃ u₃ (fun x => (hdom x).2.2.2.2.2) (fun r => (hdec r).2.2)
  have hEg1 : E g₁ = E f₁ := by rw [show g₁ = conv2 f₁ φ from rfl, E_conv2, hEφ, mul_one]
  have hEg2 : E g₂ = E f₂ := by rw [show g₂ = conv2 f₂ φ from rfl, E_conv2, hEφ, mul_one]
  have hEg3 : E g₃ = E f₃ := by rw [show g₃ = conv2 f₃ φ from rfl, E_conv2, hEφ, mul_one]
  have hconv3_g : δ ^ 5 / 65536 ≤ conv3 g₁ g₂ g₃ n :=
    conv3_dense_lower g₁ g₂ g₃ δ hδ hδ1 hM hg1_nn hg2_nn hg3_nn hg1_le hg2_le hg3_le
      (hEg1 ▸ hE1) (hEg2 ▸ hE2) (hEg3 ▸ hE3) (by linarith) n
  have hFg_le : ∀ (f : G M → ℝ) (r : G M), ‖F (conv2 f φ) r‖ ≤ ‖F f r‖ := by
    intro f r; rw [F_conv2, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hFφ_le1 r)
  have hFg_Lp : ∀ (f : G M → ℝ), (∑ r : G M, ‖F f r‖ ^ p) ≤ K ^ p →
      (∑ r : G M, ‖F (conv2 f φ) r‖ ^ p) ≤ K ^ p := by
    intro f hLf
    exact (Finset.sum_le_sum fun r _ => Real.rpow_le_rpow (norm_nonneg _) (hFg_le f r) hp0.le).trans hLf
  have hdiff_Lp : ∀ (f : G M → ℝ), (∑ r : G M, ‖F f r‖ ^ p) ≤ K ^ p →
      (∑ r : G M, ‖F f r - F (conv2 f φ) r‖ ^ p) ≤ (2 * K) ^ p := by
    intro f hLf
    calc ∑ r : G M, ‖F f r - F (conv2 f φ) r‖ ^ p
        ≤ ∑ r : G M, (2 * ‖F f r‖) ^ p := by
          refine Finset.sum_le_sum fun r _ => Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
          calc ‖F f r - F (conv2 f φ) r‖
              ≤ ‖F f r‖ + ‖F (conv2 f φ) r‖ := norm_sub_le _ _
            _ ≤ ‖F f r‖ + ‖F f r‖ := by linarith [hFg_le f r]
            _ = 2 * ‖F f r‖ := by ring
      _ = 2 ^ p * ∑ r : G M, ‖F f r‖ ^ p := by
          simp_rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _), ← Finset.mul_sum]
      _ ≤ 2 ^ p * K ^ p := mul_le_mul_of_nonneg_left hLf (by positivity)
      _ = (2 * K) ^ p := (Real.mul_rpow (by norm_num) (by linarith)).symm
  have hdiff_sup : ∀ (f : G M → ℝ), (∀ x, 0 ≤ f x) → E f ≤ 2 →
      (∀ r : G M, η ≤ ‖F f r‖ → r ∈ S) →
      ∀ r : G M, ‖F f r - F (conv2 f φ) r‖ ≤ η := by
    intro f hfnn hf2 hmemS r
    have hfac : F f r - F (conv2 f φ) r = F f r * (1 - F φ r) := by rw [F_conv2]; ring
    rw [hfac, norm_mul]
    by_cases hbig : η ≤ ‖F f r‖
    · have hrS : r ∈ S := hmemS r hbig
      have hFr : ‖F f r‖ ≤ 2 := (boundF f hfnn r).trans hf2
      calc ‖F f r‖ * ‖1 - F φ r‖
          ≤ 2 * (4 * Real.pi / (K_div : ℝ)) :=
            mul_le_mul hFr (hFφ_near_one r hrS) (norm_nonneg _) (by norm_num)
        _ = 8 * Real.pi / (K_div : ℝ) := by ring
        _ ≤ η := hKdiv_bound
    · push Not at hbig
      have h1sub : ‖1 - F φ r‖ ≤ 1 := by
        rw [hFφ_eq r]
        have hreal : (1 : ℂ) - ((‖F β r‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖F β r‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hreal, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by nlinarith [norm_nonneg (F β r), hFβ_le1 r])]
        nlinarith [norm_nonneg (F β r)]
      calc ‖F f r‖ * ‖1 - F φ r‖ ≤ ‖F f r‖ * 1 := mul_le_mul_of_nonneg_left h1sub (norm_nonneg _)
        _ ≤ η := by linarith
  have hsup1 : ∀ r, ‖F f₁ r - F g₁ r‖ ≤ η :=
    hdiff_sup f₁ (fun x => (hdom x).1) hEf1_le2 (fun r hr => Finset.mem_filter.mpr ⟨mem_univ r, Or.inl hr⟩)
  have hsup2 : ∀ r, ‖F f₂ r - F g₂ r‖ ≤ η :=
    hdiff_sup f₂ (fun x => (hdom x).2.2.1) hEf2_le2 (fun r hr => Finset.mem_filter.mpr ⟨mem_univ r, Or.inr (Or.inl hr)⟩)
  have hsup3 : ∀ r, ‖F f₃ r - F g₃ r‖ ≤ η :=
    hdiff_sup f₃ (fun x => (hdom x).2.2.2.2.1) hEf3_le2 (fun r hr => Finset.mem_filter.mpr ⟨mem_univ r, Or.inr (Or.inr hr)⟩)
  have hdiff_conv : |conv3 f₁ f₂ f₃ n - conv3 g₁ g₂ g₃ n| ≤ target := by
    have hnorm_eq : |conv3 f₁ f₂ f₃ n - conv3 g₁ g₂ g₃ n| =
        ‖(conv3 f₁ f₂ f₃ n : ℂ) - (conv3 g₁ g₂ g₃ n : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, conv3_eq_fourier, conv3_eq_fourier, ← Finset.sum_sub_distrib]
    have hK2p : K ^ p ≤ (2 * K) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp0.le
    have hM_nn : (0 : ℝ) ≤ (2 * K) ^ p := by positivity
    have hT1 := triple_holder_tail' (fun r => ‖F f₁ r - F g₁ r‖) (fun r => ‖F f₂ r‖) (fun r => ‖F f₃ r‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hp2 hp3 hη_pos.le hM_nn hM_nn hsup1 (hdiff_Lp f₁ hL1) (hL2.trans hK2p) (hL3.trans hK2p)
    have hT2 := triple_holder_tail' (fun r => ‖F f₂ r - F g₂ r‖) (fun r => ‖F g₁ r‖) (fun r => ‖F f₃ r‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hp2 hp3 hη_pos.le hM_nn hM_nn hsup2 (hdiff_Lp f₂ hL2) ((hFg_Lp f₁ hL1).trans hK2p) (hL3.trans hK2p)
    have hT3 := triple_holder_tail' (fun r => ‖F f₃ r - F g₃ r‖) (fun r => ‖F g₁ r‖) (fun r => ‖F g₂ r‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hp2 hp3 hη_pos.le hM_nn hM_nn hsup3 (hdiff_Lp f₃ hL3) ((hFg_Lp f₁ hL1).trans hK2p) ((hFg_Lp f₂ hL2).trans hK2p)
    have hcoeff : ((p - 2) / p) * (2 * K) ^ p + (2 / p) * (2 * K) ^ p = (2 * K) ^ p := by
      field_simp [hp0.ne']; ring
    rw [hcoeff] at hT1 hT2 hT3
    have hstep : ‖∑ r : G M, (F f₁ r * F f₂ r * F f₃ r * ch r (-n) -
        F g₁ r * F g₂ r * F g₃ r * ch r (-n))‖ ≤
        (∑ r : G M, ‖F f₁ r - F g₁ r‖ * ‖F f₂ r‖ * ‖F f₃ r‖) +
        (∑ r : G M, ‖F f₂ r - F g₂ r‖ * ‖F g₁ r‖ * ‖F f₃ r‖) +
        (∑ r : G M, ‖F f₃ r - F g₃ r‖ * ‖F g₁ r‖ * ‖F g₂ r‖) := by
      calc ‖∑ r : G M, (F f₁ r * F f₂ r * F f₃ r * ch r (-n) -
              F g₁ r * F g₂ r * F g₃ r * ch r (-n))‖
          ≤ ∑ r : G M, ‖F f₁ r * F f₂ r * F f₃ r * ch r (-n) -
              F g₁ r * F g₂ r * F g₃ r * ch r (-n)‖ := norm_sum_le _ _
        _ ≤ ∑ r : G M, (‖F f₁ r - F g₁ r‖ * ‖F f₂ r‖ * ‖F f₃ r‖ +
              ‖F f₂ r - F g₂ r‖ * ‖F g₁ r‖ * ‖F f₃ r‖ +
              ‖F f₃ r - F g₃ r‖ * ‖F g₁ r‖ * ‖F g₂ r‖) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have htel : F f₁ r * F f₂ r * F f₃ r * ch r (-n) -
                F g₁ r * F g₂ r * F g₃ r * ch r (-n) =
                ((F f₁ r - F g₁ r) * F f₂ r * F f₃ r +
                  F g₁ r * (F f₂ r - F g₂ r) * F f₃ r +
                  F g₁ r * F g₂ r * (F f₃ r - F g₃ r)) * ch r (-n) := by ring
            rw [htel, norm_mul, cn, mul_one]
            have h1 := norm_add_le ((F f₁ r - F g₁ r) * F f₂ r * F f₃ r +
              F g₁ r * (F f₂ r - F g₂ r) * F f₃ r) (F g₁ r * F g₂ r * (F f₃ r - F g₃ r))
            have h2 := norm_add_le ((F f₁ r - F g₁ r) * F f₂ r * F f₃ r)
              (F g₁ r * (F f₂ r - F g₂ r) * F f₃ r)
            simp only [norm_mul] at h1 h2
            linarith
        _ = _ := by simp only [Finset.sum_add_distrib]
    have h3le : 3 * (η ^ (3 - p) * (2 * K) ^ p) ≤ η ^ (3 - p) * C_tr := by
      dsimp only [C_tr]
      have hη_nn : 0 ≤ η ^ (3 - p) := Real.rpow_nonneg hη_pos.le _
      linarith
    linarith
  have hlow := (abs_le.mp hdiff_conv).1
  dsimp only [target] at hlow
  have hδ5 : 0 < δ ^ 5 / 131072 := by positivity
  linarith

end

end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
