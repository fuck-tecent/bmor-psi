import Mathlib

/-! covering-hough-distortion-and-local-lemma (solver 1).
Part 1: Lovasz local lemma in counting form. Part 2: two elementary inequalities.
Part 3: Hough's minimum modulus theorem via the BBMST distortion method with threshold 1/2
(stages are the primes in increasing order; the only analytic input is a Mertens or Chebyshev bound). -/

open Finset

noncomputable section

open Classical

namespace CHD

-- @@ P1
theorem p1_card_insert {ι Ω : Type} [Fintype ι] [Fintype Ω] (E : ι → Finset Ω) (j : ι) (T : Finset ι) :
    ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ insert j T, ω ∉ E l)).card : ℝ) =
      ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ T, ω ∉ E l)).card : ℝ) -
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E j ∧ ∀ l ∈ T, ω ∉ E l)).card : ℝ) := by
  have h1 : Finset.univ.filter (fun ω : Ω => ∀ l ∈ insert j T, ω ∉ E l) =
      (Finset.univ.filter (fun ω : Ω => ∀ l ∈ T, ω ∉ E l)).filter (fun ω => ¬ (ω ∈ E j)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]
    tauto
  have h2 : Finset.univ.filter (fun ω : Ω => ω ∈ E j ∧ ∀ l ∈ T, ω ∉ E l) =
      (Finset.univ.filter (fun ω : Ω => ∀ l ∈ T, ω ∉ E l)).filter (fun ω => ω ∈ E j) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h3 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun ω : Ω => ∀ l ∈ T, ω ∉ E l)) (fun ω => ω ∈ E j)
  rw [h1, h2, ← h3]
  push_cast
  ring

theorem p1_mono {ι Ω : Type} [Fintype ι] [Fintype Ω] (E : ι → Finset Ω) (i : ι) {S T : Finset ι}
    (hST : S ⊆ T) :
    ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ l ∈ T, ω ∉ E l)).card : ℝ) ≤
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ l ∈ S, ω ∉ E l)).card : ℝ) := by
  have h : Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ l ∈ T, ω ∉ E l) ⊆
      Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ l ∈ S, ω ∉ E l) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact ⟨hω.1, fun l hl => hω.2 l (hST hl)⟩
  exact_mod_cast Finset.card_le_card h

theorem p1_prod_anti {ι : Type} {S T : Finset ι} {f : ι → ℝ}
    (hST : S ⊆ T) (h0 : ∀ i ∈ T, 0 ≤ f i) (h1 : ∀ i ∈ T, f i ≤ 1) :
    (∏ i ∈ T, f i) ≤ ∏ i ∈ S, f i := by
  rw [← Finset.prod_sdiff hST]
  exact mul_le_of_le_one_left
    (Finset.prod_nonneg fun i hi => h0 i (hST hi))
    (Finset.prod_le_one₀
      (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1))

theorem p1_chain {ι Ω : Type} [Fintype ι] [Fintype Ω] (E : ι → Finset Ω) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (T S U : Finset ι)
    (hST : S ⊆ T) (hUT : U ⊆ T) (hSU : Disjoint S U)
    (hcond : ∀ R, R ⊂ T → ∀ i, i ∉ R →
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ l ∈ R, ω ∉ E l)).card : ℝ) ≤
        x i * ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ R, ω ∉ E l)).card : ℝ)) :
    ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S, ω ∉ E l)).card : ℝ) * ∏ j ∈ U, (1 - x j) ≤
      ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S ∪ U, ω ∉ E l)).card : ℝ) := by
  revert hUT hSU
  induction U using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert i U hiU ih =>
      intro hUT hSU
      have hiT : i ∈ T := hUT (Finset.mem_insert_self i U)
      have hUT' : U ⊆ T := fun j hj => hUT (Finset.mem_insert_of_mem hj)
      have hiS : i ∉ S := by
        intro hiS
        exact Finset.disjoint_left.mp hSU hiS (Finset.mem_insert_self i U)
      have hSU' : Disjoint S U := Finset.disjoint_left.mpr fun j hjS hjU =>
        Finset.disjoint_left.mp hSU hjS (Finset.mem_insert_of_mem hjU)
      have hiR : i ∉ S ∪ U := by
        rw [Finset.mem_union]
        rintro (h | h)
        · exact hiS h
        · exact hiU h
      have hRT : S ∪ U ⊆ T := Finset.union_subset hST hUT'
      have hRproper : S ∪ U ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hRT, ?_⟩
        intro heq
        exact hiR (heq.symm ▸ hiT)
      have hbound := hcond (S ∪ U) hRproper i hiR
      have hsplit := p1_card_insert E i (S ∪ U)
      have hxi := hx i
      have hstep : (1 - x i) *
          ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S ∪ U, ω ∉ E l)).card : ℝ) ≤
          ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S ∪ insert i U, ω ∉ E l)).card : ℝ) := by
        rw [Finset.union_insert, hsplit]
        nlinarith
      rw [Finset.prod_insert hiU]
      calc
        ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S, ω ∉ E l)).card : ℝ) *
            ((1 - x i) * ∏ j ∈ U, (1 - x j)) =
            (1 - x i) * (((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S, ω ∉ E l)).card : ℝ) *
              ∏ j ∈ U, (1 - x j)) := by ring
        _ ≤ (1 - x i) *
            ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S ∪ U, ω ∉ E l)).card : ℝ) :=
          mul_le_mul_of_nonneg_left (ih hUT' hSU') (by linarith)
        _ ≤ _ := hstep

theorem p1_claim {ι Ω : Type} [Fintype ι] [Fintype Ω] (E : ι → Finset Ω) (G : ι → Finset ι) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hind : ∀ i : ι, ∀ S : Finset ι, (∀ j ∈ S, j ≠ i ∧ j ∉ G i) →
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℝ) *
          (Fintype.card Ω : ℝ) =
        ((E i).card : ℝ) * ((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℝ))
    (hcrit : ∀ i : ι,
      ((E i).card : ℝ) ≤ (x i * ∏ j ∈ G i, (1 - x j)) * (Fintype.card Ω : ℝ))
    (hc : 0 < (Fintype.card Ω : ℝ)) (S : Finset ι) : ∀ i, i ∉ S →
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ l ∈ S, ω ∉ E l)).card : ℝ) ≤
        x i * ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S, ω ∉ E l)).card : ℝ) := by
  refine Finset.strongInductionOn S ?_
  intro S ih i hiS
  set S2 := S.filter (fun j => j ∉ G i) with hS2def
  set U := S.filter (fun j => j ∈ G i) with hUdef
  have hS2S : S2 ⊆ S := Finset.filter_subset _ _
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hUG : U ⊆ G i := by
    intro j hj
    rw [hUdef, Finset.mem_filter] at hj
    exact hj.2
  have hdisj : Disjoint S2 U := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [hS2def, Finset.mem_filter] at hj1
    rw [hUdef, Finset.mem_filter] at hj2
    exact hj1.2 hj2.2
  have hunion : S2 ∪ U = S := by
    ext j
    rw [Finset.mem_union, hS2def, hUdef, Finset.mem_filter, Finset.mem_filter]
    tauto
  have hchain := p1_chain E x hx S S2 U hS2S hUS hdisj (fun R hR => ih R hR)
  rw [hunion] at hchain
  have hcondS2 : ∀ j ∈ S2, j ≠ i ∧ j ∉ G i := by
    intro j hj
    rw [hS2def, Finset.mem_filter] at hj
    refine ⟨?_, hj.2⟩
    rintro rfl
    exact hiS hj.1
  have heq := hind i S2 hcondS2
  have hmono := p1_mono E i hS2S
  have hprod : (∏ j ∈ G i, (1 - x j)) ≤ ∏ j ∈ U, (1 - x j) :=
    p1_prod_anti hUG (fun j _ => by linarith [(hx j).2]) (fun j _ => by linarith [(hx j).1])
  have hxi := hx i
  have hN2 : (0 : ℝ) ≤ ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S2, ω ∉ E l)).card : ℝ) :=
    Nat.cast_nonneg _
  have hEi := hcrit i
  have key : ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ l ∈ S, ω ∉ E l)).card : ℝ) *
      (Fintype.card Ω : ℝ) ≤
      (x i * ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S, ω ∉ E l)).card : ℝ)) *
        (Fintype.card Ω : ℝ) := by
    calc ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ l ∈ S, ω ∉ E l)).card : ℝ) *
          (Fintype.card Ω : ℝ)
        ≤ ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ l ∈ S2, ω ∉ E l)).card : ℝ) *
          (Fintype.card Ω : ℝ) := mul_le_mul_of_nonneg_right hmono hc.le
      _ = ((E i).card : ℝ) * ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S2, ω ∉ E l)).card : ℝ) :=
          heq
      _ ≤ ((x i * ∏ j ∈ G i, (1 - x j)) * (Fintype.card Ω : ℝ)) *
          ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S2, ω ∉ E l)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hEi hN2
      _ ≤ ((x i * ∏ j ∈ U, (1 - x j)) * (Fintype.card Ω : ℝ)) *
          ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S2, ω ∉ E l)).card : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hN2
          apply mul_le_mul_of_nonneg_right _ hc.le
          exact mul_le_mul_of_nonneg_left hprod hxi.1
      _ = (x i * (((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S2, ω ∉ E l)).card : ℝ) *
          ∏ j ∈ U, (1 - x j))) * (Fintype.card Ω : ℝ) := by ring
      _ ≤ (x i * ((Finset.univ.filter (fun ω : Ω => ∀ l ∈ S, ω ∉ E l)).card : ℝ)) *
          (Fintype.card Ω : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hc.le
          exact mul_le_mul_of_nonneg_left hchain hxi.1
  exact le_of_mul_le_mul_right key hc

theorem part1 : (by
  classical
  exact (∀ (ι Ω : Type) [Fintype ι] [Fintype Ω] [Nonempty Ω] (E : ι → Finset Ω) (G : ι → Finset ι) (x : ι → ℝ), (∀ i, 0 ≤ x i ∧ x i < 1) → (∀ i : ι, ∀ S : Finset ι, (∀ j ∈ S, j ≠ i ∧ j ∉ G i) → (((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℝ) / (Fintype.card Ω : ℝ)) = (((E i).card : ℝ) / (Fintype.card Ω : ℝ)) * (((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℝ) / (Fintype.card Ω : ℝ))) → (∀ i : ι, ((E i).card : ℝ) / (Fintype.card Ω : ℝ) ≤ x i * ∏ j ∈ G i, (1 - x j)) → ∏ i : ι, (1 - x i) ≤ (((Finset.univ.filter (fun ω : Ω => ∀ i : ι, ω ∉ E i)).card : ℝ) / (Fintype.card Ω : ℝ)) ∧ 0 < (Finset.univ.filter (fun ω : Ω => ∀ i : ι, ω ∉ E i)).card)) := by
  intro ι Ω _ _ _ E G x hx hind hcrit
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc0 : (Fintype.card Ω : ℝ) ≠ 0 := hc.ne'
  have hind' : ∀ i : ι, ∀ S : Finset ι, (∀ j ∈ S, j ≠ i ∧ j ∉ G i) →
      ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℝ) *
          (Fintype.card Ω : ℝ) =
        ((E i).card : ℝ) * ((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℝ) := by
    intro i S hS
    have h := hind i S hS
    calc ((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℝ) *
          (Fintype.card Ω : ℝ)
        = (((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℝ) /
          (Fintype.card Ω : ℝ)) * ((Fintype.card Ω : ℝ) * (Fintype.card Ω : ℝ)) := by
          field_simp
      _ = ((((E i).card : ℝ) / (Fintype.card Ω : ℝ)) *
          (((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℝ) /
            (Fintype.card Ω : ℝ))) * ((Fintype.card Ω : ℝ) * (Fintype.card Ω : ℝ)) := by
          rw [h]
      _ = ((E i).card : ℝ) * ((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℝ) := by
          field_simp
  have hcrit' : ∀ i : ι,
      ((E i).card : ℝ) ≤ (x i * ∏ j ∈ G i, (1 - x j)) * (Fintype.card Ω : ℝ) :=
    fun i => (div_le_iff₀ hc).mp (hcrit i)
  have hchain := p1_chain E x hx Finset.univ ∅ Finset.univ (Finset.empty_subset _)
    (Finset.Subset.refl _) (Finset.disjoint_empty_left _)
    (fun R _ i hi => p1_claim E G x hx hind' hcrit' hc R i hi)
  have h0 : Finset.univ.filter (fun ω : Ω => ∀ l ∈ (∅ : Finset ι), ω ∉ E l) = Finset.univ := by
    ext ω
    simp
  have h1 : Finset.univ.filter (fun ω : Ω => ∀ l ∈ (∅ : Finset ι) ∪ Finset.univ, ω ∉ E l) =
      Finset.univ.filter (fun ω : Ω => ∀ i : ι, ω ∉ E i) := by
    ext ω
    simp
  rw [h0, h1, Finset.card_univ] at hchain
  have hpos : 0 < ∏ i : ι, (1 - x i) :=
    Finset.prod_pos (fun i _ => by linarith [(hx i).2])
  constructor
  · rw [le_div_iff₀ hc]
    linarith
  · have h2 : (0 : ℝ) < ((Finset.univ.filter (fun ω : Ω => ∀ i : ι, ω ∉ E i)).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hc hpos) hchain
    exact_mod_cast h2

-- @@ P2
theorem part2 : (by
  classical
  exact (∀ (Ω : Type) [Fintype Ω] (μ f : Ω → ℝ) (B : Finset Ω), (∀ ω, 0 ≤ μ ω) → (∑ ω : Ω, μ ω = 1) → (∀ ω, 0 ≤ f ω) → (∑ ω : Ω, μ ω * f ω = 1) → let μB : ℝ := ∑ ω ∈ B, μ ω; μB < 1 → (∑ ω ∈ Finset.univ \ B, (μ ω / (1 - μB)) * (f ω) ^ 2 ≤ (1 / (1 - μB)) * ∑ ω : Ω, μ ω * (f ω) ^ 2) ∧ (∑ ω ∈ B, μ ω * f ω ≤ Real.sqrt (μB * ∑ ω : Ω, μ ω * (f ω) ^ 2)))) := by
  intro Ω _ μ f B hμ hμ1 hf hf1 μB hB
  have hpos : 0 < 1 - μB := by linarith
  have hμB : 0 ≤ μB := Finset.sum_nonneg (fun ω _ => hμ ω)
  have hsq : ∀ ω, 0 ≤ μ ω * (f ω) ^ 2 := fun ω => mul_nonneg (hμ ω) (sq_nonneg _)
  constructor
  · have h1 : ∀ ω ∈ Finset.univ \ B,
        (μ ω / (1 - μB)) * (f ω) ^ 2 = (1 / (1 - μB)) * (μ ω * (f ω) ^ 2) := by
      intro ω _
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (one_div_pos.mpr hpos))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => hsq ω)
  · have hCS : (∑ ω ∈ B, μ ω * f ω) ^ 2 ≤ (∑ ω ∈ B, μ ω) * (∑ ω ∈ B, μ ω * (f ω) ^ 2) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun ω _ => hμ ω
      · exact fun ω _ => hsq ω
      · intro ω _
        exact le_of_eq (by ring)
    have hsub : ∑ ω ∈ B, μ ω * (f ω) ^ 2 ≤ ∑ ω : Ω, μ ω * (f ω) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => hsq ω)
    have h2 : (∑ ω ∈ B, μ ω * f ω) ^ 2 ≤ μB * ∑ ω : Ω, μ ω * (f ω) ^ 2 :=
      le_trans hCS (mul_le_mul_of_nonneg_left hsub hμB)
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)

-- @@ defs
/-- the lcm of the moduli -/
def Qm {k : ℕ} (m : Fin k → ℕ) : ℕ := Finset.univ.lcm m

/-- radix of stage n: n ^ v_n(Q) for prime n, else 1 -/
def rad {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : ℕ :=
  if n.Prime then n ^ (Qm m).factorization n else 1

/-- running modulus Qs n = prod over j ≤ n of rad j -/
def Qs {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : ℕ := ∏ j ∈ Finset.range (n + 1), rad m j

/-- stage of a modulus: its largest prime factor -/
def stage {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : ℕ := (m i).primeFactors.sup id

/-- exponent of the stage prime in m i -/
def ee {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : ℕ := (m i).factorization (stage m i)

/-- the part of m i below its stage -/
def dt {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : ℕ := m i / stage m i ^ ee m i

/-- bad set of stage n -/
def Bad {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n y : ℕ) : Prop :=
  ∃ i : Fin k, stage m i = n ∧ (m i : ℤ) ∣ ((y : ℤ) - a i)

/-- fraction of bad points in the fiber above x -/
def alpha (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) : ℝ :=
  (((Finset.range r).filter (fun t => B (x + Q' * t))).card : ℝ) / (r : ℝ)

/-- the stage kernel (threshold 1/2) -/
def kern (Q' r : ℕ) (B : ℕ → Prop) (x t : ℕ) : ℝ :=
  if alpha Q' r B x ≤ 1 / 2 then
    (if B (x + Q' * t) then 0 else 1 / ((1 - alpha Q' r B x) * (r : ℝ)))
  else 1 / (r : ℝ)

/-- one stage: y = x + Q' t with x < Q', t < r -/
def step (Q' r : ℕ) (B : ℕ → Prop) (P' : ℕ → ℝ) (y : ℕ) : ℝ :=
  if y < Q' * r then P' (y % Q') * kern Q' r B (y % Q') (y / Q') else 0

/-- the stage measures -/
def Pm {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) : ℕ → ℕ → ℝ
  | 0 => fun y => if y = 0 then 1 else 0
  | n + 1 => step (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n)

/-- bad mass of stage n -/
def badMass {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n : ℕ) : ℝ :=
  ∑ y ∈ Finset.range (Qs m n), Pm a m n y * (if Bad a m n y then 1 else 0)

/-- the pair-divisor sum -/
def Phi (N : ℕ) : ℝ :=
  ∑ d ∈ N.divisors, ∑ d' ∈ N.divisors,
    (2 : ℝ) ^ (Nat.lcm d d').primeFactors.card / (Nat.lcm d d' : ℝ)

/-- the Euler product bound G n = prod over primes q ≤ n of (1 + 20/q) -/
def Gp (n : ℕ) : ℝ := ∏ q ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 + 20 / (q : ℝ))

-- @@ step
theorem step_alpha_nonneg (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) : 0 ≤ alpha Q' r B x := by
  unfold alpha
  positivity

theorem step_alpha_eq (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) :
    alpha Q' r B x * (r : ℝ) = (((Finset.range r).filter (fun t => B (x + Q' * t))).card : ℝ) ∨
      r = 0 := by
  rcases Nat.eq_zero_or_pos r with h | h
  · exact Or.inr h
  · left
    unfold alpha
    have hr : (r : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp

theorem step_card_good (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) :
    ((((Finset.range r).filter (fun t => ¬ B (x + Q' * t))).card : ℕ) : ℝ) =
      (r : ℝ) - (((Finset.range r).filter (fun t => B (x + Q' * t))).card : ℝ) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range r)
    (fun t => B (x + Q' * t))
  rw [Finset.card_range] at h
  have h' := congrArg (fun n : ℕ => (n : ℝ)) h
  simp only [Nat.cast_add] at h'
  linarith

theorem step_sum_good (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) (K : ℝ) :
    ∑ t ∈ Finset.range r, (if B (x + Q' * t) then (0 : ℝ) else K) =
      ((r : ℝ) - (((Finset.range r).filter (fun t => B (x + Q' * t))).card : ℝ)) * K := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    step_card_good]

theorem kern_nonneg (Q' r : ℕ) (B : ℕ → Prop) (x t : ℕ) : 0 ≤ kern Q' r B x t := by
  unfold kern
  split_ifs with h1 h2
  · exact le_refl 0
  · have : 0 ≤ 1 - alpha Q' r B x := by linarith
    positivity
  · positivity

theorem kern_le (Q' r : ℕ) (B : ℕ → Prop) (x t : ℕ) : kern Q' r B x t ≤ 2 / (r : ℝ) := by
  unfold kern
  split_ifs with h1 h2
  · positivity
  · rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · have hr : (0 : ℝ) < r := by exact_mod_cast h
      have h3 : (0 : ℝ) < (1 - alpha Q' r B x) * r := by
        apply mul_pos _ hr
        linarith
      rw [div_le_div_iff₀ h3 hr]
      nlinarith
  · gcongr
    norm_num

theorem kern_sum (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) (hr : 0 < r) :
    ∑ t ∈ Finset.range r, kern Q' r B x t = 1 := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have ha : alpha Q' r B x * (r : ℝ) =
      (((Finset.range r).filter (fun t => B (x + Q' * t))).card : ℝ) := by
    rcases step_alpha_eq Q' r B x with h | h
    · exact h
    · omega
  unfold kern
  split_ifs with h1
  · rw [step_sum_good, ← ha]
    have h3 : (1 - alpha Q' r B x) * r ≠ 0 := by
      apply mul_ne_zero _ hr'
      linarith
    rw [show (r : ℝ) - alpha Q' r B x * r = (1 - alpha Q' r B x) * r by ring]
    exact mul_one_div_cancel h3
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp

theorem kern_bad_le (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) (hr : 0 < r) :
    ∑ t ∈ Finset.range r, kern Q' r B x t * (if B (x + Q' * t) then 1 else 0) ≤
      alpha Q' r B x ∧
    ∑ t ∈ Finset.range r, kern Q' r B x t * (if B (x + Q' * t) then 1 else 0) ≤
      2 * alpha Q' r B x ^ 2 := by
  have _ := hr
  have h0 := step_alpha_nonneg Q' r B x
  by_cases h1 : alpha Q' r B x ≤ 1 / 2
  · have hz : ∑ t ∈ Finset.range r, kern Q' r B x t * (if B (x + Q' * t) then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      unfold kern
      rw [ite_eq_left h1]
      split_ifs <;> simp
    rw [hz]
    exact ⟨h0, by positivity⟩
  · have hk : ∀ t, kern Q' r B x t = 1 / (r : ℝ) := by
      intro t
      unfold kern
      rw [ite_eq_right h1]
    have hs : ∑ t ∈ Finset.range r, kern Q' r B x t * (if B (x + Q' * t) then 1 else 0) =
        alpha Q' r B x := by
      simp only [hk]
      rw [← Finset.mul_sum, Finset.sum_boole]
      unfold alpha
      ring
    rw [hs]
    have h2 : 1 / 2 < alpha Q' r B x := not_le.mp h1
    exact ⟨le_refl _, by nlinarith⟩

theorem step_decomp (Q' r : ℕ) (B : ℕ → Prop) (P' : ℕ → ℝ) (hQ : 0 < Q') (F : ℕ → ℝ) :
    ∑ y ∈ Finset.range (Q' * r), step Q' r B P' y * F y =
      ∑ x ∈ Finset.range Q', P' x * ∑ t ∈ Finset.range r, kern Q' r B x t * F (x + Q' * t) := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product (s := Finset.range Q') (t := Finset.range r)
    (f := fun p : ℕ × ℕ => P' p.1 * (kern Q' r B p.1 p.2 * F (p.1 + Q' * p.2)))]
  apply Finset.sum_nbij' (fun y => (y % Q', y / Q')) (fun p => p.1 + Q' * p.2)
  · intro y hy
    simp only [Finset.mem_range, Finset.mem_product] at hy ⊢
    refine ⟨Nat.mod_lt _ hQ, ?_⟩
    rw [Nat.div_lt_iff_lt_mul hQ]
    linarith
  · intro p hp
    simp only [Finset.mem_range, Finset.mem_product] at hp ⊢
    obtain ⟨h1, h2⟩ := hp
    have : Q' * p.2 + Q' ≤ Q' * r := by
      have := Nat.mul_le_mul_left Q' (Nat.succ_le_of_lt h2)
      rw [Nat.mul_succ] at this
      exact this
    omega
  · intro y _
    exact Nat.mod_add_div y Q'
  · intro p hp
    simp only [Finset.mem_range, Finset.mem_product] at hp
    obtain ⟨h1, h2⟩ := hp
    have e1 : (p.1 + Q' * p.2) % Q' = p.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have e2 : (p.1 + Q' * p.2) / Q' = p.2 := by
      rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt h1, zero_add]
    simp only [e1, e2]
  · intro y hy
    simp only [Finset.mem_range] at hy
    unfold step
    rw [ite_eq_left hy, Nat.mod_add_div y Q', mul_assoc]

-- @@ qs
theorem qs_dvd_Qs_of {k : ℕ} (m : Fin k → ℕ) (hQ : Qm m ≠ 0) (n d : ℕ) (hd : d ≠ 0)
    (hdQ : d ∣ Qm m) (hp : ∀ p ∈ d.primeFactors, p ≤ n) : d ∣ Qs m n := by
  have hle := (Nat.factorization_le_iff_dvd hd hQ).2 hdQ
  calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := Nat.prod_primeFactors_pow_factorization hd
    _ ∣ ∏ p ∈ d.primeFactors, rad m p := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hpd
        rw [rad, ite_eq_left (Nat.prime_of_mem_primeFactors hpd)]
        exact pow_dvd_pow p (hle p)
    _ ∣ ∏ p ∈ Finset.range (n + 1), rad m p := by
        apply Finset.prod_dvd_prod_of_subset
        intro p hpd
        rw [Finset.mem_range]
        have := hp p hpd
        omega
    _ = Qs m n := rfl

theorem Qm_pos {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) : 0 < Qm m := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  rw [Qm, Finset.lcm_eq_zero_iff] at h
  obtain ⟨x, -, hx⟩ := h
  exact (hm x).ne' hx

theorem rad_pos {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : 0 < rad m n := by
  unfold rad
  split_ifs with h
  · exact pow_pos h.pos _
  · exact Nat.one_pos

theorem Qs_zero {k : ℕ} (m : Fin k → ℕ) : Qs m 0 = 1 := by
  show ∏ j ∈ Finset.range 1, rad m j = 1
  rw [Finset.prod_range_one, rad, ite_eq_right Nat.not_prime_zero]

theorem Qs_succ {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : Qs m (n + 1) = Qs m n * rad m (n + 1) := by
  unfold Qs
  exact Finset.prod_range_succ _ _

theorem Qs_pos {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : 0 < Qs m n := by
  unfold Qs
  exact Finset.prod_pos fun j _ => rad_pos m j

theorem Qs_dvd {k : ℕ} (m : Fin k → ℕ) {j n : ℕ} (h : j ≤ n) : Qs m j ∣ Qs m n := by
  unfold Qs
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 (by omega))

theorem primeFactors_Qs {k : ℕ} (m : Fin k → ℕ) (n q : ℕ) (hq : q ∈ (Qs m n).primeFactors) :
    q ≤ n := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ ∏ j ∈ Finset.range (n + 1), rad m j := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨j, hj, hqj⟩ := (Nat.Prime.prime hqp).exists_mem_finset_dvd hqd
  rw [Finset.mem_range] at hj
  unfold rad at hqj
  split_ifs at hqj with hjp
  · have := (Nat.prime_dvd_prime_iff_eq hqp hjp).1 (hqp.dvd_of_dvd_pow hqj)
    omega
  · exact absurd (Nat.dvd_one.1 hqj) hqp.one_lt.ne'

theorem coprime_Qs_rad {k : ℕ} (m : Fin k → ℕ) (n : ℕ) :
    Nat.Coprime (Qs m n) (rad m (n + 1)) := by
  unfold rad
  split_ifs with hp
  · apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := primeFactors_Qs m n (n + 1) (Nat.mem_primeFactors.2 ⟨hp, hd, (Qs_pos m n).ne'⟩)
    omega
  · exact Nat.coprime_one_right _

theorem Qs_eq_Qm {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) {N : ℕ} (hN : Qm m ≤ N) :
    Qs m N = Qm m := by
  have hQ : Qm m ≠ 0 := (Qm_pos m hm).ne'
  calc Qs m N = ∏ p ∈ (Qm m).primeFactors, rad m p := by
        unfold Qs
        symm
        apply Finset.prod_subset
        · intro p hp
          rw [Finset.mem_range]
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) (Nat.dvd_of_mem_primeFactors hp)
          omega
        · intro p _ hp
          unfold rad
          split_ifs with hpp
          · have h0 : (Qm m).factorization p = 0 := by
              rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
              exact hp
            rw [h0, pow_zero]
          · rfl
    _ = ∏ p ∈ (Qm m).primeFactors, p ^ (Qm m).factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [rad, ite_eq_left (Nat.prime_of_mem_primeFactors hp)]
    _ = Qm m := (Nat.prod_primeFactors_pow_factorization hQ).symm

theorem stage_spec {k : ℕ} (m : Fin k → ℕ) (i : Fin k) (hm : 1 < m i) :
    (stage m i).Prime ∧ stage m i ∣ m i ∧ 1 ≤ ee m i ∧ (∀ q ∈ (m i).primeFactors, q ≤ stage m i) ∧
      stage m i ≤ m i := by
  have hne : (m i).primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hm
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup _ hne id
  have hs : stage m i = p := hpeq
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hm0 : m i ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact hpp
  · rw [hs]; exact hpd
  · show 1 ≤ (m i).factorization (stage m i)
    rw [hs]; exact hpp.factorization_pos_of_dvd hm0 hpd
  · intro q hq
    exact Finset.le_sup (f := id) hq
  · rw [hs]; exact Nat.le_of_dvd (by omega) hpd

theorem m_eq_dt_mul {k : ℕ} (m : Fin k → ℕ) (i : Fin k) (hm : 1 < m i) :
    m i = dt m i * stage m i ^ ee m i ∧ Nat.Coprime (dt m i) (stage m i) := by
  have hsp := (stage_spec m i hm).1
  have hm0 : m i ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · show m i = m i / stage m i ^ (m i).factorization (stage m i) *
      stage m i ^ (m i).factorization (stage m i)
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self (m i) (stage m i)).symm
  · exact (Nat.coprime_ordCompl hsp hm0).symm

theorem dvd_Qs_stage {k : ℕ} (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (i : Fin k) (hmi : 1 < m i) :
    m i ∣ Qs m (stage m i) := by
  have hQ : Qm m ≠ 0 := (Qm_pos m hm).ne'
  exact qs_dvd_Qs_of m hQ _ _ (hm i).ne' (Finset.dvd_lcm (Finset.mem_univ i))
    (stage_spec m i hmi).2.2.2.1

theorem dt_dvd_Qs {k : ℕ} (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (i : Fin k) (hmi : 1 < m i) :
    dt m i ∣ Qs m (stage m i - 1) := by
  have hQ : Qm m ≠ 0 := (Qm_pos m hm).ne'
  obtain ⟨hsp, -, -, hle, -⟩ := stage_spec m i hmi
  obtain ⟨heq, hcop⟩ := m_eq_dt_mul m i hmi
  have hdt0 : dt m i ≠ 0 := by
    intro h
    rw [h, zero_mul] at heq
    exact (hm i).ne' heq
  have hdtm : dt m i ∣ m i := ⟨_, heq⟩
  apply qs_dvd_Qs_of m hQ _ _ hdt0 (hdtm.trans (Finset.dvd_lcm (Finset.mem_univ i)))
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have h1 : p ≤ stage m i := hle p (Nat.mem_primeFactors.2 ⟨hpp, hpd.trans hdtm, (hm i).ne'⟩)
  have h2 : p ≠ stage m i := by
    intro hps
    rw [hps] at hpd
    have h3 := Nat.Coprime.eq_one_of_dvd hcop.symm hpd
    exact hsp.one_lt.ne' h3
  omega

theorem rad_stage {k : ℕ} (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (n : ℕ) (hp : (n + 1).Prime) :
    ∃ γ, rad m (n + 1) = (n + 1) ^ γ ∧ ∀ i, stage m i = n + 1 → 1 < m i → ee m i ≤ γ := by
  refine ⟨(Qm m).factorization (n + 1), by rw [rad, ite_eq_left hp], ?_⟩
  intro i hs _
  have hQ : Qm m ≠ 0 := (Qm_pos m hm).ne'
  have hle := (Nat.factorization_le_iff_dvd (hm i).ne' hQ).2 (Finset.dvd_lcm (Finset.mem_univ i))
  show (m i).factorization (stage m i) ≤ _
  rw [hs]
  exact hle (n + 1)

-- @@ prob
theorem prob_Qs_zero {k : ℕ} (m : Fin k → ℕ) : Qs m 0 = 1 := by
  simp only [Qs, rad, zero_add, Finset.prod_range_one, Nat.not_prime_zero, ite_false]

theorem Pm_nonneg {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n y : ℕ) : 0 ≤ Pm a m n y := by
  induction n generalizing y with
  | zero =>
    simp only [Pm]
    split_ifs
    · exact zero_le_one
    · exact le_refl 0
  | succ n ih =>
    simp only [Pm, step]
    split_ifs
    · exact mul_nonneg (ih _) (kern_nonneg _ _ _ _ _)
    · exact le_refl 0

theorem Pm_push {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) {j n : ℕ} (h : j ≤ n) (F : ℕ → ℝ) :
    ∑ y ∈ Finset.range (Qs m n), Pm a m n y * F (y % Qs m j) =
      ∑ x ∈ Finset.range (Qs m j), Pm a m j x * F x := by
  induction n with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp h
    subst hj
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hy)]
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · have hjn : j ≤ n := Nat.lt_succ_iff.mp hlt
      have hd : Qs m j ∣ Qs m n := Qs_dvd m hjn
      rw [Qs_succ m n]
      show ∑ y ∈ Finset.range (Qs m n * rad m (n + 1)),
          step (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n) y * F (y % Qs m j) = _
      rw [step_decomp (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n) (Qs_pos m n)
        (fun y => F (y % Qs m j))]
      rw [← ih hjn]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have h1 : ∀ t, (x + Qs m n * t) % Qs m j = x % Qs m j := by
        intro t
        obtain ⟨c, hc⟩ := hd
        rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
      simp only [h1]
      rw [← Finset.sum_mul, kern_sum _ _ _ _ (rad_pos m (n + 1)), one_mul]
    · have hj : j = n + 1 := le_antisymm h hge
      subst hj
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hy)]

theorem Pm_total {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n : ℕ) :
    ∑ y ∈ Finset.range (Qs m n), Pm a m n y = 1 := by
  have h := Pm_push a m (Nat.zero_le n) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, prob_Qs_zero, Finset.sum_range_one]
  simp only [Pm, ite_true]

-- @@ fiber
theorem fiber_iff (Q' M x t0 : ℕ) (c : ℤ) (hcopM : Nat.Coprime Q' M) [NeZero M]
    (ht0 : (t0 : ZMod M) =
      ((ZMod.unitOfCoprime Q' hcopM)⁻¹ : (ZMod M)ˣ) * ((c : ZMod M) - (x : ZMod M)))
    (t : ℕ) :
    ((M : ℕ) : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c) ↔ t ≡ t0 [MOD M] := by
  rw [← ZMod.natCast_eq_natCast_iff, ht0, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hvQ : ((ZMod.unitOfCoprime Q' hcopM : (ZMod M)ˣ) : ZMod M) = (Q' : ZMod M) := rfl
  push_cast
  constructor
  · intro h
    rw [Units.eq_inv_mul_iff_mul_eq, hvQ]
    linear_combination h
  · intro h
    rw [Units.eq_inv_mul_iff_mul_eq, hvQ] at h
    linear_combination h

/-- for p ∤ Q', the t in [0, p^γ) with p^e ∣ x + Q' t - c number exactly p^(γ-e) -/
theorem fiber_count (Q' p γ e x : ℕ) (c : ℤ) (hp : p.Prime) (hcop : Nat.Coprime Q' p)
    (he : e ≤ γ) :
    ((Finset.range (p ^ γ)).filter
      (fun t => ((p ^ e : ℕ) : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c))).card = p ^ (γ - e) := by
  have hM : 0 < p ^ e := pow_pos hp.pos e
  have hcopM : Nat.Coprime Q' (p ^ e) := Nat.Coprime.pow_right e hcop
  have : NeZero (p ^ e) := ⟨hM.ne'⟩
  set t0 : ℕ := ((((ZMod.unitOfCoprime Q' hcopM)⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
    ((c : ZMod (p ^ e)) - (x : ZMod (p ^ e)))).val with ht0def
  have ht0 : (t0 : ZMod (p ^ e)) = ((ZMod.unitOfCoprime Q' hcopM)⁻¹ : (ZMod (p ^ e))ˣ) *
      ((c : ZMod (p ^ e)) - (x : ZMod (p ^ e))) := by
    rw [ht0def, ZMod.natCast_zmod_val]
  rw [Finset.filter_congr (fun t _ => fiber_iff Q' (p ^ e) x t0 c hcopM ht0 t),
    ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hM]
  have hpow : p ^ γ = p ^ e * p ^ (γ - e) := (pow_mul_pow_sub p he).symm
  rw [hpow, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hM]
  simp only [Nat.not_lt_zero, ite_false, add_zero]

-- @@ dist
theorem dist_dvd_split (d1 f : ℕ) (hcop : Nat.Coprime d1 f) (z : ℤ) :
    ((d1 * f : ℕ) : ℤ) ∣ z ↔ (d1 : ℤ) ∣ z ∧ (f : ℤ) ∣ z := by
  simp only [Int.natCast_dvd]
  constructor
  · intro h
    exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
  · rintro ⟨h1, h2⟩
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

theorem dist_dvd_shift (d Q : ℕ) (hd : d ∣ Q) (c : ℤ) (x t : ℕ) :
    (d : ℤ) ∣ (((x + Q * t : ℕ) : ℤ) - c) ↔ (d : ℤ) ∣ ((x : ℤ) - c) := by
  have e : (((x + Q * t : ℕ) : ℤ) - c) = ((x : ℤ) - c) + (Q : ℤ) * (t : ℤ) := by
    push_cast
    ring
  rw [e]
  exact dvd_add_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hd) _)

theorem dist_inner_one (Q' r : ℕ) (B : ℕ → Prop) (d : ℕ) (hd : d ∣ Q') (hr : 0 < r) (c : ℤ)
    (x : ℕ) :
    ∑ t ∈ Finset.range r, kern Q' r B x t *
        (if (d : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c) then (1 : ℝ) else 0) =
      if (d : ℤ) ∣ ((x : ℤ) - c) then 1 else 0 := by
  simp only [dist_dvd_shift d Q' hd c x]
  rw [← Finset.sum_mul, kern_sum Q' r B x hr, one_mul]

theorem dist_inner_pow (Q' p γ e d1 : ℕ) (B : ℕ → Prop) (c : ℤ) (hp : p.Prime)
    (hcop : Nat.Coprime Q' p) (he : e ≤ γ) (hd1 : d1 ∣ Q') (hdc : Nat.Coprime d1 (p ^ e))
    (x : ℕ) :
    ∑ t ∈ Finset.range (p ^ γ), kern Q' (p ^ γ) B x t *
        (if ((d1 * p ^ e : ℕ) : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c) then (1 : ℝ) else 0) ≤
      (if (d1 : ℤ) ∣ ((x : ℤ) - c) then (1 : ℝ) else 0) * (2 / (p : ℝ) ^ e) := by
  simp only [dist_dvd_split d1 (p ^ e) hdc, dist_dvd_shift d1 Q' hd1 c x]
  by_cases h : (d1 : ℤ) ∣ ((x : ℤ) - c)
  · simp only [h, true_and, ite_true, one_mul]
    calc _ ≤ ∑ t ∈ Finset.range (p ^ γ), (2 / ((p ^ γ : ℕ) : ℝ)) *
            (if ((p ^ e : ℕ) : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c) then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro t _
          apply mul_le_mul_of_nonneg_right (kern_le Q' (p ^ γ) B x t)
          split_ifs <;> norm_num
      _ = (2 / ((p ^ γ : ℕ) : ℝ)) * (((Finset.range (p ^ γ)).filter
            (fun t => ((p ^ e : ℕ) : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c))).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ = 2 / (p : ℝ) ^ e := by
          rw [fiber_count Q' p γ e x c hp hcop he]
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have hsplit : (p : ℝ) ^ γ = (p : ℝ) ^ (γ - e) * (p : ℝ) ^ e := by
            rw [← pow_add, Nat.sub_add_cancel he]
          push_cast
          rw [hsplit]
          field_simp
  · simp only [h, false_and, ite_false, mul_zero, Finset.sum_const_zero, zero_mul, le_refl]

theorem dist_omega (d1 p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hdc : Nat.Coprime d1 (p ^ e)) :
    (d1 * p ^ e).primeFactors.card = d1.primeFactors.card + 1 := by
  rw [Nat.Coprime.primeFactors_mul hdc,
    Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hdc),
    Nat.primeFactors_prime_pow he hp, Finset.card_singleton]
/-- distortion: P_n(y ≡ c mod d) ≤ 2^ω(d)/d for d ∣ Qs n -/
theorem distortion {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n d : ℕ) (hd : d ∣ Qs m n) (c : ℤ) :
    ∑ y ∈ Finset.range (Qs m n), Pm a m n y * (if (d : ℤ) ∣ ((y : ℤ) - c) then 1 else 0) ≤
      (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  induction n generalizing d c with
  | zero =>
    rw [Qs_zero, Nat.dvd_one] at hd
    subst hd
    rw [Qs_zero, Finset.sum_range_one]
    simp [Pm]
  | succ n ih =>
    have hQ : 0 < Qs m n := Qs_pos m n
    have hr : 0 < rad m (n + 1) := rad_pos m (n + 1)
    have hcop : Nat.Coprime (Qs m n) (rad m (n + 1)) := coprime_Qs_rad m n
    rw [Qs_succ] at hd ⊢
    have hstep := step_decomp (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n) hQ
      (fun y => if (d : ℤ) ∣ ((y : ℤ) - c) then (1 : ℝ) else 0)
    have hPm : Pm a m (n + 1) = step (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n) :=
      rfl
    rw [hPm, hstep]
    obtain ⟨d1, hd1⟩ : ∃ d1, d1 = Nat.gcd d (Qs m n) := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f, f = Nat.gcd d (rad m (n + 1)) := ⟨_, rfl⟩
    have hdf : d = d1 * f := by
      rw [hd1, hf, ← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hd]
    have hd1Q : d1 ∣ Qs m n := hd1 ▸ Nat.gcd_dvd_right _ _
    have hfr : f ∣ rad m (n + 1) := hf ▸ Nat.gcd_dvd_right _ _
    by_cases hf1 : f = 1
    · rw [hf1, mul_one] at hdf
      rw [hdf]
      simp only [dist_inner_one (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) d1 hd1Q hr c]
      exact ih d1 hd1Q c
    · have hp : (n + 1).Prime := by
        by_contra hnp
        apply hf1
        have h1 : rad m (n + 1) = 1 := by
          rw [rad, ite_eq_right hnp]
        rw [h1] at hfr
        exact Nat.dvd_one.1 hfr
      obtain ⟨γ, hγ⟩ : ∃ γ, rad m (n + 1) = (n + 1) ^ γ := ⟨_, by rw [rad, ite_eq_left hp]⟩
      rw [hγ] at hfr hcop
      obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow hp).1 hfr
      have he0 : e ≠ 0 := by
        rintro rfl
        exact hf1 (pow_zero _)
      have hγ0 : γ ≠ 0 := by omega
      have hcopp : Nat.Coprime (Qs m n) (n + 1) :=
        Nat.Coprime.coprime_dvd_right (dvd_pow_self _ hγ0) hcop
      have hdc : Nat.Coprime d1 ((n + 1) ^ e) :=
        Nat.Coprime.coprime_dvd_left hd1Q (Nat.Coprime.coprime_dvd_right (pow_dvd_pow _ he) hcop)
      rw [hdf, hγ]
      calc _ ≤ ∑ x ∈ Finset.range (Qs m n), Pm a m n x *
            ((if (d1 : ℤ) ∣ ((x : ℤ) - c) then (1 : ℝ) else 0) * (2 / ((n + 1 : ℕ) : ℝ) ^ e)) := by
            apply Finset.sum_le_sum
            intro x _
            exact mul_le_mul_of_nonneg_left
              (dist_inner_pow (Qs m n) (n + 1) γ e d1 (Bad a m (n + 1)) c hp hcopp he hd1Q hdc x)
              (Pm_nonneg a m n x)
        _ = (∑ x ∈ Finset.range (Qs m n), Pm a m n x *
              (if (d1 : ℤ) ∣ ((x : ℤ) - c) then (1 : ℝ) else 0)) *
              (2 / ((n + 1 : ℕ) : ℝ) ^ e) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x _
            ring
        _ ≤ (2 : ℝ) ^ d1.primeFactors.card / (d1 : ℝ) * (2 / ((n + 1 : ℕ) : ℝ) ^ e) :=
            mul_le_mul_of_nonneg_right (ih d1 hd1Q c) (by positivity)
        _ = _ := by
            rw [dist_omega d1 (n + 1) e hp he0 hdc]
            push_cast
            ring

theorem distortion2 {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n d₁ d₂ : ℕ) (h₁ : d₁ ∣ Qs m n)
    (h₂ : d₂ ∣ Qs m n) (c₁ c₂ : ℤ) :
    ∑ y ∈ Finset.range (Qs m n), Pm a m n y *
      (if (d₁ : ℤ) ∣ ((y : ℤ) - c₁) ∧ (d₂ : ℤ) ∣ ((y : ℤ) - c₂) then 1 else 0) ≤
      (2 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / (Nat.lcm d₁ d₂ : ℝ) := by
  by_cases hex : ∃ y0 : ℤ, (d₁ : ℤ) ∣ (y0 - c₁) ∧ (d₂ : ℤ) ∣ (y0 - c₂)
  · obtain ⟨y0, hy1, hy2⟩ := hex
    have hL : Nat.lcm d₁ d₂ ∣ Qs m n := Nat.lcm_dvd h₁ h₂
    have key : ∀ y : ℕ, ((d₁ : ℤ) ∣ ((y : ℤ) - c₁) ∧ (d₂ : ℤ) ∣ ((y : ℤ) - c₂)) ↔
        ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((y : ℤ) - y0) := by
      intro y
      have e1 : (y : ℤ) - c₁ = ((y : ℤ) - y0) + (y0 - c₁) := by ring
      have e2 : (y : ℤ) - c₂ = ((y : ℤ) - y0) + (y0 - c₂) := by ring
      rw [e1, e2, dvd_add_left hy1, dvd_add_left hy2]
      simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]
    calc _ = ∑ y ∈ Finset.range (Qs m n), Pm a m n y *
          (if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((y : ℤ) - y0) then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro y _
          simp only [key y]
      _ ≤ _ := distortion a m n (Nat.lcm d₁ d₂) hL y0
  · have hz : ∀ y ∈ Finset.range (Qs m n), Pm a m n y *
        (if (d₁ : ℤ) ∣ ((y : ℤ) - c₁) ∧ (d₂ : ℤ) ∣ ((y : ℤ) - c₂) then (1 : ℝ) else 0) = 0 := by
      intro y _
      rw [ite_eq_right (fun h => hex ⟨(y : ℤ), h⟩), mul_zero]
    rw [Finset.sum_eq_zero hz]
    positivity

-- @@ alpha
/-- the bad fraction above x is at most the sum of the single-modulus fractions -/
theorem alpha_le {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) (n x : ℕ)
    (hp : (n + 1).Prime) :
    alpha (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) x ≤
      ∑ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
        (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then 1 else 0) / ((n + 1 : ℕ) : ℝ) ^ ee m i := by
  have hm0 : ∀ j, 0 < m j := fun j => by have := hm j; omega
  obtain ⟨γ, hrad, hγ⟩ := rad_stage m hm0 n hp
  have hcop : Nat.Coprime (Qs m n) (n + 1) := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have hmem : n + 1 ∈ (Qs m n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdvd, (Qs_pos m n).ne'⟩
    have := primeFactors_Qs m n (n + 1) hmem
    omega
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
      ((Finset.range (rad m (n + 1))).filter
        (fun t => (m i : ℤ) ∣ (((x + Qs m n * t : ℕ) : ℤ) - a i))).card ≤
      (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then (n + 1) ^ (γ - ee m i) else 0) := by
    intro i hi
    have hst : stage m i = n + 1 := (Finset.mem_filter.mp hi).2
    obtain ⟨hmeq, _⟩ := m_eq_dt_mul m i (hm i)
    have hdtQ : dt m i ∣ Qs m n := by
      have := dt_dvd_Qs m hm0 i (hm i)
      rw [hst] at this
      simpa using this
    have hdtQ' : (dt m i : ℤ) ∣ (Qs m n : ℤ) := Int.natCast_dvd_natCast.mpr hdtQ
    have hdtm : (dt m i : ℤ) ∣ (m i : ℤ) :=
      Int.natCast_dvd_natCast.mpr ⟨stage m i ^ ee m i, hmeq⟩
    have hpm : (((n + 1) ^ ee m i : ℕ) : ℤ) ∣ (m i : ℤ) := by
      apply Int.natCast_dvd_natCast.mpr
      rw [← hst]
      exact ⟨dt m i, by rw [mul_comm]; exact hmeq⟩
    split_ifs with h
    · rw [hrad]
      calc _ ≤ ((Finset.range ((n + 1) ^ γ)).filter
            (fun t => (((n + 1) ^ ee m i : ℕ) : ℤ) ∣ (((x + Qs m n * t : ℕ) : ℤ) - a i))).card := by
            apply Finset.card_le_card
            intro t ht
            rw [Finset.mem_filter] at ht ⊢
            exact ⟨ht.1, dvd_trans hpm ht.2⟩
        _ = _ := fiber_count (Qs m n) (n + 1) γ (ee m i) x (a i) hp hcop (hγ i hst (hm i))
    · apply le_of_eq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ hdvd
      apply h
      have h1 : (dt m i : ℤ) ∣ (((x + Qs m n * t : ℕ) : ℤ) - a i) := dvd_trans hdtm hdvd
      have h2 : (dt m i : ℤ) ∣ (Qs m n : ℤ) * (t : ℤ) := dvd_mul_of_dvd_left hdtQ' _
      have h3 : ((x : ℤ) - a i) = (((x + Qs m n * t : ℕ) : ℤ) - a i) - (Qs m n : ℤ) * (t : ℤ) := by
        push_cast; ring
      rw [h3]
      exact dvd_sub h1 h2
  have hcard : ((Finset.range (rad m (n + 1))).filter
      (fun t => Bad a m (n + 1) (x + Qs m n * t))).card ≤
      ∑ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
        (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then (n + 1) ^ (γ - ee m i) else 0) := by
    calc _ ≤ ((Finset.univ.filter (fun i => stage m i = n + 1)).biUnion
          (fun i => (Finset.range (rad m (n + 1))).filter
            (fun t => (m i : ℤ) ∣ (((x + Qs m n * t : ℕ) : ℤ) - a i)))).card := by
          apply Finset.card_le_card
          intro t ht
          rw [Finset.mem_filter] at ht
          obtain ⟨htr, i, hi, hdvd⟩ := ht
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, Finset.mem_filter.mpr ⟨htr, hdvd⟩⟩
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum hterm
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold alpha
  rw [hrad, div_le_iff₀ (by positivity), Finset.sum_mul]
  rw [hrad] at hcard
  calc (((Finset.range ((n + 1) ^ γ)).filter
        (fun t => Bad a m (n + 1) (x + Qs m n * t))).card : ℝ)
      ≤ ((∑ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
        (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then (n + 1) ^ (γ - ee m i) else 0 : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = _ := by
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        have hst : stage m i = n + 1 := (Finset.mem_filter.mp hi).2
        have hle : ee m i ≤ γ := hγ i hst (hm i)
        split_ifs with h
        · have hne : ((n : ℝ) + 1) ^ ee m i ≠ 0 := by positivity
          rw [← pow_sub_mul_pow ((n : ℝ) + 1) hle]
          field_simp
        · simp

-- @@ bad
theorem bad1_bad_false {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) (n y : ℕ)
    (hn : ¬ n.Prime) : ¬ Bad a m n y := by
  rintro ⟨i, hi, -⟩
  exact hn (hi ▸ (stage_spec m i (hm i)).1)

theorem bad1_badMass_eq_zero {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) (n : ℕ)
    (hn : ¬ n.Prime) : badMass a m n = 0 := by
  unfold badMass
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with h
  · exact absurd h (bad1_bad_false a m hm n y hn)
  · rw [mul_zero]

theorem bad1_term_le {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) (n : ℕ)
    (i : Fin k) (hsi : stage m i = n + 1) :
    ∑ x ∈ Finset.range (Qs m n), Pm a m n x *
        ((if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then 1 else 0) / ((n + 1 : ℕ) : ℝ) ^ ee m i) ≤
      (2 : ℝ) ^ (m i).primeFactors.card / (m i : ℝ) := by
  have hm0 : ∀ j, 0 < m j := fun j => lt_trans Nat.zero_lt_one (hm j)
  have hd : dt m i ∣ Qs m n := by
    have h := dt_dvd_Qs m hm0 i (hm i)
    rwa [hsi, Nat.add_sub_cancel] at h
  have hdist := distortion a m n (dt m i) hd (a i)
  have e1 : ∑ x ∈ Finset.range (Qs m n), Pm a m n x *
        ((if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then 1 else 0) / ((n + 1 : ℕ) : ℝ) ^ ee m i) =
      (∑ x ∈ Finset.range (Qs m n), Pm a m n x *
        (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then 1 else 0)) / ((n + 1 : ℕ) : ℝ) ^ ee m i := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_div_assoc]
  rw [e1]
  obtain ⟨hmeq, -⟩ := m_eq_dt_mul m i (hm i)
  have hmR : (m i : ℝ) = (dt m i : ℝ) * ((n + 1 : ℕ) : ℝ) ^ ee m i := by
    have h := congrArg (fun z : ℕ => (z : ℝ)) hmeq
    simp only [Nat.cast_mul, Nat.cast_pow] at h
    rw [h, hsi]
  have hmpos : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast hm0 i
  have hpow : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ ee m i := by positivity
  calc _ ≤ ((2 : ℝ) ^ (dt m i).primeFactors.card / (dt m i : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ ee m i :=
        div_le_div_of_nonneg_right hdist hpow.le
    _ = (2 : ℝ) ^ (dt m i).primeFactors.card / (m i : ℝ) := by
        rw [div_div, hmR]
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hmpos.le
        apply pow_le_pow_right₀ (by norm_num)
        apply Finset.card_le_card
        apply Nat.primeFactors_mono
        · exact Dvd.intro _ hmeq.symm
        · exact (hm0 i).ne'

theorem badMass_zero {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) :
    badMass a m 0 = 0 := by
  exact bad1_badMass_eq_zero a m hm 0 Nat.not_prime_zero

theorem badMass_nonprime {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) (n : ℕ)
    (hp : ¬ (n + 1).Prime) : badMass a m (n + 1) = 0 := by
  exact bad1_badMass_eq_zero a m hm (n + 1) hp

theorem badMass_le_first {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) (n : ℕ) :
    badMass a m (n + 1) ≤
      ∑ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
        (2 : ℝ) ^ (m i).primeFactors.card / (m i : ℝ) := by
  by_cases hp : (n + 1).Prime
  swap
  · rw [badMass_nonprime a m hm n hp]
    apply Finset.sum_nonneg
    intro i _
    positivity
  have hQ := Qs_pos m n
  have hr := rad_pos m (n + 1)
  have h1 : badMass a m (n + 1) = ∑ x ∈ Finset.range (Qs m n), Pm a m n x *
      ∑ t ∈ Finset.range (rad m (n + 1)), kern (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) x t *
        (if Bad a m (n + 1) (x + Qs m n * t) then 1 else 0) := by
    unfold badMass
    rw [Qs_succ]
    exact step_decomp (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n) hQ
      (fun y => if Bad a m (n + 1) y then 1 else 0)
  rw [h1]
  have h2 : ∀ x ∈ Finset.range (Qs m n), Pm a m n x *
      ∑ t ∈ Finset.range (rad m (n + 1)), kern (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) x t *
        (if Bad a m (n + 1) (x + Qs m n * t) then 1 else 0) ≤
      Pm a m n x * ∑ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
        (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then 1 else 0) / ((n + 1 : ℕ) : ℝ) ^ ee m i := by
    intro x _
    apply mul_le_mul_of_nonneg_left _ (Pm_nonneg a m n x)
    exact le_trans (kern_bad_le _ _ _ x hr).1 (alpha_le a m hm n x hp)
  refine le_trans (Finset.sum_le_sum h2) ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  exact bad1_term_le a m hm n i (Finset.mem_filter.mp hi).2

-- @@ bad2
theorem bad2_ind (A B : Prop) [Decidable A] [Decidable B] (u v : ℝ) :
    ((if A then 1 else 0) / u) * ((if B then 1 else 0) / v) =
      (1 / u) * (1 / v) * (if A ∧ B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem bad2_geom (n γ : ℕ) (hn : 1 ≤ n) :
    ∑ e ∈ Finset.Icc 1 γ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ e ≤ 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ g : ℕ, ∑ e ∈ Finset.Icc 1 g, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ e
      = (1 - 1 / ((n + 1 : ℕ) : ℝ) ^ g) / (n : ℝ) := by
    intro g
    induction g with
    | zero => simp
    | succ g ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hn' : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      push_cast
      field_simp
      ring
  rw [key, div_le_div_iff_of_pos_right hnpos]
  have h1 : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ γ := by positivity
  linarith

theorem bad2_factor (D E : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    ∑ u ∈ D ×ˢ E, ∑ v ∈ D ×ˢ E, w u.2 * w v.2 * f u.1 v.1 =
      (∑ d ∈ D, ∑ d' ∈ D, f d d') * (∑ e ∈ E, w e) ^ 2 := by
  rw [Finset.sum_product]
  simp only [Finset.sum_product]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d' _ => ?_)
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  ring

theorem badMass_le_second {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i)
    (hinj : Function.Injective m) (n : ℕ) (hp : (n + 1).Prime) :
    badMass a m (n + 1) ≤ 2 * Phi (Qs m n) / (n : ℝ) ^ 2 := by
  obtain ⟨γ, -, hγle⟩ := rad_stage m (fun j => by have := hm j; omega) n hp
  have hn : 1 ≤ n := by have := hp.two_le; omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set P : ℝ := ((n + 1 : ℕ) : ℝ) with hP
  have hPpos : (0 : ℝ) < P := by positivity
  set S := Finset.univ.filter (fun i => stage m i = n + 1) with hS
  set Q := Qs m n with hQ
  set r := rad m (n + 1) with hr
  set B := Bad a m (n + 1) with hB
  set w : ℕ → ℝ := fun e => 1 / P ^ e with hw
  set f : ℕ → ℕ → ℝ := fun d d' =>
    (2 : ℝ) ^ (Nat.lcm d d').primeFactors.card / (Nat.lcm d d' : ℝ) with hf
  set g : Fin k → ℕ → ℝ := fun i x =>
    (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then 1 else 0) / P ^ ee m i with hg
  have hwnn : ∀ e, 0 ≤ w e := fun e => by positivity
  have hfnn : ∀ d d', 0 ≤ f d d' := fun d d' => by positivity
  -- step 1: kernel bound
  have h1 : badMass a m (n + 1) ≤
      ∑ x ∈ Finset.range Q, Pm a m n x * (2 * alpha Q r B x ^ 2) := by
    unfold badMass
    rw [Qs_succ, show Pm a m (n + 1) = step Q r B (Pm a m n) from rfl,
      step_decomp Q r B (Pm a m n) (Qs_pos m n) (fun y => if B y then 1 else 0)]
    refine Finset.sum_le_sum (fun x _ => ?_)
    exact mul_le_mul_of_nonneg_left (kern_bad_le Q r B x (rad_pos m (n + 1))).2
      (Pm_nonneg a m n x)
  -- step 2: alpha bound, expand square
  have h2 : ∀ x, Pm a m n x * (2 * alpha Q r B x ^ 2) ≤
      2 * ∑ i ∈ S, ∑ j ∈ S, Pm a m n x * (g i x * g j x) := by
    intro x
    have ha0 : 0 ≤ alpha Q r B x := by unfold alpha; positivity
    have ha1 : alpha Q r B x ≤ ∑ i ∈ S, g i x := alpha_le a m hm n x hp
    have hsq : alpha Q r B x ^ 2 ≤ (∑ i ∈ S, g i x) ^ 2 := pow_le_pow_left₀ ha0 ha1 2
    rw [sq (∑ i ∈ S, g i x), Finset.sum_mul_sum] at hsq
    have hP0 := Pm_nonneg a m n x
    calc Pm a m n x * (2 * alpha Q r B x ^ 2)
        ≤ Pm a m n x * (2 * ∑ i ∈ S, ∑ j ∈ S, g i x * g j x) := by
          apply mul_le_mul_of_nonneg_left _ hP0; linarith
      _ = 2 * ∑ i ∈ S, ∑ j ∈ S, Pm a m n x * (g i x * g j x) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  -- step 3: distortion2
  have h3 : ∀ i ∈ S, ∀ j ∈ S,
      ∑ x ∈ Finset.range Q, Pm a m n x * (g i x * g j x) ≤
        w (ee m i) * w (ee m j) * f (dt m i) (dt m j) := by
    intro i hi j hj
    have hdi : dt m i ∣ Q := by
      have := dt_dvd_Qs m (fun j => by have := hm j; omega) i (hm i)
      rw [(Finset.mem_filter.mp hi).2] at this
      simpa using this
    have hdj : dt m j ∣ Q := by
      have := dt_dvd_Qs m (fun j => by have := hm j; omega) j (hm j)
      rw [(Finset.mem_filter.mp hj).2] at this
      simpa using this
    have hd2 := distortion2 a m n (dt m i) (dt m j) hdi hdj (a i) (a j)
    have heq : ∀ x, Pm a m n x * (g i x * g j x) = w (ee m i) * w (ee m j) *
        (Pm a m n x * (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) ∧ (dt m j : ℤ) ∣ ((x : ℤ) - a j)
          then 1 else 0)) := by
      intro x
      rw [show g i x * g j x = w (ee m i) * w (ee m j) *
          (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) ∧ (dt m j : ℤ) ∣ ((x : ℤ) - a j) then 1 else 0)
          from bad2_ind ((dt m i : ℤ) ∣ ((x : ℤ) - a i)) ((dt m j : ℤ) ∣ ((x : ℤ) - a j))
            (P ^ ee m i) (P ^ ee m j)]
      ring
    rw [Finset.sum_congr rfl (fun x _ => heq x), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hd2 (mul_nonneg (hwnn _) (hwnn _))
  -- combine steps 1-3
  have hS_le : badMass a m (n + 1) ≤
      2 * ∑ i ∈ S, ∑ j ∈ S, w (ee m i) * w (ee m j) * f (dt m i) (dt m j) := by
    calc badMass a m (n + 1)
        ≤ ∑ x ∈ Finset.range Q, Pm a m n x * (2 * alpha Q r B x ^ 2) := h1
      _ ≤ ∑ x ∈ Finset.range Q, 2 * ∑ i ∈ S, ∑ j ∈ S, Pm a m n x * (g i x * g j x) :=
          Finset.sum_le_sum (fun x _ => h2 x)
      _ = 2 * ∑ i ∈ S, ∑ j ∈ S, ∑ x ∈ Finset.range Q, Pm a m n x * (g i x * g j x) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_comm.trans (Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
      _ ≤ 2 * ∑ i ∈ S, ∑ j ∈ S, w (ee m i) * w (ee m j) * f (dt m i) (dt m j) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => h3 i hi j hj))
  -- step 4: injectivity of i to (dt i, ee i)
  have hinjφ : ∀ i ∈ S, ∀ j ∈ S, (dt m i, ee m i) = (dt m j, ee m j) → i = j := by
    intro i hi j hj hij
    simp only [Prod.mk.injEq] at hij
    apply hinj
    rw [(m_eq_dt_mul m i (hm i)).1, (m_eq_dt_mul m j (hm j)).1, (Finset.mem_filter.mp hi).2,
      (Finset.mem_filter.mp hj).2, hij.1, hij.2]
  set T := Q.divisors ×ˢ Finset.Icc 1 γ with hT
  have hsub : S.image (fun i => (dt m i, ee m i)) ⊆ T := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have hst := (Finset.mem_filter.mp hi).2
    rw [hT, Finset.mem_product, Nat.mem_divisors, Finset.mem_Icc]
    refine ⟨⟨?_, (Qs_pos m n).ne'⟩, (stage_spec m i (hm i)).2.2.1, hγle i hst (hm i)⟩
    have := dt_dvd_Qs m (fun j => by have := hm j; omega) i (hm i)
    rw [hst] at this
    simpa using this
  have hpair : ∑ i ∈ S, ∑ j ∈ S, w (ee m i) * w (ee m j) * f (dt m i) (dt m j) ≤
      Phi Q * (∑ e ∈ Finset.Icc 1 γ, w e) ^ 2 := by
    have e1 : ∑ i ∈ S, ∑ j ∈ S, w (ee m i) * w (ee m j) * f (dt m i) (dt m j) =
        ∑ u ∈ S.image (fun i => (dt m i, ee m i)), ∑ v ∈ S.image (fun i => (dt m i, ee m i)),
          w u.2 * w v.2 * f u.1 v.1 := by
      rw [Finset.sum_image hinjφ]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_image hinjφ]
    have e2 : Phi Q * (∑ e ∈ Finset.Icc 1 γ, w e) ^ 2 =
        ∑ u ∈ T, ∑ v ∈ T, w u.2 * w v.2 * f u.1 v.1 := by
      rw [hT, bad2_factor]
      rfl
    rw [e1, e2]
    calc ∑ u ∈ S.image (fun i => (dt m i, ee m i)), ∑ v ∈ S.image (fun i => (dt m i, ee m i)),
          w u.2 * w v.2 * f u.1 v.1
        ≤ ∑ u ∈ S.image (fun i => (dt m i, ee m i)), ∑ v ∈ T, w u.2 * w v.2 * f u.1 v.1 :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun v _ _ => mul_nonneg (mul_nonneg (hwnn _) (hwnn _)) (hfnn _ _)))
      _ ≤ ∑ u ∈ T, ∑ v ∈ T, w u.2 * w v.2 * f u.1 v.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => Finset.sum_nonneg
            (fun v _ => mul_nonneg (mul_nonneg (hwnn _) (hwnn _)) (hfnn _ _)))
  -- step 5: geometric series
  have hsumw : ∑ e ∈ Finset.Icc 1 γ, w e ≤ 1 / (n : ℝ) := bad2_geom n γ hn
  have hsumw0 : 0 ≤ ∑ e ∈ Finset.Icc 1 γ, w e := Finset.sum_nonneg (fun e _ => hwnn e)
  have hPhi0 : 0 ≤ Phi Q := by
    unfold Phi
    exact Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun d' _ => by positivity))
  have hsq : (∑ e ∈ Finset.Icc 1 γ, w e) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hsumw0 hsumw 2
  calc badMass a m (n + 1)
      ≤ 2 * ∑ i ∈ S, ∑ j ∈ S, w (ee m i) * w (ee m j) * f (dt m i) (dt m j) := hS_le
    _ ≤ 2 * (Phi Q * (∑ e ∈ Finset.Icc 1 γ, w e) ^ 2) :=
        mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 2 * (Phi Q * (1 / (n : ℝ)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hsq hPhi0
    _ = 2 * Phi Q / (n : ℝ) ^ 2 := by
        field_simp

-- @@ phi
theorem phi_f_mul (x y : ℕ) (hxy : Nat.Coprime x y) :
    (2 : ℝ) ^ (x * y).primeFactors.card / ((x * y : ℕ) : ℝ) =
      ((2 : ℝ) ^ x.primeFactors.card / (x : ℝ)) * ((2 : ℝ) ^ y.primeFactors.card / (y : ℝ)) := by
  rw [Nat.Coprime.primeFactors_mul hxy,
    Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hxy), pow_add, Nat.cast_mul,
    mul_div_mul_comm]

theorem phi_lcm_mul {a b d1 e1 d2 e2 : ℕ} (hab : Nat.Coprime a b) (hd1 : d1 ∣ a) (he1 : e1 ∣ a)
    (hd2 : d2 ∣ b) (he2 : e2 ∣ b) :
    Nat.lcm (d1 * d2) (e1 * e2) = Nat.lcm d1 e1 * Nat.lcm d2 e2 := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · exact Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
    · exact Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  · have hc : Nat.Coprime (Nat.lcm d1 e1) (Nat.lcm d2 e2) :=
      Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd hd1 he1)
        (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd hd2 he2) hab)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd hc
    · exact Nat.lcm_dvd (dvd_trans (Nat.dvd_mul_right d1 d2) (Nat.dvd_lcm_left _ _))
        (dvd_trans (Nat.dvd_mul_right e1 e2) (Nat.dvd_lcm_right _ _))
    · exact Nat.lcm_dvd (dvd_trans (Nat.dvd_mul_left d2 d1) (Nat.dvd_lcm_left _ _))
        (dvd_trans (Nat.dvd_mul_left e2 e1) (Nat.dvd_lcm_right _ _))

theorem phi_sum_divisors_mul {a b : ℕ} (hab : Nat.Coprime a b) (F : ℕ → ℝ) :
    ∑ d ∈ (a * b).divisors, F d = ∑ d1 ∈ a.divisors, ∑ d2 ∈ b.divisors, F (d1 * d2) := by
  rw [Nat.Coprime.divisors_mul hab, Finset.sum_map]
  exact (Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => F (p.1 * p.2))).trans
    (Finset.sum_product _ _ _)

theorem phi_Phi_mul {a b : ℕ} (hab : Nat.Coprime a b) : Phi (a * b) = Phi a * Phi b := by
  unfold Phi
  simp only [phi_sum_divisors_mul hab]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun d1 hd1 => Finset.sum_congr rfl (fun d2 hd2 => ?_))
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun e1 he1 => Finset.sum_congr rfl (fun e2 he2 => ?_))
  have hd1' : d1 ∣ a := Nat.dvd_of_mem_divisors hd1
  have hd2' : d2 ∣ b := Nat.dvd_of_mem_divisors hd2
  have he1' : e1 ∣ a := Nat.dvd_of_mem_divisors he1
  have he2' : e2 ∣ b := Nat.dvd_of_mem_divisors he2
  have hc : Nat.Coprime (Nat.lcm d1 e1) (Nat.lcm d2 e2) :=
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd hd1' he1')
      (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd hd2' he2') hab)
  rw [phi_lcm_mul hab hd1' he1' hd2' he2', phi_f_mul _ _ hc]

theorem phi_Phi_nonneg (N : ℕ) : 0 ≤ Phi N := by
  unfold Phi
  apply Finset.sum_nonneg
  intro d _
  apply Finset.sum_nonneg
  intro d' _
  positivity

theorem phi_lcm_pow (q a b : ℕ) : Nat.lcm (q ^ a) (q ^ b) = q ^ max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact Nat.lcm_eq_right (Nat.pow_dvd_pow q h)
  · rw [max_eq_left h, Nat.lcm_comm]
    exact Nat.lcm_eq_right (Nat.pow_dvd_pow q h)

theorem phi_h_eq {q : ℕ} (hq : q.Prime) (c : ℕ) :
    (2 : ℝ) ^ (q ^ c).primeFactors.card / ((q ^ c : ℕ) : ℝ) =
      (if c = 0 then (1 : ℝ) else 2 * ((q : ℝ)⁻¹) ^ c) := by
  split_ifs with hc
  · subst hc
    simp
  · rw [Nat.primeFactors_prime_pow hc hq, Finset.card_singleton, pow_one, Nat.cast_pow, inv_pow,
      div_eq_mul_inv]

theorem phi_sq_step (g : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1 + 1), ∑ b ∈ Finset.range (n + 1 + 1), g (max a b) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), g (max a b) +
        (2 * ((n : ℝ) + 1) + 1) * g (n + 1) := by
  rw [Finset.sum_range_succ]
  have h1 : ∀ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 + 1), g (max a b) =
      ∑ b ∈ Finset.range (n + 1), g (max a b) + g (n + 1) := by
    intro a ha
    have ha' : a < n + 1 := Finset.mem_range.mp ha
    rw [Finset.sum_range_succ, max_eq_right (by omega)]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  have h2 : ∀ b ∈ Finset.range (n + 1 + 1), g (max (n + 1) b) = g (n + 1) := by
    intro b hb
    have hb' : b < n + 1 + 1 := Finset.mem_range.mp hb
    rw [max_eq_left (by omega)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem phi_sq_closed (x : ℝ) (hx1 : x < 1) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        (if max a b = 0 then (1 : ℝ) else 2 * x ^ (max a b)) +
      2 * x ^ (n + 1) * ((2 * (n : ℝ) + 3) / (1 - x) + 2 * x / (1 - x) ^ 2) =
      1 + 2 * (3 * x - x ^ 2) / (1 - x) ^ 2 := by
  have h1x : (1 - x) ≠ 0 := by
    intro h
    linarith
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, max_self, ite_true,
      Nat.cast_zero, mul_zero, pow_one]
    field_simp
    ring
  | succ n ih =>
    rw [phi_sq_step (fun c => if c = 0 then (1 : ℝ) else 2 * x ^ c) n]
    have hne : (n + 1 = 0) = False := by
      apply propext
      constructor
      · intro h
        omega
      · intro h
        exact h.elim
    simp only [hne, ite_false]
    have key : 2 * x ^ (n + 1) * ((2 * (n : ℝ) + 3) / (1 - x) + 2 * x / (1 - x) ^ 2) =
        (2 * ((n : ℝ) + 1) + 1) * (2 * x ^ (n + 1)) +
          2 * x ^ (n + 1 + 1) * ((2 * ((n + 1 : ℕ) : ℝ) + 3) / (1 - x) + 2 * x / (1 - x) ^ 2) := by
      push_cast
      field_simp
      ring
    linarith [ih, key]

theorem phi_prime_pow_le {q : ℕ} (hq : q.Prime) (γ : ℕ) : Phi (q ^ γ) ≤ 1 + 20 / (q : ℝ) := by
  have hrw : Phi (q ^ γ) = ∑ a ∈ Finset.range (γ + 1), ∑ b ∈ Finset.range (γ + 1),
      (if max a b = 0 then (1 : ℝ) else 2 * ((q : ℝ)⁻¹) ^ (max a b)) := by
    unfold Phi
    rw [Nat.divisors_prime_pow hq, Finset.sum_map]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [Function.Embedding.coeFn_mk]
    rw [phi_lcm_pow]
    exact phi_h_eq hq (max a b)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqpos : (0 : ℝ) < q := by linarith
  set x : ℝ := (q : ℝ)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  have hxq : x * (q : ℝ) = 1 := by
    rw [hx]
    exact inv_mul_cancel₀ (ne_of_gt hqpos)
  have hx12 : x ≤ 1 / 2 := by nlinarith
  have hcl := phi_sq_closed x (by linarith) γ
  have h1x : 0 < 1 - x := by linarith
  have hE : 0 ≤ 2 * x ^ (γ + 1) * ((2 * (γ : ℝ) + 3) / (1 - x) + 2 * x / (1 - x) ^ 2) := by
    positivity
  have hC : 2 * (3 * x - x ^ 2) / (1 - x) ^ 2 ≤ 20 * x := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * x))
      (by linarith : (0 : ℝ) ≤ 7 - 5 * x)]
  have h20 : 20 / (q : ℝ) = 20 * x := by
    rw [hx, div_eq_mul_inv]
  rw [hrw, h20]
  linarith

theorem Phi_le (N : ℕ) (hN : 0 < N) : Phi N ≤ ∏ q ∈ N.primeFactors, (1 + 20 / (q : ℝ)) := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    rw [Nat.primeFactors_prime_pow hn.ne' hp, Finset.prod_singleton]
    exact phi_prime_pow_le hp n
  | zero => exact absurd hN (lt_irrefl 0)
  | one =>
    unfold Phi
    simp
  | coprime a b ha hb hab iha ihb =>
    rw [phi_Phi_mul hab, Nat.Coprime.primeFactors_mul hab,
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hab)]
    exact mul_le_mul (iha (by omega)) (ihb (by omega)) (phi_Phi_nonneg b)
      (Finset.prod_nonneg (fun q _ => by positivity))

theorem Phi_Qs_le {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : Phi (Qs m n) ≤ Gp n := by
  refine le_trans (Phi_le _ (Qs_pos m n)) ?_
  unfold Gp
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (primeFactors_Qs m n q hq), Nat.prime_of_mem_primeFactors hq⟩
  · intro q _
    positivity
  · intro q _ _
    have : (0 : ℝ) ≤ 20 / (q : ℝ) := by positivity
    linarith

-- @@ ana
/-- the log-mass of the prime factors of m is at most log m -/
theorem ana_prime_log_mass (m : ℕ) (hm : 0 < m) :
    (∑ p ∈ m.primeFactors, Real.log (p:ℝ)) ≤ Real.log m := by
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  · exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

/-- elementary upper bound for the weighted prime harmonic sum, by counting multiples -/
theorem ana_weighted_harmonic (y : ℕ) (hy : 1 ≤ y) :
    (∑ p ∈ y.primesLE, Real.log (p:ℝ)/(p:ℝ)) ≤ 2*Real.log y := by
  let T := Finset.Ioc 0 y
  have hcnt (p : ℕ) : ((T.filter (p ∣ ·)).card:ℝ) = (y/p:ℕ) := by
    exact_mod_cast Nat.Ioc_filter_dvd_card_eq_div y p
  have hsum : (∑ p ∈ y.primesLE, ((y/p:ℕ):ℝ)*Real.log p) ≤ (y:ℝ)*Real.log y := by
    calc
      _ = ∑ p ∈ y.primesLE, ∑ k ∈ T, if p ∣ k then Real.log p else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
      _ = ∑ k ∈ T, ∑ p ∈ y.primesLE, if p ∣ k then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ _k ∈ T, Real.log y := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hkpos, hky⟩ := Finset.mem_Ioc.mp hk
        rw [← Finset.sum_filter]
        have heq : (y.primesLE.filter (· ∣ k)) = k.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun h => ⟨h.1.2, h.2, hkpos.ne'⟩,
            fun h => ⟨⟨(Nat.le_of_dvd hkpos h.2.1).trans hky, h.1⟩, h.2.1⟩⟩
        rw [heq]
        exact (ana_prime_log_mass _ hkpos).trans
          (Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hky))
      _ = _ := by simp [T]
  have hyR : (0:ℝ) < y := by exact_mod_cast hy
  apply (le_of_mul_le_mul_left (a := (y:ℝ)) ?_ hyR)
  calc
    _ = ∑ p ∈ y.primesLE, (y:ℝ)*(Real.log p/p) := Finset.mul_sum ..
    _ ≤ ∑ p ∈ y.primesLE, 2*(((y/p:ℕ):ℝ)*Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpy,hprime⟩ := Nat.mem_primesLE.mp hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hd : 1 ≤ y/p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa)
      have hdiv : y ≤ 2*((y/p)*p) := by
        have he := Nat.div_add_mod y p
        have hr := Nat.mod_lt y hprime.pos
        have hpq := Nat.mul_le_mul_right p hd
        rw [Nat.mul_comm p] at he
        omega
      have hr : (y:ℝ) ≤ 2*(((y/p:ℕ):ℝ)*p) := by exact_mod_cast hdiv
      rw [← mul_div_assoc, div_le_iff₀ hp0]
      calc
        _ ≤ (2*(((y/p:ℕ):ℝ)*p))*Real.log p :=
          mul_le_mul_of_nonneg_right hr (Real.log_nonneg (by exact_mod_cast hprime.one_le))
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

/-- primes in (sqrt t, t] contribute at most 4 to the reciprocal sum -/
theorem ana_block (t : ℕ) (ht : 2 ≤ t) :
    ∑ p ∈ t.primesLE.filter (fun p => ¬ p ≤ Nat.sqrt t), (1 : ℝ) / p ≤ 4 := by
  have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have key : ∀ p ∈ t.primesLE.filter (fun p => ¬ p ≤ Nat.sqrt t),
      (1 : ℝ) / p ≤ (2 / Real.log t) * (Real.log p / p) := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨_, hpr⟩, hps⟩ := hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hlt : t < p ^ 2 := by
      have h1 := Nat.lt_succ_sqrt' t
      have h2 : Nat.succ (Nat.sqrt t) ≤ p := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 2)
    have hlog : Real.log t ≤ 2 * Real.log p := by
      have : Real.log (t:ℝ) ≤ Real.log ((p:ℝ) ^ 2) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) (by exact_mod_cast hlt.le)
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have heq : (2 / Real.log t) * (Real.log p / p) = (2 * Real.log p / Real.log t) / p := by
      field_simp
    rw [heq]
    apply div_le_div_of_nonneg_right _ hp0.le
    rw [le_div_iff₀ hlogt]
    linarith
  calc ∑ p ∈ t.primesLE.filter (fun p => ¬ p ≤ Nat.sqrt t), (1 : ℝ) / p
      ≤ ∑ p ∈ t.primesLE.filter (fun p => ¬ p ≤ Nat.sqrt t),
          (2 / Real.log t) * (Real.log p / p) := Finset.sum_le_sum key
    _ = (2 / Real.log t) *
          ∑ p ∈ t.primesLE.filter (fun p => ¬ p ≤ Nat.sqrt t), Real.log p / p := by
        rw [Finset.mul_sum]
    _ ≤ (2 / Real.log t) * ∑ p ∈ t.primesLE, Real.log p / p := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro p hp _
        have h1 := (Nat.mem_primesLE.mp hp).2
        have h2 : (1:ℝ) ≤ p := by exact_mod_cast h1.one_le
        exact div_nonneg (Real.log_nonneg h2) (by linarith)
    _ ≤ (2 / Real.log t) * (2 * Real.log t) :=
        mul_le_mul_of_nonneg_left (ana_weighted_harmonic t (by omega)) (by positivity)
    _ = 4 := by field_simp; ring

/-- square-root recursion step for the prime reciprocal sum -/
theorem ana_split (t : ℕ) (ht : 2 ≤ t) :
    ∑ p ∈ t.primesLE, (1 : ℝ) / p ≤ ∑ p ∈ (Nat.sqrt t).primesLE, (1 : ℝ) / p + 4 := by
  rw [← Finset.sum_filter_add_sum_filter_not t.primesLE (fun p => p ≤ Nat.sqrt t)]
  have h : t.primesLE.filter (fun p => p ≤ Nat.sqrt t) = (Nat.sqrt t).primesLE := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp⟩, hs⟩
      exact ⟨hs, hp⟩
    · rintro ⟨hs, hp⟩
      exact ⟨⟨hs.trans (Nat.sqrt_le_self t), hp⟩, hs⟩
  rw [h]
  linarith [ana_block t ht]

/-- log t exceeds 1 for t at least 3 -/
theorem ana_one_lt_log (t : ℕ) (ht : 3 ≤ t) : 1 < Real.log t := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h1 := Real.exp_one_lt_d9
  have h2 : (3:ℝ) ≤ t := by exact_mod_cast ht
  norm_num at h1
  linarith

/-- the prime reciprocal sum up to t is at most 10 + 6 log log t -/
theorem ana_recip_main : ∀ t : ℕ, 3 ≤ t →
    ∑ p ∈ t.primesLE, (1 : ℝ) / p ≤ 10 + 6 * Real.log (Real.log t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht
  have hlog1 := ana_one_lt_log t ht
  by_cases h9 : t < 9
  · have hll : 0 ≤ Real.log (Real.log t) := Real.log_nonneg hlog1.le
    have hsum : ∑ p ∈ t.primesLE, (1 : ℝ) / p ≤ (t.primesLE.card : ℝ) := by
      have := Finset.sum_le_card_nsmul t.primesLE (fun p => (1 : ℝ) / p) 1 (by
        intro p hp
        have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
        rw [div_le_one (by linarith)]
        exact h1)
      simpa using this
    have hcard : t.primesLE.card ≤ t + 1 := by
      rw [Nat.primesLE_eq_filter_range]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hcardR : (t.primesLE.card : ℝ) ≤ 9 := by
      have : t.primesLE.card ≤ 9 := by omega
      exact_mod_cast this
    linarith
  · have h9' : 9 ≤ t := by omega
    have hs3 : 3 ≤ Nat.sqrt t := Nat.le_sqrt'.mpr (by norm_num; omega)
    have hst : Nat.sqrt t < t := Nat.sqrt_lt_self (by omega)
    have hih := ih (Nat.sqrt t) hst hs3
    have hlogs := ana_one_lt_log (Nat.sqrt t) hs3
    have h2s : 2 * Real.log (Nat.sqrt t) ≤ Real.log t := by
      have hsq : ((Nat.sqrt t : ℕ) : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast Nat.sqrt_le' t
      have := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hll : Real.log (Real.log (Nat.sqrt t)) ≤ Real.log (Real.log t) - Real.log 2 := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hl2 := Real.log_two_gt_d9
    have hsplit := ana_split t (by omega)
    norm_num at hl2
    linarith

/-- Gp n is at most exp of 20 times the prime reciprocal sum -/
theorem ana_Gp_le_exp (n : ℕ) : Gp n ≤ Real.exp (20 * ∑ q ∈ n.primesLE, (1 : ℝ) / q) := by
  have hs : (Finset.range (n + 1)).filter Nat.Prime = n.primesLE := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  unfold Gp
  rw [hs, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro q _
    positivity
  · intro q _
    have h := Real.add_one_le_exp (20 * (1 / (q : ℝ)))
    calc 1 + 20 / (q : ℝ) = 20 * (1 / (q : ℝ)) + 1 := by ring
      _ ≤ _ := h

/-- the prime reciprocal sum is monotone in the cutoff -/
theorem ana_recip_mono (n : ℕ) :
    ∑ q ∈ n.primesLE, (1 : ℝ) / q ≤ ∑ q ∈ (n + 1).primesLE, (1 : ℝ) / q := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rw [Nat.mem_primesLE] at hq ⊢
    exact ⟨by omega, hq.2⟩
  · intro q _ _
    positivity

/-- (log x)^120 is at most 240^120 sqrt x -/
theorem ana_logpow (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 120 ≤ 240 ^ 120 * Real.sqrt x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (1 / 240 : ℝ) / (1 / 240) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2 : x ^ (1 / 240 : ℝ) / (1 / 240) = 240 * x ^ (1 / 240 : ℝ) := by
    rw [div_eq_mul_inv]
    norm_num
    ring
  calc Real.log x ^ 120 ≤ (240 * x ^ (1 / 240 : ℝ)) ^ 120 :=
        pow_le_pow_left₀ h0 (h1.trans h2.le) 120
    _ = 240 ^ 120 * (x ^ (1 / 240 : ℝ)) ^ 120 := mul_pow _ _ _
    _ = 240 ^ 120 * Real.sqrt x := by
        rw [← Real.rpow_natCast (x ^ (1 / 240 : ℝ)) 120, ← Real.rpow_mul (by linarith),
          Real.sqrt_eq_rpow]
        norm_num

/-- sqrt (n + 1) is at most 2 sqrt n for n at least 1 -/
theorem ana_sqrt_succ (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
  push_cast
  linarith

theorem Gp_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Gp n ≤ C * Real.sqrt (n : ℝ) := by
  refine ⟨2 * Real.exp 200 * 240 ^ 120, by positivity, fun n hn => ?_⟩
  have h3 : 3 ≤ n + 1 := by omega
  have hS := ana_recip_main (n + 1) h3
  have hmono := ana_recip_mono n
  have hlog1 := ana_one_lt_log (n + 1) h3
  have hx1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  calc Gp n ≤ Real.exp (20 * ∑ q ∈ n.primesLE, (1 : ℝ) / q) := ana_Gp_le_exp n
    _ ≤ Real.exp (20 * (10 + 6 * Real.log (Real.log ((n + 1 : ℕ) : ℝ)))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 200 * Real.log ((n + 1 : ℕ) : ℝ) ^ 120 := by
        rw [show 20 * (10 + 6 * Real.log (Real.log ((n + 1 : ℕ) : ℝ))) =
            200 + ((120 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ)) by push_cast; ring]
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ Real.exp 200 * (240 ^ 120 * Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (ana_logpow _ hx1) (by positivity)
    _ ≤ Real.exp 200 * (240 ^ 120 * (2 * Real.sqrt (n : ℝ))) := by
        gcongr
        exact ana_sqrt_succ n (by omega)
    _ = 2 * Real.exp 200 * 240 ^ 120 * Real.sqrt (n : ℝ) := by ring

theorem tail_small : ∃ P₀ : ℕ, 2 ≤ P₀ ∧ ∀ N : ℕ,
    ∑ n ∈ (Finset.range N).filter (fun n => P₀ ≤ n), 2 * Gp n / (n : ℝ) ^ 2 < 1 / 2 := by
  obtain ⟨C, hC, hG⟩ := Gp_le
  set f : ℕ → ℝ := fun n => 2 * C * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ with hfdef
  have hf : Summable f := (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left (2 * C)
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [hfdef]
    positivity
  have ht := tendsto_sum_nat_add f
  have hev : ∀ᶠ i in Filter.atTop, ∑' k, f (k + i) < 1 / 2 :=
    (tendsto_order.1 ht).2 _ (by norm_num)
  obtain ⟨P₀, hP1, hP2⟩ := (hev.and (Filter.eventually_ge_atTop 2)).exists
  refine ⟨P₀, hP2, fun N => ?_⟩
  have hfil : (Finset.range N).filter (fun n => P₀ ≤ n) = Finset.Ico P₀ N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
  have hpt : ∀ n ∈ Finset.Ico P₀ N, 2 * Gp n / (n : ℝ) ^ 2 ≤ f n := by
    intro n hn
    have hn2 : 2 ≤ n := hP2.trans (Finset.mem_Ico.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt hn0.le
    have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt (n : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
        Real.sqrt_eq_rpow]
    simp only [hfdef]
    rw [hpow]
    calc 2 * Gp n / (n : ℝ) ^ 2 ≤ 2 * (C * Real.sqrt (n : ℝ)) / (n : ℝ) ^ 2 := by
          gcongr
          exact hG n hn2
      _ = 2 * C * ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by
          field_simp
          nlinarith [hsq]
  rw [hfil]
  calc ∑ n ∈ Finset.Ico P₀ N, 2 * Gp n / (n : ℝ) ^ 2 ≤ ∑ n ∈ Finset.Ico P₀ N, f n :=
        Finset.sum_le_sum hpt
    _ = ∑ k ∈ Finset.range (N - P₀), f (P₀ + k) := Finset.sum_Ico_eq_sum_range _ _ _
    _ = ∑ k ∈ Finset.range (N - P₀), f (k + P₀) :=
        Finset.sum_congr rfl (fun k _ => by rw [add_comm])
    _ ≤ ∑' k, f (k + P₀) :=
        Summable.sum_le_tsum _ (fun k _ => hf0 _) ((summable_nat_add_iff P₀).mpr hf)
    _ < 1 / 2 := hP1

-- @@ small
theorem small_sqrt_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

theorem small_f_mul {m n : ℕ} (h : Nat.Coprime m n) :
    (2 : ℝ) ^ (m * n).primeFactors.card / Real.sqrt ((m * n : ℕ) : ℝ) =
      ((2 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) *
        ((2 : ℝ) ^ n.primeFactors.card / Real.sqrt (n : ℝ)) := by
  rw [Nat.Coprime.primeFactors_mul h, Finset.card_union_of_disjoint h.disjoint_primeFactors,
    pow_add, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), div_mul_div_comm]

theorem small_f_pow_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ‖(2 : ℝ) ^ (p ^ n).primeFactors.card / Real.sqrt ((p ^ n : ℕ) : ℝ)‖ ≤
      2 * (1 / Real.sqrt (p : ℝ)) ^ n := by
  have hp0 : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hcard : (p ^ n).primeFactors.card ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · rw [Nat.primeFactors_prime_pow hn.ne' hp]; simp
  have h2 : (2 : ℝ) ^ (p ^ n).primeFactors.card ≤ 2 := by
    calc (2 : ℝ) ^ (p ^ n).primeFactors.card ≤ (2 : ℝ) ^ 1 :=
          pow_le_pow_right₀ (by norm_num) hcard
      _ = 2 := by norm_num
  rw [Real.norm_of_nonneg (by positivity), Nat.cast_pow, small_sqrt_pow _ (Nat.cast_nonneg p),
    one_div_pow, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right h2 (pow_nonneg hp0.le n)

theorem smooth_sum (P₀ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ D : Finset ℕ,
    (∀ d ∈ D, 0 < d ∧ ∀ q ∈ d.primeFactors, q ≤ P₀) →
    ∑ d ∈ D, (2 : ℝ) ^ d.primeFactors.card / Real.sqrt (d : ℝ) ≤ C := by
  set f : ℕ → ℝ := fun d => (2 : ℝ) ^ d.primeFactors.card / Real.sqrt (d : ℝ) with hf
  have hf1 : f 1 = 1 := by simp [hf]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n h
    exact small_f_mul h
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖f (p ^ n)‖) := by
    intro p hp
    have hp1 : (1 : ℝ) < Real.sqrt (p : ℝ) := by
      rw [Real.lt_sqrt zero_le_one]
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have hr0 : (0 : ℝ) ≤ 1 / Real.sqrt (p : ℝ) := by positivity
    have hr1 : 1 / Real.sqrt (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => small_f_pow_le hp n)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left 2)
  obtain ⟨hs, -⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf1 hmul hsum (P₀ + 1)
  set S : Set ℕ := Nat.smoothNumbers (P₀ + 1) with hS
  have hs' : Summable (S.indicator (fun n => ‖f n‖)) :=
    (summable_subtype_iff_indicator (f := fun n => ‖f n‖)).mp hs
  refine ⟨(∑' m : S, ‖f m‖) + 1, ?_, ?_⟩
  · have : 0 ≤ ∑' m : S, ‖f m‖ := tsum_nonneg (fun _ => norm_nonneg _)
    linarith
  · intro D hD
    have hmem : ∀ d ∈ D, d ∈ S := by
      intro d hd
      rw [hS, Nat.mem_smoothNumbers]
      refine ⟨(hD d hd).1.ne', ?_⟩
      intro p hp
      have := (hD d hd).2 p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
      omega
    have heq : ∑ d ∈ D, f d = ∑ d ∈ D, S.indicator (fun n => ‖f n‖) d := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      rw [Set.indicator_of_mem (hmem d hd), Real.norm_of_nonneg (by positivity)]
    have hle : ∑ d ∈ D, S.indicator (fun n => ‖f n‖) d ≤ ∑' n, S.indicator (fun n => ‖f n‖) n :=
      hs'.sum_le_tsum D (fun i _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) i)
    rw [← tsum_subtype S (fun n => ‖f n‖)] at hle
    show ∑ d ∈ D, f d ≤ _
    linarith

-- @@ asm
theorem asm_small {k : ℕ} (m : Fin k → ℕ) (P0 : ℕ) (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ D : Finset ℕ, (∀ d ∈ D, 0 < d ∧ ∀ q ∈ d.primeFactors, q ≤ P0) →
      ∑ d ∈ D, (2 : ℝ) ^ d.primeFactors.card / Real.sqrt (d : ℝ) ≤ C)
    (M : ℕ) (hMC : 2 * C < Real.sqrt (M : ℝ)) (hM : ∀ i, M ≤ m i) (hm1 : ∀ i, 1 < m i)
    (hinj : Function.Injective m) (I : Finset (Fin k)) (hI : ∀ i ∈ I, stage m i ≤ P0) :
    ∑ i ∈ I, (2 : ℝ) ^ (m i).primeFactors.card / (m i : ℝ) < 1 / 2 := by
  have hsM : 0 < Real.sqrt (M : ℝ) := by linarith
  have h1 : ∀ i ∈ I, (2 : ℝ) ^ (m i).primeFactors.card / (m i : ℝ) ≤
      (2 : ℝ) ^ (m i).primeFactors.card / Real.sqrt (m i : ℝ) / Real.sqrt (M : ℝ) := by
    intro i _
    have hmi : (2 : ℝ) ^ (m i).primeFactors.card / (m i : ℝ) =
        (2 : ℝ) ^ (m i).primeFactors.card / Real.sqrt (m i : ℝ) / Real.sqrt (m i : ℝ) := by
      rw [div_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hle : Real.sqrt (M : ℝ) ≤ Real.sqrt (m i : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hM i)
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (m i).primeFactors.card / Real.sqrt (m i : ℝ) := by
      positivity
    rw [hmi]
    exact div_le_div_of_nonneg_left hnn hsM hle
  have h2 : ∑ i ∈ I, (2 : ℝ) ^ (m i).primeFactors.card / Real.sqrt (m i : ℝ) ≤ C := by
    have hinjOn : Set.InjOn m (I : Set (Fin k)) := fun x _ y _ h => hinj h
    rw [← Finset.sum_image (f := fun d : ℕ => (2 : ℝ) ^ d.primeFactors.card / Real.sqrt (d : ℝ))
      hinjOn]
    apply hC
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    refine ⟨lt_trans zero_lt_one (hm1 i), fun q hq => ?_⟩
    exact le_trans ((stage_spec m i (hm1 i)).2.2.2.1 q hq) (hI i hi)
  calc ∑ i ∈ I, (2 : ℝ) ^ (m i).primeFactors.card / (m i : ℝ)
      ≤ ∑ i ∈ I, (2 : ℝ) ^ (m i).primeFactors.card / Real.sqrt (m i : ℝ) / Real.sqrt (M : ℝ) :=
        Finset.sum_le_sum h1
    _ = (∑ i ∈ I, (2 : ℝ) ^ (m i).primeFactors.card / Real.sqrt (m i : ℝ)) / Real.sqrt (M : ℝ) :=
        (Finset.sum_div _ _ _).symm
    _ ≤ C / Real.sqrt (M : ℝ) := div_le_div_of_nonneg_right h2 hsM.le
    _ < 1 / 2 := by
        rw [div_lt_iff₀ hsM]
        linarith

theorem asm_uncov {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm1 : ∀ i, 1 < m i) (y : ℕ)
    (hy : ∀ n ∈ Finset.range (Qm m + 1), ¬ Bad a m n (y % Qs m n)) :
    ∀ i, ¬ ((m i : ℤ) ∣ ((y : ℤ) - a i)) := by
  intro i hdiv
  have hm0 : ∀ j, 0 < m j := fun j => lt_trans zero_lt_one (hm1 j)
  have hQ := Qm_pos m hm0
  have hs := stage_spec m i (hm1 i)
  have hmiN : m i ≤ Qm m := Nat.le_of_dvd hQ (Finset.dvd_lcm (Finset.mem_univ i))
  apply hy (stage m i) (Finset.mem_range.mpr (by omega))
  refine ⟨i, rfl, ?_⟩
  have hq := dvd_Qs_stage m hm0 i (hm1 i)
  have hmd := Nat.mod_add_div y (Qs m (stage m i))
  have h' : ((y % Qs m (stage m i) : ℕ) : ℤ) + (Qs m (stage m i) : ℤ) *
      ((y / Qs m (stage m i) : ℕ) : ℤ) = (y : ℤ) := by exact_mod_cast hmd
  have heq : ((y % Qs m (stage m i) : ℕ) : ℤ) - a i =
      ((y : ℤ) - a i) - (Qs m (stage m i) : ℤ) * ((y / Qs m (stage m i) : ℕ) : ℤ) := by
    linarith
  rw [heq]
  exact dvd_sub hdiv (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hq) _)

/-- Hough's theorem (existence of an uncovered integer) -/
theorem hough_core : ∃ M : ℕ, 2 ≤ M ∧ ∀ (k : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ),
    (∀ i, M ≤ m i) → Function.Injective m → ∃ y : ℕ, ∀ i, ¬ ((m i : ℤ) ∣ ((y : ℤ) - a i)) := by
  obtain ⟨P0, _, htail⟩ := tail_small
  obtain ⟨C, hC0, hC⟩ := smooth_sum P0
  refine ⟨max 2 (⌈(2 * C) ^ 2⌉₊ + 1), le_max_left _ _, ?_⟩
  intro k a m hM hinj
  have hm1 : ∀ i, 1 < m i := fun i => lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (hM i))
  have hm0 : ∀ i, 0 < m i := fun i => lt_trans zero_lt_one (hm1 i)
  have hMC : 2 * C < Real.sqrt ((max 2 (⌈(2 * C) ^ 2⌉₊ + 1) : ℕ) : ℝ) := by
    rw [Real.lt_sqrt (by linarith)]
    have h1 : (2 * C) ^ 2 ≤ (⌈(2 * C) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(2 * C) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ ((max 2 (⌈(2 * C) ^ 2⌉₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    have h3 : ((⌈(2 * C) ^ 2⌉₊ + 1 : ℕ) : ℝ) = (⌈(2 * C) ^ 2⌉₊ : ℝ) + 1 := by push_cast; ring
    linarith
  have hS : ∑ n ∈ Finset.range (Qm m + 1), badMass a m n < 1 := by
    rw [Finset.sum_range_succ', badMass_zero a m hm1, add_zero,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (Qm m)) (fun n => P0 ≤ n)]
    have hlarge : ∑ n ∈ (Finset.range (Qm m)).filter (fun n => P0 ≤ n), badMass a m (n + 1) ≤
        ∑ n ∈ (Finset.range (Qm m)).filter (fun n => P0 ≤ n), 2 * Gp n / (n : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hp : (n + 1).Prime
      · refine le_trans (badMass_le_second a m hm1 hinj n hp) ?_
        exact div_le_div_of_nonneg_right (by linarith [Phi_Qs_le m n]) (by positivity)
      · rw [badMass_nonprime a m hm1 n hp]
        have : 0 ≤ Gp n := Finset.prod_nonneg (fun q _ => by positivity)
        positivity
    have hsmall : ∑ n ∈ (Finset.range (Qm m)).filter (fun n => ¬ P0 ≤ n), badMass a m (n + 1) <
        1 / 2 := by
      calc ∑ n ∈ (Finset.range (Qm m)).filter (fun n => ¬ P0 ≤ n), badMass a m (n + 1)
          ≤ ∑ n ∈ (Finset.range (Qm m)).filter (fun n => ¬ P0 ≤ n),
              ∑ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
                (2 : ℝ) ^ (m i).primeFactors.card / (m i : ℝ) :=
            Finset.sum_le_sum (fun n _ => badMass_le_first a m hm1 n)
        _ = ∑ n ∈ (Finset.range (Qm m)).filter (fun n => ¬ P0 ≤ n),
              ∑ i ∈ Finset.univ.filter (fun i => stage m i - 1 = n),
                (2 : ℝ) ^ (m i).primeFactors.card / (m i : ℝ) := by
            apply Finset.sum_congr rfl
            intro n _
            apply Finset.sum_congr ?_ (fun _ _ => rfl)
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := (stage_spec m i (hm1 i)).1.two_le
            omega
        _ = ∑ i ∈ Finset.univ.filter
              (fun i => stage m i - 1 ∈ (Finset.range (Qm m)).filter (fun n => ¬ P0 ≤ n)),
                (2 : ℝ) ^ (m i).primeFactors.card / (m i : ℝ) :=
            Finset.sum_fiberwise_eq_sum_filter _ _ _ _
        _ < 1 / 2 := by
            apply asm_small m P0 C hC0 hC _ hMC hM hm1 hinj
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi
            have := (stage_spec m i (hm1 i)).1.two_le
            omega
    linarith [htail (Qm m)]
  have hex : ∃ y ∈ Finset.range (Qs m (Qm m)),
      ∀ n ∈ Finset.range (Qm m + 1), ¬ Bad a m n (y % Qs m n) := by
    by_contra hcon0
    have hcon : ∀ y ∈ Finset.range (Qs m (Qm m)),
        ∃ n ∈ Finset.range (Qm m + 1), Bad a m n (y % Qs m n) := by
      intro y hy
      by_contra h
      exact hcon0 ⟨y, hy, fun n hn hb => h ⟨n, hn, hb⟩⟩
    have h1 : ∀ y ∈ Finset.range (Qs m (Qm m)), Pm a m (Qm m) y ≤
        ∑ n ∈ Finset.range (Qm m + 1),
          Pm a m (Qm m) y * (if Bad a m n (y % Qs m n) then 1 else 0) := by
      intro y hy
      obtain ⟨n, hn, hb⟩ := hcon y hy
      have h := Finset.single_le_sum
        (f := fun n => Pm a m (Qm m) y * (if Bad a m n (y % Qs m n) then (1 : ℝ) else 0))
        (fun n _ => mul_nonneg (Pm_nonneg a m (Qm m) y) (by split_ifs <;> norm_num)) hn
      simp only [hb, ↓reduceIte, mul_one] at h
      exact h
    have h2 := Finset.sum_le_sum h1
    rw [Pm_total, Finset.sum_comm] at h2
    have h3 : ∀ n ∈ Finset.range (Qm m + 1), ∑ y ∈ Finset.range (Qs m (Qm m)),
        Pm a m (Qm m) y * (if Bad a m n (y % Qs m n) then (1 : ℝ) else 0) = badMass a m n := by
      intro n hn
      exact Pm_push a m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        (fun x => if Bad a m n x then (1 : ℝ) else 0)
    rw [Finset.sum_congr rfl h3] at h2
    linarith
  obtain ⟨y, _, hy⟩ := hex
  exact ⟨y, asm_uncov a m hm1 y hy⟩

-- @@ P3
theorem part3 : (by
  classical
  exact (∃ M₀ : ℕ, 2 ≤ M₀ ∧ (∀ (k : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ), (∀ i, 1 < m i) → Function.Injective m → (∀ n : ℤ, ∃ i : Fin k, (m i : ℤ) ∣ (n - a i)) → ∃ i : Fin k, m i ≤ M₀) ∧ (∀ (k : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ), (∀ i, M₀ ≤ m i) → Function.Injective m → let Q : ℕ := Finset.univ.lcm m; 0 < ((Finset.range Q).filter (fun n : ℕ => ∀ i : Fin k, ¬ ((m i : ℤ) ∣ ((n : ℤ) - a i)))).card))) := by
  obtain ⟨M, hM2, hM⟩ := hough_core
  refine ⟨M, hM2, ?_, ?_⟩
  · intro k a m _ hinj hcov
    by_contra hcon
    have hlt : ∀ i, M < m i := fun i => lt_of_not_ge (fun hle => hcon ⟨i, hle⟩)
    obtain ⟨y, hy⟩ := hM k a m (fun i => (hlt i).le) hinj
    obtain ⟨i, hi⟩ := hcov (y : ℤ)
    exact hy i hi
  · intro k a m hm hinj Q
    obtain ⟨y, hy⟩ := hM k a m hm hinj
    have hQpos : 0 < Q := by
      apply Nat.pos_of_ne_zero
      intro h0
      have h1 : (Finset.univ : Finset (Fin k)).lcm m = 0 := h0
      rw [Finset.lcm_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      have := hm i
      omega
    apply Finset.card_pos.mpr
    refine ⟨y % Q, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt y hQpos), ?_⟩
    intro i hdiv
    apply hy i
    have hQ : (m i : ℤ) ∣ (Q : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_univ i))
    have h2 : ((y % Q : ℕ) : ℤ) + (Q : ℤ) * ((y / Q : ℕ) : ℤ) = (y : ℤ) := by
      exact_mod_cast Nat.mod_add_div y Q
    have key : (y : ℤ) - a i = (((y % Q : ℕ) : ℤ) - a i) + (Q : ℤ) * ((y / Q : ℕ) : ℤ) := by
      linarith
    rw [key]
    exact dvd_add hdiv (Dvd.dvd.mul_right hQ _)

-- @@ end
end CHD

end

theorem Conjectures.Goldbach.CoveringHoughDistortionAndLocalLemma : (by
  classical
  exact ((∀ (ι Ω : Type) [Fintype ι] [Fintype Ω] [Nonempty Ω] (E : ι → Finset Ω) (G : ι → Finset ι) (x : ι → ℝ), (∀ i, 0 ≤ x i ∧ x i < 1) → (∀ i : ι, ∀ S : Finset ι, (∀ j ∈ S, j ≠ i ∧ j ∉ G i) → (((Finset.univ.filter (fun ω : Ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j)).card : ℝ) / (Fintype.card Ω : ℝ)) = (((E i).card : ℝ) / (Fintype.card Ω : ℝ)) * (((Finset.univ.filter (fun ω : Ω => ∀ j ∈ S, ω ∉ E j)).card : ℝ) / (Fintype.card Ω : ℝ))) → (∀ i : ι, ((E i).card : ℝ) / (Fintype.card Ω : ℝ) ≤ x i * ∏ j ∈ G i, (1 - x j)) → ∏ i : ι, (1 - x i) ≤ (((Finset.univ.filter (fun ω : Ω => ∀ i : ι, ω ∉ E i)).card : ℝ) / (Fintype.card Ω : ℝ)) ∧ 0 < (Finset.univ.filter (fun ω : Ω => ∀ i : ι, ω ∉ E i)).card) ∧ (∀ (Ω : Type) [Fintype Ω] (μ f : Ω → ℝ) (B : Finset Ω), (∀ ω, 0 ≤ μ ω) → (∑ ω : Ω, μ ω = 1) → (∀ ω, 0 ≤ f ω) → (∑ ω : Ω, μ ω * f ω = 1) → let μB : ℝ := ∑ ω ∈ B, μ ω; μB < 1 → (∑ ω ∈ Finset.univ \ B, (μ ω / (1 - μB)) * (f ω) ^ 2 ≤ (1 / (1 - μB)) * ∑ ω : Ω, μ ω * (f ω) ^ 2) ∧ (∑ ω ∈ B, μ ω * f ω ≤ Real.sqrt (μB * ∑ ω : Ω, μ ω * (f ω) ^ 2))) ∧ (∃ M₀ : ℕ, 2 ≤ M₀ ∧ (∀ (k : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ), (∀ i, 1 < m i) → Function.Injective m → (∀ n : ℤ, ∃ i : Fin k, (m i : ℤ) ∣ (n - a i)) → ∃ i : Fin k, m i ≤ M₀) ∧ (∀ (k : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ), (∀ i, M₀ ≤ m i) → Function.Injective m → let Q : ℕ := Finset.univ.lcm m; 0 < ((Finset.range Q).filter (fun n : ℕ => ∀ i : Fin k, ¬ ((m i : ℤ) ∣ ((n : ℤ) - a i)))).card)))) := by
  classical
  exact ⟨CHD.part1, CHD.part2, CHD.part3⟩
