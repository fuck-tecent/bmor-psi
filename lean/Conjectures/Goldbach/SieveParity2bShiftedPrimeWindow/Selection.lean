import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Ramare

/- Allocate each ordered factorization to the first coordinate meeting at
   least K of the spaced blocks, and the first K blocks it meets. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ShiftedPrimeWindow

variable {k H K u : ℕ} {ε : ℝ} {J J' J₀ : Finset ℕ}

def owners (k K : ℕ) (J' : Finset ℕ) :=
  (univ : Finset (Fin k)) ×ˢ J'.powersetCard K

def allocated (B : Fin k → Finset ℕ) (ε : ℝ) (H K : ℕ)
    (J' : Finset ℕ) (z : Fin k × Finset ℕ) (j : Fin k) : Finset ℕ :=
  (B j).filter fun x =>
    (j = z.1 → picked ε H K J' z.2 x) ∧ (j < z.1 → (B_hit ε H J' x).card < K)

lemma allocated_pos {B : Fin k → Finset ℕ} (hB : Positive B)
    (ε : ℝ) (H K : ℕ) (J' : Finset ℕ) (z : Fin k × Finset ℕ) :
    Positive (allocated B ε H K J' z) :=
  fun j _ hx => hB j _ (mem_filter.mp hx).1

lemma mem_allocated {B : Fin k → Finset ℕ} {z : Fin k × Finset ℕ} {m : Fin k → ℕ} :
    m ∈ choices (allocated B ε H K J' z) ↔
      m ∈ choices B ∧ picked ε H K J' z.2 (m z.1) ∧
      ∀ j < z.1, (B_hit ε H J' (m j)).card < K := by
  constructor
  · intro h
    have h' := mem_choices.mp h
    exact ⟨mem_choices.mpr fun i => (mem_filter.mp (h' i)).1,
      (mem_filter.mp (h' z.1)).2.1 rfl, fun j hj => (mem_filter.mp (h' j)).2.2 hj⟩
  · rintro ⟨hm,hpick,hlt⟩
    refine mem_choices.mpr fun i => mem_filter.mpr ⟨mem_choices.mp hm _, ?_, hlt i⟩
    rintro rfl
    exact hpick

lemma has_owner (hk : 1 ≤ k) (m : Fin k → ℕ)
    (hpat : patBlock ε H J (valT m)) (hsub : J' ⊆ J) (hcard : J'.card = k * K) :
    ∃ i, K ≤ (B_hit ε H J' (m i)).card := by
  have hcover : J' ⊆ univ.biUnion (fun i => B_hit ε H J' (m i)) := by
    intro j hj
    obtain ⟨p,hp,hpH,hlo,hhi,hpd⟩ := hitBlock_of_patBlock hpat (hsub hj)
    obtain ⟨i,hi,hpi⟩ := prime_dvd_finset_prod hp univ m hpd
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,p,hp,hpH,hlo,hhi,hpi⟩⟩
  by_contra! hn
  have huniv : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have hlt : (∑ i, (B_hit ε H J' (m i)).card) < ∑ _ : Fin k, K :=
    sum_lt_sum_of_nonempty huniv (fun i _ => hn i)
  have hle := (card_le_card hcover).trans card_biUnion_le
  exact (not_lt_of_ge hle) (by simpa [hcard] using hlt)

lemma owner_unique (hk : 1 ≤ k) (B : Fin k → Finset ℕ) (m : Fin k → ℕ) (hm : m ∈ choices B)
    (hpat : patBlock ε H J (valT m)) (hsub : J' ⊆ J) (hcard : J'.card = k * K) :
    ∃ z ∈ owners k K J', m ∈ choices (allocated B ε H K J' z) ∧
      ∀ y ∈ owners k K J', m ∈ choices (allocated B ε H K J' y) → y = z := by
  let A := fun i => B_hit ε H J' (m i)
  let S := univ.filter fun i => K ≤ (A i).card
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := has_owner hk m hpat hsub hcard
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := S.min' hs
  have hi : K ≤ (A i).card := (mem_filter.mp (min'_mem S hs)).2
  have hfirst : ∀ j < i, (A j).card < K := by
    intro j hj
    exact lt_of_not_ge fun he => hj.not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ _,he⟩))
  refine ⟨(i,smallestK K (A i)), mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr ⟨?_,?_⟩⟩,
    mem_allocated.mpr ⟨hm,rfl,hfirst⟩,?_⟩
  · exact (smallestK_subset _ _).trans (B_hit_subset _ _ _ _)
  · exact smallestK_card _ _ hi
  · rintro ⟨j,T⟩ hy hmy
    obtain ⟨_,hT⟩ := mem_powersetCard.mp (mem_product.mp hy).2
    obtain ⟨_,hp,hlt⟩ := mem_allocated.mp hmy
    change smallestK K (A j) = T at hp
    have hj : K ≤ (A j).card := by
      have hle := card_le_card (smallestK_subset K (A j))
      rw [hp,hT] at hle
      exact hle
    have he : i = j := le_antisymm (min'_le S j (mem_filter.mpr ⟨mem_univ _, hj⟩))
      (le_of_not_gt fun hij => hi.not_gt (hlt i hij))
    subst j
    rw [hp]

lemma split_coeff (hk : 1 ≤ k) (B : Fin k → Finset ℕ)
    (hpat : patBlock ε H J u) (hsub : J' ⊆ J) (hcard : J'.card = k * K) :
    coeff B u = ∑ z ∈ owners k K J', coeff (allocated B ε H K J' z) u := by
  have hset : ∀ z : Fin k × Finset ℕ,
      fibre (allocated B ε H K J' z) u =
        (fibre B u).filter (fun m => m ∈ choices (allocated B ε H K J' z)) := by
    intro z
    ext m
    simp only [mem_fibre, mem_filter, mem_allocated]
    tauto
  unfold coeff
  simp_rw [hset, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hmb,hv⟩ := mem_fibre.mp hm
  obtain ⟨z,hz,hmz,hunique⟩ := owner_unique hk B m hmb (hv.symm ▸ hpat) hsub hcard
  rw [sum_eq_single_of_mem z hz]
  · rw [ite_eq_left hmz]
  · intro y hy hne
    exact ite_eq_right (fun hmy => hne (hunique y hy hmy))

def cutAt (x Δ : ℝ) (U d : ℕ) : Prop :=
  x * (d : ℝ) ≤ (U : ℝ) ∧ (U : ℝ) ≤ x * Δ * (d : ℝ)

def gated (x Δ : ℝ) (U : ℕ) (c : ℕ → ℝ) (d : ℕ) : ℝ :=
  if cutAt x Δ U d then c d else 0

lemma abs_gated {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ (tauK k d : ℝ)) (x Δ : ℝ) (U d : ℕ) :
    |gated x Δ U c d| ≤ (tauK k d : ℝ) := by
  unfold gated
  split
  · exact hc d
  · simp

lemma cutAt_divisor {x Δ : ℝ} {d : ℕ} (hu : u ≤ H) (hd : d ∈ u.divisors) :
    u / d ∈ window H x Δ ↔ cutAt x Δ u d := by
  have hd0 := Nat.pos_of_mem_divisors hd
  have hu0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have hdu := Nat.dvd_of_mem_divisors hd
  have hq := Nat.div_pos (Nat.le_of_dvd hu0 hdu) hd0
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd0
  have he : ((u / d : ℕ) : ℝ) * (d : ℝ) = (u : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdu
  rw [mem_window, cutAt, and_iff_right (show 1 ≤ u / d ∧ u / d ≤ H from
    ⟨hq,(Nat.div_le_self _ _).trans hu⟩)]
  conv_rhs => rw [← he, mul_le_mul_iff_left₀ hd', mul_le_mul_iff_left₀ hd']

lemma coeff_allocated (Y : Fin (k+1) → ℝ) (Δ : ℝ) (z : Fin (k+1) × Finset ℕ)
    (ε : ℝ) (K : ℕ) (J' : Finset ℕ) (hu : u ≤ H) :
    let B := allocated (windows H Y Δ) ε H K J' z
    coeff B u = frozen ε H K J' z.2
      (gated (Y z.1) Δ u (coeff (others B z.1))) u := by
  intro B
  have hB : Positive B := allocated_pos (windows_pos _ _ _) _ _ _ _ _
  rw [coeff_at B hB z.1 u, frozen]
  refine sum_congr rfl fun d hd => ?_
  have hmem : u / d ∈ B z.1 ↔ cutAt (Y z.1) Δ u d ∧ picked ε H K J' z.2 (u / d) := by
    simp only [B, allocated, windows, mem_filter, cutAt_divisor hu hd,
      true_implies, lt_self_iff_false, false_implies, and_true]
  rw [atom, gated]
  by_cases hp : picked ε H K J' z.2 (u / d) <;> by_cases hc : cutAt (Y z.1) Δ u d <;>
    simp [hmem,hp,hc]

end ShiftedPrimeWindow
