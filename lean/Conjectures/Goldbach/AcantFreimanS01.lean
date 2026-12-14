import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

namespace AcantFreimanS01Proof

private lemma strictMono_eq_of_image_eq {n : ℕ} {u v : Fin n → ℤ}
    (hu : StrictMono u) (hv : StrictMono v)
    (himg : Finset.univ.image u = Finset.univ.image v) : u = v := by
  have hle : ∀ t : Fin n, u t ≤ v t := by
    intro t
    by_contra hlt
    push Not at hlt
    have hcard_lt : (Finset.univ.filter (fun s : Fin n => s.val ≤ t.val)).card ≤
        (Finset.univ.filter (fun s : Fin n => s.val < t.val)).card := by
      have hsub : (Finset.univ.filter (fun s : Fin n => s.val ≤ t.val)).image v ⊆
          (Finset.univ.filter (fun s : Fin n => s.val < t.val)).image u := by
        intro z hz
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
        have hst : s ≤ t := Fin.le_def.mpr (Finset.mem_filter.mp hs).2
        have hvs_lt : v s < u t := lt_of_le_of_lt (hv.monotone hst) hlt
        have hmem_u : v s ∈ Finset.univ.image u := himg ▸ Finset.mem_image_of_mem v (Finset.mem_univ s)
        obtain ⟨r, _, hru⟩ := Finset.mem_image.mp hmem_u
        have hrt : r < t := by
          by_contra hge
          push Not at hge
          exact not_lt_of_ge (hu.monotone hge) (hru.symm ▸ hvs_lt)
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrt⟩, hru⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hv.injective,
        Finset.card_image_of_injective _ hu.injective] at h1
      exact h1
    have hstrict : (Finset.univ.filter (fun s : Fin n => s.val < t.val)).card <
        (Finset.univ.filter (fun s : Fin n => s.val ≤ t.val)).card := by
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro s hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_of_lt (Finset.mem_filter.mp hs).2⟩
      · intro hsub
        have ht_in : t ∈ Finset.univ.filter (fun s : Fin n => s.val ≤ t.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_refl _⟩
        exact lt_irrefl t.val (Finset.mem_filter.mp (hsub ht_in)).2
    exact not_lt_of_ge hcard_lt hstrict
  have hge : ∀ t : Fin n, v t ≤ u t := by
    intro t
    by_contra hlt
    push Not at hlt
    have hcard_lt : (Finset.univ.filter (fun s : Fin n => s.val ≤ t.val)).card ≤
        (Finset.univ.filter (fun s : Fin n => s.val < t.val)).card := by
      have hsub : (Finset.univ.filter (fun s : Fin n => s.val ≤ t.val)).image u ⊆
          (Finset.univ.filter (fun s : Fin n => s.val < t.val)).image v := by
        intro z hz
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
        have hst : s ≤ t := Fin.le_def.mpr (Finset.mem_filter.mp hs).2
        have hus_lt : u s < v t := lt_of_le_of_lt (hu.monotone hst) hlt
        have hmem_v : u s ∈ Finset.univ.image v := himg.symm ▸ Finset.mem_image_of_mem u (Finset.mem_univ s)
        obtain ⟨r, _, hrv⟩ := Finset.mem_image.mp hmem_v
        have hrt : r < t := by
          by_contra hge'
          push Not at hge'
          exact not_lt_of_ge (hv.monotone hge') (hrv.symm ▸ hus_lt)
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrt⟩, hrv⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hu.injective,
        Finset.card_image_of_injective _ hv.injective] at h1
      exact h1
    have hstrict : (Finset.univ.filter (fun s : Fin n => s.val < t.val)).card <
        (Finset.univ.filter (fun s : Fin n => s.val ≤ t.val)).card := by
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro s hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_of_lt (Finset.mem_filter.mp hs).2⟩
      · intro hsub
        have ht_in : t ∈ Finset.univ.filter (fun s : Fin n => s.val ≤ t.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_refl _⟩
        exact lt_irrefl t.val (Finset.mem_filter.mp (hsub ht_in)).2
    exact not_lt_of_ge hcard_lt hstrict
  funext t
  exact le_antisymm (hle t) (hge t)

private lemma freiman_s01_core (A : Finset ℤ) (hk2 : 2 ≤ A.card)
    (hcard : ((A ×ˢ A).image (fun x : ℤ × ℤ => x.1 + x.2)).card = 2 * A.card - 1) :
    ∃ a d : ℤ, d ≠ 0 ∧ A = (Finset.range A.card).image (fun i : ℕ => a + (i : ℤ) * d) := by
  set k := A.card with hk_def
  obtain ⟨a, ha_mono, ha_mem⟩ : ∃ a : Fin k → ℤ, StrictMono a ∧ ∀ i, a i ∈ A :=
    ⟨fun i => A.orderEmbOfFin rfl i, (A.orderEmbOfFin rfl).strictMono, Finset.orderEmbOfFin_mem A rfl⟩
  have hA_eq_img : A = Finset.univ.image a := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact ha_mem i
    · rw [Finset.card_image_of_injective _ ha_mono.injective, Finset.card_univ, Fintype.card_fin]
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let ik : Fin k := ⟨k - 1, by omega⟩
  let u : Fin (2 * k - 1) → ℤ := fun t =>
    if h : t.val < k then a i0 + a ⟨t.val, h⟩
    else a ⟨t.val - (k - 1), by omega⟩ + a ik
  let v : Fin (2 * k - 1) → ℤ := fun t =>
    if h0 : t.val = 0 then a i0 + a i0
    else if h1 : t.val ≤ k then a i1 + a ⟨t.val - 1, by omega⟩
    else a ⟨t.val - (k - 1), by omega⟩ + a ik
  have hu_mono : StrictMono u := by
    intro s t hst
    have hlt : s.val < t.val := hst
    dsimp only [u]
    by_cases hs : s.val < k <;> by_cases ht : t.val < k <;> simp only [hs, ht, dite_true, dite_false]
    · exact add_lt_add_of_le_of_lt (le_refl _) (ha_mono (Fin.mk_lt_mk.mpr hlt))
    · have h1 : a i0 + a ⟨s.val, hs⟩ ≤ a i0 + a ik := add_le_add (le_refl _) (ha_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
      have h2 : a i0 + a ik < a ⟨t.val - (k - 1), by omega⟩ + a ik := add_lt_add_of_lt_of_le (ha_mono (Fin.mk_lt_mk.mpr (by omega))) (le_refl _)
      exact lt_of_le_of_lt h1 h2
    · omega
    · exact add_lt_add_of_lt_of_le (ha_mono (Fin.mk_lt_mk.mpr (by omega))) (le_refl _)
  have hv_mono : StrictMono v := by
    intro s t hst
    have hlt : s.val < t.val := hst
    dsimp only [v]
    by_cases hs0 : s.val = 0
    · simp only [hs0, dite_true, show ¬ t.val = 0 by omega, dite_false]
      by_cases ht1 : t.val ≤ k
      · simp only [ht1, dite_true]
        have h1 : a i0 + a i0 < a i1 + a i0 := add_lt_add_of_lt_of_le (ha_mono (Fin.mk_lt_mk.mpr (by omega))) (le_refl _)
        have h2 : a i1 + a i0 ≤ a i1 + a ⟨t.val - 1, by omega⟩ := add_le_add (le_refl _) (ha_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
        exact lt_of_lt_of_le h1 h2
      · simp only [ht1, dite_false]
        exact add_lt_add (ha_mono (Fin.mk_lt_mk.mpr (by omega))) (ha_mono (Fin.mk_lt_mk.mpr (by omega)))
    · simp only [hs0, show ¬ t.val = 0 by omega, dite_false]
      by_cases hs1 : s.val ≤ k <;> by_cases ht1 : t.val ≤ k <;> simp only [hs1, ht1, dite_true, dite_false]
      · exact add_lt_add_of_le_of_lt (le_refl _) (ha_mono (Fin.mk_lt_mk.mpr (by omega)))
      · have h1 : a i1 + a ⟨s.val - 1, by omega⟩ ≤ a i1 + a ik := add_le_add (le_refl _) (ha_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
        have h2 : a i1 + a ik < a ⟨t.val - (k - 1), by omega⟩ + a ik := add_lt_add_of_lt_of_le (ha_mono (Fin.mk_lt_mk.mpr (by omega))) (le_refl _)
        exact lt_of_le_of_lt h1 h2
      · omega
      · exact add_lt_add_of_lt_of_le (ha_mono (Fin.mk_lt_mk.mpr (by omega))) (le_refl _)
  let S := (A ×ˢ A).image (fun x : ℤ × ℤ => x.1 + x.2)
  have hu_sub : Finset.univ.image u ⊆ S := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    dsimp only [u]
    by_cases ht : t.val < k <;> simp only [ht, dite_true, dite_false]
    · exact Finset.mem_image.mpr ⟨(a i0, a ⟨t.val, ht⟩),
        Finset.mem_product.mpr ⟨ha_mem _, ha_mem _⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(a ⟨t.val - (k - 1), by omega⟩, a ik),
        Finset.mem_product.mpr ⟨ha_mem _, ha_mem _⟩, rfl⟩
  have hv_sub : Finset.univ.image v ⊆ S := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    dsimp only [v]
    by_cases h0 : t.val = 0
    · simp only [h0, dite_true]
      exact Finset.mem_image.mpr ⟨(a i0, a i0), Finset.mem_product.mpr ⟨ha_mem _, ha_mem _⟩, rfl⟩
    · simp only [h0, dite_false]
      by_cases h1 : t.val ≤ k <;> simp only [h1, dite_true, dite_false]
      · exact Finset.mem_image.mpr ⟨(a i1, a ⟨t.val - 1, by omega⟩),
          Finset.mem_product.mpr ⟨ha_mem _, ha_mem _⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(a ⟨t.val - (k - 1), by omega⟩, a ik),
          Finset.mem_product.mpr ⟨ha_mem _, ha_mem _⟩, rfl⟩
  have hu_eq_S : Finset.univ.image u = S :=
    Finset.eq_of_subset_of_card_le hu_sub (by
      rw [hcard, Finset.card_image_of_injective _ hu_mono.injective, Finset.card_univ,
        Fintype.card_fin])
  have hv_eq_S : Finset.univ.image v = S :=
    Finset.eq_of_subset_of_card_le hv_sub (by
      rw [hcard, Finset.card_image_of_injective _ hv_mono.injective, Finset.card_univ,
        Fintype.card_fin])
  have huv : u = v := strictMono_eq_of_image_eq hu_mono hv_mono (hu_eq_S.trans hv_eq_S.symm)
  let d : ℤ := a i1 - a i0
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (ne_of_gt (ha_mono (Fin.mk_lt_mk.mpr (by omega))))
  have ha_step : ∀ j : ℕ, ∀ hj : j < k, a ⟨j, hj⟩ = a i0 + (j : ℤ) * d := by
    intro j
    induction j with
    | zero =>
      intro hj
      simp [i0]
    | succ j ih =>
      intro hj
      have hj_lt : j < k := by omega
      have ht_eq := congrFun huv ⟨j + 1, by omega⟩
      simp only [u, v, show j + 1 < k from hj, show ¬ j + 1 = 0 by omega,
        show j + 1 ≤ k by omega, dite_true, dite_false, Nat.add_sub_cancel] at ht_eq
      have hih := ih hj_lt
      calc a ⟨j + 1, hj⟩ = (a i0 + a ⟨j + 1, hj⟩) - a i0 := by ring
        _ = (a i1 + a ⟨j, hj_lt⟩) - a i0 := by rw [ht_eq]
        _ = a ⟨j, hj_lt⟩ + d := by simp only [d]; ring
        _ = (a i0 + (j : ℤ) * d) + d := by rw [hih]
        _ = a i0 + ((j + 1 : ℕ) : ℤ) * d := by push_cast; ring
  refine ⟨a i0, d, hd_ne, ?_⟩
  rw [hA_eq_img]
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨⟨j, hj⟩, rfl⟩
    exact ⟨j, hj, (ha_step j hj).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, ha_step j hj⟩

private lemma freiman_s01_of_decidable (dec : DecidableEq ℤ) (A : Finset ℤ) (hk2 : 2 ≤ A.card)
    (hcard : (@Finset.image (ℤ × ℤ) ℤ dec (fun x : ℤ × ℤ => x.1 + x.2) (A ×ˢ A)).card = 2 * A.card - 1) :
    ∃ a d : ℤ, d ≠ 0 ∧ A = (Finset.range A.card).image (fun i : ℕ => a + (i : ℤ) * d) := by
  have hcard' : (@Finset.image (ℤ × ℤ) ℤ Int.instDecidableEq (fun x : ℤ × ℤ => x.1 + x.2) (A ×ˢ A)).card =
      2 * A.card - 1 := by
    convert hcard
  convert freiman_s01_core A hk2 hcard'

end AcantFreimanS01Proof

theorem Conjectures.Goldbach.AcantFreimanS01 : (by
  classical
  exact ∀ A : Finset ℤ, 2 ≤ A.card → ((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2))).card = 2*A.card-1 → ∃ a d : ℤ, d ≠ 0 ∧ A = (Finset.range A.card).image (fun i => a+(i:ℤ)*d)) := by
  classical
  intro A hk2 hcard
  obtain ⟨a, d, hd, hA⟩ := AcantFreimanS01Proof.freiman_s01_of_decidable _ A hk2 hcard
  have hrange : (Finset.range A.card).image (fun i => a + (i : ℤ) * d) =
      (Finset.range A.card).image (fun i : ℕ => a + (i : ℤ) * d) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_range, Bind.bind, Pure.pure, Finset.mem_sup,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(i : ℤ), ⟨i, hi, rfl⟩, rfl⟩
  refine ⟨a, d, hd, ?_⟩
  rw [hrange]
  convert hA
