import Mathlib

namespace SGrid
open Finset
private abbrev I := Fin 11

private def thin (key : ℕ → I → ℤ) (C : Finset ℕ) :=
  C.filter (fun j => ∀ t ∈ C, key t = key j → j ≤ t)

private lemma representative (key : ℕ → I → ℤ) {C : Finset ℕ} {j : ℕ} (hj : j ∈ C) :
    ∃ r ∈ thin key C, key r = key j := by
  let F := C.filter fun r => key r = key j
  have ne : F.Nonempty := ⟨j, mem_filter.mpr ⟨hj, rfl⟩⟩
  have hr := mem_filter.mp (min'_mem F ne)
  refine ⟨F.min' ne, mem_filter.mpr ⟨hr.1, ?_⟩, hr.2⟩
  intro t ht eq
  exact min'_le _ _ (mem_filter.mpr ⟨ht, eq.trans hr.2⟩)

private lemma thin_card (key : ℕ → I → ℤ) (M : ℕ)
    (hk : ∀ j i, 0 ≤ key j i ∧ key j i < (M:ℤ)) (C : Finset ℕ) :
    (thin key C).card ≤ M ^ 11 := by
  let F : ℕ → I → Fin M := fun j i => ⟨(key j i).toNat, by
    obtain ⟨a,b⟩ := hk j i
    omega⟩
  have hc : (thin key C).card ≤ (univ : Finset (I → Fin M)).card := by
    refine card_le_card_of_injOn F (fun j _ => mem_univ _) ?_
    intro j hj t ht e
    have eq : key j = key t := by
      funext i
      have h : (key j i).toNat = (key t i).toNat := congrArg Fin.val (congrFun e i)
      have := (hk j i).1
      have := (hk t i).1
      omega
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    obtain ⟨ht, ht'⟩ := mem_filter.mp ht
    exact le_antisymm (hj' t ht eq.symm) (ht' j hj eq)
  simpa [I, Fintype.card_fun] using hc

private def close (P : I → ℕ → ℚ) (M k j r : ℕ) : Prop :=
  ∀ i, ∃ z : ℤ, |(M:ℚ) * (P i r - P i j - z)| ≤ k

private lemma liftMod {h M k j r : ℕ} {a : I → ℕ} {φ : I → ℚ}
    (hh : 0 < h)
    (hr : close (fun i t => φ i + (t:ℚ) * a i / h) M k j r) (d : ℕ) :
    close (fun i t => φ i + (t:ℚ) * a i / h) M k (j+d) ((r+d) % h) := by
  intro i
  obtain ⟨z,hz⟩ := hr i
  refine ⟨z - (((r+d)/h * a i : ℕ) : ℤ), ?_⟩
  have e : (((r+d) % h : ℕ):ℚ) = (r:ℚ) + d - h * (((r+d)/h : ℕ):ℚ) := by
    have q := congrArg (Nat.cast : ℕ → ℚ) (Nat.mod_add_div (r+d) h)
    push_cast at q
    linarith
  dsimp only at hz ⊢
  rw [e]
  generalize (r+d)/h = q at *
  push_cast
  convert hz using 3
  field_simp; ring

private lemma shrink {P : I → ℕ → ℚ} {M k j r t : ℕ}
    (hr : close P M k j r)
    (ht : ∀ i, ⌊(M:ℚ) * Int.fract (P i t)⌋ = ⌊(M:ℚ) * Int.fract (P i r)⌋) :
    close P M (k+1) j t := by
  intro i
  obtain ⟨z,hz⟩ := hr i
  refine ⟨z + ⌊P i t⌋ - ⌊P i r⌋, ?_⟩
  have a := Int.floor_le ((M:ℚ) * Int.fract (P i t))
  have b := Int.lt_floor_add_one ((M:ℚ) * Int.fract (P i t))
  rw [ht i] at a b
  have c := Int.floor_le ((M:ℚ) * Int.fract (P i r))
  have d := Int.lt_floor_add_one ((M:ℚ) * Int.fract (P i r))
  have s : |(M:ℚ) * (Int.fract (P i t) - Int.fract (P i r))| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  push_cast
  rw [show (M:ℚ) * (P i t - P i j - (z + (⌊P i t⌋:ℚ) - ⌊P i r⌋)) =
    M * (P i r - P i j - z) + M * (Int.fract (P i t) - Int.fract (P i r)) by
      unfold Int.fract; ring]
  exact (abs_add_le _ _).trans (add_le_add hz s)


theorem grid : (by
  classical
  exact ∀ (h : ℕ) (a : Fin 11 → ℕ) (φ : Fin 11 → ℚ),
    0 < h →
    let x : Fin 11 → ℕ → ℚ := fun i j =>
      Int.fract (φ i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
    let b := Nat.log 2 (h - 1) + 1
    let M := 2000000 * b
    let key : ℕ → Fin 11 → ℤ := fun j i => ⌊(M : ℚ) * x i j⌋
    let R : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) {0}
      (fun k A =>
        let C := A ∪ A.image (fun j => (j + 2 ^ k) % h)
        C.filter (fun j => ∀ t ∈ C, key t = key j → j ≤ t))
    h < 125000 * ((Finset.range h).filter (fun j =>
      ∀ i : Fin 11, (50001 : ℚ) / 1000000 < x i j ∧
        x i j < (949999 : ℚ) / 1000000)).card →
    (∀ k ≤ b, (R k).card ≤ M ^ 11 ∧ R k ⊆ Finset.range h) ∧
    ∃ j ∈ R b, ∀ i : Fin 11, (1 : ℚ) / 20 < x i j ∧ x i j < (19 : ℚ) / 20) := by

  classical
  intro h a φ hh x b M key R hg
  let P : I → ℕ → ℚ := fun i t => φ i + (t:ℚ) * a i / h
  have hb : 0 < b := Nat.succ_pos _
  have hm : 0 < M := Nat.mul_pos (by decide) hb
  have hm' : (0:ℚ) < M := by exact_mod_cast hm
  have bound : ∀ j i, 0 ≤ key j i ∧ key j i < (M:ℤ) := by
    intro j i
    change 0 ≤ ⌊(M:ℚ) * Int.fract (P i j)⌋ ∧ ⌊(M:ℚ) * Int.fract (P i j)⌋ < (M:ℤ)
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg hm'.le (Int.fract_nonneg _)), ?_⟩
    apply Int.floor_lt.mpr
    push_cast
    exact mul_lt_of_lt_one_right hm' (Int.fract_lt_one _)
  let C := fun k => R k ∪ (R k).image (fun j => (j + 2 ^ k) % h)
  have step (k : ℕ) : R (k+1) = thin key (C k) := rfl
  constructor
  · intro k hk
    induction k with
    | zero =>
      change ({0} : Finset ℕ).card ≤ M ^ 11 ∧ ({0} : Finset ℕ) ⊆ range h
      rw [card_singleton, singleton_subset_iff, mem_range]
      exact ⟨Nat.one_le_pow _ _ hm, hh⟩
    | succ k ih =>
      rw [step]
      refine ⟨thin_card key M bound _, ?_⟩
      intro j hj
      rcases mem_union.mp (mem_filter.mp hj).1 with a | b
      · exact (ih (by omega)).2 a
      · obtain ⟨t, _, rfl⟩ := mem_image.mp b
        exact mem_range.mpr (Nat.mod_lt _ hh)
  · have approx (k j : ℕ) (hj : j < 2^k) : ∃ r ∈ R k, close P M k j r := by
      induction k generalizing j with
      | zero =>
        have ej : j = 0 := by simpa using hj
        subst j
        refine ⟨0, mem_singleton_self _, fun i => ⟨0, by simp⟩⟩
      | succ k ih =>
        have inter : ∃ r ∈ C k, close P M k j r := by
          by_cases q : j < 2^k
          · obtain ⟨r, hR, hr⟩ := ih j q
            exact ⟨r, mem_union_left _ hR, hr⟩
          · rw [pow_succ] at hj
            obtain ⟨r, hR, hr⟩ := ih (j - 2^k) (by omega)
            refine ⟨(r + 2^k) % h, mem_union_right _ (mem_image_of_mem _ hR), ?_⟩
            have h' := liftMod (a := a) (φ := φ) hh hr (2^k)
            rw [Nat.sub_add_cancel (le_of_not_gt q)] at h'
            exact h'
        obtain ⟨r, hr, he⟩ := inter
        obtain ⟨t, ht, eq⟩ := representative key hr
        exact ⟨t, (step k).symm ▸ ht, shrink he (fun i => congrFun eq i)⟩
    obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hh.trans hg))
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    have pow : h - 1 < 2^b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    obtain ⟨r, hr, he⟩ := approx b j (by have := mem_range.mp hj; omega)
    refine ⟨r, hr, fun i => ?_⟩
    obtain ⟨z, hz⟩ := he i
    let e : ℚ := P i r - P i j - z
    have small : |e| ≤ 1/2000000 := by
      change |(M:ℚ) * e| ≤ (b:ℚ) at hz
      rw [abs_mul, abs_of_pos hm'] at hz
      apply le_of_mul_le_mul_left _ hm'
      refine hz.trans (le_of_eq ?_)
      unfold M
      push_cast
      ring
    have hjx : (50001:ℚ)/1000000 < Int.fract (P i j) ∧
        Int.fract (P i j) < (949999:ℚ)/1000000 := hj' i
    have hxr : 1/20 < Int.fract (P i j) + e ∧ Int.fract (P i j) + e < 19/20 := by
      rw [abs_le] at small
      constructor <;> linarith
    have eq : Int.fract (P i r) = Int.fract (P i j) + e := by
      have t : P i r = Int.fract (P i j) + e + ((⌊P i j⌋ + z : ℤ):ℚ) := by
        unfold e Int.fract
        push_cast
        ring
      rw [t, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    change 1/20 < Int.fract (P i r) ∧ Int.fract (P i r) < 19/20
    rwa [eq]

end SGrid
