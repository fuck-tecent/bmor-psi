import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

theorem Conjectures.Goldbach.R32SumfreeMaxEven : (by
    classical
    have mu : (n : ℕ) → [NeZero n] → ℕ := fun n _ =>
      (((Finset.univ : Finset (ZMod n)).powerset).filter
        (fun S : Finset (ZMod n) => ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)).sup Finset.card
    exact ∀ (n : ℕ) [NeZero n], 2 ≤ n → Even n → mu n = n / 2) := by
  classical
  intro mu n _ hn heven
  dsimp only [mu]
  apply le_antisymm
  · refine Finset.sup_le fun S hS => ?_
    rw [Finset.mem_filter] at hS
    have hsf := hS.2
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hdisj : Disjoint S (S.image (fun x => a + x)) := by
        rw [Finset.disjoint_left]
        intro x hx hximg
        rw [Finset.mem_image] at hximg
        rcases hximg with ⟨y, hy, rfl⟩
        exact hsf a ha y hy hx
      have hinj : Function.Injective (fun x : ZMod n => a + x) := add_right_injective a
      have hcard_img : (S.image (fun x => a + x)).card = S.card :=
        Finset.card_image_of_injective S hinj
      have hunion : (S ∪ S.image (fun x => a + x)).card ≤ Fintype.card (ZMod n) :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, hcard_img, ZMod.card] at hunion
      omega
  · let S : Finset (ZMod n) := Finset.univ.filter (fun x : ZMod n => x.val % 2 = 1)
    have hS_sf : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S := by
      intro x hx y hy hxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hxy
      have hval : (x + y).val = (x.val + y.val) % n := ZMod.val_add x y
      rcases heven with ⟨k, hk⟩
      have hmod : ((x.val + y.val) % n) % 2 = (x.val + y.val) % 2 := by
        have h2dvd : 2 ∣ n := ⟨k, by omega⟩
        exact Nat.mod_mod_of_dvd (x.val + y.val) h2dvd
      rw [hval, hmod] at hxy
      omega
    have hS_mem : S ∈ ((Finset.univ : Finset (ZMod n)).powerset).filter
        (fun S : Finset (ZMod n) => ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ S, hS_sf⟩
    have hle : S.card ≤ (((Finset.univ : Finset (ZMod n)).powerset).filter
        (fun S : Finset (ZMod n) => ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)).sup Finset.card :=
      Finset.le_sup (f := Finset.card) hS_mem
    have hScard : S.card = n / 2 := by
      rcases heven with ⟨k, hk⟩
      have hcard_fin : (Finset.univ : Finset (Fin k)).card = k := Finset.card_fin k
      have heq : (Finset.univ : Finset (Fin k)).card = S.card := by
        refine Finset.card_nbij (fun i : Fin k => ((2 * (i : ℕ) + 1 : ℕ) : ZMod n)) ?_ ?_ ?_
        · intro i _
          have hlt : 2 * (i : ℕ) + 1 < n := by omega
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ZMod.val_natCast_of_lt hlt]
          omega
        · intro i _ j _ hij
          have hlti : 2 * (i : ℕ) + 1 < n := by omega
          have hltj : 2 * (j : ℕ) + 1 < n := by omega
          have hv := congr_arg ZMod.val hij
          rw [ZMod.val_natCast_of_lt hlti, ZMod.val_natCast_of_lt hltj] at hv
          exact Fin.ext (by omega)
        · intro x hx
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxlt : x.val < n := ZMod.val_lt x
          refine ⟨⟨x.val / 2, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          have heqv : 2 * (x.val / 2) + 1 = x.val := by omega
          dsimp only
          rw [heqv, ZMod.natCast_zmod_val]
      omega
    omega
