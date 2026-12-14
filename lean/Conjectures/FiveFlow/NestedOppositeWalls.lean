import Mathlib

theorem Conjectures.FiveFlow.NestedOppositeWalls : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    (Closed t h → ∀ d f a S T, Private d f → a ≠ 0 → Wall d f a S → Wall d f (-a) T → S ⊆ T → Disjoint (Rim d S) (Rim d T) ∧ 10 ≤ (Rim d S ∪ Rim d T).card)) := by
  classical
  intro V E _ _ _ _ t h K BI Cut Closed Circ Private Rim Wall
    hclosed d f a S T ⟨hcirc, hfd⟩ ha hWS hWT hST
  have hdisj : Disjoint (Rim d S) (Rim d T) := by
    rw [Finset.disjoint_left]
    intro e heS heT
    have h1 := hWS.2.2 e heS
    have h2 := hWT.2.2 e heT
    have hcutT := (Finset.mem_filter.mp (Finset.mem_erase.mp heT).2).2
    have hcutS := (Finset.mem_filter.mp (Finset.mem_erase.mp heS).2).2
    by_cases htS : t e ∈ S
    · have htT : t e ∈ T := hST htS
      simp only [htS, htT, ite_true, neg_neg] at h1 h2
      have h2a : (2 : ZMod 5) * a = 0 := by
        dsimp only [K] at h1 h2
        have : -a = a := h1.symm.trans h2
        linear_combination -this
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have h2nz : (2 : ZMod 5) ≠ 0 := by decide +revert
      exact ha ((mul_eq_zero.mp h2a).resolve_left h2nz)
    · have hhS : h e ∈ S := by
        by_contra hnh
        exact hcutS ⟨fun ht' => absurd ht' htS, fun hh' => absurd hh' hnh⟩
      have hhT : h e ∈ T := hST hhS
      have htT : t e ∉ T := fun ht' => hcutT ⟨fun _ => hhT, fun _ => ht'⟩
      simp only [htS, htT, ite_false, neg_neg] at h1 h2
      have h2a : (2 : ZMod 5) * a = 0 := by
        dsimp only [K] at h1 h2
        have : -a = a := h1.symm.trans h2
        linear_combination -this
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have h2nz : (2 : ZMod 5) ≠ 0 := by decide +revert
      exact ha ((mul_eq_zero.mp h2a).resolve_left h2nz)
  have hrim_ge5 : ∀ (c : K) (U : Finset V), c ≠ 0 → Wall d f c U → 5 ≤ (Rim d U).card := by
    intro c U hc ⟨hhd, htd, hwallU⟩
    have hdCut : d ∈ Cut t h U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hiff => htd (hiff.mpr hhd)⟩
    have hsumU : ∑ v ∈ U, BI t h f v = 0 := Finset.sum_eq_zero fun v _ => hcirc v
    dsimp only [BI] at hsumU
    rw [Finset.sum_comm] at hsumU
    have hsplit : (∑ e : E, ∑ v ∈ U, ((if t e = v then f e else 0) - if h e = v then f e else 0)) =
        ∑ e ∈ Rim d U, (-c) := by
      have hterm : ∀ e : E,
          (∑ v ∈ U, ((if t e = v then f e else 0) - if h e = v then f e else 0)) =
            if e ∈ Rim d U then -c else 0 := by
        intro e
        have hsw : (∑ v ∈ U, ((if t e = v then f e else 0) - if h e = v then f e else 0)) =
            (if t e ∈ U then f e else 0) - if h e ∈ U then f e else 0 := by
          simp [Finset.sum_sub_distrib]
        rw [hsw]
        by_cases heR : e ∈ Rim d U
        · have heCut := (Finset.mem_erase.mp heR).2
          have hcut := (Finset.mem_filter.mp heCut).2
          have hw := hwallU e heR
          simp only [heR, ite_true]
          by_cases htU : t e ∈ U
          · have hhU : h e ∉ U := fun hh => hcut ⟨fun _ => hh, fun _ => htU⟩
            simp only [htU, hhU, ite_true, ite_false, sub_zero] at hw ⊢
            exact hw
          · have hhU : h e ∈ U := by
              by_contra hnh
              exact hcut ⟨fun ht' => absurd ht' htU, fun hh' => absurd hh' hnh⟩
            simp only [htU, hhU, ite_false, ite_true, zero_sub] at hw ⊢
            exact hw
        · simp only [heR, ite_false]
          by_cases hed : e = d
          · subst hed
            have hfz : f e = 0 := (hfd e).mpr rfl
            simp [hfz]
          · have hnotCut : e ∉ Cut t h U := fun hmem => heR (Finset.mem_erase.mpr ⟨hed, hmem⟩)
            have hiff : t e ∈ U ↔ h e ∈ U := by
              by_contra hnot
              exact hnotCut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
            by_cases htU : t e ∈ U
            · have hhU : h e ∈ U := hiff.mp htU
              simp [htU, hhU]
            · have hhU : h e ∉ U := fun hh => htU (hiff.mpr hh)
              simp [htU, hhU]
      rw [Finset.sum_congr rfl (fun e _ => hterm e)]
      simp [Finset.sum_ite_mem]
    rw [hsplit, Finset.sum_const, nsmul_eq_mul] at hsumU
    have hcard_zmod : ((Rim d U).card : ZMod 5) = 0 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      dsimp only [K] at hsumU hc
      have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
      exact (mul_eq_zero.mp hsumU).resolve_right hnc
    have hdvd : 5 ∣ (Rim d U).card := (ZMod.natCast_eq_zero_iff (Rim d U).card 5).mp hcard_zmod
    have hne0 : (Rim d U).card ≠ 0 := by
      intro h0
      have hcard1 : (Cut t h U).card = 1 := by
        rw [← Finset.insert_erase hdCut, Finset.card_insert_of_notMem (Finset.notMem_erase d _)]
        change (Rim d U).card + 1 = 1
        omega
      exact hclosed U hcard1
    obtain ⟨k, hk⟩ := hdvd
    omega
  have hS5 := hrim_ge5 a S ha hWS
  have hT5 := hrim_ge5 (-a) T (neg_ne_zero.mpr ha) hWT
  refine ⟨hdisj, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj]
  omega
