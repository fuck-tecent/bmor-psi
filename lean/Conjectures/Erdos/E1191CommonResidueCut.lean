import Mathlib

private theorem commonColumn (D : Finset (ℕ × ℕ)) (q c : ℕ) (hc : 2 ≤ c)
    (hD : ∀ z ∈ D, z.1 < c ∧ z.2 < q) :
    ∃ (i : ℕ) (A : Finset ℕ), i + 1 < c ∧ A ⊆ Finset.range q ∧
      D.card - q ≤ A.card * (c - 1) ∧
      ∀ r ∈ A, (i, r) ∈ D ∧ ∃ j : ℕ, i < j ∧ (j, r) ∈ D := by
  classical
  let E := D.filter fun z => ∃ w ∈ D, z.1 < w.1 ∧ z.2 = w.2
  have hlast : (D \ E).card ≤ q := by
    rw [← Finset.card_range q]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro z hz
      exact Finset.mem_range.mpr (hD z (Finset.mem_sdiff.mp hz).1).2
    · intro z hz w hw heq
      obtain ⟨hzD, hzE⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hwD, hwE⟩ := Finset.mem_sdiff.mp hw
      rcases lt_trichotomy z.1 w.1 with h | h | h
      · exact (hzE (Finset.mem_filter.mpr ⟨hzD, w, hwD, h, heq⟩)).elim
      · exact Prod.ext h heq
      · exact (hwE (Finset.mem_filter.mpr ⟨hwD, z, hzD, h, heq.symm⟩)).elim
  let row (i : ℕ) := E.filter fun z => z.1 = i
  have hsum : ∑ i ∈ Finset.range (c - 1), (row i).card = E.card := by
    unfold row
    rw [Finset.sum_card_fiberwise_eq_card_filter E _ Prod.fst]
    congr 1
    apply Finset.filter_true_of_mem
    intro z hz
    obtain ⟨_, w, hw, hlt, _⟩ := Finset.mem_filter.mp hz
    have := (hD w hw).1
    exact Finset.mem_range.mpr (by omega)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range (c - 1))
    (fun i => (row i).card) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hi' := Finset.mem_range.mp hi
  refine ⟨i, (row i).image Prod.snd, by omega, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr
      (hD z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).2
  · have hinj : Set.InjOn Prod.snd (↑(row i) : Set (ℕ × ℕ)) := by
      intro z hz w hw heq
      exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm) heq
    rw [Finset.card_image_of_injOn hinj]
    have hcard := Finset.card_sdiff_add_card_eq_card (show E ⊆ D from Finset.filter_subset _ _)
    calc
      D.card - q ≤ E.card := by omega
      _ = ∑ j ∈ Finset.range (c - 1), (row j).card := hsum.symm
      _ ≤ ∑ _j ∈ Finset.range (c - 1), (row i).card := Finset.sum_le_sum hmax
      _ = (row i).card * (c - 1) := by simp [Nat.mul_comm]
  · intro r hr
    obtain ⟨⟨j, s⟩, hz, hsr⟩ := Finset.mem_image.mp hr
    obtain ⟨hE, hji⟩ := Finset.mem_filter.mp hz
    obtain ⟨hD', ⟨k, t⟩, hkt, hjk, hst⟩ := Finset.mem_filter.mp hE
    change j = i at hji
    change s = r at hsr
    change s = t at hst
    subst j r t
    exact ⟨hD', k, hjk, hkt⟩

private theorem commonShift (T A : Finset ℕ) (q : ℕ) (hq : 0 < q) (hA : A ⊆ Finset.range q) :
    ∃ s : ℕ, T.card * A.card ≤ (T.filter (fun x => (x + s) % q ∈ A)).card * q := by
  classical
  let row (s : ℕ) := T.filter fun x => (x + s) % q ∈ A
  have hcount (x : ℕ) :
      A.card ≤ ((Finset.range q).filter (fun s => (x + s) % q ∈ A)).card := by
    refine Finset.card_le_card_of_surjOn (fun s => (x + s) % q) ?_
    intro r hr
    let s := (r + q - x % q) % q
    have hxr : x % q ≤ r + q := by have := Nat.mod_lt x hq; omega
    have he : (x + s) % q = r := by
      unfold s
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_of_le hxr, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (Finset.mem_range.mp (hA hr))
    exact ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), he.symm ▸ hr⟩, he⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image (Finset.range q)
    (fun s => (row s).card) ⟨0, Finset.mem_range.mpr hq⟩
  refine ⟨s, ?_⟩
  calc
    T.card * A.card = ∑ _x ∈ T, A.card := by simp
    _ ≤ ∑ x ∈ T, ((Finset.range q).filter (fun j => (x + j) % q ∈ A)).card :=
      Finset.sum_le_sum fun x _ => hcount x
    _ = ∑ j ∈ Finset.range q, (row j).card := by
      unfold row
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j ∈ Finset.range q, (row s).card := Finset.sum_le_sum hs
    _ = (row s).card * q := by simp [Nat.mul_comm]

theorem Conjectures.Erdos.E1191CommonResidueCut : (by
  classical
  exact ∀ (B T Q : Finset ℕ) (lo width cells : ℕ → ℕ),
    let right := fun (q k : ℕ) => lo q + k * width q
    let bins := fun q : ℕ =>
      ((B.filter (fun x => lo q < x ∧ x ≤ right q (cells q))).image
         (fun x => ((x - lo q - 1) / width q, x % q))).card
    (∀ q ∈ Q, 0 < q ∧ 0 < width q ∧ 2 ≤ cells q) →
    ∃ F : Finset ℕ, F ⊆ T ∧
      T.card * (∏ q ∈ Q, (bins q - q)) ≤
        F.card * (∏ q ∈ Q, (q * (cells q - 1))) ∧
      ∀ q ∈ Q, ∃ k : ℕ, 1 ≤ k ∧ k < cells q ∧
        ∀ x ∈ F, ∀ y ∈ F, x < y →
          ∃ a ∈ B, ∃ b ∈ B, lo q < a ∧ a ≤ right q k ∧
            right q k < b ∧ b ≤ right q (cells q) ∧
            (y - x) % q = (b - a) % q) := by
  classical
  intro B T Q lo width cells right bins hQ
  induction Q using Finset.induction_on with
  | empty => exact ⟨T, Finset.Subset.refl _, by simp, by simp⟩
  | @insert q Q hnew ih =>
    obtain ⟨hq, hw, hc⟩ := hQ q (Finset.mem_insert_self _ _)
    obtain ⟨U, hUT, hU, hprev⟩ := ih fun j hj => hQ j (Finset.mem_insert_of_mem hj)
    let D := ((B.filter (fun x => lo q < x ∧ x ≤ right q (cells q))).image
      (fun x => ((x - lo q - 1) / width q, x % q)))
    have hD : ∀ z ∈ D, z.1 < cells q ∧ z.2 < q := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨_, hla, hau⟩ := Finset.mem_filter.mp ha
      unfold right at hau
      exact ⟨(Nat.div_lt_iff_lt_mul hw).mpr (by omega), Nat.mod_lt _ hq⟩
    obtain ⟨i, A, hi, hA, hcard, he⟩ := commonColumn D q (cells q) hc hD
    obtain ⟨s, hs⟩ := commonShift U A q hq hA
    let F := U.filter fun x => (x + s) % q ∈ A
    have hFU : F ⊆ U := Finset.filter_subset _ _
    refine ⟨F, hFU.trans hUT, ?_, ?_⟩
    · have hsize : U.card * (bins q - q) ≤ F.card * (q * (cells q - 1)) := by
        calc
          U.card * (bins q - q) ≤ U.card * (A.card * (cells q - 1)) :=
            Nat.mul_le_mul_left _ hcard
          _ = U.card * A.card * (cells q - 1) := (Nat.mul_assoc ..).symm
          _ ≤ F.card * q * (cells q - 1) := Nat.mul_le_mul_right _ hs
          _ = _ := Nat.mul_assoc .. 
      rw [Finset.prod_insert hnew, Finset.prod_insert hnew]
      calc
        _ = (T.card * ∏ j ∈ Q, (bins j - j)) * (bins q - q) := by ac_rfl
        _ ≤ (U.card * ∏ j ∈ Q, (j * (cells j - 1))) * (bins q - q) :=
          Nat.mul_le_mul_right _ hU
        _ = (U.card * (bins q - q)) * ∏ j ∈ Q, (j * (cells j - 1)) := by ac_rfl
        _ ≤ (F.card * (q * (cells q - 1))) * ∏ j ∈ Q, (j * (cells j - 1)) :=
          Nat.mul_le_mul_right _ hsize
        _ = _ := by ac_rfl
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · refine ⟨i + 1, by omega, hi, ?_⟩
        intro x hx y hy hxy
        obtain ⟨hl, _⟩ := he _ (Finset.mem_filter.mp hx).2
        obtain ⟨_, k, hik, hr⟩ := he _ (Finset.mem_filter.mp hy).2
        obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp hl
        obtain ⟨b, hb, heb⟩ := Finset.mem_image.mp hr
        obtain ⟨haB, hal, _⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbB, hbl, hbu⟩ := Finset.mem_filter.mp hb
        obtain ⟨hai, hax⟩ := Prod.mk.inj hea
        obtain ⟨hbk, hby⟩ := Prod.mk.inj heb
        have hau : a ≤ right j (i + 1) := by
          have h := (Nat.div_lt_iff_lt_mul hw).mp (hai ▸ Nat.lt_succ_self i :
            (a - lo j - 1) / width j < i + 1)
          unfold right
          omega
        have hbl' : right j (i + 1) < b := by
          have h := (Nat.le_div_iff_mul_le hw).mp (show i + 1 ≤
            (b - lo j - 1) / width j by omega)
          unfold right
          omega
        refine ⟨a, haB, b, hbB, hal, hau, hbl', hbu, ?_⟩
        have hmod := Nat.ModEq.sub (le_trans hau hbl'.le)
          (Nat.add_le_add_right hxy.le s) (show b ≡ y + s [MOD j] from hby)
          (show a ≡ x + s [MOD j] from hax)
        rw [Nat.add_sub_add_right] at hmod
        exact hmod.symm
      · obtain ⟨k, hk, hk', hp⟩ := hprev j hj
        exact ⟨k, hk, hk', fun x hx y hy hxy => hp x (hFU hx) y (hFU hy) hxy⟩
