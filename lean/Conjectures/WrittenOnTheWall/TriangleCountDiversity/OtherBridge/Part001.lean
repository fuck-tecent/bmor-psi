import Conjectures.WrittenOnTheWall.TriangleCountDiversity.OtherBridge.Part000
namespace WrittenOnTheWallII.GraphConjecture384b.OtherBridge
open SimpleGraph Finset UniformCert JointCert
section Soundness
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]
set_option maxHeartbeats 800000 in
 
theorem other_dual_core {high : Bool} {s : OtherSpec} {cert : OtherCert}
    (hcheck : checkOtherDualFrom high s cert = true)
    (hodd : Odd s.h)
    (hmode : s.mode = 0 ∨ s.mode = 1 ∨ s.mode = 2)
    (hcore_card : (core G).card = s.h - 1 - (if s.mode == 2 then 1 else 0))
    (hinj : Set.InjOn G.numTrianglesAtVertex (core G))
    (hlo : ∀ v ∈ core G, (if s.mode == 2 || (high && s.mode == 0) then 2 else 1) ≤ G.numTrianglesAtVertex v)
    (hpiv_list : s.pivots.Nodup ∧ s.pivots.toFinset = (pivots G).image G.numTrianglesAtVertex)
    (hadj_iff : s.adjacent = true ↔ ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂)
    (hlow_zero : s.mode ≠ 2 → ∀ x, G.degree x < 3 → G.numTrianglesAtVertex x = 0)
    (hplain : s.mode = 0 → ∀ v ∈ core G, G.neighborFinset v = coreNeighbors G v)
    (hstub : s.mode = 1 → ∃ stub_v ∈ core G, ∃ stub_w ∉ core G, G.Adj stub_v stub_w ∧
      (coreNeighbors G stub_v).card = 2 ∧ G.numTrianglesAtVertex stub_v = 1 ∧
      G.neighborFinset stub_v \ core G = {stub_w} ∧
      ∀ v ∈ core G, v ≠ stub_v → G.neighborFinset v = coreNeighbors G v)
    (hpetal : s.mode = 2 → ∃ r_pet ∈ core G, ∃ y_pet z_pet, y_pet ∉ core G ∧ z_pet ∉ core G ∧
      G.Adj r_pet y_pet ∧ G.Adj r_pet z_pet ∧ G.Adj y_pet z_pet ∧
      G.neighborFinset y_pet = {r_pet, z_pet} ∧ G.neighborFinset z_pet = {r_pet, y_pet} ∧
      G.neighborFinset r_pet \ core G = {y_pet, z_pet} ∧
      (∀ v ∈ core G, v ≠ r_pet → G.neighborFinset v = coreNeighbors G v)) :
    ∃ S : Finset α, Feasible G S ∧ (s.h + 1) / 2 ≤ S.card := by
  classical
  by_contra! hno
  
  have hno_le : ∀ S, Feasible G S → S.card ≤ s.h / 2 := fun S hS => by
    have := hno S hS; obtain ⟨k, hk⟩ := hodd; omega
  
  simp only [checkOtherDualFrom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨⟨hr_lo, hr_lt⟩, hranks_eq⟩, hokOpts⟩, hpos_score⟩ := hcheck
  set pet := s.mode == 2
  set stub := s.mode == 1
  set m := s.h - 1 - (if pet then 1 else 0)
  set n := m - s.pivots.length
  set lo := if pet || (high && s.mode == 0) then 2 else 1
  set U := core G \ pivots G
  have hpiv_sub : pivots G ⊆ core G := fun p hp => ((mem_pivots G).mp hp).1
  have hpiv_card : (pivots G).card = s.pivots.length := by
    rw [← List.toFinset_card_of_nodup hpiv_list.1, hpiv_list.2,
      card_image_of_injOn (hinj.mono hpiv_sub)]
  have hU_card : U.card = n := by
    rw [card_sdiff_of_subset hpiv_sub, hcore_card, hpiv_card]
  have hU_pos : 0 < U.card := by
    rw [hU_card]; dsimp only [n, m, pet]; simp only [beq_iff_eq]; omega
  have hlo_ge1 : ∀ v ∈ core G, 1 ≤ G.numTrianglesAtVertex v := fun v hv => by
    have h1 := hlo v hv
    dsimp only [lo, pet] at h1
    split at h1 <;> omega
  have hpiv_le3 : ∀ p ∈ pivots G, 1 ≤ G.numTrianglesAtVertex p ∧ G.numTrianglesAtVertex p ≤ 3 := fun p hp =>
    ⟨hlo_ge1 p (hpiv_sub hp), pivot_triangles_le_three G hp⟩
  
  have hex_adj : ∃ p₁ p₂ w y z : α,
      (s.adjacent = true →
        p₁ ∈ pivots G ∧ p₂ ∈ pivots G ∧ G.Adj p₁ p₂ ∧
        G.numTrianglesAtVertex p₁ = 1 ∧ G.numTrianglesAtVertex p₂ = 2 ∧
        w ∈ U ∧ y ∈ U ∧ z ∈ U ∧ w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
        G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
        ¬ G.Adj w y ∧ G.Adj w z) := by
    by_cases ha : s.adjacent = true
    · obtain ⟨q₁, hq₁, q₂, hq₂, hqadj⟩ := hadj_iff.mp ha
      
      have hne12 : q₁ ≠ q₂ := hqadj.ne
      have hnt3_1 : G.numTrianglesAtVertex q₁ ≠ 3 := fun e =>
        pivot_count_three_not_adj_pivot G hinj hq₁ hq₂ e hqadj
      have hnt3_2 : G.numTrianglesAtVertex q₂ ≠ 3 := fun e =>
        pivot_count_three_not_adj_pivot G hinj hq₂ hq₁ e hqadj.symm
      have hge1 := (hpiv_le3 q₁ hq₁).1; have hle1 := (hpiv_le3 q₁ hq₁).2
      have hge2 := (hpiv_le3 q₂ hq₂).1; have hle2 := (hpiv_le3 q₂ hq₂).2
      have htne : G.numTrianglesAtVertex q₁ ≠ G.numTrianglesAtVertex q₂ := fun e =>
        hne12 (hinj (hpiv_sub hq₁) (hpiv_sub hq₂) e)
      have h12_pair : ∃ p₁ p₂, p₁ ∈ pivots G ∧ p₂ ∈ pivots G ∧ G.Adj p₁ p₂ ∧
          G.numTrianglesAtVertex p₁ = 1 ∧ G.numTrianglesAtVertex p₂ = 2 := by
        by_cases h1 : G.numTrianglesAtVertex q₁ = 1
        · exact ⟨q₁, q₂, hq₁, hq₂, hqadj, h1, by omega⟩
        · exact ⟨q₂, q₁, hq₂, hq₁, hqadj.symm, by omega, by omega⟩
      obtain ⟨p₁, p₂, hp₁, hp₂, hp12, ht1, ht2⟩ := h12_pair
      obtain ⟨w, y, z, hw, hy, hz, hwy, hwz, hyz, hN1, hN2, hnwy, hwz_adj⟩ :=
        adj_pivot_pair_shape G hinj hlo_ge1 hp₁ hp₂ hp12 ht1 ht2
      exact ⟨p₁, p₂, w, y, z, fun _ => ⟨hp₁, hp₂, hp12, ht1, ht2, hw, hy, hz, hwy, hwz, hyz, hN1, hN2, hnwy, hwz_adj⟩⟩
    · obtain ⟨v₀, _⟩ := card_pos.mp hU_pos
      exact ⟨v₀, v₀, v₀, v₀, v₀, fun h => (ha h).elim⟩
  obtain ⟨p₁, p₂, w, y, z, hadj_data⟩ := hex_adj
  
  let P_ind : Finset α := if s.adjacent then (pivots G) \ {p₁, p₂} else pivots G
  have hPind_sub : P_ind ⊆ pivots G := by
    dsimp only [P_ind]; split_ifs; exact sdiff_subset; exact Subset.rfl
  have hUP : Disjoint U P_ind :=
    Finset.disjoint_left.mpr fun v hvU hvP => (mem_sdiff.mp hvU).2 (hPind_sub hvP)
  have hcore_part : core G = U ∪ P_ind ∪ (if s.adjacent then {p₁, p₂} else ∅) := by
    ext v; dsimp only [U, P_ind]
    by_cases ha : s.adjacent = true
    · obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
      simp only [ha, ↓reduceIte, mem_union, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · intro hvC; by_cases hvp : v ∈ pivots G
        · by_cases h12 : v = p₁ ∨ v = p₂; exact Or.inr h12; exact Or.inl (Or.inr ⟨hvp, h12⟩)
        · exact Or.inl (Or.inl ⟨hvC, hvp⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (rfl | rfl))
        · exact h
        · exact hpiv_sub h
        · exact hpiv_sub hp₁
        · exact hpiv_sub hp₂
    · simp only [Bool.not_eq_true] at ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte, union_empty, mem_union, mem_sdiff]
      constructor
      · intro hvC; by_cases hvp : v ∈ pivots G; exact Or.inr hvp; exact Or.inl ⟨hvC, hvp⟩
      · rintro (⟨h, _⟩ | h); exact h; exact hpiv_sub h
  
  have hP_deg : ∀ q ∈ P_ind, G.degree q = 3 ∧ G.neighborFinset q ⊆ U := by
    intro q hq
    have hqp : q ∈ pivots G := hPind_sub hq
    obtain ⟨hqc, hd3, hcn⟩ := (mem_pivots G).mp hqp
    refine ⟨hd3, fun u hu => mem_sdiff.mpr ⟨?_, fun hup => ?_⟩⟩
    · rw [← hcn] at hu; exact (mem_filter.mp hu).1
    · have hqu : G.Adj q u := (G.mem_neighborFinset ..).mp hu
      have ha : s.adjacent = true := hadj_iff.mpr ⟨q, hqp, u, hup, hqu⟩
      obtain ⟨hp₁, hp₂, hp12, ht1, ht2, _⟩ := hadj_data ha
      have hq_not12 : q ≠ p₁ ∧ q ≠ p₂ := by
        simp only [P_ind, ha, ↓reduceIte, mem_sdiff, mem_insert, mem_singleton, not_or] at hq
        exact hq.2
      have hqt3 : G.numTrianglesAtVertex q = 3 := by
        have h1 := (hpiv_le3 q hqp).1; have h3 := (hpiv_le3 q hqp).2
        have hn1 : G.numTrianglesAtVertex q ≠ 1 := fun e => hq_not12.1 (hinj hqc (hpiv_sub hp₁) (e.trans ht1.symm))
        have hn2 : G.numTrianglesAtVertex q ≠ 2 := fun e => hq_not12.2 (hinj hqc (hpiv_sub hp₂) (e.trans ht2.symm))
        omega
      exact pivot_count_three_not_adj_pivot G hinj hqp hup hqt3 hqu
  have hadj_hyp : s.adjacent = true →
      p₁ ∉ U ∧ p₂ ∉ U ∧ p₁ ∉ P_ind ∧ p₂ ∉ P_ind ∧ p₁ ≠ p₂ ∧
      w ∈ U ∧ y ∈ U ∧ z ∈ U ∧ w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
      G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
      ¬ G.Adj w y ∧ G.Adj w z := fun ha => by
    obtain ⟨hp₁, hp₂, hp12, _, _, hw, hy, hz, hwy, hwz, hyz, hN1, hN2, hnwy, hwz_adj⟩ := hadj_data ha
    refine ⟨fun h => (mem_sdiff.mp h).2 hp₁, fun h => (mem_sdiff.mp h).2 hp₂, ?_, ?_, hp12.ne,
      hw, hy, hz, hwy, hwz, hyz, hN1, hN2, hnwy, hwz_adj⟩ <;>
    simp [P_ind, ha]
  
  have hex_pet : ∃ r_pet y_pet z_pet : α,
      (s.mode = 2 → r_pet ∈ U ∧ y_pet ∉ core G ∧ z_pet ∉ core G ∧
        G.Adj r_pet y_pet ∧ G.Adj r_pet z_pet ∧ G.Adj y_pet z_pet ∧
        G.neighborFinset y_pet = {r_pet, z_pet} ∧ G.neighborFinset z_pet = {r_pet, y_pet} ∧
        G.neighborFinset r_pet \ core G = {y_pet, z_pet} ∧
        ∀ v ∈ core G, v ≠ r_pet → G.neighborFinset v = coreNeighbors G v) := by
    by_cases hm2 : s.mode = 2
    · obtain ⟨r_pet, hrC, y_pet, z_pet, hyC, hzC, hry, hrz, hyz, hNy, hNz, hNr, hrest⟩ := hpetal hm2
      have hrU : r_pet ∈ U := mem_sdiff.mpr ⟨hrC, fun hrp => by
        have hcn := ((mem_pivots G).mp hrp).2.2
        have : y_pet ∈ G.neighborFinset r_pet \ core G := hNr ▸ by simp
        exact (mem_sdiff.mp this).2 (by rw [← hcn] at this; exact (mem_filter.mp (mem_sdiff.mp this).1).1)⟩
      exact ⟨r_pet, y_pet, z_pet, fun _ => ⟨hrU, hyC, hzC, hry, hrz, hyz, hNy, hNz, hNr, hrest⟩⟩
    · obtain ⟨v₀, _⟩ := card_pos.mp hU_pos
      exact ⟨v₀, v₀, v₀, fun h => (hm2 h).elim⟩
  obtain ⟨r_pet, y_pet, z_pet, hpet_data⟩ := hex_pet
  have hex_stub : ∃ stub_v stub_w : α,
      (s.mode = 1 → stub_v ∈ U ∧ stub_w ∉ core G ∧ G.Adj stub_v stub_w ∧
        (coreNeighbors G stub_v).card = 2 ∧ G.numTrianglesAtVertex stub_v = 1 ∧
        G.neighborFinset stub_v \ core G = {stub_w} ∧
        ∀ v ∈ core G, v ≠ stub_v → G.neighborFinset v = coreNeighbors G v) := by
    by_cases hm1 : s.mode = 1
    · obtain ⟨sv, hsvC, sw, hswC, hsvw, hcn2, ht1, hNs, hrest⟩ := hstub hm1
      have hsvU : sv ∈ U := mem_sdiff.mpr ⟨hsvC, fun hsvp => by
        obtain ⟨_, hd3, hcn⟩ := (mem_pivots G).mp hsvp
        rw [hcn, G.card_neighborFinset_eq_degree] at hcn2; omega⟩
      exact ⟨sv, sw, fun _ => ⟨hsvU, hswC, hsvw, hcn2, ht1, hNs, hrest⟩⟩
    · obtain ⟨v₀, _⟩ := card_pos.mp hU_pos
      exact ⟨v₀, v₀, fun h => (hm1 h).elim⟩
  obtain ⟨stub_v, stub_w, hstub_data⟩ := hex_stub
  
  let A := U.powersetCard s.r
  let adjSet (D : Finset α) : Finset α :=
    if !s.adjacent then ∅
    else if w ∈ D ∧ y ∈ D ∧ z ∈ D then {p₁, p₂}
    else if y ∈ D then {p₁}
    else if z ∈ D then {p₂}
    else if w ∈ D then {p₁}
    else ∅
  let petSet (D : Finset α) : Finset α :=
    if s.mode = 2 ∧ r_pet ∈ D then {y_pet} else ∅
  let prop (D : Finset α) : Finset α :=
    (U \ D) ∪ (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card) ∪ adjSet D ∪ petSet D
  
  have hpart_disj_adj_U (D : Finset α) : Disjoint (adjSet D) U := by
    dsimp only [adjSet]; by_cases ha : s.adjacent = true
    · obtain ⟨hp1U, hp2U, _⟩ := hadj_hyp ha
      simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [Finset.disjoint_left, hp1U, hp2U]
    · simp [ha]
  have hpart_disj_adj_P (D : Finset α) : Disjoint (adjSet D) P_ind := by
    dsimp only [adjSet]; by_cases ha : s.adjacent = true
    · obtain ⟨_, _, hp1P, hp2P, _⟩ := hadj_hyp ha
      simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [Finset.disjoint_left, hp1P, hp2P]
    · simp [ha]
  have hpart_disj_pet_core (D : Finset α) : Disjoint (petSet D) (core G) := by
    dsimp only [petSet]; split_ifs with h
    · exact disjoint_singleton_left.mpr (hpet_data h.1).2.1
    · exact disjoint_empty_left _
  have hprop_U : ∀ D ∈ A, prop D ∩ U = U \ D := fun D _ => by
    ext x; simp only [prop, mem_inter, mem_union, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨(((hx | hx) | hx) | hx), hxU⟩
      · exact hx
      · exact (Finset.disjoint_left.mp hUP hxU hx.1).elim
      · exact (Finset.disjoint_right.mp (hpart_disj_adj_U D) hxU hx).elim
      · exact (Finset.disjoint_left.mp (hpart_disj_pet_core D) hx (mem_sdiff.mp hxU).1).elim
    · rintro ⟨hxU, hxD⟩; exact ⟨Or.inl (Or.inl (Or.inl ⟨hxU, hxD⟩)), hxU⟩
  have hprop_P : ∀ D ∈ A, prop D ∩ P_ind = P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card := fun D _ => by
    ext x; simp only [prop, mem_inter, mem_union, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨(((hx | hx) | hx) | hx), hxP⟩
      · exact (Finset.disjoint_left.mp hUP hx.1 hxP).elim
      · exact hx
      · exact (Finset.disjoint_right.mp (hpart_disj_adj_P D) hxP hx).elim
      · exact (Finset.disjoint_left.mp (hpart_disj_pet_core D) hx (hpiv_sub (hPind_sub hxP))).elim
    · rintro ⟨hxP, hge⟩; exact ⟨Or.inl (Or.inl (Or.inr ⟨hxP, hge⟩)), hxP⟩
  have hprop_adj : s.adjacent = true → ∀ D ∈ A,
      prop D ∩ {p₁, p₂} =
        if w ∈ D ∧ y ∈ D ∧ z ∈ D then {p₁, p₂}
        else if y ∈ D then {p₁} else if z ∈ D then {p₂} else if w ∈ D then {p₁} else ∅ := fun ha D _ => by
    obtain ⟨hp1U, hp2U, hp1P, hp2P, _⟩ := hadj_hyp ha
    have hsub12 : adjSet D ⊆ {p₁, p₂} := by
      dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp
    have heq : prop D ∩ {p₁, p₂} = adjSet D := by
      ext x; simp only [prop, mem_inter, mem_union, mem_sdiff, mem_filter]
      constructor
      · rintro ⟨(((hx | hx) | hx) | hx), hx12⟩
        · simp only [mem_insert, mem_singleton] at hx12
          rcases hx12 with rfl | rfl; exact (hp1U hx.1).elim; exact (hp2U hx.1).elim
        · simp only [mem_insert, mem_singleton] at hx12
          rcases hx12 with rfl | rfl; exact (hp1P hx.1).elim; exact (hp2P hx.1).elim
        · exact hx
        · have hxC : x ∈ core G := by
            obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
            simp only [mem_insert, mem_singleton] at hx12
            rcases hx12 with rfl | rfl; exact hpiv_sub hp₁; exact hpiv_sub hp₂
          exact (Finset.disjoint_left.mp (hpart_disj_pet_core D) hx hxC).elim
      · intro hx; exact ⟨Or.inl (Or.inr hx), hsub12 hx⟩
    rw [heq]; dsimp only [adjSet]; simp [ha]
  
  have hPind_card : P_ind.card = (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).length := by
    by_cases ha : s.adjacent = true
    · obtain ⟨hp₁, hp₂, hp12, ht1, ht2, _⟩ := hadj_data ha
      have hsub : ({p₁, p₂} : Finset α) ⊆ pivots G := insert_subset hp₁ (singleton_subset_iff.mpr hp₂)
      have h12_mem : (1 : ℕ) ∈ s.pivots ∧ (2 : ℕ) ∈ s.pivots := by
        constructor
        · rw [← List.mem_toFinset, hpiv_list.2]; exact mem_image.mpr ⟨p₁, hp₁, ht1⟩
        · rw [← List.mem_toFinset, hpiv_list.2]; exact mem_image.mpr ⟨p₂, hp₂, ht2⟩
      have hfilt_eq : (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).toFinset =
          s.pivots.toFinset \ {1, 2} := by
        ext t; simp only [ha, Bool.true_and, List.mem_toFinset, List.mem_filter,
          Bool.not_eq_true', decide_eq_false_iff_not, mem_sdiff, mem_insert, mem_singleton, not_or]
        constructor
        · rintro ⟨hm, hgt⟩; exact ⟨hm, by omega, by omega⟩
        · rintro ⟨hm, hne1, hne2⟩
          have : t ∈ (pivots G).image G.numTrianglesAtVertex := hpiv_list.2 ▸ List.mem_toFinset.mpr hm
          obtain ⟨q, hq, rfl⟩ := mem_image.mp this
          have := (hpiv_le3 q hq).1; exact ⟨hm, by omega⟩
      have hnd_f : (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).Nodup := hpiv_list.1.filter _
      rw [← List.toFinset_card_of_nodup hnd_f, hfilt_eq,
        card_sdiff_of_subset (insert_subset (List.mem_toFinset.mpr h12_mem.1)
          (singleton_subset_iff.mpr (List.mem_toFinset.mpr h12_mem.2))),
        List.toFinset_card_of_nodup hpiv_list.1, card_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [P_ind, ha, ↓reduceIte, card_sdiff_of_subset hsub, hpiv_card, card_pair hp12.ne]
    · simp only [Bool.not_eq_true] at ha
      simp only [P_ind, ha, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
        List.filter_true, hpiv_card]
  have hbonus_kept :
      (if pet then (if s.r = 0 then 0 else chooseF (n - 1) (s.r - 1)) else 0) +
      P_ind.card * pickF n s.r +
      (if s.adjacent then chooseF n s.r - chooseF (n - 3) s.r + (if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3)) else 0) +
      ∑ v ∈ U, (A.filter fun D => v ∈ kept G (prop D)).card ≤
      ∑ D ∈ A, (kept G (prop D)).card := by
    
    have hsplit (D : Finset α) (hDA : D ∈ A) :
        (petSet D).card +
        (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card).card +
        (adjSet D).card +
        (U.filter fun v => v ∈ kept G (prop D)).card ≤ (kept G (prop D)).card := by
      have hpet_k : petSet D ⊆ kept G (prop D) := fun x hx => by
        dsimp only [petSet] at hx; split_ifs at hx with hp
        · have hxy := mem_singleton.mp hx; subst x
          obtain ⟨hrU, hyC, hzC, hry, hrz, hyz, hNy, hNz, _, _⟩ := hpet_data hp.1
          have hmem : y_pet ∈ prop D := mem_union.mpr (Or.inr (by simp [petSet, hp]))
          have hr_not : r_pet ∉ prop D := fun h => (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨h, hrU⟩)).2 hp.2
          have hz_not : z_pet ∉ prop D := by
            intro h; simp only [prop, mem_union, mem_sdiff, mem_filter] at h
            rcases h with (((h | h) | h) | h)
            · exact hzC (mem_sdiff.mp h.1).1
            · exact hzC (hpiv_sub (hPind_sub h.1))
            · have ha : s.adjacent = true := by
                dsimp only [adjSet] at h; by_contra hna; simp [Bool.eq_false_iff.mpr hna] at h
              obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
              have hsub12 : adjSet D ⊆ {p₁, p₂} := by
                dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> simp
              rcases mem_insert.mp (hsub12 h) with rfl | h2
              · exact hzC (hpiv_sub hp₁)
              · exact hzC (hpiv_sub (mem_singleton.mp h2 ▸ hp₂))
            · simp only [petSet, hp, and_self, ↓reduceIte, mem_singleton] at h
              exact hyz.ne h.symm
          refine mem_filter.mpr ⟨hmem, ?_⟩
          have hsub : ({r_pet, z_pet} : Finset α) ⊆ G.neighborFinset y_pet \ prop D :=
            insert_subset (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hry.symm, hr_not⟩)
              (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hyz, hz_not⟩))
          exact (by rw [card_pair hrz.ne] : 2 ≤ ({r_pet, z_pet} : Finset α).card).trans (card_le_card hsub)
        · simp at hx
      have hP_k : (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card) ⊆ kept G (prop D) := fun q hq => by
        obtain ⟨hqP, hge⟩ := mem_filter.mp hq
        refine mem_filter.mpr ⟨mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hq))))), hge.trans (card_le_card fun x hx => ?_)⟩
        obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
        have hxU : x ∈ U := (mem_powersetCard.mp hDA).1 hxD
        exact mem_sdiff.mpr ⟨hxq, fun hxp => (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨hxp, hxU⟩)).2 hxD⟩
      have hadj_k : adjSet D ⊆ kept G (prop D) := fun p hp => by
        have ha : s.adjacent = true := by dsimp only [adjSet] at hp; by_contra hna; simp [Bool.eq_false_iff.mpr hna] at hp
        obtain ⟨hp1U, hp2U, hp1P, hp2P, hp12, hwU, hyU, hzU, hwy, hwz, hyz, hN1, hN2, _, _⟩ := hadj_hyp ha
        have hnotU : ∀ u ∈ U, u ∈ D → u ∉ prop D := fun u huU huD hup =>
          (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨hup, huU⟩)).2 huD
        have hp_in : p ∈ prop D := mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hp)))
        have hpa := hprop_adj ha D hDA
        dsimp only [adjSet] at hp; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        have mk2 (a b : α) (hne : a ≠ b) (ha1 : a ∈ G.neighborFinset p) (ha2 : a ∉ prop D)
            (hb1 : b ∈ G.neighborFinset p) (hb2 : b ∉ prop D) : p ∈ kept G (prop D) :=
          mem_filter.mpr ⟨hp_in, (by rw [card_pair hne] : 2 ≤ ({a, b} : Finset α).card).trans
            (card_le_card (insert_subset (mem_sdiff.mpr ⟨ha1, ha2⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hb1, hb2⟩))))⟩
        by_cases h1 : w ∈ D ∧ y ∈ D ∧ z ∈ D
        · simp only [h1, ↓reduceIte] at hp
          rcases mem_insert.mp hp with rfl | hp2
          · exact mk2 w y hwy (hN1 ▸ by simp) (hnotU w hwU h1.1) (hN1 ▸ by simp) (hnotU y hyU h1.2.1)
          · have hpe := mem_singleton.mp hp2; subst p
            exact mk2 w z hwz (hN2 ▸ by simp) (hnotU w hwU h1.1) (hN2 ▸ by simp) (hnotU z hzU h1.2.2)
        · simp only [h1, ↓reduceIte] at hp hpa
          by_cases h2 : y ∈ D
          · simp only [h2, ↓reduceIte, mem_singleton] at hp hpa
            subst p
            have hp2_not : p₂ ∉ prop D := fun h => by
              have : p₂ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
              rw [hpa] at this; simp [hp12.symm] at this
            exact mk2 p₂ y (fun e => hp2U (e ▸ hyU)) (hN1 ▸ by simp) hp2_not (hN1 ▸ by simp) (hnotU y hyU h2)
          · simp only [h2, ↓reduceIte] at hp hpa
            by_cases h3 : z ∈ D
            · simp only [h3, ↓reduceIte, mem_singleton] at hp hpa
              subst p
              have hp1_not : p₁ ∉ prop D := fun h => by
                have : p₁ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
                rw [hpa] at this; simp [hp12] at this
              exact mk2 p₁ z (fun e => hp1U (e ▸ hzU)) (hN2 ▸ by simp) hp1_not (hN2 ▸ by simp) (hnotU z hzU h3)
            · simp only [h3, ↓reduceIte] at hp hpa
              by_cases h4 : w ∈ D
              · simp only [h4, ↓reduceIte, mem_singleton] at hp hpa
                subst p
                have hp2_not : p₂ ∉ prop D := fun h => by
                  have : p₂ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
                  rw [hpa] at this; simp [hp12.symm] at this
                exact mk2 p₂ w (fun e => hp2U (e ▸ hwU)) (hN1 ▸ by simp) hp2_not (hN1 ▸ by simp) (hnotU w hwU h4)
              · simp [h4] at hp
      have hU_k : (U.filter fun v => v ∈ kept G (prop D)) ⊆ kept G (prop D) := fun _ h => (mem_filter.mp h).2
      have hsub_all := union_subset (union_subset (union_subset hpet_k hP_k) hadj_k) hU_k
      have hd1 : Disjoint (petSet D) (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card) :=
        Finset.disjoint_left.mpr fun x h1 h2 => Finset.disjoint_left.mp (hpart_disj_pet_core D) h1 (hpiv_sub (hPind_sub (mem_filter.mp h2).1))
      have hd2 : Disjoint (petSet D ∪ P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card) (adjSet D) :=
        disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun x h1 h2 => by
          have ha : s.adjacent = true := by dsimp only [adjSet] at h2; by_contra hna; simp [Bool.eq_false_iff.mpr hna] at h2
          obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
          have hsub12 : adjSet D ⊆ {p₁, p₂} := by
            dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
          have hxC : x ∈ core G := by
            rcases mem_insert.mp (hsub12 h2) with rfl | h; exact hpiv_sub hp₁; exact hpiv_sub (mem_singleton.mp h ▸ hp₂)
          exact Finset.disjoint_left.mp (hpart_disj_pet_core D) h1 hxC,
          (hpart_disj_adj_P D).symm.mono_left (filter_subset ..)⟩
      have hd3 : Disjoint (petSet D ∪ (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card) ∪ adjSet D)
          (U.filter fun v => v ∈ kept G (prop D)) :=
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨
          Finset.disjoint_left.mpr fun x h1 h2 => Finset.disjoint_left.mp (hpart_disj_pet_core D) h1 (mem_sdiff.mp (mem_filter.mp h2).1).1,
          hUP.symm.mono (filter_subset ..) (filter_subset ..)⟩,
          (hpart_disj_adj_U D).mono_right (filter_subset ..)⟩
      have hcard_u := card_le_card hsub_all
      rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hcard_u
      exact hcard_u
    
    have hsum_le := sum_le_sum hsplit
    simp only [sum_add_distrib] at hsum_le
    
    have hT1 : (if pet then (if s.r = 0 then 0 else chooseF (n - 1) (s.r - 1)) else 0) =
        ∑ D ∈ A, (petSet D).card := by
      by_cases hm2 : s.mode = 2
      · have hpet_t : pet = true := by simp [pet, hm2]
        rw [ite_eq_left hpet_t]
        have hrU := (hpet_data hm2).1
        have hstep : ∑ D ∈ A, (petSet D).card = (A.filter fun D => Disjoint (∅ : Finset α) D ∧ {r_pet} ⊆ D).card := by
          rw [card_filter]
          refine sum_congr rfl fun D _ => ?_
          dsimp only [petSet]; by_cases hrD : r_pet ∈ D <;> simp [hm2, hrD]
        rw [hstep, card_powersetCard_inter_subset (empty_subset _) (singleton_subset_iff.mpr hrU) (disjoint_empty_left _) s.r]
        rw [card_empty, card_singleton, hU_card]
        by_cases hr0 : s.r = 0
        · simp [hr0]
        · simp [hr0, show ¬ s.r < 1 by omega, chooseF_eq]
      · have hpet_f : pet = false := by simp [pet, hm2]
        rw [ite_eq_right (by simp [hpet_f])]
        symm; exact sum_eq_zero fun D _ => by simp [petSet, hm2]
    
    have hT2 : P_ind.card * pickF n s.r =
        ∑ D ∈ A, (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card).card := by
      simp only [card_filter]
      rw [sum_comm]
      have hq_cnt : ∀ q ∈ P_ind, ∑ D ∈ A, (if 2 ≤ (G.neighborFinset q ∩ D).card then 1 else 0) = pickF n s.r := by
        intro q hq
        rw [← card_filter, ← success_eq A (fun D => (G.neighborFinset q ∩ D).card) 2 le_rfl,
          profile_group U (G.neighborFinset q) (hP_deg q hq).2 s.r]
        have hq3 : (G.neighborFinset q).card = 3 := by rw [G.card_neighborFinset_eq_degree, (hP_deg q hq).1]
        simp only [Profile.success, group, hU_card, hq3, pickF, chooseF_eq]
        rfl
      rw [sum_congr rfl hq_cnt, sum_const, smul_eq_mul]
    
    have hT3 : (if s.adjacent then chooseF n s.r - chooseF (n - 3) s.r +
        (if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3)) else 0) =
        ∑ D ∈ A, (adjSet D).card := by
      by_cases ha : s.adjacent = true
      · rw [ite_eq_left ha]
        obtain ⟨_, _, _, _, hp12, hwU, hyU, hzU, hwy, hwz, hyz, _⟩ := hadj_hyp ha
        have hstep : ∀ D ∈ A, (adjSet D).card =
            (if ¬ Disjoint ({w, y, z} : Finset α) D then 1 else 0) +
            (if ({w, y, z} : Finset α) ⊆ D then 1 else 0) := fun D _ => by
          dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hwD : w ∈ D <;> by_cases hyD : y ∈ D <;> by_cases hzD : z ∈ D <;>
            simp [hwD, hyD, hzD, hp12, Finset.disjoint_left, insert_subset_iff]
        rw [sum_congr rfl hstep, sum_add_distrib, ← card_filter, ← card_filter]
        have h3card : ({w, y, z} : Finset α).card = 3 := by
          rw [card_insert_of_notMem (by simp [hwy, hwz]), card_pair hyz]
        have h3sub : ({w, y, z} : Finset α) ⊆ U := insert_subset hwU (insert_subset hyU (singleton_subset_iff.mpr hzU))
        have hc_ge1 : (A.filter fun D => ¬ Disjoint ({w, y, z} : Finset α) D).card =
            chooseF n s.r - chooseF (n - 3) s.r := by
          have hcomp := card_filter_add_card_filter_not (s := A) (p := fun D => Disjoint ({w, y, z} : Finset α) D)
          have hc0 : (A.filter fun D => Disjoint ({w, y, z} : Finset α) D).card = chooseF (n - 3) s.r := by
            have h1 := card_powersetCard_inter_subset (U := U) (S := {w, y, z}) (T := ∅)
              h3sub (empty_subset _) (disjoint_empty_right _) s.r
            simp only [empty_subset, and_true, card_empty, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
              hU_card, h3card] at h1
            rw [h1, chooseF_eq]
          have hAcard : A.card = chooseF n s.r := by rw [card_powersetCard, hU_card, chooseF_eq]
          omega
        have hc_all3 : (A.filter fun D => ({w, y, z} : Finset α) ⊆ D).card =
            if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3) := by
          have h1 := card_powersetCard_inter_subset (U := U) (S := ∅) (T := {w, y, z})
            (empty_subset _) h3sub (disjoint_empty_left _) s.r
          simp only [disjoint_empty_left, true_and, card_empty, Nat.sub_zero, hU_card, h3card] at h1
          rw [h1]; by_cases hr3 : s.r < 3 <;> simp [hr3, chooseF_eq]
        rw [hc_ge1, hc_all3]
      · rw [ite_eq_right ha]; symm; exact sum_eq_zero fun D _ => by simp [adjSet, ha]
    
    have hT4 : ∑ v ∈ U, (A.filter fun D => v ∈ kept G (prop D)).card =
        ∑ D ∈ A, (U.filter fun v => v ∈ kept G (prop D)).card := by
      simp only [card_filter]; rw [sum_comm]
    rw [hT1, hT2, hT3, hT4]
    exact hsum_le
  
  let N_U (v : α) := G.neighborFinset v ∩ U
  let P_v (v : α) := P_ind.filter (G.Adj v)
  let va (v : α) := ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0).card
  let vb (v : α) := ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1).card
  let vc (v : α) := ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2).card
  let vtag (v : α) : ℕ := if s.adjacent ∧ v = w then 1 else if s.adjacent ∧ v = y then 2 else if s.adjacent ∧ v = z then 3 else 0
  let vroot (v : α) : ℕ := if s.mode = 2 ∧ v = r_pet then 1 else 0
  let vleaf (v : α) : ℕ := if s.mode = 1 ∧ v = stub_v then 1 else 0
  
  have hslot_all :
      (∑ v ∈ U, va v = s.slots.getD 0 0) ∧
      (∑ v ∈ U, vb v = s.slots.getD 1 0) ∧
      (∑ v ∈ U, vc v = s.slots.getD 2 0) ∧
      (∑ v ∈ U, (if vtag v = 1 then (1 : ℕ) else 0) = s.slots.getD 3 0) ∧
      (∑ v ∈ U, (if vtag v = 2 then (1 : ℕ) else 0) = s.slots.getD 4 0) ∧
      (∑ v ∈ U, (if vtag v = 3 then (1 : ℕ) else 0) = s.slots.getD 5 0) ∧
      (∑ v ∈ U, otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v) =
      (List.range 7).foldl (fun acc i => acc + cert.prices.getD i 0 * s.goal.getD i 0) 0) := by
    
    have hind_slots : ∀ sidx : ℕ, sidx ≤ 2 →
        ∑ v ∈ U, ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = sidx).card =
        ∑ q ∈ P_ind, ((G.neighborFinset q).filter fun v =>
          ((G.neighborFinset v ∩ U) ∩ G.neighborFinset q).card = sidx).card := fun sidx _ => by
      simp only [card_filter, P_v, N_U, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      have hNqU := (hP_deg q hq).2
      rw [← sum_subset hNqU (fun v _ hv => by
        simp [show ¬ G.Adj v q from fun h => hv ((G.mem_neighborFinset ..).mpr h.symm)])]
      refine sum_congr rfl fun v hv => ?_
      have hvq : G.Adj v q := ((G.mem_neighborFinset ..).mp hv).symm
      simp [hvq]
    have hsl_fold : ∀ (ps : List ℕ) (acc0 acc1 acc2 : ℕ),
        (ps.foldl (fun (acc : List ℕ) cnt =>
          if s.adjacent && cnt ≤ 2 then acc
          else
            let inc := if cnt = 1 then [1, 2, 0] else if cnt = 2 then [0, 2, 1] else [0, 0, 3]
            [acc.getD 0 0 + inc.getD 0 0, acc.getD 1 0 + inc.getD 1 0, acc.getD 2 0 + inc.getD 2 0])
          [acc0, acc1, acc2]) =
        [acc0 + (ps.map fun cnt => if s.adjacent && cnt ≤ 2 then 0 else if cnt = 1 then 1 else 0).sum,
         acc1 + (ps.map fun cnt => if s.adjacent && cnt ≤ 2 then 0 else if cnt = 1 then 2 else if cnt = 2 then 2 else 0).sum,
         acc2 + (ps.map fun cnt => if s.adjacent && cnt ≤ 2 then 0 else if cnt = 1 then 0 else if cnt = 2 then 1 else 3).sum] := by
      intro ps; induction ps with
      | nil => intro a0 a1 a2; simp
      | cons cnt ps ih =>
        intro a0 a1 a2
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases hskip : (s.adjacent && cnt ≤ 2) = true
        · simp only [hskip, ↓reduceIte, Nat.zero_add]; exact ih a0 a1 a2
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          split_ifs with h1 h2 <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
            rw [ih] <;> simp [Nat.add_assoc]
    have hPind_img : P_ind.image G.numTrianglesAtVertex =
        (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).toFinset := by
      ext t; simp only [mem_image, List.mem_toFinset, List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ⟨q, hqP, rfl⟩
        have hqp := hPind_sub hqP
        have htm : G.numTrianglesAtVertex q ∈ s.pivots :=
          List.mem_toFinset.mp (hpiv_list.2 ▸ mem_image_of_mem _ hqp)
        refine ⟨htm, ?_⟩
        by_cases ha : s.adjacent = true
        · simp only [ha, Bool.true_and, decide_eq_false_iff_not, not_le]
          obtain ⟨hp₁, hp₂, _, ht1, ht2, _⟩ := hadj_data ha
          simp only [P_ind, ha, ↓reduceIte, mem_sdiff, mem_insert, mem_singleton, not_or] at hqP
          have h1 := (hpiv_le3 q hqp).1; have h3 := (hpiv_le3 q hqp).2
          have hn1 : G.numTrianglesAtVertex q ≠ 1 := fun e => hqP.2.1 (hinj (hpiv_sub hqp) (hpiv_sub hp₁) (e.trans ht1.symm))
          have hn2 : G.numTrianglesAtVertex q ≠ 2 := fun e => hqP.2.2 (hinj (hpiv_sub hqp) (hpiv_sub hp₂) (e.trans ht2.symm))
          omega
        · simp [ha]
      · rintro ⟨htm, hkeep⟩
        have htimg : t ∈ (pivots G).image G.numTrianglesAtVertex := hpiv_list.2 ▸ List.mem_toFinset.mpr htm
        obtain ⟨q, hqp, rfl⟩ := mem_image.mp htimg
        refine ⟨q, ?_, rfl⟩
        dsimp only [P_ind]; by_cases ha : s.adjacent = true
        · simp only [ha, ↓reduceIte, mem_sdiff, mem_insert, mem_singleton, not_or]
          obtain ⟨_, _, _, ht1, ht2, _⟩ := hadj_data ha
          simp only [ha, Bool.true_and, decide_eq_false_iff_not, not_le] at hkeep
          exact ⟨hqp, fun e => by subst e; omega, fun e => by subst e; omega⟩
        · simp [ha, hqp]
    have hsum_Pind : ∀ (f : ℕ → ℕ),
        ∑ q ∈ P_ind, f (G.numTrianglesAtVertex q) =
        (s.pivots.map fun cnt => if s.adjacent && cnt ≤ 2 then 0 else f cnt).sum := fun f => by
      have hinjP : Set.InjOn G.numTrianglesAtVertex P_ind := hinj.mono (hPind_sub.trans hpiv_sub)
      rw [← sum_image (fun a ha b hb heq => hinjP ha hb heq), hPind_img]
      have hnd : (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).Nodup := hpiv_list.1.filter _
      rw [List.sum_toFinset _ hnd]
      have haux : ∀ (l : List ℕ), ((l.filter fun cnt => !(s.adjacent && decide (cnt ≤ 2))).map f).sum =
          (l.map fun cnt => if s.adjacent && decide (cnt ≤ 2) then 0 else f cnt).sum := by
        intro l; induction l with
        | nil => simp
        | cons cnt ps ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases h : (s.adjacent && decide (cnt ≤ 2)) = true
          · rw [h]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
          · have hf : (s.adjacent && decide (cnt ≤ 2)) = false := Bool.eq_false_iff.mpr h
            rw [hf]; simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; rw [ih]
      exact haux s.pivots
    have hs0 : ∑ v ∈ U, va v = s.slots.getD 0 0 := by
      rw [hind_slots 0 (by decide)]
      have h1 : ∑ q ∈ P_ind, ((G.neighborFinset q).filter fun v =>
            ((G.neighborFinset v ∩ U) ∩ G.neighborFinset q).card = 0).card =
          ∑ q ∈ P_ind, (if G.numTrianglesAtVertex q = 1 then 1 else 0) :=
        sum_congr rfl fun q hq => by
          have hov := ind_pivot_overlap_slots G (hPind_sub hq) (hP_deg q hq).2 (hpiv_le3 q (hPind_sub hq)).1
          have hfst := congrArg Prod.fst hov
          dsimp only at hfst; rw [hfst]; split_ifs <;> rfl
      rw [h1, hsum_Pind (fun t => if t = 1 then 1 else 0)]
      unfold OtherSpec.slots; rw [hsl_fold]; split_ifs <;> simp
    have hs1 : ∑ v ∈ U, vb v = s.slots.getD 1 0 := by
      rw [hind_slots 1 (by decide)]
      have h1 : ∑ q ∈ P_ind, ((G.neighborFinset q).filter fun v =>
            ((G.neighborFinset v ∩ U) ∩ G.neighborFinset q).card = 1).card =
          ∑ q ∈ P_ind, (if G.numTrianglesAtVertex q = 1 then 2 else if G.numTrianglesAtVertex q = 2 then 2 else 0) :=
        sum_congr rfl fun q hq => by
          have hov := ind_pivot_overlap_slots G (hPind_sub hq) (hP_deg q hq).2 (hpiv_le3 q (hPind_sub hq)).1
          have hsnd := congrArg (fun p => p.2.1) hov
          dsimp only at hsnd; rw [hsnd]; split_ifs <;> rfl
      rw [h1, hsum_Pind (fun t => if t = 1 then 2 else if t = 2 then 2 else 0)]
      unfold OtherSpec.slots; rw [hsl_fold]; split_ifs <;> simp
    have hs2 : ∑ v ∈ U, vc v = s.slots.getD 2 0 := by
      rw [hind_slots 2 (by decide)]
      have h1 : ∑ q ∈ P_ind, ((G.neighborFinset q).filter fun v =>
            ((G.neighborFinset v ∩ U) ∩ G.neighborFinset q).card = 2).card =
          ∑ q ∈ P_ind, (if G.numTrianglesAtVertex q = 1 then 0 else if G.numTrianglesAtVertex q = 2 then 1 else 3) :=
        sum_congr rfl fun q hq => by
          have hov := ind_pivot_overlap_slots G (hPind_sub hq) (hP_deg q hq).2 (hpiv_le3 q (hPind_sub hq)).1
          have hthd := congrArg (fun p => p.2.2) hov
          dsimp only at hthd; rw [hthd]; split_ifs <;> rfl
      rw [h1, hsum_Pind (fun t => if t = 1 then 0 else if t = 2 then 1 else 3)]
      unfold OtherSpec.slots; rw [hsl_fold]; split_ifs <;> simp
    have htag_sum (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
        ∑ v ∈ U, (if vtag v = k then (1 : ℕ) else 0) = s.slots.getD (2 + k) 0 := by
      have hsl_base_len : (s.pivots.foldl (fun (acc : List ℕ) cnt =>
          if s.adjacent && cnt ≤ 2 then acc
          else
            let inc := if cnt = 1 then [1, 2, 0] else if cnt = 2 then [0, 2, 1] else [0, 0, 3]
            [acc.getD 0 0 + inc.getD 0 0, acc.getD 1 0 + inc.getD 1 0, acc.getD 2 0 + inc.getD 2 0])
          [0, 0, 0]).length = 3 := by rw [hsl_fold]; rfl
      by_cases ha : s.adjacent = true
      · obtain ⟨_, _, _, _, _, hwU, hyU, hzU, hwy, hwz, hyz, _⟩ := hadj_hyp ha
        have hrhs : s.slots.getD (2 + k) 0 = 1 := by
          unfold OtherSpec.slots; rw [hsl_fold]; simp only [ha, ↓reduceIte]
          rcases hk with rfl | rfl | rfl <;> rfl
        rw [hrhs]
        rcases hk with rfl | rfl | rfl
        · rw [sum_eq_single w]
          · simp [vtag, ha]
          · intro v _ hvw; simp [vtag, ha, hvw]; split_ifs <;> simp
          · intro h; exact (h hwU).elim
        · rw [sum_eq_single y]
          · simp [vtag, ha, hwy.symm]
          · intro v _ hvy; simp [vtag, ha, hvy]; split_ifs <;> simp
          · intro h; exact (h hyU).elim
        · rw [sum_eq_single z]
          · simp [vtag, ha, hwz.symm, hyz.symm]
          · intro v _ hvz; simp [vtag, ha, hvz]; split_ifs <;> simp
          · intro h; exact (h hzU).elim
      · have hrhs : s.slots.getD (2 + k) 0 = 0 := by
          unfold OtherSpec.slots; rw [hsl_fold]; simp only [ha, Bool.false_eq_true, ↓reduceIte]
          rcases hk with rfl | rfl | rfl <;> rfl
        rw [hrhs]; exact sum_eq_zero fun v _ => by
          have : vtag v = 0 := by simp [vtag, ha]
          rw [this]; rcases hk with rfl | rfl | rfl <;> rfl
    have hroot_sum : ∑ v ∈ U, vroot v = if s.mode == 2 then 1 else 0 := by
      by_cases hm2 : s.mode = 2
      · have hrU := (hpet_data hm2).1
        simp only [hm2, beq_self_eq_true, ↓reduceIte]
        rw [sum_eq_single r_pet]
        · simp [vroot, hm2]
        · intro v _ hvr; simp [vroot, hm2, hvr]
        · intro h; exact (h hrU).elim
      · simp only [beq_iff_eq, hm2, ↓reduceIte]
        exact sum_eq_zero fun v _ => by simp [vroot, hm2]
    
    have hr7 : (List.range 7).foldl (fun acc i => acc + cert.prices.getD i 0 * s.goal.getD i 0) 0 =
        cert.prices.getD 0 0 * s.goal.getD 0 0 + cert.prices.getD 1 0 * s.goal.getD 1 0 +
        cert.prices.getD 2 0 * s.goal.getD 2 0 + cert.prices.getD 3 0 * s.goal.getD 3 0 +
        cert.prices.getD 4 0 * s.goal.getD 4 0 + cert.prices.getD 5 0 * s.goal.getD 5 0 +
        cert.prices.getD 6 0 * s.goal.getD 6 0 := by
      simp [List.range_succ]
    have hsl_len6 : s.slots.length = 6 := by
      unfold OtherSpec.slots; rw [hsl_fold]; split_ifs <;> rfl
    have hg_get : ∀ i < 6, s.goal.getD i 0 = Int.ofNat (s.slots.getD i 0) := fun i hi => by
      unfold OtherSpec.goal
      have hlen : (s.slots.map Int.ofNat).length = 6 := by simp [hsl_len6]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        List.getElem?_map, List.getD_eq_getElem?_getD]
      have hsome : i < s.slots.length := by omega
      simp [hsome]
    have hg6 : s.goal.getD 6 0 = if s.mode == 2 then 1 else 0 := by
      unfold OtherSpec.goal
      have hlen : (s.slots.map Int.ofNat).length = 6 := by simp [hsl_len6]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hlen]
    refine ⟨hs0, hs1, hs2, htag_sum 1 (Or.inl rfl), htag_sum 2 (Or.inr (Or.inl rfl)),
      htag_sum 3 (Or.inr (Or.inr rfl)), ?_⟩
    rw [hr7, hg_get 0 (by decide), hg_get 1 (by decide), hg_get 2 (by decide),
      hg_get 3 (by decide), hg_get 4 (by decide), hg_get 5 (by decide), hg6]
    simp only [otherFlowVal, sum_add_distrib, ← mul_sum]
    have cast_sum (f : α → ℕ) : (∑ v ∈ U, (f v : ℤ)) = ((∑ v ∈ U, f v : ℕ) : ℤ) :=
      (Nat.cast_sum U f).symm
    have cast_ite (P : α → Prop) [DecidablePred P] :
        (∑ v ∈ U, (if P v then (1 : ℤ) else 0)) = ((∑ v ∈ U, if P v then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; refine sum_congr rfl fun v _ => by split_ifs <;> rfl
    simp only [cast_sum, cast_ite, hs0, hs1, hs2, htag_sum 1 (Or.inl rfl),
      htag_sum 2 (Or.inr (Or.inl rfl)), htag_sum 3 (Or.inr (Or.inr rfl)), hroot_sum]
    change _ = _
    by_cases hm2 : s.mode = 2 <;> simp [hm2]
  obtain ⟨hs0_sum, hs1_sum, hs2_sum, ht1_sum, ht2_sum, ht3_sum, hslot_sums⟩ := hslot_all
  
  have hU_lo : ∀ v ∈ U, lo ≤ G.numTrianglesAtVertex v := fun v hv => hlo v (mem_sdiff.mp hv).1
  have hU_excl : ∀ v ∈ U, G.numTrianglesAtVertex v ∉ s.pivots := fun v hv hm => by
    have htimg : G.numTrianglesAtVertex v ∈ (pivots G).image G.numTrianglesAtVertex :=
      hpiv_list.2 ▸ List.mem_toFinset.mpr hm
    obtain ⟨q, hqp, hqt⟩ := mem_image.mp htimg
    exact (mem_sdiff.mp hv).2 (hinj (hpiv_sub hqp) (mem_sdiff.mp hv).1 hqt ▸ hqp)
  obtain ⟨vs, hvs_nd, hvs_set, hvs_le⟩ :=
    expectedRanks_matching (hinj.mono sdiff_subset) hU_card hU_lo hU_excl
  have hranks_eq' : cert.ranks.map Rank.number = expectedRanks lo n s.pivots := by
    dsimp only [lo, n, m, pet]; simpa only [beq_iff_eq] using hranks_eq
  rw [← hranks_eq'] at hvs_le
  have hrf : List.Forall₂ (fun rk v => rk.number ≤ G.numTrianglesAtVertex v ∧
      (rk.number = lo → lo ∈ U.image G.numTrianglesAtVertex → G.numTrianglesAtVertex v = lo))
      cert.ranks vs :=
    List.forall₂_map_left_iff.mp hvs_le
  
  have hno_double : ∀ {v : α}, v ∈ U → vroot v = 0 →
      ¬ ∃ c : α → Bool,
        (∀ b, Feasible G (insert v (side ((core G).erase v) c b))) ∧
        (insert v (side ((core G).erase v) c false)).card +
          (insert v (side ((core G).erase v) c true)).card = (core G).card + 1 := by
    intro v hvU hvrt ⟨c, hfeas, hsum⟩
    have hvC : v ∈ core G := (mem_sdiff.mp hvU).1
    obtain ⟨k, hk⟩ := hodd
    by_cases hm2 : s.mode = 2
    · obtain ⟨_, hyC, hzC, hry, hrz, hyz, hNy, _, _, _⟩ := hpet_data hm2
      have hvr : v ≠ r_pet := fun e => by simp [vroot, hm2, e] at hvrt
      have hN : ∀ w, G.Adj y_pet w → w = r_pet ∨ w = z_pet := fun w hw => by
        have hm : w ∈ ({r_pet, z_pet} : Finset α) := hNy ▸ (G.mem_neighborFinset ..).mpr hw
        simpa using hm
      obtain ⟨SA, SB, hFA, hFB, hAB⟩ := petal_augments_double G hvr hyC hzC hry.symm hyz hrz.ne hN hfeas hvC hsum
      have hA := hno_le SA hFA; have hB := hno_le SB hFB
      have hcm : (core G).card = s.h - 2 := by rw [hcore_card]; dsimp only [m, pet]; simp [hm2]; omega
      omega
    · have hA := hno_le _ (hfeas false); have hB := hno_le _ (hfeas true)
      have hcm : (core G).card = s.h - 1 := by rw [hcore_card]; dsimp only [m, pet]; simp [hm2]
      omega
  
  have hbound_each : List.Forall₂
      (fun rk v => rk.bound ≤ Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card +
        otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v))
      cert.ranks vs := by
    have hmem_pair : List.Forall₂
        (fun rk v => rk ∈ cert.ranks ∧ v ∈ U ∧ rk.number ≤ G.numTrianglesAtVertex v ∧
          (rk.number = lo → lo ∈ U.image G.numTrianglesAtVertex → G.numTrianglesAtVertex v = lo))
        cert.ranks vs := by
      have h1 : ∀ (l₁ : List Rank) (l₂ : List α),
          List.Forall₂ (fun rk v => rk.number ≤ G.numTrianglesAtVertex v ∧
            (rk.number = lo → lo ∈ U.image G.numTrianglesAtVertex → G.numTrianglesAtVertex v = lo)) l₁ l₂ →
          (∀ rk ∈ l₁, rk ∈ cert.ranks) → (∀ v ∈ l₂, v ∈ U) →
          List.Forall₂ (fun rk v => rk ∈ cert.ranks ∧ v ∈ U ∧ rk.number ≤ G.numTrianglesAtVertex v ∧
            (rk.number = lo → lo ∈ U.image G.numTrianglesAtVertex → G.numTrianglesAtVertex v = lo)) l₁ l₂ := by
        intro l₁ l₂ h
        induction h with
        | nil => intros; exact .nil
        | @cons a b l₁ l₂ hab _ ih =>
          intro h1 h2
          exact .cons ⟨h1 a (List.mem_cons_self ..), h2 b (List.mem_cons_self ..), hab.1, hab.2⟩
            (ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx)))
      exact h1 cert.ranks vs hrf (fun _ h => h) (fun v hv => by
        change v ∈ core G \ pivots G; rw [← hvs_set]; exact List.mem_toFinset.mpr hv)
    refine hmem_pair.imp fun {rk v} ⟨hrk_mem, hvU, hrk_le, hrk_pin⟩ => ?_
    have hvC : v ∈ core G := (mem_sdiff.mp hvU).1
    have hv_notP : v ∉ pivots G := (mem_sdiff.mp hvU).2
    
    have hva_le1 : va v ≤ 1 := by
      have hsub : ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0).image G.numTrianglesAtVertex ⊆ {1} := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        have hqP := (mem_filter.mp (mem_filter.mp hq).1).1
        have hvq := (mem_filter.mp (mem_filter.mp hq).1).2
        have hov := ind_pivot_overlap_slots G (hPind_sub hqP) (hP_deg q hqP).2 (hpiv_le3 q (hPind_sub hqP)).1
        have hv_in : v ∈ (G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 0 :=
          mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq.symm, (mem_filter.mp hq).2⟩
        have hpos : 0 < ((G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 0).card := card_pos.mpr ⟨v, hv_in⟩
        have hfst := congrArg Prod.fst hov; dsimp only at hfst
        by_cases h1 : G.numTrianglesAtVertex q = 1
        · exact mem_singleton.mpr h1
        · by_cases h2 : G.numTrianglesAtVertex q = 2
          · rw [ite_eq_right h1, ite_eq_left h2] at hfst; rw [hfst] at hpos; omega
          · rw [ite_eq_right h1, ite_eq_right h2] at hfst; rw [hfst] at hpos; omega
      have hinj' : Set.InjOn G.numTrianglesAtVertex ↑((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0) :=
        hinj.mono (fun q hq => hpiv_sub (hPind_sub (mem_filter.mp (mem_filter.mp hq).1).1))
      dsimp only [va]; rw [← card_image_of_injOn hinj']
      exact (card_le_card hsub).trans (by simp)
    have hvb_le2 : vb v ≤ 2 := by
      have hsub : ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1).image G.numTrianglesAtVertex ⊆ {1, 2} := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        have hqP := (mem_filter.mp (mem_filter.mp hq).1).1
        have hvq := (mem_filter.mp (mem_filter.mp hq).1).2
        have hov := ind_pivot_overlap_slots G (hPind_sub hqP) (hP_deg q hqP).2 (hpiv_le3 q (hPind_sub hqP)).1
        have hv_in : v ∈ (G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 1 :=
          mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq.symm, (mem_filter.mp hq).2⟩
        have hpos : 0 < ((G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 1).card := card_pos.mpr ⟨v, hv_in⟩
        have hsnd := congrArg (fun p => p.2.1) hov; dsimp only at hsnd
        by_cases h1 : G.numTrianglesAtVertex q = 1
        · simp [h1]
        · by_cases h2 : G.numTrianglesAtVertex q = 2
          · simp [h2]
          · simp only [h1, h2, ↓reduceIte] at hsnd; rw [hsnd] at hpos; omega
      have hinj' : Set.InjOn G.numTrianglesAtVertex ↑((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1) :=
        hinj.mono (fun q hq => hpiv_sub (hPind_sub (mem_filter.mp (mem_filter.mp hq).1).1))
      dsimp only [vb]; rw [← card_image_of_injOn hinj']
      exact (card_le_card hsub).trans card_le_two
    have hvc_le2 : vc v ≤ 2 := by
      have hsub : ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2).image G.numTrianglesAtVertex ⊆ {2, 3} := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        have hqP := (mem_filter.mp (mem_filter.mp hq).1).1
        have hvq := (mem_filter.mp (mem_filter.mp hq).1).2
        have hov := ind_pivot_overlap_slots G (hPind_sub hqP) (hP_deg q hqP).2 (hpiv_le3 q (hPind_sub hqP)).1
        have hv_in : v ∈ (G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 2 :=
          mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq.symm, (mem_filter.mp hq).2⟩
        have hpos : 0 < ((G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 2).card := card_pos.mpr ⟨v, hv_in⟩
        have hthd := congrArg (fun p => p.2.2) hov; dsimp only at hthd
        by_cases h1 : G.numTrianglesAtVertex q = 1
        · simp only [h1, ↓reduceIte] at hthd; rw [hthd] at hpos; omega
        · by_cases h2 : G.numTrianglesAtVertex q = 2
          · simp [h2]
          · have h3 := (hpiv_le3 q (hPind_sub hqP)).2; have h1' := (hpiv_le3 q (hPind_sub hqP)).1
            simp [show G.numTrianglesAtVertex q = 3 by omega]
      have hinj' : Set.InjOn G.numTrianglesAtVertex ↑((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2) :=
        hinj.mono (fun q hq => hpiv_sub (hPind_sub (mem_filter.mp (mem_filter.mp hq).1).1))
      dsimp only [vc]; rw [← card_image_of_injOn hinj']
      exact (card_le_card hsub).trans card_le_two
    have hva_le : va v ≤ min 1 (s.slots.getD 0 0) :=
      le_min hva_le1 (hs0_sum ▸ single_le_sum (fun _ _ => Nat.zero_le _) hvU)
    have hvb_le : vb v ≤ min 2 (s.slots.getD 1 0) :=
      le_min hvb_le2 (hs1_sum ▸ single_le_sum (fun _ _ => Nat.zero_le _) hvU)
    have hvc_le : vc v ≤ min 2 (s.slots.getD 2 0) :=
      le_min hvc_le2 (hs2_sum ▸ single_le_sum (fun _ _ => Nat.zero_le _) hvU)
    have hP_ov : ∀ q ∈ P_v v, (N_U v ∩ G.neighborFinset q).card ≤ 2 := fun q hq => by
      have hqP := (mem_filter.mp hq).1; have hvq := (mem_filter.mp hq).2
      have hsub : N_U v ∩ G.neighborFinset q ⊆ (G.neighborFinset q).erase v := fun u hu =>
        mem_erase.mpr ⟨fun e => ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hu).1).1).ne e.symm,
          (mem_inter.mp hu).2⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm), G.card_neighborFinset_eq_degree,
        (hP_deg q hqP).1] at hle
      exact hle
    have habc_eq : va v + vb v + vc v = (P_v v).card := by
      have hpart : P_v v = ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0) ∪
          ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1) ∪
          ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2) := by
        ext q; simp only [mem_union, mem_filter]
        constructor
        · intro hq
          have hle := hP_ov q hq
          have h3 : (N_U v ∩ G.neighborFinset q).card = 0 ∨ (N_U v ∩ G.neighborFinset q).card = 1 ∨
              (N_U v ∩ G.neighborFinset q).card = 2 := by omega
          rcases h3 with h | h | h
          · exact Or.inl (Or.inl ⟨hq, h⟩)
          · exact Or.inl (Or.inr ⟨hq, h⟩)
          · exact Or.inr ⟨hq, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd01 : Disjoint ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0)
          ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1) :=
        Finset.disjoint_left.mpr fun q h0 h1 => by have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
      have hd012 : Disjoint (((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0) ∪
          ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1))
          ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2) :=
        Finset.disjoint_left.mpr fun q h01 h2 => by
          have := (mem_filter.mp h2).2
          rcases mem_union.mp h01 with h0 | h1
          · have := (mem_filter.mp h0).2; omega
          · have := (mem_filter.mp h1).2; omega
      conv_rhs => rw [hpart, card_union_of_disjoint hd012, card_union_of_disjoint hd01]
    have habc_le3 : va v + vb v + vc v ≤ 3 := by
      rw [habc_eq]
      have hsub : (P_v v).image G.numTrianglesAtVertex ⊆ {1, 2, 3} := by
        intro t ht; obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        have := hpiv_le3 q (hPind_sub (mem_filter.mp hq).1)
        simp only [mem_insert, mem_singleton]; omega
      have hinj' : Set.InjOn G.numTrianglesAtVertex ↑(P_v v) :=
        hinj.mono fun q hq => hpiv_sub (hPind_sub (mem_filter.mp hq).1)
      rw [← card_image_of_injOn hinj']
      exact (card_le_card hsub).trans card_le_three
    have hvtag_le3 : vtag v ≤ 3 := by dsimp only [vtag]; split_ifs <;> omega
    have hvtag_ok : ¬ ((vtag v = 1 ∧ s.slots.getD 3 0 = 0) ∨ (vtag v = 2 ∧ s.slots.getD 4 0 = 0) ∨
        (vtag v = 3 ∧ s.slots.getD 5 0 = 0)) := by
      rintro (⟨h1, hz⟩ | ⟨h2, hz⟩ | ⟨h3, hz⟩)
      · have hle := single_le_sum (f := fun u => if vtag u = 1 then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) hvU
        rw [ht1_sum, hz, ite_eq_left h1] at hle; omega
      · have hle := single_le_sum (f := fun u => if vtag u = 2 then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) hvU
        rw [ht2_sum, hz, ite_eq_left h2] at hle; omega
      · have hle := single_le_sum (f := fun u => if vtag u = 3 then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) hvU
        rw [ht3_sum, hz, ite_eq_left h3] at hle; omega
    have hvroot_le : vroot v ≤ if pet then 1 else 0 := by
      dsimp only [vroot, pet]; by_cases hm2 : s.mode = 2 <;> simp [hm2]; split_ifs <;> omega
    have hvleaf_le : vleaf v ≤ if stub then 1 else 0 := by
      dsimp only [vleaf, stub]; by_cases hm1 : s.mode = 1 <;> simp [hm1]; split_ifs <;> omega
    have hnot_rl : ¬ (vroot v = 1 ∧ vleaf v = 1) := by
      dsimp only [vroot, vleaf]; rintro ⟨h1, h2⟩; split_ifs at h1; split_ifs at h2; omega
    have hk_le : (N_U v).card ≤ n - 1 := by
      have hsub : N_U v ⊆ U.erase v := fun u hu =>
        mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hu).1).ne.symm, (mem_inter.mp hu).2⟩
      have := card_le_card hsub
      rw [card_erase_of_mem hvU, hU_card] at this; exact this
    
    set j := va v + vb v + vc v + (if vtag v = 1 then 2 else if vtag v = 0 then 0 else 1)
    have hdeg_core : (coreNeighbors G v).card = (N_U v).card + j := by
      have hpart_cn : coreNeighbors G v = N_U v ∪ P_v v ∪
          (if s.adjacent then ({p₁, p₂} : Finset α).filter (G.Adj v) else ∅) := by
        ext u; simp only [coreNeighbors, N_U, P_v, mem_union, mem_filter, mem_inter, G.mem_neighborFinset]
        rw [hcore_part]; simp only [mem_union]
        by_cases ha : s.adjacent = true
        · simp only [ha, ↓reduceIte, mem_filter]
          constructor
          · rintro ⟨((h | h) | h), hv⟩
            · exact Or.inl (Or.inl ⟨hv, h⟩)
            · exact Or.inl (Or.inr ⟨h, hv⟩)
            · exact Or.inr ⟨h, hv⟩
          · rintro ((⟨hv, h⟩ | ⟨h, hv⟩) | ⟨h, hv⟩)
            · exact ⟨Or.inl (Or.inl h), hv⟩
            · exact ⟨Or.inl (Or.inr h), hv⟩
            · exact ⟨Or.inr h, hv⟩
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, notMem_empty, or_false]
          constructor
          · rintro ⟨h | h, hv⟩
            · exact Or.inl ⟨hv, h⟩
            · exact Or.inr ⟨h, hv⟩
          · rintro (⟨hv, h⟩ | ⟨h, hv⟩)
            · exact ⟨Or.inl h, hv⟩
            · exact ⟨Or.inr h, hv⟩
      have hdis1 : Disjoint (N_U v) (P_v v) := hUP.mono inter_subset_right (filter_subset ..)
      have hdis2 : Disjoint (N_U v ∪ P_v v) (if s.adjacent then ({p₁, p₂} : Finset α).filter (G.Adj v) else ∅) := by
        by_cases ha : s.adjacent = true
        · obtain ⟨hp1U, hp2U, hp1P, hp2P, _⟩ := hadj_hyp ha
          simp only [ha, ↓reduceIte]
          exact Finset.disjoint_right.mpr fun u hu => by
            have hu12 := (mem_filter.mp hu).1; simp only [mem_insert, mem_singleton] at hu12
            simp only [mem_union, not_or]
            rcases hu12 with rfl | rfl
            · exact ⟨fun h => hp1U (mem_inter.mp h).2, fun h => hp1P (mem_filter.mp h).1⟩
            · exact ⟨fun h => hp2U (mem_inter.mp h).2, fun h => hp2P (mem_filter.mp h).1⟩
        · simp [ha]
      have hadj_cnt : (if s.adjacent then ({p₁, p₂} : Finset α).filter (G.Adj v) else ∅).card =
          if vtag v = 1 then 2 else if vtag v = 0 then 0 else 1 := by
        by_cases ha : s.adjacent = true
        · obtain ⟨hp1U, hp2U, _, _, hp12, hwU, hyU, hzU, hwy, hwz, hyz, hN1, hN2, _, _⟩ := hadj_hyp ha
          simp only [ha, ↓reduceIte]
          have h1_iff : G.Adj v p₁ ↔ v = w ∨ v = y := by
            rw [G.adj_comm, ← G.mem_neighborFinset, hN1]; simp only [mem_insert, mem_singleton]
            exact ⟨fun h => h.elim (fun e => (hp2U (e ▸ hvU)).elim) id, Or.inr⟩
          have h2_iff : G.Adj v p₂ ↔ v = w ∨ v = z := by
            rw [G.adj_comm, ← G.mem_neighborFinset, hN2]; simp only [mem_insert, mem_singleton]
            exact ⟨fun h => h.elim (fun e => (hp1U (e ▸ hvU)).elim) id, Or.inr⟩
          rw [filter_insert, filter_singleton]
          by_cases hvw : v = w
          · have ht : vtag v = 1 := by simp [vtag, ha, hvw]
            rw [ht, ite_eq_left (h1_iff.mpr (Or.inl hvw)), ite_eq_left (h2_iff.mpr (Or.inl hvw))]
            simp [hp12]
          · by_cases hvy : v = y
            · have ht : vtag v = 2 := by simp [vtag, ha, hvy, hwy.symm]
              rw [ht, ite_eq_left (h1_iff.mpr (Or.inr hvy)), ite_eq_right (fun h => (h2_iff.mp h).elim hvw (fun e => hyz (hvy.symm.trans e)))]
              simp
            · by_cases hvz : v = z
              · have ht : vtag v = 3 := by simp [vtag, ha, hvz, hwz.symm, hyz.symm]
                rw [ht, ite_eq_right (fun h => (h1_iff.mp h).elim hvw hvy), ite_eq_left (h2_iff.mpr (Or.inr hvz))]
                simp
              · have ht : vtag v = 0 := by simp [vtag, ha, hvw, hvy, hvz]
                rw [ht, ite_eq_right (fun h => (h1_iff.mp h).elim hvw hvy), ite_eq_right (fun h => (h2_iff.mp h).elim hvw hvz)]
                simp
        · have : vtag v = 0 := by simp [vtag, ha]
          simp [ha, this]
      rw [hpart_cn, card_union_of_disjoint hdis2, card_union_of_disjoint hdis1, ← habc_eq, hadj_cnt]
      dsimp only [j]; omega
    have hd_le : (N_U v).card + j ≤ m - 1 := by
      rw [← hdeg_core]
      have hsub : coreNeighbors G v ⊆ (core G).erase v := fun u hu =>
        mem_erase.mpr ⟨((mem_filter.mp hu).2).ne.symm, (mem_filter.mp hu).1⟩
      have := card_le_card hsub; rw [card_erase_of_mem hvC, hcore_card] at this; exact this
    have hv_no_ext : vroot v = 0 → vleaf v = 0 → G.neighborFinset v = coreNeighbors G v := fun hrt hlf => by
      rcases hmode with hm0 | hm1 | hm2
      · exact hplain hm0 v hvC
      · exact (hstub_data hm1).2.2.2.2.2.2 v hvC fun e => by simp [vleaf, hm1, e] at hlf
      · exact (hpet_data hm2).2.2.2.2.2.2.2.2.2 v hvC fun e => by simp [vroot, hm2, e] at hrt
    have hnot_dlt4 : ¬ (vroot v = 0 ∧ vleaf v = 0 ∧ (N_U v).card + j < 4) := by
      rintro ⟨hrt, hlf, hlt4⟩
      rw [← hdeg_core] at hlt4
      have hcn_eq := hv_no_ext hrt hlf
      have hd_ge3 : 3 ≤ G.degree v := (mem_core G).mp hvC
      have hd_eq : G.degree v = (coreNeighbors G v).card := by rw [← hcn_eq, G.card_neighborFinset_eq_degree]
      have hd3 : G.degree v = 3 := by omega
      exact hv_notP ((mem_pivots G).mpr ⟨hvC, hd3, hcn_eq.symm⟩)
    have hnot_leaf_d : ¬ (vleaf v = 1 ∧ (N_U v).card + j ≠ 2) := by
      rintro ⟨hlf, hne2⟩
      have hm1 : s.mode = 1 ∧ v = stub_v := by dsimp only [vleaf] at hlf; split_ifs at hlf with h; exact h
      rw [← hdeg_core, hm1.2, (hstub_data hm1.1).2.2.2.1] at hne2; exact hne2 rfl
    have hnot_root_d : ¬ (vroot v = 1 ∧ (N_U v).card + j < 1) := by
      rintro ⟨hrt, hlt1⟩
      have hm2 : s.mode = 2 ∧ v = r_pet := by dsimp only [vroot] at hrt; split_ifs at hrt with h; exact h
      obtain ⟨_, hyC, hzC, hry, hrz, hyz, hNy, hNz, hNr, _⟩ := hpet_data hm2.1
      
      have hge2 : 2 ≤ G.numTrianglesAtVertex r_pet := by
        have := hlo r_pet (hm2.2 ▸ hvC); dsimp only [lo, pet] at this; simpa [hm2.1] using this
      have hsub_t : trianglesThrough G r_pet ⊆ {({r_pet, y_pet, z_pet} : Finset α)} := by
        intro t ht
        obtain ⟨u₁, u₂, hr1, hr2, h12, rfl⟩ := triangle_shape G ht
        have hcn0 : coreNeighbors G r_pet = ∅ := card_eq_zero.mp (by rw [← hm2.2, hdeg_core]; omega)
        have h1notC : u₁ ∉ core G := fun h => by
          have : u₁ ∈ coreNeighbors G r_pet := mem_filter.mpr ⟨h, hr1⟩
          rw [hcn0] at this; exact notMem_empty _ this
        have h2notC : u₂ ∉ core G := fun h => by
          have : u₂ ∈ coreNeighbors G r_pet := mem_filter.mpr ⟨h, hr2⟩
          rw [hcn0] at this; exact notMem_empty _ this
        have h1m : u₁ ∈ ({y_pet, z_pet} : Finset α) := hNr ▸ mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hr1, h1notC⟩
        have h2m : u₂ ∈ ({y_pet, z_pet} : Finset α) := hNr ▸ mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hr2, h2notC⟩
        simp only [mem_insert, mem_singleton] at h1m h2m ⊢
        rcases h1m with hu1 | hu1 <;> rcases h2m with hu2 | hu2 <;> subst u₁ <;> subst u₂
        · exact (h12.ne rfl).elim
        · rfl
        · congr 1; exact pair_comm z_pet y_pet
        · exact (h12.ne rfl).elim
      have hle1 : G.numTrianglesAtVertex r_pet ≤ 1 := (card_le_card hsub_t).trans (by simp)
      omega
    have hnot_k_bounds : ¬ ((0 < vb v ∧ (1 > (N_U v).card ∨ 1 > n - 1 - (N_U v).card)) ∨
        (0 < vc v ∧ 2 > (N_U v).card) ∨ (0 < va v ∧ 2 > n - 1 - (N_U v).card)) := by
      have hv_notNU : v ∉ N_U v := fun h => ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1).ne rfl
      have hcompl_card : (U \ insert v (N_U v)).card = n - 1 - (N_U v).card := by
        rw [card_sdiff_of_subset (insert_subset hvU inter_subset_right), card_insert_of_notMem hv_notNU, hU_card]; omega
      rintro (⟨hb, h1 | h2⟩ | ⟨hc, h2⟩ | ⟨ha, h2⟩)
      · obtain ⟨q, hq⟩ := card_pos.mp hb
        have hov1 := (mem_filter.mp hq).2
        have : 1 ≤ (N_U v).card := by rw [← hov1]; exact card_le_card inter_subset_left
        omega
      · obtain ⟨q, hq⟩ := card_pos.mp hb
        have hqP := (mem_filter.mp (mem_filter.mp hq).1).1; have hvq := (mem_filter.mp (mem_filter.mp hq).1).2
        have hov1 := (mem_filter.mp hq).2
        have hsub : (G.neighborFinset q) \ insert v (N_U v) ⊆ U \ insert v (N_U v) :=
          sdiff_subset_sdiff (hP_deg q hqP).2 Subset.rfl
        have hle := card_le_card hsub
        have hinter : (G.neighborFinset q ∩ insert v (N_U v)).card = 2 := by
          have heq : G.neighborFinset q ∩ insert v (N_U v) = insert v (N_U v ∩ G.neighborFinset q) := by
            ext x; simp only [mem_inter, mem_insert]; constructor
            · rintro ⟨hxq, rfl | hxN⟩; exact Or.inl rfl; exact Or.inr ⟨hxN, hxq⟩
            · rintro (rfl | ⟨hxN, hxq⟩); exact ⟨(G.mem_neighborFinset ..).mpr hvq.symm, Or.inl rfl⟩; exact ⟨hxq, Or.inr hxN⟩
          rw [heq, card_insert_of_notMem (fun h => hv_notNU (mem_inter.mp h).1), hov1]
        have hsdiff := card_sdiff_add_card_inter (G.neighborFinset q) (insert v (N_U v))
        rw [G.card_neighborFinset_eq_degree, (hP_deg q hqP).1, hinter] at hsdiff
        rw [hcompl_card] at hle; omega
      · obtain ⟨q, hq⟩ := card_pos.mp hc
        have hov2 := (mem_filter.mp hq).2
        have : 2 ≤ (N_U v).card := by rw [← hov2]; exact card_le_card inter_subset_left
        omega
      · obtain ⟨q, hq⟩ := card_pos.mp ha
        have hqP := (mem_filter.mp (mem_filter.mp hq).1).1; have hvq := (mem_filter.mp (mem_filter.mp hq).1).2
        have hov0 := (mem_filter.mp hq).2
        have hsub : (G.neighborFinset q) \ insert v (N_U v) ⊆ U \ insert v (N_U v) :=
          sdiff_subset_sdiff (hP_deg q hqP).2 Subset.rfl
        have hle := card_le_card hsub
        have hinter : (G.neighborFinset q ∩ insert v (N_U v)).card = 1 := by
          have heq : G.neighborFinset q ∩ insert v (N_U v) = {v} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]; constructor
            · rintro ⟨hxq, rfl | hxN⟩; rfl
              · have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxN, hxq⟩⟩; omega
            · rintro rfl; exact ⟨(G.mem_neighborFinset ..).mpr hvq.symm, Or.inl rfl⟩
          rw [heq, card_singleton]
        have hsdiff := card_sdiff_add_card_inter (G.neighborFinset q) (insert v (N_U v))
        rw [G.card_neighborFinset_eq_degree, (hP_deg q hqP).1, hinter] at hsdiff
        rw [hcompl_card] at hle; omega
    
    have hm_eq : (s.h - 1 - if s.mode = 2 then 1 else 0) = m := by dsimp only [m, pet]; simp only [beq_iff_eq]
    have hn_eq : (s.h - 1 - if s.mode = 2 then 1 else 0) - s.pivots.length = n := by rw [hm_eq]
    have hopt := (natAll_iff ..).mp hokOpts (va v) hva_le
    have hopt := (natAll_iff ..).mp hopt (vb v) hvb_le
    have hopt := (natAll_iff ..).mp hopt (vc v) hvc_le
    simp only [show ¬ (va v + vb v + vc v > 3) by omega, ↓reduceIte] at hopt
    have hopt := (natAll_iff ..).mp hopt (vtag v) hvtag_le3
    simp only [hvtag_ok, ↓reduceIte] at hopt
    have hopt := (natAll_iff ..).mp hopt (vroot v) (by simpa only [pet, beq_iff_eq] using hvroot_le)
    have hopt := (natAll_iff ..).mp hopt (vleaf v) (by simpa only [stub, beq_iff_eq] using hvleaf_le)
    simp only [hnot_rl, ↓reduceIte] at hopt
    have hopt := (natAll_iff ..).mp hopt (N_U v).card (by rwa [hn_eq])
    rw [hm_eq] at hopt
    rw [ite_eq_right (show ¬ ((N_U v).card + j > m - 1) by omega), ite_eq_right hnot_dlt4,
      ite_eq_right hnot_leaf_d, ite_eq_right hnot_root_d, ite_eq_right hnot_k_bounds] at hopt
    have hrk_ok := (List.all_eq_true.mp hopt) rk hrk_mem
    
    have hcap_ge : G.numTrianglesAtVertex v ≤
        let inc := vb v + 2 * vc v + (if vtag v = 1 then 2 else if vtag v = 3 then 1 else 0)
        let cap0 := chooseF (N_U v).card 2 + inc + vroot v
        let d := (N_U v).card + j
        if vleaf v = 1 then 1
        else if vroot v = 1 then cap0
        else
          let c1 := min cap0 (if j = 0 then 3 * (d - 1) / 2 else singleCapF d)
          if j = 1 ∧ vc v = 1 then min c1 (chooseF (N_U v).card 2 + 2 - (d - 4)) else c1 := by
      dsimp only
      by_cases hlf : vleaf v = 1
      · rw [ite_eq_left hlf]
        have hm1 : s.mode = 1 ∧ v = stub_v := by dsimp only [vleaf] at hlf; split_ifs at hlf with h; exact h
        rw [hm1.2, (hstub_data hm1.1).2.2.2.2.1]
      · rw [ite_eq_right hlf]
        have hext_cap : ((trianglesThrough G v).filter fun t => ¬ t ⊆ core G).card ≤ vroot v := by
          by_cases hrt : vroot v = 1
          · rw [hrt]
            have hm2 : s.mode = 2 ∧ v = r_pet := by dsimp only [vroot] at hrt; split_ifs at hrt with h; exact h
            obtain ⟨_, hyC, hzC, hry, hrz, hyz, hNy, hNz, hNr, _⟩ := hpet_data hm2.1
            have hsub : ((trianglesThrough G v).filter fun t => ¬ t ⊆ core G) ⊆ {({r_pet, y_pet, z_pet} : Finset α)} := by
              intro t ht
              obtain ⟨htT, hnotC⟩ := mem_filter.mp ht
              obtain ⟨u₁, u₂, hv1, hv2, h12, rfl⟩ := triangle_shape G htT
              rw [hm2.2] at hv1 hv2 ⊢
              have hex_out : u₁ ∉ core G ∨ u₂ ∉ core G := by
                by_contra hall; push Not at hall
                apply hnotC; intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl; exact hm2.2 ▸ hvC; exact hall.1; exact hall.2
              have hboth : (u₁ = y_pet ∧ u₂ = z_pet) ∨ (u₁ = z_pet ∧ u₂ = y_pet) := by
                rcases hex_out with h1 | h2
                · have h1m : u₁ ∈ ({y_pet, z_pet} : Finset α) := hNr ▸ mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hv1, h1⟩
                  simp only [mem_insert, mem_singleton] at h1m
                  rcases h1m with rfl | rfl
                  · have h2m : u₂ ∈ ({r_pet, z_pet} : Finset α) := hNy ▸ (G.mem_neighborFinset ..).mpr h12
                    simp only [mem_insert, mem_singleton] at h2m
                    rcases h2m with rfl | rfl; exact (hv2.ne rfl).elim; exact Or.inl ⟨rfl, rfl⟩
                  · have h2m : u₂ ∈ ({r_pet, y_pet} : Finset α) := hNz ▸ (G.mem_neighborFinset ..).mpr h12
                    simp only [mem_insert, mem_singleton] at h2m
                    rcases h2m with rfl | rfl; exact (hv2.ne rfl).elim; exact Or.inr ⟨rfl, rfl⟩
                · have h2m : u₂ ∈ ({y_pet, z_pet} : Finset α) := hNr ▸ mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hv2, h2⟩
                  simp only [mem_insert, mem_singleton] at h2m
                  rcases h2m with rfl | rfl
                  · have h1m : u₁ ∈ ({r_pet, z_pet} : Finset α) := hNy ▸ (G.mem_neighborFinset ..).mpr h12.symm
                    simp only [mem_insert, mem_singleton] at h1m
                    rcases h1m with rfl | rfl; exact (hv1.ne rfl).elim; exact Or.inr ⟨rfl, rfl⟩
                  · have h1m : u₁ ∈ ({r_pet, y_pet} : Finset α) := hNz ▸ (G.mem_neighborFinset ..).mpr h12.symm
                    simp only [mem_insert, mem_singleton] at h1m
                    rcases h1m with rfl | rfl; exact (hv1.ne rfl).elim; exact Or.inl ⟨rfl, rfl⟩
              rcases hboth with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;> subst u₁ <;> subst u₂
              · simp
              · simp only [mem_singleton]; congr 1; exact pair_comm z_pet y_pet
            exact (card_le_card hsub).trans (by simp)
          · have hrt0 : vroot v = 0 := by dsimp only [vroot] at hrt ⊢; split_ifs at hrt ⊢ <;> omega
            have hlf0 : vleaf v = 0 := by dsimp only [vleaf] at hlf ⊢; split_ifs at hlf ⊢ <;> omega
            have hcn_eq := hv_no_ext hrt0 hlf0
            have hemp : ((trianglesThrough G v).filter fun t => ¬ t ⊆ core G) = ∅ := by
              rw [filter_eq_empty_iff]; intro t ht hnotC
              apply hnotC; intro x hx
              by_cases hxv : x = v
              · exact hxv ▸ hvC
              · have hvx : G.Adj v x := ((mem_trianglesThrough G).mp ht).1.isClique ((mem_trianglesThrough G).mp ht).2 hx (Ne.symm hxv)
                exact (mem_filter.mp (hcn_eq ▸ (G.mem_neighborFinset ..).mpr hvx)).1
            rw [hemp, card_empty]; exact Nat.zero_le _
        have hcap0_raw := split_OtherBridge_tri_cap_other G hvU hUP (fun q hq => (hP_deg q hq).2)
          (fun q hq hvq => hP_ov q (mem_filter.mpr ⟨hq, hvq⟩)) s.adjacent p₁ p₂ w y z hadj_hyp
          (vroot v) hcore_part hext_cap
        have hcap0 : G.numTrianglesAtVertex v ≤
            chooseF (N_U v).card 2 + (vb v + 2 * vc v + (if vtag v = 1 then 2 else if vtag v = 3 then 1 else 0)) + vroot v := by
          change G.numTrianglesAtVertex v ≤
            chooseF (N_U v).card 2 + vb v + 2 * vc v + (if vtag v = 1 then 2 else if vtag v = 3 then 1 else 0) + vroot v at hcap0_raw
          omega
        by_cases hrt : vroot v = 1
        · rw [ite_eq_left hrt]; exact hcap0
        · rw [ite_eq_right hrt]
          have hrt0 : vroot v = 0 := by dsimp only [vroot] at hrt ⊢; split_ifs at hrt ⊢ <;> omega
          have hlf0 : vleaf v = 0 := by dsimp only [vleaf] at hlf ⊢; split_ifs at hlf ⊢ <;> omega
          have hcn_eq := hv_no_ext hrt0 hlf0
          have hcoreTri_eq : (coreTri G v).card = G.numTrianglesAtVertex v := by
            change ((trianglesThrough G v).filter fun t => t ⊆ core G).card = (trianglesThrough G v).card
            congr 1; rw [filter_eq_self]
            intro t ht x hx
            by_cases hxv : x = v
            · exact hxv ▸ hvC
            · have hvx : G.Adj v x := ((mem_trianglesThrough G).mp ht).1.isClique ((mem_trianglesThrough G).mp ht).2 hx (Ne.symm hxv)
              exact (mem_filter.mp (hcn_eq ▸ (G.mem_neighborFinset ..).mpr hvx)).1
          have hno_dbl := hno_double hvU hrt0
          have hc1_le : G.numTrianglesAtVertex v ≤
              min (chooseF (N_U v).card 2 + (vb v + 2 * vc v + (if vtag v = 1 then 2 else if vtag v = 3 then 1 else 0)) + vroot v)
                (if j = 0 then 3 * ((N_U v).card + j - 1) / 2 else singleCapF ((N_U v).card + j)) := by
            refine le_min hcap0 ?_
            by_cases hj0 : j = 0
            · rw [ite_eq_left hj0]
              
              have hno_piv_nb : ∀ u ∈ coreNeighbors G v, ¬ (G.degree u = 3 ∧ coreNeighbors G u = G.neighborFinset u) := by
                intro u hu ⟨hd3, hcn⟩
                have hup : u ∈ pivots G := (mem_pivots G).mpr ⟨(mem_filter.mp hu).1, hd3, hcn⟩
                have hvu : G.Adj v u := (mem_filter.mp hu).2
                by_cases huP : u ∈ P_ind
                · have : 1 ≤ (P_v v).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨huP, hvu⟩⟩
                  dsimp only [j] at hj0; omega
                · have ha : s.adjacent = true := by
                    by_contra hna; apply huP; simp [P_ind, hna, hup]
                  have hu12 : u = p₁ ∨ u = p₂ := by
                    simp only [P_ind, ha, ↓reduceIte, mem_sdiff, mem_insert, mem_singleton, not_or] at huP
                    by_contra h; push Not at h; exact huP ⟨hup, h⟩
                  obtain ⟨hp1U, hp2U, _, _, _, _, _, _, _, _, _, hN1, hN2, _, _⟩ := hadj_hyp ha
                  have hv_in : v = w ∨ v = y ∨ v = z := by
                    rcases hu12 with rfl | rfl
                    · have hm : v ∈ ({p₂, w, y} : Finset α) := hN1 ▸ (G.mem_neighborFinset ..).mpr hvu.symm
                      simp only [mem_insert, mem_singleton] at hm
                      rcases hm with rfl | rfl | rfl; exact (hp2U hvU).elim; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
                    · have hm : v ∈ ({p₁, w, z} : Finset α) := hN2 ▸ (G.mem_neighborFinset ..).mpr hvu.symm
                      simp only [mem_insert, mem_singleton] at hm
                      rcases hm with rfl | rfl | rfl; exact (hp1U hvU).elim; exact Or.inl rfl; exact Or.inr (Or.inr rfl)
                  have htag_ne0 : vtag v ≠ 0 := by
                    dsimp only [vtag]
                    by_cases h1 : v = w
                    · rw [ite_eq_left ⟨ha, h1⟩]; decide
                    · by_cases h2 : v = y
                      · rw [ite_eq_right (fun h => h1 h.2), ite_eq_left ⟨ha, h2⟩]; decide
                      · have h3 : v = z := (hv_in.resolve_left h1).resolve_left h2
                        rw [ite_eq_right (fun h => h1 h.2), ite_eq_right (fun h => h2 h.2), ite_eq_left ⟨ha, h3⟩]; decide
                  dsimp only [j] at hj0
                  by_cases h1 : vtag v = 1
                  · rw [ite_eq_left h1] at hj0; omega
                  · rw [ite_eq_right h1, ite_eq_right htag_ne0] at hj0; omega
              have hnoEven : NoEvenOn G (coreNeighbors G v) := by
                intro x p hc hN he
                exact hno_dbl (even_cycle_neighborhood G hvC p hc he hN fun u hu hd3 hcn => (hno_piv_nb u hu ⟨hd3, hcn⟩).elim)
              have hcap_ev := noEven_triangle_cap G v hnoEven
              rw [hcoreTri_eq, hdeg_core] at hcap_ev; omega
            · rw [ite_eq_right hj0]
              unfold singleCapF
              by_cases hd4 : (N_U v).card + j = 4
              · rw [ite_eq_left hd4]
                by_contra! hgt4
                exact hno_dbl (degree_four_doubling G hvC (by rw [hdeg_core, hd4])
                  (by change 5 ≤ (coreTri G v).card; rw [hcoreTri_eq]; omega))
              · rw [ite_eq_right hd4, chooseF_eq]
                
                rw [← hdeg_core, ← card_powersetCard]
                have hinj' : Set.InjOn (fun t : Finset α => t.erase v) ↑(trianglesThrough G v) := fun t₁ h₁ t₂ h₂ heq => by
                  change t₁.erase v = t₂.erase v at heq
                  rw [← insert_erase ((mem_trianglesThrough G).mp h₁).2,
                    ← insert_erase ((mem_trianglesThrough G).mp h₂).2, heq]
                change (trianglesThrough G v).card ≤ _
                rw [← card_image_of_injOn hinj']
                apply card_le_card; intro e he
                obtain ⟨t, ht, rfl⟩ := mem_image.mp he
                obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp ht
                refine mem_powersetCard.mpr ⟨fun x hx => ?_, by rw [card_erase_of_mem hvt, hcl.card_eq]⟩
                obtain ⟨hxv, hxt⟩ := mem_erase.mp hx
                exact hcn_eq ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hvt hxt (Ne.symm hxv))
          by_cases hj1c1 : j = 1 ∧ vc v = 1
          · rw [ite_eq_left hj1c1]
            refine le_min hc1_le ?_
            
            obtain ⟨q, hq2⟩ := card_eq_one.mp hj1c1.2
            have hq_mem : q ∈ (P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2 :=
              hq2 ▸ mem_singleton_self q
            have hqPv := (mem_filter.mp hq_mem).1
            have hqP := (mem_filter.mp hqPv).1; have hvq := (mem_filter.mp hqPv).2
            have hq_ov2 := (mem_filter.mp hq_mem).2
            obtain ⟨a₁, a₂, ha12, ha_eq⟩ := card_eq_two.mp hq_ov2
            have ha1m : a₁ ∈ N_U v ∩ G.neighborFinset q := ha_eq ▸ by simp
            have ha2m : a₂ ∈ N_U v ∩ G.neighborFinset q := ha_eq ▸ by simp
            have huniq : ∀ x ∈ coreNeighbors G v, G.degree x = 3 → coreNeighbors G x = G.neighborFinset x → x = q := by
              intro x hx hd3 hcn
              have hxp : x ∈ pivots G := (mem_pivots G).mpr ⟨(mem_filter.mp hx).1, hd3, hcn⟩
              have hvx : G.Adj v x := (mem_filter.mp hx).2
              have htag0 : vtag v = 0 := by dsimp only [j] at hj1c1; split_ifs at hj1c1 <;> omega
              have hxP : x ∈ P_ind := by
                by_contra hnxP
                have ha : s.adjacent = true := by by_contra hna; apply hnxP; simp [P_ind, hna, hxp]
                have hx12 : x = p₁ ∨ x = p₂ := by
                  simp only [P_ind, ha, ↓reduceIte, mem_sdiff, mem_insert, mem_singleton, not_or] at hnxP
                  by_contra h; push Not at h; exact hnxP ⟨hxp, h⟩
                obtain ⟨hp1U, hp2U, _, _, _, _, _, _, _, _, _, hN1, hN2, _, _⟩ := hadj_hyp ha
                rcases hx12 with rfl | rfl
                · have hm : v ∈ ({p₂, w, y} : Finset α) := hN1 ▸ (G.mem_neighborFinset ..).mpr hvx.symm
                  simp only [mem_insert, mem_singleton] at hm
                  rcases hm with h | h | h
                  · exact hp2U (h ▸ hvU)
                  · simp [vtag, ha, h] at htag0
                  · simp only [vtag, ha, h, true_and] at htag0
                    by_cases h1 : y = w
                    · rw [ite_eq_left h1] at htag0; omega
                    · rw [ite_eq_right h1] at htag0; simp at htag0
                · have hm : v ∈ ({p₁, w, z} : Finset α) := hN2 ▸ (G.mem_neighborFinset ..).mpr hvx.symm
                  simp only [mem_insert, mem_singleton] at hm
                  rcases hm with h | h | h
                  · exact hp1U (h ▸ hvU)
                  · simp [vtag, ha, h] at htag0
                  · simp only [vtag, ha, h, true_and] at htag0
                    by_cases h1 : z = w
                    · rw [ite_eq_left h1] at htag0; omega
                    · by_cases h2 : z = y
                      · rw [ite_eq_right h1, ite_eq_left h2] at htag0; omega
                      · rw [ite_eq_right h1, ite_eq_right h2] at htag0; simp at htag0
              have hPv1 : (P_v v).card = 1 := by
                have := hj1c1.1; dsimp only [j] at this; rw [htag0] at this; omega
              obtain ⟨q', hq'⟩ := card_eq_one.mp hPv1
              have h1 : x = q' := mem_singleton.mp (hq' ▸ mem_filter.mpr ⟨hxP, hvx⟩)
              have h2 : q = q' := mem_singleton.mp (hq' ▸ hqPv)
              exact h1.trans h2.symm
            have hov_cap := overlap_two_cap G hvC
              (mem_filter.mpr ⟨hpiv_sub (hPind_sub hqP), hvq⟩)
              (mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp (mem_inter.mp ha1m).1).2).1,
                (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp ha1m).1).1⟩)
              (mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp (mem_inter.mp ha2m).1).2).1,
                (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp ha2m).1).1⟩)
              ha12 ((G.mem_neighborFinset ..).mp (mem_inter.mp ha1m).2)
              ((G.mem_neighborFinset ..).mp (mem_inter.mp ha2m).2)
              (hP_deg q hqP).1 huniq hno_dbl
            rw [hcoreTri_eq, hdeg_core, hj1c1.1, show (N_U v).card + 1 - 1 = (N_U v).card by omega,
              ← chooseF_eq] at hov_cap
            omega
          · rw [ite_eq_right hj1c1]; exact hc1_le
    
    have hpin_ok : ((if s.mode = 1 then 1 else 0) == 0 || rk.number != (if s.mode = 1 then 1 else 0) || (vleaf v == 1)) = true := by
      by_cases hm1 : s.mode = 1
      · have hlo1 : lo = 1 := by simp [lo, pet, hm1]
        by_cases hr1 : rk.number = 1
        · obtain ⟨hsvU, _, _, _, hst1, _, _⟩ := hstub_data hm1
          have h1in : 1 ∈ U.image G.numTrianglesAtVertex := mem_image.mpr ⟨stub_v, hsvU, hst1⟩
          have hvt_lo : G.numTrianglesAtVertex v = lo := hrk_pin (hr1.trans hlo1.symm) (hlo1.symm ▸ h1in)
          have hvt1 : G.numTrianglesAtVertex v = 1 := hvt_lo.trans hlo1
          have hveq : v = stub_v := hinj hvC (mem_sdiff.mp hsvU).1 (hvt1.trans hst1.symm)
          simp [hm1, vleaf, hveq]
        · simp [hm1, hr1]
      · simp [hm1]
    have hval_le_v :
        (if vroot v = 1 then chooseF n.pred s.r
         else if vleaf v = 1 then (if 0 < j then chooseF n.pred s.r else covF n s.r 2 1)
         else outsideScoreF n s.r (N_U v).card (va v) (vb v) (vc v) (vtag v)) ≤
        (A.filter fun D => v ∈ kept G (prop D)).card := by
      by_cases hrt : vroot v = 1
      · rw [ite_eq_left hrt]
        have hm2 : s.mode = 2 ∧ v = r_pet := by dsimp only [vroot] at hrt; split_ifs at hrt with h; exact h
        obtain ⟨hrU, hyC, hzC, hry, hrz, hyz, _, _, _, _⟩ := hpet_data hm2.1
        have hAv_sub : (A.filter fun D => v ∉ D) ⊆ A.filter fun D => v ∈ kept G (prop D) := by
          intro D hD
          obtain ⟨hDA, hvD⟩ := mem_filter.mp hD
          have hrD : r_pet ∉ D := hm2.2 ▸ hvD
          have hv_in : v ∈ prop D := mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hvU, hvD⟩))))))
          have hnot_out (u : α) (huC : u ∉ core G) (hu_ne : u ≠ y_pet ∨ r_pet ∉ D) : u ∉ prop D := by
            intro h; simp only [prop, mem_union, mem_sdiff, mem_filter] at h
            rcases h with (((h | h) | h) | h)
            · exact huC (mem_sdiff.mp h.1).1
            · exact huC (hpiv_sub (hPind_sub h.1))
            · have ha : s.adjacent = true := by dsimp only [adjSet] at h; by_contra hna; simp [Bool.eq_false_iff.mpr hna] at h
              obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
              have hsub12 : adjSet D ⊆ {p₁, p₂} := by
                dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> simp
              rcases mem_insert.mp (hsub12 h) with rfl | h2; exact huC (hpiv_sub hp₁); exact huC (hpiv_sub (mem_singleton.mp h2 ▸ hp₂))
            · simp only [petSet, hm2.1, hrD, and_false, ↓reduceIte, notMem_empty] at h
          refine mem_filter.mpr ⟨hDA, mem_filter.mpr ⟨hv_in, ?_⟩⟩
          have hsub2 : ({y_pet, z_pet} : Finset α) ⊆ G.neighborFinset v \ prop D :=
            insert_subset (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hm2.2.symm ▸ hry), hnot_out y_pet hyC (Or.inr hrD)⟩)
              (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hm2.2.symm ▸ hrz), hnot_out z_pet hzC (Or.inr hrD)⟩))
          exact (by rw [card_pair hyz.ne] : 2 ≤ ({y_pet, z_pet} : Finset α).card).trans (card_le_card hsub2)
        have hAv_c : (A.filter fun D => v ∉ D).card = chooseF (n - 1) s.r := by
          have h1 := card_powersetCard_inter_subset (U := U) (S := {v}) (T := ∅)
            (singleton_subset_iff.mpr hvU) (empty_subset _) (disjoint_empty_right _) s.r
          simp only [empty_subset, and_true, disjoint_singleton_left, card_singleton, card_empty,
            Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hU_card] at h1
          rw [h1, chooseF_eq]
        exact hAv_c.symm ▸ card_le_card hAv_sub
      · rw [ite_eq_right hrt]
        by_cases hlf : vleaf v = 1
        · rw [ite_eq_left hlf]
          have hm1 : s.mode = 1 ∧ v = stub_v := by dsimp only [vleaf] at hlf; split_ifs at hlf with h; exact h
          obtain ⟨hsvU, hswC, hsvw, hcn2, hst1, hNs, _⟩ := hstub_data hm1.1
          have hsw_notP : ∀ D ∈ A, stub_w ∉ prop D := fun D _ h => by
            simp only [prop, mem_union, mem_sdiff, mem_filter] at h
            rcases h with (((h | h) | h) | h)
            · exact hswC (mem_sdiff.mp h.1).1
            · exact hswC (hpiv_sub (hPind_sub h.1))
            · have ha : s.adjacent = true := by dsimp only [adjSet] at h; by_contra hna; simp [Bool.eq_false_iff.mpr hna] at h
              obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
              have hsub12 : adjSet D ⊆ {p₁, p₂} := by
                dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> simp
              rcases mem_insert.mp (hsub12 h) with rfl | h2; exact hswC (hpiv_sub hp₁); exact hswC (hpiv_sub (mem_singleton.mp h2 ▸ hp₂))
            · simp [petSet, hm1.1] at h
          
          have hadj_f : s.adjacent = false := by
            by_contra ha; simp only [Bool.not_eq_false] at ha
            obtain ⟨hp₁, _, _, ht1, _⟩ := hadj_data ha
            exact (mem_sdiff.mp hsvU).2 (hinj (hpiv_sub hp₁) (mem_sdiff.mp hsvU).1 (ht1.trans hst1.symm) ▸ hp₁)
          by_cases hjpos : 0 < j
          · rw [ite_eq_left hjpos]
            
            have hAv_sub : (A.filter fun D => v ∉ D) ⊆ A.filter fun D => v ∈ kept G (prop D) := by
              intro D hD
              obtain ⟨hDA, hvD⟩ := mem_filter.mp hD
              have hPv_pos : 0 < (P_v v).card := by
                have hvtag0 : vtag v = 0 := by simp [vtag, hadj_f]
                dsimp only [j] at hjpos
                simp only [hvtag0, zero_ne_one, ↓reduceIte, Nat.add_zero] at hjpos
                rw [← habc_eq]; omega
              obtain ⟨q, hqPv⟩ := card_pos.mp hPv_pos
              have hqP := (mem_filter.mp hqPv).1; have hvq := (mem_filter.mp hqPv).2
              have hq_in_cn : q ∈ coreNeighbors G v := mem_filter.mpr ⟨hpiv_sub (hPind_sub hqP), hvq⟩
              have hc1 : ((coreNeighbors G v).erase q).card = 1 := by
                rw [card_erase_of_mem hq_in_cn, hm1.2, hcn2]
              obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
              have hu_er : u ∈ (coreNeighbors G v).erase q := hu_eq ▸ mem_singleton_self u
              have huq : u ≠ q := ne_of_mem_erase hu_er
              have hu_cn := mem_of_mem_erase hu_er
              have hvu : G.Adj v u := (mem_filter.mp hu_cn).2
              
              have hqu : G.Adj q u := by
                have ht_pos_v : 0 < (trianglesThrough G v).card := by
                  change (trianglesThrough G stub_v).card = 1 at hst1
                  rw [hm1.2, hst1]; exact Nat.zero_lt_one
                obtain ⟨t, ht⟩ := card_pos.mp ht_pos_v
                obtain ⟨x₁, x₂, hv1, hv2, h12, rfl⟩ := triangle_shape G ht
                have hno_w (x : α) (hx : G.Adj v x) (hx_tri : x ∈ ({v, x₁, x₂} : Finset α)) : x ∈ coreNeighbors G v := by
                  by_contra hnotC
                  have hxw : x = stub_w := mem_singleton.mp (hNs ▸ mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hm1.2 ▸ hx),
                    fun hc => hnotC (mem_filter.mpr ⟨hc, hx⟩)⟩)
                  have hdeg_lt : G.degree stub_w < 3 := by
                    by_contra hge; exact hswC ((mem_core G).mpr (by omega))
                  have ht0 := hlow_zero (by omega) stub_w hdeg_lt
                  have hpos : 0 < (trianglesThrough G stub_w).card :=
                    card_pos.mpr ⟨{v, x₁, x₂}, (mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp ht).1, hxw ▸ hx_tri⟩⟩
                  change (trianglesThrough G stub_w).card = 0 at ht0; omega
                have hcn_eq' : coreNeighbors G v = {q, u} := by rw [← insert_erase hq_in_cn, hu_eq]
                have hx1 : x₁ ∈ ({q, u} : Finset α) := hcn_eq' ▸ hno_w x₁ hv1 (by simp)
                have hx2 : x₂ ∈ ({q, u} : Finset α) := hcn_eq' ▸ hno_w x₂ hv2 (by simp)
                simp only [mem_insert, mem_singleton] at hx1 hx2
                rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
                · exact (h12.ne rfl).elim
                · exact h12
                · exact h12.symm
                · exact (h12.ne rfl).elim
              have huU : u ∈ U := (hP_deg q hqP).2 ((G.mem_neighborFinset ..).mpr hqu)
              have hv_in : v ∈ prop D := mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hvU, hvD⟩))))))
              have hw_out : stub_w ∈ G.neighborFinset v \ prop D :=
                mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hm1.2.symm ▸ hsvw), hsw_notP D hDA⟩
              refine mem_filter.mpr ⟨hDA, mem_filter.mpr ⟨hv_in, ?_⟩⟩
              by_cases huD : u ∈ D
              · have hu_out : u ∈ G.neighborFinset v \ prop D :=
                  mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hvu, fun h =>
                    (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨h, huU⟩)).2 huD⟩
                have hwu : stub_w ≠ u := fun e => hswC (e ▸ (mem_sdiff.mp huU).1)
                exact (by rw [card_pair hwu] : 2 ≤ ({stub_w, u} : Finset α).card).trans
                  (card_le_card (insert_subset hw_out (singleton_subset_iff.mpr hu_out)))
              · 
                have hq_le1 : (G.neighborFinset q ∩ D).card ≤ 1 := by
                  have hsub : G.neighborFinset q ∩ D ⊆ ((G.neighborFinset q).erase v).erase u := fun x hx => by
                    obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
                    exact mem_erase.mpr ⟨fun e => huD (e ▸ hxD), mem_erase.mpr ⟨fun e => hvD (e ▸ hxD), hxq⟩⟩
                  have hle := card_le_card hsub
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hvu.ne.symm, (G.mem_neighborFinset ..).mpr hqu⟩),
                    card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm),
                    G.card_neighborFinset_eq_degree, (hP_deg q hqP).1] at hle
                  exact hle
                have hq_out : q ∈ G.neighborFinset v \ prop D :=
                  mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hvq, fun h => by
                    have hm : q ∈ prop D ∩ P_ind := mem_inter.mpr ⟨h, hqP⟩
                    rw [hprop_P D hDA] at hm; have := (mem_filter.mp hm).2; omega⟩
                have hwq : stub_w ≠ q := fun e => hswC (e ▸ hpiv_sub (hPind_sub hqP))
                exact (by rw [card_pair hwq] : 2 ≤ ({stub_w, q} : Finset α).card).trans
                  (card_le_card (insert_subset hw_out (singleton_subset_iff.mpr hq_out)))
            have hAv_c : (A.filter fun D => v ∉ D).card = chooseF (n - 1) s.r := by
              have h1 := card_powersetCard_inter_subset (U := U) (S := {v}) (T := ∅)
                (singleton_subset_iff.mpr hvU) (empty_subset _) (disjoint_empty_right _) s.r
              simp only [empty_subset, and_true, disjoint_singleton_left, card_singleton, card_empty,
                Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hU_card] at h1
              rw [h1, chooseF_eq]
            exact hAv_c.symm ▸ card_le_card hAv_sub
          · rw [ite_eq_right hjpos]
            
            have hNU2 : (N_U v).card = 2 := by have h := hdeg_core; rw [hm1.2, hcn2] at h; omega
            have hsub : ((A.filter fun D => v ∉ D) \ (A.filter fun D => Disjoint (insert v (N_U v)) D)) ⊆
                A.filter fun D => v ∈ kept G (prop D) := by
              intro D hD
              obtain ⟨hDv, hnot_dis⟩ := mem_sdiff.mp hD
              obtain ⟨hDA, hvD⟩ := mem_filter.mp hDv
              have hne : (N_U v ∩ D).Nonempty := by
                by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
                exact hnot_dis (mem_filter.mpr ⟨hDA, disjoint_insert_left.mpr ⟨hvD, disjoint_iff_inter_eq_empty.mpr hemp⟩⟩)
              obtain ⟨u, hu⟩ := hne
              have huNU := (mem_inter.mp hu).1; have huD := (mem_inter.mp hu).2
              have hv_in : v ∈ prop D := mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hvU, hvD⟩))))))
              have hw_out : stub_w ∈ G.neighborFinset v \ prop D :=
                mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hm1.2.symm ▸ hsvw), hsw_notP D hDA⟩
              have hu_out : u ∈ G.neighborFinset v \ prop D :=
                mem_sdiff.mpr ⟨(mem_inter.mp huNU).1, fun h =>
                  (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨h, (mem_inter.mp huNU).2⟩)).2 huD⟩
              have hwu : stub_w ≠ u := fun e => hswC (e ▸ (mem_sdiff.mp (mem_inter.mp huNU).2).1)
              exact mem_filter.mpr ⟨hDA, mem_filter.mpr ⟨hv_in,
                (by rw [card_pair hwu] : 2 ≤ ({stub_w, u} : Finset α).card).trans
                  (card_le_card (insert_subset hw_out (singleton_subset_iff.mpr hu_out)))⟩⟩
            have h1 := card_powersetCard_inter_subset (U := U) (S := {v}) (T := ∅)
              (singleton_subset_iff.mpr hvU) (empty_subset _) (disjoint_empty_right _) s.r
            simp only [empty_subset, and_true, disjoint_singleton_left, card_singleton, card_empty,
              Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hU_card] at h1
            have h2 := card_powersetCard_inter_subset (U := U) (S := insert v (N_U v)) (T := ∅)
              (insert_subset hvU inter_subset_right) (empty_subset _) (disjoint_empty_right _) s.r
            have hv_notNU : v ∉ N_U v := fun h => ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1).ne rfl
            simp only [empty_subset, and_true, card_insert_of_notMem hv_notNU, card_empty,
              Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hU_card, hNU2] at h2
            have hsub_c : ((A.filter fun D => v ∉ D) \ (A.filter fun D => Disjoint (insert v (N_U v)) D)).card ≥
                chooseF (n - 1) s.r - chooseF (n - 3) s.r := by
              have hle := card_le_card_sdiff_add_card (s := A.filter fun D => v ∉ D)
                (t := A.filter fun D => Disjoint (insert v (N_U v)) D)
              rw [h1, h2, show n - (2 + 1) = n - 3 by omega, ← chooseF_eq, ← chooseF_eq] at hle; omega
            have hcov : covF n s.r 2 1 = chooseF (n - 1) s.r - chooseF (n - 3) s.r := by
              unfold covF; simp [show n - 1 - 2 = n - 3 by omega]
            rw [hcov]; exact hsub_c.trans (card_le_card hsub)
        · rw [ite_eq_right hlf]
          have hos := outsideScore_le_kept G hvU hUP hP_deg s.adjacent p₁ p₂ w y z hadj_hyp prop hprop_U hprop_P hprop_adj
          simpa only [hU_card] using hos
    
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq] at hrk_ok
    have hle_val : rk.bound ≤ Int.ofNat (if vroot v = 1 then chooseF (n - 1) s.r
        else if vleaf v = 1 then (if 0 < j then chooseF (n - 1) s.r else covF n s.r 2 1)
        else outsideScoreF n s.r (N_U v).card (va v) (vb v) (vc v) (vtag v)) +
        otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v) := by
      rcases hrk_ok with (hbad | hbad) | hgood
      · exact (hbad (hrk_le.trans hcap_ge)).elim
      · rw [hpin_ok] at hbad; exact absurd hbad (by decide)
      · exact hgood
    have hval_int : Int.ofNat (if vroot v = 1 then chooseF (n - 1) s.r
        else if vleaf v = 1 then (if 0 < j then chooseF (n - 1) s.r else covF n s.r 2 1)
        else outsideScoreF n s.r (N_U v).card (va v) (vb v) (vc v) (vtag v)) ≤
        Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card :=
      Int.ofNat_le.mpr hval_le_v
    omega
  
  have hsum_ranks :
      (cert.ranks.map Rank.bound).sum ≤
      Int.ofNat (∑ v ∈ U, (A.filter fun D => v ∈ kept G (prop D)).card) +
      ∑ v ∈ U, otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v) := by
    have hsum_list : ∀ {l₁ : List Rank} {l₂ : List α} (f : α → ℤ),
        List.Forall₂ (fun rk v => rk.bound ≤ f v) l₁ l₂ →
        (l₁.map Rank.bound).sum ≤ (l₂.map f).sum := by
      intro l₁ l₂ f h; induction h with
      | nil => simp
      | cons hab _ ih => simp only [List.map_cons, List.sum_cons]; omega
    have hle := hsum_list (fun v => Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card +
      otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v)) hbound_each
    have hvs_sum : (vs.map fun v => Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card +
        otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v)).sum =
        ∑ v ∈ U, (Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card +
        otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v)) := by
      have hU_eq : U = vs.toFinset := hvs_set.symm
      rw [hU_eq, List.sum_toFinset _ hvs_nd]
    rw [hvs_sum, sum_add_distrib] at hle
    have hcast : ∑ v ∈ U, Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card =
        Int.ofNat (∑ v ∈ U, (A.filter fun D => v ∈ kept G (prop D)).card) := by
      simp only [Int.ofNat_eq_natCast, Nat.cast_sum]
    rw [← hcast]; exact hle
  
  have hupper_kept : ∑ D ∈ A, (kept G (prop D)).card ≤ chooseF n s.r * (s.h / 2) := by
    have hA_card : A.card = chooseF n s.r := by rw [card_powersetCard, hU_card, chooseF_eq]
    rw [← hA_card, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun D _ => hno_le _ (kept_feasible G (prop D))
  have hbonus_eq : s.bonus =
      Int.ofNat ((if pet then (if s.r = 0 then 0 else chooseF (n - 1) (s.r - 1)) else 0) +
        P_ind.card * pickF n s.r +
        (if s.adjacent then chooseF n s.r - chooseF (n - 3) s.r +
          (if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3)) else 0)) -
      Int.ofNat (chooseF n s.r * (s.h / 2)) := by
    unfold OtherSpec.bonus; rw [hPind_card]
  rw [hbonus_eq, ← hslot_sums] at hpos_score
  have hbk_int : Int.ofNat ((if pet then (if s.r = 0 then 0 else chooseF (n - 1) (s.r - 1)) else 0) +
      P_ind.card * pickF n s.r +
      (if s.adjacent then chooseF n s.r - chooseF (n - 3) s.r +
        (if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3)) else 0)) +
      Int.ofNat (∑ v ∈ U, (A.filter fun D => v ∈ kept G (prop D)).card) ≤
      Int.ofNat (chooseF n s.r * (s.h / 2)) := by
    simp only [Int.ofNat_eq_natCast]
    exact_mod_cast hbonus_kept.trans hupper_kept
  omega

 
theorem other_dual_caseII {h r : ℕ} {pivs : List ℕ} {adj : Bool} {cert : OtherCert}
    (hII : CaseIICore G) (hcard : (counts G).card = h) (hodd : Odd h)
    (hpiv_list : pivs.Nodup ∧ pivs.toFinset = (pivots G).image G.numTrianglesAtVertex)
    (hadj_iff : adj = true ↔ ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂)
    (hmode_shape :
      (∀ v ∈ core G, G.neighborFinset v = coreNeighbors G v) ∧
        checkOtherDual ⟨h, 0, pivs, adj, r⟩ cert = true ∨
      (∃ s ∈ core G, ∃ w ∉ core G, G.Adj s w ∧ (coreNeighbors G s).card = 2 ∧
        G.numTrianglesAtVertex s = 1 ∧ G.neighborFinset s \ core G = {w} ∧
        ∀ v ∈ core G, v ≠ s → G.neighborFinset v = coreNeighbors G v) ∧
        checkOtherDual ⟨h, 1, pivs, adj, r⟩ cert = true) :
    ∃ S : Finset α, Feasible G S ∧ (h + 1) / 2 ≤ S.card := by
  rcases hmode_shape with ⟨hpl, hc⟩ | ⟨hst, hc⟩
  · exact other_dual_core G (high := false) (s := ⟨h, 0, pivs, adj, r⟩) hc hodd (Or.inl rfl)
      (by have := hII.card_eq; simp; omega) hII.inj_counts (by simpa using hII.pos_counts)
      hpiv_list hadj_iff (fun _ => hII.low_zero) (fun _ => hpl)
      (fun h => by simp at h) (fun h => by simp at h)
  · exact other_dual_core G (high := false) (s := ⟨h, 1, pivs, adj, r⟩) hc hodd (Or.inr (Or.inl rfl))
      (by have := hII.card_eq; simp; omega) hII.inj_counts (by simpa using hII.pos_counts)
      hpiv_list hadj_iff (fun _ => hII.low_zero) (fun h => by simp at h)
      (fun _ => hst) (fun h => by simp at h)

 
theorem other_dual_petal {h r : ℕ} {pivs : List ℕ} {cert : OtherCert}
    (hP : PetalCore G) (hcard : (counts G).card = h) (hodd : Odd h)
    (hpiv_list : pivs.Nodup ∧ pivs.toFinset = (pivots G).image G.numTrianglesAtVertex)
    (hc : checkOtherDual ⟨h, 2, pivs, false, r⟩ cert = true) :
    ∃ S : Finset α, Feasible G S ∧ (h + 1) / 2 ≤ S.card := by
  have hadj_iff : false = true ↔ ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂ := by
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨p₁, hp₁, p₂, hp₂, hadj⟩
      exact ((pivots_independent_of_ge_two G hP.inj_counts hP.ge_two).2 p₁ hp₁ p₂ hp₂ hadj).elim
  obtain ⟨r_pet, hr, y, z, hy, hz, hry, hrz, hyz, hNy, hNz, hNr, hrest, _⟩ := hP.petal
  exact other_dual_core G (high := false) (s := ⟨h, 2, pivs, false, r⟩) hc hodd (Or.inr (Or.inr rfl))
    (by have := hP.card_eq; simp; omega) hP.inj_counts (by simpa using hP.ge_two)
    hpiv_list hadj_iff (fun h => absurd rfl h) (fun h => by simp at h)
    (fun h => by simp at h)
    (fun _ => ⟨r_pet, hr, y, z, hy, hz, hry, hrz, hyz, hNy, hNz, hNr, hrest⟩)

 
theorem caseII_pivot_cases (hII : CaseIICore G) :
    let I := (pivots G).image G.numTrianglesAtVertex
    let adj := ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂
    (I = {1} ∧ ¬ adj) ∨ (I = {2} ∧ ¬ adj) ∨ (I = {3} ∧ ¬ adj) ∨
    (I = {1, 2} ∧ ¬ adj) ∨ (I = {1, 2} ∧ adj) ∨ (I = {1, 3} ∧ ¬ adj) ∨
    (I = {2, 3} ∧ ¬ adj) ∨ (I = {1, 2, 3} ∧ ¬ adj) ∨ (I = {1, 2, 3} ∧ adj) := by
  classical
  dsimp only
  have hsub : (pivots G).image G.numTrianglesAtVertex ⊆ {1, 2, 3} := by
    intro t ht; obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    have h1 := hII.pos_counts p ((mem_pivots G).mp hp).1
    have h3 := pivot_triangles_le_three G hp
    simp only [mem_insert, mem_singleton]; omega
  have hne : ((pivots G).image G.numTrianglesAtVertex).Nonempty := hII.has_pivot.image _
  have hadj_imp : (∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂) →
      1 ∈ (pivots G).image G.numTrianglesAtVertex ∧ 2 ∈ (pivots G).image G.numTrianglesAtVertex := by
    rintro ⟨p₁, hp₁, p₂, hp₂, hadj⟩
    have hnt3_1 : G.numTrianglesAtVertex p₁ ≠ 3 := fun e =>
      pivot_count_three_not_adj_pivot G hII.inj_counts hp₁ hp₂ e hadj
    have hnt3_2 : G.numTrianglesAtVertex p₂ ≠ 3 := fun e =>
      pivot_count_three_not_adj_pivot G hII.inj_counts hp₂ hp₁ e hadj.symm
    have h1 := hII.pos_counts p₁ ((mem_pivots G).mp hp₁).1
    have h2 := hII.pos_counts p₂ ((mem_pivots G).mp hp₂).1
    have h3 := pivot_triangles_le_three G hp₁; have h4 := pivot_triangles_le_three G hp₂
    have hne12 : G.numTrianglesAtVertex p₁ ≠ G.numTrianglesAtVertex p₂ := fun e =>
      hadj.ne (hII.inj_counts ((mem_pivots G).mp hp₁).1 ((mem_pivots G).mp hp₂).1 e)
    by_cases hp1 : G.numTrianglesAtVertex p₁ = 1
    · exact ⟨mem_image.mpr ⟨p₁, hp₁, hp1⟩, mem_image.mpr ⟨p₂, hp₂, by omega⟩⟩
    · exact ⟨mem_image.mpr ⟨p₂, hp₂, by omega⟩, mem_image.mpr ⟨p₁, hp₁, by omega⟩⟩
  by_cases h1 : 1 ∈ (pivots G).image G.numTrianglesAtVertex <;>
  by_cases h2 : 2 ∈ (pivots G).image G.numTrianglesAtVertex <;>
  by_cases h3 : 3 ∈ (pivots G).image G.numTrianglesAtVertex
  · by_cases ha : ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by ext t; simp only [mem_insert, mem_singleton]; exact ⟨fun ht => by simpa using hsub ht, by rintro (rfl | rfl | rfl) <;> assumption⟩, ha⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_insert, mem_singleton]; exact ⟨fun ht => by simpa using hsub ht, by rintro (rfl | rfl | rfl) <;> assumption⟩, ha⟩)))))))
  · by_cases ha : ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_insert, mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (h3 ht).elim; rintro (rfl | rfl) <;> assumption, ha⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_insert, mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (h3 ht).elim; rintro (rfl | rfl) <;> assumption, ha⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_insert, mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact (h2 ht).elim; exact Or.inr rfl; rintro (rfl | rfl) <;> assumption, fun ha => h2 (hadj_imp ha).2⟩)))))
  · exact Or.inl ⟨by ext t; simp only [mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; rfl; exact (h2 ht).elim; exact (h3 ht).elim; rintro rfl; exact h1, fun ha => h2 (hadj_imp ha).2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_insert, mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact (h1 ht).elim; exact Or.inl rfl; exact Or.inr rfl; rintro (rfl | rfl) <;> assumption, fun ha => h1 (hadj_imp ha).1⟩))))))
  · exact Or.inr (Or.inl ⟨by ext t; simp only [mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact (h1 ht).elim; rfl; exact (h3 ht).elim; rintro rfl; exact h2, fun ha => h1 (hadj_imp ha).1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact (h1 ht).elim; exact (h2 ht).elim; rfl; rintro rfl; exact h3, fun ha => h1 (hadj_imp ha).1⟩))
  · obtain ⟨t, ht⟩ := hne; have := hsub ht; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> contradiction

 
theorem petal_pivot_cases (hP : PetalCore G) (hpiv : (pivots G).Nonempty) :
    let I := (pivots G).image G.numTrianglesAtVertex
    I = {2} ∨ I = {3} ∨ I = {2, 3} := by
  classical
  dsimp only
  have hsub : (pivots G).image G.numTrianglesAtVertex ⊆ {2, 3} := by
    intro t ht; obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    have h2 := hP.ge_two p ((mem_pivots G).mp hp).1
    have h3 := pivot_triangles_le_three G hp
    simp only [mem_insert, mem_singleton]; omega
  by_cases h2 : 2 ∈ (pivots G).image G.numTrianglesAtVertex <;>
  by_cases h3 : 3 ∈ (pivots G).image G.numTrianglesAtVertex
  · exact Or.inr (Or.inr (by ext t; simp only [mem_insert, mem_singleton]; exact ⟨fun ht => by simpa using hsub ht, by rintro (rfl | rfl) <;> assumption⟩))
  · exact Or.inl (by ext t; simp only [mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; rfl; exact (h3 ht).elim; rintro rfl; exact h2)
  · exact Or.inr (Or.inl (by ext t; simp only [mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact (h2 ht).elim; rfl; rintro rfl; exact h3))
  · obtain ⟨t, ht⟩ := hpiv.image G.numTrianglesAtVertex; have := hsub ht; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> contradiction

end Soundness

end WrittenOnTheWallII.GraphConjecture384b.OtherBridge
