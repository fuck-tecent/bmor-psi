import Mathlib
import Conjectures.CaccettaHaggkvist.CycleExtraction

private theorem vtrans_kemp_main {G : Type} [Group G] [Fintype G] [DecidableEq G] :
    ∀ d a : ℕ, ∀ A B P : Finset G,
      2 * Fintype.card G - (A.card + B.card) ≤ d → A.card ≤ a →
      (1 : G) ∈ A → (1 : G) ∈ B →
      (∀ a ∈ A, ∀ b ∈ B, a * b = (1 : G) → a = (1 : G) ∧ b = (1 : G)) →
      (∀ a ∈ A, ∀ b ∈ B, a * b ∈ P) →
      A.card + B.card ≤ P.card + 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
  intro a
  induction a with
  | zero =>
    intro A B P _ ha h1A _ _ _
    have : 0 < A.card := Finset.card_pos.2 ⟨1, h1A⟩
    omega
  | succ a iha =>
    intro A B P hd ha h1A h1B huniq hP
    by_cases hx : ∃ x, x ∈ A ∧ x ∈ B ∧ x ≠ 1
    · obtain ⟨x, hxA, hxB, hx1⟩ := hx
      set A1 : Finset G := A ∪ A.image (· * x) with hA1
      set A2 : Finset G := A.filter (fun a => a * x ∈ A) with hA2
      set B1 : Finset G := B.filter (fun b => x * b ∈ B) with hB1
      set B2 : Finset G := B ∪ B.image (x * ·) with hB2
      have hAc : A1.card + A2.card = 2 * A.card := by
        have e1 : A ∩ A.image (· * x) = A2.image (· * x) := by
          ext g
          simp only [Finset.mem_inter, Finset.mem_image, hA2, Finset.mem_filter]
          constructor
          · rintro ⟨hg, c, hc, rfl⟩
            exact ⟨c, ⟨hc, hg⟩, rfl⟩
          · rintro ⟨c, ⟨hc, hg⟩, rfl⟩
            exact ⟨hg, c, hc, rfl⟩
        have e2 : (A2.image (· * x)).card = A2.card :=
          Finset.card_image_of_injective _ (mul_left_injective x)
        have e3 : (A.image (· * x)).card = A.card :=
          Finset.card_image_of_injective _ (mul_left_injective x)
        have h4 : A1.card + (A ∩ A.image (· * x)).card = A.card + (A.image (· * x)).card :=
          Finset.card_union_add_card_inter A (A.image (· * x))
        rw [e1, e2, e3] at h4
        omega
      have hBc : B1.card + B2.card = 2 * B.card := by
        have e1 : B ∩ B.image (x * ·) = B1.image (x * ·) := by
          ext g
          simp only [Finset.mem_inter, Finset.mem_image, hB1, Finset.mem_filter]
          constructor
          · rintro ⟨hg, c, hc, rfl⟩
            exact ⟨c, ⟨hc, hg⟩, rfl⟩
          · rintro ⟨c, ⟨hc, hg⟩, rfl⟩
            exact ⟨hg, c, hc, rfl⟩
        have e2 : (B1.image (x * ·)).card = B1.card :=
          Finset.card_image_of_injective _ (mul_right_injective x)
        have e3 : (B.image (x * ·)).card = B.card :=
          Finset.card_image_of_injective _ (mul_right_injective x)
        have h4 : B2.card + (B ∩ B.image (x * ·)).card = B.card + (B.image (x * ·)).card :=
          Finset.card_union_add_card_inter B (B.image (x * ·))
        rw [e1, e2, e3] at h4
        omega
      -- A2 is a strict subset of A
      have hA2lt : A2.card < A.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        have hall : ∀ c ∈ A, c * x ∈ A := by
          intro c hc
          have : c ∈ A2 := by rw [heq]; exact hc
          exact (Finset.mem_filter.1 this).2
        have hpow : ∀ n : ℕ, x ^ n ∈ A := by
          intro n
          induction n with
          | zero => simpa using h1A
          | succ n ih => rw [pow_succ]; exact hall _ ih
        have hpos : 0 < orderOf x := orderOf_pos x
        have hprod : x ^ (orderOf x - 1) * x = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        exact hx1 (huniq _ (hpow _) x hxB hprod).2
      -- validity of pair 1
      have v1_1A : (1 : G) ∈ A1 := Finset.mem_union_left _ h1A
      have v1_1B : (1 : G) ∈ B1 := Finset.mem_filter.2 ⟨h1B, by simpa using hxB⟩
      have v1_u : ∀ a ∈ A1, ∀ b ∈ B1, a * b = (1 : G) → a = (1 : G) ∧ b = (1 : G) := by
        intro a' ha' b' hb' hab
        obtain ⟨hbB, hxb⟩ := Finset.mem_filter.1 hb'
        rcases Finset.mem_union.1 ha' with h | h
        · exact huniq a' h b' hbB hab
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
          exfalso
          have h2 := huniq c hc (x * b') hxb (by rw [← mul_assoc]; exact hab)
          exact hx1 (huniq x hxA b' hbB h2.2).1
      have v1_P : ∀ a ∈ A1, ∀ b ∈ B1, a * b ∈ P := by
        intro a' ha' b' hb'
        obtain ⟨hbB, hxb⟩ := Finset.mem_filter.1 hb'
        rcases Finset.mem_union.1 ha' with h | h
        · exact hP a' h b' hbB
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
          rw [mul_assoc]; exact hP c hc _ hxb
      have v2_1A : (1 : G) ∈ A2 := Finset.mem_filter.2 ⟨h1A, by simpa using hxA⟩
      have v2_1B : (1 : G) ∈ B2 := Finset.mem_union_left _ h1B
      have v2_u : ∀ a ∈ A2, ∀ b ∈ B2, a * b = (1 : G) → a = (1 : G) ∧ b = (1 : G) := by
        intro a' ha' b' hb' hab
        obtain ⟨haA, hax⟩ := Finset.mem_filter.1 ha'
        rcases Finset.mem_union.1 hb' with h | h
        · exact huniq a' haA b' h hab
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
          exfalso
          have h2 := huniq (a' * x) hax c hc (by rw [mul_assoc]; exact hab)
          exact hx1 (huniq a' haA x hxB h2.1).2
      have v2_P : ∀ a ∈ A2, ∀ b ∈ B2, a * b ∈ P := by
        intro a' ha' b' hb'
        obtain ⟨haA, hax⟩ := Finset.mem_filter.1 ha'
        rcases Finset.mem_union.1 hb' with h | h
        · exact hP a' haA b' h
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
          rw [← mul_assoc]; exact hP _ hax c hc
      by_cases hcase : A.card + B.card ≤ A2.card + B2.card
      · have := iha A2 B2 P (by omega) (by omega) v2_1A v2_1B v2_u v2_P
        omega
      · have hA1le : A1.card ≤ Fintype.card G := Finset.card_le_univ _
        have hB1le : B1.card ≤ Fintype.card G := Finset.card_le_univ _
        have := ihd (2 * Fintype.card G - (A1.card + B1.card)) (by omega) A1.card A1 B1 P
          le_rfl le_rfl v1_1A v1_1B v1_u v1_P
        omega
    · have hsub : A ∪ B ⊆ P := by
        intro g hg
        rcases Finset.mem_union.1 hg with h | h
        · simpa using hP g h 1 h1B
        · simpa using hP 1 h1A g h
      have hint : A ∩ B ⊆ {1} := by
        intro g hg
        obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hg
        by_contra hne
        exact hx ⟨g, h1, h2, by simpa using hne⟩
      have c1 := Finset.card_le_card hsub
      have c2 := Finset.card_le_card hint
      have c3 := Finset.card_union_add_card_inter A B
      simp only [Finset.card_singleton] at c2
      omega


private theorem vtrans_growth {G : Type} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) :
    ∀ k : ℕ, (∀ l : List G, 1 ≤ l.length → l.length ≤ k → (∀ x ∈ l, x ∈ S) → l.prod ≠ 1) →
      ∃ T : Finset G, (1 : G) ∈ T ∧
        (∀ u ∈ T, ∃ l : List G, l.length ≤ k ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = u) ∧
        k * S.card + 1 ≤ T.card := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨{1}, Finset.mem_singleton_self _, ?_, by simp⟩
    intro u hu
    rw [Finset.mem_singleton] at hu
    exact ⟨[], by simp, by simp, by simp [hu]⟩
  | succ k ih =>
    intro h
    obtain ⟨T, h1T, hT, hcard⟩ := ih (fun l h1 h2 => h l h1 (by omega))
    have h1S : (1 : G) ∉ S := by
      intro h1
      exact h [1] (by simp) (by simp) (by simpa using h1) (by simp)
    refine ⟨Finset.image₂ (· * ·) T (insert 1 S), ?_, ?_, ?_⟩
    · exact Finset.mem_image₂.2 ⟨1, h1T, 1, Finset.mem_insert_self _ _, mul_one 1⟩
    · intro u hu
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.1 hu
      obtain ⟨l, hl, hlS, rfl⟩ := hT a ha
      rcases Finset.mem_insert.1 hb with rfl | hbS
      · exact ⟨l, by omega, hlS, by simp⟩
      · refine ⟨l ++ [b], by simp; omega, ?_, by simp⟩
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hlS x hx
        · rw [List.mem_singleton] at hx; rw [hx]; exact hbS
    · have huniq : ∀ a ∈ T, ∀ b ∈ insert (1 : G) S, a * b = (1 : G) → a = (1 : G) ∧ b = (1 : G) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.1 hb with rfl | hbS
        · exact ⟨by simpa using hab, rfl⟩
        · exfalso
          obtain ⟨l, hl, hlS, rfl⟩ := hT a ha
          refine h (l ++ [b]) (by simp) (by simp; omega) ?_ (by simpa using hab)
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hlS x hx
          · rw [List.mem_singleton] at hx; rw [hx]; exact hbS
      have key := vtrans_kemp_main _ _ T (insert 1 S) (Finset.image₂ (· * ·) T (insert 1 S))
        le_rfl le_rfl h1T (Finset.mem_insert_self _ _) huniq
        (fun a ha b hb => Finset.mem_image₂_of_mem ha hb)
      rw [Finset.card_insert_of_notMem h1S] at key
      rw [Nat.succ_mul]
      omega

private theorem vtrans_core {G V : Type} [Group G] [Fintype G] [Fintype V] [MulAction G V]
    (A : V → V → Prop) (r : ℕ) (hr : 0 < r)
    (hA : ∀ (g : G) (x y : V), A (g • x) (g • y) ↔ A x y)
    (htrans : ∀ u v : V, ∃ g : G, g • u = v) (v0 : V)
    (hdeg : ∀ D : Finset V, (∀ w, w ∈ D ↔ A v0 w) → r ≤ D.card) :
    ∃ m, 1 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧
      ∃ f : ℕ → V, f 0 = v0 ∧ f m = v0 ∧ ∀ i < m, A (f i) (f (i + 1)) := by
  classical
  by_contra hcon
  set k := (Fintype.card V + r - 1) / r with hk
  set S : Finset G := Finset.univ.filter (fun g : G => A v0 (g • v0)) with hS
  set D : Finset V := Finset.univ.filter (fun w => A v0 w) with hD
  have hDr : r ≤ D.card := hdeg D (by intro w; simp [hD])
  obtain ⟨T, -, -, hT⟩ := vtrans_growth S k (by
    intro l h1 h2 hlS hprod
    apply hcon
    refine ⟨l.length, h1, h2, fun i => (l.take i).prod • v0, by simp, by simp [hprod], ?_⟩
    intro i hi
    show A ((l.take i).prod • v0) ((l.take (i+1)).prod • v0)
    rw [List.prod_take_succ l i hi, mul_smul, hA]
    have := hlS _ (List.getElem_mem hi)
    rw [hS, Finset.mem_filter] at this
    exact this.2)
  have hTle : T.card ≤ Fintype.card G := Finset.card_le_univ _
  set F : V → Finset G := fun w => Finset.univ.filter (fun g : G => g • v0 = w) with hF
  have hfib : ∀ w, (F w).card = (F v0).card := by
    intro w
    obtain ⟨τ, hτ⟩ := htrans v0 w
    have : F w = (F v0).image (τ * ·) := by
      ext g
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hg
        refine ⟨τ⁻¹ * g, ?_, by simp⟩
        rw [mul_smul, hg, inv_smul_eq_iff, hτ]
      · rintro ⟨a, ha, rfl⟩
        rw [mul_smul, ha, hτ]
    rw [this]
    exact Finset.card_image_of_injective _ (mul_right_injective τ)
  have hG : Fintype.card G = Fintype.card V * (F v0).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun g : G => g • v0)
      (s := Finset.univ) (t := Finset.univ) (fun x _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    rw [this, Finset.sum_congr rfl (fun w _ => hfib w), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have hSc : S.card = D.card * (F v0).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun g : G => g • v0)
      (s := S) (t := D) (by
        intro x hx
        have hx' := Finset.mem_coe.1 hx
        rw [hS, Finset.mem_filter] at hx'
        simpa [hD] using hx'.2)
    rw [this]
    have e : ∀ w ∈ D, (S.filter (fun g : G => g • v0 = w)).card = (F v0).card := by
      intro w hw
      rw [← hfib w]
      congr 1
      ext g
      simp only [hS, hF, hD, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; exact hw, h⟩
    rw [Finset.sum_congr rfl e, Finset.sum_const, smul_eq_mul]
  have hkr : Fintype.card V ≤ k * r := by
    have h1 := Nat.div_add_mod (Fintype.card V + r - 1) r
    have h2 := Nat.mod_lt (Fintype.card V + r - 1) hr
    rw [← hk] at h1
    rw [mul_comm]
    omega
  have h3 : Fintype.card V * (F v0).card ≤ k * S.card := by
    rw [hSc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (hkr.trans (Nat.mul_le_mul_left _ hDr))
  omega

theorem Conjectures.CaccettaHaggkvist.VertexTransitiveElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    let VertexTrans : Rel → Prop := fun A =>
      ∀ u v : V, ∃ σ : Equiv.Perm V, σ u = v ∧ ∀ x y : V, (A (σ x) (σ y) ↔ A x y)
    (∀ A r, Prem A r → VertexTrans A → Target A r)) := by
  classical
  intro V _ _ Rel Out Cycle Prem Target VertexTrans A r hprem hvt
  obtain ⟨hr, hloop, hdeg⟩ := hprem
  let Aut : Subgroup (Equiv.Perm V) :=
    { carrier := {σ | ∀ x y, A (σ x) (σ y) ↔ A x y}
      mul_mem' := by
        intro a b ha hb x y
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, hb]
      one_mem' := by intro x y; simp
      inv_mem' := by
        intro a ha x y
        have := ha (a⁻¹ x) (a⁻¹ y)
        simpa using this.symm }
  haveI : Fintype Aut := Fintype.ofFinite _
  obtain ⟨v0⟩ := (inferInstance : Nonempty V)
  obtain ⟨m, hm1, hmk, f, f0, fm, fstep⟩ := vtrans_core (G := Aut) A r hr
    (fun g x y => g.2 x y)
    (fun u v => by
      obtain ⟨σ, hσ, hσA⟩ := hvt u v
      exact ⟨⟨σ, hσA⟩, hσ⟩) v0
    (fun D hD => by
      refine le_trans (hdeg v0) (le_of_eq ?_)
      congr 1
      ext w
      simp [Out, hD])
  have h := Conjectures.CaccettaHaggkvist.CycleExtraction
  have h2 := (h 0 V A hloop).2 (f 0) (f 1) (m - 1) (fstep 0 (by omega))
    ⟨fun i => f (i + 1), rfl, by
      show f (m - 1 + 1) = f 0
      rw [Nat.sub_add_cancel hm1, fm, f0], fun i hi => fstep (i + 1) (by omega)⟩
  obtain ⟨l, hl2, hlm, -, hcyc⟩ := h2
  exact ⟨l, hl2, by omega, hcyc⟩

