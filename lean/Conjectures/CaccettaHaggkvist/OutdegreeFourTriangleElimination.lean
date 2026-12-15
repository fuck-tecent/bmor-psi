import Mathlib

private lemma sum_internal_out_le {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A]
    (hlo : ∀ x, ¬ A x x) (h2 : ∀ x y, A x y → ¬ A y x)
    (S : Finset V) :
    2 * ∑ x ∈ S, (S.filter (A x)).card ≤ S.card * (S.card - 1) := by
  have h1 : ∑ x ∈ S, (S.filter (A x)).card + ∑ x ∈ S, (S.filter (fun y => A y x)).card ≤
      S.card * (S.card - 1) := by
    have hpt : ∀ x ∈ S, (S.filter (A x)).card + (S.filter (fun y => A y x)).card ≤ S.card - 1 := by
      intro x hx
      have hdisj : Disjoint (S.filter (A x)) (S.filter (fun y => A y x)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact h2 x y (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
      have hsub : S.filter (A x) ∪ S.filter (fun y => A y x) ⊆ S.erase x := by
        intro y hy
        rw [Finset.mem_erase]
        rcases Finset.mem_union.mp hy with h | h
        · exact ⟨fun heq => hlo x (heq ▸ (Finset.mem_filter.mp h).2), (Finset.mem_filter.mp h).1⟩
        · exact ⟨fun heq => hlo x (heq ▸ (Finset.mem_filter.mp h).2), (Finset.mem_filter.mp h).1⟩
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Nat.le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem hx])
    calc
      ∑ x ∈ S, (S.filter (A x)).card + ∑ x ∈ S, (S.filter (fun y => A y x)).card
        = ∑ x ∈ S, ((S.filter (A x)).card + (S.filter (fun y => A y x)).card) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ _x ∈ S, (S.card - 1) := Finset.sum_le_sum hpt
      _ = S.card * (S.card - 1) := by simp
  have hswap : ∑ x ∈ S, (S.filter (fun y => A y x)).card = ∑ x ∈ S, (S.filter (A x)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  omega

private lemma no_deg_ge_two_in_four {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A]
    (hlo : ∀ x, ¬ A x x)
    (h2 : ∀ x y, A x y → ¬ A y x)
    (h3 : ∀ x y z, A x y → A y z → ¬ A z x)
    (S : Finset V) (hcard : S.card = 4)
    (hmin : ∀ x ∈ S, 1 ≤ (S.filter (A x)).card) :
    ∀ x ∈ S, (S.filter (A x)).card = 1 := by
  intro u₀ hu₀
  have hge1 := hmin u₀ hu₀
  by_contra hne1
  have hge2 : 2 ≤ (S.filter (A u₀)).card := by omega
  obtain ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (A u₀)).card)
  have hu₁S : u₁ ∈ S := (Finset.mem_filter.mp hu₁_mem).1
  have hu₂S : u₂ ∈ S := (Finset.mem_filter.mp hu₂_mem).1
  have h01 : A u₀ u₁ := (Finset.mem_filter.mp hu₁_mem).2
  have h02 : A u₀ u₂ := (Finset.mem_filter.mp hu₂_mem).2
  have h01ne : u₀ ≠ u₁ := fun h => hlo u₀ (h ▸ h01)
  have h02ne : u₀ ≠ u₂ := fun h => hlo u₀ (h ▸ h02)
  have h3sub : ({u₀, u₁, u₂} : Finset V) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3card : ({u₀, u₁, u₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hu₁₂]
    · simp [h01ne, h02ne]
  have hsdiff : (S \ {u₀, u₁, u₂}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h3sub, hcard, h3card]
  obtain ⟨u₃, hu₃_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hu₃_mem : u₃ ∈ S \ {u₀, u₁, u₂} := by rw [hu₃_eq]; exact Finset.mem_singleton_self u₃
  have hu₃S : u₃ ∈ S := (Finset.mem_sdiff.mp hu₃_mem).1
  have hu₃_not : u₃ ∉ ({u₀, u₁, u₂} : Finset V) := (Finset.mem_sdiff.mp hu₃_mem).2
  have h30ne : u₃ ≠ u₀ := fun h => hu₃_not (by simp [h])
  have h31ne : u₃ ≠ u₁ := fun h => hu₃_not (by simp [h])
  have h32ne : u₃ ≠ u₂ := fun h => hu₃_not (by simp [h])
  have hS_elem : ∀ x ∈ S, x = u₀ ∨ x = u₁ ∨ x = u₂ ∨ x = u₃ := by
    intro x hx
    by_cases hmem : x ∈ ({u₀, u₁, u₂} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> tauto
    · right; right; right
      have : x ∈ S \ {u₀, u₁, u₂} := Finset.mem_sdiff.mpr ⟨hx, hmem⟩
      rw [hu₃_eq, Finset.mem_singleton] at this
      exact this
  obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) (hmin u₁ hu₁S))
  have hy₁S : y₁ ∈ S := (Finset.mem_filter.mp hy₁).1
  have h1y : A u₁ y₁ := (Finset.mem_filter.mp hy₁).2
  obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) (hmin u₂ hu₂S))
  have hy₂S : y₂ ∈ S := (Finset.mem_filter.mp hy₂).1
  have h2y : A u₂ y₂ := (Finset.mem_filter.mp hy₂).2
  obtain ⟨y₃, hy₃⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) (hmin u₃ hu₃S))
  have hy₃S : y₃ ∈ S := (Finset.mem_filter.mp hy₃).1
  have h3y : A u₃ y₃ := (Finset.mem_filter.mp hy₃).2
  rcases hS_elem y₁ hy₁S with h | h | h | h
  · rw [h] at h1y; exact h2 u₀ u₁ h01 h1y
  · rw [h] at h1y; exact hlo u₁ h1y
  · rw [h] at h1y
    rcases hS_elem y₂ hy₂S with h2' | h2' | h2' | h2'
    · rw [h2'] at h2y; exact h2 u₀ u₂ h02 h2y
    · rw [h2'] at h2y; exact h2 u₁ u₂ h1y h2y
    · rw [h2'] at h2y; exact hlo u₂ h2y
    · rw [h2'] at h2y
      rcases hS_elem y₃ hy₃S with h3' | h3' | h3' | h3'
      · rw [h3'] at h3y; exact h3 u₀ u₂ u₃ h02 h2y h3y
      · rw [h3'] at h3y; exact h3 u₁ u₂ u₃ h1y h2y h3y
      · rw [h3'] at h3y; exact h2 u₂ u₃ h2y h3y
      · rw [h3'] at h3y; exact hlo u₃ h3y
  · rw [h] at h1y
    rcases hS_elem y₂ hy₂S with h2' | h2' | h2' | h2'
    · rw [h2'] at h2y; exact h2 u₀ u₂ h02 h2y
    · rw [h2'] at h2y
      rcases hS_elem y₃ hy₃S with h3' | h3' | h3' | h3'
      · rw [h3'] at h3y; exact h3 u₀ u₁ u₃ h01 h1y h3y
      · rw [h3'] at h3y; exact h2 u₁ u₃ h1y h3y
      · rw [h3'] at h3y; exact h3 u₂ u₁ u₃ h2y h1y h3y
      · rw [h3'] at h3y; exact hlo u₃ h3y
    · rw [h2'] at h2y; exact hlo u₂ h2y
    · rw [h2'] at h2y
      rcases hS_elem y₃ hy₃S with h3' | h3' | h3' | h3'
      · rw [h3'] at h3y; exact h3 u₀ u₁ u₃ h01 h1y h3y
      · rw [h3'] at h3y; exact h2 u₁ u₃ h1y h3y
      · rw [h3'] at h3y; exact h2 u₂ u₃ h2y h3y
      · rw [h3'] at h3y; exact hlo u₃ h3y

theorem Conjectures.CaccettaHaggkvist.OutdegreeFourTriangleElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    ∀ A, Prem A 4 → Fintype.card V ≤ 12 → Cycle A 2 ∨ Cycle A 3) := by
  classical
  intro V _ _ Rel Out Cycle Prem A hPrem hcardV
  by_contra hno
  have hno2 : ¬ Cycle A 2 := fun h => hno (Or.inl h)
  have hno3 : ¬ Cycle A 3 := fun h => hno (Or.inr h)
  have hlo : ∀ x, ¬ A x x := hPrem.2.1
  have h2A : ∀ x y, A x y → ¬ A y x := by
    intro x y hxy hyx
    apply hno2
    refine ⟨![x, y], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij (fun h => hlo x (h ▸ hxy))
      · exact absurd hij.symm (fun h => hlo x (h ▸ hxy))
    · intro i
      fin_cases i <;> simpa using (by first | exact hxy | exact hyx)
  have h3A : ∀ x y z, A x y → A y z → ¬ A z x := by
    intro x y z hxy hyz hzx
    apply hno3
    refine ⟨![x, y, z], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij (fun h => hlo x (h ▸ hxy))
      · exact absurd hij (fun h => hlo x (h ▸ hzx))
      · exact absurd hij.symm (fun h => hlo x (h ▸ hxy))
      · exact absurd hij (fun h => hlo y (h ▸ hyz))
      · exact absurd hij.symm (fun h => hlo x (h ▸ hzx))
      · exact absurd hij.symm (fun h => hlo y (h ▸ hyz))
    · intro i
      fin_cases i <;> simpa using (by first | exact hxy | exact hyz | exact hzx)
  -- Trim A to 4-out-regular subdigraph B
  have htrim : ∀ v : V, ∃ S : Finset V, S ⊆ Out A v ∧ S.card = 4 :=
    fun v => Finset.exists_subset_card_eq (hPrem.2.2 v)
  choose S hSsub hScard using htrim
  let B : V → V → Prop := fun u v => v ∈ S u
  have hBA : ∀ u v, B u v → A u v := fun u v h => (Finset.mem_filter.mp (hSsub u h)).2
  have hloB : ∀ x, ¬ B x x := fun x h => hlo x (hBA x x h)
  have h2B : ∀ x y, B x y → ¬ B y x := fun x y h1 h2 => h2A x y (hBA x y h1) (hBA y x h2)
  have h3B : ∀ x y z, B x y → B y z → ¬ B z x := fun x y z h1 h2 h3 =>
    h3A x y z (hBA x y h1) (hBA y z h2) (hBA z x h3)
  let outB : V → Finset V := fun v => Finset.univ.filter (B v)
  let inB : V → Finset V := fun v => Finset.univ.filter (fun u => B u v)
  let nonB : V → Finset V := fun v => Finset.univ.filter (fun u => u ≠ v ∧ ¬ B v u ∧ ¬ B u v)
  have houtB_eq : ∀ v, outB v = S v := by
    intro v; ext x; simp [outB, B]
  have houtB_card : ∀ v, (outB v).card = 4 := fun v => by rw [houtB_eq, hScard]
  have hpart : ∀ v, 1 + (outB v).card + (inB v).card + (nonB v).card = Fintype.card V := by
    intro v
    have hdisj1 : Disjoint ({v} : Finset V) (outB v) := by
      rw [Finset.disjoint_singleton_left]; simp [outB, hloB]
    have hdisj2 : Disjoint ({v} ∪ outB v) (inB v) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, outB, inB] at hx1 hx2
      rcases hx1 with rfl | h
      · exact hloB x hx2
      · exact h2B v x h hx2
    have hdisj3 : Disjoint ({v} ∪ outB v ∪ inB v) (nonB v) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, outB, inB, nonB] at hx1 hx2
      rcases hx1 with (rfl | h) | h
      · exact hx2.1 rfl
      · exact hx2.2.1 h
      · exact hx2.2.2 h
    have hunion : {v} ∪ outB v ∪ inB v ∪ nonB v = (Finset.univ : Finset V) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, outB, inB, nonB]
      tauto
    have hsum : ({v} ∪ outB v ∪ inB v ∪ nonB v).card = Fintype.card V := by
      rw [hunion, Finset.card_univ]
    rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
        Finset.card_union_of_disjoint hdisj1, Finset.card_singleton] at hsum
    exact hsum
  have hout_sub : ∀ v, ∀ u ∈ outB v, outB u ⊆ outB v ∪ nonB v := by
    intro v u hu w hw
    have hvu : B v u := (Finset.mem_filter.mp hu).2
    have huw : B u w := (Finset.mem_filter.mp hw).2
    rw [Finset.mem_union]
    by_cases hvw : B v w
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_, hvw, ?_⟩
      · intro hweq; exact h2B v u hvu (hweq ▸ huw)
      · intro hwv; exact h3B v u w hvu huw hwv
  have hnonB_ge3 : ∀ v, 3 ≤ (nonB v).card := by
    intro v
    have hsum := sum_internal_out_le B hloB h2B (outB v)
    rw [houtB_card v] at hsum
    have hex : ∃ u ∈ outB v, ((outB v).filter (B u)).card ≤ 1 := by
      by_contra hall
      push_neg at hall
      have hge2 : ∀ u ∈ outB v, 2 ≤ ((outB v).filter (B u)).card := fun u hu => hall u hu
      have hlb : 4 * 2 ≤ ∑ u ∈ outB v, ((outB v).filter (B u)).card := by
        calc
          4 * 2 = ∑ _u ∈ outB v, 2 := by rw [Finset.sum_const, houtB_card v]; rfl
          _ ≤ ∑ u ∈ outB v, ((outB v).filter (B u)).card := Finset.sum_le_sum hge2
      omega
    rcases hex with ⟨u, hu, hle1⟩
    have hsub := hout_sub v u hu
    have hsplit : outB u ⊆ ((outB v).filter (B u)) ∪ nonB v := by
      intro w hw
      rcases Finset.mem_union.mp (hsub hw) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, (Finset.mem_filter.mp hw).2⟩)
      · exact Finset.mem_union_right _ h2
    have hcard_le := Finset.card_le_card hsplit
    have hunion_le := Finset.card_union_le ((outB v).filter (B u)) (nonB v)
    rw [houtB_card u] at hcard_le
    omega
  have hinB_le4 : ∀ v, (inB v).card ≤ 4 := by
    intro v
    have hp := hpart v
    have ho := houtB_card v
    have hn := hnonB_ge3 v
    omega
  have hsum_eq : ∑ v : V, (inB v).card = ∑ v : V, (outB v).card := by
    simp only [inB, outB, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_out : ∑ v : V, (outB v).card = Fintype.card V * 4 := by
    simp [houtB_card]
  have hinB_eq4 : ∀ v, (inB v).card = 4 := by
    intro v
    by_contra hne
    have hlt : (inB v).card < 4 := by have := hinB_le4 v; omega
    have hsum_lt : ∑ x : V, (inB x).card < ∑ _x : V, 4 :=
      Finset.sum_lt_sum (fun x _ => hinB_le4 x) ⟨v, Finset.mem_univ v, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
    omega
  have hnonB_eq3 : ∀ v, (nonB v).card = 3 := by
    intro v
    have hp := hpart v
    have ho := houtB_card v
    have hi := hinB_eq4 v
    have hn := hnonB_ge3 v
    omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hmin_out : ∀ u ∈ outB v₀, 1 ≤ ((outB v₀).filter (B u)).card := by
    intro u hu
    have hsub := hout_sub v₀ u hu
    have hsplit : outB u ⊆ ((outB v₀).filter (B u)) ∪ nonB v₀ := by
      intro w hw
      rcases Finset.mem_union.mp (hsub hw) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, (Finset.mem_filter.mp hw).2⟩)
      · exact Finset.mem_union_right _ h2
    have hcard_le := Finset.card_le_card hsplit
    have hunion_le := Finset.card_union_le ((outB v₀).filter (B u)) (nonB v₀)
    rw [houtB_card u] at hcard_le
    rw [hnonB_eq3 v₀] at hunion_le
    omega
  have heq1 := no_deg_ge_two_in_four B hloB h2B h3B (outB v₀) (houtB_card v₀) hmin_out
  -- For every u in outB v₀, nonB v₀ ⊆ outB u
  have hnon_sub_out : ∀ u ∈ outB v₀, nonB v₀ ⊆ outB u := by
    intro u hu
    have hsub := hout_sub v₀ u hu
    have hdisj : Disjoint ((outB v₀).filter (B u)) (nonB v₀) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2.2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2
    have hsplit : outB u = ((outB v₀).filter (B u)) ∪ (outB u ∩ nonB v₀) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, outB]
      constructor
      · intro hwu
        rcases Finset.mem_union.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu⟩)) with h1 | h2
        · left; exact ⟨(Finset.mem_filter.mp h1).2, hwu⟩
        · right; exact ⟨hwu, h2⟩
      · rintro (⟨_, hwu⟩ | ⟨hwu, _⟩) <;> exact hwu
    have hdisj' : Disjoint ((outB v₀).filter (B u)) (outB u ∩ nonB v₀) :=
      Disjoint.mono_right Finset.inter_subset_right hdisj
    have hc : (outB u).card = ((outB v₀).filter (B u)).card + (outB u ∩ nonB v₀).card := by
      conv_lhs => rw [hsplit]
      exact Finset.card_union_of_disjoint hdisj'
    rw [houtB_card u, heq1 u hu] at hc
    have hcard_inter : (outB u ∩ nonB v₀).card = (nonB v₀).card := by
      rw [hnonB_eq3 v₀]; omega
    have hfull : outB u ∩ nonB v₀ = nonB v₀ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    rw [← hfull]
    exact Finset.inter_subset_left
  -- For every w in nonB v₀, inB w = outB v₀ and outB w = inB v₀
  have hin_non : ∀ w ∈ nonB v₀, inB w = outB v₀ := by
    intro w hw
    have hsub : outB v₀ ⊆ inB w := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp (hnon_sub_out u hu hw)).2⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [houtB_card v₀, hinB_eq4 w])).symm
  have hout_non : ∀ w ∈ nonB v₀, outB w = inB v₀ := by
    intro w hw
    have hsub : outB w ⊆ inB v₀ := by
      intro x hx
      have hwx : B w x := (Finset.mem_filter.mp hx).2
      have hxne : x ≠ v₀ := fun h => (Finset.mem_filter.mp hw).2.2.2 (h ▸ hwx)
      have hx_not_out : x ∉ outB v₀ := by
        intro hxo
        have : x ∈ inB w := by rw [hin_non w hw]; exact hxo
        exact h2B w x hwx (Finset.mem_filter.mp this).2
      have hx_not_non : x ∉ nonB v₀ := by
        intro hxn
        have : w ∈ inB x := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx⟩
        rw [hin_non x hxn] at this
        exact (Finset.mem_filter.mp hw).2.2.1 (Finset.mem_filter.mp this).2
      have hxv : B x v₀ := by
        by_contra hnxv
        exact hx_not_non (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxne,
          fun h => hx_not_out (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩), hnxv⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv⟩
    exact Finset.eq_of_subset_of_card_le hsub (by rw [houtB_card w, hinB_eq4 v₀])
  -- Pick any w₀ in nonB v₀; every x in inB v₀ has outB x ⊆ {v₀} ∪ inB v₀
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by rw [hnonB_eq3 v₀]; decide)
  have hdeg_in : ∀ x ∈ inB v₀, 3 ≤ ((inB v₀).filter (B x)).card := by
    intro x hx
    have hsub : outB x ⊆ {v₀} ∪ (inB v₀).filter (B x) := by
      intro y hy
      have hxy : B x y := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_union, Finset.mem_singleton]
      by_cases hyv : y = v₀
      · left; exact hyv
      · right
        refine Finset.mem_filter.mpr ⟨?_, hxy⟩
        have hy_not_out : y ∉ outB v₀ := by
          intro hyo
          have hyw0 : B y w₀ := (Finset.mem_filter.mp (hnon_sub_out y hyo hw₀)).2
          have hx_out : x ∈ outB w₀ := by rw [hout_non w₀ hw₀]; exact hx
          have hw0x : B w₀ x := (Finset.mem_filter.mp hx_out).2
          exact h3B x y w₀ hxy hyw0 hw0x
        have hy_not_non : y ∉ nonB v₀ := by
          intro hyn
          have hx_out : x ∈ outB y := by rw [hout_non y hyn]; exact hx
          have hyx : B y x := (Finset.mem_filter.mp hx_out).2
          exact h2B x y hxy hyx
        have hyv_arc : B y v₀ := by
          by_contra hnyv
          exact hy_not_non (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyv,
            fun h => hy_not_out (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩), hnyv⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyv_arc⟩
    have hcard_le := Finset.card_le_card hsub
    have hunion_le := Finset.card_union_le {v₀} ((inB v₀).filter (B x))
    rw [houtB_card x] at hcard_le
    rw [Finset.card_singleton] at hunion_le
    omega
  have hsum_in := sum_internal_out_le B hloB h2B (inB v₀)
  rw [hinB_eq4 v₀] at hsum_in
  have hlb_in : 4 * 3 ≤ ∑ x ∈ inB v₀, ((inB v₀).filter (B x)).card := by
    calc
      4 * 3 = ∑ _x ∈ inB v₀, 3 := by rw [Finset.sum_const, hinB_eq4 v₀]; rfl
      _ ≤ ∑ x ∈ inB v₀, ((inB v₀).filter (B x)).card := Finset.sum_le_sum hdeg_in
  omega
