import Mathlib
import Conjectures.CaccettaHaggkvist.ConditionalProfileJoin
import Conjectures.CaccettaHaggkvist.ShortCycleEndpoint
import Conjectures.CaccettaHaggkvist.FeedbackArcLowerBound
import Conjectures.CaccettaHaggkvist.CssFeedbackArcBound
import Conjectures.CaccettaHaggkvist.RouteZeroTriangleCoreFloors


open Classical in
private lemma ShenTri_arcs1 {V : Type} [Fintype V] (A : V → V → Prop) (f : V × V → ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2), f p
      = ∑ u, ∑ v ∈ Finset.univ.filter (A u), f (u, v) :=
  Finset.sum_finset_product _ _ _ (by simp)

open Classical in
private lemma ShenTri_arcs2 {V : Type} [Fintype V] (A : V → V → Prop) (f : V × V → ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2), f p
      = ∑ v, ∑ u ∈ Finset.univ.filter (fun x => A x v), f (u, v) :=
  Finset.sum_finset_product_right _ _ _ (by simp)

open Classical in
private lemma ShenTri_indeg {V : Type} [Fintype V] (A : V → V → Prop) (r : ℕ)
    (hr : ∀ i, (Finset.univ.filter (A i)).card = r) :
    ∑ v, (Finset.univ.filter (fun x => A x v)).card = Fintype.card V * r := by
  have h1 := ShenTri_arcs1 A (fun _ => 1)
  have h2 := ShenTri_arcs2 A (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hr, Finset.card_univ] at h1 h2
  rw [← h2, h1]

open Classical in
private lemma ShenTri_1 {V : Type} [Fintype V] (A : V → V → Prop) (r : ℕ)
    (hr : ∀ i, (Finset.univ.filter (A i)).card = r) :
    (∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
        (Finset.univ.filter (fun x => A x p.1) \ Finset.univ.filter (fun x => A x p.2)).card)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
        (Finset.univ.filter (A p.2) \ Finset.univ.filter (A p.1)).card := by
  have hS1 : ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
      (Finset.univ.filter (fun x => A x p.1)).card = r * (Fintype.card V * r) := by
    rw [ShenTri_arcs1]
    simp only [Finset.sum_const, smul_eq_mul, hr]
    rw [← Finset.mul_sum, ShenTri_indeg A r hr]
  have hS2 : ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
      (Finset.univ.filter (A p.2)).card = r * (Fintype.card V * r) := by
    rw [ShenTri_arcs1]
    simp only [Finset.sum_const, smul_eq_mul, hr, Finset.card_univ]
    ring
  have hT : ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
        (Finset.univ.filter (fun x => A x p.1) ∩ Finset.univ.filter (fun x => A x p.2)).card
      = ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
        (Finset.univ.filter (A p.2) ∩ Finset.univ.filter (A p.1)).card := by
    rw [← Finset.card_sigma, ← Finset.card_sigma]
    refine Finset.card_nbij' (fun s => ⟨(s.2, s.1.1), s.1.2⟩) (fun s => ⟨(s.1.2, s.2), s.1.1⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨⟨u, v⟩, x⟩ hs
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_inter] at hs ⊢
      tauto
    · rintro ⟨⟨u, v⟩, x⟩ hs
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_inter] at hs ⊢
      tauto
    · rintro ⟨⟨u, v⟩, x⟩ _
      rfl
    · rintro ⟨⟨u, v⟩, x⟩ _
      rfl
  have e1 : (∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
        (Finset.univ.filter (fun x => A x p.1) \ Finset.univ.filter (fun x => A x p.2)).card)
      + ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
        (Finset.univ.filter (fun x => A x p.1) ∩ Finset.univ.filter (fun x => A x p.2)).card
      = r * (Fintype.card V * r) := by
    rw [← Finset.sum_add_distrib, ← hS1]
    exact Finset.sum_congr rfl (fun p _ => Finset.card_sdiff_add_card_inter _ _)
  have e2 : (∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
        (Finset.univ.filter (A p.2) \ Finset.univ.filter (A p.1)).card)
      + ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
        (Finset.univ.filter (A p.2) ∩ Finset.univ.filter (A p.1)).card
      = r * (Fintype.card V * r) := by
    rw [← Finset.sum_add_distrib, ← hS2]
    exact Finset.sum_congr rfl (fun p _ => Finset.card_sdiff_add_card_inter _ _)
  omega

open Classical in
private lemma ShenTri_2 {V : Type} [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ)
    (hr : ∀ i, (Finset.univ.filter (A i)).card = r) :
    Fintype.card V * r * r ≤ ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
        (Finset.univ.filter (fun x => A x p.2)).card := by
  rw [ShenTri_arcs2]
  simp only [Finset.sum_const, smul_eq_mul]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
    (f := fun v => (Finset.univ.filter (fun x => A x v)).card)
  rw [ShenTri_indeg A r hr, Finset.card_univ] at hcs
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc Fintype.card V * (Fintype.card V * r * r) = (Fintype.card V * r) ^ 2 := by ring
    _ ≤ _ := hcs
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl (fun v _ => by ring)

open Classical in
private lemma ShenTri_3 {V : Type} [Fintype V] (A : V → V → Prop) (r : ℕ)
    (hl : ∀ i, ¬ A i i)
    (hr : ∀ i, (Finset.univ.filter (A i)).card = r)
    (n2 : ∀ a b, A a b → A b a → False) :
    2 * (∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
        (Finset.univ.filter (A p.1) ∩ Finset.univ.filter (A p.2)).card)
      ≤ Fintype.card V * r * (r - 1) := by
  rw [ShenTri_arcs1, Finset.mul_sum]
  have key : ∀ u : V, 2 * ∑ v ∈ Finset.univ.filter (A u),
      (Finset.univ.filter (A u) ∩ Finset.univ.filter (A v)).card ≤ r * (r - 1) := by
    intro u
    set S := Finset.univ.filter (A u) with hS
    have hc : ∀ v, (S ∩ Finset.univ.filter (A v)).card = ∑ w ∈ S, if A v w then 1 else 0 := by
      intro v
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp
    simp only [hc]
    have hcomm : ∑ v ∈ S, ∑ w ∈ S, (if A v w then 1 else 0)
        = ∑ v ∈ S, ∑ w ∈ S, (if A w v then 1 else 0) := Finset.sum_comm
    calc 2 * ∑ v ∈ S, ∑ w ∈ S, (if A v w then 1 else 0)
        = ∑ v ∈ S, ∑ w ∈ S, ((if A v w then 1 else 0) + (if A w v then 1 else 0)) := by
          simp only [Finset.sum_add_distrib]
          rw [← hcomm]
          ring
      _ ≤ ∑ v ∈ S, ∑ w ∈ S, (if v ≠ w then 1 else 0) := by
          apply Finset.sum_le_sum
          intro v _
          apply Finset.sum_le_sum
          intro w _
          by_cases hvw : v = w
          · subst hvw
            simp [hl v]
          · by_cases h1 : A v w
            · have h2 : ¬ A w v := fun h => n2 _ _ h1 h
              simp [h1, h2, hvw]
            · by_cases h2 : A w v <;> simp [h1, h2, hvw]
      _ = ∑ v ∈ S, (r - 1) := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [← Finset.card_filter, Finset.filter_ne, Finset.card_erase_of_mem hv, hS, hr]
      _ = r * (r - 1) := by
          rw [Finset.sum_const, smul_eq_mul, hS, hr]
  calc ∑ u, 2 * ∑ v ∈ Finset.univ.filter (A u),
        (Finset.univ.filter (A u) ∩ Finset.univ.filter (A v)).card
      ≤ ∑ _u : V, r * (r - 1) := Finset.sum_le_sum (fun u _ => key u)
    _ = Fintype.card V * r * (r - 1) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
        ring

open Classical in
private lemma ShenTri_4 {V : Type} [Fintype V] (A : V → V → Prop)
    (hl : ∀ i, ¬ A i i)
    (n2 : ∀ a b, A a b → A b a → False)
    (n3 : ∀ a b c, A a b → A b c → A c a → False) :
    ∀ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2),
      Disjoint (Finset.univ.filter (A p.2)) (Finset.univ.filter (fun x => A x p.2)) ∧
      Disjoint (Finset.univ.filter (A p.2))
        (Finset.univ.filter (fun x => A x p.1) \ Finset.univ.filter (fun x => A x p.2)) ∧
      Disjoint (Finset.univ.filter (fun x => A x p.2))
        (Finset.univ.filter (fun x => A x p.1) \ Finset.univ.filter (fun x => A x p.2)) ∧
      p.2 ∉ Finset.univ.filter (A p.2) ∪ Finset.univ.filter (fun x => A x p.2) ∪
        (Finset.univ.filter (fun x => A x p.1) \ Finset.univ.filter (fun x => A x p.2)) ∧
      ∀ w ∈ Finset.univ.filter (A p.1) ∩ Finset.univ.filter (A p.2),
        Disjoint (Finset.univ.filter (A w))
          (insert p.2 (Finset.univ.filter (fun x => A x p.2) ∪
            (Finset.univ.filter (fun x => A x p.1) \ Finset.univ.filter (fun x => A x p.2)))) := by
  rintro ⟨u, v⟩ hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hvx hxv
    exact n2 _ _ hvx hxv
  · simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    rintro x hvx ⟨hxu, _⟩
    exact n3 u v x hp hvx hxu
  · simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    rintro x hxv ⟨_, hn⟩
    exact hn hxv
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union]
    rintro ((h | h) | ⟨h, _⟩)
    · exact hl _ h
    · exact hl _ h
    · exact n2 u v hp h
  · simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
    rintro w ⟨huw, hvw⟩ x hwx (h | hxv | ⟨hxu, _⟩)
    · exact n2 v w hvw (h ▸ hwx)
    · exact n3 w x v hwx hxv hvw
    · exact n3 w x u hwx hxu huw

private theorem ShenTri_core : ∀ (n : ℕ) (V : Type) [Fintype V] (A : V → V → Prop) (r : ℕ),
    Fintype.card V = n → 0 < r → (∀ i, ¬ A i i) →
    (∀ i, ∃ T : Finset V, r ≤ T.card ∧ ∀ w ∈ T, A i w) →
    (∀ a b, A a b → A b a → False) → (∀ a b c, A a b → A b c → A c a → False) →
    6 * r * n < 2 * n * n + r * r := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ A r hn hr hloop hout h2 h3
  rcases Nat.eq_zero_or_pos n with h0 | hnpos
  · subst h0; nlinarith
  have hne : Nonempty V := Fintype.card_pos_iff.mp (hn ▸ hnpos)
  have hout' : ∀ i, ∃ T : Finset V, T.card = r ∧ ∀ w ∈ T, A i w := by
    intro i
    obtain ⟨T0, hc, hA⟩ := hout i
    obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq hc
    exact ⟨T, hTc, fun w hw => hA w (hTs hw)⟩
  choose T hTc hTA using hout'
  obtain ⟨B, hB⟩ : ∃ B : V → V → Prop, ∀ u w, B u w ↔ w ∈ T u := ⟨_, fun _ _ => Iff.rfl⟩
  have hBA : ∀ a b, B a b → A a b := fun a b h => hTA a b ((hB a b).mp h)
  have hl : ∀ i, ¬ B i i := fun i h => hloop i (hBA _ _ h)
  have n2 : ∀ a b, B a b → B b a → False := fun a b h h' => h2 a b (hBA _ _ h) (hBA _ _ h')
  have n3 : ∀ a b c, B a b → B b c → B c a → False :=
    fun a b c h h' h'' => h3 a b c (hBA _ _ h) (hBA _ _ h') (hBA _ _ h'')
  have hrB : ∀ i, (Finset.univ.filter (B i)).card = r := by
    intro i
    have : Finset.univ.filter (B i) = T i := by ext w; simp [hB]
    rw [this, hTc]
  have hrn : r < n := by
    obtain ⟨v⟩ := hne
    have hc : (insert v (Finset.univ.filter (B v))).card ≤ n := by
      rw [← hn]; exact Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simpa using hl v), hrB] at hc
    omega
  by_contra hgoal
  push Not at hgoal
  have h4 := ShenTri_4 B hl n2 n3
  have harc : ∀ p ∈ Finset.univ.filter (fun p : V × V => B p.1 p.2),
      n * (r + (Finset.univ.filter (fun x => B x p.2)).card
        + (Finset.univ.filter (fun x => B x p.1) \ Finset.univ.filter (fun x => B x p.2)).card
        + (Finset.univ.filter (B p.1) ∩ Finset.univ.filter (B p.2)).card + 1)
      ≤ n * n + r * (Finset.univ.filter (B p.1) ∩ Finset.univ.filter (B p.2)).card := by
    rintro ⟨u, v⟩ hp
    obtain ⟨d1, d2, d3, d4, d5⟩ := h4 (u, v) hp
    simp only at d1 d2 d3 d4 d5 ⊢
    set Sv := Finset.univ.filter (B v) with hSv
    set Su := Finset.univ.filter (B u) with hSu
    set Iv := Finset.univ.filter (fun x => B x v) with hIv
    set Q := Finset.univ.filter (fun x => B x u) \ Iv with hQ
    set Tt := Su ∩ Sv with hTt
    have hSvc : Sv.card = r := hrB v
    have hbase : (insert v (Sv ∪ Iv ∪ Q)).card = r + Iv.card + Q.card + 1 := by
      rw [Finset.card_insert_of_notMem d4, Finset.card_union_of_disjoint
        (by rw [Finset.disjoint_union_left]; exact ⟨d2, d3⟩),
        Finset.card_union_of_disjoint d1, hSvc]
    rcases Finset.eq_empty_or_nonempty Tt with he | hne'
    · rw [he, Finset.card_empty]
      have hc : (insert v (Sv ∪ Iv ∪ Q)).card ≤ n := by
        rw [← hn]; exact Finset.card_le_univ _
      rw [hbase] at hc
      have := Nat.mul_le_mul_left n hc
      simpa using this
    obtain ⟨w, hwT, hmin⟩ := Finset.exists_min_image Tt
      (fun w => (Finset.univ.filter (B w) ∩ Tt).card) hne'
    set Sw := Finset.univ.filter (B w) with hSw
    set d := (Sw ∩ Tt).card with hd
    have hSwc : Sw.card = r := hrB w
    have dw := d5 w hwT
    have hdisj : Disjoint (insert v (Sv ∪ Iv ∪ Q)) (Sw \ Sv) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_sdiff] at hx'
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_union] at hx
      have dw' := Finset.disjoint_left.mp dw hx'.1
      rcases hx with h | (h | h) | h
      · exact dw' (by rw [h]; exact Finset.mem_insert_self _ _)
      · exact hx'.2 h
      · exact dw' (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      · exact dw' (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    have hc : (insert v (Sv ∪ Iv ∪ Q) ∪ (Sw \ Sv)).card ≤ n := by
      rw [← hn]; exact Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hbase] at hc
    have e1 : (Sw \ Sv).card + (Sw ∩ Sv).card = r := by
      rw [Finset.card_sdiff_add_card_inter, hSwc]
    have e2 : (Sv \ Su).card + (Sv ∩ Su).card = r := by
      rw [Finset.card_sdiff_add_card_inter, hSvc]
    have e3 : (Sv ∩ Su).card = Tt.card := by rw [hTt, Finset.inter_comm]
    have e4 : (Sw ∩ Sv).card ≤ d + (Sv \ Su).card := by
      rw [hd, ← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_inter] at hx
        by_cases hxu : x ∈ Su
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, Finset.mem_inter.mpr ⟨hxu, hx.2⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.2, hxu⟩)
      · rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1
    have htr : Tt.card ≤ r := by omega
    have hdt : d ≤ Tt.card := by rw [hd]; exact Finset.card_le_card Finset.inter_subset_right
    have hlin : r + Iv.card + Q.card + Tt.card + 1 ≤ n + d := by omega
    have key : d * n ≤ r * Tt.card := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · rw [h0]; simp
      have hlt : Tt.card < n := by omega
      have := ih Tt.card hlt {x // x ∈ Tt} (fun x y => B x.1 y.1) d (Fintype.card_coe Tt) hpos
        (fun i => hl i.1)
        (fun x => ⟨Finset.subtype (fun y => y ∈ Tt) (Finset.univ.filter (B x.1)), by
          rw [Finset.card_subtype, Finset.filter_mem_eq_inter]
          exact hmin x.1 x.2, fun y hy => (Finset.mem_filter.mp (Finset.mem_subtype.mp hy)).2⟩)
        (fun a b => n2 a.1 b.1) (fun a b c => n3 a.1 b.1 c.1)
      by_contra hcon
      push Not at hcon
      generalize Tt.card = t at *
      zify at *
      have e5 : ((d:ℤ) * n - r * t) * (d * n + r * t - 6 * t * n) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
        nlinarith
      have e6 : (0:ℤ) ≤ (t:ℤ) * t * (6 * r * n - 2 * n * n - r * r) :=
        mul_nonneg (by positivity) (by linarith)
      have e7 : (0:ℤ) < (n:ℤ) * n * (2 * t * t + d * d - 6 * d * t) :=
        mul_pos (by positivity) (by linarith)
      nlinarith
    have := Nat.mul_le_mul_left n hlin
    nlinarith
  have hcard : (Finset.univ.filter (fun p : V × V => B p.1 p.2)).card = n * r := by
    have := ShenTri_arcs1 B (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hrB, Finset.card_univ, hn] at this
    exact this
  have s1 := ShenTri_1 B r hrB
  have s2 := ShenTri_2 B r hrB
  have s3 := ShenTri_3 B r hl hrB n2
  have s5 : (∑ p ∈ Finset.univ.filter (fun p : V × V => B p.1 p.2),
        (Finset.univ.filter (B p.2) \ Finset.univ.filter (B p.1)).card)
      + ∑ p ∈ Finset.univ.filter (fun p : V × V => B p.1 p.2),
        (Finset.univ.filter (B p.1) ∩ Finset.univ.filter (B p.2)).card
      = (n * r) * r := by
    rw [← Finset.sum_add_distrib, ← hcard, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hrB]
  have hs := Finset.sum_le_sum harc
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hcard,
    mul_one] at hs
  rw [hn] at s2 s3
  generalize (∑ p ∈ Finset.univ.filter (fun p : V × V => B p.1 p.2),
        (Finset.univ.filter (B p.1) ∩ Finset.univ.filter (B p.2)).card) = ST at *
  generalize (∑ p ∈ Finset.univ.filter (fun p : V × V => B p.1 p.2),
        (Finset.univ.filter (B p.2) \ Finset.univ.filter (B p.1)).card) = SP at *
  generalize (∑ p ∈ Finset.univ.filter (fun p : V × V => B p.1 p.2),
        (Finset.univ.filter (fun x => B x p.1) \ Finset.univ.filter (fun x => B x p.2)).card) = SQ at *
  generalize (∑ p ∈ Finset.univ.filter (fun p : V × V => B p.1 p.2),
        (Finset.univ.filter (fun x => B x p.2)).card) = SI at *
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at s3
  rw [s1] at hs
  clear s1
  zify at *
  have a1 : (n:ℤ) * (n * (s+1) * (s+1)) ≤ n * SI := mul_le_mul_of_nonneg_left s2 (by positivity)
  have a2 : ((s:ℤ)+1) * (2 * ST) ≤ (s+1) * (n * (s+1) * s) :=
    mul_le_mul_of_nonneg_left s3 (by positivity)
  have a3 : (n:ℤ) * (SP + ST) = n * (n * (s+1) * (s+1)) := by rw [s5]
  have a4 : (n:ℤ) * (s+1) * (6 * n * (s+1) + 2 * n) ≤ n * (s+1) * (2 * n * n + (s+1) * s) := by
    nlinarith
  have a5 : (0:ℤ) < (n:ℤ) * (s+1) := by positivity
  have a6 := le_of_mul_le_mul_left a4 a5
  nlinarith

private theorem Conjectures.CaccettaHaggkvist.ShenTriangleThreshold : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    (∀ A r, Prem A r → 2 * Fintype.card V * Fintype.card V + r * r ≤ 6 * r * Fintype.card V → Cycle A 2 ∨ Cycle A 3)) := by
  classical
  intro V _ _ Rel Out Cycle Prem A r hP hle
  obtain ⟨hr, hloop, hout⟩ := hP
  by_contra hno
  push Not at hno
  obtain ⟨hn2, hn3⟩ := hno
  have h2 : ∀ a b, A a b → A b a → False := by
    intro a b hab hba
    apply hn2
    have hne : a ≠ b := fun h => hloop a (h ▸ hab)
    refine ⟨![a, b], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simpa
  have h3 : ∀ a b c, A a b → A b c → A c a → False := by
    intro a b c hab hbc hca
    apply hn3
    have hne1 : a ≠ b := fun h => hloop a (h ▸ hab)
    have hne2 : b ≠ c := fun h => hloop b (h ▸ hbc)
    have hne3 : c ≠ a := fun h => hloop c (h ▸ hca)
    refine ⟨![a, b, c], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simpa
  have := ShenTri_core (Fintype.card V) V A r rfl hr hloop
    (fun i => ⟨Out A i, hout i, fun w hw => (Finset.mem_filter.mp hw).2⟩) h2 h3
  omega



theorem Conjectures.CaccettaHaggkvist.TriangleFrontierEndpoint : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
    let NonEdges : Rel → ℕ := fun A => (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
    let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
    let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F => F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    (∀ A r, Prem A r → Fintype.card V ≤ 3 * r → ¬ (Cycle A 2 ∨ Cycle A 3) →
      6 * r * Fintype.card V < 2 * Fintype.card V * Fintype.card V + r * r ∧
      (∃ F : Finset (V × V), FeedbackSet A F ∧ r * (r + 1) ≤ 2 * F.card ∧ 2 * F.card ≤ NonEdges A) ∧
      ∃ (W : Type) (inst : Fintype W) (_ : Nonempty W),
        letI := inst
        let WRel : Type := W → W → Prop
        let WOut : WRel → W → Finset W := fun B v => Finset.univ.filter (B v)
        let WRev : WRel → WRel := fun B v w => B w v
        let WWalk : WRel → ℕ → W → W → Prop := fun B m u v => ∃ f : ℕ → W, f 0 = u ∧ f m = v ∧ ∀ i < m, B (f i) (f (i + 1))
        let WLapse : WRel → W → W → ℕ → Prop := fun B u v m => WWalk B m u v ∧ ∀ i < m, ¬ WWalk B i u v
        let WVec : Type := W → ℚ
        let WTot : WVec → ℚ := fun z => ∑ i, z i
        let WAct : WRel → WVec → WVec := fun B z i => (3 : ℚ) * (∑ j ∈ WOut B i, z j) - WTot z
        let WTab : Type := W → W → ℚ
        let WInv : WRel → WTab → Prop := fun B C =>
          (∀ i j, WAct B (fun t => C t j) i = if i = j then 1 else 0) ∧
          (∀ i j, WAct (WRev B) (C i) j = if i = j then 1 else 0) ∧
          ∀ i j, 0 ≤ C i j
        let WPos : WVec → Finset W := fun z => Finset.univ.filter (fun v => 0 < z v)
        let WPred : WTab → Finset W → Finset W := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
        let WPunct : WTab → Prop := fun C => ∃ i h j, C i j = 0 ∧ 0 < C i h ∧ 0 < C h j ∧ WPos (fun v => C v j) ≠ Finset.univ ∧ Fintype.card W ≤ (WPred C {j}).card + 3 * (WPred C {j} \ {j}).card
        let WCover : WTab → Prop := fun C => ∀ i j, 0 < C i j
        let WLimit : WRel → WTab → Prop := fun _ C => ∀ i j, i ≠ j → ∃ q : ℚ, 0 < q ∧ (∀ v, q * C v j ≤ C v i) ∧ (∃ v, q * C v j = C v i) ∧ (∃ v, q * C v j < C v i) ∧ (q * C j j = C j i → Fintype.card W ≤ (WPos (fun v => C v i - q * C v j)).card + 3 * (WPos (fun v => C v i - q * C v j) \ {i}).card)
        let WRigid : WRel → Prop := fun B => ∀ z : WVec, (∀ i, 0 ≤ WAct B z i) → (∃ i, z i ≠ 0) → ∀ i, 0 < z i
        ∃ B C, WInv B C ∧ 10 ≤ Fintype.card W ∧ (25 : ℚ) ≤ (2 : ℚ) * WTot (fun i => WTot (C i)) ∧
          (∀ u v, u ≠ v → ¬ B u v → ¬ B v u → WLapse B u v 2 ∧ WLapse B v u 2) ∧
          (WPunct C ∨ (WCover C ∧ WLimit B C ∧ WRigid B)))) := by
  classical
  intro V _ _ Rel Out Walk Cycle Arcs NonEdges Acyclic FeedbackSet Prem A r prem hn hc
  have h1 : 6 * r * Fintype.card V < 2 * Fintype.card V * Fintype.card V + r * r := by
    by_contra hlt
    exact hc (Conjectures.CaccettaHaggkvist.ShenTriangleThreshold V A r prem (not_lt.1 hlt))
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨F, hF, hi⟩ := Conjectures.CaccettaHaggkvist.CssFeedbackArcBound V A prem.2.1
      (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e))
    exact ⟨F, hF, Conjectures.CaccettaHaggkvist.FeedbackArcLowerBound V A r F prem hF, hi⟩
  · by_contra hno
    have hr := prem.1
    have hrn : r ≤ Fintype.card V := by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact (prem.2.2 v).trans (Finset.card_le_univ _)
    have hk : 3 = (Fintype.card V + r - 1) / r := by
      symm
      have h2 : 2 * r < Fintype.card V := by
        by_contra hle
        have hle' : Fintype.card V ≤ 2 * r := not_lt.1 hle
        generalize Fintype.card V = n at *
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hrn
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hle'
        obtain rfl : r = a + b := by omega
        nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * a), Nat.zero_le (b * b)]
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have tgt := Conjectures.CaccettaHaggkvist.ShortCycleEndpoint 3 V ?_ A r prem hk
    · obtain ⟨m, m2, mk, c⟩ := tgt
      rw [← hk] at mk
      rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
      · exact hc (.inl c)
      · exact hc (.inr c)
    intro W _ _
    dsimp only
    intro B avoid z hz pos
    refine Conjectures.CaccettaHaggkvist.ConditionalProfileJoin 3 W (by norm_num) ?_ B avoid z hz pos
    intro U instU neU
    dsimp only
    intro D C profile
    have h0 := profile.2
    simp only [Nat.cast_ofNat, show (3:ℚ) - 1 = 2 by norm_num] at h0
    have fl := (Conjectures.CaccettaHaggkvist.RouteZeroTriangleCoreFloors U).2 D C h0
    have inv := h0.2.1
    simp only [Nat.cast_ofNat]
    constructor
    · intro hp
      exact hno ⟨U, instU, neU, D, C, inv, fl.2.1, fl.1, fl.2.2, Or.inl hp⟩
    · intro hcov hlim hrig
      exact hno ⟨U, instU, neU, D, C, inv, fl.2.1, fl.1, fl.2.2, Or.inr ⟨hcov, hlim, hrig⟩⟩
