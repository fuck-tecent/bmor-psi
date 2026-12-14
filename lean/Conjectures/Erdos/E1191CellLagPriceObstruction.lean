import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma sum_le_of_card_le_one {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hcard : S.card ≤ 1) (hle : ∀ x ∈ S, f x ≤ B) :
    ∑ x ∈ S, f x ≤ B := by
  by_cases hne : S.Nonempty
  · have hc1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hne
      omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.sum_singleton]
    exact hle x (Finset.mem_singleton_self x)
  · have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [h0, Finset.sum_empty]
    exact hB

theorem Conjectures.Erdos.E1191CellLagPriceObstruction : (by
  classical
  exact ∀ (n : ℕ) (C : Fin n → Finset ℕ) (A : Finset (Fin n → ℕ))
    (D : Finset ℕ) (K b : ℝ) (r : ℕ → Fin n → ℝ)
    (c : ℕ → ℝ) (g : ℕ → Fin n → ℕ → ℝ),
    let F := fun (t : Fin n) (a : ℕ) => A.filter (fun s => s t = a)
    let size := fun (t i : Fin n) => if i = t then (1 : ℝ) else ((C i).card : ℝ)
    let w := fun (d : ℕ) (s : Fin n → ℕ) => c d + ∑ i, g d i (s i)
    let N := fun (d : ℕ) (s : Fin n → ℕ) =>
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 < e.2 ∧ s e.1 + d = s e.2)).card
    0 < n → A.Nonempty → (∀ s ∈ A, ∀ i, s i ∈ C i) →
    (∀ i j, i < j → ∀ x ∈ C i, ∀ y ∈ C j, x < y) →
    (∀ d ∈ D, 0 < d) → 1 ≤ K → 0 ≤ b →
    (∀ i, 1 ≤ b * ((C i).card : ℝ)) →
    (∀ d ∈ D, ∀ i, 0 ≤ r d i) →
    (∀ d ∈ D, ∀ i j, i < j → ∀ x ∈ C i, x + d ∈ C j →
      1 ≤ r d i * ((C j).card : ℝ)) →
    (∀ d ∈ D, K * (b + ∑ i, r d i) ≤ 1) →
    (∀ t, ∀ a ∈ C t, ∀ i j, i < j → ∀ x ∈ C i, ∀ y ∈ C j,
      (((F t a).filter (fun s => s i = x ∧ s j = y)).card : ℝ) *
        size t i * size t j ≤ K * ((F t a).card : ℝ)) →
    (∀ d ∈ D, ∀ s : Fin n → ℕ, (∀ i, s i ∈ C i) → 0 ≤ w d s) →
    ∃ s ∈ A, ∑ d ∈ D, w d s * ((N d s : ℝ) - 1) ≤ 0) := by
  classical
  intro n C A D K b r c g F size w N hn hAne hA hsep hdpos hK1 hb0 hbC hr0 hrC hKr hjoint hw0
  have hK0 : 0 ≤ K := by linarith
  have hC_ne : ∀ i : Fin n, (C i).Nonempty := by
    intro i
    obtain ⟨s₀, hs₀⟩ := hAne
    exact ⟨s₀ i, hA s₀ hs₀ i⟩
  have hC_pos : ∀ i : Fin n, (0 : ℝ) < ((C i).card : ℝ) := by
    intro i
    exact_mod_cast Finset.card_pos.mpr (hC_ne i)
  have hC_disj : ∀ (i j : Fin n), i ≠ j → ∀ x, x ∈ C i → x ∉ C j := by
    intro i j hij x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact lt_irrefl x (hsep i j hlt x hxi x hxj)
    · exact lt_irrefl x (hsep j i hgt x hxj x hxi)
  have hcond : ∀ d ∈ D, ∀ (t : Fin n), ∀ a ∈ C t,
      ∑ s ∈ F t a, (N d s : ℝ) ≤ ((F t a).card : ℝ) := by
    intro d hd t a ha
    let Pall : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => e.1 < e.2)
    let cnt : Fin n × Fin n → ℝ := fun e =>
      (((F t a).filter (fun s => s e.1 + d = s e.2)).card : ℝ)
    have hswap : ∑ s ∈ F t a, (N d s : ℝ) = ∑ e ∈ Pall, cnt e := by
      have hN_eq : ∀ s : Fin n → ℕ,
          (N d s : ℝ) = ∑ e ∈ Pall, if s e.1 + d = s e.2 then (1 : ℝ) else 0 := by
        intro s
        have hfilt : (Finset.univ : Finset (Fin n × Fin n)).filter
            (fun e => e.1 < e.2 ∧ s e.1 + d = s e.2) =
            Pall.filter (fun e => s e.1 + d = s e.2) := by
          ext e
          simp only [Pall, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [N]
        rw [hfilt, Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro e _
        by_cases h : s e.1 + d = s e.2
        · simp only [h, ite_true]
        · simp only [h, ite_false]
      calc
        ∑ s ∈ F t a, (N d s : ℝ)
            = ∑ s ∈ F t a, ∑ e ∈ Pall, if s e.1 + d = s e.2 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl (fun s _ => hN_eq s)
        _ = ∑ e ∈ Pall, ∑ s ∈ F t a, if s e.1 + d = s e.2 then (1 : ℝ) else 0 :=
          Finset.sum_comm
        _ = ∑ e ∈ Pall, cnt e := by
          refine Finset.sum_congr rfl ?_
          intro e _
          dsimp only [cnt]
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl ?_
          intro s _
          by_cases h : s e.1 + d = s e.2
          · simp only [h, ite_true]
          · simp only [h, ite_false]
    rw [hswap]
    let Pright : Finset (Fin n × Fin n) := Pall.filter (fun e => e.2 = t)
    let Pleft : Finset (Fin n × Fin n) := Pall.filter (fun e => e.1 = t)
    let Pother : Finset (Fin n × Fin n) := Pall.filter (fun e => e.1 ≠ t ∧ e.2 ≠ t)
    have hdisj_rl : Disjoint Pright Pleft := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have hlt : e.1 < e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have he2 : e.2 = t := (Finset.mem_filter.mp h1).2
      have he1 : e.1 = t := (Finset.mem_filter.mp h2).2
      rw [he1, he2] at hlt
      exact lt_irrefl t hlt
    have hdisj_rlo : Disjoint (Pright ∪ Pleft) Pother := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have ho := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hr | hl
      · exact ho.2 (Finset.mem_filter.mp hr).2
      · exact ho.1 (Finset.mem_filter.mp hl).2
    have hPall_eq : Pall = (Pright ∪ Pleft) ∪ Pother := by
      ext e
      simp only [Finset.mem_union, Pright, Pleft, Pother, Finset.mem_filter]
      constructor
      · intro he
        by_cases h2 : e.2 = t
        · exact Or.inl (Or.inl ⟨he, h2⟩)
        · by_cases h1 : e.1 = t
          · exact Or.inl (Or.inr ⟨he, h1⟩)
          · exact Or.inr ⟨he, ⟨h1, h2⟩⟩
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    rw [hPall_eq, Finset.sum_union hdisj_rlo, Finset.sum_union hdisj_rl]
    have hpiece1 : ∑ e ∈ Pright, cnt e ≤ K * b * ((F t a).card : ℝ) := by
      let Q₁ : Finset (Fin n × Fin n) := Pright.filter (fun e => ∃ x ∈ C e.1, x + d = a)
      have hzero : ∀ e ∈ Pright, e ∉ Q₁ → cnt e = 0 := by
        intro e he hnot
        have hnotex : ¬ ∃ x ∈ C e.1, x + d = a := fun h =>
          hnot (Finset.mem_filter.mpr ⟨he, h⟩)
        have he2 : e.2 = t := (Finset.mem_filter.mp he).2
        have hemp : (F t a).filter (fun s => s e.1 + d = s e.2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s hs hsum
          have hsA : s ∈ A := (Finset.mem_filter.mp hs).1
          have hst : s t = a := (Finset.mem_filter.mp hs).2
          rw [he2, hst] at hsum
          exact hnotex ⟨s e.1, hA s hsA e.1, hsum⟩
        dsimp only [cnt]
        rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hsum_eq : ∑ e ∈ Pright, cnt e = ∑ e ∈ Q₁, cnt e :=
        (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
      rw [hsum_eq]
      have hQ₁_card : Q₁.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        have he1r : e₁.2 = t := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
        have he2r : e₂.2 = t := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
        obtain ⟨x₁, hx₁C, hx₁eq⟩ := (Finset.mem_filter.mp he₁).2
        obtain ⟨x₂, hx₂C, hx₂eq⟩ := (Finset.mem_filter.mp he₂).2
        have hx : x₁ = x₂ := by omega
        subst hx
        have hfst : e₁.1 = e₂.1 := by
          by_contra hne
          exact hC_disj e₁.1 e₂.1 hne x₁ hx₁C hx₂C
        exact Prod.ext hfst (by rw [he1r, he2r])
      refine sum_le_of_card_le_one Q₁ cnt (K * b * ((F t a).card : ℝ))
        (mul_nonneg (mul_nonneg hK0 hb0) (Nat.cast_nonneg _)) hQ₁_card ?_
      intro e he
      have heP : e ∈ Pright := (Finset.mem_filter.mp he).1
      have hlt : e.1 < e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp heP).1).2
      have he2 : e.2 = t := (Finset.mem_filter.mp heP).2
      have hne1 : e.1 ≠ t := by
        intro h
        rw [h, he2] at hlt
        exact lt_irrefl t hlt
      obtain ⟨x, hxC, hxeq⟩ := (Finset.mem_filter.mp he).2
      have hsub : (F t a).filter (fun s => s e.1 + d = s e.2) ⊆
          (F t a).filter (fun s => s e.1 = x ∧ s e.2 = a) := by
        intro s hs
        have hsF : s ∈ F t a := (Finset.mem_filter.mp hs).1
        have hst : s t = a := (Finset.mem_filter.mp hsF).2
        have hsd : s e.1 + d = s e.2 := (Finset.mem_filter.mp hs).2
        rw [he2, hst] at hsd
        exact Finset.mem_filter.mpr ⟨hsF, ⟨by omega, by rw [he2, hst]⟩⟩
      have hcard_le : cnt e ≤ (((F t a).filter (fun s => s e.1 = x ∧ s e.2 = a)).card : ℝ) := by
        dsimp only [cnt]
        exact_mod_cast Finset.card_le_card hsub
      have hae2 : a ∈ C e.2 := by rw [he2]; exact ha
      have hjb := hjoint t a ha e.1 e.2 hlt x hxC a hae2
      have hsize1 : size t e.1 = ((C e.1).card : ℝ) := by
        dsimp only [size]
        simp only [hne1, ite_false]
      have hsize2 : size t e.2 = 1 := by
        dsimp only [size]
        simp only [he2, ite_true]
      rw [hsize1, hsize2, mul_one] at hjb
      have hcnt_mul : cnt e * ((C e.1).card : ℝ) ≤ K * ((F t a).card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hcard_le (le_of_lt (hC_pos e.1))) hjb
      have hbmul := mul_le_mul_of_nonneg_left hcnt_mul hb0
      have h1le : cnt e ≤ b * (cnt e * ((C e.1).card : ℝ)) := by
        have h1 : cnt e * 1 ≤ cnt e * (b * ((C e.1).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbC e.1) (Nat.cast_nonneg _)
        linarith
      linarith
    have hpiece2 : ∑ e ∈ Pleft, cnt e ≤ K * r d t * ((F t a).card : ℝ) := by
      let Q₂ : Finset (Fin n × Fin n) := Pleft.filter (fun e => a + d ∈ C e.2)
      have hzero : ∀ e ∈ Pleft, e ∉ Q₂ → cnt e = 0 := by
        intro e he hnot
        have hnotC : a + d ∉ C e.2 := fun h => hnot (Finset.mem_filter.mpr ⟨he, h⟩)
        have he1 : e.1 = t := (Finset.mem_filter.mp he).2
        have hemp : (F t a).filter (fun s => s e.1 + d = s e.2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s hs hsum
          have hsA : s ∈ A := (Finset.mem_filter.mp hs).1
          have hst : s t = a := (Finset.mem_filter.mp hs).2
          rw [he1, hst] at hsum
          apply hnotC
          rw [hsum]
          exact hA s hsA e.2
        dsimp only [cnt]
        rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hsum_eq : ∑ e ∈ Pleft, cnt e = ∑ e ∈ Q₂, cnt e :=
        (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
      rw [hsum_eq]
      have hQ₂_card : Q₂.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        have he1l : e₁.1 = t := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
        have he2l : e₂.1 = t := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
        have h1C : a + d ∈ C e₁.2 := (Finset.mem_filter.mp he₁).2
        have h2C : a + d ∈ C e₂.2 := (Finset.mem_filter.mp he₂).2
        have hsnd : e₁.2 = e₂.2 := by
          by_contra hne
          exact hC_disj e₁.2 e₂.2 hne (a + d) h1C h2C
        exact Prod.ext (by rw [he1l, he2l]) hsnd
      refine sum_le_of_card_le_one Q₂ cnt (K * r d t * ((F t a).card : ℝ))
        (mul_nonneg (mul_nonneg hK0 (hr0 d hd t)) (Nat.cast_nonneg _)) hQ₂_card ?_
      intro e he
      have heP : e ∈ Pleft := (Finset.mem_filter.mp he).1
      have hlt : e.1 < e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp heP).1).2
      have he1 : e.1 = t := (Finset.mem_filter.mp heP).2
      have hne2 : e.2 ≠ t := by
        intro h
        rw [he1, h] at hlt
        exact lt_irrefl t hlt
      have hadC : a + d ∈ C e.2 := (Finset.mem_filter.mp he).2
      have hsub : (F t a).filter (fun s => s e.1 + d = s e.2) ⊆
          (F t a).filter (fun s => s e.1 = a ∧ s e.2 = a + d) := by
        intro s hs
        have hsF : s ∈ F t a := (Finset.mem_filter.mp hs).1
        have hst : s t = a := (Finset.mem_filter.mp hsF).2
        have hsd : s e.1 + d = s e.2 := (Finset.mem_filter.mp hs).2
        rw [he1, hst] at hsd
        exact Finset.mem_filter.mpr ⟨hsF, ⟨by rw [he1, hst], hsd.symm⟩⟩
      have hcard_le : cnt e ≤ (((F t a).filter (fun s => s e.1 = a ∧ s e.2 = a + d)).card : ℝ) := by
        dsimp only [cnt]
        exact_mod_cast Finset.card_le_card hsub
      have hae1 : a ∈ C e.1 := by rw [he1]; exact ha
      have hjb := hjoint t a ha e.1 e.2 hlt a hae1 (a + d) hadC
      have hsize1 : size t e.1 = 1 := by
        dsimp only [size]
        simp only [he1, ite_true]
      have hsize2 : size t e.2 = ((C e.2).card : ℝ) := by
        dsimp only [size]
        simp only [hne2, ite_false]
      rw [hsize1, hsize2, mul_one] at hjb
      have hcnt_mul : cnt e * ((C e.2).card : ℝ) ≤ K * ((F t a).card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hcard_le (le_of_lt (hC_pos e.2))) hjb
      have hrmul := mul_le_mul_of_nonneg_left hcnt_mul (hr0 d hd t)
      have hlt_t : t < e.2 := by rw [← he1]; exact hlt
      have hr1 : 1 ≤ r d t * ((C e.2).card : ℝ) := hrC d hd t e.2 hlt_t a ha hadC
      have h1le : cnt e ≤ r d t * (cnt e * ((C e.2).card : ℝ)) := by
        have h1 : cnt e * 1 ≤ cnt e * (r d t * ((C e.2).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hr1 (Nat.cast_nonneg _)
        linarith
      linarith
    have hpiece3 : ∑ e ∈ Pother, cnt e ≤
        ∑ i ∈ (Finset.univ : Finset (Fin n)).erase t, K * r d i * ((F t a).card : ℝ) := by
      have hPother_eq : ∑ e ∈ Pother, cnt e =
          ∑ i ∈ (Finset.univ : Finset (Fin n)).erase t,
            ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase t).filter (fun j => i < j), cnt (i, j) := by
        have hprod : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase t,
            ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase t).filter (fun j => i < j), cnt (i, j) =
            ∑ i ∈ (Finset.univ : Finset (Fin n)).erase t,
              ∑ j ∈ (Finset.univ : Finset (Fin n)).erase t, if i < j then cnt (i, j) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_filter]
        rw [hprod, ← Finset.sum_product']
        have hsub : Pother ⊆ ((Finset.univ : Finset (Fin n)).erase t) ×ˢ
            ((Finset.univ : Finset (Fin n)).erase t) := by
          intro e he
          have ho := (Finset.mem_filter.mp he).2
          exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ho.1, Finset.mem_univ _⟩,
            Finset.mem_erase.mpr ⟨ho.2, Finset.mem_univ _⟩⟩
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e
        simp only [Pother, Pall, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true, true_and]
        tauto
      rw [hPother_eq]
      refine Finset.sum_le_sum ?_
      intro i hi
      have hit : i ≠ t := (Finset.mem_erase.mp hi).1
      let Ji : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase t).filter (fun j => i < j)
      have hcnt_by_x : ∀ j ∈ Ji,
          cnt (i, j) = ∑ x ∈ C i, (((F t a).filter (fun s => s i = x ∧ s j = x + d)).card : ℝ) := by
        intro j _
        dsimp only [cnt]
        have hfib : ((F t a).filter (fun s => s i + d = s j)).card =
            ∑ x ∈ C i, (((F t a).filter (fun s => s i + d = s j)).filter (fun s => s i = x)).card :=
          Finset.card_eq_sum_card_fiberwise (fun s hs =>
            hA s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1 i)
        rw [hfib]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro x _
        congr 2
        ext s
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hsF, hsd⟩, hsx⟩
          exact ⟨hsF, hsx, by omega⟩
        · rintro ⟨hsF, hsx, hsy⟩
          exact ⟨⟨hsF, by omega⟩, hsx⟩
      have hswap_ix : ∑ j ∈ Ji, cnt (i, j) =
          ∑ x ∈ C i, ∑ j ∈ Ji, (((F t a).filter (fun s => s i = x ∧ s j = x + d)).card : ℝ) := by
        rw [Finset.sum_congr rfl hcnt_by_x, Finset.sum_comm]
      have hmul_le : (∑ j ∈ Ji, cnt (i, j)) * ((C i).card : ℝ) ≤
          (K * r d i * ((F t a).card : ℝ)) * ((C i).card : ℝ) := by
        rw [hswap_ix, Finset.sum_mul]
        have hterm_x : ∀ x ∈ C i,
            (∑ j ∈ Ji, (((F t a).filter (fun s => s i = x ∧ s j = x + d)).card : ℝ)) * ((C i).card : ℝ) ≤
              K * r d i * ((F t a).card : ℝ) := by
          intro x hx
          rw [Finset.sum_mul]
          let Jix : Finset (Fin n) := Ji.filter (fun j => x + d ∈ C j)
          have hzero : ∀ j ∈ Ji, j ∉ Jix →
              (((F t a).filter (fun s => s i = x ∧ s j = x + d)).card : ℝ) * ((C i).card : ℝ) = 0 := by
            intro j hj hnot
            have hnotC : x + d ∉ C j := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
            have hemp : (F t a).filter (fun s => s i = x ∧ s j = x + d) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro s hs hxy
              have hsA : s ∈ A := (Finset.mem_filter.mp hs).1
              apply hnotC
              rw [← hxy.2]
              exact hA s hsA j
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
          have hsum_eq :
              ∑ j ∈ Ji, (((F t a).filter (fun s => s i = x ∧ s j = x + d)).card : ℝ) * ((C i).card : ℝ) =
                ∑ j ∈ Jix, (((F t a).filter (fun s => s i = x ∧ s j = x + d)).card : ℝ) * ((C i).card : ℝ) :=
            (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
          rw [hsum_eq]
          have hJix_card : Jix.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro j₁ hj₁ j₂ hj₂
            have h1C : x + d ∈ C j₁ := (Finset.mem_filter.mp hj₁).2
            have h2C : x + d ∈ C j₂ := (Finset.mem_filter.mp hj₂).2
            by_contra hne
            exact hC_disj j₁ j₂ hne (x + d) h1C h2C
          refine sum_le_of_card_le_one Jix
            (fun j => (((F t a).filter (fun s => s i = x ∧ s j = x + d)).card : ℝ) * ((C i).card : ℝ))
            (K * r d i * ((F t a).card : ℝ))
            (mul_nonneg (mul_nonneg hK0 (hr0 d hd i)) (Nat.cast_nonneg _)) hJix_card ?_
          intro j hj
          have hjJi : j ∈ Ji := (Finset.mem_filter.mp hj).1
          have hjt : j ≠ t := (Finset.mem_erase.mp (Finset.mem_filter.mp hjJi).1).1
          have hij : i < j := (Finset.mem_filter.mp hjJi).2
          have hxdC : x + d ∈ C j := (Finset.mem_filter.mp hj).2
          have hjb := hjoint t a ha i j hij x hx (x + d) hxdC
          have hsize1 : size t i = ((C i).card : ℝ) := by
            dsimp only [size]; simp only [hit, ite_false]
          have hsize2 : size t j = ((C j).card : ℝ) := by
            dsimp only [size]; simp only [hjt, ite_false]
          rw [hsize1, hsize2] at hjb
          have hr1 : 1 ≤ r d i * ((C j).card : ℝ) := hrC d hd i j hij x hx hxdC
          set val : ℝ := (((F t a).filter (fun s => s i = x ∧ s j = x + d)).card : ℝ) * ((C i).card : ℝ)
          have hval0 : 0 ≤ val := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hC_pos i))
          have hrmul := mul_le_mul_of_nonneg_left hjb (hr0 d hd i)
          have h1le : val ≤ r d i * (val * ((C j).card : ℝ)) := by
            have h1 : val * 1 ≤ val * (r d i * ((C j).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hr1 hval0
            linarith
          linarith
        have hsum_le :
            ∑ x ∈ C i, (∑ j ∈ Ji, (((F t a).filter (fun s => s i = x ∧ s j = x + d)).card : ℝ)) * ((C i).card : ℝ) ≤
              ∑ _x ∈ C i, K * r d i * ((F t a).card : ℝ) :=
          Finset.sum_le_sum hterm_x
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((C i).card : ℝ)] at hsum_le
        exact hsum_le
      exact le_of_mul_le_mul_right hmul_le (hC_pos i)
    have hsum_r : r d t + ∑ i ∈ (Finset.univ : Finset (Fin n)).erase t, r d i = ∑ i, r d i :=
      Finset.add_sum_erase Finset.univ (fun i => r d i) (Finset.mem_univ t)
    have htot_eq :
        K * b * ((F t a).card : ℝ) + K * r d t * ((F t a).card : ℝ) +
          ∑ i ∈ (Finset.univ : Finset (Fin n)).erase t, K * r d i * ((F t a).card : ℝ) =
        (K * (b + ∑ i, r d i)) * ((F t a).card : ℝ) := by
      have hpull :
          ∑ i ∈ (Finset.univ : Finset (Fin n)).erase t, K * r d i * ((F t a).card : ℝ) =
            K * (∑ i ∈ (Finset.univ : Finset (Fin n)).erase t, r d i) * ((F t a).card : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hpull, ← hsum_r]
      ring
    have hle1 : (K * (b + ∑ i, r d i)) * ((F t a).card : ℝ) ≤ 1 * ((F t a).card : ℝ) :=
      mul_le_mul_of_nonneg_right (hKr d hd) (Nat.cast_nonneg _)
    linarith
  have hd_sum_le : ∀ d ∈ D, ∑ s ∈ A, w d s * ((N d s : ℝ) - 1) ≤ 0 := by
    intro d hd
    have hmin_ex : ∀ t : Fin n, ∃ a ∈ C t, ∀ x ∈ C t, g d t a ≤ g d t x :=
      fun t => Finset.exists_min_image (C t) (g d t) (hC_ne t)
    let astar : Fin n → ℕ := fun t => Classical.choose (hmin_ex t)
    have hastar_mem : ∀ t : Fin n, astar t ∈ C t :=
      fun t => (Classical.choose_spec (hmin_ex t)).1
    have hastar_min : ∀ t : Fin n, ∀ x ∈ C t, g d t (astar t) ≤ g d t x :=
      fun t => (Classical.choose_spec (hmin_ex t)).2
    let c' : ℝ := w d astar
    have hc'0 : 0 ≤ c' := hw0 d hd astar hastar_mem
    let g' : Fin n → ℕ → ℝ := fun t x => g d t x - g d t (astar t)
    have hg'0 : ∀ t : Fin n, ∀ x ∈ C t, 0 ≤ g' t x := by
      intro t x hx
      dsimp only [g']
      linarith [hastar_min t x hx]
    have hw_decomp : ∀ s : Fin n → ℕ, w d s = c' + ∑ t : Fin n, g' t (s t) := by
      intro s
      dsimp only [w, c', g']
      rw [Finset.sum_sub_distrib]
      ring
    have hF_le : ∀ (t : Fin n), ∀ a ∈ C t, ∑ s ∈ F t a, ((N d s : ℝ) - 1) ≤ 0 := by
      intro t a ha
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith [hcond d hd t a ha]
    have hpart_A : ∀ (t : Fin n) (hfun : (Fin n → ℕ) → ℝ),
        ∑ s ∈ A, hfun s = ∑ a ∈ C t, ∑ s ∈ F t a, hfun s := by
      intro t hfun
      have hmaps : ∀ s ∈ A, s t ∈ C t := fun s hs => hA s hs t
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hmain_A : ∑ s ∈ A, ((N d s : ℝ) - 1) ≤ 0 := by
      let t₀ : Fin n := ⟨0, hn⟩
      rw [hpart_A t₀ (fun s => (N d s : ℝ) - 1)]
      exact Finset.sum_nonpos (fun a ha => hF_le t₀ a ha)
    have hdecomp_sum :
        ∑ s ∈ A, w d s * ((N d s : ℝ) - 1) =
          c' * (∑ s ∈ A, ((N d s : ℝ) - 1)) +
          ∑ t : Fin n, ∑ a ∈ C t, g' t a * (∑ s ∈ F t a, ((N d s : ℝ) - 1)) := by
      have h1 : ∑ s ∈ A, w d s * ((N d s : ℝ) - 1) =
          ∑ s ∈ A, (c' * ((N d s : ℝ) - 1) + ∑ t : Fin n, g' t (s t) * ((N d s : ℝ) - 1)) := by
        refine Finset.sum_congr rfl ?_
        intro s _
        rw [hw_decomp s, add_mul, Finset.sum_mul]
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro t _
      rw [hpart_A t (fun s => g' t (s t) * ((N d s : ℝ) - 1))]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s hs
      have hst : s t = a := (Finset.mem_filter.mp hs).2
      rw [hst]
    rw [hdecomp_sum]
    have hterm1 : c' * (∑ s ∈ A, ((N d s : ℝ) - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc'0 hmain_A
    have hterm2 : ∑ t : Fin n, ∑ a ∈ C t, g' t a * (∑ s ∈ F t a, ((N d s : ℝ) - 1)) ≤ 0 :=
      Finset.sum_nonpos (fun t _ => Finset.sum_nonpos (fun a ha =>
        mul_nonpos_of_nonneg_of_nonpos (hg'0 t a ha) (hF_le t a ha)))
    linarith
  have htot : ∑ s ∈ A, ∑ d ∈ D, w d s * ((N d s : ℝ) - 1) ≤ 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos hd_sum_le
  by_contra hall
  push Not at hall
  have hpos : 0 < ∑ s ∈ A, ∑ d ∈ D, w d s * ((N d s : ℝ) - 1) :=
    Finset.sum_pos hall hAne
  linarith
