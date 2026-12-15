import Mathlib
import Conjectures.CaccettaHaggkvist.DhpPartitionCounting
import Conjectures.CaccettaHaggkvist.ZeroSqrtFeedbackTriangleEngine

namespace CklsProof

open Finset
open scoped Classical

noncomputable section

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp :
      (∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
        2 * (s.card : ℤ) * (∑ x ∈ s, ((f x : ℤ) ^ 2)) - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
    have h1 : ∀ x ∈ s,
        (∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
          (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) +
            ∑ y ∈ s, (f y : ℤ) ^ 2 := by
      intro x _
      have : ∀ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
          (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) + (f y : ℤ) ^ 2 := by
        intro y _; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  have hint : (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 := by
    linarith
  exact_mod_cast hint

private lemma ckls_algebra_contradiction (c g k S : ℕ)
    (h1 : (4 * ((173 : ℚ) / 1077)) * (g : ℚ) >
      4 * (c : ℚ) + (c : ℚ) * ((c : ℚ) - 1) + (1 - ((173 : ℚ) / 1077)) * (k : ℚ))
    (hk : 4 * k ≤ c * c)
    (hS : S * S ≤ c * c * g)
    (h2 : (1 + ((173 : ℚ) / 1077)) * ((S : ℚ) + (k : ℚ)) > (g : ℚ)) :
    False := by
  by_cases hc0 : c = 0
  · subst hc0
    have hk0 : k = 0 := by omega
    have hS0 : S = 0 := by nlinarith
    subst hk0; subst hS0
    have hg0 : (0 : ℚ) ≤ (g : ℚ) := Nat.cast_nonneg g
    simp at h2
    linarith
  · set μ : ℚ := 173 / 1077
    have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hc0
    set c2 : ℚ := (c : ℚ) * (c : ℚ)
    have hc2_pos : 0 < c2 := mul_pos hc_pos hc_pos
    have hk_q : 4 * (k : ℚ) ≤ c2 := by dsimp [c2]; exact_mod_cast hk
    have hS_q : (S : ℚ) * (S : ℚ) ≤ c2 * (g : ℚ) := by dsimp [c2]; exact_mod_cast hS
    set d : ℚ := c2 - 4 * (k : ℚ)
    have hd_nn : 0 ≤ d := by linarith
    set g0 : ℚ := (c2 + (1 - μ) * (k : ℚ)) / (4 * μ)
    have hg_gt_g0 : (g : ℚ) > g0 := by
      have h1' : 4 * μ * (g : ℚ) > c2 + (1 - μ) * (k : ℚ) := by
        have : 4 * (c : ℚ) + (c : ℚ) * ((c : ℚ) - 1) = c2 + 3 * (c : ℚ) := by
          dsimp [c2]; ring
        linarith
      have hμ_pos : (0 : ℚ) < 4 * μ := by dsimp [μ]; norm_num
      have := (div_lt_iff₀ hμ_pos).2 (by linarith : c2 + (1 - μ) * (k : ℚ) < (g : ℚ) * (4 * μ))
      exact this
    have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hg_sub_pos : (0 : ℚ) < (g : ℚ) - (1 + μ) * (k : ℚ) := by
      have hg0_ge : g0 - (1 + μ) * (k : ℚ) > 0 := by
        have hlin : g0 - (1 + μ) * (k : ℚ) =
            ((1077 : ℚ) / 692) * d + ((1187081 : ℚ) / 186321) * (k : ℚ) := by
          dsimp [g0, d, μ]; ring
        have hpos_sum : 0 < d + 4 * (k : ℚ) := by dsimp [d]; linarith
        rw [hlin]
        linarith
      linarith
    have hsq_lt : ((g : ℚ) - (1 + μ) * (k : ℚ)) ^ 2 < ((1 + μ) * (S : ℚ)) ^ 2 := by
      have hlin : (g : ℚ) - (1 + μ) * (k : ℚ) < (1 + μ) * (S : ℚ) := by linarith
      nlinarith
    have hQg_neg : ((g : ℚ) - (1 + μ) * (k : ℚ)) ^ 2 - (1 + μ) ^ 2 * c2 * (g : ℚ) < 0 := by
      have hS_bound : ((1 + μ) * (S : ℚ)) ^ 2 ≤ (1 + μ) ^ 2 * c2 * (g : ℚ) := by
        have hmu_sq : (0 : ℚ) ≤ (1 + μ) ^ 2 := sq_nonneg _
        have : ((1 + μ) * (S : ℚ)) ^ 2 = (1 + μ) ^ 2 * ((S : ℚ) * (S : ℚ)) := by ring
        rw [this]
        nlinarith
      linarith
    have hQg_gt_Qg0 :
        ((g : ℚ) - (1 + μ) * (k : ℚ)) ^ 2 - (1 + μ) ^ 2 * c2 * (g : ℚ) >
        (g0 - (1 + μ) * (k : ℚ)) ^ 2 - (1 + μ) ^ 2 * c2 * g0 := by
      have hdiff :
          (((g : ℚ) - (1 + μ) * (k : ℚ)) ^ 2 - (1 + μ) ^ 2 * c2 * (g : ℚ)) -
          ((g0 - (1 + μ) * (k : ℚ)) ^ 2 - (1 + μ) ^ 2 * c2 * g0) =
          ((g : ℚ) - g0) * ((g : ℚ) + g0 - 2 * (1 + μ) * (k : ℚ) - (1 + μ) ^ 2 * c2) := by
        ring
      have hslope : 2 * g0 - 2 * (1 + μ) * (k : ℚ) - (1 + μ) ^ 2 * c2 > 0 := by
        have hrew : 2 * g0 - 2 * (1 + μ) * (k : ℚ) - (1 + μ) ^ 2 * c2 =
            ((708618533 : ℚ) / 401335434) * c2 + ((54304 : ℚ) / 186321) * (k : ℚ) := by
          dsimp [g0, μ]; ring
        rw [hrew]
        linarith
      nlinarith
    have hQg0_pos : (g0 - (1 + μ) * (k : ℚ)) ^ 2 - (1 + μ) ^ 2 * c2 * g0 > 0 := by
      have hpoly :
          (g0 - (1 + μ) * (k : ℚ)) ^ 2 - (1 + μ) ^ 2 * c2 * g0 =
          ((46076944 : ℚ) / 34715515041) * d ^ 2 +
          ((3747901112 : ℚ) / 11571838347) * d * c2 +
          ((292550561 : ℚ) / 555448240656) * c2 ^ 2 := by
        dsimp [g0, d, μ]
        ring
      rw [hpoly]
      nlinarith
    linarith

private def Rel (V : Type) := V → V → Prop

private def Walk {V : Type} (A : Rel V) (m : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))

private def Cycle {V : Type} (A : Rel V) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private def Arcs {V : Type} [Fintype V] (A : Rel V) : Finset (V × V) :=
  Finset.univ.filter (fun p : V × V => A p.1 p.2)

private def NonAdj {V : Type} (A : Rel V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ A u v ∧ ¬ A v u

private def NonEdges {V : Type} [Fintype V] (A : Rel V) : ℕ :=
  (Finset.univ.filter (fun p : V × V => NonAdj A p.1 p.2)).card

private def Acyclic {V : Type} (B : Rel V) : Prop :=
  ∀ v m, 0 < m → ¬ Walk B m v v

private def FeedbackSet {V : Type} [Fintype V] (A : Rel V) (F : Finset (V × V)) : Prop :=
  F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)

private lemma no_two_cycle_asym {V : Type} (A : Rel V)
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) {x y : V} (hxy : A x y) : ¬ A y x := by
  intro hyx
  have hne : x ≠ y := by rintro rfl; exact hirr x hxy
  apply h2
  refine ⟨fun i => if i.val = 0 then x else y, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]
  · intro i
    fin_cases i
    · exact hxy
    · exact hyx

private lemma no_three_cycle_tri {V : Type} (A : Rel V)
    (hirr : ∀ i, ¬ A i i) (h3 : ¬ Cycle A 3) {x y z : V}
    (hxy : A x y) (hyz : A y z) : ¬ A z x := by
  intro hzx
  have hxy_ne : x ≠ y := by rintro rfl; exact hirr x hxy
  have hyz_ne : y ≠ z := by rintro rfl; exact hirr y hyz
  have hzx_ne : z ≠ x := by rintro rfl; exact hirr z hzx
  apply h3
  refine ⟨fun i => if i.val = 0 then x else if i.val = 1 then y else z, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy_ne, hxy_ne.symm, hyz_ne, hyz_ne.symm, hzx_ne, hzx_ne.symm]
  · intro i
    fin_cases i
    · exact hxy
    · exact hyz
    · exact hzx

private lemma exists_good_partition (V : Type) [Fintype V] [Nonempty V]
    (A : Rel V) (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3) :
    ∃ (v : V) (CB : Finset V),
      CB ⊆ Finset.univ.filter (fun u => NonAdj A v u) ∧
      let OutV := Finset.univ.filter (A v)
      let InV := Finset.univ.filter (fun w => A w v)
      let CV := Finset.univ.filter (fun u => NonAdj A v u)
      let V1 := InV ∪ CB
      let V2 := OutV ∪ (CV \ CB)
      let TwoRho :=
        (Finset.univ.filter (fun p : V × V =>
          NonAdj A p.1 p.2 ∧ ¬ (p.1 ∈ V1 ∧ p.2 ∈ V1) ∧ ¬ (p.1 ∈ V2 ∧ p.2 ∈ V2))).card
      let Tau := ((V2 ×ˢ V1).filter (fun p => A p.1 p.2)).card
      2500 * Tau ≤ 1077 * TwoRho := by
  set μ : ℚ := 173 / 1077
  let Out : V → Finset V := fun v => Finset.univ.filter (A v)
  let InN : V → Finset V := fun v => Finset.univ.filter (fun w => A w v)
  let Cset : V → Finset V := fun v => Finset.univ.filter (fun u => NonAdj A v u)
  let Gval : V → ℕ := fun v => ((Out v ×ˢ InN v).filter (fun p => NonAdj A p.1 p.2)).card
  let Tval : V → ℕ := fun v => ((Cset v ×ˢ Cset v).filter (fun p => A p.1 p.2)).card
  have hcast : ∀ (Tau TwoRho : ℕ),
      2 * (1 + μ) * (Tau : ℚ) ≤ (TwoRho : ℚ) → 2500 * Tau ≤ 1077 * TwoRho := by
    intro Tau TwoRho hq
    have hq' : (2500 : ℚ) * (Tau : ℚ) ≤ (1077 : ℚ) * (TwoRho : ℚ) := by
      dsimp [μ] at hq
      linarith
    exact_mod_cast hq'
  by_cases hdhp :
      4 * μ * (∑ v : V, (Gval v : ℚ)) ≤
        ∑ v : V, (4 * ((Cset v).card : ℚ) +
          ((Cset v).card : ℚ) * (((Cset v).card : ℚ) - 1) +
          (1 - μ) * (Tval v : ℚ))
  · have hB : ∀ v, DHP.B A v = Cset v := by
      intro v; apply Finset.ext; intro u
      dsimp only [DHP.B, Cset]
      rw [@Finset.mem_filter, @Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, DHP.C, NonAdj]
    have hG : ∀ v, DHP.Gval A v = Gval v := by
      intro v
      dsimp only [DHP.Gval, Gval, Out, InN]
      congr 1; apply Finset.ext; intro p
      rw [@Finset.mem_filter, @Finset.mem_filter]
      simp only [DHP.C, NonAdj]
    have hT : ∀ v, DHP.Tval A v = Tval v := by
      intro v
      dsimp only [DHP.Tval, Tval]
      congr 1; apply Finset.ext; intro p
      simp only [Finset.mem_filter, Finset.mem_product, hB]
    have hdhp' : 4 * μ * (∑ v : V, (DHP.Gval A v : ℚ)) ≤
        ∑ v : V, (4 * ((DHP.B A v).card : ℚ) +
          ((DHP.B A v).card : ℚ) * (((DHP.B A v).card : ℚ) - 1) +
          (1 - μ) * (DHP.Tval A v : ℚ)) := by
      simpa only [hB, hG, hT] using hdhp
    obtain ⟨f, v, hf⟩ := DHP.calcMass A μ hirr h2 h3 hdhp'
    refine ⟨v, DHP.X A f v, ?_, ?_⟩
    · intro x hx
      have hxB : x ∈ DHP.B A v := Finset.filter_subset _ _ hx
      rw [hB v] at hxB
      exact hxB
    · apply hcast
      have htau_eq : DHP.tau A f v =
          (((Finset.univ.filter (A v) ∪ Finset.univ.filter (fun u => NonAdj A v u) \ DHP.X A f v) ×ˢ
            (Finset.univ.filter (fun w => A w v) ∪ DHP.X A f v)).filter (fun p => A p.1 p.2)).card := by
        dsimp only [DHP.tau, DHP.R, DHP.L]
        congr 1; apply Finset.ext; intro p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_univ, true_and, hB, Cset]
      have hrho_eq : DHP.rho A f v =
          (Finset.univ.filter (fun p : V × V =>
            NonAdj A p.1 p.2 ∧
            ¬ (p.1 ∈ Finset.univ.filter (fun w => A w v) ∪ DHP.X A f v ∧
               p.2 ∈ Finset.univ.filter (fun w => A w v) ∪ DHP.X A f v) ∧
            ¬ (p.1 ∈ Finset.univ.filter (A v) ∪ Finset.univ.filter (fun u => NonAdj A v u) \ DHP.X A f v ∧
               p.2 ∈ Finset.univ.filter (A v) ∪ Finset.univ.filter (fun u => NonAdj A v u) \ DHP.X A f v))).card := by
        dsimp only [DHP.rho, DHP.R, DHP.L]
        congr 1; apply Finset.ext; intro p
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
          true_and, DHP.C, NonAdj, hB, Cset]
      rw [← htau_eq, ← hrho_eq]
      exact hf
  · push Not at hdhp
    have hex_v : ∃ v : V,
        4 * μ * (Gval v : ℚ) >
          4 * ((Cset v).card : ℚ) +
          ((Cset v).card : ℚ) * (((Cset v).card : ℚ) - 1) +
          (1 - μ) * (Tval v : ℚ) := by
      by_contra hall
      push Not at hall
      have hsum :
          (∑ v : V, 4 * μ * (Gval v : ℚ)) ≤
            ∑ v : V, (4 * ((Cset v).card : ℚ) +
              ((Cset v).card : ℚ) * (((Cset v).card : ℚ) - 1) +
              (1 - μ) * (Tval v : ℚ)) :=
        Finset.sum_le_sum fun v _ => hall v
      rw [← Finset.mul_sum] at hsum
      linarith
    rcases hex_v with ⟨v, hv⟩
    let a : V → ℕ := fun x => ((Out v).filter (fun u => A u x)).card
    let b : V → ℕ := fun x => ((InN v).filter (fun w => A x w)).card
    let CB : Finset V := (Cset v).filter (fun x => a x ≤ b x)
    let C2 : Finset V := Cset v \ CB
    refine ⟨v, CB, Finset.filter_subset _ _, ?_⟩
    dsimp only
    let V1 := InN v ∪ CB
    let V2 := Out v ∪ C2
    let TwoRhoSet := Finset.univ.filter (fun p : V × V =>
      NonAdj A p.1 p.2 ∧ ¬ (p.1 ∈ V1 ∧ p.2 ∈ V1) ∧ ¬ (p.1 ∈ V2 ∧ p.2 ∈ V2))
    let TauSet := (V2 ×ˢ V1).filter (fun p => A p.1 p.2)
    change 2500 * TauSet.card ≤ 1077 * TwoRhoSet.card
    apply hcast
    by_contra hbad
    push Not at hbad
    have hasym : ∀ {x y}, A x y → ¬ A y x := fun h => no_two_cycle_asym A hirr h2 h
    have htri : ∀ {x y z}, A x y → A y z → ¬ A z x :=
      fun hxy hyz => no_three_cycle_tri A hirr h3 hxy hyz
    -- 1. For every x, a x * b x ≤ Gval v
    have hab_le : ∀ x : V, a x * b x ≤ Gval v := by
      intro x
      have hsub :
          ((Out v).filter (fun u => A u x)) ×ˢ ((InN v).filter (fun w => A x w)) ⊆
            (Out v ×ˢ InN v).filter (fun p => NonAdj A p.1 p.2) := by
        intro p hp
        simp only [mem_product, mem_filter, mem_univ, true_and, Out, InN] at hp ⊢
        rcases hp with ⟨⟨hvu, hux⟩, ⟨hwv, hxw⟩⟩
        refine ⟨⟨hvu, hwv⟩, ?_, ?_, ?_⟩
        · intro heq; rw [heq] at hvu; exact hasym hvu hwv
        · exact fun huw => htri hvu huw hwv
        · exact fun hwu => htri hux hxw hwu
      calc a x * b x
          = (((Out v).filter (fun u => A u x)) ×ˢ ((InN v).filter (fun w => A x w))).card :=
            (Finset.card_product _ _).symm
        _ ≤ Gval v := Finset.card_le_card hsub
    -- 2. Define m x = min (a x) (b x), S = ∑ x ∈ Cset v, m x
    let m : V → ℕ := fun x => if a x ≤ b x then a x else b x
    have hm_sq : ∀ x : V, (m x) ^ 2 ≤ Gval v := by
      intro x
      dsimp [m]
      split_ifs with hle
      · calc a x ^ 2 = a x * a x := sq (a x)
          _ ≤ a x * b x := Nat.mul_le_mul_left (a x) hle
          _ ≤ Gval v := hab_le x
      · have hlt : b x ≤ a x := Nat.le_of_not_ge hle
        calc b x ^ 2 = b x * b x := sq (b x)
          _ ≤ a x * b x := Nat.mul_le_mul_right (b x) hlt
          _ ≤ Gval v := hab_le x
    set S : ℕ := ∑ x ∈ Cset v, m x
    have hS_sq : S * S ≤ (Cset v).card * (Cset v).card * Gval v := by
      have hcs := sq_sum_le_card_mul_sum_sq (Cset v) m
      have hsum_le : (∑ x ∈ Cset v, (m x) ^ 2) ≤ (Cset v).card * Gval v := by
        calc ∑ x ∈ Cset v, (m x) ^ 2
            ≤ ∑ _x ∈ Cset v, Gval v := Finset.sum_le_sum fun x _ => hm_sq x
          _ = (Cset v).card * Gval v := by rw [Finset.sum_const, smul_eq_mul]
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ (Cset v).card * ∑ x ∈ Cset v, (m x) ^ 2 := hcs
        _ ≤ (Cset v).card * ((Cset v).card * Gval v) := Nat.mul_le_mul_left _ hsum_le
        _ = (Cset v).card * (Cset v).card * Gval v := by ring
    -- 3. Bound TauSet.card ≤ S + k
    let KSet := (C2 ×ˢ CB).filter (fun p => A p.1 p.2)
    set k : ℕ := KSet.card
    have hTau_le : TauSet.card ≤ S + k := by
      let E1 := (Out v ×ˢ CB).filter (fun p => A p.1 p.2)
      let E2 := (C2 ×ˢ InN v).filter (fun p => A p.1 p.2)
      have hsub : TauSet ⊆ (E1 ∪ E2) ∪ KSet := by
        intro p hp
        simp only [TauSet, V1, V2, mem_filter, mem_product, mem_union] at hp ⊢
        rcases hp with ⟨⟨hu, hw⟩, huv⟩
        rcases hu with huO | huC2 <;> rcases hw with hwI | hwCB
        · simp only [Out, InN, mem_filter, mem_univ, true_and] at huO hwI
          exact False.elim (htri huO huv hwI)
        · left; left; simp [E1, huO, hwCB, huv]
        · left; right; simp [E2, huC2, hwI, huv]
        · right; simp [KSet, huC2, hwCB, huv]
      have hE1 : E1.card = ∑ x ∈ CB, a x := by
        dsimp only [E1, a]
        rw [Finset.card_filter, Finset.sum_product_right]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.card_filter]
      have hE2 : E2.card = ∑ x ∈ C2, b x := by
        dsimp only [E2, b]
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.card_filter]
      have hS_eq : S = (∑ x ∈ CB, a x) + (∑ x ∈ C2, b x) := by
        have hpart : CB ∪ C2 = Cset v := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
        have hdisj : Disjoint CB C2 := Finset.disjoint_sdiff
        calc S = ∑ x ∈ CB ∪ C2, m x := by rw [hpart]
          _ = (∑ x ∈ CB, m x) + (∑ x ∈ C2, m x) := Finset.sum_union hdisj
          _ = (∑ x ∈ CB, a x) + (∑ x ∈ C2, b x) := by
            congr 1
            · apply Finset.sum_congr rfl
              intro x hx
              simp only [CB, mem_filter] at hx
              simp [m, hx.2]
            · apply Finset.sum_congr rfl
              intro x hx
              simp only [C2, CB, mem_sdiff, mem_filter] at hx
              have hnot : ¬ a x ≤ b x := fun hle => hx.2 ⟨hx.1, hle⟩
              simp [m, hnot]
      calc TauSet.card
          ≤ ((E1 ∪ E2) ∪ KSet).card := Finset.card_le_card hsub
        _ ≤ (E1 ∪ E2).card + KSet.card := Finset.card_union_le _ _
        _ ≤ E1.card + E2.card + KSet.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = S + k := by rw [hE1, hE2, hS_eq]
    -- 4. Bound k ≤ Tval v and 4 * k ≤ (Cset v).card ^ 2
    have hk_le_T : k ≤ Tval v := by
      apply Finset.card_le_card
      intro p hp
      simp only [KSet, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨Finset.sdiff_subset hp.1.1, Finset.filter_subset _ _ hp.1.2⟩, hp.2⟩
    have hk_le_q : 4 * k ≤ (Cset v).card * (Cset v).card := by
      have hk1 : k ≤ C2.card * CB.card := by
        calc k ≤ (C2 ×ˢ CB).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = C2.card * CB.card := Finset.card_product _ _
      have hcard_sum : CB.card + C2.card = (Cset v).card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hint : (4 : ℤ) * (k : ℤ) ≤ ((Cset v).card : ℤ) * ((Cset v).card : ℤ) := by
        have hk1z : (k : ℤ) ≤ (C2.card : ℤ) * (CB.card : ℤ) := by exact_mod_cast hk1
        have hsumz : (CB.card : ℤ) + (C2.card : ℤ) = ((Cset v).card : ℤ) := by exact_mod_cast hcard_sum
        nlinarith [sq_nonneg ((CB.card : ℤ) - (C2.card : ℤ))]
      exact_mod_cast hint
    -- 5. Bound 2 * Gval v ≤ TwoRhoSet.card
    have hTwoRho_ge : 2 * Gval v ≤ TwoRhoSet.card := by
      let GSet := (Out v ×ˢ InN v).filter (fun p => NonAdj A p.1 p.2)
      let GRev := GSet.image Prod.swap
      have hGRev_card : GRev.card = GSet.card :=
        Finset.card_image_of_injective _ Prod.swap_injective
      have hdisj : Disjoint GSet GRev := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [GSet, GRev, mem_image, mem_filter, mem_product, mem_univ, true_and, Out, InN] at hp1 hp2
        rcases hp2 with ⟨q, ⟨⟨hqO, hqI⟩, _⟩, rfl⟩
        exact hasym hp1.1.1 hqI
      have hsub1 : GSet ⊆ TwoRhoSet := by
        intro p hp
        dsimp only [GSet, TwoRhoSet] at hp ⊢
        rw [Finset.mem_filter] at hp ⊢
        rw [Finset.mem_product] at hp
        rcases hp with ⟨⟨hpO, hpI⟩, hna⟩
        have hvu : A v p.1 := (Finset.mem_filter.mp hpO).2
        have hwv : A p.2 v := (Finset.mem_filter.mp hpI).2
        refine ⟨Finset.mem_univ p, hna, ?_, ?_⟩
        · rintro ⟨hu1, _⟩
          dsimp only [V1] at hu1
          rcases Finset.mem_union.mp hu1 with huI | huCB
          · exact hasym hvu (Finset.mem_filter.mp huI).2
          · have huC : p.1 ∈ Cset v := Finset.filter_subset _ _ huCB
            exact (Finset.mem_filter.mp huC).2.2.1 hvu
        · rintro ⟨_, hw2⟩
          dsimp only [V2] at hw2
          rcases Finset.mem_union.mp hw2 with hwO | hwC2
          · exact hasym (Finset.mem_filter.mp hwO).2 hwv
          · have hwC : p.2 ∈ Cset v := Finset.sdiff_subset hwC2
            exact (Finset.mem_filter.mp hwC).2.2.2 hwv
      have hsub2 : GRev ⊆ TwoRhoSet := by
        intro p hp
        simp only [GRev, mem_image] at hp
        rcases hp with ⟨q, hq, rfl⟩
        have hq' := hsub1 hq
        dsimp only [TwoRhoSet] at hq' ⊢
        rw [Finset.mem_filter] at hq' ⊢
        refine ⟨Finset.mem_univ _, ⟨hq'.2.1.1.symm, hq'.2.1.2.2, hq'.2.1.2.1⟩, ?_, ?_⟩
        · rintro ⟨h1, h2⟩; exact hq'.2.2.1 ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact hq'.2.2.2 ⟨h2, h1⟩
      have hGSet_eq : GSet.card = Gval v := rfl
      calc 2 * Gval v = GSet.card + GRev.card := by rw [hGRev_card, hGSet_eq]; omega
        _ = (GSet ∪ GRev).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ TwoRhoSet.card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    -- 6. Trigger pure rational contradiction!
    have h1_k : (4 * μ) * (Gval v : ℚ) >
        4 * ((Cset v).card : ℚ) + ((Cset v).card : ℚ) * (((Cset v).card : ℚ) - 1) +
        (1 - μ) * (k : ℚ) := by
      have hk_T_q : (k : ℚ) ≤ (Tval v : ℚ) := by exact_mod_cast hk_le_T
      have h1m_nn : (0 : ℚ) ≤ 1 - μ := by dsimp [μ]; norm_num
      nlinarith
    have h2_S : (1 + μ) * ((S : ℚ) + (k : ℚ)) > (Gval v : ℚ) := by
      have hTau_q : (TauSet.card : ℚ) ≤ (S : ℚ) + (k : ℚ) := by exact_mod_cast hTau_le
      have hRho_q : 2 * (Gval v : ℚ) ≤ (TwoRhoSet.card : ℚ) := by exact_mod_cast hTwoRho_ge
      have h1p_pos : (0 : ℚ) < 1 + μ := by dsimp [μ]; norm_num
      nlinarith
    exact ckls_algebra_contradiction (Cset v).card (Gval v) k S h1_k hk_le_q hS_sq h2_S

private lemma induced_no_cycle {V : Type} (A : Rel V) (S : Finset V) (m : ℕ)
    (hm : ¬ Cycle A m) : ¬ Cycle (fun (x y : {u : V // u ∈ S}) => A x.1 y.1) m := by
  rintro ⟨f, hinj, hstep⟩
  apply hm
  refine ⟨fun i => (f i).1, ?_, hstep⟩
  intro i j hij
  exact hinj (Subtype.ext hij)

private lemma main_induction :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V], Fintype.card V = n →
      ∀ (A : Rel V), (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 2500 * F.card ≤ 1077 * NonEdges A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hcard A hirr h2 h3
    have hasym : ∀ {x y}, A x y → ¬ A y x := fun h => no_two_cycle_asym A hirr h2 h
    obtain ⟨v, CB, hCB, hbound⟩ := exists_good_partition V A hirr h2 h3
    dsimp only at hbound
    set OutV := Finset.univ.filter (A v)
    set InV := Finset.univ.filter (fun w => A w v)
    set CV := Finset.univ.filter (fun u => NonAdj A v u)
    set V1 := InV ∪ CB
    set V2 := OutV ∪ (CV \ CB)
    have hmem_CV : ∀ {x : V}, x ∈ CV ↔ NonAdj A v x := by
      intro x; dsimp only [CV]; rw [Finset.mem_filter]; simp
    have hv_not_V1 : v ∉ V1 := by
      simp only [V1, InV, mem_union, mem_filter, mem_univ, true_and]
      rintro (h | h)
      · exact hirr v h
      · exact (hmem_CV.mp (hCB h)).1 rfl
    have hv_not_V2 : v ∉ V2 := by
      simp only [V2, OutV, mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
      rintro (h | ⟨h, _⟩)
      · exact hirr v h
      · exact (hmem_CV.mp h).1 rfl
    have hdisj_V12 : Disjoint V1 V2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [V1, V2, InV, OutV, mem_union, mem_sdiff, mem_filter, mem_univ, true_and] at hx1 hx2
      rcases hx1 with hxI | hxCB <;> rcases hx2 with hxO | ⟨hxC, hxNotCB⟩
      · exact hasym hxO hxI
      · exact (hmem_CV.mp hxC).2.2 hxI
      · exact (hmem_CV.mp (hCB hxCB)).2.1 hxO
      · exact hxNotCB hxCB
    have hcover : ∀ x : V, x = v ∨ x ∈ V1 ∨ x ∈ V2 := by
      intro x
      by_cases hxv : x = v
      · exact Or.inl hxv
      · by_cases hvx : A v x
        · right; right; simp [V2, OutV, hvx]
        · by_cases hxvA : A x v
          · right; left; simp [V1, InV, hxvA]
          · have hxC : x ∈ CV := hmem_CV.mpr ⟨Ne.symm hxv, hvx, hxvA⟩
            by_cases hxCB : x ∈ CB
            · right; left; simp [V1, hxCB]
            · right; right; simp [V2, hxC, hxCB]
    -- Helper to apply IH on any proper subset S (v ∉ S)
    have sub_ih : ∀ (S : Finset V), v ∉ S →
        ∃ FsubV : Finset (V × V),
          FsubV ⊆ (S ×ˢ S).filter (fun p => A p.1 p.2) ∧
          (∀ (f : ℕ → V) (m : ℕ), 0 < m → f 0 = f m →
            (∀ i ≤ m, f i ∈ S) → ¬ ∀ i < m, A (f i) (f (i + 1)) ∧ (f i, f (i + 1)) ∉ FsubV) ∧
          2500 * FsubV.card ≤
            1077 * (Finset.univ.filter (fun p : V × V =>
              p.1 ∈ S ∧ p.2 ∈ S ∧ NonAdj A p.1 p.2)).card := by
      intro S hvS
      by_cases hSne : S.Nonempty
      · have : Nonempty {u : V // u ∈ S} := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
        have hlt : Fintype.card {u : V // u ∈ S} < n := by
          rw [Fintype.card_coe, ← hcard]
          exact Finset.card_lt_card ⟨Finset.subset_univ S, fun hsub => hvS (hsub (Finset.mem_univ v))⟩
        let AS : Rel {u : V // u ∈ S} := fun x y => A x.1 y.1
        obtain ⟨Fsub, ⟨hFsub_arcs, hFsub_acyc⟩, hFsub_card⟩ :=
          ih (Fintype.card {u : V // u ∈ S}) hlt {u : V // u ∈ S} rfl AS
            (fun x => hirr x.1) (induced_no_cycle A S 2 h2) (induced_no_cycle A S 3 h3)
        let emb : ({u : V // u ∈ S} × {u : V // u ∈ S}) ↪ (V × V) :=
          ⟨fun p => (p.1.1, p.2.1), by
            intro p q hpq
            rcases Prod.mk.inj hpq with ⟨h1, h2⟩
            exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
        let FsubV : Finset (V × V) := Fsub.map emb
        refine ⟨FsubV, ?_, ?_, ?_⟩
        · intro p hp
          simp only [FsubV, Finset.mem_map] at hp
          rcases hp with ⟨q, hq, rfl⟩
          have hqa := hFsub_arcs hq
          simp only [Arcs, AS, mem_filter, mem_univ, true_and] at hqa
          simp only [Finset.mem_filter, Finset.mem_product, emb]
          exact ⟨⟨q.1.2, q.2.2⟩, hqa⟩
        · intro f m hm hfm hfS hsteps
          apply hFsub_acyc ⟨f 0, hfS 0 (Nat.zero_le m)⟩ m hm
          refine ⟨fun i => if h : i ≤ m then ⟨f i, hfS i h⟩ else ⟨f 0, hfS 0 (Nat.zero_le m)⟩,
            by simp, by simp [hfm], ?_⟩
          intro i hi
          have hi1 : i ≤ m := Nat.le_of_lt hi
          have hi2 : i + 1 ≤ m := hi
          simp only [hi1, hi2, ↓reduceDIte]
          refine ⟨(hsteps i hi).1, ?_⟩
          intro hmem
          apply (hsteps i hi).2
          exact Finset.mem_map.mpr ⟨_, hmem, rfl⟩
        · have hcardFsubV : FsubV.card = Fsub.card := Finset.card_map emb
          have hNE : NonEdges AS =
              (Finset.univ.filter (fun p : V × V =>
                p.1 ∈ S ∧ p.2 ∈ S ∧ NonAdj A p.1 p.2)).card := by
            have hEq :
                Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ NonAdj A p.1 p.2) =
                (Finset.univ.filter (fun q : {u : V // u ∈ S} × {u : V // u ∈ S} =>
                  NonAdj AS q.1 q.2)).map emb := by
              ext ⟨x, y⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
                Prod.exists, Subtype.exists]
              constructor
              · rintro ⟨hx, hy, hne, h1, h2⟩
                exact ⟨x, hx, y, hy, ⟨fun h => hne (congrArg Subtype.val h), h1, h2⟩, rfl⟩
              · rintro ⟨x', hx', y', hy', ⟨hne, h1, h2⟩, hpq⟩
                rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
                exact ⟨hx', hy', fun h => hne (Subtype.ext h), h1, h2⟩
            rw [hEq, Finset.card_map]
            rfl
          rw [hcardFsubV, ← hNE]
          exact hFsub_card
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        refine ⟨∅, by simp, ?_, by simp⟩
        intro f m hm _ hfS _
        exact (Finset.notMem_empty (f 0)) (hfS 0 (Nat.zero_le m))
    obtain ⟨F1, hF1_sub, hF1_acyc, hF1_card⟩ := sub_ih V1 hv_not_V1
    obtain ⟨F2, hF2_sub, hF2_acyc, hF2_card⟩ := sub_ih V2 hv_not_V2
    let E21 : Finset (V × V) := (V2 ×ˢ V1).filter (fun p => A p.1 p.2)
    let F : Finset (V × V) := (F1 ∪ F2) ∪ E21
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · -- F ⊆ Arcs A
      intro p hp
      simp only [F, mem_union] at hp
      rcases hp with (h1 | h2) | h3
      · have := hF1_sub h1; simp only [mem_filter, Arcs, mem_univ, true_and] at this ⊢; exact this.2
      · have := hF2_sub h2; simp only [mem_filter, Arcs, mem_univ, true_and] at this ⊢; exact this.2
      · simp only [E21, mem_filter, Arcs, mem_univ, true_and] at h3 ⊢; exact h3.2
    · -- Acyclic (A \ F)
      intro u m hm ⟨f, hf0, hfm, hsteps⟩
      let rk : V → ℕ := fun x => if x ∈ V1 then 0 else if x = v then 1 else 2
      have hmono : ∀ i < m, rk (f i) ≤ rk (f (i + 1)) := by
        intro i hi
        obtain ⟨hA, hnotF⟩ := hsteps i hi
        rcases hcover (f i) with hxv | hx1 | hx2
        · -- f i = v, so A v (f (i+1)), hence f (i+1) ∈ OutV ⊆ V2
          have hy2 : f (i + 1) ∈ V2 := by simp [V2, OutV, ← hxv, hA]
          have hy_not_1 : f (i + 1) ∉ V1 := Finset.disjoint_right.mp hdisj_V12 hy2
          have hy_not_v : f (i + 1) ≠ v := fun h => hv_not_V2 (h ▸ hy2)
          simp [rk, hxv, hv_not_V1, hy_not_1, hy_not_v]
        · -- f i ∈ V1, rk = 0
          simp [rk, hx1]
        · -- f i ∈ V2, rk = 2
          have hx_not_1 : f i ∉ V1 := Finset.disjoint_right.mp hdisj_V12 hx2
          have hx_not_v : f i ≠ v := fun h => hv_not_V2 (h ▸ hx2)
          rcases hcover (f (i + 1)) with hyv | hy1 | hy2
          · -- f (i+1) = v: impossible since f i ∈ V2 implies ¬ A (f i) v
            rw [hyv] at hA
            simp only [V2, OutV, mem_union, mem_sdiff, mem_filter, mem_univ, true_and] at hx2
            rcases hx2 with hvo | ⟨hvc, _⟩
            · exact False.elim (hasym hvo hA)
            · exact False.elim ((hmem_CV.mp hvc).2.2 hA)
          · -- f (i+1) ∈ V1: impossible since (f i, f (i+1)) ∈ E21 ⊆ F
            exfalso
            apply hnotF
            simp only [F, E21, mem_union, mem_filter, mem_product]
            exact Or.inr ⟨⟨hx2, hy1⟩, hA⟩
          · have hy_not_1 : f (i + 1) ∉ V1 := Finset.disjoint_right.mp hdisj_V12 hy2
            have hy_not_v : f (i + 1) ≠ v := fun h => hv_not_V2 (h ▸ hy2)
            simp [rk, hx_not_1, hx_not_v, hy_not_1, hy_not_v]
      have hle_walk : ∀ a b, a ≤ b → b ≤ m → rk (f a) ≤ rk (f b) := by
        intro a b hab hbm
        induction b with
        | zero =>
          have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
          rw [ha0]
        | succ b ihb =>
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact le_trans (ihb (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hbm))
              (hmono b (Nat.lt_of_succ_le hbm))
      have hconst : ∀ i ≤ m, rk (f i) = rk (f 0) := by
        intro i him
        have h1 := hle_walk 0 i (Nat.zero_le i) him
        have h2 := hle_walk i m him le_rfl
        rw [hfm, ← hf0] at h2
        omega
      rcases hcover (f 0) with h0v | h01 | h02
      · have hrk0 : rk (f 0) = 1 := by simp [rk, h0v, hv_not_V1]
        have h1eq : f 1 = v := by
          have hrk1 : rk (f 1) = 1 := by rw [hconst 1 hm, hrk0]
          rcases hcover (f 1) with h1v | h11 | h12
          · exact h1v
          · simp [rk, h11] at hrk1
          · have h1n1 : f 1 ∉ V1 := Finset.disjoint_right.mp hdisj_V12 h12
            have h1nv : f 1 ≠ v := fun h => hv_not_V2 (h ▸ h12)
            simp [rk, h1n1, h1nv] at hrk1
        have hstep0 := (hsteps 0 hm).1
        rw [h0v, h1eq] at hstep0
        exact hirr v hstep0
      · have hrk0 : rk (f 0) = 0 := by simp [rk, h01]
        have hall1 : ∀ i ≤ m, f i ∈ V1 := by
          intro i him
          have hrki : rk (f i) = 0 := by rw [hconst i him, hrk0]
          rcases hcover (f i) with hiv | hi1 | hi2
          · simp [rk, hiv, hv_not_V1] at hrki
          · exact hi1
          · have hin1 : f i ∉ V1 := Finset.disjoint_right.mp hdisj_V12 hi2
            have hinv : f i ≠ v := fun h => hv_not_V2 (h ▸ hi2)
            simp [rk, hin1, hinv] at hrki
        exact hF1_acyc f m hm (by rw [hf0, hfm]) hall1 fun i hi =>
          ⟨(hsteps i hi).1, fun hmem => (hsteps i hi).2 (by simp [F, hmem])⟩
      · have h0_not_1 : f 0 ∉ V1 := Finset.disjoint_right.mp hdisj_V12 h02
        have h0_not_v : f 0 ≠ v := fun h => hv_not_V2 (h ▸ h02)
        have hrk0 : rk (f 0) = 2 := by simp [rk, h0_not_1, h0_not_v]
        have hall2 : ∀ i ≤ m, f i ∈ V2 := by
          intro i him
          have hrki : rk (f i) = 2 := by rw [hconst i him, hrk0]
          rcases hcover (f i) with hiv | hi1 | hi2
          · simp [rk, hiv, hv_not_V1] at hrki
          · simp [rk, hi1] at hrki
          · exact hi2
        exact hF2_acyc f m hm (by rw [hf0, hfm]) hall2 fun i hi =>
          ⟨(hsteps i hi).1, fun hmem => (hsteps i hi).2 (by simp [F, hmem])⟩
    · -- Cardinality bound: 2500 * F.card ≤ 1077 * NonEdges A
      let N1 := Finset.univ.filter (fun p : V × V => p.1 ∈ V1 ∧ p.2 ∈ V1 ∧ NonAdj A p.1 p.2)
      let N2 := Finset.univ.filter (fun p : V × V => p.1 ∈ V2 ∧ p.2 ∈ V2 ∧ NonAdj A p.1 p.2)
      let Ncross := Finset.univ.filter (fun p : V × V =>
        NonAdj A p.1 p.2 ∧ ¬ (p.1 ∈ V1 ∧ p.2 ∈ V1) ∧ ¬ (p.1 ∈ V2 ∧ p.2 ∈ V2))
      have hd12 : Disjoint N1 N2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [N1, N2, mem_filter, mem_univ, true_and] at hp1 hp2
        exact Finset.disjoint_left.mp hdisj_V12 hp1.1 hp2.1
      have hd12c : Disjoint (N1 ∪ N2) Ncross := by
        rw [Finset.disjoint_left]
        intro p hp12 hpc
        simp only [N1, N2, Ncross, mem_union, mem_filter, mem_univ, true_and] at hp12 hpc
        rcases hp12 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact hpc.2.1 ⟨h1, h2⟩
        · exact hpc.2.2 ⟨h1, h2⟩
      have hunion : (N1 ∪ N2) ∪ Ncross = Finset.univ.filter (fun p : V × V => NonAdj A p.1 p.2) := by
        ext p
        simp only [N1, N2, Ncross, mem_union, mem_filter, mem_univ, true_and]
        tauto
      have hNE_sum : N1.card + N2.card + Ncross.card = NonEdges A := by
        unfold NonEdges
        rw [← hunion, Finset.card_union_of_disjoint hd12c, Finset.card_union_of_disjoint hd12]
      have hF_le : F.card ≤ F1.card + F2.card + E21.card := by
        calc F.card ≤ (F1 ∪ F2).card + E21.card := Finset.card_union_le _ _
          _ ≤ F1.card + F2.card + E21.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      have hE21_bound : 2500 * E21.card ≤ 1077 * Ncross.card := hbound
      have hF1_card' : 2500 * F1.card ≤ 1077 * N1.card := hF1_card
      have hF2_card' : 2500 * F2.card ≤ 1077 * N2.card := hF2_card
      omega

end

end CklsProof

theorem Conjectures.CaccettaHaggkvist.HhkCklsTriangleThreshold : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    ∀ A r, Prem A r → 353 * Fintype.card V ≤ 1000 * r → Cycle A 2 ∨ Cycle A 3) := by
  classical
  intro V _ _
  dsimp only
  intro A r hprem hden
  have hfeedback :
      ∀ (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop),
        let WalkW : (W → W → Prop) → ℕ → W → W → Prop := fun R m u v =>
          ∃ f : ℕ → W, f 0 = u ∧ f m = v ∧ ∀ i < m, R (f i) (f (i + 1))
        let CycleW : (W → W → Prop) → ℕ → Prop := fun R m =>
          ∃ f : Fin m → W, Function.Injective f ∧
            ∀ i, R (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
        let ArcsW : Finset (W × W) := Finset.univ.filter (fun p : W × W => B p.1 p.2)
        let NonEdgesW : ℕ :=
          (Finset.univ.filter (fun p : W × W => p.1 ≠ p.2 ∧ ¬ B p.1 p.2 ∧ ¬ B p.2 p.1)).card
        (∀ i, ¬ B i i) → ¬ CycleW B 2 → ¬ CycleW B 3 →
          ∃ F : Finset (W × W), F ⊆ ArcsW ∧
            (∀ v m, 0 < m → ¬ WalkW (fun u w => B u w ∧ (u, w) ∉ F) m v v) ∧
            2 * (F.card : ℚ) ≤ ((1077 : ℚ) / 1250) * (NonEdgesW : ℚ) := by
    intro W _ _ B
    dsimp only
    intro hirr h2 h3
    obtain ⟨F, ⟨hF_sub, hF_acyc⟩, hF_card⟩ :=
      CklsProof.main_induction (Fintype.card W) W rfl B hirr h2 h3
    refine ⟨F, ?_, hF_acyc, ?_⟩
    · intro p hp
      have := hF_sub hp
      simp only [CklsProof.Arcs, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
      exact this
    · have hNE : CklsProof.NonEdges B =
          (Finset.univ.filter (fun p : W × W => p.1 ≠ p.2 ∧ ¬ B p.1 p.2 ∧ ¬ B p.2 p.1)).card := by
        unfold CklsProof.NonEdges CklsProof.NonAdj
        congr 1
        ext p
        simp
      rw [hNE] at hF_card
      have hq : (2500 : ℚ) * (F.card : ℚ) ≤ (1077 : ℚ) *
          ((Finset.univ.filter (fun p : W × W => p.1 ≠ p.2 ∧ ¬ B p.1 p.2 ∧ ¬ B p.2 p.1)).card : ℚ) := by
        exact_mod_cast hF_card
      linarith
  have hden_q : ((353 : ℚ) / 1000) * (Fintype.card V : ℚ) ≤ (r : ℚ) := by
    have hq : (353 : ℚ) * (Fintype.card V : ℚ) ≤ (1000 : ℚ) * (r : ℚ) := by
      exact_mod_cast hden
    linarith
  have hprem' : 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Finset.univ.filter (A i)).card := by
    refine ⟨hprem.1, hprem.2.1, fun i => ?_⟩
    convert hprem.2.2 i
  exact Conjectures.CaccettaHaggkvist.ZeroSqrtFeedbackTriangleEngine
    (1077 / 1250) (353 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Or.inr (by norm_num))
    (fun W _ _ B hirr h2 h3 => by
      obtain ⟨F, h1, h2', h3'⟩ := hfeedback W B hirr h2 h3
      refine ⟨F, ?_, h2', ?_⟩
      · intro p hp; have := h1 hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this
      · convert h3' using 3)
    V A r hprem' hden_q
