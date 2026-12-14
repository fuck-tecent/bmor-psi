import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

private def MFun (c d t : ℕ) : ℕ :=
  Nat.choose c t * Nat.choose d t * t.factorial

private lemma MFun_comm (c d t : ℕ) : MFun c d t = MFun d c t := by
  dsimp only [MFun]
  ring

private lemma MFun_pos_iff (c d t : ℕ) : 0 < MFun c d t ↔ t ≤ c ∧ t ≤ d := by
  dsimp only [MFun]
  constructor
  · intro h
    constructor
    · by_contra hlt
      have hgt : c < t := Nat.lt_of_not_ge hlt
      rw [Nat.choose_eq_zero_of_lt hgt] at h
      simp at h
    · by_contra hlt
      have hgt : d < t := Nat.lt_of_not_ge hlt
      rw [Nat.choose_eq_zero_of_lt hgt] at h
      simp at h
  · rintro ⟨hc, hd⟩
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hc) (Nat.choose_pos hd)) (Nat.factorial_pos t)

private def isMatching {α : Type*} [DecidableEq α] (S T : Finset α) (E : Finset (α × α)) : Prop :=
  E ⊆ S ×ˢ T ∧
  (∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) ∧
  (∀ p ∈ E, ∀ q ∈ E, p.2 = q.2 → p = q)

private def matchings {α : Type*} [DecidableEq α] (S T : Finset α) (t : ℕ) :
    Finset (Finset (α × α)) :=
  ((S ×ˢ T).powersetCard t).filter fun E =>
    (∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) ∧
    (∀ p ∈ E, ∀ q ∈ E, p.2 = q.2 → p = q)

private lemma mem_matchings {α : Type*} [DecidableEq α] {S T : Finset α} {t : ℕ}
    {E : Finset (α × α)} :
    E ∈ matchings S T t ↔ isMatching S T E ∧ E.card = t := by
  simp only [matchings, Finset.mem_filter, Finset.mem_powersetCard, isMatching]
  tauto

private lemma image_fst_subset_of_isMatching {α : Type*} [DecidableEq α]
    {S T : Finset α} {E : Finset (α × α)} (h : isMatching S T E) :
    E.image Prod.fst ⊆ S := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨p, hpE, rfl⟩
  exact (Finset.mem_product.mp (h.1 hpE)).1

private lemma image_snd_subset_of_isMatching {α : Type*} [DecidableEq α]
    {S T : Finset α} {E : Finset (α × α)} (h : isMatching S T E) :
    E.image Prod.snd ⊆ T := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨p, hpE, rfl⟩
  exact (Finset.mem_product.mp (h.1 hpE)).2

private lemma card_image_fst_of_isMatching {α : Type*} [DecidableEq α]
    {S T : Finset α} {E : Finset (α × α)} (h : isMatching S T E) :
    (E.image Prod.fst).card = E.card := by
  refine Finset.card_image_of_injOn ?_
  intro p hp q hq hpq
  exact h.2.1 p hp q hq hpq

private lemma card_image_snd_of_isMatching {α : Type*} [DecidableEq α]
    {S T : Finset α} {E : Finset (α × α)} (h : isMatching S T E) :
    (E.image Prod.snd).card = E.card := by
  refine Finset.card_image_of_injOn ?_
  intro p hp q hq hpq
  exact h.2.2 p hp q hq hpq

private lemma card_sdiff_image_fst {α : Type*} [DecidableEq α]
    {S T : Finset α} {E : Finset (α × α)} (h : isMatching S T E) :
    (S \ E.image Prod.fst).card = S.card - E.card := by
  rw [Finset.card_sdiff_of_subset (image_fst_subset_of_isMatching h),
      card_image_fst_of_isMatching h]

private lemma card_sdiff_image_snd {α : Type*} [DecidableEq α]
    {S T : Finset α} {E : Finset (α × α)} (h : isMatching S T E) :
    (T \ E.image Prod.snd).card = T.card - E.card := by
  rw [Finset.card_sdiff_of_subset (image_snd_subset_of_isMatching h),
      card_image_snd_of_isMatching h]

private lemma card_matchings {α : Type*} [DecidableEq α] (S T : Finset α) (t : ℕ) :
    (matchings S T t).card = MFun S.card T.card t := by
  induction t with
  | zero =>
    have h0 : matchings S T 0 = {∅} := by
      ext E
      simp only [mem_matchings, Finset.mem_singleton, Finset.card_eq_zero]
      constructor
      · exact fun h => h.2
      · rintro rfl
        refine ⟨⟨Finset.empty_subset _, ?_, ?_⟩, rfl⟩ <;> simp
    rw [h0, Finset.card_singleton]
    simp [MFun]
  | succ t ih =>
    let lhs := (matchings S T (t + 1)).sigma fun E => E
    let rhs := (matchings S T t).sigma fun E' =>
      (S \ E'.image Prod.fst) ×ˢ (T \ E'.image Prod.snd)
    have hlhs : lhs.card = (matchings S T (t + 1)).card * (t + 1) := by
      dsimp only [lhs]
      rw [Finset.card_sigma]
      have hcongr : ∑ E ∈ matchings S T (t + 1), E.card =
          ∑ _E ∈ matchings S T (t + 1), (t + 1) := by
        refine Finset.sum_congr rfl ?_
        intro E hE
        exact (mem_matchings.mp hE).2
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    have hrhs : rhs.card = (matchings S T t).card * ((S.card - t) * (T.card - t)) := by
      dsimp only [rhs]
      rw [Finset.card_sigma]
      have hcongr : ∑ E' ∈ matchings S T t, ((S \ E'.image Prod.fst) ×ˢ (T \ E'.image Prod.snd)).card =
          ∑ _E' ∈ matchings S T t, ((S.card - t) * (T.card - t)) := by
        refine Finset.sum_congr rfl ?_
        intro E' hE'
        rcases mem_matchings.mp hE' with ⟨hm, hc⟩
        rw [Finset.card_product, card_sdiff_image_fst hm, card_sdiff_image_snd hm, hc]
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    have hbij : lhs.card = rhs.card := by
      refine Finset.card_nbij'
        (fun x : (Σ _ : Finset (α × α), α × α) => (⟨x.1.erase x.2, x.2⟩ : Σ _ : Finset (α × α), α × α))
        (fun y : (Σ _ : Finset (α × α), α × α) => (⟨insert y.2 y.1, y.2⟩ : Σ _ : Finset (α × α), α × α))
        ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hE, he⟩
        rcases mem_matchings.mp hE with ⟨⟨hsub, hinj1, hinj2⟩, hcard⟩
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · refine mem_matchings.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · exact Finset.Subset.trans (Finset.erase_subset _ _) hsub
          · intro p hp q hq hpq
            exact hinj1 p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq
          · intro p hp q hq hpq
            exact hinj2 p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq
          · rw [Finset.card_erase_of_mem he, hcard]
            omega
        · have heST := Finset.mem_product.mp (hsub he)
          refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨heST.1, ?_⟩,
            Finset.mem_sdiff.mpr ⟨heST.2, ?_⟩⟩
          · intro hmem
            rcases Finset.mem_image.mp hmem with ⟨p, hp, hp1⟩
            have hpe : p = x.2 := hinj1 p (Finset.mem_of_mem_erase hp) x.2 he hp1
            exact (Finset.mem_erase.mp hp).1 hpe
          · intro hmem
            rcases Finset.mem_image.mp hmem with ⟨p, hp, hp2⟩
            have hpe : p = x.2 := hinj2 p (Finset.mem_of_mem_erase hp) x.2 he hp2
            exact (Finset.mem_erase.mp hp).1 hpe
      · intro y hy
        rcases Finset.mem_sigma.mp hy with ⟨hE', he⟩
        rcases mem_matchings.mp hE' with ⟨⟨hsub, hinj1, hinj2⟩, hcard⟩
        rcases Finset.mem_product.mp he with ⟨he1, he2⟩
        rcases Finset.mem_sdiff.mp he1 with ⟨he1S, he1not⟩
        rcases Finset.mem_sdiff.mp he2 with ⟨he2T, he2not⟩
        have henot : y.2 ∉ y.1 := by
          intro hmem
          exact he1not (Finset.mem_image.mpr ⟨y.2, hmem, rfl⟩)
        refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_insert_self _ _⟩
        refine mem_matchings.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_product.mpr ⟨he1S, he2T⟩, hsub⟩
        · intro p hp q hq hpq
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
            rcases Finset.mem_insert.mp hq with rfl | hq'
          · rfl
          · exact False.elim (he1not (Finset.mem_image.mpr ⟨q, hq', hpq.symm⟩))
          · exact False.elim (he1not (Finset.mem_image.mpr ⟨p, hp', hpq⟩))
          · exact hinj1 p hp' q hq' hpq
        · intro p hp q hq hpq
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
            rcases Finset.mem_insert.mp hq with rfl | hq'
          · rfl
          · exact False.elim (he2not (Finset.mem_image.mpr ⟨q, hq', hpq.symm⟩))
          · exact False.elim (he2not (Finset.mem_image.mpr ⟨p, hp', hpq⟩))
          · exact hinj2 p hp' q hq' hpq
        · rw [Finset.card_insert_of_notMem henot, hcard]
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨_, he⟩
        simp only [Finset.insert_erase he]
      · intro y hy
        rcases Finset.mem_sigma.mp hy with ⟨_, he⟩
        rcases Finset.mem_product.mp he with ⟨he1, _⟩
        rcases Finset.mem_sdiff.mp he1 with ⟨_, he1not⟩
        have henot : y.2 ∉ y.1 := fun hmem => he1not (Finset.mem_image.mpr ⟨y.2, hmem, rfl⟩)
        simp only [Finset.erase_insert henot]
    have hmul : (matchings S T (t + 1)).card * (t + 1) =
        MFun S.card T.card (t + 1) * (t + 1) := by
      rw [← hlhs, hbij, hrhs, ih]
      have h1 : S.card.choose (t + 1) * (t + 1) = S.card.choose t * (S.card - t) :=
        Nat.choose_succ_right_eq S.card t
      have h2 : T.card.choose (t + 1) * (t + 1) = T.card.choose t * (T.card - t) :=
        Nat.choose_succ_right_eq T.card t
      dsimp only [MFun]
      rw [Nat.factorial_succ]
      calc
        S.card.choose t * T.card.choose t * t.factorial * ((S.card - t) * (T.card - t))
            = (S.card.choose t * (S.card - t)) * (T.card.choose t * (T.card - t)) * t.factorial := by
              ring
        _ = (S.card.choose (t + 1) * (t + 1)) * (T.card.choose (t + 1) * (t + 1)) * t.factorial := by
              rw [h1, h2]
        _ = S.card.choose (t + 1) * T.card.choose (t + 1) * ((t + 1) * t.factorial) * (t + 1) := by
              ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos t) hmul

private def extMatchings {α : Type*} [DecidableEq α]
    (P_prev N_L Q_prev N_R : Finset α) (E_prev : Finset (α × α)) (h_new l u : ℕ) :
    Finset (Finset (α × α)) :=
  (matchings (P_prev ∪ N_L) (Q_prev ∪ N_R) h_new).filter fun E =>
    E.filter (fun p => p.1 ∈ P_prev ∧ p.2 ∈ Q_prev) = E_prev ∧
    (E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ N_R)).card ∈ Finset.Icc l u

private lemma card_extMatchings {α : Type*} [DecidableEq α]
    (P_prev N_L Q_prev N_R : Finset α) (E_prev : Finset (α × α)) (h_new l u : ℕ)
    (hdisjL : Disjoint P_prev N_L) (hdisjR : Disjoint Q_prev N_R)
    (hEp : isMatching P_prev Q_prev E_prev) (hle : E_prev.card ≤ h_new) :
    (extMatchings P_prev N_L Q_prev N_R E_prev h_new l u).card =
      ∑ z ∈ Finset.Icc l (min (min u (h_new - E_prev.card)) (min N_L.card N_R.card)),
        MFun N_L.card N_R.card z *
          ∑ x ∈ Finset.Icc 0 (h_new - E_prev.card - z),
            MFun (P_prev.card - E_prev.card) (N_R.card - z) x *
              MFun (Q_prev.card - E_prev.card) (N_L.card - z) (h_new - E_prev.card - z - x) := by
  let r := h_new - E_prev.card
  let U := min (min u r) (min N_L.card N_R.card)
  let U_L := P_prev \ E_prev.image Prod.fst
  let U_R := Q_prev \ E_prev.image Prod.snd
  let S_param :=
    (Finset.Icc l U).sigma fun z =>
      (matchings N_L N_R z).sigma fun D_nn =>
        (Finset.Icc 0 (r - z)).sigma fun x =>
          (matchings U_L (N_R \ D_nn.image Prod.snd) x) ×ˢ
          (matchings (N_L \ D_nn.image Prod.fst) U_R (r - z - x))
  have hS_card : S_param.card =
      ∑ z ∈ Finset.Icc l U,
        MFun N_L.card N_R.card z *
          ∑ x ∈ Finset.Icc 0 (r - z),
            MFun (P_prev.card - E_prev.card) (N_R.card - z) x *
              MFun (Q_prev.card - E_prev.card) (N_L.card - z) (r - z - x) := by
    dsimp only [S_param]
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [Finset.card_sigma]
    have hinner : ∀ D_nn ∈ matchings N_L N_R z,
        ((Finset.Icc 0 (r - z)).sigma fun x =>
          (matchings U_L (N_R \ D_nn.image Prod.snd) x) ×ˢ
          (matchings (N_L \ D_nn.image Prod.fst) U_R (r - z - x))).card =
        ∑ x ∈ Finset.Icc 0 (r - z),
          MFun (P_prev.card - E_prev.card) (N_R.card - z) x *
            MFun (Q_prev.card - E_prev.card) (N_L.card - z) (r - z - x) := by
      intro D_nn hDnn
      rcases mem_matchings.mp hDnn with ⟨hm_nn, hc_nn⟩
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.card_product, card_matchings, card_matchings,
          card_sdiff_image_fst hEp, card_sdiff_image_snd hEp,
          card_sdiff_image_snd hm_nn, card_sdiff_image_fst hm_nn, hc_nn,
          MFun_comm (N_L.card - z) (Q_prev.card - E_prev.card)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, card_matchings]
  rw [← hS_card]
  have hnotL : ∀ x, x ∈ P_prev → x ∉ N_L := fun x hx => Finset.disjoint_left.mp hdisjL hx
  have hnotR : ∀ y, y ∈ Q_prev → y ∉ N_R := fun y hy => Finset.disjoint_left.mp hdisjR hy
  refine Finset.card_nbij'
    (fun E : Finset (α × α) =>
      let D_nn := E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ N_R)
      let D_on := E.filter (fun p => p.1 ∈ P_prev ∧ p.2 ∈ N_R)
      let D_no := E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ Q_prev)
      (⟨D_nn.card, ⟨D_nn, ⟨D_on.card, (D_on, D_no)⟩⟩⟩ :
        Σ _ : ℕ, Σ _ : Finset (α × α), Σ _ : ℕ, Finset (α × α) × Finset (α × α)))
    (fun w => E_prev ∪ (w.2.1 ∪ (w.2.2.2.1 ∪ w.2.2.2.2)))
    ?_ ?_ ?_ ?_
  · intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hEm, hEprev, hEcard⟩
    rcases mem_matchings.mp hEm with ⟨⟨hsub, hinj1, hinj2⟩, hEc⟩
    let D_oo := E.filter (fun p => p.1 ∈ P_prev ∧ p.2 ∈ Q_prev)
    let D_nn := E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ N_R)
    let D_on := E.filter (fun p => p.1 ∈ P_prev ∧ p.2 ∈ N_R)
    let D_no := E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ Q_prev)
    have hE_eq : E = D_oo ∪ (D_nn ∪ (D_on ∪ D_no)) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, D_oo, D_nn, D_on, D_no]
      constructor
      · intro hp
        have hmem := Finset.mem_product.mp (hsub hp)
        rcases Finset.mem_union.mp hmem.1 with h1 | h1 <;>
          rcases Finset.mem_union.mp hmem.2 with h2 | h2
        · exact Or.inl ⟨hp, h1, h2⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hp, h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hp, h1, h2⟩))
        · exact Or.inr (Or.inl ⟨hp, h1, h2⟩)
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint D_on D_no := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp1 hp2
      exact hnotL p.1 (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp2).2.1
    have hd2 : Disjoint D_nn (D_on ∪ D_no) := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp1 hp2
      rcases Finset.mem_union.mp hp2 with hp2 | hp2
      · exact hnotL p.1 (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hp1).2.1
      · exact hnotR p.2 (Finset.mem_filter.mp hp2).2.2 (Finset.mem_filter.mp hp1).2.2
    have hd3 : Disjoint D_oo (D_nn ∪ (D_on ∪ D_no)) := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp1 hp2
      rcases Finset.mem_union.mp hp2 with hp2 | hp2
      · exact hnotL p.1 (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp2).2.1
      · rcases Finset.mem_union.mp hp2 with hp2 | hp2
        · exact hnotR p.2 (Finset.mem_filter.mp hp1).2.2 (Finset.mem_filter.mp hp2).2.2
        · exact hnotL p.1 (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp2).2.1
    have hDoo_eq : D_oo = E_prev := hEprev
    have hsum_card : E.card = E_prev.card + (D_nn.card + (D_on.card + D_no.card)) := by
      conv_lhs => rw [hE_eq]
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1, hDoo_eq]
    have hDnn_m : isMatching N_L N_R D_nn := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_product.mpr h
      · intro p hp q hq hpq
        exact hinj1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      · intro p hp q hq hpq
        exact hinj2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
    have hz_le_NL : D_nn.card ≤ N_L.card := by
      rw [← card_image_fst_of_isMatching hDnn_m]
      exact Finset.card_le_card (image_fst_subset_of_isMatching hDnn_m)
    have hz_le_NR : D_nn.card ≤ N_R.card := by
      rw [← card_image_snd_of_isMatching hDnn_m]
      exact Finset.card_le_card (image_snd_subset_of_isMatching hDnn_m)
    have hz_Icc : D_nn.card ∈ Finset.Icc l U := by
      change D_nn.card ∈ Finset.Icc l u at hEcard
      rcases Finset.mem_Icc.mp hEcard with ⟨hlz, hzu⟩
      refine Finset.mem_Icc.mpr ⟨hlz, ?_⟩
      dsimp only [U, r]
      omega
    have hx_Icc : D_on.card ∈ Finset.Icc 0 (r - D_nn.card) := by
      refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
      dsimp only [r]
      omega
    have hDon_m : D_on ∈ matchings U_L (N_R \ D_nn.image Prod.snd) D_on.card := by
      refine mem_matchings.mpr ⟨⟨?_, ?_, ?_⟩, rfl⟩
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpE, hp1, hp2⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hp1, ?_⟩,
          Finset.mem_sdiff.mpr ⟨hp2, ?_⟩⟩
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨q, hq, hq1⟩
          have hqoo : q ∈ D_oo := hDoo_eq.symm ▸ hq
          have hqp : q = p := hinj1 q (Finset.mem_filter.mp hqoo).1 p hpE hq1
          exact hnotR p.2 (hqp ▸ (Finset.mem_filter.mp hqoo).2.2) hp2
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨q, hq, hq2⟩
          have hqp : q = p := hinj2 q (Finset.mem_filter.mp hq).1 p hpE hq2
          exact hnotL p.1 hp1 (hqp ▸ (Finset.mem_filter.mp hq).2.1)
      · intro p hp q hq hpq
        exact hinj1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      · intro p hp q hq hpq
        exact hinj2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
    have hDno_m : D_no ∈ matchings (N_L \ D_nn.image Prod.fst) U_R (r - D_nn.card - D_on.card) := by
      refine mem_matchings.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpE, hp1, hp2⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hp1, ?_⟩,
          Finset.mem_sdiff.mpr ⟨hp2, ?_⟩⟩
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨q, hq, hq1⟩
          have hqp : q = p := hinj1 q (Finset.mem_filter.mp hq).1 p hpE hq1
          exact hnotR p.2 hp2 (hqp ▸ (Finset.mem_filter.mp hq).2.2)
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨q, hq, hq2⟩
          have hqoo : q ∈ D_oo := hDoo_eq.symm ▸ hq
          have hqp : q = p := hinj2 q (Finset.mem_filter.mp hqoo).1 p hpE hq2
          exact hnotL p.1 (hqp ▸ (Finset.mem_filter.mp hqoo).2.1) hp1
      · intro p hp q hq hpq
        exact hinj1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      · intro p hp q hq hpq
        exact hinj2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      · dsimp only [r]
        omega
    refine Finset.mem_sigma.mpr ⟨hz_Icc, Finset.mem_sigma.mpr ⟨mem_matchings.mpr ⟨hDnn_m, rfl⟩,
      Finset.mem_sigma.mpr ⟨hx_Icc, Finset.mem_product.mpr ⟨hDon_m, hDno_m⟩⟩⟩⟩
  · intro w hw
    rcases w with ⟨z, ⟨D_nn, ⟨x, ⟨D_on, D_no⟩⟩⟩⟩
    rcases Finset.mem_sigma.mp hw with ⟨hz, hw1⟩
    rcases Finset.mem_sigma.mp hw1 with ⟨hDnn, hw2⟩
    rcases Finset.mem_sigma.mp hw2 with ⟨hx, hw3⟩
    rcases Finset.mem_product.mp hw3 with ⟨hDon, hDno⟩
    rcases Finset.mem_Icc.mp hz with ⟨hlz, hzU⟩
    rcases Finset.mem_Icc.mp hx with ⟨_, hxr⟩
    rcases mem_matchings.mp hDnn with ⟨hm_nn, hc_nn⟩
    rcases mem_matchings.mp hDon with ⟨hm_on, hc_on⟩
    rcases mem_matchings.mp hDno with ⟨hm_no, hc_no⟩
    have hz_le_u : z ≤ u := le_trans hzU (le_trans (min_le_left _ _) (min_le_left _ _))
    have hz_le_r : z ≤ r := le_trans hzU (le_trans (min_le_left _ _) (min_le_right _ _))
    have hEp_sub : ∀ p ∈ E_prev, p.1 ∈ P_prev ∧ p.2 ∈ Q_prev :=
      fun p hp => Finset.mem_product.mp (hEp.1 hp)
    have hDnn_sub : ∀ p ∈ D_nn, p.1 ∈ N_L ∧ p.2 ∈ N_R :=
      fun p hp => Finset.mem_product.mp (hm_nn.1 hp)
    have hDon_sub : ∀ p ∈ D_on, (p.1 ∈ P_prev ∧ p.1 ∉ E_prev.image Prod.fst) ∧
        (p.2 ∈ N_R ∧ p.2 ∉ D_nn.image Prod.snd) := by
      intro p hp
      have h := Finset.mem_product.mp (hm_on.1 hp)
      exact ⟨Finset.mem_sdiff.mp h.1, Finset.mem_sdiff.mp h.2⟩
    have hDno_sub : ∀ p ∈ D_no, (p.1 ∈ N_L ∧ p.1 ∉ D_nn.image Prod.fst) ∧
        (p.2 ∈ Q_prev ∧ p.2 ∉ E_prev.image Prod.snd) := by
      intro p hp
      have h := Finset.mem_product.mp (hm_no.1 hp)
      exact ⟨Finset.mem_sdiff.mp h.1, Finset.mem_sdiff.mp h.2⟩
    let E := E_prev ∪ (D_nn ∪ (D_on ∪ D_no))
    have hd1 : Disjoint D_on D_no := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp1 hp2
      exact hnotL p.1 (hDon_sub p hp1).1.1 (hDno_sub p hp2).1.1
    have hd2 : Disjoint D_nn (D_on ∪ D_no) := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp1 hp2
      rcases Finset.mem_union.mp hp2 with hp2 | hp2
      · exact hnotL p.1 (hDon_sub p hp2).1.1 (hDnn_sub p hp1).1
      · exact hnotR p.2 (hDno_sub p hp2).2.1 (hDnn_sub p hp1).2
    have hd3 : Disjoint E_prev (D_nn ∪ (D_on ∪ D_no)) := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp1 hp2
      rcases Finset.mem_union.mp hp2 with hp2 | hp2
      · exact hnotL p.1 (hEp_sub p hp1).1 (hDnn_sub p hp2).1
      · rcases Finset.mem_union.mp hp2 with hp2 | hp2
        · exact hnotR p.2 (hEp_sub p hp1).2 (hDon_sub p hp2).2.1
        · exact hnotL p.1 (hEp_sub p hp1).1 (hDno_sub p hp2).1.1
    have hEcard : E.card = h_new := by
      dsimp only [E]
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1, hc_nn, hc_on, hc_no]
      dsimp only [r] at hz_le_r hxr ⊢
      omega
    have hE_oo : E.filter (fun p => p.1 ∈ P_prev ∧ p.2 ∈ Q_prev) = E_prev := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, E]
      constructor
      · rintro ⟨hp | hp | hp | hp, hp1, hp2⟩
        · exact hp
        · exact False.elim (hnotL p.1 hp1 (hDnn_sub p hp).1)
        · exact False.elim (hnotR p.2 hp2 (hDon_sub p hp).2.1)
        · exact False.elim (hnotL p.1 hp1 (hDno_sub p hp).1.1)
      · intro hp
        exact ⟨Or.inl hp, hEp_sub p hp⟩
    have hE_nn : E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ N_R) = D_nn := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, E]
      constructor
      · rintro ⟨hp | hp | hp | hp, hp1, hp2⟩
        · exact False.elim (hnotL p.1 (hEp_sub p hp).1 hp1)
        · exact hp
        · exact False.elim (hnotL p.1 (hDon_sub p hp).1.1 hp1)
        · exact False.elim (hnotR p.2 (hDno_sub p hp).2.1 hp2)
      · intro hp
        exact ⟨Or.inr (Or.inl hp), hDnn_sub p hp⟩
    refine Finset.mem_filter.mpr ⟨mem_matchings.mpr ⟨⟨?_, ?_, ?_⟩, hEcard⟩, hE_oo, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_union_left _ (hEp_sub p hp).1, Finset.mem_union_left _ (hEp_sub p hp).2⟩
      · rcases Finset.mem_union.mp hp with hp | hp
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_union_right _ (hDnn_sub p hp).1, Finset.mem_union_right _ (hDnn_sub p hp).2⟩
        · rcases Finset.mem_union.mp hp with hp | hp
          · exact Finset.mem_product.mpr
              ⟨Finset.mem_union_left _ (hDon_sub p hp).1.1, Finset.mem_union_right _ (hDon_sub p hp).2.1⟩
          · exact Finset.mem_product.mpr
              ⟨Finset.mem_union_right _ (hDno_sub p hp).1.1, Finset.mem_union_left _ (hDno_sub p hp).2.1⟩
    · intro p hp q hq hpq
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_union.mp hq with hq | hq
        · exact hEp.2.1 p hp q hq hpq
        · rcases Finset.mem_union.mp hq with hq | hq
          · exact False.elim (hnotL p.1 (hEp_sub p hp).1 (hpq ▸ (hDnn_sub q hq).1))
          · rcases Finset.mem_union.mp hq with hq | hq
            · exact False.elim ((hDon_sub q hq).1.2 (Finset.mem_image.mpr ⟨p, hp, hpq⟩))
            · exact False.elim (hnotL p.1 (hEp_sub p hp).1 (hpq ▸ (hDno_sub q hq).1.1))
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hq with hq | hq
          · exact False.elim (hnotL q.1 (hEp_sub q hq).1 (hpq.symm ▸ (hDnn_sub p hp).1))
          · rcases Finset.mem_union.mp hq with hq | hq
            · exact hm_nn.2.1 p hp q hq hpq
            · rcases Finset.mem_union.mp hq with hq | hq
              · exact False.elim (hnotL q.1 (hDon_sub q hq).1.1 (hpq.symm ▸ (hDnn_sub p hp).1))
              · exact False.elim ((hDno_sub q hq).1.2 (Finset.mem_image.mpr ⟨p, hp, hpq⟩))
        · rcases Finset.mem_union.mp hp with hp | hp
          · rcases Finset.mem_union.mp hq with hq | hq
            · exact False.elim ((hDon_sub p hp).1.2 (Finset.mem_image.mpr ⟨q, hq, hpq.symm⟩))
            · rcases Finset.mem_union.mp hq with hq | hq
              · exact False.elim (hnotL p.1 (hDon_sub p hp).1.1 (hpq ▸ (hDnn_sub q hq).1))
              · rcases Finset.mem_union.mp hq with hq | hq
                · exact hm_on.2.1 p hp q hq hpq
                · exact False.elim (hnotL p.1 (hDon_sub p hp).1.1 (hpq ▸ (hDno_sub q hq).1.1))
          · rcases Finset.mem_union.mp hq with hq | hq
            · exact False.elim (hnotL q.1 (hEp_sub q hq).1 (hpq.symm ▸ (hDno_sub p hp).1.1))
            · rcases Finset.mem_union.mp hq with hq | hq
              · exact False.elim ((hDno_sub p hp).1.2 (Finset.mem_image.mpr ⟨q, hq, hpq.symm⟩))
              · rcases Finset.mem_union.mp hq with hq | hq
                · exact False.elim (hnotL q.1 (hDon_sub q hq).1.1 (hpq.symm ▸ (hDno_sub p hp).1.1))
                · exact hm_no.2.1 p hp q hq hpq
    · intro p hp q hq hpq
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_union.mp hq with hq | hq
        · exact hEp.2.2 p hp q hq hpq
        · rcases Finset.mem_union.mp hq with hq | hq
          · exact False.elim (hnotR p.2 (hEp_sub p hp).2 (hpq ▸ (hDnn_sub q hq).2))
          · rcases Finset.mem_union.mp hq with hq | hq
            · exact False.elim (hnotR p.2 (hEp_sub p hp).2 (hpq ▸ (hDon_sub q hq).2.1))
            · exact False.elim ((hDno_sub q hq).2.2 (Finset.mem_image.mpr ⟨p, hp, hpq⟩))
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hq with hq | hq
          · exact False.elim (hnotR q.2 (hEp_sub q hq).2 (hpq.symm ▸ (hDnn_sub p hp).2))
          · rcases Finset.mem_union.mp hq with hq | hq
            · exact hm_nn.2.2 p hp q hq hpq
            · rcases Finset.mem_union.mp hq with hq | hq
              · exact False.elim ((hDon_sub q hq).2.2 (Finset.mem_image.mpr ⟨p, hp, hpq⟩))
              · exact False.elim (hnotR q.2 (hDno_sub q hq).2.1 (hpq.symm ▸ (hDnn_sub p hp).2))
        · rcases Finset.mem_union.mp hp with hp | hp
          · rcases Finset.mem_union.mp hq with hq | hq
            · exact False.elim (hnotR q.2 (hEp_sub q hq).2 (hpq.symm ▸ (hDon_sub p hp).2.1))
            · rcases Finset.mem_union.mp hq with hq | hq
              · exact False.elim ((hDon_sub p hp).2.2 (Finset.mem_image.mpr ⟨q, hq, hpq.symm⟩))
              · rcases Finset.mem_union.mp hq with hq | hq
                · exact hm_on.2.2 p hp q hq hpq
                · exact False.elim (hnotR q.2 (hDno_sub q hq).2.1 (hpq.symm ▸ (hDon_sub p hp).2.1))
          · rcases Finset.mem_union.mp hq with hq | hq
            · exact False.elim ((hDno_sub p hp).2.2 (Finset.mem_image.mpr ⟨q, hq, hpq.symm⟩))
            · rcases Finset.mem_union.mp hq with hq | hq
              · exact False.elim (hnotR p.2 (hDno_sub p hp).2.1 (hpq ▸ (hDnn_sub q hq).2))
              · rcases Finset.mem_union.mp hq with hq | hq
                · exact False.elim (hnotR p.2 (hDno_sub p hp).2.1 (hpq ▸ (hDon_sub q hq).2.1))
                · exact hm_no.2.2 p hp q hq hpq
    · rw [hE_nn, hc_nn]
      exact Finset.mem_Icc.mpr ⟨hlz, hz_le_u⟩
  · intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hEm, hEprev, _⟩
    rcases mem_matchings.mp hEm with ⟨⟨hsub, _, _⟩, _⟩
    dsimp only
    rw [← hEprev]
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hmem := Finset.mem_product.mp (hsub hp)
      rcases Finset.mem_union.mp hmem.1 with h1 | h1 <;>
        rcases Finset.mem_union.mp hmem.2 with h2 | h2
      · exact Or.inl ⟨hp, h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hp, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hp, h1, h2⟩))
      · exact Or.inr (Or.inl ⟨hp, h1, h2⟩)
  · intro w hw
    rcases w with ⟨z, ⟨D_nn, ⟨x, ⟨D_on, D_no⟩⟩⟩⟩
    rcases Finset.mem_sigma.mp hw with ⟨_, hw1⟩
    rcases Finset.mem_sigma.mp hw1 with ⟨hDnn, hw2⟩
    rcases Finset.mem_sigma.mp hw2 with ⟨_, hw3⟩
    rcases Finset.mem_product.mp hw3 with ⟨hDon, hDno⟩
    rcases mem_matchings.mp hDnn with ⟨hm_nn, hc_nn⟩
    rcases mem_matchings.mp hDon with ⟨hm_on, hc_on⟩
    rcases mem_matchings.mp hDno with ⟨hm_no, _⟩
    have hEp_sub : ∀ p ∈ E_prev, p.1 ∈ P_prev ∧ p.2 ∈ Q_prev :=
      fun p hp => Finset.mem_product.mp (hEp.1 hp)
    have hDnn_sub : ∀ p ∈ D_nn, p.1 ∈ N_L ∧ p.2 ∈ N_R :=
      fun p hp => Finset.mem_product.mp (hm_nn.1 hp)
    have hDon_sub : ∀ p ∈ D_on, p.1 ∈ P_prev ∧ p.2 ∈ N_R := fun p hp =>
      let h := Finset.mem_product.mp (hm_on.1 hp)
      ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2).1⟩
    have hDno_sub : ∀ p ∈ D_no, p.1 ∈ N_L ∧ p.2 ∈ Q_prev := fun p hp =>
      let h := Finset.mem_product.mp (hm_no.1 hp)
      ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2).1⟩
    let E := E_prev ∪ (D_nn ∪ (D_on ∪ D_no))
    have hE_nn : E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ N_R) = D_nn := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, E]
      constructor
      · rintro ⟨hp | hp | hp | hp, hp1, hp2⟩
        · exact False.elim (hnotL p.1 (hEp_sub p hp).1 hp1)
        · exact hp
        · exact False.elim (hnotL p.1 (hDon_sub p hp).1 hp1)
        · exact False.elim (hnotR p.2 (hDno_sub p hp).2 hp2)
      · intro hp
        exact ⟨Or.inr (Or.inl hp), hDnn_sub p hp⟩
    have hE_on : E.filter (fun p => p.1 ∈ P_prev ∧ p.2 ∈ N_R) = D_on := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, E]
      constructor
      · rintro ⟨hp | hp | hp | hp, hp1, hp2⟩
        · exact False.elim (hnotR p.2 (hEp_sub p hp).2 hp2)
        · exact False.elim (hnotL p.1 hp1 (hDnn_sub p hp).1)
        · exact hp
        · exact False.elim (hnotL p.1 hp1 (hDno_sub p hp).1)
      · intro hp
        exact ⟨Or.inr (Or.inr (Or.inl hp)), hDon_sub p hp⟩
    have hE_no : E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ Q_prev) = D_no := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, E]
      constructor
      · rintro ⟨hp | hp | hp | hp, hp1, hp2⟩
        · exact False.elim (hnotL p.1 (hEp_sub p hp).1 hp1)
        · exact False.elim (hnotR p.2 hp2 (hDnn_sub p hp).2)
        · exact False.elim (hnotR p.2 hp2 (hDon_sub p hp).2)
        · exact hp
      · intro hp
        exact ⟨Or.inr (Or.inr (Or.inr hp)), hDno_sub p hp⟩
    dsimp only
    change (⟨(E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ N_R)).card,
        ⟨E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ N_R),
        ⟨(E.filter (fun p => p.1 ∈ P_prev ∧ p.2 ∈ N_R)).card,
        (E.filter (fun p => p.1 ∈ P_prev ∧ p.2 ∈ N_R),
         E.filter (fun p => p.1 ∈ N_L ∧ p.2 ∈ Q_prev))⟩⟩⟩ :
        Σ _ : ℕ, Σ _ : Finset (α × α), Σ _ : ℕ, Finset (α × α) × Finset (α × α)) =
      ⟨z, ⟨D_nn, ⟨x, (D_on, D_no)⟩⟩⟩
    rw [hE_nn, hE_on, hE_no, hc_nn, hc_on]

private def prefL {n : ℕ} (a : Fin n → ℕ) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => a j ≤ m

private def prefR {n : ℕ} (b : Fin n → ℕ) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => b j ≤ m

private def clsL {n : ℕ} (a : Fin n → ℕ) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => a j = i

private def clsR {n : ℕ} (b : Fin n → ℕ) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => b j = i

open Classical in
private noncomputable def validMatchings {n : ℕ} (a b : Fin n → ℕ) (l u H : ℕ → ℕ) (m : ℕ) :
    Finset (Finset (Fin n × Fin n)) :=
  (matchings (prefL a m) (prefR b m) (H m)).filter fun E =>
    (∀ i ∈ Finset.Icc 1 m, (E.filter (fun p => a p.1 ≤ i ∧ b p.2 ≤ i)).card = H i) ∧
    (∀ i ∈ Finset.Icc 1 m, (E.filter (fun p => a p.1 = i ∧ b p.2 = i)).card ∈ Finset.Icc (l i) (u i))

private lemma mem_validMatchings {n : ℕ} {a b : Fin n → ℕ} {l u H : ℕ → ℕ} {m : ℕ}
    {E : Finset (Fin n × Fin n)} :
    E ∈ validMatchings a b l u H m ↔
      E ∈ matchings (prefL a m) (prefR b m) (H m) ∧
      (∀ i ∈ Finset.Icc 1 m, (E.filter (fun p => a p.1 ≤ i ∧ b p.2 ≤ i)).card = H i) ∧
      (∀ i ∈ Finset.Icc 1 m, (E.filter (fun p => a p.1 = i ∧ b p.2 = i)).card ∈ Finset.Icc (l i) (u i)) := by
  classical
  simp only [validMatchings, Finset.mem_filter]

private lemma card_validMatchings {n : ℕ} (a b : Fin n → ℕ) (l u H : ℕ → ℕ) (m : ℕ)
    (hpos : ∀ j, 1 ≤ a j ∧ 1 ≤ b j) (hH0 : H 0 = 0)
    (hHmono : ∀ i ∈ Finset.Icc 1 m, H (i - 1) ≤ H i) :
    (validMatchings a b l u H m).card =
      ∏ i ∈ Finset.Icc 1 m,
        ∑ z ∈ Finset.Icc (l i) (min (min (u i) (H i - H (i - 1))) (min (clsL a i).card (clsR b i).card)),
          MFun (clsL a i).card (clsR b i).card z *
            ∑ x ∈ Finset.Icc 0 (H i - H (i - 1) - z),
              MFun ((prefL a (i - 1)).card - H (i - 1)) ((clsR b i).card - z) x *
                MFun ((prefR b (i - 1)).card - H (i - 1)) ((clsL a i).card - z)
                  (H i - H (i - 1) - z - x) := by
  induction m with
  | zero =>
    have hpL0 : prefL a 0 = ∅ := by
      ext j
      simp only [prefL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := (hpos j).1
      omega
    have hpR0 : prefR b 0 = ∅ := by
      ext j
      simp only [prefR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := (hpos j).2
      omega
    have hv0 : validMatchings a b l u H 0 = {∅} := by
      ext E
      simp only [mem_validMatchings, mem_matchings, hpL0, hpR0, hH0,
        Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true, Finset.mem_singleton, Finset.card_eq_zero]
      constructor
      · exact fun h => h.2
      · rintro rfl
        refine ⟨⟨Finset.empty_subset _, ?_, ?_⟩, rfl⟩ <;> simp
    rw [hv0, Finset.card_singleton, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty]
  | succ m ih =>
    have hHmono_prev : ∀ i ∈ Finset.Icc 1 m, H (i - 1) ≤ H i := fun i hi =>
      hHmono i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hi).2⟩)
    have hHstep : H m ≤ H (m + 1) := by
      simpa using hHmono (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hunionL : prefL a (m + 1) = prefL a m ∪ clsL a (m + 1) := by
      ext j
      simp only [prefL, clsL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hunionR : prefR b (m + 1) = prefR b m ∪ clsR b (m + 1) := by
      ext j
      simp only [prefR, clsR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisjL : Disjoint (prefL a m) (clsL a (m + 1)) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj1 hj2
      simp only [prefL, clsL, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      omega
    have hdisjR : Disjoint (prefR b m) (clsR b (m + 1)) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj1 hj2
      simp only [prefR, clsR, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      omega
    let S_step := (validMatchings a b l u H m).sigma fun E_prev =>
      extMatchings (prefL a m) (clsL a (m + 1)) (prefR b m) (clsR b (m + 1))
        E_prev (H (m + 1)) (l (m + 1)) (u (m + 1))
    have hbij : (validMatchings a b l u H (m + 1)).card = S_step.card := by
      refine Finset.card_nbij'
        (fun E => (⟨E.filter (fun p => a p.1 ≤ m ∧ b p.2 ≤ m), E⟩ :
          Σ _ : Finset (Fin n × Fin n), Finset (Fin n × Fin n)))
        (fun x => x.2) ?_ ?_ ?_ ?_
      · intro E hE
        rcases mem_validMatchings.mp hE with ⟨hEm, hEH, hElu⟩
        rcases mem_matchings.mp hEm with ⟨⟨hsub, hinj1, hinj2⟩, hEc⟩
        let E_prev := E.filter (fun p => a p.1 ≤ m ∧ b p.2 ≤ m)
        have hEprev_card : E_prev.card = H m := by
          cases m with
          | zero =>
            have hemp : E_prev = ∅ := by
              ext p
              simp only [E_prev, Finset.mem_filter, Finset.notMem_empty, iff_false]
              intro hp
              have := (hpos p.1).1
              omega
            rw [hemp, Finset.card_empty, hH0]
          | succ m' =>
            exact hEH (m' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hEprev_mem : E_prev ∈ validMatchings a b l u H m := by
          refine mem_validMatchings.mpr ⟨mem_matchings.mpr ⟨⟨?_, ?_, ?_⟩, hEprev_card⟩, ?_, ?_⟩
          · intro p hp
            have h := (Finset.mem_filter.mp hp).2
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
          · intro p hp q hq hpq
            exact hinj1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
          · intro p hp q hq hpq
            exact hinj2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
          · intro i hi
            have him : i ≤ m := (Finset.mem_Icc.mp hi).2
            have heq : E_prev.filter (fun p => a p.1 ≤ i ∧ b p.2 ≤ i) =
                E.filter (fun p => a p.1 ≤ i ∧ b p.2 ≤ i) := by
              ext p
              simp only [E_prev, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hp, _⟩, h1, h2⟩
                exact ⟨hp, h1, h2⟩
              · rintro ⟨hp, h1, h2⟩
                exact ⟨⟨hp, le_trans h1 him, le_trans h2 him⟩, h1, h2⟩
            rw [heq]
            exact hEH i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, Nat.le_succ_of_le him⟩)
          · intro i hi
            have him : i ≤ m := (Finset.mem_Icc.mp hi).2
            have heq : E_prev.filter (fun p => a p.1 = i ∧ b p.2 = i) =
                E.filter (fun p => a p.1 = i ∧ b p.2 = i) := by
              ext p
              simp only [E_prev, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hp, _⟩, h1, h2⟩
                exact ⟨hp, h1, h2⟩
              · rintro ⟨hp, h1, h2⟩
                exact ⟨⟨hp, h1 ▸ him, h2 ▸ him⟩, h1, h2⟩
            rw [heq]
            exact hElu i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, Nat.le_succ_of_le him⟩)
        refine Finset.mem_sigma.mpr ⟨hEprev_mem, ?_⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · rw [← hunionL, ← hunionR]
          exact hEm
        · ext p
          simp only [prefL, prefR, Finset.mem_filter, Finset.mem_univ, true_and]
        · have heq : E.filter (fun p => p.1 ∈ clsL a (m + 1) ∧ p.2 ∈ clsR b (m + 1)) =
              E.filter (fun p => a p.1 = m + 1 ∧ b p.2 = m + 1) := by
            ext p
            simp only [clsL, clsR, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [heq]
          exact hElu (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      · intro x hx
        rcases x with ⟨E_prev, E⟩
        rcases Finset.mem_sigma.mp hx with ⟨hEp_mem, hEext⟩
        rcases mem_validMatchings.mp hEp_mem with ⟨_, hEpH, hEplu⟩
        rcases Finset.mem_filter.mp hEext with ⟨hEm, hEfilt, hEcard⟩
        rw [← hunionL, ← hunionR] at hEm
        dsimp only at hEfilt
        have hEprev_eq : E.filter (fun p => a p.1 ≤ m ∧ b p.2 ≤ m) = E_prev := by
          rw [← hEfilt]
          ext p
          simp only [prefL, prefR, Finset.mem_filter, Finset.mem_univ, true_and]
        refine mem_validMatchings.mpr ⟨hEm, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_Icc.mp hi with ⟨hi1, him1⟩
          by_cases heq : i = m + 1
          · subst heq
            have hsub := (mem_matchings.mp hEm).1.1
            have hall : E.filter (fun p => a p.1 ≤ m + 1 ∧ b p.2 ≤ m + 1) = E := by
              ext p
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              intro hp
              have hmem := Finset.mem_product.mp (hsub hp)
              exact ⟨(Finset.mem_filter.mp hmem.1).2, (Finset.mem_filter.mp hmem.2).2⟩
            rw [hall]
            exact (mem_matchings.mp hEm).2
          · have him : i ≤ m := by omega
            have hfeq : E.filter (fun p => a p.1 ≤ i ∧ b p.2 ≤ i) =
                E_prev.filter (fun p => a p.1 ≤ i ∧ b p.2 ≤ i) := by
              rw [← hEprev_eq]
              ext p
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hp, h1, h2⟩
                exact ⟨⟨hp, le_trans h1 him, le_trans h2 him⟩, h1, h2⟩
              · rintro ⟨⟨hp, _⟩, h1, h2⟩
                exact ⟨hp, h1, h2⟩
            rw [hfeq]
            exact hEpH i (Finset.mem_Icc.mpr ⟨hi1, him⟩)
        · intro i hi
          rcases Finset.mem_Icc.mp hi with ⟨hi1, him1⟩
          by_cases heq : i = m + 1
          · subst heq
            have hfeq : E.filter (fun p => a p.1 = m + 1 ∧ b p.2 = m + 1) =
                E.filter (fun p => p.1 ∈ clsL a (m + 1) ∧ p.2 ∈ clsR b (m + 1)) := by
              ext p
              simp only [clsL, clsR, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hfeq]
            exact hEcard
          · have him : i ≤ m := by omega
            have hfeq : E.filter (fun p => a p.1 = i ∧ b p.2 = i) =
                E_prev.filter (fun p => a p.1 = i ∧ b p.2 = i) := by
              rw [← hEprev_eq]
              ext p
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hp, h1, h2⟩
                exact ⟨⟨hp, h1 ▸ him, h2 ▸ him⟩, h1, h2⟩
              · rintro ⟨⟨hp, _⟩, h1, h2⟩
                exact ⟨hp, h1, h2⟩
            rw [hfeq]
            exact hEplu i (Finset.mem_Icc.mpr ⟨hi1, him⟩)
      · intro E _
        rfl
      · intro x hx
        rcases x with ⟨E_prev, E⟩
        rcases Finset.mem_sigma.mp hx with ⟨_, hEext⟩
        have hEfilt := (Finset.mem_filter.mp hEext).2.1
        dsimp only at hEfilt
        have hEprev_eq : E.filter (fun p => a p.1 ≤ m ∧ b p.2 ≤ m) = E_prev := by
          rw [← hEfilt]
          ext p
          simp only [prefL, prefR, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only
        rw [hEprev_eq]
    rw [hbij]
    dsimp only [S_step]
    rw [Finset.card_sigma]
    have hconst : ∀ E_prev ∈ validMatchings a b l u H m,
        (extMatchings (prefL a m) (clsL a (m + 1)) (prefR b m) (clsR b (m + 1))
          E_prev (H (m + 1)) (l (m + 1)) (u (m + 1))).card =
        ∑ z ∈ Finset.Icc (l (m + 1))
            (min (min (u (m + 1)) (H (m + 1) - H m)) (min (clsL a (m + 1)).card (clsR b (m + 1)).card)),
          MFun (clsL a (m + 1)).card (clsR b (m + 1)).card z *
            ∑ x ∈ Finset.Icc 0 (H (m + 1) - H m - z),
              MFun ((prefL a m).card - H m) ((clsR b (m + 1)).card - z) x *
                MFun ((prefR b m).card - H m) ((clsL a (m + 1)).card - z)
                  (H (m + 1) - H m - z - x) := by
      intro E_prev hEp_mem
      rcases mem_matchings.mp (mem_validMatchings.mp hEp_mem).1 with ⟨hm, hc⟩
      have hcard := card_extMatchings (prefL a m) (clsL a (m + 1)) (prefR b m) (clsR b (m + 1))
        E_prev (H (m + 1)) (l (m + 1)) (u (m + 1)) hdisjL hdisjR hm (hc.symm ▸ hHstep)
      simpa [hc] using hcard
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ih hHmono_prev]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    simp only [Nat.add_sub_cancel]

private lemma crossing_identity {n : ℕ} (a b : Fin n → ℕ) (f : Equiv.Perm (Fin n)) (i : ℕ) :
    (Finset.univ.filter (fun j => ¬(a j ≤ i ↔ b (f j) ≤ i))).card +
      2 * (Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i)).card =
    (Finset.univ.filter (fun j => a j ≤ i)).card +
      (Finset.univ.filter (fun j => b j ≤ i)).card := by
  classical
  have hGb : (Finset.univ.filter (fun j => b (f j) ≤ i)).card =
      (Finset.univ.filter (fun j => b j ≤ i)).card := by
    refine Finset.card_equiv f ?_
    intro j
    simp
  have hsplitL : (Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i)).card +
      (Finset.univ.filter (fun j => a j ≤ i ∧ ¬(b (f j) ≤ i))).card =
      (Finset.univ.filter (fun j => a j ≤ i)).card := by
    have hdisj : Disjoint (Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i))
        (Finset.univ.filter (fun j => a j ≤ i ∧ ¬(b (f j) ≤ i))) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj1 hj2
      exact (Finset.mem_filter.mp hj2).2.2 (Finset.mem_filter.mp hj1).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsplitR : (Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i)).card +
      (Finset.univ.filter (fun j => ¬(a j ≤ i) ∧ b (f j) ≤ i)).card =
      (Finset.univ.filter (fun j => b (f j) ≤ i)).card := by
    have hdisj : Disjoint (Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i))
        (Finset.univ.filter (fun j => ¬(a j ≤ i) ∧ b (f j) ≤ i)) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj1 hj2
      exact (Finset.mem_filter.mp hj2).2.1 (Finset.mem_filter.mp hj1).2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hcross : (Finset.univ.filter (fun j => ¬(a j ≤ i ↔ b (f j) ≤ i))).card =
      (Finset.univ.filter (fun j => a j ≤ i ∧ ¬(b (f j) ≤ i))).card +
      (Finset.univ.filter (fun j => ¬(a j ≤ i) ∧ b (f j) ≤ i)).card := by
    have hdisj : Disjoint (Finset.univ.filter (fun j => a j ≤ i ∧ ¬(b (f j) ≤ i)))
        (Finset.univ.filter (fun j => ¬(a j ≤ i) ∧ b (f j) ≤ i)) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj1 hj2
      exact (Finset.mem_filter.mp hj2).2.1 (Finset.mem_filter.mp hj1).2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  omega

private lemma four_point_max_iff (l U r L R A B : ℕ) (hUA : U ≤ A) (hUB : U ≤ B) :
    (∃ z ∈ Finset.Icc l U, r ≤ z + min L (B - z) + min R (A - z)) ↔
    (∃ z ∈ ({l, U, B - L, A - R} : Finset ℕ), z ∈ Finset.Icc l U ∧
      r ≤ z + min L (B - z) + min R (A - z)) := by
  constructor
  · rintro ⟨z, hz, hr⟩
    rcases Finset.mem_Icc.mp hz with ⟨hlz, hzU⟩
    by_cases h1 : z ≤ B - L
    · by_cases h2 : z ≤ A - R
      · by_cases h3 : U ≤ B - L ∧ U ≤ A - R
        · exact ⟨U, by simp, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega⟩
        · by_cases h4 : B - L ≤ A - R
          · exact ⟨B - L, by simp, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · exact ⟨A - R, by simp, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · by_cases h3 : l ≤ A - R
        · exact ⟨A - R, by simp, Finset.mem_Icc.mpr ⟨h3, by omega⟩, by omega⟩
        · exact ⟨l, by simp, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩
    · by_cases h2 : z ≤ A - R
      · by_cases h3 : l ≤ B - L
        · exact ⟨B - L, by simp, Finset.mem_Icc.mpr ⟨h3, by omega⟩, by omega⟩
        · exact ⟨l, by simp, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩
      · by_cases h3 : B - L ≤ l ∧ A - R ≤ l
        · exact ⟨l, by simp, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩
        · by_cases h4 : B - L ≤ A - R
          · exact ⟨A - R, by simp, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · exact ⟨B - L, by simp, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨z, _, hz, hr⟩
    exact ⟨z, hz, hr⟩

private lemma step_term_pos_iff (A B L R r z : ℕ) (hzr : z ≤ r) (hzA : z ≤ A) (hzB : z ≤ B) :
    0 < MFun A B z * ∑ x ∈ Finset.Icc 0 (r - z), MFun L (B - z) x * MFun R (A - z) (r - z - x) ↔
    r ≤ z + min L (B - z) + min R (A - z) := by
  have hMpos : 0 < MFun A B z := (MFun_pos_iff A B z).mpr ⟨hzA, hzB⟩
  rw [Nat.mul_pos_iff_of_pos_left hMpos]
  constructor
  · intro hsum
    have hex : ∃ x ∈ Finset.Icc 0 (r - z), 0 < MFun L (B - z) x * MFun R (A - z) (r - z - x) := by
      by_contra hall
      push Not at hall
      have hzero : (∑ x ∈ Finset.Icc 0 (r - z), MFun L (B - z) x * MFun R (A - z) (r - z - x)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro x hx
        exact Nat.eq_zero_of_le_zero (hall x hx)
      omega
    rcases hex with ⟨x, hx, hpos⟩
    have h1 := (MFun_pos_iff L (B - z) x).mp (Nat.pos_of_mul_pos_right hpos)
    have h2 := (MFun_pos_iff R (A - z) (r - z - x)).mp (Nat.pos_of_mul_pos_left hpos)
    have hxle := (Finset.mem_Icc.mp hx).2
    omega
  · intro hr
    let x0 := min (min L (B - z)) (r - z)
    have hx0_mem : x0 ∈ Finset.Icc 0 (r - z) := Finset.mem_Icc.mpr ⟨Nat.zero_le _, min_le_right _ _⟩
    have hx0_pos : 0 < MFun L (B - z) x0 * MFun R (A - z) (r - z - x0) := by
      refine Nat.mul_pos ((MFun_pos_iff L (B - z) x0).mpr ⟨?_, ?_⟩)
        ((MFun_pos_iff R (A - z) (r - z - x0)).mpr ⟨?_, ?_⟩) <;>
        dsimp only [x0] <;> omega
    have hadd := Finset.add_sum_erase (Finset.Icc 0 (r - z))
      (fun x => MFun L (B - z) x * MFun R (A - z) (r - z - x)) hx0_mem
    omega

theorem Conjectures.TwinPrimes.CountingMatchingsWithPrescribedPrefixCrossings : (
by
  classical
  exact
    let M := fun c d t : ℕ => Nat.choose c t * Nat.choose d t * t.factorial
    let count := fun {n : ℕ} (a b : Fin n → ℕ) (l u : ℕ → ℕ) (d : ℕ → ℤ) (I J : Finset ℕ) =>
     (Finset.univ.filter fun f : Equiv.Perm (Fin n) =>
      (∀ i ∈ I, (Finset.univ.filter (fun j => a j=i ∧ b (f j)=i)).card ∈ Finset.Icc (l i) (u i)) ∧
      ∀ i ∈ J, ((Finset.univ.filter (fun j => ¬(a j ≤ i ↔ b (f j) ≤ i))).card:ℤ)=d i).card
    (∀ (n k : ℕ) (a b : Fin n → ℕ) (l u : ℕ → ℕ) (d : ℕ → ℤ),
     let I := Finset.Icc 1 k
     (∀ j, a j ∈ I ∧ b j ∈ I) → (∀ i ∈ I, l i ≤ u i) → d 0=0 →
     let A := fun i => (Finset.univ.filter (fun j => a j=i)).card
     let B := fun i => (Finset.univ.filter (fun j => b j=i)).card
     let F := fun i => (Finset.univ.filter (fun j => a j ≤ i)).card
     let G := fun i => (Finset.univ.filter (fun j => b j ≤ i)).card
     let H := fun i => ((F i:ℤ)+G i-d i).toNat/2
     let ok := d k=0 ∧ ∀ i ∈ I, (F i:ℤ)+G i-d i=2*(H i:ℤ) ∧ H i ≤ min (F i) (G i) ∧ H (i-1) ≤ H i
     let L := fun i => F (i-1)-H (i-1)
     let R := fun i => G (i-1)-H (i-1)
     let r := fun i => H i-H (i-1)
     let U := fun i => min (min (u i) (r i)) (min (A i) (B i))
     let T := fun i z => M (A i) (B i) z*(∑ x ∈ Finset.Icc 0 (r i-z), M (L i) (B i-z) x*M (R i) (A i-z) (r i-z-x))
     let D := count a b l u d I I
     (D=if ok then ∏ i ∈ I, (if u i=0 then T i 0 else ∑ z ∈ Finset.Icc (l i) (U i), T i z) else 0) ∧
     (0 < D ↔ (ok ∧ ∀ i ∈ I, ∃ z ∈ ({l i,U i,B i-L i,A i-R i}:Finset ℕ), z ∈ Finset.Icc (l i) (U i) ∧
        r i ≤ z+min (L i) (B i-z)+min (R i) (A i-z)))) ∧
    let I := Finset.Icc 1 5
    let a := fun j : Fin 5 => j.val+1
    let d := fun i : ℕ => if i=1 ∨ i=4 then (2:ℤ) else 0
    (∀ i ∈ I, 0 < count a a 0 0 d I {i}) ∧ count a a 0 0 d I I=0
) := by
  classical
  dsimp only
  constructor
  · intro n k a b l u d hab hlu hd0
    let I := Finset.Icc 1 k
    let A := fun i => (Finset.univ.filter (fun j => a j = i)).card
    let B := fun i => (Finset.univ.filter (fun j => b j = i)).card
    let F := fun i => (Finset.univ.filter (fun j => a j ≤ i)).card
    let G := fun i => (Finset.univ.filter (fun j => b j ≤ i)).card
    let H := fun i => ((F i : ℤ) + G i - d i).toNat / 2
    let ok := d k = 0 ∧ ∀ i ∈ I, (F i : ℤ) + G i - d i = 2 * (H i : ℤ) ∧ H i ≤ min (F i) (G i) ∧ H (i - 1) ≤ H i
    let L := fun i => F (i - 1) - H (i - 1)
    let R := fun i => G (i - 1) - H (i - 1)
    let r := fun i => H i - H (i - 1)
    let U := fun i => min (min (u i) (r i)) (min (A i) (B i))
    let T := fun i z => MFun (A i) (B i) z *
      (∑ x ∈ Finset.Icc 0 (r i - z), MFun (L i) (B i - z) x * MFun (R i) (A i - z) (r i - z - x))
    let S_perm := Finset.univ.filter fun f : Equiv.Perm (Fin n) =>
      (∀ i ∈ I, (Finset.univ.filter (fun j => a j = i ∧ b (f j) = i)).card ∈ Finset.Icc (l i) (u i)) ∧
      ∀ i ∈ I, ((Finset.univ.filter (fun j => ¬(a j ≤ i ↔ b (f j) ≤ i))).card : ℤ) = d i
    have hpos : ∀ j : Fin n, 1 ≤ a j ∧ 1 ≤ b j := fun j =>
      ⟨(Finset.mem_Icc.mp (hab j).1).1, (Finset.mem_Icc.mp (hab j).2).1⟩
    have hle_k : ∀ j : Fin n, a j ≤ k ∧ b j ≤ k := fun j =>
      ⟨(Finset.mem_Icc.mp (hab j).1).2, (Finset.mem_Icc.mp (hab j).2).2⟩
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      have := (hpos j).1
      omega
    have hG0 : G 0 = 0 := by
      dsimp only [G]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      have := (hpos j).2
      omega
    have hH0 : H 0 = 0 := by
      dsimp only [H]
      rw [hF0, hG0, hd0]
      norm_num
    have hFk : F k = n := by
      dsimp only [F]
      have hall : Finset.univ.filter (fun j : Fin n => a j ≤ k) = Finset.univ := by
        ext j
        simp [(hle_k j).1]
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have hGk : G k = n := by
      dsimp only [G]
      have hall : Finset.univ.filter (fun j : Fin n => b j ≤ k) = Finset.univ := by
        ext j
        simp [(hle_k j).2]
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have hA_eq : ∀ i, A i = (clsL a i).card := fun i =>
      congrArg Finset.card (by ext j; simp [clsL])
    have hB_eq : ∀ i, B i = (clsR b i).card := fun i =>
      congrArg Finset.card (by ext j; simp [clsR])
    have hF_eq : ∀ i, F i = (prefL a i).card := fun i =>
      congrArg Finset.card (by ext j; simp [prefL])
    have hG_eq : ∀ i, G i = (prefR b i).card := fun i =>
      congrArg Finset.card (by ext j; simp [prefR])
    have hite_eq : ∀ i ∈ I,
        (if u i = 0 then T i 0 else ∑ z ∈ Finset.Icc (l i) (U i), T i z) =
        ∑ z ∈ Finset.Icc (l i) (U i), T i z := by
      intro i hi
      by_cases hu0 : u i = 0
      · simp only [hu0, ↓reduceIte]
        have hl0 : l i = 0 := Nat.eq_zero_of_le_zero (hu0 ▸ hlu i hi)
        have hU0 : U i = 0 := by
          dsimp only [U]
          rw [hu0]
          simp
        rw [hl0, hU0, Finset.Icc_self, Finset.sum_singleton]
      · simp only [hu0, ↓reduceIte]
    have hD_formula : S_perm.card =
        if ok then ∏ i ∈ I, (if u i = 0 then T i 0 else ∑ z ∈ Finset.Icc (l i) (U i), T i z) else 0 := by
      by_cases hok : ok
      · simp only [hok, ↓reduceIte]
        rw [Finset.prod_congr rfl hite_eq]
        have hHk : H k = n := by
          cases k with
          | zero =>
            have hn0 : n = 0 := by
              by_contra hne
              have hj : Fin n := ⟨0, Nat.pos_of_ne_zero hne⟩
              have := (hab hj).1
              simp at this
            rw [hH0, hn0]
          | succ k' =>
            have hk_mem : k' + 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
            have h2 := (hok.2 (k' + 1) hk_mem).1
            rw [hFk, hGk, hok.1] at h2
            omega
        have hHmono : ∀ i ∈ Finset.Icc 1 k, H (i - 1) ≤ H i := fun i hi => (hok.2 i hi).2.2
        have hbij : S_perm.card = (validMatchings a b l u H k).card := by
          have hpLk : prefL a k = Finset.univ := by
            ext j; simp [prefL, (hle_k j).1]
          have hpRk : prefR b k = Finset.univ := by
            ext j; simp [prefR, (hle_k j).2]
          refine Finset.card_bij
            (fun (f : Equiv.Perm (Fin n)) _ => Finset.univ.image (fun j : Fin n => (j, f j)))
            ?_ ?_ ?_
          · intro f hf
            rcases Finset.mem_filter.mp hf with ⟨_, hflu, hfcross⟩
            let E := Finset.univ.image (fun j : Fin n => (j, f j))
            have hEcard : E.card = n := by
              dsimp only [E]
              rw [Finset.card_image_of_injective]
              · rw [Finset.card_univ, Fintype.card_fin]
              · intro x y hxy
                exact congrArg Prod.fst hxy
            have hEm : E ∈ matchings (prefL a k) (prefR b k) (H k) := by
              refine mem_matchings.mpr ⟨⟨?_, ?_, ?_⟩, hEcard.trans hHk.symm⟩
              · rw [hpLk, hpRk]
                intro p _
                exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
              · intro p hp q hq hpq
                rcases Finset.mem_image.mp hp with ⟨j1, _, rfl⟩
                rcases Finset.mem_image.mp hq with ⟨j2, _, rfl⟩
                dsimp only at hpq
                subst hpq
                rfl
              · intro p hp q hq hpq
                rcases Finset.mem_image.mp hp with ⟨j1, _, rfl⟩
                rcases Finset.mem_image.mp hq with ⟨j2, _, rfl⟩
                dsimp only at hpq
                have hj : j1 = j2 := f.injective hpq
                subst hj
                rfl
            have hfilt_card : ∀ (P : Fin n → Fin n → Prop),
                (E.filter (fun p => P p.1 p.2)).card = (Finset.univ.filter (fun j => P j (f j))).card := by
              intro P
              refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
              · intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hpE, hP⟩
                rcases Finset.mem_image.mp hpE with ⟨j, _, rfl⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
              · intro p1 hp1 p2 hp2 hpq
                exact (mem_matchings.mp hEm).1.2.1 p1 (Finset.mem_filter.mp hp1).1
                  p2 (Finset.mem_filter.mp hp2).1 hpq
              · intro j hj
                exact ⟨(j, f j),
                  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
                    (Finset.mem_filter.mp hj).2⟩, rfl⟩
            refine mem_validMatchings.mpr ⟨hEm, ?_, ?_⟩
            · intro i hi
              have hfc := hfilt_card (fun j y => a j ≤ i ∧ b y ≤ i)
              have hfilt_eq : (E.filter (fun p => a p.1 ≤ i ∧ b p.2 ≤ i)).card =
                  (Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i)).card := by
                convert hfc using 2 <;> (ext; simp)
              rw [hfilt_eq]
              have hid := crossing_identity a b f i
              have hci := hfcross i hi
              have h2H := (hok.2 i hi).1
              have hF_c : (Finset.univ.filter (fun j => a j ≤ i)).card = F i :=
                congrArg Finset.card (by ext j; simp)
              have hG_c : (Finset.univ.filter (fun j => b j ≤ i)).card = G i :=
                congrArg Finset.card (by ext j; simp)
              have hcross_c : (Finset.univ.filter (fun j => ¬(a j ≤ i ↔ b (f j) ≤ i))).card =
                  (Finset.univ.filter (fun j => ¬(a j ≤ i ↔ b (f j) ≤ i))).card :=
                congrArg Finset.card (by ext j; simp)
              omega
            · intro i hi
              have hfc := hfilt_card (fun j y => a j = i ∧ b y = i)
              have h1 := hflu i hi
              have hfilt_eq : (E.filter (fun p => a p.1 = i ∧ b p.2 = i)).card =
                  (Finset.univ.filter (fun j => a j = i ∧ b (f j) = i)).card := by
                convert hfc using 2 <;> (ext; simp)
              change (E.filter (fun p => a p.1 = i ∧ b p.2 = i)).card ∈ Finset.Icc (l i) (u i)
              rw [hfilt_eq]
              exact h1
          · intro f1 _ f2 _ heq
            ext j
            have hmem : (j, f1 j) ∈ Finset.univ.image (fun j' : Fin n => (j', f2 j')) := by
              rw [← heq]
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
            have hj1 : j' = j := congrArg Prod.fst hj'
            have hj2 : f2 j' = f1 j := congrArg Prod.snd hj'
            rw [← hj2, hj1]
          · intro E hE
            rcases mem_validMatchings.mp hE with ⟨hEm, hEH, hElu⟩
            rcases mem_matchings.mp hEm with ⟨hm, hEc⟩
            have hfst_eq : E.image Prod.fst = Finset.univ := by
              refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
              rw [card_image_fst_of_isMatching hm, hEc, hHk, Finset.card_univ, Fintype.card_fin]
            have hex : ∀ j : Fin n, ∃ y : Fin n, (j, y) ∈ E := by
              intro j
              have hmem : j ∈ E.image Prod.fst := hfst_eq.symm ▸ Finset.mem_univ j
              rcases Finset.mem_image.mp hmem with ⟨p, hpE, rfl⟩
              exact ⟨p.2, hpE⟩
            let g : Fin n → Fin n := fun j => Classical.choose (hex j)
            have hg_mem : ∀ j : Fin n, (j, g j) ∈ E := fun j => Classical.choose_spec (hex j)
            have hg_inj : Function.Injective g := by
              intro j1 j2 hgj
              have hp := hm.2.2 (j1, g j1) (hg_mem j1) (j2, g j2) (hg_mem j2) hgj
              exact congrArg Prod.fst hp
            let f : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
            have hf_eq : Finset.univ.image (fun j : Fin n => (j, f j)) = E := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro p hp
                rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
                exact hg_mem j
              · rw [Finset.card_image_of_injective _ (fun x y hxy => congrArg Prod.fst hxy),
                    Finset.card_univ, Fintype.card_fin, hEc, hHk]
            have hfilt_card : ∀ (P : Fin n → Fin n → Prop),
                (Finset.univ.filter (fun j => P j (f j))).card = (E.filter (fun p => P p.1 p.2)).card := by
              intro P
              symm
              refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
              · intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hpE, hP⟩
                rw [← hf_eq] at hpE
                rcases Finset.mem_image.mp hpE with ⟨j, _, rfl⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
              · intro p1 hp1 p2 hp2 hpq
                exact hm.2.1 p1 (Finset.mem_filter.mp hp1).1 p2 (Finset.mem_filter.mp hp2).1 hpq
              · intro j hj
                have hpE : (j, f j) ∈ E := by
                  rw [← hf_eq]
                  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
                exact ⟨(j, f j), Finset.mem_filter.mpr ⟨hpE, (Finset.mem_filter.mp hj).2⟩, rfl⟩
            refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hf_eq⟩
            · intro i hi
              have hc := hfilt_card (fun j y => a j = i ∧ b y = i)
              have h1 := hElu i hi
              have hfilt_eq : (Finset.univ.filter (fun j => a j = i ∧ b (f j) = i)).card =
                  (E.filter (fun p => a p.1 = i ∧ b p.2 = i)).card := by
                convert hc using 2 <;> (ext; simp)
              rw [hfilt_eq]
              exact h1
            · intro i hi
              have hid := crossing_identity a b f i
              have hc := hfilt_card (fun j y => a j ≤ i ∧ b y ≤ i)
              have hHi := hEH i hi
              have h2H := (hok.2 i hi).1
              have hF_c : (Finset.univ.filter (fun j => a j ≤ i)).card = F i :=
                congrArg Finset.card (by ext j; simp)
              have hG_c : (Finset.univ.filter (fun j => b j ≤ i)).card = G i :=
                congrArg Finset.card (by ext j; simp)
              have hhi_eq : (Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i)).card = H i := by
                calc (Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i)).card
                    = (E.filter (fun p => a p.1 ≤ i ∧ b p.2 ≤ i)).card := by
                        convert hc using 2 <;> (ext; simp)
                  _ = H i := hHi
              omega
        rw [hbij, card_validMatchings a b l u H k hpos hH0 hHmono]
        refine Finset.prod_congr rfl ?_
        intro i _
        dsimp only [T, U, r, L, R]
        simp only [hA_eq, hB_eq, hF_eq, hG_eq]
      · simp only [hok, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _ hf
        apply hok
        rcases hf with ⟨_, hfcross⟩
        have hdk0 : d k = 0 := by
          cases k with
          | zero => exact hd0
          | succ k' =>
            have hk_mem : k' + 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
            have hck := hfcross (k' + 1) hk_mem
            have hemp : Finset.univ.filter (fun j : Fin n => ¬(a j ≤ k' + 1 ↔ b (f j) ≤ k' + 1)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro j _
              simp [(hle_k j).1, (hle_k (f j)).2]
            rw [hemp, Finset.card_empty] at hck
            simpa using hck.symm
        refine ⟨hdk0, ?_⟩
        have hHf : ∀ i ∈ I, H i = (Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i)).card ∧
            (F i : ℤ) + (G i : ℤ) - d i = 2 * (H i : ℤ) := by
          intro i hi
          have hid := crossing_identity a b f i
          have hci := hfcross i hi
          have hF_c : (Finset.univ.filter (fun j => a j ≤ i)).card = F i :=
            congrArg Finset.card (by ext j; simp)
          have hG_c : (Finset.univ.filter (fun j => b j ≤ i)).card = G i :=
            congrArg Finset.card (by ext j; simp)
          have hsub : (F i : ℤ) + (G i : ℤ) - d i =
              2 * ((Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i)).card : ℤ) := by
            omega
          have hHi : H i = (Finset.univ.filter (fun j => a j ≤ i ∧ b (f j) ≤ i)).card := by
            dsimp only [H]
            rw [hsub]
            omega
          exact ⟨hHi, by rw [hHi]; exact hsub⟩
        intro i hi
        rcases hHf i hi with ⟨hHi, h2H⟩
        refine ⟨h2H, ?_, ?_⟩
        · rw [hHi]
          refine le_min ?_ ?_
          · dsimp only [F]
            refine Finset.card_le_card ?_
            intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
          · have hGb : (Finset.univ.filter (fun j => b (f j) ≤ i)).card = G i := by
              dsimp only [G]
              refine Finset.card_equiv f ?_
              intro j
              simp
            rw [← hGb]
            refine Finset.card_le_card ?_
            intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
        · rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
          by_cases heq1 : i = 1
          · rw [heq1, Nat.sub_self, hH0]
            exact Nat.zero_le _
          · have him1 : i - 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            rw [(hHf (i - 1) him1).1, hHi]
            refine Finset.card_le_card ?_
            intro j hj
            rcases Finset.mem_filter.mp hj with ⟨_, h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · exact hD_formula
    · change 0 < S_perm.card ↔
        (ok ∧ ∀ i ∈ I, ∃ z ∈ ({l i, U i, B i - L i, A i - R i} : Finset ℕ),
          z ∈ Finset.Icc (l i) (U i) ∧ r i ≤ z + min (L i) (B i - z) + min (R i) (A i - z))
      rw [hD_formula]
      by_cases hok : ok
      · simp only [hok, ↓reduceIte, true_and]
        rw [Finset.prod_congr rfl hite_eq]
        have hprod_pos : (0 < ∏ i ∈ I, ∑ z ∈ Finset.Icc (l i) (U i), T i z) ↔
            ∀ i ∈ I, 0 < ∑ z ∈ Finset.Icc (l i) (U i), T i z := by
          constructor
          · intro hpos_p i hi
            by_contra hle0
            have hz0 : (∑ z ∈ Finset.Icc (l i) (U i), T i z) = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hle0)
            have hmul := Finset.mul_prod_erase I (fun j => ∑ z ∈ Finset.Icc (l j) (U j), T j z) hi
            rw [hz0, zero_mul] at hmul
            omega
          · intro hall
            exact Finset.prod_pos hall
        rw [hprod_pos]
        refine forall₂_congr fun i hi => ?_
        have hsum_pos : (0 < ∑ z ∈ Finset.Icc (l i) (U i), T i z) ↔
            ∃ z ∈ Finset.Icc (l i) (U i), 0 < T i z := by
          constructor
          · intro hs
            by_contra hall
            push Not at hall
            have hz0 : (∑ z ∈ Finset.Icc (l i) (U i), T i z) = 0 :=
              Finset.sum_eq_zero fun z hz => Nat.eq_zero_of_le_zero (hall z hz)
            omega
          · rintro ⟨z, hz, hTz⟩
            have hadd := Finset.add_sum_erase (Finset.Icc (l i) (U i)) (fun z => T i z) hz
            omega
        rw [hsum_pos]
        have hcongr_ex : (∃ z ∈ Finset.Icc (l i) (U i), 0 < T i z) ↔
            (∃ z ∈ Finset.Icc (l i) (U i), r i ≤ z + min (L i) (B i - z) + min (R i) (A i - z)) := by
          refine exists_congr fun z => and_congr_right fun hz => ?_
          have hzU : z ≤ U i := (Finset.mem_Icc.mp hz).2
          have hzr : z ≤ r i := le_trans hzU (le_trans (min_le_left _ _) (min_le_right _ _))
          have hzA : z ≤ A i := le_trans hzU (le_trans (min_le_right _ _) (min_le_left _ _))
          have hzB : z ≤ B i := le_trans hzU (le_trans (min_le_right _ _) (min_le_right _ _))
          exact step_term_pos_iff (A i) (B i) (L i) (R i) (r i) z hzr hzA hzB
        rw [hcongr_ex]
        have hUA : U i ≤ A i := le_trans (min_le_right _ _) (min_le_left _ _)
        have hUB : U i ≤ B i := le_trans (min_le_right _ _) (min_le_right _ _)
        exact four_point_max_iff (l i) (U i) (r i) (L i) (R i) (A i) (B i) hUA hUB
      · simp only [hok, ↓reduceIte, lt_self_iff_false, false_and]
  · let I := Finset.Icc 1 5
    let a := fun j : Fin 5 => j.val + 1
    let d := fun i : ℕ => if i = 1 ∨ i = 4 then (2 : ℤ) else 0
    have hderang : ∀ f : Equiv.Perm (Fin 5), (∀ j : Fin 5, f j ≠ j) →
        ∀ m ∈ I, (Finset.univ.filter (fun j : Fin 5 => a j = m ∧ a (f j) = m)).card ∈
          Finset.Icc ((0 : ℕ → ℕ) m) ((0 : ℕ → ℕ) m) := by
      intro f hf m _
      have hemp : Finset.univ.filter (fun j : Fin 5 => a j = m ∧ a (f j) = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ ⟨h1, h2⟩
        have hval : (f j).val = j.val := by
          dsimp only [a] at h1 h2
          omega
        exact hf j (Fin.ext hval)
      rw [hemp, Finset.card_empty]
      simp
    let f1 : Equiv.Perm (Fin 5) :=
      Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
    let f2 : Equiv.Perm (Fin 5) :=
      Equiv.swap 0 1 * (Equiv.swap 2 3 * Equiv.swap 3 4)
    let f3 : Equiv.Perm (Fin 5) :=
      (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 3 4
    have hf1_ne : ∀ j : Fin 5, f1 j ≠ j := by
      intro j; fin_cases j <;> decide
    have hf2_ne : ∀ j : Fin 5, f2 j ≠ j := by
      intro j; fin_cases j <;> decide
    have hf3_ne : ∀ j : Fin 5, f3 j ≠ j := by
      intro j; fin_cases j <;> decide
    constructor
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hi5⟩
      have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · refine Finset.card_pos.mpr ⟨f1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hderang f1 hf1_ne, ?_⟩⟩
        intro m hm
        rcases Finset.mem_singleton.mp hm with rfl
        have hset : Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 1 ↔ a (f1 j) ≤ 1)) = {0, 4} := by
          ext j
          fin_cases j <;> simp [a, f1, Equiv.swap_apply_def]
        rw [hset]
        norm_num [d]
      · refine Finset.card_pos.mpr ⟨f2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hderang f2 hf2_ne, ?_⟩⟩
        intro m hm
        rcases Finset.mem_singleton.mp hm with rfl
        have hset : Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 2 ↔ a (f2 j) ≤ 2)) = ∅ := by
          ext j
          fin_cases j <;> simp [a, f2, Equiv.swap_apply_def]
        rw [hset]
        norm_num [d]
      · refine Finset.card_pos.mpr ⟨f3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hderang f3 hf3_ne, ?_⟩⟩
        intro m hm
        rcases Finset.mem_singleton.mp hm with rfl
        have hset : Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 3 ↔ a (f3 j) ≤ 3)) = ∅ := by
          ext j
          fin_cases j <;> simp [a, f3, Equiv.swap_apply_def]
        rw [hset]
        norm_num [d]
      · refine Finset.card_pos.mpr ⟨f1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hderang f1 hf1_ne, ?_⟩⟩
        intro m hm
        rcases Finset.mem_singleton.mp hm with rfl
        have hset : Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 4 ↔ a (f1 j) ≤ 4)) = {3, 4} := by
          ext j
          fin_cases j <;> simp [a, f1, Equiv.swap_apply_def]
        rw [hset]
        norm_num [d]
      · refine Finset.card_pos.mpr ⟨f1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hderang f1 hf1_ne, ?_⟩⟩
        intro m hm
        rcases Finset.mem_singleton.mp hm with rfl
        have hset : Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 5 ↔ a (f1 j) ≤ 5)) = ∅ := by
          ext j
          fin_cases j <;> simp [a, f1, Equiv.swap_apply_def]
        rw [hset]
        norm_num [d]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ ⟨hflu, hfcross⟩
      have hd2 : ((Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 2 ↔ a (f j) ≤ 2))).card : ℤ) = 0 := by
        have h := hfcross 2 (by decide : 2 ∈ I)
        simp only [show ¬(2 = 1 ∨ 2 = 4) by decide, ↓reduceIte] at h
        exact h
      have hd3 : ((Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 3 ↔ a (f j) ≤ 3))).card : ℤ) = 0 := by
        have h := hfcross 3 (by decide : 3 ∈ I)
        simp only [show ¬(3 = 1 ∨ 3 = 4) by decide, ↓reduceIte] at h
        exact h
      have h2_iff : ∀ j : Fin 5, a j ≤ 2 ↔ a (f j) ≤ 2 := by
        have hemp : Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 2 ↔ a (f j) ≤ 2)) = ∅ :=
          Finset.card_eq_zero.mp (Int.ofNat_eq_zero.mp hd2)
        intro j
        by_contra hnot
        have hmem : j ∈ Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 2 ↔ a (f j) ≤ 2)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      have h3_iff : ∀ j : Fin 5, a j ≤ 3 ↔ a (f j) ≤ 3 := by
        have hemp : Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 3 ↔ a (f j) ≤ 3)) = ∅ :=
          Finset.card_eq_zero.mp (Int.ofNat_eq_zero.mp hd3)
        intro j
        by_contra hnot
        have hmem : j ∈ Finset.univ.filter (fun j : Fin 5 => ¬(a j ≤ 3 ↔ a (f j) ≤ 3)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      have hf2_le3 : a (f (2 : Fin 5)) ≤ 3 := (h3_iff (2 : Fin 5)).mp (by decide)
      have hf2_not_le2 : ¬(a (f (2 : Fin 5)) ≤ 2) := fun h => (by decide : ¬(a (2 : Fin 5) ≤ 2)) ((h2_iff (2 : Fin 5)).mpr h)
      have hf2_eq3 : a (f (2 : Fin 5)) = 3 := by omega
      have h3_card : (Finset.univ.filter (fun j : Fin 5 => a j = 3 ∧ a (f j) = 3)).card = 0 := by
        have hmem := hflu 3 (by decide : 3 ∈ I)
        have hle := (Finset.mem_Icc.mp hmem).2
        exact Nat.eq_zero_of_le_zero hle
      have h2_mem : (2 : Fin 5) ∈ Finset.univ.filter (fun j : Fin 5 => a j = 3 ∧ a (f j) = 3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hf2_eq3⟩
      have hpos_card : 0 < (Finset.univ.filter (fun j : Fin 5 => a j = 3 ∧ a (f j) = 3)).card :=
        Finset.card_pos.mpr ⟨(2 : Fin 5), h2_mem⟩
      omega
