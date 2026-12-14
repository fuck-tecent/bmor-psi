import Mathlib
import Conjectures.Erdos.P1083.Part097

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackD.Profiles.RegularityChosenProduct
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
variable {d : ℕ}
private def aux1066_dprofiles2PairSourceSlice (F : PairPoly d) (x : Point d) : Poly d :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin d ⊕ Fin d => match i with
      | Sum.inl k => MvPolynomial.C (x k)
      | Sum.inr k => MvPolynomial.X k) F
private def aux1066_dprofiles2PairTargetSlice (F : PairPoly d) (y : Point d) : Poly d :=
  aux1066_dprofiles2PairSourceSlice (MvPolynomial.rename Sum.swap F) y
private theorem aux1066_dprofiles2PairSourceSlice_degree (F : PairPoly d) (x : Point d) :
    (aux1066_dprofiles2PairSourceSlice F x).totalDegree ≤ F.totalDegree := by
  classical
  change (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin d ⊕ Fin d => match i with
        | Sum.inl k => MvPolynomial.C (x k)
        | Sum.inr k => MvPolynomial.X k) F).totalDegree ≤ F.totalDegree
  conv_lhs => rw [MvPolynomial.as_sum F]
  simp only [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [MvPolynomial.eval₂Hom_monomial]
  have hfactor (i : Fin d ⊕ Fin d) (e : ℕ) :
      ((match i with
        | Sum.inl k => MvPolynomial.C (x k)
        | Sum.inr k => MvPolynomial.X k) ^ e).totalDegree ≤
        (match i with | Sum.inl _ => 0 | Sum.inr _ => e) := by
    cases i with
    | inl k =>
      calc
        _ ≤ e * (MvPolynomial.C (x k) : Poly d).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
        _ = 0 := by simp
    | inr k => simpa using (MvPolynomial.totalDegree_pow (MvPolynomial.X k) e)
  have hprod :
      (m.prod fun i e => (match i with
        | Sum.inl k => MvPolynomial.C (x k)
        | Sum.inr k => MvPolynomial.X k) ^ e).totalDegree ≤
      m.sum fun i e => (match i with | Sum.inl _ => 0 | Sum.inr _ => e) := by
    have hprodDegree :
        (m.support.prod fun i => (match i with
          | Sum.inl k => MvPolynomial.C (x k)
          | Sum.inr k => MvPolynomial.X k) ^ m i).totalDegree ≤
          ∑ i ∈ m.support, ((match i with
            | Sum.inl k => MvPolynomial.C (x k)
            | Sum.inr k => MvPolynomial.X k) ^ m i).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    have hterms :
        (∑ i ∈ m.support, ((match i with
            | Sum.inl k => MvPolynomial.C (x k)
            | Sum.inr k => MvPolynomial.X k) ^ m i).totalDegree) ≤
          ∑ i ∈ m.support, (match i with | Sum.inl _ => 0 | Sum.inr _ => m i) :=
      Finset.sum_le_sum (fun i hi => hfactor i (m i))
    rw [Finsupp.prod, Finsupp.sum]
    exact hprodDegree.trans hterms
  have hle :
      (m.sum fun i e => (match i with | Sum.inl _ => 0 | Sum.inr _ => e)) ≤
        m.sum fun _ e => e := by
    apply Finsupp.sum_le_sum
    intro i e
    cases i <;> simp
  calc
    _ ≤ (MvPolynomial.C (F.coeff m)).totalDegree +
        (m.prod fun i e => (match i with
          | Sum.inl k => MvPolynomial.C (x k)
          | Sum.inr k => MvPolynomial.X k) ^ e).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ m.sum fun _ e => e := by
      simp only [MvPolynomial.totalDegree_C, zero_add]
      exact hprod.trans hle
    _ ≤ F.totalDegree := MvPolynomial.le_totalDegree hm
private theorem aux1066_dprofiles2PairTargetSlice_degree (F : PairPoly d) (y : Point d) :
    (aux1066_dprofiles2PairTargetSlice F y).totalDegree ≤ F.totalDegree := by
  classical
  have h := aux1066_dprofiles2PairSourceSlice_degree (d := d) (MvPolynomial.rename Sum.swap F) y
  have h1 := MvPolynomial.totalDegree_rename_le Sum.swap F
  simpa [aux1066_dprofiles2PairTargetSlice] using h.trans h1
private theorem aux1066_dprofiles2PairSourceSlice_eval (F : PairPoly d) (x y : Point d) :
    MvPolynomial.eval y (aux1066_dprofiles2PairSourceSlice F x) =
      MvPolynomial.eval (pairPt x y) F := by
  classical
  change MvPolynomial.eval y (MvPolynomial.eval₂ MvPolynomial.C
      (fun i : Fin d ⊕ Fin d => match i with
        | Sum.inl k => MvPolynomial.C (x k)
        | Sum.inr k => MvPolynomial.X k) F) = _
  rw [MvPolynomial.eval_eval₂]
  have hcoeff : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id ℂ := by
    ext z
    simp
  rw [hcoeff, MvPolynomial.eval₂_id]
  have hvars : (fun i : Fin d ⊕ Fin d => MvPolynomial.eval y
      (match i with
        | Sum.inl k => MvPolynomial.C (x k)
        | Sum.inr k => MvPolynomial.X k)) = pairPt x y := by
    funext i
    cases i <;> simp [pairPt]
  simp [hvars]
private theorem aux1066_dprofiles2PairTargetSlice_eval (F : PairPoly d) (x y : Point d) :
    MvPolynomial.eval x (aux1066_dprofiles2PairTargetSlice F y) =
      MvPolynomial.eval (pairPt x y) F := by
  classical
  change MvPolynomial.eval x (aux1066_dprofiles2PairSourceSlice (MvPolynomial.rename Sum.swap F) y) = _
  rw [aux1066_dprofiles2PairSourceSlice_eval]
  rw [MvPolynomial.eval_rename]
  have hp : pairPt y x ∘ Sum.swap = pairPt x y := by
    funext i
    cases i <;> rfl
  rw [hp]
private theorem aux1066_dprofiles2_close_plateau {d : ℕ} (t u : Fin d → ℝ) (j : ℕ)
    (η b ρ : ℝ) (hclose : ∀ i, |u i - t i| ≤ ρ) (hρ : ρ ≤ η / 2)
    (hplateau : OnPlateau t j (2 * η) b) : OnPlateau u j η b := by
  intro i
  have hdiff := abs_le.mp (hclose i)
  constructor
  · intro hi
    have ht := (hplateau i).1 hi
    nlinarith
  · intro hi
    have ht := (hplateau i).2 hi
    nlinarith
private theorem aux1066_dprofiles2_cardPairsBoundFst {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (B : Finset (α × β))
    (hB : B ⊆ S ×ˢ T) (u : ℝ)
    (hfiber : ∀ x ∈ S, ((T.filter (fun y => (x, y) ∈ B)).card : ℝ) ≤
      u * (T.card : ℝ)) :
    (B.card : ℝ) ≤ u * (S.card : ℝ) * (T.card : ℝ) := by
  classical
  have hmaps : (B : Set (α × β)).MapsTo Prod.fst S := by
    intro z hz
    exact (Finset.mem_product.mp (hB hz)).1
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiberCard (x : α) :
      (B.filter (fun z => z.1 = x)).card = (T.filter (fun y => (x, y) ∈ B)).card := by
    apply Finset.card_bij (fun z hz => z.2)
    · intro z hz
      have hzB := (Finset.mem_filter.mp hz).1
      have hzx := (Finset.mem_filter.mp hz).2
      have hzT := (Finset.mem_product.mp (hB hzB)).2
      have hzEq : z = (x, z.2) := Prod.ext hzx rfl
      have hzB' : (x, z.2) ∈ B := hzEq ▸ hzB
      exact Finset.mem_filter.mpr ⟨hzT, hzB'⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      apply Prod.ext
      · exact (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
      · exact heq
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyT, hyB⟩
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨hyB, rfl⟩, rfl⟩
  have hsumReal : (B.card : ℝ) =
      ∑ x ∈ S, ((T.filter (fun y => (x, y) ∈ B)).card : ℝ) := by
    calc
      (B.card : ℝ) = ((∑ x ∈ S, (B.filter (fun z => z.1 = x)).card : ℕ) : ℝ) := by
        rw [hsum]
      _ = ∑ x ∈ S, ((B.filter (fun z => z.1 = x)).card : ℝ) := by norm_cast
      _ = ∑ x ∈ S, ((T.filter (fun y => (x, y) ∈ B)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact_mod_cast hfiberCard x
  calc
    (B.card : ℝ) = ∑ x ∈ S, ((T.filter (fun y => (x, y) ∈ B)).card : ℝ) := hsumReal
    _ ≤ ∑ x ∈ S, u * (T.card : ℝ) := Finset.sum_le_sum (by
      intro x hx
      exact hfiber x hx)
    _ = u * (S.card : ℝ) * (T.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      norm_cast
      ring
private theorem aux1066_dprofiles2_cardPairsBoundSnd {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (B : Finset (α × β))
    (hB : B ⊆ S ×ˢ T) (u : ℝ)
    (hfiber : ∀ y ∈ T, ((S.filter (fun x => (x, y) ∈ B)).card : ℝ) ≤
      u * (S.card : ℝ)) :
    (B.card : ℝ) ≤ u * (T.card : ℝ) * (S.card : ℝ) := by
  classical
  have hmaps : (B : Set (α × β)).MapsTo Prod.snd T := by
    intro z hz
    exact (Finset.mem_product.mp (hB hz)).2
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiberCard (y : β) :
      (B.filter (fun z => z.2 = y)).card = (S.filter (fun x => (x, y) ∈ B)).card := by
    apply Finset.card_bij (fun z hz => z.1)
    · intro z hz
      have hzB := (Finset.mem_filter.mp hz).1
      have hzy := (Finset.mem_filter.mp hz).2
      have hzS := (Finset.mem_product.mp (hB hzB)).1
      have hzEq : z = (z.1, y) := Prod.ext rfl hzy
      have hzB' : (z.1, y) ∈ B := hzEq ▸ hzB
      exact Finset.mem_filter.mpr ⟨hzS, hzB'⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      apply Prod.ext
      · exact heq
      · exact (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxB⟩
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨hxB, rfl⟩, rfl⟩
  have hsumReal : (B.card : ℝ) =
      ∑ y ∈ T, ((S.filter (fun x => (x, y) ∈ B)).card : ℝ) := by
    calc
      (B.card : ℝ) = ((∑ y ∈ T, (B.filter (fun z => z.2 = y)).card : ℕ) : ℝ) := by
        rw [hsum]
      _ = ∑ y ∈ T, ((B.filter (fun z => z.2 = y)).card : ℝ) := by norm_cast
      _ = ∑ y ∈ T, ((S.filter (fun x => (x, y) ∈ B)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro y hy
        exact_mod_cast hfiberCard y
  calc
    (B.card : ℝ) = ∑ y ∈ T, ((S.filter (fun x => (x, y) ∈ B)).card : ℝ) := hsumReal
    _ ≤ ∑ y ∈ T, u * (S.card : ℝ) := Finset.sum_le_sum (by
      intro y hy
      exact hfiber y hy)
    _ = u * (T.card : ℝ) * (S.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      norm_cast
      ring
private def aux1066_dprofiles2LabelClearTerm (i₀ : Fin d) (N : ℕ)
    (m : (Fin d ⊕ Fin d) →₀ ℕ) (c : ℂ) : PairPoly d :=
  MvPolynomial.C c *
    (m.prod fun i e => match i with
      | Sum.inl k => MvPolynomial.X (Sum.inl k) ^ e
      | Sum.inr k =>
          (MvPolynomial.X (Sum.inr k) - MvPolynomial.X (Sum.inl k)) ^ e) *
    (MvPolynomial.X (Sum.inr i₀) - MvPolynomial.X (Sum.inl i₀)) ^
      (N - m.sum fun i e => match i with
        | Sum.inl _ => 0
        | Sum.inr _ => e)
private def aux1066_dprofiles2LabelClear (i₀ : Fin d) (N : ℕ) (G : PairPoly d) : PairPoly d :=
  ∑ m ∈ G.support, aux1066_dprofiles2LabelClearTerm i₀ N m (G.coeff m)
private theorem aux1066_dprofiles2LabelClearTerm_degree (i₀ : Fin d) (N : ℕ)
    (m : (Fin d ⊕ Fin d) →₀ ℕ) (c : ℂ)
    (htotal : m.sum (fun _ e => e) ≤ N) :
    (aux1066_dprofiles2LabelClearTerm i₀ N m c).totalDegree ≤ 2 * N := by
  classical
  let δ : PairPoly d := MvPolynomial.X (Sum.inr i₀) - MvPolynomial.X (Sum.inl i₀)
  let base : PairPoly d := m.prod fun i e => match i with
    | Sum.inl k => MvPolynomial.X (Sum.inl k) ^ e
    | Sum.inr k => (MvPolynomial.X (Sum.inr k) - MvPolynomial.X (Sum.inl k)) ^ e
  have hfactorL (k : Fin d) (e : ℕ) :
      ((MvPolynomial.X (Sum.inl k) : PairPoly d) ^ e).totalDegree ≤ e := by simp
  have hfactorR (k : Fin d) (e : ℕ) :
      (((MvPolynomial.X (Sum.inr k) : PairPoly d) - MvPolynomial.X (Sum.inl k)) ^ e).totalDegree ≤ e := by
    have hbase :
        ((MvPolynomial.X (Sum.inr k) : PairPoly d) - MvPolynomial.X (Sum.inl k)).totalDegree ≤ 1 := by
      calc
        _ ≤ max (MvPolynomial.totalDegree (MvPolynomial.X (Sum.inr k) : PairPoly d))
            (MvPolynomial.totalDegree (MvPolynomial.X (Sum.inl k) : PairPoly d)) :=
          MvPolynomial.totalDegree_sub _ _
        _ ≤ 1 := by simp
    calc
      _ ≤ e * ((MvPolynomial.X (Sum.inr k) : PairPoly d) -
          MvPolynomial.X (Sum.inl k)).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ e * 1 := Nat.mul_le_mul_left _ hbase
      _ = e := Nat.mul_one _
  have hbase : base.totalDegree ≤ m.sum (fun _ e => e) := by
    change ((∏ i ∈ m.support, (match i with
      | Sum.inl k => (MvPolynomial.X (Sum.inl k) : PairPoly d) ^ m i
      | Sum.inr k => ((MvPolynomial.X (Sum.inr k) : PairPoly d) -
          MvPolynomial.X (Sum.inl k)) ^ m i)).totalDegree) ≤ _
    calc
      _ ≤ ∑ i ∈ m.support,
          ((match i with
            | Sum.inl k => (MvPolynomial.X (Sum.inl k) : PairPoly d) ^ m i
            | Sum.inr k =>
                ((MvPolynomial.X (Sum.inr k) : PairPoly d) -
                  MvPolynomial.X (Sum.inl k)) ^ m i) : PairPoly d).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum (by
        intro i hi
        cases i with
        | inl k => simpa using hfactorL k (m (Sum.inl k))
        | inr k => simpa using hfactorR k (m (Sum.inr k)))
      _ = m.sum (fun _ e => e) := by rw [Finsupp.sum]
  have hδ : δ.totalDegree ≤ 1 := by
    dsimp [δ]
    calc
      _ ≤ max (MvPolynomial.totalDegree (MvPolynomial.X (Sum.inr i₀) : PairPoly d))
          (MvPolynomial.totalDegree (MvPolynomial.X (Sum.inl i₀) : PairPoly d)) :=
        MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp
  have hδpow (q : ℕ) : (δ ^ q).totalDegree ≤ q := by
    calc
      _ ≤ q * δ.totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ q * 1 := Nat.mul_le_mul_left _ hδ
      _ = q := Nat.mul_one _
  have hq : N - m.sum (fun i e => match i with
      | Sum.inl _ => 0
      | Sum.inr _ => e) ≤ N := Nat.sub_le _ _
  change (MvPolynomial.C c * base * δ ^ (N - m.sum (fun i e => match i with
      | Sum.inl _ => 0
      | Sum.inr _ => e))).totalDegree ≤ 2 * N
  calc
    _ ≤ (MvPolynomial.C c).totalDegree + base.totalDegree +
        (δ ^ (N - m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e))).totalDegree := by
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)
    _ ≤ 0 + N + (N - m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e)) := by
      exact Nat.add_le_add (Nat.add_le_add (by simp) (hbase.trans htotal))
        (hδpow _)
    _ ≤ 2 * N := by omega
private theorem aux1066_dprofiles2LabelClear_degree (i₀ : Fin d) (N : ℕ) (G : PairPoly d)
    (hG : G.totalDegree ≤ N) : (aux1066_dprofiles2LabelClear i₀ N G).totalDegree ≤ 2 * N := by
  classical
  unfold aux1066_dprofiles2LabelClear
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  apply aux1066_dprofiles2LabelClearTerm_degree
  exact (MvPolynomial.le_totalDegree hm).trans hG
set_option maxHeartbeats 700000 in
private theorem aux1066_dprofiles2LabelClearTerm_eval (i₀ : Fin d) (N : ℕ)
    (m : (Fin d ⊕ Fin d) →₀ ℕ) (c : ℂ) (x y : Point d)
    (htotal : m.sum (fun _ e => e) ≤ N)
    (hδ : (y - x) i₀ ≠ 0) :
    MvPolynomial.eval (pairPt x y) (aux1066_dprofiles2LabelClearTerm i₀ N m c) =
      ((y - x) i₀) ^ N *
        MvPolynomial.eval (labelPt i₀ x y) (MvPolynomial.monomial m c) := by
  classical
  let u : Point d := y - x
  let δ : ℂ := u i₀
  let base : PairPoly d := m.prod fun i e => match i with
    | Sum.inl k => MvPolynomial.X (Sum.inl k) ^ e
    | Sum.inr k => (MvPolynomial.X (Sum.inr k) - MvPolynomial.X (Sum.inl k)) ^ e
  have hδ' : δ ≠ 0 := by simpa [δ, u] using hδ
  have hsecond : m.sum (fun i e => match i with
      | Sum.inl _ => 0
      | Sum.inr _ => e) ≤ N := by
    calc
      _ ≤ m.sum (fun _ e => e) := by
        apply Finsupp.sum_le_sum
        intro i e
        cases i <;> simp
      _ ≤ N := htotal
  let labelCoord : Fin d ⊕ Fin d → ℂ := fun i => match i with
    | Sum.inl k => x k
    | Sum.inr k => δ⁻¹ * u k
  have hlabel (i : Fin d ⊕ Fin d) : labelPt i₀ x y i = labelCoord i := by
    cases i with
    | inl k => simp [labelPt, labelCoord, pairPt]
    | inr k => simp [labelPt, labelCoord, pairPt, u, δ, smul_eq_mul]
  have hfactor (i : Fin d ⊕ Fin d) (e : ℕ) :
      (match i with
        | Sum.inl k => x k ^ e
        | Sum.inr k => u k ^ e) =
      labelCoord i ^ e * δ ^ (match i with
        | Sum.inl _ => 0
        | Sum.inr _ => e) := by
    cases i with
    | inl k => change x k ^ e = x k ^ e * δ ^ 0; simp
    | inr k =>
      change u k ^ e = (δ⁻¹ * u k) ^ e * δ ^ e
      have hmul : (δ⁻¹ * u k) * δ = u k := by
        calc
          _ = δ⁻¹ * (u k * δ) := by ring
          _ = δ⁻¹ * (δ * u k) := by rw [mul_comm (u k) δ]
          _ = (δ⁻¹ * δ) * u k := by ring
          _ = u k := by simp [hδ']
      calc
        u k ^ e = ((δ⁻¹ * u k) * δ) ^ e := by rw [hmul]
        _ = (δ⁻¹ * u k) ^ e * δ ^ e := by rw [mul_pow]
  have hbaseEval : MvPolynomial.eval (pairPt x y) base =
      m.prod (fun i e => match i with
        | Sum.inl k => x k ^ e
        | Sum.inr k => u k ^ e) := by
    change MvPolynomial.eval (pairPt x y) (m.prod fun i e => match i with
      | Sum.inl k => MvPolynomial.X (Sum.inl k) ^ e
      | Sum.inr k => (MvPolynomial.X (Sum.inr k) - MvPolynomial.X (Sum.inl k)) ^ e) = _
    rw [Finsupp.prod, Finsupp.prod, MvPolynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro i hi
    cases i <;> simp [pairPt, u]
  have hprod :
      m.prod (fun i e => match i with
        | Sum.inl k => x k ^ e
        | Sum.inr k => u k ^ e) =
      (m.prod fun i e => labelCoord i ^ e) *
        δ ^ m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e) := by
    calc
      _ = m.prod (fun i e => labelCoord i ^ e *
          δ ^ (match i with
            | Sum.inl _ => 0
            | Sum.inr _ => e)) := by
        exact Finsupp.prod_congr (fun i hi => hfactor i (m i))
      _ = (m.prod fun i e => labelCoord i ^ e) *
          (m.prod fun i e => δ ^ (match i with
            | Sum.inl _ => 0
            | Sum.inr _ => e)) := by simp only [Finsupp.prod, Finset.prod_mul_distrib]
      _ = (m.prod fun i e => labelCoord i ^ e) *
          δ ^ m.sum (fun i e => match i with
            | Sum.inl _ => 0
            | Sum.inr _ => e) := by
        apply congrArg (fun z : ℂ => (m.prod fun i e => labelCoord i ^ e) * z)
        rw [Finsupp.prod, Finsupp.sum]
        exact Finset.prod_pow_eq_pow_sum m.support
          (fun i => match i with
            | Sum.inl _ => 0
            | Sum.inr _ => m i) δ
  have hpow : δ ^ m.sum (fun i e => match i with
      | Sum.inl _ => 0
      | Sum.inr _ => e) *
      δ ^ (N - m.sum (fun i e => match i with
        | Sum.inl _ => 0
        | Sum.inr _ => e)) = δ ^ N := by
    rw [← pow_add, Nat.add_sub_of_le hsecond]
  have hlabelProd : MvPolynomial.eval (labelPt i₀ x y)
      (MvPolynomial.monomial m c) = c * (m.prod fun i e => labelCoord i ^ e) := by
    rw [MvPolynomial.eval_monomial]
    congr 1
    exact Finsupp.prod_congr (fun i hi => by rw [hlabel i])
  have hδeval : MvPolynomial.eval (pairPt x y)
      (MvPolynomial.X (Sum.inr i₀) - MvPolynomial.X (Sum.inl i₀)) = δ := by
    simp [pairPt, u, δ]
  rw [aux1066_dprofiles2LabelClearTerm, MvPolynomial.eval_mul, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, hbaseEval, MvPolynomial.eval_pow, hδeval,
    hlabelProd, hprod]
  calc
    c * ((m.prod fun i e => labelCoord i ^ e) *
        δ ^ m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e)) *
        δ ^ (N - m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e)) =
      (c * (m.prod fun i e => labelCoord i ^ e)) *
        (δ ^ m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e) *
          δ ^ (N - m.sum (fun i e => match i with
            | Sum.inl _ => 0
            | Sum.inr _ => e))) := by ring
    _ = _ := by rw [hpow]
    _ = _ := by
      rw [mul_comm (c * (m.prod fun i e => labelCoord i ^ e)) (δ ^ N)]
private theorem aux1066_dprofiles2LabelClear_eval (i₀ : Fin d) (N : ℕ) (G : PairPoly d)
    (hG : G.totalDegree ≤ N) (x y : Point d) (hδ : (y - x) i₀ ≠ 0) :
    MvPolynomial.eval (pairPt x y) (aux1066_dprofiles2LabelClear i₀ N G) =
      ((y - x) i₀) ^ N * MvPolynomial.eval (labelPt i₀ x y) G := by
  classical
  rw [aux1066_dprofiles2LabelClear, MvPolynomial.eval_sum]
  calc
    _ = ∑ m ∈ G.support,
        ((y - x) i₀) ^ N *
          MvPolynomial.eval (labelPt i₀ x y) (MvPolynomial.monomial m (G.coeff m)) := by
      apply Finset.sum_congr rfl
      intro m hm
      exact aux1066_dprofiles2LabelClearTerm_eval i₀ N m (G.coeff m) x y
        ((MvPolynomial.le_totalDegree hm).trans hG) hδ
    _ = ((y - x) i₀) ^ N *
        MvPolynomial.eval (labelPt i₀ x y)
          (∑ m ∈ G.support, MvPolynomial.monomial m (G.coeff m)) := by
      rw [MvPolynomial.eval_sum, Finset.mul_sum]
    _ = _ := by rw [← G.as_sum]
private theorem aux1066_dprofiles2_exists_generic_coefficients {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ι → ℂ) (hdiag : ∀ i ∈ s, v i i ≠ 0) :
    ∃ c : ι → ℂ, ∀ i ∈ s, (∑ j ∈ s, c j * v j i) ≠ 0 := by
  classical
  revert hdiag
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      intro hdiag
      have hdiagS : ∀ i ∈ s, v i i ≠ 0 := fun i hi => hdiag i (Finset.mem_insert_of_mem hi)
      obtain ⟨c, hc⟩ := ih hdiagS
      let oldSum : ι → ℂ := fun i => ∑ j ∈ s, c j * v j i
      let forbidden : Finset ℂ :=
        (s.image fun i => if hv : v a i = 0 then 0 else -oldSum i / v a i) ∪
          {-oldSum a / v a a}
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset forbidden
      let c' : ι → ℂ := Function.update c a t
      have hsum (i : ι) :
          (∑ j ∈ insert a s, c' j * v j i) = oldSum i + t * v a i := by
        rw [Finset.sum_insert ha]
        have htail : (∑ j ∈ s, c' j * v j i) = oldSum i := by
          apply Finset.sum_congr rfl
          intro j hj
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          simp [c', oldSum, hja]
        calc
          _ = t * v a i + oldSum i := by
            rw [show c' a = t by simp [c'], htail]
          _ = oldSum i + t * v a i := by ring
      have hnew (i : ι) (hi : i ∈ s) : oldSum i + t * v a i ≠ 0 := by
        by_cases hv : v a i = 0
        · simpa [oldSum, hv] using hc i hi
        · intro hz
          have htval : t = -oldSum i / v a i := by
            calc
              t = (t * v a i) / v a i := by field_simp [hv]
              _ = -oldSum i / v a i := by
                congr 1
                linear_combination hz
          have hmem : t ∈ s.image
              (fun q => if hq : v a q = 0 then 0 else -oldSum q / v a q) := by
            apply Finset.mem_image.mpr
            refine ⟨i, hi, ?_⟩
            simpa [hv] using htval.symm
          exact ht (Finset.mem_union.mpr (Or.inl hmem))
      have hnewA : oldSum a + t * v a a ≠ 0 := by
        have hdiagA := hdiag a (Finset.mem_insert_self a s)
        intro hz
        have htval : t = -oldSum a / v a a := by
          calc
            t = (t * v a a) / v a a := by field_simp [hdiagA]
            _ = -oldSum a / v a a := by
              congr 1
              linear_combination hz
        have hmem : t ∈ ({-oldSum a / v a a} : Finset ℂ) := by simp [htval]
        exact ht (Finset.mem_union.mpr (Or.inr hmem))
      refine ⟨c', ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa [hsum] using hnewA
      · rw [hsum]
        exact hnew i hi
private theorem dprofiles2_pool_cut_count_with_margin (d : ℕ) (hd : 3 ≤ d) :
    ∀ (ε : ℝ), ε > 0 → ∀ (ξ : ℝ), ξ > 0 → ∀ (K : ℝ), K ≥ 1 →
      ∃ θ₁ > 0, ∃ η > 0, η ≤ ξ / 4 ∧ ∃ ρ₀ > 0, ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (pl : Finset (Piece d)) (s ρ : ℝ) (t : Fin d → ℝ),
        ρ ≤ ρ₀ → PoolGood P θ₁ η 1 ρ pl s t → s₁ ≤ s →
        ∀ j : ℕ, j < d → ∀ b : ℝ, OnPlateau t j ξ b →
          1 ≤ testDeg (cfgB P) s b →
          ∀ α : Pt d → AffineVariety d, CarrierAssignment pl j α →
          ∀ g : AffineVariety d → Poly d,
            (∀ Z, ((g Z).totalDegree : ℝ) ≤ K * testDeg (cfgB P) s b) →
            (((poolPts pl).filter (fun p => g (α p) ∉ (α p).ideal ∧
              MvPolynomial.eval (toC p) (g (α p)) = 0)).card : ℝ) ≤
              ε * (poolPts pl).card := by
  intro ε hε ξ hξ K hK
  obtain ⟨θc, hθc, ηc, hηc, hηc_le, sc, hcuts⟩ :=
    prof_regularity_cuts_with_margin d hd ε hε (ξ / 2) (by positivity) K hK
  have hηc4 : ηc ≤ ξ / 4 := hηc_le.trans (by linarith)
  refine ⟨θc, hθc, ηc, hηc, hηc4, ξ / 4, by positivity, sc, ?_⟩
  intro P pl s ρ t hρ hpool hs j hj b hb hT α hα g hg
  classical
  let captured (X : Piece d) : Finset (Pt d) := X.pts.filter (fun p =>
    g (α p) ∉ (α p).ideal ∧ MvPolynomial.eval (toC p) (g (α p)) = 0)
  let allCaptured := (poolPts pl).filter (fun p =>
    g (α p) ∉ (α p).ideal ∧ MvPolynomial.eval (toC p) (g (α p)) = 0)
  have hρhalf : ρ ≤ (ξ / 2) / 2 := by linarith
  have hb2 : OnPlateau t j (2 * (ξ / 2)) b := by
    have h2 : 2 * (ξ / 2) = ξ := by ring
    rwa [h2]
  have hplateauX (X : Piece d) (hX : X ∈ pl) :
      OnPlateau X.path.time j (ξ / 2) b := by
    apply aux1066_dprofiles2_close_plateau t X.path.time j (ξ / 2) b ρ
      (fun i => by simpa [abs_sub_comm] using hpool.close X hX i) hρhalf hb2
  have hcapturedBound (X : Piece d) (hX : X ∈ pl) :
      ((captured X).card : ℝ) ≤ ε * (X.pts.card : ℝ) := by
    have hpiece := hpool.pieces X hX
    have hwidth := hpool.width X hX
    have htestX : 1 ≤ testDeg (cfgB P) X.width b := by simpa [hwidth] using hT
    have hdegreeX : ∀ Z, ((g Z).totalDegree : ℝ) ≤
        K * testDeg (cfgB P) X.width b := by
      intro Z
      simpa [hwidth] using hg Z
    have hcutsBound := hcuts P X hpiece (by simpa [hwidth] using hs) j hj b
      (hplateauX X hX) htestX g hdegreeX
    have hsub : captured X ⊆ X.pts.filter (fun p =>
        ∃ Z ∈ X.path.localCarriers j (toC p),
          g Z ∉ Z.ideal ∧ MvPolynomial.eval (toC p) (g Z) = 0) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpX, hgood⟩
      rcases hα X hX p hpX with ⟨hcarrier, hpoint⟩
      exact Finset.mem_filter.mpr ⟨hpX, α p, ⟨hcarrier, hpoint⟩, hgood⟩
    have hcardNat := Finset.card_le_card hsub
    have hcardReal : ((captured X).card : ℝ) ≤
        ((X.pts.filter (fun p => ∃ Z ∈ X.path.localCarriers j (toC p),
          g Z ∉ Z.ideal ∧ MvPolynomial.eval (toC p) (g Z) = 0)).card : ℝ) := by
      exact_mod_cast hcardNat
    exact hcardReal.trans hcutsBound
  have hsub : allCaptured ⊆ pl.biUnion captured := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpPool, hgood⟩
    rcases Finset.mem_biUnion.mp hpPool with ⟨X, hX, hpX⟩
    exact Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_filter.mpr ⟨hpX, hgood⟩⟩
  have hcardNat : allCaptured.card ≤ ∑ X ∈ pl, (captured X).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum : (∑ X ∈ pl, ((captured X).card : ℝ)) ≤
      ε * ∑ X ∈ pl, (X.pts.card : ℝ) := by
    calc
      _ ≤ ∑ X ∈ pl, ε * (X.pts.card : ℝ) := Finset.sum_le_sum (by
        intro X hX
        exact hcapturedBound X hX)
      _ = _ := by rw [Finset.mul_sum]
  have hcardPool : ((poolPts pl).card : ℝ) = ∑ X ∈ pl, (X.pts.card : ℝ) := by
    change ((pl.biUnion Piece.pts).card : ℝ) = _
    rw [Finset.card_biUnion hpool.disjoint]
    norm_cast
  calc
    (allCaptured.card : ℝ) ≤ ∑ X ∈ pl, ((captured X).card : ℝ) := by exact_mod_cast hcardNat
    _ ≤ ε * ∑ X ∈ pl, (X.pts.card : ℝ) := hsum
    _ = ε * (poolPts pl).card := by rw [hcardPool]
theorem prof_product_testing_with_margin (d : ℕ) (hd : 3 ≤ d) :
    ∀ θ > 0, ∀ ξ > 0, ∀ K ≥ 1, ∃ θ₁ > 0, ∃ η > 0, η ≤ ξ / 4 ∧ ∃ ρ₀ > 0, ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (plx ply : Finset (Piece d)) (s ρ : ℝ) (t : Fin d → ℝ),
        ρ ≤ ρ₀ → PoolGood P θ₁ η 1 ρ plx s t → PoolGood P θ₁ η 1 ρ ply s t →
        s₁ ≤ s → ∀ j : ℕ, j < d → ∀ b : ℝ, OnPlateau t j ξ b →
          1 ≤ testDeg (cfgB P) s b →
          ∀ αx αy : Pt d → AffineVariety d, CarrierAssignment plx j αx →
            CarrierAssignment ply j αy →
          ∀ F : PairPoly d, (F.totalDegree : ℝ) ≤ K * testDeg (cfgB P) s b →
          (((poolPts plx ×ˢ poolPts ply).filter (fun pq =>
                MvPolynomial.eval (pairPt (toC pq.1) (toC pq.2)) F = 0 ∧
                ¬ VanishesOnProduct F (αx pq.1) (αy pq.2))).card : ℝ) ≤
              θ * (poolPts plx).card * (poolPts ply).card := by
  intro θ hθ ξ hξ K hK
  obtain ⟨θc, hθc, ηc, hηc, hηc4, ρ₀, hρ₀, s₁, hcuts⟩ :=
    dprofiles2_pool_cut_count_with_margin d hd (θ / 2) (by positivity) ξ hξ K hK
  refine ⟨θc, hθc, ηc, hηc, hηc4, ρ₀, hρ₀, s₁, ?_⟩
  intro P plx ply s ρ t hρ hpoolX hpoolY hs j hj b hb hT αx αy hαx hαy F hF
  classical
  by_cases hxempty : plx = ∅
  · simp [poolPts, hxempty]
  by_cases hyempty : ply = ∅
  · simp [poolPts, hyempty]
  let Sx := poolPts plx
  let Sy := poolPts ply
  let bad := (Sx ×ˢ Sy).filter (fun pq =>
    MvPolynomial.eval (pairPt (toC pq.1) (toC pq.2)) F = 0 ∧
      ¬ VanishesOnProduct F (αx pq.1) (αy pq.2))
  let badX := (Sx ×ˢ Sy).filter (fun pq =>
    MvPolynomial.eval (pairPt (toC pq.1) (toC pq.2)) F = 0 ∧
      aux1066_dprofiles2PairSourceSlice F (toC pq.1) ∉ (αy pq.2).ideal)
  let badY := (Sx ×ˢ Sy).filter (fun pq =>
    MvPolynomial.eval (pairPt (toC pq.1) (toC pq.2)) F = 0 ∧
      aux1066_dprofiles2PairSourceSlice F (toC pq.1) ∈ (αy pq.2).ideal ∧
      ¬ VanishesOnProduct F (αx pq.1) (αy pq.2))
  have hbadSubset : bad ⊆ badX ∪ badY := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hpqProd, ⟨heval, hnonvan⟩⟩
    by_cases hmem : aux1066_dprofiles2PairSourceSlice F (toC pq.1) ∈ (αy pq.2).ideal
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hpqProd, heval, hmem, hnonvan⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨hpqProd, heval, hmem⟩))
  have hbadXsubset : badX ⊆ Sx ×ˢ Sy := Finset.filter_subset _ _
  have hbadYsubset : badY ⊆ Sx ×ˢ Sy := Finset.filter_subset _ _
  have hbadXfiber (p : Pt d) (hp : p ∈ Sx) :
      ((Sy.filter (fun q => (p, q) ∈ badX)).card : ℝ) ≤
        (θ / 2) * (Sy.card : ℝ) := by
    have hdegree (Z : AffineVariety d) :
        ((aux1066_dprofiles2PairSourceSlice F (toC p)).totalDegree : ℝ) ≤
          K * testDeg (cfgB P) s b := by
      have hdegSlice :
          (aux1066_dprofiles2PairSourceSlice F (toC p)).totalDegree ≤ F.totalDegree :=
        aux1066_dprofiles2PairSourceSlice_degree F (toC p)
      have hdegReal :
          ((aux1066_dprofiles2PairSourceSlice F (toC p)).totalDegree : ℝ) ≤
            (F.totalDegree : ℝ) := by exact_mod_cast hdegSlice
      exact hdegReal.trans hF
    have hpoolBound := hcuts P ply s ρ t hρ hpoolY hs j hj b hb hT αy hαy
      (fun _ => aux1066_dprofiles2PairSourceSlice F (toC p)) hdegree
    have hfiberSet : Sy.filter (fun q => (p, q) ∈ badX) =
        (poolPts ply).filter (fun q =>
          aux1066_dprofiles2PairSourceSlice F (toC p) ∉ (αy q).ideal ∧
          MvPolynomial.eval (toC q) (aux1066_dprofiles2PairSourceSlice F (toC p)) = 0) := by
      ext q
      simp [badX, Sy, hp, aux1066_dprofiles2PairSourceSlice_eval, and_comm, and_left_comm, and_assoc]
    rw [hfiberSet]
    exact hpoolBound
  have hbadXbound := aux1066_dprofiles2_cardPairsBoundFst Sx Sy badX hbadXsubset
    (θ / 2) hbadXfiber
  have hbadYfiber (q : Pt d) (hq : q ∈ Sy) :
      ((Sx.filter (fun p => (p, q) ∈ badY)).card : ℝ) ≤
        (θ / 2) * (Sx.card : ℝ) := by
    let hqSlice : AffineVariety d → Poly d := fun Z =>
      if hz : ∃ y : Point d, y ∈ αy q ∧ aux1066_dprofiles2PairTargetSlice F y ∉ Z.ideal then
        aux1066_dprofiles2PairTargetSlice F (Classical.choose hz)
      else 0
    have hdegree (Z : AffineVariety d) :
        ((hqSlice Z).totalDegree : ℝ) ≤ K * testDeg (cfgB P) s b := by
      dsimp [hqSlice]
      split_ifs with hz
      · have hdegSlice : (aux1066_dprofiles2PairTargetSlice F (Classical.choose hz)).totalDegree ≤
            F.totalDegree := aux1066_dprofiles2PairTargetSlice_degree F (Classical.choose hz)
        have hdegReal :
            ((aux1066_dprofiles2PairTargetSlice F (Classical.choose hz)).totalDegree : ℝ) ≤
              (F.totalDegree : ℝ) := by exact_mod_cast hdegSlice
        exact hdegReal.trans hF
      · simpa using mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hK)
          (le_trans (by norm_num : (0 : ℝ) ≤ 1) hT)
    have hpoolBound := hcuts P plx s ρ t hρ hpoolX hs j hj b hb hT αx hαx hqSlice hdegree
    have hcapSubset : Sx.filter (fun p => (p, q) ∈ badY) ⊆
        (Sx.filter (fun p => hqSlice (αx p) ∉ (αx p).ideal ∧
          MvPolynomial.eval (toC p) (hqSlice (αx p)) = 0)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpX, hpBad⟩
      rcases Finset.mem_filter.mp hpBad with ⟨hpProd, ⟨heval, hsliceMem, hnonvan⟩⟩
      have hprodWitness : ∃ x' ∈ αx p, ∃ y' ∈ αy q,
          MvPolynomial.eval (pairPt x' y') F ≠ 0 := by
        by_contra hn
        apply hnonvan
        intro x' hx' y' hy'
        by_contra hzero
        exact hn ⟨x', hx', y', hy', hzero⟩
      rcases hprodWitness with ⟨x', hx', y', hy', hne⟩
      have hnotmem : aux1066_dprofiles2PairTargetSlice F y' ∉ (αx p).ideal := by
        intro hmem
        have hmem' := hmem
        rw [← AffineVariety.vanishingIdeal_points] at hmem'
        have heval' := MvPolynomial.mem_vanishingIdeal_iff.mp hmem' x' hx'
        change MvPolynomial.eval x' (aux1066_dprofiles2PairTargetSlice F y') = 0 at heval'
        rw [aux1066_dprofiles2PairTargetSlice_eval] at heval'
        exact hne heval'
      have hex : ∃ y : Point d, y ∈ αy q ∧
          aux1066_dprofiles2PairTargetSlice F y ∉ (αx p).ideal := ⟨y', hy', hnotmem⟩
      have hspec := Classical.choose_spec hex
      have hproper : hqSlice (αx p) ∉ (αx p).ideal := by
        simp [hqSlice, hex, hspec.2]
      have hvan : MvPolynomial.eval (Classical.choose hex)
          (aux1066_dprofiles2PairSourceSlice F (toC p)) = 0 := by
        have hmem' : aux1066_dprofiles2PairSourceSlice F (toC p) ∈
            MvPolynomial.vanishingIdeal ℂ (αy q).points := by
          have hmem'' := hsliceMem
          rw [← AffineVariety.vanishingIdeal_points] at hmem''
          exact hmem''
        exact MvPolynomial.mem_vanishingIdeal_iff.mp hmem'
          (Classical.choose hex) hspec.1
      have hevalhq : MvPolynomial.eval (toC p) (hqSlice (αx p)) = 0 := by
        calc
          _ = MvPolynomial.eval (toC p) (aux1066_dprofiles2PairTargetSlice F
              (Classical.choose hex)) := by simp [hqSlice, hex]
          _ = MvPolynomial.eval (pairPt (toC p) (Classical.choose hex)) F :=
              aux1066_dprofiles2PairTargetSlice_eval F (toC p) (Classical.choose hex)
          _ = MvPolynomial.eval (Classical.choose hex)
              (aux1066_dprofiles2PairSourceSlice F (toC p)) :=
                (aux1066_dprofiles2PairSourceSlice_eval F (toC p) (Classical.choose hex)).symm
          _ = 0 := hvan
      exact Finset.mem_filter.mpr ⟨hpX, hproper, hevalhq⟩
    have hcardNat := Finset.card_le_card hcapSubset
    have hcardReal :
        ((Sx.filter (fun p => (p, q) ∈ badY)).card : ℝ) ≤
          ((Sx.filter (fun p => hqSlice (αx p) ∉ (αx p).ideal ∧
            MvPolynomial.eval (toC p) (hqSlice (αx p)) = 0)).card : ℝ) := by
      exact_mod_cast hcardNat
    exact hcardReal.trans hpoolBound
  have hbadYbound := aux1066_dprofiles2_cardPairsBoundSnd Sx Sy badY hbadYsubset
    (θ / 2) hbadYfiber
  have hbadBound : (bad.card : ℝ) ≤ θ * (Sx.card : ℝ) * (Sy.card : ℝ) := by
    calc
      (bad.card : ℝ) ≤ ((badX ∪ badY).card : ℝ) := by exact_mod_cast Finset.card_le_card hbadSubset
      _ ≤ (badX.card : ℝ) + (badY.card : ℝ) := by
        exact_mod_cast (Finset.card_union_le badX badY)
      _ ≤ (θ / 2) * (Sx.card : ℝ) * (Sy.card : ℝ) +
          (θ / 2) * (Sy.card : ℝ) * (Sx.card : ℝ) := add_le_add hbadXbound hbadYbound
      _ = θ * (Sx.card : ℝ) * (Sy.card : ℝ) := by ring
  simpa [bad, Sx, Sy] using hbadBound
theorem prof_product_testing_labels_with_margin (d : ℕ) (hd : 3 ≤ d) :
    ∀ θ > 0, ∀ ξ > 0, ∀ K ≥ 1, ∃ θ₁ > 0, ∃ η > 0, η ≤ ξ / 4 ∧ ∃ ρ₀ > 0, ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (plx ply : Finset (Piece d)) (s ρ : ℝ) (t : Fin d → ℝ),
        ρ ≤ ρ₀ → PoolGood P θ₁ η 1 ρ plx s t → PoolGood P θ₁ η 1 ρ ply s t →
        s₁ ≤ s → ∀ j : ℕ, j < d → ∀ b : ℝ, OnPlateau t j ξ b →
          1 ≤ testDeg (cfgB P) s b →
          ∀ αx αy : Pt d → AffineVariety d, CarrierAssignment plx j αx →
            CarrierAssignment ply j αy →
          ∀ (i₀ : Fin d) (𝒢 : Set (PairPoly d)),
            (∀ G ∈ 𝒢, (G.totalDegree : ℝ) ≤ K * testDeg (cfgB P) s b) →
          ∀ Γ ⊆ poolPts plx ×ˢ poolPts ply,
            (∀ pq ∈ Γ, (toC pq.2 - toC pq.1) i₀ ≠ 0 ∧
              ∀ G ∈ 𝒢, MvPolynomial.eval (labelPt i₀ (toC pq.1) (toC pq.2)) G = 0) →
            ((Γ.filter (fun pq => ∃ G ∈ 𝒢, ∃ x ∈ αx pq.1, ∃ y ∈ αy pq.2,
                (y - x) i₀ ≠ 0 ∧ MvPolynomial.eval (labelPt i₀ x y) G ≠ 0)).card : ℝ) ≤
              θ * (poolPts plx).card * (poolPts ply).card := by
  intro θ hθ ξ hξ K hK
  have h2K : 1 ≤ 2 * K := by nlinarith
  obtain ⟨θ₁, hθ₁, η, hη, hη4, ρ₀, hρ₀, s₁, hproduct⟩ :=
    prof_product_testing_with_margin d hd θ hθ ξ hξ (2 * K) h2K
  refine ⟨θ₁, hθ₁, η, hη, hη4, ρ₀, hρ₀, s₁, ?_⟩
  intro P plx ply s ρ t hρ hpoolX hpoolY hs j hj b hb hT αx αy hαx hαy i₀ 𝒢 hdegree Γ hΓsub hgraph
  classical
  let R : ℝ := K * testDeg (cfgB P) s b
  let N : ℕ := ⌊R⌋₊
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  have hT0 : 0 ≤ testDeg (cfgB P) s b := le_trans (by norm_num) hT
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by
    dsimp [R]
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hT)]
  have hNreal : (N : ℝ) ≤ R := by exact Nat.floor_le hR0
  have hGdegreeNat (G : PairPoly d) (hG : G ∈ 𝒢) : G.totalDegree ≤ N := by
    apply (Nat.le_floor_iff hR0).2
    simpa [R] using hdegree G hG
  let bad : Finset (Pt d × Pt d) := Γ.filter (fun pq =>
    ∃ G ∈ 𝒢, ∃ x ∈ αx pq.1, ∃ y ∈ αy pq.2,
      (y - x) i₀ ≠ 0 ∧ MvPolynomial.eval (labelPt i₀ x y) G ≠ 0)
  have hwitExists (q : {pq : Pt d × Pt d // pq ∈ bad}) :
      ∃ w : PairPoly d × (Point d × Point d),
        w.1 ∈ 𝒢 ∧ w.2.1 ∈ αx q.val.1 ∧ w.2.2 ∈ αy q.val.2 ∧
          (w.2.2 - w.2.1) i₀ ≠ 0 ∧
          MvPolynomial.eval (labelPt i₀ w.2.1 w.2.2) w.1 ≠ 0 := by
    rcases Finset.mem_filter.mp q.property with ⟨_, hbad⟩
    rcases hbad with ⟨G, hG, x, hx, y, hy, hchart, hne⟩
    exact ⟨(G, (x, y)), hG, hx, hy, hchart, hne⟩
  let witness : {pq : Pt d × Pt d // pq ∈ bad} → PairPoly d × (Point d × Point d) :=
    fun q => Classical.choose (hwitExists q)
  have hwitnessSpec (q : {pq : Pt d × Pt d // pq ∈ bad}) :=
      Classical.choose_spec (hwitExists q)
  let v : {pq : Pt d × Pt d // pq ∈ bad} → {pq : Pt d × Pt d // pq ∈ bad} → ℂ :=
    fun q r => MvPolynomial.eval (labelPt i₀ (witness r).2.1 (witness r).2.2) (witness q).1
  have hdiag : ∀ q ∈ bad.attach, v q q ≠ 0 := by
    intro q hq
    exact (hwitnessSpec q).2.2.2.2
  obtain ⟨coeff, hcoeff⟩ := aux1066_dprofiles2_exists_generic_coefficients bad.attach v hdiag
  let H : PairPoly d :=
    ∑ q ∈ bad.attach, MvPolynomial.C (coeff q) * (witness q).1
  have hHdegree : H.totalDegree ≤ N := by
    unfold H
    apply MvPolynomial.totalDegree_finsetSum_le
    intro q hq
    calc
      _ ≤ (MvPolynomial.C (coeff q)).totalDegree + (witness q).1.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ N := by
        simpa using hGdegreeNat (witness q).1 (hwitnessSpec q).1
  let F : PairPoly d := aux1066_dprofiles2LabelClear i₀ N H
  have hFdegreeNat : F.totalDegree ≤ 2 * N := by
    simpa [F] using aux1066_dprofiles2LabelClear_degree i₀ N H hHdegree
  have hFdegree : (F.totalDegree : ℝ) ≤ (2 * K) * testDeg (cfgB P) s b := by
    calc
      _ ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hFdegreeNat
      _ = (2 : ℝ) * (N : ℝ) := by norm_num
      _ ≤ (2 : ℝ) * R := mul_le_mul_of_nonneg_left hNreal (by norm_num)
      _ = (2 * K) * testDeg (cfgB P) s b := by dsimp [R]; ring
  have hHzero (pq : Pt d × Pt d) (hpq : pq ∈ Γ) :
      MvPolynomial.eval (labelPt i₀ (toC pq.1) (toC pq.2)) H = 0 := by
    change MvPolynomial.eval (labelPt i₀ (toC pq.1) (toC pq.2))
      (∑ q ∈ bad.attach, MvPolynomial.C (coeff q) * (witness q).1) = 0
    rw [MvPolynomial.eval_sum]
    apply Finset.sum_eq_zero
    intro q hq
    have hGzero := (hgraph pq hpq).2 (witness q).1 (hwitnessSpec q).1
    simp [hGzero]
  have hHnonzero (q : {pq : Pt d × Pt d // pq ∈ bad}) :
      MvPolynomial.eval (labelPt i₀ (witness q).2.1 (witness q).2.2) H ≠ 0 := by
    have heval : MvPolynomial.eval (labelPt i₀ (witness q).2.1 (witness q).2.2) H =
        ∑ r ∈ bad.attach, coeff r * v r q := by
      simp [H, v]
    rw [heval]
    exact hcoeff q (Finset.mem_attach _ _)
  let tested : Finset (Pt d × Pt d) := (poolPts plx ×ˢ poolPts ply).filter (fun pq =>
    MvPolynomial.eval (pairPt (toC pq.1) (toC pq.2)) F = 0 ∧
      ¬ VanishesOnProduct F (αx pq.1) (αy pq.2))
  have hFsample (q : {pq : Pt d × Pt d // pq ∈ bad}) (hqΓ : q.val ∈ Γ) :
      MvPolynomial.eval (pairPt (toC q.val.1) (toC q.val.2)) F = 0 := by
    have hchart := (hgraph q.val hqΓ).1
    change MvPolynomial.eval (pairPt (toC q.val.1) (toC q.val.2))
      (aux1066_dprofiles2LabelClear i₀ N H) = 0
    rw [aux1066_dprofiles2LabelClear_eval i₀ N H hHdegree
      (toC q.val.1) (toC q.val.2) hchart, hHzero q.val hqΓ]
    simp
  have hFnonzero (q : {pq : Pt d × Pt d // pq ∈ bad}) :
      MvPolynomial.eval (pairPt (witness q).2.1 (witness q).2.2) F ≠ 0 := by
    have hchart := (hwitnessSpec q).2.2.2.1
    change MvPolynomial.eval (pairPt (witness q).2.1 (witness q).2.2)
      (aux1066_dprofiles2LabelClear i₀ N H) ≠ 0
    rw [aux1066_dprofiles2LabelClear_eval i₀ N H hHdegree
      (witness q).2.1 (witness q).2.2 hchart]
    exact mul_ne_zero (pow_ne_zero _ hchart) (hHnonzero q)
  have hFnotVanish (q : {pq : Pt d × Pt d // pq ∈ bad}) :
      ¬ VanishesOnProduct F (αx q.val.1) (αy q.val.2) := by
    intro hvan
    rcases hwitnessSpec q with ⟨_, hx, hy, _, _⟩
    exact hFnonzero q (hvan (witness q).2.1 hx (witness q).2.2 hy)
  have hbadSubset : bad ⊆ tested := by
    intro pq hpq
    let q : {pq : Pt d × Pt d // pq ∈ bad} := ⟨pq, hpq⟩
    have hqΓ : pq ∈ Γ := (Finset.mem_filter.mp hpq).1
    exact Finset.mem_filter.mpr ⟨hΓsub hqΓ, hFsample q hqΓ, hFnotVanish q⟩
  have htested := hproduct P plx ply s ρ t hρ hpoolX hpoolY hs j hj b hb hT
    αx αy hαx hαy F hFdegree
  have hcardNat := Finset.card_le_card hbadSubset
  have hcardReal : (bad.card : ℝ) ≤ (tested.card : ℝ) := by exact_mod_cast hcardNat
  have hfinal : (bad.card : ℝ) ≤ θ * (poolPts plx).card * (poolPts ply).card :=
    hcardReal.trans htested
  simpa [bad] using hfinal
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackE.MOLiftAux
noncomputable section
namespace DistinctDistances.SparseCones.MOLiftAux
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem projectiveSubvariety_of_points_subset
    (W V : ProjectiveVariety d) (h : W.points ⊆ V.points) :
    W.Subvariety V := by
  have hrep : ProjectiveVariety.nonzeroRepresentatives W.points ⊆
      ProjectiveVariety.nonzeroRepresentatives V.points := by
    intro v hv
    obtain ⟨hv0, hmem⟩ := hv
    exact ⟨hv0, h hmem⟩
  have hvan : MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives V.points) ≤
      MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives W.points) :=
    MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hrep
  have hW : MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives W.points) = W.ideal :=
    ProjectiveVariety.vanishingIdeal_points W
  have hV : MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives V.points) = V.ideal :=
    ProjectiveVariety.vanishingIdeal_points V
  rw [hV, hW] at hvan
  exact hvan
theorem affine_singleton_dimension_zero (C : AffineVariety d) (x : Point d)
    (hpts : C.points = {x}) : C.dimension = 0 := by
  have Hideal : C.ideal = pointIdeal x := by
    have h1 : C.ideal = MvPolynomial.vanishingIdeal ℂ C.points := by
      rw [AffineVariety.vanishingIdeal_points]
    rw [h1, hpts]
    rfl
  have hdim : OAI.QuarticPowerFree.affineDimension C.ideal = 0 := by
    rw [Hideal]
    exact TrackA.pointIdeal_affineDimension_zero x
  exact hdim
theorem exists_coord_ne_of_ne {x1 x2 : Point d} (hne : x1 ≠ x2) :
    ∃ i : Fin d, x1 i ≠ x2 i := by
  by_contra hcon
  push Not at hcon
  apply hne
  funext i
  exact hcon i
theorem affine_finite_not_prime_of_two_points (C : AffineVariety d)
    (x1 x2 : Point d) (h1 : x1 ∈ C.points) (h2 : x2 ∈ C.points) (hne : x1 ≠ x2)
    (hfin : C.points.Finite) : ¬ C.IsIrreducible := by
  classical
  intro hirr
  obtain ⟨i0, hi0⟩ := exists_coord_ne_of_ne (d := d) hne
  let f1 : Poly d := MvPolynomial.X i0 - MvPolynomial.C (x1 i0)
  have hf1x1 : MvPolynomial.aeval x1 f1 = 0 := by simp [f1]
  have hf1x2 : MvPolynomial.aeval x2 f1 ≠ 0 := by
    simp only [f1, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    exact sub_ne_zero.mpr (Ne.symm hi0)
  have hcoord : ∀ y : Point d, y ∈ C.points → y ≠ x1 → ∃ j : Fin d, y j ≠ x1 j := by
    intro y _ hy
    exact exists_coord_ne_of_ne hy
  choose j hj using hcoord
  let S := hfin.toFinset.filter (fun y => y ≠ x1)
  have hS : ∀ y ∈ S, y ∈ C.points ∧ y ≠ x1 := by
    intro y hy
    have hmem : y ∈ hfin.toFinset := Finset.mem_of_mem_filter y hy
    have hne' : y ≠ x1 := (Finset.mem_filter.mp hy).2
    exact ⟨hfin.mem_toFinset.mp hmem, hne'⟩
  let g : Point d → Poly d := fun y =>
    if hy : y ∈ S then
      MvPolynomial.X (j y (hS y hy).1 (hS y hy).2) -
        MvPolynomial.C (y (j y (hS y hy).1 (hS y hy).2))
    else 1
  have hg_zero : ∀ y ∈ S, MvPolynomial.aeval y (g y) = 0 := by
    intro y hy
    have heq : g y =
        MvPolynomial.X (j y (hS y hy).1 (hS y hy).2) -
          MvPolynomial.C (y (j y (hS y hy).1 (hS y hy).2)) := by
      simp only [g, dif_pos hy]
    rw [heq]
    simp
  have hg_ne : ∀ y ∈ S, MvPolynomial.aeval x1 (g y) ≠ 0 := by
    intro y hy
    have heq : g y =
        MvPolynomial.X (j y (hS y hy).1 (hS y hy).2) -
          MvPolynomial.C (y (j y (hS y hy).1 (hS y hy).2)) := by
      simp only [g, dif_pos hy]
    rw [heq]
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    exact sub_ne_zero.mpr (Ne.symm (hj y (hS y hy).1 (hS y hy).2))
  let f2 : Poly d := ∏ y ∈ S, g y
  have hf2_zero : ∀ y ∈ S, MvPolynomial.aeval y f2 = 0 := by
    intro y hy
    have hprod : MvPolynomial.aeval y f2 = ∏ w ∈ S, MvPolynomial.aeval y (g w) := by
      simp [f2, map_prod]
    rw [hprod]
    exact Finset.prod_eq_zero hy (hg_zero y hy)
  have hf2_ne : MvPolynomial.aeval x1 f2 ≠ 0 := by
    have hprod : MvPolynomial.aeval x1 f2 = ∏ w ∈ S, MvPolynomial.aeval x1 (g w) := by
      simp [f2, map_prod]
    rw [hprod, Finset.prod_ne_zero_iff]
    intro y hy
    exact hg_ne y hy
  have hprod_mem : f1 * f2 ∈ C.ideal := by
    rw [← AffineVariety.vanishingIdeal_points C]
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    by_cases hzx1 : z = x1
    · rw [hzx1, map_mul, hf1x1, zero_mul]
    · have hzS : z ∈ S := by
        simp only [S, Finset.mem_filter]
        exact ⟨hfin.mem_toFinset.mpr hz, hzx1⟩
      rw [map_mul]
      exact mul_eq_zero_of_right _ (hf2_zero z hzS)
  have hf1_notmem : f1 ∉ C.ideal := by
    intro hmem
    have hz := MvPolynomial.mem_zeroLocus_iff.mp h2 f1 hmem
    exact hf1x2 hz
  have hf2_notmem : f2 ∉ C.ideal := by
    intro hmem
    have hz := MvPolynomial.mem_zeroLocus_iff.mp h1 f2 hmem
    exact hf2_ne hz
  exact (hirr.mem_or_mem hprod_mem).elim hf1_notmem hf2_notmem
theorem outer_projection_image_bounds_aux (p : Point d) (C : AffineVariety d)
    (γ : ProjectiveVariety d)
    (hC : C.IsIrreducible ∧ C.dimension = 1)
    (hγ : γ.IsIrreducible ∧ γ.dimension = 1)
    (hproj : (radialImage p C).points ⊆ γ.points)
    (r : ℕ) (hdeg : GenericallyFiniteRadialDegree p C r) :
    (radialImage p C).dimension = 1 ∧ (radialImage p C).degree ≤ γ.degree := by
  obtain ⟨hCirr, hCdim⟩ := hC
  obtain ⟨hγirr, hγdim⟩ := hγ
  have hx0 : ∃ x ∈ C.points, x ≠ p := TrackA.radial_actual_of_generic C p hdeg
  obtain ⟨x0, hx0C, hx0ne⟩ := hx0
  obtain ⟨_, g, D, hhom, hgnot, hfib⟩ := hdeg
  have hWirr : (radialImage p C).IsIrreducible :=
    radialImage_irreducible p C hCirr ⟨x0, hx0C, hx0ne⟩
  have hsub : (radialImage p C).Subvariety γ :=
    projectiveSubvariety_of_points_subset _ _ hproj
  have hWne : (radialImage p C).points.Nonempty := by
    refine ⟨_, ProjectiveVariety.subset_closure _ ⟨x0, hx0C, hx0ne, rfl⟩⟩
  have hγne : γ.points.Nonempty :=
    ProjectiveFamily.irreducible_points_nonempty γ hγirr
  have hdim_le : (radialImage p C).dimension ≤ 1 := by
    have hmono := DistinctDistances.MReqAux.projective_cone_dimension_mono
      γ (radialImage p C) hsub
    rw [ProjectiveVariety.dimension_cone _ hWne,
      ProjectiveVariety.dimension_cone _ hγne, hγdim] at hmono
    omega
  have hdim_ne0 : (radialImage p C).dimension ≠ 0 := by
    intro h0
    obtain ⟨pt, hpt⟩ :=
      DistinctDistances.Bridges.projective_zero_dim_singleton _ hWirr h0
    have hgne_eval : MvPolynomial.eval pt.rep g ≠ 0 := by
      by_contra hcon
      apply hgnot
      have hWideal : (radialImage p C).ideal =
          ProjectiveVariety.vanishingIdeal {pt} := by
        rw [← hpt, ProjectiveVariety.vanishingIdeal_points]
      rw [hWideal]
      show g ∈ MvPolynomial.vanishingIdeal ℂ
        (ProjectiveVariety.nonzeroRepresentatives {pt})
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro v hv
      obtain ⟨hv0, hmem⟩ := hv
      have hmem' : Projectivization.mk ℂ v hv0 = pt :=
        Set.mem_singleton_iff.mp hmem
      have hmem'' : Projectivization.mk ℂ v hv0 =
          Projectivization.mk ℂ pt.rep pt.rep_nonzero :=
        hmem'.trans (Projectivization.mk_rep pt).symm
      obtain ⟨c, hc⟩ :=
        (Projectivization.mk_eq_mk_iff' ℂ v pt.rep hv0 pt.rep_nonzero).mp hmem''
      have hsmul := DistinctDistances.Bridges.homogeneous_eval_smul g hhom c pt.rep
      have hc_eq : v = c • pt.rep := hc.symm
      simp only [MvPolynomial.aeval_eq_eval] at *
      rw [hc_eq, hsmul, hcon, mul_zero]
    have hgne : MvPolynomial.aeval pt.rep g ≠ 0 := by
      simpa [MvPolynomial.aeval_eq_eval] using hgne_eval
    have hptmem : pt ∈ (radialImage p C).points := by
      rw [hpt]; exact Set.mem_singleton pt
    obtain ⟨hfin, _⟩ := hfib pt hptmem hgne
    have hfiber_eq : radialFiber p C pt = {x | x ∈ C.points ∧ x ≠ p} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxc, hxne, _⟩ := hx
        exact ⟨hxc, hxne⟩
      · intro hx
        obtain ⟨hxc, hxne⟩ := hx
        refine ⟨hxc, hxne, ?_⟩
        have hmem : radialProjection p x hxne ∈ (radialImage p C).points :=
          ProjectiveVariety.subset_closure _ ⟨x, hxc, hxne, rfl⟩
        rw [hpt] at hmem
        exact Set.mem_singleton_iff.mp hmem
    have hCfin : C.points.Finite := by
      have hsub2 : C.points ⊆ radialFiber p C pt ∪ {p} := by
        intro x hxc
        by_cases hxne : x = p
        · exact Or.inr (Set.mem_singleton_iff.mpr hxne)
        · exact Or.inl (hfiber_eq ▸ ⟨hxc, hxne⟩)
      exact (hfin.union (Set.finite_singleton p)).subset hsub2
    by_cases hpC : p ∈ C.points
    · exact affine_finite_not_prime_of_two_points C p x0 hpC hx0C
        (Ne.symm hx0ne) hCfin hCirr
    · have hCeq : C.points = radialFiber p C pt := by
        ext x
        constructor
        · intro hxc
          have hxne : x ≠ p := fun heq => hpC (heq ▸ hxc)
          exact hfiber_eq ▸ ⟨hxc, hxne⟩
        · intro hxf
          exact (hfiber_eq ▸ hxf).1
      by_cases hsing : C.points = {x0}
      · have hdim0 : C.dimension = 0 := affine_singleton_dimension_zero C x0 hsing
        omega
      · have hex : ∃ x1 ∈ C.points, x1 ≠ x0 := by
          by_contra hcon
          push Not at hcon
          have hsub3 : C.points ⊆ {x0} := fun x hxc =>
            Set.mem_singleton_iff.mpr (hcon x hxc)
          have heq3 : C.points = {x0} :=
            Set.Subset.antisymm hsub3 (Set.singleton_subset_iff.mpr hx0C)
          exact hsing heq3
        obtain ⟨x1, hx1C, hx1ne⟩ := hex
        exact affine_finite_not_prime_of_two_points C x0 x1 hx0C hx1C
          (Ne.symm hx1ne) hCfin hCirr
  have hdim_eq : (radialImage p C).dimension = 1 := by omega
  have hcone_eq : (radialImage p C).affineCone.dimension =
      γ.affineCone.dimension := by
    rw [ProjectiveVariety.dimension_cone _ hWne,
      ProjectiveVariety.dimension_cone _ hγne, hdim_eq, hγdim]
  have hideal_eq : (radialImage p C).ideal = γ.ideal := by
    have heq := DistinctDistances.MReqAux.projective_ideal_eq_of_cone_dim_eq
      γ (radialImage p C) hγirr hWirr hsub hcone_eq
    exact heq.symm
  have heq : radialImage p C = γ := ProjectiveVariety.ext hideal_eq
  exact ⟨hdim_eq, heq ▸ le_rfl⟩
def chartHomogenizeExponent (D : ℕ) (i₀ : Fin d) (s : Fin d →₀ ℕ) : Fin d →₀ ℕ :=
  s + Finsupp.single i₀ (D - s.degree)
theorem chartHomogenizeExponent_degree (D : ℕ) (i₀ : Fin d) (s : Fin d →₀ ℕ)
    (hD : s.degree ≤ D) : (chartHomogenizeExponent D i₀ s).degree = D := by
  have hadd : (s + Finsupp.single i₀ (D - s.degree)).degree =
      s.degree + (Finsupp.single i₀ (D - s.degree)).degree := map_add _ _ _
  have hsingle : (Finsupp.single i₀ (D - s.degree) : Fin d →₀ ℕ).degree =
      D - s.degree := Finsupp.degree_single _ _
  simp only [chartHomogenizeExponent, hadd, hsingle]
  omega
def chartHomogenize (H : Poly d) (i₀ : Fin d) : Poly d :=
  ∑ s ∈ H.support, MvPolynomial.monomial (chartHomogenizeExponent H.totalDegree i₀ s) (H.coeff s)
theorem chartHomogenize_homogeneous (H : Poly d) (i₀ : Fin d) :
    (chartHomogenize H i₀).IsHomogeneous H.totalDegree := by
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  apply MvPolynomial.isHomogeneous_monomial
  exact chartHomogenizeExponent_degree H.totalDegree i₀ s (MvPolynomial.le_totalDegree hs)
theorem chartHomogenizeExponent_prod (w : Point d) (i₀ : Fin d)
    (s : Fin d →₀ ℕ) (D : ℕ) :
    (chartHomogenizeExponent D i₀ s).prod (fun i e => w i ^ e) =
      s.prod (fun i e => w i ^ e) * w i₀ ^ (D - s.degree) := by
  classical
  simp only [chartHomogenizeExponent]
  have hsplit : (s + Finsupp.single i₀ (D - s.degree)).prod (fun i e => w i ^ e) =
      s.prod (fun i e => w i ^ e) *
        (Finsupp.single i₀ (D - s.degree)).prod (fun i e => w i ^ e) := by
    apply Finsupp.prod_add_index
    · intro a _
      exact pow_zero _
    · intro a _ b1 b2
      exact pow_add _ _ _
  rw [hsplit]
  have hsingle : (Finsupp.single i₀ (D - s.degree)).prod (fun i e => w i ^ e) =
      w i₀ ^ (D - s.degree) :=
    Finsupp.prod_single_index (pow_zero _)
  rw [hsingle]
theorem smul_monomial_prod (w : Point d) (s : Fin d →₀ ℕ) (c : ℂ) :
    s.prod (fun i e => ((c • w) i) ^ e) = c ^ s.degree * s.prod (fun i e => w i ^ e) := by
  classical
  have hpt : ∀ i : Fin d, ∀ e : ℕ, ((c • w) i) ^ e = c ^ e * w i ^ e := by
    intro i e
    simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  have hsplit : s.prod (fun i e => ((c • w) i) ^ e) =
      s.prod (fun i e => c ^ e) * s.prod (fun i e => w i ^ e) := by
    simp_rw [hpt]
    simp only [Finsupp.prod, Finset.prod_mul_distrib]
  rw [hsplit]
  congr 1
  simp only [Finsupp.prod, Finsupp.degree_apply]
  exact Finset.prod_pow_eq_pow_sum s.support (fun i => s i) c
theorem chart_pow_mul_inv_pow (w0 : ℂ) (hw0 : w0 ≠ 0) (D : ℕ) (e : ℕ) (hle : e ≤ D) :
    w0 ^ D * ((w0⁻¹) ^ e) = w0 ^ (D - e) := by
  have hDeq : D = e + (D - e) := (Nat.add_sub_cancel' hle).symm
  conv_lhs => rw [hDeq, pow_add]
  rw [mul_comm (w0 ^ e) (w0 ^ (D - e)), mul_assoc, ← mul_pow, mul_inv_cancel₀ hw0,
    one_pow, mul_one]
theorem chartHomogenize_eval (H : Poly d) (i₀ : Fin d) (w : Point d)
    (hw : w i₀ ≠ 0) :
    MvPolynomial.eval w (chartHomogenize H i₀) =
      w i₀ ^ H.totalDegree *
        MvPolynomial.eval ((w i₀)⁻¹ • w) H := by
  classical
  set D := H.totalDegree with hDdef
  have hHas : H = ∑ s ∈ H.support, MvPolynomial.monomial s (H.coeff s) :=
    MvPolynomial.as_sum H
  simp only [chartHomogenize, ← hDdef]
  rw [MvPolynomial.eval_sum]
  conv_rhs => rw [hHas, MvPolynomial.eval_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hle : s.degree ≤ D := by
    rw [hDdef]
    exact MvPolynomial.le_totalDegree hs
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    smul_monomial_prod w s (((w i₀))⁻¹),
    chartHomogenizeExponent_prod w i₀ s D]
  have hpc : (w i₀) ^ D * (((w i₀))⁻¹ ^ s.degree) = (w i₀) ^ (D - s.degree) :=
    chart_pow_mul_inv_pow (w i₀) hw D s.degree hle
  calc H.coeff s * (s.prod (fun i e => w i ^ e) * (w i₀) ^ (D - s.degree))
      = H.coeff s * s.prod (fun i e => w i ^ e) *
        ((w i₀) ^ D * ((w i₀))⁻¹ ^ s.degree) := by rw [← hpc]; ring
    _ = (w i₀) ^ D * (H.coeff s * (((w i₀))⁻¹ ^ s.degree * s.prod (fun i e => w i ^ e))) := by
        ring
theorem pairFixLeft_monomial_totalDegree_le (s : Fin d ⊕ Fin d →₀ ℕ) (c : ℂ)
    (p : Point d) :
    (TrackD.pairFixLeft (MvPolynomial.monomial s c) p).totalDegree ≤ s.degree := by
  classical
  simp only [TrackD.pairFixLeft]
  rw [MvPolynomial.aeval_monomial]
  have hC : (algebraMap ℂ (Poly d)) c = MvPolynomial.C c := by simp
  rw [hC]
  have hprod_le : (s.prod (fun i k =>
      (Sum.elim (fun j => MvPolynomial.C (p j)) MvPolynomial.X i) ^ k)).totalDegree ≤
      s.degree := by
    have heq : s.prod (fun i k =>
        (Sum.elim (fun j => MvPolynomial.C (p j)) MvPolynomial.X i) ^ k) =
        ∏ i ∈ s.support,
          (Sum.elim (fun j => MvPolynomial.C (p j)) MvPolynomial.X i) ^ (s i) := rfl
    rw [heq, Finsupp.degree_apply]
    apply le_trans (MvPolynomial.totalDegree_finsetProd s.support _)
    apply Finset.sum_le_sum
    intro i _
    cases i with
    | inl k =>
      simp only [Sum.elim_inl]
      calc ((MvPolynomial.C (p k) ^ s (Sum.inl k)) : Poly d).totalDegree
          ≤ s (Sum.inl k) * (MvPolynomial.C (p k)).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
        _ = s (Sum.inl k) * 0 := by rw [MvPolynomial.totalDegree_C]
        _ = 0 := Nat.mul_zero _
        _ ≤ s (Sum.inl k) := Nat.zero_le _
    | inr k =>
      simp only [Sum.elim_inr]
      calc ((MvPolynomial.X k ^ s (Sum.inr k)) : Poly d).totalDegree
          ≤ s (Sum.inr k) * (MvPolynomial.X k).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
        _ = s (Sum.inr k) * 1 := by rw [MvPolynomial.totalDegree_X]
        _ = s (Sum.inr k) := Nat.mul_one _
  calc (MvPolynomial.C c * s.prod (fun i k =>
        (Sum.elim (fun j => MvPolynomial.C (p j)) MvPolynomial.X i) ^ k)).totalDegree
      ≤ (MvPolynomial.C c).totalDegree + (s.prod (fun i k =>
        (Sum.elim (fun j => MvPolynomial.C (p j)) MvPolynomial.X i) ^ k)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = 0 + (s.prod (fun i k =>
        (Sum.elim (fun j => MvPolynomial.C (p j)) MvPolynomial.X i) ^ k)).totalDegree := by
        rw [MvPolynomial.totalDegree_C]
    _ = (s.prod (fun i k =>
        (Sum.elim (fun j => MvPolynomial.C (p j)) MvPolynomial.X i) ^ k)).totalDegree :=
        Nat.zero_add _
    _ ≤ s.degree := hprod_le
theorem pairFixLeft_totalDegree_le (G : TrackD.PairPoly d) (p : Point d) :
    (TrackD.pairFixLeft G p).totalDegree ≤ G.totalDegree := by
  classical
  by_cases hG : G = 0
  · simp [hG, TrackD.pairFixLeft]
  · have hAs : G = ∑ s ∈ G.support, MvPolynomial.monomial s (G.coeff s) :=
      MvPolynomial.as_sum G
    have hmap : TrackD.pairFixLeft G p =
        ∑ s ∈ G.support, TrackD.pairFixLeft (MvPolynomial.monomial s (G.coeff s)) p := by
      conv_lhs => rw [hAs]
      simp only [TrackD.pairFixLeft, MvPolynomial.aeval_sum]
    rw [hmap]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro s hs
    exact le_trans (pairFixLeft_monomial_totalDegree_le s (G.coeff s) p)
      (MvPolynomial.le_totalDegree hs)
theorem chartHomogenize_not_mem_of_witness (H : Poly d) (i₀ : Fin d)
    (γ : ProjectiveVariety d) (z : ProjectivePoint d)
    (hz : z ∈ γ.points) (hw : z.rep i₀ ≠ 0)
    (hH : MvPolynomial.eval (((z.rep i₀)⁻¹) • z.rep) H ≠ 0) :
    chartHomogenize H i₀ ∉ γ.ideal := by
  intro hmem
  have hvan : chartHomogenize H i₀ ∈ ProjectiveVariety.vanishingIdeal γ.points := by
    rw [ProjectiveVariety.vanishingIdeal_points]
    exact hmem
  have hrep : z.rep ∈ ProjectiveVariety.nonzeroRepresentatives γ.points := by
    refine ⟨z.rep_nonzero, ?_⟩
    have hmk : Projectivization.mk ℂ z.rep z.rep_nonzero = z :=
      Projectivization.mk_rep z
    rw [hmk]
    exact hz
  have hzero := (MvPolynomial.mem_vanishingIdeal_iff.mp hvan) z.rep hrep
  rw [MvPolynomial.aeval_eq_eval] at hzero
  have heval := chartHomogenize_eval H i₀ z.rep hw
  rw [heval] at hzero
  exact (mul_ne_zero (pow_ne_zero _ hw) hH) hzero
theorem badDirections_card_le_of_gamma_bounds
    (CfP : ProjectiveFamily.Family d) (E Bdeg : ℝ)
    (hB : 0 ≤ Bdeg)
    (hE : ((ProjectiveFamily.degree CfP : ℚ) : ℝ) ≤ E)
    (F : ProjectiveVariety d → Finset (ProjectivePoint d))
    (hF : ∀ γ ∈ CfP, ((F γ).card : ℝ) ≤ (((γ.degree : ℚ) : ℝ)) * Bdeg) :
    (((CfP.biUnion F).card : ℝ)) ≤ E * Bdeg := by
  classical
  calc (((CfP.biUnion F).card : ℝ))
      ≤ ∑ γ ∈ CfP, (((F γ).card : ℝ)) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ γ ∈ CfP, (((γ.degree : ℚ) : ℝ) * Bdeg) :=
        Finset.sum_le_sum hF
    _ = (∑ γ ∈ CfP, (((γ.degree : ℚ) : ℝ))) * Bdeg := by
        rw [Finset.sum_mul]
    _ ≤ E * Bdeg := by
        have hsum : (∑ γ ∈ CfP, (((γ.degree : ℚ) : ℝ))) =
            (((ProjectiveFamily.degree CfP : ℚ) : ℝ)) := by
          simp [ProjectiveFamily.degree]
        rw [hsum]
        exact mul_le_mul_of_nonneg_right hE hB
theorem discard_row_bound_of_gamma_bounds
    (P T : Finset (RPoint d)) (p : RPoint d)
    (CfP : ProjectiveFamily.Family d) (E Bdeg cap : ℝ)
    (hcap : 0 ≤ cap) (hB : 0 ≤ Bdeg)
    (hE : ((ProjectiveFamily.degree CfP : ℚ) : ℝ) ≤ E)
    (F : ProjectiveVariety d → Finset (ProjectivePoint d))
    (hF : ∀ γ ∈ CfP, ((F γ).card : ℝ) ≤ (((γ.degree : ℚ) : ℝ)) * Bdeg)
    (hT : T ⊆ P)
    (hlight : ∀ q ∈ T, ((P.filter (· ∈ affineSpan ℝ {p, q})).card : ℝ) ≤ cap)
    (hcover : ∀ q ∈ T, ∃ h : cplx q ≠ cplx p,
      radialProjection (cplx p) (cplx q) h ∈ CfP.biUnion F) :
    ((T.card : ℝ)) ≤ cap * (E * Bdeg) := by
  classical
  have hUnion : (((CfP.biUnion F).card : ℝ)) ≤ E * Bdeg :=
    badDirections_card_le_of_gamma_bounds CfP E Bdeg hB hE F hF
  have hcount : ((T.card : ℝ)) ≤ cap * (((CfP.biUnion F).card : ℝ)) :=
    DistinctDistances.Reduction.card_partners_on_finite_directions_le
      P T p (CfP.biUnion F) cap hcap hT hlight hcover
  calc ((T.card : ℝ)) ≤ cap * (((CfP.biUnion F).card : ℝ)) := hcount
    _ ≤ cap * (E * Bdeg) := mul_le_mul_of_nonneg_left hUnion hcap
theorem discard_global_bound_of_row_sums
    (S : Finset (RPoint d)) (row : RPoint d → ℕ)
    (cap E Bdeg ρ' : ℝ)
    (hsmall : E * Bdeg * cap ≤ ρ' * ((S.card : ℝ)))
    (hrow : ∀ p ∈ S, (((row p : ℕ)) : ℝ) ≤ cap * (E * Bdeg)) :
    ((((∑ p ∈ S, row p : ℕ)) : ℝ)) ≤ ρ' * (((S.card : ℝ))) ^ 2 := by
  classical
  have hSnonneg : (0 : ℝ) ≤ ((S.card : ℝ)) := Nat.cast_nonneg _
  have hcast : ((((∑ p ∈ S, row p : ℕ)) : ℝ)) = ∑ p ∈ S, ((((row p : ℕ))) : ℝ) :=
    Nat.cast_sum S row
  rw [hcast]
  calc ∑ p ∈ S, ((((row p : ℕ))) : ℝ)
      ≤ ∑ _p ∈ S, (cap * (E * Bdeg)) := Finset.sum_le_sum hrow
    _ = (((S.card : ℝ))) * (cap * (E * Bdeg)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((S.card : ℝ))) * (E * Bdeg * cap) := by ring
    _ ≤ (((S.card : ℝ))) * (ρ' * (((S.card : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsmall hSnonneg
    _ = ρ' * (((S.card : ℝ))) ^ 2 := by ring
theorem homogenized_zero_of_rep_eq_of_vector_zero (H : Poly d) (i₀ : Fin d)
    (v : Point d) (hv0 : v ≠ 0) (z : ProjectivePoint d)
    (hmk : Projectivization.mk ℂ v hv0 = z)
    (hH : MvPolynomial.eval v (chartHomogenize H i₀) = 0) :
    MvPolynomial.eval z.rep (chartHomogenize H i₀) = 0 := by
  classical
  have hrep_eq : Projectivization.mk ℂ z.rep z.rep_nonzero = z :=
    Projectivization.mk_rep z
  have hmem : Projectivization.mk ℂ v hv0 =
      Projectivization.mk ℂ z.rep z.rep_nonzero := hmk.trans hrep_eq.symm
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff' ℂ v z.rep hv0 z.rep_nonzero).mp hmem
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    exact hv0 hc.symm
  have hsmul := DistinctDistances.Bridges.homogeneous_eval_smul
    (chartHomogenize H i₀) (chartHomogenize_homogeneous H i₀) c z.rep
  have hpow : c ^ H.totalDegree ≠ 0 := pow_ne_zero _ hc0
  have hzero : c ^ H.totalDegree * MvPolynomial.eval z.rep (chartHomogenize H i₀) = 0 := by
    rw [← hsmul, hc]
    exact hH
  rcases mul_eq_zero.mp hzero with h | h
  · exact absurd h hpow
  · exact h
theorem discard_pair_card_eq_fiber_sum
    (S : Finset (RPoint d)) (D : Finset (RPoint d × RPoint d))
    (hfirst : ∀ pq ∈ D, pq.1 ∈ S) :
    D.card = ∑ p ∈ S, (D.filter (fun pq => pq.1 = p)).card := by
  classical
  have hdisj : (S : Set (RPoint d)).PairwiseDisjoint
      (fun p => D.filter (fun pq : RPoint d × RPoint d => pq.1 = p)) := by
    intro p _ p' _ hne
    apply Finset.disjoint_left.mpr
    rintro pq hpq hpq'
    have h1 : pq.1 = p := (Finset.mem_filter.mp hpq).2
    have h2 : pq.1 = p' := (Finset.mem_filter.mp hpq').2
    exact hne (h1.symm.trans h2)
  have heq : D = S.biUnion (fun p => D.filter (fun pq : RPoint d × RPoint d => pq.1 = p)) := by
    apply Finset.Subset.antisymm
    · intro pq hpq
      exact Finset.mem_biUnion.mpr
        ⟨pq.1, hfirst pq hpq, Finset.mem_filter.mpr ⟨hpq, rfl⟩⟩
    · intro pq hpq
      obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hpq
      exact Finset.mem_of_mem_filter pq hmem
  conv_lhs => rw [heq]
  rw [Finset.card_biUnion hdisj]
open DistinctDistances.TrackA
local instance ddLocal1147x576z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem projective_homogeneous_cut_family {n : ℕ} (F : ProjectiveFamily.Family n)
    (k : ℕ) (hF : ProjectiveFamily.IsPure F (k+1))
    (ℓ : Poly n) (D : ℕ) (hℓ : ℓ.IsHomogeneous D) (havoid : ∀ V ∈ F, ℓ ∉ V.ideal) :
    ∃ W : ProjectiveFamily.Family n,
      ProjectiveFamily.IsPure W k ∧
      (ProjectiveFamily.locus W).Subvariety (ProjectiveFamily.locus F) ∧
      (∀ p, p ∈ (ProjectiveFamily.locus W).points ↔
        p ∈ (ProjectiveFamily.locus F).points ∧ MvPolynomial.eval p.rep ℓ = 0) ∧
      ℓ ∈ (ProjectiveFamily.locus W).ideal ∧
      (∀ U ∈ W, U.ideal ∈ ((ProjectiveFamily.locus F).ideal ⊔ Ideal.span {ℓ}).minimalPrimes) := by
  let J := (ProjectiveFamily.locus F).ideal ⊔ Ideal.span {ℓ}
  have hspan : (Ideal.span {ℓ}).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
    apply Ideal.homogeneous_span
    rintro f (rfl : f = ℓ)
    exact ⟨D, hℓ⟩
  have hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) :=
    (ProjectiveFamily.locus F).isHomogeneous.sup hspan
  let Qs := {Q : Ideal (Poly n) // Q ∈ J.minimalPrimes}
  letI : Fintype Qs := (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly n) J).fintype
  have hdim (Q : Qs) : OAI.QuarticPowerFree.affineDimension Q.val = k+1 :=
    projective_linear_cut_minimal_prime_dimension F k hF ℓ havoid Q.val Q.property
  let φ : Qs → ProjectiveVariety n := fun Q =>
    projectiveVarietyOfHomogeneousPrime Q.val Q.property.isPrime
      (homogeneous_minimal_prime J Q.val hJ Q.property)
      (prime_coordinate_not_mem_of_positive_dimension Q.val Q.property.isPrime (by rw [hdim Q]; omega))
  let W := Finset.univ.image φ
  have hφ (Q : Qs) : (φ Q).IsIrreducible ∧ (φ Q).dimension = k := by
    have hirr : (φ Q).IsIrreducible := Q.property.isPrime
    refine ⟨hirr, ?_⟩
    have heq := (φ Q).dimension_cone (ProjectiveFamily.irreducible_points_nonempty (φ Q) hirr)
    change OAI.QuarticPowerFree.affineDimension Q.val = (φ Q).dimension+1 at heq
    rw [hdim Q] at heq
    omega
  have hrep (U : ProjectiveVariety n) (p : ProjectivePoint n) :
      p ∈ U.points ↔ p.rep ∈ U.affineCone.points := by
    simpa only [Projectivization.mk_rep] using
      ProjectiveVariety.mem_points_mk_iff U p.rep p.rep_nonzero
  have hzero (p : ProjectivePoint n) :
      p ∈ (ProjectiveFamily.locus W).points ↔ p.rep ∈ MvPolynomial.zeroLocus ℂ J := by
    rw [ProjectiveFamily.points_locus]
    constructor
    · intro hp
      obtain ⟨U, hU⟩ := Set.mem_iUnion.mp hp
      obtain ⟨hUW, hpU⟩ := Set.mem_iUnion.mp hU
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hUW
      have hxQ := (hrep (φ Q) p).1 hpU
      exact fun f hf => hxQ f (Q.property.le hf)
    · intro hp
      let P := MvPolynomial.vanishingIdeal ℂ ({p.rep} : Set (Point n))
      have hJP : J ≤ P := by
        intro f hf
        exact (MvPolynomial.mem_vanishingIdeal_singleton_iff p.rep f).2 (hp f hf)
      obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hJP
      let c : Qs := ⟨Q,hQ⟩
      have hpφ : p ∈ (φ c).points := by
        apply (hrep (φ c) p).2
        intro f hf
        exact (MvPolynomial.mem_vanishingIdeal_singleton_iff p.rep f).1 (hQP hf)
      exact Set.mem_iUnion.mpr ⟨φ c, Set.mem_iUnion.mpr
        ⟨Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, hpφ⟩⟩
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hU
    exact hφ Q
  · intro f hf
    apply (chart_projective_family_mem W f).2
    intro U hU
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hU
    exact Q.property.le (Ideal.mem_sup_left hf)
  · intro p
    rw [hzero p]
    constructor
    · intro hp
      refine ⟨(hrep (ProjectiveFamily.locus F) p).2 (fun f hf => hp f (Ideal.mem_sup_left hf)), ?_⟩
      simpa only [MvPolynomial.aeval_eq_eval] using
        hp ℓ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton ℓ)))
    · rintro ⟨hpF, hpℓ⟩
      have hker : J ≤ RingHom.ker (MvPolynomial.aeval p.rep).toRingHom := by
        apply sup_le
        · exact fun f hf => (hrep (ProjectiveFamily.locus F) p).1 hpF f hf
        · apply Ideal.span_le.mpr
          rintro f (rfl : f = ℓ)
          exact hpℓ
      exact fun f hf => hker hf
  · constructor
    · apply (chart_projective_family_mem W ℓ).2
      intro U hU
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hU
      exact Q.property.le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton ℓ)))
    · intro U hU
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hU
      exact Q.property
theorem projective_curve_zero_finset (V : ProjectiveVariety d)
    (hV : V.IsIrreducible) (hdim : V.dimension = 1)
    (f : Poly d) (D : ℕ) (hhom : f.IsHomogeneous D) (hf : f ∉ V.ideal) :
    ∃ Z : Finset (ProjectivePoint d),
      (∀ z, z ∈ Z ↔ z ∈ V.points ∧ MvPolynomial.eval z.rep f = 0) ∧
      (Z.card : ℝ) ≤ (D : ℝ) * (V.degree : ℝ) := by
  have hpure : ProjectiveFamily.IsPure ({V} : ProjectiveFamily.Family d) (0+1) := by
    intro U hU
    have heq := Finset.mem_singleton.mp hU
    subst U
    exact ⟨hV, hdim⟩
  have havoid : ∀ U ∈ ({V} : ProjectiveFamily.Family d), f ∉ U.ideal := by
    intro U hU
    simpa only [Finset.mem_singleton.mp hU] using hf
  obtain ⟨W, hW, hsub, hpoints, hmem, hprimes⟩ :=
    projective_homogeneous_cut_family {V} 0 hpure f D hhom havoid
  have hlocus : ProjectiveFamily.locus ({V} : ProjectiveFamily.Family d) = V :=
    Bridges.projective_singleton_locus V
  rw [hlocus] at hpoints hprimes
  have hdeg := (TrackA.fa_bezout_projective_cut V hV f D hhom hf 0 hdim W hprimes).2
  let pt : W → ProjectivePoint d := fun U =>
    Classical.choose (Bridges.projective_zero_dim_singleton U.val
      (hW U.val U.property).1 (hW U.val U.property).2)
  have hpt (U : W) : U.val.points = {pt U} :=
    Classical.choose_spec (Bridges.projective_zero_dim_singleton U.val
      (hW U.val U.property).1 (hW U.val U.property).2)
  let Z := Finset.univ.image pt
  have hZ (z : ProjectivePoint d) : z ∈ Z ↔ z ∈ (ProjectiveFamily.locus W).points := by
    rw [ProjectiveFamily.points_locus]
    constructor
    · intro hz
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hz
      exact Set.mem_iUnion.mpr ⟨U.val, Set.mem_iUnion.mpr
        ⟨U.property, by rw [hpt U]; exact Set.mem_singleton _⟩⟩
    · intro hz
      obtain ⟨U, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hUW, hzU⟩ := Set.mem_iUnion.mp hz
      have heq : z = pt ⟨U, hUW⟩ := by
        rw [hpt ⟨U, hUW⟩] at hzU
        exact Set.mem_singleton_iff.mp hzU
      exact Finset.mem_image.mpr ⟨⟨U, hUW⟩, Finset.mem_univ _, heq.symm⟩
  have hcard : Z.card ≤ W.card := by
    calc
      Z.card ≤ (Finset.univ : Finset W).card := Finset.card_image_le
      _ = W.card := by rw [Finset.card_univ]; exact Fintype.card_coe W
  have hWcard : (W.card : ℚ) ≤ ProjectiveFamily.degree W := by
    unfold ProjectiveFamily.degree
    calc
      (W.card : ℚ) = ∑ U ∈ W, (1 : ℚ) := by simp
      _ ≤ ∑ U ∈ W, U.degree := by
        apply Finset.sum_le_sum
        intro U hU
        rw [← U.degree_cone]
        exact U.affineCone.one_le_degree (hW U hU).1.ne_top
  refine ⟨Z, fun z => (hZ z).trans (hpoints z), ?_⟩
  have hrat : (Z.card : ℚ) ≤ (D : ℚ) * V.degree :=
    (by exact_mod_cast hcard : (Z.card : ℚ) ≤ (W.card : ℚ)).trans (hWcard.trans hdeg)
  exact_mod_cast hrat
theorem projective_degree_nonneg (V : ProjectiveVariety d) : (0 : ℝ) ≤ (V.degree : ℝ) := by
  have hrat : (0 : ℚ) ≤ V.degree := by
    rw [← V.degree_cone]
    change 0 ≤ OAI.QuarticPowerFree.affineDegree V.ideal
    unfold OAI.QuarticPowerFree.affineDegree
    exact mul_nonneg (Nat.cast_nonneg _)
      (TrackA.affine_hilbert_coefficient_nonneg V.ideal _ le_rfl)
  exact_mod_cast hrat
end
end DistinctDistances.SparseCones.MOLiftAux
end

-- DistinctDistances.TrackE.OuterLiftCurve
noncomputable section
namespace DistinctDistances.SparseCones
open MvPolynomial
open scoped Classical
noncomputable section
variable {n : ℕ}
def chartSlice (γ : ProjectiveVariety n) (i₀ : Fin n) : AffineVariety n :=
  AffineVariety.closure
    {w | ∃ z ∈ γ.points, z.rep i₀ ≠ 0 ∧ w = (z.rep i₀)⁻¹ • z.rep}
def coneThrough (p : Point n) (γ : ProjectiveVariety n) : AffineVariety n :=
  AffineVariety.ofIdeal
    (γ.ideal.map (aeval (fun a => (X a - C (p a) : Poly n))).toRingHom)
theorem chartSlice_curve (γ : ProjectiveVariety n) (hγ : γ.IsIrreducible)
    (hγd : γ.dimension = 1) (i₀ : Fin n) (hz : ∃ z ∈ γ.points, z.rep i₀ ≠ 0) :
    (chartSlice γ i₀).IsIrreducible ∧ (chartSlice γ i₀).dimension = 1 := by
  have hℓ : (MvPolynomial.X i₀ : Poly n).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ i₀
  have hℓV : (MvPolynomial.X i₀ : Poly n) ∉ γ.ideal := by
    intro hmem
    obtain ⟨z, hzmem, hzne⟩ := hz
    have hrep : z.rep ∈ MvPolynomial.zeroLocus ℂ γ.ideal :=
      hzmem z.rep z.rep_nonzero (Projectivization.mk_rep z)
    have h0 := MvPolynomial.mem_zeroLocus_iff.mp hrep _ hmem
    simp [MvPolynomial.aeval_X] at h0
    exact hzne h0
  have hT : {w | ∃ z ∈ γ.points, z.rep i₀ ≠ 0 ∧ w = (z.rep i₀)⁻¹ • z.rep} =
      (TrackA.projectiveLinearSlice γ (MvPolynomial.X i₀ : Poly n)).points := by
    ext w
    constructor
    · rintro ⟨z, hzmem, hzne, rfl⟩
      rw [TrackA.linearSlice_points]
      constructor
      · have hrep : z.rep ∈ MvPolynomial.zeroLocus ℂ γ.ideal :=
          hzmem z.rep z.rep_nonzero (Projectivization.mk_rep z)
        have hcone : z.rep ∈ γ.affineCone.points := hrep
        exact TrackA.cone_smul_mem γ z.rep hcone _
      · simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hzne]
    · intro hw
      rw [TrackA.linearSlice_points] at hw
      obtain ⟨hcone, hval⟩ := hw
      have hval' : w i₀ = 1 := by simpa using hval
      have hw0 : w ≠ 0 := by
        intro h0
        have : w i₀ = 0 := by simp [h0]
        rw [hval'] at this
        exact one_ne_zero this
      let z : ProjectivePoint n := Projectivization.mk ℂ w hw0
      have hzmem : z ∈ γ.points :=
        (ProjectiveVariety.mem_points_mk_iff γ w hw0).mpr hcone
      have hrel : Projectivization.mk ℂ w hw0
          = Projectivization.mk ℂ z.rep z.rep_nonzero := by
        simp [z, Projectivization.mk_rep]
      obtain ⟨c, hc⟩ :=
        (Projectivization.mk_eq_mk_iff' ℂ w z.rep hw0 z.rep_nonzero).mp hrel
      have hci0 : c * z.rep i₀ = 1 := by
        have h1 : w i₀ = (c • z.rep) i₀ := by rw [← hc]
        rw [hval'] at h1
        simpa [Pi.smul_apply, smul_eq_mul] using h1.symm
      have hzne : z.rep i₀ ≠ 0 := by
        intro h0
        simp [h0] at hci0
      have hc_eq : c = (z.rep i₀)⁻¹ := eq_inv_of_mul_eq_one_left hci0
      refine ⟨z, hzmem, hzne, ?_⟩
      rw [← hc, hc_eq]
  have hslice_eq : chartSlice γ i₀ =
      TrackA.projectiveLinearSlice γ (MvPolynomial.X i₀ : Poly n) := by
    unfold chartSlice
    rw [hT]
    apply AffineVariety.ext
    show MvPolynomial.vanishingIdeal ℂ _ = _
    rw [AffineVariety.vanishingIdeal_points]
  have hirr : (TrackA.projectiveLinearSlice γ
      (MvPolynomial.X i₀ : Poly n)).IsIrreducible :=
    TrackA.linearSlice_irreducible γ hγ _ hℓ hℓV
  have hdim : (TrackA.projectiveLinearSlice γ
      (MvPolynomial.X i₀ : Poly n)).dimension = 1 := by
    have h := TrackA.linearSlice_dimension γ hγ _ hℓ hℓV
    rw [hγd] at h
    exact h
  rw [hslice_eq]
  exact ⟨hirr, hdim⟩
theorem radialImage_subset_of_cone (p : Point n) (γ : ProjectiveVariety n)
    (C : AffineVariety n) (hC : C.Subvariety (coneThrough p γ)) :
    (radialImage p C).points ⊆ γ.points := by
  have hpts : C.points ⊆ (coneThrough p γ).points :=
    (AffineVariety.subvariety_iff_points_subset C (coneThrough p γ)).mp hC
  have hS : {z | ∃ x ∈ C.points, ∃ hx : x ≠ p, radialProjection p x hx = z}
      ⊆ γ.points := by
    rintro z ⟨x, hxV, hxne, rfl⟩
    have hxCone : x ∈ (coneThrough p γ).points := hpts hxV
    have hmem : x - p ∈ MvPolynomial.zeroLocus ℂ γ.ideal := by
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro h hh
      have hmap : (MvPolynomial.aeval
          (fun a => (MvPolynomial.X a -
            MvPolynomial.C (p a) : Poly n))) h ∈
          γ.ideal.map (MvPolynomial.aeval
            (fun a => (MvPolynomial.X a -
              MvPolynomial.C (p a) : Poly n))).toRingHom :=
        Ideal.mem_map_of_mem _ hh
      have hxmem : x ∈ MvPolynomial.zeroLocus ℂ
          (γ.ideal.map (MvPolynomial.aeval
            (fun a => (MvPolynomial.X a -
              MvPolynomial.C (p a) : Poly n))).toRingHom) := by
        have : (coneThrough p γ).points =
            MvPolynomial.zeroLocus ℂ
              (γ.ideal.map (MvPolynomial.aeval
                (fun a => (MvPolynomial.X a -
                  MvPolynomial.C (p a) : Poly n))).toRingHom) := by
          unfold coneThrough
          rw [AffineVariety.points_ofIdeal]
        rw [← this]
        exact hxCone
      have h0 := MvPolynomial.mem_zeroLocus_iff.mp hxmem _ hmap
      rw [MOCurveAux.mo_eval_translate_aeval] at h0
      exact h0
    have hne : x - p ≠ 0 := sub_ne_zero.mpr hxne
    have hmk : Projectivization.mk ℂ (x - p) hne ∈ γ.points :=
      (ProjectiveVariety.mem_points_mk_iff γ (x - p) hne).mpr hmem
    simpa [radialProjection] using hmk
  have heq : radialImage p C = ProjectiveVariety.closure
      {z | ∃ x ∈ C.points, ∃ hx : x ≠ p, radialProjection p x hx = z} := rfl
  rw [heq]
  exact MOCurveAux.projective_closure_points_subset_of_subset _ _ hS
theorem radialImage_dimension_one (p : Point n) (C : AffineVariety n)
    (hC : C.IsIrreducible) (γ : ProjectiveVariety n) (hγ : γ.IsIrreducible)
    (hγd : γ.dimension = 1) (hsub : (radialImage p C).points ⊆ γ.points)
    (x₁ x₂ : Point n) (h₁ : x₁ ∈ C.points) (h₂ : x₂ ∈ C.points)
    (hne₁ : x₁ ≠ p) (hne₂ : x₂ ≠ p)
    (hdir : radialProjection p x₁ hne₁ ≠ radialProjection p x₂ hne₂) :
    (radialImage p C).dimension = 1 := by
  have hWirr : (radialImage p C).IsIrreducible :=
    radialImage_irreducible p C hC ⟨x₁, h₁, hne₁⟩
  have hWsub : (radialImage p C).Subvariety γ :=
    MOCurveAux.projectiveSubvariety_of_points_subset _ _ hsub
  have hWne : (radialImage p C).points.Nonempty := by
    refine ⟨_, ProjectiveVariety.subset_closure _ ⟨x₁, h₁, hne₁, rfl⟩⟩
  have hγne : γ.points.Nonempty :=
    ProjectiveFamily.irreducible_points_nonempty γ hγ
  have hdim_le : (radialImage p C).dimension ≤ 1 := by
    have hmono := DistinctDistances.MReqAux.projective_cone_dimension_mono
      γ (radialImage p C) hWsub
    rw [ProjectiveVariety.dimension_cone _ hWne,
      ProjectiveVariety.dimension_cone _ hγne, hγd] at hmono
    omega
  have hdim_ne0 : (radialImage p C).dimension ≠ 0 := by
    intro h0
    obtain ⟨pt, hpt⟩ :=
      DistinctDistances.Bridges.projective_zero_dim_singleton _ hWirr h0
    have hm1 : radialProjection p x₁ hne₁ ∈ (radialImage p C).points :=
      ProjectiveVariety.subset_closure _ ⟨x₁, h₁, hne₁, rfl⟩
    have hm2 : radialProjection p x₂ hne₂ ∈ (radialImage p C).points :=
      ProjectiveVariety.subset_closure _ ⟨x₂, h₂, hne₂, rfl⟩
    rw [hpt] at hm1 hm2
    have e1 : radialProjection p x₁ hne₁ = pt := Set.mem_singleton_iff.mp hm1
    have e2 : radialProjection p x₂ hne₂ = pt := Set.mem_singleton_iff.mp hm2
    exact hdir (e1.trans e2.symm)
  omega
theorem localHilbert_eq_jet (V : AffineVariety n) (x : Point n) (t : ℕ) :
    V.localHilbert x t =
      ((Module.finrank ℂ (Poly n ⧸ (V.ideal ⊔ pointIdeal x ^ (t + 1))) : ℕ) : ℕ∞) := by
  set J := V.ideal ⊔ pointIdeal x ^ (t + 1) with hJ
  have hfin : Module.Finite ℂ (Poly n ⧸ J) := jet_quot_finite V.ideal x t
  let φ : Poly n →ₐ[ℂ] PointLocalRing x := IsScalarTower.toAlgHom ℂ (Poly n) (PointLocalRing x)
  have hφJ : ∀ a ∈ J, (Ideal.Quotient.mkₐ ℂ (localizedIdeal J x)) (φ a) = 0 := by
    intro a ha
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ha
  let g : (Poly n ⧸ J) →ₐ[ℂ] (PointLocalRing x ⧸ localizedIdeal J x) :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ ℂ (localizedIdeal J x)).comp φ) hφJ
  have hunit : ∀ s ∈ (pointIdeal x).primeCompl, IsUnit (Ideal.Quotient.mk J s) := by
    intro s hs
    apply jet_unit
    intro h0
    apply hs
    change s ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n))
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact h0
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : (Ideal.Quotient.mk (localizedIdeal J x)) (algebraMap (Poly n) _ a) = 0 := hy
    rw [Ideal.Quotient.eq_zero_iff_mem, localizedIdeal,
      IsLocalization.mem_map_algebraMap_iff (pointIdeal x).primeCompl] at h1
    obtain ⟨⟨⟨b, hb⟩, ⟨s, hs⟩⟩, hbs⟩ := h1
    simp only at hbs
    rw [← map_mul, IsLocalization.eq_iff_exists (pointIdeal x).primeCompl] at hbs
    obtain ⟨⟨c, hc⟩, hc'⟩ := hbs
    simp only at hc'
    have hcs : c * s ∈ (pointIdeal x).primeCompl :=
      (pointIdeal x).primeCompl.mul_mem hc hs
    have hmem : (c * s) * a ∈ J := by
      have : c * (a * s) = c * b := hc'
      rw [show (c * s) * a = c * (a * s) by ring, this]
      exact J.mul_mem_left _ hb
    have hz : Ideal.Quotient.mk J ((c * s) * a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_mul] at hz
    exact (IsUnit.mul_right_eq_zero (hunit _ hcs)).mp hz
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (pointIdeal x).primeCompl z
    obtain ⟨s', hs'⟩ := (hunit s hs).exists_right_inv
    obtain ⟨s'', rfl⟩ := Ideal.Quotient.mk_surjective s'
    refine ⟨Ideal.Quotient.mk J (a * s''), ?_⟩
    show Ideal.Quotient.mk (localizedIdeal J x) (algebraMap (Poly n) _ (a * s'')) =
      Ideal.Quotient.mk (localizedIdeal J x) (IsLocalization.mk' _ a ⟨s, hs⟩)
    rw [Ideal.Quotient.eq]
    have hss : s * s'' - 1 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hs', map_one, sub_self]
    have : algebraMap (Poly n) (PointLocalRing x) (a * s'') -
        IsLocalization.mk' (PointLocalRing x) a (⟨s, hs⟩ : (pointIdeal x).primeCompl) =
        algebraMap (Poly n) _ (a * (s * s'' - 1)) *
          IsLocalization.mk' (PointLocalRing x) (1 : Poly n)
            (⟨s, hs⟩ : (pointIdeal x).primeCompl) := by
      have hm : IsLocalization.mk' (PointLocalRing x) (1 : Poly n)
          (⟨s, hs⟩ : (pointIdeal x).primeCompl) * algebraMap (Poly n) (PointLocalRing x) s = 1 := by
        rw [IsLocalization.mk'_spec, map_one]
      rw [IsLocalization.mk'_eq_mul_mk'_one (S := PointLocalRing x) a]
      simp only [map_sub, map_mul, map_one]
      linear_combination (-(algebraMap (Poly n) (PointLocalRing x) a *
        algebraMap (Poly n) (PointLocalRing x) s'')) * hm
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (J.mul_mem_left _ hss))
  let e : (Poly n ⧸ J) ≃ₐ[ℂ] (PointLocalRing x ⧸ localizedIdeal J x) :=
    AlgEquiv.ofBijective g ⟨hinj, hsurj⟩
  unfold AffineVariety.localHilbert localLengthAt
  rw [TrackA.point_local_length_eq_complex_length x, ← e.toLinearEquiv.length_eq,
    Module.length_eq_finrank]
theorem localDimension_le_of_localHilbert_le (V W : AffineVariety n) (x y : Point n)
    (h : ∀ t, V.localHilbert x t ≤ W.localHilbert y t) :
    V.localDimension x ≤ W.localDimension y := by
  obtain ⟨_, N1, hP⟩ := (V.localHilbert_eventually_polynomial x).choose_spec
  obtain ⟨_, N2, hQ⟩ := (W.localHilbert_eventually_polynomial y).choose_spec
  have hPnonneg : ∀ᶠ T : ℕ in Filter.atTop, 0 ≤ (V.localHilbertPolynomial x).eval (T : ℚ) := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨N1, fun t ht => hP t ht⟩] with t ht
    obtain ⟨a, _, heval⟩ := ht
    have heval' : (V.localHilbertPolynomial x).eval (t : ℚ) = (a : ℚ) := heval
    rw [heval']
    positivity
  have hle : ∀ᶠ T : ℕ in Filter.atTop, (V.localHilbertPolynomial x).eval (T : ℚ) ≤
      (W.localHilbertPolynomial y).eval (T : ℚ) := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨N1, fun t ht => hP t ht⟩,
      Filter.eventually_atTop.mpr ⟨N2, fun t ht => hQ t ht⟩] with t h1 h2
    obtain ⟨a, ha, hea⟩ := h1
    obtain ⟨b, hb, heb⟩ := h2
    have hab : a ≤ b := by
      have := h t
      rw [ha, hb] at this
      exact_mod_cast this
    have hea' : (V.localHilbertPolynomial x).eval (t : ℚ) = (a : ℚ) := hea
    have heb' : (W.localHilbertPolynomial y).eval (t : ℚ) = (b : ℚ) := heb
    rw [hea', heb']
    exact_mod_cast hab
  exact OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ hPnonneg hle
theorem localDimension_eq_zero_of_bounded (V : AffineVariety n) (x : Point n) (B : ℕ)
    (h : ∀ t, V.localHilbert x t ≤ (B : ℕ∞)) : V.localDimension x = 0 := by
  obtain ⟨_, N1, hP⟩ := (V.localHilbert_eventually_polynomial x).choose_spec
  have hPnonneg : ∀ᶠ T : ℕ in Filter.atTop, 0 ≤ (V.localHilbertPolynomial x).eval (T : ℚ) := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨N1, fun t ht => hP t ht⟩] with t ht
    obtain ⟨a, _, heval⟩ := ht
    have heval' : (V.localHilbertPolynomial x).eval (t : ℚ) = (a : ℚ) := heval
    rw [heval']
    positivity
  have hle : ∀ᶠ T : ℕ in Filter.atTop, (V.localHilbertPolynomial x).eval (T : ℚ) ≤
      (Polynomial.C (B : ℚ)).eval (T : ℚ) := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨N1, fun t ht => hP t ht⟩] with t h1
    obtain ⟨a, ha, hea⟩ := h1
    have hab : a ≤ B := by
      have := h t
      rw [ha] at this
      exact_mod_cast this
    have hea' : (V.localHilbertPolynomial x).eval (t : ℚ) = (a : ℚ) := hea
    rw [hea', Polynomial.eval_C]
    exact_mod_cast hab
  have := OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ hPnonneg hle
  rw [Polynomial.natDegree_C] at this
  exact Nat.le_zero.mp this
theorem jets_bound (Y : AffineVariety n) (hY : Y.IsIrreducible)
    (q : Point n) (hqY : q ∈ Y.points)
    (hT : Module.finrank ℂ (Y.tangentSpace q) = Y.dimension)
    (p : Point n) (i₀ : Fin n) (hq : (q - p) i₀ ≠ 0) (E : Finset (Poly n))
    (h1 : ∀ y ∈ Y.points, (y - p) i₀ ≠ 0 → ∀ e ∈ E,
      eval (((y - p) i₀)⁻¹ • (y - p)) e = 0)
    (h2 : ∀ v ∈ Y.tangentSpace q,
      TrackD.dirChartDeriv (LinearMap.proj i₀) (q - p) v = 0 → v = 0)
    (h3 : Module.finrank ℂ (TrackD.jacKer E (((q - p) i₀)⁻¹ • (q - p))) ≤ Y.dimension)
    (V : AffineVariety n) (hVY : Y.ideal ≤ V.ideal)
    (K : Ideal (Poly n)) (hK : Ideal.span (E : Set (Poly n)) ≤ K)
    (hvan : ∀ x ∈ V.points, (x - p) i₀ ≠ 0 → ∀ f ∈ K,
      eval (((x - p) i₀)⁻¹ • (x - p)) f = 0) (t : ℕ) :
    V.localHilbert q t ≤ ((Module.finrank ℂ
      (Poly n ⧸ (K ⊔ pointIdeal (((q - p) i₀)⁻¹ • (q - p)) ^ (t+1))) : ℕ) : ℕ∞) := by
  rw [localHilbert_eq_jet, ← jet_transfer Y hY q hqY hT p i₀ hq E h1 h2 h3 K hK t]
  have hle : Y.ideal ⊔ Ideal.span (chartClear p i₀ '' (K : Set (Poly n))) ⊔
      pointIdeal q ^ (t+1) ≤ V.ideal ⊔ pointIdeal q ^ (t+1) := by
    refine sup_le (sup_le (hVY.trans le_sup_left) ?_) le_sup_right
    rw [Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have hδunit := jet_unit V.ideal q t (X i₀ - C (p i₀)) (by simpa using hq)
    have hprod : (X i₀ - C (p i₀)) * chartClear p i₀ f ∈ V.ideal := by
      rw [← V.vanishingIdeal_points, MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      show eval x ((X i₀ - C (p i₀)) * chartClear p i₀ f) = 0
      by_cases hδ : (x - p) i₀ = 0
      · have h0 : eval x (X i₀ - C (p i₀) : Poly n) = 0 := by simpa using hδ
        rw [map_mul, h0, zero_mul]
      · rw [map_mul, chartClear_eval p i₀ f x hδ, hvan x hx hδ f hf]
        simp
    have h0 : Ideal.Quotient.mk (V.ideal ⊔ pointIdeal q ^ (t+1))
        ((X i₀ - C (p i₀)) * chartClear p i₀ f) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hprod)
    rw [map_mul] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((IsUnit.mul_right_eq_zero hδunit).mp h0)
  have hfin := jet_quot_finite (Y.ideal ⊔ Ideal.span (chartClear p i₀ '' (K : Set (Poly n)))) q t
  have hsurj : Function.Surjective (Ideal.Quotient.factorₐ ℂ hle).toLinearMap := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ z, Ideal.Quotient.factorₐ_apply_mk ℂ hle z⟩
  have hr := LinearMap.finrank_range_le (Ideal.Quotient.factorₐ ℂ hle).toLinearMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
  exact_mod_cast hr
theorem aeval_point (x : Point n) (f : Poly n) : aeval x f = eval x f := rfl
theorem normalized_mk (i₀ : Fin n) (v : Point n) (hv : v ≠ 0) (hvi : v i₀ ≠ 0) :
    (Projectivization.mk ℂ v hv).rep i₀ ≠ 0 ∧
      ((Projectivization.mk ℂ v hv).rep i₀)⁻¹ • (Projectivization.mk ℂ v hv).rep =
        (v i₀)⁻¹ • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha]
  have hai : (a • v) i₀ = (a : ℂ) * v i₀ := by simp [Units.smul_def]
  refine ⟨by rw [hai]; exact mul_ne_zero a.ne_zero hvi, ?_⟩
  rw [hai, Units.smul_def, smul_smul]
  congr 1
  rw [mul_inv, mul_comm (a : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one]
theorem mem_coneThrough_iff (p : Point n) (γ : ProjectiveVariety n) (x : Point n) :
    x ∈ (coneThrough p γ).points ↔ x - p ∈ MvPolynomial.zeroLocus ℂ γ.ideal := by
  unfold coneThrough
  rw [AffineVariety.points_ofIdeal, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    have := h _ (Ideal.mem_map_of_mem _ hf)
    rw [aeval_point, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_translate] at this
    rw [aeval_point]
    exact this
  · intro h f hf
    have hle : γ.ideal.map (aeval (fun a => (X a - C (p a) : Poly n))).toRingHom ≤
        RingHom.ker (eval x) := by
      rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        eval_translate]
      have := h g hg
      rw [aeval_point] at this
      exact this
    have := hle hf
    rw [RingHom.mem_ker] at this
    rw [aeval_point]
    exact this
theorem mem_zeroLocus_sup (I J : Ideal (Poly n)) (x : Point n) :
    x ∈ MvPolynomial.zeroLocus ℂ (I ⊔ J) ↔
      x ∈ MvPolynomial.zeroLocus ℂ I ∧ x ∈ MvPolynomial.zeroLocus ℂ J := by
  constructor
  · intro h
    exact ⟨MvPolynomial.zeroLocus_anti_mono le_sup_left h,
      MvPolynomial.zeroLocus_anti_mono le_sup_right h⟩
  · rintro ⟨hI, hJ⟩
    rw [MvPolynomial.mem_zeroLocus_iff] at hI hJ ⊢
    intro f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add, hI a ha, hJ b hb, add_zero]
theorem chartClear_homog (p : Point n) (i₀ : Fin n) {j : ℕ} (g : Poly n)
    (hg : g.IsHomogeneous j) :
    chartClear p i₀ g = aeval (fun a => (X a - C (p a) : Poly n)) g := by
  by_cases hg0 : g = 0
  · subst hg0; simp [chartClear]
  have hdeg : g.totalDegree = j := hg.totalDegree hg0
  unfold chartClear
  rw [Finset.sum_eq_single j]
  · rw [hdeg, Nat.sub_self, pow_zero, one_mul,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hg), if_pos rfl]
  · intro l _ hlj
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hg),
      if_neg hlj, map_zero, mul_zero]
  · intro hj
    exfalso; apply hj; rw [hdeg]; exact Finset.self_mem_range_succ j
theorem outer_curve_from_jets (Y : AffineVariety n) (hY : Y.IsIrreducible)
    (q : Point n) (hqY : q ∈ Y.points)
    (hT : Module.finrank ℂ (Y.tangentSpace q) = Y.dimension)
    (p : Point n) (i₀ : Fin n) (hq : (q - p) i₀ ≠ 0) (E : Finset (Poly n))
    (h1 : ∀ y ∈ Y.points, (y - p) i₀ ≠ 0 → ∀ e ∈ E,
      eval (((y - p) i₀)⁻¹ • (y - p)) e = 0)
    (h2 : ∀ v ∈ Y.tangentSpace q,
      TrackD.dirChartDeriv (LinearMap.proj i₀) (q - p) v = 0 → v = 0)
    (h3 : Module.finrank ℂ (TrackD.jacKer E (((q - p) i₀)⁻¹ • (q - p))) ≤ Y.dimension)
    (γ : ProjectiveVariety n) (hγ : γ.IsIrreducible) (hγd : γ.dimension = 1)
    (hdir : ∃ h : q ≠ p, radialProjection p q h ∈ γ.points)
    (h4 : ∀ e ∈ E, ∀ z ∈ γ.points, z.rep i₀ ≠ 0 →
      eval ((z.rep i₀)⁻¹ • z.rep) e = 0) :
    ∃ C : AffineVariety n, C.IsIrreducible ∧ C.dimension = 1 ∧ q ∈ C.points ∧
      C.Subvariety Y ∧ (radialImage p C).points ⊆ γ.points ∧
      (radialImage p C).dimension = 1 := by
  obtain ⟨hqp, hz₀⟩ := hdir
  have hqp0 : q - p ≠ 0 := sub_ne_zero.mpr hqp
  obtain ⟨hz₀i, hz₀n⟩ := normalized_mk i₀ (q - p) hqp0 hq
  have hz₀' : Projectivization.mk ℂ (q - p) hqp0 ∈ γ.points := hz₀
  set w₀ : Point n := ((q - p) i₀)⁻¹ • (q - p) with hw₀
  obtain ⟨hΓirr, hΓdim⟩ := chartSlice_curve γ hγ hγd i₀ ⟨_, hz₀', hz₀i⟩
  have hw₀Γ : w₀ ∈ (chartSlice γ i₀).points :=
    AffineVariety.subset_closure _ ⟨_, hz₀', hz₀i, hz₀n.symm⟩
  have hlocΓ := AffineVariety.localDimension_eq_dimension _ w₀ hΓirr hw₀Γ
  set K := (chartSlice γ i₀).ideal with hKdef
  have hKmem : ∀ f : Poly n, (∀ z ∈ γ.points, z.rep i₀ ≠ 0 →
      eval ((z.rep i₀)⁻¹ • z.rep) f = 0) → f ∈ K := by
    intro f hf
    show f ∈ MvPolynomial.vanishingIdeal ℂ _
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro w ⟨z, hz, hzi, rfl⟩
    exact hf z hz hzi
  have hKvan : ∀ f ∈ K, ∀ z ∈ γ.points, z.rep i₀ ≠ 0 →
      eval ((z.rep i₀)⁻¹ • z.rep) f = 0 := by
    intro f hf z hz hzi
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) _ ⟨z, hz, hzi, rfl⟩
  have hEK : Ideal.span (E : Set (Poly n)) ≤ K := by
    rw [Ideal.span_le]
    intro e he
    exact hKmem e (h4 e he)
  have hconevan : ∀ x : Point n, x - p ∈ MvPolynomial.zeroLocus ℂ γ.ideal →
      (x - p) i₀ ≠ 0 → ∀ f ∈ K, eval (((x - p) i₀)⁻¹ • (x - p)) f = 0 := by
    intro x hx hδ f hf
    have hv0 : x - p ≠ 0 := fun h => hδ (by rw [h]; rfl)
    obtain ⟨hzi, hzn⟩ := normalized_mk i₀ (x - p) hv0 hδ
    have hz : Projectivization.mk ℂ (x - p) hv0 ∈ γ.points :=
      (γ.mem_points_mk_iff _ hv0).mpr hx
    rw [← hzn]
    exact hKvan f hf _ hz hzi
  set S : AffineVariety n := AffineVariety.ofIdeal (Y.ideal ⊔ (coneThrough p γ).ideal) with hS
  have hSpts : ∀ x ∈ S.points, x ∈ Y.points ∧ x - p ∈ MvPolynomial.zeroLocus ℂ γ.ideal := by
    intro x hx
    rw [hS, AffineVariety.points_ofIdeal, mem_zeroLocus_sup] at hx
    exact ⟨hx.1, (mem_coneThrough_iff p γ x).mp hx.2⟩
  have hqcone : q - p ∈ MvPolynomial.zeroLocus ℂ γ.ideal := (γ.mem_points_mk_iff _ hqp0).mp hz₀'
  have hqS : q ∈ S.points := by
    rw [hS, AffineVariety.points_ofIdeal, mem_zeroLocus_sup]
    exact ⟨hqY, (mem_coneThrough_iff p γ q).mpr hqcone⟩
  have hYS : Y.ideal ≤ S.ideal := le_sup_left.trans Ideal.le_radical
  have hU : ∀ t, S.localHilbert q t ≤ (chartSlice γ i₀).localHilbert w₀ t := by
    intro t
    rw [localHilbert_eq_jet (chartSlice γ i₀) w₀ t]
    exact jets_bound Y hY q hqY hT p i₀ hq E h1 h2 h3 S hYS K hEK
      (fun x hx hδ f hf => hconevan x (hSpts x hx).2 hδ f hf) t
  have hSdim : S.localDimension q ≤ 1 := by
    have := localDimension_le_of_localHilbert_le S _ q w₀ hU
    omega
  set A : Ideal (Poly n) := Y.ideal ⊔ Ideal.span (chartClear p i₀ '' (K : Set (Poly n))) with hA
  have hτ : γ.ideal.map (aeval (fun a => (X a - C (p a) : Poly n))).toRingHom ≤
      Ideal.span (chartClear p i₀ '' (K : Set (Poly n))) := by
    rw [Ideal.map_le_iff_le_comap]
    intro h hh
    rw [Ideal.mem_comap, ← sum_homogeneousComponent h, map_sum]
    refine Ideal.sum_mem _ (fun j _ => ?_)
    have hj := MvPolynomial.homogeneousComponent_mem_of_mem γ.isHomogeneous hh j
    have hjK : homogeneousComponent j h ∈ K := hKmem _ (fun z hz hzi => by
      have hzr : z.rep ∈ MvPolynomial.zeroLocus ℂ γ.ideal :=
        hz z.rep z.rep_nonzero (Projectivization.mk_rep z)
      rw [Bridges.homogeneous_eval_smul _ (homogeneousComponent_isHomogeneous j h)]
      have h0 := (MvPolynomial.mem_zeroLocus_iff.mp hzr) _ hj
      rw [aeval_point] at h0
      rw [h0, mul_zero])
    have hcl := chartClear_homog p i₀ _ (homogeneousComponent_isHomogeneous j h)
    show (aeval (fun a => (X a - C (p a) : Poly n))) (homogeneousComponent j h) ∈ _
    rw [← hcl]
    exact Ideal.subset_span ⟨_, hjK, rfl⟩
  have hSA : S.ideal ≤ A.radical := by
    show (Y.ideal ⊔ (coneThrough p γ).ideal).radical ≤ A.radical
    rw [Ideal.radical_le_radical_iff]
    refine sup_le (le_sup_left.trans Ideal.le_radical) ?_
    exact Ideal.radical_mono (hτ.trans le_sup_right)
  have hL : ∃ P ∈ S.ideal.minimalPrimes, q ∈ MvPolynomial.zeroLocus ℂ P ∧
      1 ≤ (AffineVariety.ofIdeal P).dimension := by
    by_contra hno
    push Not at hno
    have hPm : ∀ P ∈ S.ideal.minimalPrimes, q ∈ MvPolynomial.zeroLocus ℂ P →
        P = pointIdeal q := by
      intro P hP hqP
      have hPp : P.IsPrime := hP.1.1
      have hirr : (AffineVariety.ofIdeal P).IsIrreducible := by
        show P.radical.IsPrime
        rw [hPp.radical]
        exact hPp
      have hd0 : (AffineVariety.ofIdeal P).dimension = 0 := by
        have := hno P hP hqP
        omega
      obtain ⟨x, hx, -⟩ := TrackA.zeroDim_irreducible_data _ hirr hd0
      rw [AffineVariety.points_ofIdeal] at hx
      have hxq : q = x := by
        have : q ∈ ({x} : Set (Point n)) := hx ▸ hqP
        exact this
      have h := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) P
      rw [hx, hPp.radical, ← hxq] at h
      exact h.symm
    have hfin : S.ideal.minimalPrimes.Finite :=
      Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
    have hgP : ∀ P ∈ S.ideal.minimalPrimes, P ≠ pointIdeal q →
        ∃ g ∈ P, g ∉ pointIdeal q := by
      intro P hP hne
      by_contra hall
      push Not at hall
      have hqP : q ∈ MvPolynomial.zeroLocus ℂ P := by
        rw [MvPolynomial.mem_zeroLocus_iff]
        intro g hg
        have := hall g hg
        have h' : g ∈ MvPolynomial.vanishingIdeal ℂ ({q} : Set (Point n)) := this
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at h'
        rw [aeval_point]
        exact h'
      exact hne (hPm P hP hqP)
    choose! g hgmem hgnot using hgP
    set F := hfin.toFinset.filter (fun P => P ≠ pointIdeal q) with hF
    set h : Poly n := ∏ P ∈ F, g P with hh_def
    have hprime : (pointIdeal q).IsPrime := (pointIdeal_isMaximal q).isPrime
    have hh : h ∉ pointIdeal q := by
      intro hmem
      obtain ⟨P, hPF, hP⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hprime)).mp hmem
      rw [hF, Finset.mem_filter, Set.Finite.mem_toFinset] at hPF
      exact hgnot P hPF.1 hPF.2 hP
    have hhm : ∀ f ∈ pointIdeal q, h * f ∈ S.ideal := by
      intro f hf
      rw [← S.isRadical.radical, ← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro P hP
      by_cases hPq : P = pointIdeal q
      · rw [hPq]
        exact (pointIdeal q).mul_mem_left h hf
      · have hPF : P ∈ F := by
          rw [hF, Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨hP, hPq⟩
        have hdvd : g P ∣ h := Finset.dvd_prod_of_mem _ hPF
        exact Ideal.mul_mem_right f P (Ideal.mem_of_dvd _ hdvd (hgmem P hP hPq))
    have hI0 : Ideal.span {h} * pointIdeal q ≤ A.radical := by
      rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [mul_assoc]
      exact hSA (S.ideal.mul_mem_left c (hhm b hb))
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI0
      (IsNoetherian.noetherian _)
    have hhq : eval q h ≠ 0 := by
      intro h0
      apply hh
      show h ∈ MvPolynomial.vanishingIdeal ℂ ({q} : Set (Point n))
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      exact h0
    have hfinN := jet_quot_finite A q N
    have hbound : ∀ t, Module.finrank ℂ (Poly n ⧸ (A ⊔ pointIdeal q ^ (t+1))) ≤
        Module.finrank ℂ (Poly n ⧸ (A ⊔ pointIdeal q ^ (N+1))) := by
      intro t
      have hle : A ⊔ pointIdeal q ^ (N+1) ≤ A ⊔ pointIdeal q ^ (t+1) := by
        refine sup_le le_sup_left ?_
        intro f hf
        have hfN : f ∈ pointIdeal q ^ N := Ideal.pow_le_pow_right (by omega) hf
        have hmem : h ^ N * f ∈ A := by
          apply hN
          rw [mul_pow]
          exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self h) N) hfN
        have hu := (jet_unit A q t h hhq).pow N
        have h0 : Ideal.Quotient.mk (A ⊔ pointIdeal q ^ (t+1)) (h ^ N * f) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hmem)
        rw [map_mul, map_pow] at h0
        exact Ideal.Quotient.eq_zero_iff_mem.mp ((IsUnit.mul_right_eq_zero hu).mp h0)
      have hsurj : Function.Surjective (Ideal.Quotient.factorₐ ℂ hle).toLinearMap := by
        intro y
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk _ z, Ideal.Quotient.factorₐ_apply_mk ℂ hle z⟩
      have hr := LinearMap.finrank_range_le (Ideal.Quotient.factorₐ ℂ hle).toLinearMap
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
      exact hr
    have hΓb : ∀ t, (chartSlice γ i₀).localHilbert w₀ t ≤
        ((Module.finrank ℂ (Poly n ⧸ (A ⊔ pointIdeal q ^ (N+1))) : ℕ) : ℕ∞) := by
      intro t
      rw [localHilbert_eq_jet, ← jet_transfer Y hY q hqY hT p i₀ hq E h1 h2 h3 K hEK t]
      exact_mod_cast hbound t
    have h0 := localDimension_eq_zero_of_bounded _ w₀ _ hΓb
    rw [hlocΓ, hΓdim] at h0
    exact one_ne_zero h0
  obtain ⟨P, hPmin, hqP, hPdim⟩ := hL
  have hPp : P.IsPrime := hPmin.1.1
  set Cv : AffineVariety n := AffineVariety.ofIdeal P with hCv
  have hCideal : Cv.ideal = P := hPp.radical
  have hCirr : Cv.IsIrreducible := by
    show Cv.ideal.IsPrime
    rw [hCideal]
    exact hPp
  have hqC : q ∈ Cv.points := by
    rw [hCv, AffineVariety.points_ofIdeal]
    exact hqP
  have hSP : S.ideal ≤ P := hPmin.1.2
  have hCY : Cv.Subvariety Y := by
    show Y.ideal ≤ Cv.ideal
    rw [hCideal]
    exact hYS.trans hSP
  have hCdimle : Cv.dimension ≤ 1 := by
    rw [← AffineVariety.localDimension_eq_dimension Cv q hCirr hqC]
    refine le_trans (localDimension_le_of_localHilbert_le Cv S q q (fun t => ?_)) hSdim
    unfold AffineVariety.localHilbert
    exact TrackA.localLengthAt_antitone _ _ q
      (sup_le_sup_right (by rw [hCideal]; exact hSP) _)
  have hCdim : Cv.dimension = 1 := le_antisymm hCdimle hPdim
  have hCcone : Cv.Subvariety (coneThrough p γ) := by
    show (coneThrough p γ).ideal ≤ Cv.ideal
    rw [hCideal]
    exact (le_sup_right.trans Ideal.le_radical).trans hSP
  have hsub := radialImage_subset_of_cone p γ Cv hCcone
  refine ⟨Cv, hCirr, hCdim, hqC, hCY, hsub, ?_⟩
  by_cases hex : ∃ x ∈ Cv.points, ∃ hx : x ≠ p,
      radialProjection p x hx ≠ radialProjection p q hqp
  · obtain ⟨x, hx, hxp, hne⟩ := hex
    exact radialImage_dimension_one p Cv hCirr γ hγ hγd hsub q x hqC hx hqp hxp (Ne.symm hne)
  · push Not at hex
    exfalso
    have hEw : Ideal.span (E : Set (Poly n)) ≤ pointIdeal w₀ := by
      rw [Ideal.span_le]
      intro e he
      show e ∈ MvPolynomial.vanishingIdeal ℂ ({w₀} : Set (Point n))
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      exact h1 q hqY hq e he
    have hvan : ∀ x ∈ Cv.points, (x - p) i₀ ≠ 0 → ∀ f ∈ pointIdeal w₀,
        eval (((x - p) i₀)⁻¹ • (x - p)) f = 0 := by
      intro x hx hδ f hf
      have hxp : x ≠ p := fun h => hδ (by rw [h, sub_self]; rfl)
      have hmk : Projectivization.mk ℂ (x - p) (sub_ne_zero.mpr hxp) =
          Projectivization.mk ℂ (q - p) hqp0 := hex x hx hxp
      have e1 := (normalized_mk i₀ (x - p) (sub_ne_zero.mpr hxp) hδ).2
      rw [hmk] at e1
      have hφ : ((x - p) i₀)⁻¹ • (x - p) = w₀ := e1.symm.trans hz₀n
      rw [hφ]
      have hf' : f ∈ MvPolynomial.vanishingIdeal ℂ ({w₀} : Set (Point n)) := hf
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mp hf'
    have hb : ∀ t, Cv.localHilbert q t ≤ ((1 : ℕ) : ℕ∞) := by
      intro t
      refine (jets_bound Y hY q hqY hT p i₀ hq E h1 h2 h3 Cv
        (by rw [hCideal]; exact hYS.trans hSP) (pointIdeal w₀) hEw hvan t).trans ?_
      have hsup : pointIdeal w₀ ⊔ pointIdeal w₀ ^ (t+1) = pointIdeal w₀ :=
        sup_eq_left.mpr (Ideal.pow_le_self (by omega))
      rw [hsup, (TrackA.pointQuotientEquiv w₀).toLinearEquiv.finrank_eq, Module.finrank_self]
    have h0 := localDimension_eq_zero_of_bounded Cv q 1 hb
    rw [AffineVariety.localDimension_eq_dimension Cv q hCirr hqC, hCdim] at h0
    exact one_ne_zero h0
end
end DistinctDistances.SparseCones
end
