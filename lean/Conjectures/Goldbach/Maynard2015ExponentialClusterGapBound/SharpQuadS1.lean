import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardQuadS1

/-!
Sharp (1 + eps) upper bound for the Maynard quadratic form Q1 via prime-by-prime
diagonalization, parameterized by arbitrary eps in (0, 1/4] with sufficiently large D.
-/

open Finset BigOperators TZPS

namespace MaynardExpCluster

lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 := Real.add_one_le_exp (-x)
  have heinv : 1 - x ≤ (Real.exp x)⁻¹ := by rw [← Real.exp_neg]; linarith
  have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos x).le
  rw [mul_inv_cancel₀ (Real.exp_pos x).ne'] at hm
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have hprod : (1 - x) * Real.exp x ≤ (1 - x) * (1 + 2 * x) := by
    have hquad : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    linarith
  have hle : Real.exp x ≤ 1 + 2 * x := le_of_mul_le_mul_left hprod hpos
  linarith

private lemma squarefree_lcm_two' {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have hne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hle2 : 2 ≤ (Nat.lcm a b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hne).mp (by simpa [sq] using hpp)
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply] at hle2
  rcases le_max_iff.mp hle2 with ha2 | hb2
  · exact (Nat.squarefree_iff_prime_squarefree.mp ha p hp)
      (by simpa [sq] using (hp.pow_dvd_iff_le_factorization ha.ne_zero).mpr ha2)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hb p hp)
      (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hb.ne_zero).mpr hb2)

private lemma prime_dvd_lcm_two_iff' {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have hmul : Nat.lcm a b ∣ a * b := Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)
    exact hp.dvd_mul.mp (h.trans hmul)
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

private lemma squarefree_finset_lcm' {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, Squarefree (f x)) : Squarefree (s.lcm f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    exact squarefree_lcm_two' (hf a (mem_insert_self a s)) (ih fun x hx => hf x (mem_insert_of_mem hx))

private lemma coprime_finset_lcm' {α : Type*} {W : ℕ} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, Nat.Coprime (f x) W) : Nat.Coprime (s.lcm f) W := by
  have hdvd : s.lcm f ∣ ∏ x ∈ s, f x := Finset.lcm_dvd fun x hx => Finset.dvd_prod_of_mem f hx
  exact (Nat.Coprime.prod_left hf).coprime_dvd_left hdvd

private lemma prime_dvd_finset_lcm_iff' {α : Type*} {p : ℕ} (hp : p.Prime) (s : Finset α) (f : α → ℕ) :
    p ∣ s.lcm f ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    change p ∣ Nat.lcm (f a) (s.lcm f) ↔ ∃ x ∈ insert a s, p ∣ f x
    rw [prime_dvd_lcm_two_iff' hp, ih]
    simp [mem_insert]

private abbrev Tup4 (K : ℕ) :=
  (Fin K → ℕ) × (Fin K × Fin K → ℕ) × (Fin K × Fin K → ℕ) × (Fin K × Fin K → ℕ)

private def Tup4Box (K M W : ℕ) : Finset (Tup4 K) :=
  SqfTupleBox K M W ×ˢ
    (Fintype.piFinset (fun p : Fin K × Fin K => if p.1 ≠ p.2 then CoordSqf M W else {1}) ×ˢ
      (Fintype.piFinset (fun p : Fin K × Fin K => if p.1 < p.2 then CoordSqf M W else {1}) ×ˢ
        Fintype.piFinset (fun p : Fin K × Fin K => if p.1 < p.2 then CoordSqf M W else {1})))

private def tupA {K : ℕ} (v : Tup4 K) (i : Fin K) : ℕ :=
  Nat.lcm (v.1 i)
    (Nat.lcm (Finset.univ.lcm (fun j : Fin K => v.2.1 (i, j)))
      (Nat.lcm (Finset.univ.lcm (fun j : Fin K => v.2.2.1 (i, j)))
        (Finset.univ.lcm (fun j : Fin K => v.2.2.1 (j, i)))))

private def tupB {K : ℕ} (v : Tup4 K) (j : Fin K) : ℕ :=
  Nat.lcm (v.1 j)
    (Nat.lcm (Finset.univ.lcm (fun i : Fin K => v.2.1 (i, j)))
      (Nat.lcm (Finset.univ.lcm (fun i : Fin K => v.2.2.2 (j, i)))
        (Finset.univ.lcm (fun i : Fin K => v.2.2.2 (i, j)))))

private lemma tup4_mem_props {K M W : ℕ} (hM : 1 ≤ M) {v : Tup4 K} (hv : v ∈ Tup4Box K M W) :
    (∀ i, v.1 i ∈ CoordSqf M W) ∧
    (∀ p : Fin K × Fin K, v.2.1 p ∈ CoordSqf M W ∧ (p.1 = p.2 → v.2.1 p = 1)) ∧
    (∀ p : Fin K × Fin K, v.2.2.1 p ∈ CoordSqf M W ∧ (¬ p.1 < p.2 → v.2.2.1 p = 1)) ∧
    (∀ p : Fin K × Fin K, v.2.2.2 p ∈ CoordSqf M W ∧ (¬ p.1 < p.2 → v.2.2.2 p = 1)) := by
  have h1 := mem_product.mp hv
  have h2 := mem_product.mp h1.2
  have h3 := mem_product.mp h2.2
  have h1_mem : 1 ∈ CoordSqf M W :=
    mem_CoordSqf_iff.mpr ⟨le_rfl, hM, squarefree_one, Nat.coprime_one_left W⟩
  refine ⟨fun i => (Fintype.mem_piFinset.mp h1.1) i, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · have hp := Fintype.mem_piFinset.mp h2.1 p
    split_ifs at hp with hne
    · exact ⟨hp, fun h => absurd h hne⟩
    · have h1p := mem_singleton.mp hp; exact ⟨h1p ▸ h1_mem, fun _ => h1p⟩
  · have hp := Fintype.mem_piFinset.mp h3.1 p
    split_ifs at hp with hlt
    · exact ⟨hp, fun h => absurd hlt h⟩
    · have h1p := mem_singleton.mp hp; exact ⟨h1p ▸ h1_mem, fun _ => h1p⟩
  · have hp := Fintype.mem_piFinset.mp h3.2 p
    split_ifs at hp with hlt
    · exact ⟨hp, fun h => absurd hlt h⟩
    · have h1p := mem_singleton.mp hp; exact ⟨h1p ▸ h1_mem, fun _ => h1p⟩

private lemma tupA_props {K M W : ℕ} (hM : 1 ≤ M) {v : Tup4 K} (hv : v ∈ Tup4Box K M W) (i : Fin K) :
    1 ≤ tupA v i ∧ Squarefree (tupA v i) ∧ Nat.Coprime (tupA v i) W := by
  obtain ⟨hg, hs, ht, _⟩ := tup4_mem_props hM hv
  have hsq : Squarefree (tupA v i) := by
    unfold tupA
    refine squarefree_lcm_two' (mem_CoordSqf_iff.mp (hg i)).2.2.1 ?_
    refine squarefree_lcm_two' (squarefree_finset_lcm' _ _ fun j _ => (mem_CoordSqf_iff.mp (hs (i, j)).1).2.2.1) ?_
    exact squarefree_lcm_two' (squarefree_finset_lcm' _ _ fun j _ => (mem_CoordSqf_iff.mp (ht (i, j)).1).2.2.1)
      (squarefree_finset_lcm' _ _ fun j _ => (mem_CoordSqf_iff.mp (ht (j, i)).1).2.2.1)
  have hcop : Nat.Coprime (tupA v i) W := by
    unfold tupA
    have h1 := (mem_CoordSqf_iff.mp (hg i)).2.2.2
    have h2 := coprime_finset_lcm' Finset.univ (fun j : Fin K => v.2.1 (i, j)) fun j _ => (mem_CoordSqf_iff.mp (hs (i, j)).1).2.2.2
    have h3 := coprime_finset_lcm' Finset.univ (fun j : Fin K => v.2.2.1 (i, j)) fun j _ => (mem_CoordSqf_iff.mp (ht (i, j)).1).2.2.2
    have h4 := coprime_finset_lcm' Finset.univ (fun j : Fin K => v.2.2.1 (j, i)) fun j _ => (mem_CoordSqf_iff.mp (ht (j, i)).1).2.2.2
    have hlcm_cop : ∀ a b, Nat.Coprime a W → Nat.Coprime b W → Nat.Coprime (Nat.lcm a b) W := fun a b ha hb =>
      (ha.mul_left hb).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    exact hlcm_cop _ _ h1 (hlcm_cop _ _ h2 (hlcm_cop _ _ h3 h4))
  exact ⟨Nat.pos_of_ne_zero hsq.ne_zero, hsq, hcop⟩

private lemma tupB_props {K M W : ℕ} (hM : 1 ≤ M) {v : Tup4 K} (hv : v ∈ Tup4Box K M W) (j : Fin K) :
    1 ≤ tupB v j ∧ Squarefree (tupB v j) ∧ Nat.Coprime (tupB v j) W := by
  obtain ⟨hg, hs, _, hw⟩ := tup4_mem_props hM hv
  have hsq : Squarefree (tupB v j) := by
    unfold tupB
    refine squarefree_lcm_two' (mem_CoordSqf_iff.mp (hg j)).2.2.1 ?_
    refine squarefree_lcm_two' (squarefree_finset_lcm' _ _ fun i _ => (mem_CoordSqf_iff.mp (hs (i, j)).1).2.2.1) ?_
    exact squarefree_lcm_two' (squarefree_finset_lcm' _ _ fun i _ => (mem_CoordSqf_iff.mp (hw (j, i)).1).2.2.1)
      (squarefree_finset_lcm' _ _ fun i _ => (mem_CoordSqf_iff.mp (hw (i, j)).1).2.2.1)
  have hcop : Nat.Coprime (tupB v j) W := by
    unfold tupB
    have h1 := (mem_CoordSqf_iff.mp (hg j)).2.2.2
    have h2 := coprime_finset_lcm' Finset.univ (fun i : Fin K => v.2.1 (i, j)) fun i _ => (mem_CoordSqf_iff.mp (hs (i, j)).1).2.2.2
    have h3 := coprime_finset_lcm' Finset.univ (fun i : Fin K => v.2.2.2 (j, i)) fun i _ => (mem_CoordSqf_iff.mp (hw (j, i)).1).2.2.2
    have h4 := coprime_finset_lcm' Finset.univ (fun i : Fin K => v.2.2.2 (i, j)) fun i _ => (mem_CoordSqf_iff.mp (hw (i, j)).1).2.2.2
    have hlcm_cop : ∀ a b, Nat.Coprime a W → Nat.Coprime b W → Nat.Coprime (Nat.lcm a b) W := fun a b ha hb =>
      (ha.mul_left hb).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    exact hlcm_cop _ _ h1 (hlcm_cop _ _ h2 (hlcm_cop _ _ h3 h4))
  exact ⟨Nat.pos_of_ne_zero hsq.ne_zero, hsq, hcop⟩

private lemma tupA_dvd_iff {K : ℕ} (v : Tup4 K) (d : Fin K → ℕ) :
    (∀ i : Fin K, tupA v i ∣ d i) ↔
      (∀ i : Fin K, v.1 i ∣ d i) ∧
      (∀ p : Fin K × Fin K, v.2.1 p ∣ d p.1) ∧
      (∀ p : Fin K × Fin K, v.2.2.1 p ∣ d p.1 ∧ v.2.2.1 p ∣ d p.2) := by
  constructor
  · intro h
    refine ⟨fun i => (Nat.dvd_lcm_left _ _).trans (h i),
      fun p => ((Finset.dvd_lcm (mem_univ p.2)).trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))).trans (h p.1),
      fun p => ⟨((Finset.dvd_lcm (mem_univ p.2)).trans ((Nat.dvd_lcm_left _ _).trans ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)))).trans (h p.1),
        ((Finset.dvd_lcm (mem_univ p.1)).trans ((Nat.dvd_lcm_right _ _).trans ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)))).trans (h p.2)⟩⟩
  · rintro ⟨hg, hs, ht⟩ i
    unfold tupA
    refine Nat.lcm_dvd (hg i) (Nat.lcm_dvd (Finset.lcm_dvd fun j _ => hs (i, j))
      (Nat.lcm_dvd (Finset.lcm_dvd fun j _ => (ht (i, j)).1) (Finset.lcm_dvd fun j _ => (ht (j, i)).2)))

private lemma tupB_dvd_iff {K : ℕ} (v : Tup4 K) (e : Fin K → ℕ) :
    (∀ j : Fin K, tupB v j ∣ e j) ↔
      (∀ j : Fin K, v.1 j ∣ e j) ∧
      (∀ p : Fin K × Fin K, v.2.1 p ∣ e p.2) ∧
      (∀ p : Fin K × Fin K, v.2.2.2 p ∣ e p.1 ∧ v.2.2.2 p ∣ e p.2) := by
  constructor
  · intro h
    refine ⟨fun j => (Nat.dvd_lcm_left _ _).trans (h j),
      fun p => ((Finset.dvd_lcm (mem_univ p.1)).trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))).trans (h p.2),
      fun p => ⟨((Finset.dvd_lcm (mem_univ p.2)).trans ((Nat.dvd_lcm_left _ _).trans ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)))).trans (h p.1),
        ((Finset.dvd_lcm (mem_univ p.1)).trans ((Nat.dvd_lcm_right _ _).trans ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)))).trans (h p.2)⟩⟩
  · rintro ⟨hg, hs, hw⟩ j
    unfold tupB
    refine Nat.lcm_dvd (hg j) (Nat.lcm_dvd (Finset.lcm_dvd fun i _ => hs (i, j))
      (Nat.lcm_dvd (Finset.lcm_dvd fun i _ => (hw (j, i)).1) (Finset.lcm_dvd fun i _ => (hw (i, j)).2)))

private noncomputable def tup4Term {K : ℕ} (y : (Fin K → ℕ) → ℝ) (v : Tup4 K) : ℝ :=
  (∏ i : Fin K, ((v.1 i).totient : ℝ)) *
    (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (v.2.1 p) : ℝ) *
      (ArithmeticFunction.moebius (v.2.2.1 p) : ℝ) * (ArithmeticFunction.moebius (v.2.2.2 p) : ℝ)) *
    (y (tupA v) / (∏ i : Fin K, (ArithmeticFunction.moebius (tupA v i) : ℝ) * ((tupA v i).totient : ℝ))) *
    (y (tupB v) / (∏ j : Fin K, (ArithmeticFunction.moebius (tupB v j) : ℝ) * ((tupB v j).totient : ℝ)))

private lemma Q1_eq_sum_Tup4 {K M W : ℕ} (hM : 1 ≤ M) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ SqfTupleBox K M W → y r = 0) :
    Q1 K M W (lambdaOfY K M W y) = ∑ v ∈ Tup4Box K M W, tup4Term y v := by
  set lam := lambdaOfY K M W y
  have hstep1 : ∀ d ∈ SqfTupleBox K M W, ∀ e ∈ SqfTupleBox K M W,
      (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
        lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ))
      else 0) =
      (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
        ∑ v ∈ Tup4Box K M W,
          if (∀ i : Fin K, tupA v i ∣ d i) ∧ (∀ j : Fin K, tupB v j ∣ e j) then
            (∏ i : Fin K, ((v.1 i).totient : ℝ)) *
              (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (v.2.1 p) : ℝ) *
                (ArithmeticFunction.moebius (v.2.2.1 p) : ℝ) * (ArithmeticFunction.moebius (v.2.2.2 p) : ℝ))
          else 0 := by
    intro d hd e he
    have hd' := mem_SqfTupleBox_iff.mp hd
    have he' := mem_SqfTupleBox_iff.mp he
    have hfactor : (∑ v ∈ Tup4Box K M W,
          if (∀ i : Fin K, tupA v i ∣ d i) ∧ (∀ j : Fin K, tupB v j ∣ e j) then
            (∏ i : Fin K, ((v.1 i).totient : ℝ)) *
              (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (v.2.1 p) : ℝ) *
                (ArithmeticFunction.moebius (v.2.2.1 p) : ℝ) * (ArithmeticFunction.moebius (v.2.2.2 p) : ℝ))
          else 0) =
        (∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ)) *
          (∏ p : Fin K × Fin K, if p.1 ≠ p.2 then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) *
          (∏ p : Fin K × Fin K, if p.1 < p.2 then (if Nat.Coprime (d p.1) (d p.2) then (1 : ℝ) else 0) else 1) *
          (∏ p : Fin K × Fin K, if p.1 < p.2 then (if Nat.Coprime (e p.1) (e p.2) then (1 : ℝ) else 0) else 1) := by
      unfold Tup4Box
      simp only [Finset.sum_product]
      have h1 : ∀ g ∈ SqfTupleBox K M W,
          ∀ s ∈ Fintype.piFinset (fun p : Fin K × Fin K => if p.1 ≠ p.2 then CoordSqf M W else {1}),
          ∀ t ∈ Fintype.piFinset (fun p : Fin K × Fin K => if p.1 < p.2 then CoordSqf M W else {1}),
          ∀ w ∈ Fintype.piFinset (fun p : Fin K × Fin K => if p.1 < p.2 then CoordSqf M W else {1}),
          (if (∀ i, tupA (g, s, t, w) i ∣ d i) ∧ (∀ j, tupB (g, s, t, w) j ∣ e j) then
            (∏ i : Fin K, ((g i).totient : ℝ)) *
              (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ) *
                (ArithmeticFunction.moebius (t p) : ℝ) * (ArithmeticFunction.moebius (w p) : ℝ))
          else 0) =
          (∏ i : Fin K, if g i ∣ d i ∧ g i ∣ e i then ((g i).totient : ℝ) else 0) *
          (∏ p : Fin K × Fin K, if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) *
          (∏ p : Fin K × Fin K, if t p ∣ d p.1 ∧ t p ∣ d p.2 then (ArithmeticFunction.moebius (t p) : ℝ) else 0) *
          (∏ p : Fin K × Fin K, if w p ∣ e p.1 ∧ w p ∣ e p.2 then (ArithmeticFunction.moebius (w p) : ℝ) else 0) := by
        intro g _ s _ t _ w _
        have hcond : ((∀ i, tupA (g, s, t, w) i ∣ d i) ∧ (∀ j, tupB (g, s, t, w) j ∣ e j)) ↔
            (∀ i, g i ∣ d i ∧ g i ∣ e i) ∧ (∀ p, s p ∣ d p.1 ∧ s p ∣ e p.2) ∧
            (∀ p, t p ∣ d p.1 ∧ t p ∣ d p.2) ∧ (∀ p, w p ∣ e p.1 ∧ w p ∣ e p.2) := by
          rw [tupA_dvd_iff, tupB_dvd_iff]
          constructor
          · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
            exact ⟨fun i => ⟨h1 i, h4 i⟩, fun p => ⟨h2 p, h5 p⟩, h3, h6⟩
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨⟨fun i => (h1 i).1, fun p => (h2 p).1, h3⟩, ⟨fun j => (h1 j).2, fun p => (h2 p).2, h4⟩⟩
        split_ifs with hc
        · obtain ⟨h1, h2, h3, h4⟩ := hcond.mp hc
          have hg_eq : (∏ i : Fin K, if g i ∣ d i ∧ g i ∣ e i then ((g i).totient : ℝ) else 0) =
              ∏ i : Fin K, ((g i).totient : ℝ) := Finset.prod_congr rfl fun i _ => by simp [h1 i]
          have hs_eq : (∏ p : Fin K × Fin K, if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) =
              ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ) := Finset.prod_congr rfl fun p _ => by simp [h2 p]
          have ht_eq : (∏ p : Fin K × Fin K, if t p ∣ d p.1 ∧ t p ∣ d p.2 then (ArithmeticFunction.moebius (t p) : ℝ) else 0) =
              ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (t p) : ℝ) := Finset.prod_congr rfl fun p _ => by simp [h3 p]
          have hw_eq : (∏ p : Fin K × Fin K, if w p ∣ e p.1 ∧ w p ∣ e p.2 then (ArithmeticFunction.moebius (w p) : ℝ) else 0) =
              ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (w p) : ℝ) := Finset.prod_congr rfl fun p _ => by simp [h4 p]
          rw [hg_eq, hs_eq, ht_eq, hw_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          ring
        · have hnc : ¬ ((∀ i, g i ∣ d i ∧ g i ∣ e i) ∧ (∀ p, s p ∣ d p.1 ∧ s p ∣ e p.2) ∧
            (∀ p, t p ∣ d p.1 ∧ t p ∣ d p.2) ∧ (∀ p, w p ∣ e p.1 ∧ w p ∣ e p.2)) := fun h => hc (hcond.mpr h)
          by_cases hg1 : ∀ i, g i ∣ d i ∧ g i ∣ e i
          · by_cases hs1 : ∀ p, s p ∣ d p.1 ∧ s p ∣ e p.2
            · by_cases ht1 : ∀ p, t p ∣ d p.1 ∧ t p ∣ d p.2
              · have hnw : ¬ ∀ p, w p ∣ e p.1 ∧ w p ∣ e p.2 := fun hw1 => hnc ⟨hg1, hs1, ht1, hw1⟩
                obtain ⟨p0, hp0⟩ := not_forall.mp hnw
                have h0 : (∏ p : Fin K × Fin K, if w p ∣ e p.1 ∧ w p ∣ e p.2 then (ArithmeticFunction.moebius (w p) : ℝ) else 0) = 0 :=
                  Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte])
                rw [h0, mul_zero]
              · have ⟨p0, hp0⟩ : ∃ p, ¬ (t p ∣ d p.1 ∧ t p ∣ d p.2) := not_forall.mp ht1
                have h0 : (∏ p : Fin K × Fin K, if t p ∣ d p.1 ∧ t p ∣ d p.2 then (ArithmeticFunction.moebius (t p) : ℝ) else 0) = 0 :=
                  Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte])
                rw [h0, mul_zero, zero_mul]
            · have ⟨p0, hp0⟩ : ∃ p, ¬ (s p ∣ d p.1 ∧ s p ∣ e p.2) := not_forall.mp hs1
              have h0 : (∏ p : Fin K × Fin K, if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) = 0 :=
                Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte])
              rw [h0, mul_zero, zero_mul, zero_mul]
          · have ⟨i0, hi0⟩ : ∃ i, ¬ (g i ∣ d i ∧ g i ∣ e i) := not_forall.mp hg1
            have h0 : (∏ i : Fin K, if g i ∣ d i ∧ g i ∣ e i then ((g i).totient : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (mem_univ i0) (by simp only [hi0, ↓reduceIte])
            rw [h0, zero_mul, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht =>
        Finset.sum_congr rfl fun w hw => h1 g hg s hs t ht w hw]
      have hfactor4 : ∀ (A : Finset (Fin K → ℕ)) (B C D : Finset (Fin K × Fin K → ℕ))
          (fA : (Fin K → ℕ) → ℝ) (fB fC fD : (Fin K × Fin K → ℕ) → ℝ),
          (∑ g ∈ A, ∑ s ∈ B, ∑ t ∈ C, ∑ w ∈ D, fA g * fB s * fC t * fD w) =
          (∑ g ∈ A, fA g) * (∑ s ∈ B, fB s) * (∑ t ∈ C, fC t) * (∑ w ∈ D, fD w) := by
        intro A B C D fA fB fC fD
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul]
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
      rw [hfactor4]
      have hG : (∑ g ∈ SqfTupleBox K M W, ∏ i : Fin K, if g i ∣ d i ∧ g i ∣ e i then ((g i).totient : ℝ) else 0) =
          ∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ) := by
        unfold SqfTupleBox
        rw [← Finset.prod_univ_sum (t := fun _ : Fin K => CoordSqf M W)
          (f := fun (i : Fin K) (a : ℕ) => if a ∣ d i ∧ a ∣ e i then (a.totient : ℝ) else 0)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        have hfeq : (CoordSqf M W).filter (fun a => a ∣ d i ∧ a ∣ e i) = (Nat.gcd (d i) (e i)).divisors := by
          ext a; simp only [mem_filter, mem_CoordSqf_iff, Nat.mem_divisors, Nat.dvd_gcd_iff]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left (e i) (hd' i).1).ne'⟩
          · rintro ⟨⟨h1, h2⟩, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (hd' i).1, (Nat.le_of_dvd (hd' i).1 h1).trans (hd' i).2.1,
              squarefree_of_dvd (hd' i).2.2.1 h1, (hd' i).2.2.2.coprime_dvd_left h1⟩, h1, h2⟩
        rw [hfeq]
        exact_mod_cast Nat.sum_totient (Nat.gcd (d i) (e i))
      have hS : (∑ s ∈ Fintype.piFinset (fun p : Fin K × Fin K => if p.1 ≠ p.2 then CoordSqf M W else {1}),
            ∏ p : Fin K × Fin K, if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) =
          ∏ p : Fin K × Fin K, if p.1 ≠ p.2 then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1 := by
        rw [← Finset.prod_univ_sum
          (t := fun p : Fin K × Fin K => if p.1 ≠ p.2 then CoordSqf M W else {1})
          (f := fun (p : Fin K × Fin K) (x : ℕ) => if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0)]
        refine Finset.prod_congr rfl fun p _ => ?_
        by_cases heq : p.1 = p.2
        · simp [heq]
        · have h1 : (if p.1 ≠ p.2 then CoordSqf M W else {1}) = CoordSqf M W := by simp [heq]
          have h2 : (if p.1 ≠ p.2 then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) =
              if Nat.Coprime (d p.1) (e p.2) then 1 else 0 := by simp [heq]
          rw [h1, h2, ← Finset.sum_filter]
          exact sum_moebius_common_divisors_CoordSqf ((Fintype.mem_piFinset.mp hd) p.1) ((Fintype.mem_piFinset.mp he) p.2)
      have hT : (∑ t ∈ Fintype.piFinset (fun p : Fin K × Fin K => if p.1 < p.2 then CoordSqf M W else {1}),
            ∏ p : Fin K × Fin K, if t p ∣ d p.1 ∧ t p ∣ d p.2 then (ArithmeticFunction.moebius (t p) : ℝ) else 0) =
          ∏ p : Fin K × Fin K, if p.1 < p.2 then (if Nat.Coprime (d p.1) (d p.2) then (1 : ℝ) else 0) else 1 := by
        rw [← Finset.prod_univ_sum
          (t := fun p : Fin K × Fin K => if p.1 < p.2 then CoordSqf M W else {1})
          (f := fun (p : Fin K × Fin K) (x : ℕ) => if x ∣ d p.1 ∧ x ∣ d p.2 then (ArithmeticFunction.moebius x : ℝ) else 0)]
        refine Finset.prod_congr rfl fun p _ => ?_
        by_cases hlt : p.1 < p.2
        · simp only [hlt, ↓reduceIte]
          rw [← Finset.sum_filter]
          exact sum_moebius_common_divisors_CoordSqf ((Fintype.mem_piFinset.mp hd) p.1) ((Fintype.mem_piFinset.mp hd) p.2)
        · simp [hlt]
      have hW_s : (∑ w ∈ Fintype.piFinset (fun p : Fin K × Fin K => if p.1 < p.2 then CoordSqf M W else {1}),
            ∏ p : Fin K × Fin K, if w p ∣ e p.1 ∧ w p ∣ e p.2 then (ArithmeticFunction.moebius (w p) : ℝ) else 0) =
          ∏ p : Fin K × Fin K, if p.1 < p.2 then (if Nat.Coprime (e p.1) (e p.2) then (1 : ℝ) else 0) else 1 := by
        rw [← Finset.prod_univ_sum
          (t := fun p : Fin K × Fin K => if p.1 < p.2 then CoordSqf M W else {1})
          (f := fun (p : Fin K × Fin K) (x : ℕ) => if x ∣ e p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0)]
        refine Finset.prod_congr rfl fun p _ => ?_
        by_cases hlt : p.1 < p.2
        · simp only [hlt, ↓reduceIte]
          rw [← Finset.sum_filter]
          exact sum_moebius_common_divisors_CoordSqf ((Fintype.mem_piFinset.mp he) p.1) ((Fintype.mem_piFinset.mp he) p.2)
        · simp [hlt]
      rw [hG, hS, hT, hW_s]
    rw [hfactor]
    have hcop_iff : (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v)) ↔
        (∀ p : Fin K × Fin K, p.1 ≠ p.2 → Nat.Coprime (d p.1) (e p.2)) ∧
        (∀ p : Fin K × Fin K, p.1 < p.2 → Nat.Coprime (d p.1) (d p.2)) ∧
        (∀ p : Fin K × Fin K, p.1 < p.2 → Nat.Coprime (e p.1) (e p.2)) := by
      constructor
      · intro h
        refine ⟨fun p hne => (h p.1 p.2 hne).coprime_dvd_left (dvd_mul_right _ _) |>.coprime_dvd_right (dvd_mul_left _ _),
          fun p hlt => (h p.1 p.2 (ne_of_lt hlt)).coprime_dvd_left (dvd_mul_right _ _) |>.coprime_dvd_right (dvd_mul_right _ _),
          fun p hlt => (h p.1 p.2 (ne_of_lt hlt)).coprime_dvd_left (dvd_mul_left _ _) |>.coprime_dvd_right (dvd_mul_left _ _)⟩
      · rintro ⟨hs, ht, hw⟩ u v hne
        have hdd : Nat.Coprime (d u) (d v) := by
          rcases lt_or_gt_of_ne hne with h | h
          · exact ht (u, v) h
          · exact (ht (v, u) h).symm
        have hee : Nat.Coprime (e u) (e v) := by
          rcases lt_or_gt_of_ne hne with h | h
          · exact hw (u, v) h
          · exact (hw (v, u) h).symm
        exact (hdd.mul_right (hs (u, v) hne)).mul_left ((hs (v, u) hne.symm).symm.mul_right hee)
    split_ifs with hcop
    · obtain ⟨hs, ht, hw⟩ := hcop_iff.mp hcop
      have h1 : (∏ p : Fin K × Fin K, if p.1 ≠ p.2 then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) = 1 := by
        refine Finset.prod_eq_one fun p _ => ?_
        by_cases h : p.1 ≠ p.2
        · simp [h, hs p h]
        · simp [h]
      have h2 : (∏ p : Fin K × Fin K, if p.1 < p.2 then (if Nat.Coprime (d p.1) (d p.2) then (1 : ℝ) else 0) else 1) = 1 := by
        refine Finset.prod_eq_one fun p _ => ?_
        by_cases h : p.1 < p.2
        · simp [h, ht p h]
        · simp [h]
      have h3 : (∏ p : Fin K × Fin K, if p.1 < p.2 then (if Nat.Coprime (e p.1) (e p.2) then (1 : ℝ) else 0) else 1) = 1 := by
        refine Finset.prod_eq_one fun p _ => ?_
        by_cases h : p.1 < p.2
        · simp [h, hw p h]
        · simp [h]
      rw [h1, h2, h3, mul_one, mul_one, mul_one]
      have hlcm_eq : (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) * (∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ)) =
          (∏ i : Fin K, (d i : ℝ)) * (∏ i : Fin K, (e i : ℝ)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have h := Nat.gcd_mul_lcm (d i) (e i)
        have hR : ((Nat.gcd (d i) (e i) : ℕ) : ℝ) * ((Nat.lcm (d i) (e i) : ℕ) : ℝ) = (d i : ℝ) * (e i : ℝ) := by
          exact_mod_cast h
        linarith
      have hd0 : (∏ i : Fin K, (d i : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (show d i ≠ 0 by have := (hd' i).1; omega)
      have he0 : (∏ i : Fin K, (e i : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (show e i ≠ 0 by have := (he' i).1; omega)
      have hl0 : (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
        exact_mod_cast Nat.lcm_ne_zero (by have := (hd' i).1; omega) (by have := (he' i).1; omega)
      field_simp [hd0, he0, hl0]
      have hre : lam d * lam e * ((∏ i : Fin K, (d i : ℝ)) * (∏ i : Fin K, (e i : ℝ))) =
          lam d * lam e * ((∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) * (∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ))) := by
        rw [hlcm_eq]
      linarith only [hre]
    · have hnc : ¬ ((∀ p : Fin K × Fin K, p.1 ≠ p.2 → Nat.Coprime (d p.1) (e p.2)) ∧
          (∀ p : Fin K × Fin K, p.1 < p.2 → Nat.Coprime (d p.1) (d p.2)) ∧
          (∀ p : Fin K × Fin K, p.1 < p.2 → Nat.Coprime (e p.1) (e p.2))) := fun h => hcop (hcop_iff.mpr h)
      by_cases hs : ∀ p : Fin K × Fin K, p.1 ≠ p.2 → Nat.Coprime (d p.1) (e p.2)
      · by_cases ht : ∀ p : Fin K × Fin K, p.1 < p.2 → Nat.Coprime (d p.1) (d p.2)
        · have hnw : ¬ ∀ p : Fin K × Fin K, p.1 < p.2 → Nat.Coprime (e p.1) (e p.2) := fun hw => hnc ⟨hs, ht, hw⟩
          obtain ⟨p0, hp0⟩ := not_forall.mp hnw
          obtain ⟨hp1, hp2⟩ := not_imp.mp hp0
          have h0 : (∏ p : Fin K × Fin K, if p.1 < p.2 then (if Nat.Coprime (e p.1) (e p.2) then (1 : ℝ) else 0) else 1) = 0 :=
            Finset.prod_eq_zero (mem_univ p0) (by simp only [hp1, hp2, ↓reduceIte])
          rw [h0, mul_zero, mul_zero]
        · obtain ⟨p0, hp0⟩ := not_forall.mp ht
          obtain ⟨hp1, hp2⟩ := not_imp.mp hp0
          have h0 : (∏ p : Fin K × Fin K, if p.1 < p.2 then (if Nat.Coprime (d p.1) (d p.2) then (1 : ℝ) else 0) else 1) = 0 :=
            Finset.prod_eq_zero (mem_univ p0) (by simp only [hp1, hp2, ↓reduceIte])
          rw [h0, mul_zero, zero_mul, mul_zero]
      · obtain ⟨p0, hp0⟩ := not_forall.mp hs
        obtain ⟨hp1, hp2⟩ := not_imp.mp hp0
        have h0 : (∏ p : Fin K × Fin K, if p.1 ≠ p.2 then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) = 0 :=
          Finset.prod_eq_zero (mem_univ p0) (by simp [hp1, hp2])
        rw [h0, mul_zero, zero_mul, zero_mul, mul_zero]
  unfold Q1
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hstep1 d hd e he]
  have hswap1 : (∑ d ∈ SqfTupleBox K M W, ∑ e ∈ SqfTupleBox K M W,
        (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
          ∑ v ∈ Tup4Box K M W,
            if (∀ i : Fin K, tupA v i ∣ d i) ∧ (∀ j : Fin K, tupB v j ∣ e j) then
              (∏ i : Fin K, ((v.1 i).totient : ℝ)) *
                (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (v.2.1 p) : ℝ) *
                  (ArithmeticFunction.moebius (v.2.2.1 p) : ℝ) * (ArithmeticFunction.moebius (v.2.2.2 p) : ℝ))
            else 0) =
      ∑ v ∈ Tup4Box K M W,
        (∏ i : Fin K, ((v.1 i).totient : ℝ)) *
          (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (v.2.1 p) : ℝ) *
            (ArithmeticFunction.moebius (v.2.2.1 p) : ℝ) * (ArithmeticFunction.moebius (v.2.2.2 p) : ℝ)) *
          (∑ d ∈ (SqfTupleBox K M W).filter (fun d => ∀ i : Fin K, tupA v i ∣ d i), lam d / (∏ i : Fin K, (d i : ℝ))) *
          (∑ e ∈ (SqfTupleBox K M W).filter (fun e => ∀ j : Fin K, tupB v j ∣ e j), lam e / (∏ j : Fin K, (e j : ℝ))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm2 : (∑ e ∈ SqfTupleBox K M W, ∑ d ∈ SqfTupleBox K M W, ∑ v ∈ Tup4Box K M W,
          (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
            (if (∀ i : Fin K, tupA v i ∣ d i) ∧ (∀ j : Fin K, tupB v j ∣ e j) then
              (∏ i : Fin K, ((v.1 i).totient : ℝ)) *
                (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (v.2.1 p) : ℝ) *
                  (ArithmeticFunction.moebius (v.2.2.1 p) : ℝ) * (ArithmeticFunction.moebius (v.2.2.2 p) : ℝ))
            else 0)) =
        ∑ v ∈ Tup4Box K M W, ∑ e ∈ SqfTupleBox K M W, ∑ d ∈ SqfTupleBox K M W,
          (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
            (if (∀ i : Fin K, tupA v i ∣ d i) ∧ (∀ j : Fin K, tupB v j ∣ e j) then
              (∏ i : Fin K, ((v.1 i).totient : ℝ)) *
                (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (v.2.1 p) : ℝ) *
                  (ArithmeticFunction.moebius (v.2.2.1 p) : ℝ) * (ArithmeticFunction.moebius (v.2.2.2 p) : ℝ))
            else 0) := by
      calc
        _ = ∑ e ∈ SqfTupleBox K M W, ∑ v ∈ Tup4Box K M W, ∑ d ∈ SqfTupleBox K M W, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hcomm2]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases heB : ∀ j : Fin K, tupB v j ∣ e j
    · simp only [heB, implies_true, ↓reduceIte, and_true, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    · simp only [heB, ↓reduceIte, and_false, mul_zero, Finset.sum_const_zero]
  rw [hswap1]
  refine Finset.sum_congr rfl fun v hv => ?_
  unfold tup4Term
  have hA := tupA_props hM hv
  have hB := tupB_props hM hv
  rw [sum_lambdaOfY_div_eq y hy_supp (tupA v) (fun i => (hA i).1) (fun i => (hA i).2.1) (fun i => (hA i).2.2),
      sum_lambdaOfY_div_eq y hy_supp (tupB v) (fun j => (hB j).1) (fun j => (hB j).2.1) (fun j => (hB j).2.2)]

private def badPrimes {K : ℕ} (M D : ℕ) (v : Tup4 K) : Finset ℕ :=
  ((Finset.Icc (D + 1) M).filter Nat.Prime).filter (fun p =>
    (∃ q : Fin K × Fin K, p ∣ v.2.1 q) ∨
    (∃ q : Fin K × Fin K, p ∣ v.2.2.1 q) ∨
    (∃ q : Fin K × Fin K, p ∣ v.2.2.2 q) ∨
    (∃ i j : Fin K, i ≠ j ∧ p ∣ v.1 i ∧ p ∣ v.1 j))

private lemma tup4_good_sum {K M D : ℕ} (hM : 1 ≤ M) (y : (Fin K → ℕ) → ℝ) :
    (∑ v ∈ (Tup4Box K M (primorial D)).filter (fun v => badPrimes M D v = ∅), tup4Term y v) =
      D_sqf K M (primorial D) y := by
  set W := primorial D
  let emb : (Fin K → ℕ) → Tup4 K := fun u => (u, fun _ => 1, fun _ => 1, fun _ => 1)
  have hbij : (Tup4Box K M W).filter (fun v => badPrimes M D v = ∅) =
      ((SqfTupleBox K M W).filter (fun u => Squarefree (∏ i : Fin K, u i))).image emb := by
    ext v
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hv, hbad⟩
      obtain ⟨hg, hs, ht, hw⟩ := tup4_mem_props hM hv
      have hno_p : ∀ p : ℕ, p.Prime → ∀ a ∈ CoordSqf M W, p ∣ a → p ∈ (Finset.Icc (D + 1) M).filter Nat.Prime := by
        intro p hp a ha hpa
        have ha' := mem_CoordSqf_iff.mp ha
        have hp_gt : D < p := by
          by_contra hle
          exact hp.not_dvd_one (ha'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpa ((prime_dvd_primorial_iff hp).mpr (by omega)))
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd (by omega) hpa).trans ha'.2.1⟩, hp⟩
      have hs1 : v.2.1 = fun _ => 1 := by
        funext q
        by_contra hne1
        have hp := Nat.minFac_prime hne1
        have hpd := Nat.minFac_dvd (v.2.1 q)
        have hmem : (v.2.1 q).minFac ∈ badPrimes M D v :=
          mem_filter.mpr ⟨hno_p _ hp _ (hs q).1 hpd, Or.inl ⟨q, hpd⟩⟩
        rw [hbad] at hmem; exact Finset.notMem_empty _ hmem
      have ht1 : v.2.2.1 = fun _ => 1 := by
        funext q
        by_contra hne1
        have hp := Nat.minFac_prime hne1
        have hpd := Nat.minFac_dvd (v.2.2.1 q)
        have hmem : (v.2.2.1 q).minFac ∈ badPrimes M D v :=
          mem_filter.mpr ⟨hno_p _ hp _ (ht q).1 hpd, Or.inr (Or.inl ⟨q, hpd⟩)⟩
        rw [hbad] at hmem; exact Finset.notMem_empty _ hmem
      have hw1 : v.2.2.2 = fun _ => 1 := by
        funext q
        by_contra hne1
        have hp := Nat.minFac_prime hne1
        have hpd := Nat.minFac_dvd (v.2.2.2 q)
        have hmem : (v.2.2.2 q).minFac ∈ badPrimes M D v :=
          mem_filter.mpr ⟨hno_p _ hp _ (hw q).1 hpd, Or.inr (Or.inr (Or.inl ⟨q, hpd⟩))⟩
        rw [hbad] at hmem; exact Finset.notMem_empty _ hmem
      have hpair : ∀ i j : Fin K, i ≠ j → Nat.Coprime (v.1 i) (v.1 j) := by
        intro i j hne
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        have hp := Nat.minFac_prime hne1
        have hpg := Nat.minFac_dvd (Nat.gcd (v.1 i) (v.1 j))
        have hpi := hpg.trans (Nat.gcd_dvd_left _ _)
        have hpj := hpg.trans (Nat.gcd_dvd_right _ _)
        have hmem : (Nat.gcd (v.1 i) (v.1 j)).minFac ∈ badPrimes M D v :=
          mem_filter.mpr ⟨hno_p _ hp _ (hg i) hpi, Or.inr (Or.inr (Or.inr ⟨i, j, hne, hpi, hpj⟩))⟩
        rw [hbad] at hmem; exact Finset.notMem_empty _ hmem
      have hsq_prod : Squarefree (∏ i : Fin K, v.1 i) :=
        squarefree_prod_of_pairwise_coprime (fun i => (mem_CoordSqf_iff.mp (hg i)).2.2.1) hpair
      refine ⟨v.1, ⟨(mem_product.mp hv).1, hsq_prod⟩, ?_⟩
      cases v with | mk g rest =>
      cases rest with | mk s rest2 =>
      cases rest2 with | mk t w =>
      dsimp only [emb] at hs1 ht1 hw1 ⊢
      rw [hs1, ht1, hw1]
    · rintro ⟨u, ⟨hu_box, hu_sq⟩, rfl⟩
      have hM1 : 1 ∈ CoordSqf M W :=
        mem_CoordSqf_iff.mpr ⟨le_rfl, hM, squarefree_one, Nat.coprime_one_left W⟩
      refine ⟨?_, ?_⟩
      · unfold Tup4Box
        refine mem_product.mpr ⟨hu_box, mem_product.mpr ⟨?_, mem_product.mpr ⟨?_, ?_⟩⟩⟩
        · rw [Fintype.mem_piFinset]; intro p; dsimp only [emb]; split_ifs
          · exact hM1
          · exact mem_singleton_self 1
        · rw [Fintype.mem_piFinset]; intro p; dsimp only [emb]; split_ifs
          · exact hM1
          · exact mem_singleton_self 1
        · rw [Fintype.mem_piFinset]; intro p; dsimp only [emb]; split_ifs
          · exact hM1
          · exact mem_singleton_self 1
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpI, hdisj⟩ := mem_filter.mp hp
        have hpp : p.Prime := (mem_filter.mp hpI).2
        rcases hdisj with ⟨q, h⟩ | ⟨q, h⟩ | ⟨q, h⟩ | ⟨i, j, hne, hi, hj⟩
        · exact hpp.not_dvd_one h
        · exact hpp.not_dvd_one h
        · exact hpp.not_dvd_one h
        · have hcop := pairwise_coprime_of_squarefree_prod hu_sq i j hne
          exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hi hj)
  rw [hbij, Finset.sum_image (fun u1 _ u2 _ heq => congrArg Prod.fst heq)]
  unfold D_sqf
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := mem_SqfTupleBox_iff.mp (mem_filter.mp hu).1
  have hlcm1 : Finset.univ.lcm (fun _ : Fin K => (1 : ℕ)) = 1 :=
    Nat.dvd_one.mp (Finset.lcm_dvd fun _ _ => dvd_refl 1)
  have hA : tupA (emb u) = u := by
    funext i; unfold tupA emb; simp [hlcm1]
  have hB : tupB (emb u) = u := by
    funext j; unfold tupB emb; simp [hlcm1]
  unfold tup4Term
  rw [hA, hB]
  simp only [emb, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one, Finset.prod_const_one]
  have hmu_sq : (∏ i : Fin K, (ArithmeticFunction.moebius (u i) : ℝ)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => moebius_sq_of_squarefree (hu' i).2.2.1
  have hmu_ne0 : (∏ i : Fin K, (ArithmeticFunction.moebius (u i) : ℝ)) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hmu_sq; norm_num at hmu_sq
  have hphi_ne0 : (∏ i : Fin K, ((u i).totient : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.totient_pos.mpr (hu' i).1).ne'
  rw [Finset.prod_mul_distrib]
  field_simp [hmu_ne0, hphi_ne0]
  nlinarith only [hmu_sq]

private lemma prime_dvd_tupA_iff {K : ℕ} {p : ℕ} (hp : p.Prime) (v : Tup4 K) (i : Fin K) :
    p ∣ tupA v i ↔ p ∣ v.1 i ∨ (∃ j : Fin K, p ∣ v.2.1 (i, j)) ∨
      (∃ j : Fin K, p ∣ v.2.2.1 (i, j)) ∨ (∃ j : Fin K, p ∣ v.2.2.1 (j, i)) := by
  unfold tupA
  simp only [prime_dvd_lcm_two_iff' hp, prime_dvd_finset_lcm_iff' hp, mem_univ, true_and]

private lemma prime_dvd_tupB_iff {K : ℕ} {p : ℕ} (hp : p.Prime) (v : Tup4 K) (j : Fin K) :
    p ∣ tupB v j ↔ p ∣ v.1 j ∨ (∃ i : Fin K, p ∣ v.2.1 (i, j)) ∨
      (∃ i : Fin K, p ∣ v.2.2.2 (j, i)) ∨ (∃ i : Fin K, p ∣ v.2.2.2 (i, j)) := by
  unfold tupB
  simp only [prime_dvd_lcm_two_iff' hp, prime_dvd_finset_lcm_iff' hp, mem_univ, true_and]

private lemma totient_prod_eq_prime_powers {K M D : ℕ} {a : Fin K → ℕ}
    (ha_sq : ∀ i, Squarefree (a i))
    (ha_pf : ∀ i, (a i).primeFactors ⊆ (Finset.Icc (D + 1) M).filter Nat.Prime) :
    (∏ i : Fin K, ((a i).totient : ℝ)) =
      ∏ p ∈ (Finset.Icc (D + 1) M).filter Nat.Prime,
        ((p : ℝ) - 1) ^ ((Finset.univ.filter (fun i : Fin K => p ∣ a i)).card) := by
  set P := (Finset.Icc (D + 1) M).filter Nat.Prime
  have hcoord : ∀ i : Fin K, ((a i).totient : ℝ) =
      ∏ p ∈ P, if p ∣ a i then ((p : ℝ) - 1) else 1 := by
    intro i
    rw [totient_eq_prod_primeFactors (ha_sq i) (ha_sq i).ne_zero]
    push_cast
    rw [← Finset.prod_filter]
    have hfeq : P.filter (fun p => p ∣ a i) = (a i).primeFactors := by
      ext p; simp only [mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpP, hpa⟩; exact ⟨(mem_filter.mp hpP).2, hpa, (ha_sq i).ne_zero⟩
      · rintro ⟨hpp, hpa, _⟩
        exact ⟨ha_pf i (Nat.mem_primeFactors.mpr ⟨hpp, hpa, (ha_sq i).ne_zero⟩), hpa⟩
    rw [hfeq]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
  rw [Finset.prod_congr rfl fun i _ => hcoord i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const]

private lemma tup4_bad_pointwise {K M D : ℕ} (hM : 1 ≤ M)
    (y : (Fin K → ℕ) → ℝ) (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    {v : Tup4 K} (hv : v ∈ Tup4Box K M (primorial D)) :
    let u : Fin K → ℕ := fun i => ∏ p ∈ (v.1 i).primeFactors \ badPrimes M D v, p
    u ∈ (SqfTupleBox K M (primorial D)).filter (fun u => Squarefree (∏ i : Fin K, u i)) ∧
    |tup4Term y v| ≤
      ((y u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ))) *
        ∏ p ∈ badPrimes M D v, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
  intro u
  set W := primorial D
  set P := (Finset.Icc (D + 1) M).filter Nat.Prime
  set S := badPrimes M D v
  obtain ⟨hg, hs, ht, hw⟩ := tup4_mem_props hM hv
  have hA := tupA_props hM hv
  have hB := tupB_props hM hv
  have hcoord_pf : ∀ a ∈ CoordSqf M W, a.primeFactors ⊆ P := by
    intro a ha p hp
    have ha' := mem_CoordSqf_iff.mp ha
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpa := Nat.dvd_of_mem_primeFactors hp
    have hp_gt : D < p := by
      by_contra hle
      exact hpp.not_dvd_one (ha'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpa ((prime_dvd_primorial_iff hpp).mpr (by omega)))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd (by omega) hpa).trans ha'.2.1⟩, hpp⟩
  have hu_dvd_g : ∀ i : Fin K, u i ∣ v.1 i := fun i => by
    have hrad := Nat.prod_primeFactors_of_squarefree (mem_CoordSqf_iff.mp (hg i)).2.2.1
    rw [← hrad]
    exact Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset
  have hu_box : u ∈ SqfTupleBox K M W := by
    rw [mem_SqfTupleBox_iff]; intro i
    have hgi := mem_CoordSqf_iff.mp (hg i)
    exact ⟨Nat.pos_of_dvd_of_pos (hu_dvd_g i) hgi.1, (Nat.le_of_dvd hgi.1 (hu_dvd_g i)).trans hgi.2.1,
      squarefree_of_dvd hgi.2.2.1 (hu_dvd_g i), hgi.2.2.2.coprime_dvd_left (hu_dvd_g i)⟩
  have hu_pf : ∀ i : Fin K, (u i).primeFactors = (v.1 i).primeFactors \ S := fun i => by
    have hui_ne0 : u i ≠ 0 := (mem_SqfTupleBox_iff.mp hu_box i).2.2.1.ne_zero
    ext p; rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpp, hpu, _⟩
      obtain ⟨q, hqs, hqp⟩ := (prime_dvd_finset_prod_iff hpp _ _).mp hpu
      have hqp' := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hqs).1
      exact ((Nat.prime_dvd_prime_iff_eq hpp hqp').mp hqp) ▸ hqs
    · intro hp
      exact ⟨Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1, Finset.dvd_prod_of_mem id hp, hui_ne0⟩
  have hu_sq_prod : Squarefree (∏ i : Fin K, u i) := by
    refine squarefree_prod_of_pairwise_coprime (fun i => (mem_SqfTupleBox_iff.mp hu_box i).2.2.1) ?_
    intro i j hne
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    have hmin := Nat.minFac_prime hne1
    have hpg := Nat.minFac_dvd (Nat.gcd (u i) (u j))
    have hpi := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpj := hpg.trans (Nat.gcd_dvd_right _ _)
    have hpi_pf : (Nat.gcd (u i) (u j)).minFac ∈ (u i).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmin, hpi, (mem_SqfTupleBox_iff.mp hu_box i).2.2.1.ne_zero⟩
    have hpj_pf : (Nat.gcd (u i) (u j)).minFac ∈ (u j).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmin, hpj, (mem_SqfTupleBox_iff.mp hu_box j).2.2.1.ne_zero⟩
    rw [hu_pf i] at hpi_pf
    rw [hu_pf j] at hpj_pf
    have hmemS : (Nat.gcd (u i) (u j)).minFac ∈ S :=
      mem_filter.mpr ⟨hcoord_pf _ (hg i) (mem_sdiff.mp hpi_pf).1,
        Or.inr (Or.inr (Or.inr ⟨i, j, hne, Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hpi_pf).1,
          Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hpj_pf).1⟩))⟩
    exact (mem_sdiff.mp hpi_pf).2 hmemS
  refine ⟨mem_filter.mpr ⟨hu_box, hu_sq_prod⟩, ?_⟩
  have hyA_le : y (tupA v) ≤ y u := by
    have hmul : tupA v = fun i => u i * (tupA v i / u i) := by
      funext i; exact (Nat.mul_div_cancel' ((hu_dvd_g i).trans (Nat.dvd_lcm_left _ _))).symm
    rw [hmul]
    exact hy_dec u (fun i => tupA v i / u i) fun i =>
      Nat.div_pos (Nat.le_of_dvd (hA i).1 ((hu_dvd_g i).trans (Nat.dvd_lcm_left _ _)))
        (mem_SqfTupleBox_iff.mp hu_box i).1
  have hyB_le : y (tupB v) ≤ y u := by
    have hmul : tupB v = fun i => u i * (tupB v i / u i) := by
      funext i; exact (Nat.mul_div_cancel' ((hu_dvd_g i).trans (Nat.dvd_lcm_left _ _))).symm
    rw [hmul]
    exact hy_dec u (fun i => tupB v i / u i) fun i =>
      Nat.div_pos (Nat.le_of_dvd (hB i).1 ((hu_dvd_g i).trans (Nat.dvd_lcm_left _ _)))
        (mem_SqfTupleBox_iff.mp hu_box i).1
  have habs_mu : ∀ m : ℕ, Squarefree m → |(ArithmeticFunction.moebius m : ℝ)| = 1 := fun m hm => by
    have hsq := moebius_sq_of_squarefree hm
    nlinarith only [sq_abs (ArithmeticFunction.moebius m : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius m : ℝ)]
  have hterm_abs : |tup4Term y v| =
      (∏ i : Fin K, ((v.1 i).totient : ℝ)) /
        ((∏ i : Fin K, ((tupA v i).totient : ℝ)) * (∏ j : Fin K, ((tupB v j).totient : ℝ))) *
      (y (tupA v) * y (tupB v)) := by
    unfold tup4Term
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _),
        abs_of_nonneg (hy_nn _), abs_of_nonneg (hy_nn _),
        Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
    have hmu1 : (∏ p : Fin K × Fin K, |(ArithmeticFunction.moebius (v.2.1 p) : ℝ) *
        (ArithmeticFunction.moebius (v.2.2.1 p) : ℝ) * (ArithmeticFunction.moebius (v.2.2.2 p) : ℝ)|) = 1 := by
      refine Finset.prod_eq_one fun p _ => ?_
      rw [abs_mul, abs_mul,
          habs_mu _ (mem_CoordSqf_iff.mp (hs p).1).2.2.1,
          habs_mu _ (mem_CoordSqf_iff.mp (ht p).1).2.2.1,
          habs_mu _ (mem_CoordSqf_iff.mp (hw p).1).2.2.1]
      ring
    have hmuA : (∏ i : Fin K, |(ArithmeticFunction.moebius (tupA v i) : ℝ) * ((tupA v i).totient : ℝ)|) =
        ∏ i : Fin K, ((tupA v i).totient : ℝ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [abs_mul, habs_mu _ (hA i).2.1, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hmuB : (∏ j : Fin K, |(ArithmeticFunction.moebius (tupB v j) : ℝ) * ((tupB v j).totient : ℝ)|) =
        ∏ j : Fin K, ((tupB v j).totient : ℝ) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [abs_mul, habs_mu _ (hB j).2.1, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hmu1, mul_one, hmuA, hmuB]; ring
  rw [hterm_abs]
  have hA_pf : ∀ i : Fin K, (tupA v i).primeFactors ⊆ P := fun i p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rw [prime_dvd_tupA_iff hpp v i] at hpd
    rcases hpd with h | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩
    · exact hcoord_pf _ (hg i) (Nat.mem_primeFactors.mpr ⟨hpp, h, (mem_CoordSqf_iff.mp (hg i)).2.2.1.ne_zero⟩)
    · exact hcoord_pf _ (hs (i, j)).1 (Nat.mem_primeFactors.mpr ⟨hpp, h, (mem_CoordSqf_iff.mp (hs (i, j)).1).2.2.1.ne_zero⟩)
    · exact hcoord_pf _ (ht (i, j)).1 (Nat.mem_primeFactors.mpr ⟨hpp, h, (mem_CoordSqf_iff.mp (ht (i, j)).1).2.2.1.ne_zero⟩)
    · exact hcoord_pf _ (ht (j, i)).1 (Nat.mem_primeFactors.mpr ⟨hpp, h, (mem_CoordSqf_iff.mp (ht (j, i)).1).2.2.1.ne_zero⟩)
  have hB_pf : ∀ j : Fin K, (tupB v j).primeFactors ⊆ P := fun j p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rw [prime_dvd_tupB_iff hpp v j] at hpd
    rcases hpd with h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
    · exact hcoord_pf _ (hg j) (Nat.mem_primeFactors.mpr ⟨hpp, h, (mem_CoordSqf_iff.mp (hg j)).2.2.1.ne_zero⟩)
    · exact hcoord_pf _ (hs (i, j)).1 (Nat.mem_primeFactors.mpr ⟨hpp, h, (mem_CoordSqf_iff.mp (hs (i, j)).1).2.2.1.ne_zero⟩)
    · exact hcoord_pf _ (hw (j, i)).1 (Nat.mem_primeFactors.mpr ⟨hpp, h, (mem_CoordSqf_iff.mp (hw (j, i)).1).2.2.1.ne_zero⟩)
    · exact hcoord_pf _ (hw (i, j)).1 (Nat.mem_primeFactors.mpr ⟨hpp, h, (mem_CoordSqf_iff.mp (hw (i, j)).1).2.2.1.ne_zero⟩)
  have htot_ratio : (∏ i : Fin K, ((v.1 i).totient : ℝ)) /
        ((∏ i : Fin K, ((tupA v i).totient : ℝ)) * (∏ j : Fin K, ((tupB v j).totient : ℝ))) ≤
      (1 / (∏ i : Fin K, ((u i).totient : ℝ))) * ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
    rw [totient_prod_eq_prime_powers (fun i => (mem_CoordSqf_iff.mp (hg i)).2.2.1) (fun i => hcoord_pf _ (hg i)),
        totient_prod_eq_prime_powers (fun i => (hA i).2.1) hA_pf,
        totient_prod_eq_prime_powers (fun j => (hB j).2.1) hB_pf,
        totient_prod_eq_prime_powers (fun i => (mem_SqfTupleBox_iff.mp hu_box i).2.2.1)
          (fun i => hcoord_pf _ ((Fintype.mem_piFinset.mp hu_box) i))]
    have hS_sub : S ⊆ P := Finset.filter_subset _ _
    have hP_split : ∀ f : ℕ → ℝ, (∏ p ∈ P, f p) = (∏ p ∈ P \ S, f p) * (∏ p ∈ S, f p) := fun f => by
      rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hS_sub]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    rw [hP_split, hP_split (fun p => ((p : ℝ) - 1) ^ (Finset.univ.filter (fun i : Fin K => p ∣ u i)).card)]
    have hu_S : (∏ p ∈ S, ((p : ℝ) - 1) ^ (Finset.univ.filter (fun i : Fin K => p ∣ u i)).card) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hemp : Finset.univ.filter (fun i : Fin K => p ∣ u i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _ hpu
        have hpp : p.Prime := (mem_filter.mp (hS_sub hp)).2
        have hmem : p ∈ (u i).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpp, hpu, (mem_SqfTupleBox_iff.mp hu_box i).2.2.1.ne_zero⟩
        rw [hu_pf i] at hmem; exact (mem_sdiff.mp hmem).2 hp
      rw [hemp, Finset.card_empty, pow_zero]
    rw [hu_S, mul_one, one_div, ← Finset.prod_inv_distrib]
    have hgood_eq : (∏ p ∈ P \ S, ((p : ℝ) - 1) ^ (Finset.univ.filter (fun i : Fin K => p ∣ v.1 i)).card /
          (((p : ℝ) - 1) ^ (Finset.univ.filter (fun i : Fin K => p ∣ tupA v i)).card *
            ((p : ℝ) - 1) ^ (Finset.univ.filter (fun j : Fin K => p ∣ tupB v j)).card)) =
        ∏ p ∈ P \ S, (((p : ℝ) - 1) ^ (Finset.univ.filter (fun i : Fin K => p ∣ u i)).card)⁻¹ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpP : p ∈ P := (mem_sdiff.mp hp).1
      have hp_notS : p ∉ S := (mem_sdiff.mp hp).2
      have hpp : p.Prime := (mem_filter.mp hpP).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hp1_ne0 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hAg : Finset.univ.filter (fun i : Fin K => p ∣ tupA v i) = Finset.univ.filter (fun i : Fin K => p ∣ v.1 i) := by
        ext i; simp only [mem_filter, mem_univ, true_and, prime_dvd_tupA_iff hpp]
        constructor
        · rintro (h | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩)
          · exact h
          · exact absurd (mem_filter.mpr ⟨hpP, Or.inl ⟨(i, j), h⟩⟩) hp_notS
          · exact absurd (mem_filter.mpr ⟨hpP, Or.inr (Or.inl ⟨(i, j), h⟩)⟩) hp_notS
          · exact absurd (mem_filter.mpr ⟨hpP, Or.inr (Or.inl ⟨(j, i), h⟩)⟩) hp_notS
        · intro h; exact Or.inl h
      have hBg : Finset.univ.filter (fun j : Fin K => p ∣ tupB v j) = Finset.univ.filter (fun j : Fin K => p ∣ v.1 j) := by
        ext j; simp only [mem_filter, mem_univ, true_and, prime_dvd_tupB_iff hpp]
        constructor
        · rintro (h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩)
          · exact h
          · exact absurd (mem_filter.mpr ⟨hpP, Or.inl ⟨(i, j), h⟩⟩) hp_notS
          · exact absurd (mem_filter.mpr ⟨hpP, Or.inr (Or.inr (Or.inl ⟨(j, i), h⟩))⟩) hp_notS
          · exact absurd (mem_filter.mpr ⟨hpP, Or.inr (Or.inr (Or.inl ⟨(i, j), h⟩))⟩) hp_notS
        · intro h; exact Or.inl h
      have hug : Finset.univ.filter (fun i : Fin K => p ∣ u i) = Finset.univ.filter (fun i : Fin K => p ∣ v.1 i) := by
        ext i; simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h; exact h.trans (hu_dvd_g i)
        · intro h
          have hmem : p ∈ (v.1 i).primeFactors \ S :=
            mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, h, (mem_CoordSqf_iff.mp (hg i)).2.2.1.ne_zero⟩, hp_notS⟩
          exact Finset.dvd_prod_of_mem id hmem
      rw [hAg, hBg, hug]
      have hpow_ne0 : ((p : ℝ) - 1) ^ (Finset.univ.filter (fun i : Fin K => p ∣ v.1 i)).card ≠ 0 :=
        pow_ne_zero _ hp1_ne0
      field_simp [hpow_ne0]
    have hbad_le : (∏ p ∈ S, ((p : ℝ) - 1) ^ (Finset.univ.filter (fun i : Fin K => p ∣ v.1 i)).card /
          (((p : ℝ) - 1) ^ (Finset.univ.filter (fun i : Fin K => p ∣ tupA v i)).card *
            ((p : ℝ) - 1) ^ (Finset.univ.filter (fun j : Fin K => p ∣ tupB v j)).card)) ≤
        ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
      refine prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => ?_)
      · have hpp : p.Prime := (mem_filter.mp (hS_sub hp)).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      · have hpp : p.Prime := (mem_filter.mp (hS_sub hp)).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hp1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        set mg := (Finset.univ.filter (fun i : Fin K => p ∣ v.1 i)).card
        set mA := (Finset.univ.filter (fun i : Fin K => p ∣ tupA v i)).card
        set mB := (Finset.univ.filter (fun j : Fin K => p ∣ tupB v j)).card
        have hmg_A : mg ≤ mA := Finset.card_le_card fun i hi =>
          mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.trans (Nat.dvd_lcm_left _ _)⟩
        have hmg_B : mg ≤ mB := Finset.card_le_card fun j hj =>
          mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.trans (Nat.dvd_lcm_left _ _)⟩
        have hge2 : mg + 2 ≤ mA + mB := by
          have hdisj := (mem_filter.mp hp).2
          rcases hdisj with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨i, j, hne, hi, hj⟩
          · have hne : q.1 ≠ q.2 := fun heq => hpp.not_dvd_one ((hs q).2 heq ▸ hq)
            have hAq1 : q.1 ∈ Finset.univ.filter (fun i : Fin K => p ∣ tupA v i) :=
              mem_filter.mpr ⟨mem_univ _, (prime_dvd_tupA_iff hpp v q.1).mpr (Or.inr (Or.inl ⟨q.2, hq⟩))⟩
            have hBq2 : q.2 ∈ Finset.univ.filter (fun j : Fin K => p ∣ tupB v j) :=
              mem_filter.mpr ⟨mem_univ _, (prime_dvd_tupB_iff hpp v q.2).mpr (Or.inr (Or.inl ⟨q.1, hq⟩))⟩
            have hA1 : 1 ≤ mA := Finset.card_pos.mpr ⟨q.1, hAq1⟩
            have hB1 : 1 ≤ mB := Finset.card_pos.mpr ⟨q.2, hBq2⟩
            by_cases hmg0 : mg = 0
            · omega
            · obtain ⟨l, hl⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hmg0)
              have hgl : p ∣ v.1 l := (mem_filter.mp hl).2
              by_cases hq1l : q.1 = l
              · have hq2l : q.2 ≠ l := fun heq => hne (hq1l.trans heq.symm)
                have hBl : l ∈ Finset.univ.filter (fun j : Fin K => p ∣ tupB v j) :=
                  mem_filter.mpr ⟨mem_univ _, hgl.trans (Nat.dvd_lcm_left _ _)⟩
                have h2 : 2 ≤ mB := by
                  have hsub : ({q.2, l} : Finset (Fin K)) ⊆ Finset.univ.filter (fun j : Fin K => p ∣ tupB v j) := by
                    intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
                  have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hq2l] at hc
                omega
              · have hAl : l ∈ Finset.univ.filter (fun i : Fin K => p ∣ tupA v i) :=
                  mem_filter.mpr ⟨mem_univ _, hgl.trans (Nat.dvd_lcm_left _ _)⟩
                have h2 : 2 ≤ mA := by
                  have hsub : ({q.1, l} : Finset (Fin K)) ⊆ Finset.univ.filter (fun i : Fin K => p ∣ tupA v i) := by
                    intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
                  have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hq1l] at hc
                omega
          · have hlt : q.1 < q.2 := by
              by_contra hnot; exact hpp.not_dvd_one ((ht q).2 hnot ▸ hq)
            have hA1 : q.1 ∈ Finset.univ.filter (fun i : Fin K => p ∣ tupA v i) :=
              mem_filter.mpr ⟨mem_univ _, (prime_dvd_tupA_iff hpp v q.1).mpr (Or.inr (Or.inr (Or.inl ⟨q.2, hq⟩)))⟩
            have hA2 : q.2 ∈ Finset.univ.filter (fun i : Fin K => p ∣ tupA v i) :=
              mem_filter.mpr ⟨mem_univ _, (prime_dvd_tupA_iff hpp v q.2).mpr (Or.inr (Or.inr (Or.inr ⟨q.1, hq⟩)))⟩
            have h2 : 2 ≤ mA := by
              have hsub : ({q.1, q.2} : Finset (Fin K)) ⊆ Finset.univ.filter (fun i : Fin K => p ∣ tupA v i) := by
                intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
              have hc := Finset.card_le_card hsub; rwa [Finset.card_pair (ne_of_lt hlt)] at hc
            omega
          · have hlt : q.1 < q.2 := by
              by_contra hnot; exact hpp.not_dvd_one ((hw q).2 hnot ▸ hq)
            have hB1 : q.1 ∈ Finset.univ.filter (fun j : Fin K => p ∣ tupB v j) :=
              mem_filter.mpr ⟨mem_univ _, (prime_dvd_tupB_iff hpp v q.1).mpr (Or.inr (Or.inr (Or.inl ⟨q.2, hq⟩)))⟩
            have hB2 : q.2 ∈ Finset.univ.filter (fun j : Fin K => p ∣ tupB v j) :=
              mem_filter.mpr ⟨mem_univ _, (prime_dvd_tupB_iff hpp v q.2).mpr (Or.inr (Or.inr (Or.inr ⟨q.1, hq⟩)))⟩
            have h2 : 2 ≤ mB := by
              have hsub : ({q.1, q.2} : Finset (Fin K)) ⊆ Finset.univ.filter (fun j : Fin K => p ∣ tupB v j) := by
                intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
              have hc := Finset.card_le_card hsub; rwa [Finset.card_pair (ne_of_lt hlt)] at hc
            omega
          · have h2 : 2 ≤ mg := by
              have hsub : ({i, j} : Finset (Fin K)) ⊆ Finset.univ.filter (fun l : Fin K => p ∣ v.1 l) := by
                intro x hx; rw [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
              have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
            omega
        rw [← pow_add, div_le_div_iff₀ (pow_pos hp1_pos _) (pow_pos hp1_pos 2), one_mul, ← pow_add]
        exact pow_le_pow_right₀ hp1_ge1 hge2
    rw [hgood_eq]
    exact mul_le_mul_of_nonneg_left hbad_le (Finset.prod_nonneg fun p hp => by
      have hpp : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity)
  have hy_prod : y (tupA v) * y (tupB v) ≤ (y u) ^ 2 := by
    rw [sq]; exact mul_le_mul hyA_le hyB_le (hy_nn _) (hy_nn _)
  have hcomb := mul_le_mul htot_ratio hy_prod (mul_nonneg (hy_nn _) (hy_nn _)) (by
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp => by positivity))
  have hre : (1 / (∏ i : Fin K, ((u i).totient : ℝ))) * (∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) * (y u) ^ 2 =
      ((y u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ))) * ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by ring
  exact hcomb.trans_eq hre

private lemma tup4_bad_sum_le_eps {K M D : ℕ} {ε : ℝ} (hM : 1 ≤ M)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hD : Nat.ceil (4 / ε) * 2 ^ (4 * K * K) ≤ D)
    (y : (Fin K → ℕ) → ℝ) (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r) :
    (∑ v ∈ (Tup4Box K M (primorial D)).filter (fun v => badPrimes M D v ≠ ∅), |tup4Term y v|) ≤
      ε * D_sqf K M (primorial D) y := by
  set W := primorial D
  set P := (Finset.Icc (D + 1) M).filter Nat.Prime
  set GoodU := (SqfTupleBox K M W).filter (fun u => Squarefree (∏ i : Fin K, u i))
  set BadV := (Tup4Box K M W).filter (fun v => badPrimes M D v ≠ ∅)
  have hceil16 : 16 ≤ Nat.ceil (4 / ε) := by
    have h16 : (16 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε0]; linarith
    exact_mod_cast (h16.trans (Nat.le_ceil (4 / ε)))
  have hD4 : 4 ≤ D := by
    have h1 : 1 ≤ 2 ^ (4 * K * K) := Nat.one_le_two_pow
    have h2 : 16 * 1 ≤ Nat.ceil (4 / ε) * 2 ^ (4 * K * K) := Nat.mul_le_mul hceil16 h1
    omega
  let uOf : Tup4 K → (Fin K → ℕ) := fun v i => ∏ p ∈ (v.1 i).primeFactors \ badPrimes M D v, p
  have h1 : (∑ v ∈ BadV, |tup4Term y v|) ≤
      ∑ u ∈ GoodU, ((y u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ))) *
        ∑ S ∈ P.powerset.erase ∅,
          ((BadV.filter (fun v => uOf v = u ∧ badPrimes M D v = S)).card : ℝ) *
            ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
    have hpt : ∀ v ∈ BadV, |tup4Term y v| ≤
        ((y (uOf v)) ^ 2 / (∏ i : Fin K, ((uOf v i).totient : ℝ))) *
          ∏ p ∈ badPrimes M D v, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := fun v hv =>
      (tup4_bad_pointwise hM y hy_nn hy_dec (mem_filter.mp hv).1).2
    refine (Finset.sum_le_sum hpt).trans ?_
    have hmaps : ∀ v ∈ BadV, (uOf v, badPrimes M D v) ∈ GoodU ×ˢ P.powerset.erase ∅ := fun v hv => by
      refine mem_product.mpr ⟨(tup4_bad_pointwise hM y hy_nn hy_dec (mem_filter.mp hv).1).1, ?_⟩
      exact mem_erase.mpr ⟨(mem_filter.mp hv).2, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have hcongr : (∑ v ∈ BadV.filter (fun v => (uOf v, badPrimes M D v) = (u, S)),
          ((y (uOf v)) ^ 2 / (∏ i : Fin K, ((uOf v i).totient : ℝ))) *
            ∏ p ∈ badPrimes M D v, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) =
        ((BadV.filter (fun v => uOf v = u ∧ badPrimes M D v = S)).card : ℝ) *
          (((y u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ))) *
            ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
      have hfeq : BadV.filter (fun v => (uOf v, badPrimes M D v) = (u, S)) =
          BadV.filter (fun v => uOf v = u ∧ badPrimes M D v = S) := by
        ext v; simp [Prod.mk.injEq]
      rw [hfeq]
      calc
        _ = ∑ _v ∈ BadV.filter (fun v => uOf v = u ∧ badPrimes M D v = S),
              (((y u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ))) *
                ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          obtain ⟨rfl, rfl⟩ := (mem_filter.mp hv).2; rfl
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]; ring_nf; exact le_rfl
  let Bit4 := (Fin K → Bool) × (Fin K × Fin K → Bool) × (Fin K × Fin K → Bool) × (Fin K × Fin K → Bool)
  have hfiber_card : ∀ u ∈ GoodU, ∀ S ∈ P.powerset.erase ∅,
      ((BadV.filter (fun v => uOf v = u ∧ badPrimes M D v = S)).card : ℝ) ≤
        ((2 ^ (4 * K * K) : ℕ) : ℝ) ^ S.card := by
    classical
    intro u _ S hS
    let enc : Tup4 K → (S → Bit4) := fun v p =>
      (fun i => decide (p.1 ∣ v.1 i), fun q => decide (p.1 ∣ v.2.1 q),
       fun q => decide (p.1 ∣ v.2.2.1 q), fun q => decide (p.1 ∣ v.2.2.2 q))
    have hinj : Set.InjOn enc ((BadV.filter (fun v => uOf v = u ∧ badPrimes M D v = S)) : Set (Tup4 K)) := by
      intro v1 hv1 v2 hv2 heq
      obtain ⟨hv1B, hu1, hS1⟩ := mem_filter.mp (Finset.mem_coe.mp hv1)
      obtain ⟨hv2B, hu2, hS2⟩ := mem_filter.mp (Finset.mem_coe.mp hv2)
      obtain ⟨hg1, hs1, ht1, hw1⟩ := tup4_mem_props hM (mem_filter.mp hv1B).1
      obtain ⟨hg2, hs2, ht2, hw2⟩ := tup4_mem_props hM (mem_filter.mp hv2B).1
      have hcoord_pf : ∀ a ∈ CoordSqf M W, a.primeFactors ⊆ P := fun a ha p hp => by
        have ha' := mem_CoordSqf_iff.mp ha
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpa := Nat.dvd_of_mem_primeFactors hp
        have hp_gt : D < p := by
          by_contra hle
          exact hpp.not_dvd_one (ha'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpa ((prime_dvd_primorial_iff hpp).mpr (by omega)))
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd (by omega) hpa).trans ha'.2.1⟩, hpp⟩
      have hbit : ∀ (p : S), enc v1 p = enc v2 p := fun p => congrFun heq p
      have heq_sqf : ∀ (a b : ℕ), Squarefree a → Squarefree b →
          (∀ p, p.Prime → (p ∣ a ↔ p ∣ b)) → a = b := fun a b ha hb hiff => by
        rw [← Nat.prod_primeFactors_of_squarefree ha, ← Nat.prod_primeFactors_of_squarefree hb]
        congr 1; ext p; simp only [Nat.mem_primeFactors]
        exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp, (hiff p hp).mp hd, hb.ne_zero⟩,
               fun ⟨hp, hd, _⟩ => ⟨hp, (hiff p hp).mpr hd, ha.ne_zero⟩⟩
      have hg_eq : v1.1 = v2.1 := by
        funext i
        refine heq_sqf _ _ (mem_CoordSqf_iff.mp (hg1 i)).2.2.1 (mem_CoordSqf_iff.mp (hg2 i)).2.2.1 fun p hp => ?_
        by_cases hpS : p ∈ S
        · have hb := congrFun (congrArg Prod.fst (hbit ⟨p, hpS⟩)) i
          simp only [enc, decide_eq_decide] at hb; exact hb
        · have hpf_u : ∀ v : Tup4 K, uOf v = u → badPrimes M D v = S → v ∈ Tup4Box K M W →
              (p ∣ v.1 i ↔ p ∣ u i) := fun v huv hSv hvB => by
            have hgi := mem_CoordSqf_iff.mp ((tup4_mem_props hM hvB).1 i)
            constructor
            · intro hpd
              rw [← huv]; dsimp only [uOf]; rw [hSv]
              exact Finset.dvd_prod_of_mem id (mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hgi.2.2.1.ne_zero⟩, hpS⟩)
            · intro hpu
              rw [← huv] at hpu; dsimp only [uOf] at hpu
              have hrad := Nat.prod_primeFactors_of_squarefree hgi.2.2.1
              have hdvd : (∏ p ∈ (v.1 i).primeFactors \ badPrimes M D v, p) ∣ ∏ p ∈ (v.1 i).primeFactors, p :=
                Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset
              rw [hrad] at hdvd
              exact hpu.trans hdvd
          rw [hpf_u v1 hu1 hS1 (mem_filter.mp hv1B).1, hpf_u v2 hu2 hS2 (mem_filter.mp hv2B).1]
      have hs_eq : v1.2.1 = v2.2.1 := by
        funext q
        refine heq_sqf _ _ (mem_CoordSqf_iff.mp (hs1 q).1).2.2.1 (mem_CoordSqf_iff.mp (hs2 q).1).2.2.1 fun p hp => ?_
        by_cases hpS : p ∈ S
        · have hb := congrFun (congrArg (fun x => x.2.1) (hbit ⟨p, hpS⟩)) q
          simp only [enc, decide_eq_decide] at hb; exact hb
        · constructor
          · intro h1; exfalso; apply hpS; rw [← hS1]
            exact mem_filter.mpr ⟨hcoord_pf _ (hs1 q).1 (Nat.mem_primeFactors.mpr ⟨hp, h1, (mem_CoordSqf_iff.mp (hs1 q).1).2.2.1.ne_zero⟩), Or.inl ⟨q, h1⟩⟩
          · intro h2; exfalso; apply hpS; rw [← hS2]
            exact mem_filter.mpr ⟨hcoord_pf _ (hs2 q).1 (Nat.mem_primeFactors.mpr ⟨hp, h2, (mem_CoordSqf_iff.mp (hs2 q).1).2.2.1.ne_zero⟩), Or.inl ⟨q, h2⟩⟩
      have ht_eq : v1.2.2.1 = v2.2.2.1 := by
        funext q
        refine heq_sqf _ _ (mem_CoordSqf_iff.mp (ht1 q).1).2.2.1 (mem_CoordSqf_iff.mp (ht2 q).1).2.2.1 fun p hp => ?_
        by_cases hpS : p ∈ S
        · have hb := congrFun (congrArg (fun x => x.2.2.1) (hbit ⟨p, hpS⟩)) q
          simp only [enc, decide_eq_decide] at hb; exact hb
        · constructor
          · intro h1; exfalso; apply hpS; rw [← hS1]
            exact mem_filter.mpr ⟨hcoord_pf _ (ht1 q).1 (Nat.mem_primeFactors.mpr ⟨hp, h1, (mem_CoordSqf_iff.mp (ht1 q).1).2.2.1.ne_zero⟩), Or.inr (Or.inl ⟨q, h1⟩)⟩
          · intro h2; exfalso; apply hpS; rw [← hS2]
            exact mem_filter.mpr ⟨hcoord_pf _ (ht2 q).1 (Nat.mem_primeFactors.mpr ⟨hp, h2, (mem_CoordSqf_iff.mp (ht2 q).1).2.2.1.ne_zero⟩), Or.inr (Or.inl ⟨q, h2⟩)⟩
      have hw_eq : v1.2.2.2 = v2.2.2.2 := by
        funext q
        refine heq_sqf _ _ (mem_CoordSqf_iff.mp (hw1 q).1).2.2.1 (mem_CoordSqf_iff.mp (hw2 q).1).2.2.1 fun p hp => ?_
        by_cases hpS : p ∈ S
        · have hb := congrFun (congrArg (fun x => x.2.2.2) (hbit ⟨p, hpS⟩)) q
          simp only [enc, decide_eq_decide] at hb; exact hb
        · constructor
          · intro h1; exfalso; apply hpS; rw [← hS1]
            exact mem_filter.mpr ⟨hcoord_pf _ (hw1 q).1 (Nat.mem_primeFactors.mpr ⟨hp, h1, (mem_CoordSqf_iff.mp (hw1 q).1).2.2.1.ne_zero⟩), Or.inr (Or.inr (Or.inl ⟨q, h1⟩))⟩
          · intro h2; exfalso; apply hpS; rw [← hS2]
            exact mem_filter.mpr ⟨hcoord_pf _ (hw2 q).1 (Nat.mem_primeFactors.mpr ⟨hp, h2, (mem_CoordSqf_iff.mp (hw2 q).1).2.2.1.ne_zero⟩), Or.inr (Or.inr (Or.inl ⟨q, h2⟩))⟩
      cases v1 with | mk g1 r1 =>
      cases r1 with | mk s1 r1' =>
      cases r1' with | mk t1 w1 =>
      cases v2 with | mk g2 r2 =>
      cases r2 with | mk s2 r2' =>
      cases r2' with | mk t2 w2 =>
      dsimp only at hg_eq hs_eq ht_eq hw_eq
      rw [hg_eq, hs_eq, ht_eq, hw_eq]
    have hcard_le : (BadV.filter (fun v => uOf v = u ∧ badPrimes M D v = S)).card ≤ Fintype.card (S → Bit4) := by
      have h1 := Finset.card_image_of_injOn hinj
      rw [← h1]
      exact Finset.card_le_univ _
    have hcard_bit4 : Fintype.card Bit4 ≤ 2 ^ (4 * K * K) := by
      dsimp only [Bit4]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_add, ← pow_add, ← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have hKK : K ≤ K * K := Nat.le_mul_self K
      nlinarith only [hKK]
    have hcard_fn : Fintype.card (S → Bit4) ≤ (2 ^ (4 * K * K)) ^ S.card := by
      rw [Fintype.card_fun, Fintype.card_coe]
      exact Nat.pow_le_pow_left hcard_bit4 S.card
    exact_mod_cast (hcard_le.trans hcard_fn)
  have hS_sum : (∑ S ∈ P.powerset.erase ∅,
      ((2 ^ (4 * K * K) : ℕ) : ℝ) ^ S.card * ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤ ε := by
    have hrew : (∑ S ∈ P.powerset.erase ∅,
          ((2 ^ (4 * K * K) : ℕ) : ℝ) ^ S.card * ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) =
        (∏ p ∈ P, (1 + ((2 ^ (4 * K * K) : ℕ) : ℝ) / (((p : ℝ) - 1) ^ 2))) - 1 := by
      have hpt : ∀ S ∈ P.powerset.erase ∅,
          ((2 ^ (4 * K * K) : ℕ) : ℝ) ^ S.card * ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) =
          ∏ p ∈ S, ((2 ^ (4 * K * K) : ℕ) : ℝ) / (((p : ℝ) - 1) ^ 2) := fun S _ => by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => by ring
      rw [Finset.sum_congr rfl hpt, prod_one_add_eq_sum_powerset]
      have hmem : (∅ : Finset ℕ) ∈ P.powerset := Finset.empty_mem_powerset P
      rw [← Finset.add_sum_erase _ _ hmem, Finset.prod_empty]; ring
    rw [hrew]
    have hprod_exp : (∏ p ∈ P, (1 + ((2 ^ (4 * K * K) : ℕ) : ℝ) / (((p : ℝ) - 1) ^ 2))) ≤
        Real.exp (((2 ^ (4 * K * K) : ℕ) : ℝ) * ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine prod_le_prod_nonneg (fun p _ => by positivity) (fun p _ => ?_)
      have hre : ((2 ^ (4 * K * K) : ℕ) : ℝ) * (1 / ((p : ℝ) - 1) ^ 2) =
          ((2 ^ (4 * K * K) : ℕ) : ℝ) / ((p : ℝ) - 1) ^ 2 := by ring
      rw [hre]; linarith [Real.add_one_le_exp (((2 ^ (4 * K * K) : ℕ) : ℝ) / ((p : ℝ) - 1) ^ 2)]
    have hP_eq : P = (Finset.Ioc D M).filter Nat.Prime := by
      ext p; simp only [P, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
    have htail : (∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤ 2 / (D : ℝ) := by
      rw [hP_eq]; exact sum_inv_prime_sub_one_sq_le D M hD4
    have harg_le : ((2 ^ (4 * K * K) : ℕ) : ℝ) * ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ ε / 2 := by
      have hm := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (2 ^ (4 * K * K)))
      have hDR1 : ((Nat.ceil (4 / ε) : ℕ) : ℝ) * ((2 ^ (4 * K * K) : ℕ) : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast hD
      have hDR2 : (4 / ε) * ((2 ^ (4 * K * K) : ℕ) : ℝ) ≤ (D : ℝ) :=
        (mul_le_mul_of_nonneg_right (Nat.le_ceil (4 / ε)) (Nat.cast_nonneg _)).trans hDR1
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
      have hbd : ((2 ^ (4 * K * K) : ℕ) : ℝ) * (2 / (D : ℝ)) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_left hDR2 hε0.le
        have hcancel : ε * ((4 / ε) * ((2 ^ (4 * K * K) : ℕ) : ℝ)) = 4 * ((2 ^ (4 * K * K) : ℕ) : ℝ) := by
          field_simp [hε0.ne']
        linarith
      exact hm.trans hbd
    have hexp_le : Real.exp (ε / 2) - 1 ≤ ε := by
      have := exp_sub_one_le_two_mul (by linarith : (0 : ℝ) ≤ ε / 2) (by linarith : ε / 2 ≤ 1 / 2)
      linarith
    exact (sub_le_sub_right (hprod_exp.trans (Real.exp_le_exp.mpr harg_le)) 1).trans hexp_le
  refine h1.trans ?_
  have hstep2 : (∑ u ∈ GoodU, ((y u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ))) *
        ∑ S ∈ P.powerset.erase ∅,
          ((BadV.filter (fun v => uOf v = u ∧ badPrimes M D v = S)).card : ℝ) *
            ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤
      ∑ u ∈ GoodU, ((y u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ))) * ε := by
    refine Finset.sum_le_sum fun u hu => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.sum_le_sum fun S hS =>
      mul_le_mul_of_nonneg_right (hfiber_card u hu S hS) (Finset.prod_nonneg fun _ _ => by positivity)).trans hS_sum
  refine hstep2.trans ?_
  rw [← Finset.sum_mul, mul_comm]
  rfl

lemma Q1_upper_eps {K M D : ℕ} {ε : ℝ} (hM : 1 ≤ M)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hD : Nat.ceil (4 / ε) * 2 ^ (4 * K * K) ≤ D)
    (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ SqfTupleBox K M (primorial D) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r) :
    Q1 K M (primorial D) (lambdaOfY K M (primorial D) y) ≤ (1 + ε) * D_sqf K M (primorial D) y := by
  rw [Q1_eq_sum_Tup4 hM y hy_supp]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Tup4Box K M (primorial D))
    (fun v => badPrimes M D v = ∅) (fun v => tup4Term y v)
  rw [← hsplit, tup4_good_sum hM y]
  have hbad := (Finset.abs_sum_le_sum_abs _ _).trans (tup4_bad_sum_le_eps hM hε0 hε1 hD y hy_nn hy_dec)
  rw [abs_le] at hbad
  linarith

end MaynardExpCluster
