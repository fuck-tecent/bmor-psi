import Mathlib

open Finset

private def TriSgn' (a b d : Fin 3) : ℤ :=
  if a + 1 = b ∧ b + 1 = d then 1 else -1

private lemma triSgn_eq_one_or_neg_one (a b d : Fin 3) :
    TriSgn' a b d = 1 ∨ TriSgn' a b d = -1 := by
  unfold TriSgn'
  split_ifs <;> simp

private def mkFun3 (x0 x1 x2 i : Fin 3) : Fin 3 :=
  if i = 0 then x0 else if i = 1 then x1 else x2

private lemma triSgn_perm_aux (x0 x1 x2 a b d : Fin 3)
    (h01 : x0 ≠ x1) (h12 : x1 ≠ x2) (h02 : x0 ≠ x2)
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) :
    TriSgn' (mkFun3 x0 x1 x2 a) (mkFun3 x0 x1 x2 b) (mkFun3 x0 x1 x2 d) =
      TriSgn' x0 x1 x2 * TriSgn' a b d := by
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2
  all_goals try exact absurd rfl h01
  all_goals try exact absurd rfl h12
  all_goals try exact absurd rfl h02
  all_goals fin_cases a <;> fin_cases b <;> fin_cases d
  all_goals try exact absurd rfl hab
  all_goals try exact absurd rfl hbd
  all_goals try exact absurd rfl had
  all_goals decide

private lemma vandermonde_fin3 (a b d : Fin 3) :
    ((a.1 : ℤ) - b.1) * ((b.1 : ℤ) - d.1) * ((d.1 : ℤ) - a.1) =
      if a ≠ b ∧ b ≠ d ∧ a ≠ d then 2 * TriSgn' a b d else 0 := by
  revert a b d
  decide

private def wt3 (a : Fin 3) : ℤ := if a = 1 then -2 else 1

private lemma fd_1d_zero : ∑ a : Fin 3, wt3 a * (a.1 : ℤ) ^ 0 = 0 := by decide
private lemma fd_1d_one : ∑ a : Fin 3, wt3 a * (a.1 : ℤ) ^ 1 = 0 := by decide
private lemma fd_1d_two : ∑ a : Fin 3, wt3 a * (a.1 : ℤ) ^ 2 = 2 := by decide

open scoped Classical

noncomputable section

private abbrev Adj' {V E : Type} (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f

private abbrev Star' {V E : Type} (ends : E → Sym2 V) (S : Finset E) (v : V) : Finset E :=
  S.filter (fun e => v ∈ ends e)

private abbrev ActV' {V E : Type} (ends : E → Sym2 V) (S : Finset E) : Finset V :=
  S.biUnion (fun e => (ends e).toFinset)

private abbrev Cubic' {V E : Type} (ends : E → Sym2 V) (S : Finset E) : Prop :=
  S.Nonempty ∧ ∀ v ∈ ActV' ends S, (Star' ends S v).card = 3

private abbrev Col3' {V E : Type} [Fintype E] (ends : E → Sym2 V) (S : Finset E) :
    Finset (E → Fin 3) :=
  Finset.univ.filter (fun c =>
    (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj' ends e f → c e ≠ c f)

private abbrev Rot' {V E : Type} (ends : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) : Prop :=
  ∀ v ∈ ActV' ends S, Finset.univ.image (ρ v) = Star' ends S v

private abbrev ColSgn' {V E : Type} (ends : E → Sym2 V) (S : Finset E)
    (ρ : V → Fin 3 → E) (c : E → Fin 3) : ℤ :=
  ∏ v ∈ ActV' ends S, TriSgn' (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))

private abbrev SigSum' {V E : Type} [Fintype E] (ends : E → Sym2 V) (S : Finset E)
    (ρ : V → Fin 3 → E) : ℤ :=
  ∑ c ∈ Col3' ends S, ColSgn' ends S ρ c

private lemma mem_actV_of_mem {V E : Type} (ends : E → Sym2 V) {S : Finset E}
    {e : E} {v : V} (he : e ∈ S) (hv : v ∈ ends e) : v ∈ ActV' ends S :=
  Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩

private lemma exists_actV {V E : Type} (ends : E → Sym2 V) {S : Finset E}
    (hne : S.Nonempty) : (ActV' ends S).Nonempty := by
  obtain ⟨e, he⟩ := hne
  exact ⟨(ends e).out.1, mem_actV_of_mem ends he (Sym2.out_fst_mem _)⟩

private lemma handshaking_deg {V E : Type} (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {T : Finset E} {S : Finset E} (hTS : T ⊆ S) :
    2 * T.card = ∑ v ∈ ActV' ends S, (T.filter (fun e => v ∈ ends e)).card := by
  have h1 : 2 * T.card = ∑ e ∈ T, ((ends e).toFinset).card := by
    calc
      2 * T.card = T.card * 2 := Nat.mul_comm _ _
      _ = ∑ _e ∈ T, 2 := (Finset.sum_const 2).symm
      _ = ∑ e ∈ T, ((ends e).toFinset).card := by
        refine Finset.sum_congr rfl fun e _ => ?_
        exact (Sym2.card_toFinset_of_not_isDiag (ends e) (hloop e)).symm
  have h2 : ∑ e ∈ T, ((ends e).toFinset).card =
      ∑ e ∈ T, ∑ v ∈ ActV' ends S, (if v ∈ ends e then 1 else 0) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hsub : (ends e).toFinset ⊆ ActV' ends S :=
      Finset.subset_biUnion_of_mem (fun x => (ends x).toFinset) (hTS he)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp only [Finset.mem_filter, Sym2.mem_toFinset]
    exact ⟨fun hv => ⟨hsub (Sym2.mem_toFinset.mpr hv), hv⟩, fun h => h.2⟩
  have h3 : ∑ v ∈ ActV' ends S, (T.filter (fun e => v ∈ ends e)).card =
      ∑ v ∈ ActV' ends S, ∑ e ∈ T, (if v ∈ ends e then 1 else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
  rw [h1, h2, h3, Finset.sum_comm]

private lemma handshaking {V E : Type} (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {S : Finset E} (hcub : Cubic' ends S) :
    2 * S.card = 3 * (ActV' ends S).card := by
  have h := handshaking_deg ends hloop (Finset.Subset.refl S)
  rw [h]
  calc
    ∑ v ∈ ActV' ends S, (Star' ends S v).card = ∑ _v ∈ ActV' ends S, 3 :=
      Finset.sum_congr rfl fun v hv => hcub.2 v hv
    _ = 3 * (ActV' ends S).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

private lemma exists_rot {V E : Type} (ends : E → Sym2 V) {S : Finset E}
    (hcub : Cubic' ends S) : ∃ ρ : V → Fin 3 → E, Rot' ends S ρ := by
  let e₀ : E := hcub.1.choose
  let ρ : V → Fin 3 → E := fun v i =>
    if hv : v ∈ ActV' ends S then ((Finset.equivFinOfCardEq (hcub.2 v hv)).symm i).1 else e₀
  refine ⟨ρ, fun v hv => ?_⟩
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, ρ, hv, dite_true]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Finset.equivFinOfCardEq (hcub.2 v hv)).symm i).2
  · intro he
    refine ⟨Finset.equivFinOfCardEq (hcub.2 v hv) ⟨e, he⟩, ?_⟩
    exact congrArg Subtype.val ((Finset.equivFinOfCardEq (hcub.2 v hv)).symm_apply_apply ⟨e, he⟩)

private lemma rot_inj {V E : Type} (ends : E → Sym2 V) {S : Finset E}
    (hcub : Cubic' ends S) {ρ : V → Fin 3 → E} (hrot : Rot' ends S ρ)
    {v : V} (hv : v ∈ ActV' ends S) : Function.Injective (ρ v) := by
  have hcard : (Finset.univ.image (ρ v)).card = (Finset.univ : Finset (Fin 3)).card := by
    rw [hrot v hv, hcub.2 v hv, Finset.card_univ, Fintype.card_fin]
  have hinj := Finset.injOn_of_card_image_eq hcard
  intro i j hij
  exact hinj (Finset.mem_univ i) (Finset.mem_univ j) hij

private lemma rot_mem_star {V E : Type} (ends : E → Sym2 V) {S : Finset E}
    {ρ : V → Fin 3 → E} (hrot : Rot' ends S ρ) {v : V} (hv : v ∈ ActV' ends S)
    (i : Fin 3) : ρ v i ∈ Star' ends S v := by
  rw [← hrot v hv]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma triSgn_perm (π : Equiv.Perm (Fin 3)) {a b d : Fin 3}
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) :
    TriSgn' (π a) (π b) (π d) = TriSgn' (π 0) (π 1) (π 2) * TriSgn' a b d := by
  have h01 : π 0 ≠ π 1 := fun h => by have := π.injective h; contradiction
  have h12 : π 1 ≠ π 2 := fun h => by have := π.injective h; contradiction
  have h02 : π 0 ≠ π 2 := fun h => by have := π.injective h; contradiction
  have haux := triSgn_perm_aux (π 0) (π 1) (π 2) a b d h01 h12 h02 hab hbd had
  have hf : ∀ i : Fin 3, mkFun3 (π 0) (π 1) (π 2) i = π i := by
    intro i; fin_cases i <;> rfl
  simpa only [hf a, hf b, hf d] using haux

private lemma sum_ones_neg_ones_parity {α : Type} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    (∑ x ∈ s, f x).natAbs % 2 = s.card % 2 := by
  have hdiff : ∃ k : ℤ, ∑ x ∈ s, f x - (s.card : ℤ) = 2 * k := by
    have hsum : ∑ x ∈ s, (f x - 1) = ∑ x ∈ s, f x - (s.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hsum]
    have hdvd : (2 : ℤ) ∣ ∑ x ∈ s, (f x - 1) := by
      refine Finset.dvd_sum fun x hx => ?_
      rcases hf x hx with h1 | h1 <;> [rw [h1]; rw [h1]] <;> norm_num
    exact hdvd
  obtain ⟨k, hk⟩ := hdiff
  rcases Int.natAbs_eq (∑ x ∈ s, f x) with hpos | hneg <;> omega

private lemma parity_sigSum_div_six {V E : Type} [Fintype E] (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {S : Finset E} (hcub : Cubic' ends S)
    {ρ : V → Fin 3 → E} (hrot : Rot' ends S ρ) :
    ((SigSum' ends S ρ).natAbs / 6) % 2 = ((Col3' ends S).card / 6) % 2 := by
  obtain ⟨v₀, hv₀⟩ := exists_actV ends hcub.1
  let actPerm : Equiv.Perm (Fin 3) → (E → Fin 3) → (E → Fin 3) :=
    fun π c e => if e ∈ S then π (c e) else 0
  let Col3Norm : Finset (E → Fin 3) :=
    (Col3' ends S).filter (fun c => c (ρ v₀ 0) = 0 ∧ c (ρ v₀ 1) = 1 ∧ c (ρ v₀ 2) = 2)
  let Phi : Equiv.Perm (Fin 3) × (E → Fin 3) → (E → Fin 3) :=
    fun p => actPerm p.1 p.2
  have hact_mem : ∀ π (c : E → Fin 3), c ∈ Col3' ends S → actPerm π c ∈ Col3' ends S := by
    intro π c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    refine ⟨fun e he => by simp [actPerm, he], fun e he f hf hadj => ?_⟩
    simp only [actPerm, he, hf, ite_true]
    exact fun h => hc.2 e he f hf hadj (π.injective h)
  have himage : (Finset.univ ×ˢ Col3Norm).image Phi = Col3' ends S := by
    ext c
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨π, c₀, hc₀, rfl⟩
      exact hact_mem π c₀ (Finset.mem_filter.mp hc₀).1
    · intro hc
      have hinj_c : Function.Injective (fun i => c (ρ v₀ i)) := by
        intro i j hij
        by_contra hne
        have hi := Finset.mem_filter.mp (rot_mem_star ends hrot hv₀ i)
        have hj := Finset.mem_filter.mp (rot_mem_star ends hrot hv₀ j)
        have hed : ρ v₀ i ≠ ρ v₀ j := fun h => hne (rot_inj ends hcub hrot hv₀ h)
        have hadj : Adj' ends (ρ v₀ i) (ρ v₀ j) := ⟨hed, v₀, hi.2, hj.2⟩
        exact (Finset.mem_filter.mp hc).2.2 (ρ v₀ i) hi.1 (ρ v₀ j) hj.1 hadj hij
      have hbij : Function.Bijective (fun i => c (ρ v₀ i)) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_c, rfl⟩
      let π := Equiv.ofBijective (fun i => c (ρ v₀ i)) hbij
      refine ⟨π, actPerm π⁻¹ c, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨hact_mem π⁻¹ c hc, ?_⟩
        have hs0 := (Finset.mem_filter.mp (rot_mem_star ends hrot hv₀ 0)).1
        have hs1 := (Finset.mem_filter.mp (rot_mem_star ends hrot hv₀ 1)).1
        have hs2 := (Finset.mem_filter.mp (rot_mem_star ends hrot hv₀ 2)).1
        refine ⟨?_, ?_, ?_⟩
        · simp only [actPerm, hs0, ite_true]
          exact π.symm_apply_apply 0
        · simp only [actPerm, hs1, ite_true]
          exact π.symm_apply_apply 1
        · simp only [actPerm, hs2, ite_true]
          exact π.symm_apply_apply 2
      · funext e
        by_cases he : e ∈ S
        · simp only [Phi, actPerm, he, ite_true]
          exact π.apply_symm_apply (c e)
        · simp only [Phi, actPerm, he, ite_false]
          exact ((Finset.mem_filter.mp hc).2.1 e he).symm
  have hinjOn : Set.InjOn Phi ↑((Finset.univ : Finset (Equiv.Perm (Fin 3))) ×ˢ Col3Norm) := by
    rintro ⟨π₁, c₁⟩ h1 ⟨π₂, c₂⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, true_and] at h1 h2
    have hc1 := Finset.mem_filter.mp h1
    have hc2 := Finset.mem_filter.mp h2
    have hπ : π₁ = π₂ := by
      refine Equiv.ext fun i => ?_
      have hs := (Finset.mem_filter.mp (rot_mem_star ends hrot hv₀ i)).1
      have hval := congrFun heq (ρ v₀ i)
      simp only [Phi, actPerm, hs, ite_true] at hval
      fin_cases i
      · dsimp only at hval ⊢
        change π₁ (c₁ (ρ v₀ 0)) = π₂ (c₂ (ρ v₀ 0)) at hval
        change π₁ 0 = π₂ 0
        rwa [hc1.2.1, hc2.2.1] at hval
      · dsimp only at hval ⊢
        change π₁ (c₁ (ρ v₀ 1)) = π₂ (c₂ (ρ v₀ 1)) at hval
        change π₁ 1 = π₂ 1
        rwa [hc1.2.2.1, hc2.2.2.1] at hval
      · dsimp only at hval ⊢
        change π₁ (c₁ (ρ v₀ 2)) = π₂ (c₂ (ρ v₀ 2)) at hval
        change π₁ 2 = π₂ 2
        rwa [hc1.2.2.2, hc2.2.2.2] at hval
    subst hπ
    congr 1
    funext e
    by_cases he : e ∈ S
    · have hval := congrFun heq e
      simp only [Phi, actPerm, he, ite_true] at hval
      exact π₁.injective hval
    · rw [(Finset.mem_filter.mp hc1.1).2.1 e he, (Finset.mem_filter.mp hc2.1).2.1 e he]
  have hcard6 : (Col3' ends S).card = 6 * Col3Norm.card := by
    rw [← himage, Finset.card_image_of_injOn hinjOn, Finset.card_product, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hhand := handshaking ends hloop hcub
  have heven : 2 ∣ (ActV' ends S).card := by omega
  obtain ⟨m, hm⟩ := heven
  have hsgn_perm : ∀ π : Equiv.Perm (Fin 3), ∀ c₀ ∈ Col3Norm,
      ColSgn' ends S ρ (actPerm π c₀) = ColSgn' ends S ρ c₀ := by
    intro π c₀ hc₀
    have hc₀' := (Finset.mem_filter.mp hc₀).1
    have hprop := (Finset.mem_filter.mp hc₀').2.2
    have hterm : ∀ v ∈ ActV' ends S,
        TriSgn' (actPerm π c₀ (ρ v 0)) (actPerm π c₀ (ρ v 1)) (actPerm π c₀ (ρ v 2)) =
        TriSgn' (π 0) (π 1) (π 2) * TriSgn' (c₀ (ρ v 0)) (c₀ (ρ v 1)) (c₀ (ρ v 2)) := by
      intro v hv
      have hs0 := Finset.mem_filter.mp (rot_mem_star ends hrot hv 0)
      have hs1 := Finset.mem_filter.mp (rot_mem_star ends hrot hv 1)
      have hs2 := Finset.mem_filter.mp (rot_mem_star ends hrot hv 2)
      simp only [actPerm, hs0.1, hs1.1, hs2.1, ite_true]
      have h01 : c₀ (ρ v 0) ≠ c₀ (ρ v 1) :=
        hprop _ hs0.1 _ hs1.1 ⟨fun h => by have := rot_inj ends hcub hrot hv h; contradiction,
          v, hs0.2, hs1.2⟩
      have h12 : c₀ (ρ v 1) ≠ c₀ (ρ v 2) :=
        hprop _ hs1.1 _ hs2.1 ⟨fun h => by have := rot_inj ends hcub hrot hv h; contradiction,
          v, hs1.2, hs2.2⟩
      have h02 : c₀ (ρ v 0) ≠ c₀ (ρ v 2) :=
        hprop _ hs0.1 _ hs2.1 ⟨fun h => by have := rot_inj ends hcub hrot hv h; contradiction,
          v, hs0.2, hs2.2⟩
      exact triSgn_perm π h01 h12 h02
    calc
      ColSgn' ends S ρ (actPerm π c₀)
          = ∏ v ∈ ActV' ends S,
              (TriSgn' (π 0) (π 1) (π 2) * TriSgn' (c₀ (ρ v 0)) (c₀ (ρ v 1)) (c₀ (ρ v 2))) :=
            Finset.prod_congr rfl hterm
      _ = (∏ _v ∈ ActV' ends S, TriSgn' (π 0) (π 1) (π 2)) * ColSgn' ends S ρ c₀ :=
            Finset.prod_mul_distrib
      _ = (TriSgn' (π 0) (π 1) (π 2)) ^ (ActV' ends S).card * ColSgn' ends S ρ c₀ := by
            rw [Finset.prod_const]
      _ = 1 * ColSgn' ends S ρ c₀ := by
            congr 1
            rw [hm, pow_mul]
            rcases triSgn_eq_one_or_neg_one (π 0) (π 1) (π 2) with h | h <;> simp [h]
      _ = ColSgn' ends S ρ c₀ := one_mul _
  have hsig6 : SigSum' ends S ρ = 6 * ∑ c₀ ∈ Col3Norm, ColSgn' ends S ρ c₀ := by
    unfold SigSum'
    rw [← himage, Finset.sum_image hinjOn, Finset.sum_product]
    calc
      ∑ π : Equiv.Perm (Fin 3), ∑ c₀ ∈ Col3Norm, ColSgn' ends S ρ (actPerm π c₀)
          = ∑ _π : Equiv.Perm (Fin 3), ∑ c₀ ∈ Col3Norm, ColSgn' ends S ρ c₀ := by
            refine Finset.sum_congr rfl fun π _ => ?_
            exact Finset.sum_congr rfl fun c₀ hc₀ => hsgn_perm π c₀ hc₀
      _ = 6 * ∑ c₀ ∈ Col3Norm, ColSgn' ends S ρ c₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
            norm_num
  have hcol_pm1 : ∀ c₀ ∈ Col3Norm, ColSgn' ends S ρ c₀ = 1 ∨ ColSgn' ends S ρ c₀ = -1 := by
    intro c₀ _
    unfold ColSgn'
    induction (ActV' ends S) using Finset.induction with
    | empty => simp
    | insert v s hv ih =>
      rw [Finset.prod_insert hv]
      rcases triSgn_eq_one_or_neg_one (c₀ (ρ v 0)) (c₀ (ρ v 1)) (c₀ (ρ v 2)) with h1 | h1 <;>
        rcases ih with h2 | h2 <;> simp [h1, h2]
  have hpar := sum_ones_neg_ones_parity Col3Norm (ColSgn' ends S ρ) hcol_pm1
  have hnat : (SigSum' ends S ρ).natAbs = 6 * (∑ c₀ ∈ Col3Norm, ColSgn' ends S ρ c₀).natAbs := by
    rw [hsig6, Int.natAbs_mul]
    norm_num
  rw [hnat, hcard6]
  have hdiv1 : (6 * (∑ c₀ ∈ Col3Norm, ColSgn' ends S ρ c₀).natAbs) / 6 =
      (∑ c₀ ∈ Col3Norm, ColSgn' ends S ρ c₀).natAbs := Nat.mul_div_right _ (by decide)
  have hdiv2 : (6 * Col3Norm.card) / 6 = Col3Norm.card := Nat.mul_div_right _ (by decide)
  rw [hdiv1, hdiv2, hpar]

private def vFactor {V E : Type} (ρ : V → Fin 3 → E) (v : V) : MvPolynomial E ℤ :=
  (MvPolynomial.X (ρ v 0) - MvPolynomial.X (ρ v 1)) *
  (MvPolynomial.X (ρ v 1) - MvPolynomial.X (ρ v 2)) *
  (MvPolynomial.X (ρ v 2) - MvPolynomial.X (ρ v 0))

private def VPoly {V E : Type} (ends : E → Sym2 V) (S : Finset E)
    (ρ : V → Fin 3 → E) : MvPolynomial E ℤ :=
  ∏ v ∈ ActV' ends S, vFactor ρ v

private def DegTwo {E : Type} (S : Finset E) : E →₀ ℕ :=
  ∑ e ∈ S, Finsupp.single e 2

private lemma degTwo_apply {E : Type} (S : Finset E) (e : E) :
    DegTwo S e = if e ∈ S then 2 else 0 := by
  unfold DegTwo
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

private lemma degTwo_degree {E : Type} (S : Finset E) :
    (DegTwo S).degree = 2 * S.card := by
  unfold DegTwo
  rw [map_sum]
  simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_comm _ _

private lemma totalDegree_VPoly_le {V E : Type} (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {S : Finset E} (hcub : Cubic' ends S)
    (ρ : V → Fin 3 → E) : (VPoly ends S ρ).totalDegree ≤ 2 * S.card := by
  have hsub : ∀ a b : E,
      ((MvPolynomial.X a - MvPolynomial.X b : MvPolynomial E ℤ)).totalDegree ≤ 1 := by
    intro a b
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  have hfac : ∀ v, (vFactor ρ v).totalDegree ≤ 3 := by
    intro v
    unfold vFactor
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine le_trans (Nat.add_le_add (MvPolynomial.totalDegree_mul _ _) (hsub _ _)) ?_
    exact Nat.add_le_add_right (Nat.add_le_add (hsub _ _) (hsub _ _)) 1
  have hprod : (VPoly ends S ρ).totalDegree ≤ ∑ _v ∈ ActV' ends S, 3 :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun v _ => hfac v)
  rw [Finset.sum_const, smul_eq_mul] at hprod
  have hhand := handshaking ends hloop hcub
  omega

private lemma vars_neg_eq {E : Type} (p : MvPolynomial E ℤ) : (-p).vars = p.vars := by
  ext x
  simp [MvPolynomial.mem_vars_iff_mem_support]

private lemma vars_VPoly_subset {V E : Type} (ends : E → Sym2 V) {S : Finset E}
    {ρ : V → Fin 3 → E} (hrot : Rot' ends S ρ) : (VPoly ends S ρ).vars ⊆ S := by
  have hsub_vars : ∀ a b : E,
      ((MvPolynomial.X a - MvPolynomial.X b : MvPolynomial E ℤ)).vars ⊆ {a, b} := by
    intro a b
    rw [sub_eq_add_neg]
    refine (MvPolynomial.vars_add_subset _ _).trans ?_
    rw [vars_neg_eq, MvPolynomial.vars_X, MvPolynomial.vars_X]
    simp
  refine (MvPolynomial.vars_prod _).trans (Finset.biUnion_subset.mpr fun v hv => ?_)
  have hs0 := (Finset.mem_filter.mp (rot_mem_star ends hrot hv 0)).1
  have hs1 := (Finset.mem_filter.mp (rot_mem_star ends hrot hv 1)).1
  have hs2 := (Finset.mem_filter.mp (rot_mem_star ends hrot hv 2)).1
  unfold vFactor
  refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
  · refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · exact (hsub_vars _ _).trans (by simp [Finset.insert_subset_iff, hs0, hs1])
    · exact (hsub_vars _ _).trans (by simp [Finset.insert_subset_iff, hs1, hs2])
  · exact (hsub_vars _ _).trans (by simp [Finset.insert_subset_iff, hs2, hs0])

private lemma sum_fun3_prod {E : Type} [Fintype E] (S : Finset E) (g : E → Fin 3 → ℤ) :
    ∑ c ∈ Finset.univ.filter (fun c : E → Fin 3 => ∀ e, e ∉ S → c e = 0),
      ∏ e ∈ S, g e (c e) = ∏ e ∈ S, ∑ a : Fin 3, g e a := by
  let extFun : (S → Fin 3) → (E → Fin 3) := fun f e => if h : e ∈ S then f ⟨e, h⟩ else 0
  have hinj : Function.Injective extFun := by
    intro f₁ f₂ heq
    funext ⟨e, he⟩
    have h := congrFun heq e
    simp only [extFun, he, dite_true] at h
    exact h
  have him : (Finset.univ : Finset (S → Fin 3)).image extFun =
      Finset.univ.filter (fun c : E → Fin 3 => ∀ e, e ∉ S → c e = 0) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨f, rfl⟩ e he
      simp [extFun, he]
    · intro hc
      refine ⟨fun x => c x.1, ?_⟩
      funext e
      by_cases he : e ∈ S
      · simp [extFun, he]
      · simp [extFun, he, (hc e he).symm]
  rw [← him, Finset.sum_image (fun f₁ _ f₂ _ h => hinj h)]
  have hprod : ∀ f : S → Fin 3, ∏ e ∈ S, g e (extFun f e) = ∏ e : S, g e.1 (f e) := by
    intro f
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [extFun, e.2]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  exact Finset.prod_coe_sort S (fun e => ∑ a : Fin 3, g e a)

private lemma prod_wt3_col3 {V E : Type} [Fintype E] (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {S : Finset E} (hcub : Cubic' ends S)
    {ρ : V → Fin 3 → E} (hrot : Rot' ends S ρ) {c : E → Fin 3} (hc : c ∈ Col3' ends S) :
    ∏ e ∈ S, wt3 (c e) = (-1 : ℤ) ^ ((ActV' ends S).card / 2) * 2 ^ ((ActV' ends S).card / 2) := by
  let S₁ : Finset E := S.filter (fun e => c e = 1)
  have hprod : ∏ e ∈ S, wt3 (c e) = (-2 : ℤ) ^ S₁.card := by
    rw [← Finset.prod_sdiff (Finset.filter_subset (fun e => c e = 1) S)]
    have h1 : ∏ e ∈ S \ S₁, wt3 (c e) = 1 :=
      Finset.prod_eq_one fun e he => by
        have hne : c e ≠ 1 := fun h1 =>
          (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, h1⟩)
        simp [wt3, hne]
    have h2 : ∏ e ∈ S₁, wt3 (c e) = (-2 : ℤ) ^ S₁.card := by
      calc
        ∏ e ∈ S₁, wt3 (c e) = ∏ _e ∈ S₁, (-2 : ℤ) :=
          Finset.prod_congr rfl fun e he => by simp [wt3, (Finset.mem_filter.mp he).2]
        _ = (-2 : ℤ) ^ S₁.card := Finset.prod_const _
    rw [h1, h2, one_mul]
  have hdeg : ∀ v ∈ ActV' ends S, (S₁.filter (fun e => v ∈ ends e)).card = 1 := by
    intro v hv
    have hprop := (Finset.mem_filter.mp hc).2.2
    have him : Finset.univ.image (fun i => c (ρ v i)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
      intro i j hij
      by_contra hne
      have hi := Finset.mem_filter.mp (rot_mem_star ends hrot hv i)
      have hj := Finset.mem_filter.mp (rot_mem_star ends hrot hv j)
      exact hprop _ hi.1 _ hj.1
        ⟨fun h => hne (rot_inj ends hcub hrot hv h), v, hi.2, hj.2⟩ hij
    have h1 : (1 : Fin 3) ∈ Finset.univ.image (fun i => c (ρ v i)) := by rw [him]; simp
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp h1
    have hs0 := Finset.mem_filter.mp (rot_mem_star ends hrot hv i₀)
    refine Finset.card_eq_one.mpr ⟨ρ v i₀, ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, S₁]
    constructor
    · rintro ⟨⟨hes, hce⟩, hev⟩
      by_contra hne
      exact hprop e hes (ρ v i₀) hs0.1 ⟨hne, v, hev, hs0.2⟩ (hce.trans hi₀.symm)
    · rintro rfl
      exact ⟨⟨hs0.1, hi₀⟩, hs0.2⟩
  have hsub1 : S₁ ⊆ S := Finset.filter_subset _ S
  have hhand1 := handshaking_deg ends hloop hsub1
  have hsum1 : ∑ v ∈ ActV' ends S, (S₁.filter (fun e => v ∈ ends e)).card = (ActV' ends S).card := by
    calc
      ∑ v ∈ ActV' ends S, (S₁.filter (fun e => v ∈ ends e)).card = ∑ _v ∈ ActV' ends S, 1 :=
        Finset.sum_congr rfl hdeg
      _ = (ActV' ends S).card := by simp
  rw [hsum1] at hhand1
  have hcard1 : S₁.card = (ActV' ends S).card / 2 := by omega
  rw [hprod, hcard1, show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow]

private lemma vandermonde_scheim_coeff {V E : Type} [Fintype E] (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) {S : Finset E} (hcub : Cubic' ends S)
    {ρ : V → Fin 3 → E} (hrot : Rot' ends S ρ) :
    (VPoly ends S ρ).coeff (DegTwo S) = (-1 : ℤ) ^ ((ActV' ends S).card / 2) * SigSum' ends S ρ := by
  let Fun3 : Finset (E → Fin 3) :=
    Finset.univ.filter (fun c : E → Fin 3 => ∀ e, e ∉ S → c e = 0)
  let P := VPoly ends S ρ
  have hdegP : P.totalDegree ≤ 2 * S.card := totalDegree_VPoly_le ends hloop hcub ρ
  have hvarsP : P.vars ⊆ S := vars_VPoly_subset ends hrot
  have hsideA : ∑ c ∈ Fun3, (∏ e ∈ S, wt3 (c e)) *
      MvPolynomial.eval (fun e => ((c e).1 : ℤ)) P = P.coeff (DegTwo S) * (2 : ℤ) ^ S.card := by
    have heval : ∀ c : E → Fin 3,
        MvPolynomial.eval (fun e => ((c e).1 : ℤ)) P =
        ∑ m ∈ P.support, P.coeff m * ∏ e ∈ S, ((c e).1 : ℤ) ^ m e := by
      intro c
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m hm => ?_
      congr 1
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      intro e _ heS
      have hnotvar : e ∉ P.vars := fun h => heS (hvarsP h)
      rw [MvPolynomial.mem_support_notMem_vars_zero hm hnotvar, pow_zero]
    simp_rw [heval, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ m ∈ P.support,
        (∑ c ∈ Fun3, (∏ e ∈ S, wt3 (c e)) * (P.coeff m * ∏ e ∈ S, ((c e).1 : ℤ) ^ m e)) =
        P.coeff m * (∏ e ∈ S, ∑ a : Fin 3, wt3 a * (a.1 : ℤ) ^ m e) := by
      intro m _
      calc
        ∑ c ∈ Fun3, (∏ e ∈ S, wt3 (c e)) * (P.coeff m * ∏ e ∈ S, ((c e).1 : ℤ) ^ m e)
            = ∑ c ∈ Fun3, P.coeff m * ∏ e ∈ S, (wt3 (c e) * ((c e).1 : ℤ) ^ m e) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [mul_left_comm (∏ e ∈ S, wt3 (c e)) (P.coeff m), ← Finset.prod_mul_distrib]
        _ = P.coeff m * ∑ c ∈ Fun3, ∏ e ∈ S, (wt3 (c e) * ((c e).1 : ℤ) ^ m e) :=
              (Finset.mul_sum _ _ _).symm
        _ = P.coeff m * (∏ e ∈ S, ∑ a : Fin 3, wt3 a * (a.1 : ℤ) ^ m e) := by
              congr 1
              exact sum_fun3_prod S (fun e a => wt3 a * (a.1 : ℤ) ^ m e)
    rw [Finset.sum_congr rfl hterm]
    have hmono : ∀ m ∈ P.support, m ≠ DegTwo S →
        ∏ e ∈ S, ∑ a : Fin 3, wt3 a * (a.1 : ℤ) ^ m e = 0 := by
      intro m hm hne
      have hm_deg : ∑ e ∈ S, m e ≤ 2 * S.card := by
        have h1 : m.degree ≤ 2 * S.card := (MvPolynomial.le_totalDegree hm).trans hdegP
        rw [Finsupp.degree_eq_sum] at h1
        calc
          ∑ e ∈ S, m e ≤ ∑ e : E, m e := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ 2 * S.card := h1
      have hex : ∃ e ∈ S, m e < 2 := by
        by_contra! hge
        have hlt : ∃ e₀ ∈ S, 2 < m e₀ := by
          by_contra! hle
          apply hne
          ext e
          rw [degTwo_apply]
          by_cases he : e ∈ S
          · simp only [he, ite_true]
            exact le_antisymm (hle e he) (hge e he)
          · simp only [he, ite_false]
            exact MvPolynomial.mem_support_notMem_vars_zero hm (fun h => he (hvarsP h))
        obtain ⟨e₀, he₀, hlt0⟩ := hlt
        have hsum_gt : 2 * S.card < ∑ e ∈ S, m e := by
          have hadd := Finset.add_sum_erase S m he₀
          have hrest : ∑ e ∈ S.erase e₀, 2 ≤ ∑ e ∈ S.erase e₀, m e :=
            Finset.sum_le_sum fun e he => hge e (Finset.mem_of_mem_erase he)
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem he₀] at hrest
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
          omega
        omega
      obtain ⟨e, he, hlt⟩ := hex
      refine Finset.prod_eq_zero he ?_
      have h01 : m e = 0 ∨ m e = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0]; exact fd_1d_zero
      · rw [h1]; exact fd_1d_one
    have hdegTwo_prod : ∏ e ∈ S, ∑ a : Fin 3, wt3 a * (a.1 : ℤ) ^ (DegTwo S e) = (2 : ℤ) ^ S.card := by
      calc
        ∏ e ∈ S, ∑ a : Fin 3, wt3 a * (a.1 : ℤ) ^ (DegTwo S e)
            = ∏ _e ∈ S, (2 : ℤ) := by
              refine Finset.prod_congr rfl fun e he => ?_
              rw [degTwo_apply]
              simp only [he, ite_true]
              exact fd_1d_two
        _ = (2 : ℤ) ^ S.card := by rw [Finset.prod_const]
    by_cases hmem : DegTwo S ∈ P.support
    · rw [← Finset.add_sum_erase P.support _ hmem]
      have hzero : ∑ m ∈ P.support.erase (DegTwo S),
          P.coeff m * ∏ e ∈ S, ∑ a : Fin 3, wt3 a * (a.1 : ℤ) ^ m e = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [hmono m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm), mul_zero]
      rw [hzero, add_zero, hdegTwo_prod]
    · have hzero : ∑ m ∈ P.support,
          P.coeff m * ∏ e ∈ S, ∑ a : Fin 3, wt3 a * (a.1 : ℤ) ^ m e = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [hmono m hm (fun h => hmem (h ▸ hm)), mul_zero]
      have hcoeff0 : P.coeff (DegTwo S) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hzero, hcoeff0, zero_mul]
  have hsideB : ∑ c ∈ Fun3, (∏ e ∈ S, wt3 (c e)) *
      MvPolynomial.eval (fun e => ((c e).1 : ℤ)) P =
      ((-1 : ℤ) ^ ((ActV' ends S).card / 2) * SigSum' ends S ρ) * (2 : ℤ) ^ S.card := by
    have heval_prod : ∀ c : E → Fin 3,
        MvPolynomial.eval (fun e => ((c e).1 : ℤ)) P =
        ∏ v ∈ ActV' ends S,
          (((c (ρ v 0)).1 : ℤ) - (c (ρ v 1)).1) *
          (((c (ρ v 1)).1 : ℤ) - (c (ρ v 2)).1) *
          (((c (ρ v 2)).1 : ℤ) - (c (ρ v 0)).1) := by
      intro c
      simp only [P, VPoly, vFactor, map_prod, map_mul, map_sub, MvPolynomial.eval_X]
    have hnoncol : ∀ c ∈ Fun3, c ∉ Col3' ends S →
        MvPolynomial.eval (fun e => ((c e).1 : ℤ)) P = 0 := by
      intro c hc hnc
      rw [heval_prod]
      have hc0 : ∀ e, e ∉ S → c e = 0 := (Finset.mem_filter.mp hc).2
      have hnotprop : ¬ (∀ e ∈ S, ∀ f ∈ S, Adj' ends e f → c e ≠ c f) := by
        intro hprop
        exact hnc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc0, hprop⟩)
      push Not at hnotprop
      obtain ⟨e, he, f, hf, ⟨hne, v, hve, hvf⟩, hcef⟩ := hnotprop
      have hv : v ∈ ActV' ends S := mem_actV_of_mem ends he hve
      have hestar : e ∈ Star' ends S v := Finset.mem_filter.mpr ⟨he, hve⟩
      have hfstar : f ∈ Star' ends S v := Finset.mem_filter.mpr ⟨hf, hvf⟩
      rw [← hrot v hv] at hestar hfstar
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hestar
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hfstar
      have hij : i ≠ j := fun h => hne (by rw [← hi, ← hj, h])
      refine Finset.prod_eq_zero hv ?_
      rw [vandermonde_fin3]
      split_ifs with hdiff
      · exfalso
        have hceq : c (ρ v i) = c (ρ v j) := by rw [hi, hj, hcef]
        fin_cases i <;> fin_cases j <;> simp_all
      · rfl
    have hcol : ∀ c ∈ Col3' ends S,
        (∏ e ∈ S, wt3 (c e)) * MvPolynomial.eval (fun e => ((c e).1 : ℤ)) P =
        ((-1 : ℤ) ^ ((ActV' ends S).card / 2) * (2 : ℤ) ^ S.card) * ColSgn' ends S ρ c := by
      intro c hc
      rw [prod_wt3_col3 ends hloop hcub hrot hc, heval_prod]
      have hprop := (Finset.mem_filter.mp hc).2.2
      have hv_fac : ∀ v ∈ ActV' ends S,
          (((c (ρ v 0)).1 : ℤ) - (c (ρ v 1)).1) *
          (((c (ρ v 1)).1 : ℤ) - (c (ρ v 2)).1) *
          (((c (ρ v 2)).1 : ℤ) - (c (ρ v 0)).1) =
          2 * TriSgn' (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2)) := by
        intro v hv
        have hs0 := Finset.mem_filter.mp (rot_mem_star ends hrot hv 0)
        have hs1 := Finset.mem_filter.mp (rot_mem_star ends hrot hv 1)
        have hs2 := Finset.mem_filter.mp (rot_mem_star ends hrot hv 2)
        have h01 : c (ρ v 0) ≠ c (ρ v 1) :=
          hprop _ hs0.1 _ hs1.1 ⟨fun h => by have := rot_inj ends hcub hrot hv h; contradiction,
            v, hs0.2, hs1.2⟩
        have h12 : c (ρ v 1) ≠ c (ρ v 2) :=
          hprop _ hs1.1 _ hs2.1 ⟨fun h => by have := rot_inj ends hcub hrot hv h; contradiction,
            v, hs1.2, hs2.2⟩
        have h02 : c (ρ v 0) ≠ c (ρ v 2) :=
          hprop _ hs0.1 _ hs2.1 ⟨fun h => by have := rot_inj ends hcub hrot hv h; contradiction,
            v, hs0.2, hs2.2⟩
        have hcond : c (ρ v 0) ≠ c (ρ v 1) ∧ c (ρ v 1) ≠ c (ρ v 2) ∧ c (ρ v 0) ≠ c (ρ v 2) :=
          ⟨h01, h12, h02⟩
        rw [vandermonde_fin3]
        split_ifs
        rfl
      rw [Finset.prod_congr rfl hv_fac, Finset.prod_mul_distrib, Finset.prod_const]
      have hhand := handshaking ends hloop hcub
      have hexp : (ActV' ends S).card / 2 + (ActV' ends S).card = S.card := by omega
      calc
        ((-1 : ℤ) ^ ((ActV' ends S).card / 2) * (2 : ℤ) ^ ((ActV' ends S).card / 2)) *
            ((2 : ℤ) ^ (ActV' ends S).card * ColSgn' ends S ρ c)
            = (-1 : ℤ) ^ ((ActV' ends S).card / 2) *
                ((2 : ℤ) ^ ((ActV' ends S).card / 2) * (2 : ℤ) ^ (ActV' ends S).card) *
                ColSgn' ends S ρ c := by ring
        _ = ((-1 : ℤ) ^ ((ActV' ends S).card / 2) * (2 : ℤ) ^ S.card) *
              ColSgn' ends S ρ c := by rw [← pow_add, hexp]
    have hsub : Col3' ends S ⊆ Fun3 := by
      intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2.1⟩
    rw [← Finset.sum_subset hsub (fun c hc hnc => by rw [hnoncol c hc hnc, mul_zero])]
    rw [Finset.sum_congr rfl hcol, ← Finset.mul_sum]
    unfold SigSum'
    ring
  have heq := hsideA.symm.trans hsideB
  exact mul_right_cancel₀ (pow_ne_zero S.card (by norm_num : (2 : ℤ) ≠ 0)) heq

theorem Conjectures.ListEdgeColouring.NonzeroSigmaAlonTarsiElimination : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let Cubic : SetE → Prop := fun S => S.Nonempty ∧ ∀ v ∈ ActV S, (Star S v).card = 3
    let TriSgn : Fin 3 → Fin 3 → Fin 3 → ℤ := fun a b d => if a + 1 = b ∧ b + 1 = d then 1 else -1
    let Col3 : SetE → Finset (E → Fin 3) := fun S => Finset.univ.filter (fun c => (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f)
    let Rot : SetE → (V → Fin 3 → E) → Prop := fun S ρ => ∀ v ∈ ActV S, Finset.univ.image (ρ v) = Star S v
    let ColSgn : SetE → (V → Fin 3 → E) → (E → Fin 3) → ℤ := fun S ρ c => ∏ v ∈ ActV S, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))
    let SigSum : SetE → (V → Fin 3 → E) → ℤ := fun S ρ => ∑ c ∈ Col3 S, ColSgn S ρ c
    (Loop → ∀ (S : SetE) (L : Lists), Cubic S → Exact S 3 L →
      ((∃ ρ, Rot S ρ ∧ SigSum S ρ ≠ 0) ∨ Odd ((Col3 S).card / 6)) → Sol S L)) := by
  intro V E inst ends SetE Lists Color Loop Adj Proper Fits Sol Exact Star ActV Cubic TriSgn
    Col3 Rot ColSgn SigSum hloop S L hcub hexact hdisj
  have hρ : ∃ ρ : V → Fin 3 → E, Rot' ends S ρ ∧ SigSum' ends S ρ ≠ 0 := by
    rcases hdisj with ⟨ρ, hrot, hsig⟩ | hodd
    · exact ⟨ρ, hrot, hsig⟩
    · obtain ⟨ρ, hrot⟩ := exists_rot ends hcub
      refine ⟨ρ, hrot, ?_⟩
      have hpar := parity_sigSum_div_six ends hloop hcub hrot
      have hmod1 : ((Col3' ends S).card / 6) % 2 = 1 := Nat.odd_iff.mp hodd
      rw [hmod1] at hpar
      intro hzero
      rw [hzero] at hpar
      norm_num at hpar
  obtain ⟨ρ, hrot, hsig⟩ := hρ
  have hcoeff : (VPoly ends S ρ).coeff (DegTwo S) ≠ 0 := by
    rw [vandermonde_scheim_coeff ends hloop hcub hrot]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) hsig
  have hdeg : (VPoly ends S ρ).totalDegree = (DegTwo S).degree := by
    have hle1 : (DegTwo S).degree ≤ (VPoly ends S ρ).totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
    have hle2 : (VPoly ends S ρ).totalDegree ≤ (DegTwo S).degree := by
      rw [degTwo_degree]
      exact totalDegree_VPoly_le ends hloop hcub ρ
    exact le_antisymm hle2 hle1
  let LZ : E → Finset ℤ := fun e => if e ∈ S then (L e).image Int.ofNat else {0}
  have hcard : ∀ e, (DegTwo S) e < (LZ e).card := by
    intro e
    rw [degTwo_apply]
    by_cases he : e ∈ S
    · simp only [LZ, he, ite_true]
      rw [Finset.card_image_of_injective _ (fun a b h => Int.ofNat.inj h), hexact e he]
      omega
    · simp only [LZ, he, ite_false, Finset.card_singleton]
      omega
  obtain ⟨s, hs, heval⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    (VPoly ends S ρ) (DegTwo S) hcoeff hdeg LZ hcard
  let c : Color := fun e => (s e).toNat
  refine ⟨c, ?_, ?_⟩
  · intro e he f hf ⟨hne, v, hve, hvf⟩
    have hv : v ∈ ActV' ends S := mem_actV_of_mem ends he hve
    have hestar : e ∈ Star' ends S v := Finset.mem_filter.mpr ⟨he, hve⟩
    have hfstar : f ∈ Star' ends S v := Finset.mem_filter.mpr ⟨hf, hvf⟩
    rw [← hrot v hv] at hestar hfstar
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hestar
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hfstar
    have hij : i ≠ j := fun h => hne (by rw [← hi, ← hj, h])
    have heval_v : (s (ρ v 0) - s (ρ v 1)) * (s (ρ v 1) - s (ρ v 2)) *
        (s (ρ v 2) - s (ρ v 0)) ≠ 0 := by
      intro hz
      apply heval
      simp only [VPoly, vFactor, map_prod, map_mul, map_sub, MvPolynomial.eval_X]
      exact Finset.prod_eq_zero hv hz
    have h01 : s (ρ v 0) ≠ s (ρ v 1) := fun h => heval_v (by simp [h])
    have h12 : s (ρ v 1) ≠ s (ρ v 2) := fun h => heval_v (by simp [h])
    have h20 : s (ρ v 2) ≠ s (ρ v 0) := fun h => heval_v (by simp [h])
    have hsef : s e ≠ s f := by
      rw [← hi, ← hj]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01
      · exact h20.symm
      · exact h01.symm
      · exact absurd rfl hij
      · exact h12
      · exact h20
      · exact h12.symm
      · exact absurd rfl hij
    obtain ⟨n, _, hn⟩ := Finset.mem_image.mp (by simpa [LZ, he] using hs e)
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (by simpa [LZ, hf] using hs f)
    intro hce
    apply hsef
    have hcn : c e = n := by simp [c, ← hn]
    have hcm : c f = m := by simp [c, ← hm]
    rw [← hn, ← hm, ← hcn, ← hcm, hce]
  · intro e he
    obtain ⟨n, hnL, hn⟩ := Finset.mem_image.mp (by simpa [LZ, he] using hs e)
    have hcn : c e = n := by simp [c, ← hn]
    rwa [hcn]
