import Mathlib
import Conjectures.BenGreen.U4Lower.PolyDeg
import Conjectures.BenGreen.U4Lower.RegularFactor
import Conjectures.BenGreen.U4Lower.BiasRank

open Finset

namespace Conjectures.BenGreen.U4Lower

open Classical

noncomputable section

/-! ### Part 1: Multilinear bias on subspaces and on `Ψ_i` linear combinations -/

/-- Restricting a `d`-linear form (`d ≥ 2`) to a product of subspaces `U_j ⊆ Z_j` increases its
multilinear bias by at most the total index `|Z| / |U|`. -/
lemma mbias_restrict_subspaces_le {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {Z : Fin d → Type*} [∀ j, AddCommGroup (Z j)] [∀ j, Module (ZMod p) (Z j)] [∀ j, Fintype (Z j)]
    (U : ∀ j : Fin d, Submodule (ZMod p) (Z j))
    (M : (∀ j : Fin d, Z j) → ZMod p) (hM : IsMultilinear M) :
    mbias (fun u : ∀ j : Fin d, U j => M (fun j => (u j).1)) ≤
      ((Fintype.card (∀ j : Fin d, Z j) : ℝ) / (Fintype.card (∀ j : Fin d, U j) : ℝ)) * mbias M := by
  let S_box : Finset (Fin d) → Finset (∀ j : Fin d, Z j) := fun S =>
    Fintype.piFinset fun j => if j ∈ S then (Finset.univ.filter fun v : Z j => v ∈ U j) else Finset.univ
  have hstep : ∀ (S : Finset (Fin d)) (j0 : Fin d), j0 ∉ S →
      (∑ u ∈ S_box (insert j0 S), eChar (M u)).re ≤ (∑ u ∈ S_box S, eChar (M u)).re := by
    intro S j0 hj0
    let RestType := ∀ j : {j : Fin d // j ≠ j0}, Z j.1
    let RestSub : Finset RestType := Fintype.piFinset fun j : {j : Fin d // j ≠ j0} =>
      if j.1 ∈ S then (Finset.univ.filter fun v : Z j.1 => v ∈ U j.1) else Finset.univ
    let e : (∀ j : Fin d, Z j) ≃ Z j0 × RestType :=
      { toFun := fun u => (u j0, fun j => u j.1)
        invFun := fun q j => if h : j = j0 then h ▸ q.1 else q.2 ⟨j, h⟩
        left_inv := fun u => by
          ext j; by_cases h : j = j0
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨v, r⟩ => by
          refine Prod.ext (by simp) ?_
          ext j; simp [j.2] }
    have hsum_set : ∀ (T : Finset (Z j0)),
        (∑ u ∈ Fintype.piFinset (fun j : Fin d =>
            if h : j = j0 then h ▸ T else
              if j ∈ S then (Finset.univ.filter fun v : Z j => v ∈ U j) else Finset.univ), eChar (M u)) =
        ∑ v ∈ T, ∑ r ∈ RestSub, eChar (M (e.symm (v, r))) := by
      intro T
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_nbij (fun q : Z j0 × RestType => e.symm q) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨v, r⟩ hq
        rw [Finset.mem_product] at hq
        rw [Fintype.mem_piFinset]
        intro j; by_cases hj : j = j0
        · subst hj; simpa [e] using hq.1
        · simp only [hj, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
          exact Fintype.mem_piFinset.mp hq.2 ⟨j, hj⟩
      · intro q1 _ q2 _ heq; exact e.symm.injective heq
      · intro u hu
        rw [Finset.mem_coe, Fintype.mem_piFinset] at hu
        refine ⟨e u, Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩), e.symm_apply_apply u⟩
        · have h0 := hu j0; simpa [e] using h0
        · rw [Fintype.mem_piFinset]
          intro ⟨j, hj⟩
          have h1 := hu j
          simpa [hj, e] using h1
    have hbox_ins : S_box (insert j0 S) = Fintype.piFinset (fun j : Fin d =>
        if h : j = j0 then h ▸ (Finset.univ.filter fun v : Z j0 => v ∈ U j0) else
          if j ∈ S then (Finset.univ.filter fun v : Z j => v ∈ U j) else Finset.univ) := by
      ext u; simp only [S_box, Fintype.mem_piFinset]
      refine forall_congr' fun j => ?_
      by_cases hj : j = j0
      · subst hj; simp
      · simp [hj]
    have hbox_S : S_box S = Fintype.piFinset (fun j : Fin d =>
        if h : j = j0 then h ▸ (Finset.univ : Finset (Z j0)) else
          if j ∈ S then (Finset.univ.filter fun v : Z j => v ∈ U j) else Finset.univ) := by
      ext u; simp only [S_box, Fintype.mem_piFinset]
      refine forall_congr' fun j => ?_
      by_cases hj : j = j0
      · subst hj; simp [hj0]
      · simp [hj]
    rw [hbox_ins, hbox_S, hsum_set, hsum_set, Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => ?_
    -- Show `0 ≤ (∑ r ∈ RestSub, eChar (M (e.symm (v, r)))).re` using `mbias_eq_ofReal`!
    obtain ⟨j1, hj1⟩ : ∃ j1 : Fin d, j1 ≠ j0 := by
      by_cases h0 : j0 = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    let Wj : ∀ j : {j : Fin d // j ≠ j0}, Submodule (ZMod p) (Z j.1) := fun j =>
      if j.1 ∈ S then U j.1 else ⊤
    let RestMod := ∀ j : {j : Fin d // j ≠ j0}, Wj j
    have hsum_mod : ∑ r ∈ RestSub, eChar (M (e.symm (v, r))) =
        ∑ r : RestMod, eChar (M (e.symm (v, fun j => (r j).1))) := by
      symm
      refine Finset.sum_nbij (fun r : RestMod => fun j => (r j).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r _
        rw [Fintype.mem_piFinset]
        intro j; by_cases hjs : j.1 ∈ S
        · simp only [hjs, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmem := (r j).2; simpa [Wj, hjs] using hmem
        · simp [hjs]
      · intro r1 _ r2 _ heq; ext j; exact congrFun heq j
      · intro r hr
        rw [Finset.mem_coe, Fintype.mem_piFinset] at hr
        refine ⟨fun j => ⟨r j, ?_⟩, Finset.mem_univ _, rfl⟩
        by_cases hjs : j.1 ∈ S
        · have := hr j; simp only [hjs, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at this
          simpa [Wj, hjs] using this
        · simp [Wj, hjs]
    rw [hsum_mod]
    -- Apply `sum_eChar_linear` on coordinate `j1`!
    let j1' : {j : Fin d // j ≠ j0} := ⟨j1, hj1⟩
    let Rest2 := ∀ j : {j : {j : Fin d // j ≠ j0} // j ≠ j1'}, Wj j.1
    let e2 : RestMod ≃ Wj j1' × Rest2 :=
      { toFun := fun r => (r j1', fun j => r j.1)
        invFun := fun q j => if h : j = j1' then h ▸ q.1 else q.2 ⟨j, h⟩
        left_inv := fun r => by
          ext j
          by_cases h : j = j1'
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨w, r2⟩ => by refine Prod.ext (by simp) ?_; ext j; simp [j.2] }
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type_right, Complex.re_sum]
    refine Finset.sum_nonneg fun r2 _ => ?_
    let u0 : ∀ j : Fin d, Z j := e.symm (v, fun j => (e2.symm (0, r2) j).1)
    have hupd : ∀ w : Wj j1', e.symm (v, fun j => (e2.symm (w, r2) j).1) = Function.update u0 j1 w.1 := by
      intro w; ext j
      by_cases h0 : j = j0
      · subst h0
        have hne : j ≠ j1 := Ne.symm hj1
        simp [e, u0, Function.update_of_ne hne]
      · by_cases h1 : j = j1
        · subst h1
          have heq' : (⟨j, h0⟩ : {j : Fin d // j ≠ j0}) = j1' := Subtype.ext rfl
          simp [e, e2, heq', h0]
          rfl
        · have hne' : (⟨j, h0⟩ : {j : Fin d // j ≠ j0}) ≠ j1' := fun h => h1 (congrArg Subtype.val h)
          simp [e, e2, u0, h0, h1, hne']
    let L : Wj j1' →ₗ[ZMod p] ZMod p :=
      { toFun := fun w => M (Function.update u0 j1 w.1)
        map_add' := fun w1 w2 => (hM u0 j1).map_add w1.1 w2.1
        map_smul' := fun c w => (hM u0 j1).map_smul c w.1 }
    have hL : ∀ w : Wj j1', M (e.symm (v, fun j => (e2.symm (w, r2) j).1)) = L w := fun w => by
      rw [hupd w]; rfl
    simp_rw [hL, sum_eChar_linear L]
    split_ifs <;> simp
  have hall : ∀ S : Finset (Fin d),
      (∑ u ∈ S_box S, eChar (M u)).re ≤ (∑ u ∈ S_box ∅, eChar (M u)).re := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert j0 S hj0 ih => exact le_trans (hstep S j0 hj0) ih
  have huniv_eq : ∑ u : ∀ j : Fin d, U j, eChar (M (fun j => (u j).1)) =
      ∑ u ∈ S_box Finset.univ, eChar (M u) := by
    refine Finset.sum_nbij (fun u : ∀ j : Fin d, U j => fun j => (u j).1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u _
      rw [Fintype.mem_piFinset]
      intro j; simp [(u j).2]
    · intro u1 _ u2 _ heq; ext j; exact congrFun heq j
    · intro u hu
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hu
      refine ⟨fun j => ⟨u j, by simpa using hu j⟩, Finset.mem_univ _, rfl⟩
  have hempty_eq : S_box ∅ = Finset.univ := by
    ext u; simp [S_box]
  have hsum_le : (∑ u : ∀ j : Fin d, U j, eChar (M (fun j => (u j).1))).re ≤
      (∑ u : ∀ j : Fin d, Z j, eChar (M u)).re := by
    rw [huniv_eq]; simpa [hempty_eq] using hall Finset.univ
  have hU_pos : (0 : ℝ) < (Fintype.card (∀ j : Fin d, U j) : ℝ) := by
    have : Nonempty (∀ j : Fin d, U j) := ⟨fun _ => 0⟩; exact_mod_cast Fintype.card_pos
  have hZ_pos : (0 : ℝ) < (Fintype.card (∀ j : Fin d, Z j) : ℝ) := by
    have : Nonempty (∀ j : Fin d, Z j) := ⟨fun _ => 0⟩; exact_mod_cast Fintype.card_pos
  simp only [mbias]
  have hre_U : ((Fintype.card (∀ j : Fin d, U j) : ℂ)⁻¹ *
      ∑ u : ∀ j : Fin d, U j, eChar (M (fun j => (u j).1))).re =
      (Fintype.card (∀ j : Fin d, U j) : ℝ)⁻¹ *
      (∑ u : ∀ j : Fin d, U j, eChar (M (fun j => (u j).1))).re := by
    have hcast : (Fintype.card (∀ j : Fin d, U j) : ℂ)⁻¹ =
        (((Fintype.card (∀ j : Fin d, U j) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  have hre_Z : ((Fintype.card (∀ j : Fin d, Z j) : ℂ)⁻¹ *
      ∑ u : ∀ j : Fin d, Z j, eChar (M u)).re =
      (Fintype.card (∀ j : Fin d, Z j) : ℝ)⁻¹ *
      (∑ u : ∀ j : Fin d, Z j, eChar (M u)).re := by
    have hcast : (Fintype.card (∀ j : Fin d, Z j) : ℂ)⁻¹ =
        (((Fintype.card (∀ j : Fin d, Z j) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  rw [hre_U, hre_Z]
  calc (Fintype.card (∀ j : Fin d, U j) : ℝ)⁻¹ * (∑ u : ∀ j : Fin d, U j, eChar (M (fun j => (u j).1))).re
      ≤ (Fintype.card (∀ j : Fin d, U j) : ℝ)⁻¹ * (∑ u : ∀ j : Fin d, Z j, eChar (M u)).re :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((Fintype.card (∀ j : Fin d, Z j) : ℝ) / (Fintype.card (∀ j : Fin d, U j) : ℝ)) *
          ((Fintype.card (∀ j : Fin d, Z j) : ℝ)⁻¹ * (∑ u : ∀ j : Fin d, Z j, eChar (M u)).re) := by
        field_simp [hU_pos.ne', hZ_pos.ne']

/-- Bernoulli inequality: `1 - k * x ≤ (1 - x)^k` for `0 ≤ x ≤ 1`. -/
lemma bernoulli_sub_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_sub_le x hx0 hx1 k
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hexp : (1 - (k : ℝ) * x) * (1 - x) = 1 - ((k + 1 : ℕ) : ℝ) * x + (k : ℝ) * x ^ 2 := by
      push_cast; ring
    have hkx2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    rw [pow_succ]
    linarith

/-- Any nontrivial linear combination `∑_i v_i Ψ_i` of the multilinear blocks `Ψ_i` (`d = s - 1 ≥ 2`)
has multilinear bias at most `((d - 1) / p)^R`. -/
lemma mbias_psi_lincomb_le {p d n R : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (v : Fin n → ZMod p) (hv : v ≠ 0) :
    mbias (U := fun _ : Fin d => Fin n → Fin R → ZMod p)
      (fun u => ∑ i : Fin n, v i * ∑ r : Fin R, ∏ j : Fin d, u j i r) ≤
      (((d - 1 : ℕ) : ℝ) / (p : ℝ)) ^ R := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, v i0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  -- Factor `Fin d → Fin n → Fin R → ZMod p` as `(Fin n × Fin R) → (Fin d → ZMod p)`.
  let e : (Fin d → Fin n → Fin R → ZMod p) ≃ (Fin n × Fin R → (Fin d → ZMod p)) :=
    { toFun := fun u ir j => u j ir.1 ir.2
      invFun := fun W j i r => W (i, r) j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsingle_lin : ∀ c : ZMod p,
      ∀ (w : Fin d → ZMod p) (j0 : Fin d),
        IsLinearMap (ZMod p) (fun x : ZMod p => c * ∏ j : Fin d, Function.update w j0 x j) := by
    intro c w j0
    have hrew : ∀ x : ZMod p, c * ∏ j : Fin d, Function.update w j0 x j =
        (c * ∏ j ∈ Finset.univ.erase j0, w j) * x := by
      intro x
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase j0, Function.update w j0 x j =
          ∏ j ∈ Finset.univ.erase j0, w j :=
        Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [hrest]; ring
    exact {
      map_add := fun x y => by simp_rw [hrew]; ring
      map_smul := fun a x => by simp_rw [hrew, smul_eq_mul]; ring }
  -- Compute single-block bias for `c ≠ 0`: `≤ (d - 1) / p`.
  have hsingle_le : ∀ c : ZMod p, c ≠ 0 →
      mbias (U := fun _ : Fin d => ZMod p) (fun w => c * ∏ j : Fin d, w j) ≤ ((d - 1 : ℕ) : ℝ) / (p : ℝ) := by
    intro c hc
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    let jlast : Fin d := ⟨d', by omega⟩
    let Rest := Fin d' → ZMod p
    let eW : (Fin d → ZMod p) ≃ ZMod p × Rest :=
      { toFun := fun w => (w jlast, fun j => w ⟨j.1, by omega⟩)
        invFun := fun q j => if h : j.1 < d' then q.2 ⟨j.1, h⟩ else q.1
        left_inv := fun w => by
          ext j; by_cases h : j.1 < d'
          · simp [h]
          · have hjeq : j = jlast := Fin.ext (by simp only [jlast]; omega)
            simp [hjeq]
        right_inv := fun ⟨a, r⟩ => by
          refine Prod.ext ?_ ?_
          · simp [jlast]
          · ext j; simp [j.2] }
    have hprod_split : ∀ (a : ZMod p) (r : Rest),
        c * ∏ j : Fin d, eW.symm (a, r) j = (c * ∏ j : Fin d', r j) * a := by
      intro a r
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jlast)]
      have hlast : eW.symm (a, r) jlast = a := by simp [eW, jlast]
      have hrest : ∏ j ∈ Finset.univ.erase jlast, eW.symm (a, r) j = ∏ j : Fin d', r j := by
        symm
        refine Finset.prod_nbij (fun j : Fin d' => (⟨j.1, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [jlast] at this; omega,
            Finset.mem_univ _⟩
        · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
        · intro j hj
          have hne : j ≠ jlast := Finset.ne_of_mem_erase (Finset.mem_coe.mp hj)
          have hlt : j.1 < d' := by
            have hjlt : j.1 < d := j.2
            have : j.1 ≠ d' := fun h => hne (Fin.ext (by simp [jlast, h]))
            omega
          exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _; simp [eW, j.2]
      rw [hlast, hrest]; ring
    have hsum : ∑ w : Fin d → ZMod p, eChar (c * ∏ j : Fin d, w j) =
        (p : ℂ) * ((Finset.univ.filter fun r : Rest => ∏ j : Fin d', r j = 0).card : ℂ) := by
      rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type_right]
      simp_rw [hprod_split, sum_eChar_zmod]
      have hiff : ∀ r : Rest, (c * ∏ j : Fin d', r j = 0) ↔ (∏ j : Fin d', r j = 0) := fun r =>
        ⟨fun h => (mul_eq_zero.mp h).resolve_left hc, fun h => by rw [h, mul_zero]⟩
      simp_rw [hiff, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hnz_card : (Finset.univ.filter fun r : Rest => ∏ j : Fin d', r j ≠ 0).card = (p - 1) ^ d' := by
      have heq : (Finset.univ.filter fun r : Rest => ∏ j : Fin d', r j ≠ 0) =
          Fintype.piFinset (fun _ : Fin d' => (Finset.univ : Finset (ZMod p)).erase 0) := by
        ext r
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp [Finset.prod_ne_zero_iff]
      rw [heq, Fintype.card_piFinset]
      simp [Finset.card_erase_of_mem, ZMod.card]
    have hz_card : (Finset.univ.filter fun r : Rest => ∏ j : Fin d', r j = 0).card + (p - 1) ^ d' = p ^ d' := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Rest)
        (fun r => ∏ j : Fin d', r j = 0) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Rest, Fintype.card_fun,
        Fintype.card_fin, ZMod.card] at h
      rwa [hnz_card] at h
    have hmb : mbias (U := fun _ : Fin d => ZMod p) (fun w => c * ∏ j : Fin d, w j) =
        1 - (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ d' := by
      simp only [mbias, hsum]
      have hcardW : Fintype.card (Fin d → ZMod p) = p * p ^ d' := by
        simp [Fintype.card_fin, ZMod.card, hd', pow_succ']
      rw [hcardW, Nat.cast_mul, Nat.cast_pow]
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have hsimp : ((p : ℂ) * (p : ℂ) ^ d')⁻¹ * ((p : ℂ) * ((Finset.univ.filter fun r : Rest => ∏ j : Fin d', r j = 0).card : ℂ)) =
          (((((Finset.univ.filter fun r : Rest => ∏ j : Fin d', r j = 0).card : ℝ) / (p : ℝ) ^ d') : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_natCast]
        field_simp [hp_ne]
      rw [hsimp, Complex.ofReal_re]
      have hz_r : ((Finset.univ.filter fun r : Rest => ∏ j : Fin d', r j = 0).card : ℝ) =
          (p : ℝ) ^ d' - ((p - 1 : ℕ) : ℝ) ^ d' := by
        have hcast : (((Finset.univ.filter fun r : Rest => ∏ j : Fin d', r j = 0).card : ℕ) : ℝ) +
            (((p - 1) ^ d' : ℕ) : ℝ) = ((p ^ d' : ℕ) : ℝ) := by exact_mod_cast hz_card
        push_cast at hcast; linarith
      rw [hz_r, sub_div, div_self (pow_ne_zero d' hp_pos.ne'), div_pow]
    rw [hmb]
    have hsub : (((p - 1 : ℕ) : ℝ) / (p : ℝ)) = 1 - 1 / (p : ℝ) := by
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hcast, sub_div, div_self hp_pos.ne']
    rw [hsub]
    have hbern := bernoulli_sub_le (1 / (p : ℝ)) (by positivity) (by rw [div_le_one hp_pos]; exact_mod_cast (by omega : 1 ≤ p)) d'
    have hd'_eq : d' = d - 1 := by omega
    rw [← hd'_eq]
    linarith [show (d' : ℝ) * (1 / (p : ℝ)) = (d' : ℝ) / (p : ℝ) by ring]
  -- Factor the global `mbias` as product over `(i, r) : Fin n × Fin R`.
  have hprod_mbias : mbias (U := fun _ : Fin d => Fin n → Fin R → ZMod p)
      (fun u => ∑ i : Fin n, v i * ∑ r : Fin R, ∏ j : Fin d, u j i r) =
      ∏ ir : Fin n × Fin R, mbias (U := fun _ : Fin d => ZMod p) (fun w => v ir.1 * ∏ j : Fin d, w j) := by
    have hsum_fac : ∑ u : Fin d → Fin n → Fin R → ZMod p,
          eChar (∑ i : Fin n, v i * ∑ r : Fin R, ∏ j : Fin d, u j i r) =
        ∏ ir : Fin n × Fin R, ∑ w : Fin d → ZMod p, eChar (v ir.1 * ∏ j : Fin d, w j) := by
      rw [← Equiv.sum_comp e.symm]
      have hrew : ∀ W : Fin n × Fin R → (Fin d → ZMod p),
          eChar (∑ i : Fin n, v i * ∑ r : Fin R, ∏ j : Fin d, e.symm W j i r) =
          ∏ ir : Fin n × Fin R, eChar (v ir.1 * ∏ j : Fin d, W ir j) := by
        intro W
        rw [← eChar_sum, Fintype.sum_prod_type]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; rfl
      simp_rw [hrew]
      exact (Fintype.prod_sum (fun (ir : Fin n × Fin R) (w : Fin d → ZMod p) =>
        eChar (v ir.1 * ∏ j : Fin d, w j))).symm
    have hcard_fac : (Fintype.card (Fin d → Fin n → Fin R → ZMod p) : ℂ) =
        ∏ _ir : Fin n × Fin R, (Fintype.card (Fin d → ZMod p) : ℂ) := by
      have h1 : Fintype.card (Fin d → Fin n → Fin R → ZMod p) =
          Fintype.card (Fin n × Fin R → (Fin d → ZMod p)) := Fintype.card_congr e
      rw [h1, Fintype.card_fun, Nat.cast_pow, Finset.prod_const, Finset.card_univ]
    have hmb_c : ((Fintype.card (Fin d → Fin n → Fin R → ZMod p) : ℂ)⁻¹ *
          ∑ u : Fin d → Fin n → Fin R → ZMod p, eChar (∑ i : Fin n, v i * ∑ r : Fin R, ∏ j : Fin d, u j i r)) =
        ∏ ir : Fin n × Fin R, (mbias (U := fun _ : Fin d => ZMod p) (fun w => v ir.1 * ∏ j : Fin d, w j) : ℂ) := by
      rw [hsum_fac, hcard_fac, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ir _ =>
        (mbias_eq_ofReal (by omega : 1 ≤ d) (U := fun _ : Fin d => ZMod p) _ (hsingle_lin (v ir.1))).1
    change ((Fintype.card (Fin d → Fin n → Fin R → ZMod p) : ℂ)⁻¹ *
      ∑ u : Fin d → Fin n → Fin R → ZMod p, eChar (∑ i : Fin n, v i * ∑ r : Fin R, ∏ j : Fin d, u j i r)).re = _
    rw [hmb_c, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hprod_mbias, Fintype.prod_prod_type]
  have hprod_le1 : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ),
      (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ 1) → ∏ x ∈ s, f x ≤ 1 := by
    intro ι s f h0 h1
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hnn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx)
      calc f a * ∏ x ∈ s, f x ≤ 1 * 1 :=
            mul_le_mul (h1 a (Finset.mem_insert_self a s))
              (ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx)) (fun x hx => h1 x (Finset.mem_insert_of_mem hx)))
              hnn zero_le_one
        _ = 1 := one_mul 1
  have hfac_bounds : ∀ i : Fin n,
      0 ≤ (∏ _r : Fin R, mbias (U := fun _ : Fin d => ZMod p) (fun w => v i * ∏ j : Fin d, w j)) ∧
      (∏ _r : Fin R, mbias (U := fun _ : Fin d => ZMod p) (fun w => v i * ∏ j : Fin d, w j)) ≤ 1 := by
    intro i
    have h1 := (mbias_eq_ofReal (p := p) (by omega : 1 ≤ d) (U := fun _ : Fin d => ZMod p)
      (fun w : Fin d → ZMod p => v i * ∏ j : Fin d, w j) (hsingle_lin (v i))).2
    exact ⟨Finset.prod_nonneg fun _ _ => h1.1, hprod_le1 _ _ (fun _ _ => h1.1) (fun _ _ => h1.2)⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have hrest_le1 : ∏ i ∈ Finset.univ.erase i0,
      ∏ _r : Fin R, mbias (U := fun _ : Fin d => ZMod p) (fun w => v i * ∏ j : Fin d, w j) ≤ 1 :=
    hprod_le1 _ _ (fun i _ => (hfac_bounds i).1) (fun i _ => (hfac_bounds i).2)
  have hi0_le : ∏ _r : Fin R, mbias (U := fun _ : Fin d => ZMod p) (fun w => v i0 * ∏ j : Fin d, w j) ≤
      (((d - 1 : ℕ) : ℝ) / (p : ℝ)) ^ R := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (mbias_eq_ofReal (p := p) (by omega : 1 ≤ d) (U := fun _ : Fin d => ZMod p)
      (fun w : Fin d → ZMod p => v i0 * ∏ j : Fin d, w j) (hsingle_lin (v i0))).2.1
      (hsingle_le (v i0) hi0) R
  calc (∏ _r : Fin R, mbias (U := fun _ : Fin d => ZMod p) (fun w => v i0 * ∏ j : Fin d, w j)) *
        (∏ i ∈ Finset.univ.erase i0, ∏ _r : Fin R, mbias (U := fun _ : Fin d => ZMod p) (fun w => v i * ∏ j : Fin d, w j))
      ≤ (∏ _r : Fin R, mbias (U := fun _ : Fin d => ZMod p) (fun w => v i0 * ∏ j : Fin d, w j)) * 1 :=
        mul_le_mul_of_nonneg_left hrest_le1 (hfac_bounds i0).1
    _ = ∏ _r : Fin R, mbias (U := fun _ : Fin d => ZMod p) (fun w => v i0 * ∏ j : Fin d, w j) := mul_one _
    _ ≤ (((d - 1 : ℕ) : ℝ) / (p : ℝ)) ^ R := hi0_le

/-! ### Part 2: Product rule for `diffFin`, `HasSchmidtRank → HasPRank`, and `K_low` rank bound -/

/-- Exact discrete Leibniz product rule for `diffFin k`:
`diffFin k h (f * g) x = ∑ I, subsetDiff I h f (x + ∑ j ∉ I, h j) * subsetDiff (univ \ I) h g x`. -/
lemma diffFin_prod_leibniz {V R : Type*} [AddCommGroup V] [CommRing R] :
    ∀ (k : ℕ) (h : Fin k → V) (f g : V → R) (x : V),
      diffFin k h (fun y => f y * g y) x =
        ∑ I : Finset (Fin k),
          subsetDiff I h f (x + ∑ j ∈ Finset.univ \ I, h j) * subsetDiff (Finset.univ \ I) h g x
  | 0, h, f, g, x => by
    have huniq : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext I; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext j; exact Fin.elim0 j
    rw [huniq, Finset.sum_singleton]
    simp [diffFin, subsetDiff]
  | k + 1, h, f, g, x => by
    simp only [diffFin]
    have hih : ∀ y : V, diffFin k (fun j => h j.succ) (fun z => f z * g z) y =
        ∑ I : Finset (Fin k),
          subsetDiff I (fun j => h j.succ) f (y + ∑ j ∈ Finset.univ \ I, h j.succ) *
            subsetDiff (Finset.univ \ I) (fun j => h j.succ) g y :=
      fun y => diffFin_prod_leibniz k (fun j => h j.succ) f g y
    have hfn : diffFin k (fun j => h j.succ) (fun z => f z * g z) =
        fun y => ∑ I : Finset (Fin k),
          subsetDiff I (fun j => h j.succ) f (y + ∑ j ∈ Finset.univ \ I, h j.succ) *
            subsetDiff (Finset.univ \ I) (fun j => h j.succ) g y := funext hih
    rw [hfn, diff1]
    rw [← Finset.sum_sub_distrib]
    let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.succ, Fin.succ_injective k⟩
    -- Helper: `subsetDiff (I.map emb) h φ y = subsetDiff I (h ∘ succ) φ y` and
    -- `subsetDiff (insert 0 (I.map emb)) h φ y = diff1 (h 0) (subsetDiff I (h ∘ succ) φ) y`.
    have hsub_map : ∀ (I : Finset (Fin k)) (φ : V → R) (y : V),
        subsetDiff (I.map emb) h φ y = subsetDiff I (fun j => h j.succ) φ y := by
      intro I φ y
      simp only [subsetDiff]
      symm
      refine Finset.sum_nbij (fun J : Finset (Fin k) => J.map emb) ?_ ?_ ?_ ?_
      · intro J hJ; exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hJ))
      · intro J1 _ J2 _ heq; exact Finset.map_injective emb heq
      · intro K hK
        have hKsub : K ⊆ I.map emb := Finset.mem_powerset.mp (Finset.mem_coe.mp hK)
        refine ⟨K.preimage Fin.succ (Fin.succ_injective k).injOn, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_powerset]
          intro j hj
          have hmem : j.succ ∈ I.map emb := hKsub (Finset.mem_preimage.mp hj)
          simpa [emb] using hmem
        · ext a; simp only [Finset.mem_map, Finset.mem_preimage, emb, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro ha
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hKsub ha)
            exact ⟨j, ha, rfl⟩
      · intro J _
        simp [Finset.card_map, Finset.sum_map, emb]
    have hsub_ins : ∀ (I : Finset (Fin k)) (φ : V → R) (y : V),
        subsetDiff (insert 0 (I.map emb)) h φ y =
          subsetDiff I (fun j => h j.succ) φ (y + h 0) - subsetDiff I (fun j => h j.succ) φ y := by
      intro I φ y
      have hnot0 : (0 : Fin (k + 1)) ∉ I.map emb := by simp [emb, Fin.succ_ne_zero]
      conv_lhs => simp only [subsetDiff, Finset.powerset_insert]
      rw [Finset.sum_union]
      · rw [Finset.card_insert_of_notMem hnot0, add_comm]
        have h1 : ∑ J ∈ (I.map emb).powerset.image (insert 0),
            (-1 : R) ^ ((I.map emb).card + 1 - J.card) * φ (y + ∑ i ∈ J, h i) =
            subsetDiff I (fun j => h j.succ) φ (y + h 0) := by
          rw [Finset.sum_image]
          · rw [← hsub_map I φ (y + h 0)]
            simp only [subsetDiff]
            refine Finset.sum_congr rfl fun J hJ => ?_
            have h0J : (0 : Fin (k + 1)) ∉ J := fun h0 => hnot0 (Finset.mem_powerset.mp hJ h0)
            rw [Finset.card_insert_of_notMem h0J, Nat.add_sub_add_right, Finset.sum_insert h0J, add_assoc]
          · intro J1 h1 J2 h2 heq
            have h01 : (0 : Fin (k + 1)) ∉ J1 := fun h0 => hnot0 (Finset.mem_powerset.mp h1 h0)
            have h02 : (0 : Fin (k + 1)) ∉ J2 := fun h0 => hnot0 (Finset.mem_powerset.mp h2 h0)
            have := congrArg (fun s => s.erase 0) heq
            simpa [Finset.erase_insert h01, Finset.erase_insert h02] using this
        have h2 : ∑ J ∈ (I.map emb).powerset,
            (-1 : R) ^ ((I.map emb).card + 1 - J.card) * φ (y + ∑ i ∈ J, h i) =
            -subsetDiff I (fun j => h j.succ) φ y := by
          rw [← hsub_map I φ y]
          simp only [subsetDiff, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun J hJ => ?_
          have hle : J.card ≤ (I.map emb).card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
          have hsub : (I.map emb).card + 1 - J.card = ((I.map emb).card - J.card) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [h1, h2, sub_eq_add_neg]
      · rw [Finset.disjoint_left]
        intro J h1 h2
        obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp h2
        exact hnot0 (Finset.mem_powerset.mp h1 (Finset.mem_insert_self 0 K))
    have hsplit_term : ∀ I : Finset (Fin k),
        subsetDiff I (fun j => h j.succ) f (x + h 0 + ∑ j ∈ Finset.univ \ I, h j.succ) *
            subsetDiff (Finset.univ \ I) (fun j => h j.succ) g (x + h 0) -
          subsetDiff I (fun j => h j.succ) f (x + ∑ j ∈ Finset.univ \ I, h j.succ) *
            subsetDiff (Finset.univ \ I) (fun j => h j.succ) g x =
        subsetDiff (insert 0 (I.map emb)) h f (x + ∑ j ∈ Finset.univ \ insert 0 (I.map emb), h j) *
            subsetDiff (Finset.univ \ insert 0 (I.map emb)) h g x +
          subsetDiff (I.map emb) h f (x + ∑ j ∈ Finset.univ \ (I.map emb), h j) *
            subsetDiff (Finset.univ \ (I.map emb)) h g x := by
      intro I
      have hc1 : Finset.univ \ insert (0 : Fin (k + 1)) (I.map emb) = (Finset.univ \ I).map emb := by
        ext a; refine Fin.cases ?_ (fun j => ?_) a
        · simp [emb, Fin.succ_ne_zero]
        · simp [emb]
      have hc2 : Finset.univ \ (I.map emb) = insert 0 ((Finset.univ \ I).map emb) := by
        ext a; refine Fin.cases ?_ (fun j => ?_) a
        · simp [emb, Fin.succ_ne_zero]
        · simp [emb]
      have hnot0' : (0 : Fin (k + 1)) ∉ (Finset.univ \ I).map emb := by simp [emb, Fin.succ_ne_zero]
      rw [hc1, hc2, hsub_ins I f, hsub_map (Finset.univ \ I) g, hsub_map I f, hsub_ins (Finset.univ \ I) g]
      have hs1 : ∑ j ∈ (Finset.univ \ I).map emb, h j = ∑ j ∈ Finset.univ \ I, h j.succ := by
        simp [Finset.sum_map, emb]
      have hs2 : ∑ j ∈ insert 0 ((Finset.univ \ I).map emb), h j = h 0 + ∑ j ∈ Finset.univ \ I, h j.succ := by
        rw [Finset.sum_insert hnot0', hs1]
      rw [hs1, hs2]
      have hadd1 : x + ∑ j ∈ Finset.univ \ I, h j.succ + h 0 = x + h 0 + ∑ j ∈ Finset.univ \ I, h j.succ := by abel
      have hadd2 : x + (h 0 + ∑ j ∈ Finset.univ \ I, h j.succ) = x + h 0 + ∑ j ∈ Finset.univ \ I, h j.succ := by abel
      rw [hadd1, hadd2]; ring
    simp_rw [hsplit_term, Finset.sum_add_distrib]
    -- Recombine the two sums (`0 ∈ I'` and `0 ∉ I'`) into `∑ I' : Finset (Fin (k + 1))`.
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I' : Finset (Fin (k + 1)) => (0 : Fin (k + 1)) ∈ I')]
    congr 1
    · symm
      refine Finset.sum_nbij (fun I : Finset (Fin k) => insert 0 (I.map emb)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro I _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self 0 _⟩
      · intro I1 _ I2 _ heq
        have h01 : (0 : Fin (k + 1)) ∉ I1.map emb := by simp [emb, Fin.succ_ne_zero]
        have h02 : (0 : Fin (k + 1)) ∉ I2.map emb := by simp [emb, Fin.succ_ne_zero]
        have h1 := congrArg (fun s => s.erase 0) heq
        simp only [Finset.erase_insert h01, Finset.erase_insert h02] at h1
        exact Finset.map_injective emb h1
      · intro I' hI'
        have h0 : (0 : Fin (k + 1)) ∈ I' := (Finset.mem_filter.mp (Finset.mem_coe.mp hI')).2
        refine ⟨I'.preimage Fin.succ (Fin.succ_injective k).injOn, Finset.mem_univ _, ?_⟩
        ext a; refine Fin.cases ?_ (fun j => ?_) a
        · simp [h0]
        · simp [emb, Fin.succ_ne_zero]
    · symm
      refine Finset.sum_nbij (fun I : Finset (Fin k) => I.map emb) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro I _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb, Fin.succ_ne_zero]⟩
      · intro I1 _ I2 _ heq; exact Finset.map_injective emb heq
      · intro I' hI'
        have h0 : (0 : Fin (k + 1)) ∉ I' := (Finset.mem_filter.mp (Finset.mem_coe.mp hI')).2
        refine ⟨I'.preimage Fin.succ (Fin.succ_injective k).injOn, Finset.mem_univ _, ?_⟩
        ext a; refine Fin.cases ?_ (fun j => ?_) a
        · simp [h0, emb, Fin.succ_ne_zero]
        · simp [emb]

/-- Convert `HasSchmidtRank d R_1 M` (as a degree-`d` polynomial on `∀ j, U j`) to
`HasPRank (R_1 * 2^d) M` for any `d`-linear form `M` (`d ≥ 2`). -/
lemma schmidtRank_to_prank {p d : ℕ} [Fact p.Prime] (_hd : 2 ≤ d)
    {U : Fin d → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module (ZMod p) (U j)]
    {R1 : ℕ} {M : (∀ j : Fin d, U j) → ZMod p}
    (hM : IsMultilinear M) (hsch : HasSchmidtRank d R1 M) :
    HasPRank (R1 * 2 ^ d) M := by
  obtain ⟨A, B, a, b, Plow, hPlow, hdeg, hMeq⟩ := hsch
  let Uprod := ∀ j : Fin d, U j
  -- Apply `diffFin d (fun j => Pi.single j (u j)) · 0` to both sides of `hMeq`.
  have hM_diff : ∀ u : Uprod, diffFin d (fun j => (Pi.single j (u j) : Uprod)) M 0 = M u := by
    intro u
    rw [diffFin_eq_sum_subsets]
    rw [Finset.sum_eq_single Finset.univ]
    · simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul, zero_add]
      congr 1; ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro S _ hSne
      obtain ⟨j0, hj0⟩ : ∃ j0 : Fin d, j0 ∉ S := by
        by_contra hall; push Not at hall; exact hSne (Finset.eq_univ_iff_forall.mpr hall)
      have harg0 : (0 + ∑ j ∈ S, (Pi.single j (u j) : Uprod)) j0 = 0 := by
        rw [zero_add, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j0 ≠ j := fun h => hj0 (h ▸ hj)
        simp [Pi.single_eq_of_ne hne]
      have hM0 : M (0 + ∑ j ∈ S, (Pi.single j (u j) : Uprod)) = 0 := by
        have hupd : 0 + ∑ j ∈ S, (Pi.single j (u j) : Uprod) =
            Function.update (0 + ∑ j ∈ S, (Pi.single j (u j) : Uprod)) j0 0 := by
          ext j; by_cases hj : j = j0
          · subst hj; simp [harg0]
          · simp [Function.update_of_ne hj]
        rw [hupd]; exact (hM _ j0).map_zero
      rw [hM0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ Finset.univ) h
  -- Define the `R1 * 2^d` terms indexed by `(k, I) : Fin R1 × Finset (Fin d)`.
  let term : Fin R1 × Finset (Fin d) → Uprod → ZMod p := fun kI u =>
    subsetDiff kI.2 (fun j => (Pi.single j (u j) : Uprod)) (A kI.1)
        (0 + ∑ j ∈ Finset.univ \ kI.2, (Pi.single j (u j) : Uprod)) *
      subsetDiff (Finset.univ \ kI.2) (fun j => (Pi.single j (u j) : Uprod)) (B kI.1) 0
  have hterm_prank : ∀ kI : Fin R1 × Finset (Fin d), IsPRankOne (term kI) ∨ term kI = 0 := by
    rintro ⟨k, I⟩
    obtain ⟨ha1, hb1, hab, hA_deg, hB_deg⟩ := hdeg k
    by_cases hcard : I.card = a k
    · left
      have hIc_card : (Finset.univ \ I).card = b k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
        omega
      have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
      have hI_nfull : I ≠ Finset.univ := by
        intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hcard; omega
      let eI : Fin (a k) ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
      let eIc : Fin (b k) ≃ (Finset.univ \ I : Finset (Fin d)) :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIc_card])).symm
      let A_fn : (∀ j : {j : Fin d // j ∈ I}, U j.1) → ZMod p := fun uI =>
        polyPolar (a k) (A k) (fun t : Fin (a k) => (Pi.single (eI t).1 (uI (eI t)) : Uprod))
      let B_fn : (∀ j : {j : Fin d // j ∉ I}, U j.1) → ZMod p := fun uIc =>
        polyPolar (b k) (B k) (fun t : Fin (b k) =>
          (Pi.single (eIc t).1 (uIc ⟨(eIc t).1, (Finset.mem_sdiff.mp (eIc t).2).2⟩) : Uprod))
      refine ⟨I, hI_ne, hI_nfull, A_fn, B_fn, ?_, ?_, ?_⟩
      · intro uI j
        let t0 : Fin (a k) := eI.symm j
        have hupd : ∀ v : U j.1,
            (fun t : Fin (a k) => (Pi.single (eI t).1 (Function.update uI j v (eI t)) : Uprod)) =
            Function.update (fun t : Fin (a k) => (Pi.single (eI t).1 (uI (eI t)) : Uprod)) t0
              (Pi.single j.1 v : Uprod) := by
          intro v; ext t
          by_cases ht : t = t0
          · subst ht
            have he : eI t0 = j := eI.apply_symm_apply j
            rw [Function.update_self, he, Function.update_self]
          · have hne : eI t ≠ j := fun h => ht (eI.injective (h.trans (eI.apply_symm_apply j).symm))
            rw [Function.update_of_ne ht, Function.update_of_ne hne]
        refine {
          map_add := fun x y => by
            simp only [A_fn, hupd]
            have hadd : (Pi.single j.1 (x + y) : Uprod) = (Pi.single j.1 x : Uprod) + (Pi.single j.1 y : Uprod) :=
              Pi.single_add j.1 x y
            rw [hadd]
            exact polyPolar_add_coord hA_deg _ t0 _ _
          map_smul := fun c x => by
            simp only [A_fn, hupd, smul_eq_mul]
            have hsmul : (Pi.single j.1 (c • x) : Uprod) = c • (Pi.single j.1 x : Uprod) :=
              Pi.single_smul j.1 c x
            rw [hsmul]
            exact polyPolar_smul_coord hA_deg _ t0 c _ }
      · intro uIc j
        let j' : (Finset.univ \ I : Finset (Fin d)) := ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        let t0 : Fin (b k) := eIc.symm j'
        have hupd : ∀ v : U j.1,
            (fun t : Fin (b k) => (Pi.single (eIc t).1 (Function.update uIc j v ⟨(eIc t).1, (Finset.mem_sdiff.mp (eIc t).2).2⟩) : Uprod)) =
            Function.update (fun t : Fin (b k) => (Pi.single (eIc t).1 (uIc ⟨(eIc t).1, (Finset.mem_sdiff.mp (eIc t).2).2⟩) : Uprod)) t0
              (Pi.single j.1 v : Uprod) := by
          intro v; ext t
          by_cases ht : t = t0
          · subst ht
            have he : eIc t0 = j' := eIc.apply_symm_apply j'
            rw [Function.update_self]
            generalize hy : eIc t0 = y at he ⊢
            subst he
            simp [j']
          · have hne : (⟨(eIc t).1, (Finset.mem_sdiff.mp (eIc t).2).2⟩ : {j : Fin d // j ∉ I}) ≠ j := by
              intro h; apply ht
              have hval : eIc t = j' := Subtype.ext (congrArg (fun z : {j : Fin d // j ∉ I} => z.1) h)
              exact eIc.injective (hval.trans (eIc.apply_symm_apply j').symm)
            rw [Function.update_of_ne ht, Function.update_of_ne hne]
        refine {
          map_add := fun x y => by
            simp only [B_fn, hupd]
            have hadd : (Pi.single j.1 (x + y) : Uprod) = (Pi.single j.1 x : Uprod) + (Pi.single j.1 y : Uprod) :=
              Pi.single_add j.1 x y
            rw [hadd]
            exact polyPolar_add_coord hB_deg _ t0 _ _
          map_smul := fun c x => by
            simp only [B_fn, hupd, smul_eq_mul]
            have hsmul : (Pi.single j.1 (c • x) : Uprod) = c • (Pi.single j.1 x : Uprod) :=
              Pi.single_smul j.1 c x
            rw [hsmul]
            exact polyPolar_smul_coord hB_deg _ t0 c _ }
      · intro u
        have hpol_cast : ∀ {k1 k2 : ℕ} (hk : k1 = k2) (P : Uprod → ZMod p) (v : Fin k2 → Uprod),
            polyPolar k1 P (fun j => v (finCongr hk j)) = polyPolar k2 P v := by
          rintro k1 _ rfl P v; rfl
        simp only [term, A_fn, B_fn]
        congr 1
        · let eI' : Fin I.card ≃ I := (finCongr hcard).trans eI
          rw [subsetDiff_eq_diffFin I _ (A k) _ eI']
          have hA_deg' : IsPolyDeg I.card (A k) := hcard ▸ hA_deg
          rw [diffFin_eq_polyPolar hA_deg']
          exact hpol_cast hcard (A k) (fun t => (Pi.single (eI t).1 (u (eI t).1) : Uprod))
        · let eIc' : Fin (Finset.univ \ I).card ≃ (Finset.univ \ I : Finset (Fin d)) :=
            (finCongr hIc_card).trans eIc
          rw [subsetDiff_eq_diffFin (Finset.univ \ I) _ (B k) _ eIc']
          have hB_deg' : IsPolyDeg (Finset.univ \ I).card (B k) := hIc_card ▸ hB_deg
          rw [diffFin_eq_polyPolar hB_deg']
          exact hpol_cast hIc_card (B k) (fun t => (Pi.single (eIc t).1 (u (eIc t).1) : Uprod))
    · right
      ext u
      simp only [term, Pi.zero_apply]
      by_cases hgt : a k < I.card
      · rw [subsetDiff_eq_zero_of_lt I _ hA_deg hgt, zero_mul]
      · have hIc_gt : b k < (Finset.univ \ I).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
          omega
        rw [subsetDiff_eq_zero_of_lt (Finset.univ \ I) _ hB_deg hIc_gt, mul_zero]
  let eIdx : Fin (R1 * 2 ^ d) ≃ Fin R1 × Finset (Fin d) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun idx => term (eIdx idx), fun idx => hterm_prank (eIdx idx), fun u => ?_⟩
  rw [← hM_diff u]
  have hMeq' : M = fun y => (∑ k : Fin R1, A k y * B k y) + Plow y := funext hMeq
  rw [hMeq', diffFin_add, diffFin_sum]
  dsimp only
  have hPlow0 : diffFin d (fun j => (Pi.single j (u j) : Uprod)) Plow 0 = 0 := by
    have hcast : ∀ {k1 k2 : ℕ} (hk : k1 = k2) (g : Fin k2 → Uprod),
        diffFin k2 g Plow 0 = diffFin k1 (fun j => g (finCongr hk j)) Plow 0 := by
      rintro k1 _ rfl g; rfl
    rw [hcast (by omega : d - 1 + 1 = d)]
    exact hPlow _ 0
  rw [hPlow0, add_zero]
  have hsum_eq : ∑ k : Fin R1, diffFin d (fun j => (Pi.single j (u j) : Uprod)) (fun y => A k y * B k y) 0 =
      ∑ kI : Fin R1 × Finset (Fin d), term kI u := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => diffFin_prod_leibniz d _ (A k) (B k) 0
  rw [hsum_eq, ← Equiv.sum_comp eIdx]

/-- Basic closure properties of `HasPRank`. -/
lemma hasPRank_zero {p d : ℕ} {U : Fin d → Type*} [∀ j, AddCommGroup (U j)]
    [∀ j, Module (ZMod p) (U j)] :
    HasPRank 0 (fun _ : ∀ j : Fin d, U j => (0 : ZMod p)) :=
  ⟨Fin.elim0, fun k => Fin.elim0 k, fun _ => by simp⟩

lemma hasPRank_mono {p d : ℕ} {U : Fin d → Type*} [∀ j, AddCommGroup (U j)]
    [∀ j, Module (ZMod p) (U j)] {r1 r2 : ℕ} (h : r1 ≤ r2)
    {M : (∀ j : Fin d, U j) → ZMod p} (hM : HasPRank r1 M) :
    HasPRank r2 M := by
  obtain ⟨R, hR, heq⟩ := hM
  refine ⟨fun k => if hk : k.1 < r1 then R ⟨k.1, hk⟩ else 0, fun k => ?_, fun u => ?_⟩
  · by_cases hk : k.1 < r1
    · simp only [hk, ↓reduceDIte]; exact hR ⟨k.1, hk⟩
    · right; simp [hk]
  · rw [heq u]
    let emb : Fin r1 ↪ Fin r2 := Fin.castLEEmb h
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => by
        have hk : k.1 < r1 := k.2
        simp [emb, hk]
    · intro k _ hk_not
      have hnot : ¬ k.1 < r1 := fun hlt =>
        hk_not (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]

lemma hasPRank_smul {p d : ℕ} {U : Fin d → Type*} [∀ j, AddCommGroup (U j)]
    [∀ j, Module (ZMod p) (U j)] {r : ℕ} (c : ZMod p)
    {M : (∀ j : Fin d, U j) → ZMod p} (hM : HasPRank r M) :
    HasPRank r (c • M) := by
  obtain ⟨R, hR, heq⟩ := hM
  refine ⟨fun k => c • R k, fun k => ?_, fun u => ?_⟩
  · rcases hR k with ⟨I, hI1, hI2, A, B, hA, hB, hEq⟩ | h0
    · left
      refine ⟨I, hI1, hI2, fun uI => c * A uI, B, fun uI j => ?_, hB, fun u => ?_⟩
      · exact {
          map_add := fun x y => by dsimp only; rw [(hA uI j).map_add x y]; ring
          map_smul := fun a x => by dsimp only; rw [(hA uI j).map_smul a x]; simp [smul_eq_mul]; ring }
      · simp only [Pi.smul_apply, smul_eq_mul, hEq u]; ring
    · right; dsimp only; rw [h0]; simp
  · simp only [Pi.smul_apply, smul_eq_mul, heq u, Finset.mul_sum]

lemma hasPRank_add {p d : ℕ} {U : Fin d → Type*} [∀ j, AddCommGroup (U j)]
    [∀ j, Module (ZMod p) (U j)] {r1 r2 : ℕ}
    {M1 M2 : (∀ j : Fin d, U j) → ZMod p} (h1 : HasPRank r1 M1) (h2 : HasPRank r2 M2) :
    HasPRank (r1 + r2) (M1 + M2) := by
  obtain ⟨R1, hR1, heq1⟩ := h1
  obtain ⟨R2, hR2, heq2⟩ := h2
  refine ⟨fun k => if hk : k.1 < r1 then R1 ⟨k.1, hk⟩ else R2 ⟨k.1 - r1, by omega⟩, fun k => ?_, fun u => ?_⟩
  · by_cases hk : k.1 < r1
    · simp only [hk, ↓reduceDIte]; exact hR1 ⟨k.1, hk⟩
    · simp only [hk, ↓reduceDIte]; exact hR2 ⟨k.1 - r1, by omega⟩
  · simp only [Pi.add_apply, heq1 u, heq2 u]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by simp [k.2]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hge : ¬ r1 + k.1 < r1 := by omega
      simp [hge]

/-- Every element in `span {M ∈ E_sub | HasPRank B M}` satisfies `HasPRank (D * B)` whenever
`Module.finrank (ZMod p) E_sub ≤ D`. -/
lemma prank_of_mem_span {p d : ℕ} [Fact p.Prime]
    {U : Fin d → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module (ZMod p) (U j)]
    (E_sub : Submodule (ZMod p) ((∀ j : Fin d, U j) → ZMod p))
    [Module.Finite (ZMod p) E_sub]
    {D B : ℕ} (hD : Module.finrank (ZMod p) E_sub ≤ D)
    {M : (∀ j : Fin d, U j) → ZMod p}
    (hM : M ∈ Submodule.span (ZMod p) {T : (∀ j : Fin d, U j) → ZMod p | T ∈ E_sub ∧ HasPRank B T}) :
    HasPRank (D * B) M := by
  let S : Set ((∀ j : Fin d, U j) → ZMod p) := {T | T ∈ E_sub ∧ HasPRank B T}
  -- Extract a finite generating set `F ⊆ S` with `M ∈ span F`.
  obtain ⟨F0, hF0_sub, hF0_mem⟩ := Submodule.mem_span_finite_of_mem_span hM
  -- Minimize `F.card` among finite subsets `F ⊆ S` with `M ∈ span F`.
  have hex_card : ∃ k : ℕ, ∃ F : Finset ((∀ j : Fin d, U j) → ZMod p),
      F.card = k ∧ (F : Set _) ⊆ S ∧ M ∈ Submodule.span (ZMod p) (F : Set _) :=
    ⟨F0.card, F0, rfl, hF0_sub, hF0_mem⟩
  let kmin := Nat.find hex_card
  obtain ⟨F, hF_card, hF_sub, hF_mem⟩ := Nat.find_spec hex_card
  have hF_leD : F.card ≤ D := by
    by_contra hgt; push Not at hgt
    -- `F` maps into `E_sub` of `finrank ≤ D < F.card`, so `F` is linearly dependent!
    have hnot_li : ¬ LinearIndependent (ZMod p) (fun x : F => (⟨x.1, (hF_sub x.2).1⟩ : E_sub)) := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_coe] at hle
      omega
    rw [Fintype.not_linearIndependent_iff] at hnot_li
    obtain ⟨c, hsum0, x0, hx0_ne⟩ := hnot_li
    have hx0_span : x0.1 ∈ Submodule.span (ZMod p) ((F.erase x0.1 : Finset (((j : Fin d) → U j) → ZMod p)) : Set (((j : Fin d) → U j) → ZMod p)) := by
      have hval0 : ∑ x : F, c x • x.1 = 0 := by
        have := congrArg E_sub.subtype hsum0
        simpa [map_sum, map_smul] using this
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)] at hval0
      have hx0_eq : x0.1 = ∑ x ∈ Finset.univ.erase x0, (-(c x0)⁻¹ * c x) • x.1 := by
        have h1 : c x0 • x0.1 = -∑ x ∈ Finset.univ.erase x0, c x • x.1 := eq_neg_of_add_eq_zero_left hval0
        have h2 := congrArg ((c x0)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hx0_ne, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun x _ => by rw [smul_smul, ← neg_smul, neg_mul]
      have hmem_sum : (∑ x ∈ Finset.univ.erase x0, (-(c x0)⁻¹ * c x) • x.1) ∈
          Submodule.span (ZMod p) ((F.erase x0.1 : Finset (((j : Fin d) → U j) → ZMod p)) : Set (((j : Fin d) → U j) → ZMod p)) := by
        refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
        refine Submodule.subset_span ?_
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hx (Subtype.ext h), x.2⟩)
      exact hx0_eq.symm ▸ hmem_sum
    have hspan_le : Submodule.span (ZMod p) (F : Set (((j : Fin d) → U j) → ZMod p)) ≤
        Submodule.span (ZMod p) ((F.erase x0.1 : Finset (((j : Fin d) → U j) → ZMod p)) : Set (((j : Fin d) → U j) → ZMod p)) := by
      rw [Submodule.span_le]
      intro y hy
      by_cases hy0 : y = x0.1
      · rwa [hy0]
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy0, hy⟩))
    have hcard_lt : (F.erase x0.1).card < kmin := by
      rw [Finset.card_erase_of_mem x0.2, hF_card]; omega
    exact Nat.find_min hex_card hcard_lt
      ⟨F.erase x0.1, rfl, fun y hy => hF_sub (Finset.mem_of_mem_erase hy), hspan_le hF_mem⟩
  -- Express `M` as a linear combination over `F` and sum `HasPRank B`!
  rw [Submodule.mem_span_finset] at hF_mem
  obtain ⟨c, _, rfl⟩ := hF_mem
  have hsum_prank : ∀ G : Finset ((∀ j : Fin d, U j) → ZMod p),
      (G : Set _) ⊆ S → HasPRank (G.card * B) (∑ T ∈ G, c T • T) := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; rw [Finset.card_empty, zero_mul, Finset.sum_empty]; exact hasPRank_zero
    | insert T G hTG ih =>
      intro hGsub
      rw [Finset.card_insert_of_notMem hTG, Finset.sum_insert hTG, Nat.add_mul, one_mul, add_comm]
      exact hasPRank_add (hasPRank_smul (c T) (hGsub (Finset.mem_insert_self T G)).2)
        (ih fun x hx => hGsub (Finset.mem_insert_of_mem hx))
  exact hasPRank_mono (Nat.mul_le_mul_right B hF_leD) (hsum_prank F hF_sub)

/-! ### Part 3: Fourier decoupling of `eChar (-(a * b))` and basis extraction for linear forms -/

/-- Exact Fourier identity `eChar (-(a * b)) = p⁻¹ * ∑ α β, eChar (α * β) * eChar (α * a + β * b)`. -/
lemma fourier_neg_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    eChar (-(a * b)) =
      (p : ℂ)⁻¹ * ∑ α : ZMod p, ∑ β : ZMod p, eChar (α * β) * eChar (α * a + β * b) := by
  have hinner : ∀ α : ZMod p,
      ∑ β : ZMod p, eChar (α * β) * eChar (α * a + β * b) =
        eChar (α * a) * if α + b = 0 then (p : ℂ) else 0 := by
    intro α
    have h1 : ∀ β : ZMod p, eChar (α * β) * eChar (α * a + β * b) =
        eChar (α * a) * eChar ((α + b) * β) := fun β => by
      rw [← eChar_add, ← eChar_add]; congr 1; ring
    simp_rw [h1, ← Finset.mul_sum, sum_eChar_zmod]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (-b)]
  · have h0 : -b + b = 0 := neg_add_cancel b
    simp only [h0, ↓reduceIte]
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [mul_comm (eChar (-b * a)), ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
    congr 1; ring
  · intro α _ hne
    have hne0 : α + b ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
    simp [hne0]
  · intro h; exact absurd (Finset.mem_univ (-b)) h

/-- Extract a linearly independent basis `L' : Fin r → (Z →ₗ ZMod p)` (`r ≤ D1`) spanning
`ℓ : Fin D1 → (Z →ₗ ZMod p)`, so the joint evaluation map `Z →ₗ (Fin r → ZMod p)` is surjective. -/
lemma extract_linindep_forms {p D1 : ℕ} [Fact p.Prime] {Z : Type*}
    [AddCommGroup Z] [Module (ZMod p) Z] [Fintype Z]
    (ℓ : Fin D1 → (Z →ₗ[ZMod p] ZMod p)) :
    ∃ (r : ℕ) (_hr : r ≤ D1) (L' : Fin r → (Z →ₗ[ZMod p] ZMod p)) (coeff : Fin D1 → Fin r → ZMod p),
      Function.Surjective (fun y : Z => fun a : Fin r => L' a y) ∧
      ∀ k : Fin D1, ∀ y : Z, ℓ k y = ∑ a : Fin r, coeff k a * L' a y := by
  let S : Set (Z →ₗ[ZMod p] ZMod p) := Set.range ℓ
  let E := Submodule.span (ZMod p) S
  have hex : ∃ m : ℕ, ∃ I : Finset (Fin D1), I.card = m ∧
      ∀ k : Fin D1, ℓ k ∈ Submodule.span (ZMod p) ((I.image ℓ : Finset _) : Set _) :=
    ⟨D1, Finset.univ, by simp, fun k => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))⟩
  let r := Nat.find hex
  obtain ⟨I, hI_card, hI_span⟩ := Nat.find_spec hex
  have hr_le : r ≤ D1 := by
    have h := Finset.card_le_univ I
    simp only [Fintype.card_fin] at h
    omega
  let eI : Fin r ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI_card])).symm
  let L' : Fin r → (Z →ₗ[ZMod p] ZMod p) := fun a => ℓ (eI a).1
  -- `L'` is linearly independent by minimality of `r = I.card`!
  have hli : LinearIndependent (ZMod p) L' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    obtain ⟨a0, ha0⟩ : ∃ a0 : Fin r, c a0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (fun a => hall a)
    let k0 : Fin D1 := (eI a0).1
    have hk0_mem : k0 ∈ I := (eI a0).2
    have hL'0 : L' a0 ∈ Submodule.span (ZMod p) (((I.erase k0).image ℓ : Finset _) : Set _) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)] at hc
      have heq : L' a0 = ∑ a ∈ Finset.univ.erase a0, (-(c a0)⁻¹ * c a) • L' a := by
        have h1 : c a0 • L' a0 = -∑ a ∈ Finset.univ.erase a0, c a • L' a := eq_neg_of_add_eq_zero_left hc
        have h2 := congrArg ((c a0)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ ha0, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
        rw [h2]; refine Finset.sum_congr rfl fun a _ => by rw [smul_smul, ← neg_smul, neg_mul]
      rw [heq]
      refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(eI a).1, ?_, rfl⟩))
      refine Finset.mem_erase.mpr ⟨fun he => Finset.ne_of_mem_erase ha (eI.injective (Subtype.ext he)), (eI a).2⟩
    have hspan_le : Submodule.span (ZMod p) ((I.image ℓ : Finset (Z →ₗ[ZMod p] ZMod p)) : Set (Z →ₗ[ZMod p] ZMod p)) ≤
        Submodule.span (ZMod p) (((I.erase k0).image ℓ : Finset (Z →ₗ[ZMod p] ZMod p)) : Set (Z →ₗ[ZMod p] ZMod p)) := by
      rw [Submodule.span_le]
      intro f hf
      obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
      by_cases hkk0 : k = k0
      · rw [hkk0]; exact hL'0
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkk0, hkI⟩, rfl⟩))
    have hlt : (I.erase k0).card < r := by
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨k0, hk0_mem⟩
      change (I.erase k0).card < Nat.find hex
      rw [Finset.card_erase_of_mem hk0_mem, hI_card]
      omega
    exact Nat.find_min hex hlt ⟨I.erase k0, rfl, fun k => hspan_le (hI_span k)⟩
  -- Surjectivity of `Φ_L : Z →ₗ (Fin r → ZMod p)` from linear independence of `L'`.
  let Φ_L : Z →ₗ[ZMod p] (Fin r → ZMod p) := LinearMap.pi L'
  have hsurj : Function.Surjective Φ_L := by
    by_contra hnsurj
    have hlt : LinearMap.range Φ_L < ⊤ := lt_top_iff_ne_top.mpr fun htop =>
      hnsurj (LinearMap.range_eq_top.mp htop)
    -- Any proper submodule of `Fin r → ZMod p` lies in the kernel of a nonzero linear functional.
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range Φ_L)
    have hQ_ne : Q ≠ ⊥ := by
      intro hbot
      have htop := hQ.sup_eq_top
      rw [hbot, sup_bot_eq] at htop
      exact hlt.ne htop
    obtain ⟨q0, hq0_mem, hq0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ_ne
    -- Define a linear functional `μ : (Fin r → ZMod p) →ₗ ZMod p` vanishing on `range Φ_L` with `μ q0 ≠ 0`.
    let eQ : (LinearMap.range Φ_L × Q) ≃ₗ[ZMod p] (Fin r → ZMod p) :=
      Submodule.prodEquivOfIsCompl _ _ hQ
    obtain ⟨μQ, hμQ⟩ : ∃ μQ : Q →ₗ[ZMod p] ZMod p, μQ ⟨q0, hq0_mem⟩ ≠ 0 := by
      have hne0 : (⟨q0, hq0_mem⟩ : Q) ≠ 0 := fun h => hq0_ne (congrArg Subtype.val h)
      let b := Module.Free.chooseBasis (ZMod p) Q
      obtain ⟨i, hi⟩ : ∃ i, b.repr ⟨q0, hq0_mem⟩ i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne0 (b.repr.injective (Finsupp.ext fun i => by rw [hall i, map_zero, Finsupp.zero_apply]))
      exact ⟨b.coord i, hi⟩
    let μ : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p :=
      μQ.comp ((LinearMap.snd (ZMod p) (LinearMap.range Φ_L) Q).comp eQ.symm.toLinearMap)
    have hμ_zero_range : ∀ y : Z, μ (Φ_L y) = 0 := by
      intro y
      have h1 : eQ.symm (Φ_L y) = (⟨Φ_L y, ⟨y, rfl⟩⟩, 0) := by
        apply eQ.injective; rw [eQ.apply_symm_apply]
        change Φ_L y = (LinearMap.range Φ_L).subtype ⟨Φ_L y, ⟨y, rfl⟩⟩ + Q.subtype 0
        simp
      simp [μ, h1]
    have hμ_q0 : μ q0 ≠ 0 := by
      have h1 : eQ.symm q0 = (0, ⟨q0, hq0_mem⟩) := by
        apply eQ.injective; rw [eQ.apply_symm_apply]
        change q0 = (LinearMap.range Φ_L).subtype 0 + Q.subtype ⟨q0, hq0_mem⟩
        simp
      simpa [μ, h1] using hμQ
    let c : Fin r → ZMod p := fun a => μ (Pi.single a 1)
    have hc_sum : ∑ a : Fin r, c a • L' a = 0 := by
      ext y
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      have hdecom : Φ_L y = ∑ a : Fin r, (L' a y) • (Pi.single a (1 : ZMod p) : Fin r → ZMod p) := by
        ext b
        simp only [Φ_L, LinearMap.pi_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single b]
        · simp
        · intro a _ ha; simp [Pi.single_eq_of_ne ha.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      have h0 := hμ_zero_range y
      rw [hdecom, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun a _ => by
        rw [LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    have hc0 := Fintype.linearIndependent_iff.mp hli c hc_sum
    apply hμ_q0
    have hq_dec : q0 = ∑ a : Fin r, q0 a • (Pi.single a (1 : ZMod p) : Fin r → ZMod p) := by
      ext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ ha; simp [Pi.single_eq_of_ne ha.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hq_dec, map_sum]
    refine Finset.sum_eq_zero fun a _ => by
      rw [map_smul, smul_eq_mul]
      change q0 a * c a = 0
      rw [hc0 a, mul_zero]
  -- Express each `ℓ k` as a linear combination of `L'`.
  have hcoeff : ∀ k : Fin D1, ∃ c : Fin r → ZMod p, ∀ y : Z, ℓ k y = ∑ a : Fin r, c a * L' a y := by
    intro k
    have hmem : ℓ k ∈ Submodule.span (ZMod p) (Set.range L') := by
      have hrange : ((I.image ℓ : Finset _) : Set _) = Set.range L' := by
        ext f; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range, L']
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨eI.symm ⟨j, hj⟩, by simp⟩
        · rintro ⟨a, rfl⟩; exact ⟨(eI a).1, (eI a).2, rfl⟩
      rw [← hrange]; exact hI_span k
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, fun y => ?_⟩
    rw [← hc, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => by simp [smul_eq_mul]
  choose coeff hcoeff using hcoeff
  exact ⟨r, hr_le, L', coeff, hsurj, hcoeff⟩


end
end Conjectures.BenGreen.U4Lower
