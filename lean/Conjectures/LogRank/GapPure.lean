import Mathlib

namespace GapPureProof
open scoped Classical

lemma singleton_bound {α : Type} [Fintype α] [DecidableEq α]
    (U : Submodule ℝ (α → ℝ)) (a : ℕ)
    (ha : ∀ x ∈ U, x ≠ 0 → a ≤ (Finset.univ.filter (fun i => x i ≠ 0)).card)
    (X : Submodule ℝ (α → ℝ)) (hXU : X ≤ U) (ha_pos : 0 < a)
    (hpos : 0 < Module.finrank ℝ X) :
    let J : Finset α := Finset.univ.filter (fun i => ∃ x : α → ℝ, x ∈ X ∧ x i ≠ 0)
    a + Module.finrank ℝ X - 1 ≤ J.card := by
  classical
  let J : Finset α := Finset.univ.filter (fun i => ∃ x : α → ℝ, x ∈ X ∧ x i ≠ 0)
  have hJ : a - 1 ≤ J.card := by
    by_contra hnot
    have hlt : J.card < a - 1 := Nat.lt_of_not_ge hnot
    have ha1 : a - 1 < a := Nat.sub_one_lt (Nat.ne_of_gt ha_pos)
    have hXbot : X = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hxne
      have hsupp_card := ha x (hXU hx) hxne
      have hsub : Finset.univ.filter (fun i => x i ≠ 0) ⊆ J := by
        intro i hi
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x, hx, (Finset.mem_filter.mp hi).2⟩
      have hle := Finset.card_le_card hsub
      omega
    have hfin0 : Module.finrank ℝ X = 0 := by rw [hXbot, finrank_bot]
    omega
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hJ
  let T : Finset α := J \ K
  let punct : X →ₗ[ℝ] ({i : α // i ∈ T} → ℝ) :=
    { toFun := fun x i => x.1 i.1
      map_add' := by intro x y; ext i; rfl
      map_smul' := by intro c x; ext i; rfl }
  have pinj : Function.Injective punct := by
    intro x y hxy
    have hzres : punct (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hz0 : x - y = 0 := by
      by_contra hzne
      have hzne_val : (x - y).1 ≠ 0 := fun h => hzne (Subtype.ext h)
      have hsupp_card := ha (x - y).1 (hXU (x - y).2) hzne_val
      have hsub : Finset.univ.filter (fun i => (x - y).1 i ≠ 0) ⊆ K := by
        intro i hi
        have hzi : (x - y).1 i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hiJ : i ∈ J := by
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(x - y).1, (x - y).2, hzi⟩
        by_contra hiK
        have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨hiJ, hiK⟩
        have hzero : (x - y).1 i = 0 :=
          congrFun hzres ⟨i, hiT⟩
        exact hzi hzero
      have hle := Finset.card_le_card hsub
      rw [hKcard] at hle
      omega
    have hzval : (x - y).1 = 0 := congrArg Subtype.val hz0
    apply Subtype.ext
    funext i
    exact sub_eq_zero.mp (congrFun hzval i)
  have hfin := LinearMap.finrank_le_finrank_of_injective pinj
  have hfinT : Module.finrank ℝ ({i : α // i ∈ T} → ℝ) = T.card := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  rw [hfinT] at hfin
  have hTcard : T.card = J.card - (a - 1) := by
    have h := Finset.card_sdiff_of_subset hKsub
    rw [hKcard] at h
    exact h
  have hrle : Module.finrank ℝ X + (a - 1) ≤ J.card := by omega
  have heq : a + Module.finrank ℝ X - 1 = (a - 1) + Module.finrank ℝ X := by omega
  rw [heq]
  simpa [Nat.add_comm] using hrle


lemma card_support_rows {m n : ℕ} (w : Fin m × Fin n → ℝ) :
    (Finset.univ.filter (fun p : Fin m × Fin n => w p ≠ 0)).card =
      ∑ i : Fin m, (Finset.univ.filter (fun j : Fin n => w (i,j) ≠ 0)).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]

lemma card_support_cols {m n : ℕ} (w : Fin m × Fin n → ℝ) :
    (Finset.univ.filter (fun p : Fin m × Fin n => w p ≠ 0)).card =
      ∑ j : Fin n, (Finset.univ.filter (fun i : Fin m => w (i,j) ≠ 0)).card := by
  rw [card_support_rows]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

end GapPureProof

theorem Conjectures.LogRank.GapPure : (
by
  classical
  exact
    ∀ (m n : ℕ) (U : Submodule ℝ (Fin m → ℝ)) (V : Submodule ℝ (Fin n → ℝ)),
    let W := Submodule.span ℝ {w : Fin m × Fin n → ℝ | ∃ u ∈ U, ∃ v ∈ V, w = fun p => u p.1 * v p.2}
    ∀ a b : ℕ, (∀ u ∈ U, u ≠ 0 → a ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) → (∀ u ∈ V, u ≠ 0 → b ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) →
    0 < a → 0 < b → ∀ w ∈ W, w ≠ 0 →
    (Finset.univ.filter (fun i => w i ≠ 0)).card < a*b + max a b → ∃ u ∈ U, ∃ v ∈ V, ∀ i j, w (i,j) = u i * v j
) := by
  classical
  intro m n U V
  dsimp only
  intro a b ha hb hapos hbpos w hw hne hsmall
  have hslice : (∀ i : Fin m, (fun j : Fin n => w (i,j)) ∈ V) ∧
      (∀ j : Fin n, (fun i : Fin m => w (i,j)) ∈ U) := by
    clear hne hsmall
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      exact ⟨fun i => V.smul_mem (u i) hv, fun j => by
        rw [show (fun i : Fin m => u i * v j) = v j • u from
          funext fun i => mul_comm _ _]
        exact U.smul_mem (v j) hu⟩
    | zero => exact ⟨fun _ => V.zero_mem, fun _ => U.zero_mem⟩
    | add x y _ _ hx hy =>
      exact ⟨fun i => V.add_mem (hx.1 i) (hy.1 i),
        fun j => U.add_mem (hx.2 j) (hy.2 j)⟩
    | smul c x _ hx =>
      exact ⟨fun i => V.smul_mem c (hx.1 i),
        fun j => U.smul_mem c (hx.2 j)⟩
  let row : Fin m → (Fin n → ℝ) := fun i j => w (i,j)
  let col : Fin n → (Fin m → ℝ) := fun j i => w (i,j)
  let R : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range row)
  let C : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range col)
  have hRV : R ≤ V := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact hslice.1 i
  have hCU : C ≤ U := by
    rw [Submodule.span_le]
    rintro x ⟨j, rfl⟩
    exact hslice.2 j
  have hrow_mem : ∀ i : Fin m, row i ∈ R := fun i =>
    Submodule.subset_span (Set.mem_range_self i)
  have hcol_mem : ∀ j : Fin n, col j ∈ C := fun j =>
    Submodule.subset_span (Set.mem_range_self j)
  let S : Finset (Fin m × Fin n) := Finset.univ.filter (fun p => w p ≠ 0)
  change S.card < a * b + max a b at hsmall
  let NR : Finset (Fin m) :=
    Finset.univ.filter (fun i => ∃ j : Fin n, w (i,j) ≠ 0)
  let NC : Finset (Fin n) :=
    Finset.univ.filter (fun j => ∃ i : Fin m, w (i,j) ≠ 0)
  obtain ⟨⟨i0, j0⟩, hij⟩ := Function.ne_iff.mp hne
  have hij' : w (i0,j0) ≠ 0 := hij
  have hrow0_ne : row i0 ≠ 0 := by
    intro h0
    exact hij' (congrFun h0 j0)
  have hcol0_ne : col j0 ≠ 0 := by
    intro h0
    exact hij' (congrFun h0 i0)
  have hRpos : 0 < Module.finrank ℝ R := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨row i0, hrow_mem i0⟩, ?_⟩
    intro h
    exact hrow0_ne (congrArg Subtype.val h)
  have hCpos : 0 < Module.finrank ℝ C := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨col j0, hcol_mem j0⟩, ?_⟩
    intro h
    exact hcol0_ne (congrArg Subtype.val h)
  have hJC_eq : (Finset.univ.filter (fun i : Fin m =>
      ∃ x : Fin m → ℝ, x ∈ C ∧ x i ≠ 0)) = NR := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, NR]
    constructor
    · rintro ⟨x, hxC, hxne⟩
      by_contra hall
      push_neg at hall
      have hker : C ≤ LinearMap.ker (LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ) := by
        rw [Submodule.span_le]
        rintro y ⟨j, rfl⟩
        have hy : col j i = 0 := by
          simpa [col] using hall j
        simpa [LinearMap.mem_ker] using hy
      have hxker := hker hxC
      exact hxne (by simpa using hxker)
    · rintro ⟨j, hji⟩
      exact ⟨col j, hcol_mem j, by simpa [col] using hji⟩
  have hJR_eq : (Finset.univ.filter (fun j : Fin n =>
      ∃ x : Fin n → ℝ, x ∈ R ∧ x j ≠ 0)) = NC := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, NC]
    constructor
    · rintro ⟨x, hxR, hxne⟩
      by_contra hall
      push_neg at hall
      have hker : R ≤ LinearMap.ker (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ) := by
        rw [Submodule.span_le]
        rintro y ⟨i, rfl⟩
        have hy : row i j = 0 := by
          simpa [row] using hall i
        simpa [LinearMap.mem_ker] using hy
      have hxker := hker hxR
      exact hxne (by simpa using hxker)
    · rintro ⟨i, hijw⟩
      exact ⟨row i, hrow_mem i, by simpa [row] using hijw⟩
  have hJC_bound : a + Module.finrank ℝ C - 1 ≤ NR.card := by
    have h := GapPureProof.singleton_bound U a ha C hCU hapos hCpos
    simpa [hJC_eq] using h
  have hJR_bound : b + Module.finrank ℝ R - 1 ≤ NC.card := by
    have h := GapPureProof.singleton_bound V b hb R hRV hbpos hRpos
    simpa [hJR_eq] using h
  have hS_ge_NR : NR.card * b ≤ S.card := by
    have hrows := GapPureProof.card_support_rows w
    calc NR.card * b = ∑ i ∈ NR, b := by simp
      _ ≤ ∑ i ∈ NR, (Finset.univ.filter (fun j => w (i,j) ≠ 0)).card := by
        apply Finset.sum_le_sum
        intro i hi
        have hiNR : ∃ j : Fin n, w (i,j) ≠ 0 := (Finset.mem_filter.mp hi).2
        have hrowne : row i ≠ 0 := by
          intro h0
          obtain ⟨j, hjw⟩ := hiNR
          exact hjw (congrFun h0 j)
        have hinV : row i ∈ V := hRV (hrow_mem i)
        simpa [row] using hb (row i) hinV hrowne
      _ ≤ ∑ i : Fin m, (Finset.univ.filter (fun j => w (i,j) ≠ 0)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ NR)
          (fun i _ _ => Nat.zero_le _)
      _ = S.card := hrows.symm
  have hS_ge_NC : NC.card * a ≤ S.card := by
    have hcols := GapPureProof.card_support_cols w
    calc NC.card * a = ∑ j ∈ NC, a := by simp
      _ ≤ ∑ j ∈ NC, (Finset.univ.filter (fun i => w (i,j) ≠ 0)).card := by
        apply Finset.sum_le_sum
        intro j hj
        have hjNC : ∃ i : Fin m, w (i,j) ≠ 0 := (Finset.mem_filter.mp hj).2
        have hcolne : col j ≠ 0 := by
          intro h0
          obtain ⟨i, hiw⟩ := hjNC
          exact hiw (congrFun h0 i)
        have hinU : col j ∈ U := hCU (hcol_mem j)
        simpa [col] using ha (col j) hinU hcolne
      _ ≤ ∑ j : Fin n, (Finset.univ.filter (fun i => w (i,j) ≠ 0)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ NC)
          (fun j _ _ => Nat.zero_le _)
      _ = S.card := hcols.symm
  rcases le_total a b with hab | hba
  · have hmaxb : max a b = b := max_eq_right hab
    by_cases hC2 : 2 ≤ Module.finrank ℝ C
    · exfalso
      have hcardge : a + 1 ≤ NR.card := by omega
      have hmul : (a + 1) * b ≤ NR.card * b := Nat.mul_le_mul_right b hcardge
      have hge : a * b + max a b ≤ S.card := by
        calc a * b + max a b = (a + 1) * b := by rw [hmaxb]; ring
          _ ≤ NR.card * b := hmul
          _ ≤ S.card := hS_ge_NR
      omega
    · have hCeq1 : Module.finrank ℝ C = 1 := by omega
      have hCspan : C = ℝ ∙ col j0 :=
        eq_span_singleton_of_mem_of_finrank_eq_one hCeq1 (hcol_mem j0) hcol0_ne
      have hprop : ∀ j : Fin n, ∃ c : ℝ, c • col j0 = col j := by
        intro j
        have hmem : col j ∈ Submodule.span ℝ {col j0} := by
          rw [← hCspan]
          exact hcol_mem j
        exact Submodule.mem_span_singleton.mp hmem
      let u : Fin m → ℝ := col j0
      let v : Fin n → ℝ := fun j => w (i0,j) / w (i0,j0)
      have huU : u ∈ U := hCU (hcol_mem j0)
      have hvV : v ∈ V := by
        have hrow0V : row i0 ∈ V := hslice.1 i0
        have hvEq : v = (w (i0,j0))⁻¹ • row i0 := by
          funext j
          simp [v, row, div_eq_mul_inv, mul_comm]
        rw [hvEq]
        exact V.smul_mem _ hrow0V
      refine ⟨u, huU, v, hvV, ?_⟩
      intro i j
      obtain ⟨c, hc⟩ := hprop j
      have hci : c * w (i,j0) = w (i,j) := by
        have := congrFun hc i
        simpa [col] using this
      have hci0 : c * w (i0,j0) = w (i0,j) := by
        have := congrFun hc i0
        simpa [col] using this
      have hcval : c = w (i0,j) / w (i0,j0) := by
        rw [eq_div_iff hij']
        exact hci0
      rw [← hci, hcval]
      dsimp [u, v]
      ring
  · have hmaxa : max a b = a := max_eq_left hba
    by_cases hR2 : 2 ≤ Module.finrank ℝ R
    · exfalso
      have hcardge : b + 1 ≤ NC.card := by omega
      have hmul : (b + 1) * a ≤ NC.card * a := Nat.mul_le_mul_right a hcardge
      have hge : a * b + max a b ≤ S.card := by
        calc a * b + max a b = (b + 1) * a := by rw [hmaxa]; ring
          _ ≤ NC.card * a := hmul
          _ ≤ S.card := hS_ge_NC
      omega
    · have hReq1 : Module.finrank ℝ R = 1 := by omega
      have hRspan : R = ℝ ∙ row i0 :=
        eq_span_singleton_of_mem_of_finrank_eq_one hReq1 (hrow_mem i0) hrow0_ne
      have hprop : ∀ i : Fin m, ∃ c : ℝ, c • row i0 = row i := by
        intro i
        have hmem : row i ∈ Submodule.span ℝ {row i0} := by
          rw [← hRspan]
          exact hrow_mem i
        exact Submodule.mem_span_singleton.mp hmem
      let u : Fin m → ℝ := fun i => w (i,j0) / w (i0,j0)
      let v : Fin n → ℝ := row i0
      have huU : u ∈ U := by
        have hcol0U : col j0 ∈ U := hslice.2 j0
        have huEq : u = (w (i0,j0))⁻¹ • col j0 := by
          funext i
          simp [u, col, div_eq_mul_inv, mul_comm]
        rw [huEq]
        exact U.smul_mem _ hcol0U
      have hvV : v ∈ V := hslice.1 i0
      refine ⟨u, huU, v, hvV, ?_⟩
      intro i j
      obtain ⟨c, hc⟩ := hprop i
      have hcj0 : c * w (i0,j0) = w (i,j0) := by
        have := congrFun hc j0
        simpa [row] using this
      have hcj : c * w (i0,j) = w (i,j) := by
        have := congrFun hc j
        simpa [row] using this
      have hcval : c = w (i,j0) / w (i0,j0) := by
        rw [eq_div_iff hij']
        exact hcj0
      rw [← hcj, hcval]
