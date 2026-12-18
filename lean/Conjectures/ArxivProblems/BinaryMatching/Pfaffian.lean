import Conjectures.ArxivProblems.BinaryMatching.Jacobi

/-
来源：GuillaumeBAUD-coder/open-math-agents，完整 BGS 证明；Apache-2.0。
变更：拆分模块、展开二元空间缩写、删除不符合平台静态规则的注释；数学内容保留。
-/
open scoped BigOperators

namespace OMA.BGS

section Pfaffian

def baseInv (M : ℕ) : Equiv.Perm (Fin M × Fin 2) where
  toFun p := (p.1, 1 - p.2)
  invFun p := (p.1, 1 - p.2)
  left_inv p := by rcases p with ⟨k, b⟩; fin_cases b <;> rfl
  right_inv p := by rcases p with ⟨k, b⟩; fin_cases b <;> rfl

def pfaffian {M : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (A : Matrix (Fin M × Fin 2) (Fin M × Fin 2) K) : K :=
  (((2 ^ M * M.factorial : ℕ) : ℚ)⁻¹) •
    ∑ π : Equiv.Perm (Fin M × Fin 2),
      ((Equiv.Perm.sign π : ℤ) : K) * ∏ k : Fin M, A (π (k, 0)) (π (k, 1))

def fpfInvolutions (α : Type*) [Fintype α] [DecidableEq α] : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun ι => ι * ι = 1 ∧ ∀ x, ι x ≠ x

def pairAction {M : ℕ} (σ : Equiv.Perm (Fin M)) (fl : Fin M → Bool) :
    Equiv.Perm (Fin M × Fin 2) where
  toFun p := (σ p.1, if fl p.1 then 1 - p.2 else p.2)
  invFun p := (σ.symm p.1, if fl (σ.symm p.1) then 1 - p.2 else p.2)
  left_inv p := by
    rcases p with ⟨k, b⟩
    simp only [Equiv.symm_apply_apply]
    cases fl k <;> fin_cases b <;> rfl
  right_inv p := by
    rcases p with ⟨k, b⟩
    simp only [Equiv.apply_symm_apply]
    cases fl (σ.symm k) <;> fin_cases b <;> rfl

lemma pairPerm_sign {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    Equiv.Perm.sign (pairAction σ (fun _ => false)) = 1 := by
  let leftEmb : Equiv.Perm (Fin M) →* Equiv.Perm (Fin M × Fin 2) :=
    { toFun := fun τ =>
        { toFun := fun p => if p.2 = 0 then (τ p.1, 0) else p
          invFun := fun p => if p.2 = 0 then (τ.symm p.1, 0) else p
          left_inv := fun ⟨k, b⟩ => by fin_cases b <;> simp
          right_inv := fun ⟨k, b⟩ => by fin_cases b <;> simp }
      map_one' := Equiv.Perm.ext fun ⟨k, b⟩ => by fin_cases b <;> rfl
      map_mul' := fun τ₁ τ₂ => Equiv.Perm.ext fun ⟨k, b⟩ => by fin_cases b <;> rfl }
  let rightEmb : Equiv.Perm (Fin M) →* Equiv.Perm (Fin M × Fin 2) :=
    { toFun := fun τ =>
        { toFun := fun p => if p.2 = 1 then (τ p.1, 1) else p
          invFun := fun p => if p.2 = 1 then (τ.symm p.1, 1) else p
          left_inv := fun ⟨k, b⟩ => by fin_cases b <;> simp
          right_inv := fun ⟨k, b⟩ => by fin_cases b <;> simp }
      map_one' := Equiv.Perm.ext fun ⟨k, b⟩ => by fin_cases b <;> rfl
      map_mul' := fun τ₁ τ₂ => Equiv.Perm.ext fun ⟨k, b⟩ => by fin_cases b <;> rfl }
  have hfactor : pairAction σ (fun _ => false) = leftEmb σ * rightEmb σ :=
    Equiv.Perm.ext fun ⟨k, b⟩ => by fin_cases b <;> rfl
  have hconj : rightEmb σ = baseInv M * leftEmb σ * (baseInv M)⁻¹ :=
    Equiv.Perm.ext fun ⟨k, b⟩ => by fin_cases b <;> simp [leftEmb, rightEmb, baseInv]
  rw [hfactor, map_mul, hconj, map_mul, map_mul, map_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (leftEmb σ)) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (baseInv M)) with h2 | h2 <;>
    simp [h1, h2]

lemma pairFlip_sign {M : ℕ} (fl : Fin M → Bool) :
    ((Equiv.Perm.sign (pairAction 1 fl) : ℤ) : ℚ) =
      ∏ k : Fin M, if fl k then (-1 : ℚ) else 1 := by
  let S : Finset (Fin M) := Finset.univ.filter (fun k => fl k = true)
  have hprod_eq : pairAction 1 fl =
      (S.toList.map fun k => Equiv.swap ((k, (0 : Fin 2))) ((k, (1 : Fin 2)))).prod := by
    have haux : ∀ L : List (Fin M), L.Nodup →
        ∀ p : Fin M × Fin 2,
          ((L.map fun k => Equiv.swap ((k, (0 : Fin 2))) ((k, (1 : Fin 2)))).prod) p =
          (p.1, if p.1 ∈ L then 1 - p.2 else p.2) := by
      intro L hnd
      induction L with
      | nil => intro ⟨k, b⟩; simp
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        intro ⟨k, b⟩
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply,
          ih hnd.2, List.mem_cons]
        by_cases hka : k = a
        · subst hka
          have hnt : k ∉ t := hnd.1
          simp only [hnt, ↓reduceIte, true_or]
          fin_cases b
          · simp [Equiv.swap_apply_left]
          · simp [Equiv.swap_apply_right]
        · simp only [hka, false_or]
          have hne0 : ((k, if k ∈ t then 1 - b else b) : Fin M × Fin 2) ≠ (a, 0) :=
            fun h => hka (congrArg Prod.fst h)
          have hne1 : ((k, if k ∈ t then 1 - b else b) : Fin M × Fin 2) ≠ (a, 1) :=
            fun h => hka (congrArg Prod.fst h)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    refine Equiv.Perm.ext fun ⟨k, b⟩ => ?_
    have h := haux S.toList (Finset.nodup_toList S) (k, b)
    rw [h]
    apply Prod.ext
    · rfl
    · have hmem : k ∈ S.toList ↔ fl k = true := by simp [S]
      by_cases hf : fl k = true
      · simp [pairAction, hf, hmem.2 hf]
      · have hnf : k ∉ S.toList := fun hc => hf (hmem.1 hc)
        simp [pairAction, hf, hnf]
  rw [hprod_eq, map_list_prod]
  have hlist : ((S.toList.map fun k => Equiv.swap (k, (0 : Fin 2)) (k, (1 : Fin 2))).map
      Equiv.Perm.sign).prod = (-1 : ℤˣ) ^ S.card := by
    rw [List.map_map]
    have hconst : (S.toList.map (Equiv.Perm.sign ∘ fun k => Equiv.swap (k, (0 : Fin 2)) (k, (1 : Fin 2)))) =
        List.replicate S.toList.length (-1 : ℤˣ) := by
      refine List.eq_replicate_iff.2 ⟨by simp, fun x hx => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
      exact Equiv.Perm.sign_swap fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd h)
    rw [hconst, List.prod_replicate, Finset.length_toList]
  rw [hlist]
  have hcast : ((((-1 : ℤˣ) ^ S.card : ℤˣ) : ℤ) : ℚ) = (-1 : ℚ) ^ S.card := by
    induction S.card with
    | zero => simp
    | succ n _ => simp [pow_succ]
  rw [hcast]
  have hprod : (∏ k : Fin M, if fl k then (-1 : ℚ) else 1) = (-1 : ℚ) ^ S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => fl k = true)]
    have h1 : (∏ k ∈ Finset.univ.filter (fun k => fl k = true),
        if fl k then (-1 : ℚ) else 1) = (-1 : ℚ) ^ S.card := by
      calc (∏ k ∈ Finset.univ.filter (fun k => fl k = true), if fl k then (-1 : ℚ) else 1)
          = ∏ _k ∈ Finset.univ.filter (fun k => fl k = true), (-1 : ℚ) :=
            Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_filter.1 hk).2]
        _ = (-1 : ℚ) ^ S.card := by simp [S]
    have h2 : (∏ k ∈ Finset.univ.filter (fun k => ¬ fl k = true),
        if fl k then (-1 : ℚ) else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hfk : fl k = false := Bool.eq_false_iff.2 (Finset.mem_filter.1 hk).2
      simp [hfk]
    rw [h1, h2, mul_one]
  exact hprod.symm

lemma pairAction_term_eq {M : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    {A : Matrix (Fin M × Fin 2) (Fin M × Fin 2) K}
    (hskew : ∀ x y, A y x = -A x y)
    (π : Equiv.Perm (Fin M × Fin 2)) (σ : Equiv.Perm (Fin M)) (fl : Fin M → Bool) :
    ((Equiv.Perm.sign (π * pairAction σ fl) : ℤ) : K) *
      ∏ k : Fin M, A ((π * pairAction σ fl) (k, 0)) ((π * pairAction σ fl) (k, 1)) =
    ((Equiv.Perm.sign π : ℤ) : K) * ∏ k : Fin M, A (π (k, 0)) (π (k, 1)) := by
  have hsplit : pairAction σ fl = pairAction σ (fun _ => false) * pairAction 1 fl := by
    ext ⟨k, b⟩ <;> cases fl k <;> fin_cases b <;> simp [pairAction]
  have hsign : ((Equiv.Perm.sign (pairAction σ fl) : ℤ) : K) =
      ∏ k : Fin M, if fl k then (-1 : K) else 1 := by
    rw [hsplit, map_mul, pairPerm_sign, one_mul]
    have hq := congrArg (algebraMap ℚ K) (pairFlip_sign fl)
    simpa [map_prod, apply_ite] using hq
  rw [map_mul, Units.val_mul, Int.cast_mul, hsign, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  have hterm : ∀ k : Fin M,
      (if fl k then (-1 : K) else 1) *
        A ((π * pairAction σ fl) (k, 0)) ((π * pairAction σ fl) (k, 1)) =
      A (π (σ k, 0)) (π (σ k, 1)) := fun k => by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, pairAction, Equiv.coe_fn_mk]
    cases fl k
    · simp
    · simp only [↓reduceIte, neg_one_mul]
      have h0 : (1 : Fin 2) - 0 = 1 := by decide
      have h1 : (1 : Fin 2) - 1 = 0 := by decide
      rw [h0, h1, hskew, neg_neg]
  rw [Finset.prod_congr rfl fun k _ => hterm k]
  exact Equiv.prod_comp σ (fun k => A (π (k, 0)) (π (k, 1)))

lemma zz07 {M : ℕ} {ι : Equiv.Perm (Fin M × Fin 2)}
    (hι : ι ∈ fpfInvolutions (Fin M × Fin 2)) :
    ∃ π : Equiv.Perm (Fin M × Fin 2), π * baseInv M * π⁻¹ = ι := by
  rcases (Finset.mem_filter.1 hι).2 with ⟨hsq, hfpf⟩
  have hinv : ∀ x, ι (ι x) = x := fun x => by
    have := Equiv.Perm.congr_fun hsq x; simpa using this
  
  let idx : Fin M × Fin 2 → ℕ := fun x => (finProdFinEquiv x).val
  have hidx_inj : Function.Injective idx := fun a b h =>
    finProdFinEquiv.injective (Fin.ext h)
  let S : Finset (Fin M × Fin 2) := Finset.univ.filter fun x => idx x < idx (ι x)
  have hS_disj : Disjoint S (S.image ι) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx2
    have h1 := (Finset.mem_filter.1 hx1).2
    have h2 := (Finset.mem_filter.1 hy).2
    rw [hinv] at h1
    omega
  have hS_union : S ∪ S.image ι = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    have hne : idx x ≠ idx (ι x) := fun h => hfpf x (hidx_inj h).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
    · refine Or.inr ⟨ι x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hinv x⟩
      rw [hinv]; exact hgt
  have hS_card : S.card = M := by
    have h1 := congrArg Finset.card hS_union
    rw [Finset.card_union_of_disjoint hS_disj, Finset.card_image_of_injective _ ι.injective,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  let eS : Fin M ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let πFun : Fin M × Fin 2 → Fin M × Fin 2 := fun p =>
    if p.2 = 0 then (eS p.1).1 else ι (eS p.1).1
  have hπ_inj : Function.Injective πFun := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h
    fin_cases b₁ <;> fin_cases b₂
    · simp only [πFun] at h
      exact Prod.ext (eS.injective (Subtype.ext (by simpa using h))) rfl
    · have h' : (eS k₁).1 = ι (eS k₂).1 := by simpa [πFun] using h
      exfalso
      exact Finset.disjoint_left.1 hS_disj (eS k₁).2
        (h' ▸ Finset.mem_image_of_mem ι (eS k₂).2)
    · have h' : ι (eS k₁).1 = (eS k₂).1 := by simpa [πFun] using h
      exfalso
      exact Finset.disjoint_left.1 hS_disj (eS k₂).2
        (h'.symm ▸ Finset.mem_image_of_mem ι (eS k₁).2)
    · have h' : ι (eS k₁).1 = ι (eS k₂).1 := by simpa [πFun] using h
      exact Prod.ext (eS.injective (Subtype.ext (ι.injective h'))) rfl
  let π : Equiv.Perm (Fin M × Fin 2) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.1 hπ_inj)
  refine ⟨π, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  refine Equiv.Perm.ext fun ⟨k, b⟩ => ?_
  fin_cases b
  · simp [π, πFun, baseInv]
  · simp [π, πFun, baseInv, hinv]

lemma zz0q {M : ℕ} {g : Equiv.Perm (Fin M × Fin 2)}
    (hg_comm : g * baseInv M = baseInv M * g) :
    ∃ σ : Equiv.Perm (Fin M), ∃ fl : Fin M → Bool, g = pairAction σ fl := by
  have hg_pair : ∀ k : Fin M, (g (k, 1)).1 = (g (k, 0)).1 ∧ (g (k, 1)).2 = 1 - (g (k, 0)).2 := by
    intro k
    have h := Equiv.Perm.congr_fun hg_comm (k, 0)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, baseInv, Equiv.coe_fn_mk] at h
    have h10 : (1 : Fin 2) - 0 = 1 := by decide
    rw [h10] at h
    exact ⟨by simpa using congrArg Prod.fst h, by simpa using congrArg Prod.snd h⟩
  let σFun : Fin M → Fin M := fun k => (g (k, 0)).1
  have hσ_inj : Function.Injective σFun := by
    intro k₁ k₂ hk
    by_cases hb : (g (k₁, 0)).2 = (g (k₂, 0)).2
    · exact congrArg Prod.fst (g.injective (Prod.ext hk hb))
    · have hb' : (g (k₁, 1)).2 = (g (k₂, 0)).2 := by
        rw [(hg_pair k₁).2]
        generalize ha : (g (k₁, 0)).2 = a at hb ⊢
        generalize hc : (g (k₂, 0)).2 = c at hb ⊢
        fin_cases a <;> fin_cases c <;> simp_all
      have heq := g.injective (Prod.ext ((hg_pair k₁).1.trans hk) hb')
      exact ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd heq)).elim
  let σ : Equiv.Perm (Fin M) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.1 hσ_inj)
  let fl : Fin M → Bool := fun k => decide ((g (k, 0)).2 = 1)
  refine ⟨σ, fl, Equiv.Perm.ext fun ⟨k, b⟩ => ?_⟩
  rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
  · apply Prod.ext
    · rfl
    · simp only [pairAction, Equiv.coe_fn_mk, fl]
      generalize ha : (g (k, 0)).2 = a
      rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;> rfl
  · apply Prod.ext
    · exact (hg_pair k).1
    · simp only [pairAction, Equiv.coe_fn_mk, fl]
      rw [(hg_pair k).2]
      generalize ha : (g (k, 0)).2 = a
      rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;> rfl

noncomputable def pfTerm {M : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin M × Fin 2) (Fin M × Fin 2) K)
    (ι : Equiv.Perm (Fin M × Fin 2)) : K :=
  if h : ι ∈ fpfInvolutions (Fin M × Fin 2) then
    let π := Classical.choose (zz07 h)
    ((Equiv.Perm.sign π : ℤ) : K) * ∏ k : Fin M, A (π (k, 0)) (π (k, 1))
  else 0

lemma zz0h {M : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    {A : Matrix (Fin M × Fin 2) (Fin M × Fin 2) K}
    (hskew : ∀ x y, A y x = -A x y)
    {ι : Equiv.Perm (Fin M × Fin 2)} (hι : ι ∈ fpfInvolutions (Fin M × Fin 2))
    {π : Equiv.Perm (Fin M × Fin 2)} (hπ : π * baseInv M * π⁻¹ = ι) :
    pfTerm A ι = ((Equiv.Perm.sign π : ℤ) : K) * ∏ k : Fin M, A (π (k, 0)) (π (k, 1)) := by
  simp only [pfTerm, dif_pos hι]
  set π₀ := Classical.choose (zz07 hι)
  have hπ₀ : π₀ * baseInv M * π₀⁻¹ = ι := Classical.choose_spec (zz07 hι)
  let g : Equiv.Perm (Fin M × Fin 2) := π⁻¹ * π₀
  have hg_comm : g * baseInv M = baseInv M * g := by
    have h1 : π * baseInv M * π⁻¹ = π₀ * baseInv M * π₀⁻¹ := hπ.trans hπ₀.symm
    have h2 : baseInv M * (π⁻¹ * π₀) = (π⁻¹ * π₀) * baseInv M := by
      calc baseInv M * (π⁻¹ * π₀)
          = π⁻¹ * (π * baseInv M * π⁻¹) * π₀ := by group
        _ = π⁻¹ * (π₀ * baseInv M * π₀⁻¹) * π₀ := by rw [h1]
        _ = (π⁻¹ * π₀) * baseInv M := by group
    exact h2.symm
  obtain ⟨σ, fl, hg_eq⟩ := zz0q hg_comm
  have hπ₀_eq : π₀ = π * pairAction σ fl := by rw [← hg_eq]; simp [g]
  rw [hπ₀_eq]
  exact pairAction_term_eq hskew π σ fl

lemma zz0w {M : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    {A : Matrix (Fin M × Fin 2) (Fin M × Fin 2) K}
    (hskew : ∀ x y, A y x = -A x y) :
    pfaffian A = ∑ ι ∈ fpfInvolutions (Fin M × Fin 2), pfTerm A ι := by
  rw [pfaffian]
  let proj : Equiv.Perm (Fin M × Fin 2) → Equiv.Perm (Fin M × Fin 2) :=
    fun π => π * baseInv M * π⁻¹
  have hproj_mem : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin M × Fin 2))),
      proj π ∈ fpfInvolutions (Fin M × Fin 2) := by
    intro π _
    simp only [fpfInvolutions, Finset.mem_filter, Finset.mem_univ, true_and, proj]
    refine ⟨?_, ?_⟩
    · have hbase : baseInv M * baseInv M = 1 :=
        Equiv.Perm.ext fun ⟨k, b⟩ => by
          fin_cases b <;> simp [baseInv]
      calc (π * baseInv M * π⁻¹) * (π * baseInv M * π⁻¹)
          = π * (baseInv M * baseInv M) * π⁻¹ := by group
        _ = 1 := by rw [hbase]; group
    · intro x hx
      have h1 : baseInv M (π⁻¹ x) = π⁻¹ x := by
        apply π.injective
        simpa [Equiv.Perm.coe_mul] using hx
      rcases hpx : π⁻¹ x with ⟨k, b⟩
      rw [hpx] at h1
      fin_cases b <;> simp [baseInv] at h1
  rw [← Finset.sum_fiberwise_of_maps_to hproj_mem, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ι hι => ?_
  have hconst : ∀ π ∈ Finset.univ.filter (fun π => proj π = ι),
      ((Equiv.Perm.sign π : ℤ) : K) * ∏ k : Fin M, A (π (k, 0)) (π (k, 1)) = pfTerm A ι := by
    intro π hπ
    exact (zz0h hskew hι (Finset.mem_filter.1 hπ).2).symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  
  obtain ⟨π₀, hπ₀⟩ := zz07 hι
  have hfib : (Finset.univ.filter (fun π => proj π = ι)).card = 2 ^ M * M.factorial := by
    have hcard : Fintype.card (Equiv.Perm (Fin M) × (Fin M → Bool)) = 2 ^ M * M.factorial := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, mul_comm]
    rw [← hcard]
    refine Finset.card_bij (fun (p : Equiv.Perm (Fin M) × (Fin M → Bool)) _ => π₀ * pairAction p.1 p.2)
      ?_ ?_ ?_ |>.symm
    · intro ⟨σ, fl⟩ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj]
      have hcomm : pairAction σ fl * baseInv M = baseInv M * pairAction σ fl :=
        Equiv.Perm.ext fun ⟨k, b⟩ => by
          cases hfk : fl k <;> fin_cases b <;> simp [pairAction, baseInv, hfk]
      calc (π₀ * pairAction σ fl) * baseInv M * (π₀ * pairAction σ fl)⁻¹
          = π₀ * (pairAction σ fl * baseInv M) * (pairAction σ fl)⁻¹ * π₀⁻¹ := by group
        _ = π₀ * (baseInv M * pairAction σ fl) * (pairAction σ fl)⁻¹ * π₀⁻¹ := by rw [hcomm]
        _ = π₀ * baseInv M * π₀⁻¹ := by group
        _ = ι := hπ₀
    · rintro ⟨σ₁, fl₁⟩ _ ⟨σ₂, fl₂⟩ _ heq
      have h1 : pairAction σ₁ fl₁ = pairAction σ₂ fl₂ := mul_left_cancel heq
      have hσ : σ₁ = σ₂ := Equiv.Perm.ext fun k => by
        have := congrArg Prod.fst (Equiv.Perm.congr_fun h1 (k, 0))
        simpa [pairAction] using this
      subst hσ
      have hfl : fl₁ = fl₂ := by
        ext k
        have := congrArg Prod.snd (Equiv.Perm.congr_fun h1 (k, 0))
        simp only [pairAction, Equiv.coe_fn_mk] at this
        cases h1k : fl₁ k <;> cases h2k : fl₂ k <;> simp_all
      subst hfl; rfl
    · intro π hπ
      have hproj : π * baseInv M * π⁻¹ = ι := (Finset.mem_filter.1 hπ).2
      let g := π₀⁻¹ * π
      have hg_comm : g * baseInv M = baseInv M * g := by
        calc g * baseInv M = π₀⁻¹ * (π * baseInv M * π⁻¹) * π := by simp [g]; group
          _ = π₀⁻¹ * (π₀ * baseInv M * π₀⁻¹) * π := by rw [hproj, ← hπ₀]
          _ = baseInv M * g := by simp [g]; group
      obtain ⟨σ, fl, hg_eq⟩ := zz0q hg_comm
      exact ⟨(σ, fl), Finset.mem_univ _, by rw [← hg_eq]; simp [g]⟩
  rw [hfib, Algebra.smul_def, ← mul_assoc]
  have hcancel : algebraMap ℚ K ((2 ^ M * M.factorial : ℕ) : ℚ)⁻¹ * ((2 ^ M * M.factorial : ℕ) : K) = 1 := by
    have hnat : ((2 ^ M * M.factorial : ℕ) : K) = algebraMap ℚ K ((2 ^ M * M.factorial : ℕ) : ℚ) :=
      (map_natCast (algebraMap ℚ K) _).symm
    rw [hnat, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  rw [hcancel, one_mul]

lemma zz0m {α : Type*} (ρ : Equiv.Perm α) (x : α) : ρ (ρ⁻¹ x) = x :=
  ρ.apply_symm_apply x

lemma zz0t {α : Type*} (ρ : Equiv.Perm α) (x : α) : ρ⁻¹ (ρ x) = x :=
  ρ.symm_apply_apply x

lemma zz01 {α : Type*} [Fintype α] (ρ : Equiv.Perm α) (x : α) :
    x ∈ Function.periodicPts ρ := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => ρ^[n] x)
  have hlt : ∃ i j : ℕ, i < j ∧ ρ^[i] x = ρ^[j] x := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  obtain ⟨i, j, hij, h⟩ := hlt
  refine ⟨j - i, by omega, ?_⟩
  change ρ^[j - i] x = x
  have h1 : ρ^[i] (ρ^[j - i] x) = ρ^[i] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij.le, h]
  exact ρ.injective.iterate i h1

noncomputable def permOrbit {α : Type*} [Fintype α] [DecidableEq α] (ρ : Equiv.Perm α) (x : α) :
    Finset α :=
  (Finset.range (Function.minimalPeriod ρ x)).image fun t => ρ^[t] x

lemma zz00 {α : Type*} [Fintype α] [DecidableEq α] (ρ : Equiv.Perm α) (x : α) :
    x ∈ permOrbit ρ x := by
  have hpos : 0 < Function.minimalPeriod ρ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (zz01 ρ x)
  exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 hpos, rfl⟩

lemma zz06 {α : Type*} [Fintype α] [DecidableEq α] (ρ : Equiv.Perm α) (x y : α) :
    y ∈ permOrbit ρ x ↔ ∃ t : ℕ, ρ^[t] x = y := by
  constructor
  · intro hy
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    have hpos : 0 < Function.minimalPeriod ρ x :=
      Function.minimalPeriod_pos_of_mem_periodicPts (zz01 ρ x)
    refine Finset.mem_image.2 ⟨t % Function.minimalPeriod ρ x,
      Finset.mem_range.2 (Nat.mod_lt t hpos), ?_⟩
    exact Function.iterate_mod_minimalPeriod_eq

lemma zz1v {α : Type*} [Fintype α] [DecidableEq α] (ρ : Equiv.Perm α) (x : α) :
    permOrbit ρ (ρ x) = permOrbit ρ x := by
  ext y
  rw [zz06, zz06]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t + 1, by rw [Function.iterate_succ_apply]⟩
  · rintro ⟨t, rfl⟩
    cases t with
    | zero =>
      have hpos : 0 < Function.minimalPeriod ρ x :=
        Function.minimalPeriod_pos_of_mem_periodicPts (zz01 ρ x)
      refine ⟨Function.minimalPeriod ρ x - 1, ?_⟩
      rw [← Function.iterate_succ_apply ρ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos,
        Function.iterate_minimalPeriod]
      rfl
    | succ t => exact ⟨t, by rw [Function.iterate_succ_apply]⟩

lemma zz0n {α : Type*} [Fintype α] [DecidableEq α] {ρ : Equiv.Perm α} {x y : α}
    (hy : y ∈ permOrbit ρ x) : permOrbit ρ y = permOrbit ρ x := by
  obtain ⟨t, rfl⟩ := (zz06 ρ x y).1 hy
  clear hy
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', zz1v, ih]

lemma zz26 {α : Type*} [Fintype α] [DecidableEq α] (ρ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod ρ (ρ x) = Function.minimalPeriod ρ x := by
  have h1 : (permOrbit ρ x).card = Function.minimalPeriod ρ x := by
    rw [permOrbit, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  have h2 : (permOrbit ρ (ρ x)).card = Function.minimalPeriod ρ (ρ x) := by
    rw [permOrbit, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  rw [← h2, zz1v, h1]

lemma zz1c {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Equiv.Perm α} {x y : α} (hy : y ∈ permOrbit ρ x) :
    Function.minimalPeriod ρ y = Function.minimalPeriod ρ x := by
  obtain ⟨t, rfl⟩ := (zz06 ρ x y).1 hy
  clear hy
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', zz26, ih]

lemma minimalPeriod_inv_eq {α : Type*} [Fintype α] [DecidableEq α] (ρ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod (ρ⁻¹ : Equiv.Perm α) x = Function.minimalPeriod ρ x := by
  have hper : ∀ t : ℕ, (ρ⁻¹ : Equiv.Perm α)^[t] x = x ↔ ρ^[t] x = x := fun t => by
    have h1 : (ρ⁻¹ : Equiv.Perm α)^[t] x = (ρ⁻¹ ^ t) x := by
      rw [← Equiv.Perm.coe_pow]
    have h2 : ρ^[t] x = (ρ ^ t) x := by
      rw [← Equiv.Perm.coe_pow]
    rw [h1, h2, inv_pow]
    exact ⟨fun h => by simpa [zz0m] using congrArg (fun y => (ρ ^ t) y) h.symm,
      fun h => by simpa [zz0t] using congrArg (fun y => (ρ ^ t)⁻¹ y) h.symm⟩
  refine Nat.dvd_antisymm ?_ ?_
  · exact Function.IsPeriodicPt.minimalPeriod_dvd ((hper _).2 Function.iterate_minimalPeriod)
  · exact Function.IsPeriodicPt.minimalPeriod_dvd ((hper _).1 Function.iterate_minimalPeriod)

noncomputable def evenCyclePerms (α : Type*) [Fintype α] [DecidableEq α] : Finset (Equiv.Perm α) := by
  classical
  exact Finset.univ.filter fun ρ => ∀ x : α, Even (Function.minimalPeriod ρ x)

lemma zz22 {M : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    {A : Matrix (Fin M × Fin 2) (Fin M × Fin 2) K}
    (hdiag : ∀ x, A x x = 0) (hskew : ∀ x y, A y x = -A x y) :
    A.det = ∑ ρ ∈ evenCyclePerms (Fin M × Fin 2),
      ((Equiv.Perm.sign ρ : ℤ) : K) * ∏ x : Fin M × Fin 2, A x (ρ x) := by
  classical
  let α := Fin M × Fin 2
  rw [← Matrix.det_transpose, Matrix.det_apply]
  change (∑ σ : Equiv.Perm α, Equiv.Perm.sign σ • ∏ i : α, A i (σ i)) = _
  simp_rw [Units.smul_def, zsmul_eq_mul]
  
  let fpfPerms : Finset (Equiv.Perm α) := Finset.univ.filter fun ρ => ∀ x, ρ x ≠ x
  have hdrop_fp :
      (∑ ρ : Equiv.Perm α, ((Equiv.Perm.sign ρ : ℤ) : K) * ∏ x : α, A x (ρ x)) =
      ∑ ρ ∈ fpfPerms, ((Equiv.Perm.sign ρ : ℤ) : K) * ∏ x : α, A x (ρ x) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun ρ _ hnot => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    push Not at hnot
    obtain ⟨x₀, hx₀⟩ := hnot
    have hp0 : ∏ x : α, A x (ρ x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x₀) (by rw [hx₀, hdiag])
    rw [hp0, mul_zero]
  rw [hdrop_fp]
  
  have heven_sub : evenCyclePerms α ⊆ fpfPerms := by
    intro ρ hρ
    simp only [fpfPerms, Finset.mem_filter, Finset.mem_univ, true_and]
    have hev := (Finset.mem_filter.1 hρ).2
    intro x hx
    have hp1 : Function.minimalPeriod ρ x = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 hx
    have : Even 1 := hp1 ▸ hev x
    exact Nat.not_even_one this
  let oddFpfPerms : Finset (Equiv.Perm α) := fpfPerms \ evenCyclePerms α
  have hsplit : fpfPerms = evenCyclePerms α ∪ oddFpfPerms :=
    (Finset.union_sdiff_of_subset heven_sub).symm
  rw [hsplit, Finset.sum_union disjoint_sdiff_self_right]
  
  suffices hzero : ∑ ρ ∈ oddFpfPerms,
      ((Equiv.Perm.sign ρ : ℤ) : K) * ∏ x : α, A x (ρ x) = 0 by
    rw [hzero, add_zero]
  
  let idx : α → ℕ := fun x => (finProdFinEquiv x).val
  have hidx_inj : Function.Injective idx := fun a b h =>
    finProdFinEquiv.injective (Fin.ext h)
  
  let oddElts (ρ : Equiv.Perm α) : Finset α :=
    Finset.univ.filter fun x => Odd (Function.minimalPeriod ρ x)
  have hodd_ne : ∀ ρ ∈ oddFpfPerms, (oddElts ρ).Nonempty := by
    intro ρ hρ
    have hnot : ¬ ∀ x, Even (Function.minimalPeriod ρ x) := by
      intro h; exact (Finset.mem_sdiff.1 hρ).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
  let minOdd (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms) : α :=
    let m := ((oddElts ρ).image idx).min' ((hodd_ne ρ hρ).image idx)
    finProdFinEquiv.symm ⟨m, by
      have hm := Finset.min'_mem ((oddElts ρ).image idx) ((hodd_ne ρ hρ).image idx)
      obtain ⟨y, _, hy⟩ := Finset.mem_image.1 hm
      dsimp only [m]; rw [← hy]; exact (finProdFinEquiv y).isLt⟩
  have hminOdd_mem : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms),
      minOdd ρ hρ ∈ oddElts ρ := by
    intro ρ hρ
    have hm := Finset.min'_mem ((oddElts ρ).image idx) ((hodd_ne ρ hρ).image idx)
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.1 hm
    have heq : minOdd ρ hρ = y := by
      apply hidx_inj
      dsimp only [minOdd, idx]
      rw [Equiv.apply_symm_apply]
      exact hy_eq.symm
    rwa [heq]
  have hminOdd_le : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms) (y : α),
      y ∈ oddElts ρ → idx (minOdd ρ hρ) ≤ idx y := by
    intro ρ hρ y hy
    have : idx (minOdd ρ hρ) = ((oddElts ρ).image idx).min' ((hodd_ne ρ hρ).image idx) := by
      dsimp only [minOdd, idx]; rw [Equiv.apply_symm_apply]
    rw [this]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem idx hy)
  
  let cycOf (ρ : Equiv.Perm α) (O : Finset α)
      (hO : ∀ y, ρ y ∈ O ↔ y ∈ O) : Equiv.Perm α :=
    { toFun := fun y => if y ∈ O then ρ y else y
      invFun := fun y => if y ∈ O then ρ⁻¹ y else y
      left_inv := fun y => by
        dsimp only
        by_cases hy : y ∈ O
        · have hρy : ρ y ∈ O := (hO y).2 hy
          rw [if_pos hy, if_pos hρy, zz0t]
        · rw [if_neg hy, if_neg hy]
      right_inv := fun y => by
        dsimp only
        by_cases hy : y ∈ O
        · have hinv : ρ⁻¹ y ∈ O := (hO (ρ⁻¹ y)).1 (by simpa using hy)
          rw [if_pos hy, if_pos hinv, zz0m]
        · rw [if_neg hy, if_neg hy] }
  have horb_inv : ∀ (ρ : Equiv.Perm α) (x y : α), ρ y ∈ permOrbit ρ x ↔ y ∈ permOrbit ρ x := by
    intro ρ x y
    rw [zz06, zz06]
    constructor
    · rintro ⟨t, ht⟩
      have hpos : 0 < Function.minimalPeriod ρ x :=
        Function.minimalPeriod_pos_of_mem_periodicPts (zz01 ρ x)
      cases t with
      | zero =>
        refine ⟨Function.minimalPeriod ρ x - 1, ?_⟩
        apply ρ.injective
        rw [← Function.iterate_succ_apply' ρ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos,
          Function.iterate_minimalPeriod]
        exact ht
      | succ t =>
        exact ⟨t, ρ.injective (by rw [← Function.iterate_succ_apply' ρ]; exact ht)⟩
    · rintro ⟨t, rfl⟩; exact ⟨t + 1, by rw [Function.iterate_succ_apply']⟩
  
  let rev (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms) : Equiv.Perm α :=
    let O := permOrbit ρ (minOdd ρ hρ)
    let c := cycOf ρ O (horb_inv ρ (minOdd ρ hρ))
    c⁻¹ * c⁻¹ * ρ
  have hrev_apply : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms) (y : α),
      rev ρ hρ y = if y ∈ permOrbit ρ (minOdd ρ hρ) then ρ⁻¹ y else ρ y := by
    intro ρ hρ y
    simp only [rev, Equiv.Perm.coe_mul, Function.comp_apply]
    set O := permOrbit ρ (minOdd ρ hρ)
    have hO := horb_inv ρ (minOdd ρ hρ)
    by_cases hy : y ∈ O
    · have hρy : ρ y ∈ O := (hO y).2 hy
      dsimp only [O] at hy hρy
      simp only [cycOf, Equiv.Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk]
      rw [if_pos hρy, Equiv.symm_apply_apply, if_pos hy, if_pos hy]
    · have hρy : ρ y ∉ O := fun h => hy ((hO y).1 h)
      dsimp only [O] at hy hρy
      simp only [cycOf, Equiv.Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk]
      rw [if_neg hρy, if_neg hρy, if_neg hy]
  have hrev_period : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms) (y : α),
      Function.minimalPeriod (rev ρ hρ) y = Function.minimalPeriod ρ y := by
    intro ρ hρ y
    set O := permOrbit ρ (minOdd ρ hρ)
    have hO := horb_inv ρ (minOdd ρ hρ)
    by_cases hy : y ∈ O
    · have hiter : ∀ t : ℕ, (rev ρ hρ)^[t] y = (ρ⁻¹ : Equiv.Perm α)^[t] y := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          have hmem : (ρ⁻¹ : Equiv.Perm α)^[t] y ∈ O := by
            clear ih
            induction t with
            | zero => exact hy
            | succ t iht =>
              rw [Function.iterate_succ_apply']
              exact (hO _).1 (by simpa using iht)
          rw [hrev_apply ρ hρ, if_pos hmem]
      have h1 : Function.minimalPeriod (rev ρ hρ) y = Function.minimalPeriod (ρ⁻¹ : Equiv.Perm α) y := by
        refine Nat.dvd_antisymm ?_ ?_
        · exact Function.IsPeriodicPt.minimalPeriod_dvd
            (show (rev ρ hρ)^[Function.minimalPeriod (ρ⁻¹ : Equiv.Perm α) y] y = y by
              rw [hiter]; exact Function.iterate_minimalPeriod)
        · exact Function.IsPeriodicPt.minimalPeriod_dvd
            (show (ρ⁻¹ : Equiv.Perm α)^[Function.minimalPeriod (rev ρ hρ) y] y = y by
              rw [← hiter]; exact Function.iterate_minimalPeriod)
      rw [h1, minimalPeriod_inv_eq]
    · have hiter : ∀ t : ℕ, (rev ρ hρ)^[t] y = ρ^[t] y := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          have hnotmem : ρ^[t] y ∉ O := by
            clear ih
            induction t with
            | zero => exact hy
            | succ t iht =>
              rw [Function.iterate_succ_apply']
              exact fun h => iht ((hO _).1 h)
          rw [hrev_apply ρ hρ, if_neg hnotmem]
      refine Nat.dvd_antisymm ?_ ?_
      · exact Function.IsPeriodicPt.minimalPeriod_dvd
          (show (rev ρ hρ)^[Function.minimalPeriod ρ y] y = y by
            rw [hiter]; exact Function.iterate_minimalPeriod)
      · exact Function.IsPeriodicPt.minimalPeriod_dvd
          (show ρ^[Function.minimalPeriod (rev ρ hρ) y] y = y by
            rw [← hiter]; exact Function.iterate_minimalPeriod)
  have hrev_mem : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms), rev ρ hρ ∈ oddFpfPerms := by
    intro ρ hρ
    have hfpf := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hρ).1).2
    refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y => ?_⟩, ?_⟩
    · rw [hrev_apply ρ hρ]
      split_ifs
      · intro h; exact hfpf y (by simpa using congrArg ρ h.symm)
      · exact hfpf y
    · intro hev
      have hev' := (Finset.mem_filter.1 hev).2
      apply (Finset.mem_sdiff.1 hρ).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y => ?_⟩
      rw [← hrev_period ρ hρ y]; exact hev' y
  have hrev_minOdd : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms),
      minOdd (rev ρ hρ) (hrev_mem ρ hρ) = minOdd ρ hρ := by
    intro ρ hρ
    have hodd_eq : oddElts (rev ρ hρ) = oddElts ρ := by
      ext y; simp [oddElts, hrev_period ρ hρ y]
    apply hidx_inj
    have h1 : idx (minOdd (rev ρ hρ) (hrev_mem ρ hρ)) =
        ((oddElts (rev ρ hρ)).image idx).min' ((hodd_ne _ (hrev_mem ρ hρ)).image idx) := by
      dsimp only [minOdd, idx]; rw [Equiv.apply_symm_apply]
    have h2 : idx (minOdd ρ hρ) =
        ((oddElts ρ).image idx).min' ((hodd_ne ρ hρ).image idx) := by
      dsimp only [minOdd, idx]; rw [Equiv.apply_symm_apply]
    rw [h1, h2]
    congr 1; simp [hodd_eq]
  have hrev_orbit : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms),
      permOrbit (rev ρ hρ) (minOdd (rev ρ hρ) (hrev_mem ρ hρ)) = permOrbit ρ (minOdd ρ hρ) := by
    intro ρ hρ
    rw [hrev_minOdd ρ hρ]
    set x₀ := minOdd ρ hρ
    set O := permOrbit ρ x₀
    have hO := horb_inv ρ x₀
    ext y
    rw [zz06]
    constructor
    · rintro ⟨t, rfl⟩
      induction t with
      | zero => exact zz00 ρ x₀
      | succ t ih =>
        rw [Function.iterate_succ_apply', hrev_apply ρ hρ, if_pos ih]
        exact (hO _).1 (by simpa using ih)
    · intro hy
      obtain ⟨t, rfl⟩ := (zz06 ρ x₀ y).1 hy
      
      let p := Function.minimalPeriod ρ x₀
      have hp_pos : 0 < p :=
        Function.minimalPeriod_pos_of_mem_periodicPts (zz01 ρ x₀)
      have hrev_iter : ∀ k : ℕ, (rev ρ hρ)^[k] x₀ = (ρ⁻¹ : Equiv.Perm α)^[k] x₀ := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          have hmem : (ρ⁻¹ : Equiv.Perm α)^[k] x₀ ∈ O := by
            clear ih
            induction k with
            | zero => exact zz00 ρ x₀
            | succ k ihk =>
              rw [Function.iterate_succ_apply']
              exact (hO _).1 (by simpa using ihk)
          rw [hrev_apply ρ hρ, if_pos hmem]
      refine ⟨(t + 1) * p - t, ?_⟩
      rw [hrev_iter, ← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, inv_pow]
      have hmul_p : (ρ ^ ((t + 1) * p)) x₀ = x₀ := by
        rw [Equiv.Perm.coe_pow, mul_comm, Function.iterate_mul]
        have hfix : ∀ n : ℕ, (ρ^[p])^[n] x₀ = x₀ := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn]; exact Function.iterate_minimalPeriod
        exact hfix (t + 1)
      have hle : t ≤ (t + 1) * p := by nlinarith
      apply (ρ ^ ((t + 1) * p - t)).injective
      rw [zz0m]
      symm
      change ((ρ ^ ((t + 1) * p - t)) * (ρ ^ t)) x₀ = x₀
      rw [← pow_add, Nat.sub_add_cancel hle, hmul_p]
  have hrev_invol : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms),
      rev (rev ρ hρ) (hrev_mem ρ hρ) = ρ := by
    intro ρ hρ
    refine Equiv.Perm.ext fun y => ?_
    rw [hrev_apply (rev ρ hρ) (hrev_mem ρ hρ) y, hrev_orbit ρ hρ]
    by_cases hy : y ∈ permOrbit ρ (minOdd ρ hρ)
    · rw [if_pos hy]
      apply (rev ρ hρ).injective
      rw [zz0m, hrev_apply ρ hρ, if_pos ((horb_inv ρ _ y).2 hy),
        zz0t]
    · rw [if_neg hy, hrev_apply ρ hρ, if_neg hy]
  have hrev_term : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ oddFpfPerms),
      ((Equiv.Perm.sign (rev ρ hρ) : ℤ) : K) * ∏ x : α, A x (rev ρ hρ x) =
      -(((Equiv.Perm.sign ρ : ℤ) : K) * ∏ x : α, A x (ρ x)) := by
    intro ρ hρ
    have hsign : Equiv.Perm.sign (rev ρ hρ) = Equiv.Perm.sign ρ := by
      simp only [rev, map_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (cycOf ρ (permOrbit ρ (minOdd ρ hρ))
          (horb_inv ρ (minOdd ρ hρ)))⁻¹) with h | h <;> simp [h]
    rw [hsign, ← mul_neg]
    congr 1
    set O := permOrbit ρ (minOdd ρ hρ)
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => x ∈ O),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => x ∈ O), ← neg_mul]
    congr 1
    · have hfilt : Finset.univ.filter (fun x => x ∈ O) = O := by ext x; simp
      rw [hfilt]
      have h1 : (∏ x ∈ O, A x (rev ρ hρ x)) = ∏ x ∈ O, A x (ρ⁻¹ x) :=
        Finset.prod_congr rfl fun x hx => by rw [hrev_apply ρ hρ, if_pos hx]
      rw [h1]
      
      have hbij : (∏ x ∈ O, A x (ρ⁻¹ x)) = ∏ x ∈ O, A (ρ x) x := by
        refine (Finset.prod_bij (fun x _ => ρ x)
          (fun x hx => (horb_inv ρ _ x).2 hx)
          (fun x₁ _ x₂ _ h => ρ.injective h)
          (fun y hy => ⟨ρ⁻¹ y, (horb_inv ρ _ _).1 (by simpa using hy), by simp⟩)
          (fun x _ => by simp)).symm
      rw [hbij]
      have hskew_prod : (∏ x ∈ O, A (ρ x) x) = (-1 : K) ^ O.card * ∏ x ∈ O, A x (ρ x) := by
        calc (∏ x ∈ O, A (ρ x) x)
            = ∏ x ∈ O, ((-1 : K) * A x (ρ x)) :=
              Finset.prod_congr rfl fun x _ => by rw [hskew x (ρ x), neg_one_mul]
          _ = (-1 : K) ^ O.card * ∏ x ∈ O, A x (ρ x) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [hskew_prod]
      have hO_card : O.card = Function.minimalPeriod ρ (minOdd ρ hρ) := by
        dsimp only [O]
        rw [permOrbit, Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
      have hodd : Odd O.card := hO_card ▸ (Finset.mem_filter.1 (hminOdd_mem ρ hρ)).2
      rw [hodd.neg_one_pow, neg_one_mul]
    · refine Finset.prod_congr rfl fun x hx => ?_
      rw [hrev_apply ρ hρ, if_neg (Finset.mem_filter.1 hx).2]
  
  let Ssum : K := ∑ ρ ∈ oddFpfPerms, ((Equiv.Perm.sign ρ : ℤ) : K) * ∏ x : α, A x (ρ x)
  have hS_neg : Ssum = -Ssum := by
    have h1 : Ssum = ∑ ρ ∈ oddFpfPerms.attach,
        ((Equiv.Perm.sign ρ.1 : ℤ) : K) * ∏ x : α, A x (ρ.1 x) :=
      (Finset.sum_attach oddFpfPerms _).symm
    have h2 : (∑ ρ ∈ oddFpfPerms.attach,
        ((Equiv.Perm.sign ρ.1 : ℤ) : K) * ∏ x : α, A x (ρ.1 x)) =
        ∑ ρ ∈ oddFpfPerms.attach,
        ((Equiv.Perm.sign (rev ρ.1 ρ.2) : ℤ) : K) * ∏ x : α, A x (rev ρ.1 ρ.2 x) := by
      refine (Finset.sum_bij (fun ρ _ => ⟨rev ρ.1 ρ.2, hrev_mem ρ.1 ρ.2⟩)
        (fun _ _ => Finset.mem_attach _ _) ?_ ?_ (fun _ _ => rfl)).symm
      · intro ρ₁ _ ρ₂ _ heq
        have h : rev ρ₁.1 ρ₁.2 = rev ρ₂.1 ρ₂.2 := congrArg Subtype.val heq
        have hcongr : ∀ (a b : Equiv.Perm α) (ha : a ∈ oddFpfPerms) (hb : b ∈ oddFpfPerms),
            a = b → rev a ha = rev b hb := by
          intro a b ha hb hab; subst hab; rfl
        have h' : rev (rev ρ₁.1 ρ₁.2) (hrev_mem ρ₁.1 ρ₁.2) =
            rev (rev ρ₂.1 ρ₂.2) (hrev_mem ρ₂.1 ρ₂.2) :=
          hcongr _ _ (hrev_mem ρ₁.1 ρ₁.2) (hrev_mem ρ₂.1 ρ₂.2) h
        rw [hrev_invol ρ₁.1 ρ₁.2, hrev_invol ρ₂.1 ρ₂.2] at h'
        exact Subtype.ext h'
      · intro ρ _
        exact ⟨⟨rev ρ.1 ρ.2, hrev_mem ρ.1 ρ.2⟩, Finset.mem_attach _ _,
          Subtype.ext (hrev_invol ρ.1 ρ.2)⟩
    calc Ssum
        = ∑ ρ ∈ oddFpfPerms.attach,
            ((Equiv.Perm.sign ρ.1 : ℤ) : K) * ∏ x : α, A x (ρ.1 x) := h1
      _ = ∑ ρ ∈ oddFpfPerms.attach,
            ((Equiv.Perm.sign (rev ρ.1 ρ.2) : ℤ) : K) * ∏ x : α, A x (rev ρ.1 ρ.2 x) := h2
      _ = ∑ ρ ∈ oddFpfPerms.attach,
            -(((Equiv.Perm.sign ρ.1 : ℤ) : K) * ∏ x : α, A x (ρ.1 x)) :=
          Finset.sum_congr rfl fun ρ _ => hrev_term ρ.1 ρ.2
      _ = -Ssum := by rw [Finset.sum_neg_distrib, ← h1]
  have h2S : (2 : ℚ) • Ssum = 0 := by
    rw [two_smul]
    calc Ssum + Ssum = Ssum + (-Ssum) := by conv_rhs => rw [← hS_neg]
      _ = 0 := add_neg_cancel Ssum
  have := congrArg ((2 : ℚ)⁻¹ • ·) h2S
  simpa [smul_smul] using this

def altWalk {α : Type*} (ι₁ ι₂ : Equiv.Perm α) (x : α) : ℕ → α
  | 0 => x
  | t + 1 => if Even t then ι₁ (altWalk ι₁ ι₂ x t) else ι₂ (altWalk ι₁ ι₂ x t)

lemma zz0e {α : Type*} (ι₁ ι₂ : Equiv.Perm α) (x : α) (k : ℕ) :
    altWalk ι₁ ι₂ x (2 * k) = ((ι₂ * ι₁) ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, altWalk, if_neg (by simp), altWalk, if_pos (even_two_mul k), ih,
      pow_succ']
    rfl

lemma altWalk_odd {α : Type*} (ι₁ ι₂ : Equiv.Perm α) (x : α) (k : ℕ) :
    altWalk ι₁ ι₂ x (2 * k + 1) = ι₁ (((ι₂ * ι₁) ^ k) x) := by
  rw [altWalk, if_pos (even_two_mul k), zz0e]

lemma zz0o {α : Type*} [Fintype α] [DecidableEq α]
    {ι₁ ι₂ : Equiv.Perm α}
    (h₁ : ι₁ ∈ fpfInvolutions α) (h₂ : ι₂ ∈ fpfInvolutions α) (x : α) (j k : ℕ) :
    ((ι₂ * ι₁) ^ j) x ≠ ι₁ (((ι₂ * ι₁) ^ k) x) := by
  rcases (Finset.mem_filter.1 h₁).2 with ⟨hsq₁, hfpf₁⟩
  rcases (Finset.mem_filter.1 h₂).2 with ⟨hsq₂, hfpf₂⟩
  have hinv₁ : ι₁⁻¹ = ι₁ := inv_eq_of_mul_eq_one_right hsq₁
  have hinv₂ : ι₂⁻¹ = ι₂ := inv_eq_of_mul_eq_one_right hsq₂
  let σ := ι₂ * ι₁
  have hconj : ∀ m : ℕ, ι₁ * σ ^ m = (σ⁻¹) ^ m * ι₁ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : ι₁ * σ = σ⁻¹ * ι₁ := by
        simp only [σ, mul_inv_rev, hinv₁, hinv₂]
        calc ι₁ * (ι₂ * ι₁) = (ι₁ * ι₂) * ι₁ := by group
          _ = ι₁ * ι₂ * ι₁ := rfl
      calc ι₁ * σ ^ (m + 1) = (ι₁ * σ) * σ ^ m := by rw [pow_succ']; group
        _ = σ⁻¹ * (ι₁ * σ ^ m) := by rw [hstep]; group
        _ = σ⁻¹ * ((σ⁻¹) ^ m * ι₁) := by rw [ih]
        _ = (σ⁻¹) ^ (m + 1) * ι₁ := by rw [pow_succ']; group
  intro heq
  have hsum : (σ ^ (j + k)) x = ι₁ x := by
    have h1 : (σ ^ k * σ ^ j) x = (σ ^ k * (ι₁ * σ ^ k)) x := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]; rw [heq]
    rw [← pow_add, add_comm k j] at h1
    have hcancel : σ ^ k * σ⁻¹ ^ k = 1 := by rw [inv_pow, mul_inv_cancel]
    rw [hconj k, ← mul_assoc, hcancel, one_mul] at h1
    exact h1
  rcases Nat.even_or_odd (j + k) with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr, pow_add] at hsum
    have hfix : (σ ^ r) x = ι₁ ((σ ^ r) x) := by
      have h1 : (σ⁻¹ ^ r * (σ ^ r * σ ^ r)) x = (σ⁻¹ ^ r * ι₁) x :=
        congrArg (σ⁻¹ ^ r) hsum
      have hcancel' : σ⁻¹ ^ r * σ ^ r = 1 := by rw [inv_pow, inv_mul_cancel]
      rw [← mul_assoc, hcancel', one_mul, ← hconj r] at h1
      exact h1
    exact hfpf₁ ((σ ^ r) x) hfix.symm
  · rw [hr, show 2 * r + 1 = r + (r + 1) by omega, pow_add, pow_succ'] at hsum
    have hfix : σ ((σ ^ r) x) = ι₁ ((σ ^ r) x) := by
      have h1 : (σ⁻¹ ^ r * (σ ^ r * (σ * σ ^ r))) x = (σ⁻¹ ^ r * ι₁) x :=
        congrArg (σ⁻¹ ^ r) hsum
      have hcancel' : σ⁻¹ ^ r * σ ^ r = 1 := by rw [inv_pow, inv_mul_cancel]
      rw [← mul_assoc, hcancel', one_mul, ← hconj r] at h1
      exact h1
    exact hfpf₂ (ι₁ ((σ ^ r) x)) hfix

theorem zz20 {M : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    {A : Matrix (Fin M × Fin 2) (Fin M × Fin 2) K}
    (hdiag : ∀ x, A x x = 0) (hskew : ∀ x y, A y x = -A x y) :
    pfaffian A ^ 2 = A.det := by
  classical
  let α := Fin M × Fin 2
  rw [sq, zz0w hskew, zz22 hdiag hskew,
    Finset.sum_mul_sum]
  
  let idx : α → ℕ := fun x => (finProdFinEquiv x).val
  have hidx_inj : Function.Injective idx := fun a b h =>
    finProdFinEquiv.injective (Fin.ext h)
  
  let minByIdx (S : Finset α) (hS : S.Nonempty) : α :=
    let m := (S.image idx).min' (hS.image idx)
    finProdFinEquiv.symm ⟨m, by
      have hm := Finset.min'_mem (S.image idx) (hS.image idx)
      obtain ⟨y, _, hy⟩ := Finset.mem_image.1 hm
      dsimp only [m]; rw [← hy]; exact (finProdFinEquiv y).isLt⟩
  have hminByIdx_mem : ∀ (S : Finset α) (hS : S.Nonempty), minByIdx S hS ∈ S := by
    intro S hS
    have hm := Finset.min'_mem (S.image idx) (hS.image idx)
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.1 hm
    have heq : minByIdx S hS = y := by
      apply hidx_inj
      dsimp only [minByIdx, idx]
      rw [Equiv.apply_symm_apply]
      exact hy_eq.symm
    rwa [heq]
  have hminByIdx_le : ∀ (S : Finset α) (hS : S.Nonempty) (y : α), y ∈ S →
      idx (minByIdx S hS) ≤ idx y := by
    intro S hS y hy
    have h1 : idx (minByIdx S hS) = (S.image idx).min' (hS.image idx) := by
      dsimp only [minByIdx, idx]; rw [Equiv.apply_symm_apply]
    rw [h1]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem idx hy)
  have hminByIdx_eq : ∀ {S₁ S₂ : Finset α} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
      S₁ = S₂ → minByIdx S₁ h₁ = minByIdx S₂ h₂ := by
    intro S₁ S₂ h₁ h₂ heq; subst heq; rfl
  
  let minElt (ρ : Equiv.Perm α) (x : α) : α :=
    minByIdx (permOrbit ρ x) ⟨x, zz00 ρ x⟩
  have hminElt_apply : ∀ (ρ : Equiv.Perm α) (x : α), minElt ρ (ρ x) = minElt ρ x := fun ρ x =>
    hminByIdx_eq ⟨ρ x, zz00 ρ (ρ x)⟩ ⟨x, zz00 ρ x⟩ (zz1v ρ x)
  have hminElt_mem : ∀ (ρ : Equiv.Perm α) (x : α), x ∈ permOrbit ρ (minElt ρ x) := fun ρ x => by
    have h1 : minElt ρ x ∈ permOrbit ρ x := hminByIdx_mem (permOrbit ρ x) ⟨x, zz00 ρ x⟩
    rw [zz0n h1]
    exact zz00 ρ x
  let distElt (ρ : Equiv.Perm α) (x : α) : ℕ :=
    Classical.choose (Finset.mem_image.1 (hminElt_mem ρ x))
  have hdist_lt : ∀ (ρ : Equiv.Perm α) (x : α),
      distElt ρ x < Function.minimalPeriod ρ (minElt ρ x) := fun ρ x =>
    Finset.mem_range.1 (Classical.choose_spec (Finset.mem_image.1 (hminElt_mem ρ x))).1
  have hdist_spec : ∀ (ρ : Equiv.Perm α) (x : α),
      ρ^[distElt ρ x] (minElt ρ x) = x := fun ρ x =>
    (Classical.choose_spec (Finset.mem_image.1 (hminElt_mem ρ x))).2
  have hdist_unique : ∀ (ρ : Equiv.Perm α) (x : α) (t : ℕ),
      t < Function.minimalPeriod ρ (minElt ρ x) → ρ^[t] (minElt ρ x) = x → t = distElt ρ x := by
    intro ρ x t ht htx
    exact Function.iterate_injOn_Iio_minimalPeriod ht (hdist_lt ρ x)
      (htx.trans (hdist_spec ρ x).symm)
  have hdist_parity_step : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ evenCyclePerms α) (x : α),
      Even (distElt ρ (ρ x)) ↔ ¬ Even (distElt ρ x) := by
    intro ρ hρ x
    have hev_p : Even (Function.minimalPeriod ρ (minElt ρ x)) := (Finset.mem_filter.1 hρ).2 _
    have hlt := hdist_lt ρ x
    by_cases hlast : distElt ρ x + 1 < Function.minimalPeriod ρ (minElt ρ x)
    · have heq : distElt ρ (ρ x) = distElt ρ x + 1 := by
        symm
        apply hdist_unique ρ (ρ x)
        · rw [hminElt_apply]; exact hlast
        · rw [hminElt_apply, Function.iterate_succ_apply', hdist_spec]
      rw [heq, Nat.even_add_one]
    · have htop : distElt ρ x + 1 = Function.minimalPeriod ρ (minElt ρ x) := by omega
      have heq : distElt ρ (ρ x) = 0 := by
        symm
        apply hdist_unique ρ (ρ x)
        · rw [hminElt_apply]
          exact Function.minimalPeriod_pos_of_mem_periodicPts (zz01 ρ _)
        · rw [hminElt_apply]
          have hiter : ρ^[distElt ρ x + 1] (minElt ρ x) = minElt ρ x := by
            rw [htop]; exact Function.iterate_minimalPeriod
          rw [Function.iterate_succ_apply', hdist_spec] at hiter
          exact hiter.symm
      rw [heq]
      have hodd_d : ¬ Even (distElt ρ x) := by
        intro hd
        have : Odd (Function.minimalPeriod ρ (minElt ρ x)) := by
          rw [← htop]; exact hd.add_one
        exact (Nat.not_even_iff_odd.2 this) hev_p
      simp [hodd_d]
  
  let mkInv1 (ρ : Equiv.Perm α) (hρ : ρ ∈ evenCyclePerms α) : Equiv.Perm α :=
    { toFun := fun x => if Even (distElt ρ x) then ρ x else ρ⁻¹ x
      invFun := fun x => if Even (distElt ρ x) then ρ x else ρ⁻¹ x
      left_inv := fun x => by
        dsimp only
        by_cases hx : Even (distElt ρ x)
        · rw [if_pos hx, if_neg (fun h => (hdist_parity_step ρ hρ x).1 h hx), zz0t]
        · rw [if_neg hx]
          have hinv_ev : Even (distElt ρ (ρ⁻¹ x)) := by
            by_contra hnot
            exact hx ((hdist_parity_step ρ hρ (ρ⁻¹ x)).2 hnot |> fun h => by simpa using h)
          rw [if_pos hinv_ev, zz0m]
      right_inv := fun x => by
        dsimp only
        by_cases hx : Even (distElt ρ x)
        · rw [if_pos hx, if_neg (fun h => (hdist_parity_step ρ hρ x).1 h hx), zz0t]
        · rw [if_neg hx]
          have hinv_ev : Even (distElt ρ (ρ⁻¹ x)) := by
            by_contra hnot
            exact hx ((hdist_parity_step ρ hρ (ρ⁻¹ x)).2 hnot |> fun h => by simpa using h)
          rw [if_pos hinv_ev, zz0m] }
  let mkInv2 (ρ : Equiv.Perm α) (hρ : ρ ∈ evenCyclePerms α) : Equiv.Perm α :=
    { toFun := fun x => if Even (distElt ρ x) then ρ⁻¹ x else ρ x
      invFun := fun x => if Even (distElt ρ x) then ρ⁻¹ x else ρ x
      left_inv := fun x => by
        dsimp only
        by_cases hx : Even (distElt ρ x)
        · rw [if_pos hx]
          have hinv_odd : ¬ Even (distElt ρ (ρ⁻¹ x)) :=
            (hdist_parity_step ρ hρ (ρ⁻¹ x)).1 (by simpa using hx)
          rw [if_neg hinv_odd, zz0m]
        · rw [if_neg hx, if_pos ((hdist_parity_step ρ hρ x).2 hx), zz0t]
      right_inv := fun x => by
        dsimp only
        by_cases hx : Even (distElt ρ x)
        · rw [if_pos hx]
          have hinv_odd : ¬ Even (distElt ρ (ρ⁻¹ x)) :=
            (hdist_parity_step ρ hρ (ρ⁻¹ x)).1 (by simpa using hx)
          rw [if_neg hinv_odd, zz0m]
        · rw [if_neg hx, if_pos ((hdist_parity_step ρ hρ x).2 hx), zz0t] }
  have hmkInv_mem : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ evenCyclePerms α),
      mkInv1 ρ hρ ∈ fpfInvolutions α ∧ mkInv2 ρ hρ ∈ fpfInvolutions α := by
    intro ρ hρ
    have hfpf : ∀ x, ρ x ≠ x := fun x hx => by
      have hp1 : Function.minimalPeriod ρ x = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.2 hx
      exact Nat.not_even_one (hp1 ▸ (Finset.mem_filter.1 hρ).2 x)
    constructor
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun x => ?_⟩
      · exact Equiv.Perm.ext fun x => (mkInv1 ρ hρ).left_inv x
      · simp only [mkInv1, Equiv.coe_fn_mk]
        split_ifs
        · exact hfpf x
        · intro h; exact hfpf x (by simpa using congrArg ρ h.symm)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun x => ?_⟩
      · exact Equiv.Perm.ext fun x => (mkInv2 ρ hρ).left_inv x
      · simp only [mkInv2, Equiv.coe_fn_mk]
        split_ifs
        · intro h; exact hfpf x (by simpa using congrArg ρ h.symm)
        · exact hfpf x
  
  rw [← Finset.sum_product', ← Finset.sum_attach (evenCyclePerms α)]
  refine (Finset.sum_bij
    (fun (ρ : {ρ // ρ ∈ evenCyclePerms α}) _ => (mkInv1 ρ.1 ρ.2, mkInv2 ρ.1 ρ.2))
    ?_ ?_ ?_ ?_).symm
  · intro ρ _
    exact Finset.mem_product.2 (hmkInv_mem ρ.1 ρ.2)
  · 
    intro ρ₁ _ ρ₂ _ heq
    have h1 : mkInv1 ρ₁.1 ρ₁.2 = mkInv1 ρ₂.1 ρ₂.2 := congrArg Prod.fst heq
    have h2 : mkInv2 ρ₁.1 ρ₁.2 = mkInv2 ρ₂.1 ρ₂.2 := congrArg Prod.snd heq
    
    have hwalk : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ evenCyclePerms α) (x : α) (t : ℕ),
        altWalk (mkInv1 ρ hρ) (mkInv2 ρ hρ) (minElt ρ x) t = ρ^[t] (minElt ρ x) := by
      intro ρ hρ x t
      have hpar : ∀ k : ℕ, Even (distElt ρ (ρ^[k] (minElt ρ x))) ↔ Even k := by
        intro k
        induction k with
        | zero =>
          have h0 : distElt ρ (minElt ρ x) = 0 := by
            symm
            apply hdist_unique ρ (minElt ρ x) 0
            · exact Function.minimalPeriod_pos_of_mem_periodicPts (zz01 ρ _)
            · exact hminByIdx_eq ⟨_, zz00 ρ _⟩ ⟨x, zz00 ρ x⟩
                (zz0n (hminByIdx_mem (permOrbit ρ x) ⟨x, zz00 ρ x⟩))
          simp [h0]
        | succ k ih =>
          rw [Function.iterate_succ_apply', hdist_parity_step ρ hρ, ih, Nat.even_add_one]
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [altWalk, ih, Function.iterate_succ_apply']
        by_cases ht : Even t
        · rw [if_pos ht]
          simp only [mkInv1, Equiv.coe_fn_mk, if_pos ((hpar t).2 ht)]
        · rw [if_neg ht]
          simp only [mkInv2, Equiv.coe_fn_mk, if_neg (mt (hpar t).1 ht)]
    
    have horb_eq : ∀ x : α, permOrbit ρ₁.1 x = permOrbit ρ₂.1 x := by
      intro x
      
      have hreach : ∀ (ρ : Equiv.Perm α) (hρ : ρ ∈ evenCyclePerms α) (a b : α),
          b ∈ permOrbit ρ a → (mkInv1 ρ hρ b ∈ permOrbit ρ a ∧ mkInv2 ρ hρ b ∈ permOrbit ρ a) := by
        intro ρ hρ a b hb
        have hstep : ∀ y, ρ y ∈ permOrbit ρ a ↔ y ∈ permOrbit ρ a := by
          intro y
          rw [zz06, zz06]
          constructor
          · rintro ⟨t, ht⟩
            have hpos : 0 < Function.minimalPeriod ρ a :=
              Function.minimalPeriod_pos_of_mem_periodicPts (zz01 ρ a)
            cases t with
            | zero =>
              refine ⟨Function.minimalPeriod ρ a - 1, ?_⟩
              apply ρ.injective
              rw [← Function.iterate_succ_apply' ρ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos,
                Function.iterate_minimalPeriod]
              exact ht
            | succ t => exact ⟨t, ρ.injective (by rw [← Function.iterate_succ_apply' ρ]; exact ht)⟩
          · rintro ⟨t, rfl⟩; exact ⟨t + 1, by rw [Function.iterate_succ_apply']⟩
        have hinv_mem : ρ⁻¹ b ∈ permOrbit ρ a := (hstep (ρ⁻¹ b)).1 (by simpa using hb)
        constructor
        · simp only [mkInv1, Equiv.coe_fn_mk]; split_ifs
          · exact (hstep b).2 hb
          · exact hinv_mem
        · simp only [mkInv2, Equiv.coe_fn_mk]; split_ifs
          · exact hinv_mem
          · exact (hstep b).2 hb
      have hsub : ∀ (ρa ρb : {ρ // ρ ∈ evenCyclePerms α}),
          mkInv1 ρa.1 ρa.2 = mkInv1 ρb.1 ρb.2 → mkInv2 ρa.1 ρa.2 = mkInv2 ρb.1 ρb.2 →
          ∀ y, permOrbit ρa.1 y ⊆ permOrbit ρb.1 y := by
        intro ρa ρb h1' h2' y z hz
        have hz' : z ∈ permOrbit ρa.1 (minElt ρa.1 y) := by
          rw [zz0n (hminByIdx_mem (permOrbit ρa.1 y) ⟨y, zz00 ρa.1 y⟩)]; exact hz
        have hmin_in_b : minElt ρa.1 y ∈ permOrbit ρb.1 y → z ∈ permOrbit ρb.1 y := by
          intro hm
          obtain ⟨t, rfl⟩ := (zz06 ρa.1 (minElt ρa.1 y) z).1 hz'
          rw [← hwalk ρa.1 ρa.2 y t, h1', h2']
          clear hz hz'
          induction t with
          | zero => exact hm
          | succ t ih =>
            rw [altWalk]
            split_ifs
            · exact (hreach ρb.1 ρb.2 y _ ih).1
            · exact (hreach ρb.1 ρb.2 y _ ih).2

        have hy_in_orb : ∀ (a : α) (t : ℕ),
            altWalk (mkInv1 ρb.1 ρb.2) (mkInv2 ρb.1 ρb.2) a t ∈ permOrbit ρb.1 a := by
          intro a t
          induction t with
          | zero => exact zz00 ρb.1 a
          | succ t ih =>
            rw [altWalk]
            split_ifs
            · exact (hreach ρb.1 ρb.2 a _ ih).1
            · exact (hreach ρb.1 ρb.2 a _ ih).2
        have hm_in_b : minElt ρa.1 y ∈ permOrbit ρb.1 y := by

          have hy_eq : y = altWalk (mkInv1 ρb.1 ρb.2) (mkInv2 ρb.1 ρb.2)
              (minElt ρa.1 y) (distElt ρa.1 y) := by
            rw [← h1', ← h2', hwalk ρa.1 ρa.2 y, hdist_spec]
          have hmem : y ∈ permOrbit ρb.1 (minElt ρa.1 y) := by
            have := hy_in_orb (minElt ρa.1 y) (distElt ρa.1 y)
            rwa [← hy_eq] at this
          rw [zz0n hmem]
          exact zz00 ρb.1 (minElt ρa.1 y)
        exact hmin_in_b hm_in_b
      exact Finset.Subset.antisymm (hsub ρ₁ ρ₂ h1 h2 x) (hsub ρ₂ ρ₁ h1.symm h2.symm x)
    apply Subtype.ext; refine Equiv.Perm.ext fun x => ?_
    have hmin_eq : minElt ρ₁.1 x = minElt ρ₂.1 x :=
      hminByIdx_eq ⟨x, zz00 ρ₁.1 x⟩ ⟨x, zz00 ρ₂.1 x⟩ (horb_eq x)
    have hwalk_eq : ∀ t : ℕ, ρ₁.1^[t] (minElt ρ₁.1 x) = ρ₂.1^[t] (minElt ρ₂.1 x) := fun t => by
      rw [← hwalk ρ₁.1 ρ₁.2 x t, ← hwalk ρ₂.1 ρ₂.2 x t, h1, h2, hmin_eq]
    have hx1 := hdist_spec ρ₁.1 x
    have hnext := hwalk_eq (distElt ρ₁.1 x + 1)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx1,
      ← hwalk_eq (distElt ρ₁.1 x), hx1] at hnext
    exact hnext
  · 
    rintro ⟨ι₁, ι₂⟩ hmem
    rcases Finset.mem_product.1 hmem with ⟨h₁, h₂⟩
    rcases (Finset.mem_filter.1 h₁).2 with ⟨hsq₁, hfpf₁⟩
    rcases (Finset.mem_filter.1 h₂).2 with ⟨hsq₂, hfpf₂⟩
    let σ := ι₂ * ι₁
    
    let comp (x : α) : Finset α :=
      (Finset.range (2 * Function.minimalPeriod σ x)).image (altWalk ι₁ ι₂ x)
    have hcomp_self : ∀ x, x ∈ comp x := fun x => by
      have hpos : 0 < Function.minimalPeriod σ x :=
        Function.minimalPeriod_pos_of_mem_periodicPts (zz01 σ x)
      exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩
    have hcomp_iff : ∀ x y, y ∈ comp x ↔ ∃ t : ℕ, altWalk ι₁ ι₂ x t = y := by
      intro x y
      constructor
      · intro hy; obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hy; exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩
        let L := Function.minimalPeriod σ x
        have hL : 0 < L :=
          Function.minimalPeriod_pos_of_mem_periodicPts (zz01 σ x)
        rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, zz0e]
          refine Finset.mem_image.2 ⟨2 * (k % L), Finset.mem_range.2 (by
            have := Nat.mod_lt k hL; omega), ?_⟩
          rw [zz0e, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
          exact Function.iterate_mod_minimalPeriod_eq
        · rw [hk, altWalk_odd]
          refine Finset.mem_image.2 ⟨2 * (k % L) + 1, Finset.mem_range.2 (by
            have := Nat.mod_lt k hL; omega), ?_⟩
          rw [altWalk_odd, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
          congr 1; exact Function.iterate_mod_minimalPeriod_eq
    have hcomp_closed : ∀ x y, y ∈ comp x → ι₁ y ∈ comp x ∧ ι₂ y ∈ comp x := by
      intro x y hy
      obtain ⟨t, rfl⟩ := (hcomp_iff x y).1 hy
      have hinv₁ : ∀ z, ι₁ (ι₁ z) = z := fun z => by
        have := Equiv.Perm.congr_fun hsq₁ z; simpa using this
      have hinv₂ : ∀ z, ι₂ (ι₂ z) = z := fun z => by
        have := Equiv.Perm.congr_fun hsq₂ z; simpa using this
      rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul]
        constructor
        · exact (hcomp_iff x _).2 ⟨2 * k + 1, by rw [altWalk_odd, zz0e]⟩
        · 
          let L := Function.minimalPeriod σ x
          have hL : 0 < L :=
            Function.minimalPeriod_pos_of_mem_periodicPts (zz01 σ x)
          have hσL : (σ ^ L) x = x := by rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
          refine (hcomp_iff x _).2 ⟨2 * ((k + L - 1) % L) + 1, ?_⟩
          rw [altWalk_odd, zz0e, Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq,
            ← Equiv.Perm.coe_pow]
          apply ι₂.injective
          rw [hinv₂]
          change (σ * σ ^ (k + L - 1)) x = (σ ^ k) x
          rw [← pow_succ', show k + L - 1 + 1 = k + L by omega, pow_add,
            Equiv.Perm.coe_mul, Function.comp_apply, hσL]
      · rw [hk]
        constructor
        · refine (hcomp_iff x _).2 ⟨2 * k, ?_⟩
          rw [altWalk_odd, zz0e, hinv₁]
        · refine (hcomp_iff x _).2 ⟨2 * (k + 1), ?_⟩
          rw [altWalk_odd, zz0e, pow_succ']; rfl
    have hcomp_eq : ∀ x y, y ∈ comp x → comp y = comp x := by
      intro x y hy
      have hsub : ∀ a b, b ∈ comp a → comp b ⊆ comp a := by
        intro a b hb z hz
        obtain ⟨t, rfl⟩ := (hcomp_iff b z).1 hz
        clear hz
        induction t with
        | zero => exact hb
        | succ t ih =>
          rw [altWalk]; split_ifs
          · exact (hcomp_closed a _ ih).1
          · exact (hcomp_closed a _ ih).2
      have hsymm : x ∈ comp y := by
        obtain ⟨t, rfl⟩ := (hcomp_iff x y).1 hy
        clear hy
        have hinv₁ : ∀ z, ι₁ (ι₁ z) = z := fun z => by
          have := Equiv.Perm.congr_fun hsq₁ z; simpa using this
        have hinv₂ : ∀ z, ι₂ (ι₂ z) = z := fun z => by
          have := Equiv.Perm.congr_fun hsq₂ z; simpa using this
        induction t with
        | zero => exact hcomp_self x
        | succ t ih =>
          rw [altWalk]
          split_ifs
          · have h1 : altWalk ι₁ ι₂ x t ∈ comp (ι₁ (altWalk ι₁ ι₂ x t)) := by
              have := (hcomp_closed _ _ (hcomp_self (ι₁ (altWalk ι₁ ι₂ x t)))).1
              rwa [hinv₁] at this
            exact hsub _ _ h1 ih
          · have h2 : altWalk ι₁ ι₂ x t ∈ comp (ι₂ (altWalk ι₁ ι₂ x t)) := by
              have := (hcomp_closed _ _ (hcomp_self (ι₂ (altWalk ι₁ ι₂ x t)))).2
              rwa [hinv₂] at this
            exact hsub _ _ h2 ih
      exact Finset.Subset.antisymm (hsub x y hy) (hsub y x hsymm)
    
    let minComp (x : α) : α := minByIdx (comp x) ⟨x, hcomp_self x⟩
    have hminComp_inv : ∀ x, minComp (ι₁ x) = minComp x ∧ minComp (ι₂ x) = minComp x := fun x =>
      ⟨hminByIdx_eq ⟨ι₁ x, hcomp_self (ι₁ x)⟩ ⟨x, hcomp_self x⟩
          (hcomp_eq x (ι₁ x) (hcomp_closed x x (hcomp_self x)).1),
       hminByIdx_eq ⟨ι₂ x, hcomp_self (ι₂ x)⟩ ⟨x, hcomp_self x⟩
          (hcomp_eq x (ι₂ x) (hcomp_closed x x (hcomp_self x)).2)⟩
    let isEvenPos (x : α) : Prop := ∃ k : ℕ, (σ ^ k) (minComp x) = x
    have hisEven_ι₁ : ∀ x, isEvenPos (ι₁ x) ↔ ¬ isEvenPos x := by
      intro x
      have hinv₁ : ∀ z, ι₁ (ι₁ z) = z := fun z => by
        have := Equiv.Perm.congr_fun hsq₁ z; simpa using this
      simp only [isEvenPos, (hminComp_inv x).1]
      constructor
      · rintro ⟨j, hj⟩ ⟨k, hk⟩
        exact zz0o h₁ h₂ (minComp x) j k (hj.trans (congrArg ι₁ hk.symm))
      · intro hnot
        have hx : x ∈ comp (minComp x) := by
          rw [hcomp_eq x (minComp x) (hminByIdx_mem (comp x) ⟨x, hcomp_self x⟩)]; exact hcomp_self x
        obtain ⟨t, ht⟩ := (hcomp_iff (minComp x) x).1 hx
        rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, zz0e] at ht
          exact (hnot ⟨k, ht⟩).elim
        · rw [hk, altWalk_odd] at ht
          exact ⟨k, by have h := congrArg ι₁ ht; rwa [hinv₁] at h⟩
    have hisEven_ι₂ : ∀ x, isEvenPos (ι₂ x) ↔ ¬ isEvenPos x := by
      intro x
      have hinv₂ : ∀ z, ι₂ (ι₂ z) = z := fun z => by
        have := Equiv.Perm.congr_fun hsq₂ z; simpa using this
      have hinv₁ : ∀ z, ι₁ (ι₁ z) = z := fun z => by
        have := Equiv.Perm.congr_fun hsq₁ z; simpa using this
      simp only [isEvenPos, (hminComp_inv x).2]
      constructor
      · rintro ⟨j, hj⟩ ⟨k, hk⟩
        
        let L := Function.minimalPeriod σ (minComp x)
        have hL : 0 < L :=
          Function.minimalPeriod_pos_of_mem_periodicPts (zz01 σ _)
        have hσL : (σ ^ L) (minComp x) = minComp x := by
          rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
        have h1 : (σ ^ (j + L)) (minComp x) = ι₂ x := by
          rw [pow_add, Equiv.Perm.coe_mul, Function.comp_apply, hσL, hj]
        have h2 : ι₂ (ι₂ x) = ι₁ ((σ ^ (j + L - 1)) (minComp x)) := by
          have hstep : σ ^ (j + L) = σ * σ ^ (j + L - 1) := by
            conv_lhs => rw [show j + L = (j + L - 1) + 1 by omega]
            rw [pow_succ']
          rw [← h1, hstep]
          simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, hinv₂]
        rw [hinv₂] at h2
        exact zz0o h₁ h₂ (minComp x) k (j + L - 1) (hk.trans h2)
      · intro hnot
        have hx : x ∈ comp (minComp x) := by
          rw [hcomp_eq x (minComp x) (hminByIdx_mem (comp x) ⟨x, hcomp_self x⟩)]; exact hcomp_self x
        obtain ⟨t, ht⟩ := (hcomp_iff (minComp x) x).1 hx
        rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, zz0e] at ht
          exact (hnot ⟨k, ht⟩).elim
        · rw [hk, altWalk_odd] at ht
          exact ⟨k + 1, by rw [pow_succ']; simp [σ, ht]⟩
    let ρ : Equiv.Perm α :=
      { toFun := fun x => if isEvenPos x then ι₁ x else ι₂ x
        invFun := fun x => if isEvenPos x then ι₂ x else ι₁ x
        left_inv := fun x => by
          dsimp only
          have hinv₁ : ι₁ (ι₁ x) = x := by
            have := Equiv.Perm.congr_fun hsq₁ x; simpa using this
          have hinv₂ : ι₂ (ι₂ x) = x := by
            have := Equiv.Perm.congr_fun hsq₂ x; simpa using this
          by_cases hx : isEvenPos x
          · rw [if_pos hx, if_neg (fun h => (hisEven_ι₁ x).1 h hx), hinv₁]
          · rw [if_neg hx, if_pos ((hisEven_ι₂ x).2 hx), hinv₂]
        right_inv := fun x => by
          dsimp only
          have hinv₁ : ι₁ (ι₁ x) = x := by
            have := Equiv.Perm.congr_fun hsq₁ x; simpa using this
          have hinv₂ : ι₂ (ι₂ x) = x := by
            have := Equiv.Perm.congr_fun hsq₂ x; simpa using this
          by_cases hx : isEvenPos x
          · rw [if_pos hx, if_neg (fun h => (hisEven_ι₂ x).1 h hx), hinv₂]
          · rw [if_neg hx, if_pos ((hisEven_ι₁ x).2 hx), hinv₁] }
    
    have hρ_walk : ∀ (x : α) (t : ℕ), ρ^[t] (minComp x) = altWalk ι₁ ι₂ (minComp x) t := by
      intro x t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, altWalk]
        rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, if_pos (even_two_mul k), zz0e]
          have hmc : minComp ((σ ^ k) (minComp x)) = minComp x := by
            have hm : (σ ^ k) (minComp x) ∈ comp (minComp x) :=
              (hcomp_iff _ _).2 ⟨2 * k, zz0e ι₁ ι₂ _ k⟩
            have hmc_eq : comp ((σ ^ k) (minComp x)) = comp x := by
              rw [hcomp_eq _ _ hm, hcomp_eq x (minComp x) (hminByIdx_mem (comp x) ⟨x, hcomp_self x⟩)]
            exact hminByIdx_eq ⟨_, hcomp_self _⟩ ⟨x, hcomp_self x⟩ hmc_eq
          have hev : isEvenPos (((ι₂ * ι₁) ^ k) (minComp x)) := ⟨k, by rw [hmc]⟩
          simp only [ρ, Equiv.coe_fn_mk, if_pos hev]
        · rw [hk, if_neg (by simp), altWalk_odd]
          have hmc : minComp (ι₁ ((σ ^ k) (minComp x))) = minComp x := by
            have hm : ι₁ ((σ ^ k) (minComp x)) ∈ comp (minComp x) :=
              (hcomp_iff _ _).2 ⟨2 * k + 1, altWalk_odd ι₁ ι₂ _ k⟩
            have hmc_eq : comp (ι₁ ((σ ^ k) (minComp x))) = comp x := by
              rw [hcomp_eq _ _ hm, hcomp_eq x (minComp x) (hminByIdx_mem (comp x) ⟨x, hcomp_self x⟩)]
            exact hminByIdx_eq ⟨_, hcomp_self _⟩ ⟨x, hcomp_self x⟩ hmc_eq
          have hnot : ¬ isEvenPos (ι₁ (((ι₂ * ι₁) ^ k) (minComp x))) := by
            rintro ⟨j, hj⟩
            change (σ ^ j) (minComp (ι₁ ((σ ^ k) (minComp x)))) = _ at hj
            rw [hmc] at hj
            exact zz0o h₁ h₂ (minComp x) j k hj
          simp only [ρ, Equiv.coe_fn_mk, if_neg hnot]
    
    have hρ_orb : ∀ x, permOrbit ρ x = comp x := by
      intro x
      have h1 : permOrbit ρ (minComp x) = comp (minComp x) := by
        ext y; rw [zz06, hcomp_iff]
        exact ⟨fun ⟨t, ht⟩ => ⟨t, (hρ_walk x t).symm.trans ht⟩,
          fun ⟨t, ht⟩ => ⟨t, (hρ_walk x t).trans ht⟩⟩
      have hx_in : x ∈ permOrbit ρ (minComp x) := by
        rw [h1, hcomp_eq x (minComp x) (hminByIdx_mem (comp x) ⟨x, hcomp_self x⟩)]; exact hcomp_self x
      rw [zz0n hx_in, h1,
        hcomp_eq x (minComp x) (hminByIdx_mem (comp x) ⟨x, hcomp_self x⟩)]
    have hρ_even : ρ ∈ evenCyclePerms α := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => ?_⟩
      have hmin_eq : minElt ρ x = minComp x :=
        hminByIdx_eq ⟨x, zz00 ρ x⟩ ⟨x, hcomp_self x⟩ (hρ_orb x)
      rw [← zz1c
            (hminByIdx_mem (permOrbit ρ x) ⟨x, zz00 ρ x⟩),
        show minByIdx (permOrbit ρ x) ⟨x, zz00 ρ x⟩ = minComp x from hmin_eq]
      let L := Function.minimalPeriod σ (minComp x)
      have hper : Function.minimalPeriod ρ (minComp x) = 2 * L := by
        have hpos : 0 < Function.minimalPeriod ρ (minComp x) :=
          Function.minimalPeriod_pos_of_mem_periodicPts (zz01 ρ _)
        have hdvd : Function.minimalPeriod ρ (minComp x) ∣ 2 * L :=
          Function.IsPeriodicPt.minimalPeriod_dvd (show ρ^[2 * L] (minComp x) = minComp x by
            rw [hρ_walk, zz0e, Equiv.Perm.coe_pow]
            exact Function.iterate_minimalPeriod)
        have hge : 2 * L ≤ Function.minimalPeriod ρ (minComp x) := by
          set p := Function.minimalPeriod ρ (minComp x)
          have hp_eq : altWalk ι₁ ι₂ (minComp x) p = minComp x := by
            rw [← hρ_walk]; exact Function.iterate_minimalPeriod
          rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk, ← two_mul, zz0e] at hp_eq
            have hk_pos : 0 < k := by omega
            have hdvdL : L ∣ k :=
              Function.IsPeriodicPt.minimalPeriod_dvd (show σ^[k] (minComp x) = minComp x by
                rwa [← Equiv.Perm.coe_pow])
            have hLk := Nat.le_of_dvd hk_pos hdvdL
            omega
          · rw [hk, altWalk_odd] at hp_eq
            exact (zz0o h₁ h₂ (minComp x) 0 k (by simpa using hp_eq.symm)).elim
        exact le_antisymm (Nat.le_of_dvd (by
          have := Function.minimalPeriod_pos_of_mem_periodicPts (zz01 σ (minComp x))
          omega) hdvd) hge
      rw [hper]; exact even_two_mul L
    refine ⟨⟨ρ, hρ_even⟩, Finset.mem_attach _ _, ?_⟩
    have hpar_eq : ∀ x, Even (distElt ρ x) ↔ isEvenPos x := by
      intro x
      have hmin_eq : minElt ρ x = minComp x :=
        hminByIdx_eq ⟨x, zz00 ρ x⟩ ⟨x, hcomp_self x⟩ (hρ_orb x)
      have hx_walk : altWalk ι₁ ι₂ (minComp x) (distElt ρ x) = x := by
        rw [← hρ_walk, ← hmin_eq, hdist_spec]
      constructor
      · rintro ⟨k, hk⟩
        rw [hk, ← two_mul, zz0e] at hx_walk
        exact ⟨k, hx_walk⟩
      · rintro ⟨j, hj⟩
        by_contra hnot
        rcases Nat.not_even_iff_odd.1 hnot with ⟨k, hk⟩
        rw [hk, altWalk_odd] at hx_walk
        exact zz0o h₁ h₂ (minComp x) j k (hj.trans hx_walk.symm)
    apply Prod.ext
    · refine Equiv.Perm.ext fun x => ?_
      simp only [mkInv1, Equiv.coe_fn_mk, ρ, hpar_eq x]
      by_cases hx : isEvenPos x <;> simp [hx]
    · refine Equiv.Perm.ext fun x => ?_
      simp only [mkInv2, Equiv.coe_fn_mk, ρ, hpar_eq x]
      by_cases hx : isEvenPos x <;> simp [hx]
  · 
    rintro ⟨ρ, hρ⟩ _
    let Eset : Finset α := Finset.univ.filter fun x => Even (distElt ρ x)
    have hdisj : Disjoint Eset (Eset.image ρ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx2
      exact (hdist_parity_step ρ hρ y).1 (Finset.mem_filter.1 hx1).2 (Finset.mem_filter.1 hy).2
    have hunion : Eset ∪ Eset.image ρ = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      by_cases hx : Even (distElt ρ x)
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
      · refine Or.inr ⟨ρ⁻¹ x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        by_contra hnot
        exact hx ((hdist_parity_step ρ hρ (ρ⁻¹ x)).2 hnot |> fun h => by simpa using h)
    have hE_card : Eset.card = M := by
      have h1 := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ ρ.injective,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    let eE : Fin M ≃ Eset := (Fintype.equivFinOfCardEq (by simp [hE_card])).symm
    let π₁Fun : Fin M × Fin 2 → α := fun p => if p.2 = 0 then (eE p.1).1 else ρ (eE p.1).1
    have hπ₁_inj : Function.Injective π₁Fun := by
      rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h
      rcases (show b₁ = 0 ∨ b₁ = 1 by fin_cases b₁ <;> simp) with rfl | rfl <;>
        rcases (show b₂ = 0 ∨ b₂ = 1 by fin_cases b₂ <;> simp) with rfl | rfl
      · exact Prod.ext (eE.injective (Subtype.ext (by simpa [π₁Fun] using h))) rfl
      · have h' : (eE k₁).1 = ρ (eE k₂).1 := by simpa [π₁Fun] using h
        exact (Finset.disjoint_left.1 hdisj (eE k₁).2 (h' ▸ Finset.mem_image_of_mem ρ (eE k₂).2)).elim
      · have h' : ρ (eE k₁).1 = (eE k₂).1 := by simpa [π₁Fun] using h
        exact (Finset.disjoint_left.1 hdisj (eE k₂).2 (h'.symm ▸ Finset.mem_image_of_mem ρ (eE k₁).2)).elim
      · have h' : ρ (eE k₁).1 = ρ (eE k₂).1 := by simpa [π₁Fun] using h
        exact Prod.ext (eE.injective (Subtype.ext (ρ.injective h'))) rfl
    let π₁ : Equiv.Perm α := Equiv.ofBijective π₁Fun (Finite.injective_iff_bijective.1 hπ₁_inj)
    let π₂ : Equiv.Perm α := ρ * π₁
    have hπ₁_real : π₁ * baseInv M * π₁⁻¹ = mkInv1 ρ hρ := by
      rw [mul_inv_eq_iff_eq_mul]
      refine Equiv.Perm.ext fun ⟨k, b⟩ => ?_
      rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
      · have hev : Even (distElt ρ (eE k).1) := (Finset.mem_filter.1 (eE k).2).2
        simp [π₁, π₁Fun, baseInv, mkInv1, hev]
      · have hodd : ¬ Even (distElt ρ (ρ (eE k).1)) :=
          fun h => (hdist_parity_step ρ hρ (eE k).1).1 h (Finset.mem_filter.1 (eE k).2).2
        simp [π₁, π₁Fun, baseInv, mkInv1, hodd]
    have hπ₂_real : π₂ * baseInv M * π₂⁻¹ = mkInv2 ρ hρ := by
      rw [mul_inv_eq_iff_eq_mul]
      refine Equiv.Perm.ext fun ⟨k, b⟩ => ?_
      rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
      · have hodd : ¬ Even (distElt ρ (ρ (eE k).1)) :=
          fun h => (hdist_parity_step ρ hρ (eE k).1).1 h (Finset.mem_filter.1 (eE k).2).2
        simp [π₂, π₁, π₁Fun, baseInv, mkInv2, hodd]
      · have hev : Even (distElt ρ (ρ (ρ (eE k).1))) :=
          (hdist_parity_step ρ hρ (ρ (eE k).1)).2
            (fun h => (hdist_parity_step ρ hρ (eE k).1).1 h (Finset.mem_filter.1 (eE k).2).2)
        simp [π₂, π₁, π₁Fun, baseInv, mkInv2, hev]
    rw [zz0h hskew (hmkInv_mem ρ hρ).1 hπ₁_real,
      zz0h hskew (hmkInv_mem ρ hρ).2 hπ₂_real]
    have hsign_mul : ((Equiv.Perm.sign π₁ : ℤ) : K) * ((Equiv.Perm.sign π₂ : ℤ) : K) =
        ((Equiv.Perm.sign ρ : ℤ) : K) := by
      simp only [π₂, map_mul, Units.val_mul, Int.cast_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π₁) with h | h <;> simp [h]
    have hprod_mul :
        (∏ k : Fin M, A (π₁ (k, 0)) (π₁ (k, 1))) * (∏ k : Fin M, A (π₂ (k, 0)) (π₂ (k, 1))) =
        ∏ x : α, A x (ρ x) := by
      have h1 : (∏ k : Fin M, A (π₁ (k, 0)) (π₁ (k, 1))) = ∏ x ∈ Eset, A x (ρ x) := by
        rw [← Finset.prod_coe_sort Eset]
        exact (Equiv.prod_comp eE (fun x : Eset => A x.1 (ρ x.1)))
      have h2 : (∏ k : Fin M, A (π₂ (k, 0)) (π₂ (k, 1))) = ∏ x ∈ Eset.image ρ, A x (ρ x) := by
        rw [Finset.prod_image (fun a _ b _ h => ρ.injective h), ← Finset.prod_coe_sort Eset]
        exact Equiv.prod_comp eE (fun x : Eset => A (ρ x.1) (ρ (ρ x.1)))
      rw [h1, h2, ← Finset.prod_union hdisj, hunion]
    symm
    calc (((Equiv.Perm.sign π₁ : ℤ) : K) * ∏ k : Fin M, A (π₁ (k, 0)) (π₁ (k, 1))) *
          (((Equiv.Perm.sign π₂ : ℤ) : K) * ∏ k : Fin M, A (π₂ (k, 0)) (π₂ (k, 1)))
        = (((Equiv.Perm.sign π₁ : ℤ) : K) * ((Equiv.Perm.sign π₂ : ℤ) : K)) *
          ((∏ k : Fin M, A (π₁ (k, 0)) (π₁ (k, 1))) * (∏ k : Fin M, A (π₂ (k, 0)) (π₂ (k, 1)))) := by
            ring
      _ = ((Equiv.Perm.sign ρ : ℤ) : K) * ∏ x : α, A x (ρ x) := by rw [hsign_mul, hprod_mul]

lemma zz1a {s : ℕ} {a β : BinarySpace s} (hba : dot2 β a = 1) :
    (∀ x, WMat a β x x = 0) ∧ (∀ x y, WMat a β y x = -WMat a β x y) := by
  have ha : a ≠ 0 := by intro h; subst h; simp [dot2_zero_right] at hba
  constructor
  · intro x
    have hne : x ≠ x + a := fun h => ha (by simpa using h.symm)
    simp [WMat, hne]
  · intro x y
    by_cases h : y = x + a
    · subst h
      have hback : x = x + a + a := by rw [add_assoc, zz0r, add_zero]
      simp only [WMat, if_pos hback, ↓reduceIte, zz1m, hba, sign2_add, sign2_one,
        mul_neg_one]
    · have hback : x ≠ y + a := fun h' => h (by rw [h', add_assoc, zz0r, add_zero])
      simp [WMat, h, hback]

lemma pfaffian_J0_eq_pm_one {s : ℕ} (hs : 2 ≤ s)
    (e₀ : Fin (2 ^ (s - 1)) × Fin 2 ≃ BinarySpace s) :
    let J0' := (J0Mat (by omega : 1 ≤ s)).submatrix e₀ e₀
    pfaffian J0' = 1 ∨ pfaffian J0' = -1 := by
  intro J0'
  have halt := zz1a (zz1f (by omega : 1 ≤ s))
  have hskew' : ∀ x y, J0' y x = -J0' x y := fun x y => halt.2 (e₀ x) (e₀ y)
  rw [zz0w hskew']
  
  let ι₀ : Equiv.Perm (Fin (2 ^ (s - 1)) × Fin 2) :=
    e₀.symm.permCongr (Equiv.addRight (eLast (by omega : 1 ≤ s)))
  have hι₀_apply : ∀ x, e₀ (ι₀ x) = e₀ x + eLast (by omega : 1 ≤ s) := fun x => by
    simp [ι₀]
  have heLast_ne : eLast (by omega : 1 ≤ s) ≠ 0 := by
    intro h
    have := congrFun h ⟨s - 1, by omega⟩
    simp [eLast] at this
  have hι₀_mem : ι₀ ∈ fpfInvolutions (Fin (2 ^ (s - 1)) × Fin 2) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun x hx => ?_⟩
    · refine Equiv.Perm.ext fun x => e₀.injective ?_
      simp [hι₀_apply, add_assoc, zz0r]
    · have := hι₀_apply x
      rw [hx] at this
      exact heLast_ne (by simpa using this.symm)
  rw [Finset.sum_eq_single ι₀]
  · obtain ⟨π, hπ⟩ := zz07 hι₀_mem
    rw [zz0h hskew' hι₀_mem hπ]
    have hprod_pm : ∀ k : Fin (2 ^ (s - 1)), J0' (π (k, 0)) (π (k, 1)) = 1 ∨
        J0' (π (k, 0)) (π (k, 1)) = -1 := fun k => by
      have hstep : ι₀ (π (k, 0)) = π (k, 1) := by
        rw [← hπ]; simp [baseInv]
      have heq : e₀ (π (k, 1)) = e₀ (π (k, 0)) + eLast (by omega : 1 ≤ s) := by
        rw [← hstep, hι₀_apply]
      simp only [J0', Matrix.submatrix_apply, J0Mat, WMat, if_pos heq]
      exact zz0l _
    have hall : (∏ k : Fin (2 ^ (s - 1)), J0' (π (k, 0)) (π (k, 1))) = 1 ∨
        (∏ k : Fin (2 ^ (s - 1)), J0' (π (k, 0)) (π (k, 1))) = -1 := by
      have hgen : ∀ S : Finset (Fin (2 ^ (s - 1))),
          (∏ k ∈ S, J0' (π (k, 0)) (π (k, 1))) = 1 ∨
          (∏ k ∈ S, J0' (π (k, 0)) (π (k, 1))) = -1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => left; simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha]
          rcases hprod_pm a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
      exact hgen Finset.univ
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
      rcases hall with h2 | h2 <;> simp [h1, h2]
  · intro ι hι hne
    obtain ⟨π, hπ⟩ := zz07 hι
    rw [zz0h hskew' hι hπ]
    
    have hex : ∃ k : Fin (2 ^ (s - 1)), e₀ (π (k, 1)) ≠ e₀ (π (k, 0)) + eLast (by omega : 1 ≤ s) := by
      by_contra hall; push Not at hall
      apply hne
      refine Equiv.Perm.ext fun x => ?_
      obtain ⟨⟨k, b⟩, rfl⟩ := π.surjective x
      apply e₀.injective
      have h1 : ι (π (k, 0)) = π (k, 1) := by rw [← hπ]; simp [baseInv]
      have h2 : ι (π (k, 1)) = π (k, 0) := by rw [← hπ]; simp [baseInv]
      rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
      · rw [h1, hι₀_apply, hall k]
      · rw [h2, hι₀_apply, hall k, add_assoc, zz0r, add_zero]
    obtain ⟨k₀, hk₀⟩ := hex
    have hz : J0' (π (k₀, 0)) (π (k₀, 1)) = 0 := by
      simp [J0', Matrix.submatrix_apply, J0Mat, WMat, hk₀]
    rw [Finset.prod_eq_zero (Finset.mem_univ k₀) hz, mul_zero]
  · intro h; exact (h hι₀_mem).elim

lemma zz0v {s : ℕ} (hs : 2 ≤ s)
    (d : Fin (2 ^ (s - 1)) → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    (e₀ : Fin (2 ^ (s - 1)) × Fin 2 ≃ BinarySpace s)
    (hne : (pfaffian (Matrix.submatrix ((J0Mat (by omega : 1 ≤ s)).map
      (algebraMap ℚ (SqFreeRing (Fin (2 ^ (s - 1))))) +
      ∑ i : Fin (2 ^ (s - 1)),
        SqFreeRing.var i • (JMat d hd i).map
          (algebraMap ℚ (SqFreeRing (Fin (2 ^ (s - 1)))))) e₀ e₀)).coeff Finset.univ ≠ 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ BinarySpace s, ∀ i, e (i, 0) + e (i, 1) = d i := by
  let M := 2 ^ (s - 1)
  let A : Matrix (Fin M × Fin 2) (Fin M × Fin 2) (SqFreeRing (Fin M)) :=
    Matrix.submatrix ((J0Mat (by omega : 1 ≤ s)).map (algebraMap ℚ (SqFreeRing (Fin M))) +
      ∑ i : Fin M, SqFreeRing.var i • (JMat d hd i).map (algebraMap ℚ (SqFreeRing (Fin M)))) e₀ e₀
  change (pfaffian A).coeff Finset.univ ≠ 0 at hne
  rw [pfaffian, SqFreeRing.smul_coeff, SqFreeRing.sum_coeff] at hne
  have hsum_ne : (∑ π : Equiv.Perm (Fin M × Fin 2),
      (((Equiv.Perm.sign π : ℤ) : SqFreeRing (Fin M)) *
        ∏ k : Fin M, A (π (k, 0)) (π (k, 1))).coeff Finset.univ) ≠ 0 :=
    fun h => hne (by rw [h, mul_zero])
  obtain ⟨π, _, hπ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  
  have hprod_ne : (∏ k : Fin M, A (π (k, 0)) (π (k, 1))).coeff Finset.univ ≠ 0 := by
    intro h0
    apply hπ_ne
    have hsign_c : ((Equiv.Perm.sign π : ℤ) : SqFreeRing (Fin M)) =
        algebraMap ℚ (SqFreeRing (Fin M)) ((Equiv.Perm.sign π : ℤ) : ℚ) := by simp
    rw [hsign_c, ← Algebra.smul_def, SqFreeRing.smul_coeff, h0, mul_zero]
  
  let term (k : Fin M) (o : Option (Fin M)) : SqFreeRing (Fin M) :=
    match o with
    | none => algebraMap ℚ _ (J0Mat (by omega : 1 ≤ s) (e₀ (π (k, 0))) (e₀ (π (k, 1))))
    | some i => SqFreeRing.var i * algebraMap ℚ _ (JMat d hd i (e₀ (π (k, 0))) (e₀ (π (k, 1))))
  have hA_eq : ∀ k : Fin M, A (π (k, 0)) (π (k, 1)) = ∑ o : Option (Fin M), term k o := by
    intro k
    rw [Fintype.sum_option]
    simp only [A, Matrix.submatrix_apply, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, term]
  simp_rw [hA_eq, Fintype.prod_sum, SqFreeRing.sum_coeff] at hprod_ne
  obtain ⟨f, _, hf_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod_ne
  
  have hall_some : ∀ k : Fin M, ∃ i : Fin M, f k = some i := by
    intro k
    cases hfk : f k with
    | some i => exact ⟨i, rfl⟩
    | none =>
      exfalso
      apply hf_ne
      
      have hdeg : ∀ (S : Finset (Fin M)) (T : Finset (Fin M)),
          (∀ j ∈ S, f j = none → T.card < 0) ∨ True := fun _ _ => Or.inr trivial
      
      have hbound : ∀ (U : Finset (Fin M)) (T : Finset (Fin M)),
          (U.filter fun j => (f j).isSome).card < T.card →
          (∏ j ∈ U, term j (f j)).coeff T = 0 := by
        intro U
        induction U using Finset.induction_on with
        | empty =>
          intro T hT
          have hTne : T ≠ ∅ := (Finset.card_pos.1 (by simpa using hT)).ne_empty
          simp [hTne]
        | insert a U ha ih =>
          intro T hT
          rw [Finset.prod_insert ha, SqFreeRing.mul_coeff]
          refine Finset.sum_eq_zero fun V hV => ?_
          have hVS : V ⊆ T := Finset.mem_powerset.1 hV
          cases hfa : f a with
          | none =>
            have hfilt : ((insert a U).filter fun j => (f j).isSome) = U.filter fun j => (f j).isSome := by
              rw [Finset.filter_insert, if_neg (by simp [hfa])]
            rw [hfilt] at hT
            by_cases hV0 : V = ∅
            · subst hV0
              rw [Finset.sdiff_empty, ih T hT, mul_zero]
            · simp [term, SqFreeRing.zz1q, hV0]
          | some i =>
            have hfilt : ((insert a U).filter fun j => (f j).isSome).card =
                (U.filter fun j => (f j).isSome).card + 1 := by
              rw [Finset.filter_insert, if_pos (by simp [hfa]), Finset.card_insert_of_notMem
                (by simp [ha])]
            rw [hfilt] at hT
            by_cases hVi : V = {i}
            · subst hVi
              have hcard : (T \ {i}).card = T.card - 1 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.2 hVS, Finset.card_singleton]
              rw [ih (T \ {i}) (by omega), mul_zero]
            · have hz : (term a (some i)).coeff V = 0 := by
                simp only [term, mul_comm (SqFreeRing.var i), ← Algebra.smul_def,
                  SqFreeRing.smul_coeff, SqFreeRing.var_coeff, if_neg hVi, mul_zero]
              rw [hz, zero_mul]
      apply hbound Finset.univ Finset.univ
      have hlt : (Finset.univ.filter fun j => (f j).isSome) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.2 fun h => by
          have : k ∈ Finset.univ.filter fun j => (f j).isSome := by rw [h]; exact Finset.mem_univ k
          simp [hfk] at this
      exact Finset.card_lt_card hlt
  choose σ hσ using hall_some
  
  have hσ_inj : Function.Injective σ := by
    intro k₁ k₂ hσeq
    by_contra hne_k
    apply hf_ne
    have hvar_zero : SqFreeRing.var (σ k₁) * SqFreeRing.var (σ k₂) = 0 := by
      rw [hσeq, SqFreeRing.var, SqFreeRing.mon_mul_mon, if_neg (by simp)]
    have hprod_zero : ∏ k : Fin M, term k (f k) = 0 := by
      have h1 : (∏ k : Fin M, term k (f k)) =
          (term k₁ (f k₁) * term k₂ (f k₂)) *
            ∏ k ∈ (Finset.univ.erase k₁).erase k₂, term k (f k) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hne_k, Finset.mem_univ k₂⟩),
          mul_assoc]
      rw [h1, hσ k₁, hσ k₂]
      have hpair : term k₁ (some (σ k₁)) * term k₂ (some (σ k₂)) = 0 := by
        simp only [term]
        rw [mul_mul_mul_comm, hvar_zero, zero_mul]
      rw [hpair, zero_mul]
    rw [hprod_zero, SqFreeRing.zero_coeff]
  let σEquiv : Equiv.Perm (Fin M) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ_inj)
  
  have hJ_ne : ∀ k : Fin M, JMat d hd (σ k) (e₀ (π (k, 0))) (e₀ (π (k, 1))) ≠ 0 := by
    intro k h0
    apply hf_ne
    have htk : term k (f k) = 0 := by rw [hσ k]; simp [term, h0]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) htk, SqFreeRing.zero_coeff]
  
  let e : Fin M × Fin 2 ≃ BinarySpace s :=
    (Equiv.prodCongr σEquiv.symm (Equiv.refl (Fin 2))).trans (π.trans e₀)
  refine ⟨e, fun i => ?_⟩
  have hne_i := hJ_ne (σEquiv.symm i)
  have hσ_symm : σ (σEquiv.symm i) = i := σEquiv.apply_symm_apply i
  rw [hσ_symm] at hne_i
  simp only [JMat, WMat] at hne_i
  have heq : e₀ (π (σEquiv.symm i, 1)) = e₀ (π (σEquiv.symm i, 0)) + d i := by
    by_contra hnot; exact hne_i (if_neg hnot)
  simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  rw [heq, ← add_assoc, zz0r, zero_add]

end Pfaffian

end OMA.BGS
