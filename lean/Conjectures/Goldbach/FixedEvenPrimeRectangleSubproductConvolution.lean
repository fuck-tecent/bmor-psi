import Mathlib

theorem Conjectures.Goldbach.FixedEvenPrimeRectangleSubproductConvolution : (by
  classical
  exact ∀ (k : ℕ) (J : Finset ℕ) (P : ℕ → Fin k → Finset ℕ)
    (S : ℕ → Finset (Fin k)), 2 ≤ k →
    (∀ j ∈ J, ∀ i : Fin k, ∀ p ∈ P j i, p.Prime) →
    (∀ j ∈ J, ∀ l ∈ J, j ≠ l → ∃ i : Fin k, Disjoint (P j i) (P l i)) →
    let I : Finset (Fin k) := Finset.univ
    (∀ j ∈ J, (S j).Nonempty ∧ S j ≠ I) →
    let A := fun (j : ℕ) (U : Finset (Fin k)) (u : ℕ) =>
      ((Fintype.piFinset (fun i : Fin k => if i ∈ U then P j i else {1})).filter
        (fun x => (∏ i : Fin k, x i) = u)).card
    let C := fun j v : ℕ => A j I v
    (∀ j ∈ J, ∀ U : Finset (Fin k), ∀ u : ℕ, A j U u ≤ Nat.factorial U.card) ∧
    (∀ j ∈ J, ∀ v : ℕ, 0 < v →
      C j v = ∑ d ∈ v.divisors, A j (S j) d * A j (I \ S j) (v/d)) ∧
    (∀ v : ℕ, 0 < v → (∑ j ∈ J, C j v) ≤ Nat.factorial k) ∧
    (∀ (X : Finset ℕ) (w b : ℕ → ℂ), (∀ v ∈ X, 0 < v) → (∀ j ∈ J, ‖b j‖ ≤ 1) →
      let f := fun v : ℕ => w v * (∑ j ∈ J, b j * (C j v : ℂ))
      ‖(∑ v ∈ X, f v) - (∑ v ∈ X.filter Squarefree, f v)‖ ≤
        (Nat.factorial k : ℝ) * ∑ v ∈ X.filter (fun v => ¬ Squarefree v), ‖w v‖)) := by
  classical
  intro k J P S _hk hPrime hDisj I _hS A C
  have hperm_bound : ∀ (n : ℕ) (U : Finset (Fin k)) (u : ℕ) (T : Finset (Fin k → ℕ)),
      U.card = n →
      (∀ x ∈ T, (∀ i ∈ U, (x i).Prime) ∧ (∀ i, i ∉ U → x i = 1) ∧ (∏ i : Fin k, x i) = u) →
      T.card ≤ Nat.factorial n := by
    intro n
    induction n with
    | zero =>
      intro U u T hUc hT
      have hUemp : U = ∅ := Finset.card_eq_zero.mp hUc
      have hsub : T ⊆ ({fun _ : Fin k => 1} : Finset (Fin k → ℕ)) := by
        intro x hx
        rw [Finset.mem_singleton]
        funext i
        exact (hT x hx).2.1 i (by rw [hUemp]; simp)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | succ n ih =>
      intro U u T hUc hT
      by_cases hTemp : T = ∅
      · rw [hTemp, Finset.card_empty]; exact Nat.zero_le _
      · rcases Finset.nonempty_iff_ne_empty.mpr hTemp with ⟨x₀, hx₀⟩
        rcases Finset.card_pos.mp (by omega : 0 < U.card) with ⟨i₀, hi₀⟩
        let p : ℕ := x₀ i₀
        have hp_prime : p.Prime := (hT x₀ hx₀).1 i₀ hi₀
        have hp_pos : 0 < p := hp_prime.pos
        have hp_dvd_u : p ∣ u := by
          rw [← (hT x₀ hx₀).2.2]
          exact Finset.dvd_prod_of_mem x₀ (Finset.mem_univ i₀)
        have hcover : T ⊆ U.biUnion (fun i => T.filter (fun x => x i = p)) := by
          intro x hx
          have hp_dvd_prod : p ∣ ∏ i ∈ U, x i := by
            have hprod_eq : ∏ i : Fin k, x i = ∏ i ∈ U, x i := by
              symm
              refine Finset.prod_subset (Finset.subset_univ U) fun i _ hiU => ?_
              exact (hT x hx).2.1 i hiU
            rw [← hprod_eq, (hT x hx).2.2]
            exact hp_dvd_u
          have hdvd_mem : ∀ (W : Finset (Fin k)), p ∣ ∏ i ∈ W, x i → ∃ i ∈ W, p ∣ x i := by
            intro W
            induction W using Finset.induction_on with
            | empty =>
              intro h1
              exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by have := hp_prime.two_le; omega)
            | insert a W ha ihW =>
              intro hmul
              rw [Finset.prod_insert ha] at hmul
              rcases hp_prime.dvd_mul.mp hmul with hpa | hpW
              · exact ⟨a, Finset.mem_insert_self a W, hpa⟩
              · rcases ihW hpW with ⟨i, hiW, hpi⟩
                exact ⟨i, Finset.mem_insert_of_mem hiW, hpi⟩
          rcases hdvd_mem U hp_dvd_prod with ⟨i, hiU, hpxi⟩
          have hxi_eq : x i = p := ((Nat.prime_dvd_prime_iff_eq hp_prime ((hT x hx).1 i hiU)).mp hpxi).symm
          exact Finset.mem_biUnion.mpr ⟨i, hiU, Finset.mem_filter.mpr ⟨hx, hxi_eq⟩⟩
        have hcard_le : T.card ≤ ∑ i ∈ U, (T.filter (fun x => x i = p)).card :=
          le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
        have hslice : ∀ i ∈ U, (T.filter (fun x => x i = p)).card ≤ Nat.factorial n := by
          intro i hiU
          let T' : Finset (Fin k → ℕ) := (T.filter (fun x => x i = p)).image (fun x => Function.update x i 1)
          have hcard_eq : (T.filter (fun x => x i = p)).card = T'.card := by
            symm
            refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
            funext l
            by_cases hli : l = i
            · subst hli
              rw [(Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2]
            · have hl := congrFun heq l
              simpa [Function.update_of_ne hli] using hl
          rw [hcard_eq]
          refine ih (U.erase i) (u / p) T' (by rw [Finset.card_erase_of_mem hiU, hUc]; omega) ?_
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rcases Finset.mem_filter.mp hx with ⟨hxT, hxip⟩
          refine ⟨?_, ?_, ?_⟩
          · intro l hl
            rcases Finset.mem_erase.mp hl with ⟨hli, hlU⟩
            rw [Function.update_of_ne hli]
            exact (hT x hxT).1 l hlU
          · intro l hl
            by_cases hli : l = i
            · subst hli; simp
            · rw [Function.update_of_ne hli]
              have hlnot : l ∉ U := fun h => hl (Finset.mem_erase.mpr ⟨hli, h⟩)
              exact (hT x hxT).2.1 l hlnot
          · have hprod_upd : p * (∏ l : Fin k, Function.update x i 1 l) = u := by
              have h1 : ∏ l : Fin k, Function.update x i 1 l = ∏ l ∈ Finset.univ.erase i, x l := by
                rw [← Finset.mul_prod_erase Finset.univ (Function.update x i 1) (Finset.mem_univ i),
                  Function.update_self, one_mul]
                refine Finset.prod_congr rfl fun l hl =>
                  Function.update_of_ne (Finset.mem_erase.mp hl).1 1 x
              rw [h1, ← hxip, Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
              exact (hT x hxT).2.2
            have h2 : p * (u / p) = u := Nat.mul_div_cancel' hp_dvd_u
            exact Nat.eq_of_mul_eq_mul_left hp_pos (hprod_upd.trans h2.symm)
        have hsum_le : ∑ i ∈ U, (T.filter (fun x => x i = p)).card ≤ U.card * Nat.factorial n := by
          have h1 := Finset.sum_le_sum hslice
          rwa [Finset.sum_const, smul_eq_mul] at h1
        rw [hUc] at hsum_le
        have hfact : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := Nat.factorial_succ n
        omega
  have hpart1 : ∀ j ∈ J, ∀ U : Finset (Fin k), ∀ u : ℕ, A j U u ≤ Nat.factorial U.card := by
    intro j hj U u
    refine hperm_bound U.card U u _ rfl ?_
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxpi, hprod⟩
    refine ⟨?_, ?_, hprod⟩
    · intro i hiU
      have hi := Fintype.mem_piFinset.mp hxpi i
      simp only [hiU, ↓reduceIte] at hi
      exact hPrime j hj i (x i) hi
    · intro i hiU
      have hi := Fintype.mem_piFinset.mp hxpi i
      simp only [hiU, ↓reduceIte, Finset.mem_singleton] at hi
      exact hi
  have hpart2 : ∀ j ∈ J, ∀ v : ℕ, 0 < v →
      C j v = ∑ d ∈ v.divisors, A j (S j) d * A j (I \ S j) (v / d) := by
    intro j hj v hv
    let U := S j
    let U' := I \ S j
    let dom := (Fintype.piFinset (fun i : Fin k => if i ∈ I then P j i else {1})).filter
      (fun x => (∏ i : Fin k, x i) = v)
    let leftSet : ℕ → Finset (Fin k → ℕ) := fun d =>
      (Fintype.piFinset (fun i : Fin k => if i ∈ U then P j i else {1})).filter
        (fun x => (∏ i : Fin k, x i) = d)
    let rightSet : ℕ → Finset (Fin k → ℕ) := fun d =>
      (Fintype.piFinset (fun i : Fin k => if i ∈ U' then P j i else {1})).filter
        (fun x => (∏ i : Fin k, x i) = d)
    let cod := v.divisors.sigma (fun d => leftSet d ×ˢ rightSet (v / d))
    have hcod_card : cod.card = ∑ d ∈ v.divisors, A j (S j) d * A j (I \ S j) (v / d) := by
      dsimp only [cod]
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.card_product]
    change dom.card = ∑ d ∈ v.divisors, A j (S j) d * A j (I \ S j) (v / d)
    rw [← hcod_card]
    have hdisjU : Disjoint U U' := Finset.disjoint_left.2 fun i hi hi' => (Finset.mem_sdiff.mp hi').2 hi
    have hunionU : U ∪ U' = I := Finset.union_sdiff_of_subset (Finset.subset_univ U)
    refine Finset.card_bij
      (fun (x : Fin k → ℕ) _ =>
        (⟨∏ i ∈ U, x i, (fun i => if i ∈ U then x i else 1, fun i => if i ∈ U' then x i else 1)⟩ :
          Σ _d : ℕ, (Fin k → ℕ) × (Fin k → ℕ)))
      ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxpi, hprod⟩
      have hprod_split : (∏ i ∈ U, x i) * (∏ i ∈ U', x i) = v := by
        rw [← Finset.prod_union hdisjU, hunionU]
        exact hprod
      have hd_pos : 0 < ∏ i ∈ U, x i := by
        by_contra h0
        have heq0 : ∏ i ∈ U, x i = 0 := by omega
        rw [heq0, zero_mul] at hprod_split
        omega
      have hd_mem : (∏ i ∈ U, x i) ∈ v.divisors :=
        Nat.mem_divisors.mpr ⟨⟨∏ i ∈ U', x i, hprod_split.symm⟩, Nat.ne_of_gt hv⟩
      have hq_eq : ∏ i ∈ U', x i = v / (∏ i ∈ U, x i) := by
        have h1 : (∏ i ∈ U, x i) * (v / ∏ i ∈ U, x i) = v :=
          Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd_mem)
        exact Nat.eq_of_mul_eq_mul_left hd_pos (hprod_split.trans h1.symm)
      rw [Finset.mem_sigma]
      refine ⟨hd_mem, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
        · by_cases hiU : i ∈ U
          · simp only [hiU, ↓reduceIte]
            have hi := Fintype.mem_piFinset.mp hxpi i
            simpa [I] using hi
          · simp [hiU]
        · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          congr 1; ext i; simp
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
        · by_cases hiU' : i ∈ U'
          · simp only [hiU', ↓reduceIte]
            have hi := Fintype.mem_piFinset.mp hxpi i
            simpa [I] using hi
          · simp [hiU']
        · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          have hfilt : Finset.univ.filter (fun i : Fin k => i ∈ U') = U' := by ext i; simp
          rw [hfilt, hq_eq]
    · intro x₁ _ x₂ _ heq
      have hpair := eq_of_heq (Sigma.mk.inj heq).2
      have h1 := (Prod.mk.inj hpair).1
      have h2 := (Prod.mk.inj hpair).2
      funext i
      by_cases hiU : i ∈ U
      · have h := congrFun h1 i
        simpa [hiU] using h
      · have hiU' : i ∈ U' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩
        have h := congrFun h2 i
        simpa [hiU'] using h
    · rintro ⟨d, ⟨y₁, y₂⟩⟩ hmem
      rcases Finset.mem_sigma.mp hmem with ⟨hdv, hprod_mem⟩
      rcases Finset.mem_product.mp hprod_mem with ⟨hy₁, hy₂⟩
      rcases Finset.mem_filter.mp hy₁ with ⟨hy₁pi, hy₁p⟩
      rcases Finset.mem_filter.mp hy₂ with ⟨hy₂pi, hy₂p⟩
      let x : Fin k → ℕ := fun i => if i ∈ U then y₁ i else y₂ i
      have hx_U : ∏ i ∈ U, x i = d := by
        have h1 : ∏ i ∈ U, x i = ∏ i ∈ U, y₁ i :=
          Finset.prod_congr rfl fun i hi => by dsimp only [x]; simp [hi]
        have h2 : ∏ i ∈ U, y₁ i = ∏ i : Fin k, y₁ i := by
          refine Finset.prod_subset (Finset.subset_univ U) fun i _ hiU => ?_
          have hi := Fintype.mem_piFinset.mp hy₁pi i
          simp only [hiU, ↓reduceIte, Finset.mem_singleton] at hi
          exact hi
        rw [h1, h2, hy₁p]
      have hx_U' : ∏ i ∈ U', x i = v / d := by
        have h1 : ∏ i ∈ U', x i = ∏ i ∈ U', y₂ i :=
          Finset.prod_congr rfl fun i hi => by
            have hiU : i ∉ U := (Finset.mem_sdiff.mp hi).2
            dsimp only [x]; simp [hiU]
        have h2 : ∏ i ∈ U', y₂ i = ∏ i : Fin k, y₂ i := by
          refine Finset.prod_subset (Finset.subset_univ U') fun i _ hiU' => ?_
          have hi := Fintype.mem_piFinset.mp hy₂pi i
          simp only [hiU', ↓reduceIte, Finset.mem_singleton] at hi
          exact hi
        rw [h1, h2, hy₂p]
      refine ⟨x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
        · simp only [I, Finset.mem_univ, ↓reduceIte]
          dsimp only [x]
          by_cases hiU : i ∈ U
          · simp only [hiU, ↓reduceIte]
            have hi := Fintype.mem_piFinset.mp hy₁pi i
            simpa [hiU] using hi
          · simp only [hiU, ↓reduceIte]
            have hiU' : i ∈ U' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩
            have hi := Fintype.mem_piFinset.mp hy₂pi i
            simpa [hiU'] using hi
        · change ∏ i ∈ I, x i = v
          rw [← hunionU, Finset.prod_union hdisjU, hx_U, hx_U']
          exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdv)
      · refine Sigma.ext hx_U (heq_of_eq (Prod.ext ?_ ?_))
        · funext i
          dsimp only [x]
          by_cases hiU : i ∈ U
          · simp [hiU]
          · simp only [hiU, ↓reduceIte]
            have hi := Fintype.mem_piFinset.mp hy₁pi i
            simp only [hiU, ↓reduceIte, Finset.mem_singleton] at hi
            exact hi.symm
        · funext i
          dsimp only [x]
          by_cases hiU' : i ∈ U'
          · have hiU : i ∉ U := (Finset.mem_sdiff.mp hiU').2
            simp [hiU', hiU]
          · simp only [hiU', ↓reduceIte]
            have hi := Fintype.mem_piFinset.mp hy₂pi i
            simp only [hiU', ↓reduceIte, Finset.mem_singleton] at hi
            exact hi.symm
  have hpart3 : ∀ v : ℕ, 0 < v → (∑ j ∈ J, C j v) ≤ Nat.factorial k := by
    intro v _hv
    let F : ℕ → Finset (Fin k → ℕ) := fun j =>
      (Fintype.piFinset (fun i : Fin k => if i ∈ I then P j i else {1})).filter
        (fun x => (∏ i : Fin k, x i) = v)
    have hF_disj : Set.PairwiseDisjoint (J : Set ℕ) F := by
      intro j₁ hj₁ j₂ hj₂ hne
      rcases hDisj j₁ hj₁ j₂ hj₂ hne with ⟨i, hi_disj⟩
      refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
      have h1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx1).1 i
      have h2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx2).1 i
      simp only [I, Finset.mem_univ, ↓reduceIte] at h1 h2
      exact Finset.disjoint_left.mp hi_disj h1 h2
    have hsum_card : ∑ j ∈ J, C j v = (J.biUnion F).card := (Finset.card_biUnion hF_disj).symm
    rw [hsum_card]
    refine hperm_bound k I v (J.biUnion F) (by simp [I]) ?_
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    rcases Finset.mem_filter.mp hxj with ⟨hxpi, hprod⟩
    refine ⟨?_, ?_, hprod⟩
    · intro i _
      have hi := Fintype.mem_piFinset.mp hxpi i
      simp only [I, Finset.mem_univ, ↓reduceIte] at hi
      exact hPrime j hj i (x i) hi
    · intro i hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  intro X w b hX hb f
  have hsplit : (∑ v ∈ X, f v) - (∑ v ∈ X.filter Squarefree, f v) =
      ∑ v ∈ X.filter (fun v => ¬ Squarefree v), f v := by
    have hadd := Finset.sum_filter_add_sum_filter_not X Squarefree f
    rw [← hadd]; ring
  rw [hsplit]
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  have hvX : v ∈ X := (Finset.mem_filter.mp hv).1
  dsimp only [f]
  rw [norm_mul]
  have hsum_bd : ‖∑ j ∈ J, b j * (C j v : ℂ)‖ ≤ (Nat.factorial k : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    have h1 : ∑ j ∈ J, ‖b j * (C j v : ℂ)‖ ≤ ∑ j ∈ J, (C j v : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_mul, Complex.norm_natCast]
      have hbj : ‖b j‖ ≤ 1 := hb j hj
      have hC0 : (0 : ℝ) ≤ (C j v : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : ∑ j ∈ J, (C j v : ℝ) ≤ (Nat.factorial k : ℝ) := by
      exact_mod_cast hpart3 v (hX v hvX)
    exact le_trans h1 h2
  have hw0 : 0 ≤ ‖w v‖ := norm_nonneg _
  nlinarith
