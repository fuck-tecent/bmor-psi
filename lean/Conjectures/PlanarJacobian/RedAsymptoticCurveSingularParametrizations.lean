import Mathlib
import Conjectures.PlanarJacobian.RedAsymptoticCurveSingularParametrizations.AbhyankarMoh

private lemma asymCurve_bind₁_bind₁ (F G : Fin 2 → AsymCurve.A) (P : AsymCurve.A) :
    MvPolynomial.bind₁ F (MvPolynomial.bind₁ G P) =
      MvPolynomial.bind₁ (fun j => MvPolynomial.bind₁ F (G j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private lemma asymCurve_prime_X1 : Prime (MvPolynomial.X 1 : AsymCurve.A) := by
  have hpx : Prime (Polynomial.X : Polynomial (Polynomial ℂ)) := Polynomial.prime_X
  have hfrom : AsymCurve.fromPolyY Polynomial.X = (MvPolynomial.X 1 : AsymCurve.A) := by
    simp [AsymCurve.fromPolyY]
  rw [← hfrom]
  have heq : Prime (AsymCurve.fromPolyY Polynomial.X) ↔
      Prime (Polynomial.X : Polynomial (Polynomial ℂ)) := by
    constructor
    · intro h
      refine ⟨fun h0 => h.1 (by rw [h0, map_zero]), fun hu => h.2.1 (hu.map AsymCurve.fromPolyY), ?_⟩
      intro a b hab
      have h1 : AsymCurve.fromPolyY Polynomial.X ∣
          AsymCurve.fromPolyY a * AsymCurve.fromPolyY b := by
        rw [← map_mul]; exact map_dvd AsymCurve.fromPolyY hab
      rcases h.2.2 _ _ h1 with ⟨c, hc⟩ | ⟨c, hc⟩
      · left
        refine ⟨AsymCurve.toPolyY c, ?_⟩
        have := congrArg AsymCurve.toPolyY hc
        rwa [AsymCurve.toPolyY_fromPolyY, map_mul, AsymCurve.toPolyY_fromPolyY] at this
      · right
        refine ⟨AsymCurve.toPolyY c, ?_⟩
        have := congrArg AsymCurve.toPolyY hc
        rwa [AsymCurve.toPolyY_fromPolyY, map_mul, AsymCurve.toPolyY_fromPolyY] at this
    · intro h
      refine ⟨fun h0 => h.1 (by
          have := congrArg AsymCurve.toPolyY h0
          rwa [AsymCurve.toPolyY_fromPolyY, map_zero] at this),
        fun hu => h.2.1 (by
          have := hu.map AsymCurve.toPolyY
          rwa [AsymCurve.toPolyY_fromPolyY] at this), ?_⟩
      intro a b hab
      have h1 : Polynomial.X ∣ AsymCurve.toPolyY a * AsymCurve.toPolyY b := by
        rw [← map_mul]
        have := map_dvd AsymCurve.toPolyY hab
        rwa [AsymCurve.toPolyY_fromPolyY] at this
      rcases h.2.2 _ _ h1 with ⟨c, hc⟩ | ⟨c, hc⟩
      · left
        refine ⟨AsymCurve.fromPolyY c, ?_⟩
        have := congrArg AsymCurve.fromPolyY hc
        rwa [AsymCurve.fromPolyY_toPolyY, map_mul] at this
      · right
        refine ⟨AsymCurve.fromPolyY c, ?_⟩
        have := congrArg AsymCurve.fromPolyY hc
        rwa [AsymCurve.fromPolyY_toPolyY, map_mul] at this
  exact heq.mpr hpx

theorem Conjectures.PlanarJacobian.RedAsymptoticCurveSingularParametrizations : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let Ev := fun (F : Fin 2 → A) (a : Fin 2 → k) (i : Fin 2) => MvPolynomial.eval a (F i)
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ¬ Inv F →
    let escapes := fun w : Fin 2 → k => ∃ z : ℕ → Fin 2 → k,
      Filter.Tendsto (fun i => ‖z i‖) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun i => Ev F (z i)) Filter.atTop (nhds w)
    ∃ C : Finset A, C.Nonempty ∧
      (∀ w, (escapes w ↔ ∃ H ∈ C, MvPolynomial.eval w H = 0)) ∧
      ∀ H ∈ C, Irreducible H ∧ ∃ f g : Polynomial k,
        0 < f.natDegree ∧ 0 < g.natDegree ∧
        f.natDegree * (F 1).totalDegree = g.natDegree * (F 0).totalDegree ∧
        (∀ w : Fin 2 → k, (MvPolynomial.eval w H = 0 ↔
          ∃ t : k, f.eval t = w 0 ∧ g.eval t = w 1)) ∧
        ∃ w : Fin 2 → k, MvPolynomial.eval w H = 0 ∧
          MvPolynomial.eval w (MvPolynomial.pderiv 0 H) = 0 ∧
          MvPolynomial.eval w (MvPolynomial.pderiv 1 H) = 0) := by
  dsimp only
  intro F hJ hninv
  obtain ⟨F', hdeg0, hdeg1, hM0, hM1, hJ', hninv', hesc_iff⟩ :=
    AsymCurve.linear_change_monicBoth F hJ hninv
  have hF'_vec : ![F' 0, F' 1] = F' := by
    funext i; fin_cases i <;> rfl
  have hninv'_vec : ¬ AsymCurve.Inv ![F' 0, F' 1] := by
    rwa [hF'_vec]
  obtain ⟨C, hC_ne, hescC, hirrC, hpairC⟩ :=
    AsymCurve.escapes_eq_irreducible_finset hM0 hM1 hJ' hninv'_vec
  have hescC_F : ∀ w, AsymCurve.escapes F w ↔ ∃ H ∈ C, MvPolynomial.eval w H = 0 := fun w => by
    rw [← hesc_iff w, ← hF'_vec, hescC w]
  refine ⟨C, hC_ne, hescC_F, fun H hHC => ?_⟩
  have hH_irr : Irreducible H := hirrC H hHC
  obtain ⟨f, g, hf_pos, hg_pos, hdeg_rel, hsurj⟩ :=
    AsymCurve.dicritical_param_of_component hM0 hM1 hJ' hescC hirrC hpairC hHC
  refine ⟨hH_irr, f, g, hf_pos, hg_pos, ?_, hsurj, ?_⟩
  · rw [← hdeg0, ← hdeg1]; exact hdeg_rel
  · by_contra hns
    have hsmooth : ∀ w : AsymCurve.Plane,
        MvPolynomial.eval w H = 0 →
        MvPolynomial.eval w (MvPolynomial.pderiv 0 H) = 0 →
        MvPolynomial.eval w (MvPolynomial.pderiv 1 H) = 0 → False := fun w h0 hx hy =>
      hns ⟨w, h0, hx, hy⟩
    obtain ⟨f₀, g₀, R, hf₀_pos, hg₀_pos, hsurj₀, hR⟩ :=
      AsymCurve.smooth_implies_epimorphism hH_irr hf_pos hg_pos hsurj hsmooth
    obtain ⟨Φ, hΦ_inv, hΦ_line⟩ :=
      AsymCurve.rectify_smooth_curve_to_line hf₀_pos hg₀_pos hsurj₀ hR
    obtain ⟨Ψ, hΦΨ, hΨΦ⟩ := hΦ_inv
    let F'' : Fin 2 → AsymCurve.A := fun i => MvPolynomial.bind₁ F' (Φ i)
    have hJ_Φ : IsUnit (AsymCurve.J (Φ 0) (Φ 1)) := by
      have hJ_X : AsymCurve.J (MvPolynomial.X 0 : AsymCurve.A) (MvPolynomial.X 1) = 1 := by
        simp [AsymCurve.J]
      have h1 : AsymCurve.J (MvPolynomial.bind₁ Φ (Ψ 0)) (MvPolynomial.bind₁ Φ (Ψ 1)) = 1 := by
        rw [congrFun hΦΨ 0, congrFun hΦΨ 1, hJ_X]
      rw [AsymCurve.J_bind₁] at h1
      exact ⟨⟨AsymCurve.J (Φ 0) (Φ 1), MvPolynomial.bind₁ Φ (AsymCurve.J (Ψ 0) (Ψ 1)),
        (mul_comm _ _).trans h1, h1⟩, rfl⟩
    have hJ'' : IsUnit (AsymCurve.J (F'' 0) (F'' 1)) := by
      show IsUnit (AsymCurve.J (MvPolynomial.bind₁ F' (Φ 0)) (MvPolynomial.bind₁ F' (Φ 1)))
      rw [AsymCurve.J_bind₁]
      exact (hJ_Φ.map (MvPolynomial.bind₁ F')).mul hJ'
    have hninv'' : ¬ AsymCurve.Inv F'' := by
      rintro ⟨G'', hF''G'', hG''F''⟩
      apply hninv'
      let G' : Fin 2 → AsymCurve.A := fun i => MvPolynomial.bind₁ Φ (G'' i)
      refine ⟨G', ?_, ?_⟩
      · funext i
        change MvPolynomial.bind₁ F' (MvPolynomial.bind₁ Φ (G'' i)) = MvPolynomial.X i
        rw [asymCurve_bind₁_bind₁]
        exact congrFun hF''G'' i
      · funext i
        have hF'i : MvPolynomial.bind₁ F'' (Ψ i) = F' i := by
          rw [← asymCurve_bind₁_bind₁, congrFun hΦΨ i, MvPolynomial.bind₁_X_right]
        have hG'F'' : (fun j => MvPolynomial.bind₁ G' (F'' j)) = Φ := by
          funext j
          change MvPolynomial.bind₁ (fun k => MvPolynomial.bind₁ Φ (G'' k)) (F'' j) = Φ j
          rw [← asymCurve_bind₁_bind₁, congrFun hG''F'' j, MvPolynomial.bind₁_X_right]
        rw [← hF'i, asymCurve_bind₁_bind₁, hG'F'']
        exact congrFun hΦΨ i
    have hline_esc : ∀ u : AsymCurve.Plane, u 1 = 0 → AsymCurve.escapes F'' u := by
      intro u hu1
      set w : AsymCurve.Plane := AsymCurve.Ev Ψ u
      have hΦw : AsymCurve.Ev Φ w = u := by
        funext i
        change MvPolynomial.eval (AsymCurve.Ev Ψ u) (Φ i) = u i
        rw [← AsymCurve.eval_bind₁_eq, congrFun hΨΦ i, MvPolynomial.eval_X]
      have hwH : MvPolynomial.eval w H = 0 := (hΦ_line w).mpr (by rw [hΦw, hu1])
      have hw_esc : AsymCurve.escapes F' w := by
        rw [← hF'_vec, hescC w]; exact ⟨H, hHC, hwH⟩
      obtain ⟨z, hz_inf, hz_lim⟩ := hw_esc
      refine ⟨z, hz_inf, ?_⟩
      have hcont : Continuous (AsymCurve.Ev Φ) :=
        continuous_pi fun i => AsymCurve.continuous_eval_poly (Φ i)
      have hEv_comp : (fun n => AsymCurve.Ev F'' (z n)) = (fun n => AsymCurve.Ev Φ (AsymCurve.Ev F' (z n))) := by
        funext n i
        change MvPolynomial.eval (z n) (MvPolynomial.bind₁ F' (Φ i)) =
          MvPolynomial.eval (AsymCurve.Ev F' (z n)) (Φ i)
        exact AsymCurve.eval_bind₁_eq F' (Φ i) (z n)
      rw [hEv_comp, ← hΦw]
      exact (hcont.tendsto w).comp hz_lim
    obtain ⟨F''', _, _, hM0''', hM1''', hJ''', hninv''', hesc'''_iff⟩ :=
      AsymCurve.linear_change_monicBoth F'' hJ'' hninv''
    have hF'''_vec : ![F''' 0, F''' 1] = F''' := by
      funext i; fin_cases i <;> rfl
    have hninv'''_vec : ¬ AsymCurve.Inv ![F''' 0, F''' 1] := by
      rwa [hF'''_vec]
    obtain ⟨C''', _, hescC''', hirrC''', hpairC'''⟩ :=
      AsymCurve.escapes_eq_irreducible_finset hM0''' hM1''' hJ''' hninv'''_vec
    have hsub_prod : ∀ u : AsymCurve.Plane,
        MvPolynomial.eval u (MvPolynomial.X 1 : AsymCurve.A) = 0 →
        MvPolynomial.eval u (∏ K ∈ C''', K) = 0 := by
      intro u huX1
      have hu1 : u 1 = 0 := by simpa using huX1
      have hesc_u : AsymCurve.escapes ![F''' 0, F''' 1] u := by
        rw [hF'''_vec, hesc'''_iff u]; exact hline_esc u hu1
      obtain ⟨K, hKC, hKu⟩ := (hescC''' u).mp hesc_u
      rw [map_prod]
      exact Finset.prod_eq_zero hKC hKu
    have hX1_dvd_prod : (MvPolynomial.X 1 : AsymCurve.A) ∣ ∏ K ∈ C''', K :=
      AsymCurve.dvd_of_zero_subset asymCurve_prime_X1.irreducible hsub_prod
    have hprime_prod : ∀ s : Finset AsymCurve.A,
        (MvPolynomial.X 1 : AsymCurve.A) ∣ ∏ K ∈ s, K →
        ∃ K ∈ s, (MvPolynomial.X 1 : AsymCurve.A) ∣ K := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro hdvd; rw [Finset.prod_empty] at hdvd
        exact False.elim (asymCurve_prime_X1.not_unit (isUnit_of_dvd_one hdvd))
      | insert a s ha ih =>
        intro hdvd; rw [Finset.prod_insert ha] at hdvd
        rcases asymCurve_prime_X1.2.2 _ _ hdvd with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨K, hKs, hK⟩ := ih h2
          exact ⟨K, Finset.mem_insert_of_mem hKs, hK⟩
    obtain ⟨K, hKC, hX1_dvd_K⟩ := hprime_prod C''' hX1_dvd_prod
    obtain ⟨q, hKq⟩ := hX1_dvd_K
    have hq_unit : IsUnit q := by
      rcases (hirrC''' K hKC).isUnit_or_isUnit hKq with hu | hu
      · exact False.elim (asymCurve_prime_X1.not_unit hu)
      · exact hu
    obtain ⟨f', g', _, hg'_pos, _, hsurjK⟩ :=
      AsymCurve.dicritical_param_of_component hM0''' hM1''' hJ''' hescC''' hirrC''' hpairC''' hKC
    have hg'_zero : g' = 0 := by
      apply Polynomial.funext
      intro t
      have hKt : MvPolynomial.eval ![f'.eval t, g'.eval t] K = 0 :=
        (hsurjK ![f'.eval t, g'.eval t]).mpr ⟨t, rfl, rfl⟩
      rw [hKq, map_mul, MvPolynomial.eval_X] at hKt
      have hqt_ne : MvPolynomial.eval ![f'.eval t, g'.eval t] q ≠ 0 :=
        (hq_unit.map (MvPolynomial.eval ![f'.eval t, g'.eval t])).ne_zero
      have h0 := (mul_eq_zero.mp hKt).resolve_right hqt_ne
      simpa using h0
    rw [hg'_zero, Polynomial.natDegree_zero] at hg'_pos
    omega
