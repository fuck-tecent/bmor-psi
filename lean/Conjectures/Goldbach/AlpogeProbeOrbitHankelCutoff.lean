import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeOrbitHankelCutoff : (by
  classical
  exact
    ∀ N : ℕ,
    let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
    let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
    (∀ d : ℕ, (0 < (Matrix.of fun i j : Fin d => M (i.val+j.val)).det) ↔ d ≤ S.card)) := by
  classical
  intro N S u M d
  let H : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => M (i.val + j.val)
  have hinj : Set.InjOn u (S : Set ℕ) := by
    intro a ha b hb hab
    have haN : 2 * a ≤ N := (Finset.mem_filter.mp ha).2.1
    have hbN : 2 * b ≤ N := (Finset.mem_filter.mp hb).2.1
    by_contra hne
    have hdiff : u b - u a = ((b : ℝ) - a) * ((N : ℝ) - a - b) := by dsimp only [u]; ring
    have h1 : ((b : ℝ) - a) ≠ 0 := fun h => hne (Nat.cast_injective (sub_eq_zero.mp h)).symm
    have h2 : ((N : ℝ) - a - b) ≠ 0 := by
      have : a + b < N := by omega
      have h' : (a : ℝ) + b < N := by exact_mod_cast this
      linarith
    exact (by rw [hdiff]; exact mul_ne_zero h1 h2 : u b - u a ≠ 0) (by linarith)
  constructor
  · intro hdet
    by_contra hlt
    push Not at hlt
    let L : (Fin d → ℝ) →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun c x => ∑ j : Fin d, c j * (u x.1) ^ j.val
        map_add' := fun c1 c2 => by ext x; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by ext x; simp [mul_assoc, Finset.mul_sum] }
    have hfin : Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ (LinearMap.range L) = d := by
      have h := LinearMap.finrank_range_add_finrank_ker L
      rw [Module.finrank_fin_fun] at h
      omega
    have hrange : Module.finrank ℝ (LinearMap.range L) ≤ S.card := by
      calc Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (S → ℝ) := Submodule.finrank_le _
        _ = Fintype.card S := Module.finrank_pi ℝ
        _ = S.card := Fintype.card_coe S
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact lt_irrefl 0 hker_pos
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hLc : ∀ x ∈ S, (∑ j : Fin d, c j * (u x) ^ j.val) = 0 := fun x hx =>
      congrFun (LinearMap.mem_ker.mp hc_mem) ⟨x, hx⟩
    have hHc : H.mulVec c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, Pi.zero_apply]
      calc (∑ j : Fin d, M (i.val + j.val) * c j)
          = ∑ j : Fin d, ∑ x ∈ S, (u x) ^ i.val * (c j * (u x) ^ j.val) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [M]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [pow_add]; ring
        _ = ∑ x ∈ S, (u x) ^ i.val * (∑ j : Fin d, c j * (u x) ^ j.val) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
        _ = 0 := Finset.sum_eq_zero fun x hx => by rw [hLc x hx, mul_zero]
    have hdet0 : H.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hHc⟩
    linarith
  · intro hd_le
    have hpos : H.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · ext i j
        change M (j.val + i.val) = M (i.val + j.val)
        rw [add_comm]
      · intro c hc
        have hquad : star c ⬝ᵥ H.mulVec c = ∑ x ∈ S, (∑ i : Fin d, c i * (u x) ^ i.val) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, H, Matrix.of_apply, star_trivial]
          calc (∑ i : Fin d, c i * ∑ j : Fin d, M (i.val + j.val) * c j)
              = ∑ i : Fin d, ∑ j : Fin d, ∑ x ∈ S, (c i * (u x) ^ i.val) * (c j * (u x) ^ j.val) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp only [M]
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [pow_add]; ring
            _ = ∑ i : Fin d, ∑ x ∈ S, ∑ j : Fin d, (c i * (u x) ^ i.val) * (c j * (u x) ^ j.val) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ x ∈ S, ∑ i : Fin d, ∑ j : Fin d, (c i * (u x) ^ i.val) * (c j * (u x) ^ j.val) :=
                Finset.sum_comm
            _ = ∑ x ∈ S, (∑ i : Fin d, c i * (u x) ^ i.val) ^ 2 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
        rw [hquad]
        let P : Polynomial ℝ := ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.val
        have hP_eval : ∀ r : ℝ, P.eval r = ∑ i : Fin d, c i * r ^ i.val := fun r => by
          change (Polynomial.evalRingHom r) (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.val) = _
          rw [map_sum]
          simp
        have hP_coeff : ∀ k : ℕ, P.coeff k = if hk : k < d then c ⟨k, hk⟩ else 0 := by
          intro k
          have hsum : P.coeff k = ∑ i : Fin d, (Polynomial.C (c i) * Polynomial.X ^ i.val).coeff k := by
            simp [P]
          rw [hsum]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs with hk
          · rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro i _ hne
              have : k ≠ i.val := fun h => hne (Fin.ext h.symm)
              simp [this]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · refine Finset.sum_eq_zero fun i _ => ?_
            have : k ≠ i.val := fun h => hk (h ▸ i.isLt)
            simp [this]
        have hP0 : P ≠ 0 := by
          intro h0
          apply hc
          ext i
          have := congrArg (fun q : Polynomial ℝ => q.coeff i.val) h0
          rw [hP_coeff i.val, Polynomial.coeff_zero] at this
          simp only [i.isLt, ↓reduceDIte] at this
          exact this
        have hP_deg : P.natDegree < d := by
          by_contra hge
          push Not at hge
          have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
          have h0 : P.coeff P.natDegree = 0 := by
            rw [hP_coeff]
            exact dite_eq_right_iff.mpr fun hlt => False.elim (by omega)
          exact hlc h0
        have hex : ∃ x ∈ S, P.eval (u x) ≠ 0 := by
          by_contra hall
          push Not at hall
          have hsub : S.image u ⊆ P.roots.toFinset := by
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
            exact hall a ha
          have hle : S.card ≤ P.natDegree := calc
            S.card = (S.image u).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
            _ ≤ P.natDegree := Polynomial.card_roots' P
          omega
        rcases hex with ⟨x₀, hx₀, hne⟩
        have hpos_x0 : 0 < (∑ i : Fin d, c i * (u x₀) ^ i.val) ^ 2 := by
          rw [← hP_eval]; positivity
        exact lt_of_lt_of_le hpos_x0
          (Finset.single_le_sum (f := fun x => (∑ i : Fin d, c i * (u x) ^ i.val) ^ 2)
            (fun _ _ => sq_nonneg _) hx₀)
    exact hpos.det_pos
