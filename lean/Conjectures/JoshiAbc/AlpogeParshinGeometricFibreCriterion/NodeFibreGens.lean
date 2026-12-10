import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartSpec

namespace ParshinFibre.NodeFibre

open Module

section Hilbert

variable {k W : Type*} [Field k] [CommRing W] [Algebra k W]

theorem pow_mul_mem {n : Ideal W} {a b : ℕ} {x y : W} (hx : x ∈ n ^ a) (hy : y ∈ n ^ b) :
    x * y ∈ n ^ (a + b) := by
  rw [pow_add]; exact Ideal.mul_mem_mul hx hy

/-- One step of the Hilbert function bound for a node: every element of `n ^ (d+1)` is,
modulo `n ^ (d+2)`, a `k`-combination of `v ^ (d+1)` and `u * v ^ d`. -/
theorem node_step (n : Ideal W) (u v : W) (b c : k) (hu : u ∈ n) (hv : v ∈ n)
    (hgen : ∀ x ∈ n, ∃ α β : k,
      x - (algebraMap k W α * u + algebraMap k W β * v) ∈ n ^ 2)
    (hq : u ^ 2 - (algebraMap k W b * (u * v) + algebraMap k W c * v ^ 2) ∈ n ^ 3) :
    ∀ d : ℕ, ∀ x ∈ n ^ (d + 1), ∃ α β : k,
      x - (algebraMap k W α * v ^ (d + 1) + algebraMap k W β * (u * v ^ d)) ∈ n ^ (d + 2) := by
  intro d
  induction d with
  | zero =>
    intro x hx
    obtain ⟨α, β, h⟩ := hgen x (by simpa using hx)
    refine ⟨β, α, ?_⟩
    have e : x - (algebraMap k W β * v ^ (0 + 1) + algebraMap k W α * (u * v ^ 0)) =
        x - (algebraMap k W α * u + algebraMap k W β * v) := by ring
    rw [e]; simpa using h
  | succ d ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      obtain ⟨α, β, hy'⟩ := ih y hy
      obtain ⟨γ, δ, hz'⟩ := hgen z hz
      refine ⟨α * δ + β * γ * c, α * γ + β * δ + β * γ * b, ?_⟩
      set y' := y - (algebraMap k W α * v ^ (d + 1) + algebraMap k W β * (u * v ^ d))
      set z' := z - (algebraMap k W γ * u + algebraMap k W δ * v)
      set e := u ^ 2 - (algebraMap k W b * (u * v) + algebraMap k W c * v ^ 2)
      have key : y * z - (algebraMap k W (α * δ + β * γ * c) * v ^ (d + 1 + 1) +
          algebraMap k W (α * γ + β * δ + β * γ * b) * (u * v ^ (d + 1))) =
          algebraMap k W (β * γ) * (e * v ^ d) +
          (algebraMap k W α * v ^ (d + 1) + algebraMap k W β * (u * v ^ d)) * z' + y' * z := by
        simp only [y', z', e, map_add, map_mul]; ring
      rw [key]
      have hvd : ∀ j, v ^ j ∈ n ^ j := fun j => Ideal.pow_mem_pow hv j
      have h1 : e * v ^ d ∈ n ^ (d + 1 + 2) := by
        have := pow_mul_mem hq (hvd d); rw [show 3 + d = d + 1 + 2 by ring] at this; exact this
      have hA : algebraMap k W α * v ^ (d + 1) + algebraMap k W β * (u * v ^ d) ∈ n ^ (d + 1) := by
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hvd _)) (Ideal.mul_mem_left _ _ ?_)
        have := pow_mul_mem (show u ∈ n ^ 1 by simpa using hu) (hvd d)
        rwa [add_comm] at this
      have h2 := pow_mul_mem hA hz'
      have h3 := pow_mul_mem hy' (show z ∈ n ^ 1 by simpa using hz)
      refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) ?_) ?_
      · rwa [show d + 1 + 2 = d + 1 + 2 by rfl] at h2
      · rwa [show d + 2 + 1 = d + 1 + 2 by ring] at h3
    · rintro x y ⟨α, β, hx⟩ ⟨α', β', hy⟩
      refine ⟨α + α', β + β', ?_⟩
      have e : x + y - (algebraMap k W (α + α') * v ^ (d + 1 + 1) +
          algebraMap k W (β + β') * (u * v ^ (d + 1))) =
          (x - (algebraMap k W α * v ^ (d + 1 + 1) + algebraMap k W β * (u * v ^ (d + 1)))) +
          (y - (algebraMap k W α' * v ^ (d + 1 + 1) + algebraMap k W β' * (u * v ^ (d + 1)))) := by
        simp only [map_add]; ring
      rw [e]; exact Ideal.add_mem _ hx hy

/-- Hilbert function bound at a node: `dim_k W / n^(N+1) ≤ 2N+1`. -/
theorem node_finrank_le (n : Ideal W) (u v : W) (b c : k) (hu : u ∈ n) (hv : v ∈ n)
    (hres : ∀ w : W, ∃ a : k, w - algebraMap k W a ∈ n)
    (hgen : ∀ x ∈ n, ∃ α β : k,
      x - (algebraMap k W α * u + algebraMap k W β * v) ∈ n ^ 2)
    (hq : u ^ 2 - (algebraMap k W b * (u * v) + algebraMap k W c * v ^ 2) ∈ n ^ 3) (N : ℕ) :
    FiniteDimensional k (W ⧸ n ^ (N + 1)) ∧ finrank k (W ⧸ n ^ (N + 1)) ≤ 2 * N + 1 := by
  set mk := Ideal.Quotient.mkₐ k (n ^ (N + 1))
  let bfam : Option (Fin N × Bool) → W ⧸ n ^ (N + 1) := fun o =>
    match o with
    | none => 1
    | some (i, false) => mk (v ^ ((i : ℕ) + 1))
    | some (i, true) => mk (u * v ^ (i : ℕ))
  have step := node_step n u v b c hu hv hgen hq
  have main : ∀ t d, d + t = N + 1 → ∀ x ∈ n ^ d, mk x ∈ Submodule.span k (Set.range bfam) := by
    intro t
    induction t with
    | zero =>
      intro d hd x hx
      have : mk x = 0 := by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; simpa [← hd] using hx
      rw [this]; exact Submodule.zero_mem _
    | succ t ih =>
      intro d hd x hx
      rcases d with _ | e
      · obtain ⟨a, ha⟩ := hres x
        have hx' : mk x = a • (1 : W ⧸ n ^ (N + 1)) + mk (x - algebraMap k W a) := by
          rw [map_sub, Algebra.smul_def, mul_one, AlgHom.commutes]; ring
        rw [hx']
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)) ?_
        exact ih 1 (by omega) _ (by simpa using ha)
      · have he : e < N := by omega
        obtain ⟨α, β, h⟩ := step e x hx
        have hx' : mk x = α • mk (v ^ (e + 1)) + β • mk (u * v ^ e) +
            mk (x - (algebraMap k W α * v ^ (e + 1) + algebraMap k W β * (u * v ^ e))) := by
          simp only [map_sub, map_add, map_mul, AlgHom.commutes, Algebra.smul_def]
          ring
        rw [hx']
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (ih (e + 2) (by omega) _ h)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some (⟨e, he⟩, false), rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some (⟨e, he⟩, true), rfl⟩)
  have hspan : Submodule.span k (Set.range bfam) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (n ^ (N + 1)) y
    exact main (N + 1) 0 (by omega) x (by simp)
  refine ⟨?_, ?_⟩
  · exact ⟨by rw [← hspan]; exact Submodule.fg_span (Set.finite_range bfam)⟩
  · have := finrank_range_le_card (R := k) bfam
    rw [Set.finrank, hspan, finrank_top] at this
    simpa [Fintype.card_option, Fintype.card_prod, two_mul, mul_comm] using this

end Hilbert
section Quot

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

theorem span_top_of (J : Ideal R) {ι : Type*} [Fintype ι] (b : ι → R)
    (h : ∀ x : R, ∃ c : ι → k, x - ∑ i, algebraMap k R (c i) * b i ∈ J) :
    Submodule.span k (Set.range (fun i => Ideal.Quotient.mkₐ k J (b i))) = ⊤ := by
  set mk := Ideal.Quotient.mkₐ k J
  rw [eq_top_iff]; rintro y -
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J y
  obtain ⟨c, hc⟩ := h x
  have e : mk (x - ∑ i, algebraMap k R (c i) * b i) = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hc
  have e2 : mk x = ∑ i, c i • mk (b i) := by
    simp only [map_sub, map_sum, map_mul, AlgHom.commutes, sub_eq_zero] at e
    rw [e]; simp only [Algebra.smul_def]
  rw [e2]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem quot_span_of (J : Ideal R) {ι : Type*} [Fintype ι] (b : ι → R)
    (h : ∀ x : R, ∃ c : ι → k, x - ∑ i, algebraMap k R (c i) * b i ∈ J) :
    FiniteDimensional k (R ⧸ J) ∧ finrank k (R ⧸ J) ≤ Fintype.card ι := by
  have hspan := span_top_of J b h
  refine ⟨⟨by rw [← hspan]; exact Submodule.fg_span (Set.finite_range _)⟩, ?_⟩
  have := finrank_range_le_card (R := k) (fun i => Ideal.Quotient.mkₐ k J (b i))
  rwa [Set.finrank, hspan, finrank_top] at this

theorem ker_factor_finrank {J J' : Ideal R} (hle : J ≤ J') [FiniteDimensional k (R ⧸ J)] :
    finrank k (LinearMap.ker (Ideal.Quotient.factorₐ k hle).toLinearMap) +
      finrank k (R ⧸ J') = finrank k (R ⧸ J) := by
  have hs : Function.Surjective (Ideal.Quotient.factorₐ k hle).toLinearMap :=
    Ideal.Quotient.factor_surjective hle
  have := LinearMap.finrank_range_add_finrank_ker (Ideal.Quotient.factorₐ k hle).toLinearMap
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at this
  omega

theorem mem_ker_factor {J J' : Ideal R} (hle : J ≤ J') (x : R) :
    Ideal.Quotient.mk J x ∈ LinearMap.ker (Ideal.Quotient.factorₐ k hle).toLinearMap ↔ x ∈ J' := by
  rw [LinearMap.mem_ker]
  change Ideal.Quotient.mk J' x = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem

theorem le_of_finrank_le {J J' : Ideal R} (hle : J ≤ J') [FiniteDimensional k (R ⧸ J)]
    (h : finrank k (R ⧸ J) ≤ finrank k (R ⧸ J')) : J' ≤ J := by
  have hk := ker_factor_finrank (k := k) hle
  have h0 : LinearMap.ker (Ideal.Quotient.factorₐ k hle).toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  intro x hx
  have := (mem_ker_factor (k := k) hle x).mpr hx
  rw [h0, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
  exact this

end Quot

section Krull

variable {R : Type*} [CommRing R]

theorem krull_gen [IsNoetherianRing R] (M F I : Ideal R) [M.IsPrime]
    (hI : ∀ N : ℕ, I ≤ F ⊔ M ^ N) : ∃ h ∉ M, ∀ x ∈ I, h * x ∈ F := by
  have one : ∀ x ∈ I, ∃ h ∉ M, h * x ∈ F := by
    intro x hx
    set mk := Ideal.Quotient.mk F
    have hmem : mk x ∈ (⨅ i : ℕ, (M.map mk) ^ i • ⊤ : Submodule (R ⧸ F) (R ⧸ F)) := by
      rw [Submodule.mem_iInf]
      intro i
      have : ((M.map mk) ^ i • ⊤ : Submodule (R ⧸ F) (R ⧸ F)) = (M ^ i).map mk := by
        rw [Ideal.map_pow, Ideal.smul_eq_mul, Ideal.mul_top]
      rw [this]
      obtain ⟨f, hf, y, hy, rfl⟩ := Submodule.mem_sup.mp (hI i hx)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hf, zero_add]
      exact Ideal.mem_map_of_mem _ hy
    obtain ⟨⟨r, hr⟩, hrx⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ _).mp hmem
    obtain ⟨r0, hr0, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hr
    refine ⟨1 - r0, fun h1 => (Ideal.IsPrime.ne_top inferInstance)
      ((Ideal.eq_top_iff_one _).mpr (by simpa using M.add_mem h1 hr0)), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, sub_mul, one_mul]
    rw [smul_eq_mul] at hrx
    rw [hrx, sub_self]
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  choose! hfun hfunM hfunF using one
  refine ⟨∏ x ∈ s, hfun x, ?_, ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨x, hx, hxM⟩
    exact hfunM x (hs ▸ Ideal.subset_span hx) hxM
  · intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem hfun hy
      rw [hc, mul_comm (hfun y) c, mul_assoc]
      exact F.mul_mem_left _ (hfunF y (hs ▸ Ideal.subset_span hy))
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact F.add_mem ha hb
    | smul a b _ hb => rw [smul_eq_mul, mul_left_comm]; exact F.mul_mem_left _ hb

end Krull


section Wrap

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

theorem mul_mem_pow_sup {M F : Ideal R} {i j : ℕ} {a b : R} (ha : a ∈ M ^ i) (hb : b ∈ M ^ j ⊔ F) :
    a * b ∈ M ^ (i + j) ⊔ F := by
  obtain ⟨p, hp, f, hf, rfl⟩ := Submodule.mem_sup.mp hb
  rw [mul_add]
  exact Submodule.add_mem_sup (pow_mul_mem ha hp) (F.mul_mem_left _ hf)

theorem mk_mem_map_pow {M F : Ideal R} {j : ℕ} {z : R} (hz : z ∈ M ^ j ⊔ F) :
    Ideal.Quotient.mkₐ k F z ∈ (M.map (Ideal.Quotient.mkₐ k F)) ^ j := by
  obtain ⟨p, hp, f, hf, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hf, add_zero,
    ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hp

theorem node_finrank_R (M F : Ideal R) (u v : R) (b c : k) (hu : u ∈ M) (hv : v ∈ M)
    (hres : ∀ w : R, ∃ a : k, w - algebraMap k R a ∈ M)
    (hgen : ∀ x ∈ M, ∃ α β : k,
      x - (algebraMap k R α * u + algebraMap k R β * v) ∈ M ^ 2 ⊔ F)
    (hq : u ^ 2 - (algebraMap k R b * (u * v) + algebraMap k R c * v ^ 2) ∈ M ^ 3 ⊔ F)
    (N : ℕ) :
    FiniteDimensional k (R ⧸ (F ⊔ M ^ (N + 1))) ∧
      finrank k (R ⧸ (F ⊔ M ^ (N + 1))) ≤ 2 * N + 1 := by
  set mk := Ideal.Quotient.mkₐ k F
  have hsurj : Function.Surjective mk := Ideal.Quotient.mkₐ_surjective k F
  have h := node_finrank_le (k := k) (M.map mk) (mk u) (mk v) b c
    (Ideal.mem_map_of_mem _ hu) (Ideal.mem_map_of_mem _ hv)
    (by
      intro w
      obtain ⟨w, rfl⟩ := hsurj w
      obtain ⟨a, ha⟩ := hres w
      exact ⟨a, by rw [← AlgHom.commutes mk, ← map_sub]; exact Ideal.mem_map_of_mem _ ha⟩)
    (by
      intro x hx
      obtain ⟨x, hxM, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hx
      obtain ⟨α, β, h⟩ := hgen x hxM
      refine ⟨α, β, ?_⟩
      have := mk_mem_map_pow (k := k) h
      simpa only [map_sub, map_add, map_mul, AlgHom.commutes] using this)
    (by
      have := mk_mem_map_pow (k := k) hq
      simpa only [map_sub, map_add, map_mul, map_pow, AlgHom.commutes] using this) N
  rw [← Ideal.map_pow] at h
  have e := (DoubleQuot.quotQuotEquivQuotSupₐ k F (M ^ (N + 1))).toLinearEquiv
  obtain ⟨h1, h2⟩ := h
  exact ⟨LinearEquiv.finiteDimensional e, by rw [← e.finrank_eq]; exact h2⟩

theorem node_finrank_R' (M F : Ideal R) (u v : R) (a b c : k) (hu : u ∈ M) (hv : v ∈ M)
    (hres : ∀ w : R, ∃ a : k, w - algebraMap k R a ∈ M)
    (hgen : ∀ x ∈ M, ∃ α β : k,
      x - (algebraMap k R α * u + algebraMap k R β * v) ∈ M ^ 2 ⊔ F)
    (habc : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (hq : algebraMap k R a * u ^ 2 + algebraMap k R b * (u * v) + algebraMap k R c * v ^ 2 ∈
      M ^ 3 ⊔ F)
    (N : ℕ) :
    FiniteDimensional k (R ⧸ (F ⊔ M ^ (N + 1))) ∧
      finrank k (R ⧸ (F ⊔ M ^ (N + 1))) ≤ 2 * N + 1 := by
  set C := algebraMap k R
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · have hb : b ≠ 0 := fun hb => habc ⟨ha, hb, hc⟩
      refine node_finrank_R M F u (v - u) (-1) 0 hu (M.sub_mem hv hu) hres ?_ ?_ N
      · intro x hx
        obtain ⟨α, β, h⟩ := hgen x hx
        refine ⟨α + β, β, ?_⟩
        have e : x - (C (α + β) * u + C β * (v - u)) = x - (C α * u + C β * v) := by
          simp only [map_add]; ring
        rwa [e]
      · have e : u ^ 2 - (C (-1) * (u * (v - u)) + C 0 * (v - u) ^ 2) =
            C b⁻¹ * (C a * u ^ 2 + C b * (u * v) + C c * v ^ 2) := by
          have : C b⁻¹ * C b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb, map_one]
          rw [ha, hc]; simp only [map_neg, map_one, map_zero]
          linear_combination (-(u * v)) * this
        rw [e]; exact Ideal.mul_mem_left _ _ hq
    · refine node_finrank_R M F v u (-b / c) 0 hv hu hres ?_ ?_ N
      · intro x hx
        obtain ⟨α, β, h⟩ := hgen x hx
        exact ⟨β, α, by rwa [add_comm]⟩
      · have e : v ^ 2 - (C (-b / c) * (v * u) + C 0 * u ^ 2) =
            C c⁻¹ * (C a * u ^ 2 + C b * (u * v) + C c * v ^ 2) := by
          rw [ha, map_zero, div_eq_mul_inv, map_mul, map_neg]
          have : C c⁻¹ * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
          linear_combination (-(v ^ 2)) * this
        rw [e]; exact Ideal.mul_mem_left _ _ hq
  · refine node_finrank_R M F u v (-b / a) (-c / a) hu hv hres hgen ?_ N
    have e : u ^ 2 - (C (-b / a) * (u * v) + C (-c / a) * v ^ 2) =
        C a⁻¹ * (C a * u ^ 2 + C b * (u * v) + C c * v ^ 2) := by
      simp only [div_eq_mul_inv, map_mul, map_neg]
      have : C a⁻¹ * C a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
      linear_combination (-(u ^ 2) - C b * C a⁻¹ * (u * v) * 0) * this
    rw [e]; exact Ideal.mul_mem_left _ _ hq

end Wrap


section Core

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

theorem isMaximal_of_res (M : Ideal R) (hres : ∀ w : R, ∃ a : k, w - algebraMap k R a ∈ M)
    (hM1 : (1 : R) ∉ M) : M.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨hM1, fun J x hMJ hxM hxJ => ?_⟩
  obtain ⟨a, ha⟩ := hres x
  have ha0 : a ≠ 0 := by
    rintro rfl; apply hxM; simpa using ha
  have hC : algebraMap k R a ∈ J := by
    have := J.sub_mem hxJ (hMJ ha); simpa using this
  have := J.mul_mem_left (algebraMap k R a⁻¹) hC
  rwa [← map_mul, inv_mul_cancel₀ ha0, map_one] at this

theorem quad_step (M F : Ideal R) (u v : R) (hu : u ∈ M) (hv : v ∈ M)
    (hgen : ∀ x ∈ M, ∃ α β : k,
      x - (algebraMap k R α * u + algebraMap k R β * v) ∈ M ^ 2 ⊔ F) :
    ∀ w ∈ M ^ 2, ∃ a b c : k, w - (algebraMap k R a * u ^ 2 + algebraMap k R b * (u * v) +
      algebraMap k R c * v ^ 2) ∈ M ^ 3 ⊔ F := by
  intro w hw
  rw [pow_two] at hw
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro y hy z hz
    obtain ⟨α, β, hy'⟩ := hgen y hy
    obtain ⟨γ, δ, hz'⟩ := hgen z hz
    refine ⟨α * γ, α * δ + β * γ, β * δ, ?_⟩
    set C := algebraMap k R
    have e : y * z - (C (α * γ) * u ^ 2 + C (α * δ + β * γ) * (u * v) + C (β * δ) * v ^ 2) =
        (C α * u + C β * v) * (z - (C γ * u + C δ * v)) +
        z * (y - (C α * u + C β * v)) := by
      simp only [map_add, map_mul]; ring
    rw [e]
    have hY : C α * u + C β * v ∈ M ^ 1 := by
      rw [pow_one]; exact M.add_mem (M.mul_mem_left _ hu) (M.mul_mem_left _ hv)
    have h1 : (C α * u + C β * v) * (z - (C γ * u + C δ * v)) ∈ M ^ (1 + 2) ⊔ F :=
      mul_mem_pow_sup hY hz'
    have h2 : z * (y - (C α * u + C β * v)) ∈ M ^ (1 + 2) ⊔ F :=
      mul_mem_pow_sup (show z ∈ M ^ 1 by rwa [pow_one]) hy'
    exact Submodule.add_mem _ h1 h2
  · rintro x y ⟨a, b, c, hx⟩ ⟨a', b', c', hy⟩
    refine ⟨a + a', b + b', c + c', ?_⟩
    have e : x + y - (algebraMap k R (a + a') * u ^ 2 + algebraMap k R (b + b') * (u * v) +
        algebraMap k R (c + c') * v ^ 2) =
        (x - (algebraMap k R a * u ^ 2 + algebraMap k R b * (u * v) + algebraMap k R c * v ^ 2)) +
        (y - (algebraMap k R a' * u ^ 2 + algebraMap k R b' * (u * v) +
          algebraMap k R c' * v ^ 2)) := by
      simp only [map_add]; ring
    rw [e]; exact Submodule.add_mem _ hx hy

theorem choose_linear (M I : Ideal R) (m : ℕ) [FiniteDimensional k (R ⧸ M ^ 2)]
    (hcard : finrank k (R ⧸ M ^ 2) ≤ m + 2) (hI2 : finrank k (R ⧸ (I ⊔ M ^ 2)) = 3)
    (G : Set R) (hGI : Ideal.span G = I) :
    1 ≤ m ∧ ∃ s : Finset R, (↑s ⊆ G) ∧ s.card ≤ m - 1 ∧ I ≤ Ideal.span (s : Set R) ⊔ M ^ 2 := by
  classical
  have hle : M ^ 2 ≤ I ⊔ M ^ 2 := le_sup_right
  have hk := ker_factor_finrank (k := k) hle
  set ker := LinearMap.ker (Ideal.Quotient.factorₐ k hle).toLinearMap
  set mk := Ideal.Quotient.mkₐ k (M ^ 2)
  refine ⟨by omega, ?_⟩
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent k (mk '' G)
  have hfin : b.Finite := LinearIndependent.setFinite hli
  have hbker : b ⊆ ker := by
    intro z hz
    obtain ⟨g, hg, rfl⟩ := hbS hz
    have := (mem_ker_factor (k := k) hle g).mpr
      (le_sup_left (a := I) (b := M ^ 2) (hGI ▸ Ideal.subset_span hg))
    exact this
  have hcardb : b.ncard ≤ m - 1 := by
    have h1 : finrank k (Submodule.span k b) = b.ncard := finrank_span_set_eq_ncard hli
    have h2 : finrank k (Submodule.span k b) ≤ finrank k ker :=
      Submodule.finrank_mono (Submodule.span_le.mpr hbker)
    omega
  have hsel : ∀ z ∈ mk '' G, ∃ g ∈ G, mk g = z := fun z ⟨g, hg, e⟩ => ⟨g, hg, e⟩
  choose! sel hselG hselmk using hsel
  refine ⟨hfin.toFinset.image sel, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact hselG z (hbS hz)
  · calc (hfin.toFinset.image sel).card ≤ hfin.toFinset.card := Finset.card_image_le
      _ = b.ncard := (Set.ncard_eq_toFinset_card b hfin).symm
      _ ≤ m - 1 := hcardb
  · rw [← hGI, Ideal.span_le]
    intro g hg
    have hg1 : mk g ∈ Submodule.span k b := by
      rw [hspan]; exact Submodule.subset_span ⟨g, hg, rfl⟩
    have hg2 : Submodule.span k b ≤ Submodule.span k (mk '' (hfin.toFinset.image sel : Set R)) := by
      apply Submodule.span_mono
      intro z hz
      refine ⟨sel z, ?_, hselmk z (hbS hz)⟩
      simp only [Finset.coe_image, Set.Finite.coe_toFinset]
      exact ⟨z, hz, rfl⟩
    have hg3 := hg2 hg1
    rw [show (mk '' (hfin.toFinset.image sel : Set R)) =
      mk.toLinearMap '' (hfin.toFinset.image sel : Set R) from rfl, Submodule.span_image] at hg3
    obtain ⟨z, hz, hzeq⟩ := Submodule.mem_map.mp hg3
    have hzI : z ∈ Ideal.span (hfin.toFinset.image sel : Set R) := by
      have : Submodule.span k (hfin.toFinset.image sel : Set R) ≤
          (Ideal.span (hfin.toFinset.image sel : Set R)).restrictScalars k :=
        Submodule.span_le.mpr (fun x hx => Ideal.subset_span hx)
      exact this hz
    have hgz : g - z ∈ M ^ 2 := by
      have : mk g = mk z := hzeq.symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at this
      exact this
    exact Submodule.mem_sup.mpr ⟨z, hzI, g - z, hgz, by ring⟩

theorem choose_uv (M J : Ideal R) (hJM : J ≤ M) [FiniteDimensional k (R ⧸ J)]
    (hJ : finrank k (R ⧸ J) = 3) (hM : finrank k (R ⧸ M) = 1) :
    ∃ u v : R, u ∈ M ∧ v ∈ M ∧ ∀ x ∈ M, ∃ α β : k,
      x - (algebraMap k R α * u + algebraMap k R β * v) ∈ J := by
  have hk := ker_factor_finrank (k := k) hJM
  set ker := LinearMap.ker (Ideal.Quotient.factorₐ k hJM).toLinearMap
  have h2 : finrank k ker = 2 := by omega
  let bas := Module.finBasisOfFinrankEq k ker h2
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective ((bas 0 : ker) : R ⧸ J)
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective ((bas 1 : ker) : R ⧸ J)
  have huM : u ∈ M := (mem_ker_factor (k := k) hJM u).mp (hu ▸ (bas 0).2)
  have hvM : v ∈ M := (mem_ker_factor (k := k) hJM v).mp (hv ▸ (bas 1).2)
  refine ⟨u, v, huM, hvM, fun x hx => ?_⟩
  let z : ker := ⟨Ideal.Quotient.mk J x, (mem_ker_factor (k := k) hJM x).mpr hx⟩
  have hz := bas.sum_repr z
  rw [Fin.sum_univ_two] at hz
  refine ⟨bas.repr z 0, bas.repr z 1, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hz' := congrArg Subtype.val hz
  simp only [Submodule.coe_add, Submodule.coe_smul] at hz'
  rw [← hu, ← hv] at hz'
  have e1 : ∀ (c : k) (w : R), Ideal.Quotient.mk J (algebraMap k R c * w) =
      c • Ideal.Quotient.mk J w := fun c w => by
    rw [Algebra.smul_def, map_mul, Ideal.Quotient.mk_algebraMap]
  rw [map_sub, map_add, e1, e1, sub_eq_zero]
  exact hz'.symm

end Core


section Core2

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

theorem mk_eq_zero_of_sum {J : Ideal R} {ι : Type*} [Fintype ι] (e : ι → R) (g : ι → k)
    (h : ∑ i, g i • Ideal.Quotient.mkₐ k J (e i) = 0) :
    ∑ i, algebraMap k R (g i) * e i ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, map_sum]
  simpa only [map_mul, AlgHom.commutes, Algebra.smul_def] using h

theorem choose_q (M I : Ideal R) (u v : R) (hu : u ∈ M) (hv : v ∈ M)
    (hspan3 : ∀ x : R, ∃ c : Fin 3 → k,
      x - ∑ i, algebraMap k R (c i) * (![1, u, v] : Fin 3 → R) i ∈ I ⊔ M ^ 2)
    [FiniteDimensional k (R ⧸ (I ⊔ M ^ 2))] (hI2 : finrank k (R ⧸ (I ⊔ M ^ 2)) = 3)
    [FiniteDimensional k (R ⧸ (I ⊔ M ^ 3))] (hI3 : finrank k (R ⧸ (I ⊔ M ^ 3)) = 5) :
    ∃ a b c : k, ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧
      algebraMap k R a * u ^ 2 + algebraMap k R b * (u * v) + algebraMap k R c * v ^ 2 ∈
        I ⊔ M ^ 3 := by
  set C := algebraMap k R
  let e6 : Fin 6 → R := ![1, u, v, u ^ 2, u * v, v ^ 2]
  have hnot : ¬ LinearIndependent k (fun i => Ideal.Quotient.mkₐ k (I ⊔ M ^ 3) (e6 i)) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, hI3] at this
    omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hsum := mk_eq_zero_of_sum e6 g hg
  have hli3 : LinearIndependent k
      (fun i => Ideal.Quotient.mkₐ k (I ⊔ M ^ 2) ((![1, u, v] : Fin 3 → R) i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank
      (span_top_of (I ⊔ M ^ 2) _ hspan3).ge (by simp [hI2])
  have hq2 : C (g 3) * u ^ 2 + C (g 4) * (u * v) + C (g 5) * v ^ 2 ∈ M ^ 2 := by
    have huv : u * v ∈ M ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hu hv
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hu 2))
      (Ideal.mul_mem_left _ _ huv)) (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hv 2))
  have hsplit : ∑ i, C (g i) * e6 i = (C (g 0) + C (g 1) * u + C (g 2) * v) +
      (C (g 3) * u ^ 2 + C (g 4) * (u * v) + C (g 5) * v ^ 2) := by
    simp [Fin.sum_univ_succ, e6]; ring
  have hlin : C (g 0) + C (g 1) * u + C (g 2) * v ∈ I ⊔ M ^ 2 := by
    have h3le : I ⊔ M ^ 3 ≤ I ⊔ M ^ 2 := sup_le_sup_left (Ideal.pow_le_pow_right (by norm_num)) _
    have := (I ⊔ M ^ 2).sub_mem (h3le hsum) ((le_sup_right : M ^ 2 ≤ I ⊔ M ^ 2) hq2)
    rwa [hsplit, add_sub_cancel_right] at this
  have hz := Fintype.linearIndependent_iff.mp hli3 ![g 0, g 1, g 2] (by
    have := Ideal.Quotient.eq_zero_iff_mem.mpr hlin
    rw [← Ideal.Quotient.mkₐ_eq_mk k] at this
    simp only [C, map_add, map_mul, AlgHom.commutes] at this
    rw [← this]
    simp [Fin.sum_univ_succ, Algebra.smul_def]; ring)
  have h0 : g 0 = 0 := by simpa using hz 0
  have h1 : g 1 = 0 := by simpa using hz 1
  have h2 : g 2 = 0 := by simpa using hz 2
  refine ⟨g 3, g 4, g 5, ?_, ?_⟩
  · rintro ⟨h3, h4, h5⟩
    fin_cases i0 <;> simp_all
  · have := hsum
    rwa [hsplit, h0, h1, h2, map_zero, zero_mul, zero_mul, add_zero, add_zero, zero_add] at this

end Core2


section Core3

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

theorem choose_last (M F' I : Ideal R) (u v : R) (hF'I : F' ≤ I) (G : Set R) (hG0 : (0 : R) ∈ G)
    (hGI : Ideal.span G = I)
    (hspan6 : ∀ x : R, ∃ c : Fin 6 → k, x - ∑ i, algebraMap k R (c i) *
      (![1, u, v, u ^ 2, u * v, v ^ 2] : Fin 6 → R) i ∈ F' ⊔ M ^ 3)
    [FiniteDimensional k (R ⧸ (I ⊔ M ^ 3))] (hI3 : finrank k (R ⧸ (I ⊔ M ^ 3)) = 5)
    (q : R) (hq : q ∈ I ⊔ M ^ 3) :
    ∃ g ∈ G, q ∈ M ^ 3 ⊔ (F' ⊔ Ideal.span {g}) := by
  have htarget : ∀ g, F' ⊔ M ^ 3 ≤ M ^ 3 ⊔ (F' ⊔ Ideal.span {g}) := fun g =>
    sup_le (le_sup_left.trans le_sup_right) le_sup_left
  by_cases hex : ∃ g ∈ G, g ∉ F' ⊔ M ^ 3
  · obtain ⟨g, hgG, hgn⟩ := hex
    obtain ⟨hfd, h6⟩ := quot_span_of (k := k) (F' ⊔ M ^ 3) _ hspan6
    have hle : F' ⊔ M ^ 3 ≤ I ⊔ M ^ 3 := sup_le_sup_right hF'I _
    have hk := ker_factor_finrank (k := k) hle
    set ker := LinearMap.ker (Ideal.Quotient.factorₐ k hle).toLinearMap
    have hk1 : finrank k ker ≤ 1 := by simp only [Fintype.card_fin] at h6; omega
    obtain ⟨w0, hw0⟩ := finrank_le_one_iff.mp hk1
    have hgI : g ∈ I ⊔ M ^ 3 := Ideal.mem_sup_left (hGI ▸ Ideal.subset_span hgG)
    obtain ⟨c1, hc1⟩ := hw0 ⟨_, (mem_ker_factor (k := k) hle g).mpr hgI⟩
    obtain ⟨c2, hc2⟩ := hw0 ⟨_, (mem_ker_factor (k := k) hle q).mpr hq⟩
    have hc1' := congrArg Subtype.val hc1
    have hc2' := congrArg Subtype.val hc2
    simp only [Submodule.coe_smul] at hc1' hc2'
    have hc10 : c1 ≠ 0 := by
      rintro rfl
      rw [zero_smul, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hc1'
      exact hgn hc1'
    refine ⟨g, hgG, ?_⟩
    have hqg : q - algebraMap k R (c2 / c1) * g ∈ F' ⊔ M ^ 3 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, Ideal.Quotient.mk_algebraMap,
        ← Algebra.smul_def, ← hc1', ← hc2', smul_smul, div_mul_cancel₀ _ hc10, sub_self]
    have := Submodule.add_mem _ (htarget g hqg)
      ((le_sup_right.trans le_sup_right : Ideal.span {g} ≤ M ^ 3 ⊔ (F' ⊔ Ideal.span {g}))
        (Ideal.mul_mem_left _ (algebraMap k R (c2 / c1)) (Ideal.mem_span_singleton_self g)))
    rwa [sub_add_cancel] at this
  · simp only [not_exists, not_and, not_not] at hex
    refine ⟨0, hG0, htarget 0 ?_⟩
    have hIle : I ≤ F' ⊔ M ^ 3 := by rw [← hGI, Ideal.span_le]; exact hex
    exact sup_le hIle le_sup_right hq

theorem fin_family (T : Finset R) (m : ℕ) (hT : T.card ≤ m) :
    ∃ f : Fin m → R, (∀ i, f i ∈ T ∨ f i = 0) ∧ ∀ t ∈ T, ∃ i, f i = t := by
  classical
  have hl : T.toList.length = T.card := Finset.length_toList T
  refine ⟨fun i => if h : (i : ℕ) < T.toList.length then T.toList[(i : ℕ)] else 0, ?_, ?_⟩
  · intro i
    by_cases h : (i : ℕ) < T.toList.length
    · left; simp only [h, dite_true]; exact Finset.mem_toList.mp (List.getElem_mem h)
    · right; simp only [h, dite_false]
  · intro t ht
    obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ht)
    refine ⟨⟨j, by omega⟩, ?_⟩
    show (if h : j < T.toList.length then T.toList[j] else 0) = t
    simp only [hj, dite_true]; exact hjt

theorem spanM2 (M : Ideal R) (m : ℕ) (y : Fin (m + 1) → R) (hM : M = Ideal.span (Set.range y))
    (hres : ∀ w : R, ∃ a : k, w - algebraMap k R a ∈ M) :
    ∀ x : R, ∃ c : Option (Fin (m + 1)) → k,
      x - ∑ i, algebraMap k R (c i) * (fun o => Option.elim o 1 y) i ∈ M ^ 2 := by
  intro x
  obtain ⟨a, ha⟩ := hres x
  have ha' := ha
  rw [hM, Ideal.mem_span_range_iff_exists_fun] at ha'
  obtain ⟨r, hr⟩ := ha'
  choose a' ha' using fun i => hres (r i)
  refine ⟨fun o => Option.elim o a a', ?_⟩
  rw [Fintype.sum_option]
  have e : x - (algebraMap k R a * 1 + ∑ i, algebraMap k R (a' i) * y i) =
      ∑ i, (r i - algebraMap k R (a' i)) * y i := by
    rw [← sub_sub, mul_one, ← hr, ← Finset.sum_sub_distrib]
    congr 1; ext i; ring
  simp only [Option.elim]
  rw [e]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul (ha' i) (hM ▸ Ideal.subset_span ⟨i, rfl⟩)

end Core3


section Main

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- Fibre generators at a node (pure algebra). `R` is a Noetherian `k`-algebra, `M` a
`k`-rational ideal generated by `m+1` elements, `I` an ideal with the Hilbert function of a
node at `M`. Then `m` elements of a generating set `G` of `I` generate `I` near `M`. -/
theorem fibre_gens_core [IsNoetherianRing R] (M I : Ideal R) (m : ℕ) (y : Fin (m + 1) → R)
    (hM : M = Ideal.span (Set.range y)) (hres : ∀ w : R, ∃ a : k, w - algebraMap k R a ∈ M)
    (hM1 : (1 : R) ∉ M) (G : Set R) (hG0 : (0 : R) ∈ G) (hGI : Ideal.span G = I)
    (hdim : ∀ N : ℕ, FiniteDimensional k (R ⧸ (I ⊔ M ^ (N + 1))) ∧
      finrank k (R ⧸ (I ⊔ M ^ (N + 1))) = 2 * N + 1) :
    ∃ f : Fin m → R, (∀ i, f i ∈ G) ∧ ∃ h ∉ M, ∀ x ∈ I, h * x ∈ Ideal.span (Set.range f) := by
  classical
  have hMmax := isMaximal_of_res M hres hM1
  have d1 : finrank k (R ⧸ (I ⊔ M)) = 1 := by
    have := (hdim 0).2
    rwa [show M ^ (0 + 1) = M from pow_one M] at this
  obtain ⟨fd2, d2⟩ := hdim 1
  obtain ⟨fd3, d3⟩ := hdim 2
  simp only [Nat.reduceAdd, mul_one, Nat.reduceMul] at fd2 d2 d3 fd3
  -- `I ≤ M`
  have hsupM : I ⊔ M = M := by
    refine (hMmax.eq_of_le ?_ le_sup_right).symm
    intro htop
    rw [htop] at d1
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [finrank_zero_of_subsingleton] at d1
    omega
  have hIM : I ≤ M := hsupM ▸ le_sup_left
  have hRM : finrank k (R ⧸ M) = 1 := by rw [← hsupM]; exact d1
  -- dimension of `R / M^2`
  obtain ⟨fdM2, dM2⟩ := quot_span_of (k := k) (M ^ 2) _ (spanM2 M m y hM hres)
  simp only [Fintype.card_option, Fintype.card_fin] at dM2
  obtain ⟨hm1, s, hsG, hscard, hIs⟩ :=
    choose_linear (k := k) M I m (by omega) d2 G hGI
  set F' := Ideal.span (s : Set R)
  have hGsubI : G ⊆ I := fun g hg => hGI ▸ Ideal.subset_span hg
  have hF'I : F' ≤ I := Ideal.span_le.mpr (fun x hx => hGsubI (hsG hx))
  have hsup2 : F' ⊔ M ^ 2 = I ⊔ M ^ 2 :=
    le_antisymm (sup_le_sup_right hF'I _) (sup_le hIs le_sup_right)
  have hM2M : M ^ 2 ≤ M := Ideal.pow_le_self two_ne_zero
  have hM3M : M ^ 3 ≤ M := Ideal.pow_le_self (by norm_num)
  haveI : FiniteDimensional k (R ⧸ (F' ⊔ M ^ 2)) := hsup2 ▸ fd2
  obtain ⟨u, v, hu, hv, hgen0⟩ := choose_uv (k := k) M (F' ⊔ M ^ 2)
    (sup_le (hF'I.trans hIM) hM2M) (by rw [hsup2]; exact d2) hRM
  have hgen : ∀ x ∈ M, ∃ α β : k,
      x - (algebraMap k R α * u + algebraMap k R β * v) ∈ M ^ 2 ⊔ F' := by
    intro x hx; obtain ⟨α, β, h⟩ := hgen0 x hx; exact ⟨α, β, sup_comm F' (M ^ 2) ▸ h⟩
  have hspan3 : ∀ x : R, ∃ c : Fin 3 → k,
      x - ∑ i, algebraMap k R (c i) * (![1, u, v] : Fin 3 → R) i ∈ I ⊔ M ^ 2 := by
    intro x
    obtain ⟨a, ha⟩ := hres x
    obtain ⟨α, β, h⟩ := hgen0 _ ha
    refine ⟨![a, α, β], ?_⟩
    rw [← hsup2]
    have e : x - ∑ i, algebraMap k R ((![a, α, β] : Fin 3 → k) i) * (![1, u, v] : Fin 3 → R) i =
        x - algebraMap k R a - (algebraMap k R α * u + algebraMap k R β * v) := by
      simp [Fin.sum_univ_succ]; ring
    rw [e]; exact h
  obtain ⟨a, b, c, habc, hq3⟩ := choose_q (k := k) M I u v hu hv hspan3 d2 d3
  have hspan6 : ∀ x : R, ∃ c : Fin 6 → k, x - ∑ i, algebraMap k R (c i) *
      (![1, u, v, u ^ 2, u * v, v ^ 2] : Fin 6 → R) i ∈ F' ⊔ M ^ 3 := by
    intro x
    obtain ⟨a0, ha0⟩ := hres x
    obtain ⟨α, β, h1⟩ := hgen _ ha0
    obtain ⟨p, hp, f, hf, hpf⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a3, a4, a5, h3⟩ := quad_step (k := k) M F' u v hu hv hgen p hp
    refine ⟨![a0, α, β, a3, a4, a5], ?_⟩
    have e : x - ∑ i, algebraMap k R ((![a0, α, β, a3, a4, a5] : Fin 6 → k) i) *
        (![1, u, v, u ^ 2, u * v, v ^ 2] : Fin 6 → R) i =
        f + (p - (algebraMap k R a3 * u ^ 2 + algebraMap k R a4 * (u * v) +
          algebraMap k R a5 * v ^ 2)) := by
      have hpf' : f = x - algebraMap k R a0 - (algebraMap k R α * u + algebraMap k R β * v) - p := by
        rw [← hpf]; ring
      rw [hpf']
      simp [Fin.sum_univ_succ]; ring
    rw [e, sup_comm]
    exact Submodule.add_mem _ (Ideal.mem_sup_right hf) h3
  obtain ⟨g, hgG, hqF⟩ := choose_last (k := k) M F' I u v hF'I G hG0 hGI hspan6 d3 _ hq3
  set F := F' ⊔ Ideal.span {g}
  have hFI : F ≤ I := sup_le hF'I (Ideal.span_le.mpr (by simpa using hGsubI hgG))
  have hgenF : ∀ x ∈ M, ∃ α β : k,
      x - (algebraMap k R α * u + algebraMap k R β * v) ∈ M ^ 2 ⊔ F := by
    intro x hx; obtain ⟨α, β, h⟩ := hgen x hx
    exact ⟨α, β, (sup_le_sup_left (le_sup_left : F' ≤ F) (M ^ 2)) h⟩
  have hall : ∀ N : ℕ, I ≤ F ⊔ M ^ N := by
    intro N
    rcases N with _ | N
    · simp
    · obtain ⟨fdF, dF⟩ := node_finrank_R' (k := k) M F u v a b c hu hv hres hgenF habc hqF N
      obtain ⟨_, dI⟩ := hdim N
      have := le_of_finrank_le (k := k) (sup_le_sup_right hFI (M ^ (N + 1))) (by omega)
      exact le_sup_left.trans this
  obtain ⟨h, hhM, hh⟩ := krull_gen M F I hall
  have hTcard : (insert g s).card ≤ m := (Finset.card_insert_le g s).trans (by omega)
  obtain ⟨f, hfT, hTf⟩ := fin_family (insert g s) m hTcard
  refine ⟨f, fun i => ?_, h, hhM, fun x hx => ?_⟩
  · rcases hfT i with hi | hi
    · rcases Finset.mem_insert.mp hi with hi | hi
      · exact hi ▸ hgG
      · exact hsG hi
    · exact hi ▸ hG0
  · have hFle : F ≤ Ideal.span (Set.range f) := by
      refine sup_le (Ideal.span_le.mpr fun t ht => ?_) (Ideal.span_le.mpr fun t ht => ?_)
      · obtain ⟨i, hi⟩ := hTf t (Finset.mem_insert_of_mem ht)
        exact Ideal.subset_span ⟨i, hi⟩
      · obtain ⟨i, hi⟩ := hTf t (by rw [Set.mem_singleton_iff.mp ht]; exact Finset.mem_insert_self _ _)
        exact Ideal.subset_span ⟨i, hi⟩
    exact hFle (hh x hx)

end Main
section Trunc

variable {k S T : Type*} [Field k] [CommRing S] [CommRing T] [Algebra k S] [Algebra S T]
  [Algebra k T] [IsScalarTower k S T]

theorem quot_pow_nilpotent {R : Type*} [CommRing R] (J : Ideal R) (n : ℕ) :
    (J.map (Ideal.Quotient.mk (J ^ n))) ^ n = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_quotient_self]

/-- Truncation invariance: an étale map whose prime has the same rational residue field
induces isomorphisms `S / p^n ≅ T / q^n`. -/
theorem trunc_bij [Algebra.FormallyEtale S T] (p : Ideal S) (q : Ideal T)
    (hpq : q.comap (algebraMap S T) = p)
    (hT : ∀ t : T, ∃ a : k, t - algebraMap k T a ∈ q) (hq1 : (1 : T) ∉ q) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (I := p ^ n) (q ^ n) (algebraMap S T)
      (by rw [← hpq]; exact Ideal.le_comap_pow _ n)) := by
  classical
  have hqne : q ≠ ⊤ := fun h => hq1 (h ▸ Submodule.mem_top)
  have : Nontrivial (T ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr hqne
  have hbij : Function.Bijective (algebraMap k (T ⧸ q)) := by
    refine ⟨(algebraMap k (T ⧸ q)).injective, fun z => ?_⟩
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := hT t
    refine ⟨a, ?_⟩
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    rw [← neg_mem_iff, neg_sub]; exact ha
  let e := RingEquiv.ofBijective (algebraMap k (T ⧸ q)) hbij
  let ρ : T →+* k := e.symm.toRingHom.comp (Ideal.Quotient.mk q)
  have hρ : ∀ t, t - algebraMap k T (ρ t) ∈ q := by
    intro t
    have : algebraMap k (T ⧸ q) (ρ t) = Ideal.Quotient.mk q t := e.apply_symm_apply _
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq] at this
    rw [← neg_mem_iff, neg_sub]; exact this
  have hρ0 : ∀ t ∈ q, ρ t = 0 := by
    intro t ht
    change e.symm (Ideal.Quotient.mk q t) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
  -- the target `S / p^n` with the nilpotent ideal `p / p^n`
  let Ib : Ideal (S ⧸ p ^ n) := p.map (Ideal.Quotient.mk (p ^ n))
  have hIbn : Ib ^ n = ⊥ := quot_pow_nilpotent p n
  have hIb : IsNilpotent Ib := ⟨n, by rw [hIbn]; rfl⟩
  have hsp : ∀ s : S, s - algebraMap k S (ρ (algebraMap S T s)) ∈ p := by
    intro s
    rw [← hpq, Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply]
    exact hρ _
  let g : T →ₐ[S] (S ⧸ p ^ n) ⧸ Ib :=
    { toRingHom := (algebraMap k ((S ⧸ p ^ n) ⧸ Ib)).comp ρ
      commutes' := by
        intro s
        change algebraMap k ((S ⧸ p ^ n) ⧸ Ib) (ρ (algebraMap S T s)) = _
        rw [IsScalarTower.algebraMap_apply k S ((S ⧸ p ^ n) ⧸ Ib),
          IsScalarTower.algebraMap_apply S (S ⧸ p ^ n) ((S ⧸ p ^ n) ⧸ Ib),
          IsScalarTower.algebraMap_apply S (S ⧸ p ^ n) ((S ⧸ p ^ n) ⧸ Ib) s]
        simp only [Ideal.Quotient.algebraMap_eq]
        rw [Ideal.Quotient.eq, ← map_sub]
        rw [← neg_mem_iff, ← map_neg, neg_sub]
        exact Ideal.mem_map_of_mem _ (hsp s) }
  let σ := Algebra.FormallySmooth.lift Ib hIb g
  have hσ : ∀ t, Ideal.Quotient.mk Ib (σ t) = g t := Algebra.FormallySmooth.mk_lift Ib hIb g
  have hσq : Ideal.map σ q ≤ Ib := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk Ib (σ t) = 0
    rw [hσ]
    change algebraMap k _ (ρ t) = 0
    rw [hρ0 t ht, map_zero]
  have hσqn : ∀ t ∈ q ^ n, σ t = 0 := by
    intro t ht
    have h1 : σ t ∈ Ideal.map σ (q ^ n) := Ideal.mem_map_of_mem _ ht
    rw [Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono hσq n h1
    rw [hIbn] at h2
    exact h2
  let σbar : T ⧸ q ^ n →+* S ⧸ p ^ n := Ideal.Quotient.lift (q ^ n) σ.toRingHom hσqn
  set φb := Ideal.quotientMap (I := p ^ n) (q ^ n) (algebraMap S T)
      (by rw [← hpq]; exact Ideal.le_comap_pow _ n) with hφb
  have hleft : ∀ x, σbar (φb x) = x := by
    intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hφb, Ideal.quotientMap_mk]
    change σ (algebraMap S T s) = _
    rw [σ.commutes]; rfl
  refine ⟨Function.LeftInverse.injective hleft, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
  -- uniqueness of lifts
  let I' : Ideal (T ⧸ q ^ n) := q.map (Ideal.Quotient.mk (q ^ n))
  have hI' : IsNilpotent I' := ⟨n, by rw [quot_pow_nilpotent]; rfl⟩
  let g1 : T →ₐ[S] T ⧸ q ^ n :=
    (Ideal.quotientMapₐ (q ^ n) (Algebra.ofId S T)
      (by rw [← hpq]; exact Ideal.le_comap_pow _ n)).comp σ
  let g2 : T →ₐ[S] T ⧸ q ^ n := Ideal.Quotient.mkₐ S (q ^ n)
  have hφI : ∀ y ∈ Ib, φb y ∈ I' := by
    intro y hy
    have : Ib ≤ I'.comap φb := by
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      rw [Ideal.mem_comap, Ideal.mem_comap, hφb, Ideal.quotientMap_mk]
      exact Ideal.mem_map_of_mem _ (by rw [← hpq] at hs; exact hs)
    exact this hy
  have hg : g1 = g2 := by
    refine Algebra.FormallyUnramified.ext I' hI' (fun t => ?_)
    rw [Ideal.Quotient.eq]
    set a := ρ t
    have h1 : σ t - Ideal.Quotient.mk (p ^ n) (algebraMap k S a) ∈ Ib := by
      rw [← Ideal.Quotient.eq, hσ]
      change algebraMap k _ a = _
      rw [IsScalarTower.algebraMap_apply k S ((S ⧸ p ^ n) ⧸ Ib),
        IsScalarTower.algebraMap_apply S (S ⧸ p ^ n) ((S ⧸ p ^ n) ⧸ Ib)]
      simp only [Ideal.Quotient.algebraMap_eq]
    have h2 : g1 t = φb (σ t) := rfl
    have h3 : φb (Ideal.Quotient.mk (p ^ n) (algebraMap k S a)) =
        Ideal.Quotient.mk (q ^ n) (algebraMap k T a) := by
      rw [hφb, Ideal.quotientMap_mk, ← IsScalarTower.algebraMap_apply]
    have e1 : g1 t - g2 t = φb (σ t - Ideal.Quotient.mk (p ^ n) (algebraMap k S a)) -
        Ideal.Quotient.mk (q ^ n) (t - algebraMap k T a) := by
      rw [map_sub, h3, map_sub, h2]; simp [g2]
    rw [e1]
    exact I'.sub_mem (hφI _ h1) (Ideal.mem_map_of_mem _ (hρ t))
  refine ⟨σ t, ?_⟩
  have := congrArg (fun F => F t) hg
  exact this
end Trunc


section NodeDim

open MvPolynomial

variable {k : Type*} [Field k]

theorem sub_const_mem_span_X {σ : Type*} (f : MvPolynomial σ k) :
    f - C (constantCoeff f) ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ k)) := by
  classical
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [constantCoeff_eq] at hm
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨i, Set.mem_univ _, by simpa using hi⟩

theorem res_span_X {σ : Type*} (f : MvPolynomial σ k) :
    ∃ a : k, f - algebraMap k (MvPolynomial σ k) a ∈
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) :=
  ⟨constantCoeff f, by rw [algebraMap_eq]; exact sub_const_mem_span_X f⟩

theorem gen_span_X2 (F : Ideal (MvPolynomial (Fin 2) k)) :
    ∀ x ∈ Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)), ∃ α β : k,
      x - (algebraMap k _ α * X 0 + algebraMap k _ β * X 1) ∈
        Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ^ 2 ⊔ F := by
  intro x hx
  set P0 := Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))
  obtain ⟨r, hr⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hx
  refine ⟨constantCoeff (r 0), constantCoeff (r 1), Ideal.mem_sup_left ?_⟩
  have e : x - (algebraMap k _ (constantCoeff (r 0)) * X 0 +
      algebraMap k _ (constantCoeff (r 1)) * X 1) =
      (r 0 - C (constantCoeff (r 0))) * X 0 + (r 1 - C (constantCoeff (r 1))) * X 1 := by
    rw [← hr, Fin.sum_univ_two, algebraMap_eq]; ring
  rw [e, pow_two]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul (sub_const_mem_span_X _) (Ideal.subset_span ⟨0, rfl⟩))
    (Ideal.mul_mem_mul (sub_const_mem_span_X _) (Ideal.subset_span ⟨1, rfl⟩))

theorem node_upper (N : ℕ) :
    FiniteDimensional k (MvPolynomial (Fin 2) k ⧸
        (Ideal.span {X 0 * X 1 - C 0} ⊔ Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ^ (N + 1))) ∧
      finrank k (MvPolynomial (Fin 2) k ⧸
        (Ideal.span {X 0 * X 1 - C 0} ⊔ Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ^ (N + 1)))
        ≤ 2 * N + 1 := by
  refine node_finrank_R' (k := k) _ _ (X 0) (X 1) 0 1 0
    (Ideal.subset_span (s := Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ⟨0, rfl⟩)
    (Ideal.subset_span (s := Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ⟨1, rfl⟩) res_span_X (gen_span_X2 _) (by simp) ?_ N
  have e : algebraMap k (MvPolynomial (Fin 2) k) 0 * X 0 ^ 2 +
      algebraMap k (MvPolynomial (Fin 2) k) 1 * (X 0 * X 1) +
      algebraMap k (MvPolynomial (Fin 2) k) 0 * X 1 ^ 2 = X 0 * X 1 - C 0 := by simp
  rw [e]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)

theorem coeff_pow_span_X2 : ∀ n : ℕ, ∀ f ∈ Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ^ n,
    ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 < n → f.coeff e = 0 := by
  classical
  have hP0 : Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ≤
      RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k) :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp)
  intro n
  induction n with
  | zero => intro f _ e he; omega
  | succ n ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro y hy z hz e he
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hx
      have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hx
      simp only [Finsupp.add_apply] at h0 h1
      by_cases h2 : x.2 = 0
      · rw [h2, ← constantCoeff_eq, RingHom.mem_ker.mp (hP0 hz), mul_zero]
      · have : 1 ≤ x.2 0 + x.2 1 := by
          by_contra hc
          apply h2
          ext i; fin_cases i <;> simp <;> omega
        rw [ih y hy x.1 (by omega), zero_mul]
    · intro a b ha hb e he
      rw [MvPolynomial.coeff_add, ha e he, hb e he, add_zero]

/-- Pure monomials `1, x0^(i+1), x1^(i+1)`. -/
noncomputable def pureMono (N : ℕ) : Option (Fin 2 × Fin N) → (Fin 2 →₀ ℕ)
  | none => 0
  | some (j, i) => Finsupp.single j ((i : ℕ) + 1)

theorem pureMono_injective (N : ℕ) : Function.Injective (pureMono N) := by
  rintro (_ | ⟨j, i⟩) (_ | ⟨j', i'⟩) h <;> simp only [pureMono] at h
  · rfl
  · exact absurd h.symm (Finsupp.single_ne_zero.mpr (by omega))
  · exact absurd h (Finsupp.single_ne_zero.mpr (by omega))
  · rcases Finsupp.single_eq_single_iff _ _ _ _ |>.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · subst h1; congr; ext; omega
    · omega

theorem pureMono_prop (N : ℕ) (o : Option (Fin 2 × Fin N)) :
    (pureMono N o 0 = 0 ∨ pureMono N o 1 = 0) ∧ pureMono N o 0 + pureMono N o 1 < N + 1 := by
  rcases o with _ | ⟨j, i⟩
  · simp [pureMono]
  · fin_cases j <;> simp [pureMono, Finsupp.single_apply] <;> omega

theorem coeff_node_vanish (N : ℕ) (f : MvPolynomial (Fin 2) k)
    (hf : f ∈ Ideal.span {X 0 * X 1 - C 0} ⊔
      Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ^ (N + 1))
    (o : Option (Fin 2 × Fin N)) : f.coeff (pureMono N o) = 0 := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨hz, hdeg⟩ := pureMono_prop N o
  rw [MvPolynomial.coeff_add, coeff_pow_span_X2 (N + 1) b hb _ hdeg, add_zero]
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have e : (X 0 * X 1 - C 0 : MvPolynomial (Fin 2) k) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul]
  rw [e, coeff_mul_monomial', if_neg]
  intro hle
  have h0 := hle 0
  have h1 := hle 1
  simp at h0 h1
  omega

theorem node_lower (N : ℕ) [FiniteDimensional k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 * X 1 - C 0} ⊔
        Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ^ (N + 1)))] :
    2 * N + 1 ≤ finrank k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 * X 1 - C 0} ⊔
        Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ^ (N + 1))) := by
  classical
  set J := Ideal.span {X 0 * X 1 - C 0} ⊔
    Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ^ (N + 1)
  have hli : LinearIndependent k (fun o : Option (Fin 2 × Fin N) =>
      Ideal.Quotient.mkₐ k J (monomial (pureMono N o) (1 : k))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg o'
    have hs := mk_eq_zero_of_sum (k := k) (R := MvPolynomial (Fin 2) k) (J := J) (fun o => monomial (pureMono N o) (1 : k)) g hg
    have h1 := coeff_node_vanish N _ hs o'
    rw [MvPolynomial.coeff_sum] at h1
    simp only [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      (pureMono_injective N).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    exact h1
  have := hli.fintype_card_le_finrank
  simpa [Fintype.card_option, Fintype.card_prod, two_mul, add_comm, add_left_comm] using this

end NodeDim


section TwoEtale

variable {k : Type*} [Field k]

theorem trunc_equiv {S S' T : Type*} [CommRing S] [CommRing S'] [CommRing T] [Algebra k S]
    [Algebra k S'] (f : S →+* T) (g : S' →+* T) (hf : f.Etale) (hg : g.Etale)
    (hfg : ∀ a : k, f (algebraMap k S a) = g (algebraMap k S' a)) (q : Ideal T)
    (hq1 : (1 : T) ∉ q) (hT : ∀ t : T, ∃ a : k, t - f (algebraMap k S a) ∈ q) (n : ℕ) :
    Nonempty ((S ⧸ (q.comap f) ^ n) ≃ₗ[k] (S' ⧸ (q.comap g) ^ n)) := by
  letI : Algebra k T := (f.comp (algebraMap k S)).toAlgebra
  have e1 : Nonempty ((S ⧸ (q.comap f) ^ n) ≃ₗ[k] (T ⧸ q ^ n)) := by
    letI : Algebra S T := f.toAlgebra
    haveI : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq (fun a => rfl)
    haveI : Algebra.Etale S T := hf
    have hb := trunc_bij (k := k) (S := S) (T := T) (q.comap f) q rfl hT hq1 n
    exact ⟨(AlgEquiv.ofBijective (Ideal.quotientMapₐ (I := (q.comap f) ^ n) (q ^ n)
      (IsScalarTower.toAlgHom k S T) (by exact Ideal.le_comap_pow _ n)) hb).toLinearEquiv⟩
  have e2 : Nonempty ((S' ⧸ (q.comap g) ^ n) ≃ₗ[k] (T ⧸ q ^ n)) := by
    letI : Algebra S' T := g.toAlgebra
    haveI : IsScalarTower k S' T := IsScalarTower.of_algebraMap_eq (fun a => hfg a)
    haveI : Algebra.Etale S' T := hg
    have hb := trunc_bij (k := k) (S := S') (T := T) (q.comap g) q rfl
      hT hq1 n
    exact ⟨(AlgEquiv.ofBijective (Ideal.quotientMapₐ (I := (q.comap g) ^ n) (q ^ n)
      (IsScalarTower.toAlgHom k S' T) (by exact Ideal.le_comap_pow _ n)) hb).toLinearEquiv⟩
  obtain ⟨e1⟩ := e1
  obtain ⟨e2⟩ := e2
  exact ⟨e1.trans e2.symm⟩

end TwoEtale


section GeomNode

open MvPolynomial

variable {k : Type*} [Field k]

theorem geom_node_dims {S Cr : Type*} [CommRing S] [Algebra k S] [CommRing Cr]
    (φ : S →+* Cr)
    (ψ : (MvPolynomial (Fin 2) k ⧸ Ideal.span {X 0 * X 1 - C 0}) →+* Cr)
    (Q : Ideal Cr) [Q.IsPrime] (hφ : φ.Etale) (hψ : ψ.Etale)
    (hcompat : ∀ a : k, φ (algebraMap k S a) =
      ψ (algebraMap k (MvPolynomial (Fin 2) k ⧸ Ideal.span {X 0 * X 1 - C 0}) a))
    (hT : ∀ t : Cr, ∃ a : k, t - φ (algebraMap k S a) ∈ Q)
    (hX : ∀ j, Ideal.Quotient.mk _ (X j) ∈ Q.comap ψ) :
    (∀ z : S, ∃ a : k, z - algebraMap k S a ∈ Q.comap φ) ∧ (1 : S) ∉ Q.comap φ ∧
      ∀ N : ℕ, FiniteDimensional k (S ⧸ (Q.comap φ) ^ (N + 1)) ∧
        finrank k (S ⧸ (Q.comap φ) ^ (N + 1)) = 2 * N + 1 := by
  have hq1 : (1 : Cr) ∉ Q := fun h => (Ideal.IsPrime.ne_top inferInstance)
    ((Ideal.eq_top_iff_one _).mpr h)
  refine ⟨fun z => ?_, fun h => hq1 (by simpa using h), fun N => ?_⟩
  · obtain ⟨a, ha⟩ := hT (φ z)
    exact ⟨a, by rw [Ideal.mem_comap, map_sub]; exact ha⟩
  set p0 : Ideal (MvPolynomial (Fin 2) k ⧸ (Ideal.span {X 0 * X 1 - C 0} : Ideal (MvPolynomial (Fin 2) k))) := (Ideal.span (Set.range X) : Ideal (MvPolynomial (Fin 2) k)).map (Ideal.Quotient.mkₐ k (Ideal.span {X 0 * X 1 - C 0} : Ideal (MvPolynomial (Fin 2) k)))
  have hFP : (Ideal.span {X 0 * X 1 - C 0} : Ideal (MvPolynomial (Fin 2) k)) ≤ (Ideal.span (Set.range X) : Ideal (MvPolynomial (Fin 2) k)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have : (X 0 * X 1 - C 0 : MvPolynomial (Fin 2) k) = X 0 * X 1 := by simp
    rw [SetLike.mem_coe, this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have hp0max : p0.IsMaximal := by
    refine isMaximal_of_res (k := k) p0 (fun w => ?_) ?_
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {X 0 * X 1 - C 0} : Ideal (MvPolynomial (Fin 2) k)) w
      obtain ⟨a, ha⟩ := res_span_X f
      refine ⟨a, ?_⟩
      rw [← AlgHom.commutes (Ideal.Quotient.mkₐ k (Ideal.span {X 0 * X 1 - C 0} : Ideal (MvPolynomial (Fin 2) k))), ← map_sub]
      exact Ideal.mem_map_of_mem _ ha
    · intro h1
      have : Ideal.Quotient.mk (Ideal.span {X 0 * X 1 - C 0} : Ideal (MvPolynomial (Fin 2) k)) 1 ∈ (Ideal.span (Set.range X) : Ideal (MvPolynomial (Fin 2) k)).map (Ideal.Quotient.mk (Ideal.span {X 0 * X 1 - C 0} : Ideal (MvPolynomial (Fin 2) k))) := by
        rw [map_one]; exact h1
      rw [Ideal.mem_quotient_iff_mem hFP] at this
      have h0 : constantCoeff (1 : MvPolynomial (Fin 2) k) = 0 := by
        have hle : (Ideal.span (Set.range X) : Ideal (MvPolynomial (Fin 2) k)) ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k) :=
          Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp)
        exact hle this
      simp at h0
  have hcomap : Q.comap ψ = p0 := by
    refine (hp0max.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hX j
  obtain ⟨e⟩ := trunc_equiv (k := k) φ ψ hφ hψ hcompat Q hq1 hT (N + 1)
  rw [hcomap] at e
  have e2 := (DoubleQuot.quotQuotEquivQuotSupₐ k (Ideal.span {X 0 * X 1 - C 0} : Ideal (MvPolynomial (Fin 2) k)) ((Ideal.span (Set.range X) : Ideal (MvPolynomial (Fin 2) k)) ^ (N + 1))).toLinearEquiv
  rw [Ideal.map_pow] at e2
  have e3 := e.trans e2
  obtain ⟨hfd, hup⟩ := node_upper (k := k) N
  haveI : FiniteDimensional k (S ⧸ (Q.comap φ) ^ (N + 1)) := LinearEquiv.finiteDimensional e3.symm
  refine ⟨this, le_antisymm ?_ ?_⟩
  · rw [e3.finrank_eq]; exact hup
  · rw [e3.finrank_eq]; exact node_lower N

end GeomNode


section Descent

open MvPolynomial

variable {κ k σ : Type*} [Field κ] [Field k] [Algebra κ k]

/-- Coefficientwise application of a `κ`-linear functional `k → κ` (raw function). -/
noncomputable def coeffProjFun (l : k →ₗ[κ] κ) (P : MvPolynomial σ k) : MvPolynomial σ κ :=
  ∑ m ∈ P.support, monomial m (l (P.coeff m))

theorem coeff_coeffProjFun (l : k →ₗ[κ] κ) (P : MvPolynomial σ k) (m : σ →₀ ℕ) :
    (coeffProjFun l P).coeff m = l (P.coeff m) := by
  classical
  unfold coeffProjFun
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

/-- Coefficientwise application of a `κ`-linear functional `k → κ`. -/
noncomputable def coeffProj (l : k →ₗ[κ] κ) : MvPolynomial σ k →+ MvPolynomial σ κ where
  toFun := coeffProjFun l
  map_zero' := by ext m; rw [coeff_coeffProjFun]; simp
  map_add' P Q := by
    ext m; rw [MvPolynomial.coeff_add, coeff_coeffProjFun, coeff_coeffProjFun, coeff_coeffProjFun,
      MvPolynomial.coeff_add, map_add]

theorem coeff_coeffProj (l : k →ₗ[κ] κ) (P : MvPolynomial σ k) (m : σ →₀ ℕ) :
    (coeffProj l P).coeff m = l (P.coeff m) := coeff_coeffProjFun l P m

theorem coeffProj_map_mul (l : k →ₗ[κ] κ) (r : MvPolynomial σ κ) (P : MvPolynomial σ k) :
    coeffProj l (map (algebraMap κ k) r * P) = r * coeffProj l P := by
  classical
  ext m
  rw [coeff_coeffProj, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_coeffProj, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem exists_decomp (h : MvPolynomial σ k) :
    ∃ (n : ℕ) (w : Fin n → k) (l : Fin n → (k →ₗ[κ] κ)),
      h = ∑ β, C (w β) * map (algebraMap κ k) (coeffProj (l β) h) := by
  classical
  let W : Submodule κ k := Submodule.span κ ((fun m => h.coeff m) '' (h.support : Set (σ →₀ ℕ)))
  haveI : FiniteDimensional κ W :=
    FiniteDimensional.span_of_finite κ (Set.Finite.image _ h.support.finite_toSet)
  let bW := Module.finBasis κ W
  have hext : ∀ β, ∃ g : k →ₗ[κ] κ, g.comp W.subtype = bW.coord β :=
    fun β => LinearMap.exists_extend (bW.coord β)
  choose l hl using hext
  refine ⟨_, fun β => (bW β : k), l, ?_⟩
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_coeffProj]
  by_cases hm : m ∈ h.support
  · have hmem : h.coeff m ∈ W := Submodule.subset_span ⟨m, hm, rfl⟩
    have hsum := bW.sum_repr ⟨h.coeff m, hmem⟩
    have hco : ∀ β, l β (h.coeff m) = bW.repr ⟨h.coeff m, hmem⟩ β := by
      intro β
      have := congrArg (fun F => F ⟨h.coeff m, hmem⟩) (hl β)
      simpa using this
    have := congrArg Subtype.val hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    conv_lhs => rw [← this]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hco, Algebra.smul_def, mul_comm]
  · rw [notMem_support_iff.mp hm]
    simp

/-- Descent of fibre generators from `k[x]` to `κ[x]`. -/
theorem descend_field (M : Ideal (MvPolynomial σ k)) (h : MvPolynomial σ k) (hh : h ∉ M)
    {ι : Type*} [Fintype ι] (f : ι → MvPolynomial σ κ) (Sg : Set (MvPolynomial σ κ))
    (hS : ∀ g ∈ Sg, h * map (algebraMap κ k) g ∈
      Ideal.span (Set.range (fun i => map (algebraMap κ k) (f i)))) :
    ∃ H : MvPolynomial σ κ, H ∉ M.comap (map (algebraMap κ k)) ∧
      ∀ g ∈ Sg, H * g ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨n, w, l, hdec⟩ := exists_decomp (κ := κ) h
  have hex : ∃ β, coeffProj (l β) h ∉ M.comap (map (algebraMap κ k)) := by
    by_contra hcon
    push Not at hcon
    apply hh
    rw [hdec]
    exact Ideal.sum_mem _ fun β _ => Ideal.mul_mem_left _ _ (hcon β)
  obtain ⟨β, hβ⟩ := hex
  refine ⟨coeffProj (l β) h, hβ, fun g hg => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hS g hg)
  have e := congrArg (coeffProj (l β)) hc
  rw [mul_comm h, coeffProj_map_mul, map_sum] at e
  rw [mul_comm, ← e]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [mul_comm, coeffProj_map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

end Descent


section DescentA

open MvPolynomial

theorem exists_common_denom {R K σ : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (T : Finset (MvPolynomial σ K)) :
    ∃ d : R, d ≠ 0 ∧ ∀ P ∈ T, ∃ P' : MvPolynomial σ R,
      map (algebraMap R K) P' = C (algebraMap R K d) * P := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (T.biUnion fun P => P.support.image P.coeff)
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, fun P hP => ?_⟩
  have hr : ∀ m, ∃ r : R, algebraMap R K r = (b : R) • P.coeff m := by
    intro m
    by_cases hm : m ∈ P.support
    · exact hb _ (Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩)
    · exact ⟨0, by rw [notMem_support_iff.mp hm, smul_zero, map_zero]⟩
  choose r hr using hr
  refine ⟨∑ m ∈ P.support, monomial m (r m), ?_⟩
  ext m
  rw [coeff_map, coeff_sum, coeff_C_mul]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rw [hr, Algebra.smul_def]
  · rw [notMem_support_iff.mp hm, map_zero, mul_zero]

/-- Descent from the geometric fibre `k[x]` to `A[x] mod p`. -/
theorem descend_A {A k σ : Type*} [CommRing A] [IsNoetherianRing A] [Field k] [Algebra A k]
    [Finite σ] (p : Ideal A) [p.IsPrime] (hker : RingHom.ker (algebraMap A k) = p)
    (M : Ideal (MvPolynomial σ k)) (h : MvPolynomial σ k) (hh : h ∉ M)
    {ι : Type*} [Fintype ι] (F : ι → MvPolynomial σ A) (I : Ideal (MvPolynomial σ A))
    (hI : ∀ x ∈ I, h * map (algebraMap A k) x ∈
      Ideal.span (Set.range (fun i => map (algebraMap A k) (F i)))) :
    ∃ H : MvPolynomial σ A, map (algebraMap A k) H ∉ M ∧
      ∀ x ∈ I, H * x ∈ Ideal.span (Set.range F) ⊔ p.map (algebraMap A (MvPolynomial σ A)) := by
  classical
  let κ := FractionRing (A ⧸ p)
  let j : A ⧸ p →+* k := Ideal.Quotient.lift p (algebraMap A k)
    (fun a ha => by rw [← hker] at ha; exact ha)
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hker]
    exact hz
  letI : Algebra κ k := (IsFractionRing.lift hj).toAlgebra
  let ρ : A →+* κ := (algebraMap (A ⧸ p) κ).comp (Ideal.Quotient.mk p)
  have hρk : (algebraMap κ k).comp ρ = algebraMap A k := by
    ext a
    change IsFractionRing.lift hj (algebraMap (A ⧸ p) κ (Ideal.Quotient.mk p a)) = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  have hcomp : ∀ x : MvPolynomial σ A,
      map (algebraMap κ k) (map ρ x) = map (algebraMap A k) x := by
    intro x; rw [map_map, hρk]
  have hkerρ : RingHom.ker ρ = p := by
    ext a
    rw [RingHom.mem_ker]
    change algebraMap (A ⧸ p) κ (Ideal.Quotient.mk p a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ p) κ), Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨Hκ, hHκ, hHκS⟩ := descend_field (κ := κ) M h hh (fun i => map ρ (F i))
    (map ρ '' (I : Set (MvPolynomial σ A))) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hcomp]
      simpa only [hcomp] using hI x hx)
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have hrel : ∀ x ∈ s, ∃ c : ι → MvPolynomial σ κ,
      ∑ i, c i * map ρ (F i) = Hκ * map ρ x := by
    intro x hx
    exact Ideal.mem_span_range_iff_exists_fun.mp
      (hHκS _ ⟨x, hs ▸ Ideal.subset_span hx, rfl⟩)
  choose! c hc using hrel
  obtain ⟨d, hd0, hd⟩ := exists_common_denom (R := A ⧸ p) (K := κ)
    (insert Hκ (s.biUnion fun x => Finset.univ.image (c x)))
  obtain ⟨Hp, hHp⟩ := hd Hκ (Finset.mem_insert_self _ _)
  have hcp : ∀ x ∈ s, ∀ i, ∃ P' : MvPolynomial σ (A ⧸ p),
      map (algebraMap (A ⧸ p) κ) P' = C (algebraMap (A ⧸ p) κ d) * c x i := fun x hx i =>
    hd _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩))
  choose! cp hcp using hcp
  have hsurj : Function.Surjective (map (Ideal.Quotient.mk p) : MvPolynomial σ A → _) :=
    map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨H, hH⟩ := hsurj Hp
  choose! cA hcA using fun (x : MvPolynomial σ A) (i : ι) => hsurj (cp x i)
  have hmapρ : ∀ y : MvPolynomial σ A,
      map ρ y = map (algebraMap (A ⧸ p) κ) (map (Ideal.Quotient.mk p) y) := by
    intro y; rw [map_map]
  have hHρ : map ρ H = C (algebraMap (A ⧸ p) κ d) * Hκ := by rw [hmapρ, hH, hHp]
  have hkerι : RingHom.ker (map ρ : MvPolynomial σ A →+* MvPolynomial σ κ) =
      p.map (algebraMap A (MvPolynomial σ A)) := by
    rw [ker_map, hkerρ]; rfl
  refine ⟨H, ?_, ?_⟩
  · intro hmem
    apply hHκ
    rw [Ideal.mem_comap]
    rw [← hcomp, hHρ, map_mul, map_C] at hmem
    have hunit : algebraMap κ k (algebraMap (A ⧸ p) κ d) ≠ 0 := by
      change IsFractionRing.lift hj (algebraMap (A ⧸ p) κ d) ≠ 0
      rw [IsFractionRing.lift_algebraMap]
      exact fun h0 => hd0 (hj (h0.trans (map_zero j).symm))
    have := M.mul_mem_left (C (algebraMap κ k (algebraMap (A ⧸ p) κ d))⁻¹) hmem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hunit, map_one, one_mul] at this
  · have hgen : ∀ x ∈ s, H * x ∈ Ideal.span (Set.range F) ⊔ p.map (algebraMap A (MvPolynomial σ A)) := by
      intro x hx
      have hdiff : H * x - ∑ i, cA x i * F i ∈ p.map (algebraMap A (MvPolynomial σ A)) := by
        rw [← hkerι, RingHom.mem_ker, map_sub, map_mul, hHρ, map_sum]
        have : ∀ i, map ρ (cA x i * F i) = C (algebraMap (A ⧸ p) κ d) * (c x i * map ρ (F i)) := by
          intro i
          rw [map_mul, hmapρ (cA x i), hcA, hcp x hx i, mul_assoc]
        simp only [this, ← Finset.mul_sum, hc x hx]
        ring
      have hsum : ∑ i, cA x i * F i ∈ Ideal.span (Set.range F) :=
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have := Submodule.add_mem_sup hsum hdiff
      rwa [add_sub_cancel] at this
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hgen y hy
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hb

end DescentA


section KLevel

open MvPolynomial

variable {A B k : Type*} [CommRing A] [CommRing B] [Algebra A B] [Field k] [Algebra A k]

theorem span_X_sub_C_res {σ : Type*} (a : σ → k) (f : MvPolynomial σ k) :
    f - C (eval a f) ∈ Ideal.span (Set.range fun i => (X i - C (a i) : MvPolynomial σ k)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have e : p + q - C (eval a (p + q)) = (p - C (eval a p)) + (q - C (eval a q)) := by
      simp only [map_add]; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have e : p * X i - C (eval a (p * X i)) =
        (p - C (eval a p)) * X i + C (eval a p) * (X i - C (a i)) := by
      simp only [map_mul, eval_X]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

/-- Base change of a presentation to the geometric fibre. -/
noncomputable def tensorPolyMap {σ : Type*} (π : MvPolynomial σ A →ₐ[A] B) :
    MvPolynomial σ k →ₐ[k] TensorProduct A k B :=
  (Algebra.TensorProduct.map (AlgHom.id k k) π).comp
    (MvPolynomial.algebraTensorAlgEquiv A k).symm.toAlgHom

theorem tensorPolyMap_map {σ : Type*} (π : MvPolynomial σ A →ₐ[A] B) (f : MvPolynomial σ A) :
    tensorPolyMap (k := k) π (map (algebraMap A k) f) = (1 : k) ⊗ₜ π f := by
  simp [tensorPolyMap]

theorem tensorPolyMap_surjective {σ : Type*} (π : MvPolynomial σ A →ₐ[A] B)
    (hπ : Function.Surjective π) : Function.Surjective (tensorPolyMap (k := k) π) := by
  intro z
  obtain ⟨w, rfl⟩ := Algebra.TensorProduct.map_surjective (AlgHom.id k k) π
    (fun x => ⟨x, rfl⟩) hπ z
  exact ⟨MvPolynomial.algebraTensorAlgEquiv A k w, by simp [tensorPolyMap]⟩

theorem tensorPolyMap_ker {σ : Type*} (π : MvPolynomial σ A →ₐ[A] B)
    (hπ : Function.Surjective π) :
    RingHom.ker (tensorPolyMap (k := k) π) =
      (RingHom.ker π).map (map (algebraMap A k) : MvPolynomial σ A →+* MvPolynomial σ k) := by
  set e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) A k
  have h1 : RingHom.ker (tensorPolyMap (k := k) π) =
      (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A k) π)).comap
        (e.symm : MvPolynomial σ k →+* TensorProduct A k (MvPolynomial σ A)) := by
    ext x; rw [RingHom.mem_ker, Ideal.mem_comap, RingHom.mem_ker]; rfl
  rw [h1, Algebra.TensorProduct.lTensor_ker _ hπ]
  have hc := Ideal.comap_symm
    (I := Ideal.map (Algebra.TensorProduct.includeRight :
      MvPolynomial σ A →ₐ[A] TensorProduct A k (MvPolynomial σ A)) (RingHom.ker π)) e.toRingEquiv
  refine hc.trans ?_
  change Ideal.map (e.toRingEquiv : TensorProduct A k (MvPolynomial σ A) →+* MvPolynomial σ k)
    (Ideal.map ((Algebra.TensorProduct.includeRight :
      MvPolynomial σ A →ₐ[A] TensorProduct A k (MvPolynomial σ A)) :
        MvPolynomial σ A →+* TensorProduct A k (MvPolynomial σ A)) (RingHom.ker π)) = _
  rw [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro f
  simp [e]

end KLevel


section KCore

open MvPolynomial

variable {A B k : Type*} [CommRing A] [CommRing B] [Algebra A B] [Field k] [Algebra A k]

theorem fibre_core_k {m : ℕ} (π : MvPolynomial (Fin (m + 1)) A →ₐ[A] B)
    (hπ : Function.Surjective π) (P' : Ideal (TensorProduct A k B))
    (hres : ∀ z : TensorProduct A k B, ∃ a : k, z - algebraMap k _ a ∈ P') (h1 : (1 : TensorProduct A k B) ∉ P')
    (hdim : ∀ N : ℕ, FiniteDimensional k (TensorProduct A k B ⧸ P' ^ (N + 1)) ∧
      finrank k (TensorProduct A k B ⧸ P' ^ (N + 1)) = 2 * N + 1) :
    ∃ F : Fin m → MvPolynomial (Fin (m + 1)) A, (∀ i, π (F i) = 0) ∧
      ∃ h : MvPolynomial (Fin (m + 1)) k, h ∉ P'.comap (tensorPolyMap (k := k) π) ∧
        ∀ x, π x = 0 → h * map (algebraMap A k) x ∈
          Ideal.span (Set.range fun i => map (algebraMap A k) (F i)) := by
  classical
  set πk := tensorPolyMap (k := k) π
  set M := P'.comap πk
  set I := RingHom.ker πk
  have hC : ∀ c : k, πk (C c) = algebraMap k _ c := fun c => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  choose a ha using fun i : Fin (m + 1) => hres (πk (X i))
  set y : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k := fun i => X i - C (a i)
  have hres' : ∀ w, ∃ c : k, w - algebraMap k _ c ∈ M := by
    intro w
    obtain ⟨c, hc⟩ := hres (πk w)
    exact ⟨c, by rw [Ideal.mem_comap, map_sub, AlgHom.commutes]; exact hc⟩
  have hM1 : (1 : MvPolynomial (Fin (m + 1)) k) ∉ M := by
    rw [Ideal.mem_comap, map_one]; exact h1
  have hM : M = Ideal.span (Set.range y) := by
    have hmax : (Ideal.span (Set.range y)).IsMaximal := by
      refine isMaximal_of_res (k := k) _ (fun w => ⟨eval a w, ?_⟩) ?_
      · rw [MvPolynomial.algebraMap_eq]; exact span_X_sub_C_res a w
      · intro hmem
        have hle : Ideal.span (Set.range y) ≤ RingHom.ker (eval a) := by
          rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp [y]
        have := hle hmem
        simp at this
    refine (hmax.eq_of_le (fun ht => hM1 (by rw [ht]; exact Submodule.mem_top)) ?_).symm
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, hC]
    exact ha i
  set G : Set (MvPolynomial (Fin (m + 1)) k) := map (algebraMap A k) '' (RingHom.ker π : Set _)
  have hG0 : (0 : MvPolynomial (Fin (m + 1)) k) ∈ G := ⟨0, by simp, map_zero _⟩
  have hGI : Ideal.span G = I := (tensorPolyMap_ker (k := k) π hπ).symm
  have hsurj := tensorPolyMap_surjective (k := k) π hπ
  have hdim' : ∀ N : ℕ, FiniteDimensional k (MvPolynomial (Fin (m + 1)) k ⧸ (I ⊔ M ^ (N + 1))) ∧
      finrank k (MvPolynomial (Fin (m + 1)) k ⧸ (I ⊔ M ^ (N + 1))) = 2 * N + 1 := by
    intro N
    let ψN := (Ideal.Quotient.mkₐ k (P' ^ (N + 1))).comp πk
    have hψs : Function.Surjective ψN :=
      (Ideal.Quotient.mkₐ_surjective k _).comp hsurj
    have hker : RingHom.ker ψN = I ⊔ M ^ (N + 1) := by
      have e1 : RingHom.ker ψN = (P' ^ (N + 1)).comap πk := by
        ext x; rw [RingHom.mem_ker, Ideal.mem_comap]
        change Ideal.Quotient.mkₐ k (P' ^ (N + 1)) (πk x) = 0 ↔ _
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      have e2 : P' ^ (N + 1) = (M ^ (N + 1)).map πk := by
        rw [Ideal.map_pow, Ideal.map_comap_of_surjective _ hsurj]
      rw [e1, e2, Ideal.comap_map_of_surjective _ hsurj, sup_comm, ← RingHom.ker_eq_comap_bot]
    let e := (Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hψs)
    obtain ⟨hfd, hd⟩ := hdim N
    exact ⟨LinearEquiv.finiteDimensional e.toLinearEquiv.symm, by rw [e.toLinearEquiv.finrank_eq]; exact hd⟩
  obtain ⟨f, hfG, h, hhM, hh⟩ := fibre_gens_core (k := k) M I m y hM hres' hM1 G hG0 hGI hdim'
  choose F hFker hFf using hfG
  refine ⟨F, fun i => hFker i, h, hhM, fun x hx => ?_⟩
  have hxI : map (algebraMap A k) x ∈ I := by
    rw [RingHom.mem_ker, tensorPolyMap_map, hx, TensorProduct.tmul_zero]
  have := hh _ hxI
  have hrange : (Set.range fun i => map (algebraMap A k) (F i)) = Set.range f := by
    congr 1; funext i; exact hFf i
  rwa [hrange]

end KCore

section Residue

theorem isMaximal_of_rational {k N : Type*} [Field k] [CommRing N] [Algebra k N]
    (p : Ideal N) (hp : ∀ s : N, ∃ a : k, s - algebraMap k N a ∈ p) (hp1 : (1 : N) ∉ p) :
    p.IsMaximal := by
  have hne : p ≠ ⊤ := fun h => hp1 (h ▸ Submodule.mem_top)
  apply Ideal.Quotient.maximal_of_isField
  refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, fun {y} hy => ?_⟩
  · exact hne (Ideal.Quotient.zero_eq_one_iff.mp h)
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hp s
    have hs : Ideal.Quotient.mk p s = Ideal.Quotient.mk p (algebraMap k N a) :=
      Ideal.Quotient.eq.mpr ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hy
      rw [hs, map_zero, map_zero]
    refine ⟨Ideal.Quotient.mk p (algebraMap k N a⁻¹), ?_⟩
    rw [hs, ← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]

theorem residue_rational_of_etale {k N C : Type*} [Field k] [IsAlgClosed k] [CommRing N]
    [Algebra k N] [Algebra.FiniteType k N] [CommRing C] [Algebra N C] [Algebra k C]
    [IsScalarTower k N C] [Algebra.Etale N C] (p : Ideal N)
    (hp : ∀ s : N, ∃ a : k, s - algebraMap k N a ∈ p) (hp1 : (1 : N) ∉ p)
    (Q : Ideal C) [Q.IsPrime] (hQ : Q.comap (algebraMap N C) = p) :
    ∀ t : C, ∃ a : k, t - algebraMap k C a ∈ Q := by
  intro t
  have hmax : p.IsMaximal := isMaximal_of_rational p hp hp1
  letI : Field (N ⧸ p) := Ideal.Quotient.field p
  have hsurj : Function.Surjective (Algebra.ofId k (N ⧸ p)) := by
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hp s
    exact ⟨a, (Ideal.Quotient.eq.mpr ha).symm⟩
  have h1 : Algebra.FormallyUnramified k (N ⧸ p) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId k (N ⧸ p)) hsurj
  let I : Ideal C := p.map (algebraMap N C)
  have hIQ : I ≤ Q := Ideal.map_le_iff_le_comap.mpr hQ.ge
  have h2 : Algebra.FormallyUnramified (N ⧸ p) (C ⧸ I) := inferInstance
  have _ := IsScalarTower.of_algebraMap_eq (R := k) (S := N ⧸ p) (A := C ⧸ I) fun a => by
    change Ideal.Quotient.mk I (algebraMap k C a) =
      Ideal.Quotient.mk I (algebraMap N C (algebraMap k N a))
    rw [IsScalarTower.algebraMap_apply k N C]
  have h3 : Algebra.FormallyUnramified k (C ⧸ I) := Algebra.FormallyUnramified.comp k (N ⧸ p) _
  have hftC : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := N) inferInstance inferInstance
  have h4 : Algebra.FiniteType k (C ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
  let mk : C →+* C ⧸ I := Ideal.Quotient.mk I
  let Q' : Ideal (C ⧸ I) := Q.map mk
  have hker : RingHom.ker mk ≤ Q := by
    rw [Ideal.mk_ker]; exact hIQ
  have hQ' : Q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  let Aₗ := Localization.AtPrime Q'
  have h5 : Algebra.FormallyUnramified k Aₗ :=
    Algebra.FormallyUnramified.comp k (C ⧸ I) Aₗ
  have h6 : Algebra.EssFiniteType k Aₗ := Algebra.EssFiniteType.comp k (C ⧸ I) Aₗ
  obtain ⟨a, ha⟩ := (Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing k Aₗ).2
    (algebraMap (C ⧸ I) Aₗ (mk t))
  refine ⟨a, ?_⟩
  have hx : algebraMap (C ⧸ I) Aₗ (mk (t - algebraMap k C a)) = 0 := by
    rw [map_sub, map_sub, ← ha, IsScalarTower.algebraMap_apply k (C ⧸ I) Aₗ,
      show mk (algebraMap k C a) = algebraMap k (C ⧸ I) a from rfl, sub_self]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff Q'.primeCompl Aₗ _).mp hx
  have hmem : mk (t - algebraMap k C a) ∈ Q' := by
    have : m * mk (t - algebraMap k C a) ∈ Q' := hm0 ▸ Q'.zero_mem
    exact (hQ'.mem_or_mem this).resolve_left hm
  obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem
  have hd : y - (t - algebraMap k C a) ∈ RingHom.ker mk := by
    rw [RingHom.mem_ker, map_sub, hyx, sub_self]
  have := Q.sub_mem hy (hker hd)
  simpa using this

end Residue

section Final

open MvPolynomial

theorem node_comap_res {k Cr : Type*} [Field k] [CommRing Cr]
    (ψ : (MvPolynomial (Fin 2) k ⧸ Ideal.span {X 0 * X 1 - C 0}) →+* Cr) (Q : Ideal Cr)
    (hX : ∀ j, Ideal.Quotient.mk _ (X j) ∈ Q.comap ψ) :
    ∀ s, ∃ a : k, s - algebraMap k _ a ∈ Q.comap ψ := by
  intro s
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨a, ha⟩ := res_span_X f
  refine ⟨a, ?_⟩
  have hle : Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) ≤
      (Q.comap ψ).comap (Ideal.Quotient.mk _) := by
    rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hX j
  have := hle ha
  rwa [Ideal.mem_comap, map_sub, Ideal.Quotient.mk_algebraMap] at this

end Final

end ParshinFibre.NodeFibre

namespace ParshinFibre.NodeFibre

open ParshinFibre.NodeSpec

/-- N2f: fibre generators at a geometric node. -/
theorem fibreGen : ParshinFibre.NodeSpec.FibreGenStmt := by
  intro E A B _ _ _ _ _ _ _ _ _ P _ _ hnode m π hπ
  obtain ⟨k, _, _, _, P', hP', hP'P, Cr, _, φ, ψ, Q, hQ, hφ, hψ, hcompat, hQP', hX⟩ := hnode
  have hT : ∀ t : Cr, ∃ a : k, t - φ (algebraMap k (TensorProduct A k B) a) ∈ Q := by
    letI : Algebra (ParshinFibre.NodeRing (0 : k)) Cr := ψ.toAlgebra
    letI : Algebra k Cr := (ψ.comp (algebraMap k _)).toAlgebra
    haveI : IsScalarTower k (ParshinFibre.NodeRing (0 : k)) Cr := ⟨fun x y z => by
      rw [Algebra.smul_def (x • y) z, Algebra.smul_def x (y • z), Algebra.smul_def y z,
        Algebra.smul_def x y, map_mul, ← mul_assoc]
      rfl⟩
    haveI : Algebra.Etale (ParshinFibre.NodeRing (0 : k)) Cr := hψ
    have h1 : (1 : ParshinFibre.NodeRing (0 : k)) ∉ Q.comap ψ := by
      rw [Ideal.mem_comap, map_one]
      exact fun h => (Ideal.IsPrime.ne_top hQ) ((Ideal.eq_top_iff_one _).mpr h)
    intro t
    obtain ⟨a, ha⟩ := residue_rational_of_etale (Q.comap ψ) (node_comap_res ψ Q hX) h1 Q rfl t
    exact ⟨a, by rw [hcompat]; exact ha⟩
  obtain ⟨hres, h1, hdim⟩ := geom_node_dims (S := TensorProduct A k B) φ ψ Q hφ hψ hcompat hT hX
  rw [hQP'] at hres h1 hdim
  obtain ⟨F, hF, h, hhM, hh⟩ := fibre_core_k π hπ P' hres h1 hdim
  have hker : RingHom.ker (algebraMap A k) = P.comap (algebraMap A B) := by
    have key : ∀ a : A, Algebra.TensorProduct.includeRight.toRingHom (algebraMap A B a) =
        algebraMap k (TensorProduct A k B) (algebraMap A k a) := by
      intro a
      change Algebra.TensorProduct.includeRight (algebraMap A B a) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A k (TensorProduct A k B)]
    ext a
    rw [RingHom.mem_ker, Ideal.mem_comap, ← hP'P, Ideal.mem_comap, key]
    constructor
    · intro ha; rw [ha, map_zero]; exact P'.zero_mem
    · intro ha
      by_contra hne
      have hu : IsUnit (algebraMap k (TensorProduct A k B) (algebraMap A k a)) :=
        (IsUnit.mk0 _ hne).map _
      exact (Ideal.IsPrime.ne_top hP') (Ideal.eq_top_of_isUnit_mem _ ha hu)
  obtain ⟨H, hHM, hH⟩ := descend_A (P.comap (algebraMap A B)) hker _ h hhM F (RingHom.ker π)
    (fun x hx => hh x hx)
  refine ⟨H, F, ?_, hF, fun x hx => hH x hx⟩
  intro hHq
  apply hHM
  rw [Ideal.mem_comap, tensorPolyMap_map]
  rw [Ideal.mem_comap, ← hP'P, Ideal.mem_comap] at hHq
  exact hHq

end ParshinFibre.NodeFibre
