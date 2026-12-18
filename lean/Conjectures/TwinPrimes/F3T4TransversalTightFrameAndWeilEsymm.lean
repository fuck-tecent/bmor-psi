import Mathlib

theorem Conjectures.TwinPrimes.F3T4TransversalTightFrameAndWeilEsymm : ((∀ (G M : Type) [CommGroup G] [Fintype G] [Fintype M]
   (U : Subgroup G) (iota : M → G) (chi : G →* ℂ),
  Function.Bijective (fun m : M => QuotientGroup.mk (s := U) (iota m)) →
  (∀ u : G, u ∈ U → chi u = 1) →
  (Finset.univ : Finset G).sum (fun g => chi g) = 0 →
  (Finset.univ : Finset M).sum (fun m => chi (iota m)) = 0) ∧
(∀ (M A B : Type) [Fintype M] [DecidableEq M]
   (Cs : Finset B) (B0 : Finset A) (psi : B → M → ℂ) (phi : A → M → ℂ) (u : M → ℂ),
  (∀ c ∈ Cs, ∀ m : M, ‖psi c m‖ = 1) →
  (∀ m1 m2 : M,
    B0.sum (fun chi => star (phi chi m1) * phi chi m2) =
      if m1 = m2 then (Fintype.card M : ℂ) else 0) →
  B0.sum (fun chi => ‖(Finset.univ : Finset M).sum (fun m => u m * star (phi chi m))‖ ^ 2) =
    (Fintype.card M : ℝ) * (Finset.univ : Finset M).sum (fun m => ‖u m‖ ^ 2) ∧
  Cs.sum (fun c => B0.sum (fun chi =>
    ‖(Finset.univ : Finset M).sum (fun m => u m * star (psi c m * phi chi m))‖ ^ 2)) =
    (Cs.card : ℝ) * (Fintype.card M : ℝ) * (Finset.univ : Finset M).sum (fun m => ‖u m‖ ^ 2)) ∧
(∀ (n h : ℕ) (alpha : Fin n → ℂ) (r : ℝ),
  0 ≤ r →
  (∀ i : Fin n, ‖alpha i‖ ≤ r) →
  ‖((Finset.univ : Finset (Fin n)).powersetCard h).sum
      (fun s => s.prod (fun i => alpha i))‖ ≤
    (Nat.choose n h : ℝ) * (r ^ h))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M _ _ _ U iota chi hbij htriv hsum
    classical
    let f : M × U → G := fun p => iota p.1 * p.2.1
    have hf_bij : Function.Bijective f := by
      constructor
      · intro p1 p2 hp
        have hq : QuotientGroup.mk (s := U) (iota p1.1) = QuotientGroup.mk (s := U) (iota p2.1) := by
          rw [QuotientGroup.eq]
          have h1 : (iota p1.1)⁻¹ * iota p2.1 = p1.2.1 * (p2.2.1)⁻¹ := by
            have h2 : iota p1.1 * p1.2.1 = iota p2.1 * p2.2.1 := hp
            calc
              (iota p1.1)⁻¹ * iota p2.1
                  = (iota p1.1)⁻¹ * (iota p2.1 * p2.2.1) * (p2.2.1)⁻¹ := by group
              _ = (iota p1.1)⁻¹ * (iota p1.1 * p1.2.1) * (p2.2.1)⁻¹ := by rw [← h2]
              _ = p1.2.1 * (p2.2.1)⁻¹ := by group
          rw [h1]
          exact U.mul_mem p1.2.2 (U.inv_mem p2.2.2)
        have hm : p1.1 = p2.1 := hbij.1 hq
        have hu : p1.2 = p2.2 := by
          apply Subtype.ext
          have h2 : iota p1.1 * p1.2.1 = iota p1.1 * p2.2.1 := by
            simpa [f, hm] using hp
          exact mul_left_cancel h2
        exact Prod.ext hm hu
      · intro g
        obtain ⟨m, hm⟩ := hbij.2 (QuotientGroup.mk (s := U) g)
        have hmem : (iota m)⁻¹ * g ∈ U := (QuotientGroup.eq).1 hm
        refine ⟨(m, ⟨(iota m)⁻¹ * g, hmem⟩), ?_⟩
        change iota m * ((iota m)⁻¹ * g) = g
        group
    let e : M × U ≃ G := Equiv.ofBijective f hf_bij
    have hfactor : (Finset.univ : Finset G).sum (fun g => chi g) =
        (Fintype.card U : ℂ) * (Finset.univ : Finset M).sum (fun m => chi (iota m)) := by
      have h1 : (Finset.univ : Finset G).sum (fun g => chi g) =
          (Finset.univ : Finset (M × U)).sum (fun p => chi (e p)) := by
        symm
        exact Fintype.sum_equiv e (fun p => chi (e p)) (fun g => chi g) (fun _ => rfl)
      rw [h1]
      have h2 : (Finset.univ : Finset (M × U)).sum (fun p => chi (e p)) =
          (Finset.univ : Finset M).sum (fun m =>
            (Finset.univ : Finset U).sum (fun u => chi (iota m * u.1))) := by
        simpa [e, f] using (Fintype.sum_prod_type (fun p : M × U => chi (iota p.1 * p.2.1)))
      rw [h2]
      have h3 : ∀ m : M, (Finset.univ : Finset U).sum (fun u => chi (iota m * u.1)) =
          (Fintype.card U : ℂ) * chi (iota m) := by
        intro m
        have h3a : ∀ u ∈ (Finset.univ : Finset U), chi (iota m * u.1) = chi (iota m) := by
          intro u _
          rw [map_mul, htriv u.1 u.2, mul_one]
        rw [Finset.sum_congr rfl h3a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [h3]
      rw [← Finset.mul_sum]
    have hcard_pos : 0 < Fintype.card U := by
      have : Nonempty U := ⟨⟨1, U.one_mem⟩⟩
      exact Fintype.card_pos
    have hcard_ne : (Fintype.card U : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
    have hprod_zero :
        (Fintype.card U : ℂ) * (Finset.univ : Finset M).sum (fun m => chi (iota m)) = 0 := by
      rw [← hfactor, hsum]
    exact (mul_eq_zero.mp hprod_zero).resolve_left hcard_ne
  · intro M A B _ _ Cs B0 psi phi u hpsi horth
    have hbase : ∀ v : M → ℂ,
        B0.sum (fun chi => ‖(Finset.univ : Finset M).sum (fun m => v m * star (phi chi m))‖ ^ 2) =
          (Fintype.card M : ℝ) * (Finset.univ : Finset M).sum (fun m => ‖v m‖ ^ 2) := by
      intro v
      apply Complex.ofReal_injective
      have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
        intro z
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hL : ((B0.sum (fun chi =>
            ‖(Finset.univ : Finset M).sum (fun m => v m * star (phi chi m))‖ ^ 2) : ℝ) : ℂ) =
          B0.sum (fun chi =>
            ((Finset.univ : Finset M).sum (fun m1 => v m1 * star (phi chi m1))) *
            ((Finset.univ : Finset M).sum (fun m2 => star (v m2) * phi chi m2))) := by
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro chi _
        rw [hnorm, star_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro m2 _
        rw [star_mul, star_star, mul_comm]
      rw [hL]
      have hL2 :
          B0.sum (fun chi =>
            ((Finset.univ : Finset M).sum (fun m1 => v m1 * star (phi chi m1))) *
            ((Finset.univ : Finset M).sum (fun m2 => star (v m2) * phi chi m2))) =
          (Finset.univ : Finset M).sum (fun m1 =>
            (Finset.univ : Finset M).sum (fun m2 =>
              (v m1 * star (v m2)) * B0.sum (fun chi => star (phi chi m1) * phi chi m2))) := by
        calc
          B0.sum (fun chi =>
              ((Finset.univ : Finset M).sum (fun m1 => v m1 * star (phi chi m1))) *
              ((Finset.univ : Finset M).sum (fun m2 => star (v m2) * phi chi m2)))
              = B0.sum (fun chi =>
                  (Finset.univ : Finset M).sum (fun m1 =>
                    (Finset.univ : Finset M).sum (fun m2 =>
                      (v m1 * star (v m2)) * (star (phi chi m1) * phi chi m2)))) := by
                apply Finset.sum_congr rfl
                intro chi _
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro m1 _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro m2 _
                ring
          _ = (Finset.univ : Finset M).sum (fun m1 =>
                B0.sum (fun chi =>
                  (Finset.univ : Finset M).sum (fun m2 =>
                    (v m1 * star (v m2)) * (star (phi chi m1) * phi chi m2)))) := by
                rw [Finset.sum_comm]
          _ = (Finset.univ : Finset M).sum (fun m1 =>
                (Finset.univ : Finset M).sum (fun m2 =>
                  B0.sum (fun chi =>
                    (v m1 * star (v m2)) * (star (phi chi m1) * phi chi m2)))) := by
                apply Finset.sum_congr rfl
                intro m1 _
                rw [Finset.sum_comm]
          _ = (Finset.univ : Finset M).sum (fun m1 =>
                (Finset.univ : Finset M).sum (fun m2 =>
                  (v m1 * star (v m2)) * B0.sum (fun chi => star (phi chi m1) * phi chi m2))) := by
                apply Finset.sum_congr rfl
                intro m1 _
                apply Finset.sum_congr rfl
                intro m2 _
                rw [← Finset.mul_sum]
      rw [hL2]
      simp_rw [horth]
      have hL3 : (Finset.univ : Finset M).sum (fun m1 =>
            (Finset.univ : Finset M).sum (fun m2 =>
              (v m1 * star (v m2)) * (if m1 = m2 then (Fintype.card M : ℂ) else 0))) =
          (Fintype.card M : ℂ) * (Finset.univ : Finset M).sum (fun m => v m * star (v m)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m1 _
        have hinner : (Finset.univ : Finset M).sum (fun m2 =>
              (v m1 * star (v m2)) * (if m1 = m2 then (Fintype.card M : ℂ) else 0)) =
            (v m1 * star (v m1)) * (Fintype.card M : ℂ) := by
          trans (Finset.univ : Finset M).sum (fun m2 =>
              if m1 = m2 then (v m1 * star (v m2)) * (Fintype.card M : ℂ) else 0)
          · apply Finset.sum_congr rfl
            intro m2 _
            split_ifs <;> simp
          · simp
        rw [hinner, mul_comm]
      rw [hL3]
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      exact (hnorm (v m)).symm
    constructor
    · exact hbase u
    · have hterm : ∀ c ∈ Cs,
          B0.sum (fun chi =>
            ‖(Finset.univ : Finset M).sum (fun m => u m * star (psi c m * phi chi m))‖ ^ 2) =
          (Fintype.card M : ℝ) * (Finset.univ : Finset M).sum (fun m => ‖u m‖ ^ 2) := by
        intro c hc
        let v : M → ℂ := fun m => u m * star (psi c m)
        have heq : B0.sum (fun chi =>
            ‖(Finset.univ : Finset M).sum (fun m => u m * star (psi c m * phi chi m))‖ ^ 2) =
            B0.sum (fun chi =>
              ‖(Finset.univ : Finset M).sum (fun m => v m * star (phi chi m))‖ ^ 2) := by
          apply Finset.sum_congr rfl
          intro chi _
          congr 2
          apply Finset.sum_congr rfl
          intro m _
          dsimp [v]
          rw [map_mul]
          ring
        rw [heq, hbase v]
        congr 1
        apply Finset.sum_congr rfl
        intro m _
        dsimp [v]
        rw [norm_mul, Complex.norm_conj, hpsi c hc m, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  · intro n h alpha r hr halpha
    calc
      ‖((Finset.univ : Finset (Fin n)).powersetCard h).sum (fun s => s.prod (fun i => alpha i))‖
          ≤ ((Finset.univ : Finset (Fin n)).powersetCard h).sum (fun s => ‖s.prod (fun i => alpha i)‖) :=
            norm_sum_le _ _
      _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard h).sum (fun _ => r ^ h) := by
            apply Finset.sum_le_sum
            intro s hs
            rw [Finset.mem_powersetCard] at hs
            rw [norm_prod]
            have hprod : ∀ t : Finset (Fin n), t.prod (fun i => ‖alpha i‖) ≤ r ^ t.card := by
              intro t
              induction t using Finset.induction_on with
              | empty => simp
              | insert a t ha ih =>
                rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
                exact mul_le_mul (halpha a) ih (Finset.prod_nonneg (fun i _ => norm_nonneg _)) hr
            simpa [hs.2] using hprod s
      _ = (Nat.choose n h : ℝ) * (r ^ h) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
