import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SL69
namespace KcShift95.Reduction
open scoped BigOperators
open Classical KcThm26.BadB.Sh
variable {ι ζ T K δ : ℝ} {Λ : ℕ → ℝ}
variable {X : ℝ} {N : ℤ} {Bd : ℕ}
set_option maxHeartbeats 2000000 in
theorem ext_j0_sum {k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ} {c₀ C_F : ℝ}
    (Bad : ℕ → ℝ → Prop)
    (hH : 4 ≤ X) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) (hC_F0 : 0 ≤ C_F) (hcell : CellProp X N δ c₀ C_F)
    (hM_lo : X ^ δ ≤ (M : ℝ)) (hN₀_lo : X ^ δ ≤ (N₀ : ℝ))
    (hHYMN : (N.natAbs : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))
    (hS : ((32 * D * Y ^ 2 : ℕ) : ℝ) ≤ X ^ c₀) :
    let L := Real.log X
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
    let I_N := Finset.Ioc N₁ N₂
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if N ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      N ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 Bd).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 Bd).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range N.natAbs) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ Bad c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        Bad c r)).card
    MHs X k Λ Jp T K →
    K ≤ L →
    ∀ c ∈ C_set, ∀ a ∈ A_Y, ∀ j₁ : ℤ, |j₁| ≤ (G : ℤ) →
      ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (Ncount c a j₁ j₀ : ℝ) ≤
        18 * (NBc c : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) + C_F * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-c₀)) := by
  intro L zE J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp hL2 c hc a ha j₁ hj₁
  have hJp_card : Jp.card = k := hJp.card
  obtain ⟨hcIcc, hcprod⟩ := Finset.mem_filter.mp hc
  obtain ⟨haIcc, haprod⟩ := Finset.mem_filter.mp ha
  obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hcIcc
  obtain ⟨haY, ha4⟩ := Finset.mem_Icc.mp haIcc
  obtain ⟨hsq_c, hcop_cH, -, -, -⟩ :=
    prodCard_props (m := J + 1) (c := c) hH hk hJp.sp2 hJp.lo hJp_card hcprod
  obtain ⟨hsq_a, hcop_aH, -, -, -⟩ := activeProd_props (a := a) hH hk hJp haprod
  have hca_nat : c * a ≤ 32 * D * Y ^ 2 := by
    calc c * a ≤ (8 * D * Y) * (4 * Y) := Nat.mul_le_mul hc8 ha4
      _ = 32 * D * Y ^ 2 := by ring
  have hca_le : ((c * a : ℕ) : ℝ) ≤ X ^ c₀ :=
    le_trans (by exact_mod_cast hca_nat) hS
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hHDYMN : (N.natAbs : ℝ) ≤ (D : ℝ) * Y * M * N₀ := by
    have h0 : (0 : ℝ) ≤ (Y : ℝ) * M * N₀ := by positivity
    nlinarith
  have hCF : 0 ≤ C_F := hC_F0
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG1
  have hM1 : 0 < M := by
    have : (0 : ℝ) < M :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hM_lo
    exact_mod_cast this
  set Bdd : ℝ := (D : ℝ) * Y * M * N₀ *
    (10 / ((G : ℝ) * c * a) + C_F * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-c₀)) with hBdd
  have hBdd0 : 0 ≤ Bdd :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg hCF (by positivity)) (by positivity)))
  let badI : Finset ℕ := (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        Bad c r)
  have hNB : NBc c = badI.card := rfl
  let win : ℕ → ℤ → Prop := fun i j₀ => ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧
    r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧
      (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r ∧ (j₀ : ℝ) + (j₁ : ℝ) * r ≤ 16
  have key : ∀ j₀ : ℤ,
      (Ncount c a j₁ j₀ : ℝ) ≤ ((badI.filter (fun i => win i j₀)).card : ℝ) * Bdd := by
    intro j₀
    by_cases hcond : Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁))
    · refine KcThm26.BadB.L7_card_le_of_cover _ _
        (fun t : ℕ × (ℕ × ℕ) => ⌊r_fib t.1 t.2 * (G : ℝ)⌋₊) Bdd ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        obtain ⟨htmem, -, -, hgood, -, -, -, hw1, hw2⟩ := ht
        have htB := (Finset.mem_product.mp htmem).2
        have hx := (Finset.mem_Icc.mp (Finset.mem_product.mp htB).1).1
        have hxpos : 0 < t.2.1 := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1) hx
        have hxr : (0 : ℝ) < t.2.1 := by exact_mod_cast hxpos
        have : NeZero t.2.1 := ⟨hxpos.ne'⟩
        have hr0 : 0 ≤ r_fib t.1 t.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hr1 : r_fib t.1 t.2 < 1 := by
          show ((((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ)) < 1
          rw [div_lt_one hxr]
          exact_mod_cast ZMod.val_lt _
        set r := r_fib t.1 t.2 with hr
        have hrG0 : 0 ≤ r * G := mul_nonneg hr0 hGpos.le
        have hfl1 : (⌊r * G⌋₊ : ℝ) ≤ r * G := Nat.floor_le hrG0
        have hfl2 : r * G < ⌊r * G⌋₊ + 1 := Nat.lt_floor_add_one _
        have hiG : ⌊r * G⌋₊ < G := by
          have h' : r * G < G := by nlinarith
          exact (Nat.floor_lt hrG0).mpr h'
        have hlo : (⌊r * G⌋₊ : ℝ) / G ≤ r := by rw [div_le_iff₀ hGpos]; linarith
        have hhi : r ≤ ((⌊r * G⌋₊ : ℝ) + 1) / G := by rw [le_div_iff₀ hGpos]; linarith
        show ⌊r * (G : ℝ)⌋₊ ∈ badI.filter (fun i => win i j₀)
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hiG, r, hlo, hhi, hr0, hr1, hgood⟩, r, hlo, hhi, hw1, hw2⟩
      · intro i hi
        have hiG : i < G :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        refine le_trans ?_ (hcell D Y M N₀ c a G i j₁ j₀ hD1 hY1 hM_lo hN₀_lo hHDYMN hsq_c hsq_a
          (Nat.Coprime.symm hcond.1) hcop_cH hcop_aH hca_le hcond.2 hG1 hiG)
        refine Nat.cast_le.mpr (Finset.card_le_card ?_)
        intro t ht
        rw [Finset.mem_filter] at ht
        obtain ⟨ht1, hti⟩ := ht
        rw [Finset.mem_filter] at ht1
        obtain ⟨htmem, hfib, hcx, -, -, -, hax, -, -⟩ := ht1
        obtain ⟨hf1, hf2⟩ := hfib
        have hr0 : 0 ≤ r_fib t.1 t.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hrG0 : 0 ≤ r_fib t.1 t.2 * G := mul_nonneg hr0 hGpos.le
        have hfl1 : (⌊r_fib t.1 t.2 * G⌋₊ : ℝ) ≤ r_fib t.1 t.2 * G := Nat.floor_le hrG0
        have hfl2 : r_fib t.1 t.2 * G < ⌊r_fib t.1 t.2 * G⌋₊ + 1 := Nat.lt_floor_add_one _
        have hti' : ⌊r_fib t.1 t.2 * (G : ℝ)⌋₊ = i := hti
        rw [hti'] at hfl1 hfl2
        rw [Finset.mem_filter]
        refine ⟨htmem, hf1, hf2, hcx, hax, ?_, ?_⟩
        · show (i : ℝ) / G ≤ r_fib t.1 t.2
          rw [div_le_iff₀ hGpos]; linarith
        · show r_fib t.1 t.2 ≤ ((i : ℝ) + 1) / G
          rw [le_div_iff₀ hGpos]; linarith
    · have h0 : Ncount c a j₁ j₀ = 0 := by
        show (((Finset.range N.natAbs) ×ˢ B_D).filter _).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro t - ⟨-, -, -, h1, h2, -⟩
        exact hcond ⟨h1, h2⟩
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hBdd0
  have hswap : ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (badI.filter (fun i => win i j₀)).card =
      ∑ i ∈ badI, ((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter (fun j₀ => win i j₀)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (Ncount c a j₁ j₀ : ℝ)
      ≤ ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          ((badI.filter (fun i => win i j₀)).card : ℝ) * Bdd :=
        Finset.sum_le_sum (fun j₀ _ => key j₀)
    _ = (∑ i ∈ badI, (((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter
          (fun j₀ => win i j₀)).card : ℝ)) * Bdd := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast hswap
    _ ≤ (∑ _i ∈ badI, (18 : ℝ)) * Bdd := by
        refine mul_le_mul_of_nonneg_right ?_ hBdd0
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h6 : ((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter (fun j₀ => win i j₀)).card ≤ 18 :=
          KcThm26.BadB.L6_j0_count (Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)) j₁ G i hG1 hj₁
        exact_mod_cast h6
    _ = 18 * (NBc c : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) + C_F * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-c₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hNB, hBdd]; ring


end KcShift95.Reduction
