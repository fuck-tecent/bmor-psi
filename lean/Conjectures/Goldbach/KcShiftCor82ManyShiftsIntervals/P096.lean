import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P085
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P042
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P064

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SL5.
Source SHA256 f458dc7bf5bace183b35e7eee05fda4addbff2cddb986d199aa9c12253345d4f; Git blob 9e47c00a34568ab138e40abd16f86dfe86447d48.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! MinBadShift, part SL5: the lemmas of KcThm26.BadB in KcTargetThm26BilinearV2/Minor/Bad/L5.lean
(origin/main) that depend on `H`, forked as in SBase (scale `X`, shift `N : ℤ`, mark range `Bd`). -/

namespace KcThm26.BadB.Sh

open scoped BigOperators

variable {ι ζ T K δ : ℝ} {Λ : ℕ → ℝ}
variable {X : ℝ} {N : ℤ} {Bd : ℕ}

-- Three-spaced sets: 7 times the sum of 2^j is at most 2^m when all elements are at most m - 3.
theorem L5h_spaced_sum {k : ℕ} {Jp : Finset ℕ} (hJp : MHs X k Λ Jp T K) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ a ∈ S, a < m) : 6 * ∑ j ∈ S, Λ j ≤ Λ m := by
  have h0 : ∀ j, 0 ≤ Λ j := fun j => by linarith [hJp.lo j, hJp.T40]
  have hrange : ∀ m : ℕ, 6 * ∑ j ∈ Finset.range m, Λ j ≤ Λ m := by
    intro m
    induction m with
    | zero => simp [h0 0]
    | succ n ih => rw [Finset.sum_range_succ]; linarith [hJp.2.2.2.1 n]
  have hsub : S ⊆ Finset.range m := fun a ha => Finset.mem_range.2 (hS a ha)
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => h0 j)
  linarith [hrange m]

-- Sum of reciprocals of products of one factor from each class.
theorem L5h_sum_inv_prod_le (Bd : ℕ) (U : Finset ℕ) (Q : ℕ → ℕ → Prop) (R : ℕ → Prop)
    {instR : DecidablePred R} {instQ : ∀ j, DecidablePred (Q j)}
    (hR : ∀ n, R n → ∃ f : ℕ → ℕ, (∀ j ∈ U, Q j (f j)) ∧ n = ∏ j ∈ U, f j) :
    ∑ n ∈ (Finset.Icc 1 Bd).filter R, (1 : ℝ) / (n : ℝ) ≤
      ∏ j ∈ U, ∑ p ∈ (Finset.Icc 1 Bd).filter (Q j), (1 : ℝ) / (p : ℝ) := by
  set P : ℕ → Finset ℕ := fun j => (Finset.Icc 1 Bd).filter (Q j) with hP
  rw [Finset.prod_sum U P (fun j p => (1 : ℝ) / (p : ℝ))]
  set g : ((j : ℕ) → j ∈ U → ℕ) → ℕ := fun F => ∏ x ∈ U.attach, F x.1 x.2 with hg
  have hsub : (Finset.Icc 1 Bd).filter R ⊆ (U.pi P).image g := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnH⟩, hRn⟩ := hn
    obtain ⟨f, hf, rfl⟩ := hR _ hRn
    rw [Finset.mem_image]
    refine ⟨fun j _ => f j, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro j hj
      have hdvd : f j ∣ ∏ i ∈ U, f i := Finset.dvd_prod_of_mem f hj
      have hpos : 0 < f j := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hle : f j ≤ ∏ i ∈ U, f i := Nat.le_of_dvd (by omega) hdvd
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpos, by omega⟩, hf j hj⟩
    · simp only [hg]
      exact Finset.prod_attach U f
  calc ∑ n ∈ (Finset.Icc 1 Bd).filter R, (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ (U.pi P).image g, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ F ∈ U.pi P, (1 : ℝ) / (g F : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = ∑ F ∈ U.pi P, ∏ x ∈ U.attach, (1 : ℝ) / (F x.1 x.2 : ℝ) := by
          apply Finset.sum_congr rfl
          intro F _
          simp only [hg, Nat.cast_prod, one_div, Finset.prod_inv_distrib]

-- At most (J+1)^k active divisors of c.
open Classical in
theorem L5h_Bset_card {k J D Y : ℕ} {Jp : Finset ℕ} (hH : 4 ≤ X)
    (hΛ2 : ∀ j₁ j₂ : ℕ, j₁ < j₂ → 2 * Λ j₁ ≤ Λ j₂) (hJp_card : Jp.card = k) (c : ℕ) :
    let L := Real.log X
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    isProdCard (J + 1) c →
    ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) ≤
      ((J : ℝ) + 1) ^ k := by
  intro L inInt P_j isActiveProd isProdCard A_Y hc
  obtain ⟨S, hS, hcS⟩ := hc
  have h := L5h_card_divisors_active inInt Jp S (J + 1)
    (fun j p hp => hp.1)
    (fun j₁ j₂ p h1 h2 => by
      by_contra hne
      exact inInt_disjoint hΛ2 hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩)
    (fun j hj p hp => (Finset.mem_filter.1 ((Finset.mem_powersetCard.1 (hS j hj)).1 hp)).2)
    (fun j hj => le_of_eq (Finset.mem_powersetCard.1 (hS j hj)).2)
    c hcS (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D))
    (fun b hb => by
      have hb' := Finset.mem_filter.1 hb
      exact ⟨Nat.dvd_of_mem_divisors hb'.1, (Finset.mem_filter.1 hb'.2.1).2⟩)
  rw [hJp_card] at h
  exact_mod_cast h

open Classical in
theorem L5b_dioph_cells {k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ X) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) :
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
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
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
        ¬ goodState c r)).card
    MHs X k Λ Jp T K →
    (Y : ℝ) ≤ Real.exp K →
    ∀ c ∈ C_set,
      (((Finset.range G).filter (fun i : ℕ =>
        ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
          ¬ (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
            ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
              (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)))).card : ℝ) ≤
        (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2)) +
          21 * ((J : ℝ) + 1) ^ k * (D : ℝ) * Real.exp (2 * K) := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
  intro hJp hY c hc
  have hJcard : Jp.card = k := hJp.card
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hYpos : (0 : ℝ) < (Y : ℝ) := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
    linarith
  have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg _
  have hBcard : ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) ≤
      ((J : ℝ) + 1) ^ k :=
    L5h_Bset_card (J := J) (D := D) (Y := Y) hH hJp.sp2 hJcard c (Finset.mem_filter.1 hc).2
  have hδ0 : (0 : ℝ) ≤ (Y : ℝ) ^ (-(7 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hnY : ((⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℕ) : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 5) :=
    Nat.floor_le (Real.rpow_nonneg hYpos.le _)
  have hlogY : Real.log (Y : ℝ) ≤ K := (Real.log_le_iff_le_exp hYpos).2 hY
  have hlY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1)
  have hL12 : (0 : ℝ) ≤ K := le_trans hlY0 hlogY
  set n : ℕ := ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊ with hn
  have hn2 : (n : ℝ) ^ 2 ≤ Real.exp (2 * K) := by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hY5 : (Y : ℝ) ^ ((1 : ℝ) / 5) = Real.exp (Real.log (Y : ℝ) * (1 / 5)) :=
      Real.rpow_def_of_pos hYpos _
    calc (n : ℝ) ^ 2 ≤ ((Y : ℝ) ^ ((1 : ℝ) / 5)) ^ 2 := pow_le_pow_left₀ h0 hnY 2
      _ = Real.exp (Real.log (Y : ℝ) * (1 / 5) + Real.log (Y : ℝ) * (1 / 5)) := by
          rw [hY5, sq, ← Real.exp_add]
      _ ≤ Real.exp (2 * K) := Real.exp_le_exp.2 (by linarith)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; norm_num
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have hδn : (Y : ℝ) ^ (-(7 : ℝ) / 10) * (n : ℝ) ≤ (Y : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc (Y : ℝ) ^ (-(7 : ℝ) / 10) * (n : ℝ)
        ≤ (Y : ℝ) ^ (-(7 : ℝ) / 10) * (Y : ℝ) ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left hnY hδ0
      _ = (Y : ℝ) ^ (-(7 : ℝ) / 10 + (1 : ℝ) / 5) := by rw [Real.rpow_add hYpos]
      _ = (Y : ℝ) ^ (-(1 : ℝ) / 2) := by norm_num
  let Cl : ℕ → ℕ → Finset ℕ := fun b l => (Finset.range G).filter (fun i : ℕ =>
    ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
      |(((l : ℤ) * ((c / b : ℕ) : ℤ) : ℤ) : ℝ) * r -
        (round ((((l : ℤ) * ((c / b : ℕ) : ℤ) : ℤ) : ℝ) * r) : ℝ)| ≤
          (Y : ℝ) ^ (-(7 : ℝ) / 10))
  have hsub : (Finset.range G).filter (fun i : ℕ =>
        ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
          ¬ (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
            ∀ l ∈ Finset.Icc 1 n,
              (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r))) ⊆
      (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).biUnion
        (fun b => (Finset.Icc 1 n).biUnion (fun l => Cl b l)) := by
    intro i hi
    obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hnot⟩ := Finset.mem_filter.1 hi
    push Not at hnot
    obtain ⟨b, hb, l, hl, hle⟩ := hnot
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_biUnion.2 ⟨l, hl, ?_⟩⟩
    refine Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', ?_⟩
    have e : (((l : ℤ) * ((c / b : ℕ) : ℤ) : ℤ) : ℝ) * r = (l : ℝ) * ((c / b : ℕ) : ℝ) * r := by
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [e]
    exact hle
  have hcl : ∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
      ∀ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ) ≤
        10 * (G : ℝ) * (Y : ℝ) ^ (-(7 : ℝ) / 10) + 12 * (D : ℝ) * (n : ℝ) + 9 := by
    intro b hb l hl
    have hb' := Finset.mem_filter.1 hb
    have hl1 : 1 ≤ l := (Finset.mem_Icc.1 hl).1
    have hln : l ≤ n := (Finset.mem_Icc.1 hl).2
    have hcb : c / b < 2 * D := hb'.2.2.2
    have hcbD : D ≤ c / b := hb'.2.2.1
    have hN0 : ((l : ℤ) * ((c / b : ℕ) : ℤ)) ≠ 0 := by
      have h1 : (0 : ℤ) < (l : ℤ) := by exact_mod_cast hl1
      have h2 : (0 : ℤ) < ((c / b : ℕ) : ℤ) := by
        have : 0 < c / b := lt_of_lt_of_le hD1 hcbD
        exact_mod_cast this
      positivity
    have h5 : ((Cl b l).card : ℝ) ≤ 10 * (G : ℝ) * (Y : ℝ) ^ (-(7 : ℝ) / 10) +
        6 * |((((l : ℤ) * ((c / b : ℕ) : ℤ)) : ℤ) : ℝ)| + 9 :=
      L5a_cells_near_int ((l : ℤ) * ((c / b : ℕ) : ℤ)) hN0 _ hδ0 G hG1
    have habs : |((((l : ℤ) * ((c / b : ℕ) : ℤ)) : ℤ) : ℝ)| ≤ 2 * (D : ℝ) * (n : ℝ) := by
      have e : ((((l : ℤ) * ((c / b : ℕ) : ℤ)) : ℤ) : ℝ) = (l : ℝ) * ((c / b : ℕ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      have h1 : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln
      have h2 : ((c / b : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
        have : c / b ≤ 2 * D := hcb.le
        exact_mod_cast this
      have h3 : (0 : ℝ) ≤ ((c / b : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
      rw [e, abs_of_nonneg (mul_nonneg h4 h3)]
      nlinarith
    linarith
  have hsum_b : ∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
      ∑ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ) ≤
        10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
          21 * (D : ℝ) * Real.exp (2 * K) := by
    intro b hb
    have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc ∑ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ)
        ≤ ∑ _l ∈ Finset.Icc 1 n,
            (10 * (G : ℝ) * (Y : ℝ) ^ (-(7 : ℝ) / 10) + 12 * (D : ℝ) * (n : ℝ) + 9) :=
          Finset.sum_le_sum (hcl b hb)
      _ = (n : ℝ) * (10 * (G : ℝ) * (Y : ℝ) ^ (-(7 : ℝ) / 10) + 12 * (D : ℝ) * (n : ℝ) + 9) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = 10 * (G : ℝ) * ((Y : ℝ) ^ (-(7 : ℝ) / 10) * (n : ℝ)) + 12 * (D : ℝ) * (n : ℝ) ^ 2 +
            9 * (n : ℝ) := by ring
      _ ≤ 10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
            21 * (D : ℝ) * Real.exp (2 * K) := by
          have e1 := mul_le_mul_of_nonneg_left hδn hG0
          have e2 := mul_le_mul_of_nonneg_left hn2 (by linarith : (0 : ℝ) ≤ (D : ℝ))
          have hE : 0 ≤ Real.exp (2 * K) := (Real.exp_pos _).le
          have e3 : Real.exp (2 * K) ≤ (D : ℝ) * Real.exp (2 * K) := by
            nlinarith
          nlinarith
  have hpos : 0 ≤ 10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      21 * (D : ℝ) * Real.exp (2 * K) := by positivity
  calc _ ≤ (((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).biUnion
        (fun b => (Finset.Icc 1 n).biUnion (fun l => Cl b l))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          (((Finset.Icc 1 n).biUnion (fun l => Cl b l)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          ∑ l ∈ Finset.Icc 1 n, ((Cl b l).card : ℝ) := by
        apply Finset.sum_le_sum
        intro b _
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          (10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
            21 * (D : ℝ) * Real.exp (2 * K)) := Finset.sum_le_sum hsum_b
    _ = ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) *
          (10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
            21 * (D : ℝ) * Real.exp (2 * K)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((J : ℝ) + 1) ^ k * (10 * (G : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
            21 * (D : ℝ) * Real.exp (2 * K)) :=
        mul_le_mul_of_nonneg_right hBcard hpos
    _ = _ := by ring

open Classical in
theorem L5c_collision_cells {k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ X) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) :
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
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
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
        ¬ goodState c r)).card
    MHs X k Λ Jp T K →
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j) →
    ∀ c ∈ C_set, ∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
      let i_star := I.max' hI
      let lam_star := Λ i_star
      let Z_set := (Finset.Icc 1 Bd).filter (isProdOn (I.erase i_star))
      let T_set := (Finset.Icc 1 Bd).filter (isProdOn (Jp \ I))
      let V_out := ∏ j ∈ Jp \ I, V_j j
      let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
        (fun b => c / b)
      let badT := fun (r : ℝ) (Tf : ℕ) =>
        ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
          d₁ * Z₁ ≠ d₂ * Z₂ ∧
          distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
            100 * Real.exp (-lam_star)
      (((Finset.range G).filter (fun i : ℕ =>
        ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
          Real.exp (-lam_star / 4) <
            ∑ Tf ∈ T_set.filter (badT r), (1 : ℝ) / ((Tf : ℝ) * V_out))).card : ℝ) ≤
        (G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T)) +
          21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * K) := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
  intro hJp hVj c hc I hIJ hI i_star lam_star Z_set T_set V_out D_sub badT
  have hJcard : Jp.card = k := hJp.card
  have hIsub : I ⊆ Jp := Finset.mem_powerset.1 hIJ
  have hi_mem : i_star ∈ I := Finset.max'_mem I hI
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := by linarith
  have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := by
    have := hJp.le_K (hIsub hi_mem); have := hJp.lo i_star; have := hJp.T40; linarith
  have hlam1 : T ≤ lam_star := hJp.lo i_star
  have hlamK : 2 * lam_star ≤ K := hJp.le_K (hIsub hi_mem)
  have hlam0 : 0 ≤ lam_star := by linarith [hJp.T40]
  set E1 : ℝ := ∑ j ∈ I.erase i_star, 2 * Λ j with hE1
  set E2 : ℝ := ∑ j ∈ Jp \ I, 2 * Λ j with hE2
  have hΛ0 : ∀ j, 0 ≤ Λ j := fun j => by linarith [hJp.lo j, hJp.T40]
  have hE1nn : 0 ≤ E1 := Finset.sum_nonneg (fun j _ => by linarith [hΛ0 j])
  have hE2nn : 0 ≤ E2 := Finset.sum_nonneg (fun j _ => by linarith [hΛ0 j])
  have hE1lam : 3 * E1 ≤ lam_star := by
    have h6 := L5h_spaced_sum hJp (I.erase i_star) i_star (fun a ha => by
      have haI := Finset.mem_of_mem_erase ha
      have hne := Finset.ne_of_mem_erase ha
      exact lt_of_le_of_ne (Finset.le_max' I a haI) hne)
    have e : E1 = 2 * ∑ j ∈ I.erase i_star, Λ j := by rw [hE1, Finset.mul_sum]
    rw [e]; linarith
  have hE2K : E2 ≤ K := by
    have hsub : Jp \ I ⊆ Jp := Finset.sdiff_subset
    have h1 : ∑ j ∈ Jp \ I, 2 * Λ j ≤ ∑ j ∈ Jp, 2 * Λ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by linarith [hΛ0 j])
    exact h1.trans hJp.sum
  have hZb : ∀ Z ∈ Z_set, 1 ≤ Z ∧ (Z : ℝ) ≤ Real.exp E1 := by
    intro Z hZ
    obtain ⟨hZI, f, hf, hZeq⟩ := Finset.mem_filter.1 hZ
    exact ⟨(Finset.mem_Icc.1 hZI).1,
      L5h_isProd_le (I.erase i_star) Z f (fun j hj => (hf j hj).2.2.2) hZeq⟩
  have hTb : ∀ T ∈ T_set, 1 ≤ T ∧ (T : ℝ) ≤ Real.exp E2 := by
    intro T hT
    obtain ⟨hTI, f, hf, hTeq⟩ := Finset.mem_filter.1 hT
    exact ⟨(Finset.mem_Icc.1 hTI).1,
      L5h_isProd_le (Jp \ I) T f (fun j hj => (hf j hj).2.2.2) hTeq⟩
  have hZcard : (Z_set.card : ℝ) ≤ Real.exp E1 := L5h_card_le_of_le (Real.exp_pos _).le hZb
  have hDsub : ∀ d ∈ D_sub, d < 2 * D := by
    intro d hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_filter.1 hb).2.2.2
  have hDcard : (D_sub.card : ℝ) ≤ ((J : ℝ) + 1) ^ k := by
    have h1 : D_sub.card ≤
        (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card :=
      Finset.card_image_le
    have h2 : ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) ≤
        ((J : ℝ) + 1) ^ k :=
      L5h_Bset_card (J := J) (D := D) (Y := Y) hH hJp.sp2 hJcard c (Finset.mem_filter.1 hc).2
    calc (D_sub.card : ℝ) ≤
        ((c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ _ := h2
  have hVout : 0 < V_out := by
    apply Finset.prod_pos
    intro j hj
    have := hVj j (Finset.mem_sdiff.1 hj).1
    linarith
  have hwsum : ∑ Tf ∈ T_set, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ 1 := by
    have h1 : ∑ Tf ∈ T_set, (1 : ℝ) / (Tf : ℝ) ≤ V_out :=
      L5h_sum_inv_prod_le Bd (Jp \ I) inInt (isProdOn (Jp \ I)) (fun n hn => hn)
    have e : ∑ Tf ∈ T_set, (1 : ℝ) / ((Tf : ℝ) * V_out) =
        (∑ Tf ∈ T_set, (1 : ℝ) / (Tf : ℝ)) / V_out := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro Tf _
      rw [div_div]
    rw [e, div_le_one hVout]
    exact h1
  have hNb : ∀ d₁ ∈ D_sub, ∀ d₂ ∈ D_sub, ∀ Z₁ ∈ Z_set, ∀ Z₂ ∈ Z_set, ∀ t ∈ T_set,
      |(((d₁ * Z₁ : ℕ) : ℝ) - ((d₂ * Z₂ : ℕ) : ℝ)) * (t : ℝ)| ≤
        2 * (D : ℝ) * Real.exp E1 * Real.exp E2 := by
    intro d₁ hd₁ d₂ hd₂ Z₁ hZ₁ Z₂ hZ₂ t ht
    have hd₁' : (d₁ : ℝ) ≤ 2 * (D : ℝ) := by
      have := (hDsub d₁ hd₁).le
      exact_mod_cast this
    have hd₂' : (d₂ : ℝ) ≤ 2 * (D : ℝ) := by
      have := (hDsub d₂ hd₂).le
      exact_mod_cast this
    have hZ₁' := (hZb Z₁ hZ₁).2
    have hZ₂' := (hZb Z₂ hZ₂).2
    have ht' := (hTb t ht).2
    have hx₁ : ((d₁ * Z₁ : ℕ) : ℝ) ≤ 2 * (D : ℝ) * Real.exp E1 := by
      push_cast
      exact mul_le_mul hd₁' hZ₁' (Nat.cast_nonneg _) (by positivity)
    have hx₂ : ((d₂ * Z₂ : ℕ) : ℝ) ≤ 2 * (D : ℝ) * Real.exp E1 := by
      push_cast
      exact mul_le_mul hd₂' hZ₂' (Nat.cast_nonneg _) (by positivity)
    have h0₁ : (0 : ℝ) ≤ ((d₁ * Z₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0₂ : (0 : ℝ) ≤ ((d₂ * Z₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    have habs : |((d₁ * Z₁ : ℕ) : ℝ) - ((d₂ * Z₂ : ℕ) : ℝ)| ≤ 2 * (D : ℝ) * Real.exp E1 :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul habs ht' (Nat.cast_nonneg _) (by positivity)
  have key : ∀ Bad : Finset ℕ, (∀ i ∈ Bad, i < G ∧ ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧
      r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        Real.exp (-lam_star / 4) <
          ∑ Tf ∈ T_set.filter (badT r), (1 : ℝ) / ((Tf : ℝ) * V_out)) →
      (Bad.card : ℝ) ≤
        (G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T)) +
          21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * K) := by
    intro Bad hbad
    have hcore := L5h_coll_core G hG1 D_sub Z_set T_set
      (fun Tf => (1 : ℝ) / ((Tf : ℝ) * V_out)) (fun t _ => by positivity) hwsum
      (100 * Real.exp (-lam_star)) (Real.exp (-lam_star / 4))
      (2 * (D : ℝ) * Real.exp E1 * Real.exp E2) (by positivity) (by positivity)
      (fun t ht => (hTb t ht).1) hNb badT (fun r t h => h) Bad hbad
    set a : ℝ := ((J : ℝ) + 1) ^ k with ha
    have ha1 : 1 ≤ a := one_le_pow₀ (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
    have hDc0 : (0 : ℝ) ≤ D_sub.card := Nat.cast_nonneg _
    have hZc0 : (0 : ℝ) ≤ Z_set.card := Nat.cast_nonneg _
    have hDc2 : (D_sub.card : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hDc0 hDcard 2
    have hZc2 : (Z_set.card : ℝ) ^ 2 ≤ Real.exp E1 ^ 2 := pow_le_pow_left₀ hZc0 hZcard 2
    set Qb : ℝ := 10 * (G : ℝ) * (100 * Real.exp (-lam_star)) +
      6 * (2 * (D : ℝ) * Real.exp E1 * Real.exp E2) + 9 with hQb
    have hQb0 : 0 ≤ Qb := by positivity
    have h1 : Real.exp (-lam_star / 4) * (Bad.card : ℝ) ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb := by
      calc Real.exp (-lam_star / 4) * (Bad.card : ℝ)
          ≤ (D_sub.card : ℝ) ^ 2 * (Z_set.card : ℝ) ^ 2 * Qb := hcore
        _ ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb := by
          apply mul_le_mul_of_nonneg_right _ hQb0
          exact mul_le_mul hDc2 hZc2 (by positivity) (by positivity)
    have h2 : (Bad.card : ℝ) ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) := by
      have e : Real.exp (-lam_star / 4) * Real.exp (lam_star / 4) = 1 := by
        rw [← Real.exp_add]
        rw [show -lam_star / 4 + lam_star / 4 = 0 by ring, Real.exp_zero]
      calc (Bad.card : ℝ) = Real.exp (-lam_star / 4) * (Bad.card : ℝ) * Real.exp (lam_star / 4) := by
            rw [mul_comm (Real.exp (-lam_star / 4)), mul_assoc, e, mul_one]
        _ ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hx1 : Real.exp E1 ^ 2 * Real.exp (-lam_star) * Real.exp (lam_star / 4) ≤
        Real.exp (-(1 / 12) * T) := by
      have e : Real.exp E1 ^ 2 * Real.exp (-lam_star) * Real.exp (lam_star / 4) =
          Real.exp (E1 + E1 + -lam_star + lam_star / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      rw [e]
      apply Real.exp_le_exp.2
      linarith
    have hx2 : Real.exp E1 ^ 2 * (Real.exp E1 * Real.exp E2) * Real.exp (lam_star / 4) ≤
        Real.exp (3 * K) := by
      have e : Real.exp E1 ^ 2 * (Real.exp E1 * Real.exp E2) * Real.exp (lam_star / 4) =
          Real.exp (E1 + E1 + (E1 + E2) + lam_star / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      rw [e]
      apply Real.exp_le_exp.2
      linarith
    have hx3 : Real.exp E1 ^ 2 * Real.exp (lam_star / 4) ≤ Real.exp (3 * K) := by
      have e : Real.exp E1 ^ 2 * Real.exp (lam_star / 4) =
          Real.exp (E1 + E1 + lam_star / 4) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      rw [e]
      apply Real.exp_le_exp.2
      linarith
    have hfin : Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) ≤
        1000 * (G : ℝ) * Real.exp (-(1 / 12) * T) +
          21 * (D : ℝ) * Real.exp (3 * K) := by
      have e : Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) =
          1000 * (G : ℝ) * (Real.exp E1 ^ 2 * Real.exp (-lam_star) * Real.exp (lam_star / 4)) +
          12 * (D : ℝ) * (Real.exp E1 ^ 2 * (Real.exp E1 * Real.exp E2) *
            Real.exp (lam_star / 4)) +
          9 * (Real.exp E1 ^ 2 * Real.exp (lam_star / 4)) := by
        rw [hQb]
        ring
      rw [e]
      have e3 : 0 ≤ Real.exp (3 * K) := (Real.exp_pos _).le
      have f1 := mul_le_mul_of_nonneg_left hx1 hG0
      have f2 := mul_le_mul_of_nonneg_left hx2 hD0
      have f3 : Real.exp (3 * K) ≤ (D : ℝ) * Real.exp (3 * K) :=
        le_mul_of_one_le_left e3 hD1r
      linarith
    have ha2 : (0 : ℝ) ≤ a ^ 2 := by positivity
    calc (Bad.card : ℝ) ≤ a ^ 2 * Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4) := h2
      _ = a ^ 2 * (Real.exp E1 ^ 2 * Qb * Real.exp (lam_star / 4)) := by ring
      _ ≤ a ^ 2 * (1000 * (G : ℝ) * Real.exp (-(1 / 12) * T) +
          21 * (D : ℝ) * Real.exp (3 * K)) :=
          mul_le_mul_of_nonneg_left hfin ha2
      _ = _ := by
          rw [ha, ← pow_mul, mul_comm k 2]
          ring
  apply key
  intro i hi
  obtain ⟨hiG, hrest⟩ := Finset.mem_filter.1 hi
  exact ⟨Finset.mem_range.1 hiG, hrest⟩

open Classical in
theorem L5_bad_cells {k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ X) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) :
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
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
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
        ¬ goodState c r)).card
    MHs X k Λ Jp T K →
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j) →
    K ≤ L →
    (Y : ℝ) ≤ Real.exp K →
    ∀ c ∈ C_set, (NBc c : ℝ) ≤ NBmaxB k J Y D G T K := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
  intro hJp hVj hLL hY c hc
  have hJcard : Jp.card = k := hJp.card
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hL12 : (0 : ℝ) ≤ K :=
    le_trans (Finset.sum_nonneg (fun j _ => by linarith [hJp.lo j, hJp.T40])) hJp.sum
  set DS := (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
            (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r))) with hDS
  have hb : (DS.card : ℝ) ≤ (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2)) +
      21 * ((J : ℝ) + 1) ^ k * (D : ℝ) * Real.exp (2 * K) :=
    L5b_dioph_cells (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂)
      (N₁ := N₁) (N₂ := N₂) (Jp := Jp) hH hk hY1 hD1 hG1 hJp hY c hc
  set CS : Finset ℕ → Finset ℕ := fun I => (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ (∀ hI : I.Nonempty,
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
          ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤
            Real.exp (-lam_star / 4))) with hCS
  have hcI : ∀ I ∈ Jp.powerset, ((CS I).card : ℝ) ≤
      (G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T)) +
        21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * K) := by
    intro I hIJ
    by_cases hI : I.Nonempty
    · have h5 := L5c_collision_cells (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ) (M := M) (N₀ := N₀)
        (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y) (Jp := Jp)
        hH hk hY1 hD1 hG1 hJp hVj c hc I hIJ hI
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) h5
      intro i hi
      obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hnot⟩ := Finset.mem_filter.1 hi
      obtain ⟨hI', hlt⟩ := not_forall.1 hnot
      exact Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', not_le.1 hlt⟩
    · have hempty : CS I = ∅ := by
        apply Finset.filter_false_of_mem
        intro i _ hex
        obtain ⟨r, _, _, _, _, hnot⟩ := hex
        exact hnot (fun hI' => absurd hI' hI)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsub : (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r) ⊆ DS ∪ Jp.powerset.biUnion CS := by
    intro i hi
    obtain ⟨hiG, r, hr1, hr2, hr0, hr1', hng⟩ := Finset.mem_filter.1 hi
    rcases not_and_or.1 hng with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', h1⟩)
    · obtain ⟨I, hI2⟩ := not_forall.1 h2
      obtain ⟨hIJ, hI3⟩ := not_imp.1 hI2
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨I, hIJ, Finset.mem_filter.2 ⟨hiG, r, hr1, hr2, hr0, hr1', hI3⟩⟩)
  have hNB : (NBc c : ℝ) ≤ (DS.card : ℝ) + ∑ I ∈ Jp.powerset, ((CS I).card : ℝ) := by
    have h1 : NBc c ≤ (DS ∪ Jp.powerset.biUnion CS).card := Finset.card_le_card hsub
    have h2 := Finset.card_union_le DS (Jp.powerset.biUnion CS)
    have h3 : (Jp.powerset.biUnion CS).card ≤ ∑ I ∈ Jp.powerset, (CS I).card :=
      Finset.card_biUnion_le
    have h4 : NBc c ≤ DS.card + ∑ I ∈ Jp.powerset, (CS I).card := by omega
    exact_mod_cast h4
  have hsumC : ∑ I ∈ Jp.powerset, ((CS I).card : ℝ) ≤ (2 : ℝ) ^ k *
      ((G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T)) +
        21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * K)) := by
    calc ∑ I ∈ Jp.powerset, ((CS I).card : ℝ) ≤ ∑ _I ∈ Jp.powerset,
          ((G : ℝ) * (1000 * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T)) +
            21 * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (3 * K)) :=
          Finset.sum_le_sum hcI
      _ = _ := by
          rw [Finset.sum_const, Finset.card_powerset, hJcard, nsmul_eq_mul]
          push_cast
          ring
  show (NBc c : ℝ) ≤ (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) *
        Real.exp (-(1 / 12) * T)) +
    100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) *
      Real.exp (10 * K)
  have ha1 : (1 : ℝ) ≤ ((J : ℝ) + 1) ^ k :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpow : ((J : ℝ) + 1) ^ (2 * k) = ((J : ℝ) + 1) ^ k * ((J : ℝ) + 1) ^ k := by
    rw [← pow_add, two_mul]
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have he2 : Real.exp (2 * K) ≤ Real.exp (10 * K) :=
    Real.exp_le_exp.2 (by linarith)
  have he3 : Real.exp (3 * K) ≤ Real.exp (10 * K) :=
    Real.exp_le_exp.2 (by linarith)
  have he10 : 0 ≤ Real.exp (10 * K) := (Real.exp_pos _).le
  set a : ℝ := ((J : ℝ) + 1) ^ k with ha
  set e10 : ℝ := Real.exp (10 * K) with he10d
  have f1 : a * (D : ℝ) * Real.exp (2 * K) ≤ (2 : ℝ) ^ k * (a * a) * (D : ℝ) * e10 := by
    have g1 : a ≤ (2 : ℝ) ^ k * (a * a) := by
      have : a ≤ a * a := le_mul_of_one_le_left (by linarith) ha1
      have : a * a ≤ (2 : ℝ) ^ k * (a * a) := le_mul_of_one_le_left (by positivity) h2k
      linarith
    have g2 : a * (D : ℝ) ≤ (2 : ℝ) ^ k * (a * a) * (D : ℝ) := mul_le_mul_of_nonneg_right g1 hD0
    exact mul_le_mul g2 he2 (Real.exp_pos _).le (by positivity)
  have f2 : (2 : ℝ) ^ k * (a * a) * (D : ℝ) * Real.exp (3 * K) ≤
      (2 : ℝ) ^ k * (a * a) * (D : ℝ) * e10 :=
    mul_le_mul_of_nonneg_left he3 (by positivity)
  have f3 : 0 ≤ (2 : ℝ) ^ k * (a * a) * (D : ℝ) * e10 := by positivity
  rw [hpow] at hsumC ⊢
  linarith

end KcThm26.BadB.Sh

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.STrans.
Source SHA256 8bc03bc94df86691c12ea29c947c54a8efddf4b426ba4042377592519ffa03bd; Git blob eda0ea5758afb97d7b8cfd7a310fba17e464a78d.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-! MinBadShift, part STrans: from the admissible family of the Defs (marks `KcShiftTII.markSet x N`,
indexed by `Fin k`) to the abstract marks `MHs` of SBase (indexed by `Finset.range k`, with the
mark range `Bd = ⌊5x⌋ + |N|`).  Forked from KcTargetThm26BilinearV2/Minor/Bad/Trans.lean and
Minor/Red/Marks.lean (origin/main); the extension `LamExt` and the index lemmas are reused.
At a fixed shift the condition `p ∤ N` holds for every mark, since the marks exceed `|N|`. -/

namespace KcThm26.BadB.Sh


lemma LamExt_ge_s {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcShiftTII.Family x k lam B₀ θ₂)
    (hB : 0 < B₀) (hL : 1 < Real.log x) (hk : 1 ≤ k) (j : ℕ) :
    lam 1 ≤ KcThm26.BadB.LamExt k lam j := by
  unfold KcThm26.BadB.LamExt
  have h1 : lam 1 ≤ lam (min (j + 1) k) :=
    KcShiftTII.HA.lam_one_le hF hB hL _ (le_min (by omega) hk) (min_le_right _ _)
  have h0 : 0 ≤ lam (min (j + 1) k) := (KcShiftTII.HA.lam_one_pos hF hB hL).le.trans h1
  have h7 : (1 : ℝ) ≤ 7 ^ (j + 1 - k) := one_le_pow₀ (by norm_num)
  nlinarith

lemma LamExt_step_s {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcShiftTII.Family x k lam B₀ θ₂)
    (j : ℕ) : 7 * KcThm26.BadB.LamExt k lam j ≤ KcThm26.BadB.LamExt k lam (j + 1) := by
  unfold KcThm26.BadB.LamExt
  rcases Nat.lt_or_ge (j + 1) k with h | h
  · rw [min_eq_left h.le, min_eq_left h, show j + 1 - k = 0 by omega,
      show j + 1 + 1 - k = 0 by omega]
    simpa using hF.2.2 (j + 1) (by omega) h
  · rw [min_eq_right h, min_eq_right (by omega), show j + 1 + 1 - k = (j + 1 - k) + 1 by omega,
      pow_succ]
    exact le_of_eq (by ring)

lemma LamExt_sum_s {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcShiftTII.Family x k lam B₀ θ₂)
    (hB : 0 < B₀) (hL : 1 < Real.log x) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, 2 * KcThm26.BadB.LamExt k lam j ≤ 7 / 3 * lam k := by
  have h0 : ∀ j, 0 ≤ KcThm26.BadB.LamExt k lam j := fun j =>
    (KcShiftTII.HA.lam_one_pos hF hB hL).le.trans (LamExt_ge_s hF hB hL hk j)
  have h6 : ∀ m, 6 * ∑ j ∈ Finset.range m, KcThm26.BadB.LamExt k lam j ≤
      KcThm26.BadB.LamExt k lam m := by
    intro m
    induction m with
    | zero => simpa using h0 0
    | succ n ih => rw [Finset.sum_range_succ]; linarith [LamExt_step_s hF n]
  have hsum : ∑ j ∈ Finset.range k, 2 * KcThm26.BadB.LamExt k lam j =
      2 * ∑ j ∈ Finset.range k, KcThm26.BadB.LamExt k lam j := by rw [Finset.mul_sum]
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e := KcThm26.BadB.LamExt_lt (k := k) (lam := lam) (j := m) (by omega)
  have h6m := h6 m
  rw [hsum, hm, Finset.sum_range_succ, ← hm, e]
  rw [e] at h6m
  rw [show m + 1 = k by omega] at *
  linarith

lemma exp_twenty_ge' : (1296 : ℝ) ≤ Real.exp 20 := by
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by
    have := Real.add_one_le_exp (5 : ℝ); linarith
  have h20 : Real.exp 20 = Real.exp 5 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h20]
  calc (1296 : ℝ) = 6 ^ 4 := by norm_num
    _ ≤ Real.exp 5 ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4

/-- For `log x ≥ e^20` an admissible family satisfies the size hypotheses of `MHs`. -/
lemma family_large_s {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcShiftTII.Family x k lam B₀ θ₂)
    (hB : 2 ≤ B₀) (hθ2 : θ₂ < 1 / 2) (hL : Real.exp 20 ≤ Real.log x) :
    40 ≤ lam 1 ∧ 2 * lam k ≤ Real.log x ∧
      2 * Real.log x * Real.exp (-(lam 1)) ≤ 1 / 120 := by
  set L := Real.log x with hLdef
  have h1296 := exp_twenty_ge'
  have hLpos : 0 < L := by linarith
  have hlogL : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL
  have hlam1 : B₀ * Real.log L ≤ lam 1 := hF.1
  have h2log : 2 * Real.log L ≤ lam 1 := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hk : lam k ≤ L ^ θ₂ := hF.2.1
    have hL1 : 1 ≤ L := by linarith
    have hrp : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hθ2.le
    rw [← Real.sqrt_eq_rpow] at hrp
    have hsq := Real.sq_sqrt hLpos.le
    have hs2 : 2 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith
    nlinarith [Real.sqrt_nonneg L]
  · have hexp : Real.exp (-(lam 1)) ≤ Real.exp (-(2 * Real.log L)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hval : Real.exp (-(2 * Real.log L)) = 1 / (L * L) := by
      rw [Real.exp_neg, show 2 * Real.log L = Real.log (L * L) by
        rw [Real.log_mul hLpos.ne' hLpos.ne']; ring, Real.exp_log (by positivity), one_div]
    rw [hval] at hexp
    calc 2 * L * Real.exp (-(lam 1)) ≤ 2 * L * (1 / (L * L)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 / L := by field_simp
      _ ≤ 1 / 120 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith

lemma MHs_of_family {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcShiftTII.Family x k lam B₀ θ₂)
    (hB : 2 ≤ B₀) (hθ : θ₂ < 1 / 2) (hk : 1 ≤ k)
    (hL : Real.exp 20 ≤ Real.log x)
    (hKL : 7 / 3 * Real.log x ^ θ₂ ≤ Real.log x) :
    MHs x k (KcThm26.BadB.LamExt k lam) (Finset.range k) (lam 1)
        (∑ j ∈ Finset.range k, 2 * KcThm26.BadB.LamExt k lam j) ∧
      ∑ j ∈ Finset.range k, 2 * KcThm26.BadB.LamExt k lam j ≤ 7 / 3 * Real.log x ^ θ₂ := by
  obtain ⟨h40, -, hsub⟩ := family_large_s hF hB hθ hL
  have hB0 : 0 < B₀ := by linarith
  have hL1 : 1 < Real.log x := by
    have := exp_twenty_ge'; linarith
  have hK : ∑ j ∈ Finset.range k, 2 * KcThm26.BadB.LamExt k lam j ≤
      7 / 3 * Real.log x ^ θ₂ := by
    have := LamExt_sum_s hF hB0 hL1 hk
    have hk' : lam k ≤ Real.log x ^ θ₂ := hF.2.1
    linarith
  refine ⟨⟨Finset.card_range k, h40, LamExt_ge_s hF hB0 hL1 hk, LamExt_step_s hF, le_rfl,
    hK.trans hKL, hsub⟩, hK⟩

/-- The marks in the two descriptions: below `x` and above `|N|`. -/
lemma inInt_iff_mark_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {j : ℕ} (hj : j < k)
    (h2 : 2 * lam (j + 1) ≤ Real.log x) (hx : 0 < x) (hN : N ≠ 0)
    (hNl : (N.natAbs : ℝ) < Real.exp (lam (j + 1))) (p : ℕ) :
    (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
      p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩ := by
  rw [KcShiftTII.HA.mem_markSet, KcThm26.BadB.LamExt_lt hj]
  constructor
  · rintro ⟨hp, -, h1, h2'⟩
    refine ⟨⟨hp.one_lt.le, ?_⟩, hp, h1, h2'⟩
    have : (p : ℝ) ≤ 5 * x := by
      calc (p : ℝ) ≤ Real.exp (2 * lam (j + 1)) := h2'
        _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.2 h2
        _ = x := Real.exp_log hx
        _ ≤ 5 * x := by linarith
    have hfl : p ≤ Nat.floor (5 * x) := Nat.le_floor this
    omega
  · rintro ⟨-, hp, h1, h2'⟩
    refine ⟨hp, ?_, h1, h2'⟩
    intro hdvd
    have hN0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
    have hle : p ≤ N.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd
    have hler : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hle
    linarith

/-- Products of one mark per index of `U`, in the two indexings. -/
lemma prodOn_iff_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (inI : ℕ → ℕ → Prop)
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ), inI j p ↔ p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩)
    (U : Finset (Fin k)) (n : ℕ) :
    (∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ KcShiftTII.markSet x N k lam i) ∧ n = ∏ i ∈ U, f i) ↔
      (∃ g : ℕ → ℕ, (∀ j ∈ U.map Fin.valEmbedding, inI j (g j)) ∧
        n = ∏ j ∈ U.map Fin.valEmbedding, g j) := by
  classical
  constructor
  · rintro ⟨f, hf, hn⟩
    refine ⟨fun j => if h : j < k then f ⟨j, h⟩ else 0, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      have := (hP i.val i.isLt (f i)).2 (hf i hi)
      simpa [Fin.valEmbedding, i.isLt] using this
    · rw [hn, Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [Fin.valEmbedding, i.isLt]
  · rintro ⟨g, hg, hn⟩
    refine ⟨fun i => g i.val, ?_, ?_⟩
    · intro i hi
      exact (hP i.val i.isLt (g i.val)).1 (hg _ (Finset.mem_map_of_mem _ hi))
    · rw [hn, Finset.prod_map]
      rfl

/-- Products of `m` distinct marks per index, in the two indexings. -/
lemma prodCard_iff_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (P_j : ℕ → Finset ℕ)
    (hP : ∀ (j : ℕ) (hj : j < k), P_j j = KcShiftTII.markSet x N k lam ⟨j, hj⟩) (m c : ℕ) :
    (∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (KcShiftTII.markSet x N k lam i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p) ↔
      (∃ S : ℕ → Finset ℕ, (∀ j ∈ Finset.range k, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Finset.range k, ∏ p ∈ S j, p) := by
  classical
  constructor
  · rintro ⟨S, hS, hc⟩
    refine ⟨fun j => if h : j < k then S ⟨j, h⟩ else ∅, ?_, ?_⟩
    · intro j hj
      have hj' := Finset.mem_range.1 hj
      simp only [hj', dite_true]
      rw [hP j hj']
      exact hS _
    · rw [hc, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [i.isLt]
  · rintro ⟨S, hS, hc⟩
    refine ⟨fun i => S i.val, ?_, ?_⟩
    · intro i
      have := hS i.val (Finset.mem_range.2 i.isLt)
      rwa [hP i.val i.isLt] at this
    · rw [hc, ← Fin.prod_univ_eq_prod_range (fun j => ∏ p ∈ S j, p) k]

open Classical in
/-- The good-state condition in the two indexings. -/
lemma good_iff_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔ p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩)
    (A_Y : Finset ℕ) (Y D c : ℕ) (r : ℝ) :
    let P := KcShiftTII.markSet x N k lam
    let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
      ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)
    let P_j := fun j : ℕ => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let isProdOn' := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    ((∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := lam ((i_star : ℕ) + 1)
        let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn (Finset.univ \ I))
        let V_out := ∏ i ∈ Finset.univ \ I, V_i i
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4)) ↔
      (∀ I ∈ (Finset.range k).powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := KcThm26.BadB.LamExt k lam i_star
        let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn' (I.erase i_star))
        let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn' (Finset.range k \ I))
        let V_out := ∏ j ∈ Finset.range k \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))) := by
  intro P V_i distInt isProdOn inInt P_j V_j isProdOn'
  have hPeq : ∀ (j : ℕ) (hj : j < k), P_j j = P ⟨j, hj⟩ := by
    intro j hj
    ext p
    constructor
    · intro hp
      exact (hP j hj p).1 (Finset.mem_filter.1 hp).2
    · intro hp
      have h2 := (hP j hj p).2 hp
      have h3 := (KcShiftTII.HA.mem_markSet.1 hp).1
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 h3, h2⟩
  have hprod : ∀ (U : Finset (Fin k)) (n : ℕ),
      isProdOn U n ↔ isProdOn' (U.map Fin.valEmbedding) n := fun U n => prodOn_iff_s inInt hP U n
  have hone : ∀ (I : Finset (Fin k)) (hI : I.Nonempty),
      let i_star := I.max' hI
      (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (isProdOn (I.erase i_star)) =
          (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
            (isProdOn' ((I.map Fin.valEmbedding).erase (i_star : ℕ))) ∧
        (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (isProdOn (Finset.univ \ I)) =
          (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
            (isProdOn' (Finset.range k \ I.map Fin.valEmbedding)) ∧
        ∏ i ∈ Finset.univ \ I, V_i i = ∏ j ∈ Finset.range k \ I.map Fin.valEmbedding, V_j j ∧
        lam ((i_star : ℕ) + 1) = KcThm26.BadB.LamExt k lam (i_star : ℕ) := by
    intro I hI i_star
    refine ⟨?_, ?_, ?_, (KcThm26.BadB.LamExt_lt i_star.isLt).symm⟩
    · apply Finset.filter_congr
      intro n _
      rw [hprod, KcThm26.BadB.map_erase_val]
    · apply Finset.filter_congr
      intro n _
      rw [hprod, KcThm26.BadB.map_sdiff_val]
    · rw [← KcThm26.BadB.map_sdiff_val, Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      show V_i i = V_j (i : ℕ)
      simp only [V_i, V_j]
      rw [hPeq i.val i.isLt]
  constructor
  · intro h I' hI' hne
    obtain ⟨I, rfl⟩ := KcThm26.BadB.exists_map_val (k := k) I' (Finset.mem_powerset.1 hI')
    have hIne : I.Nonempty := Finset.map_nonempty.1 hne
    have hmax : (I.map Fin.valEmbedding).max' hne = ((I.max' hIne : Fin k) : ℕ) :=
      KcThm26.BadB.max'_map_val I hIne
    obtain ⟨hZ, hT, hV, hl⟩ := hone I hIne
    have h1 := h I hIne
    simp only [] at h1 ⊢
    rw [hmax]
    rw [hZ, hT, hV, hl] at h1
    exact h1
  · intro h I hI
    have hne : (I.map Fin.valEmbedding).Nonempty := Finset.map_nonempty.2 hI
    have hmax : (I.map Fin.valEmbedding).max' hne = ((I.max' hI : Fin k) : ℕ) :=
      KcThm26.BadB.max'_map_val I hI
    obtain ⟨hZ, hT, hV, hl⟩ := hone I hI
    have h1 := h (I.map Fin.valEmbedding) (Finset.mem_powerset.2 (by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
      exact Finset.mem_range.2 i.isLt)) hne
    simp only [] at h1 ⊢
    rw [hmax] at h1
    rw [hZ, hT, hV, hl]
    exact h1

lemma inA_iff_prod_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j))
    (a : ℕ) :
    KcShiftTII.InA x N k lam a ↔ ∃ f : Fin k → ℕ, (∀ i, f i ∈ KcShiftTII.markSet x N k lam i) ∧ a = ∏ i, f i := by
  classical
  have hinj_of : ∀ f : Fin k → ℕ, (∀ i, f i ∈ KcShiftTII.markSet x N k lam i) → Function.Injective f := by
    intro f hf i j hfij
    by_contra hne
    have hd := hdisj i j hne
    have hi := hf i
    rw [hfij] at hi
    exact Finset.disjoint_left.mp hd hi (hf j)
  constructor
  · intro hA
    exact KcShiftTII.HA.inA_prod hdisj hA
  · rintro ⟨f, hf, rfl⟩
    have hinj := hinj_of f hf
    have hprime : ∀ i ∈ (Finset.univ : Finset (Fin k)), (f i).Prime :=
      fun i _ => (KcShiftTII.HA.mem_markSet.mp (hf i)).2.1
    obtain ⟨hsq, hpf⟩ := KcThm26.BadB.squarefree_prod_distinct_primes Finset.univ f hprime
      (hinj.injOn)
    refine ⟨hsq, ?_, ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i
      rw [Finset.card_eq_one]
      refine ⟨f i, ?_⟩
      ext y
      rw [hpf, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, _, rfl⟩, hj⟩
        by_contra hne
        have hji : j ≠ i := fun h => hne (h ▸ rfl)
        exact Finset.disjoint_left.mp (hdisj j i hji) (hf j) hj
      · rintro rfl
        exact ⟨⟨i, Finset.mem_univ _, rfl⟩, hf i⟩

lemma inA_iff_old_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j))
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔ p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩)
    (a : ℕ) :
    KcShiftTII.InA x N k lam a ↔ ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ∧
        a = ∏ j ∈ Finset.range k, f j := by
  rw [inA_iff_prod_s hdisj a, ← KcThm26.BadB.map_univ_range]
  rw [← prodOn_iff_s (fun j p => p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) hP Finset.univ a]
  simp only [Finset.mem_univ, true_implies]

lemma Vmass_eq_s {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔ p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩) :
    KcShiftTII.Vmass x N k lam = ∏ j ∈ Finset.range k,
      ∑ p ∈ (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
        p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)), (1 : ℝ) / (p : ℝ) := by
  classical
  unfold KcShiftTII.Vmass
  rw [← Fin.prod_univ_eq_prod_range (fun j =>
    ∑ p ∈ (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)), (1 : ℝ) / (p : ℝ)) k]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  constructor
  · intro hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨(KcShiftTII.HA.mem_markSet.1 hp).1, (hP i.val i.isLt p).2 hp⟩
  · intro hp
    rw [Finset.mem_filter] at hp
    exact (hP i.val i.isLt p).1 hp.2

end KcThm26.BadB.Sh

end SourcePart002

