import Mathlib
import Conjectures.TriangleLogSaving.K031
import Conjectures.TriangleLogSaving.K032
import Conjectures.TriangleLogSaving.K033

open Finset

namespace K033V2Aux

private lemma conj_exp_I_ofReal (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))) =
      Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_comm]

private lemma proj_symm (n r : ℕ) (a b : Fin n) :
    let P : Fin n → Fin n → ℂ := fun i j =>
      (1 / (n : ℂ)) * ∑ t : Fin r,
        Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))
    ‖P a b‖ = ‖P b a‖ := by
  intro P
  have hconj : starRingEnd ℂ (P a b) = P b a := by
    dsimp only [P]
    rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [conj_exp_I_ofReal]
    congr 2
    push_cast
    ring
  rw [← hconj, RCLike.norm_conj]

private lemma proj_row_sum (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) (a : Fin n) :
    let P : Fin n → Fin n → ℂ := fun i j =>
      (1 / (n : ℂ)) * ∑ t : Fin r,
        Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))
    (∑ b : Fin n, ‖P a b‖ ^ 2) = (r : ℝ) / (n : ℝ) := by
  intro P
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hre : (∑ b : Fin n, ‖P a b‖ ^ 2) =
      (∑ b : Fin n, P a b * starRingEnd ℂ (P a b)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hre]
  have hsumC : (∑ b : Fin n, P a b * starRingEnd ℂ (P a b)) = (r : ℂ) / (n : ℂ) := by
    have hterm : ∀ b : Fin n, P a b * starRingEnd ℂ (P a b) =
        (1 / ((n : ℂ) ^ 2)) * ∑ t₁ : Fin r, ∑ t₂ : Fin r,
          Complex.exp (Complex.I * ((2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) * (a.1 : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((-2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))) ^ b.1 := by
      intro b
      dsimp only [P]
      rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
      rw [show (1 / (n : ℂ)) * (∑ t : Fin r, Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((a.1 : ℝ) - (b.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))) *
            ((1 / (n : ℂ)) * ∑ t : Fin r, starRingEnd ℂ (Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((a.1 : ℝ) - (b.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ)))) =
          (1 / (n : ℂ) ^ 2) * ((∑ t : Fin r, Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((a.1 : ℝ) - (b.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))) *
            (∑ t : Fin r, starRingEnd ℂ (Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((a.1 : ℝ) - (b.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))))) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      rw [conj_exp_I_ofReal, ← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ t₁ : Fin r, ∑ b : Fin n, ∑ t₂ : Fin r,
          Complex.exp (Complex.I * ((2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) * (a.1 : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((-2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))) ^ b.1) =
        ∑ t₁ : Fin r, ∑ t₂ : Fin r,
          Complex.exp (Complex.I * ((2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) * (a.1 : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
          (∑ b : Fin n, (Complex.exp (Complex.I * ((-2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))) ^ b.1) := by
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    have hinner : ∀ t₁ t₂ : Fin r,
        (∑ b : Fin n, (Complex.exp (Complex.I * ((-2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))) ^ b.1) =
          if t₁ = t₂ then (n : ℂ) else 0 := by
      intro t₁ t₂
      split_ifs with h
      · subst h
        simp
      · let z : ℂ := Complex.exp (Complex.I * ((-2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))
        have hz_ne : z ≠ 1 := by
          intro hz1
          rw [Complex.exp_eq_one_iff] at hz1
          obtain ⟨k, hk⟩ := hz1
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
          have hdiv : (-((t₁.1 : ℂ) - (t₂.1 : ℂ)) / (n : ℂ)) = (k : ℂ) := by
            have hmul : Complex.I * (2 * (Real.pi : ℂ)) * (-((t₁.1 : ℂ) - (t₂.1 : ℂ)) / (n : ℂ)) =
                Complex.I * (2 * (Real.pi : ℂ)) * (k : ℂ) := by
              calc
                Complex.I * (2 * (Real.pi : ℂ)) * (-((t₁.1 : ℂ) - (t₂.1 : ℂ)) / (n : ℂ))
                    = Complex.I * ((-2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ) := by
                      push_cast; ring
                _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
                _ = Complex.I * (2 * (Real.pi : ℂ)) * (k : ℂ) := by ring
            exact mul_left_cancel₀ (mul_ne_zero hI (mul_ne_zero h2 hpi)) hmul
          have hZ : -((t₁.1 : ℤ) - (t₂.1 : ℤ)) = k * (n : ℤ) := by
            have hC : -((t₁.1 : ℂ) - (t₂.1 : ℂ)) = (k : ℂ) * (n : ℂ) := by
              exact (div_eq_iff hnC).mp hdiv
            exact_mod_cast hC
          have ht1 : (t₁.1 : ℤ) < (n : ℤ) := by omega
          have ht2 : (t₂.1 : ℤ) < (n : ℤ) := by omega
          have hne : (t₁.1 : ℤ) ≠ (t₂.1 : ℤ) := by
            intro heq
            exact h (Fin.ext (by omega))
          have hk0 : k = 0 := by
            by_contra hk_ne
            rcases lt_or_gt_of_ne hk_ne with hlt | hgt
            · have : k * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
              omega
            · have : (n : ℤ) ≤ k * (n : ℤ) := by nlinarith
              omega
          subst hk0
          omega
        have hzn : z ^ n = 1 := by
          dsimp only [z]
          rw [← Complex.exp_nat_mul]
          rw [Complex.exp_eq_one_iff]
          refine ⟨-((t₁.1 : ℤ) - (t₂.1 : ℤ)), ?_⟩
          push_cast
          field_simp [hnC]
        have hgeom := geom_sum_mul z n
        rw [← Fin.sum_univ_eq_sum_range] at hgeom
        rw [hzn, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)
    simp_rw [hinner]
    have hdiag : (∑ t₁ : Fin r, ∑ t₂ : Fin r,
          Complex.exp (Complex.I * ((2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) * (a.1 : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
          (if t₁ = t₂ then (n : ℂ) else 0)) = (r : ℂ) * (n : ℂ) := by
      have h1 : ∀ t₁ : Fin r, (∑ t₂ : Fin r,
          Complex.exp (Complex.I * ((2 * Real.pi * ((t₁.1 : ℝ) - (t₂.1 : ℝ)) * (a.1 : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
          (if t₁ = t₂ then (n : ℂ) else 0)) = (n : ℂ) := by
        intro t₁
        rw [Finset.sum_eq_single t₁]
        · simp
        · intro t₂ _ hne
          rw [ite_eq_right (fun h => absurd h.symm hne), mul_zero]
        · intro h
          exact absurd (Finset.mem_univ t₁) h
      simp_rw [h1]
      simp
    rw [hdiag]
    field_simp [hnC]
  rw [hsumC]
  have hcast : ((r : ℂ) / (n : ℂ)) = (((r : ℝ) / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

end K033V2Aux

theorem Conjectures.TriangleLogSaving.K033V2 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ) (L θ : ℝ) (m : Fin B → ℕ)
 (u : Fin B → ℝ) (y : ∀ b, Fin (m b) → ℝ),
 0 < L → (B:ℝ) ≤ L → (∀ b, 1 ≤ m b ∧ 1 ≤ u b) →
 (∀ b i, u b ≤ y b i ∧ y b i ≤ 2*u b ∧ Real.log (y b i) ≤ L) →
 let M : ℝ := ∑ b, (m b:ℝ)
 1 ≤ M → Real.log (2*M) ≤ 2*L →
 let err : Fin B → ℝ := fun b =>
  let n := m b
  let ρ : Fin n → ℝ := fun i => Real.log (y b i)/L
  let r := ⌈(n:ℝ)*sSup (Set.range ρ)⌉₊
  let d : Fin n → ℝ := fun i => if r = 0 then 0 else Real.sqrt ((n:ℝ)*ρ i/(r:ℝ))
  let K : Fin n → Fin n → ℂ := fun i j =>
   ((d i*d j/(n:ℝ):ℝ):ℂ) * ∑ a : Fin r, e (2*Real.pi*(a.val:ℝ)*((i.val:ℝ)-j.val)/(n:ℝ))
  (∑ i, ρ i) - (∑ i, ∑ j, Real.cos (2*Real.pi*θ*((i.val:ℝ)-(j.val:ℝ)))*‖K i j‖^2) -
   (∑ i, min (min (ρ i) (1-ρ i)) |θ-(round θ:ℝ)|)
 |∑ b, err b| ≤ C*(M/L+L^2)) := by
  obtain ⟨C1, hC1pos, hK031⟩ := Conjectures.TriangleLogSaving.K031
  refine ⟨max (4 * Real.log 2) (4 + C1 * 2), by positivity, ?_⟩
  intro B L θ m u y hL hBL hmu hy M hM1 hlogM
  dsimp only
  let Vblock : Fin B → ℝ := fun b =>
    let n := m b
    let ρ : Fin n → ℝ := fun i => Real.log (y b i) / L
    let r := ⌈(n : ℝ) * sSup (Set.range ρ)⌉₊
    let d : Fin n → ℝ := fun i => if r = 0 then 0 else Real.sqrt ((n : ℝ) * ρ i / (r : ℝ))
    let K : Fin n → Fin n → ℂ := fun i j =>
      ((d i * d j / (n : ℝ) : ℝ) : ℂ) * ∑ a : Fin r,
        Complex.exp (Complex.I * ((2 * Real.pi * (a.val : ℝ) * ((i.val : ℝ) - j.val) / (n : ℝ) : ℝ) : ℂ))
    (∑ i, ρ i) - (∑ i, ∑ j, Real.cos (2 * Real.pi * θ * ((i.val : ℝ) - (j.val : ℝ))) * ‖K i j‖ ^ 2)
  let Tblock : Fin B → ℝ := fun b =>
    let n := m b
    let ρ : Fin n → ℝ := fun i => Real.log (y b i) / L
    ∑ i, min (min (ρ i) (1 - ρ i)) |θ - (round θ : ℝ)|
  let errInterp : Fin B → ℝ := fun b => C1 * Real.log (2 * (m b : ℝ))
  let errScale : Fin B → ℝ := fun b => 4 * ((m b : ℝ) * (Real.log 2 / L) + 1)
  have hblock : ∀ b : Fin B, |Vblock b - Tblock b| ≤ errInterp b + errScale b := by
    intro b
    set n := m b
    have hn : 1 ≤ n := (hmu b).1
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hu1 : 1 ≤ u b := (hmu b).2
    let ρ : Fin n → ℝ := fun i => Real.log (y b i) / L
    have hρ0 : ∀ i : Fin n, 0 ≤ ρ i := by
      intro i
      exact div_nonneg (Real.log_nonneg (le_trans hu1 (hy b i).1)) hL.le
    have hρ1 : ∀ i : Fin n, ρ i ≤ 1 := by
      intro i
      exact (div_le_one hL).mpr (hy b i).2.2
    have hne : (Set.range ρ).Nonempty := by
      refine ⟨ρ ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
    have hbdd : BddAbove (Set.range ρ) := ⟨1, by rintro _ ⟨i, rfl⟩; exact hρ1 i⟩
    have hsup0 : 0 ≤ sSup (Set.range ρ) :=
      le_trans (hρ0 ⟨0, by omega⟩) (le_csSup hbdd ⟨⟨0, by omega⟩, rfl⟩)
    have hsup1 : sSup (Set.range ρ) ≤ 1 :=
      csSup_le hne (by rintro _ ⟨i, rfl⟩; exact hρ1 i)
    set r := ⌈(n : ℝ) * sSup (Set.range ρ)⌉₊ with hr_def
    have hr_le : r ≤ n := by
      rw [hr_def]
      exact Nat.ceil_le.mpr (by nlinarith)
    let η : ℝ := (r : ℝ) / (n : ℝ)
    have hη0 : 0 ≤ η := by positivity
    have hη1 : η ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hr_le)
    have hρ_le_η : ∀ i : Fin n, ρ i ≤ η := by
      intro i
      dsimp only [η]
      rw [le_div_iff₀ hnR]
      calc
        ρ i * (n : ℝ) = (n : ℝ) * ρ i := mul_comm _ _
        _ ≤ (n : ℝ) * sSup (Set.range ρ) :=
          mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨i, rfl⟩) hnR.le
        _ ≤ (r : ℝ) := Nat.le_ceil _
    have hη_sub_ρ : ∀ i : Fin n, η - ρ i ≤ Real.log 2 / L + 1 / (n : ℝ) := by
      intro i
      have hsup_le : sSup (Set.range ρ) ≤ ρ i + Real.log 2 / L := by
        refine csSup_le hne ?_
        rintro _ ⟨j, rfl⟩
        have hyj : y b j ≤ 2 * y b i := by linarith [(hy b i).1, (hy b j).2.1]
        have hyi_pos : 0 < y b i := by linarith [(hy b i).1]
        have hyj_pos : 0 < y b j := by linarith [(hy b j).1]
        have hlog_le : Real.log (y b j) ≤ Real.log 2 + Real.log (y b i) := by
          calc
            Real.log (y b j) ≤ Real.log (2 * y b i) := Real.log_le_log hyj_pos hyj
            _ = Real.log 2 + Real.log (y b i) := Real.log_mul (by norm_num) hyi_pos.ne'
        dsimp only [ρ]
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hL.le
      have hr_lt : (r : ℝ) < (n : ℝ) * sSup (Set.range ρ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hnR.le hsup0)
      have hη_le : η ≤ sSup (Set.range ρ) + 1 / (n : ℝ) := by
        dsimp only [η]
        rw [div_le_iff₀ hnR]
        have : (sSup (Set.range ρ) + 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * sSup (Set.range ρ) + 1 := by
          field_simp [hnR.ne']
        linarith
      linarith
    have hsum_η_ρ : (∑ i : Fin n, (η - ρ i)) ≤ (n : ℝ) * (Real.log 2 / L) + 1 := by
      calc
        (∑ i : Fin n, (η - ρ i)) ≤ ∑ _i : Fin n, (Real.log 2 / L + 1 / (n : ℝ)) :=
          Finset.sum_le_sum fun i _ => hη_sub_ρ i
        _ = (n : ℝ) * (Real.log 2 / L) + 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
            mul_one_div_cancel hnR.ne']
    let P : Fin n → Fin n → ℂ := fun i j =>
      (1 / (n : ℂ)) * ∑ t : Fin r,
        Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))
    let f : Fin n → ℂ := fun i =>
      Complex.exp (Complex.I * ((2 * Real.pi * θ * (i.1 : ℝ) : ℝ) : ℂ))
    have hf : ∀ i : Fin n, ‖f i‖ = 1 := fun i => Complex.norm_exp_I_mul_ofReal _
    have hK32 := Conjectures.TriangleLogSaving.K032 n η |θ - (round θ : ℝ)| P ρ f
      hη0 hη1 (abs_nonneg _) (fun i => ⟨hρ0 i, hρ_le_η i⟩)
      (K033V2Aux.proj_row_sum n r hn hr_le) (K033V2Aux.proj_symm n r) hf
    have hK31 := hK031 n r θ hn hr_le
    dsimp only at hK31 hK32
    have hVP_eq : ((∑ _a : Fin n, η) -
        (∑ a : Fin n, ∑ b' : Fin n, f a * starRingEnd ℂ (f b') * ((‖P a b'‖ ^ 2 : ℝ) : ℂ)).re) =
        ((r : ℝ) - (∑ a : Fin n, ∑ b' : Fin n,
          Complex.exp (Complex.I * ((2 * Real.pi * θ * ((a.1 : ℝ) - (b'.1 : ℝ)) : ℝ) : ℂ)) *
          ((‖P a b'‖ ^ 2 : ℝ) : ℂ)).re) := by
      congr 1
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
        exact mul_div_cancel₀ _ hnR.ne'
      · congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        dsimp only [f]
        rw [K033V2Aux.conj_exp_I_ofReal, ← Complex.exp_add]
        congr 1
        push_cast
        ring
    have hVK_eq : ((∑ a : Fin n, ρ a) -
        (∑ a : Fin n, ∑ b' : Fin n,
          f a * starRingEnd ℂ (f b') *
            ((((if η = 0 then 0 else Real.sqrt (ρ a / η)) ^ 2 *
              (if η = 0 then 0 else Real.sqrt (ρ b' / η)) ^ 2 * ‖P a b'‖ ^ 2 : ℝ) : ℂ))).re) =
        Vblock b := by
      dsimp only [Vblock]
      congr 1
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd_eq : ∀ k : Fin n,
          (if η = 0 then (0 : ℝ) else Real.sqrt (ρ k / η)) =
          (if r = 0 then (0 : ℝ) else Real.sqrt ((n : ℝ) * ρ k / (r : ℝ))) := by
        intro k
        have hiff : η = 0 ↔ r = 0 := by
          dsimp only [η]
          rw [div_eq_zero_iff]
          simp [hnR.ne']
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · congr 1
          dsimp only [η]
          field_simp [hnR.ne']
      rw [hd_eq i, hd_eq j]
      set d : Fin n → ℝ := fun k => if r = 0 then 0 else Real.sqrt ((n : ℝ) * ρ k / (r : ℝ))
      have hK_norm : ‖((d i * d j / (n : ℝ) : ℝ) : ℂ) * ∑ t : Fin r,
            Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ))‖ ^ 2 =
          d i ^ 2 * d j ^ 2 * ‖P i j‖ ^ 2 := by
        have hK_eq : ((d i * d j / (n : ℝ) : ℝ) : ℂ) * ∑ t : Fin r,
              Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ)) =
            ((d i * d j : ℝ) : ℂ) * P i j := by
          dsimp only [P]
          push_cast
          ring
        rw [hK_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
      rw [hK_norm]
      have hfe : f i * starRingEnd ℂ (f j) =
          Complex.exp (Complex.I * ((2 * Real.pi * θ * ((i.1 : ℝ) - (j.1 : ℝ)) : ℝ) : ℂ)) := by
        dsimp only [f]
        rw [K033V2Aux.conj_exp_I_ofReal, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hfe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      rw [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hT_eq : (∑ _a : Fin n, min (min η (1 - η)) |θ - (round θ : ℝ)|) =
        (n : ℝ) * min (min ((r : ℝ) / (n : ℝ)) (1 - (r : ℝ) / (n : ℝ))) |θ - (round θ : ℝ)| := by
      simp [η]
    rw [hVP_eq, hVK_eq, hT_eq] at hK32
    set VP := (r : ℝ) - (∑ a : Fin n, ∑ b' : Fin n,
      Complex.exp (Complex.I * ((2 * Real.pi * θ * ((a.1 : ℝ) - (b'.1 : ℝ)) : ℝ) : ℂ)) *
      ((‖P a b'‖ ^ 2 : ℝ) : ℂ)).re
    set TP := (n : ℝ) * min (min ((r : ℝ) / (n : ℝ)) (1 - (r : ℝ) / (n : ℝ))) |θ - (round θ : ℝ)|
    calc
      |Vblock b - Tblock b| = |(Vblock b - VP) + (VP - TP) + (TP - Tblock b)| := by ring_nf
      _ ≤ |Vblock b - VP| + |VP - TP| + |TP - Tblock b| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 3 * (∑ i : Fin n, (η - ρ i)) + C1 * Real.log (2 * (n : ℝ)) +
            (∑ i : Fin n, (η - ρ i)) := by
        exact add_le_add (add_le_add hK32.1 hK31) hK32.2
      _ = C1 * Real.log (2 * (n : ℝ)) + 4 * (∑ i : Fin n, (η - ρ i)) := by ring
      _ ≤ errInterp b + errScale b := by
        dsimp only [errInterp, errScale]
        gcongr
  have hMnat : 1 ≤ ∑ b : Fin B, m b := by
    have : (1 : ℝ) ≤ ((∑ b : Fin B, m b : ℕ) : ℝ) := by
      push_cast
      exact hM1
    exact_mod_cast this
  have hlogM' : Real.log (2 * ((∑ b : Fin B, m b : ℕ) : ℝ)) ≤ 2 * L := by
    push_cast
    exact hlogM
  have hK33 := Conjectures.TriangleLogSaving.K033 B L C1 2 m Vblock Tblock errInterp errScale
    hL hC1pos.le (by norm_num) hBL (fun b => (hmu b).1) hMnat hlogM' hblock
    (fun _ => le_rfl) (fun _ => le_rfl)
  have hres : |(∑ b : Fin B, Vblock b) - (∑ b : Fin B, Tblock b)| ≤
      max (4 * Real.log 2) (4 + C1 * 2) * ((∑ b : Fin B, (m b : ℝ)) / L + L ^ 2) := by
    have hMcast : (((∑ b : Fin B, m b : ℕ) : ℝ)) = ∑ b : Fin B, (m b : ℝ) := by push_cast; rfl
    rw [hMcast] at hK33
    have hML_nn : 0 ≤ (∑ b : Fin B, (m b : ℝ)) / L := by
      have : (0 : ℝ) ≤ ∑ b : Fin B, (m b : ℝ) := Finset.sum_nonneg fun b _ => Nat.cast_nonneg _
      exact div_nonneg this hL.le
    have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
    calc
      |(∑ b : Fin B, Vblock b) - (∑ b : Fin B, Tblock b)|
          ≤ (4 * Real.log 2) * ((∑ b : Fin B, (m b : ℝ)) / L) + (4 + C1 * 2) * L ^ 2 := hK33
      _ ≤ max (4 * Real.log 2) (4 + C1 * 2) * ((∑ b : Fin B, (m b : ℝ)) / L) +
            max (4 * Real.log 2) (4 + C1 * 2) * L ^ 2 := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = max (4 * Real.log 2) (4 + C1 * 2) * ((∑ b : Fin B, (m b : ℝ)) / L + L ^ 2) := by ring
  simpa only [Vblock, Tblock, Finset.sum_sub_distrib] using hres
