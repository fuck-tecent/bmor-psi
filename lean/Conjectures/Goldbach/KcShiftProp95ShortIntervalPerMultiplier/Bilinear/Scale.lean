import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.Windows
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.Bucket
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Lem1019Core
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical KcSec10 KcSec10.Bil KcShift95.Reduction
noncomputable section
set_option maxHeartbeats 5000000 in
theorem scale_bound_of_square (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (hadm : Adm k lam)
    (hV : ∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet H k lam i, (1:ℝ)/ℓ)
    (I₁ I₂ : Finset ℕ) (α β h c : ℕ → ℂ) (hh : ∀ a, ‖h a‖ ≤ 1)
    (xmax l Mprod E d₁ Csq : ℝ) (hl : 0 < l) (hlx : l ≤ xmax) (hN : |(N:ℝ)| ≤ xmax)
    (hMprod : 0 < Mprod) (hCsq : 0 < Csq) (hLpos : 0 < Real.log (H:ℝ))
    (hd1 : Real.log (H:ℝ)^(-(2*d₁))*xmax ≤ min 1 (l/Mprod)*l)
    (T : ℕ → ℝ × ℝ) (Y : ℕ) (hY : 1 ≤ Y)
    (hT : ∀ a ∈ KcThm26.AY H k lam Y, (N:ℝ) ≤ (T a).1 ∧ (T a).2 ≤ xmax ∧ (T a).2-(T a).1=l)
    (hAt : KcShiftTII.AY (H:ℝ) N k lam Y = KcThm26.AY H k lam Y)
    (hsqrt : Real.sqrt ((⌊5*(H:ℝ)⌋₊:ℕ):ℝ) ≤ 3*l/(Y:ℝ))
    (sc : ℝ) (hsc : SigmaStarBd ⌊5*(H:ℝ)⌋₊ c sc)
    (hSq : ∀ v : ℝ, 0 < v → v ≤ 1 →
      Real.log (H:ℝ)^(-(2*d₁)) ≤ v*min 1 (l/Mprod) →
      ∀ h' : ℕ → ℂ, (∀ a, ‖h' a‖ ≤ 1) →
      (∀ a ∈ KcThm26.AY H k lam Y, v < Wide.Born.nuY H (N:ℝ) k lam T Y a → h' a=0) →
      QYc (H:ℝ) N k lam η (cellWeight h' T) I₁ I₂ α β Y ≤
        Csq*Mprod*(Y:ℝ)*Real.log (H:ℝ)^(-E)*Real.sqrt (v*min 1 (l/Mprod))) :
    ‖∑ q ∈ Icc 1 ⌊5*(H:ℝ)⌋₊, c q*SYc (H:ℝ) N k lam η (cellWeight h T) I₁ I₂ α β Y q‖ ≤
      108 * Real.sqrt Csq * (xmax*l)^((1:ℝ)/4) * Real.sqrt Mprod *
        (min 1 (l/Mprod))^((1:ℝ)/4) * Real.log (H:ℝ)^(-E/2) * sc := by
  set A := KcThm26.AY H k lam Y with hAdef
  set L := Real.log (H : ℝ) with hLdef
  set μ := min 1 (l / Mprod) with hμdef
  have hμ0 : 0 < μ := lt_min one_pos (by positivity)
  have hNPpos : 0 < xmax := hl.trans_le hlx
  have hratio1 : 1 ≤ xmax / l := by rw [one_le_div hl]; exact hlx
  set K : ℕ := ⌊xmax / l⌋₊ with hKdef
  have hK1 : 1 ≤ K := Nat.le_floor hratio1
  set J : ℕ := Nat.log 2 K with hJdef
  have h2J_le : ((2 ^ J : ℕ) : ℝ) ≤ xmax / l := by
    have h1 : 2 ^ J ≤ K := Nat.pow_log_le_self 2 (by omega)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
  have h2J1_gt : xmax / l < ((2 ^ (J + 1) : ℕ) : ℝ) := by
    have h1 : K < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have h2 : xmax / l < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (K : ℝ) + 1 ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast (show K + 1 ≤ 2 ^ (J + 1) by omega)
    linarith
  -- every `a ∈ A` has `nuY a ≤ 1`
  have hnu_le_one : ∀ a ∈ A, Wide.Born.nuY H (N:ℝ) k lam T Y a ≤ 1 := by
    intro a _
    unfold Wide.Born.nuY Wide.Born.Nb
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun b _ _ => varpi_nonneg H k lam hV b)) ?_
    exact sum_varpi_le_one hadm A (fun b hb => (Finset.mem_filter.mp hb).2) hV
  -- dyadic buckets `U r` for `r ∈ range (J + 1)`
  let U : ℕ → Finset ℕ := fun r =>
    if r < J then
      A.filter (fun a => (2 : ℝ) ^ (-((r : ℤ) + 1)) < Wide.Born.nuY H (N:ℝ) k lam T Y a ∧
        Wide.Born.nuY H (N:ℝ) k lam T Y a ≤ (2 : ℝ) ^ (-(r : ℤ)))
    else
      A.filter (fun a => Wide.Born.nuY H (N:ℝ) k lam T Y a ≤ (2 : ℝ) ^ (-(J : ℤ)))
  have hU_sub : ∀ r ∈ Finset.range (J + 1), U r ⊆ A := by
    intro r _
    dsimp only [U]
    split_ifs <;> exact Finset.filter_subset _ _
  -- every `a ∈ A` lies in a unique bucket `r ∈ range (J + 1)`
  have hU_part : ∀ a ∈ A, (∑ r ∈ Finset.range (J + 1), if a ∈ U r then (1 : ℂ) else 0) = 1 := by
    intro a ha
    set v := Wide.Born.nuY H (N:ℝ) k lam T Y a with hv
    have hv1 : v ≤ 1 := hnu_le_one a ha
    by_cases hvJ : v ≤ (2 : ℝ) ^ (-(J : ℤ))
    · rw [Finset.sum_eq_single J]
      · have : a ∈ U J := by
          simp only [U, lt_irrefl J, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨ha, hvJ⟩
        rw [if_pos this]
      · intro r hr hrJ
        have hlt : r < J := by have := Finset.mem_range.mp hr; omega
        rw [if_neg]
        intro hmem
        simp only [U, hlt, ↓reduceIte] at hmem
        have hgt := (Finset.mem_filter.mp hmem).2.1
        have hmono : (2 : ℝ) ^ (-(J : ℤ)) ≤ (2 : ℝ) ^ (-((r : ℤ) + 1)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith
      · intro hJmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self J)) hJmem
    · push Not at hvJ
      -- find the unique `r < J` with `2^(-(r+1)) < v ≤ 2^(-r)`
      have hex : ∃ r : ℕ, r < J ∧ (2 : ℝ) ^ (-((r : ℤ) + 1)) < v ∧ v ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
        set S : Finset ℕ := (Finset.range J).filter (fun r : ℕ => (2 : ℝ) ^ (-((r : ℤ) + 1)) < v)
        have hSne : S.Nonempty := by
          have hJpos : 0 < J := by
            by_contra h0
            have : J = 0 := by omega
            rw [this] at hvJ
            simp at hvJ
            linarith
          refine ⟨J - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
          have heq : (2 : ℝ) ^ (-(((J - 1 : ℕ) : ℤ) + 1)) = (2 : ℝ) ^ (-(J : ℤ)) := by
            congr 1; omega
          linarith
        set r₀ : ℕ := S.min' hSne
        have hr₀S : r₀ ∈ S := S.min'_mem hSne
        have hr₀J : r₀ < J := Finset.mem_range.mp (Finset.mem_filter.mp hr₀S).1
        have hr₀gt : (2 : ℝ) ^ (-((r₀ : ℤ) + 1)) < v := (Finset.mem_filter.mp hr₀S).2
        refine ⟨r₀, hr₀J, hr₀gt, ?_⟩
        rcases Nat.eq_zero_or_pos r₀ with h0 | hpos
        · rw [h0]; simpa using hv1
        · by_contra hgt
          push Not at hgt
          have hmem : r₀ - 1 ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            have heq : (2 : ℝ) ^ (-(((r₀ - 1 : ℕ) : ℤ) + 1)) = (2 : ℝ) ^ (-(r₀ : ℤ)) := by
              congr 1; omega
            linarith
          have hle := S.min'_le (r₀ - 1) hmem
          omega
      obtain ⟨r₀, hr₀J, hr₀1, hr₀2⟩ := hex
      rw [Finset.sum_eq_single r₀]
      · have : a ∈ U r₀ := by
          simp only [U, hr₀J, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨ha, hr₀1, hr₀2⟩
        rw [if_pos this]
      · intro r hr hne
        rw [if_neg]
        intro hmem
        by_cases hrJ : r < J
        · simp only [U, hrJ, ↓reduceIte] at hmem
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hmem
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hmono : (2 : ℝ) ^ (-(r₀ : ℤ)) ≤ (2 : ℝ) ^ (-((r : ℤ) + 1)) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            linarith
          · have hmono : (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (-((r₀ : ℤ) + 1)) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            linarith
        · simp only [U, hrJ, ↓reduceIte] at hmem
          have h2 := (Finset.mem_filter.mp hmem).2
          linarith
      · intro hrmem; exact absurd (Finset.mem_range.mpr (by omega)) hrmem
  -- split `SYT ... h` into the sum over buckets `r ∈ range (J + 1)`
  have hsplit : ∑ q ∈ Finset.Icc 1 ⌊5*(H:ℝ)⌋₊,
      c q * SYc (H:ℝ) N k lam η (cellWeight h T) I₁ I₂ α β Y q =
      ∑ r ∈ Finset.range (J + 1), ∑ q ∈ Finset.Icc 1 ⌊5*(H:ℝ)⌋₊,
        c q * SYc (H:ℝ) N k lam η (cellWeight (fun a => if a ∈ U r then h a else 0) T) I₁ I₂ α β Y q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [SYc_lin,KcSec10.Cells.lin,hAt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_mul]
    congr 1
    have h1 : (∑ r ∈ Finset.range (J+1), if a ∈ U r then h a else 0) =
        (∑ r ∈ Finset.range (J+1), if a ∈ U r then (1:ℂ) else 0) * h a := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [h1,hU_part a ha,one_mul]
  -- bound each bucket `r ∈ range (J + 1)`
  have hbuck : ∀ r ∈ Finset.range (J + 1),
      ‖∑ q ∈ Finset.Icc 1 ⌊5*(H:ℝ)⌋₊,
          c q * SYc (H:ℝ) N k lam η (cellWeight (fun a => if a ∈ U r then h a else 0) T) I₁ I₂ α β Y q‖ ≤
        9 * Real.sqrt Csq * Real.sqrt l * Real.sqrt Mprod * μ ^ ((1 : ℝ) / 4) *
          L ^ (-E / 2) * sc * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r := by
    intro r hr
    have hrJ : r ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    obtain ⟨zs, hcov, hcard1, hcard2⟩ :=
      window_cover_fixed H N k lam hadm hV xmax l hl hlx hN T Y hY hT (U r) (hU_sub r hr)
    -- `zs.card ≤ 12 * 2^r`
    have hMz : (zs.card : ℝ) ≤ 27 * (2 : ℝ) ^ r := by
      by_cases hlt : r < J
      · have hν : (0 : ℝ) < (2 : ℝ) ^ (-((r : ℤ) + 1)) := by positivity
        have hνU : ∀ a ∈ U r, (2 : ℝ) ^ (-((r : ℤ) + 1)) < Wide.Born.nuY H (N:ℝ) k lam T Y a := by
          intro a ha
          simp only [U, hlt, ↓reduceIte] at ha
          exact (Finset.mem_filter.mp ha).2.1
        have h6 := hcard2 ((2 : ℝ) ^ (-((r : ℤ) + 1))) hν hνU
        have e : (2 : ℝ) ^ (-((r : ℤ) + 1)) = ((2 : ℝ) ^ (r + 1))⁻¹ := by
          rw [zpow_neg]; norm_cast
        rw [e, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h6
        rw [pow_succ] at h6
        have hnn : 0 ≤ (2:ℝ)^r := by positivity
        linarith
      · have hr_eq : r = J := by omega
        subst hr_eq
        have h2 : ((2 ^ (J + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ J := by
          push_cast; rw [pow_succ]; ring
        have hrat : 9*xmax/l = 9*(xmax/l) := by ring
        rw [hrat] at hcard1
        have he2 : 0 ≤ (2:ℝ)^J := by positivity
        linarith
    -- square bound with `υ₁ = 2^(-r)`
    set υ₁ : ℝ := (2 : ℝ) ^ (-(r : ℤ)) with hυdef
    have hυ0 : 0 < υ₁ := by positivity
    have hυ1 : υ₁ ≤ 1 := by
      rw [hυdef]
      calc (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = 1 := zpow_zero 2
    have hυ_ge : l / xmax ≤ υ₁ := by
      rw [hυdef, zpow_neg, zpow_natCast, div_le_iff₀ hNPpos]
      have h2r : (2 : ℝ) ^ r ≤ ((2 ^ J : ℕ) : ℝ) := by
        push_cast; exact pow_le_pow_right₀ (by norm_num) hrJ
      have h2r' : (2 : ℝ) ^ r ≤ xmax / l := le_trans h2r h2J_le
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [le_div_iff₀ hl] at h2r'
      calc l ≤ (xmax / (2 : ℝ) ^ r) := by rw [le_div_iff₀ hpos2]; linarith
        _ = ((2 : ℝ) ^ r)⁻¹ * xmax := by field_simp
    have hd1' : L ^ (-(2 * d₁)) ≤ υ₁ * μ := by
      have h1 : L ^ (-(2 * d₁)) ≤ (l / xmax) * μ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hNPpos]
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right hυ_ge hμ0.le)
    have hSq_r := hSq υ₁ hυ0 hυ1 hd1' (fun a => if a ∈ U r then h a else 0)
      (fun a => by split_ifs; exact hh a; simp)
      (fun a ha hgt => by
        rw [if_neg]
        intro haU
        by_cases hlt : r < J
        · simp only [U, hlt, ↓reduceIte] at haU
          linarith [(Finset.mem_filter.mp haU).2.2]
        · simp only [U, hlt, ↓reduceIte] at haU
          have : r = J := by omega
          subst this
          linarith [(Finset.mem_filter.mp haU).2])
    set Sbd : ℝ := Csq * Mprod * L ^ (-E) * Real.sqrt (υ₁ * μ) with hSbddef
    have hSbd0 : 0 ≤ Sbd := by positivity
    have hSq_r' : QYc (H:ℝ) N k lam η
        (cellWeight (fun a => if a ∈ U r then h a else 0) T) I₁ I₂ α β Y ≤ Sbd * (Y : ℝ) := by
      refine hSq_r.trans (le_of_eq ?_)
      rw [hSbddef]; ring
    have hbc := bucket_cauchy (H:ℝ) N k lam η I₁ I₂ α β h c T Y hY l hl hsqrt (U r) zs
      (27*(2:ℝ)^r) hMz hcov sc Sbd hsc hSbd0 hSq_r'
    refine hbc.trans (le_of_eq ?_)
    -- algebraic identity for the square root
    have htarget_nn : 0 ≤ 9 * Real.sqrt Csq * Real.sqrt l * Real.sqrt Mprod *
        μ ^ ((1 : ℝ) / 4) * L ^ (-E / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r := by positivity
    have hsq_eq : 3 * (27 * (2 : ℝ) ^ r) * l * Sbd =
        (9 * Real.sqrt Csq * Real.sqrt l * Real.sqrt Mprod * μ ^ ((1 : ℝ) / 4) *
          L ^ (-E / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r) ^ 2 := by
      rw [hSbddef]
      have h1 : (Real.sqrt Csq) ^ 2 = Csq := Real.sq_sqrt hCsq.le
      have h2 : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl.le
      have h3 : (Real.sqrt Mprod) ^ 2 = Mprod := Real.sq_sqrt hMprod.le
      have h4 : (μ ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt μ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hμ0.le]; norm_num
      have h5 : (L ^ (-E / 2)) ^ 2 = L ^ (-E) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
      have h6 : (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r) ^ 2 = (2 : ℝ) ^ r * Real.sqrt υ₁ := by
        have h2pos : (0 : ℝ) < 2 := by norm_num
        rw [hυdef, zpow_neg, zpow_natCast, Real.sqrt_inv, Real.sqrt_eq_rpow]
        have hr1 : (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r) ^ 2 = (2 : ℝ) ^ ((r : ℝ) / 2) := by
          rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)),
            ← Real.rpow_mul h2pos.le]
          congr 1; push_cast; ring
        have hr2 : ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((r : ℝ) / 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul h2pos.le]
          congr 1; ring
        have hr3 : (2 : ℝ) ^ r = (2 : ℝ) ^ ((r : ℝ) / 2) * (2 : ℝ) ^ ((r : ℝ) / 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add h2pos]
          congr 1; ring
        rw [hr1, hr2, hr3]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ((r : ℝ) / 2) := by positivity
        field_simp
      rw [Real.sqrt_mul hυ0.le μ]
      have hexp : (9 * Real.sqrt Csq * Real.sqrt l * Real.sqrt Mprod * μ ^ ((1 : ℝ) / 4) *
          L ^ (-E / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r) ^ 2 =
          81 * (Real.sqrt Csq) ^ 2 * (Real.sqrt l) ^ 2 * (Real.sqrt Mprod) ^ 2 *
            (μ ^ ((1 : ℝ) / 4)) ^ 2 * (L ^ (-E / 2)) ^ 2 * (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r) ^ 2 := by
        ring
      rw [hexp, h1, h2, h3, h4, h5, h6]
      ring
    rw [hsq_eq, Real.sqrt_sq htarget_nn]
    ring
  -- sum over `r ∈ range (J + 1)`
  rw [hsplit]
  set P : ℝ := 9 * Real.sqrt Csq * Real.sqrt l * Real.sqrt Mprod * μ ^ ((1 : ℝ) / 4) *
    L ^ (-E / 2) * sc with hPdef
  have hP0 : 0 ≤ P := by have := hsc.1; positivity
  have hgeom := sum_two_quarter_pow_le J
  have h2J4 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ J ≤ (xmax / l) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) J,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) (by simpa using h2J_le) (by norm_num)
  have hcomb : Real.sqrt l * (xmax / l) ^ ((1 : ℝ) / 4) =
      (xmax * l) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hNPpos.le hl.le, Real.mul_rpow hNPpos.le hl.le]
    have e : l ^ ((1 : ℝ) / 2) = l ^ ((1 : ℝ) / 4) * l ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hl]; norm_num
    have hl4 : 0 < l ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hl _
    rw [e]; field_simp
  calc ‖∑ r ∈ Finset.range (J + 1), ∑ q ∈ Finset.Icc 1 ⌊5*(H:ℝ)⌋₊,
          c q * SYc (H:ℝ) N k lam η (cellWeight (fun a => if a ∈ U r then h a else 0) T) I₁ I₂ α β Y q‖
      ≤ ∑ r ∈ Finset.range (J + 1), ‖∑ q ∈ Finset.Icc 1 ⌊5*(H:ℝ)⌋₊,
          c q * SYc (H:ℝ) N k lam η (cellWeight (fun a => if a ∈ U r then h a else 0) T) I₁ I₂ α β Y q‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range (J + 1), P * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r :=
        Finset.sum_le_sum hbuck
    _ = P * ∑ r ∈ Finset.range (J + 1), ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r := (Finset.mul_sum _ _ _).symm
    _ ≤ P * (12 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ J) := mul_le_mul_of_nonneg_left hgeom hP0
    _ ≤ P * (12 * (xmax / l) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2J4 (by norm_num)) hP0
    _ = 108 * Real.sqrt Csq * (Real.sqrt l * (xmax / l) ^ ((1 : ℝ) / 4)) *
          Real.sqrt Mprod * μ ^ ((1 : ℝ) / 4) * L ^ (-E / 2) * sc := by rw [hPdef]; ring
    _ = _ := by rw [hcomb]

end
end KcShift95.Bilinear
