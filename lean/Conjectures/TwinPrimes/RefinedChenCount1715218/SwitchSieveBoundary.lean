import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Bjs.Sieve.BuchstabFunctions.Monotonicity
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveMainCost
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.RI.PresievedRosser

section PartSieveTail

open MeasureTheory intervalIntegral Set BuchstabSwitching

namespace ChenTriangle

private noncomputable def gap (s : ℝ) := s * buchstabDiff 2 s

private theorem gap_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ gap s := by
  unfold gap buchstabDiff
  have hs' : 0 < s := by linarith
  exact mul_nonneg hs'.le (sub_nonneg.mpr (buchstabf_lt_buchstabF (by norm_num) hs').le)

private theorem gap_cont : ContinuousOn gap (Ici 1) := by
  refine (continuous_id.continuousOn.mul ((buchstabF_continuousOn 2).sub
    (buchstabf_continuousOn 2))).mono ?_
  intro x hx
  simp only [mem_Ici] at hx
  exact zero_lt_one.trans_le hx

private theorem gap_anti : AntitoneOn gap (Ici 1) := by
  intro x hx y hy hxy
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  have hconst (s : ℝ) (hs : 1 ≤ s) (hs' : s ≤ 2) : gap s = 2 := by
    unfold gap buchstabDiff
    have hs₀ : 0 < s := zero_lt_one.trans_le hs
    rw [buchstabF_on_zero_two _ hs₀ hs', buchstabf_le_two _ hs', sub_zero, mul_div_cancel₀ _ hs₀.ne']
  by_cases hy₂ : y ≤ 2
  · rw [hconst _ hy hy₂, hconst _ hx (hxy.trans hy₂)]
  have h₂ : (2:ℝ) ≤ y := le_of_not_ge hy₂
  let a : ℝ := max 2 x
  have ha : 2 ≤ a := le_max_left _ _
  have hay : a ≤ y := max_le h₂ hxy
  have hrec := buchstabDiff_integral_eq 2 ha hay
  have hnonneg : 0 ≤ ∫ t in a..y, buchstabDiff 2 (t-1) :=
    intervalIntegral.integral_nonneg hay fun t ht => (sub_nonneg.mpr (buchstabf_lt_buchstabF (by norm_num) (by linarith [ht.1] : 0 < t-1)).le)
  have hle : gap y ≤ gap a := by
    change gap y - gap a = - (∫ t in a..y, buchstabDiff 2 (t-1)) at hrec
    linarith
  rcases le_total x 2 with h | h
  · rwa [show a = 2 from max_eq_left h, hconst 2 (by norm_num) le_rfl, ← hconst x hx h] at hle
  · simpa [a, max_eq_right h] using hle

private theorem gap_at_nat (n : ℕ) (hn : 2 ≤ n) : gap (n:ℝ) ≤ 2 / ((n-1).factorial : ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    norm_num [gap,buchstabDiff,buchstabF_on_zero_two,buchstabf_le_two]
  | succ k ih =>
    let n : ℝ := (↑(2+k+1):ℝ)
    have hn : 2 ≤ n := by
      dsimp [n]
      exact_mod_cast (show 2 ≤ 2+k+1 by omega)
    have hre := buchstabDiff_self_integral 2 hn
    change (n-1)*gap n = ∫ t in (n-1)..n, gap t at hre
    have hmono : ∀ t ∈ Icc (n-1) n, gap t ≤ gap (n-1) := by
      intro t ht
      have h₁ : n-1 ∈ Ici (1:ℝ) := by simp only [mem_Ici]; linarith
      exact gap_anti h₁ (le_trans h₁ ht.1) ht.1
    have hab : n-1 ≤ n := by linarith
    have hsub : Icc (n-1) n ⊆ Ici 1 := by
      intro t ht
      simp only [mem_Ici]
      linarith [ht.1]
    have hint : IntervalIntegrable gap volume (n-1) n :=
      (gap_cont.mono (by simpa [uIcc_of_le hab] using hsub)).intervalIntegrable
    have hbound := intervalIntegral.integral_mono_on hab hint (intervalIntegrable_const (c := gap (n-1))) hmono
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show n-(n-1) = 1 by ring, one_mul, ← hre] at hbound
    have he : n-1 = ((2 + k : ℕ) : ℝ) := by dsimp [n]; push_cast; ring
    rw [he] at hbound
    have hfac : (2+k+1-1).factorial = (2+k)*(2+k-1).factorial := by
      rw [show 2+k+1-1 = (2+k-1)+1 by omega, Nat.factorial_succ]
      congr 1
      omega
    have hnk : 0 < (↑(2 + k : ℕ) : ℝ) := by positivity
    rw [show 2 + k.succ = 2+k+1 by omega, hfac, Nat.cast_mul, mul_comm ((↑(2+k:ℕ):ℝ)), ← div_div]
    apply (le_div_iff₀ hnk).mpr
    have h : gap n * ((2+k:ℕ):ℝ) ≤ gap ((2+k:ℕ):ℝ) := by simpa [mul_comm] using hbound
    exact h.trans (ih (by omega))

/-- The normalized sieve functions differ by at most 2/n! above n. -/
theorem sieve_profile_gap {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : (n:ℝ) ≤ s) :
    buchstabF 2 s - buchstabf 2 s ≤ 2 / (n.factorial:ℝ) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hs₀ : 0 < s := hn₀.trans_le hs
  have h := (gap_anti (by show 1 ≤ (n:ℝ); linarith)
      (by show 1 ≤ s; linarith) hs).trans (gap_at_nat n hn)
  have hfac : n.factorial = n*(n-1).factorial := by
    conv_lhs => rw [show n = (n-1)+1 by omega, Nat.factorial_succ]
    congr 1
    omega
  have hd := sub_nonneg.mpr (buchstabf_lt_buchstabF (c := 2) (by norm_num) hs₀).le
  have he : (n:ℝ)*(buchstabF 2 s - buchstabf 2 s) ≤ 2 / ((n-1).factorial:ℝ) :=
    (mul_le_mul_of_nonneg_right hs hd).trans h
  rw [hfac, Nat.cast_mul, mul_comm, ← div_div]
  exact (le_div_iff₀ hn₀).mpr (by simpa [mul_comm] using he)

end ChenTriangle

end PartSieveTail

section PartSieveBoundary

open Finset Filter BuchstabSwitching MeasureTheory TwinSwitch.Sieve
open scoped Topology BigOperators

namespace ChenTriangle.Boundary

noncomputable section

/- Generalize the local quadrature of SieveResidual to expose every
parity and the full admissible scale interval for a signed sieve. -/
theorem boundary_nonneg {g : ℕ → ℝ} {D : ℝ} {P : Finset ℕ} {n : ℕ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) :
    0 ≤ T_sum g n D P := by
  rw [T_sum]
  apply Finset.sum_nonneg
  intro S hS
  split_ifs with hn
  · have hs := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    apply mul_nonneg
    · exact Finset.prod_nonneg fun p hp => (hg p (hs hp)).1
    · exact sieveV_nonneg fun p hp => (hg p (Finset.mem_filter.mp hp).1).2
  · exact le_rfl

theorem siftPrimes_spec {z : ℝ} {p : ℕ} (hp : p ∈ ChenCore.siftPrimes 2 1 z) :
    2 < p ∧ (p : ℝ) < z := by
  have h := Finset.mem_filter.mp hp
  exact ⟨h.2.2.1, Nat.lt_ceil.mp (Finset.mem_range.mp h.1)⟩

theorem chenG_interval {p : ℕ} (hp : 2 < p) :
    0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p < 1 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  rw [ChenCore.chenG, ite_eq_left hp]
  constructor
  · exact div_nonneg zero_le_one (by linarith)
  · exact (div_lt_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)

private theorem sum_band_sub {P : Finset ℕ} (g : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), g p) =
      (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ)), g p) -
        (∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), g p) := by
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_or_ge (p : ℝ) a with hp | hp
  · have hp' := hp.trans_le hab
    simp [not_le.mpr hp, not_le.mpr hp']
  · rcases lt_or_ge (p : ℝ) b with hb | hb
    · simp [hp, hb, not_le.mpr hb]
    · simp [hp, hb, not_lt.mpr hb]

private def Vodd (z : ℝ) : ℝ := sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 z)
private def atomMass (p : ℕ) : ℝ := ChenCore.chenG p * Vodd p

private theorem siftPrimes_filter_eq {w z : ℝ} (hwz : w ≤ z) :
    (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ => (p : ℝ) < w) =
      ChenCore.siftPrimes 2 1 w := by
  ext p
  simp only [ChenCore.siftPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans_le hwz,h.2⟩,h.1⟩⟩

private theorem atomMass_nonneg (p : ℕ) (hp : 2 < p) : 0 ≤ atomMass p := by
  exact mul_nonneg (chenG_interval hp).1
    (sieveV_nonneg fun q hq => (chenG_interval (siftPrimes_spec hq).1).2.le)

private theorem Vodd_pos (z : ℝ) : 0 < Vodd z :=
  sieveV_pos fun _ hq => (chenG_interval (siftPrimes_spec hq).1).2

private theorem sum_atomMass_band {a b z : ℝ} (hab : a ≤ b) (hbz : b ≤ z) :
    (∑ p ∈ (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b),
      atomMass p) = Vodd a - Vodd b := by
  let P := ChenCore.siftPrimes 2 1 z
  have ht (u : ℝ) (huz : u ≤ z) :
      (∑ p ∈ P.filter (fun p : ℕ => u ≤ (p : ℝ)), atomMass p) = Vodd u - Vodd z := by
    calc
      _ = ∑ p ∈ P.filter (fun p : ℕ => u ≤ (p : ℝ)), ChenCore.chenG p *
        sieveV ChenCore.chenG (P.filter (· < p)) := by
          apply Finset.sum_congr rfl
          intro p hp
          have hpz := (siftPrimes_spec (Finset.mem_filter.mp hp).1).2
          have hpf : P.filter (· < p) = ChenCore.siftPrimes 2 1 (p : ℝ) := by
            simpa only [Nat.cast_lt] using siftPrimes_filter_eq hpz.le
          rw [atomMass,Vodd,hpf]
      _ = _ := by
        rw [sum_filter_ge_mul_sieveV_eq]
        rw [siftPrimes_filter_eq huz]
        rfl
  rw [sum_band_sub _ hab, ht a (hab.trans hbz), ht b hbz]
  ring

private theorem le_sum_atoms_of_partition (P : Finset ℕ) (K : ℕ)
    (w : ℕ → ℝ) (hanti : Antitone w) (f : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hpos : ∀ p ∈ P, 0 ≤ f p)
    (hcell : ∀ j < K, ∀ p ∈ P, w (j + 1) ≤ (p : ℝ) → (p : ℝ) < w j → c j p ≤ f p) :
    (∑ j ∈ Finset.range K, ∑ p ∈ P.filter
      (fun p : ℕ => w (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < w j), c j p) ≤ ∑ p ∈ P, f p := by
  induction K with
  | zero => simpa using Finset.sum_nonneg hpos
  | succ K _ =>
    classical
    have hg : ∀ j < K + 1, ∀ p ∈ P.filter
        (fun p : ℕ => w (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < w j), c j p ≤ f p := by
      intro j hj p hp
      obtain ⟨hP,hl,hu⟩ := Finset.mem_filter.mp hp
      exact hcell j hj p hP hl hu
    have hd : (Finset.range (K+1) : Set ℕ).PairwiseDisjoint
        (fun j => P.filter (fun p : ℕ => w (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < w j)) := by
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro p ha hb
      obtain ⟨_,hla,hua⟩ := Finset.mem_filter.mp ha
      obtain ⟨_,hlb,hub⟩ := Finset.mem_filter.mp hb
      rcases lt_or_gt_of_ne hab with h | h
      · have hh := hanti (Nat.succ_le_of_lt h)
        linarith
      · have hh := hanti (Nat.succ_le_of_lt h)
        linarith
    calc
      _ ≤ ∑ j ∈ Finset.range (K+1), ∑ p ∈ P.filter
          (fun p : ℕ => w (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < w j), f p :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum (hg j (Finset.mem_range.mp hj))
      _ ≤ _ := by
        rw [← Finset.sum_disjiUnion _ _ hd]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨j,_,hj⟩ := Finset.mem_disjiUnion.mp hp
          exact (Finset.mem_filter.mp hj).1
        · exact fun p hp _ => hpos p hp

private theorem integral_uniform_grid
    {f : ℝ → ℝ} {s d : ℝ} (hs : 2 ≤ s) (hd : 0 ≤ d)
    (hmono : AntitoneOn f (Set.Ici 2)) (K : ℕ) :
    (∫ t in s..(s + (K : ℝ) * d), f t) ≤
      d * (∑ j ∈ Finset.range K, f (s + ((j + 1 : ℕ) : ℝ) * d)) + d * f s -
        d * f (s + (K : ℝ) * d) := by
  have hint (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hmono.mono fun x hx => ha.trans hx.1
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hK : 2 ≤ s + (K : ℝ) * d := by nlinarith
    have hstep : s + (K : ℝ) * d ≤ s + ((K + 1 : ℕ) : ℝ) * d := by
      push_cast
      linarith
    have hwhole : s ≤ s + (K : ℝ) * d := by nlinarith
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hint s _ hs hwhole) (hint _ _ hK hstep)
    have hbound : (∫ t in (s + (K : ℝ) * d)..(s + ((K + 1 : ℕ) : ℝ) * d), f t) ≤
        d * f (s + (K : ℝ) * d) := by
      calc
        _ ≤ ∫ _ in (s + (K : ℝ) * d)..(s + ((K + 1 : ℕ) : ℝ) * d),
            f (s + (K : ℝ) * d) := by
          apply intervalIntegral.integral_mono_on hstep (hint _ _ hK hstep)
            intervalIntegrable_const
          intro x hx
          exact hmono hK (hK.trans hx.1) hx.1
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    have h1 : s + ((K + 1 : ℕ) : ℝ) * d = s + (↑K + 1) * d := by push_cast; rfl
    rw [← Nat.succ_eq_add_one, ← hAdd]
    linarith

private theorem lower_quadrature_setup
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) (hanti : AntitoneOn f (Set.Ici 2))
    {M e : ℝ} (hM : 2 ≤ M) (he : 0 < e) :
    ∃ K : ℕ, 0 < K ∧ ∀ s, 2 ≤ s → s ≤ M →
      (∫ t in s..M, f t) ≤
        ((M-s) / K) * (∑ j ∈ Finset.range K, f (s + ((j + 1 : ℕ) : ℝ) * ((M-s)/K))) + e := by
  obtain ⟨K,hK⟩ := exists_nat_gt (M * f 2 / e)
  have hM0 : 0 ≤ M := by linarith
  have hf2 := hf 2
  have hKpos : 0 < K := by exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ M * f 2 / e) hK)
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  refine ⟨K,hKpos,fun s hs hsM => ?_⟩
  let d := (M - s) / (K : ℝ)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hsM) hKR.le
  have hKM : s + (K : ℝ)*d = M := by dsimp [d]; field_simp; ring
  have hi := integral_uniform_grid hs hd hanti K
  rw [hKM] at hi
  have hmax : f s ≤ f 2 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  have hE : d * f s ≤ e := by
    have h0 : (M - s) ≤ M := by linarith
    have h1 := (div_lt_iff₀ he).mp hK
    have hh := mul_le_mul (div_le_div_of_nonneg_right h0 hKR.le) hmax (hf s) (by positivity : 0 ≤ M / (K : ℝ))
    have hh' : (M / (K : ℝ)) * f 2 ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hKR]
      linarith
    exact hh.trans hh'
  have hneg := mul_nonneg hd (hf M)
  linarith

private def logBand (z D a b : ℝ) : Finset ℕ :=
  (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ =>
    D ^ (1 / b) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (1 / a))

private theorem rpow_log_quotient {D t : ℝ} (hD : 0 < D) (_ht : 0 < t) :
    Real.log (D ^ (1 / t)) = Real.log D / t := by
  rw [Real.log_rpow hD]
  ring

private theorem ratio_at_coordinate {D z t M δ Y : ℝ}
    (hD : 0 < D) (hz : 1 < z) (hs : 1 ≤ Real.log D / Real.log z)
    (ht : 0 < t) (htM : t ≤ M) (hδ : 0 < δ) (hδ₀ : δ < 1 / 2)
    (hY : ∀ w z : ℝ, Y ≤ w → Y ≤ z →
      ((1 - δ) / (1 + δ)) * (Real.log z / Real.log w) ≤ Vodd w / Vodd z ∧
      Vodd w / Vodd z ≤ ((1 + δ) / (1 - δ)) * (Real.log z / Real.log w))
    (hw : Y ≤ D ^ (1/t)) (hzy : Y ≤ z) :
    |Vodd (D ^ (1/t)) / Vodd z - t / (Real.log D / Real.log z)| ≤ 4 * δ * M := by
  have hR : Real.log D / Real.log z ≠ 0 := by linarith
  have hlogD : 0 < Real.log D := lt_of_lt_of_le (Real.log_pos hz) ((one_le_div (Real.log_pos hz)).mp hs)
  have hq : Real.log z / Real.log (D ^ (1 / t)) = t / (Real.log D / Real.log z) := by
    rw [rpow_log_quotient hD ht, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm]
  have h := hY _ _ hw hzy
  rw [hq] at h
  have hA : 0 ≤ t / (Real.log D / Real.log z) := div_nonneg ht.le (by linarith)
  have hB : t / (Real.log D / Real.log z) ≤ M :=
    (div_le_self ht.le hs).trans htM
  have hδM : 0 ≤ δ * M := mul_nonneg hδ.le (ht.le.trans htM)
  have hr₀ : 1 - 4*δ ≤ (1-δ)/(1+δ) := by
    rw [le_div_iff₀ (by linarith : 0 < 1+δ)]
    nlinarith
  have hr₁ : (1+δ)/(1-δ) ≤ 1+4*δ := by
    rw [div_le_iff₀ (by linarith : 0 < 1-δ)]
    nlinarith [mul_nonneg hδ.le (show 0 ≤ 1/2-δ by linarith)]
  have hL := (mul_le_mul_of_nonneg_right hr₀ hA).trans h.1
  have hU := h.2.trans (mul_le_mul_of_nonneg_right hr₁ hA)
  have hb := mul_le_mul_of_nonneg_left hB (show 0 ≤ 4*δ by positivity)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem logBand_quadrature_lower
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) (hanti : AntitoneOn f (Set.Ici 2))
    {M ε : ℝ} (hM : 2 ≤ M) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ D a : ℝ, 1 < D →
      let s := Real.log D / Real.log z
      1 ≤ s → 2 ≤ a → s ≤ a → a ≤ M →
      ((1 / s) * ∫ t in a..M, f t) - ε ≤
        (∑ p ∈ logBand z D a M, atomMass p * f (Real.log D / Real.log (p : ℝ))) / Vodd z := by
  obtain ⟨K,hK,hquad⟩ := lower_quadrature_setup f hf hanti hM (show 0 < ε / 2 by positivity)
  let δ : ℝ := min (1/4) (ε / (16 * (K : ℝ) * M * (f 2 + 1)))
  have hMpos : 0 < M := by linarith
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hfp := hf 2
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδsmall : δ < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨Y,hY,hVr⟩ := chen_sieveV_ratio_bounds hδ (hδsmall.trans (by norm_num))
  have htrend : Tendsto (fun z : ℝ => z ^ (1/M)) atTop atTop := tendsto_rpow_atTop (by positivity)
  filter_upwards [htrend.eventually (eventually_ge_atTop Y), eventually_ge_atTop Y] with z hzy hzY
  intro D a hD s hs ha hsa haM
  let d := (M - a) / (K : ℝ)
  let t : ℕ → ℝ := fun j => a + (j : ℝ) * d
  let w : ℕ → ℝ := fun j => D ^ (1 / t j)
  have hz : 1 < z := by linarith
  have hDpos : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hspos : 0 < s := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hslog : s * Real.log z = Real.log D := div_mul_cancel₀ _ hlogz.ne'
  have hzD : z ≤ D := (Real.log_le_log_iff (by linarith) hDpos).mp
    ((one_le_div hlogz).mp hs)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr haM) hKpos.le
  have htmono : Monotone t := fun i j hij => by
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd) a
  have ht (j : ℕ) : 2 ≤ t j := by dsimp [t]; nlinarith
  have hzero : t 0 = a := by simp [t]
  have hlast : t K = M := by
    dsimp [t,d]
    field_simp
    ring
  have hwanti : Antitone w := fun i j hij =>
    Real.rpow_le_rpow_of_exponent_le hD.le (one_div_le_one_div_of_le
      (by linarith [ht i]) (htmono hij))
  have hYw (j : ℕ) (hj : j ≤ K) : Y ≤ w j := by
    have h1 : z ^ (1/M) ≤ D ^ (1/M) :=
      Real.rpow_le_rpow (by linarith) hzD (by positivity)
    exact hzy.trans (h1.trans (by rw [← hlast]; exact hwanti hj))
  have hwz (j : ℕ) : w j ≤ z := by
    apply (Real.log_le_log_iff (by positivity) (by linarith)).1
    rw [show Real.log (w j) = Real.log D / t j from rpow_log_quotient hDpos (by linarith [ht j])]
    apply (div_le_iff₀ (show 0 < t j by linarith [ht j])).2
    have hst : s ≤ t j := hsa.trans (by rw [← hzero]; exact htmono (Nat.zero_le _))
    nlinarith [mul_le_mul_of_nonneg_right hst hlogz.le]
  have hpTime (p : ℕ) (hp : 2 < p) (j : ℕ) (hl : w (j+1) ≤ (p : ℝ)) :
      Real.log D / Real.log (p : ℝ) ≤ t (j+1) := by
    have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have hwp : 0 < w (j+1) := by dsimp [w]; positivity
    have hl' := Real.log_le_log hwp hl
    rw [show Real.log (w (j+1)) = Real.log D / t (j+1) from
      rpow_log_quotient hDpos (by linarith [ht (j+1)])] at hl'
    exact (div_le_iff₀ (Real.log_pos hpR)).2 (by
      have h' := (div_le_iff₀ (show 0 < t (j+1) by linarith [ht (j+1)])).mp hl'
      rwa [mul_comm] at h')
  have hpsum := le_sum_atoms_of_partition (logBand z D a M) K w hwanti
    (fun p => atomMass p * f (Real.log D / Real.log (p : ℝ)))
    (fun j p => atomMass p * f (t (j+1)))
    (fun p hp => mul_nonneg (atomMass_nonneg p (siftPrimes_spec (Finset.mem_filter.mp hp).1).1) (hf _))
    (by
      intro j _ p hp hl _
      have hp' := siftPrimes_spec (Finset.mem_filter.mp hp).1
      have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      have hpt : 2 ≤ Real.log D / Real.log (p : ℝ) := by
        have hpH := (Finset.mem_filter.mp hp).2.2
        have hpl := Real.log_lt_log (by linarith : (0 : ℝ) < p) hpH
        rw [rpow_log_quotient hDpos (by linarith)] at hpl
        have hpa := (lt_div_iff₀ (show 0 < a by linarith)).mp hpl
        apply (le_div_iff₀ (Real.log_pos hpR)).mpr
        calc
          2 * Real.log (p : ℝ) ≤ a * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right ha (Real.log_pos hpR).le
          _ ≤ Real.log D := by linarith
      exact mul_le_mul_of_nonneg_left ((hanti (Set.mem_Ici.mpr hpt) (Set.mem_Ici.mpr (ht _)))
        (hpTime p hp'.1 j hl)) (atomMass_nonneg p hp'.1))
  have hmass j (hj : j < K) :
      (∑ p ∈ (logBand z D a M).filter
        (fun p : ℕ => w (j+1) ≤ (p : ℝ) ∧ (p : ℝ) < w j), atomMass p) = Vodd (w (j+1)) - Vodd (w j) := by
    have heq : (logBand z D a M).filter
        (fun p : ℕ => w (j+1) ≤ (p : ℝ) ∧ (p : ℝ) < w j) =
      (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ => w (j+1) ≤ (p : ℝ) ∧ (p : ℝ) < w j) := by
      ext p
      simp only [logBand, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp,_⟩,hl,hu⟩
        exact ⟨hp,hl,hu⟩
      · rintro ⟨hp,hl,hu⟩
        have hl' := (hwanti (show j+1 ≤ K by omega)).trans hl
        have hu' := hu.trans_le (hwanti (Nat.zero_le j))
        have hl'' : w K = D ^ (1/M) := by dsimp [w]; rw [hlast]
        have hu'' : w 0 = D ^ (1/a) := by dsimp [w]; rw [hzero]
        exact ⟨⟨hp, hl'' ▸ hl', hu'' ▸ hu'⟩, hl, hu⟩
    rw [heq]
    exact sum_atomMass_band (hwanti (Nat.le_succ j)) (hwz j)
  have hpsum' : (∑ j ∈ Finset.range K, (Vodd (w (j+1)) - Vodd (w j)) * f (t (j+1))) ≤
      ∑ p ∈ logBand z D a M, atomMass p * f (Real.log D / Real.log (p : ℝ)) := by
    refine le_trans ?_ hpsum
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hmass j (Finset.mem_range.mp hj), Finset.sum_mul]
  have hlow j (hj : j < K) :
      (d/s - 8*δ*M) * f (t (j+1)) * Vodd z ≤ (Vodd (w (j+1)) - Vodd (w j)) * f (t (j+1)) := by
    have hclose (i : ℕ) (hi : i ≤ K) :
        |Vodd (w i) / Vodd z - t i / s| ≤ 4 * δ * M :=
      ratio_at_coordinate hDpos hz hs (by linarith [ht i]) (by rw [← hlast]; exact htmono hi)
        hδ hδsmall hVr (hYw i hi) hzY
    have hL := (abs_le.mp (hclose (j+1) (by omega))).1
    have hU := (abs_le.mp (hclose j (by omega))).2
    have htd : t (j+1) / s - t j / s = d/s := by
      rw [← sub_div]
      congr 1
      dsimp [t]
      push_cast
      ring
    have hb : (d/s - 8*δ*M) ≤ (Vodd (w (j+1)) - Vodd (w j)) / Vodd z := by
      rw [sub_div]
      linarith
    have hB := (le_div_iff₀ (Vodd_pos z)).mp hb
    have hh := mul_le_mul_of_nonneg_right hB (hf (t (j+1)))
    linarith only [hh, show (d/s - 8*δ*M) * Vodd z * f (t (j+1)) =
      (d/s - 8*δ*M) * f (t (j+1)) * Vodd z by ring]
  have heC : 8*δ*M * ((K : ℝ) * f 2) ≤ ε/2 := by
    have hDg : 0 < 16 * (K : ℝ) * M * (f 2 + 1) := by positivity
    have hle : δ * (16 * (K : ℝ) * M * (f 2 + 1)) ≤ ε :=
      (le_div_iff₀ hDg).mp (min_le_right _ _)
    have hpos : 0 ≤ δ * (K : ℝ) * M := by positivity
    nlinarith
  have hfSum : (∑ j ∈ Finset.range K, f (t (j+1))) ≤ (K : ℝ) * f 2 := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range K) (g := fun _ => f 2)
        fun j _ => hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (ht _)) (ht (j+1)))
  have heE := (mul_le_mul_of_nonneg_left hfSum (show 0 ≤ 8*δ*M by positivity)).trans heC
  have hq := (div_le_div_of_nonneg_right (hquad a ha haM) hspos.le)
  change (∫ t in a..M, f t) / s ≤ (d * (∑ j ∈ Finset.range K, f (t (j+1))) + ε/2)/s at hq
  have heS : ε/2/s ≤ ε/2 := div_le_self (by positivity) hs
  have hq' : ((1 / s) * ∫ t in a..M, f t) - ε ≤
      (d/s - 8*δ*M) * (∑ j ∈ Finset.range K, f (t (j+1))) := by
    rw [add_div] at hq
    rw [show (1 / s) * (∫ t in a..M, f t) = (∫ t in a..M, f t) / s by ring]
    have hn : (d * (∑ j ∈ Finset.range K, f (t (j+1)))) / s =
        d/s * (∑ j ∈ Finset.range K, f (t (j+1))) := by ring
    rw [hn] at hq
    nlinarith
  apply (le_div_iff₀ (Vodd_pos z)).2
  refine (mul_le_mul_of_nonneg_right hq' (Vodd_pos z).le).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_le_sum fun j hj => hlow j (Finset.mem_range.mp hj)).trans hpsum'

private theorem boundary_one_formula {D z : ℝ} (hD : 0 < D) (hz : 1 < z)
    (hs : Real.log D / Real.log z ≤ 3) :
    T_sum ChenCore.chenG 1 D (ChenCore.siftPrimes 2 1 z) =
      Vodd (D ^ (1/3 : ℝ)) - Vodd z := by
  have hw : 0 < D ^ (1/3 : ℝ) := Real.rpow_pos_of_pos hD _
  have hz' : 0 < z := by linarith
  have hwz : D ^ (1/3 : ℝ) ≤ z := by
    apply (Real.log_le_log_iff hw hz').1
    rw [rpow_log_quotient hD (by norm_num : (0 : ℝ) < 3)]
    linarith [(div_le_iff₀ (Real.log_pos hz)).mp hs]
  rw [T_sum_one]
  have heq : (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ => D ≤ (p : ℝ)^3) =
      (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ => D ^ (1/3 : ℝ) ≤ (p : ℝ)) := by
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    have hpR : (0 : ℝ) < p := by
      exact_mod_cast (show 0 < p by have := (siftPrimes_spec hp).1; omega)
    rw [← Real.log_le_log_iff hD (by positivity : (0 : ℝ) < (p : ℝ)^3),
      ← Real.log_le_log_iff hw hpR, Real.log_pow,
      rpow_log_quotient hD (by norm_num : (0 : ℝ) < 3)]
    norm_num
    constructor <;> intro h <;> linarith
  rw [heq, sum_filter_ge_mul_sieveV_eq, siftPrimes_filter_eq hwz]
  rfl

private def minBoundaryScale (n : ℕ) : ℝ := if Even n then 2 else 1

private def BoundaryLowerAt (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ in atTop, ∀ D : ℝ, 0 < D →
    minBoundaryScale n ≤ Real.log D / Real.log z →
    fHat n (Real.log D / Real.log z) - ε ≤ T_sum ChenCore.chenG n D (ChenCore.siftPrimes 2 1 z) / Vodd z

private theorem boundary_one_lower : BoundaryLowerAt 1 := by
  intro ε hε
  let δ : ℝ := min (1/4) (ε/12)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨Y,hY,hVr⟩ := chen_sieveV_ratio_bounds hδ (hδ'.trans (by norm_num))
  have htrend : Tendsto (fun z : ℝ => z ^ (1/3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [htrend.eventually (eventually_ge_atTop Y), eventually_ge_atTop Y] with z hzy hzY
  intro D hD hs'
  have hs : 1 ≤ Real.log D / Real.log z := by simpa [minBoundaryScale] using hs'
  have hz : 1 < z := by linarith
  have hzD := (Real.log_le_log_iff (by linarith : 0 < z) hD).mp ((one_le_div (Real.log_pos hz)).mp hs)
  rcases lt_or_ge (3 : ℝ) (Real.log D / Real.log z) with hp | hp
  · rw [fHat_one_of_ge_three hp.le]
    exact (sub_nonpos.mpr hε.le).trans (div_nonneg (boundary_nonneg
      (fun _ h => ⟨(chenG_interval (siftPrimes_spec h).1).1,
        (chenG_interval (siftPrimes_spec h).1).2.le⟩)) (Vodd_pos z).le)
  · rw [fHat_one_of_Icc hs hp, boundary_one_formula hD hz hp]
    have hwy : Y ≤ D^(1/3 : ℝ) := hzy.trans (Real.rpow_le_rpow (by linarith) hzD (by norm_num))
    have hrat := (abs_le.mp (ratio_at_coordinate hD hz hs (by norm_num : (0 : ℝ)<3)
      (le_refl (3 : ℝ)) hδ hδ' hVr hwy hzY)).1
    have he : 12 * δ ≤ ε := by
      have hd := (min_le_right (1/4 : ℝ) (ε/12))
      change δ ≤ ε/12 at hd
      linarith
    rw [sub_div, div_self (show Real.log D / Real.log z ≠ 0 by linarith), sub_div,
      div_self (Vodd_pos z).ne']
    linarith

private theorem shifted_fHat_rep (m : ℕ) (hm : 1 ≤ m) {s M : ℝ}
    (hs : minBoundaryScale (m+1) ≤ s) (hM : (m : ℝ) + 3 ≤ M) :
    fHat (m+1) s =
      (1/s) * ∫ t in (if Even (m+1) then s else max 3 s)..M, fHat m (t-1) := by
  by_cases he : Even (m+1)
  · simp only [minBoundaryScale, ite_eq_left he] at hs ⊢
    exact (fHat_tail_integral m hm hM).1 he hs
  · rw [ite_eq_right he]
    have hs₀ : 1 ≤ s := by simpa only [minBoundaryScale, ite_eq_right he] using hs
    have ho := Nat.not_even_iff_odd.mp he
    rcases le_or_gt 3 s with hh | hh
    · rw [max_eq_right hh]
      exact (fHat_tail_integral m hm hM).2 ho hh
    · rw [max_eq_left hh.le]
      have hh0 : 0 < s := by linarith
      have h3 := (fHat_tail_integral m hm (s := 3) hM).2 ho le_rfl
      obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
      have he' : (j+2) % 2 ≠ 0 := by
        have ho' := Nat.odd_iff.mp ho
        omega
      have hn : ¬ s < 1 := not_lt.mpr hs₀
      have ht : ¬ (3 : ℝ) < 1 := by norm_num
      have h3' : fHat (j+1+1) 3 = (1/3) *
        ∫ t in (3 : ℝ)..(↑j+4), fHat (j+1) (t-1) := by
        simp only [fHat, ht, he', ite_false, max_self]
      have h4 : (∫ t in (3 : ℝ)..(↑j+4), fHat (j+1) (t-1)) =
          ∫ t in (3 : ℝ)..M, fHat (j+1) (t-1) := by linarith [h3'.symm.trans h3]
      simp only [fHat, hn, he', ite_false, max_eq_left hh.le]
      rw [h4]

private theorem boundary_succ_lower (m : ℕ) (hm : 1 ≤ m) (ih : BoundaryLowerAt m) :
    BoundaryLowerAt (m+1) := by
  intro ε hε
  let M : ℝ := (m : ℝ) + 3
  have hM : 3 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hMpos : 0 < M := by linarith
  let e : ℝ := ε / (2*M)
  have he : 0 < e := by dsimp [e]; positivity
  let f : ℝ → ℝ := fun t => max 0 (fHat m (t-1) - e)
  have hf (t : ℝ) : 0 ≤ f t := le_max_left _ _
  have hfmono : AntitoneOn f (Set.Ici 2) := by
    intro a ha b hb hab
    apply max_le_max le_rfl
    apply sub_le_sub_right
    exact fHat_antitone m hm (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ha]))
      (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hb])) (by linarith)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (ih e he)
  have htrend : Tendsto (fun z : ℝ => z^(1/M)) atTop atTop := tendsto_rpow_atTop (by positivity)
  filter_upwards [logBand_quadrature_lower f hf hfmono (show 2 ≤ M by linarith)
    (show 0 < ε/2 by positivity), htrend.eventually (eventually_ge_atTop Y),
    eventually_gt_atTop (1 : ℝ)] with z hzQ hzY hz
  intro D hD hsmin
  let s := Real.log D / Real.log z
  have hs : 1 ≤ s := by
    by_cases h : Even (m+1)
    · simp only [minBoundaryScale, ite_eq_left h] at hsmin
      linarith
    · simpa only [minBoundaryScale, ite_eq_right h] using hsmin
  let P := ChenCore.siftPrimes 2 1 z
  have hDgt : 1 < D := hz.trans_le
    ((Real.log_le_log_iff (by linarith : 0 < z) hD).mp ((one_le_div (Real.log_pos hz)).mp hs))
  have hzD : z ≤ D := (Real.log_le_log_iff (by linarith : 0 < z) hD).mp
    ((one_le_div (Real.log_pos hz)).mp hs)
  have hP₁ : ∀ p ∈ P, 1 ≤ p := fun _ hp => by have := (siftPrimes_spec hp).1; omega
  have hhg : ∀ p ∈ P, 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 :=
    fun _ hp => ⟨(chenG_interval (siftPrimes_spec hp).1).1,(chenG_interval (siftPrimes_spec hp).1).2.le⟩
  rcases le_or_gt s M with hsM | hsM
  · let a := if Even (m+1) then s else max 3 s
    have hsa : s ≤ a := by
      by_cases hp : Even (m+1) <;> simp [a,hp]
    have haM : a ≤ M := by
      by_cases hp : Even (m+1)
      · simpa only [a, ite_eq_left hp] using hsM
      · simp only [a, ite_eq_right hp, max_le_iff]
        exact ⟨hM,hsM⟩
    have ha₂ : 2 ≤ a := by
      by_cases hp : Even (m+1)
      · simpa only [a, minBoundaryScale, ite_eq_left hp] using hsmin
      · simp only [a, ite_eq_right hp]
        exact (by norm_num : (2 : ℝ) ≤ 3).trans (le_max_left _ _)
    have hr := shifted_fHat_rep m hm hsmin (show (m : ℝ)+3 ≤ M from le_rfl)
    change fHat (m+1) s = (1/s) * ∫ t in a..M, fHat m (t-1) at hr
    have hq := hzQ D a hDgt hs ha₂ hsa haM
    change (1/s) * (∫ t in a..M, f t) - ε/2 ≤
      (∑ p ∈ logBand z D a M, atomMass p * f (Real.log D / Real.log (p : ℝ))) / Vodd z at hq
    have hfun : ContinuousOn (fun t : ℝ => fHat m (t-1)) (Set.Icc a M) :=
      (fHat_continuousOn m hm).comp (continuousOn_id.sub continuousOn_const)
        (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))
    have hfunInt : IntervalIntegrable (fun t : ℝ => fHat m (t-1)) volume a M :=
      (Set.uIcc_of_le haM ▸ hfun).intervalIntegrable
    have hfInt : IntervalIntegrable f volume a M :=
      (AntitoneOn.intervalIntegrable (by
        rw [Set.uIcc_of_le haM]
        exact hfmono.mono (fun t ht => Set.mem_Ici.mpr (ha₂.trans ht.1))))
    have hI : (∫ t in a..M, fHat m (t-1)) ≤ (∫ t in a..M, f t) + (M-a)*e := by
      have hc := intervalIntegral.integral_mono_on haM (hfunInt.sub intervalIntegrable_const)
        hfInt (fun t _ => le_max_right (0 : ℝ) (fHat m (t-1) - e))
      rw [intervalIntegral.integral_sub hfunInt intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul] at hc
      linarith
    have hE : (1/s) * ((M-a)*e) ≤ ε/2 := by
      have heM : M*e = ε/2 := by dsimp [e]; field_simp
      have h0 : (M-a)*e ≤ M*e := mul_le_mul_of_nonneg_right (by linarith) he.le
      have h1 : (1/s) * ((M-a)*e) ≤ ((M-a)*e) := by
        apply mul_le_of_le_one_left (by positivity : 0 ≤ (M-a)*e)
        exact (div_le_one (by linarith : 0 < s)).mpr hs
      exact h1.trans (h0.trans heM.le)
    have htarget : fHat (m+1) s - ε ≤
        (∑ p ∈ logBand z D a M, atomMass p * f (Real.log D / Real.log (p : ℝ))) / Vodd z := by
      rw [hr]
      have hh := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 1/s)
      linarith
    refine htarget.trans ((div_le_div_iff_of_pos_right (Vodd_pos z)).mpr ?_)
    have hband : logBand z D a M ⊆ P := Finset.filter_subset _ _
    have hpData (p : ℕ) (hp : p ∈ logBand z D a M) :
        Y ≤ (p : ℝ) ∧ a < Real.log D / Real.log (p : ℝ) ∧ 1 < (p : ℝ) := by
      have ⟨hpP,hl,hu⟩ := Finset.mem_filter.mp hp
      have h2 := (siftPrimes_spec hpP).1
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      have h1 := Real.rpow_le_rpow (by linarith : 0 ≤ z) hzD (by positivity : 0 ≤ 1/M)
      have h2l := Real.log_lt_log (by linarith : 0 < (p : ℝ)) hu
      rw [rpow_log_quotient hD (by linarith : 0 < a)] at h2l
      exact ⟨hzY.trans (h1.trans hl), (lt_div_iff₀ (Real.log_pos hp1)).mpr (by
        have h3 := (lt_div_iff₀ (by linarith : 0 < a)).mp h2l
        rwa [mul_comm] at h3),hp1⟩
    have hpBound (p : ℕ) (hp : p ∈ logBand z D a M) :
        atomMass p * f (Real.log D / Real.log (p : ℝ)) ≤
          ChenCore.chenG p * T_sum ChenCore.chenG m (D/(p : ℝ)) (P.filter (· < p)) := by
      obtain ⟨hpy,hpa,hp1⟩ := hpData p hp
      have hpP := hband hp
      have hpz := (siftPrimes_spec hpP).2
      have hpf : P.filter (· < p) = ChenCore.siftPrimes 2 1 (p : ℝ) := by
        simpa only [Nat.cast_lt] using siftPrimes_filter_eq hpz.le
      have hDp : 0 < D / (p : ℝ) := div_pos hD (by linarith)
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
      have heq : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) =
          Real.log D / Real.log (p : ℝ) - 1 := by
        rw [Real.log_div hD.ne' (by linarith), sub_div, div_self hlogp.ne']
      have haChild : minBoundaryScale m ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
        rw [heq]
        by_cases hm' : Even m
        · have hn' : ¬ Even (m+1) := by
            have hm'' := Nat.even_iff.mp hm'
            intro hn'
            have hh := Nat.even_iff.mp hn'
            omega
          have hh : 3 ≤ a := by
            change 3 ≤ (if Even (m+1) then s else max 3 s)
            rw [ite_eq_right hn']
            exact le_max_left _ _
          simp only [minBoundaryScale,ite_eq_left hm']
          linarith
        · simp only [minBoundaryScale,ite_eq_right hm']
          linarith
      have h := hY (p : ℝ) hpy _ hDp haChild
      rw [heq] at h
      have hpos : 0 ≤ T_sum ChenCore.chenG m (D/(p : ℝ)) (ChenCore.siftPrimes 2 1 (p : ℝ)) / Vodd p :=
        div_nonneg (boundary_nonneg fun q hq => ⟨(chenG_interval (siftPrimes_spec hq).1).1,
          (chenG_interval (siftPrimes_spec hq).1).2.le⟩) (Vodd_pos p).le
      have hc : f (Real.log D / Real.log (p : ℝ)) ≤
          T_sum ChenCore.chenG m (D/(p : ℝ)) (ChenCore.siftPrimes 2 1 (p : ℝ)) / Vodd p :=
        max_le hpos h
      have hc' := mul_le_mul_of_nonneg_left ((le_div_iff₀ (Vodd_pos p)).mp hc) (hhg p hpP).1
      rw [hpf, atomMass, mul_assoc, mul_comm (Vodd p)]
      exact hc'
    have hnonneg (p : ℕ) (hp : p ∈ P) :
        0 ≤ ChenCore.chenG p * T_sum ChenCore.chenG m (D/(p : ℝ)) (P.filter (· < p)) :=
      mul_nonneg (hhg p hp).1 (boundary_nonneg fun q hq => hhg q (Finset.mem_filter.mp hq).1)
    by_cases hn : Even (m+1)
    · have hmod : m % 2 = 1 := by have := Nat.even_iff.mp hn; omega
      rw [T_sum_recursion_even_step _ _ hm hmod _ _ hP₁]
      exact (Finset.sum_le_sum hpBound).trans (Finset.sum_le_sum_of_subset_of_nonneg hband
        (fun p hp _ => hnonneg p hp))
    · have hmod : m % 2 = 0 := by
        have hh := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn)
        omega
      have ha₃ : 3 ≤ a := by
        change 3 ≤ (if Even (m+1) then s else max 3 s)
        rw [ite_eq_right hn]
        exact le_max_left _ _
      have hsub : logBand z D a M ⊆ P.filter (fun p => (p : ℝ)^3 < D) := by
        intro p hp
        obtain ⟨_,hpa,hp1⟩ := hpData p hp
        have hlogp := Real.log_pos hp1
        apply Finset.mem_filter.mpr ⟨hband hp,?_⟩
        apply (Real.log_lt_log_iff (by positivity : (0 : ℝ) < (p : ℝ)^3) hD).1
        rw [Real.log_pow]
        push_cast
        exact (lt_div_iff₀ hlogp).mp (ha₃.trans_lt hpa)
      rw [T_sum_recursion_odd_step _ _ hm hmod _ _ hP₁]
      exact (Finset.sum_le_sum hpBound).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp _ => hnonneg p (Finset.mem_filter.mp hp).1))
  · rw [fHat_support (m+1) (by omega) (by push_cast; linarith [show M = (m : ℝ)+3 from rfl])]
    exact (sub_nonpos.mpr hε.le).trans (div_nonneg (boundary_nonneg hhg) (Vodd_pos z).le)

private theorem boundary_lower_at (n : ℕ) (hn : 1 ≤ n) : BoundaryLowerAt n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · exact boundary_one_lower
    · exact boundary_succ_lower m (by omega) (ih (by omega))


theorem full_boundary_lower {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z : ℝ in atTop, ∀ D : ℝ, 0 < D →
      (if Even n then 2 else 1) ≤ Real.log D / Real.log z →
      fHat n (Real.log D / Real.log z) - η ≤
        T_sum ChenCore.chenG n D (ChenCore.siftPrimes 2 1 z) /
          sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 z) :=
  boundary_lower_at n hn η hη

end
end ChenTriangle.Boundary

end PartSieveBoundary

section PartSieveBoundarySum

open Finset Filter BuchstabSwitching ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Topology

namespace ChenTriangle

noncomputable section

lemma WPlus_ge_of_odd_boundaries {D c : ℝ} {P : Finset ℕ} (K : ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p)
    (h : c*sieveV chenG P ≤ ∑ k ∈ range K, T_sum chenG (2*k+1) D P) :
    (1+c)*sieveV chenG P ≤ WPlus chenG D P := by
  have hf := ri_main_term_upper_eq chenG D P hP
  change WPlus chenG D P = _ at hf
  rw [hf]
  have hshift : (∑ k ∈ Icc 1 P.card, T_sum chenG (2*k-1) D P) =
      ∑ k ∈ range P.card, T_sum chenG (2*k+1) D P := by
    apply sum_bij (fun k _ => k-1)
    · intro k hk
      rw [mem_Icc] at hk
      rw [mem_range]
      omega
    · intro i hi j hj h
      rw [mem_Icc] at hi hj
      omega
    · intro k hk
      rw [mem_range] at hk
      exact ⟨k+1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro k hk
      rw [mem_Icc] at hk
      congr 1
      omega
  rw [hshift,add_mul,one_mul]
  apply add_le_add le_rfl
  refine h.trans ?_
  rcases le_or_gt K P.card with hK | hK
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hK)
      fun k _ _ => Boundary.boundary_nonneg
        (fun p _ => ⟨(chenG_range p).1,(chenG_range p).2.le⟩)
  · rw [← sum_subset (range_mono hK.le)]
    intro k _ hk
    have hk' : P.card ≤ k := Nat.le_of_not_lt fun hh => hk (mem_range.mpr hh)
    exact T_sum_eq_zero_of_card_lt (by omega)

lemma exists_odd_truncation {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ s : ℝ, 1 ≤ s →
      buchstabF cBuchstab s - 1 - ε ≤ ∑ k ∈ range K, fHat (2*k+1) s := by
  have hsum1 := External.buchstabSeriesPremise_proved.hasSum_odd (s:=1) le_rfl
  have ht : Tendsto (fun K : ℕ => ∑' k : ℕ, fHat (2*(k+K)+1) 1) atTop (𝓝 0) :=
    tendsto_sum_nat_add (f := fun k : ℕ => fHat (2*k+1) 1)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨K,fun s hs => ?_⟩
  have hsum := External.buchstabSeriesPremise_proved.hasSum_odd hs
  have htail : (∑' k : ℕ, fHat (2*(k+K)+1) s) ≤
      ∑' k : ℕ, fHat (2*(k+K)+1) 1 := by
    apply (hsum.summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum _
      (hsum1.summable.comp_injective (fun _ _ h => Nat.add_right_cancel h))
    intro k
    exact fHat_antitone _ (by omega) (by norm_num : (1:ℝ) ∈ Set.Ici 1)
      (by exact hs : s ∈ Set.Ici 1) hs
  have heq := hsum.summable.sum_add_tsum_nat_add K
  change (∑ k ∈ range K, fHat (2*k+1) s) + (∑' k : ℕ, fHat (2*(k+K)+1) s) = _ at heq
  rw [hsum.tsum_eq] at heq
  linarith [hK K le_rfl]

private lemma cutoff_admissible {D z a u : ℝ} {n K X : ℕ}
    (hX : 1 ≤ (X:ℝ)) (hu : u ≤ a*(1/3:ℝ)^K) (ha : 0 < a)
    (hD : 0 < D) (hz : 1 < z) (hz' : (X:ℝ)^a ≤ z) (hn : n ≤ K)
    (hs : (if Even n then 2 else 1) ≤ Real.log D / Real.log z) :
    z ≤ D ∧ (X:ℝ)^u ≤ u_bjs n D z := by
  have hz₀ := zero_lt_one.trans hz
  have h1 : 1 ≤ Real.log D / Real.log z :=
    le_trans (show (1:ℝ) ≤ if Even n then 2 else 1 by split <;> norm_num) hs
  have hzD := (Real.log_le_log_iff hz₀ hD).mp ((one_le_div (Real.log_pos hz)).mp h1)
  have aux {m : ℕ} (hm : m ≤ K) {y : ℝ} (hy : z ≤ y) :
      (X:ℝ)^u ≤ y^((1/3:ℝ)^m) := by
    have hv : (1/3:ℝ)^K ≤ (1/3:ℝ)^m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    calc
      _ ≤ (X:ℝ)^(a*(1/3:ℝ)^m) := Real.rpow_le_rpow_of_exponent_le hX
        (hu.trans (mul_le_mul_of_nonneg_left hv ha.le))
      _ = ((X:ℝ)^a)^((1/3:ℝ)^m) := Real.rpow_mul (by positivity) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (hz'.trans hy) (by positivity)
  refine ⟨hzD,?_⟩
  unfold u_bjs
  split
  · rename_i hp
    have he := Nat.even_iff.mpr hp
    rw [ite_eq_left he] at hs
    have hsq : z^2 ≤ D := by
      apply (Real.log_le_log_iff (by positivity : 0 < z^2) hD).mp
      rw [Real.log_pow,Nat.cast_ofNat]
      exact (le_div_iff₀ (Real.log_pos hz)).mp hs
    exact aux (by omega) ((le_div_iff₀ hz₀).mpr (by simpa only [pow_two] using hsq))
  · exact aux (by omega) hzD

/-- A finite family of either parity, with a lower power cutoff shared
by the whole family and no upper bound on the scale. -/
theorem eventually_boundary_rows (K : ℕ) {a ε u : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hu : u ≤ a*(1/3:ℝ)^K) :
    ∀ᶠ X : ℕ in atTop, ∀ D z : ℝ, 0 < D → 1 < z → (X:ℝ)^a ≤ z →
      ∀ n : ℕ, 1 ≤ n → n ≤ K →
      (if Even n then 2 else 1) ≤ Real.log D / Real.log z →
      (fHat n (Real.log D / Real.log z)-ε)*sieveV chenG (largePrimes X u z) ≤
        T_sum chenG n D (largePrimes X u z) := by
  have hrows : ∀ᶠ z : ℝ in atTop, ∀ n ∈ Icc 1 K, ∀ D : ℝ, 0 < D →
      (if Even n then 2 else 1) ≤ Real.log D / Real.log z →
      fHat n (Real.log D / Real.log z)-ε ≤
        T_sum chenG n D (siftPrimes 2 1 z) / sieveV chenG (siftPrimes 2 1 z) :=
    (eventually_all_finset (I:=Icc 1 K)).mpr
      (fun _ hn => Boundary.full_boundary_lower (mem_Icc.mp hn).1 hε)
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp hrows
  filter_upwards [((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop Z), eventually_ge_atTop (1:ℕ)] with X hXZ hX
  intro D z hD hz hz' n hn hn' hs
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  obtain ⟨hzD, hcut⟩ := cutoff_admissible hX' hu ha hD hz hz' hn' hs
  apply (le_div_iff₀ (V_pos _)).mp
  rw [largePrimes, boundary_presieve_normalized chenG hn hz hzD
    (fun p hp => by have := (Boundary.siftPrimes_spec hp).1; omega)
    (fun _ hp => (Boundary.siftPrimes_spec hp).2) (fun p _ => (chenG_range p).2) hcut]
  exact hZ z (le_trans hXZ hz') n (mem_Icc.mpr ⟨hn,hn'⟩) D hD hs

end
end ChenTriangle

end PartSieveBoundarySum

section PartSieveLyap

open Finset Filter BuchstabSwitching ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Topology

namespace ChenTriangle

noncomputable section

open WeakChen17693

/- The upper-sieve bridge bounds the odd Lyapunov series. We also
need the even coefficients for the opposite sign. -/
private lemma tauPrimeBJS_mono_eps {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    ∀ n : ℕ,
      tauPrimeBJS constDecaySeq ε₁ n ≤
        tauPrimeBJS constDecaySeq ε₂ n
  | 0 => le_rfl
  | 1 => le_rfl
  | n + 2 => by
    have ih := tauPrimeBJS_mono_eps hε₁ hε (n + 1)
    have hc : ∀ m, 1 ≤ m → 0 ≤ constDecaySeq m :=
      fun _ _ => by unfold constDecaySeq; norm_num
    have hprev := tauPrimeBJS_nonneg hε₁ hc (n + 1)
    have hk2 : 0 ≤ kappa2 := by unfold kappa2; norm_num
    have hg2 : 0 ≤ gammaBJS 2 := by
      rw [gammaBJS_two]; exact (Real.exp_pos _).le
    have hcoeff_nn : 0 ≤ kappa2 +
        (gammaBJS 2 + kappa2) * ε₁ := by positivity
    have hc2_nn : 0 ≤ (constDecaySeq (n + 2)) ^ (n + 1) :=
      pow_nonneg (hc (n + 2) (by omega)) _
    rw [tauPrimeBJS, tauPrimeBJS]
    have h1 := mul_le_mul ih
      (by nlinarith : kappa2 +
        (gammaBJS 2 + kappa2) * ε₁ ≤
        kappa2 +
          (gammaBJS 2 + kappa2) * ε₂)
      hcoeff_nn (hprev.trans ih)
    nlinarith

private lemma bjsLyapBound_nonneg : 0 ≤ bjsLyapBound :=
  tsum_nonneg fun n => tauPrimeBJS_nonneg (by norm_num)
    (fun _ _ => by unfold constDecaySeq; norm_num) n

private lemma exp_two_mul_h_bjs_le_one {s : ℝ} (hs : 0 ≤ s) :
    Real.exp 2 * h_bjs s ≤ 1 := by
  have hanti : h_bjs s ≤ Real.exp (-2) := by
    simpa [h_bjs_of_le_two (by norm_num : (0 : ℝ) ≤ 2)] using
      h_bjs_antitone hs
  calc Real.exp 2 * h_bjs s
      ≤ Real.exp 2 * Real.exp (-2) := mul_le_mul_of_nonneg_left hanti (Real.exp_pos 2).le
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma E_bjs_le_uniform {s δ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/74) :
    E_bjs (1+δ) n s ≤ δ * tauPrimeBJS constDecaySeq (1/74) n := by
  have hc : ∀ k, 1 ≤ k → 0 ≤ constDecaySeq k :=
    fun _ _ => by unfold constDecaySeq; norm_num
  have hn₀ := tauBJS_nonneg hδ.le hc n
  refine (E_bjs_le_tauBJS hδ hδ' validDecaySeq_const n s hn hs).trans ?_
  rw [mul_assoc _ (Real.exp 2)]
  exact (mul_le_of_le_one_right (by positivity)
    (exp_two_mul_h_bjs_le_one (by linarith))).trans (mul_le_mul_of_nonneg_left
      ((tauBJS_le_tauPrimeBJS hδ hδ' hc n).trans (tauPrimeBJS_mono_eps hδ.le hδ' n)) hδ.le)

lemma sum_E_bjs_le {s δ : ℝ} (hs : 1 ≤ s) (hδ : 0 < δ) (hδ' : δ ≤ 1/74)
    (A : Finset ℕ) (f : ℕ → ℕ) (hf : Function.Injective f) (hf' : ∀ k ∈ A, 1 ≤ f k) :
    ∑ k ∈ A, E_bjs (1+δ) (f k) s ≤ δ * bjsLyapBound := by
  refine (sum_le_sum fun k hk => E_bjs_le_uniform (hf' k hk) hs hδ hδ').trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hδ.le
  rw [← sum_image (f:=tauPrimeBJS constDecaySeq (1/74)) (fun _ _ _ _ h => hf h)]
  exact (tauPrimeBJS_summable (by norm_num) le_rfl validDecaySeq_const).sum_le_tsum _
    (fun n _ => tauPrimeBJS_nonneg (by norm_num)
      (fun _ _ => by unfold constDecaySeq; norm_num) n)

/-- Lower Rosser main term for any active prime set obeying the same
uniform Mertens hypothesis as the upper sieve. -/
theorem WMinus_ge_buchstabf {P : Finset ℕ} {z D δ : ℝ} (hz : 1 < z)
    (hDz : z^2 ≤ D) (hδ : 0 < δ) (hδ' : δ ≤ 1/74)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
    (hCond : AllLevelsMertensCond chenG P (1+δ)) :
    buchstabf cBuchstab (Real.log D / Real.log z) - δ * bjsLyapBound ≤
      WMinus chenG D P / sieveV chenG P := by
  let s := Real.log D / Real.log z
  have hs : 2 ≤ s := by
    apply (le_div_iff₀ (Real.log_pos hz)).mpr
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) hDz
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP p hp).1.one_le
  have hP2 : ∀ p ∈ P, 2 ≤ p ∧ (p:ℝ) < z :=
    fun p hp => ⟨(hP p hp).1.two_le,(hP p hp).2.2⟩
  have hg : ∀ p ∈ P, 0 ≤ chenG p ∧ chenG p ≤ 1 :=
    fun p _ => ⟨(chenG_range p).1,(chenG_range p).2.le⟩
  have heq := ri_main_term_lower_eq chenG D P hP1
  change WMinus chenG D P = _ at heq
  rw [le_div_iff₀ (V_pos _),heq]
  have hshift : (∑ k ∈ Icc 1 P.card, T_sum chenG (2*k) D P) =
      ∑ k ∈ range P.card, T_sum chenG (2*(k+1)) D P := by
    apply sum_bij (fun k _ => k-1)
    · intro k hk
      rw [mem_Icc] at hk
      rw [mem_range]
      omega
    · intro i hi j hj h
      rw [mem_Icc] at hi hj
      omega
    · intro k hk
      rw [mem_range] at hk
      exact ⟨k+1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro k hk
      rw [Nat.sub_add_cancel (mem_Icc.mp hk).1]
  have hT (k : ℕ) (_ : k ∈ range P.card) :
      T_sum chenG (2*(k+1)) D P ≤
        sieveV chenG P * (fHat (2*(k+1)) s + E_bjs (1+δ) (2*(k+1)) s) :=
    T_sum_le_fHat_add_E_bjs (by omega : 1 ≤ 2*(k+1)) hz
      (by simp [hDz]) hP2 hg (by linarith : 1 ≤ 1+δ) hCond
  have hT' := sum_le_sum hT
  rw [← mul_sum,sum_add_distrib] at hT'
  have hE := sum_E_bjs_le (by linarith : 1 ≤ s) hδ hδ'
    (range P.card) (fun k => 2*(k+1)) (by intro a b h; dsimp only at h; omega) (by intro a h; omega)
  have hseries := External.buchstabSeriesPremise_proved.hasSum_even hs
  have hf : ∑ k ∈ range P.card, fHat (2*(k+1)) s ≤ 1-buchstabf cBuchstab s := by
    rw [← hseries.tsum_eq]
    exact hseries.summable.sum_le_tsum _ (fun k _ => fHat_nonneg _ _)
  have hsum := hT'.trans (mul_le_mul_of_nonneg_left (add_le_add hf hE) (V_pos _).le)
  rw [hshift]
  change (buchstabf cBuchstab s-δ*bjsLyapBound)*sieveV chenG P ≤ _
  linarith only [hsum]

theorem eventually_sieve_one_sided {η u : ℝ} (hη : 0 < η) (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ D z : ℝ, 0 < D → 1 < z →
      let P := largePrimes X u z
      let s := Real.log D / Real.log z
      (1 ≤ s → WPlus chenG D P / sieveV chenG P ≤ buchstabF cBuchstab s + η) ∧
      (2 ≤ s → buchstabf cBuchstab s - η ≤ WMinus chenG D P / sieveV chenG P) := by
  have hB := bjsLyapBound_nonneg
  let δ := min (1/74) (η/(1+bjsLyapBound))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1/74 := min_le_left _ _
  have hδη : δ*bjsLyapBound ≤ η := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+bjsLyapBound)).mp
      (show δ ≤ η/(1+bjsLyapBound) from min_le_right _ _)
    linarith only [h,hδ]
  filter_upwards [large_condition hu hδ] with X hX
  intro D z hD hz P s
  constructor
  · intro hs
    have hDz := (Real.log_le_log_iff (by linarith : 0 < z) hD).mp ((one_le_div (Real.log_pos hz)).mp hs)
    have h := WPlus_le_buchstabF hz hDz hδ hδ' (fun _ hp => large_spec hp) (hX z)
    have h' : WPlus chenG D P / sieveV chenG P ≤ buchstabF cBuchstab s + δ*bjsLyapBound :=
      (div_le_iff₀ (V_pos _)).mpr (by rw [mul_comm]; exact h)
    exact h'.trans (add_le_add_right hδη _)
  · intro hs
    have hDz : z^2 ≤ D := by
      apply (Real.log_le_log_iff (by positivity : 0 < z^2) hD).mp
      rw [Real.log_pow, Nat.cast_ofNat]
      exact (le_div_iff₀ (Real.log_pos hz)).mp hs
    exact (sub_le_sub_left hδη _).trans
      (WMinus_ge_buchstabf hz hDz hδ hδ' (fun _ hp => large_spec hp) (hX z))

end
end ChenTriangle

end PartSieveLyap

section PartSieveAsymptotic

open Finset Filter BuchstabSwitching ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Topology

namespace ChenTriangle

noncomputable section

private lemma rows_to_boundaries {P : Finset ℕ} {D s η e A : ℝ} {J : ℕ} (f : ℕ → ℕ)
    (he : (J:ℝ)*e ≤ η/2)
    (hA : A-η/2 ≤ ∑ k ∈ range J, fHat (f k) s)
    (h : ∀ k ∈ range J, (fHat (f k) s-e)*sieveV chenG P ≤ T_sum chenG (f k) D P) :
    (A-η)*sieveV chenG P ≤ ∑ k ∈ range J, T_sum chenG (f k) D P := by
  have hsum := sum_le_sum h
  rw [← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_right (by linarith only [hA,he]) (V_pos P).le).trans hsum

/-- Uniform signed-sieve main terms on every interval starting at a
sufficiently small positive power. The cutoff exponent is chosen after
the target precision and before the size variable. -/
theorem eventually_sieve_asymptotic {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₀,
      ∀ᶠ X : ℕ in atTop, ∀ D z : ℝ, 0 < D → 1 < z → (X:ℝ)^a ≤ z →
        let P := largePrimes X u z
        let s := Real.log D / Real.log z
        (1 ≤ s → |WPlus chenG D P / sieveV chenG P - buchstabF cBuchstab s| ≤ η) ∧
        (2 ≤ s → |WMinus chenG D P / sieveV chenG P - buchstabf cBuchstab s| ≤ η) := by
  obtain ⟨Ko,ho⟩ := exists_odd_truncation (half_pos hη)
  obtain ⟨Ke,heven⟩ := exists_even_truncation (half_pos hη)
  let K := 2*(Ko+Ke)
  let e : ℝ := η/(2*(K+1))
  have he : 0 < e := by dsimp [e]; positivity
  have he' {J : ℕ} (hJ : J ≤ K) : (J:ℝ)*e ≤ η/2 := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ : (J:ℝ) ≤ K) he.le).trans ?_
    have hk : 0 < 2*((K:ℝ)+1) := by positivity
    unfold e
    rw [← mul_div_assoc,div_le_iff₀ hk]
    linarith only [hη]
  refine ⟨a*(1/3:ℝ)^K,by positivity,?_⟩
  intro u hu
  filter_upwards [eventually_sieve_one_sided hη hu.1,
    eventually_boundary_rows K ha he hu.2.le] with X hmain hrows
  intro D z hD hz hza P s
  have hP : ∀ p ∈ P, 1 ≤ p := fun _ hp => (large_spec hp).1.one_le
  have hV := V_pos P
  have hrow := hrows D z hD hz hza
  have hW := hmain D z hD hz
  constructor
  · intro hs
    have hb := rows_to_boundaries (P:=P) (D:=D) (fun k => 2*k+1)
      (he' (by dsimp [K]; omega : Ko ≤ K)) (ho s hs) (by
        intro k hk
        have hk' := mem_range.mp hk
        refine hrow _ (by omega) (by dsimp [K]; omega) ?_
        have ho : ¬Even (2*k+1) := by rw [Nat.even_iff]; omega
        rw [ite_eq_right ho]
        exact hs)
    have hlow := WPlus_ge_of_odd_boundaries Ko hP hb
    have hb' := (le_div_iff₀ hV).mpr hlow
    exact abs_le.mpr ⟨by linarith only [hb'],by linarith only [hW.1 hs]⟩
  · intro hs
    have hb := rows_to_boundaries (P:=P) (D:=D) (fun k => 2*(k+1))
      (he' (by dsimp [K]; omega : Ke ≤ K)) (heven s hs) (by
        intro k hk
        have hk' := mem_range.mp hk
        refine hrow _ (by omega) (by dsimp [K]; omega) ?_
        have hev : Even (2*(k+1)) := by rw [Nat.even_iff]; omega
        rw [ite_eq_left hev]
        exact hs)
    have hhigh := WMinus_le_of_even_boundaries Ke hP
      (fun p _ => ⟨(chenG_range p).1,(chenG_range p).2.le⟩) hb
    have hb' := (div_le_iff₀ hV).mpr hhigh
    exact abs_le.mpr ⟨by linarith only [hW.2 hs],by linarith only [hb']⟩

end
end ChenTriangle

end PartSieveAsymptotic

section PartSieveNormalized

open Finset Filter BuchstabSwitching ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Topology

namespace ChenTriangle

noncomputable section

lemma profile_scale_F (s : ℝ) :
    Real.exp (-Real.eulerMascheroniConstant) * buchstabF cBuchstab s = buchstabF 2 s := by
  rw [buchstabF_smul cBuchstab,buchstabF_smul 2,cBuchstab,Real.exp_neg]
  field_simp

lemma profile_scale_f (s : ℝ) :
    Real.exp (-Real.eulerMascheroniConstant) * buchstabf cBuchstab s = buchstabf 2 s := by
  rw [buchstabf_smul cBuchstab,buchstabf_smul 2,cBuchstab,Real.exp_neg]
  field_simp

lemma profile_F_bound {s : ℝ} (hs : 1 ≤ s) : |buchstabF 2 s| ≤ 2 := by
  rw [abs_of_pos (buchstabF_pos (by norm_num) (zero_lt_one.trans_le hs))]
  refine (buchstabF_antitoneOn_one (by norm_num : (0:ℝ)<2)
    (Set.mem_Ici.mpr (le_refl 1)) (Set.mem_Ici.mpr hs) hs).trans ?_
  rw [buchstabF_on_zero_two 2 (by norm_num) (by norm_num),div_one]

lemma profile_f_bound {s : ℝ} (hs : 1 ≤ s) : |buchstabf 2 s| ≤ 2 := by
  rw [abs_of_nonneg (buchstabf_nonneg (by norm_num) s)]
  exact (buchstabf_lt_buchstabF (by norm_num) (zero_lt_one.trans_le hs)).le.trans
    ((le_abs_self _).trans (profile_F_bound hs))

theorem eventually_sieve_normalized {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₀,
      ∀ᶠ X : ℕ in atTop, ∀ D z : ℝ, 0 < D → 1 < z → (X:ℝ)^a ≤ z →
        let P := largePrimes X u z
        let s := Real.log D / Real.log z
        (1 ≤ s → |Real.exp (-Real.eulerMascheroniConstant) *
          (WPlus chenG D P / sieveV chenG P) - buchstabF 2 s| ≤ η) ∧
        (2 ≤ s → |Real.exp (-Real.eulerMascheroniConstant) *
          (WMinus chenG D P / sieveV chenG P) - buchstabf 2 s| ≤ η) := by
  let E := Real.exp (-Real.eulerMascheroniConstant)
  have he : 0 < E := Real.exp_pos _
  obtain ⟨u₀,hu₀,h₀⟩ := eventually_sieve_asymptotic ha (div_pos hη he)
  refine ⟨u₀,hu₀,fun u hu => ?_⟩
  filter_upwards [h₀ u hu] with X h
  intro D z hD hz hza P s
  have h' := h D z hD hz hza
  have aux {w v : ℝ} (h : |w-v| ≤ η/E) : |E*w-E*v| ≤ η := by
    rw [← mul_sub,abs_mul,abs_of_pos he,mul_comm]
    exact (le_div_iff₀ he).mp h
  constructor
  · intro hs
    rw [← profile_scale_F s]
    exact aux (h'.1 hs)
  · intro hs
    rw [← profile_scale_f s]
    exact aux (h'.2 hs)

/-- Restore the exact initial Euler product. The threshold itself is
included in the large-prime set. -/
lemma chen_tail_factor {X : ℕ} {u z : ℝ} (hu : (X:ℝ)^u ≤ z) :
    sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u)) * sieveV chenG (largePrimes X u z) =
      sieveV chenG (siftPrimes 2 1 z) := by
  have he : (siftPrimes 2 1 z).filter (fun p : ℕ => (p:ℝ) < (X:ℝ)^u) =
      siftPrimes 2 1 ((X:ℝ)^u) := by
    ext p
    simp only [siftPrimes,mem_filter,mem_range,Nat.lt_ceil]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans_le hu,h.2⟩,h.1⟩⟩
  rw [← he]
  simp only [sieveV,largePrimes,← not_lt]
  exact prod_filter_mul_prod_filter_not _ _ _

lemma chen_full_mass :
    Tendsto (fun z : ℝ => Real.exp Real.eulerMascheroniConstant *
      (Real.log z*sieveV chenG (siftPrimes 2 1 z))/(2*twinConst)) atTop (𝓝 1) := by
  have h := (chen_sieveV_log_tendsto.const_mul
    (Real.exp Real.eulerMascheroniConstant)).div_const (2*twinConst)
  convert h using 2
  have ht := twinConst_pos
  rw [Real.exp_neg]
  field_simp

private lemma profile_product {B W G ε : ℝ} (hB : |B-1| ≤ ε) (hW : |W-G| ≤ ε)
    (hG : |G| ≤ 2) (hε : ε ≤ 1) : |B*W-G| ≤ 4*ε := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans hB
  have hB' : |B| ≤ 2 := by
    rw [abs_le]
    have hh := abs_le.mp hB
    constructor <;> linarith
  calc
    _ = |B*(W-G)+(B-1)*G| := by congr 1; ring
    _ ≤ |B*(W-G)| + |(B-1)*G| := abs_add_le _ _
    _ ≤ 2*ε+ε*2 := by rw [abs_mul,abs_mul]; gcongr
    _ = _ := by ring

private lemma profile_product_eq {X : ℕ} {u z : ℝ} (hzu : (X:ℝ)^u ≤ z) (w : ℝ) :
    Real.exp Real.eulerMascheroniConstant *
      (Real.log z*sieveV chenG (siftPrimes 2 1 z))/(2*twinConst) *
      (Real.exp (-Real.eulerMascheroniConstant)*(w/sieveV chenG (largePrimes X u z))) =
    Real.log z * sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u)) * w/(2*twinConst) := by
  have ht := twinConst_pos
  have hv := V_pos (largePrimes X u z)
  rw [← chen_tail_factor hzu,Real.exp_neg]
  field_simp

/-- With the initial Euler product restored the analytic profiles have
rChen_normalization two, as in the integer enclosure table. -/
theorem eventually_sieve_main_terms {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₀,
      ∀ᶠ X : ℕ in atTop, ∀ D z : ℝ, 0 < D → 1 < z → (X:ℝ)^a ≤ z →
        let P := largePrimes X u z
        let V := sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u))
        let s := Real.log D / Real.log z
        (1 ≤ s → |Real.log z*V*WPlus chenG D P/(2*twinConst) - buchstabF 2 s| ≤ η) ∧
        (2 ≤ s → |Real.log z*V*WMinus chenG D P/(2*twinConst) - buchstabf 2 s| ≤ η) := by
  let ε := min 1 (η/4)
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  have he' : 4*ε ≤ η := by dsimp [ε]; linarith [min_le_right (1:ℝ) (η/4)]
  obtain ⟨u₀,hu₀,h₀⟩ := eventually_sieve_normalized ha he
  obtain ⟨Z,hZ⟩ := Metric.tendsto_atTop.mp chen_full_mass ε he
  refine ⟨min a u₀,lt_min ha hu₀,?_⟩
  intro u hu
  filter_upwards [h₀ u ⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩,
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop Z),eventually_ge_atTop (1:ℕ)] with X h hXZ hx
  intro D z hD hz hza P V s
  have hzu := (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (X:ℝ) by exact_mod_cast hx) (hu.2.le.trans (min_le_left _ _))).trans hza
  have hm := hZ z (le_trans hXZ hza)
  rw [Real.dist_eq] at hm
  have hw := h D z hD hz hza
  constructor
  · intro hs
    rw [← profile_product_eq hzu]
    exact (profile_product hm.le (hw.1 hs) (profile_F_bound hs) (min_le_left _ _)).trans he'
  · intro hs
    rw [← profile_product_eq hzu]
    exact (profile_product hm.le (hw.2 hs) (profile_f_bound (by linarith : 1 ≤ s))
      (min_le_left _ _)).trans he'

end
end ChenTriangle

end PartSieveNormalized

section PartSieveSmall

open Finset Filter ChenCore Dyadic2k.RI BuchstabSwitching TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Topology

namespace ChenTriangle

noncomputable section

/-- Small-prime weights with a prescribed budget for the first column. -/
structure SmallPair (X : ℕ) (u qCap ε : ℝ) (lo hi : ArithmeticFunction ℝ) : Prop where
  support : ∀ d, ¬ (Odd d ∧ d ≤ ⌊(X:ℝ)^qCap⌋₊) → lo d = 0 ∧ hi d = 0
  bounded : ∀ d, |lo d| ≤ 1 ∧ |hi d| ≤ 1
  lowerPrimes : HasPrimeSupport (siftPrimes 2 1 ((X:ℝ)^u)) lo
  upperPrimes : HasPrimeSupport (siftPrimes 2 1 ((X:ℝ)^u)) hi
  squarefree : ∀ d, hi d ≠ 0 → Squarefree d
  pointwise : ∀ m, m ≠ 0 →
    divisorSum lo m ≤ sieveSetIndicator (siftPrimes 2 1 ((X:ℝ)^u)) m ∧
    sieveSetIndicator (siftPrimes 2 1 ((X:ℝ)^u)) m ≤ divisorSum hi m
  mass : let V := sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u))
         let A := ⌊(X:ℝ)^qCap⌋₊
         V * (1-ε) ≤ oddTotientMass A lo ∧ oddTotientMass A hi ≤ V * (1+ε) ∧
           V ≤ oddTotientMass A hi ∧ oddTotientMass A lo ≤ oddTotientMass A hi

theorem small_large_disjoint (X : ℕ) (u z : ℝ) :
    Disjoint (siftPrimes 2 1 ((X:ℝ)^u)) (largePrimes X u z) := by
  rw [disjoint_left]
  exact fun p hp hq => (Boundary.siftPrimes_spec hp).2.not_ge (mem_filter.mp hq).2

theorem small_large_union {X : ℕ} {u z : ℝ} (hz : (X:ℝ)^u ≤ z) :
    siftPrimes 2 1 ((X:ℝ)^u) ∪ largePrimes X u z = siftPrimes 2 1 z := by
  ext p
  simp only [mem_union,largePrimes,siftPrimes,mem_filter,mem_range,Nat.lt_ceil]
  constructor
  · rintro (h|h)
    · exact ⟨h.1.trans_le hz,h.2⟩
    · exact h.1
  · intro h
    rcases lt_or_ge (p:ℝ) ((X:ℝ)^u) with hp|hp
    · exact Or.inl ⟨hp,h.2⟩
    · exact Or.inr ⟨h,hp⟩

private theorem small_set {y : ℝ} (hy : 0 < y) :
    oddCoprimePrimesUpTo 2 (⌈y⌉₊-1) = siftPrimes 2 1 y := by
  have hc : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy
  ext p
  simp only [oddCoprimePrimesUpTo,oddPrimesUpTo,siftPrimes,mem_filter,mem_range,mul_one]
  constructor
  · rintro ⟨⟨hp,h,ho⟩,hnd⟩
    have hp' := h.two_le
    have hn : p ≠ 2 := fun he => hnd (by rw [he])
    exact ⟨by omega,h,by omega,hnd⟩
  · rintro ⟨hp,h,hl,hnd⟩
    exact ⟨⟨by omega,h,h.odd_of_ne_two (by omega)⟩,hnd⟩

theorem eventually_smallPair {qCap ε : ℝ} (hq : 0 < qCap) (hε : 0 < ε) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₀,
      ∀ᶠ X : ℕ in atTop, ∃ lo hi, SmallPair X u qCap ε lo hi := by
  let e := min (Real.log (1+ε)) (ε/(1+ε))
  have he : 0 < e := lt_min (Real.log_pos (by linarith)) (by positivity)
  have he₁ : Real.exp e ≤ 1+ε := (Real.exp_le_exp.mpr (min_le_left _ _)).trans
    (Real.exp_log (by positivity)).le
  have he₂ : e * Real.exp e ≤ ε :=
    (mul_le_mul_of_nonneg_left he₁ he.le).trans
      ((le_div_iff₀ (by positivity : (0:ℝ) < 1+ε)).mp (min_le_right _ _))
  obtain ⟨M,hM,hseed⟩ := exists_smallPrime_coprime_sieve_weights e he
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  refine ⟨qCap/M,div_pos hq hm,fun u hu => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    ((tendsto_rpow_atTop hu.1).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (2:ℝ))] with X hX hz
  change 1 < (X:ℝ) at hX
  change 2 < (X:ℝ)^u at hz
  let z := ⌈(X:ℝ)^u⌉₊-1
  have hcz : 2 < ⌈(X:ℝ)^u⌉₊ := Nat.lt_ceil.mpr (by simpa using hz)
  have hz' : (z:ℝ) < (X:ℝ)^u := Nat.lt_ceil.mp (by dsimp only [z]; omega)
  have hcap : z^M ≤ ⌊(X:ℝ)^qCap⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hz'.le M).trans ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_exponent_le hX.le ((lt_div_iff₀ hm).mp hu.2).le
  obtain ⟨lo,hi,hr,hb,hs,hsq,hp,hmass⟩ :=
    hseed 2 z _ (by dsimp only [z]; omega) hcap
  have heq : oddCoprimePrimesUpTo 2 z = siftPrimes 2 1 ((X:ℝ)^u) :=
    small_set (by linarith)
  rw [heq] at hs hp hmass
  have hv : (∏ p ∈ siftPrimes 2 1 ((X:ℝ)^u), (1-1/((p:ℝ)-1))) =
      sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u)) := by
    refine prod_congr rfl fun p h => ?_
    rw [chenG,ite_eq_left (Boundary.siftPrimes_spec h).1]
  rw [hv] at hmass
  refine ⟨lo,hi,hr,hb,?_,?_,hsq,hp,?_⟩
  · exact fun n hn p hnp => by_contra fun h => hn (hs n p hnp h).1
  · exact fun n hn p hnp => by_contra fun h => hn (hs n p hnp h).2
  · have h0 := (V_pos (siftPrimes 2 1 ((X:ℝ)^u))).le
    exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left he₂ 1) h0).trans hmass.1,
      hmass.2.1.trans (mul_le_mul_of_nonneg_left he₁ h0),hmass.2.2⟩

end

end ChenTriangle

end PartSieveSmall
