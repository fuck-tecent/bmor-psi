import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P040
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P042
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P044
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.RMCGeneric
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P016
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P017

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.ChainCount.
Source SHA256 91aca66f4e3c742a35ac170aa0b51f52017a87e3bf79fe6e77449974d70633b1; Git blob 12de5ac959b2fb54245c8001af358a469cc4dab0.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# The interaction count for the operator `A = G T G` of one fibre (Lemma 5.1)

If `A^R w u ≠ 0` and `A^R w u' ≠ 0`, the Hermitian property gives a chain of `2R` transitions
with non-vanishing kernel from `u` to `u'`.  A non-vanishing kernel forces
`|det(u, u')| < 5 d |N| Y < 10 D Y |N|`, and all positions lie in the box, so
`chain_endpoints_card_le` bounds the number of positions `u'.1` by `2^23 R D Y`.
-/

namespace KcShiftTII
namespace C2Red

open Finset KcThm26.MinRed

lemma exists_chain {σ : Type} [DecidableEq σ] (S : Finset σ) (K : σ → σ → ℂ) :
    ∀ (n : ℕ) (a b : σ), a ∈ S → b ∈ S → matPow S K n a b ≠ 0 →
      ∃ ch : ℕ → σ, ch 0 = a ∧ ch n = b ∧ (∀ i, i ≤ n → ch i ∈ S) ∧
        (∀ i, i < n → K (ch i) (ch (i + 1)) ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro a b ha _ h
    simp only [matPow] at h
    have hab : a = b := by by_contra hne; simp [hne] at h
    exact ⟨fun _ => a, rfl, hab, fun _ _ => ha, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro a b ha hb h
    simp only [matPow] at h
    obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hK : K a w ≠ 0 := left_ne_zero_of_mul hne
    have hP : matPow S K n w b ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨ch, h0, hn, hS, hstep⟩ := ih w b hw hb hP
    refine ⟨fun i => if i = 0 then a else ch (i - 1), by simp, ?_, ?_, ?_⟩
    · simp [hn]
    · intro i hi
      by_cases h0' : i = 0
      · simp [h0', ha]
      · simp only [h0', if_false]; exact hS _ (by omega)
    · intro i hi
      by_cases h0' : i = 0
      · subst h0'; simp [h0, hK]
      · simp only [h0', if_false, show i + 1 ≠ 0 by omega]
        have := hstep (i - 1) (by omega)
        rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this

lemma mem_stateSet_pos {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    {u : (ℕ × ℕ) × ℕ} (hu : u ∈ stateSet x N k lam J D Y M₁ M₂ g) :
    u.1 ∈ boxD D Y M₁ M₂ ∧ inFiber N g u.1 := by
  classical
  unfold stateSet at hu
  rw [Finset.mem_biUnion] at hu
  obtain ⟨v, hv, hu⟩ := hu
  rw [Finset.mem_image] at hu
  obtain ⟨c, _, rfl⟩ := hu
  exact Finset.mem_filter.mp hv

/-- A non-vanishing kernel bounds the determinant. -/
lemma KA_ne_zero_det {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y g : ℕ} (hψ : IsCutoff ψ) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hN : N ≠ 0)
    {u u' : (ℕ × ℕ) × ℕ} (hK : KA x N k lam η ψ A₀ h J D Y g u u' ≠ 0) :
    |(u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)| < 10 * ((D * Y : ℕ) : ℤ) * |N| := by
  classical
  unfold KA at hK
  split_ifs at hK with hg
  swap; · exact absurd rfl hK
  unfold KT at hK
  simp only at hK
  split_ifs at hK with hc
  swap; · exact absurd rfl hK
  obtain ⟨_, _, hDd, hd2, hdvd⟩ := hc
  set d := Nat.gcd u.2 u'.2
  set dt : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  have hHm : Hmin x N ψ A₀ Y (dt / (d : ℤ)) (u'.2 / d) (u.2 / d) ≠ 0 := right_ne_zero_of_mul hK
  unfold Hmin at hHm
  split_ifs at hHm with hNd
  swap; · exact absurd rfl hHm
  have hψ0 : ψ (((dt / (d : ℤ) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ))) ≠ 0 := by
    intro h0; apply hHm; rw [h0]; simp
  have hlt : |(((dt / (d : ℤ) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)))| < 5 := by
    by_contra hge; push Not at hge; exact hψ0 (hψ.2.2.1 _ hge)
  have hNY : (0 : ℝ) < |(N : ℝ) * (Y : ℝ)| := by
    rw [abs_pos]; exact mul_ne_zero (by exact_mod_cast hN) (by positivity)
  rw [abs_div, div_lt_iff₀ hNY] at hlt
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
  have hq : dt = (d : ℤ) * (dt / (d : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
  have hlt' : |dt / (d : ℤ)| < 5 * |N| * (Y : ℤ) := by
    have : ((|dt / (d : ℤ)| : ℤ) : ℝ) < ((5 * |N| * (Y : ℤ) : ℤ) : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Y : ℝ))] at hlt
      linarith
    exact_mod_cast this
  rw [hq, abs_mul, abs_of_pos hdpos]
  have hd2' : (d : ℤ) < 2 * (D : ℤ) := by exact_mod_cast hd2
  have hY' : (0 : ℤ) < (Y : ℤ) := by exact_mod_cast hY
  have hN' : (0 : ℤ) < |N| := abs_pos.mpr hN
  push_cast
  calc (d : ℤ) * |dt / (d : ℤ)| ≤ (d : ℤ) * (5 * |N| * (Y : ℤ)) :=
        mul_le_mul_of_nonneg_left hlt'.le hdpos.le
    _ < 2 * (D : ℤ) * (5 * |N| * (Y : ℤ)) := by
        apply mul_lt_mul_of_pos_right hd2'; positivity
    _ = 10 * ((D : ℤ) * (Y : ℤ)) * |N| := by ring

/-- The interaction count for one fibre. -/
theorem interaction_card_le (h51 : Lem51Stmt) {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ} {J D Y M₁ M₂ g R : ℕ} (hψ : IsCutoff ψ)
    (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M₁) (hR : 1 ≤ R) (hN : N ≠ 0)
    (hherm : ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
      KA x N k lam η ψ A₀ h J D Y g u' u = star (KA x N k lam η ψ A₀ h J D Y g u u'))
    (Sset : Finset ((ℕ × ℕ) × ℕ)) (hSS : Sset ⊆ stateSet x N k lam J D Y M₁ M₂ g)
    (hinj : ∀ u ∈ Sset, ∀ u' ∈ Sset, u.1 = u'.1 → u = u') :
    ∀ u ∈ Sset, ((Sset.filter (fun u' => ∃ w ∈ stateSet x N k lam J D Y M₁ M₂ g,
        matPow (stateSet x N k lam J D Y M₁ M₂ g) (KA x N k lam η ψ A₀ h J D Y g) R w u ≠ 0 ∧
        matPow (stateSet x N k lam J D Y M₁ M₂ g) (KA x N k lam η ψ A₀ h J D Y g) R w u' ≠ 0)).card
        : ℝ) ≤ 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) := by
  classical
  intro u hu
  set S := stateSet x N k lam J D Y M₁ M₂ g
  set K := KA x N k lam η ψ A₀ h J D Y g
  set F := Sset.filter (fun u' => ∃ w ∈ S, matPow S K R w u ≠ 0 ∧ matPow S K R w u' ≠ 0)
  have huS : u ∈ S := hSS hu
  have hpos_u := mem_stateSet_pos huS
  have hT := chain_endpoints_card_le h51 N hN g (D * Y) R (D * Y * M₁)
    (Nat.mul_pos hD hY) hR (Nat.mul_pos (Nat.mul_pos hD hY) hM) u.1 hpos_u.2 (F.image Prod.fst)
    (by
      intro v' hv'
      obtain ⟨u', hu'F, rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨hu'S0, w, hwS, hw1, hw2⟩ := Finset.mem_filter.mp hu'F
      have hu'S : u' ∈ S := hSS hu'S0
      have hw1' : matPow S K R u w ≠ 0 := by
        rw [matPow_herm S K hherm R hwS huS]; exact (star_ne_zero).mpr hw1
      obtain ⟨c1, c10, c1R, c1S, c1K⟩ := exists_chain S K R u w huS hwS hw1'
      obtain ⟨c2, c20, c2R, c2S, c2K⟩ := exists_chain S K R w u' hwS hu'S hw2
      let ch : ℕ → (ℕ × ℕ) × ℕ := fun i => if i ≤ R then c1 i else c2 (i - R)
      have chS : ∀ i, i ≤ 2 * R → ch i ∈ S := by
        intro i hi
        by_cases hiR : i ≤ R
        · simp only [ch, hiR, if_true]; exact c1S i hiR
        · simp only [ch, hiR, if_false]; exact c2S _ (by omega)
      have chK : ∀ i, i < 2 * R → K (ch i) (ch (i + 1)) ≠ 0 := by
        intro i hi
        by_cases hiR : i < R
        · simp only [ch, show i ≤ R by omega, show i + 1 ≤ R by omega, if_true]; exact c1K i hiR
        · by_cases hiR' : i = R
          · subst hiR'
            simp only [ch, le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false,
              show i + 1 - i = 0 + 1 by omega]
            rw [c1R, ← c20]; exact c2K 0 (by omega)
          · simp only [ch, show ¬ i ≤ R by omega, show ¬ i + 1 ≤ R by omega, if_false,
              show i + 1 - R = (i - R) + 1 by omega]
            exact c2K _ (by omega)
      refine ⟨fun i => (ch i).1, ?_, ?_, ?_, ?_⟩
      · simp [ch, c10]
      · simp only [ch, show ¬ 2 * R ≤ R by omega, if_false, show 2 * R - R = R by omega, c2R]
      · intro i hi
        obtain ⟨hb, hf⟩ := mem_stateSet_pos (chS i hi)
        unfold boxD at hb
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
        refine ⟨hb.1.1, ?_, hf.1⟩
        have := hb.1.2; nlinarith
      · intro i hi
        exact KA_ne_zero_det hψ hD hY hN (chK i hi))
  have hcard : F.card = (F.image Prod.fst).card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  rw [hcard]
  push_cast at hT ⊢
  exact hT

end C2Red
end KcShiftTII

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Cnt.
Source SHA256 14c7f642938a6e287e8fa41e358fb3dbd70c217de563903190c01210e1ae2fb2; Git blob 7f48eccf0f0560d92f011db4a9cc930f01c9d594.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-! H-C1, MinContrShift: counting positions in one slope window, forked from
`ChowlaRMC.wgood_full_card` and `ChowlaRMC.wgood_line_card`
(Conjectures.Goldbach.ChowlaRelativeMomentContraction).  In the target fork the box of radius
`520 D Y + 20` bounds these counts; at the shift the box is large, but the major-arc kernel
vanishes unless the determinant is `≤ 10 D Y`, which keeps the positions in one slope window
(Lat.lean), where the lattice argument applies with the constant `10 ^ 14`. -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

theorem tau_lower {W : Finset Point} {s r : ℝ} (hW : PosOK W s r) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    {w : Point} (hw : w ∈ W) : 1 / 16 ≤ tau r w := by
  obtain ⟨-, h1, h2⟩ := hW w hw
  have hs0 : 0 < s := by linarith [hs.1]
  have hτ0 : 0 < tau r w := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0.le hc]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
  nlinarith [mul_le_mul_of_nonneg_right hs.2 hτ0.le]

/-- The slope difference is at most `256` times the determinant. -/
theorem slope_close {W : Finset Point} {s r : ℝ} (hW : PosOK W s r) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    {w z : Point} (hw : w ∈ W) (hz : z ∈ W) :
    |slope r w - slope r z| ≤ 256 * |((det w z : ℤ) : ℝ)| := by
  have h1 := tau_lower hW hs hw
  have h2 := tau_lower hW hs hz
  have hw0 : tau r w ≠ 0 := by linarith
  have hz0 : tau r z ≠ 0 := by linarith
  have hpp : 1 / 256 ≤ tau r w * tau r z := by nlinarith
  have hpos : 0 < tau r w * tau r z := by linarith
  have e : slope r w - slope r z = -((det w z : ℤ) : ℝ) / (tau r w * tau r z) := by
    unfold slope
    rw [div_sub_div _ _ hw0 hz0]
    congr 1
    unfold tau det
    push_cast
    ring
  rw [e, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
  have := abs_nonneg ((det w z : ℤ) : ℝ)
  nlinarith

/-- Count of a slope window (forked from `ChowlaRMC.wgood_full_card`). -/
theorem wg_band_card {W : Finset Point} {Y D d : ℕ} {s r : ℝ} {v : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hv : Int.gcd v.1 v.2 = 1) (S : Finset Point) (hS : S ⊆ wgS W Y d r v)
    (hband : ∀ w ∈ S, ∀ z ∈ S, |slope r w - slope r z| ≤ 8192 * (D : ℝ) * (Y : ℝ)) :
    (S.card : ℝ) ≤ 10 ^ 14 * (Y : ℝ) := by
  obtain he | ⟨z₀, hz₀⟩ := S.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨hdio, hinj, hregion, _⟩ := band_coords hW hY hD hDd hs hv S hS hband hz₀
  obtain ⟨a, b, c, e, hmat, A, B, hA, hB, hAB, hrect⟩ := lattice_boxK Y hY _ hdio
  let f₀ (z : Point) : Point := (a * z.1 + b * z.2, c * z.1 + e * z.2)
  let f := f₀ ∘ kap z₀ d
  have hi : Set.InjOn f (S : Set Point) := (LATOP_unimod_injective hmat).comp_injOn hinj
  have hm : Set.MapsTo f (S : Set Point)
      ((Finset.Icc (-(A : ℤ)) A ×ˢ Finset.Icc (-(B : ℤ)) B : Finset Point) : Set Point) := by
    intro z hz
    obtain ⟨h₁, h₂, h₃⟩ := hregion z hz
    have hboxed := hrect _ _ h₁ h₂ h₃
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hboxed.1),
      Finset.mem_Icc.mpr (abs_le.mp hboxed.2)⟩
  have hc := Finset.card_le_card_of_injOn f hm hi
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hc
  have hend (n : ℕ) : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [hend, hend] at hc
  have hc' : (S.card : ℝ) ≤ (2 * (A : ℝ) + 1) * (2 * (B : ℝ) + 1) := by exact_mod_cast hc
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have ha' : (Y : ℝ) ^ ((1 : ℝ) / 2) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hb' : (Y : ℝ) ^ ((4 : ℝ) / 5) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (4 : ℝ) / 5 ≤ 1)
  nlinarith only [hc', hA, hB, hAB, ha', hb', hy]

/-- Count of a slope window on a line modulo `p` (forked from `ChowlaRMC.wgood_line_card`). -/
theorem wg_line_card {W : Finset Point} {Y D d p : ℕ} [Fact p.Prime] {s r : ℝ} {v : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hv : Int.gcd v.1 v.2 = 1) (hpd : ¬ p ∣ d)
    (S : Finset Point) (hS : S ⊆ wgS W Y d r v)
    (hband : ∀ w ∈ S, ∀ z ∈ S, |slope r w - slope r z| ≤ 8192 * (D : ℝ) * (Y : ℝ))
    (hline : ∀ x ∈ S, ∀ y ∈ S, (p : ℤ) ∣ det x y) :
    (S.card : ℝ) ≤ 10 ^ 14 * ((Y : ℝ) / p + (Y : ℝ) ^ ((4 : ℝ) / 5)) := by
  obtain hEmpty | ⟨zs, hzs⟩ := S.eq_empty_or_nonempty
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hdio, hinj, hregion, hdet⟩ := band_coords hW hY hD hDd hs hv S hS hband hzs
  obtain ⟨a, b, c, e, hmat, A, B, hA, hB, hAB, hrect⟩ := lattice_boxK Y hY _ hdio
  let f₀ (z : Point) : Point := (a * z.1 + b * z.2, c * z.1 + e * z.2)
  let f := f₀ ∘ kap zs d
  have hfi : Set.InjOn f (S : Set Point) := (LATOP_unimod_injective hmat).comp_injOn hinj
  have hbox : ∀ z ∈ S.image f, |z.1| ≤ (A : ℤ) ∧ |z.2| ≤ (B : ℤ) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h₁, h₂, h₃⟩ := hregion w hw
    exact hrect _ _ h₁ h₂ h₃
  have hfl : ∀ x ∈ S.image f, ∀ y ∈ S.image f, (p : ℤ) ∣ det x y := by
    intro x hx y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hfdet (u t : Point) : det (f₀ u) (f₀ t) = det u t := by
      unfold f₀ det
      dsimp only
      linear_combination (u.1 * t.2 - u.2 * t.1) * hmat
    have hdw := (mem_wgS (hS hw)).2.1
    have hdz := (mem_wgS (hS hz)).2.1
    have hdvd : (d : ℤ) ∣ det w z := dvd_det_of_primitive hv hdw hdz
    have heq : det (f w) (f z) * (d : ℤ) = - det w z := by
      change det (f₀ _) (f₀ _) * _ = _
      rw [hfdet, ← show (- det w z) / (d : ℤ) = det (kap zs d w) (kap zs d z) from
        hdet w hw z hz]
      exact Int.ediv_mul_cancel (dvd_neg.mpr hdvd)
    have hmod := congrArg (fun n : ℤ => (n : ZMod p)) heq
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hline w hw z hz)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_neg, hzero, neg_zero] at hmod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp hmod).resolve_right (fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)))
  have h := line_box_card (S.image f) hbox hfl
  rw [Finset.card_image_of_injOn hfi] at h
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have h₁ : (Y : ℝ) ^ ((1 : ℝ) / 2) ≤ (Y : ℝ) ^ ((4 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have h₂ : 1 ≤ (Y : ℝ) ^ ((4 : ℝ) / 5) := Real.one_le_rpow hy (by norm_num)
  have h₃ : (A : ℝ) * B / p ≤ 10 ^ 13 * (Y : ℝ) / p :=
    div_le_div_of_nonneg_right hAB (Nat.cast_nonneg _)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 10 ^ 13)
  have h₅ : 0 ≤ (Y : ℝ) / p := by positivity
  simp only [div_eq_mul_inv, mul_assoc] at h h₃ h₅ ⊢
  linarith only [h, hA, hB, h₃, h₄, h₅, h₂]

end

end KcThm26.CM.KSC

end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Ker.
Source SHA256 4618f940774631739afe9a54ca926f094a756e2a3c3c7c3a536bf122c450c149; Git blob e2f63904a6d180f0768280259b28f1a1808e5074.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-! H-C1, MinContrShift, kernels with the weight `h(a) conj(h(b))` of Proposition 6.1:
the transition kernel `Hrel` of ChowlaRelativeMomentContraction, its raw and major parts, and the
unlinked block kernel of KcTargetThm26BilinearV2/Minor/Contr/Base.lean (`unlinkKernel`). -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

def HK (hw : ℕ → ℂ) (ψ : ℝ → ℝ) (lev : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  hw a * star (hw b) * Hrel ψ lev Y u a b

def rawH (hw : ℕ → ℂ) (ψ : ℝ → ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  hw a * star (hw b) * rawKernel ψ Y u a b

def majH (hw : ℕ → ℂ) (ψ : ℝ → ℝ) (lev : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  hw a * star (hw b) * majorKernel ψ lev Y u a b

theorem HK_split (hw : ℕ → ℂ) (ψ : ℝ → ℝ) (lev : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) :
    HK hw ψ lev Y u a b = rawH hw ψ Y u a b - majH hw ψ lev Y u a b := by
  unfold HK rawH majH
  rw [kernel_split]
  ring

theorem rawH_symm (hw : ℕ → ℂ) {ψ : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = ψ u) (Y : ℕ) :
    ∀ u a b, rawH hw ψ Y (-u) b a = star (rawH hw ψ Y u a b) := by
  intro u a b
  unfold rawH
  rw [raw_symmetry hψ, star_mul', star_mul', star_star]
  ring

theorem majH_symm (hw : ℕ → ℂ) {ψ : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = ψ u) (Q : ℝ) (Y : ℕ) :
    ∀ u a b, majH hw ψ Q Y (-u) b a = star (majH hw ψ Q Y u a b) := by
  intro u a b
  unfold majH
  rw [major_symmetry hψ, star_mul', star_mul', star_star]
  ring

theorem norm_hw_mul {hw : ℕ → ℂ} (hh : ∀ a, ‖hw a‖ ≤ 1) (a b : ℕ) (z : ℂ) :
    ‖hw a * star (hw b) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_mul, norm_star]
  have h1 := hh a
  have h2 := hh b
  have h3 := norm_nonneg z
  calc ‖hw a‖ * ‖hw b‖ * ‖z‖ ≤ 1 * 1 * ‖z‖ := by gcongr
    _ = ‖z‖ := by ring

/-- The unlinked block kernel with the weight `h`. -/
def ukH (lam : ℕ → ℝ) (H : ℕ) (Jp : Finset ℕ) (Y d : ℕ) (η ψ : ℝ → ℝ) (lev : ℝ)
    (hw : ℕ → ℂ) (u u' : Point × ℕ) : ℂ :=
  if Nat.Coprime u.2 u'.2 then
    ((η (u'.2 / (Y : ℝ)) * η (u.2 / (Y : ℝ)) *
      Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ) *
      (hw u'.2 * star (hw u.2)) * Hrel ψ lev Y ((-det u.1 u'.1) / (d : ℤ)) u'.2 u.2
  else 0

end

end KcThm26.CM.KSC

end SourcePart003

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.P1.
Source SHA256 f85cd177336db21077ac2b3f685b632a8280cadb251c63cf8fbdab12a237e47c; Git blob c0e6338f313d3804a0eb20a59896ad3eb21d0af9.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart004

/-! H-C1, MinContrShift, part 1: forked from KcTargetThm26BilinearV2/Minor/Contr/P1.lean (itself
forked from ChowlaRelativeMomentContraction, MomentParams).  Changes: the position set `wbox` is
a field (any finite set of primitive vectors with `1 ≤ s τ ≤ 16`), the level is `Lv ^ A` with
`Lv = log x`, and every edge carries the weight `h(a) conj(h(b))`. -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

structure SMP where
  lam : ℕ → ℝ
  Jn : ℕ
  Rn : ℕ
  A : ℝ
  k : ℕ
  η : ℝ → ℝ
  ψ : ℝ → ℝ
  H : ℕ
  Jp : Finset ℕ
  M : ℕ
  N₀ : ℕ
  Y : ℕ
  D : ℕ
  s : ℝ
  t : ℝ
  r : ℝ
  Lv : ℝ
  hw : ℕ → ℂ
  wbox : Finset Point
  wprim : ∀ w ∈ wbox, Int.gcd w.1 w.2 = 1
  wtau : ∀ w ∈ wbox, 1 ≤ s * tau r w ∧ s * tau r w ≤ 16

namespace SMP

open Classical

variable (P : SMP)

def R : ℕ := P.Rn
def κ : ℝ := ((P.Jn + 1).factorial : ℝ) ^ P.k / VV P.lam P.H P.Jp ^ (P.Jn + 1)
def level : ℝ := P.Lv ^ P.A
def active : Finset ℕ := AY P.lam P.H P.Jp P.Y
def cset : Finset ℕ := (Finset.Icc 1 (8 * P.D * P.Y)).filter (IsProdCard P.lam P.H P.Jp (P.Jn + 1))
def divisors (c : ℕ) := c.divisors.filter (fun b => b ∈ P.active ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)
def cofactors (c : ℕ) := (P.divisors c).image (fun b => c / b)
def productsOn (I : Finset ℕ) := (Finset.Icc 1 P.H).filter (IsActiveProd P.lam P.H I)
def logScale (i : ℕ) := sc P.lam i

def exceptional (c : ℕ) (r : ℝ) (I : Finset ℕ) (i T : ℕ) : Prop :=
  ∃ d₁ ∈ P.cofactors c, ∃ d₂ ∈ P.cofactors c,
    ∃ Z₁ ∈ P.productsOn (I.erase i), ∃ Z₂ ∈ P.productsOn (I.erase i),
      d₁ * Z₁ ≠ d₂ * Z₂ ∧
      distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (T : ℝ) * r) <
        100 * Real.exp (-P.logScale i)

def good (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ P.divisors c, ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I ∈ P.Jp.powerset, ∀ hI : I.Nonempty,
    let i := I.max' hI
    ∑ T ∈ (P.productsOn (P.Jp \ I)).filter (P.exceptional c r I i),
      (1 : ℝ) / ((T : ℝ) * VV P.lam P.H (P.Jp \ I)) ≤ Real.exp (-(P.logScale i) / 4))

def states := (P.wbox ×ˢ P.cset).filter (fun u => P.good u.2 (rrel P.r u.1))
def primes := P.states.biUnion (fun u => u.2.primeFactors)

def allowed (u v : Vertex) : Prop :=
  let d := Nat.gcd u.2 v.2
  u.2 / d ∈ P.active ∧ v.2 / d ∈ P.active ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ det u.1 v.1

def edge (u v : Vertex) : ℂ :=
  let d := Nat.gcd u.2 v.2
  let b := u.2 / d
  let a := v.2 / d
  (((1 : ℝ) / (((P.Jn + 1 : ℝ) ^ P.k) * VV P.lam P.H P.Jp) * (P.D / (d : ℝ)) *
    P.η (a / (P.Y : ℝ)) * P.η (b / (P.Y : ℝ))) : ℂ) *
    P.hw a * star (P.hw b) * Hrel P.ψ P.level P.Y ((-det u.1 v.1) / (d : ℤ)) a b

def closedWalk {n : ℕ} (γ : Fin (n + 1) → Vertex) : Prop :=
  (γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧ ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)

def moment (n : ℕ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => P.states)).filter (fun γ =>
    (γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧
    (∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ),
      (P.κ : ℂ) * (∏ p ∈ pathPrimes γ, (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ)

local instance primeFact (q : P.primes) : Fact q.val.Prime := by
  obtain ⟨u, _, h⟩ := Finset.mem_biUnion.mp q.property
  exact ⟨Nat.prime_of_mem_primeFactors h⟩

def density {n : ℕ} (γ : Fin (n + 1) → Vertex) := liftDensity (fun i : P.primes => i.val) γ

theorem state_props {u : Vertex} (hu : u ∈ P.states) :
    Int.gcd u.1.1 u.1.2 = 1 ∧ u.2 ≠ 0 ∧ u.1 ∈ P.wbox ∧ u.2 ∈ P.cset ∧ P.good u.2 (rrel P.r u.1) := by
  obtain ⟨hbox, hg⟩ := Finset.mem_filter.mp hu
  obtain ⟨hw, hc⟩ := Finset.mem_product.mp hbox
  have hprim := P.wprim _ hw
  have hpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
  exact ⟨hprim, by omega, hw, hc, hg⟩

theorem moment_transfer (n : ℕ) :
    P.moment n =
      ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => P.states)).filter P.closedWalk,
        (P.κ : ℂ) * (P.density γ : ℂ) *
          ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) := by
  classical
  unfold moment
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hv (j) := P.state_props (Fintype.mem_piFinset.mp hγ j)
  have hcov (p : ℕ) (hp : p ∈ pathPrimes γ) : ∃ q : P.primes, q.val = p := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    exact ⟨⟨p, Finset.mem_biUnion.mpr ⟨γ j, Fintype.mem_piFinset.mp hγ j, hj⟩⟩, rfl⟩
  rw [density, path_density_eq_frozen _ Subtype.val_injective γ (fun j => (hv j).1)
    (fun j => (hv j).2.1) hcov]
  by_cases hc : P.closedWalk γ
  · obtain ⟨h₀, hn, he⟩ := hc
    by_cases ha : agreeLines γ <;> simp [closedWalk, h₀, hn, he, ha, Complex.ofReal_prod]
  · have h : ¬ ((γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧
        (∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ) :=
      fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right h, ite_eq_right hc]

end SMP

end

end KcThm26.CM.KSC

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM


namespace SMP

open Classical

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev Memory := (q : P.primes) → Option (Option (ZMod q.val))

def vacuum : P.Memory := fun _ => none

def flag (u : Vertex) := primeFlags (fun q : P.primes => q.val) u.1 u.2

def lineTransition (u : Vertex) (z : P.Memory) (v : Vertex) (t : P.Memory) : ℝ :=
  ∏ q, lineStep (P.flag u q) (z q) (P.flag v q) (t q)

def initialWeight (u : Vertex) : ℝ := ∏ q, activeWeight (P.flag u q)

def endWeight (t : P.Memory) : ℝ := ∏ q, if t q = none then 1 else 0

def projectedEdge (u v : Vertex) := if P.allowed u v then P.edge u v else 0

def positionIndicator (u : Vertex) : ℂ := if u.1 = (1, 0) then 1 else 0

def transfer (u : Vertex) (z : P.Memory) (v : Vertex) (t : P.Memory) : ℂ :=
  P.projectedEdge u v * (P.lineTransition u z v t : ℂ)

def startWeight (u : Vertex) : ℂ := (P.κ : ℂ) * (P.initialWeight u : ℂ) * positionIndicator u

def finishWeight (u : Vertex) (t : P.Memory) : ℂ := positionIndicator u * (P.endWeight t : ℂ)

theorem endWeight_indicator (t : P.Memory) : P.endWeight t = if t = P.vacuum then 1 else 0 := by
  unfold endWeight
  rw [Fintype.prod_ite_zero]
  by_cases he : t = P.vacuum
  · subst t
    simp [vacuum]
  · have hn : ¬∀ q, t q = none := fun h => he (funext h)
    rw [ite_eq_right hn, ite_eq_right he]

theorem transfer_on_path {n : ℕ} (γ : Fin (n + 1) → Vertex) :
    P.startWeight (γ 0) * propagate P.transfer (P.finishWeight (γ (Fin.last n)))
      (List.ofFn (fun j : Fin n => γ j.succ)) (γ 0) P.vacuum =
      if P.closedWalk γ then (P.κ : ℂ) * (P.density γ : ℂ) *
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) else 0 := by
  let xs := List.ofFn (fun j : Fin n => γ j.succ)
  have hL : P.density γ = P.initialWeight (γ 0) *
      propagate P.lineTransition P.endWeight xs (γ 0) P.vacuum := by
    unfold density liftDensity
    change _ * propagate _ _ _ _ _ = _ * _
    congr 1
    have he : List.ofFn (fun j : Fin n => P.flag (γ j.succ)) = xs.map P.flag := by
      rw [List.map_ofFn]
      rfl
    change propagate _ _ (List.ofFn fun j : Fin n => P.flag (γ j.succ)) (P.flag (γ 0)) P.vacuum = _
    rw [he]
    exact propagate_map P.flag _ _ xs (γ 0) P.vacuum
  have he : (∏ j : Fin n, P.projectedEdge (γ j.castSucc) (γ j.succ)) =
      if ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ) then
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) else 0 := by
        by_cases h : ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)
        · rw [ite_eq_left h]
          exact Finset.prod_congr rfl fun j _ => ite_eq_left (h j)
        · rw [ite_eq_right h]
          obtain ⟨j, hj⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  change P.startWeight (γ 0) * propagate
    (fun u z v t => P.projectedEdge u v * (P.lineTransition u z v t : ℂ))
    (fun t => positionIndicator (γ (Fin.last n)) * (P.endWeight t : ℂ))
    (List.ofFn fun j : Fin n => γ j.succ) (γ 0) P.vacuum = _
  rw [propagate_boundary_scalar, propagate_scalar, edgeProduct_fin, he]
  have hcast := propagate_hom Complex.ofRealHom P.lineTransition P.endWeight xs (γ 0) P.vacuum
  change ((propagate P.lineTransition P.endWeight xs (γ 0) P.vacuum : ℝ) : ℂ) =
    propagate (fun u z v t => (P.lineTransition u z v t : ℂ)) (fun t => (P.endWeight t : ℂ))
      (List.ofFn fun j : Fin n => γ j.succ) (γ 0) P.vacuum at hcast
  rw [← hcast, hL]
  simp only [startWeight, closedWalk, positionIndicator, Complex.ofReal_mul]
  by_cases h₀ : (γ 0).1 = (1, 0) <;> by_cases hn : (γ (Fin.last n)).1 = (1, 0) <;>
    by_cases ha : ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ) <;>
    simp [h₀, hn, ha]
  ring

theorem matrix_moment (n : ℕ) :
    P.moment n = ∑ x : P.states, P.startWeight x *
      kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t)
        (fun u t => P.finishWeight u.val t) n x P.vacuum := by
  rw [P.moment_transfer, Finset.sum_filter]
  simp_rw [← P.transfer_on_path]
  rw [sum_subtype_paths]
  let K := fun (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) => P.transfer u.val z v.val t
  let b := fun (u : P.states) t => P.finishWeight u.val t
  let a := fun (u : P.states) => P.startWeight u.val
  convert (sum_walk_operator K a b n P.vacuum) using 1
  apply Finset.sum_congr rfl
  intro γ _
  apply congrArg (P.startWeight (γ 0).val * ·)
  have he : List.ofFn (fun j : Fin n => (γ j.succ).val) =
      (List.ofFn (fun j : Fin n => γ j.succ)).map Subtype.val := by
    rw [List.map_ofFn]
    rfl
  rw [he]
  exact propagate_map Subtype.val P.transfer _ _ _ _

theorem active_card {H k a : ℕ} {lam : ℕ → ℝ} {Jp : Finset ℕ} (hH : 4 ≤ H)
    (hJ : Jp.card = k) (ha : IsActiveProd lam H Jp a) : a.primeFactors.card = k := by
  obtain ⟨f, hf, rfl⟩ := ha
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro i hi j hj h
    by_contra hne
    have hpi := (hf i hi).2.2
    rw [h] at hpi
    exact ADPARAMS_inInt_disjoint hH hne hpi (hf j hj).2.2
  rw [(ADPARAMS_sqfree_prod _ _ (fun j hj => (hf j hj).1) hinj).2.1,
    Finset.card_image_of_injOn hinj, hJ]

def support (z : P.Memory) := Finset.univ.filter (fun q => z q ≠ none)

theorem support_vacuum : P.support P.vacuum = ∅ := by simp [support, vacuum]

theorem support_step {u v : Vertex} {z t : P.Memory} (hH : 4 ≤ P.H)
    (hJ : P.Jp.card = P.k) (hu : u ∈ P.states)
    (h : P.transfer u z v t ≠ 0) : (P.support t).card ≤ (P.support z).card + P.k := by
  classical
  have hloc : P.lineTransition u z v t ≠ 0 := by
    intro he
    apply h
    simp [transfer, he]
  have hA : P.allowed u v := by
    by_contra h'
    apply h
    simp [transfer, projectedEdge, h']
  let d := Nat.gcd u.2 v.2
  let b := u.2 / d
  have hbc : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b ∈ P.active := hA.1
  have hbn : b ≠ 0 := fun he => (P.state_props hu).2.1 (by simpa [he] using hbc.symm)
  have hcard : b.primeFactors.card = P.k :=
    active_card hH hJ (Finset.mem_filter.mp hb).2
  have hm : Set.MapsTo (fun q : P.primes => q.val)
      (P.support t \ P.support z : Finset _) (b.primeFactors : Set ℕ) := by
    intro q hq
    obtain ⟨ht, hz⟩ := Finset.mem_sdiff.mp hq
    have ht' : t q ≠ none := (Finset.mem_filter.mp ht).2
    have hz' : z q = none := by simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] using hz
    have hq' := Finset.prod_ne_zero_iff.mp hloc q (Finset.mem_univ _)
    change lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 at hq'
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp ht'
    rw [hz', hl] at hq'
    by_cases huq : q.val ∣ u.2 <;> by_cases hvq : q.val ∣ v.2
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
    · have hd : ¬ q.val ∣ d := fun hh => hvq (hh.trans (Nat.gcd_dvd_right _ _))
      have hup : q.val ∣ b * d := hbc ▸ huq
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, ((P.primeFact q).out.dvd_mul.mp hup).resolve_right hd, hbn⟩
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
  have hh := Finset.card_le_card_of_injOn _ hm Subtype.val_injective.injOn
  rw [hcard] at hh
  calc (P.support t).card ≤ ((P.support t \ P.support z) ∪ P.support z).card := by
         apply Finset.card_le_card
         intro q hq
         by_cases hq' : q ∈ P.support z
         · exact Finset.mem_union_right _ hq'
         · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hq'⟩)
    _ ≤ _ := by have := Finset.card_union_le (P.support t \ P.support z) (P.support z); omega

def restricted (m : ℕ) (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) : ℂ :=
  if (P.support z).card ≤ m ∧ (P.support t).card ≤ m then P.transfer u.val z v.val t else 0

theorem restrict_iter (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (m n : ℕ) (u : P.states)
    (z : P.Memory) (b : P.states → P.Memory → ℂ) (hn : (P.support z).card + P.k * n ≤ m) :
    kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t) b n u z =
      kernelIter (P.restricted m) b n u z := by
  exact restrict_kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t)
    (fun z => (P.support z).card) P.k (fun u _ _ _ he => P.support_step hH hJ u.property he)
    b m n u z hn

theorem bounded_matrix_moment (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (n : ℕ) :
    P.moment n = ∑ x : P.states, P.startWeight x *
      kernelIter (P.restricted (P.k * n)) (fun u t => P.finishWeight u.val t) n x P.vacuum := by
  rw [P.matrix_moment]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [P.restrict_iter hH hJ (P.k * n) n x P.vacuum _ (by simp [P.support_vacuum])]

end SMP

end

end KcThm26.CM.KSC

namespace KcThm26.CM.KSC

noncomputable section


end

end KcThm26.CM.KSC

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM

namespace SMP

open Classical

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev Space := ↥P.states × P.Memory

def weight (x : P.Space) : ℝ := P.κ * ∏ q, lineMass (P.flag x.1.val q) (x.2 q)

def boundary (x : P.Space) : ℂ := P.finishWeight x.1.val x.2

def matrix (m : ℕ) (x y : P.Space) : ℂ := P.restricted m x.1 x.2 y.1 y.2

theorem weight_nonneg (x : P.Space) : 0 ≤ P.weight x := by
  have hv : 0 ≤ VV P.lam P.H P.Jp := Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  apply mul_nonneg
  · dsimp only [κ]
    positivity
  · exact Finset.prod_nonneg (fun _ _ => by unfold lineMass atom; split <;> positivity)

theorem vacuum_weight (u : P.states) :
    P.weight (u, P.vacuum) = P.κ * P.initialWeight u.val := by
  unfold weight initialWeight
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  simp [lineMass, vacuum, activeWeight]

theorem boundary_eq (u : P.states) (z : P.Memory) :
    P.boundary (u, z) = if u.val.1 = (1, 0) ∧ z = P.vacuum then 1 else 0 := by
  simp only [boundary, finishWeight, positionIndicator, endWeight_indicator]
  split_ifs <;> simp_all

theorem initialWeight_eq (u : P.states) :
    P.initialWeight u.val = ∏ p ∈ u.val.2.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by
  let T := Finset.univ.filter (fun q : P.primes => q.val ∣ u.val.2)
  have he : T.image Subtype.val = u.val.2.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, (Finset.mem_filter.mp hq).2, (P.state_props u.property).2.1⟩
    · intro hp
      have hq : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨u.val, u.property, hp⟩
      exact Finset.mem_image.mpr ⟨⟨p, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.dvd_of_mem_primeFactors hp⟩, rfl⟩
  rw [← he, Finset.prod_image Subtype.val_injective.injOn, Finset.prod_filter]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h : q.val ∣ u.val.2 <;> simp [flag, primeFlags, h, activeWeight, prime_line_mass]

theorem boundary_energy (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hv : 0 < VV P.lam P.H P.Jp) :
    energy P.weight P.boundary ≤ 1 := by
  let T := Finset.univ.filter (fun u : P.states => u.val.1 = (1, 0))
  let g := fun c : ℕ => P.κ * ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
  have hroot : energy P.weight P.boundary = ∑ u ∈ T, g u.val.2 := by
    unfold energy
    rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single P.vacuum]
    · rw [P.vacuum_weight, P.initialWeight_eq, P.boundary_eq]
      change P.κ * _ * _ = if u.val.1 = (1, 0) then P.κ * _ else 0
      by_cases h : u.val.1 = (1, 0) <;> simp [h]
    · intro z _ hz
      rw [P.boundary_eq, ite_eq_right (fun hh => hz hh.2)]
      simp
    · simp
  have hinj : Set.InjOn (fun u : P.states => u.val.2) (T : Set _) := by
    intro u hu v hv he
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) he
  have hsub : T.image (fun u : P.states => u.val.2) ⊆ P.cset := by
    intro c hc
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
    exact (P.state_props u.property).2.2.2.1
  have hgn (c : ℕ) : 0 ≤ g c := by
    unfold g κ
    positivity
  rw [hroot, ← Finset.sum_image hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => hgn c)).trans
    (initial_mass_le_one hH hJ hv)

theorem moment_pairing (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (n : ℕ) :
    P.moment n = pairing P.weight P.boundary ((matVec (P.matrix (P.k * n)))^[n] P.boundary) := by
  rw [P.bounded_matrix_moment hH hJ, pairing, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single P.vacuum]
  · rw [P.vacuum_weight, P.boundary_eq, kernelIter_eq_matVec]
    change (P.κ : ℂ) * (P.initialWeight u.val : ℂ) * positionIndicator u.val * _ = _
    let v := (matVec (P.matrix (P.k * n)))^[n] P.boundary (u, P.vacuum)
    change (P.κ : ℂ) * (P.initialWeight u.val : ℂ) * positionIndicator u.val * v =
      ((P.κ * P.initialWeight u.val : ℝ) : ℂ) *
        (star (if u.val.1 = (1, 0) ∧ P.vacuum = P.vacuum then (1 : ℂ) else 0) * v)
    by_cases h : u.val.1 = (1, 0) <;> simp [positionIndicator, h]
  · intro z _ hz
    simp [P.boundary_eq, hz]
  · simp

theorem moment_bound_of_contraction (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hv : 0 < VV P.lam P.H P.Jp) (E : ℝ) (n : ℕ) (hL : 1 ≤ P.Lv)
    (h : weightedBound P.weight (P.matrix (P.k * n)) (P.Lv ^ (-E))) :
    ‖P.moment n‖ ≤ P.Lv ^ (-(n : ℝ) * E) := by
  have hpos : 0 < P.Lv := lt_of_lt_of_le zero_lt_one hL
  rw [P.moment_pairing hH hJ]
  have hB := (pairing_iterate_bound (P.weight_nonneg) (Real.rpow_pos_of_pos hpos _).le h P.boundary n).trans
    (mul_le_mul_of_nonneg_left (P.boundary_energy hH hJ hv) (pow_nonneg (Real.rpow_pos_of_pos hpos _).le n))
  rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, show -E * (n : ℝ) = -(n : ℝ) * E by ring] at hB
  exact hB

end SMP

end

end KcThm26.CM.KSC

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

def factors (lam : ℕ → ℝ) (H : ℕ) (I : Finset ℕ) (a : ℕ) : ℕ → ℕ :=
  if h : IsActiveProd lam H I a then h.choose else fun _ => 1

theorem factors_spec {lam : ℕ → ℝ} {H a : ℕ} {I : Finset ℕ} (h : IsActiveProd lam H I a) :
    (∀ i ∈ I, inIntP lam H i (factors lam H I a i)) ∧ a = ∏ i ∈ I, factors lam H I a i := by
  simpa only [factors, dite_eq_left h] using h.choose_spec

theorem factor_dvd {lam : ℕ → ℝ} {H a i : ℕ} {I : Finset ℕ} (ha : IsActiveProd lam H I a)
    (hi : i ∈ I) : factors lam H I a i ∣ a := by
  calc factors lam H I a i ∣ ∏ j ∈ I, factors lam H I a j := Finset.dvd_prod_of_mem _ hi
    _ = a := (factors_spec ha).2.symm

theorem factors_inj {lam : ℕ → ℝ} {H a : ℕ} {I : Finset ℕ} (hH : 4 ≤ H) (ha : IsActiveProd lam H I a) :
    Set.InjOn (factors lam H I a) (I : Set ℕ) := by
  intro i hi j hj hh
  by_contra hne
  have h := ((factors_spec ha).1 i hi).2.2
  rw [hh] at h
  exact ADPARAMS_inInt_disjoint hH hne h ((factors_spec ha).1 j hj).2.2

theorem factors_image {lam : ℕ → ℝ} {H a : ℕ} {I : Finset ℕ} (hH : 4 ≤ H) (ha : IsActiveProd lam H I a) :
    a.primeFactors = I.image (factors lam H I a) := by
  calc a.primeFactors = (∏ j ∈ I, factors lam H I a j).primeFactors := congrArg Nat.primeFactors (factors_spec ha).2
    _ = _ := (ADPARAMS_sqfree_prod _ _ (fun i hi => ((factors_spec ha).1 i hi).1) (factors_inj hH ha)).2.1

theorem prodcard_quotient {H c b m : ℕ} {lam : ℕ → ℝ} {I : Finset ℕ} (hH : 4 ≤ H)
    (hc : IsProdCard lam H I (m + 1) c) (hb : IsActiveProd lam H I b) (hbc : b ∣ c) :
    IsProdCard lam H I m (c / b) ∧ Nat.Coprime b (c / b) := by
  obtain ⟨hsq, hmem, hprod⟩ := prodcard_members hH hc
  let f := factors lam H I b
  have hf := factors_spec hb
  let S := members lam H c
  have hfm (i : ℕ) (hi : i ∈ I) : f i ∈ S i := by
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(hf.1 i hi).1, (factor_dvd hb hi).trans hbc, hsq.ne_zero⟩, hf.1 i hi⟩
  have he : b * (∏ i ∈ I, ∏ p ∈ (S i).erase (f i), p) = c := by
    conv_lhs => lhs; rw [hf.2]
    rw [← Finset.prod_mul_distrib, hprod]
    exact Finset.prod_congr rfl (fun i hi => Finset.mul_prod_erase (S i) id (hfm i hi))
  have hbpos : 0 < b := by
    calc 0 < ∏ i ∈ I, f i := Finset.prod_pos (fun i hi => (hf.1 i hi).1.pos)
      _ = b := hf.2.symm
  have hmul := Nat.mul_div_cancel' hbc
  refine ⟨⟨fun i => (S i).erase (f i), fun i hi => ?_, ?_⟩, ?_⟩
  · obtain ⟨hs, hcard⟩ := Finset.mem_powersetCard.mp (hmem i hi)
    refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hs, ?_⟩
    rw [Finset.card_erase_of_mem (hfm i hi), show (S i).card = m + 1 from hcard]
    omega
  · apply Nat.eq_of_mul_eq_mul_left hbpos
    exact hmul.trans he.symm
  · rw [← hmul] at hsq
    exact (Nat.squarefree_mul_iff.mp hsq).1

namespace SMP

variable (P : SMP)

theorem product_mass (I : Finset ℕ) :
    ∑ T ∈ P.productsOn I, (1 : ℝ) / T ≤ VV P.lam P.H I := by
  let f := factors P.lam P.H I
  let F (T : ℕ) (j : ℕ) (_ : j ∈ I) := f T j
  let S := I.pi (fun j => Pj P.lam P.H j)
  let w := fun g : (j : ℕ) → j ∈ I → ℕ => ∏ j : I, (1 : ℝ) / g j.val j.property
  have hm {T} (h : T ∈ P.productsOn I) : IsActiveProd P.lam P.H I T := (Finset.mem_filter.mp h).2
  have hi : Set.InjOn F (P.productsOn I : Set ℕ) := by
    intro T h U h' he
    exact ((factors_spec (hm h)).2.trans (Finset.prod_congr rfl
      (fun j hj => congrFun (congrFun he j) hj))).trans (factors_spec (hm h')).2.symm
  have hsub : (P.productsOn I).image F ⊆ S := by
    intro g hg
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hTlo, hThi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hT).1
    refine Finset.mem_pi.mpr fun j hj => ?_
    have h := (factors_spec (hm hT)).1 j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1.one_le,
      (Nat.le_of_dvd (by omega) (factor_dvd (hm hT) hj)).trans hThi⟩, h⟩
  calc ∑ T ∈ P.productsOn I, (1 : ℝ) / T = ∑ T ∈ P.productsOn I, w (F T) := by
         refine Finset.sum_congr rfl fun T hT => ?_
         simp only [w, F, f, one_div, Finset.prod_inv_distrib]
         apply congrArg (fun x : ℝ => x⁻¹)
         have hf : T = ∏ j : I, factors P.lam P.H I T j.val := by
           rw [Finset.prod_coe_sort I (factors P.lam P.H I T)]
           exact (factors_spec (hm hT)).2
         exact_mod_cast hf
    _ = ∑ g ∈ (P.productsOn I).image F, w g := (Finset.sum_image hi).symm
    _ ≤ ∑ g ∈ S, w g := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold w; positivity)
    _ = VV P.lam P.H I := by
      unfold S w VV Vj
      rw [Finset.prod_sum]
      apply Finset.sum_congr rfl
      intro g _
      rfl

theorem normalized_product_mass (I : Finset ℕ) (hv : 0 < VV P.lam P.H I) :
    ∑ T ∈ P.productsOn I, (1 : ℝ) / ((T : ℝ) * VV P.lam P.H I) ≤ 1 := by
  simp only [div_mul_eq_div_div, ← Finset.sum_div]
  exact (div_le_one hv).mpr (P.product_mass I)

theorem admissible_divisor {u v : Vertex} (hu : u ∈ P.states) (ha : P.allowed u v) :
    let d := u.2.gcd v.2
    u.2 / d ∈ P.divisors u.2 ∧ d ∈ P.cofactors u.2 := by
  let d := u.2.gcd v.2
  let b := u.2 / d
  have hd : d ∣ u.2 := Nat.gcd_dvd_left _ _
  have hb : b ∣ u.2 := Nat.div_dvd_of_dvd hd
  have h := (P.state_props hu).2.1
  have he : u.2 / b = d := Nat.div_div_self hd h
  have hh : b ∈ P.divisors u.2 := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hb, h⟩, ha.1, he ▸ ha.2.2.1, he ▸ ha.2.2.2.1⟩
  exact ⟨hh, Finset.mem_image.mpr ⟨b, hh, he⟩⟩

theorem allowed_symm {u v : Vertex} (ha : P.allowed u v) : P.allowed v u := by
  unfold allowed at ha ⊢
  rw [Nat.gcd_comm]
  refine ⟨ha.2.1, ha.1, ha.2.2.1, ha.2.2.2.1, ?_⟩
  rw [show det v.1 u.1 = -det u.1 v.1 by unfold det; ring]
  exact dvd_neg.mpr ha.2.2.2.2

theorem state_good_block {u : Vertex} (hu : u ∈ P.states) {b : ℕ} (hb : b ∈ P.divisors u.2)
    {v : Point} (hdv : ((u.2 / b : ℕ) : ℤ) ∣ det u.1 v) :
    u.1 ∈ wgS P.wbox P.Y (u.2 / b) P.r v := by
  obtain ⟨_, _, hw, _, hgood⟩ := P.state_props hu
  exact Finset.mem_filter.mpr ⟨hw, hdv, hgood.1 b hb⟩

end SMP

end

end KcThm26.CM.KSC

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM


namespace SMP

open Classical

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def exits (u v : Vertex) := Finset.univ.filter (fun q : P.primes => q.val ∣ u.2 ∧ ¬q.val ∣ v.2)

def births (u : Vertex) (z : P.Memory) (v : Vertex) :=
  Finset.univ.filter (fun q : P.primes => ¬q.val ∣ u.2 ∧ q.val ∣ v.2 ∧ z q = none)

def returns (u : Vertex) (z : P.Memory) (v : Vertex) :=
  Finset.univ.filter (fun q : P.primes => ¬q.val ∣ u.2 ∧ q.val ∣ v.2 ∧ z q ≠ none)

theorem sum_lineTransition (u : Vertex) (z : P.Memory) (v : Vertex) :
    ∑ t, |P.lineTransition u z v t| = ∏ q, lineRow (P.flag u q) (z q) (P.flag v q) := by
  unfold lineTransition lineRow
  simp_rw [Finset.abs_prod]
  exact (Fintype.prod_sum (fun (q : P.primes) (t : Option (Option (ZMod q.val))) =>
    |lineStep (P.flag u q) (z q) (P.flag v q) t|)).symm

theorem lineRow_bound (u : Vertex) (z : P.Memory) (v : Vertex) :
    ∑ t, |P.lineTransition u z v t| ≤ (3 : ℝ) ^ (P.exits u v).card *
      ∏ q ∈ P.births u z v, (1 : ℝ) / ((q.val : ℝ) + 1) := by
  rw [P.sum_lineTransition]
  refine (Finset.prod_le_prod₀ (fun q _ => lineRow_nonneg _ _ _) (fun q _ => lineRow_bounded (P.flag u q) (z q) (P.flag v q))).trans_eq ?_
  rw [Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · rw [← Finset.prod_const, exits, Finset.prod_filter]
    exact Finset.prod_congr rfl (fun q _ => by
      by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2 <;> simp [flag, primeFlags, hu, hv])
  · rw [births, Finset.prod_filter]
    exact Finset.prod_congr rfl (fun q _ => by
      by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2 <;> simp [flag, primeFlags, hu, hv, prime_line_mass])

theorem exits_card_le {u v : Vertex} (hu : u ∈ P.states) (ha : P.allowed u v)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) : (P.exits u v).card ≤ P.k := by
  let d := u.2.gcd v.2
  let b := u.2 / d
  have he : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b ∈ P.active := ha.1
  have hbn : b ≠ 0 := fun h => (P.state_props hu).2.1 (by simpa [h] using he.symm)
  have hcard := active_card hH hJ (Finset.mem_filter.mp hb).2
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun q : P.primes => q.val) _ Subtype.val_injective.injOn
  intro q hq
  obtain ⟨hp, hn⟩ := (Finset.mem_filter.mp hq).2
  have hd : ¬q.val ∣ d := fun hh => hn (hh.trans (Nat.gcd_dvd_right _ _))
  have hh : q.val ∣ b * d := he ▸ hp
  exact Nat.mem_primeFactors.mpr ⟨Fact.out, ((P.primeFact q).out.dvd_mul.mp hh).resolve_right hd, hbn⟩

theorem positive_return_of_change {u v : Vertex} {z t : P.Memory}
    (hz : z ≠ t) (h : P.lineTransition u z v t ≠ 0) :
    (P.returns u z v).Nonempty ∨ (P.returns v t u).Nonempty := by
  have hne : ∃ q, z q ≠ t q := by
    by_contra! hg
    exact hz (funext hg)
  obtain ⟨q, hq⟩ := hne
  have hq' := Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ _)
  change lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 at hq'
  by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2
  · cases h₁ : z q <;> cases h₂ : t q <;> simp [flag, primeFlags, hu, hv, h₁, h₂, lineStep] at hq hq'
  · right
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu, ?_⟩⟩
    intro ht
    cases h₁ : z q <;> simp [flag, primeFlags, hu, hv, h₁, ht, lineStep] at hq hq'
  · left
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, ?_⟩⟩
    intro hz'
    cases h₁ : t q <;> simp [flag, primeFlags, hu, hv, h₁, hz', lineStep] at hq hq'
  · simp [flag, primeFlags, hu, hv, lineStep, hq] at hq'

end SMP

end

end KcThm26.CM.KSC

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

namespace SMP

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def divisor (u v : Vertex) := u.2.gcd v.2
def incoming (u v : Vertex) := v.2 / divisor u v
def departing (u v : Vertex) := u.2 / divisor u v

def atPrime (z : P.Memory) (p : ℕ) : Option (Option (ZMod p)) :=
  if h : p ∈ P.primes then z ⟨p, h⟩ else none

def incomingFactor (u v : Vertex) : ℕ → ℕ := factors P.lam P.H P.Jp (incoming u v)

def returnIndices (u : Vertex) (z : P.Memory) (v : Vertex) : Finset ℕ :=
  P.Jp.filter (fun i => P.atPrime z (P.incomingFactor u v i) ≠ none)

def partProd (u v : Vertex) (I : Finset ℕ) := ∏ i ∈ I, P.incomingFactor u v i

theorem allowed_arithmetic {u v : Vertex} (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (hv : v ∈ P.states) (ha : P.allowed u v) :
    IsActiveProd P.lam P.H P.Jp (incoming u v) ∧
      IsProdCard P.lam P.H P.Jp (P.Jn) (divisor u v) ∧
      Nat.Coprime (incoming u v) u.2 ∧
      v.2 = incoming u v * divisor u v ∧ u.2 = departing u v * divisor u v := by
  let d := divisor u v
  let a := incoming u v
  let b := departing u v
  have hd₁ : d ∣ u.2 := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ v.2 := Nat.gcd_dvd_right _ _
  have hb : b ∈ P.active := ha.1
  have ha' : a ∈ P.active := ha.2.1
  have hac := (Finset.mem_filter.mp ha').2
  have hbmul : b * d = u.2 := Nat.div_mul_cancel hd₁
  have hamul : a * d = v.2 := Nat.div_mul_cancel hd₂
  have hp := (P.state_props hv).2.1
  have hpos : 0 < u.2.gcd v.2 := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (P.state_props hu).2.1)
  have hcop : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hpos).symm
  have h := prodcard_quotient hH (Finset.mem_filter.mp (P.state_props hv).2.2.2.1).2 hac
    (Nat.div_dvd_of_dvd hd₂)
  change IsProdCard P.lam P.H P.Jp (P.Jn) (v.2 / a) ∧ Nat.Coprime a (v.2 / a) at h
  rw [show v.2 / a = d from Nat.div_div_self hd₂ hp] at h
  refine ⟨hac, h.1, ?_, hamul.symm, hbmul.symm⟩
  rw [← hbmul]
  exact Nat.coprime_mul_iff_right.mpr ⟨hcop, h.2⟩

theorem part_mem {u v : Vertex} (ha : P.allowed u v) (hYH : 4 * P.Y ≤ P.H)
    {I : Finset ℕ} (hI : I ⊆ P.Jp) : P.partProd u v I ∈ P.productsOn I := by
  let a := incoming u v
  have ha' : a ∈ P.active := ha.2.1
  obtain ⟨hIcc, h⟩ := Finset.mem_filter.mp ha'
  have hf := (factors_spec h).1
  have he := (factors_spec h).2
  have hd : P.partProd u v I ∣ a := by
    calc P.partProd u v I ∣ ∏ i ∈ P.Jp, P.incomingFactor u v i :=
           Finset.prod_dvd_prod_of_subset _ _ _ hI
      _ = a := he.symm
  have hap : 0 < a := by
    calc 0 < ∏ j ∈ P.Jp, P.incomingFactor u v j := Finset.prod_pos (fun j hj => (hf j hj).1.pos)
      _ = a := he.symm
  have hTpos : 0 < P.partProd u v I :=
    Finset.prod_pos (fun i hi => (hf i (hI hi)).1.pos)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hTpos, (Nat.le_of_dvd hap hd).trans
    ((Finset.mem_Icc.mp hIcc).2.trans hYH)⟩, P.incomingFactor u v, fun i hi => hf i (hI hi), rfl⟩

theorem split_product {u v : Vertex} (ha : P.allowed u v) {I : Finset ℕ}
    (hI : I ⊆ P.Jp) {i : ℕ} (hi : i ∈ I) :
    v.2 = P.incomingFactor u v i * (divisor u v * P.partProd u v (I.erase i) *
      P.partProd u v (P.Jp \ I)) := by
  have h : IsActiveProd P.lam P.H P.Jp (incoming u v) := (Finset.mem_filter.mp ha.2.1).2
  have he := (factors_spec h).2
  have hd : incoming u v * divisor u v = v.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  rw [← hd]
  conv_lhs => lhs; rw [he]
  change (∏ j ∈ P.Jp, P.incomingFactor u v j) * _ = _
  rw [← Finset.prod_sdiff hI, ← Finset.mul_prod_erase I (P.incomingFactor u v) hi]
  unfold partProd
  ring

def rawDet (u v : Vertex) := det u.1 v.1 = (v.2 : ℤ) - u.2

theorem good_return_fiber {u : Vertex} {z : P.Memory} (hH : 4 ≤ P.H) (hYH : 4 * P.Y ≤ P.H)
    (hu : u ∈ P.states) (hs : 0 < P.s) {I : Finset ℕ} {i p T : ℕ} [Fact p.Prime]
    (hi : i ∈ I) (hI : I ⊆ P.Jp) (hp : 16 ≤ p) (hbad : ¬P.exceptional u.2 (rrel P.r u.1) I i T)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ P.allowed u v ∧ rawDet u v ∧
      P.incomingFactor u v i = p ∧ P.partProd u v (P.Jp \ I) = T ∧
      P.atPrime z p = some (line p v.1)) : S.card ≤ 1 := by
  obtain he | ⟨v₀, hv₀⟩ := S.eq_empty_or_nonempty
  · simp [he]
  have h₀ := hS v₀ hv₀
  have ha₀ := P.allowed_arithmetic hH hu h₀.1 h₀.2.1
  have hact := (factors_spec ha₀.1).1 i (hI hi)
  have hpd := factor_dvd ha₀.1 (hI hi)
  change inIntP P.lam P.H i (P.incomingFactor u v₀ i) at hact
  change P.incomingFactor u v₀ i ∣ incoming u v₀ at hpd
  rw [h₀.2.2.2.1] at hact hpd
  have hpc : ¬p ∣ u.2 := fun h => hact.1.not_dvd_one (ha₀.2.2.1 ▸ Nat.dvd_gcd hpd h)
  have hbox {u : Vertex} (hu : u ∈ P.states) : P.s * tau P.r u.1 ∈ Set.Icc (1 : ℝ) 16 :=
    ⟨(P.wtau _ (P.state_props hu).2.2.1).1, (P.wtau _ (P.state_props hu).2.2.1).2⟩
  apply raw_target_fiber_card (p := p) (c := u.2) (Tf := T) hs (P.state_props hu).1 (hbox hu)
    hpc hact.2.2.1 hp S (divisor u) (fun v => P.partProd u v (I.erase i))
  · intro v hv
    obtain ⟨hvs, ha, hr, hf, ht, _⟩ := hS v hv
    have hh := P.split_product ha hI hi
    rw [hf, ht] at hh
    exact ⟨hbox hvs, hh, hr⟩
  · intro v hv v' hv'
    have hv'₁ := hS v hv
    have hv'₂ := hS v' hv'
    apply (line_eq_iff (P.state_props hv'₁.1).1 (P.state_props hv'₂.1).1).mp
    exact Option.some.inj (hv'₁.2.2.2.2.2.symm.trans hv'₂.2.2.2.2.2)
  · intro v hv v' hv' hn
    apply le_of_not_gt
    intro he
    have h₁ := (hS v hv).2.1
    have h₂ := (hS v' hv').2.1
    exact hbad ⟨_, (P.admissible_divisor hu h₁).2, _, (P.admissible_divisor hu h₂).2,
      _, P.part_mem h₁ hYH ((Finset.erase_subset _ _).trans hI),
      _, P.part_mem h₂ hYH ((Finset.erase_subset _ _).trans hI), hn, he⟩

theorem births_mass_le {u v : Vertex} (z : P.Memory) (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (hv : v ∈ P.states) (ha : P.allowed u v) :
    (∏ q ∈ P.births u z v, (1 : ℝ) / ((q.val : ℝ) + 1)) ≤
      1 / (P.partProd u v (P.Jp \ P.returnIndices u z v) : ℝ) := by
  let I := P.Jp \ P.returnIndices u z v
  let f := P.incomingFactor u v
  let a := incoming u v
  have hh := P.allowed_arithmetic hH hu hv ha
  have hf := factors_spec hh.1
  have he : (P.births u z v).image Subtype.val = I.image f := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨huq, hvq, hz⟩ := (Finset.mem_filter.mp hq).2
      have hpd : ¬q.val ∣ divisor u v := fun hm => huq (hm.trans (Nat.gcd_dvd_left _ _))
      rw [hh.2.2.2.1] at hvq
      have hqa : q.val ∣ a := ((P.primeFact q).out.dvd_mul.mp hvq).resolve_right hpd
      have han : a ≠ 0 := fun h => (P.state_props hv).2.1 (by simpa [show incoming u v = 0 from h] using hh.2.2.2.1)
      have hmem := Nat.mem_primeFactors.mpr ⟨(P.primeFact q).out, hqa, han⟩
      rw [factors_image hH hh.1] at hmem
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
      change f i = q.val at he
      refine Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, ?_⟩, he⟩
      intro h
      have hn := (Finset.mem_filter.mp h).2
      change P.atPrime z (f i) ≠ none at hn
      rw [he, atPrime, dite_eq_left q.property] at hn
      exact hn hz
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hj := (Finset.mem_sdiff.mp hi).1
      have hfd : f i ∣ a := factor_dvd hh.1 hj
      have hpf := (hf.1 i hj).1
      have hfv : f i ∣ v.2 := hh.2.2.2.1 ▸ hfd.trans (dvd_mul_right _ _)
      have hfu : ¬f i ∣ u.2 := fun h => hpf.not_dvd_one (hh.2.2.1 ▸ Nat.dvd_gcd hfd h)
      have hq : f i ∈ P.primes := Finset.mem_biUnion.mpr ⟨v, hv,
        Nat.mem_primeFactors.mpr ⟨hpf, hfv, (P.state_props hv).2.1⟩⟩
      have hnone : P.atPrime z (f i) = none := by
        by_contra hn
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hj, hn⟩)
      rw [atPrime, dite_eq_left hq] at hnone
      exact Finset.mem_image.mpr ⟨⟨_, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu, hfv, hnone⟩, rfl⟩
  let g := fun p : ℕ => (1 : ℝ) / ((p : ℝ) + 1)
  change (∏ q ∈ P.births u z v, g q.val) ≤ _
  have hfI : Set.InjOn f (I : Set ℕ) := (factors_inj hH hh.1).mono (Finset.sdiff_subset : I ⊆ P.Jp)
  rw [← Finset.prod_image (f := g) Subtype.val_injective.injOn, he, Finset.prod_image hfI]
  calc ∏ i ∈ I, g (f i) ≤ ∏ i ∈ I, (1 : ℝ) / (f i : ℝ) := by
         apply Finset.prod_le_prod₀ (fun _ _ => by unfold g; positivity)
         intro i hi
         exact one_div_le_one_div_of_le (by exact_mod_cast (hf.1 i (Finset.mem_sdiff.mp hi).1).1.pos)
           (by linarith)
    _ = _ := by simp only [partProd, Nat.cast_prod, one_div, Finset.prod_inv_distrib]; rfl

end SMP

end

end KcThm26.CM.KSC

end SourcePart004

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41C.
Source SHA256 4e826ba79b16828cb20da421eb761336e9bb5ad31308ff581565fe529931e591; Git blob b63057ecf5424fbff85f8c7bb88c22f839d15b75.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart005

/-! Lemma 4.1, part C: the slices of `k`, their Fourier transforms and the bounds
`(1 + |ξ|^8) |k̂| ≪ Λ^8/|Ξ|`, `(1 + |η|^8) |k̂| ≪ (Λ |Ξ|)^8/|Ξ|`, `|k̂| ≪ 1/|Ξ|`. -/

namespace KcShiftTII.L41

open Complex MeasureTheory

/-- The constant of the eighth derivatives. -/
noncomputable def Cst (Mψ Mρ : ℝ) : ℝ :=
  ((Nat.factorial 8 : ℝ) * Mψ) * ((Nat.factorial 8 : ℝ) * Mρ) *
    ((Nat.factorial 8 : ℝ) * Mρ) * ((Nat.factorial 8 : ℝ) * 1)

theorem Cst_nonneg {Mψ Mρ : ℝ} (h1 : 0 ≤ Mψ) (h2 : 0 ≤ Mρ) : 0 ≤ Cst Mψ Mρ := by
  unfold Cst; positivity

theorem slice_contDiff (ψ ρ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁)
    (hH₂ : ContDiff ℝ (⊤ : ℕ∞) H₂) : ContDiff ℝ (⊤ : ℕ∞) (slice ψ ρ lamv G H₁ H₂) := by
  rw [slice_eq]
  have cg₁ := contDiff_ofReal_comp ψ hψ
  have cg₂ := contDiff_ofReal_comp ρ hρ
  have cL : ContDiff ℝ (⊤ : ℕ∞) (fun t => 2 * Real.pi * lamv * G t) := contDiff_const.mul hG
  exact (((cg₁.comp hG).mul (cg₂.comp hH₁)).mul (cg₂.comp hH₂)).mul (contDiff_expI.comp cL)

theorem bd_exp2_one (f : ℝ → ℝ) (c₁ b₁ c₂ b₂ : ℝ)
    (hf : f = fun t => c₁ * Real.exp (1 * t + b₁) + c₂ * Real.exp (1 * t + b₂)) (t D : ℝ)
    (hD : 1 ≤ D) (hft : |f t| ≤ D) :
    ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i f t‖ ≤ D ^ i := by
  intro i hi _
  have e : ‖iteratedFDeriv ℝ i f t‖ = |f t| := by
    subst hf; exact norm_iter_exp2_one c₁ b₁ c₂ b₂ i t
  rw [e]; exact le_pow_of_le hft hD i hi

theorem bd_exp2 (f : ℝ → ℝ) (c₁ a₁ b₁ c₂ a₂ b₂ : ℝ) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1)
    (hf : f = fun t => c₁ * Real.exp (a₁ * t + b₁) + c₂ * Real.exp (a₂ * t + b₂)) (t D : ℝ)
    (hD : 1 ≤ D) (hft : |c₁| * Real.exp (a₁ * t + b₁) + |c₂| * Real.exp (a₂ * t + b₂) ≤ D) :
    ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i f t‖ ≤ D ^ i := by
  intro i hi _
  have e : ‖iteratedFDeriv ℝ i f t‖ ≤
      |c₁| * Real.exp (a₁ * t + b₁) + |c₂| * Real.exp (a₂ * t + b₂) := by
    subst hf; exact norm_iteratedFDeriv_exp2_le c₁ a₁ b₁ c₂ a₂ b₂ ha₁ ha₂ i t
  exact le_trans e (le_pow_of_le hft hD i hi)

section

variable (ψ ρ : ℝ → ℝ) (Ξ lamv : ℝ)

/-- The eighth derivative in `s`. -/
theorem kk_s8 (hψ : IsCutoff ψ) (hρ : IsRho ρ) (Mψ Mρ : ℝ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ) (d t : ℝ) :
    ‖iteratedDeriv 8 (fun s => kk ψ ρ Ξ lamv (s, d)) t‖ ≤
      Cst Mψ Mρ * (110 * (1 + |lamv|)) ^ 8 := by
  have e : (fun s => kk ψ ρ Ξ lamv (s, d)) = slice ψ ρ lamv
      (fun s => Ξ * (Real.exp (s + d / 2) - Real.exp (s - d / 2)))
      (fun s => Real.exp (s + d / 2)) (fun s => Real.exp (s - d / 2)) := rfl
  rw [e]
  have hΛ : 1 ≤ 1 + |lamv| := by have := abs_nonneg lamv; linarith
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  refine le_trans (slice8 ψ ρ hψ hρ Mψ Mρ hMψ hMρ hψb hρb lamv _ _ _ (by fun_prop) (by fun_prop)
    (by fun_prop) 5 (10 * Real.pi * (1 + |lamv|)) 32 (by norm_num) (by positivity) (by norm_num)
    ?_ t) ?_
  · intro t hG hH1 hH2
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact bd_exp2_one _ Ξ (d / 2) (-Ξ) (-(d / 2)) (by
        funext u
        rw [show (1 : ℝ) * u + d / 2 = u + d / 2 by ring,
          show (1 : ℝ) * u + -(d / 2) = u - d / 2 by ring]
        ring) t 5 (by norm_num) hG
    · apply bd_exp2_one _ (2 * Real.pi * lamv * Ξ) (d / 2) (-(2 * Real.pi * lamv * Ξ)) (-(d / 2))
        (by
          funext u
          rw [show (1 : ℝ) * u + d / 2 = u + d / 2 by ring,
            show (1 : ℝ) * u + -(d / 2) = u - d / 2 by ring]
          ring) t _ (by
            have : 1 ≤ Real.pi * (1 + |lamv|) := by nlinarith
            linarith)
      have hG' : |Ξ * (Real.exp (t + d / 2) - Real.exp (t - d / 2))| ≤ 5 := hG
      show |2 * Real.pi * lamv * (Ξ * (Real.exp (t + d / 2) - Real.exp (t - d / 2)))| ≤ _
      set g := Ξ * (Real.exp (t + d / 2) - Real.exp (t - d / 2)) with hg
      have ha : |2 * Real.pi * lamv * g| = 2 * Real.pi * (|lamv| * |g|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]; ring
      rw [ha]
      have hl : |lamv| ≤ 1 + |lamv| := by linarith
      have h1 := mul_le_mul hl hG' (abs_nonneg _) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    · exact bd_exp2_one _ 1 (d / 2) 0 0 (by
        funext u
        rw [show (1 : ℝ) * u + d / 2 = u + d / 2 by ring]
        ring) t 32 (by norm_num) (by rw [abs_of_pos (Real.exp_pos _)]; exact hH1)
    · exact bd_exp2_one _ 1 (-(d / 2)) 0 0 (by
        funext u
        rw [show (1 : ℝ) * u + -(d / 2) = u - d / 2 by ring]
        ring) t 32 (by norm_num) (by rw [abs_of_pos (Real.exp_pos _)]; exact hH2)
  · have hC := Cst_nonneg hMψ hMρ
    unfold Cst at hC ⊢
    apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity)
    have : Real.pi * (1 + |lamv|) ≤ 3.15 * (1 + |lamv|) :=
      mul_le_mul_of_nonneg_right hpi2.le (by linarith)
    linarith [abs_nonneg lamv]

/-- The eighth derivative in `d`. -/
theorem kk_d8 (hψ : IsCutoff ψ) (hρ : IsRho ρ) (Mψ Mρ : ℝ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ) (hΞ : 10 ≤ |Ξ|) (s t : ℝ) :
    ‖iteratedDeriv 8 (fun d => kk ψ ρ Ξ lamv (s, d)) t‖ ≤
      Cst Mψ Mρ * (600 * (1 + |lamv|) * |Ξ|) ^ 8 := by
  have e : (fun d => kk ψ ρ Ξ lamv (s, d)) = slice ψ ρ lamv
      (fun d => Ξ * (Real.exp (s + d / 2) - Real.exp (s - d / 2)))
      (fun d => Real.exp (s + d / 2)) (fun d => Real.exp (s - d / 2)) := by
    funext d; rfl
  rw [e]
  have hΛ : 1 ≤ 1 + |lamv| := by have := abs_nonneg lamv; linarith
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hh : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have ha1 : |(1 / 2 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have ha2 : |(-1 / 2 : ℝ)| ≤ 1 := by rw [abs_of_neg (by norm_num)]; norm_num
  have e1 : ∀ u : ℝ, Real.exp (1 / 2 * u + s) = Real.exp (s + u / 2) := fun u => by ring_nf
  have e2 : ∀ u : ℝ, Real.exp (-1 / 2 * u + s) = Real.exp (s - u / 2) := fun u => by ring_nf
  refine le_trans (slice8 ψ ρ hψ hρ Mψ Mρ hMψ hMρ hψb hρb lamv _ _ _ (by fun_prop) (by fun_prop)
    (by fun_prop) (64 * |Ξ|) (128 * Real.pi * (1 + |lamv|) * |Ξ|) 32 (by positivity)
    (by positivity) (by norm_num) ?_ t) ?_
  · intro t hG hH1 hH2
    have hH1' : Real.exp (s + t / 2) ≤ 32 := hH1
    have hH2' : Real.exp (s - t / 2) ≤ 32 := hH2
    have p1 := Real.exp_pos (s + t / 2)
    have p2 := Real.exp_pos (s - t / 2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply bd_exp2 _ Ξ (1 / 2) s (-Ξ) (-1 / 2) s ha1 ha2 (by funext u; rw [e1, e2]; ring) t _
        (by linarith)
      rw [e1, e2, abs_neg]
      have q1 := mul_le_mul_of_nonneg_left hH1' (abs_nonneg Ξ)
      have q2 := mul_le_mul_of_nonneg_left hH2' (abs_nonneg Ξ)
      linarith
    · apply bd_exp2 _ (2 * Real.pi * lamv * Ξ) (1 / 2) s (-(2 * Real.pi * lamv * Ξ)) (-1 / 2) s
        ha1 ha2 (by funext u; rw [e1, e2]; ring) t _ (by
          have h1 : 1 ≤ (1 + |lamv|) * |Ξ| := by nlinarith
          have h2 : 1 ≤ Real.pi * ((1 + |lamv|) * |Ξ|) := by nlinarith
          nlinarith)
      have ha : |2 * Real.pi * lamv * Ξ| = 2 * Real.pi * (|lamv| * |Ξ|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]; ring
      rw [e1, e2, abs_neg, ha]
      have hl : |lamv| ≤ 1 + |lamv| := by linarith
      have h3 : |lamv| * |Ξ| ≤ (1 + |lamv|) * |Ξ| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
      have h4 : 0 ≤ |lamv| * |Ξ| := by positivity
      have h5 : 2 * Real.pi * (|lamv| * |Ξ|) * (Real.exp (s + t / 2) + Real.exp (s - t / 2)) ≤
          2 * Real.pi * ((1 + |lamv|) * |Ξ|) * 64 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (by linarith)
          (by positivity) (by positivity)
      nlinarith
    · exact bd_exp2 _ 1 (1 / 2) s 0 (1 / 2) s ha1 ha1 (by funext u; rw [e1]; ring) t 32
        (by norm_num) (by rw [e1]; simp; linarith)
    · exact bd_exp2 _ 1 (-1 / 2) s 0 (-1 / 2) s ha2 ha2 (by funext u; rw [e2]; ring) t 32
        (by norm_num) (by rw [e2]; simp; linarith)
  · have hC := Cst_nonneg hMψ hMρ
    unfold Cst at hC ⊢
    apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity)
    have hX : 10 ≤ (1 + |lamv|) * |Ξ| := by nlinarith
    have : Real.pi * ((1 + |lamv|) * |Ξ|) ≤ 3.15 * ((1 + |lamv|) * |Ξ|) :=
      mul_le_mul_of_nonneg_right hpi2.le (by linarith)
    have hΞΛ : |Ξ| ≤ (1 + |lamv|) * |Ξ| := by nlinarith [abs_nonneg Ξ]
    nlinarith

end

end KcShiftTII.L41

end SourcePart005

