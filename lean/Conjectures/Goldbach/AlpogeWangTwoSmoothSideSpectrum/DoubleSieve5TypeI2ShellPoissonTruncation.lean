import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.WangProjectBridge
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.WangDiscreteShell

/- DoubleSieve5TypeI2ShellPoissonTruncation -/
section SourceDoubleSieve5TypeI2ShellPoissonTruncation

/- Based on A. D. Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Selected definitions and results adapted for compiler version 4.36.0, namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset Function DS5Plan DoubleSieve5Poisson
open scoped Classical ContDiff

noncomputable section

def poissonFractionCoeffs (I : Finset ℕ) (S : Finset (ℤ × ℤ)) (J : ℕ)
    (f : ℕ → ℤ × ℤ → ℂ) (n : ℕ) (j : ℤ) : ℂ :=
  if n ∈ I ∧ j ∈ shortNumerators J then dualCoefficient S (f n) j else 0

/-- The two Poisson axes are constant on the original unit group. Group the
other frequencies by their signed product and then project. -/
theorem project_poisson_rectangle {q h : ℕ} [NeZero q] [NeZero h]
    (hh : h ∣ q) (z : (ZMod h)ˣ) (P : ℂ)
    {I : Finset ℕ} {S : Finset (ℤ × ℤ)} {F : ℝ} {J : ℕ}
    (hI : I ⊆ shortDenominators h F)
    (hJ : ∀ p ∈ S, p.1 * p.2 ≠ 0 → p.1 * p.2 ∈ shortNumerators J)
    (f : ℕ → ℤ × ℤ → ℂ) (a : (ZMod q)ˣ) :
    project (fun v => P * ∑ n ∈ I, ∑ p ∈ S, f n p *
      ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h) *
        (↑(p.1 * p.2) : ZMod h) * invResidue n)) a =
      project (fun v => P * shortFractionSum F J (poissonFractionCoeffs I S J f)
        (↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h)) a := by
  let phase (v : (ZMod q)ˣ) (n : ℕ) (j : ℤ) : ℂ :=
    ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h) * (j : ZMod h) * invResidue n)
  let c := poissonFractionCoeffs I S J f
  let T (v : (ZMod q)ˣ) := P * ∑ n ∈ I, ∑ p ∈ S, f n p * phase v n (p.1 * p.2)
  let V (v : (ZMod q)ˣ) := P * shortFractionSum F J c (↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h)
  let A := P * ∑ n ∈ I, ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), f n p
  have hsum (v : (ZMod q)ˣ) :
      (∑ n ∈ shortDenominators h F, ∑ j ∈ shortNumerators J, c n j * phase v n j) =
        ∑ n ∈ I, ∑ j ∈ shortNumerators J, dualCoefficient S (f n) j * phase v n j := calc
    _ = ∑ n ∈ I, ∑ j ∈ shortNumerators J, c n j * phase v n j := by
      symm
      apply Finset.sum_subset hI
      intro n _ hn
      simp [c, poissonFractionCoeffs, hn]
    _ = _ := by
      refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun j hj => ?_
      simp [c, poissonFractionCoeffs, hn, hj]
  have hsplit (v : (ZMod q)ˣ) (n : ℕ) :
      (∑ p ∈ S, f n p * phase v n (p.1 * p.2)) =
        (∑ j ∈ shortNumerators J, dualCoefficient S (f n) j * phase v n j) +
          ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), f n p := by
    rw [← dual_group_sum S (shortNumerators J) (f n) (phase v n) hJ]
    have haxis : (∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), f n p) =
        ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), f n p * phase v n (p.1 * p.2) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp [phase, (Finset.mem_filter.mp hp).2]
    rw [haxis]
    simpa only [not_not] using (Finset.sum_filter_add_sum_filter_not S
      (fun p : ℤ × ℤ => p.1 * p.2 ≠ 0) (fun p => f n p * phase v n (p.1 * p.2))).symm
  have hTV : (fun v => T v - V v) = fun _ => A := by
    funext v
    unfold T V shortFractionSum A
    rw [show (∑ n ∈ shortDenominators h F, ∑ j ∈ shortNumerators J,
      c n j * ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h) *
        (j : ZMod h) * invResidue n)) = _ from hsum v]
    simp_rw [hsplit v]
    rw [Finset.sum_add_distrib]
    ring
  have hconst : project (fun _ : (ZMod q)ˣ => A) a = 0 := by
    have hφ : (q.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    simp only [project, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, mul_comm (q.totient : ℂ), mul_div_cancel_right₀ _ hφ, sub_self]
  have h := project_sub T V a
  rw [hTV, hconst] at h
  exact sub_eq_zero.mp h.symm

/-- An additive remainder contributes its own fourth moment under the
full-unit projection. -/
theorem project_fourth_compare {q : ℕ} [NeZero q] (f g : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖project f a‖ ^ 4) ≤
      8 * ((∑ a : (ZMod q)ˣ, ‖project g a‖ ^ 4) +
        16 * ∑ a : (ZMod q)ˣ, ‖f a - g a‖ ^ 4) := by
  have hh (a : (ZMod q)ˣ) :
      ‖project f a‖ ^ 4 ≤ 8 * (‖project g a‖ ^ 4 + ‖project (fun v => f v - g v) a‖ ^ 4) := by
    rw [project_sub]
    have h := norm_sub_fourth_le (project g a) (-(project f a - project g a))
    rwa [norm_neg, show project g a - -(project f a - project g a) = project f a by ring] at h
  calc
    _ ≤ ∑ a : (ZMod q)ˣ, 8 * (‖project g a‖ ^ 4 + ‖project (fun v => f v - g v) a‖ ^ 4) :=
      Finset.sum_le_sum fun a _ => hh a
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      gcongr
      exact project_fourth_le (fun v => f v - g v)

theorem dividedShort_truncation {r : ℝ} (Derv : ℕ → ℝ) (hDerv : ∀ n, 0 ≤ Derv n) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X q h d₀ d₁ d₂ t₁ t₂ : ℕ) [NeZero q] [NeZero h]
        (b : TwoSmoothBox) (W : ℕ → ℝ → ℝ → ℂ) (_hd : d₀ ∣ q) (hdiv : h ∣ q)
        (_hh : h = q / q.gcd (d₀ * (d₁ * t₁) * (d₂ * t₂))),
        let V := d₀ * (d₁ * t₁) * (d₂ * t₂)
        let A := b.left / (d₁ * t₁ : ℕ)
        let B := b.right / (d₂ * t₂ : ℕ)
        let P := A * B / h
        let T := x X ^ (12 * r)
        ∀ S : Finset (ℤ × ℤ), dualRectangle (T / (A / h)) (T / (B / h)) ⊆ S →
        let I := dividedShort X q h d₀ b
        1 ≤ x X → (x X)⁻¹ ≤ A / h → (x X)⁻¹ ≤ B / h → P ≤ x X ^ 2 →
        0 ≤ L X → L X ≤ 2 * x X →
        (∀ n, ContDiff ℝ ∞ (uncurry (W n))) →
        (∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) →
        (∀ n j p, ‖iteratedFDeriv ℝ j (uncurry (W n)) p‖ ≤ Derv j * x X ^ (11 * r * j) * L X ^ 2) →
        ∀ (u : (ZMod h)ˣ), (u : ZMod h) = ((V / q.gcd V : ℕ) : ZMod h) →
        let z := (-1 : (ZMod h)ˣ) * u⁻¹
        ∀ a : (ZMod q)ˣ,
          ‖smoothChart X b d₀ d₁ d₂ t₁ t₂ W a -
            (P : ℂ) * ∑ n ∈ I, ∑ p ∈ S,
              (b.c (d₀ * n) * ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h)) *
              ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hdiv a)⁻¹) : ZMod h) *
                (↑(p.1 * p.2) : ZMod h) * invResidue n)‖ ≤
            C * x X ^ (-50 : ℝ) * ∑ n ∈ I, ‖b.c (d₀ * n)‖ := by
  obtain ⟨N, C, hC, hTr⟩ := ft2_shell_truncation r hr Derv hDerv
  refine ⟨C, hC, ?_⟩
  intro X q h d₀ d₁ d₂ t₁ t₂ _ _ b W hd hdiv hh V A B P T S hinc I hx hA hB hP hL hLX hW hS hder u hu z a
  have hx₀ := zero_lt_one.trans_le hx
  have hh₀ : 0 < (h : ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  have hA₀ : 0 < A / h := (inv_pos.mpr hx₀).trans_le hA
  have hB₀ : 0 < B / h := (inv_pos.mpr hx₀).trans_le hB
  have hAp : 0 < A := (div_pos_iff_of_pos_right hh₀).1 hA₀
  have hBp : 0 < B := (div_pos_iff_of_pos_right hh₀).1 hB₀
  let phase (n : ℕ) (p : ℤ × ℤ) :=
    ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hdiv a)⁻¹) : ZMod h) *
      (↑(p.1 * p.2) : ZMod h) * invResidue n)
  let f (n : ℕ) (p : ℤ × ℤ) :=
    ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h) * phase n p
  have ht (n : ℕ) :
      ‖(P : ℂ) * ((∑' p, f n p) - ∑ p ∈ S, f n p)‖ ≤ C * x X ^ (-50 : ℝ) := by
    have hcut (p : ℝ × ℝ) (hp : p ∉ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) :
        W (d₀ * n) p.1 p.2 = 0 := by
      apply hS
      simp only [Set.mem_prod, not_and_or] at hp
      exact hp.imp (fun h₁ h₂ => h₁ ⟨by linarith only [h₂.1], h₂.2⟩)
        (fun h₁ h₂ => h₁ ⟨by linarith only [h₂.1], h₂.2⟩)
    simpa only [f, mul_div_assoc] using hTr (x X) (A / h) (B / h) P (L X) (W (d₀ * n))
      hx hA hB (show 0 ≤ P by dsimp [P]; positivity) hP hL hLX (hW _) hcut
      (fun i _ p => hder _ i p) S (fun p hp => dualRectangle_tail hA₀ hB₀ (fun hp' => hp (hinc hp')))
      (phase n) (fun p => (norm_poisson_stdAddChar _ _).le)
  have hdual :
      smoothChart X b d₀ d₁ d₂ t₁ t₂ W a =
        ∑ n ∈ I, b.c (d₀ * n) * ((P : ℂ) * ∑' p, f n p) :=
    smoothChart_dual W a hd hdiv hh hAp hBp hW hS u hu
  have hfinite : (P : ℂ) * (∑ n ∈ I, ∑ p ∈ S,
      (b.c (d₀ * n) * ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h)) * phase n p) =
      ∑ n ∈ I, b.c (d₀ * n) * ((P : ℂ) * ∑ p ∈ S, f n p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp_rw [Finset.mul_sum, f]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hdual, hfinite, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ I, (C * x X ^ (-50 : ℝ)) * ‖b.c (d₀ * n)‖ := by
      refine norm_sum_le_of_le _ fun n _ => ?_
      rw [← mul_sub, ← mul_sub, norm_mul, mul_comm (C * x X ^ (-50 : ℝ))]
      exact mul_le_mul_of_nonneg_left (ht n) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellPoissonTruncation

/- PacketProject -/
section SourcePacketProject

namespace WangDS.Rectangle.Packet
open Finset WangRationalEnergy WangSieve DS5Plan DoubleSieve5TypeI2Shell
noncomputable section
variable (z : Packet)

def freq (h n : ℕ) (p : ℤ × ℤ) :=
    z.b.c (z.d*n) * ft2 (z.W (z.d*n)) ((p.1:ℝ)*z.A/h) ((p.2:ℝ)*z.B/h)

def numerators (q h P : ℕ) :=
    poissonFractionCoeffs (dividedShort z.X q h z.d z.b) z.grid P (z.freq h)

theorem freq_eq {h : ℕ} (hh : z.R ≤ h) (n : ℕ) : z.amplitude h n = z.freq h n :=
  funext (fun p => z.amp_real hh n p)

theorem keep_iff {q h n : ℕ} (hd : z.d ∣ z.g) (hq : q = z.g*h) (hn : n.Coprime h) :
    z.keep n ↔ n ∈ dividedShort z.X q h z.d z.b := by
  simp only [dividedShort, shortDenominators, mem_filter, keep, F,
    z.divided_coprime hd hq hn]
  exact ⟨fun h => ⟨⟨h.1,hn⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem coeff_eq {q h P : ℕ} [NeZero h]
    (hd : z.d ∣ z.g) (hq : q = z.g*h) (hh : z.R ≤ h)
    (l : Label) (hl : l ∈ tags P) (hn : l.1.Coprime h) :
    z.coeff h l =
      if l.1 ∈ Icc ⌈z.F⌉₊ ⌊8*z.F⌋₊ ∧ l.2 ∈ shortNumerators P
        then z.numerators q h P l.1 l.2 else 0 := by
  classical
  have hj : l.2 ∈ shortNumerators P := (mem_product.mp hl).2
  by_cases hk : z.keep l.1
  · have hi := (z.keep_iff hd hq hn).mp hk
    simp only [coeff,NeZero.ne h,hk,ne_eq,not_false_eq_true,and_self,↓reduceIte,
      hk.1,hj,numerators,poissonFractionCoeffs,hi,z.freq_eq hh]
  · have hi := mt (z.keep_iff hd hq hn).mpr hk
    simp [coeff,hk,numerators,poissonFractionCoeffs,hi]

def pref (h : ℕ) : ℝ := z.A*z.B/h

def rectSum {q h : ℕ} [NeZero q] [NeZero h] (hhq : h ∣ q) (u : (ZMod h)ˣ)
    (v : (ZMod q)ˣ) : ℂ :=
  (z.pref h : ℂ) * ∑ n ∈ dividedShort z.X q h z.d z.b, ∑ p ∈ z.grid, z.freq h n p *
    ZMod.stdAddChar ((↑((-1 : (ZMod h)ˣ)*u⁻¹*(ZMod.unitsMap hhq v)⁻¹) : ZMod h) *
      (↑(p.1*p.2) : ZMod h) * invResidue n)

set_option maxHeartbeats 600000 in
theorem project_eq {q h P : ℕ} [NeZero q] [NeZero h] (hhq : h ∣ q)
    (hq : q = z.g*h) (hd : z.d ∣ z.g) (hh : z.R ≤ h)
    (ha : 0 < z.A) (hb : 0 < z.B) (hf : 0 < z.F)
    (hP : ⌊8*z.F⌋₊ ≤ P) (hE : z.E^2/(z.A*z.B) ≤ P)
    (u : (ZMod h)ˣ) (hu : (u : ZMod h) = ((z.V/z.g:ℕ) : ZMod h)) (a : (ZMod q)ˣ) :
    project (z.rectSum hhq u) a =
      (z.pref h : ℂ) * adjusted P z.g z.coeff z.signedInvParam (h-1) (a:ZMod q).val := by
  have hi : dividedShort z.X q h z.d z.b ⊆ shortDenominators h z.F := filter_subset .. 
  have hj (p : ℤ × ℤ) (hp : p ∈ z.grid) (_ : p.1*p.2 ≠ 0) :=
    z.grid_product ha hb hE p hp
  exact (project_poisson_rectangle hhq ((-1 : (ZMod h)ˣ)*u⁻¹) (z.pref h : ℂ)
    hi hj (z.freq h) a).trans (project_shortFraction_to_adjusted hhq hq _
      (z.unit_parameter u hu) _ hf hP le_rfl (z.coeff_eq hd hq hh) a)

def chartSum {q : ℕ} [NeZero q] :=
  smoothChart (q := q) z.X z.b z.d z.d₁ z.d₂ z.t₁ z.t₂ z.W

set_option maxHeartbeats 700000 in
theorem point_of_tail {q h P : ℕ} [NeZero q] [NeZero h] (hhq : h ∣ q)
    (hq : q = z.g*h) (hd : z.d ∣ z.g) (hh : z.R ≤ h)
    (ha : 0 < z.A) (hb : 0 < z.B) (hf : 0 < z.F)
    (hP : ⌊8*z.F⌋₊ ≤ P) (hE : z.E^2/(z.A*z.B) ≤ P)
    (u : (ZMod h)ˣ) (hu : (u : ZMod h) = ((z.V/z.g:ℕ) : ZMod h))
    {D : ℝ} (htail : ∀ v, ‖z.chartSum v - z.rectSum hhq u v‖ ≤ D)
    (a : (ZMod q)ˣ) :
    ‖project z.chartSum a‖ ≤ z.pref h * ‖adjusted P z.g z.coeff z.signedInvParam
      (h-1) (a:ZMod q).val‖ + 2*D := by
  have he := project_uniform htail a
  have h0 : 0 ≤ z.pref h := by unfold pref; positivity
  have hr := (norm_le_norm_sub_add (project z.chartSum a) (project (z.rectSum hhq u) a)).trans
    (add_le_add he le_rfl)
  rw [z.project_eq hhq hq hd hh ha hb hf hP hE u hu a, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg h0] at hr
  exact hr.trans_eq (add_comm _ _)

end
end WangDS.Rectangle.Packet

end SourcePacketProject

/- PacketTail -/
section SourcePacketTail

namespace WangDS.Rectangle.Packet
open Finset WangRationalEnergy WangSieve DS5Plan DoubleSieve5TypeI2Shell Function
open scoped ContDiff
noncomputable section

def Smooth (z : Packet) (r : ℝ) (D : ℕ → ℝ) : Prop :=
  (∀ n, ContDiff ℝ ∞ (uncurry (z.W n))) ∧
  (∀ n, vanishes (z.W n)) ∧
  ∀ n j p, ‖iteratedFDeriv ℝ j (uncurry (z.W n)) p‖ ≤ D j * x z.X ^ (11*r*j) * L z.X ^ 2

def Weight (z : Packet) (C : ℝ) : Prop :=
  ∀ n ∈ dyad z.X z.b.short, ‖z.b.c n‖ ≤ C

theorem divided_norm {z : Packet} {q h P : ℕ} {C : ℝ} (hf : 0 < z.F)
    (hP : ⌊8*z.F⌋₊ ≤ P) (hc0 : 0 ≤ C) (hc : z.Weight C) :
    (∑ n ∈ dividedShort z.X q h z.d z.b, ‖z.b.c (z.d*n)‖) ≤ (P:ℝ)*C := by
  have hs : dividedShort z.X q h z.d z.b ⊆ Icc 1 P := by
    intro n hn
    obtain ⟨hn,_⟩ := mem_filter.mp hn
    obtain ⟨hn,_⟩ := mem_filter.mp hn
    obtain ⟨hl,hh⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨(Nat.ceil_pos.mpr hf).trans_le hl,hh.trans hP⟩
  calc
    _ ≤ ∑ _n ∈ dividedShort z.X q h z.d z.b, C :=
      sum_le_sum fun _ hn => hc _ (mem_filter.mp hn).2.1
    _ ≤ ∑ _n ∈ Icc 1 P, C := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hc0)
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]

def Valid (z : Packet) (P q h : ℕ) (r : ℝ) : Prop :=
  1 ≤ x z.X ∧ 0 ≤ L z.X ∧ L z.X ≤ 2*x z.X ∧
  0 < z.g ∧ q = z.g*h ∧ q.gcd z.V = z.g ∧ z.d ∣ q ∧
  z.R ≤ h ∧ (x z.X)^ (12*r)*h ≤ z.E ∧
  0 < z.A ∧ 0 < z.B ∧ 0 < z.F ∧
  (x z.X)⁻¹ ≤ z.A/h ∧ (x z.X)⁻¹ ≤ z.B/h ∧ z.pref h ≤ x z.X^2 ∧
  ⌊8*z.F⌋₊ ≤ P ∧ z.E^2/(z.A*z.B) ≤ P

def Uniform (r : ℝ) (D : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ (z : Packet) (P q h : ℕ) [NeZero q] [NeZero h] (B₀ : ℝ),
    0 ≤ B₀ → z.Weight B₀ → z.Valid P q h r → z.Smooth r D →
    ∀ a : (ZMod q)ˣ, ‖project z.chartSum a‖ ≤
      z.pref h * ‖adjusted P z.g z.coeff z.signedInvParam (h-1) (a:ZMod q).val‖ +
        2*(C*(x z.X)^(-50:ℝ)*((P:ℝ)*B₀))

set_option maxHeartbeats 1100000 in
theorem uniform_tail {r : ℝ} (hr : 0 < r) (D : ℕ → ℝ) (hdv : ∀ n, 0 ≤ D n) :
    ∃ C : ℝ, 0 < C ∧ Uniform r D C := by
  obtain ⟨C,hC,H⟩ := dividedShort_truncation D hdv hr
  refine ⟨C,hC,?_⟩
  intro z P q h _ _ B₀ hb₀ hw hv hs a
  obtain ⟨hx,hL,hL',hg,hq,hgcd,hd,hh,hE,ha,hb,hf,hA,hB,hpf,hP,hP'⟩ := hv
  obtain ⟨he,hcp⟩ := z.reduced hg hq hgcd
  have hhq : h ∣ q := hq.symm ▸ dvd_mul_left h z.g
  let u : (ZMod h)ˣ := ZMod.unitOfCoprime (z.V/z.g) hcp
  have hu : (u:ZMod h) = ((z.V/z.g:ℕ):ZMod h) := ZMod.coe_unitOfCoprime _ _
  have hu' : (u:ZMod h) = ((z.V/q.gcd z.V:ℕ):ZMod h) := by rw [hgcd,hu]
  refine z.point_of_tail hhq hq (z.divide_g hd hgcd) hh ha hb hf hP hP' u hu ?_ a
  intro v
  have heq := H z.X q h z.d z.d₁ z.d₂ z.t₁ z.t₂ z.b z.W hd hhq he z.grid
    (z.rect_in_grid ha hb hE) hx hA hB hpf hL hL' hs.1 hs.2.1 hs.2.2 u hu' v
  exact heq.trans (mul_le_mul_of_nonneg_left
    (divided_norm (q := q) (h := h) hf hP hb₀ hw) (by
      have hx0 : 0 < x z.X := zero_lt_one.trans_le hx
      positivity))

end
end WangDS.Rectangle.Packet

end SourcePacketTail

/- WangShellPower -/
section SourceWangShellPower

namespace WangSieve

open WangRationalEnergy Finset

noncomputable section

/-- The exponents from the translated second moment, the two unit lifts, the fourth
moment, and the prefactor squared leave a saving even at y = 1/4 + 9a/50. -/
lemma shell_exponents {x a u : ℝ} (hx : 1 ≤ x) (hu : u ≤ a/200) (ha : 0 ≤ a) :
    x^(1-a) * (x^u)^2 * (x^u)^4 * x^u * x^(1+18*a/25+4*u) * (x^(1+2*u))^2 ≤
      (x^(2-a/10))^2 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  simp only [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
  apply Real.rpow_le_rpow_of_exponent_le hx
  norm_num
  linarith

lemma translated_second_scale {x H T K m G a u : ℝ}
    (hx : 1 ≤ x) (ha : a ≤ 1/6) (hu : u ≤ a/200)
    (hH : 0 ≤ H) (hH' : H ≤ x^(1/2 : ℝ)) (hG : 0 ≤ G)
    (hm : x^a ≤ m) (hK : 0 ≤ K) (hT : T ≤ K*x^u) :
    m*G*H^2 + m^2*G*H*T ≤ m^2*G*((1+K)*x^(1-a)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hm0 : 0 ≤ m := (Real.rpow_nonneg hx0.le a).trans hm
  have hH2 : H^2 ≤ m*x^(1-a) := by
    calc
      _ ≤ (x^(1/2:ℝ))^2 := pow_le_pow_left₀ hH hH' _
      _ = x^a*x^(1-a) := by
        rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
        congr 1
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
  have hHT : H*T ≤ K*x^(1-a) := by
    calc
      _ ≤ H*(K*x^u) := mul_le_mul_of_nonneg_left hT hH
      _ ≤ x^(1/2:ℝ)*(K*x^u) := mul_le_mul_of_nonneg_right hH' (by positivity)
      _ = K*x^(1/2+u) := by rw [Real.rpow_add hx0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
        (by linarith)) hK
  rw [mul_assoc (m^2*G)]
  calc
    _ ≤ m*G*(m*x^(1-a)) + m^2*G*(K*x^(1-a)) := by gcongr
    _ = _ := by ring

lemma fourth_scale {x H P a y u : ℝ}
    (hx : 1 ≤ x) (ha : a ≤ 1/6) (ha' : 0 ≤ a)
    (hy : y ≤ 1/4+9*a/50) (hu : u ≤ a/200) (hu' : 0 ≤ u)
    (hH : 0 ≤ H) (hH' : H ≤ x^(1/2 : ℝ)) (hP : 0 ≤ P) (hP' : P ≤ x^(y+u)) :
    (H*P)^u ≤ x^u ∧ H^2+P^4 ≤ 2*x^(1+18*a/25+4*u) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  constructor
  · refine Real.rpow_le_rpow (by positivity) ?_ hu'
    calc
      _ ≤ x^(1/2:ℝ)*x^(y+u) := by gcongr
      _ = x^(1/2+(y+u)) := (Real.rpow_add hx0 _ _).symm
      _ ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = _ := Real.rpow_one x
  · rw [two_mul]
    refine add_le_add ((pow_le_pow_left₀ hH hH' 2).trans ?_)
      ((pow_le_pow_left₀ hP hP' 4).trans ?_) <;>
      rw [← Real.rpow_mul_natCast hx0.le] <;>
      apply Real.rpow_le_rpow_of_exponent_le hx <;> push_cast <;> linarith

set_option maxHeartbeats 800000 in
lemma retained_square_scale {x a y u C K G H P m T W η S : ℝ}
    (hx : 1 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1/6)
    (hy : y ≤ 1/4+9*a/50) (hu : 0 ≤ u) (hu' : u ≤ a/200)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hT : T ≤ K*x^u)
    (hG : 0 ≤ G) (hG' : G ≤ x^u) (hH : 0 ≤ H) (hH' : H ≤ x^(1/2:ℝ))
    (hP : 0 ≤ P) (hP' : P ≤ x^(y+u))
    (hm : x^a ≤ m) (hW : 0 ≤ W) (hW' : W*P^2 ≤ x^(1+2*u))
    (hCS : (η*m*S)^2 ≤ (m*G*H^2 + m^2*G*H*T) *
      (16 * G * ((x^u)^4 * (C * (H*P)^u * (H^2 + P^4) * P^4)))) :
    (η*(W*S))^2 ≤ 32*(1+K)*C*(x^(2-a/10))^2 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hm0 : 0 < m := (Real.rpow_pos_of_pos hx0 a).trans_le hm
  have h2 := translated_second_scale hx ha' hu' hH hH' hG hm hK hT
  obtain ⟨hp1,hp2⟩ := fourth_scale hx ha' ha hy hu' hu hH hH' hP hP'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < m^2)
  calc
    _ = (η*m*S)^2 * W^2 := by ring
    _ ≤ (m*G*H^2 + m^2*G*H*T) *
        (16 * G * ((x^u)^4 * (C * (H*P)^u * (H^2 + P^4) * P^4))) * W^2 :=
      mul_le_mul_of_nonneg_right hCS (sq_nonneg _)
    _ ≤ m^2*G*((1+K)*x^(1-a)) *
        (16 * G * ((x^u)^4 * (C * (H*P)^u * (H^2 + P^4) * P^4))) * W^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (sq_nonneg _)
    _ = m^2*(16*(1+K)*C) * (x^(1-a) * G^2 * (x^u)^4 * (H*P)^u *
        (H^2+P^4) * (W*P^2)^2) := by ring
    _ ≤ m^2*(16*(1+K)*C) * (x^(1-a) * (x^u)^2 * (x^u)^4 * x^u *
        (2*x^(1+18*a/25+4*u)) * (x^(1+2*u))^2) := by gcongr
    _ = m^2*(32*(1+K)*C) * (x^(1-a) * (x^u)^2 * (x^u)^4 * x^u *
        x^(1+18*a/25+4*u) * (x^(1+2*u))^2) := by ring
    _ ≤ m^2*(32*(1+K)*C) * (x^(2-a/10))^2 :=
      mul_le_mul_of_nonneg_left (shell_exponents hx hu' ha) (by positivity)
    _ = _ := by ring

end
end WangSieve

end SourceWangShellPower

/- WangShellPoint -/
section SourceWangShellPoint

namespace WangSieve

open WangRationalEnergy Finset

noncomputable section

def shellMass (H : ℕ) (F : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ) : ℝ :=
  ∑ i ∈ range H, ∑ j ∈ S (i+1), ‖F (i+1) j‖^2

def Approx (x u : ℝ) (P g H : ℕ) (b : ℕ → Label → ℂ) (c : ℕ → ℕ)
    (F : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ) : Prop :=
  ∀ i ∈ range H, ∀ j ∈ S (i+1), (P:ℝ)*‖F (i+1) j‖ ≤
    x^(1/2+u)*‖adjusted P g b c i j‖ + x^(-2:ℝ)

lemma Variation.mono {P H : ℕ} {b : ℕ → Label → ℂ} {B B' : ℝ}
    (h : Variation P H b B) (hb : B ≤ B') : Variation P H b B' := by
  obtain ⟨h0,w,hw,hw',hw''⟩ := h
  exact ⟨h0,w,hw,hw'.trans hb,hw''⟩

lemma approx_sq {x u P f z : ℝ} (hx : 1 ≤ x) (hP : 1 ≤ P) (hf : 0 ≤ f)
    (ha : P*f ≤ x^(1/2+u)*z + x^(-2:ℝ)) :
    f^2 ≤ 2*((x^(1/2+u)/P)^2*z^2 + x^(-4:ℝ)) := by
  have hx0 := zero_lt_one.trans_le hx
  have hP0 := zero_lt_one.trans_le hP
  have h : f ≤ x^(1/2+u)/P*z + x^(-2:ℝ) := by
    apply le_of_mul_le_mul_left _ hP0
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hP0.ne']
    exact ha.trans (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hP))
  have he : (x^(-2:ℝ))^2 = x^(-4:ℝ) := by rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  apply (pow_le_pow_left₀ hf h 2).trans
  rw [← he, ← mul_pow]
  nlinarith only [sq_nonneg (x^(1/2+u)/P*z - x^(-2:ℝ))]

lemma approx_mass {x u : ℝ} (hx : 1 ≤ x) {A : Finset ℤ} {η : ℝ} {P g H : ℕ}
    (hP : 1 ≤ P) (hg : (g:ℝ) ≤ x) (hH : (H:ℝ) ≤ x)
    {β : ℕ → ℝ} {S : ℕ → Finset ℕ} (hs : Kept A η g H β S)
    {b : ℕ → Label → ℂ} {c : ℕ → ℕ} {F : ℕ → ℕ → ℂ}
    (hf : Approx x u P g H b c F S) :
    shellMass H F S ≤ 2*((x^(1/2+u)/P)^2*retainedMass P g H b c S + 1) := by
  have hx0 := zero_lt_one.trans_le hx
  have hcount (i : ℕ) (hi : i ∈ range H) : ((S (i+1)).card:ℝ) ≤ x^2 := by
    have hcard := card_le_card ((hs i hi).1.trans (filter_subset _ _))
    rw [card_range] at hcard
    have hil : (↑(i+1:ℕ):ℝ) ≤ x := (Nat.cast_le.mpr (mem_range.mp hi : i+1 ≤ H)).trans hH
    refine (Nat.cast_le.mpr hcard).trans ?_
    rw [Nat.cast_mul, sq]
    exact mul_le_mul hg hil (by positivity) (by positivity)
  have herr : (∑ i ∈ range H, ∑ _j ∈ S (i+1), x^(-4:ℝ)) ≤ 1 := by
    calc
      _ ≤ ∑ _i ∈ range H, x^2*x^(-4:ℝ) := by
        refine sum_le_sum ?_
        intro i hi
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcount i hi) (by positivity)
      _ ≤ x*(x^2*x^(-4:ℝ)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hH (by positivity)
      _ = x^(-1:ℝ) := by
        rw [show x^2 = x^(2:ℝ) by norm_num, ← Real.rpow_add hx0]
        conv_lhs => lhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx0]
        norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  calc
    _ ≤ ∑ i ∈ range H, ∑ j ∈ S (i+1),
        2*((x^(1/2+u)/(P:ℝ))^2*‖adjusted P g b c i j‖^2 + x^(-4:ℝ)) :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj =>
        approx_sq hx (Nat.one_le_cast.mpr hP) (norm_nonneg _) (hf i hi j hj)))
    _ = 2*((x^(1/2+u)/(P:ℝ))^2*retainedMass P g H b c S +
        ∑ i ∈ range H, ∑ _j ∈ S (i+1), x^(-4:ℝ)) := by
      simp only [retainedMass, ← mul_sum, sum_add_distrib]
    _ ≤ _ := by gcongr

lemma point_combine {x η a Z E R : ℝ} (hx : 1 ≤ x) (ha : a ≤ 1/6)
    (hη : 0 < η) (hη' : η ≤ 1) (hR : 0 ≤ R)
    (hE : E ≤ 2*(Z+1)) (hZ : (η*Z)^2 ≤ R*(x^(2-a/10))^2) :
    E ≤ 2*(Real.sqrt R+1)/η^2*x^(2-a/10) := by
  have hx0 := zero_lt_one.trans_le hx
  have h1 : 1 ≤ x^(2-a/10) := Real.one_le_rpow hx (by linarith)
  have hl : η*Z ≤ Real.sqrt R*x^(2-a/10) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow (Real.sqrt R), Real.sq_sqrt hR]
  have h2 := (mul_le_mul_of_nonneg_left hl hη.le).trans
    (mul_le_of_le_one_left (by positivity) hη')
  have h3 : η^2 ≤ x^(2-a/10) := (pow_le_one₀ hη.le hη').trans h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right hE (sq_nonneg _)).trans
  linarith only [h2,h3]

/-- The only information about the post-Poisson coefficients needed for one
small-divisor tuple and a fixed translation parameter. -/
def ShellPiece (x y u : ℝ) (A : Finset ℤ) (η : ℝ) (g H : ℕ)
    (F : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ) : Prop :=
  ∃ (P : ℕ) (b : ℕ → Label → ℂ) (c : ℕ → ℕ) (β : ℕ → ℝ),
    0 < P ∧ (P:ℝ) ≤ x^(y+u) ∧ Variation P H b (x^u) ∧ Kept A η g H β S ∧
    Approx x u P g H b c F S

def ShellPoint (a y u C : ℝ) : Prop :=
  ∀ {X : ℕ}, 1 ≤ X → ∀ {A : Finset ℤ}, (∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ)) →
    (X:ℝ)^a ≤ (A.card:ℝ) → ∀ {η : ℝ}, 0 < η → η ≤ 1 →
    ∀ {g H : ℕ}, 0 < g → (g:ℝ) ≤ (X:ℝ)^u → 0 < H → (H:ℝ) ≤ (X:ℝ)^(1/2:ℝ) →
    ∀ {F : ℕ → ℕ → ℂ} {S : ℕ → Finset ℕ}, ShellPiece X y u A η g H F S →
      shellMass H F S ≤ C/η^2*(X:ℝ)^(2-a/10)

/-- Large-spectrum contribution of one divisor tuple, allowing a uniform
pointwise truncation error and arbitrary translated unit subsets. -/
theorem shell_point_of_rational_sieve (hsieve : RationalSieve)
    {a y u : ℝ} (ha : 0 < a) (ha' : a ≤ 1/6) (hy : y ≤ 1/4+9*a/50)
    (hu : 0 < u) (hu' : u ≤ a/200) :
    ∃ C : ℝ, 0 < C ∧ ShellPoint a y u C := by
  obtain ⟨K,hK,hτ⟩ := tau_bound hu
  obtain ⟨C,hC,hcs⟩ := retained_of_rational_sieve hsieve u hu
  refine ⟨2*(Real.sqrt (32*(1+K)*C)+1), by positivity, ?_⟩
  intro X hx A hA hm η hη hη' g H hg hg' hH hH' F S hf
  obtain ⟨P,b,c,β,hP,hP',hv,hs,hf⟩ := hf
  have hx' : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx
  have hx0 := zero_lt_one.trans_le hx'
  have hP₀ : (0:ℝ) < P := Nat.cast_pos.mpr hP
  have gt : (g:ℝ) ≤ X := hg'.trans ((Real.rpow_le_rpow_of_exponent_le hx'
    (by linarith : u ≤ 1)).trans_eq (Real.rpow_one _))
  have ht : (H:ℝ) ≤ X := hH'.trans ((Real.rpow_le_rpow_of_exponent_le hx'
    (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hT (d : ℕ) (hd : 0 < d) (hd' : d ≤ X) :
      (d.divisors.card:ℝ) ≤ K*(X:ℝ)^u :=
    (hτ d hd).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hd') hu.le) hK.le)
  have hw : ((X:ℝ)^(1/2+u)/P)^2*P^2 ≤ (X:ℝ)^(1+2*u) := by
    rw [← mul_pow, div_mul_cancel₀ _ hP₀.ne', ← Real.rpow_mul_natCast hx0.le]
    exact (congrArg (fun e : ℝ => (X:ℝ)^e) (show (1/2+u)*(↑(2:ℕ):ℝ) = 1+2*u by
      push_cast; ring)).le
  exact point_combine hx' ha' hη hη' (by positivity) (approx_mass hx' hP gt ht hs hf)
    (retained_square_scale hx' ha.le ha' hy hu.le hu' hC.le hK.le le_rfl
      (by positivity) hg' (by positivity) hH' (by positivity) hP' hm (by positivity) hw
      (hcs (by positivity) hT hA hP hg hH hη.le hs hv c))

end
end WangSieve

end SourceWangShellPoint

/- WangShellGroup -/
section SourceWangShellGroup

namespace WangSieve

open Finset

noncomputable section

def qMass (Q : ℕ) (F : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ∑ j ∈ S q, ‖F q j‖^2

def shellResidues (Q V g : ℕ) (F : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ) (h : ℕ) : Finset ℕ :=
  if g*h ≤ Q ∧ (g*h).gcd V = g then (S (g*h)).filter (fun j => F (g*h) j ≠ 0) else ∅

lemma mem_shellResidues {Q V g : ℕ} {F : ℕ → ℕ → ℂ} {S : ℕ → Finset ℕ} {h j : ℕ} :
    j ∈ shellResidues Q V g F S h ↔
      g*h ≤ Q ∧ (g*h).gcd V = g ∧ j ∈ S (g*h) ∧ F (g*h) j ≠ 0 := by
  unfold shellResidues
  split_ifs <;> simp only [mem_filter, notMem_empty] <;> tauto

lemma qMass_nonneg (Q : ℕ) (F : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ) :
    0 ≤ qMass Q F S := by
  unfold qMass
  positivity

lemma qMass_group_gcd {V : ℕ} (hV : 0 < V) (Q : ℕ)
    (F : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ) :
    qMass Q F S ≤ ∑ g ∈ V.divisors,
      shellMass Q (fun h => F (g*h)) (shellResidues Q V g F S) := by
  have hd (q : ℕ) (_ : q ∈ Icc 1 Q) : q.gcd V ∈ V.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hV.ne'⟩
  rw [qMass, ← sum_fiberwise_of_maps_to (g:=fun q => q.gcd V) hd]
  refine sum_le_sum ?_
  intro g hg
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hV
  let t := (Icc 1 Q).filter (fun q => q.gcd V = g)
  have hs (q : ℕ) (hq : q ∈ t) : g*(q/g-1+1) = q ∧ q/g-1 < Q := by
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    have hdq : g ∣ q := he ▸ Nat.gcd_dvd_left _ _
    have hp : 0 < q/g := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hg0
    rw [Nat.sub_add_cancel hp]
    exact ⟨Nat.mul_div_cancel' hdq, by have := Nat.div_le_self q g; omega⟩
  unfold shellMass
  refine sum_le_sum_of_injOn (fun q => q/g-1) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro p hp q hq he
    exact (hs p hp).1.symm.trans ((congrArg (fun i => g*(i+1)) he).trans (hs q hq).1)
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hs q hq).2
  · intro q hq
    have hle := (mem_Icc.mp (mem_filter.mp hq).1).2
    have he := (mem_filter.mp hq).2
    rw [shellResidues, (hs q hq).1, ite_eq_left ⟨hle,he⟩, sum_filter]
    refine sum_le_sum ?_
    intro j _
    by_cases h : F q j = 0 <;> simp [h, (hs q hq).1]

lemma qMass_triangle {ι : Type} {I : Finset ι} {Q : ℕ}
    {T : ℕ → ℕ → ℂ} {F : ι → ℕ → ℕ → ℂ} {S : ℕ → Finset ℕ}
    (ht : ∀ q ∈ Icc 1 Q, ∀ j ∈ S q, ‖T q j‖ ≤ ∑ i ∈ I, ‖F i q j‖) :
    qMass Q T S ≤ (I.card:ℝ) * ∑ i ∈ I, qMass Q (F i) S := by
  have h (q : ℕ) (hq : q ∈ Icc 1 Q) (j : ℕ) (hj : j ∈ S q) :
      ‖T q j‖^2 ≤ (I.card:ℝ) * ∑ i ∈ I, ‖F i q j‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (ht q hq j hj) 2).trans
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => ‖F i q j‖)
  unfold qMass
  rw [sum_comm (s:=I), mul_sum]
  refine sum_le_sum ?_
  intro q hq
  rw [sum_comm (s:=I), mul_sum]
  exact sum_le_sum (h q hq)

def Grouped {ι : Type} (x y u η : ℝ) (A : Finset ℤ) (Q : ℕ)
    (I : Finset ι) (V : ι → ℕ) (T : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ) : Prop :=
  ∃ F : ι → ℕ → ℕ → ℂ,
    (∀ q ∈ Icc 1 Q, ∀ j ∈ S q, ‖T q j‖ ≤ ∑ i ∈ I, ‖F i q j‖) ∧
    ∀ i ∈ I, ∀ g ∈ (V i).divisors,
      ShellPiece x y u A η g Q (fun h => F i (g*h)) (shellResidues Q (V i) g (F i) S)

lemma ShellPoint.one_tuple {a y u C : ℝ} (hp : ShellPoint a y u C) (hC : 0 < C)
    {X : ℕ} (hx : 1 ≤ X) {A : Finset ℤ} (hA : ∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ))
    (hm : (X:ℝ)^a ≤ (A.card:ℝ)) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    {V Q : ℕ} (hV : 0 < V) (hV' : (V:ℝ) ≤ (X:ℝ)^u)
    (hQ : 0 < Q) (hQ' : (Q:ℝ) ≤ (X:ℝ)^(1/2:ℝ))
    {F : ℕ → ℕ → ℂ} {S : ℕ → Finset ℕ}
    (hf : ∀ g ∈ V.divisors,
      ShellPiece X y u A η g Q (fun h => F (g*h)) (shellResidues Q V g F S)) :
    qMass Q F S ≤ (X:ℝ)^u*(C/η^2*(X:ℝ)^(2-a/10)) := by
  have hx0 : (0:ℝ) < X := Nat.cast_pos.mpr hx
  apply (qMass_group_gcd hV Q F S).trans
  calc
    _ ≤ ∑ _g ∈ V.divisors, C/η^2*(X:ℝ)^(2-a/10) := by
      refine sum_le_sum ?_
      intro g hg
      have hgd := (Nat.mem_divisors.mp hg).1
      exact hp hx hA hm hη hη' (Nat.pos_of_dvd_of_pos hgd hV)
        ((Nat.cast_le.mpr (Nat.le_of_dvd hV hgd)).trans hV') hQ hQ' (hf g hg)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Nat.card_divisors_le_self V)).trans hV') (by positivity)

theorem ShellPoint.grouped {a y u C : ℝ} (hp : ShellPoint a y u C) (hC : 0 < C)
    {X : ℕ} (hx : 1 ≤ X) {A : Finset ℤ} (hA : ∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ))
    (hm : (X:ℝ)^a ≤ (A.card:ℝ)) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    {Q : ℕ} (hQ : 0 < Q) (hQ' : (Q:ℝ) ≤ (X:ℝ)^(1/2:ℝ))
    {ι : Type} {I : Finset ι} {V : ι → ℕ} (hI : (I.card:ℝ) ≤ (X:ℝ)^(5*u))
    (hV : ∀ i ∈ I, 0 < V i ∧ (V i:ℝ) ≤ (X:ℝ)^u)
    {T : ℕ → ℕ → ℂ} {S : ℕ → Finset ℕ} (ht : Grouped X y u η A Q I V T S) :
    qMass Q T S ≤ C/η^2*(X:ℝ)^(2-a/10+11*u) := by
  obtain ⟨F,hf,hg⟩ := ht
  have hx0 : (0:ℝ) < X := Nat.cast_pos.mpr hx
  apply (qMass_triangle hf).trans
  calc
    _ ≤ (I.card:ℝ) * ∑ _i ∈ I, (X:ℝ)^u*(C/η^2*(X:ℝ)^(2-a/10)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi =>
        hp.one_tuple hC hx hA hm hη hη' (hV i hi).1 (hV i hi).2 hQ hQ' (hg i hi))) (by positivity)
    _ ≤ (X:ℝ)^(5*u) * ((X:ℝ)^(5*u) * ((X:ℝ)^u*(C/η^2*(X:ℝ)^(2-a/10)))) := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
    _ = _ := by
      rw [show 2-a/10+11*u = 5*u+(5*u+(u+(2-a/10))) by ring,
        Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0]
      ring

end
end WangSieve

end SourceWangShellGroup

/- WangShellIntegral -/
section SourceWangShellIntegral

namespace WangSieve

open Finset MeasureTheory

noncomputable section

lemma shell_integral_bound {w C : ℝ} (hw : 0 ≤ w) (f : ℝ → ℝ)
    (hf : ∀ β ∈ Set.Icc (-w) w, 0 ≤ f β ∧ f β ≤ C) :
    (∫ β in Set.Icc (-w) w, f β) ≤ 2*w*C := by
  have hconst : IntegrableOn (fun _ => C) (Set.Icc (-w) w) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hm := ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=-w) (b:=w))
  have h : (∫ β in Set.Icc (-w) w, f β) ≤ ∫ _β in Set.Icc (-w) w, C :=
    integral_mono_of_nonneg (hm.mono (fun β hβ => (hf β hβ).1)) hconst
      (hm.mono (fun β hβ => (hf β hβ).2))
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul] at h
  simpa only [sub_neg_eq_add, ← two_mul] using h

/-- For every β, the coefficients and the selected residues are allowed to vary.
No regularity in β of the auxiliary parameters is required. -/
theorem ShellPoint.integrated {a y u C : ℝ} (hp : ShellPoint a y u C) (hC : 0 < C)
    (hu : u ≤ a/200)
    {X : ℕ} (hx : 1 ≤ X) {A : Finset ℤ} (hA : ∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ))
    (hm : (X:ℝ)^a ≤ (A.card:ℝ)) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    {Q : ℕ} (hQ : 0 < Q) (hQ' : (Q:ℝ) ≤ (X:ℝ)^(1/2:ℝ))
    {ι : Type} {I : Finset ι} {V : ι → ℕ} (hI : (I.card:ℝ) ≤ (X:ℝ)^(5*u))
    (hV : ∀ i ∈ I, 0 < V i ∧ (V i:ℝ) ≤ (X:ℝ)^u)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ (X:ℝ)^(-1+u))
    {T : ℝ → ℕ → ℕ → ℂ} {S : ℝ → ℕ → Finset ℕ}
    (ht : ∀ β ∈ Set.Icc (-w) w, Grouped X y u η A Q I V (T β) (S β)) :
    (∫ β in Set.Icc (-w) w, qMass Q (T β) (S β)) ≤ 2*C/η^2*(X:ℝ)^(1-a/25) := by
  have hx1 : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx
  have hx0 := zero_lt_one.trans_le hx1
  apply (shell_integral_bound hw _ (fun β hβ => ⟨qMass_nonneg _ _ _,
    hp.grouped hC hx hA hm hη hη' hQ hQ' hI hV (ht β hβ)⟩)).trans
  calc
    _ ≤ 2*(X:ℝ)^(-1+u)*(C/η^2*(X:ℝ)^(2-a/10+11*u)) := by gcongr
    _ = 2*C/η^2*((X:ℝ)^(-1+u)*(X:ℝ)^(2-a/10+11*u)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
        (by positivity)

abbrev DivisorTuple := ℕ × ℕ × ℕ × ℕ × ℕ

def tupleProd (i : DivisorTuple) : ℕ :=
  i.1*(i.2.1*i.2.2.2.1)*(i.2.2.1*i.2.2.2.2)

def smallTuples (x r : ℝ) : Finset DivisorTuple :=
  let D := Icc 1 ⌊x^r⌋₊
  (D ×ˢ D ×ˢ D ×ˢ D ×ˢ D).filter (fun i => (tupleProd i:ℝ) ≤ x^r)

lemma smallTuples_card {x r u : ℝ} (hx : 1 ≤ x) (hr : r ≤ u) :
    ((smallTuples x r).card:ℝ) ≤ x^(5*u) := by
  have hx0 := zero_lt_one.trans_le hx
  have hc : ((Icc 1 ⌊x^r⌋₊).card:ℝ) ≤ x^u := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx hr)
  unfold smallTuples
  apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
  simp only [card_product, Nat.cast_mul]
  calc
    _ ≤ x^u*(x^u*(x^u*(x^u*x^u))) := by gcongr
    _ = _ := by
      simp only [← Real.rpow_add hx0]
      congr 1
      ring

lemma smallTuples_prod {x r u : ℝ} (hx : 1 ≤ x) (hr : r ≤ u) (i : DivisorTuple)
    (hi : i ∈ smallTuples x r) : 0 < tupleProd i ∧ (tupleProd i:ℝ) ≤ x^u := by
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  simp only [mem_product, mem_Icc] at hi
  obtain ⟨⟨h₀,_⟩,⟨h₁,_⟩,⟨h₂,_⟩,⟨ht₁,_⟩,⟨ht₂,_⟩⟩ := hi
  constructor
  · exact Nat.mul_pos (Nat.mul_pos h₀ (Nat.mul_pos h₁ ht₁)) (Nat.mul_pos h₂ ht₂)
  · exact hv.trans (Real.rpow_le_rpow_of_exponent_le hx hr)

/-- Complete retained-shell estimate following the common Poisson truncation.
The tuple components are (d₀,d₁,d₂,t₁,t₂). In Grouped, decompose the target
by tuples and verify ShellPiece for each gcd g. -/
theorem shell_integral_of_rational_sieve (hsieve : RationalSieve)
    {a y u : ℝ} (ha : 0 < a) (ha' : a ≤ 1/6) (hy : y ≤ 1/4+9*a/50)
    (hu : 0 < u) (hu' : u ≤ a/200) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : ℕ}, 1 ≤ X → ∀ {A : Finset ℤ}, (∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ)) →
      (X:ℝ)^a ≤ (A.card:ℝ) → ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      ∀ {r w : ℝ}, r ≤ u → 0 ≤ w → w ≤ (X:ℝ)^(-1+u) →
      ∀ {T : ℝ → ℕ → ℕ → ℂ} {S : ℝ → ℕ → Finset ℕ},
      (∀ β ∈ Set.Icc (-w) w, Grouped X y u η A X.sqrt (smallTuples X r) tupleProd (T β) (S β)) →
      (∫ β in Set.Icc (-w) w, qMass X.sqrt (T β) (S β)) ≤ C/η^2*(X:ℝ)^(1-a/25) := by
  obtain ⟨C,hC,hp⟩ := shell_point_of_rational_sieve hsieve ha ha' hy hu hu'
  refine ⟨2*C, by positivity, ?_⟩
  intro X hx A hA hm η hη hη' r w hr hw hw' T S ht
  have hx1 : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx
  exact hp.integrated hC hu' hx hA hm hη hη' (Nat.sqrt_pos.mpr hx)
    (Real.nat_sqrt_le_real_sqrt.trans_eq (Real.sqrt_eq_rpow X))
    (smallTuples_card hx1 hr) (smallTuples_prod hx1 hr) hw hw' ht

end
end WangSieve

end SourceWangShellIntegral
