import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Spectrum

section

/-!
From Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Moments,
Goldbach-Proofs contributors, revision f600e1b8 (Apache-2.0), and
Dyadic2kLitHighModulusGhClosure.Part013 by logtrusoul (Apache-2.0).
The collected row estimates keep the actual ratio R/T in the support.
-/
section

/-!
An L¹ bound for the suprema of the collected coefficients over each
dispersion row. The reconstruction and spacing inequalities come from
Dyadic2kLitHighModulusGhClosure.Part013. We collect the spacing weights
over four modulus coordinates before summing over the rows.
-/

noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus

def peakCost (B F R D K : ℕ) : ℝ :=
  (r3Tau (r3Height B F R D K) : ℝ)^4 *
    ((2 * (R : ℝ))^2 * (2 * (D : ℝ))^2 + (2 * B / ((R : ℝ) * D)) *
      ((2 * (R : ℝ))^2 * (1 + Real.log ((2 * R : ℕ) : ℝ))) *
      ((2 * (D : ℝ))^2 * (1 + Real.log ((2 * D : ℕ) : ℝ))))

namespace Peak

def pairs (M : ℕ) := Icc 1 (2*M) ×ˢ Icc 1 (2*M)
def row (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ := (q.1.1 * q.1.2, q.2.1.lcm q.2.2)
def mass (B R D : ℕ) (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  1 + 2 * (B:ℝ) / ((R:ℝ) * D) * (q.1.1.gcd q.1.2 : ℝ) * (q.2.1.gcd q.2.2 : ℝ)

def rowSum (B R D : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∑ q ∈ (pairs R ×ˢ pairs D).filter (fun q => row q = p), mass B R D q

theorem nonneg (B R D : ℕ) (p : ℕ × ℕ) : 0 ≤ rowSum B R D p :=
  sum_nonneg fun _ _ => by unfold mass; positivity

theorem total (B R D : ℕ) (V : Finset (ℕ × ℕ)) :
    ∑ p ∈ V, rowSum B R D p ≤
      (2 * (R : ℝ))^2 * (2 * (D : ℝ))^2 + (2 * B / ((R : ℝ) * D)) *
        ((2 * (R : ℝ))^2 * (1 + Real.log ((2 * R : ℕ) : ℝ))) *
        ((2 * (D : ℝ))^2 * (1 + Real.log ((2 * D : ℕ) : ℝ))) := by
  let T := pairs R ×ˢ pairs D
  let g (p : ℕ × ℕ) := (p.1.gcd p.2 : ℝ)
  have hsum (M : ℕ) : ∑ p ∈ pairs M, g p ≤
      (2 * (M : ℝ))^2 * (1 + Real.log ((2 * M : ℕ) : ℝ)) := by
    rw [pairs, sum_product]
    simpa only [g, Nat.cast_mul, Nat.cast_ofNat] using sum_gcd_Icc_le_log (2 * M)
  have hpos (M : ℕ) : 0 ≤ ∑ p ∈ pairs M, g p := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hto : ∀ q ∈ T, row q ∈ V ∪ T.image row :=
    fun _ hq => mem_union_right _ (mem_image_of_mem row hq)
  calc
    _ ≤ ∑ p ∈ V ∪ T.image row, rowSum B R D p :=
      sum_le_sum_of_subset_of_nonneg (subset_union_left) (fun p _ _ => nonneg B R D p)
    _ = ∑ q ∈ T, mass B R D q := sum_fiberwise_of_maps_to hto _
    _ = (2 * (R : ℝ))^2 * (2 * (D : ℝ))^2 +
        (2 * B / ((R : ℝ) * D)) * (∑ a ∈ pairs R, g a) * (∑ b ∈ pairs D, g b) := by
      rw [show T = pairs R ×ˢ pairs D by rfl, sum_product]
      change (∑ a ∈ pairs R, ∑ b ∈ pairs D, (1 + 2 * (B:ℝ) / ((R:ℝ)*D) * g a * g b)) = _
      simp_rw [sum_add_distrib]
      congr 1
      · simp only [sum_const, nsmul_eq_mul, mul_one, pairs, card_product, Nat.card_Icc,
          Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
        ring
      · simp_rw [← mul_sum]
        rw [← sum_mul, ← mul_sum]
    _ ≤ _ := by
      have h0 := (hpos R).trans (hsum R)
      exact add_le_add le_rfl (mul_le_mul
        (mul_le_mul_of_nonneg_left (hsum R) (by positivity)) (hsum D) (hpos D)
        (mul_nonneg (by positivity) h0))

theorem inner {B R D : ℕ} {A : Finset ℕ} {P : Finset (ℕ × ℕ)} {s : ℤ}
    {ξ : ℤ → ℕ × ℕ → ℂ} (hR : 0 < R) (hD : 0 < D)
    (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (i : DispersionIndex) (hi : i ∈ dispersionIndices (r3PhysicalModulusRows A P) B s) :
    ‖∑ p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
      (s * (i.r₂.gcd i.r₂' : ℤ) * i.k), r3Weight ξ i p‖ ≤ rowSum B R D (i.output 1).2 := by
  obtain ⟨_, h₁, h₂, _⟩ := r3_index hi
  have ha : i.r₁ ∈ Icc R (2*R) ∧ i.r₂ ∈ Icc D (2*D) := hP _ h₁
  have hb : i.r₁' ∈ Icc R (2*R) ∧ i.r₂' ∈ Icc D (2*D) := hP _ h₂
  have hc : (i.r₁*i.r₁').Coprime (i.r₂*i.r₂') := hX _ h₁ _ h₂
  have hm {X x : ℕ} (hx : 0 < X) (ha : x ∈ Icc X (2*X)) : x ∈ Icc 1 (2*X) :=
    mem_Icc.mpr ⟨hx.trans_le (mem_Icc.mp ha).1, (mem_Icc.mp ha).2⟩
  let q := ((i.r₁,i.r₁'),(i.r₂,i.r₂'))
  have hq : q ∈ (pairs R ×ˢ pairs D).filter (fun q => row q = (i.output 1).2) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hm hR ha.1,hm hR hb.1⟩,
      mem_product.mpr ⟨hm hD ha.2,hm hD hb.2⟩⟩, rfl⟩
  let u := i.r₁ * i.r₂
  let v := i.r₁' * i.r₂'
  let k := s * (i.r₂.gcd i.r₂' : ℤ) * i.k
  have hu : R * D ≤ u := Nat.mul_le_mul (mem_Icc.mp ha.1).1 (mem_Icc.mp ha.2).1
  have h₀ : 0 < u := (Nat.mul_pos hR hD).trans_le hu
  calc
    _ ≤ ∑ _ ∈ dispersionFrequencyPairs B u v k, (1:ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum (r3_norm_weight hξ i hi))
    _ = ((dispersionFrequencyPairs B u v k).card : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ((2 * B / (u / u.gcd v) + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (dispersionFrequencyPairs_card_le B h₀ k)
    _ ≤ 1 + 2 * B / ((R:ℝ) * D) * (u.gcd v : ℝ) :=
      dispersionSpacing_le B (by positivity) (by exact_mod_cast hu)
    _ = mass B R D q := by
      dsimp only [mass,q,u,v]
      rw [dispersion_gcd_product_of_coprime hc, Nat.cast_mul, mul_assoc]
    _ ≤ rowSum B R D (i.output 1).2 :=
      single_le_sum (f := mass B R D) (fun _ _ => by unfold mass; positivity) hq

end Peak

theorem peak {F R D K : ℕ} (hR : 0 < R) (hD : 0 < D) (hK : R ≤ K * D)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ)) {s : ℤ} (_hs : s ≠ 0)
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    ∃ peak : ℕ × ℕ → ℝ,
      (∀ p ∈ r3Rows (r3J B A P s), 0 ≤ peak p) ∧
      (∀ p ∈ r3Rows (r3J B A P s), ∀ n ∈ r3Heights (r3J B A P s) p,
        ‖r3DispRight (r3β B A P s ξ) p n‖ ≤ peak p) ∧
      (∑ p ∈ r3Rows (r3J B A P s), peak p) ≤ peakCost B F R D K := by
  let X := r3Height B F R D K
  let S := dispersionIndices (r3PhysicalModulusRows A P) B s
  let β := r3β B A P s ξ
  let C : ℝ := (r3Tau X : ℝ)^4
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨fun p => C * Peak.rowSum B R D p, fun p _ => mul_nonneg hC (Peak.nonneg B R D p), ?_, ?_⟩
  · intro p _ n hn
    obtain ⟨j,hslot,rfl⟩ := mem_image.mp hn
    obtain ⟨hj,rfl⟩ := mem_filter.mp hslot
    rw [r3DispRight,norm_star]
    change ‖β j‖ ≤ C * Peak.rowSum B R D j.2
    let V := S.filter (fun i => i.output 1 = j)
    obtain ⟨h₁, h₂, hρ, hσ, _⟩ := r3_support hR hD hK B A P s hF hP hX j hj
    obtain ⟨hρ₀, hρ₁⟩ := mem_Icc.mp hρ
    obtain ⟨hσ₀, hσ₁⟩ := mem_Icc.mp hσ
    have hy := h₂.trans (Nat.mul_le_mul_left _ hσ₁)
    have hty := r3Tau_bound (X := X) h₁ (by unfold X r3Height; omega)
    have htρ := r3Tau_bound (X := X) ((pow_pos hR 2).trans_le hρ₀) (by unfold X r3Height; omega)
    have htσ := r3Tau_bound (X := X) (hD.trans_le hσ₀) (by unfold X r3Height; omega)
    have hv : V.card ≤ (r3Tau X)^4 := by
      refine (dispersionReconstruction_card_le V (by decide : 0 < 1) j.1 j.2.1 j.2.2 ?_ ?_
        h₁.ne' ((pow_pos hR 2).trans_le hρ₀).ne' (hD.trans_le hσ₀).ne').trans ?_
      · intro i hi
        obtain ⟨hf,hp,_⟩ := r3_index (mem_filter.mp hi).1
        exact ⟨(mem_Icc.mp (hF hf)).1,hR.trans_le (mem_Icc.mp (hP _ hp).1).1⟩
      · intro i hi
        exact (mem_filter.mp hi).2
      · exact (Nat.mul_le_mul hty (Nat.mul_le_mul htρ (Nat.mul_le_mul htσ htσ))).trans_eq (by ring)
    calc
      _ ≤ ∑ _ ∈ V, Peak.rowSum B R D j.2 := by
        unfold β r3β dispersionCollectedCoefficient
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i hi
        have h := Peak.inner hR hD hP hX hξ i (mem_filter.mp hi).1
        rw [(mem_filter.mp hi).2] at h
        exact h
      _ = (V.card : ℝ) * Peak.rowSum B R D j.2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; exact_mod_cast hv) (Peak.nonneg B R D _)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (Peak.total B R D _) hC

end WangS3.Geo
end

end

section

/-!
Exponent bookkeeping for the row suprema and the square sum.
We use the slow factors of Part019 and the spacing assumption on B.
-/

noncomputable section
namespace WangS3.Geo
open Goldbach.Dyadic2k.HighModulus

private theorem peak_log {H k J X : ℕ} [R6Large H] (hl : R6Slow H k J) (hX : 0 < X)
    (hx : R6Up H X 2) : R6Up H (1+Real.log X) (3*r6ι) := by
  have h₁ : (X:ℝ) ≤ (H:ℝ)^2 := by simpa only [Real.rpow_two] using hx.le
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow, Nat.cast_ofNat] at h₂
  have h₃ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hl.log).of_le
    (Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX)) h₂
  exact ((r6_unit H).plus h₃ (by linarith [r6_ιpos]) le_rfl).raise (by linarith)

theorem peak_cost_bound {H k J B F R D K : ℕ} [R6Large H] {r t b f : ℝ}
    (hl : R6Slow H k J) (hr : (H:ℝ)^r = R) (ht : (H:ℝ)^t = D)
    (hr1 : r ≤ 1) (ht1 : t ≤ 1) (hb : R6Up H B b) (hf : R6Up H F f)
    (hsp : b ≤ r+t) (hh : R6Up H (r3Height B F R D K) 10) :
    R6Up H (peakCost B F R D K) (2*(r+t)+100*r6ι) ∧
      R6Up H (Real.sqrt (r3Energy B F R D K)) (r+t+b+f/2+100*r6ι) := by
  have hR := r6_from_eq hr
  have hD := r6_from_eq ht
  have hX := hl.tau _ hh
  have h2 := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₁ := h2.times hR
  have h₂ := h2.times hD
  have h₃ := h2.times hb
  have hr' : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq hr)
  have ht' : 0 < D := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq ht)
  have h₄ := peak_log (X := 2*R) hl (by positivity)
    (by push_cast; exact h₁.raise (by unfold r6ι; linarith))
  have h₅ := peak_log (X := 2*D) hl (by positivity)
    (by push_cast; exact h₂.raise (by unfold r6ι; linarith))
  have h₆ := (h₁.power 2).times (h₂.power 2)
  have h₇ := ((h₃.over (r6_lower_mul hr.le ht.le)).times
    ((h₁.power 2).times h₄)).times ((h₂.power 2).times h₅)
  have h₈ := h₆.plus h₇ (c := 2*r+2*t+11*r6ι)
    (by norm_num; linarith [r6_ιpos]) (by norm_num; linarith)
  constructor
  · exact ((hX.power 4).times h₈).raise (by norm_num; linarith [r6_ιpos])
  · have h₉ := ((hX.power 4).times ((hf.times (h₃.power 2)).times h₈)).root
    exact h₉.raise (by norm_num; linarith [r6_ιpos])

end WangS3.Geo
end

end

end

section

/-!
The square uses independent physical lengths after transferring the
first and part of the second convolution factors. The kernel is that of
WeakChenLi2026S1SieveLower.Boxes.Square, Goldbach-Proofs contributors,
revision f600e1b8 (Apache-2.0).
-/

noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus WeakChenS1.Geo

def saving (a : ℝ) := 21/2*r6η-a

def price (n c r t a : ℝ) := n+c+2*r+2*t-saving a

structure Room (n c r t a f b : ℝ) : Prop where
  r₀ : 0 ≤ r
  rt : r ≤ t
  product : r+t ≤ 2481/10000
  c₀ : 1/3-1/1000 ≤ c
  cn : c ≤ n
  n₁ : n ≤ 65/100
  balance : n+r=c+t
  aux : a=0 ∨ a=4*r6η
  f₀ : 0 ≤ f
  b₀ : 0 ≤ b
  diag : f+b-a ≤ r+t-saving a-300*r6ι
  zero : f+2*b-a ≤ c-1/1000
  second : (r+t)/2+b+f/2 ≤ 24890/100000
  scale : 1+f+b+a ≤ n+c+r+t+20*r6η

structure Frame (H N C R T e F B : ℕ) (n c r t a f b : ℝ) : Prop extends Room n c r t a f b where
  hn : (H:ℝ)^n = N
  hc : (H:ℝ)^c = C
  hr : (H:ℝ)^r = R
  ht : (H:ℝ)^t = T
  el : (H:ℝ)^a ≤ e
  eu : R6Up H e (a+2*r6ι)
  hF : R6Up H F f
  hB : R6Up H B b

structure Rows (L R T e : ℕ) (P : Finset (ℕ × ℕ)) : Prop where
  coords : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc T (4*T)
  arith : ∀ r ∈ P, Odd r.1 ∧ Odd r.2 ∧ r.1.Coprime e ∧ r.2.Coprime e ∧
    L.Coprime r.1 ∧ L.Coprime r.2 ∧ r.1.Coprime r.2

def slot (C e : ℕ) := (Icc C (4*C)).filter fun c => e.Coprime c

def physical (L N C e F B : ℕ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
    (r3Congruent e (slot C e) (Ioc N (8*N))) P ξ (fun _ => 1)

def Claim (H : ℕ) : Prop :=
  ∀ {L N C R T e F B : ℕ} {n c r t a f b : ℝ} {P : Finset (ℕ × ℕ)},
    H ≤ 2*L → L ≤ H → Odd e → (e = 1 ∨ e.Prime) →
    Frame H N C R T e F B n c r t a f b → Rows L R T e P →
    ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1) →
      physical L N C e F B P ξ ≤ (H:ℝ)^(price n c r t a)

end WangS3.Geo
end

end

section

/-!
The row support proof follows Part013 by logtrusoul, Apache-2.0.
Keeping the ratio of the two row lengths prevents a loss in the
Bessel scale after transferring a truncated right factor.
-/
noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus
theorem magnitude_le (r : DispersionModulusRow) (B R T : ℕ) (sign : ℤ)
    {p : ℤ × ℤ} (hp : p ∈ r.signedPairs B sign) (hr₂ : 0 < r.r₂)
    (h₁ : r.r₁ * T ≤ 2 * R * r.r₂') (h₂ : r.r₁' * T ≤ 2 * R * r.r₂) :
    r.magnitude p * T ≤ 4 * B * R * r.r₂.lcm r.r₂' := by
  have hbox : p ∈ (Icc (-(B : ℤ)) B ×ˢ Icc (-(B : ℤ)) B) := by
    exact (mem_filter.mp (mem_filter.mp hp).1).1
  have hh : p.1.natAbs ≤ B := by have := mem_Icc.mp (mem_product.mp hbox).1; omega
  have hh' : p.2.natAbs ≤ B := by have := mem_Icc.mp (mem_product.mp hbox).2; omega
  let g := r.r₂.gcd r.r₂'
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hr₂
  have hkg : r.magnitude p * g =
      (p.1 * ((r.r₁' * r.r₂' : ℕ) : ℤ) - p.2 * ((r.r₁ * r.r₂ : ℕ) : ℤ)).natAbs := by
    change (dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' p.1 p.2).natAbs *
      (r.r₂.gcd r.r₂') = _
    rw [← show ((r.r₂.gcd r.r₂' : ℕ) : ℤ).natAbs = r.r₂.gcd r.r₂' by simp,
      ← Int.natAbs_mul, dispersionSignedFrequency_mul_gcd]
  apply Nat.le_of_mul_le_mul_right (c := g) (hc := hg)
  calc
    r.magnitude p * T * g = (p.1 * ((r.r₁' * r.r₂' : ℕ) : ℤ) -
      p.2 * ((r.r₁ * r.r₂ : ℕ) : ℤ)).natAbs * T := by rw [mul_right_comm, hkg]
    _ ≤ (B * (r.r₁' * r.r₂') + B * (r.r₁ * r.r₂)) * T := by
      apply Nat.mul_le_mul_right
      refine (Int.natAbs_sub_le _ _).trans ?_
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hh) (Nat.mul_le_mul_right _ hh')
    _ = B * ((r.r₁' * T) * r.r₂') + B * ((r.r₁ * T) * r.r₂) := by ring
    _ ≤ B * ((2 * R * r.r₂) * r.r₂') + B * ((2 * R * r.r₂') * r.r₂) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₂))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁))
    _ = (4 * B * R * r.r₂.lcm r.r₂') * g := by
      rw [mul_assoc (4 * B * R), Nat.lcm_mul_gcd]
      ring

 
 
theorem support {F R D : ℕ} (hD : 0 < D)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ)) (sign : ℤ) (hF : A ⊆ Icc 1 F)
    (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2)) :
    ∀ j ∈ r3J B A P sign, 0 < j.1 ∧ j.1 * D ≤ 4 * F * B * R * j.2.2 ∧
      j.2.1 ∈ Icc (R ^ 2) (4 * R ^ 2) ∧ j.2.2 ∈ Icc D (4 * D ^ 2) ∧
      j.2.1.Coprime j.2.2 := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  obtain ⟨r, hr, hir⟩ := mem_biUnion.mp hi
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hir
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  obtain ⟨hf₀, hr₁, hr₂⟩ := mem_r3PhysicalModulusRows.mp hr
  have hf := hF hf₀
  obtain ⟨h₁, h₂⟩ := hP _ hr₁
  obtain ⟨h₁', h₂'⟩ := hP _ hr₂
  have h₀ : 0 < r.r₂ := hD.trans_le (mem_Icc.mp h₂).1
  have h₀' : 0 < r.r₂' := hD.trans_le (mem_Icc.mp h₂').1
  have hk₀ : 0 < r.magnitude p := by
    have hsign := (mem_filter.mp hp).2
    apply Int.natAbs_pos.mpr
    intro hzero
    rw [hzero, mul_zero] at hsign
    exact (lt_irrefl 0) hsign
  have hcross {x y : ℕ} (hx : x ∈ Icc R (2 * R)) (hy : y ∈ Icc D (2 * D)) :
      x * D ≤ 2 * R * y := Nat.mul_le_mul (mem_Icc.mp hx).2 (mem_Icc.mp hy).1
  have hkm := magnitude_le r B R D sign hp h₀ (hcross h₁ h₂') (hcross h₁' h₂)
  have hd : r.r₂.lcm r.r₂' ∣ r.r₂ * r.r₂' := Nat.lcm_dvd
    (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hscale (x : ℕ) : (2 * x) * (2 * x) = 4 * x ^ 2 := by ring
  simp only [DispersionModulusRow.index, DispersionIndex.output, one_mul]
  refine ⟨Nat.mul_pos (mem_Icc.mp hf).1 hk₀, ?_, mem_Icc.mpr ⟨?_, ?_⟩,
    mem_Icc.mpr ⟨?_, ?_⟩, (hX _ hr₁ _ hr₂).coprime_dvd_right hd⟩
  · calc
      _ = r.f * (r.magnitude p * D) := mul_assoc _ _ _
      _ ≤ F * (4 * B * R * r.r₂.lcm r.r₂') := Nat.mul_le_mul (mem_Icc.mp hf).2 hkm
      _ = _ := by ring
  · rw [pow_two]
    exact Nat.mul_le_mul (mem_Icc.mp h₁).1 (mem_Icc.mp h₁').1
  · rw [← hscale]
    exact Nat.mul_le_mul (mem_Icc.mp h₁).2 (mem_Icc.mp h₁').2
  · exact (mem_Icc.mp h₂).1.trans
      (Nat.le_of_dvd (Nat.lcm_pos h₀ h₀') (Nat.dvd_lcm_left _ _))
  · rw [← hscale]
    exact (Nat.le_of_dvd (Nat.mul_pos h₀ h₀') hd).trans
      (Nat.mul_le_mul (mem_Icc.mp h₂).2 (mem_Icc.mp h₂').2)

end WangS3.Geo
end

end

section

/-!
Arithmetic of the transferred row lengths.  The exponent b includes the
rounding of the harmonic cutoff.  In particular the cutoff may equal one.
-/

noncomputable section
namespace WangS3.Geo
open Goldbach.Dyadic2k.HighModulus

def orderExp (ν q x y z : ℝ) :=
  max 0 (2*(q+x+y+z)-1+(ν-q)+r6η+10*r6ι) + r6ι

structure Ratios (ν q x y z a : ℝ) : Prop where
  ν₀ : 333/1000 ≤ ν
  ν₁ : ν ≤ 1/2
  q₁ : q ≤ ν-1/100000
  x₀ : 0 ≤ x
  y₀ : 0 ≤ y
  z₀ : 0 ≤ z
  aux : a = 0 ∨ a = 4*r6η
  lower : 499989/1000000 ≤ q+x+y+z
  upper : q+x+y+z ≤ 582505/1000000
  span : ν+x+y+z ≤ 58318/100000
  main : 2*x+y ≤ 1-2*ν-5/100000 ∨ x=0 ∧ y=0 ∧ a=4*r6η ∧ q ≤ ν-1/8000
  spectral : y/2+z ≤ 83051/1000000 ∨
    (y/2+z ≤ 12401/100000 ∧
     y/2+z+2*(q+x+y+z)-1+3/2*(ν-q) ≤ 24889/100000)

namespace Ratios
variable {ν q x y z a : ℝ} (h : Ratios ν q x y z a)
include h

theorem span_cost : 2*(q+x+y+z)-1+3/2*(ν-q) ≤ 165840/1000000 := by
  rcases h.spectral with he|⟨he,hg⟩
  · rcases h.main with hm|⟨hx,hy,_⟩
    · linarith only [he,hm,h.upper]
    · linarith only [hx,hy,h.ν₁,he,h.upper]
  · by_cases hx : y/2+z ≤ 83051/1000000
    · rcases h.main with hm|⟨hy,hz,_⟩
      · linarith only [hx,hm,h.upper]
      · linarith only [hy,hz,h.ν₁,hx,h.upper]
    · linarith only [hx,hg]

theorem first_cost {f b : ℝ} : f = ν-q-a → b = orderExp ν q x y z →
    f+b-a ≤ z+(y+z)-saving a-300*r6ι := by
  rintro rfl rfl
  unfold orderExp saving
  have ht := h.main
  have ha := h.aux
  have hl := h.lower
  have hν := h.ν₁
  have hq := h.q₁
  have h₀ : 0 ≤ a := by rcases ha with rfl|rfl <;> norm_num [r6η]
  unfold r6η at ht
  unfold r6η r6ι
  rcases ht with ht|⟨hx,hy,he,hq'⟩ <;>
    rw [max_def] <;> split <;> linarith

theorem zero_cost :
    ν-q-a+2*orderExp ν q x y z-a ≤ ν+x-1/1000 := by
  have ha : 0 ≤ a := by rcases h.aux with rfl|rfl <;> norm_num [r6η]
  unfold orderExp r6η r6ι
  rw [max_def]
  split <;> linarith only [h.x₀,h.ν₀,h.span_cost,h.lower,h.span,ha]

theorem second_cost :
    (z+(y+z))/2 + orderExp ν q x y z + (ν-q-a)/2 ≤ 24890/100000 := by
  have ha : 0 ≤ a := by rcases h.aux with rfl|rfl <;> norm_num [r6η]
  unfold orderExp r6η r6ι
  have h₁ := h.span_cost
  have h₂ := h.lower
  have h₃ := h.span
  rcases h.spectral with h|⟨h,h'⟩ <;> rw [max_def] <;> split <;> linarith

theorem scale_cost :
    1+(ν-q-a)+orderExp ν q x y z+a ≤ (ν+x+y)+(ν+x)+z+(y+z)+20*r6η := by
  unfold orderExp r6η r6ι
  rw [max_def]
  split <;> linarith only [h.lower,h.q₁]

theorem room : Room (ν+x+y) (ν+x) z (y+z) a (ν-q-a) (orderExp ν q x y z) := by
  refine ⟨h.z₀,by linarith only [h.y₀],?_,by linarith only [h.ν₀,h.x₀],
    by linarith only [h.y₀],by linarith only [h.span,h.z₀],by ring,h.aux,?_,?_,
    h.first_cost rfl rfl,h.zero_cost,h.second_cost,h.scale_cost⟩
  · rcases h.spectral with h|⟨h,_⟩ <;> linarith
  · have hu := h.q₁
    rcases h.aux with h|h <;> norm_num [r6η] at h <;> linarith
  · unfold orderExp
    exact add_nonneg (le_max_left _ _) r6_ιpos.le

end Ratios
end WangS3.Geo
end

end

section

/-!
Adapted from Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Square,
Goldbach-Proofs contributors, revision f600e1b8 (Apache-2.0), and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0). We allow
unequal row lengths R ≤ T and independent physical sizes N and C,
retaining a factor R/T in the height in the Bessel argument.
-/

noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus

structure RangeAt (H N R T e F B C : ℕ) : Prop where
  emax : (e:ℝ) ≤ (H:ℝ)^(1/100000:ℝ)
  level : (((4*R^2)*(e*(4*T^2)):ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ)
  height : 4*F*B*1*(4*T^2) ≤ H
  M : r6DispM N e C T ((H:ℝ)^r6η) ≤ H
  cmax : C ≤ H^3
  scale : 2048 * (H:ℝ) * (H:ℝ)^r6η * e * F * B * ((R:ℝ)/T) /
       (N*C*(R:ℝ)^2) ≤ (H:ℝ)^(1/10000:ℝ)
  dual : 2 * (H:ℝ)^r6η ≤ (H:ℝ)^(1/100000:ℝ)

end WangS3.Geo
end

/-!
The level, height, and two test-function scales of a completed box.
The constants are chosen independently of the row and the frequency block.
-/

noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable {H L N R T e F B C ρ σ z : ℕ} {U V : ℝ} {τ : ℤ}

theorem RangeAt.level_le (h : RangeAt H N R T e F B C)
    (hρ : ρ ≤ 4*R^2) (hσ : σ ≤ 4*T^2) (hz : z ≤ e) :
    ((ρ*(z*σ):ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) :=
  le_trans (Nat.cast_le.mpr (Nat.mul_le_mul hρ (Nat.mul_le_mul hz hσ))) h.level

theorem RangeAt.dual_le (h : RangeAt H N R T e F B C)
    (he : 0 < e) (hc : 0 < C) (hN : 0 < N) (hσ : 0 < σ) (hz : 0 < z)
    (hτ : τ = 1 ∨ τ = -1) (hu : 0 ≤ U) (hu' : U ≤ r6DispY N e C ((H:ℝ)^r6η) σ) :
    |dualScale τ e (z*σ) ((C:ℝ)/z) N U| ≤ (H:ℝ)^(1/100000:ℝ) := by
  have ht : |(τ:ℝ)| = 1 := by rcases hτ with rfl|rfl <;> norm_num
  unfold dualScale
  rw [abs_div,abs_mul,abs_mul,ht,one_mul,abs_of_nonneg hu,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by positivity)]
  refine le_trans ?_ h.dual
  unfold r6DispY at hu'
  push_cast at hu' ⊢
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg N))
    (by positivity)).trans_eq ?_
  field_simp

theorem RangeAt.x_le (h : RangeAt H N R T e F B C)
    (hL : L ≤ H) (hc : 0 < C) (hN : 0 < N) (hR : 0 < R)
    (hT : 0 < T) (hρ : R^2 ≤ ρ) (hσ : 0 < σ) (hz : 0 < z)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hu' : U ≤ r6DispY N e C ((H:ℝ)^r6η) σ)
    (hv' : V ≤ ((4*F*B*R*σ:ℕ):ℝ) / T) :
    xScale ρ (z*σ) 0 ((C:ℝ)/z) U ((L:ℝ)*V) ≤ (H:ℝ)^(1/20000:ℝ) := by
  have hρ₁ : 0 < ρ := (pow_pos hR _).trans_le hρ
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (1/20000:ℝ) * ((2:ℕ):ℝ) = 1/10000 by norm_num]
  refine le_trans ?_ h.scale
  unfold xScale
  rw [pow_zero,one_mul,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have hπ : (4*Real.pi)^2 ≤ (256:ℝ) :=
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by norm_num : (0:ℝ) ≤ 4)) 2).trans
      (by norm_num)
  have hnum := mul_le_mul hπ
    (mul_le_mul hu' (mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hL) hv' hv (by positivity))
      (by positivity) (by unfold r6DispY;positivity)) (by positivity) (by norm_num)
  refine (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans ?_
  unfold r6DispY
  push_cast
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ = 2048 * (H:ℝ) * (H:ℝ)^r6η * e * F * B * ((R:ℝ)/T) /
       (N*C*(ρ:ℝ)) := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hρ) (by positivity)

end WangS3.Geo
end

/-!
Row-wise removal of the coprimality mask and reassembly of the rectangular
frequency blocks. The dyadic identities and mask removal follow Part015
of Dyadic2kLitHighModulusGhClosure (Apache-2.0).
-/

noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

structure Narrow (L R T e : ℕ) (P : Finset (ℕ × ℕ)) : Prop where
  coords : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc T (2*T)
  arith : ∀ r ∈ P, Odd r.1 ∧ Odd r.2 ∧ r.1.Coprime e ∧ r.2.Coprime e ∧
    L.Coprime r.1 ∧ L.Coprime r.2 ∧ r.1.Coprime r.2

structure Row (L R T e ρ σ : ℕ) : Prop where
  rho : ρ ∈ Icc (R^2) (4*R^2)
  sigma : σ ∈ Icc T (4*T^2)
  rhoOdd : Odd ρ
  sigmaOdd : Odd σ
  prime : ρ.Coprime (e*σ)
  target : L.Coprime (ρ*σ)

structure Window (H L N R T e F B C : ℕ) : Prop extends RangeAt H N R T e F B C where
  complete : WeakChenS1.Geo.wide_CompleteAt H
  delta : 0 < (H:ℝ)^r6η
  low : H ≤ 2*L
  high : L ≤ H
  npos : 0 < N
  rpos : 0 < R
  tpos : 0 < T
  cpos : 0 < C
  odd : Odd e
  aux : e = 1 ∨ e.Prime
  size : R ≤ 1*T

variable {H L N R T e F B C ρ σ k : ℕ} {s τ : ℤ} {A : Finset ℕ}
  {P : Finset (ℕ × ℕ)} {U V : ℝ}

theorem Narrow.restrict {P' : Finset (ℕ × ℕ)} (h : Narrow L R T e P) (hp : P' ⊆ P) :
    Narrow L R T e P' :=
  ⟨fun r hr => h.coords r (hp hr),fun r hr => h.arith r (hp hr)⟩

theorem Window.row (h : Window H L N R T e F B C) (hp : Narrow L R T e P)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ha : A ⊆ Icc 1 F) {p : ℕ × ℕ} (hr₀ : p ∈ r3Rows (r3J B A P s)) :
    Row L R T e p.1 p.2 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr₀
  obtain ⟨_,_,h₁,h₂,hc⟩ := r3_support h.rpos h.tpos h.size B A P s ha hp.coords hx j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  obtain ⟨r, hr, hir⟩ := mem_biUnion.mp hi
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hir
  obtain ⟨q, _, rfl⟩ := mem_image.mp hu
  obtain ⟨_,hr₁,hr₂⟩ := mem_r3PhysicalModulusRows.mp hr
  obtain ⟨ho₁,ho₂,he₁,_,hl₁,hl₂,_⟩ := hp.arith _ hr₁
  obtain ⟨ho₁',ho₂',he₁',_,hl₁',hl₂',_⟩ := hp.arith _ hr₂
  have hd : r.r₂.lcm r.r₂' ∣ r.r₂ * r.r₂' := Nat.lcm_dvd
    (dvd_mul_right _ _) (dvd_mul_left _ _)
  exact ⟨h₁,h₂,ho₁.mul ho₁',(ho₂.mul ho₂').of_dvd_nat hd,(he₁.mul_left he₁').mul_right hc,
    (hl₁.mul_right hl₁').mul_right ((hl₂.mul_right hl₂').coprime_dvd_right hd)⟩

def geoFactor (H C : ℕ) : ℝ := (H:ℝ)^(-(249/1000:ℝ)) * C

def modeCap (H N e C T : ℕ) := r6DispM N e C T ((H:ℝ)^r6η)

def rowCost (H N R T e C : ℕ) (Z Y : ℝ) :=
  geoFactor H C * (4*(R:ℝ)*T*Z + Real.sqrt (modeCap H N e C T) * Real.sqrt Y)

theorem rowCost_nn (H N R T e C : ℕ) {Z : ℝ} (hz : 0 ≤ Z) (Y : ℝ) :
    0 ≤ rowCost H N R T e C Z Y := by unfold rowCost geoFactor; positivity

theorem unmask {S D : Finset ℕ} {a b : ℕ → ℂ} {Z : ℝ} (he : e = 1 ∨ e.Prime)
    (hz : 0 ≤ Z) (h : ∀ z : ℕ, z = 1 ∨ z = e →
      Real.sqrt ρ * ‖r6CompleteBox L ρ σ e N C z s τ S D a b‖ ≤ Z) :
    Real.sqrt ρ * ‖r3GeoBox ρ σ s τ L (r5CSlot C e) S D (r5GeoTest e σ C N τ) a b‖ ≤ 2*Z := by
  have h₁ := h 1 (Or.inl rfl)
  rw [r6_complete_one] at h₁
  rcases he with rfl|hp
  · have hu : r5CSlot C 1 = Icc C (2*C) := by simp [r5CSlot]
    rw [hu]
    exact h₁.trans (by linarith)
  · rw [r5CSlot,r5GeoTest,r3_box_prime_physical hp]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_add,two_mul Z]
    exact add_le_add h₁ (h e (Or.inr rfl))

theorem Window.box [NeZero e] (h : Window H L N R T e F B C)
    (hr : Row L R T e ρ σ) (hs : s = 1 ∨ s = -1) (ht : τ = 1 ∨ τ = -1)
    (S D : Finset ℕ) (hS : freqBox S U) (hD : freqBox D V)
    (hm : ∀ m ∈ S, m ≤ ⌊r6DispY N e C ((H:ℝ)^r6η) σ⌋₊)
    (hn : ∀ n ∈ D, n ≤ 4*F*B*1*σ ∧ n*T ≤ 4*F*B*R*σ)
    (b : ℕ → ℂ) {Z : ℝ} (hz : 0 ≤ Z) (hb : ∀ n ∈ D, ‖b n‖ ≤ Z) :
    Real.sqrt ρ * ‖r3GeoBox ρ σ s τ L (r5CSlot C e) S D (r5GeoTest e σ C N τ)
      (r3DispLeft e σ τ) b‖ ≤ 2 * rowCost H N R T e C Z (coeffSq D b) := by
  have hcost := rowCost_nn H N R T e C hz (coeffSq D b)
  rcases S.eq_empty_or_nonempty with rfl|⟨m,hmm⟩
  · simpa only [r3GeoBox,sum_empty,norm_zero,mul_zero] using
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hcost)
  rcases D.eq_empty_or_nonempty with rfl|⟨n,hnn⟩
  · simpa only [r3GeoBox,sum_empty,sum_const_zero,norm_zero,mul_zero] using
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hcost)
  have hu := (hS.2 m hmm).1.le
  have hv := (hD.2 n hnn).1.le.trans (Nat.cast_le.mpr (hn _ hnn).1)
  have hv' : V ≤ ((4*F*B*R*σ:ℕ):ℝ) / T := by
    refine (hD.2 n hnn).1.le.trans ((le_div_iff₀ (Nat.cast_pos.mpr h.tpos)).mpr ?_)
    exact_mod_cast (hn _ hnn).2
  have hu₀ : 0 ≤ U := le_trans (by norm_num) hS.1
  have hv₀ : 0 ≤ V := le_trans (by norm_num) hD.1
  have hH := (mem_Icc.mp hr.sigma).2
  have hm₁ := hm m hmm
  have hum : U ≤ modeCap H N e C T := hu.trans (Nat.cast_le.mpr (hm₁.trans
    (Nat.floor_mono (r6_Y_mono N e C h.delta hH))))
  have hu' := hu.trans ((Nat.cast_le.mpr hm₁).trans (Nat.floor_le (by unfold r6DispY;positivity)))
  have hs' : |s| = 1 := by rcases hs with rfl|rfl <;> simp
  have ht' : |τ| = 1 := by rcases ht with rfl|rfl <;> simp
  apply unmask h.aux hcost
  intro z hzcase
  have hz₀ : 0 < z := by rcases hzcase with rfl|rfl;exact one_pos;exact h.odd.pos
  have hze : z ≤ e := by rcases hzcase with rfl|rfl;exact h.odd.pos;exact le_rfl
  have hcop : ρ.Coprime (z*σ) := by
    rcases hzcase with rfl|rfl
    · simpa using (Nat.coprime_mul_iff_right.mp hr.prime).2
    · exact hr.prime
  have hσ := hr.sigmaOdd.pos
  refine (h.complete L ρ σ e N C z s τ U V h.low h.high hr.rhoOdd hr.sigmaOdd h.odd hcop
    hr.target hzcase h.emax (h.level_le (mem_Icc.mp hr.rho).2 hH hze)
    h.npos h.cpos h.cmax hs' ht' (hum.trans (Nat.cast_le.mpr h.M))
    (hv.trans (Nat.cast_le.mpr ((Nat.mul_le_mul_left _ hH).trans h.height)))
    (h.x_le h.high h.cpos h.npos h.rpos h.tpos (mem_Icc.mp hr.rho).1 hσ hz₀ hu₀ hv₀ hu' hv')
    (h.dual_le h.odd.pos h.cpos h.npos hσ hz₀ ht hu₀ hu') S D hS hD
    (r3DispLeft e σ τ) b Z hz (fun m _ => (r3_left_norm e σ τ m).le) hb).trans ?_
  have hq : Real.sqrt ((ρ*σ:ℕ):ℝ) ≤ 4*R*T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hi := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul (mem_Icc.mp hr.rho).2 hH)
    push_cast at hi
    push_cast
    exact hi.trans_eq (by ring)
  unfold rowCost geoFactor
  gcongr

end WangS3.Geo
end

end

section

/-!
Adapted from Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Square,
Goldbach-Proofs contributors, revision f600e1b8 (Apache-2.0), and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0). We allow
unequal row lengths R ≤ T and independent physical sizes N and C,
retaining a factor R/T in the height in the Bessel argument.
-/


noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus

/-- A block of height (N,2N] and second row length [T,2T].
The larger support in Claim is assembled from six such blocks. -/
structure Sizes (H N X R T e F B : ℕ) (n c r t a f b : ℝ) : Prop where
  hn : (H:ℝ)^n = N
  hc : (H:ℝ)^c = X
  hr : (H:ℝ)^r = R
  ht : (H:ℝ)^t = T
  el : (H:ℝ)^a ≤ e
  eu : R6Up H e (a+2*r6ι)
  hF : R6Up H F f
  hB : R6Up H B b
  r₀ : 0 ≤ r
  rt : r ≤ t
  product : r+t ≤ 2483/10000
  c₀ : 1/3-1/1000 ≤ c
  cn : c ≤ n
  n₁ : n ≤ 66/100
  balance : c+t ≤ n+r+r6ι
  aux : 0 ≤ a ∧ a ≤ 4*r6η
  f₀ : 0 ≤ f
  b₀ : 0 ≤ b
  diag : f+b-a ≤ r+t-saving a-300*r6ι
  zero : f+2*b-a ≤ c-1/1000
  second : (r+t)/2+b+f/2 ≤ 24891/100000
  scale : 1+f+b+a ≤ n+c+r+t+20*r6η

variable {H N X R T e F B C : ℕ} {n c r t a f b : ℝ}
variable (h : Sizes H N X R T e F B n c r t a f b)

namespace Sizes

include h

theorem band : b ≤ r+t := by
  have hv := h.diag
  unfold saving r6ι r6η at hv
  have hu := h.aux.2
  unfold r6η at hu
  linarith only [h.f₀,hu,hv]

theorem height_cost : f+b+2*t ≤ 4/5 := by
  have hv := h.diag
  unfold saving r6ι r6η at hv
  have hu := h.aux.2
  unfold r6η at hu
  linarith only [h.r₀,hu,hv,h.product]

variable [hh : R6Large H]

theorem center (hc : C ∈ r5Centers X) :
    0 < C ∧ (H:ℝ)^(c-r6ι) ≤ C ∧ R6Up H C (c+r6ι) := by
  have hl₀ := (show (20:ℝ) ≤ 64 by norm_num).trans (hh.small.trans
    ((r6_mono (by unfold r6ι; linarith only [h.c₀])).trans h.hc.le))
  have hl : 20 ≤ X := by exact_mod_cast hl₀
  obtain ⟨hc₀,hc₁,hc₂⟩ := r5_centers_range hl hc
  refine ⟨hc₀,?_,Nat.cast_nonneg _,?_⟩
  · rw [Real.rpow_sub r6_pos,h.hc,div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)]
    have hb : X ≤ C*64 := by omega
    exact (Nat.cast_le (α := ℝ) |>.mpr hb).trans (by push_cast; gcongr; exact hh.small)
  · rw [Real.rpow_add r6_pos,h.hc]
    have hb : C ≤ X * 64 := by omega
    exact (Nat.cast_le (α := ℝ) |>.mpr hb).trans (by push_cast; gcongr; exact hh.small)

theorem mode (hc : C ∈ r5Centers X) :
    R6Up H (r6DispM N e C T ((H:ℝ)^r6η)) (r6η+a+r+t+10*r6ι) := by
  have cx := (h.center hc).2.2
  have s := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times ((r6_from_eq h.ht).power 2)
  have d := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times cx
  have hv := (r6_exact H r6η).times ((h.eu.times (s.times d)).over h.hn.le)
  unfold r6DispM r6DispY
  push_cast at hv ⊢
  apply (hv.of_le (Nat.cast_nonneg _) (Nat.floor_le hv.nn)).raise
  linarith only [h.balance,r6_ιpos]

theorem height : 4*F*B*1*(4*T^2) ≤ H := by
  have q := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hv := (((q.times h.hF).times h.hB).times (r6_unit H)).times
      (q.times ((r6_from_eq h.ht).power 2))
  have h₁ := (hv.raise (b := 1) (by push_cast;unfold r6ι;linarith only [h.height_cost])).le
  rw [Real.rpow_one] at h₁
  exact_mod_cast h₁

set_option maxHeartbeats 900000 in
theorem ranges (hc : C ∈ r5Centers X) : RangeAt H N R T e F B C := by
  obtain ⟨_,hcl,hcu⟩ := h.center hc
  have q := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hau := h.aux.2
  unfold r6η at hau
  refine ⟨(h.eu.raise (by unfold r6ι;linarith)).le,?_,h.height,?_,?_,?_,?_⟩
  · push_cast
    have hv := (q.times ((r6_from_eq h.hr).power 2)).times
      (h.eu.times (q.times ((r6_from_eq h.ht).power 2)))
    exact (hv.raise (by push_cast;unfold r6ι;linarith only [h.product,hau])).le
  · have hv := (h.mode hc).raise (b := 1) (by
      unfold r6ι r6η; linarith only [h.product,hau])
    exact Nat.cast_le (α := ℝ) |>.mp (by simpa using hv.le)
  · have hv := hcu.raise (b := 3) (by unfold r6ι;linarith only [h.cn,h.n₁])
    exact_mod_cast (show (C:ℝ) ≤ (H:ℝ)^3 by simpa using hv.le)
  · have hn : R6Up H H 1 := by simpa using r6_exact H 1
    have hs := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 64) (by norm_num)).times
      (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 32) (by norm_num))
    rw [show (64:ℝ)*32 = 2048 by norm_num] at hs
    have hden := r6_lower_mul (r6_lower_mul h.hn.le hcl) (r6_lower_mul h.hr.le h.hr.le)
    rw [← sq] at hden
    have hv := ((((((hs.times hn).times (r6_exact H r6η)).times h.eu).times h.hF).times h.hB).times
      ((r6_from_eq h.hr).over h.ht.le)).over hden
    exact (hv.raise (by have hh' := h.scale;unfold r6η r6ι at *;linarith only [hh'])).le
  · have hs := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times (r6_exact H r6η)
    exact (hs.raise (by norm_num [r6η,r6ι])).le

end Sizes
end WangS3.Geo
end

end

section

/-!
Adapted from Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Square,
Goldbach-Proofs contributors, revision f600e1b8 (Apache-2.0), and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0). We allow
unequal row lengths R ≤ T and independent physical sizes N and C,
retaining a factor R/T in the height in the Bessel argument.
-/

/-!
Reassembling the mixed sup and ℓ² bounds. This proof adapts
r3_truncated_le from Dyadic2kLitHighModulusGhClosure.Part015 to
the moving target L (Goldbach-Proofs, Apache-2.0).
-/

noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable {H L N R T e F B C ρ σ k : ℕ} {s τ : ℤ} {A : Finset ℕ}
  {P : Finset (ℕ × ℕ)}

theorem Window.dyads [NeZero e] (h : Window H L N R T e F B C) (hk : H = 2^k)
    (hr : Row L R T e ρ σ) (hs : s = 1 ∨ s = -1) (ht : τ = 1 ∨ τ = -1)
    (D : Finset ℕ) (hn : ∀ n ∈ D, 0 < n ∧ n ≤ 4*F*B*1*σ ∧ n*T ≤ 4*F*B*R*σ)
    (b : ℕ → ℂ) {Z : ℝ} (hz : 0 ≤ Z) (hb : ∀ n ∈ D, ‖b n‖ ≤ Z) :
    let S := Icc 1 ⌊r6DispY N e C ((H:ℝ)^r6η) σ⌋₊
    Real.sqrt ρ * ‖r3GeoBox ρ σ s τ L (r5CSlot C e) S D (r5GeoTest e σ C N τ)
      (r3DispLeft e σ τ) b‖ ≤
      ((k:ℝ)+1)^2 * (2 * rowCost H N R T e C Z (coeffSq D b)) := by
  intro S
  have hm (m : ℕ) (h₁ : m ∈ S) : m ≤ 2^k :=
    (mem_Icc.mp h₁).2.trans ((Nat.floor_mono (r6_Y_mono N e C h.delta
      (mem_Icc.mp hr.sigma).2)).trans (h.M.trans_eq hk))
  have hv (n : ℕ) (h₁ : n ∈ D) : n ≤ 2^k :=
    (hn n h₁).2.1.trans ((Nat.mul_le_mul_left _ (mem_Icc.mp hr.sigma).2).trans (h.height.trans_eq hk))
  rw [r3_geo_dyads ρ σ s τ L _ S D _ _ _ hm hv]
  let X := 2 * rowCost H N R T e C Z (coeffSq D b)
  calc
    _ ≤ ∑ _u ∈ range (k+1), ∑ _v ∈ range (k+1), X := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      have hs' := r3_bucket_box (S := S) (fun _ h' => (mem_Icc.mp h').1) u
      have hd' := r3_bucket_box (S := D) (fun m h' => (hn m h').1) v
      refine (h.box hr hs ht _ _ hs' hd' (fun _ h' => (mem_Icc.mp (mem_filter.mp h').1).2)
        (fun m h' => (hn m (mem_filter.mp h').1).2) b hz (fun m h' => hb m (mem_filter.mp h').1)).trans ?_
      have hx : coeffSq (r3Bucket D v) b ≤ coeffSq D b :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      unfold X rowCost geoFactor
      gcongr
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,X,Nat.cast_add,Nat.cast_one];ring

def rowFactor (H N e C k : ℕ) : ℝ :=
  ((N:ℝ)/e) * (4*((k:ℝ)+1)^2 * geoFactor H C)

def truncCost (H N R T e F B C k : ℕ) : ℝ :=
  rowFactor H N e C k *
    (4*(R:ℝ)*T * WangS3.Geo.peakCost B F R T 1 +
      Real.sqrt (modeCap H N e C T) * (4*(R:ℝ)*T * Real.sqrt (r3Energy B F R T 1)))

theorem norm_factor (e N ρ : ℕ) :
    ‖r3Norm e ρ N‖ = ((N:ℝ)/e) * Real.sqrt ρ := by
  simp only [r3Norm,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

set_option maxHeartbeats 1200000 in
theorem Window.truncated [NeZero e] (h : Window H L N R T e F B C) (hk : H = 2^k)
    (hs : s = 1 ∨ s = -1) (hp : Narrow L R T e P)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ha : A ⊆ Icc 1 F) (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ j r‖ ≤ 1) :
    ‖r3Truncated e (L:ℤ) s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
      r5DispersionSchwartzTest N B A P ξ (r6DispY N e C ((H:ℝ)^r6η))‖ ≤
        truncCost H N R T e F B C k := by
  let J := r3J B A P s
  let β := r3β B A P s ξ
  let Y := r6DispY N e C ((H:ℝ)^r6η)
  have hs₀ : s ≠ 0 := by rcases hs with rfl|rfl <;> decide
  obtain ⟨peak,hpeak,hbound,hpay⟩ := WangS3.Geo.peak h.rpos h.tpos h.size B A P hs₀ ha hp.coords hx ξ hξ
  have hsup := r3_support h.rpos h.tpos h.size B A P s ha hp.coords hx
  have hc : (r3Rows J).card ≤ (4*R*T)^2 := by
    apply r3_card_rows
    intro p hr
    have hd := h.row hp hx ha hr
    exact ⟨mem_Icc.mpr ⟨(pow_pos h.rpos 2).trans_le (mem_Icc.mp hd.rho).1,
      (mem_Icc.mp hd.rho).2⟩,mem_Icc.mpr
      ⟨h.tpos.trans_le (mem_Icc.mp hd.sigma).1,(mem_Icc.mp hd.sigma).2⟩⟩
  have hcs := r3_row_CS J β hc (r3_energy h.rpos h.tpos h.size B A P hs₀ ha hp.coords hx ξ hξ)
  have hu (c : ℕ) (hc : c ∈ r5CSlot C e) : 0 < c :=
    h.cpos.trans_le (mem_Icc.mp (mem_filter.mp hc).1).1
  rw [r3Truncated,r3_row_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ r3Rows J, rowFactor H N e C k *
        (4*(R:ℝ)*T * peak p + Real.sqrt (modeCap H N e C T) *
          Real.sqrt (coeffSq (r3Heights J p) (r3DispRight β p))) := by
      refine sum_le_sum fun p hr => ?_
      have hd := h.row hp hx ha hr
      let D := r3Heights J p
      let S := Icc 1 ⌊Y p.2⌋₊
      let b := r3DispRight β p
      let X (t : ℤ) := r3GeoBox p.1 p.2 s t L (r5CSlot C e) S D
        (r5GeoTest e p.2 C N t) (r3DispLeft e p.2 t) b
      have hn (n : ℕ) (hv : n ∈ D) : 0 < n ∧ n ≤ 4*F*B*1*p.2 ∧ n*T ≤ 4*F*B*R*p.2 := by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        obtain ⟨hj,eq⟩ := mem_filter.mp hj
        have hi := hsup j hj
        have ht := support h.tpos B A P s ha hp.coords hx j hj
        exact ⟨hi.1,hi.2.1.trans_eq (by rw [eq]), ht.2.1.trans_eq (by rw [eq])⟩
      have hbox (t : ℤ) (ht : t = 1 ∨ t = -1) :
          Real.sqrt p.1 * ‖X t‖ ≤ ((k:ℝ)+1)^2 *
            (2*rowCost H N R T e C (peak p) (coeffSq D b)) :=
        h.dyads hk hd hs ht D hn b (hpeak _ hr) (hbound _ hr)
      rw [r3_truncated_row hd.rhoOdd.pos hd.sigmaOdd.pos s L (r5CSlot C e) D hu
        (fun c => r5CW ((c:ℝ)/C)) r5DispersionSchwartzTest N Y β,norm_mul,norm_factor,mul_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_add_le (X 1) (X (-1))) (Real.sqrt_nonneg _)) (by positivity)).trans ?_
      rw [mul_add]
      refine (mul_le_mul_of_nonneg_left (add_le_add (hbox 1 (Or.inl rfl))
        (hbox (-1) (Or.inr rfl))) (by positivity)).trans_eq ?_
      unfold rowFactor rowCost D b
      ring
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      push_cast at hcs
      unfold truncCost
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hpay (by positivity))
        (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)))
        (by unfold rowFactor geoFactor; positivity)

end WangS3.Geo
end

/-!
The Poisson diagonal, zero frequency, rapidly decaying tail, and
nonzero modes for a single smoothed center. This is the decomposition
of Part015.r3_full_square_le and Part019.r6_geo_reduced, with arbitrary
even target and two separate lengths (Goldbach-Proofs, Apache-2.0).
-/

noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap

structure Caps (H R T e F B : ℕ) : Prop where
  large : 64 ≤ H
  r : R ≤ H
  t : T ≤ H
  e : e ≤ H^2
  f : F ≤ H
  b : B ≤ H

def zeroCost (L N R T e F B : ℕ) : ℝ :=
  64 * (F:ℝ) * B^2 * R^2 * T^2 *
    ((2 * (N*‖𝓕 (r5DispersionSchwartzTest : ℝ → ℂ) 0‖) / e) *
      r3Tau (L * r3Height B F R T 1))

def offCost (H L N R T e F B C k : ℕ) : ℝ :=
  zeroCost L N R T e F B + (1/(H:ℝ)^2 + truncCost H N R T e F B C k)

def diagCost (N R T e F B C : ℕ) : ℝ :=
  8 * (F:ℝ) * B * R * T * (r3Tau (B*(2*R)*(2*T)):ℝ)^2 *
    (((2*C+1) * ((3*N)/e + 1) : ℕ) : ℝ)

def centerCost (H L N R T e F B C k : ℕ) : ℝ :=
  diagCost N R T e F B C + 2*offCost H L N R T e F B C k

variable {H L N R T e F B C k j : ℕ} {P : Finset (ℕ × ℕ)}

theorem Window.tail [NeZero e] (h : Window H L N R T e F B C)
    (cap : Caps H R T e F B)
    (ht : R6Rapid H j ((H:ℝ)^r6η) (1/(H:ℝ)^2))
    (hp : Narrow L R T e P)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    let I := r5CSlot C e
    let a := fun c : ℕ => r5CW ((c:ℝ)/C)
    let G := r5DispersionSchwartzTest
    ‖r3Combined e L s I a G N B (Icc 1 F) P ξ r3Nonzero -
      r3Truncated e L s I a G N B (Icc 1 F) P ξ (r6DispY N e C ((H:ℝ)^r6η))‖ ≤
        1/(H:ℝ)^2 := by
  intro I a G
  have ha (c : ℕ) (_ : c ∈ I) : |a c| ≤ 1 :=
    (abs_of_nonneg (r5_CW_unit _).1).le.trans (r5_CW_unit _).2
  have hw := r6_second_poly cap.large cap.r cap.t cap.f cap.b h.cmax e
  obtain ⟨hx',hl⟩ := r6_second_lengths cap.large h.npos cap.t cap.e h.cmax
  let X := 4*T^2*(2*C)
  have hf := ht (64*(F:ℝ)*B^2*R^2*T^2*I.card) X (((e*X:ℕ):ℝ)/N)
    (by positivity) (by exact_mod_cast hw) (Nat.cast_nonneg _) (by exact_mod_cast hx')
    (by positivity) hl
  refine (r3_total_tail h.rpos h.tpos h.size h.cpos L hs I (filter_subset _ _) a zero_le_one
    ha G (by exact_mod_cast h.npos : (0:ℝ) < N) B (Icc 1 F) P (Subset.refl _)
    hp.coords hx ξ hξ j h.delta (r6DispY N e C ((H:ℝ)^r6η)) (fun _ _ => le_rfl)).trans ?_
  rw [one_mul,← mul_assoc]
  exact hf

theorem Window.off [NeZero e] (h : Window H L N R T e F B C) (hk : H = 2^k)
    (cap : Caps H R T e F B)
    (ht : R6Rapid H j ((H:ℝ)^r6η) (1/(H:ℝ)^2))
    (hp : Narrow L R T e P)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ‖r3Off B ((L:ℤ)*e) (Icc 1 F) (r3Congruent e (r5CSlot C e) (r5MS N)) P ξ
      (fun v => r5CW ((v.1:ℝ)/C)*r5Weight N v.2) s‖ ≤ offCost H L N R T e F B C k := by
  let I := r5CSlot C e
  let a := fun c : ℕ => r5CW ((c:ℝ)/C)
  let G := r5DispersionSchwartzTest
  have ha (c : ℕ) (_ : c ∈ I) : |a c| ≤ 1 :=
    (abs_of_nonneg (r5_CW_unit _).1).le.trans (r5_CW_unit _).2
  have hN : (0:ℝ) < N := by exact_mod_cast h.npos
  have hL : (L:ℤ) ≠ 0 := by
    have : 0 < L := by have := h.low;have := cap.large;omega
    exact_mod_cast this.ne'
  rw [r3_off_split (L:ℤ) s I (r5MS N) a (r5Weight N) G hN
    (fun _ hc => ⟨h.cpos.trans_le (mem_Icc.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩)
    (r5_sample_support h.npos) (fun _ _ => rfl) B (Icc 1 F) P ξ
    (fun r hr => ⟨h.tpos.trans_le (mem_Icc.mp (hp.coords r hr).2).1,
      (hp.arith r hr).2.2.2.1.symm⟩)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [zeroCost,one_mul,Int.natAbs_natCast] using
      r3_zero_total h.rpos h.tpos h.size h.cpos hL hs I (filter_subset _ _) a zero_le_one
        ha G hN B (Icc 1 F) P (Subset.refl _) hp.coords hx ξ hξ
  · exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.tail cap ht hp hx ξ hξ hs)
      (h.truncated hk hs hp hx (Subset.refl _) ξ hξ))

theorem Window.smooth (h : Window H L N R T e F B C) (hk : H = 2^k)
    (cap : Caps H R T e F B)
    (ht : R6Rapid H j ((H:ℝ)^r6η) (1/(H:ℝ)^2))
    (hp : Narrow L R T e P)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1) :
    r5SmoothSquare L N e F B C P ξ ≤ centerCost H L N R T e F B C k := by
  let : NeZero e := ⟨h.odd.pos.ne'⟩
  let V := r3Congruent e (r5CSlot C e) (r5MS N)
  let Ψ := fun v : ℕ × ℕ => r5CW ((v.1:ℝ)/C)*r5Weight N v.2
  have hv (v : ℕ × ℕ) (hv : v ∈ V) :
      v.1 ≤ 2*C ∧ v.2 ≤ 3*N ∧ v.2 ≡ v.1 [MOD e] := by
    obtain ⟨u,hm⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp u
    exact ⟨(mem_Icc.mp (mem_filter.mp h₁).1).2,(mem_Ioc.mp h₂).2,hm⟩
  have hΨ (v : ℕ × ℕ) (_ : v ∈ V) : |Ψ v| ≤ 1 := by
    unfold Ψ
    rw [abs_of_nonneg (mul_nonneg (r5_CW_unit _).1 (r5_weight_nonneg _ _))]
    exact (mul_le_of_le_one_right (r5_CW_unit _).1 (r5DispersionTest_mem_unit _).2).trans
      (r5_CW_unit _).2
  have hd := r3_diag h.rpos h.tpos B ((L:ℤ)*e) (Icc 1 F) V P (Subset.refl _) hp.coords hv
    ξ Ψ hξ zero_le_one hΨ
  rw [mul_one] at hd
  refine (le_abs_self _).trans ?_
  unfold r5SmoothSquare centerCost
  rw [← Real.norm_eq_abs,← Complex.norm_real,r3_sq_eq B ((L:ℤ)*e) (Icc 1 F) V P ξ Ψ
    (fun v hv => h.cpos.trans_le (mem_Icc.mp
      (mem_filter.mp (mem_product.mp (mem_filter.mp hv).1).1).1).1)
    (fun r hr => h.tpos.trans_le (mem_Icc.mp (hp.coords r hr).2).1) hx,
    two_mul (offCost H L N R T e F B C k),← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hd
    (h.off hk cap ht hp hx ξ hξ (Or.inl rfl)))) (h.off hk cap ht hp hx ξ hξ (Or.inr rfl)))

end WangS3.Geo
end

end

section

/-!
Adapted from Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Square,
Goldbach-Proofs contributors, revision f600e1b8 (Apache-2.0), and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0). We allow
unequal row lengths R ≤ T and independent physical sizes N and C,
retaining a factor R/T in the height in the Bessel argument.
-/


noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus

variable {H L N X R T e F B C k J : ℕ} {n c r t a f b : ℝ} [hh : R6Large H]

theorem Sizes.caps (h : Sizes H N X R T e F B n c r t a f b)
    (hH : 64 ≤ H) : Caps H R T e F B := by
  have hr := h
  have hp := hr.product
  have h₀ := h.r₀
  have ht := (h.r₀.trans h.rt)
  have h₁ : ∀ {n : ℕ} {b : ℝ}, R6Up H n b → b ≤ 1 → n ≤ H := by
    intro n b hn hb
    exact Nat.cast_le (α := ℝ) |>.mp (by simpa using (hn.raise hb).le)
  refine ⟨hH,h₁ (r6_from_eq h.hr) (by linarith),h₁ (r6_from_eq h.ht) (by linarith),
    ?_,h₁ h.hF (by linarith [h.height_cost,h.b₀]),h₁ h.hB (by linarith [hr.band])⟩
  have hv := h.eu.raise (b := 2) (by have := hr.aux.2;unfold r6η r6ι at *;linarith)
  exact_mod_cast (show (e:ℝ) ≤ (H:ℝ)^2 by simpa using hv.le)

theorem Sizes.real_height (h : Sizes H N X R T e F B n c r t a f b) :
    R6Up H (r3Height B F R T 1) 3 := by
  have q := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hr := h.product
  have h₁ := (q.times ((r6_from_eq h.hr).power 2)).plus
    (q.times ((r6_from_eq h.ht).power 2)) (c := 1)
    (by norm_num [r6ι];linarith [(h.r₀.trans h.rt)]) (by norm_num [r6ι];linarith [h.r₀])
  have h₂ : R6Up H ↑(4*F*B*1*(4*T^2):ℕ) 1 :=
    ⟨by positivity,by rw [Real.rpow_one];exact_mod_cast h.height⟩
  unfold r3Height
  rw [Nat.cast_add]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h₂ ⊢
  exact (h₁.plus h₂ le_rfl (by linarith [r6_ιpos])).raise (by norm_num [r6ι])

theorem Sizes.trunc (h : Sizes H N X R T e F B n c r t a f b)
    (hl : R6Slow H k J) (hc : C ∈ r5Centers X) :
    R6Up H (truncCost H N R T e F B C k) (price n c r t a-220*r6ι) := by
  have hr := h
  obtain ⟨hm,hs⟩ := WangS3.Geo.peak_cost_bound hl h.hr h.ht
    (by linarith [hr.product,(h.r₀.trans h.rt)]) (by linarith [hr.product,h.r₀]) h.hB h.hF hr.band
    (h.real_height.raise (by norm_num))
  have hik := hl.index.of_le (by positivity : (0:ℝ) ≤ k+1)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hq := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hg := (r6_exact H (-(249/1000:ℝ))).times (h.center hc).2.2
  have hfac := ((r6_from_eq h.hn).over h.el).times ((hq.times (hik.power 2)).times hg)
  have u := (hq.times (r6_from_eq h.hr)).times (r6_from_eq h.ht)
  have h₁ := hfac.times (u.times hm)
  have h₂ := hfac.times ((h.mode hc).root.times (u.times hs))
  unfold truncCost rowFactor geoFactor modeCap
  rw [mul_add]
  refine (h₁.plus h₂ (c := price n c r t a-230*r6ι) ?_ ?_).raise (by linarith [r6_ιpos])
  · norm_num [price,saving,r6η,r6ι]
    linarith only [h.product,h.aux.1]
  · norm_num [price,saving,r6η,r6ι]
    linarith only [h.second,h.aux.1]

theorem Sizes.zero_up (h : Sizes H N X R T e F B n c r t a f b)
    (hl : R6Slow H k J) (hL : L ≤ H) :
    R6Up H (zeroCost L N R T e F B) (price n c r t a-220*r6ι) := by
  have hv : R6Up H L 1 := ⟨by positivity,by rw [Real.rpow_one]; exact_mod_cast hL⟩
  have hτ := hl.tau (L*r3Height B F R T 1)
    (by rw [Nat.cast_mul];exact (hv.times h.real_height).raise (by norm_num))
  have hc := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  have hn := r6_from_eq h.hn
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₁ := ((((hc.times h.hF).times (h.hB.power 2)).times ((r6_from_eq h.hr).power 2)).times
    ((r6_from_eq h.ht).power 2)).times (((h₂.times (hn.times hl.integral)).over h.el).times hτ)
  exact h₁.raise (by norm_num [price,saving,r6η,r6ι];linarith only [h.zero,h.aux.1])

theorem Sizes.diag_up (h : Sizes H N X R T e F B n c r t a f b)
    (hl : R6Slow H k J) (hc : C ∈ r5Centers X) :
    R6Up H (diagCost N R T e F B C) (price n c r t a-220*r6ι) := by
  have hr := h
  have hR := r6_from_eq h.hr
  have hT := r6_from_eq h.ht
  have hN := r6_from_eq h.hn
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hx := (h.hB.times (h₂.times hR)).times (h₂.times hT)
  have hτ := hl.tau (B * (2*R) * (2*T))
    (by push_cast; exact hx.raise (by unfold r6ι;linarith [hr.band,hr.product]))
  have h₁ := (h₂.times (h.center hc).2.2).plus (r6_unit H) le_rfl
    (by linarith [h.c₀,r6_ιpos])
  have h₃ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₄ := ((h₃.times hN).over h.el).of_le (Nat.cast_nonneg (α := ℝ) ((3*N)/e))
    (by refine Nat.cast_div_le.trans ?_;push_cast;exact le_rfl)
  have h₅ := h₄.plus (r6_unit H) le_rfl
    (by have := hr.aux.2;unfold r6η at this;linarith [h.c₀,h.cn,r6_ιpos])
  have h₆ := h₁.times h₅
  have h₇ : R6Up H (((2*C+1)*((3*N)/e+1):ℕ):ℝ) (c+n-a+5*r6ι) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact h₆.raise (by linarith)
  have h₈ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have h₉ := (((((h₈.times h.hF).times h.hB).times hR).times hT).times (hτ.power 2)).times h₇
  exact h₉.raise (by norm_num;unfold price;linarith only [hr.diag,r6_ιpos])

theorem Sizes.center_cost (h : Sizes H N X R T e F B n c r t a f b)
    (hl : R6Slow H k J) (hL : L ≤ H) (hc : C ∈ r5Centers X) :
    R6Up H (centerCost H L N R T e F B C k) (price n c r t a-200*r6ι) := by
  have h₀ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₁ := h₀.plus (h.trunc hl hc) (by norm_num [price,saving,r6η,r6ι];linarith only [h.r₀,h.rt,h.c₀,h.cn,h.aux.1]) le_rfl
  have h₂ := (h.zero_up hl hL).plus h₁ (by linarith [r6_ιpos]) le_rfl
  have h₃ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h₂
  exact ((h.diag_up hl hc).plus h₃ (by linarith [r6_ιpos]) le_rfl).raise (by linarith [r6_ιpos])

end WangS3.Geo
end

end

section

/-!
Adapted from Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Square,
Goldbach-Proofs contributors, revision f600e1b8 (Apache-2.0), and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0). We allow
unequal row lengths R ≤ T and independent physical sizes N and C,
retaining a factor R/T in the height in the Bessel argument.
-/


noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus

def slab (L N X e F B : ℕ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
    (r3Congruent e (slot X e) (Ioc N (2*N))) P ξ (fun _ => 1)

def colorCost (R T : ℕ) (P : Finset (ℕ × ℕ)) :=
  (((r3Tau (4*R*T) * (Nat.log 2 P.card+1):ℕ):ℝ))^2

variable {H L N X R T e F B C k j J : ℕ} {P : Finset (ℕ × ℕ)}
  {n c r t a f b : ℝ}

theorem cover (hn : 0 < N) (hX : 20 ≤ X) (L e F B : ℕ)
    (ξ : ℤ → ℕ × ℕ → ℂ) :
    slab L N X e F B P ξ ≤
      ∑ C ∈ r5Centers X, r5SmoothSquare L N e F B C P ξ := by
  unfold slab r5SmoothSquare
  simp_rw [← r3_inner_square]
  apply r5_sum_cover
  · exact fun C x => mul_nonneg (mul_nonneg (r5_CW_unit _).1 (r5_weight_nonneg _ _)) (sq_nonneg _)
  intro u hu
  obtain ⟨hf,hp⟩ := mem_product.mp hu
  obtain ⟨hv,hcop⟩ := mem_filter.mp hp
  obtain ⟨hv,hmode⟩ := mem_filter.mp hv
  obtain ⟨hc,hb⟩ := mem_product.mp hv
  obtain ⟨hr,he⟩ := mem_filter.mp hc
  obtain ⟨C,hC,h₁,h₂⟩ := r5_centers_cover hX hr
  have hb' : u.2.2 ∈ r5MS N := by
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hb
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  refine ⟨C,hC,mem_product.mpr ⟨hf,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h₁,he⟩,hb'⟩,hmode⟩,hcop⟩⟩,?_⟩
  rw [h₂,one_mul (r5Weight _ _)]
  exact mul_le_mul_of_nonneg_right (r5_weight_one_Ioc hn hb) (sq_nonneg _)

theorem color_bound (hr : 0 < R) (ht : 0 < T) (hp : Narrow L R T e P)
    (ξ : ℤ → ℕ × ℕ → ℂ) {Z : ℝ} (hz : 0 ≤ Z)
    (h : ∀ U ⊆ P, (∀ r ∈ U, ∀ r' ∈ U, (r.1*r'.1).Coprime (r.2*r'.2)) →
      r5SmoothSquare L N e F B C U ξ ≤ Z) :
    r5SmoothSquare L N e F B C P ξ ≤ colorCost R T P * Z := by
  have hi (p : ℕ × ℕ) (hp' : p ∈ P) :
      0 < p.1*p.2 ∧ p.1*p.2 ≤ 4*R*T ∧ p.1.Coprime p.2 := by
    obtain ⟨hu,hv⟩ := hp.coords _ hp'
    obtain ⟨hl,h₁⟩ := mem_Icc.mp hu
    obtain ⟨hl',h₂⟩ := mem_Icc.mp hv
    exact ⟨(Nat.mul_pos hr ht).trans_le (Nat.mul_le_mul hl hl'),
      (Nat.mul_le_mul h₁ h₂).trans_eq (by ring),(hp.arith _ hp').2.2.2.2.2.2⟩
  let g (v : ℕ × ℕ) := r5CW ((v.1:ℝ)/C)*r5Weight N v.2
  obtain ⟨J,hJ,U,hU,_,hx,hs⟩ := r3_square_partition hi B 1 ((L:ℤ)*e) (Icc 1 F)
    (r3Congruent e (r5CSlot C e) (r5MS N)) ξ g
    (fun _ _ => mul_nonneg (r5_CW_unit _).1 (r5_weight_nonneg _ _))
  have hu (i : Fin J) : U i ⊆ P := by
    intro z hp
    rw [← hU]
    exact mem_biUnion.mpr ⟨i,mem_univ i,hp⟩
  refine hs.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun i _ => h _ (hu i) (hx i)) (Nat.cast_nonneg J)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hJ) 2) hz

variable [hh : R6Large H]

theorem Sizes.color (h : Sizes H N X R T e F B n c r t a f b) (hk : H = 2^k)
    (hl : R6Slow H k J) (hp : Narrow L R T e P) :
    R6Up H (colorCost R T P) (4*r6ι) := by
  have hR := r6_from_eq h.hr
  have hT := r6_from_eq h.ht
  have h₄ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times hR).times hT
  have h₄' : R6Up H (4*R*T:ℕ) 2 := by
    push_cast
    exact h₄.raise (by unfold r6ι;linarith [h.product])
  have hτ := hl.tau (4*R*T) (h₄'.raise (by norm_num))
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.hr)
  have ht : 0 < T := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.ht)
  have hm : P.card ≤ 2^(2*k) := by
    refine (r3_card_P hr ht hp.coords).trans ?_
    rw [mul_comm 2 k,pow_mul,← hk,show 2*R*(2*T)=4*R*T by ring]
    exact_mod_cast (show ((4*R*T:ℕ):ℝ) ≤ (H:ℝ)^2 by simpa using h₄'.le)
  have hi := Nat.log_mono_right (b := 2) hm
  rw [Nat.log_pow (by decide)] at hi
  have hi' := hl.index.of_le (Nat.cast_nonneg (α := ℝ) (Nat.log 2 P.card+1))
    (by exact_mod_cast Nat.add_le_add_right hi 1)
  unfold colorCost
  rw [Nat.cast_mul]
  exact ((hτ.times hi').power 2).raise (by norm_num;linarith)

theorem Sizes.square (h : Sizes H N X R T e F B n c r t a f b) (hk : H = 2^k)
    (hl : R6Slow H k J) (hH : 64 ≤ H) (hg : WeakChenS1.Geo.wide_CompleteAt H)
    (ht : R6Rapid H j ((H:ℝ)^r6η) (1/(H:ℝ)^2))
    (hL : H ≤ 2*L) (hL' : L ≤ H) (he : Odd e) (he' : e = 1 ∨ e.Prime)
    (hsize : R ≤ 1*T) (hp : Narrow L R T e P)
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1) :
    slab L N X e F B P ξ ≤ (H:ℝ)^(price n c r t a-180*r6ι) := by
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.hr)
  have ht' : 0 < T := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.ht)
  have hn : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.hn)
  have hX : 20 ≤ X := by
    have hnw := h.hc.le
    have hl₀ := (show (20:ℝ) ≤ 64 by norm_num).trans (hh.small.trans
      ((r6_mono (by unfold r6ι; linarith [h.c₀])).trans hnw))
    exact_mod_cast hl₀
  have hz := h.color hk hl hp
  refine (cover hn hX L e F B ξ).trans ?_
  calc
    _ ≤ ∑ C ∈ r5Centers X, colorCost R T P * centerCost H L N R T e F B C k := by
      refine sum_le_sum fun C hc => ?_
      have hw : Window H L N R T e F B C :=
        ⟨h.ranges hc,hg,Real.rpow_pos_of_pos r6_pos _,hL,hL',hn,hr,ht',(h.center hc).1,he,he',hsize⟩
      exact color_bound hr ht' hp ξ (h.center_cost hl hL' hc).nn (fun _ hu hx =>
        hw.smooth hk (h.caps hH) ht (hp.restrict hu) hx ξ (fun i hi r hr => hξ i hi r (hu hr)))
    _ ≤ _ := by
      have hu := r6_sum_up (r6_centers (H := H) X)
        (fun C hc => hz.times (h.center_cost hl hL' hc))
      exact (hu.raise (by linarith only [r6_ιpos])).le

end WangS3.Geo
end



/-!
The two row intervals and the three physical intervals use independent
dyadic splits. We sum the physical pieces with disjoint supports and
apply Cauchy only to the two row pieces.
-/
noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus

variable {H L N X R T e F B N' T' : ℕ} {n c r t a f b : ℝ} {P : Finset (ℕ × ℕ)}

theorem log_range [R6Large H] (hn : (H:ℝ)^n = N) (hn' : N' ∈ Icc N (4*N)) :
    0 < N' ∧ n ≤ r6Log H N' ∧ r6Log H N' ≤ n + r6ι := by
  have hx : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq hn)
  obtain ⟨hx₀,hx₁⟩ := mem_Icc.mp hn'
  have hy := hx.trans_le hx₀
  refine ⟨hy,r6_exp_le (H := H) ?_,r6_exp_le (H := H) ?_⟩
  · rw [hn,r6_log_eq hy]
    exact_mod_cast hx₀
  · rw [r6_log_eq hy,add_comm]
    have h4 := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
    exact (Nat.cast_le.mpr hx₁).trans (by push_cast;exact (h4.times (r6_from_eq hn)).le)

theorem Frame.block [R6Large H] (h : Frame H N X R T e F B n c r t a f b)
    (hn' : N' ∈ Icc N (4*N)) (ht' : T' ∈ Icc T (4*T)) :
    Sizes H N' X R T' e F B (r6Log H N') c r (r6Log H T') a f b ∧
    price (r6Log H N') c r (r6Log H T') a ≤ price n c r t a + 3*r6ι := by
  obtain ⟨hnp,hnl,hnu⟩ := log_range h.hn hn'
  obtain ⟨htp,htl,htu⟩ := log_range h.ht ht'
  have ha : 0 ≤ a ∧ a ≤ 4*r6η := by
    rcases h.aux with rfl|rfl <;> norm_num [r6η]
  refine ⟨⟨r6_log_eq hnp,h.hc,h.hr,r6_log_eq htp,h.el,h.eu,h.hF,h.hB,h.r₀,h.rt.trans htl,?_,
      h.c₀,h.cn.trans hnl,?_,?_,ha,h.f₀,h.b₀,?_,h.zero,?_,?_⟩,?_⟩
  · unfold r6ι at htu
    linarith only [h.product,htu]
  · unfold r6ι at hnu
    linarith only [h.n₁,hnu]
  · linarith only [h.balance,htu,hnl]
  · linarith only [h.diag,htl]
  · unfold r6ι at htu
    linarith only [h.second,htu]
  · linarith only [h.scale,hnl,htl]
  · unfold price
    linarith only [hnu,htu]

def cells (X e F : ℕ) (V : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 F ×ˢ ((r3Congruent e (slot X e) V).filter fun v => v.1.Coprime v.2)

theorem cells_add {j k l : ℕ} (hjk : j ≤ k) (hkl : k ≤ l)
    (g : ℕ × ℕ × ℕ → ℝ) :
    ∑ x ∈ cells X e F (Ioc j l), g x =
    (∑ x ∈ cells X e F (Ioc j k), g x) + (∑ x ∈ cells X e F (Ioc k l), g x) := by
  have hu : cells X e F (Ioc j l) =
      cells X e F (Ioc j k) ∪ cells X e F (Ioc k l) := by
    ext x
    simp only [cells, r3Congruent, mem_product, mem_filter, mem_union, mem_Ioc]
    grind
  have hd : Disjoint (cells X e F (Ioc j k)) (cells X e F (Ioc k l)) := by
    rw [disjoint_left]
    intro x
    simp only [cells,r3Congruent,mem_product,mem_filter,mem_Ioc]
    grind
  rw [hu, sum_union hd]

theorem slabs (L N X e F B : ℕ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :
    physical L N X e F B P ξ =
      slab L N X e F B P ξ + slab L (2*N) X e F B P ξ + slab L (4*N) X e F B P ξ := by
  unfold physical slab
  simp only [← r3_inner_square, one_mul]
  rw [show 2*(2*N)=4*N by ring,show 2*(4*N)=8*N by ring]
  let g := fun v => ‖r3Inner B ((L:ℤ)*e) P ξ v‖^2
  exact (cells_add (X:=X) (e:=e) (F:=F) (j:=N) (k:=4*N) (l:=8*N) (by omega) (by omega) g).trans
    (congrArg (· + _) (cells_add (X:=X) (e:=e) (F:=F) (j:=N) (k:=2*N) (l:=4*N)
      (by omega) (by omega) g))

def lowerRows (P : Finset (ℕ × ℕ)) (T : ℕ) := P.filter fun p => p.2 ≤ 2*T
def upperRows (P : Finset (ℕ × ℕ)) (T : ℕ) := P.filter fun p => ¬ p.2 ≤ 2*T

theorem row_split (L N X e F B T : ℕ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :
    slab L N X e F B P ξ ≤
      2 * (slab L N X e F B (lowerRows P T) ξ + slab L N X e F B (upperRows P T) ξ) := by
  have hi (v : ℕ × ℕ × ℕ) :
      r3Inner B ((L:ℤ)*e) P ξ v =
      r3Inner B ((L:ℤ)*e) (lowerRows P T) ξ v + r3Inner B ((L:ℤ)*e) (upperRows P T) ξ v := by
    unfold r3Inner lowerRows upperRows
    simp only [sum_filter]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => by by_cases h : p.2 ≤ 2*T <;> simp [h]
  unfold slab
  simp only [← r3_inner_square, one_mul]
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [hi]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖r3Inner B ((L:ℤ)*e) (lowerRows P T) ξ v‖ -
      ‖r3Inner B ((L:ℤ)*e) (upperRows P T) ξ v‖)])

end WangS3.Geo
end



/-!
The narrowed row estimates imply the square bound for the full
three-coordinate convolution support.
-/
noncomputable section
namespace WangS3.Geo
open Finset Goldbach.Dyadic2k.HighModulus

variable {H L N X R T e F B : ℕ} {n c r t a f b : ℝ} {P : Finset (ℕ × ℕ)}

theorem Rows.lower (h : Rows L R T e P) : Narrow L R T e (lowerRows P T) := by
  refine ⟨fun p hp => ?_,fun p hp => h.arith _ (mem_filter.mp hp).1⟩
  obtain ⟨hm,hp⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := h.coords p hm
  exact ⟨h₁,mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,hp⟩⟩

theorem Rows.upper (h : Rows L R T e P) : Narrow L R (2*T) e (upperRows P T) := by
  refine ⟨fun p hp => ?_,fun p hp => h.arith _ (mem_filter.mp hp).1⟩
  obtain ⟨hm,hp⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := h.coords p hm
  have := mem_Icc.mp h₂
  exact ⟨h₁,mem_Icc.mpr (by omega)⟩

theorem claim {k J j : ℕ} [hh : R6Large H] (hk : H = 2^k) (hl : R6Slow H k J)
    (hH : 64 ≤ H) (hg : WeakChenS1.Geo.wide_CompleteAt H)
    (ht : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2)) : Claim H := by
  intro L N X R T e F B n c r t a f b P hL hL' he he' h hp ξ hξ
  let D := (H:ℝ)^(price n c r t a - r6ι)
  have hsize : R ≤ T := Nat.cast_le (α:=ℝ) |>.mp
    (by rw [← h.hr,← h.ht];exact r6_mono h.rt)
  have pay (N' T' : ℕ) (hn' : N' ∈ Icc N (4*N)) (ht' : T' ∈ Icc T (4*T))
      (S : Finset (ℕ × ℕ)) (hs : S ⊆ P) (hp' : Narrow L R T' e S) :
      slab L N' X e F B S ξ ≤ D := by
    obtain ⟨hd,hprice⟩ := h.block hn' ht'
    have hz : R ≤ 1*T' := by rw [one_mul]; exact hsize.trans (mem_Icc.mp ht').1
    exact (hd.square hk hl hH hg ht hL hL' he he' hz hp' ξ
      (fun i hi v hv => hξ i hi v (hs hv))).trans
      (r6_mono (by linarith only [hprice,r6_ιpos]))
  have both (N' : ℕ) (hn' : N' ∈ Icc N (4*N)) :
      slab L N' X e F B P ξ ≤ 2*(D+D) := by
    refine (row_split L N' X e F B T P ξ).trans (mul_le_mul_of_nonneg_left
      (add_le_add ?_ ?_) (by norm_num))
    · exact pay N' T hn' (mem_Icc.mpr (by omega)) _ (filter_subset _ _) hp.lower
    · exact pay N' (2*T) hn' (mem_Icc.mpr (by omega)) _ (filter_subset _ _) hp.upper
  rw [slabs]
  refine (add_le_add (add_le_add (both N (mem_Icc.mpr (by omega)))
    (both (2*N) (mem_Icc.mpr (by omega)))) (both (4*N) (mem_Icc.mpr (by omega)))).trans ?_
  calc
    _ = 12*D := by ring
    _ ≤ (H:ℝ)^r6ι * D := mul_le_mul_of_nonneg_right
      ((by norm_num : (12:ℝ) ≤ 64).trans hh.small) (by unfold D; positivity)
    _ = _ := by unfold D; rw [← Real.rpow_add r6_pos]; congr 1; ring

end WangS3.Geo
end

end
