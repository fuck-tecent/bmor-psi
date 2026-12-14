import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceChangeVar
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part019

/- MRTDyadicPower.  -/
section
open Finset
open scoped ArithmeticFunction.vonMangoldt
namespace MrtTt2018

theorem dyadic_prime_power_bound (W : ℕ) (hW : 0 < W) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (H P b : ℕ) [NeZero P], 1 ≤ H → b < W →
      ∑ x : ZMod P,
        |if H < x.val ∧ x.val ≤ 2*H then
          ((Nat.totient W : ℝ) / W) * (Λ (W*x.val+b) - PrimeHalfGap.weight (W*x.val+b))
        else 0| ≤ D * Real.sqrt H := by
  obtain ⟨C, hC, hmass⟩ := HalfGapFour.SmallPrimePowers.discrepancy_mass
  refine ⟨C * Real.sqrt (2*(W:ℝ)) + C * Real.sqrt (4*(W:ℝ)), by positivity, ?_⟩
  intro H P b _ hH hb
  let F : ℕ → ℝ := fun n => |Λ n - PrimeHalfGap.weight n|
  let s := (univ : Finset (ZMod P)).filter fun x => H < x.val ∧ x.val ≤ 2*H
  let t := Ioc (W*H) (2*(2*(W*H)))
  let a := ((Nat.totient W : ℝ) / W)
  let T : ZMod P → ℕ := fun x => W*x.val+b
  have ha : |a| ≤ 1 := by
    rw [abs_of_nonneg (by unfold a; positivity)]
    exact (div_le_one (Nat.cast_pos.mpr hW)).mpr (by exact_mod_cast Nat.totient_le W)
  have hinj : Function.Injective T := by
    intro x y h
    exact ZMod.val_injective P (Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel h))
  have hsub : Set.MapsTo T (s : Set (ZMod P)) (t : Set ℕ) := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := (mem_filter.mp (show x ∈ s from hx)).2
    have hu : W*x.val ≤ 2*(W*H) := (Nat.mul_le_mul_left W hhi).trans_eq (by ring)
    have hw : W ≤ W*H := Nat.le_mul_of_pos_right W hH
    change T x ∈ t
    exact mem_Ioc.mpr ⟨(Nat.mul_lt_mul_of_pos_left hlo hW).trans_le (Nat.le_add_right _ _),
      by dsimp only [T]; omega⟩
  calc
    _ = ∑ x ∈ s, |a| * F (T x) := by
      unfold s
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      dsimp only [a, F, T]
      split <;> simp only [abs_mul, abs_zero]
    _ ≤ ∑ n ∈ t, F n := sum_le_sum_of_injOn T hinj.injOn (image_subset_iff.mpr fun _ hx => hsub hx)
      (fun x _ => mul_le_of_le_one_left (abs_nonneg _) ha) (fun _ _ _ => abs_nonneg _)
    _ = (∑ n ∈ Ioc (W*H) (2*(W*H)), F n) +
        ∑ n ∈ Ioc (2*(W*H)) (2*(2*(W*H))), F n := by
      rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc (by omega) (by omega)]
    _ ≤ C * Real.sqrt (2*((W*H:ℕ):ℝ)) + C * Real.sqrt (2*((2*(W*H):ℕ):ℝ)) := by
      exact add_le_add (hmass (W*H)) (hmass (2*(W*H)))
    _ = _ := by
      push_cast
      rw [show (2:ℝ)*(W*H) = 2*W*H by ring,
        show (2:ℝ)*(2*W*H) = 4*W*H by ring,
        Real.sqrt_mul (by positivity : 0 ≤ 2*(W:ℝ)),
        Real.sqrt_mul (by positivity : 0 ≤ 4*(W:ℝ))]
      ring

theorem dyadic_prime_power_l1 (W : ℕ) (hW : 0 < W) {η : ℝ} (hη : 0 < η) :
    ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (P b : ℕ) [NeZero P], H ≤ P → b < W →
      (∑ x : ZMod P,
        |if H < x.val ∧ x.val ≤ 2*H then
          ((Nat.totient W : ℝ) / W) * (Λ (W*x.val+b) - PrimeHalfGap.weight (W*x.val+b))
        else 0|) / (P : ℝ) ≤ η := by
  obtain ⟨D, hD, hbound⟩ := dyadic_prime_power_bound W hW
  refine ⟨max 1 ⌈(D/η)^2⌉₊, le_max_left _ _, ?_⟩
  intro H hH P b _ hHP hb
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hs : D / η ≤ Real.sqrt H := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hH))
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos P))).mpr
  calc
    _ ≤ D * Real.sqrt H := hbound H P b hH1 hb
    _ ≤ (Real.sqrt H * η) * Real.sqrt H :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hs) (by positivity)
    _ = η * H := by rw [mul_comm (Real.sqrt H), mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hHP) hη.le

end MrtTt2018
end

/- MRTDyadicTransfer.  -/
section
namespace MrtTt2018

open GreenTao
open scoped ArithmeticFunction.vonMangoldt

lemma gtW_eq_primorialW (w : ℕ) : gtW w = primorialW w := by
  unfold gtW TZPS.primorial primorialW
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩,
    fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.two_le, h2⟩, hp⟩⟩

def PrefixCutUniformity : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ w₀ : ℕ, 2 ≤ w₀ ∧ ∀ w ≥ w₀, ∀ M : ℕ, 5 ≤ M →
      ∃ H₀ : ℕ, 1 ≤ H₀ ∧
        ∀ H : ℕ, H₀ ≤ H →
          ∀ (P : ℕ) [NeZero P], P.Prime → M * H < P → P ≤ 2 * M * H →
            ∀ b : ℕ, b < primorialW w → Nat.Coprime b (primorialW w) →
              CutSmall3 P (wTrickedDiffOnZMod w b H P) η

lemma cutSmall3_lambda_dyadic_of_prefix (hpre : PrefixCutUniformity) :
    ∀ η : ℝ, 0 < η →
      ∃ w₀ : ℕ, 2 ≤ w₀ ∧ ∀ w ≥ w₀, ∀ M : ℕ, 5 ≤ M →
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (P : ℕ) [NeZero P], P.Prime →
          2*M*H < P → P ≤ 4*M*H → ∀ b : ℕ, b < gtW w → Nat.Coprime b (gtW w) →
          CutSmall 3 P (fun x => if H < x.val ∧ x.val ≤ 2*H then
            (Nat.totient (gtW w) : ℝ) / (gtW w : ℝ) * Λ (gtW w * x.val + b) - 1
            else 0) η := by
  intro η hη
  obtain ⟨w₀, hw₀, hu⟩ := hpre (η/2) (by positivity)
  refine ⟨w₀, hw₀, ?_⟩
  intro w hw M hM
  obtain ⟨A, hA, hbig⟩ := hu w hw M hM
  obtain ⟨B, hB, hsmall⟩ := hu w hw (2*M) (by omega)
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro H hH P _ hp hlo hhi b hb hcop
  rw [gtW_eq_primorialW] at hb hcop ⊢
  have h₂ := hbig (2*H) (by omega) P hp
    (by rw [show M*(2*H)=2*M*H by ring]; exact hlo)
    (by rw [show 2*M*(2*H)=4*M*H by ring]; exact hhi) b hb hcop
  have h₁ := hsmall H (by omega) P hp hlo
    (by rw [show 2*(2*M)*H=4*M*H by ring]; exact hhi) b hb hcop
  have h := cutSmall3_sub h₂ h₁
  rw [show η/2+η/2 = η by ring] at h
  have heq : (fun x : ZMod P => wTrickedDiffOnZMod w b (2*H) P x -
        wTrickedDiffOnZMod w b H P x) =
      (fun x : ZMod P => if H < x.val ∧ x.val ≤ 2*H then
        (Nat.totient (primorialW w) : ℝ) / (primorialW w : ℝ) * Λ (primorialW w*x.val+b) - 1
        else 0) := by
    funext x
    unfold wTrickedDiffOnZMod wTrickedLamOnZMod intervalIndReal
    split_ifs <;> first | omega | ring
  rw [heq] at h
  exact h

set_option maxHeartbeats 600000 in

theorem cutSmall3_prime_dyadic_of_prefix (hpre : PrefixCutUniformity) :
    ∀ η : ℝ, 0 < η →
      ∃ w₀ : ℕ, 2 ≤ w₀ ∧ ∀ w ≥ w₀, ∀ M : ℕ, 5 ≤ M →
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (P : ℕ) [NeZero P], P.Prime →
          2*M*H < P → P ≤ 4*M*H → ∀ b : ℕ, b < gtW w → Nat.Coprime b (gtW w) →
          CutSmall 3 P (fun x => if H < x.val ∧ x.val ≤ 2*H then
            (Nat.totient (gtW w) : ℝ) / (gtW w : ℝ) * PrimeHalfGap.weight (gtW w*x.val+b) - 1
            else 0) η := by
  intro η hη
  obtain ⟨w₀, hw₀, hu⟩ := cutSmall3_lambda_dyadic_of_prefix hpre (η/2) (by positivity)
  refine ⟨w₀, hw₀, ?_⟩
  intro w hw M hM
  obtain ⟨A, hA, hmain⟩ := hu w hw M hM
  obtain ⟨B, hB, herr⟩ := dyadic_prime_power_l1 (gtW w) (TZPS.primorial_pos _) (η:=η/2)
    (by positivity)
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro H hH P _ hp hlo hhi b hb hcop
  have hHP : H ≤ P := (Nat.le_mul_of_pos_left H (by omega : 0 < 2*M)).trans hlo.le
  let a : ℝ := (Nat.totient (gtW w) : ℝ) / (gtW w : ℝ)
  let T : ZMod P → ℕ := fun x => gtW w * x.val + b
  let f : ZMod P → ℝ := fun x => if H < x.val ∧ x.val ≤ 2*H then a * Λ (T x) - 1 else 0
  let g : ZMod P → ℝ := fun x => if H < x.val ∧ x.val ≤ 2*H then
    a * (Λ (T x) - PrimeHalfGap.weight (T x)) else 0
  have h₂ : CutSmall3 P g (η/2) :=
    cutSmall3_of_l1 (P:=P) (f:=g) (herr H (by omega) P b hHP hb)
  have h₁ : CutSmall3 P f (η/2) := hmain H (by omega) P hp hlo hhi b hb hcop
  have h := cutSmall3_sub h₁ h₂
  rw [show η/2+η/2 = η by ring] at h
  have heq : (fun x => f x - g x) =
      (fun x : ZMod P => if H < x.val ∧ x.val ≤ 2*H then
          a * PrimeHalfGap.weight (T x) - 1 else 0) := by
    funext x
    dsimp only [f,g]
    split <;> ring
  rw [heq] at h
  exact h

end MrtTt2018
end
