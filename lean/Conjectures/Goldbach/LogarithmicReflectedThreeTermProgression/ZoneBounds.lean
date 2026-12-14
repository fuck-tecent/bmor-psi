import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Zones
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ShortScales

/-! Both choices of the distinguished variable use fixed residue intervals. -/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators

variable {X A q a b N₀ : ℕ} {E : Finset ℕ}

theorem Sample.intE_many (hs : Sample X A q a b N₀ E) :
    (X:ℝ) ≤ ((intE E).card:ℝ) * (L X:ℝ)^(A+2) := by
  rw [intE, card_image_of_injective _ (show Function.Injective (Nat.cast : ℕ → ℤ) from Int.ofNat_injective)]
  exact hs.many

theorem Sample.intE_abs (hs : Sample X A q a b N₀ E) :
    ∀ n ∈ intE E, |n| ≤ 2*(X:ℤ) := by
  intro n hn
  obtain ⟨N,hN,rfl⟩ := mem_image.mp hn
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast (mem_Icc.mp (hs.sub hN)).2

theorem Sample.Z_div_I_le (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X) :
    Z X / (I X b).card ≤ 30 := by
  have hi : 0 < ((I X b).card : ℝ) := by exact_mod_cast card_pos.mpr (hs.I_nonempty hH)
  have hw : 0 < (W X : ℝ) := by exact_mod_cast W_pos X
  rw [Z, div_le_iff₀ hi, div_le_iff₀ hw, mul_right_comm (30:ℝ)]
  exact_mod_cast hs.I_lower hH

private theorem long_of_bounds {J : Finset ℤ} (hw : W X ≤ X)
    (hj : ∃ l u b : ℤ, J = (Ioc l u).filter fun n => n % (W X:ℤ) = b)
    (hb : ∀ x ∈ J, (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ)) :
    Long X J := by
  refine ⟨hj, ?_⟩
  obtain ⟨l,u,r,hex⟩ := hj
  have hp : 0 < (W X:ℤ) := by exact_mod_cast W_pos X
  have hr (x : ℤ) (hx : x ∈ J) : x % (W X:ℤ) = r :=
    (mem_filter.mp (hex ▸ hx : x ∈ (Ioc l u).filter fun n => n % (W X:ℤ) = r)).2
  have hc : J.card ≤ (Icc 0 (2*(X:ℤ) / W X)).card := by
    refine card_le_card_of_injOn (fun x => x / (W X:ℤ)) ?_ ?_
    · intro x hx
      have hh := hb x hx
      refine mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hp.le, ?_⟩
      exact (Int.le_ediv_iff_mul_le hp).mpr ((Int.ediv_mul_le x hp.ne').trans (by omega))
    · intro x hx y hy hxy
      change x / (W X:ℤ) = y / (W X:ℤ) at hxy
      rw [← Int.emod_add_mul_ediv x (W X), ← Int.emod_add_mul_ediv y (W X),
        hr x hx, hr y hy, hxy]
  rw [Int.card_Icc, sub_zero] at hc
  have hd := Int.ediv_nonneg (show 0 ≤ 2*(X:ℤ) by positivity) hp.le
  have hc' : (J.card:ℤ) ≤ 2*(X:ℤ)/W X + 1 := by omega
  have hc'' : (J.card:ℤ)*W X ≤ 10*(X:ℤ) := by
    have hs := mul_le_mul_of_nonneg_right hc' hp.le
    rw [add_mul, one_mul] at hs
    have hu := Int.ediv_mul_le (2*(X:ℤ)) hp.ne'
    omega
  have hpr : 0 < (W X:ℝ) := by exact_mod_cast W_pos X
  rw [Z, ← mul_div_assoc, le_div_iff₀ hpr]
  exact_mod_cast hc''

private theorem Jp_eq [NeZero q] (X b : ℕ) (z : ZMod q) :
    Jp X b z =
      (Ioc (((X/3 : ℕ) : ℤ) + (W X:ℤ) * z.val)
        (((2*X/5 : ℕ) : ℤ) + (W X:ℤ) * z.val)).filter
          (fun n => n % (W X:ℤ) = b) := by
  ext x
  rw [Jp, mem_image, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨h₁,h₂,h₃⟩ := FixedCluster.mem_starts.mp hn
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.add_mul_emod_self_left, ← Int.natCast_emod,h₃]
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    let n := x - (W X:ℤ) * z.val
    have hn : (n.toNat:ℤ) = x - (W X:ℤ) * z.val := Int.toNat_of_nonneg (by omega)
    refine ⟨n.toNat, FixedCluster.mem_starts.mpr ⟨by omega,by omega,?_⟩,by omega⟩
    apply (show Function.Injective (Nat.cast : ℕ → ℤ) from Int.ofNat_injective)
    rw [Int.natCast_emod, hn, Int.sub_mul_emod_self_left, h₃]


private theorem Sample.n_bounds (hs : Sample X A q a b N₀ E) (n : ℤ) (hn : n ∈ intE E) :
    (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ) ∧ (N₀:ℤ) ≤ n ∧ n ≤ (N₀:ℤ) + (X/100 : ℕ) ∧
      n % (W X:ℤ) = a := by
  obtain ⟨N,hN,rfl⟩ := mem_image.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs.sub hN)
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp (hs.narrow hN)
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [← Int.natCast_emod, hs.res N hN]

private theorem Sample.big (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X) :
    100 ≤ X ∧ W X ≤ X := by
  have hh := hs.W_le_H
  have hw := W_pos X
  omega

private theorem Sample.Jm_bounds (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X) :
    ∀ y ∈ Jm X a b N₀, (X:ℤ) ≤ 4*y ∧ 10*y ≤ 19*(X:ℤ) := by
  intro y hy
  have h := mem_Ioc.mp (mem_filter.mp hy).1
  have h₀ := (hs.big hH).1
  have h₁ := hs.base
  have h₂ := hs.last
  omega

private theorem Sample.coverM (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X) :
    ∀ n ∈ intE E, ∀ x ∈ Jm X a b N₀, n-x ∈ Ym X b := by
  intro n hn x hx
  obtain ⟨_,_,h₁,h₂,h₃⟩ := hs.n_bounds n hn
  obtain ⟨h₄,h₅⟩ := mem_filter.mp hx
  obtain ⟨h₆,h₇⟩ := mem_Ioc.mp h₄
  have h₈ := (hs.big hH).1
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hm := (show n ≡ (a:ℤ) [ZMOD (W X:ℤ)] from by
    change n % (W X:ℤ) = (a:ℤ) % (W X:ℤ)
    rw [← h₃, Int.emod_emod])
  have hx' : x ≡ ((a:ℤ) - b) [ZMOD (W X:ℤ)] := h₅
  have hmx := hm.sub hx'
  rw [sub_sub_cancel] at hmx
  have hb : b < W X := FixedCluster.wheelShifts_lt hs.wheel
  exact Eq.trans (show (n-x) % (W X:ℤ) = (b:ℤ) % (W X:ℤ) from hmx)
    (Int.emod_eq_of_lt (by omega) (by omega))

theorem Sample.zoneM (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X) :
    Zone X (intE E) (Jm X a b N₀) (Ym X b) := by
  obtain ⟨hX,hw⟩ := hs.big hH
  have hJ := hs.Jm_bounds hH
  have hY (y : ℤ) (hy : y ∈ Ym X b) : (X:ℤ) ≤ 4*y ∧ 10*y ≤ 19*(X:ℤ) := by
    have h := mem_Ioc.mp (mem_filter.mp hy).1
    omega
  refine ⟨long_of_bounds hw ⟨_,_,_,rfl⟩ hJ, long_of_bounds hw ⟨_,_,_,rfl⟩ hY,
    hJ, hY, ?_, hs.coverM hH⟩
  intro n hn y hy
  have h := mem_Ioc.mp (mem_filter.mp hy).1
  obtain ⟨h₁,h₂,_⟩ := hs.n_bounds n hn
  omega

theorem Sample.zoneP [NeZero q] (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X)
    (z : ZMod q) : Zone X (intE E) (Jp X b z) (Jm X a b N₀) := by
  obtain ⟨hX,hw⟩ := hs.big hH
  have hz : W X * z.val ≤ H X := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (z.val_lt.le.trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 20)))).trans hs.upper
  have ht : (W X:ℤ) * z.val ≤ H X := by exact_mod_cast hz
  have ht' : 0 ≤ (W X:ℤ) * z.val := by positivity
  have hJ (x : ℤ) (hx : x ∈ Jp X b z) : (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ) := by
    rw [Jp_eq] at hx
    have h := mem_Ioc.mp (mem_filter.mp hx).1
    omega
  have hm := hs.zoneM hH
  refine ⟨long_of_bounds hw ⟨_,_,_,Jp_eq X b z⟩ hJ, hm.longJ, hJ, hm.boundsJ,
    fun n hn y hy => hm.boundsY _ (hm.cover n hn y hy), ?_⟩
  intro n hn x hx
  rw [Jp_eq] at hx
  obtain ⟨_,_,h₁,h₂,h₃⟩ := hs.n_bounds n hn
  obtain ⟨h₄,h₅⟩ := mem_filter.mp hx
  have h₆ := mem_Ioc.mp h₄
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [Int.sub_emod, h₃, h₅]

end ShortAP
