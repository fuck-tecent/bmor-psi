import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitZero

/-! Reduction of both signed frequency intervals to positive boxes, with simultaneous negation of the Kloosterman arguments. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter Fold

def signs : Finset ℤ := {-1,1}

theorem mem_signs {u : ℤ} : u ∈ signs ↔ u = -1 ∨ u = 1 := by simp [signs]

theorem signs_abs {u : ℤ} (hu : u ∈ signs) : |u| = 1 := by
  rcases mem_signs.mp hu with rfl|rfl <;> norm_num

theorem pair_live {I : ℝ} {u : ℤ} (hu : u ∈ signs) {j : ℕ} (hj : j ∈ Icc 1 ⌊I⌋₊) :
    u * j ∈ live I := by
  rw [live,mem_erase,modes,mem_Icc]
  have h := mem_Icc.mp hj
  rcases mem_signs.mp hu with rfl|rfl <;> simp only [neg_mul,one_mul] <;> omega

theorem sum_live (I : ℝ) (f : ℤ → ℂ) :
    ∑ k ∈ live I, f k = ∑ a ∈ signs, ∑ j ∈ Icc 1 ⌊I⌋₊, f (a*j) := by
  symm
  rw [← sum_product']
  refine sum_bij (fun p _ => p.1 * (p.2:ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact pair_live (mem_product.mp hp).1 (mem_product.mp hp).2
  · rintro ⟨a,i⟩ h ⟨b,j⟩ h' he
    simp only [mem_product,mem_signs,mem_Icc] at h h'
    rcases h with ⟨rfl|rfl,_⟩ <;> rcases h' with ⟨rfl|rfl,_⟩ <;>
      simp only [neg_mul,one_mul,Prod.mk.injEq] at he ⊢ <;> simp_all
  · intro z hz
    simp only [live,mem_erase,modes,mem_Icc] at hz
    rcases lt_or_gt_of_ne hz.1 with h|h
    · exact ⟨⟨-1,z.natAbs⟩,mem_product.mpr ⟨mem_signs.mpr (.inl rfl),
        mem_Icc.mpr (by omega)⟩,by simp only [neg_mul,one_mul]; omega⟩
    · exact ⟨⟨1,z.natAbs⟩,mem_product.mpr ⟨mem_signs.mpr (.inr rfl),
        mem_Icc.mpr (by omega)⟩,by simp only [one_mul]; omega⟩

variable {x N M Q R s H l X : ℕ} {C T K J : ℝ} {a b δ : ℤ}

theorem signed_block (hr : 0 < R) (ha : a ∈ signs) (A : ZMod H → Prop)
    (b δ : ℤ) (l i j : ℕ) (B : ℝ → ℂ) :
    modulusSum R s A C (a * i) (δ * l * (b * j)) B =
    (Real.sqrt R : ℂ) * block R s (a * δ * b) A C i (l*j) B := by
  rw [modulusSum,block,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨ht₀,hR,_⟩ := window_prop ht
  have hd : (Real.sqrt R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hu : Geo.K R (a*i) (δ*l*(b*j)) t = Geo.K R i (a*δ*b*((l*j:ℕ):ℤ)) t := by
    rcases mem_signs.mp ha with rfl|rfl
    · rw [neg_one_mul,neg_k ht₀ hR,Nat.cast_mul]
      congr 1
      ring
    · rw [one_mul,Nat.cast_mul]
      congr 1
      ring
  rw [hu,Complex.ofReal_mul,Complex.ofReal_natCast]
  field_simp

theorem quadrant :
    ∀ᶠ x : ℕ in atTop, ∀ {M N Q R s H l X : ℕ} {C T K J : ℝ},
    Data x M N Q R s H l X C T → ⌊K⌋₊ ≤ X → ⌊J⌋₊ ≤ X →
    ∀ {a b δ : ℤ}, a ∈ signs → b ∈ signs → |δ| = 1 →
    ∀ (A : ZMod H → Prop) (B : ℤ → ℤ → ℝ → ℂ),
    (∀ k ∈ live K, ∀ h ∈ live J, Test (W x ^ 100) (W x ^ 50) (B k h)) →
    ‖∑ i ∈ Icc 1 ⌊K⌋₊, ∑ j ∈ Icc 1 ⌊J⌋₊, modulusSum R s A C (a*i) (δ*l*(b*j))
      (B (a*i) (b*j))‖ ≤ Q * (1 / W x ^ 20000) := by
  filter_upwards [saving] with x hx
  intro M N Q R s H l X C T K J p hk hj a b δ ha hb hd A B hB
  have hr : 0 < R := zero_lt_two.trans_le p.rlo
  have hq : (0:ℝ) < Q := by exact_mod_cast (p.near.bounds p.box.hx).1
  let S := Icc 1 ⌊K⌋₊ ×ˢ Icc 1 ⌊J⌋₊
  have hs : Short S X := by
    intro z hz
    obtain ⟨hi,hj'⟩ := mem_product.mp hz
    exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hj').1, (mem_Icc.mp hi).2.trans hk,
      (mem_Icc.mp hj').2.trans hj⟩
  have hσ : |a * δ * b| = 1 := by rw [abs_mul,abs_mul,signs_abs ha,hd,signs_abs hb,one_mul,one_mul]
  have h := hx p _ hσ A S (fun z => B (a*z.1) (b*z.2)) hs (fun z hz =>
    hB _ (pair_live ha (mem_product.mp hz).1) _ (pair_live hb (mem_product.mp hz).2))
  rw [div_mul_eq_mul_div] at h
  simp_rw [signed_block hr ha, ← mul_sum]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    ← sum_product',mul_comm (Q:ℝ)]
  exact (div_le_iff₀ hq).mp h

theorem bilateral :
    ∀ᶠ x : ℕ in atTop, ∀ {M N Q R s H l X : ℕ} {C T K J : ℝ},
    Data x M N Q R s H l X C T → ⌊K⌋₊ ≤ X → ⌊J⌋₊ ≤ X →
    ∀ {d : ℤ}, d.natAbs = l → ∀ (A : ZMod H → Prop) (B : ℤ → ℤ → ℝ → ℂ),
    (∀ k ∈ live K, ∀ h ∈ live J, Test (W x ^ 100) (W x ^ 50) (B k h)) →
    ‖∑ k ∈ live K, ∑ h ∈ live J, modulusSum R s A C k (d*h) (B k h)‖ ≤
      4 * Q * (1 / W x ^ 20000) := by
  filter_upwards [quadrant] with x hx
  intro M N Q R s H l X C T K J p hk hj d hd A B hB
  have he : ∃ δ : ℤ, |δ| = 1 ∧ d = δ*l := by
    rcases le_total d 0 with hd'|hd'
    · exact ⟨-1,by norm_num,by rw [neg_one_mul]; omega⟩
    · exact ⟨1,by norm_num,by rw [one_mul]; omega⟩
  obtain ⟨δ,hδ,rfl⟩ := he
  simp_rw [sum_live]
  have hc : signs.card = 2 := by decide
  calc
    _ ≤ ∑ _a ∈ signs, ∑ _b ∈ signs, (Q:ℝ) * (1 / W x ^ 20000) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      rw [sum_comm]
      exact (norm_sum_le _ _).trans (sum_le_sum fun b hb => hx p hk hj ha hb hδ A B hB)
    _ = _ := by rw [sum_const, sum_const, hc]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

end TDAP.Complete
end
