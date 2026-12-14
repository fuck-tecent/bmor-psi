import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part007
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part013
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/- PairWindow.  -/
section
open Finset
namespace PrimeHalfGap.PairProgressions

theorem upper_variable (F G : ℕ → ℂ) (u A B : ℕ) :
    (∑ k ∈ Ioc A B, F (u-k)*G (u+k)) =
      ∑ v ∈ Ioc (u+A) (u+B), F (2*u-v)*G v := by
  apply sum_nbij' (fun k => u+k) (fun v => v-u)
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hk
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro v hv
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hv
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro k _
    omega
  · intro v hv
    have h := (mem_Ioc.mp hv).1
    omega
  · intro k _
    rw [show 2*u-(u+k) = u-k by omega]

private theorem interval_sum_bound (f : ℕ → ℂ) (a b : ℕ) (L : ℝ)
    (hf : ∀ n ∈ Ioc a b, ‖f n‖ ≤ L) :
    ‖∑ n ∈ Ioc a b, f n‖ ≤ ((b-a : ℕ) : ℝ) * L := by
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum hf).trans_eq (by simp)

theorem upper_window_rectification (F G : ℕ → ℂ) {u₀ u A B : ℕ} (hu : u₀ ≤ u)
    (hAB : A ≤ B) (L : ℝ)
    (hbound : ∀ v ∈ Ioc (u₀+A) (u+B), ‖F (2*u-v)*G v‖ ≤ L) :
    ‖(∑ k ∈ Ioc A B, F (u-k)*G (u+k)) -
      ∑ v ∈ Ioc (u₀+A) (u₀+B), F (2*u-v)*G v‖ ≤
      2*((u-u₀ : ℕ):ℝ)*L := by
  let f := fun v => F (2*u-v)*G v
  rw [upper_variable]
  change ‖(∑ v ∈ Ioc (u+A) (u+B), f v) - ∑ v ∈ Ioc (u₀+A) (u₀+B), f v‖ ≤ _
  have h1 := sum_Ioc_consecutive f (by omega : u₀+A ≤ u+A) (by omega : u+A ≤ u+B)
  have h2 := sum_Ioc_consecutive f (by omega : u₀+A ≤ u₀+B) (by omega : u₀+B ≤ u+B)
  have he : (∑ v ∈ Ioc (u+A) (u+B), f v) - ∑ v ∈ Ioc (u₀+A) (u₀+B), f v =
      (∑ v ∈ Ioc (u₀+B) (u+B), f v) - ∑ v ∈ Ioc (u₀+A) (u+A), f v := by
    linear_combination h1 - h2
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hlow := interval_sum_bound f (u₀+A) (u+A) L (fun v hv =>
    hbound v (mem_Ioc.mpr ⟨(mem_Ioc.mp hv).1,(mem_Ioc.mp hv).2.trans (by omega)⟩))
  have hhigh := interval_sum_bound f (u₀+B) (u+B) L (fun v hv =>
    hbound v (mem_Ioc.mpr ⟨lt_of_le_of_lt (by omega) (mem_Ioc.mp hv).1,(mem_Ioc.mp hv).2⟩))
  rw [show u+A-(u₀+A)=u-u₀ by omega] at hlow
  rw [show u+B-(u₀+B)=u-u₀ by omega] at hhigh
  linarith

end PrimeHalfGap.PairProgressions
end

/- PairBlockConvolution.  -/
section
open Finset
namespace PrimeHalfGap.PairProgressions

private theorem slice {N J : ℕ} [NeZero N] (hJ : J < N) {A : Type*} [AddCommMonoid A]
    (f : ZMod N → A) :
    (∑ x : ZMod N, if x.val ∈ Ioc 0 J then f x else 0) = ∑ j ∈ Ioc 0 J, f (j : ZMod N) := by
  rw [← sum_filter]
  apply sum_nbij' ZMod.val (fun j : ℕ => (j : ZMod N))
  · exact fun x hx => (mem_filter.mp hx).2
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, by rw [ZMod.val_natCast_of_lt ((mem_Ioc.mp hj).2.trans_lt hJ)]; exact hj⟩
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun j hj => ZMod.val_natCast_of_lt ((mem_Ioc.mp hj).2.trans_lt hJ)
  · intro x _
    rw [ZMod.natCast_zmod_val]

private theorem offset_transfer {N J : ℕ} [NeZero N] (hJ : J < N) (C : Finset ℕ)
    (s : ℕ → ℕ) (hs : ∀ u ∈ C, J ≤ s u ∧ s u < N) (hinj : Set.InjOn s ↑C)
    (F G : ℕ → ℂ) {E : ℝ} (hconv :
      (∑ v : ZMod N, ‖∑ y : ZMod N, F (v-y).val*(if y.val ∈ Ioc 0 J then G y.val else 0)‖^2) ≤ E) :
    (∑ u ∈ C, ‖∑ y ∈ Ioc 0 J, F (s u-y)*G y‖^2) ≤ E := by
  let G' (y : ZMod N) : ℂ := if y.val ∈ Ioc 0 J then G y.val else 0
  let F' (x : ZMod N) := F x.val
  let V (v : ZMod N) := ‖∑ y : ZMod N, F' (v-y)*G' y‖^2
  let v (u : ℕ) := (s u : ZMod N)
  have hvm (u : ℕ) (hu : u ∈ C) : (v u).val = s u := ZMod.val_natCast_of_lt (hs u hu).2
  have hi : Set.InjOn v ↑C := by
    intro a ha b hb hh
    apply hinj ha hb
    simpa only [hvm a ha,hvm b hb] using congrArg ZMod.val hh
  have he (u : ℕ) (hu : u ∈ C) : (∑ y ∈ Ioc 0 J, F (s u-y)*G y) =
      ∑ y : ZMod N, F' (v u-y)*G' y := by
    simp only [G',mul_ite,mul_zero]
    rw [slice hJ (fun y : ZMod N => F' (v u-y)*G y.val)]
    apply sum_congr rfl
    intro j hj
    have hv : (j : ZMod N).val = j := ZMod.val_natCast_of_lt ((mem_Ioc.mp hj).2.trans_lt hJ)
    have hsub : (j : ZMod N).val ≤ (v u).val := by rw [hv,hvm u hu]; exact (mem_Ioc.mp hj).2.trans (hs u hu).1
    simp only [F', ZMod.val_sub hsub, hv,hvm u hu]
  calc
    _ = ∑ u ∈ C, V (v u) := sum_congr rfl (fun u hu => by simp only [V,he u hu])
    _ = ∑ r ∈ C.image v, V r := (sum_image hi).symm
    _ ≤ ∑ r : ZMod N, V r := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hconv

private theorem offset_energy {N J : ℕ} [NeZero N] (hJ : J < N) (C : Finset ℕ)
    (s : ℕ → ℕ) (hs : ∀ u ∈ C, J ≤ s u ∧ s u < N) (hinj : Set.InjOn s ↑C)
    (F G : ℕ → ℂ) {δ : ℝ} (hF : ∀ k, ‖ZMod.dft (fun x : ZMod N => F x.val) k‖ ≤ δ) :
    (∑ u ∈ C, ‖∑ y ∈ Ioc 0 J, F (s u-y)*G y‖^2) ≤ δ^2 * ∑ y ∈ Ioc 0 J, ‖G y‖^2 := by
  let G' (y : ZMod N) : ℂ := if y.val ∈ Ioc 0 J then G y.val else 0
  have hG : (∑ y : ZMod N, ‖G' y‖^2) = ∑ j ∈ Ioc 0 J, ‖G j‖^2 := by
    simp only [G',apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0)]
    rw [slice hJ (fun y : ZMod N => ‖G y.val‖^2)]
    exact sum_congr rfl (fun j hj => by rw [ZMod.val_natCast_of_lt ((mem_Ioc.mp hj).2.trans_lt hJ)])
  apply offset_transfer hJ C s hs hinj F G
  simpa only [hG] using PrimeHalfGap.FourierEnergy.convolution_bound (fun x : ZMod N => F x.val) G' hF

private theorem offset_energy_right {N J : ℕ} [NeZero N] (hJ : J < N) (C : Finset ℕ)
    (s : ℕ → ℕ) (hs : ∀ u ∈ C, J ≤ s u ∧ s u < N) (hinj : Set.InjOn s ↑C)
    (F G : ℕ → ℂ) {δ : ℝ} (hG : ∀ k, ‖ZMod.dft
      (fun y : ZMod N => if y.val ∈ Ioc 0 J then G y.val else 0) k‖ ≤ δ) :
    (∑ u ∈ C, ‖∑ y ∈ Ioc 0 J, F (s u-y)*G y‖^2) ≤ δ^2 * ∑ x : ZMod N, ‖F x.val‖^2 := by
  let G' (y : ZMod N) : ℂ := if y.val ∈ Ioc 0 J then G y.val else 0
  let F' (x : ZMod N) := F x.val
  apply offset_transfer hJ C s hs hinj F G
  have ex (v : ZMod N) : (∑ y : ZMod N, F' (v-y)*G' y) =
      ∑ x : ZMod N, G' (v-x)*F' x := by
    calc
      _ = ∑ x : ZMod N, F' (v-(v-x))*G' (v-x) :=
        ((Equiv.subLeft v).sum_comp (fun y : ZMod N => F' (v-y)*G' y)).symm
      _ = _ := by simp only [sub_sub_cancel,mul_comm]
  change (∑ v : ZMod N, ‖∑ y : ZMod N, F' (v-y)*G' y‖^2) ≤ _
  simp_rw [ex]
  exact PrimeHalfGap.FourierEnergy.convolution_bound G' F' hG

private theorem shift_interval (P : ℕ → ℂ) (v J : ℕ) :
    (∑ n ∈ Ioc v (v+J), P n) = ∑ y ∈ Ioc 0 J, P (v+y) := by
  apply sum_nbij' (·-v) (v+·)
  · intro n hn; have := mem_Ioc.mp hn; apply mem_Ioc.mpr; omega
  · intro n hn; have := mem_Ioc.mp hn; apply mem_Ioc.mpr; omega
  · intro n hn; have := mem_Ioc.mp hn; omega
  · omega
  · intro n hn; have := mem_Ioc.mp hn; rw [show v+(n-v)=n by omega]

private theorem integer_block_eq {u₀ A B u : ℕ} (hAB : A ≤ B) (hBu : B ≤ u₀)
    (hu : u₀ ≤ u) (F G : ℕ → ℂ) :
    ‖∑ v ∈ Ioc (u₀+A) (u₀+B), F (2*u-v)*G v‖^2 =
      ‖∑ y ∈ Ioc 0 (B-A), F (u₀-B+(2*(u-u₀)+(B-A)-y))*G (u₀+A+y)‖^2 := by
  rw [show u₀+B=u₀+A+(B-A) by omega,shift_interval]
  congr 1
  congr 1
  apply sum_congr rfl
  intro y hy
  have := mem_Ioc.mp hy
  congr 2
  omega

theorem block_convolution_bound {u₀ A B K N : ℕ} [NeZero N] (hAB : A ≤ B)
    (hBu : B ≤ u₀) (hN : 2*K+(B-A)<N) (C : Finset ℕ)
    (hC : ∀ u ∈ C, u₀ ≤ u ∧ u ≤ u₀+K) (F G : ℕ → ℂ)
    {δ : ℝ} (hF : ∀ k, ‖ZMod.dft (fun x : ZMod N => F (u₀-B+x.val)) k‖ ≤ δ) :
    (∑ u ∈ C, ‖∑ v ∈ Ioc (u₀+A) (u₀+B), F (2*u-v)*G v‖^2) ≤
      δ^2 * ∑ j ∈ Ioc 0 (B-A), ‖G (u₀+A+j)‖^2 := by
  let s (u : ℕ) := 2*(u-u₀)+(B-A)
  have hs (u : ℕ) (hu : u ∈ C) : B-A ≤ s u ∧ s u < N := by
    have := hC u hu
    dsimp [s]
    omega
  have hi : Set.InjOn s ↑C := by
    intro a ha b hb ex
    have := hC a ha
    have := hC b hb
    dsimp [s] at ex
    omega
  have H := offset_energy (N := N) (J := B-A) (by omega) C s hs hi
    (fun x => F (u₀-B+x)) (fun y => G (u₀+A+y)) hF
  exact (le_of_eq (sum_congr rfl (fun u hu => integer_block_eq hAB hBu (hC u hu).1 F G))).trans H

theorem block_convolution_bound_right {u₀ A B K N : ℕ} [NeZero N] (hAB : A ≤ B)
    (hBu : B ≤ u₀) (hN : 2*K+(B-A)<N) (C : Finset ℕ)
    (hC : ∀ u ∈ C, u₀ ≤ u ∧ u ≤ u₀+K) (F G : ℕ → ℂ)
    {δ : ℝ} (hG : ∀ k, ‖ZMod.dft (fun y : ZMod N =>
      if y.val ∈ Ioc 0 (B-A) then G (u₀+A+y.val) else 0) k‖ ≤ δ) :
    (∑ u ∈ C, ‖∑ v ∈ Ioc (u₀+A) (u₀+B), F (2*u-v)*G v‖^2) ≤
      δ^2 * ∑ x : ZMod N, ‖F (u₀-B+x.val)‖^2 := by
  let s (u : ℕ) := 2*(u-u₀)+(B-A)
  have hs (u : ℕ) (hu : u ∈ C) : B-A ≤ s u ∧ s u < N := by
    have := hC u hu
    dsimp [s]
    omega
  have hi : Set.InjOn s ↑C := by
    intro a ha b hb ex
    have := hC a ha
    have := hC b hb
    dsimp [s] at ex
    omega
  have H := offset_energy_right (N := N) (J := B-A) (by omega) C s hs hi
    (fun x => F (u₀-B+x)) (fun y => G (u₀+A+y)) hG
  exact (le_of_eq (sum_congr rfl (fun u hu => integer_block_eq hAB hBu (hC u hu).1 F G))).trans H

private theorem rectification_energy_transfer {u₀ A B K : ℕ} (hAB : A ≤ B)
    (C : Finset ℕ) (hC : ∀ u ∈ C, u₀ ≤ u ∧ u ≤ u₀+K) (F G : ℕ → ℂ)
    {E L : ℝ} (hL : 0 ≤ L)
    (hδ : (∑ u ∈ C, ‖∑ v ∈ Ioc (u₀+A) (u₀+B), F (2*u-v)*G v‖^2) ≤ E)
    (hbound : ∀ u ∈ C, ∀ v ∈ Ioc (u₀+A) (u+B), ‖F (2*u-v)*G v‖ ≤ L) :
    (∑ u ∈ C, ‖∑ k ∈ Ioc A B, F (u-k)*G (u+k)‖^2) ≤ 2*E + 2*C.card*(2*K*L)^2 := by
  let bulk := fun u => ∑ v ∈ Ioc (u₀+A) (u₀+B), F (2*u-v)*G v
  let err : ℝ := 2*K*L
  change (∑ u ∈ C, ‖bulk u‖^2) ≤ E at hδ
  have hE : 0 ≤ err := by dsimp [err]; positivity
  calc
    _ ≤ ∑ u ∈ C, (2*‖bulk u‖^2 + 2*err^2) := by
      apply sum_le_sum
      intro u hu
      let raw := ∑ k ∈ Ioc A B, F (u-k)*G (u+k)
      have diff := upper_window_rectification F G (hC u hu).1 hAB L (hbound u hu)
      change ‖raw-bulk u‖ ≤ _ at diff
      have leK : ((u-u₀:ℕ):ℝ) ≤ K := by exact_mod_cast (show u-u₀ ≤ K by have := hC u hu; omega)
      have diff' : ‖raw-bulk u‖ ≤ err := diff.trans (by dsimp [err]; gcongr)
      have hraw : ‖raw‖ ≤ ‖bulk u‖ + err := by
        calc
          _ = ‖raw-bulk u+bulk u‖ := by rw [sub_add_cancel]
          _ ≤ _ := (norm_add_le ..).trans (by linarith)
      have hsq := pow_le_pow_left₀ (norm_nonneg raw) hraw 2
      change ‖raw‖^2 ≤ _
      nlinarith only [hsq,sq_nonneg (‖bulk u‖-err)]
    _ = 2 * (∑ u ∈ C, ‖bulk u‖^2) + 2*C.card*err^2 := by
      rw [sum_add_distrib, ← mul_sum]
      simp [nsmul_eq_mul]
      ring
    _ ≤ _ := by
      dsimp only [err]
      linarith only [hδ]

theorem actual_block_energy {u₀ A B K N : ℕ} [NeZero N] (hAB : A ≤ B)
    (hBu : B ≤ u₀) (hN : 2*K+(B-A)<N) (C : Finset ℕ)
    (hC : ∀ u ∈ C, u₀ ≤ u ∧ u ≤ u₀+K) (F G : ℕ → ℂ)
    {δ L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ k, ‖ZMod.dft (fun x : ZMod N => F (u₀-B+x.val)) k‖ ≤ δ)
    (hbound : ∀ u ∈ C, ∀ v ∈ Ioc (u₀+A) (u+B), ‖F (2*u-v)*G v‖ ≤ L) :
    (∑ u ∈ C, ‖∑ k ∈ Ioc A B, F (u-k)*G (u+k)‖^2) ≤
      2*δ^2*(∑ j ∈ Ioc 0 (B-A), ‖G (u₀+A+j)‖^2) + 2*C.card*(2*K*L)^2 := by
  simpa only [mul_assoc] using rectification_energy_transfer hAB C hC F G hL
    (block_convolution_bound hAB hBu hN C hC F G hF) hbound

theorem actual_block_energy_right {u₀ A B K N : ℕ} [NeZero N] (hAB : A ≤ B)
    (hBu : B ≤ u₀) (hN : 2*K+(B-A)<N) (C : Finset ℕ)
    (hC : ∀ u ∈ C, u₀ ≤ u ∧ u ≤ u₀+K) (F G : ℕ → ℂ)
    {δ L : ℝ} (hL : 0 ≤ L)
    (hG : ∀ k, ‖ZMod.dft (fun y : ZMod N =>
      if y.val ∈ Ioc 0 (B-A) then G (u₀+A+y.val) else 0) k‖ ≤ δ)
    (hbound : ∀ u ∈ C, ∀ v ∈ Ioc (u₀+A) (u+B), ‖F (2*u-v)*G v‖ ≤ L) :
    (∑ u ∈ C, ‖∑ k ∈ Ioc A B, F (u-k)*G (u+k)‖^2) ≤
      2*δ^2*(∑ x : ZMod N, ‖F (u₀-B+x.val)‖^2) + 2*C.card*(2*K*L)^2 := by
  simpa only [mul_assoc] using rectification_energy_transfer hAB C hC F G hL
    (block_convolution_bound_right hAB hBu hN C hC F G hG) hbound

end PrimeHalfGap.PairProgressions
end

/- PairBlocks.  -/
section
open Finset
namespace PrimeHalfGap.PairProgressions

theorem all_blocks_energy_either {lo A B J K N : ℕ} [NeZero N] (hAB : A ≤ B)
    (hBl : B ≤ lo) (hK : 0 < K) (hN : 2*K+(B-A)<N) (C : Finset ℕ)
    (hC : ∀ u ∈ C, lo ≤ u ∧ u ≤ lo+J) (F G : ℕ → ℂ)
    {δ L E : ℝ} (hL : 0 ≤ L)
    (hFourier : ∀ b ≤ J/K,
      ((∀ k, ‖ZMod.dft (fun x : ZMod N => F (lo+b*K-B+x.val)) k‖ ≤ δ) ∧
        (∑ j ∈ Ioc 0 (B-A), ‖G (lo+b*K+A+j)‖^2) ≤ E) ∨
      ((∀ k, ‖ZMod.dft (fun y : ZMod N => if y.val ∈ Ioc 0 (B-A) then
        G (lo+b*K+A+y.val) else 0) k‖ ≤ δ) ∧
        (∑ x : ZMod N, ‖F (lo+b*K-B+x.val)‖^2) ≤ E))
    (hbound : ∀ u ∈ C, ∀ v ∈ Ioc (lo+A) (u+B), ‖F (2*u-v)*G v‖ ≤ L) :
    (∑ u ∈ C, ‖∑ k ∈ Ioc A B, F (u-k)*G (u+k)‖^2) ≤
      ((J/K+1:ℕ):ℝ)*(2*δ^2*E) + 2*C.card*(2*K*L)^2 := by
  let index := fun u : ℕ => (u-lo)/K
  let block := fun b => C.filter (fun u => index u=b)
  let S := range (J/K+1)
  let T := fun u => ‖∑ k ∈ Ioc A B, F (u-k)*G (u+k)‖^2
  have hmap (u : ℕ) (hu : u ∈ C) : index u ∈ S := by
    have h := hC u hu
    apply mem_range.mpr
    change (u-lo)/K < J/K+1
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hsum : (∑ b ∈ S, ∑ u ∈ block b, T u) = ∑ u ∈ C, T u :=
    sum_fiberwise_of_maps_to hmap T
  have hcard : (∑ b ∈ S, ((block b).card:ℝ)) = C.card := by
    simpa [block] using sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))
  change (∑ u ∈ C, T u) ≤ _
  rw [← hsum]
  have each (b : ℕ) (hb : b ∈ S) :
      (∑ u ∈ block b, T u) ≤ 2*δ^2*E + 2*(block b).card*(2*K*L)^2 := by
    have hr : b ≤ J/K := Nat.le_of_lt_succ (mem_range.mp hb)
    have hB0 : B ≤ lo+b*K := hBl.trans (by omega)
    have hu' (u : ℕ) (hu : u ∈ block b) : lo+b*K ≤ u ∧ u ≤ lo+b*K+K := by
      obtain ⟨hu0,hb0⟩ := mem_filter.mp hu
      have huz := hC u hu0
      change (u-lo)/K = b at hb0
      have hmod := Nat.mod_add_div (u-lo) K
      rw [hb0,mul_comm K b] at hmod
      have hlt := Nat.mod_lt (u-lo) hK
      omega
    have hbnd : ∀ u ∈ block b, ∀ v ∈ Ioc (lo+b*K+A) (u+B), ‖F (2*u-v)*G v‖ ≤ L :=
      fun u hu v hv => hbound u (mem_filter.mp hu).1 v (mem_Ioc.mpr
        ⟨lt_of_le_of_lt (by omega) (mem_Ioc.mp hv).1, (mem_Ioc.mp hv).2⟩)
    rcases hFourier b hr with ⟨hf,hg⟩ | ⟨hg,hf⟩
    · exact (actual_block_energy hAB hB0 hN (block b) hu' F G hL hf hbnd).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left hg (by positivity)) _)
    · exact (actual_block_energy_right hAB hB0 hN (block b) hu' F G hL hg hbnd).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left hf (by positivity)) _)
  calc
    _ ≤ ∑ b ∈ S, (2*δ^2*E + 2*(block b).card*(2*K*L)^2) := sum_le_sum each
    _ = _ := by
      simp only [sum_add_distrib, sum_const, S, card_range, nsmul_eq_mul, ← sum_mul, ← mul_sum]
      rw [show (∑ i ∈ range (J/K+1), ((block i).card:ℝ)) = C.card from hcard]

theorem all_blocks_energy {lo A B J K N : ℕ} [NeZero N] (hAB : A ≤ B)
    (hBl : B ≤ lo) (hK : 0 < K) (hN : 2*K+(B-A)<N) (C : Finset ℕ)
    (hC : ∀ u ∈ C, lo ≤ u ∧ u ≤ lo+J) (F G : ℕ → ℂ)
    {δ L E : ℝ} (hL : 0 ≤ L)
    (hF : ∀ b ≤ J/K, ∀ k, ‖ZMod.dft (fun x : ZMod N => F (lo+b*K-B+x.val)) k‖ ≤ δ)
    (hG : ∀ b ≤ J/K, (∑ j ∈ Ioc 0 (B-A), ‖G (lo+b*K+A+j)‖^2) ≤ E)
    (hbound : ∀ u ∈ C, ∀ v ∈ Ioc (lo+A) (u+B), ‖F (2*u-v)*G v‖ ≤ L) :
    (∑ u ∈ C, ‖∑ k ∈ Ioc A B, F (u-k)*G (u+k)‖^2) ≤
      ((J/K+1:ℕ):ℝ)*(2*δ^2*E) + 2*C.card*(2*K*L)^2 := by
  exact all_blocks_energy_either hAB hBl hK hN C hC F G hL
    (fun b hb => Or.inl ⟨hF b hb,hG b hb⟩) hbound

end PrimeHalfGap.PairProgressions
end

/- PairClassEnergy.  -/
section
open Finset
namespace PrimeHalfGap.PairProgressions

theorem divisor_energy_bound (C : Finset ℕ) {M H t K N : ℕ} [NeZero N] (ht : 0 < t)
    (hM : 2*H ≤ M) (hK : 0 < K) (hN : 2*K+((2*H)/t-H/t)<N)
    (hC : C ⊆ Ioc M (M+H)) (F G : ℕ → ℂ) {δ E L : ℝ} (hL : 0 ≤ L)
    (hFourier : ∀ r < t, ∀ b ≤ ((M+H)/t-M/t)/K,
      ((∀ k, ‖ZMod.dft (fun x : ZMod N => F (r+(M/t+b*K-(2*H)/t+x.val)*t)) k‖ ≤ δ) ∧
        (∑ j ∈ Ioc 0 ((2*H)/t-H/t), ‖G (r+(M/t+b*K+H/t+j)*t)‖^2) ≤ E) ∨
      ((∀ k, ‖ZMod.dft (fun y : ZMod N => if y.val ∈ Ioc 0 ((2*H)/t-H/t) then
        G (r+(M/t+b*K+H/t+y.val)*t) else 0) k‖ ≤ δ) ∧
        (∑ x : ZMod N, ‖F (r+(M/t+b*K-(2*H)/t+x.val)*t)‖^2) ≤ E))
    (hbound : ∀ r < t, ∀ u ∈ quotientCenters C t r, ∀ v ∈ Ioc (M/t+H/t) (u+(2*H)/t),
      ‖F (r+(2*u-v)*t)*G (r+v*t)‖ ≤ L) :
    (∑ m ∈ C, ‖∑ d ∈ (Ioc H (2*H)).filter (t ∣ ·), F (m-d)*G (m+d)‖^2) ≤
      (t:ℝ)*(((M+H)/t-M/t)/K+1:ℕ)*(2*δ^2*E) + 2*C.card*(2*K*L)^2 := by
  have hmin (m : ℕ) (hm : m ∈ C) : 2*H ≤ m := hM.trans (mem_Ioc.mp (hC hm)).1.le
  rw [pair_energy_split C H t ht hmin F G]
  have hb : (2*H)/t ≤ M/t := Nat.div_le_div_right hM
  have ha : H/t ≤ (2*H)/t := Nat.div_le_div_right (by omega)
  let J := (M+H)/t-M/t
  have hU (r : ℕ) (u : ℕ) (hu : u ∈ quotientCenters C t r) : M/t ≤ u ∧ u ≤ M/t+J := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    have hmC := mem_Ioc.mp (hC (mem_filter.mp hm).1)
    have h1 : M/t ≤ m/t := Nat.div_le_div_right hmC.1.le
    have h2 : m/t ≤ (M+H)/t := Nat.div_le_div_right hmC.2
    dsimp [J]; omega
  let P := ((J/K+1:ℕ):ℝ)*(2*δ^2*E)
  calc
    _ ≤ ∑ r ∈ range t, (P + 2*(quotientCenters C t r).card*(2*K*L)^2) := by
      apply sum_le_sum
      intro r hr
      have hr' := mem_range.mp hr
      exact all_blocks_energy_either ha hb hK hN (quotientCenters C t r) (hU r)
        (fun n => F (r+n*t)) (fun n => G (r+n*t)) hL (hFourier r hr') (hbound r hr')
    _ = _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul, ← sum_mul, ← mul_sum, sum_quotientCenters_card C t ht]
      dsimp only [P,J]
      ring

end PrimeHalfGap.PairProgressions
end

/- IntegerDFT.  -/
section
open Finset

namespace PrimeHalfGap.PairProgressions

theorem dft_block_character {N : ℕ} [NeZero N] (start : ℕ) (f : ℕ → ℂ) (k : ZMod N) :
    ZMod.dft (fun x : ZMod N => f (start+x.val)) k =
      ZMod.stdAddChar ((start : ZMod N)*k) *
        ∑ u ∈ Ico start (start+N), f u * ZMod.stdAddChar (-((u : ZMod N)*k)) := by
  classical
  rw [ZMod.dft_apply, Finset.mul_sum]
  simp only [smul_eq_mul]
  apply sum_nbij' (fun x : ZMod N => start + x.val) (fun u : ℕ => ((u - start : ℕ) : ZMod N))
  · intro x _
    exact mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left x.val_lt _⟩
  · simp
  · intro x _
    simp
  · intro u hu
    obtain ⟨hl, hr⟩ := mem_Ico.mp hu
    rw [ZMod.val_natCast_of_lt (show u-start < N by omega)]
    omega
  · intro x _
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [mul_left_comm _ (f _), ← AddChar.map_add_eq_mul]
    have h : (start : ZMod N)*k + -(((start : ZMod N) + x)*k) = -(x*k) := by ring
    rw [h,mul_comm]

theorem negative_character_eq_exp {N : ℕ} [NeZero N] (k : ZMod N) (u : ℕ) :
    ZMod.stdAddChar (-((u : ZMod N)*k)) =
      Complex.exp ((((-2*Real.pi*(k.val : ℝ)/N)*(u:ℝ) : ℝ) : ℂ)*Complex.I) := by
  have h : -((u : ZMod N)*k) = (((-((u:ℤ)*(k.val:ℤ))):ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem dft_block_exp {N : ℕ} [NeZero N] (start : ℕ) (f : ℕ → ℂ) (k : ZMod N) :
    ZMod.dft (fun x : ZMod N => f (start+x.val)) k =
      ZMod.stdAddChar ((start : ZMod N)*k) *
        ∑ u ∈ Ico start (start+N),
          f u * Complex.exp ((((-2*Real.pi*(k.val:ℝ)/N)*(u:ℝ):ℝ):ℂ)*Complex.I) := by
  simp_rw [dft_block_character,negative_character_eq_exp]

theorem norm_dft_block_exp {N : ℕ} [NeZero N] (start : ℕ) (f : ℕ → ℂ) (k : ZMod N) :
    ‖ZMod.dft (fun x : ZMod N => f (start+x.val)) k‖ =
      ‖∑ u ∈ Ico start (start+N),
          f u * Complex.exp ((((-2*Real.pi*(k.val:ℝ)/N)*(u:ℝ):ℝ):ℂ)*Complex.I)‖ := by
  rw [dft_block_exp,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]

theorem dft_block_le_of_all_radians {N : ℕ} [NeZero N] (start : ℕ) (f : ℕ → ℂ) {δ : ℝ}
    (h : ∀ α : ℝ, ‖∑ u ∈ Ico start (start+N),
      f u * Complex.exp ((((α*(u:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤ δ) :
    ∀ k, ‖ZMod.dft (fun x : ZMod N => f (start+x.val)) k‖ ≤ δ := by
  intro k
  rw [norm_dft_block_exp]
  exact h _

theorem dft_padded_le_of_all_radians {N J : ℕ} [NeZero N] (hJ : J < N)
    (start : ℕ) (f : ℕ → ℂ) {δ : ℝ}
    (h : ∀ α : ℝ, ‖∑ u ∈ Ioc start (start+J),
      f u * Complex.exp ((((α*(u:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤ δ) :
    ∀ k, ‖ZMod.dft (fun y : ZMod N => if y.val ∈ Ioc 0 J then f (start+y.val) else 0) k‖ ≤ δ := by
  let g := fun n : ℕ => if n ∈ Ioc start (start+J) then f n else 0
  have eq (y : ZMod N) : (if y.val ∈ Ioc 0 J then f (start+y.val) else 0) = g (start+y.val) := by
    have iff : y.val ∈ Ioc 0 J ↔ start+y.val ∈ Ioc start (start+J) := by simp only [mem_Ioc]; omega
    simp only [g,iff]
  simp_rw [eq]
  apply dft_block_le_of_all_radians start g
  intro α
  unfold g
  simp only [ite_mul,zero_mul, ← sum_filter]
  have he : (Ico start (start+N)).filter (· ∈ Ioc start (start+J)) = Ioc start (start+J) := by
    ext n
    simp only [mem_filter,mem_Ico,mem_Ioc]
    omega
  rw [he]
  exact h α

end PrimeHalfGap.PairProgressions
end

/- PairFourierComparison.  -/
section
open Finset
namespace PrimeHalfGap.PairProgressions

private theorem lower_bounds {x J : ℕ} (hx : x ≤ J) (lo B N : ℕ) :
    lo - B ≤ lo + x - B ∧ lo + x - B + N ≤ lo+2*J+B+N+2 := by omega

private theorem upper_bounds {x J A B : ℕ} (hx : x ≤ J) (hAB : A ≤ B) (lo N : ℕ) :
    lo-B ≤ lo+x+A+1 ∧ lo+x+A+(B-A)+1 ≤ lo+2*J+B+N+2 := by omega

private theorem boundary_bounds {lo J A B u v : ℕ} (hu : u ≤ lo+J)
    (hv : v ∈ Ioc (lo+A) (u+B)) (N : ℕ) :
    2*u-v ≤ lo+2*J+B+N+2 ∧ v ≤ lo+2*J+B+N+2 := by
  have h := mem_Ioc.mp hv
  omega

theorem difference_energy_from_short_sums (C : Finset ℕ) {M H t K N : ℕ} [NeZero N]
    (ht : 0 < t) (hM : 2*H ≤ M) (hK : 0 < K) (hN : 2*K+((2*H)/t-H/t)<N)
    (hC : C ⊆ Ioc M (M+H)) (P W : ℕ → ℂ) {δ L : ℝ} (hL : 0 ≤ L) :
    let lo := M/t
    let A := H/t
    let B := (2*H)/t
    let J := (M+H)/t-lo
    let seen := lo+2*J+B+N+2
    (∀ r < t, ∀ i ≤ seen, ‖P (r+i*t)‖ ≤ L ∧ ‖W (r+i*t)‖ ≤ L) →
    (∀ r < t, ∀ a b : ℕ, lo-B ≤ a → b ≤ seen → b-a ≤ N → ∀ α : ℝ,
      ‖∑ i ∈ Ico a b, (P (r+i*t)-W (r+i*t))*Complex.exp ((((α*(i:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤ δ) →
    (∑ m ∈ C, ‖∑ d ∈ (Ioc H (2*H)).filter (t ∣ ·),
      (P (m-d)*P (m+d)-W (m-d)*W (m+d))‖^2) ≤
      4*((t:ℝ)*((J/K+1:ℕ):ℝ)*(2*δ^2*(N*L^2)) + 2*C.card*(2*K*(2*L^2))^2) := by
  intro lo A B J seen hbound hFourier
  let D := fun n => P n - W n
  have hJ : B-A < N := by change (2*H)/t-H/t < N; omega
  have hΔ (r i : ℕ) (hr : r<t) (hi : i≤ seen) : ‖D (r+i*t)‖ ≤ 2*L := by
    obtain ⟨hp,hw⟩ := hbound r hr i hi
    exact (norm_sub_le ..).trans (by linarith)
  have bK (b : ℕ) (hb : b≤J/K) : b*K ≤ J := (Nat.le_div_iff_mul_le hK).mp hb
  have upper_center (r u : ℕ) (hu : u ∈ quotientCenters C t r) : u ≤ lo+J := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    have h := Nat.div_le_div_right (mem_Ioc.mp (hC (mem_filter.mp hm).1)).2 (c:=t)
    dsimp only [lo,J]; omega
  have l2upper (r b : ℕ) (hr : r<t) (hb : b≤J/K) :
      (∑ j ∈ Ioc 0 (B-A), ‖P (r+(lo+b*K+A+j)*t)‖^2) ≤ N*L^2 := by
    have hb' := bK b hb
    have hAB : A ≤ B := Nat.div_le_div_right (by omega : H ≤ 2*H)
    calc
      _ ≤ ∑ _j ∈ Ioc 0 (B-A), L^2 := by
        apply sum_le_sum
        intro j hj
        have hj' := (mem_Ioc.mp hj).2
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound r hr _ (by omega)).1 2
      _ ≤ _ := by
        simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
        gcongr
  have l2lower (r b : ℕ) (hr : r<t) (hb : b≤J/K) :
      (∑ x : ZMod N, ‖W (r+(lo+b*K-B+x.val)*t)‖^2) ≤ N*L^2 := by
    have hb' := bK b hb
    calc
      _ ≤ ∑ _x : ZMod N, L^2 := by
        apply sum_le_sum
        intro x _
        have hi : lo+b*K-B+x.val ≤ seen :=
          (Nat.add_le_add_left x.val_lt.le _).trans (lower_bounds hb' lo B N).2
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound r hr _ hi).2 2
      _ = _ := by simp [ZMod.card,nsmul_eq_mul]
  have hleft (r b : ℕ) (hr : r<t) (hb : b≤J/K) :
      ∀ k, ‖ZMod.dft (fun x : ZMod N => D (r+(lo+b*K-B+x.val)*t)) k‖ ≤ δ := by
    apply dft_block_le_of_all_radians (lo+b*K-B) (fun i => D (r+i*t))
    have hb' := bK b hb
    exact hFourier r hr _ _ (lower_bounds hb' lo B N).1 (lower_bounds hb' lo B N).2 (by omega)
  have hright (r b : ℕ) (hr : r<t) (hb : b≤J/K) :
      ∀ k, ‖ZMod.dft (fun y : ZMod N => if y.val ∈ Ioc 0 (B-A) then
        D (r+(lo+b*K+A+y.val)*t) else 0) k‖ ≤ δ := by
    let v := lo+b*K+A
    apply dft_padded_le_of_all_radians hJ v (fun i => D (r+i*t))
    have hb' := bK b hb
    have hAB : A ≤ B := Nat.div_le_div_right (by omega : H ≤ 2*H)
    have he : Ioc v (v+(B-A)) = Ico (v+1) (v+(B-A)+1) := by
      ext y; simp only [mem_Ioc,mem_Ico]; omega
    rw [he]
    have bounds := upper_bounds hb' hAB lo N
    exact hFourier r hr _ _ bounds.1 bounds.2 (by omega)
  have prods (r u v : ℕ) (hr : r<t) (hu : u ∈ quotientCenters C t r)
      (hv : v ∈ Ioc (lo+A) (u+B)) :
      ‖D (r+(2*u-v)*t)*P (r+v*t)‖ ≤ 2*L^2 ∧
        ‖W (r+(2*u-v)*t)*D (r+v*t)‖ ≤ 2*L^2 := by
    have hu' := upper_center r u hu
    have hx : 2*u-v ≤ seen := (boundary_bounds hu' hv N).1
    have hy : v ≤ seen := (boundary_bounds hu' hv N).2
    simp only [norm_mul]
    constructor
    · exact (mul_le_mul (hΔ r _ hr hx) (hbound r hr _ hy).1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · exact (mul_le_mul (hbound r hr _ hx).2 (hΔ r _ hr hy) (norm_nonneg _) hL).trans_eq (by ring)
  have h₁ := divisor_energy_bound C ht hM hK hN hC D P (show 0 ≤ 2*L^2 by positivity)
    (fun r hr b hb => Or.inl ⟨hleft r b hr hb,l2upper r b hr hb⟩)
    (fun r hr u hu v hv => (prods r u v hr hu hv).1)
  have h₂ := divisor_energy_bound C ht hM hK hN hC W D (show 0 ≤ 2*L^2 by positivity)
    (fun r hr b hb => Or.inr ⟨hright r b hr hb,l2lower r b hr hb⟩)
    (fun r hr u hu v hv => (prods r u v hr hu hv).2)
  let I := (Ioc H (2*H)).filter (t ∣ ·)
  let F := fun m => ∑ d ∈ I, D (m-d)*P (m+d)
  let G := fun m => ∑ d ∈ I, W (m-d)*D (m+d)
  have eq (m : ℕ) :
      (∑ d ∈ I, (P (m-d)*P (m+d)-W (m-d)*W (m+d))) = F m+G m := by
    unfold F G D
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  change (∑ m ∈ C, ‖∑ d ∈ I, _‖^2) ≤ _
  simp_rw [eq]
  calc
    _ ≤ ∑ m ∈ C, (2*‖F m‖^2+2*‖G m‖^2) := by
      apply sum_le_sum
      intro m _
      have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F m) (G m)) 2
      nlinarith only [hs,sq_nonneg (‖F m‖-‖G m‖)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      change (∑ m ∈ C, ‖F m‖^2) ≤ _ at h₁
      change (∑ m ∈ C, ‖G m‖^2) ≤ _ at h₂
      dsimp only [lo,J]
      linarith only [h₁,h₂]

end PrimeHalfGap.PairProgressions
end

/- PairBlockParameters.  -/
section
open Finset
namespace PrimeHalfGap.PairProgressions

def blockLength (H t V : ℕ) := (H/t)/V+1
def cyclicLength (H t V : ℕ) := 2*blockLength H t V + ((2*H)/t-H/t)+1

theorem divisor_block_parameters {H t V : ℕ} (ht : 0 < t) (hV : 0 < V)
    (hsize : t*V ≤ H) (M : ℕ) :
    let K := blockLength H t V
    let N := cyclicLength H t V
    0 < K ∧ 2*K+((2*H)/t-H/t)<N ∧ (((M+H)/t-M/t)/K)+1 ≤ 2*V ∧
      t*N ≤ 7*H ∧ (t*V)*K ≤ 2*H := by
  intro K N
  let A := H/t
  let J := (M+H)/t - M/t
  have hVA : V ≤ A := (Nat.le_div_iff_mul_le ht).mpr (by simpa [mul_comm] using hsize)
  have hA : 1 ≤ A := (show 1 ≤ V by omega).trans hVA
  have hKt : K = A/V+1 := rfl
  have hK : 0 < K := by rw [hKt]; exact Nat.succ_pos _
  have hKV : A < K*V := (Nat.div_lt_iff_lt_mul hV).mp (by omega)
  have hJ : J ≤ A+1 := by
    have h := Nat.add_div_le_div_add_div_add_one M H t
    change (M+H)/t - M/t ≤ H/t + 1
    omega
  have hJK : J/K ≤ V := by
    have h : J ≤ V*K := by rw [mul_comm V K]; omega
    simpa [Nat.mul_div_cancel _ hK] using (Nat.div_le_div_right h (c:=K))
  have hKtV : K*V ≤ 2*A := by
    rw [hKt,Nat.add_mul,one_mul]
    have h := Nat.div_mul_le_self A V
    omega
  have hAv : A*t ≤ H := Nat.div_mul_le_self H t
  have hB : (2*H)/t ≤ 2*A+1 := by
    simpa only [two_mul,A] using Nat.add_div_le_div_add_div_add_one H H t
  have hN : N ≤ 7*A := by
    have ha := Nat.div_le_self A V
    change 2*K+((2*H)/t-A)+1 ≤ 7*A
    omega
  refine ⟨hK,Nat.lt_succ_self _,?_,?_,?_⟩
  · change J/K+1 ≤ 2*V
    omega
  · calc
      _ ≤ t*(7*A) := Nat.mul_le_mul_left _ hN
      _ = 7*(A*t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hAv
  · calc
      _ = (K*V)*t := by ring
      _ ≤ (2*A)*t := Nat.mul_le_mul_right _ hKtV
      _ = 2*(A*t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hAv

theorem divisor_energy_scale {H t V K N D C δ L : ℝ}
    (hH : 0 < H) (ht : 0 < t) (hV : 1 ≤ V) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hblocks : D ≤ 2*V) (hwidth : t*N ≤ 7*H) (hboundary : (t*V)*K ≤ 2*H)
    (hcenters : C ≤ H) :
    4*(t*D*(2*δ^2*(N*L^2)) + 2*C*(2*K*(2*L^2))^2) ≤
      H^3*(16*V*δ*L/H + 32*L^2/(t*V))^2 := by
  have vpos : 0 < V := by linarith
  have tvpos := mul_pos ht vpos
  have hcoef : 112*V ≤ 256*V^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hV) vpos.le,hV]
  have bulk : 4*(t*D*(2*δ^2*(N*L^2))) ≤ H^3*(16*V*δ*L/H)^2 := by
    calc
      _ = 8*(t*N)*D*δ^2*L^2 := by ring
      _ ≤ 8*(7*H)*(2*V)*δ^2*L^2 := by gcongr
      _ = (H*δ^2*L^2)*(112*V) := by ring
      _ ≤ (H*δ^2*L^2)*(256*V^2) := mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = _ := by field_simp; ring
  have smallK : K ≤ 2*H/(t*V) := (le_div_iff₀ tvpos).2 (by linarith only [hboundary])
  have edge : 4*(2*C*(2*K*(2*L^2))^2) ≤ H^3*(32*L^2/(t*V))^2 := by
    calc
      _ = 128*C*K^2*L^4 := by ring
      _ ≤ 128*H*(2*H/(t*V))^2*L^4 := by gcongr
      _ ≤ 256*H*(2*H/(t*V))^2*L^4 := by gcongr; norm_num
      _ = _ := by field_simp; ring
  have hprod : 0 ≤ (16*V*δ*L/H)*(32*L^2/(t*V)) := by positivity
  calc
    _ ≤ H^3*(16*V*δ*L/H)^2 + H^3*(32*L^2/(t*V))^2 := by linarith only [bulk,edge]
    _ ≤ _ := by rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith only [hprod]

theorem normalized_difference_energy (C : Finset ℕ) {M H t V : ℕ}
    (ht : 0 < t) (hV : 0 < V) (hsize : t*V ≤ H) (hM : 2*H ≤ M)
    (hC : C ⊆ Ioc M (M+H)) (P W : ℕ → ℂ) {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    let N := cyclicLength H t V
    let lo := M/t
    let B := (2*H)/t
    let J := (M+H)/t-lo
    let seen := lo+2*J+B+N+2
    (∀ r < t, ∀ i ≤ seen, ‖P (r+i*t)‖ ≤ L ∧ ‖W (r+i*t)‖ ≤ L) →
    (∀ r < t, ∀ a b : ℕ, lo-B ≤ a → b ≤ seen → b-a ≤ N → ∀ α : ℝ,
      ‖∑ i ∈ Ico a b, (P (r+i*t)-W (r+i*t))*Complex.exp ((((α*(i:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤ δ) →
    (∑ m ∈ C, ‖∑ d ∈ (Ioc H (2*H)).filter (t ∣ ·),
      (P (m-d)*P (m+d)-W (m-d)*W (m+d))‖^2) ≤
      (H:ℝ)^3*(16*V*δ*L/H + 32*L^2/((t:ℝ)*V))^2 := by
  intro N lo B J seen hbound hFourier
  let K := blockLength H t V
  have hp := divisor_block_parameters ht hV hsize M
  obtain ⟨hk,hfit,hblocks,hwidth,hboundary⟩ := hp
  have hN : 0 < N := by change 0 < 2*K+(B-H/t)+1; omega
  let : NeZero N := ⟨hN.ne'⟩
  have main := difference_energy_from_short_sums (N:=N) C ht hM hk hfit hC P W hL hbound hFourier
  have hH : 0 < H := (Nat.mul_pos ht hV).trans_le hsize
  have hc : C.card ≤ H := (card_le_card hC).trans_eq (by simp)
  apply main.trans
  apply divisor_energy_scale (by exact_mod_cast hH) (by exact_mod_cast ht)
    (by exact_mod_cast (show 1 ≤ V by omega)) (Nat.cast_nonneg K) (Nat.cast_nonneg _) hδ hL
  · exact_mod_cast hblocks
  · exact_mod_cast hwidth
  · exact_mod_cast hboundary
  · exact_mod_cast hc

end PrimeHalfGap.PairProgressions
end

/- DynamicComparison.  -/
section
open Filter
namespace PrimeHalfGap

def globalSmall (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
    meanSquare M (width X) (f X M) ≤ ε * (width X:ℝ)^3

theorem global_change {f g e : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ X M m, f X M m = g X M m+e X M m ∨ g X M m = f X M m+e X M m)
    (he : globalSmall e) : globalSmall f ↔ globalSmall g := by
  have step (F G : ℕ → ℕ → ℕ → ℝ)
      (hb : ∀ X M m, F X M m = G X M m+e X M m ∨ G X M m = F X M m+e X M m)
      (hG : globalSmall G) : globalSmall F := by
    intro ε hε
    filter_upwards [he (ε/4) (by positivity),hG (ε/4) (by positivity)] with X hc hd
    intro M hM hM'
    have h1 := hc M hM hM'
    have h2 := hd M hM hM'
    calc
      _ ≤ 2*meanSquare M (width X) (G X M)+2*meanSquare M (width X) (e X M) := by
        unfold meanSquare
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro m _
        rcases hb X M m with hh|hh
        · rw [hh]; nlinarith only [sq_nonneg (G X M m-e X M m)]
        · rw [hh]; nlinarith only [sq_nonneg (F X M m+2*e X M m)]
      _ ≤ _ := by linarith only [h1,h2]
  exact ⟨step g f (fun X M m => (h X M m).symm),step f g h⟩

theorem frozen_iff_dynamic {B : ℕ} (hB : 1 ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      variance X M (width X) ≤ ε*(width X : ℝ)^3) ↔
    globalSmall (fun X _ m => count (width X) m - screened (MovingScale.cutoff B X) (width X) m) := by
  let f X (_ : ℕ) m := count (width X) m - (width X:ℝ)*localModel X m
  let g X (_ : ℕ) m := count (width X) m - screened (MovingScale.cutoff B X) (width X) m
  let e X (_ : ℕ) m := screened (MovingScale.cutoff B X) (width X) m - (width X:ℝ)*localModel X m
  have hg : globalSmall f ↔ globalSmall g := global_change (e:=e)
    (fun X M m => Or.inl (by dsimp [f,g,e]; ring)) (dynamic_model_mean_square hB)
  refine Iff.trans ?_ hg
  constructor
  · intro h ε hε
    obtain ⟨T,_,hT⟩ := h ε hε
    exact eventually_atTop.2 ⟨T,hT⟩
  · intro h ε hε
    obtain ⟨T,hT⟩ := eventually_atTop.1 (h ε hε)
    exact ⟨max 10 T,le_max_left ..,fun X hX => hT X ((le_max_right ..).trans hX)⟩

end PrimeHalfGap
end

/- PairRoute.  -/
section
open Filter Finset
namespace PrimeHalfGap

noncomputable def smallGapDiscrepancy (B X _M m : ℕ) : ℝ :=
  let g := Wheel.weight (MovingScale.cutoff B X)
  triple (weight - g) weight weight (width X) m

noncomputable def shiftedPrimePairs (B X _M m : ℕ) : ℝ :=
  let g := Wheel.weight (MovingScale.cutoff B X)
  ∑ d ∈ Ioc (width X) (2*width X),
    g d * (weight (m-d) * weight (m+d) - g (m-d) * g (m+d))

theorem moving_split (B X M m : ℕ) :
    count (width X) m - screened (MovingScale.cutoff B X) (width X) m =
      shiftedPrimePairs B X M m + smallGapDiscrepancy B X M m := by
  unfold screened smallGapDiscrepancy shiftedPrimePairs count term triple
  simp only [Pi.sub_apply]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro d _; ring

theorem frozen_iff_shifted_pairs {B : ℕ} (hB : 1 ≤ B)
    (hsmall : globalSmall (smallGapDiscrepancy B)) :
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      variance X M (width X) ≤ ε*(width X : ℝ)^3) ↔ globalSmall (shiftedPrimePairs B) :=
  (frozen_iff_dynamic hB).trans (global_change (fun X M m => Or.inl (moving_split B X M m)) hsmall)

end PrimeHalfGap
end
