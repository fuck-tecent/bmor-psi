import Conjectures.Goldbach.Ogp12FactorWeighted.FwAPair
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPExceptional

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Finset
open PDisp (Point T Rough)
noncomputable section

theorem fwCorr_sum {r a N : ℕ} [NeZero r] {A B C P G K H : ℝ}
    (hb : PDisp.CircleBound) (hi : PDisp.Inter) (hc : 0 ≤ C) (hs : PDisp.Spec C)
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hG : 1 ≤ G) (hK : 0 < K) (hH : 0 ≤ H)
    (har : a.Coprime r) {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (has : ∀ s ∈ S, a.Coprime s) (hrs : ∀ s ∈ S, r.Coprime s)
    (hsf : ∀ s ∈ S, Squarefree s) (hr : ∀ s ∈ S, Rough P s) (hg : ∀ s ∈ S, T s ≤ G)
    (hb' : 1 ≤ B) (ha : B ≤ A) (hm : ((r*N*N:ℕ):ℝ) ≤ B) (hh' : 4*H*r*B ≤ 4*A)
    (f : Point → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (hf' : ∀ z ∉ fwBox A, f z = 0)
    (p : ℤ → ℂ) {I : Finset ℤ} (hp : (∑ k ∈ I, ‖p k‖) ≤ 1)
    (hk : ∀ k ∈ I, ‖p k‖ ≤ 1/K) (hh : ∀ k ∈ I, |(k:ℝ)| ≤ H) :
    (∑ k ∈ I, ∑ l ∈ I, ‖p k‖ * ‖p l‖ *
      ∑ s ∈ S, ∑ t ∈ S, ‖fwCorr A B r a s t ((l-k)*(r:ℤ)) f‖) ≤
      fwScale r G A B * ((C*P^(-(1:ℝ)/8)) * (1+Real.log N)^2 +
        (1+Real.log N)^3 * (1/K + 100 * (H/K) * G / P)) := by
  have hP' : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hb₀ : 0 < B := lt_of_lt_of_le zero_lt_one hb'
  let R := C*P^(-(1:ℝ)/8)
  let L := 1+Real.log N
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN))
  have hs₀ : (∑ s ∈ S, 1/(s:ℝ)) ≤ L :=
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
      (PDisp.reciprocal_sum hN)
  have hs₁ : (∑ s ∈ S, ∑ t ∈ S, R/((s:ℝ)*t)) ≤ R*L^2 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hs₀ 2) hR)
    rw [sq, sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  let E (k l : ℤ) := ∑ s ∈ S, ∑ t ∈ S, PDisp.penalty s t (l-k) / ((s:ℝ)*t)
  have hcorr : ∀ k ∈ I, ∀ l ∈ I, (∑ s ∈ S, ∑ t ∈ S,
      ‖fwCorr A B r a s t ((l-k)*(r:ℤ)) f‖) ≤ fwScale r G A B * (R*L^2 + E k l) := by
    intro k hki l hli
    have hbnd : |(((l-k)*(r:ℤ):ℤ) : ℝ)| * (2*B) ≤ 4*A := by
      rw [Int.cast_mul,abs_mul,Int.cast_natCast,(show |(r:ℝ)| = r from abs_of_nonneg (Nat.cast_nonneg r)),Int.cast_sub]
      have hkl := (abs_sub (l:ℝ) (k:ℝ)).trans (add_le_add (hh l hli) (hh k hki))
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkl
        (Nat.cast_nonneg r)) (by positivity : 0 ≤ 2*B)).trans ((le_of_eq (by ring)).trans hh')
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hs₁ (le_refl (E k l)))
      (fwScale_nonneg r G A B))
    simp only [E,← sum_add_distrib,← add_div,mul_sum]
    refine sum_le_sum fun s hss => sum_le_sum fun t htt => ?_
    have hst : ((r*s*t:ℕ):ℝ) ≤ B := by
      have h₁ := (mem_Icc.mp (hS hss)).2
      have h₂ := (mem_Icc.mp (hS htt)).2
      apply le_trans _ hm
      gcongr
    exact fwCorr_bound hb hi hc hs hP' har (has _ hss) (has _ htt) (hrs _ hss) (hrs _ htt)
      (hsf _ hss) (hsf _ htt) (hr _ hss) (hg _ hss) (hg _ htt) hb' ha hst hbnd f hf hf'
  have hw : (∑ k ∈ I, ∑ l ∈ I, ‖p k‖ * ‖p l‖ * (R*L^2)) ≤ R*L^2 := by
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left
      (mul_nonneg hR (sq_nonneg L)) (mul_le_one₀ hp (sum_nonneg fun _ _ => norm_nonneg _) hp))
    simp only [sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  calc
    _ ≤ ∑ k ∈ I, ∑ l ∈ I, ‖p k‖ * ‖p l‖ * (fwScale r G A B * (R*L^2 + E k l)) :=
      sum_le_sum fun k hki => sum_le_sum fun l hli =>
        mul_le_mul_of_nonneg_left (hcorr k hki l hli) (by positivity)
    _ = fwScale r G A B * ((∑ k ∈ I, ∑ l ∈ I, ‖p k‖ * ‖p l‖ * (R*L^2)) +
        ∑ k ∈ I, ∑ l ∈ I, ‖p k‖ * ‖p l‖ * E k l) := by
      simp only [← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hw
      (PDisp.exceptional hN hP hG hK hH hS hr hg p hp hk hh)) (fwScale_nonneg r G A B)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
