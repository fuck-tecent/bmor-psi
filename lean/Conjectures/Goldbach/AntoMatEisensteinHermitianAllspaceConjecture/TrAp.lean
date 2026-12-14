import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrApGeom
import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrSixFourier

namespace Tr
open Finset TrSix
open scoped ComplexConjugate

namespace Ap

variable {M : ℕ} [NeZero M]

lemma norm_phase (r : ZMod M) (x : ℤ) : ‖phase r x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

lemma phase_scale (r : ZMod M) (u m : ℕ) :
    phase r (u:ℤ)^m = phase r ((u*m:ℕ):ℤ) := by
  induction m with
  | zero => simp [phase]
  | succ m ih =>
    rw [pow_succ, ih, phase_add]
    congr 1

lemma corr_power (T H s A : ℕ) (B C : ℤ) (r : ZMod M) (hh : 0 < H)
    (i j : ℕ) (hi : i ∈ range H) (hji : j < i)
    (f : ℕ → ℂ) (hf : ∀ t, f t = phase r ((A:ℤ)*(t:ℤ)^2+B*t+C))
    (hc : (T:ℝ)/H < ‖∑ t ∈ range T, f (i*s+t)*conj (f (j*s+t))‖) :
    (T:ℝ) * ‖phase r ((2*A*H.factorial*s:ℕ):ℤ)-1‖ ≤ 2*H*(H.factorial:ℝ) := by
  let g t := f (i*s+t) * conj (f (j*s+t))
  let z := phase r ((2*A*(i-j)*s:ℕ):ℤ)
  have hg (t : ℕ) : ‖g t‖ = 1 := by simp [g,hf,norm_phase]
  have step (t : ℕ) : g (1+t) = g t*z := by
    dsimp [g,z]
    simp only [hf, phase_sub, phase_add]
    congr 1
    push_cast [Nat.cast_sub hji.le]
    ring
  have he := shift_sum g hg T 1
  simp_rw [step] at he
  rw [← sum_mul, ← mul_sub_one, norm_mul, Nat.cast_one, mul_one] at he
  have hh' := (mul_le_mul_of_nonneg_right hc.le (norm_nonneg (z-1))).trans he
  rw [div_mul_eq_mul_div] at hh'
  have hh'' := (div_le_iff₀ (show (0:ℝ) < H by positivity)).mp hh'
  have hd : 0 < i-j := by omega
  obtain ⟨m,hm⟩ := Nat.dvd_factorial hd (show i-j ≤ H by
    have := mem_range.mp hi
    omega)
  have hm' : m ≤ H.factorial := (Nat.le_mul_of_pos_left m hd).trans_eq hm.symm
  have heq : z^m = phase r ((2*A*H.factorial*s:ℕ):ℤ) := by
    unfold z
    rw [phase_scale,hm]
    congr 2
    ring
  rw [← heq]
  have hz : ‖z‖ = 1 := norm_phase _ _
  calc
    _ ≤ (T:ℝ) * (m*‖z-1‖) := by gcongr; exact pow_norm _ hz _
    _ = ((T:ℝ)*‖z-1‖) * m := by ring
    _ ≤ _ := by gcongr

lemma large_power (δ : ℝ) (hd : 0 < δ) (T H s A : ℕ) (B C : ℤ) (r : ZMod M)
    (ht : 0 < T) (hh : 0 < H) (hbig : 8 < (H:ℝ)*δ^2) (hs : 4*(H:ℝ)*s ≤ δ*T)
    (hw : δ ≤ ‖wave T A B C r‖) :
    (T:ℝ) * ‖phase r ((2*A*H.factorial*s:ℕ):ℤ)-1‖ ≤ 2*H*(H.factorial:ℝ) := by
  let f (t : ℕ) := phase r ((A:ℤ)*(t:ℤ)^2+B*t+C)
  have hf (t : ℕ) : ‖f t‖ = 1 := norm_phase _ _
  rw [wave, norm_div, Complex.norm_natCast, le_div_iff₀ (show (0:ℝ) < T by positivity)] at hw
  obtain ⟨i,hi,j,hj,hne,hc⟩ := large_corr δ hd T H s ht hh hbig hs f hf hw
  rcases lt_or_gt_of_ne hne with h|h
  · refine corr_power T H s A B C r hh j i hj h f (fun _ => rfl) ?_
    have he : ∑ t ∈ range T, f (j*s+t)*conj (f (i*s+t)) =
        conj (∑ t ∈ range T, f (i*s+t)*conj (f (j*s+t))) := by
      rw [map_sum]
      refine sum_congr rfl fun t _ => ?_
      simp [mul_comm]
    rw [he, RCLike.norm_conj]
    exact hc
  · exact corr_power T H s A B C r hh i j hi h f (fun _ => rfl) hc

lemma small_residue (M : ℕ) [NeZero M] (A T k U : ℕ) (r : ZMod M)
    (ht : 0 < T) (hm : 10000*(M:ℝ)/(T:ℝ)^2 ≤ 240000*(A:ℝ))
    (hf : (T:ℝ)^2 * ‖phase r k - 1‖ ≤ 8*(U:ℝ)^2) :
    ((k:ZMod M)*r).valMinAbs.natAbs ≤ 24*A*(8*U^2) := by
  rw [div_le_iff₀ (by positivity)] at hm
  have hm' : (M:ℝ) ≤ 24*A*(T:ℝ)^2 := by linarith
  have ha := small_angle (-((k:ZMod M)*r))
  rw [ZMod.natAbs_valMinAbs_neg,mul_comm (k:ZMod M)] at ha
  rw [phase,Int.cast_natCast] at hf
  rw [mul_comm (k:ZMod M)]
  have hx : (((r*(k:ZMod M)).valMinAbs.natAbs):ℝ) ≤ 24*A*(8*(U:ℝ)^2) := by
    calc
      _ ≤ _ := ha
      _ ≤ (24*A*(T:ℝ)^2) * ‖ZMod.stdAddChar (-(r*(k:ZMod M)))-1‖ :=
        mul_le_mul_of_nonneg_right hm' (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hf (by positivity)
  exact_mod_cast hx

end Ap

theorem wave_inverse (A : ℕ) (ha : 0 < A) (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ (M : ℕ) [NeZero M] (T : ℕ), 0 < T →
      10000*(M:ℝ)/(T:ℝ)^2 ≤ 240000*(A:ℝ) →
      ∀ (B C : ℤ) (r : ZMod M), δ ≤ ‖TrSix.wave T A B C r‖ →
      ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ ∃ h : ℤ, h.natAbs ≤ K ∧
        (k : ZMod M) * r = (h : ZMod M) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/δ^2)
  have hh : 0 < H := (Nat.cast_pos (α := ℝ)).mp ((by positivity : (0:ℝ) < 8/δ^2).trans hH)
  have hbig : 8 < (H:ℝ)*δ^2 := (div_lt_iff₀ (by positivity)).mp hH
  obtain ⟨U,hU⟩ := exists_nat_gt (max (4*(H:ℝ)/δ) (2*H*(H.factorial:ℝ)))
  have hu1 : 4*(H:ℝ) ≤ δ*U := by
    rw [mul_comm δ]
    exact ((div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_left _ _) hU)).le
  have hu2 : 2*H*(H.factorial:ℝ) ≤ U := (le_max_right _ _).trans hU.le
  have hu : 0 < U := (Nat.cast_pos (α := ℝ)).mp
    ((by positivity : (0:ℝ) < 4*(H:ℝ)/δ).trans (lt_of_le_of_lt (le_max_left _ _) hU))
  let k := 2*A*H.factorial
  have hk : 0 < k := Nat.mul_pos (by positivity) (Nat.factorial_pos H)
  refine ⟨k+24*A*(8*U^2),?_⟩
  intro M _ T ht hm B C r hw
  have hp (s : ℕ) (hs : U*s ≤ T) : (T:ℝ)*‖phase r k ^ s-1‖ ≤ U := by
    have hs' : 4*(H:ℝ)*s ≤ δ*T := by
      calc
        _ ≤ δ*U*(s:ℝ) := by gcongr
        _ = δ*(U*(s:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hd.le
    rw [Ap.phase_scale]
    exact (Ap.large_power δ hd T H s A B C r ht hh hbig hs' hw).trans hu2
  have hf := Ap.bounded_powers T U ht hu _ (Ap.norm_phase r k) hp
  have hz := Ap.small_residue M A T k U r ht hm hf
  exact ⟨k,hk,Nat.le_add_right _ _,((k:ZMod M)*r).valMinAbs,
    hz.trans (Nat.le_add_left _ _),((k:ZMod M)*r).coe_valMinAbs.symm⟩

end Tr
