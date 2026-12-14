import Conjectures.Goldbach.PcFixedShiftApDistribution.Shrink
import Conjectures.Goldbach.PcFixedShiftApDistribution.Center

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D H k i L : ℕ} {U x : ℝ} {m : ℕ → ℕ}

theorem contraction {b : ℕ} (hb : 100 ≤ b) :
    ∃ L : ℕ, 1 ≤ L ∧ rho b ^ L ≤ ((b:ℝ)^4)⁻¹ := by
  have h := rho_spec hb
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ((b:ℝ)^4)⁻¹ by positivity) h.2
  exact ⟨l+1,by omega,(pow_le_pow_of_le_one h.1.le h.2.le (Nat.le_succ l)).trans hl.le⟩

theorem low_power (s : Scale b X D U) (he : X = b*b^H) (hi : 5*i ≤ H) :
    (b:ℝ)^i ≤ U^50 := by
  have hu := s.pos
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from s.bp)
  have hx : (b:ℝ)^H ≤ X := by
    exact_mod_cast (show b^H ≤ X by rw [he]; exact Nat.le_mul_of_pos_left _ s.bp)
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,← pow_mul,mul_comm i]
  exact (pow_le_pow_right₀ hb hi).trans (hx.trans_eq s.size)

set_option maxRecDepth 4000 in
theorem near_lower (s : Scale b X D U) (he : X = b*b^H) (hi : 5*i ≤ H)
    (c : Center U x) (hr : 1 < c.r) (hcb : c.r.Coprime b) :
    1 < 2 * (c.r:ℝ) * |shift ((b:ℝ)^i*x)| := by
  have hr' := c.pos
  have hu := s.pos
  let a := round ((b:ℝ)^i*x)
  have hh : (b:ℤ)^i*c.t - a*c.r ≠ 0 := by
    intro h
    have hc : IsCoprime (c.r:ℤ) c.t :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using c.cop.symm)
    have hd : (c.r:ℤ) ∣ (b:ℤ)^i :=
      hc.dvd_of_dvd_mul_right ⟨a,(sub_eq_zero.mp h).trans (mul_comm _ _)⟩
    have hd' : c.r ∣ b^i := by exact_mod_cast hd
    exact (not_le.mpr hr) (by
      have hl := Nat.dvd_gcd (dvd_refl c.r) hd'
      rw [(hcb.pow_right i).gcd_eq_one] at hl
      exact Nat.le_of_dvd one_pos hl)
  have hg := int_gap hh
  have ha : (( (b:ℤ)^i*c.t - a*c.r : ℤ):ℝ) =
      (c.r:ℝ)*(shift ((b:ℝ)^i*x) - (b:ℝ)^i*(x-(c.t:ℝ)/c.r)) := by
    unfold shift a
    push_cast
    field_simp
    ring
  rw [ha,abs_mul,Nat.abs_cast] at hg
  have hd := hg.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _))
  rw [abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) i)] at hd
  have hL : (c.r:ℝ)*((b:ℝ)^i*|x-(c.t:ℝ)/c.r|) < 1/2 := by
    calc
      _ ≤ (c.r:ℝ)*((b:ℝ)^i*(1/((c.r:ℝ)*U^86))) := by
        have := c.near
        gcongr
      _ = (b:ℝ)^i/U^86 := by field_simp
      _ < _ := times_small (l := 86) s (low_power s he hi) le_rfl (by decide)
  linarith only [hd,hL]

theorem shrink_many {t : ℕ} (hb : 100 ≤ b) (hm : Valid b m (t*k))
    (h : ∀ i, i < t*k → 1 < 2*(b:ℝ)^k * |shift ((b:ℝ)^i*x)|)
    (hk : 0 < k) : A b m (t*k) x ≤ rho b ^ t := by
  induction t with
  | zero => simp [A]
  | succ t ih =>
    rw [Nat.succ_mul] at hm h ⊢
    have h1 : A b m (t*k) x ≤ rho b ^ t :=
      ih (fun i hi => hm i (by omega)) (fun i hi => h i (by omega))
    obtain ⟨i,hi,he⟩ := hit_block hb (h (t*k) (by omega))
    have h2 := block_shrink hb (dropD m (t*k)) ((b:ℝ)^(t*k)*x) i hi
      (valid_drop hm i hi) he
    rw [A_add,pow_succ]
    exact mul_le_mul h1 h2 (A_nn _ _ _ _) (pow_nonneg (rho_spec hb).1.le _)

set_option maxRecDepth 4000 in
theorem small_r (s : Scale b X D U) (he : X = b*b^H) (hm : Valid b m H)
    (c : Center U x) (hr : 1 < c.r) (hcb : c.r.Coprime b) (hle : c.r ≤ b^k)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H) :
    A b m H x ≤ (((b:ℝ)^k)^4)⁻¹ := by
  have ht : L*k*k ≤ H := by omega
  have hx (i : ℕ) (hi : i < L*k*k) : 1 < 2*(b:ℝ)^k * |shift ((b:ℝ)^i*x)| := by
    refine (near_lower s he (show 5*i ≤ H by omega) c hr hcb).trans_le ?_
    have h : (c.r:ℝ) ≤ (b:ℝ)^k := by exact_mod_cast hle
    gcongr
  refine (A_cut b m ht x).trans ((shrink_many s.base (fun i hi => hm i (hi.trans_le ht))
    hx hk).trans ?_)
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (rho_spec s.base).1.le _) hL k).trans_eq ?_
  rw [inv_pow,← pow_mul,← pow_mul,mul_comm]

end PCDist
