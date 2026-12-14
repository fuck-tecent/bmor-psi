import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open Finset
namespace BFI
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x:ℂ))
private theorem unit_phase (x : ℝ) : ‖phase x‖ = 1 := by simp [phase]
private theorem diff (x y : ℝ) : ‖phase x - phase y‖ ≤ |x-y| := by
  have h : phase x - phase y = phase y * (phase (x-y)-1) := by
    unfold phase
    rw [mul_sub, ← Complex.exp_add, mul_one, Complex.ofReal_sub]
    congr 2
    ring
  rw [h,norm_mul,unit_phase,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem inv_cong (m q : ℕ) [NeZero q] (h : m.Coprime q) :
    m * ((m : ZMod q)⁻¹.val) ≡ 1 [MOD q] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using ZMod.mul_inv_of_unit (m : ZMod q) ((ZMod.isUnit_iff_coprime ..).mpr h)

noncomputable def invval (m q : ℕ) := (m : ZMod q)⁻¹.val
private theorem additive (m q : ℕ) (hm : 0<m) (hq : 0<q) (h : m.Coprime q) :
    ∃ z : ℤ, (invval m q : ℝ)/q + (invval q m : ℝ)/m =
      1/((q:ℝ)*m) + z := by
  letI : NeZero q := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
  have H : 1 ≡ m*invval m q + q*invval q m [MOD q*m] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul h.symm).mp
    constructor
    · rw [Nat.modEq_add_modulus_mul_iff]
      exact (inv_cong m q h).symm
    · rw [add_comm,Nat.modEq_add_modulus_mul_iff]
      exact (inv_cong q m h.symm).symm
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp H
  refine ⟨z,?_⟩
  push_cast at hz
  have hz' : (m:ℝ)* (invval m q : ℝ) + (q:ℝ)*(invval q m : ℝ)-1 =
       (q:ℝ)*m*z := by exact_mod_cast hz
  field_simp
  linarith only [hz']

private theorem abel (M L : ℕ) (hL : 1≤L) (f w : ℕ → ℂ) (K : ℝ)
    (hw : ∀ j, ‖w (M+j)‖=1)
    (hd : ∀ j, ‖w (M+j)-w (M+j+1)‖ ≤ K) :
    ∃ r ∈ Icc 1 L, ‖∑ m ∈ Ioc M (M+L), w m*f m‖ ≤
      (1+L*K)*‖∑ m ∈ Ioc M (M+r), f m‖ := by
  let S (j : ℕ) := ∑ m ∈ Ioc M (M+j), f m
  let T (j : ℕ) := ∑ m ∈ Ioc M (M+j), w m*f m
  obtain ⟨r,hr,hrmax⟩ := (Icc 1 L).exists_max_image (fun j => ‖S j‖)
    ⟨1,mem_Icc.mpr ⟨le_rfl,hL⟩⟩
  have hb (j) (hj : j≤L) : ‖S j‖ ≤ ‖S r‖ := by
    rcases Nat.eq_zero_or_pos j with rfl|hp
    · simp [S]
    · exact hrmax _ (mem_Icc.mpr ⟨hp,hj⟩)
  have recur (j : ℕ) : T (j+1) - w (M+j+1)*S (j+1) =
      (T j - w (M+j)*S j) + (w (M+j)-w (M+j+1))*S j := by
    simp only [T,S,← Nat.add_assoc, sum_Ioc_succ_top (Nat.le_add_right M j)]
    ring
  have hbound (j) (hj : j≤L) : ‖T j-w (M+j)*S j‖ ≤ j*K*‖S r‖ := by
    induction j with
    | zero => simp [T,S]
    | succ j ih =>
      rw [← Nat.add_assoc, recur]
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ j*K*‖S r‖ + K*‖S r‖ := add_le_add (ih (by omega)) (by
          rw [norm_mul]
          exact mul_le_mul (hd j) (hb j (by omega)) (norm_nonneg _) ((norm_nonneg _).trans (hd j)))
        _ = _ := by push_cast; ring
  refine ⟨r,hr,?_⟩
  change ‖T L‖ ≤ (1+L*K)*‖S r‖
  calc
    _ ≤ ‖T L-w (M+L)*S L‖ + ‖w (M+L)*S L‖ := by simpa only [sub_add_cancel] using norm_add_le (T L-w (M+L)*S L) (w (M+L)*S L)
    _ ≤ L*K*‖S r‖ + ‖S r‖ := by rw [norm_mul,hw,one_mul]; exact add_le_add (hbound L le_rfl) (hb L le_rfl)
    _ = _ := by ring
private theorem phase_mul (x y : ℝ) : phase x * phase y = phase (x+y) := by
  simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem twist (a : ℤ) (m q : ℕ) (hm : 0<m) (hq : 0<q) (hc : m.Coprime q) :
    phase (2*Real.pi*a*(invval m q)/q) =
      phase (2*Real.pi*a/((q:ℝ)*m)) * phase (-(2*Real.pi*a*(invval q m)/m)) := by
  obtain ⟨z,h⟩ := additive m q hm hq hc
  have ht : 2*Real.pi*(a:ℝ)*(invval m q)/q =
      (2*Real.pi*a/((q:ℝ)*m) + -(2*Real.pi*a*(invval q m)/m)) +
        2*Real.pi*((a*z:ℤ):ℝ) := by
    push_cast
    linear_combination (2*Real.pi*a)*h
  have hi : phase (2*Real.pi*((a*z:ℤ):ℝ)) = 1 := by
    unfold phase
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I (a*z) using 2 <;> push_cast <;> ring
  rw [ht,← phase_mul,hi,mul_one,phase_mul]

private theorem weight_step (c : ℝ) (q M j : ℕ) (hq : 0<q) (hM : 0<M) :
    ‖phase (c/((q:ℝ)*(M+j:ℕ))) - phase (c/((q:ℝ)*(M+j+1:ℕ)))‖
      ≤ |c|/((q:ℝ)*M^2) := by
  apply (diff ..).trans
  let x : ℝ := (M+j:ℕ)
  have hx : (0:ℝ)<x := by dsimp [x]; positivity
  have hm : (M:ℝ)≤x := by dsimp [x]; push_cast; linarith
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  rw [Nat.cast_add_one]
  change |c/(q*x)-c/(q*(x+1))| ≤ _
  have he : c/(q*x)-c/(q*(x+1)) = c/(q*(x*(x+1))) := by field_simp; ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (q:ℝ)*(x*(x+1)))]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ hq'.le
  nlinarith [mul_self_le_mul_self (by positivity : (0:ℝ)≤M) hm]

noncomputable def F (a : ℤ) (q m : ℕ) := phase (2*Real.pi*a*(invval m q)/q)
noncomputable def G (a : ℤ) (q m : ℕ) := phase (-(2*Real.pi*a*(invval q m)/m))
private theorem result (a : ℤ) (q M L : ℕ) (hq : 0<q) (hM : 0<M) (hL : 1≤L) :
    ∃ r ∈ Icc 1 L, ‖∑ m ∈ (Ioc M (M+L)).filter (fun m => m.Coprime q), F a q m‖ ≤
      (1 + 2*Real.pi*(a.natAbs:ℝ)*L/((q:ℝ)*M^2)) *
        ‖∑ m ∈ (Ioc M (M+r)).filter (fun m => m.Coprime q), G a q m‖ := by
  let c : ℝ := 2*Real.pi*a
  let w (m : ℕ) := phase (c/((q:ℝ)*m))
  let f (m : ℕ) := if m.Coprime q then G a q m else 0
  obtain ⟨r,hr,hs⟩ := abel M L hL f w (|c|/((q:ℝ)*M^2))
    (fun _ => unit_phase _) (weight_step c q M · hq hM)
  refine ⟨r,hr,?_⟩
  have hsum : ∑ m ∈ Ioc M (M+L), w m*f m =
       ∑ m ∈ (Ioc M (M+L)).filter (fun m => m.Coprime q), F a q m := by
    rw [sum_filter]
    apply sum_congr rfl
    intro m hm
    by_cases hc : m.Coprime q
    · simp only [f,if_pos hc]
      exact (twist a m q (lt_trans hM (mem_Ioc.mp hm).1) hq hc).symm
    · simp [f,hc]
  have ha : |c|=2*Real.pi*(a.natAbs:ℝ) := by
    simp [c,abs_mul,abs_of_pos Real.pi_pos]
  rw [hsum,ha] at hs
  have hs2 : ∑ m ∈ Ioc M (M+r), f m = ∑ m ∈ (Ioc M (M+r)).filter (fun m => m.Coprime q), G a q m := by
    rw [sum_filter]
  rw [hs2] at hs
  convert hs using 2 <;> ring
end BFI



theorem Conjectures.Goldbach.Bfi1986BezoutKloostermanModulusReciprocity : (letI := Classical.propDecidable;
∀ (q M L : ℕ) (a : ℤ),
  2 ≤ q → 1 ≤ M → 1 ≤ L → L ≤ M →
  ∃ L' ∈ Finset.Icc 1 L,
    ‖∑ m ∈ (Finset.Ioc M (M + L)).filter (fun m : ℕ => Nat.Coprime m q),
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((a * ((m : ZMod q)⁻¹.val : ℤ)) : ℂ) / (q : ℂ))‖ ≤
      (1 + (2 * Real.pi * (a.natAbs : ℝ) * (L : ℝ)) / ((q : ℝ) * ((M : ℝ) ^ 2))) *
        ‖∑ m ∈ (Finset.Ioc M (M + L')).filter (fun m : ℕ => Nat.Coprime m q),
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
              ((a * ((q : ZMod m)⁻¹.val : ℤ)) : ℂ) / (m : ℂ)))‖) := by
  intro q M L a hq hM hL _
  obtain ⟨r,hr,h⟩ := BFI.result a q M L (by omega) hM hL
  refine ⟨r,hr,?_⟩
  have hf (m : ℕ) : BFI.F a q m = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((a * ((m : ZMod q)⁻¹.val : ℤ)) : ℂ) / (q : ℂ)) := by
    unfold BFI.F BFI.phase BFI.invval
    congr 1
    push_cast
    ring
  have hg (m : ℕ) : BFI.G a q m = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
      ((a * ((q : ZMod m)⁻¹.val : ℤ)) : ℂ) / (m : ℂ))) := by
    unfold BFI.G BFI.phase BFI.invval
    congr 1
    push_cast
    ring
  simp only [hf,hg] at h
  convert! h using 1 <;> congr! 12 <;> first | apply Subsingleton.elim | simp | ring
