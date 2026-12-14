import Conjectures.Goldbach.PcFixedShiftApDistribution.Fourier
import Conjectures.Goldbach.PcSingleStepFourierMoments

noncomputable section
open Finset ArithmeticFunction
open scoped Classical ComplexConjugate
namespace PCDist

open PCMom

def Allowed (b m : ℕ) : Prop :=
  (100 ≤ b ∧ (m = b-2 ∨ m = b-1 ∨ m = b)) ∨
  (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2*(b/50) ≤ m ∧ m ≤ b)

def Valid (b : ℕ) (m : ℕ → ℕ) (H : ℕ) := ∀ i, i < H → Allowed b (m i)

def A (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) :=
  ∏ i ∈ range H, G (m i) ((b:ℝ)^i*x)

def dropD (m : ℕ → ℕ) (k i : ℕ) := m (k+i)

variable {b H k n : ℕ} {m : ℕ → ℕ}

theorem dims (h : Allowed b n) : 100 ≤ b ∧ 2 ≤ n ∧ n ≤ b ∧ 24*b ≤ 25*n := by
  unfold Allowed at h
  omega

theorem valid_drop (h : Valid b m (k+H)) : Valid b (dropD m k) H :=
  fun _ hi => h _ (Nat.add_lt_add_left hi _)

theorem valid_one (h : Valid b m (H+1)) : Valid b (dropD m 1) H :=
  valid_drop (by rwa [add_comm])

theorem A_nn (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) : 0 ≤ A b m H x :=
  prod_nonneg fun _ _ => gn _ _

theorem A_le (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) : A b m H x ≤ 1 :=
  prod_le_one₀ (fun _ _ => gn _ _) (fun _ _ => gu _ _)

theorem A_add (b : ℕ) (m : ℕ → ℕ) (k H : ℕ) (x : ℝ) :
    A b m (k+H) x = A b m k x * A b (dropD m k) H ((b:ℝ)^k*x) := by
  unfold A
  rw [prod_range_add]
  refine congrArg (_ * ·) ?_
  refine prod_congr rfl fun i _ => ?_
  rw [dropD,pow_add,mul_comm ((b:ℝ)^k),mul_assoc]

theorem A_succ (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) :
    A b m (H+1) x = G (m 0) x * A b (dropD m 1) H (b*x) := by
  rw [add_comm,A_add,pow_one]
  simp [A]

theorem A_cut (b : ℕ) (m : ℕ → ℕ) (h : k ≤ H) (x : ℝ) :
    A b m H x ≤ A b m k x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [A_add]
  exact mul_le_of_le_one_right (A_nn _ _ _ _) (A_le _ _ _ _)

theorem A_per (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) (z : ℤ) :
    A b m H (x+z) = A b m H x := by
  refine prod_congr rfl fun i _ => ?_
  rw [mul_add,show (b:ℝ)^i*z = (↑((b:ℤ)^i*z):ℝ) by push_cast; rfl,G,Kper,G]

theorem A_neg (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) :
    A b m H (-x) = A b m H x :=
  prod_congr rfl fun _ _ => by rw [mul_neg,gneg]

theorem grid_split {Y b : ℕ} (hy : 0 < Y) (f : ℕ → ℝ) :
    ∑ j ∈ range (Y*b), f j = ∑ j ∈ range Y, ∑ i ∈ range b, f (j+Y*i) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => p.1+Y*p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨j,i⟩ hp
    simp only [mem_product,mem_range] at hp ⊢
    have h := Nat.mul_le_mul_left Y hp.2
    rw [Nat.mul_succ] at h
    omega
  · rintro ⟨j,i⟩ hp ⟨l,k⟩ hp' he
    simp only [mem_product,mem_range] at hp hp'
    change j+Y*i = l+Y*k at he
    have h : j = l := by
      apply Nat.ModEq.eq_of_lt_of_lt _ hp.1 hp'.1
      calc
        j ≡ j+Y*i [MOD Y] := Nat.modEq_add_modulus_mul_iff.mpr .rfl
        _ = l+Y*k := he
        _ ≡ l [MOD Y] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
    subst l
    rw [Nat.eq_of_mul_eq_mul_left hy (Nat.add_left_cancel he)]
  · intro j hj
    refine ⟨(Nat.mod j Y,j/Y),?_,Nat.mod_add_div _ _⟩
    rw [mem_product,mem_range,mem_range]
    exact ⟨Nat.mod_lt _ hy,(Nat.div_lt_iff_lt_mul hy).mpr (by rw [mul_comm]; exact mem_range.mp hj)⟩

theorem one_w (x : ℝ) : 1 ≤ w x := le_add_of_nonneg_right
  (mul_nonneg (by norm_num) (pn (sn _)))

theorem moment_step (hb : 0 < b) (h : Valid b m (H+1)) (j : ℕ) :
    let Y := b^H
    ∑ i ∈ range b, P (A b m (H+1) (↑(j+Y*i : ℕ)/↑(Y*b : ℕ))) *
      w (↑(j+Y*i : ℕ)/↑(Y*b : ℕ)) ≤
    (b:ℝ)^(8/625:ℝ) * (P (A b (dropD m 1) H ((j:ℝ)/Y)) * w ((j:ℝ)/Y)) := by
  intro Y
  have hy : 0 < Y := pow_pos hb _
  let x := (j:ℝ)/Y
  let z := A b (dropD m 1) H x
  have hz := pn (A_nn b (dropD m 1) H x)
  obtain ⟨h1,h2⟩ := scalarCases (h 0 (by omega))
  have hs := scalarAll h1 h2 x
  calc
    _ = P z * samples b x (W (m 0)) := by
      rw [samples,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have he : ↑(j+Y*i : ℕ)/↑(Y*b : ℕ) = ((i:ℝ)+x)/b := by
        unfold x
        push_cast
        field_simp
        ring
      have he' : (b:ℝ) * (((i:ℝ)+x)/b) = x + (↑(i:ℤ):ℝ) := by
        rw [mul_div_cancel₀ _ (by positivity),add_comm,Int.cast_natCast]
      rw [he,A_succ,he',A_per,pmul (gn _ _) (A_nn _ _ _ _),W]
      unfold z
      ring
    _ ≤ P z * ((b:ℝ)^(8/625:ℝ) * w x) := mul_le_mul_of_nonneg_left hs hz
    _ = _ := by unfold z x; ring

theorem moment_weight (hb : 0 < b) (h : Valid b m H) :
    ∑ j ∈ range (b^H), P (A b m H ((j:ℝ)/↑(b^H : ℕ))) * w ((j:ℝ)/↑(b^H : ℕ)) ≤
      ((b:ℝ)^(8/625:ℝ))^H := by
  induction H generalizing m with
  | zero => simp [A,w,P,S,Real.zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]
  | succ H ih =>
    rw [pow_succ b, grid_split (pow_pos hb H),pow_succ']
    refine (sum_le_sum fun j _ => moment_step hb h j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih (valid_one h)) (by positivity)

theorem moment (hb : 0 < b) (h : Valid b m H) :
    ∑ j ∈ range (b^H), (A b m H ((j:ℝ)/↑(b^H : ℕ))) ^ (7/4:ℝ) ≤
      (↑(b^H : ℕ):ℝ)^(8/625:ℝ) := by
  have he : (↑(b^H : ℕ):ℝ)^(8/625:ℝ) = ((b:ℝ)^(8/625:ℝ))^H := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm,
      Real.rpow_mul_natCast (by positivity)]
  rw [he]
  refine le_trans (sum_le_sum ?_) (moment_weight hb h)
  exact fun _ _ => le_mul_of_one_le_right (pn (A_nn _ _ _ _)) (one_w _)

end PCDist
