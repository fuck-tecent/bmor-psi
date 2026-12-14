import Conjectures.Goldbach.Ogp02GowersShort.Profile

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def advanced (V : ℕ → ZMod N → ℂ) (B r : ℕ) :=
  fun a => delta (a • stepB N B r) (V a)

def insert (V : ℕ → ZMod N → ℂ) {m : ℕ} (y : Fin m → ZMod N) (z : ZMod N) :=
  fun a => delta z (fun x => full m (V a) x y)

theorem profile_nonneg (A m H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    0 ≤ profile A m H q V :=
  expect_nonneg (fun _ _ => meanA_nonneg (fun _ => energy_nonneg _ _ _))

theorem profile_le_one (A m H q : ℕ) {V : ℕ → ZMod N → ℂ} (hv : ∀ a x, ‖V a x‖ ≤ 1) :
    profile A m H q V ≤ 1 :=
  expect_le univ_nonempty fun _ _ => meanA_le zero_le_one fun a _ =>
    energy_one _ _ (fun _ => full_one (hv a) _ _ _)

theorem profile_succ (A m H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    profile A (m+1) H q V =
      𝔼 y : Fin m → ZMod N, 𝔼 z, meanA A (fun a => energy H q (insert V y z a)) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => ZMod N)
  let F := fun h : Fin (m+1) → ZMod N =>
    meanA A (fun a => energy H q (fun x => full (m+1) (V a) x h))
  have he : profile A (m+1) H q V = 𝔼 p, F (e p) :=
    (Fintype.expect_equiv e _ F (fun _ => rfl)).symm
  rw [he,← univ_product_univ,expect_product,expect_comm]
  simp only [F,e,Fin.consEquiv_apply,full,Fin.tail_cons,Fin.cons_zero,insert]
  rfl

theorem averaged_rows (A B m H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    (𝔼 r ∈ range (2*B), profile A m H q (advanced V B r)) ≤
    𝔼 y : Fin m → ZMod N, 𝔼 i ∈ range H, 𝔼 j ∈ range H,
      rowSize A B (insert V y (jump N q i j)) := by
  unfold profile
  rw [expect_comm]
  refine expect_le_expect (fun y _ => ?_)
  rw [← meanA_comm]
  unfold rowSize
  simp_rw [← meanA_comm]
  refine meanA_mono (fun a _ => ?_)
  have hv (r : ℕ) : (fun x => full m (advanced V B r a) x y) =
      delta (a • stepB N B r) (fun x => full m (V a) x y) := by
    funext x
    exact full_delta m _ _ _ _
  simp_rw [hv]
  exact energy_expand_avg B H q a _

theorem averaged_square {A B m H q : ℕ} (V : ℕ → ZMod N → ℂ) :
    (𝔼 r ∈ range (2*B), profile A m H q (advanced V B r))^2 ≤
    𝔼 y : Fin m → ZMod N, 𝔼 i ∈ range H, 𝔼 j ∈ range H,
      (rowSize A B (insert V y (jump N q i j)))^2 := by
  have h0 : 0 ≤ 𝔼 r ∈ range (2*B), profile A m H q (advanced V B r) :=
    expect_nonneg (fun _ _ => profile_nonneg ..)
  apply (pow_le_pow_left₀ h0 (averaged_rows _ _ _ _ _ V) 2).trans
  refine (sq_av _ _).trans (expect_le_expect fun y _ => ?_)
  refine (sq_av _ _).trans (expect_le_expect fun i _ => ?_)
  exact sq_av _ _

theorem profile_step {A B m l H q H' : ℕ} {V : ℕ → ZMod N → ℂ} {D : ℝ}
    (hV : Lines (ZMod N) l V) (hB : 0 < B) (hh : 0 < H) (hq : 0 < q) (hN : q*H ≤ N)
    (hh' : 0 < H') (hd : 16 ≤ D) (hA : D^(4^(2*(2^m*l))) ≤ A)
    (hc : crtLoss (2*(2^m*l)) A H' (1/(B:ℝ)) < 1 / D^(4^(2*(2^m*l)))) :
    (𝔼 r ∈ range (2*B), profile A m H q (advanced V B r))^2 ≤
      8/D^2 + 2 * (((N:ℝ)/H) * profile A (m+1) H' 1 V) := by
  let F := fun (y : Fin m → ZMod N) z => meanA A (fun a => energy H' 1 (insert V y z a))
  have hF (y : Fin m → ZMod N) (z : ZMod N) : 0 ≤ F y z :=
    meanA_nonneg (fun _ => energy_nonneg _ _ _)
  have he : profile A (m+1) H' 1 V = 𝔼 y, 𝔼 z, F y z := profile_succ ..
  refine (averaged_square V).trans ?_
  rw [he,mul_expect,mul_expect]
  rw [← expect_const (univ_nonempty (α:=Fin m → ZMod N)) (8/D^2),← expect_add_distrib]
  refine expect_le_expect (fun y _ => expect_le (nonempty_range_iff.mpr hh.ne') ?_)
  intro i _
  calc
    _ ≤ 𝔼 j ∈ range H, (8/D^2 + 2 * F y (jump N q i j)) := by
      refine expect_le_expect (fun j _ => ?_)
      exact rowSize_bound ((hV.derive m y).delta _) hB hh' hd hA hc
    _ ≤ _ := by
      rw [expect_add_distrib,expect_const (nonempty_range_iff.mpr hh.ne'),← mul_expect]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (jump_extend hq hN i (F y) (hF y))
        (by norm_num))

end OGPWindow.High
