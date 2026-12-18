import Conjectures.Erdos.P389.Part021


              
section
open Finset
open scoped ComplexConjugate BigOperators
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {K : A → A → ℂ} {C : ℝ}

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Rank.Spec (K : A → A → ℂ) (C : ℝ) where
  e : A → A → ℂ
  a : A → ℝ
  orth (i j : A) : E396Rank.ip (e i) (e j) = if i = j then 1 else 0
  complete (x y : A) :
    ∑ i, e i x * conj (e i y) = if x = y then (Fintype.card A : ℂ) else 0
  expand (x y : A) : K x y = ∑ i, (a i : ℂ) * e i x * conj (e i y)
  entry (x y : A) : ‖K x y‖ ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.spectral [Nonempty A] (K : A → A → ℂ) (C : ℝ)
    (h : ∀ x y, K x y = conj (K y x)) (hC : ∀ x y, ‖K x y‖ ≤ C) :
    E396Rank.Spec K C := by
  let M : Matrix A A ℂ := Matrix.of K
  have hM : M.IsHermitian := by
    ext x y
    exact (h x y).symm
  let U := (hM.eigenvectorUnitary : Matrix A A ℂ)
  let r := Real.sqrt (Fintype.card A)
  have hr : (r : ℂ) ^ 2 = (Fintype.card A : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
  have hN : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hU₁ (i j : A) :
      ∑ x, conj (U x i) * U x j = if i = j then 1 else 0 := by
    have hu : star U * U = 1 := hM.eigenvectorUnitary.prop.1
    have h₁ := congrArg (fun V : Matrix A A ℂ => V i j) hu
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, starRingEnd_apply]
      using h₁
  have hU₂ (x y : A) :
      ∑ i, U x i * conj (U y i) = if x = y then 1 else 0 := by
    have hu : U * star U = 1 := hM.eigenvectorUnitary.prop.2
    have h₂ := congrArg (fun V : Matrix A A ℂ => V x y) hu
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, starRingEnd_apply]
      using h₂
  refine ⟨fun i x => (r : ℂ) * U x i, fun i => hM.eigenvalues i / Fintype.card A,
    ?_, ?_, ?_, hC⟩
  · intro i j
    rw [E396Rank.ip, Fintype.expect_eq_sum_div_card, div_eq_iff hN, ← hU₁,
      mul_comm _ (Fintype.card A : ℂ), Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    rw [map_mul, Complex.conj_ofReal, ← hr]
    ring
  · intro x y
    calc
      _ = (Fintype.card A : ℂ) * ∑ i, U x i * conj (U y i) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        rw [map_mul, Complex.conj_ofReal, ← hr]
        ring
      _ = _ := by rw [hU₂]; split <;> simp
  · intro x y
    have hd : M = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * star U := by
      simpa only [Unitary.conjStarAlgAut_apply] using! hM.spectral_theorem
    change M x y = _
    conv_lhs => rw [hd, Matrix.mul_apply]
    apply sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal, Matrix.star_apply, map_mul, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_natCast]
    change U x i * (hM.eigenvalues i : ℂ) * conj (U y i) = _
    field_simp
    ring_nf
    simp [hr]

open E396Rank

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Spec.diag (S : Spec K C) (b : A → ℂ) (x y : A) : ℂ :=
  ∑ i, b i * S.e i x * conj (S.e i y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.eq_diag (S : Spec K C) :
    K = S.diag (fun i => (S.a i : ℂ)) :=
  funext fun x => funext (S.expand x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.action_diag (S : Spec K C) (b f : A → ℂ) (x : A) :
    action (S.diag b) f x = ∑ i, b i * S.e i x * ip (S.e i) f := by
  simp only [action, diag, sum_mul, ip, Finset.mul_expect]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.action_diag_e (S : Spec K C) (b : A → ℂ) (i x : A) :
    action (S.diag b) (S.e i) x = b i * S.e i x := by
  simp [S.action_diag, S.orth]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.comp_diag (S : Spec K C) (b c : A → ℂ) :
    comp (S.diag b) (S.diag c) = S.diag (fun i => b i * c i) := by
  funext x z
  change action (S.diag b) (fun y => S.diag c y z) x = _
  rw [action_diag]
  apply sum_congr rfl
  intro i _
  have hi : ip (S.e i) (fun y => S.diag c y z) = c i * conj (S.e i z) := by
    unfold ip
    simp only [diag, mul_sum]
    rw [expect_sum_comm]
    calc
      _ = ∑ j, (c j * conj (S.e j z)) * ip (S.e i) (S.e j) := by
        simp only [ip, Finset.mul_expect]
        apply sum_congr rfl
        intro j _
        apply expect_congr rfl
        intro y _
        ring
      _ = _ := by simp [S.orth]
  rw [hi]
  ring


omit [DecidableEq A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.spectral_ip_symm (f g : A → ℂ) :
    ip f g = conj (ip g f) := by
  simp only [ip, Fintype.expect_eq_sum_div_card, map_div₀, map_sum,
    map_mul, starRingEnd_self_apply, map_natCast, mul_comm]

omit [DecidableEq A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.spectral_ip_self (f : A → ℂ) :
    ip f f = ((𝔼 x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ip, Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.ofReal_pow]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.ip_diag (S : Spec K C) (b f : A → ℂ) :
    ip f (action (S.diag b) f) = ∑ i, b i * (‖ip (S.e i) f‖ : ℂ) ^ 2 := by
  unfold ip
  simp only [S.action_diag, mul_sum]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = b i * ip (S.e i) f * ip f (S.e i) := by
      conv_rhs => rhs; rw [ip]
      rw [Finset.mul_expect]
      apply expect_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [spectral_ip_symm f, mul_assoc, Complex.mul_conj']
      rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.action_diag_one [Nonempty A] (S : Spec K C) (f : A → ℂ) :
    action (S.diag (fun _ => 1)) f = f := by
  funext x
  have hn : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [action, Fintype.expect_eq_sum_div_card]
  simp [diag, S.complete, ite_mul, hn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.parseval [Nonempty A] (S : Spec K C) (f : A → ℂ) :
    ∑ i, ‖ip (S.e i) f‖ ^ 2 = 𝔼 x, ‖f x‖ ^ 2 := by
  have h := (S.ip_diag (fun _ => 1) f).symm
  rw [S.action_diag_one, spectral_ip_self] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow, one_mul] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.hermitian (S : Spec K C) (x y : A) :
    K x y = conj (K y x) := by
  rw [S.expand, S.expand, map_sum]
  apply sum_congr rfl
  intro i _
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.eigen (S : Spec K C) (i x : A) :
    action K (S.e i) x = (S.a i : ℂ) * S.e i x := by
  conv_lhs => arg 1; rw [S.eq_diag]
  exact S.action_diag_e _ i x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.row [Nonempty A] (S : Spec K C) (x : A) :
    ∑ i, ‖(S.a i : ℂ) * S.e i x‖ ^ 2 ≤ C ^ 2 := by
  have hi (i : A) : ‖(S.a i : ℂ) * S.e i x‖ = ‖ip (S.e i) (fun y => K y x)‖ := by
    rw [← S.eigen, spectral_ip_symm, RCLike.norm_conj]
    unfold action ip
    congr 1
    apply expect_congr rfl
    intro y _
    exact congrArg (· * S.e i y) (S.hermitian x y)
  simp_rw [hi]
  rw [S.parseval]
  exact expect_le univ_nonempty (fun y _ => pow_le_pow_left₀ (norm_nonneg _) (S.entry y x) 2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.mass [Nonempty A] (S : Spec K C) :
    ∑ i, S.a i ^ 2 ≤ C ^ 2 := by
  have hi (i : A) : (𝔼 x, ‖(S.a i : ℂ) * S.e i x‖ ^ 2) = S.a i ^ 2 := by
    have hu : (𝔼 x, ‖S.e i x‖ ^ 2) = (1:ℝ) := by
      apply Complex.ofReal_injective
      rw [← spectral_ip_self, S.orth, Complex.ofReal_one]
      simp
    simp only [norm_mul, mul_pow, ← Finset.mul_expect, hu, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := expect_le (s := (univ : Finset A)) univ_nonempty (fun x _ => S.row x)
  rw [expect_sum_comm] at h
  simpa only [hi] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.bound [Nonempty A] (S : Spec K C) (i x : A) :
    ‖(S.a i : ℂ) * S.e i x‖ ≤ C := by
  have h := (single_le_sum (f := fun j => ‖(S.a j : ℂ) * S.e j x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (S.row x)
  exact le_of_sq_le_sq h ((norm_nonneg _).trans (S.entry x x))
end
end

              
section
open Finset E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {A : Type} [Fintype A] {K P Q : A → A → ℂ} {C : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Rank.Proj (P : A → A → ℂ) : Prop where
  herm (x y : A) : P x y = conj (P y x)
  sq : comp P P = P

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.tr (P : A → A → ℂ) : ℝ :=
  (𝔼 x, P x x).re

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Proj.flip (hP : Proj P) (hQ : Proj Q)
    (h : comp P Q = Q) : comp Q P = Q := by
  funext x z
  have hh : comp P Q z x = Q z x := congrFun (congrFun h z) x
  rw [hQ.herm x z, ← hh]
  simp only [comp, Fintype.expect_eq_sum_div_card, map_div₀, map_sum,
    map_mul, map_natCast]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [← hP.herm, ← hQ.herm, mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Proj.diff (hP : Proj P) (hQ : Proj Q)
    (h : comp P Q = Q) : Proj (P - Q) := by
  constructor
  · intro x y
    simp only [Pi.sub_apply, map_sub, ← hP.herm, ← hQ.herm]
  · have hh : comp (P - Q) (P - Q) =
        comp P P - comp P Q - (comp Q P - comp Q Q) := by
      funext x z
      simp only [comp, Pi.sub_apply, sub_mul, mul_sub, expect_sub_distrib]
      abel
    rw [hh, hP.sq, hQ.sq, h, hP.flip hQ h, sub_self, sub_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Proj.diff_tr (_hP : Proj P) (Q : A → A → ℂ) :
    tr (P - Q) = tr P - tr Q := by
  simp only [tr, Pi.sub_apply, expect_sub_distrib, Complex.sub_re]

variable [DecidableEq A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.tr_diag (S : Spec K C) (b : A → ℂ) :
    tr (S.diag b) = ∑ i, (b i).re := by
  have hh : (𝔼 x, S.diag b x x) = ∑ i, b i := by
    unfold diag
    rw [expect_sum_comm]
    apply sum_congr rfl
    intro i _
    calc
      _ = b i * ip (S.e i) (S.e i) := by
        rw [ip, Finset.mul_expect]
        apply expect_congr rfl
        intro x _
        ring
      _ = _ := by simp [S.orth]
  rw [tr, hh, Complex.re_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.proj (S : Spec K C) (r : ℝ) :
    Proj (S.diag fun i => if r < S.a i then 1 else 0) := by
  constructor
  · intro x y
    rw [diag, diag, map_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp [mul_comm]
  · rw [S.comp_diag]
    congr 1
    funext i
    split <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.comp_diag_right (S : Spec K C) (P : A → A → ℂ)
    (b : A → ℂ) (x z : A) :
    comp P (S.diag b) x z = ∑ i, b i * action P (S.e i) x * conj (S.e i z) := by
  simp only [comp, diag, mul_sum, action, Finset.mul_expect, Finset.expect_mul]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro i _
  apply expect_congr rfl
  intro y _
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.subproj (S : Spec K C) (r : ℝ) (hr : 0 < r)
    (P : A → A → ℂ) (h : comp P K = K) :
    comp P (S.diag fun i => if r < S.a i then 1 else 0) =
      S.diag fun i => if r < S.a i then 1 else 0 := by
  funext x z
  rw [S.comp_diag_right, diag]
  apply sum_congr rfl
  intro i _
  split
  · rename_i hi
    have hu : action P (action K (S.e i)) x = action K (S.e i) x := by
      calc
        _ = action (comp P K) (S.e i) x := by
          simp only [comp, action, Finset.mul_expect, Finset.expect_mul, mul_assoc]
          rw [expect_comm]
        _ = _ := by rw [h]
    have hn : (S.a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.trans hi).ne'
    have hm : (S.a i : ℂ) * action P (S.e i) x = (S.a i : ℂ) * S.e i x := by
      simp_rw [S.eigen] at hu
      rw [← hu]
      conv_lhs => rhs; rw [action]
      rw [Finset.mul_expect, action]
      apply expect_congr rfl
      intro y _
      rw [S.eigen]
      ring
    rw [mul_left_cancel₀ hn hm]
  · simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.ip_diag_re (S : Spec K C) (b u : A → ℂ) :
    (ip u (action (S.diag b) u)).re = ∑ i, (b i).re * ‖ip (S.e i) u‖ ^ 2 := by
  rw [S.ip_diag, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [← Complex.ofReal_pow, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.ip_kernel_re (S : Spec K C) (u : A → ℂ) :
    (ip u (action K u)).re = ∑ i, S.a i * ‖ip (S.e i) u‖ ^ 2 := by
  conv_lhs => arg 1; arg 2; arg 1; rw [S.eq_diag]
  exact S.ip_diag_re _ u

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.ip_self_re [Nonempty A] (S : Spec K C) (u : A → ℂ) :
    (ip u u).re = ∑ i, ‖ip (S.e i) u‖ ^ 2 := by
  rw [S.parseval, spectral_ip_self, Complex.ofReal_re]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.a_le [Nonempty A] (S : Spec K C) (i : A) :
    S.a i ≤ C := by
  have h := (single_le_sum (f := fun j => S.a j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans S.mass
  exact le_of_sq_le_sq h ((norm_nonneg _).trans (S.entry i i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.high [Nonempty A] (S : Spec K C) (r : ℝ) (hr : 0 < r)
    (u : A → ℂ) :
    (ip u (action K u)).re ≤ r * (ip u u).re +
      C * (ip u (action (S.diag fun i => if r < S.a i then 1 else 0) u)).re := by
  rw [S.ip_kernel_re, S.ip_self_re, S.ip_diag_re, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  split
  · simp only [Complex.one_re, mul_one]
    exact (S.a_le i).trans (le_add_of_nonneg_left hr.le)
  · rename_i hi
    simpa using le_of_not_gt hi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.low [Nonempty A] (S : Spec K C) (r : ℝ)
    (u : A → ℂ)
    (h : action (S.diag fun i => if r < S.a i then 1 else 0) u = u) :
    r * (ip u u).re ≤ (ip u (action K u)).re := by
  have hor (i : A) (hi : ¬r < S.a i) : ip (S.e i) u = 0 := by
    conv_lhs => arg 2; rw [← h]
    simp only [ip, S.action_diag, mul_sum]
    rw [expect_sum_comm]
    apply sum_eq_zero
    intro j _
    calc
      _ = (if r < S.a j then (1:ℂ) else 0) * ip (S.e j) u * ip (S.e i) (S.e j) := by
        conv_rhs => rhs; rw [ip]
        rw [Finset.mul_expect]
        apply expect_congr rfl
        intro x _
        unfold ip
        ring
      _ = _ := by
        rw [S.orth]
        by_cases hij : i = j
        · subst j
          simp [hi]
        · simp [hij]
  rw [S.ip_kernel_re, S.ip_self_re, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : r < S.a i
  · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
  · simp [hor i hi]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.diag_injective (S : Spec K C) :
    Function.Injective S.diag := by
  intro b c h
  funext i
  have hn : ∃ x, S.e i x ≠ 0 := by
    by_contra! hz
    have hu := S.orth i i
    simp [ip, hz] at hu
  obtain ⟨x, hx⟩ := hn
  apply mul_right_cancel₀ hx
  rw [← S.action_diag_e, ← S.action_diag_e, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.eigen_proj (S : Spec K C) (h : Proj K) (i : A) :
    S.a i = 0 ∨ S.a i = 1 := by
  let b := fun i => (S.a i : ℂ)
  have he : S.diag b = K := S.eq_diag.symm
  have hh : S.diag (fun j => b j * b j) = S.diag b := by
    rw [← S.comp_diag, he, h.sq]
  have hi : (S.a i : ℂ) * (S.a i : ℂ) = S.a i := congrFun (S.diag_injective hh) i
  have hr : S.a i * S.a i = S.a i := by exact_mod_cast hi
  by_cases ha : S.a i = 0
  · exact Or.inl ha
  · exact Or.inr (mul_left_cancel₀ ha (hr.trans (mul_one _).symm))

omit [DecidableEq A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Proj.tr_one [Nonempty A] (hP : Proj P) (hn : P ≠ 0) : 1 ≤ tr P := by
  classical
  let C := ∑ x, ∑ y, ‖P x y‖
  have hC (x y : A) : ‖P x y‖ ≤ C := by
    exact (single_le_sum (f := fun z => ‖P x z‖) (fun _ _ => norm_nonneg _)
      (mem_univ y)).trans (single_le_sum
        (f := fun x => ∑ y, ‖P x y‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
        (mem_univ x))
  let S := spectral P C hP.herm hC
  have hone : ∃ i, S.a i = 1 := by
    by_contra! hh
    have hz (i : A) : S.a i = 0 := (S.eigen_proj hP i).resolve_right (hh i)
    apply hn
    funext x y
    rw [S.expand]
    simp [hz]
  obtain ⟨i, hi⟩ := hone
  have htr : tr P = ∑ j, S.a j := by
    conv_lhs => arg 1; rw [S.eq_diag]
    exact S.tr_diag _
  rw [htr, ← hi]
  apply single_le_sum _ (mem_univ i)
  intro j _
  rcases S.eigen_proj hP j with hj | hj <;> simp [hj]
end
end

                 
section
open Finset E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {A : Type} [Fintype A] {K P : A → A → ℂ} {u v : A → ℂ} {ε : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.hermPart (K : A → A → ℂ) (j : ℕ) (x y : A) :=
  Complex.I ^ j * K x y + conj (Complex.I ^ j * K y x)

omit [Fintype A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.hermPart_herm (K : A → A → ℂ) (j : ℕ) (x y : A) :
    hermPart K j x y = conj (hermPart K j y x) := by
  simp [hermPart, add_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Proj.comp_hermPart (hP : Proj P) (hL : comp P K = K)
    (hR : comp K P = K) (j : ℕ) : comp P (hermPart K j) = hermPart K j := by
  funext x z
  have hh : comp P (hermPart K j) x z =
      Complex.I ^ j * comp P K x z + conj (Complex.I ^ j * comp K P z x) := by
    simp only [comp, hermPart, mul_add, expect_add_distrib, Finset.mul_expect]
    congr 1
    · apply expect_congr rfl
      intro y _
      ring
    · simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast, map_mul]
      congr 1
      apply sum_congr rfl
      intro y _
      rw [← hP.herm]
      ring
  rw [hh, hL, hR]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.hermPart_re (K : A → A → ℂ) (j : ℕ) (u : A → ℂ) :
    (ip u (action (hermPart K j) u)).re =
      2 * (Complex.I ^ j * ip u (action K u)).re := by
  let z := Complex.I ^ j * ip u (action K u)
  have he : ip u (action (hermPart K j) u) = z + conj z := by
    simp only [z, ip, action, hermPart, add_mul, Finset.mul_expect, mul_add,
      expect_add_distrib]
    congr 1
    · apply expect_congr rfl
      intro x _
      apply expect_congr rfl
      intro y _
      ring
    · rw [expect_comm]
      simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast, map_mul,
        starRingEnd_self_apply]
      congr 1
      apply sum_congr rfl
      intro x _
      congr 1
      apply sum_congr rfl
      intro y _
      ring
  rw [he, Complex.add_re, Complex.conj_re, two_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.RayBound (P K : A → A → ℂ) (ε : ℝ) : Prop :=
  ∀ u v : A → ℂ, action P u = u → action P v = v → ip u u = 1 → ip v v = 1 →
    |(ip u (action K u)).re - (ip v (action K v)).re| ≤ ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.hermPart_diag
    (h₀ : RayBound P (hermPart K 0) ε) (h₁ : RayBound P (hermPart K 1) ε)
    (hu : action P u = u) (hv : action P v = v) (huu : ip u u = 1) (hvv : ip v v = 1) :
    ‖ip u (action K u) - ip v (action K v)‖ ≤ ε := by
  have hr := h₀ u v hu hv huu hvv
  have hi := h₁ u v hu hv huu hvv
  simp only [hermPart_re, pow_zero, one_mul, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hr
  simp only [hermPart_re, pow_one, Complex.I_mul_re, ← mul_sub, abs_mul, neg_sub_neg,
    abs_sub_comm (ip v (action K v)).im (ip u (action K u)).im, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hi
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.polar (u v : A → ℂ) (a b : ℂ) (x : A) : ℂ := a * u x + b * v x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.action_polar (K : A → A → ℂ) (u v : A → ℂ) (a b : ℂ) :
    action K (polar u v a b) = polar (action K u) (action K v) a b := by
  funext x
  simp only [action, polar, mul_add, Finset.mul_expect, expect_add_distrib]
  congr 1 <;> apply expect_congr rfl <;> intro y _ <;> ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.ip_polar (u v w z : A → ℂ) (a b : ℂ) :
    ip (polar u v a b) (polar w z a b) =
      conj a * a * ip u w + conj b * b * ip v z +
      conj a * b * ip u z + conj b * a * ip v w := by
  simp only [ip, polar, Finset.mul_expect, ← expect_add_distrib]
  apply expect_congr rfl
  intro y _
  rw [map_add, map_mul, map_mul]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.polarMix (u v : A → ℂ) (c : ℂ) :=
  polar u v (Real.sqrt 2 / 2) (c * (Real.sqrt 2 / 2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.polarMix_fixed (hu : action P u = u) (hv : action P v = v) (c : ℂ) :
    action P (polarMix u v c) = polarMix u v c := by
  rw [polarMix, action_polar, hu, hv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.ip_polarMix (u v w z : A → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    ip (polarMix u v c) (polarMix w z c) =
      (ip u w + ip v z + c * ip u z + conj c * ip v w) / 2 := by
  have ha : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hb : c * conj c = 1 := by rw [Complex.mul_conj', hc]; norm_num
  rw [polarMix, polarMix, ip_polar]
  simp only [map_mul, map_div₀, Complex.conj_ofReal, map_ofNat]
  linear_combination
    (ip u w + c * ip u z + conj c * ip v w + ip v z) / 4 * ha +
    ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * ip v z / 4 * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.polarMix_unit (huu : ip u u = 1) (hvv : ip v v = 1) (huv : ip u v = 0)
    {c : ℂ} (hc : ‖c‖ = 1) : ip (polarMix u v c) (polarMix u v c) = 1 := by
  rw [ip_polarMix u v u v hc, huu, hvv, huv, spectral_ip_symm v u, huv]
  norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.ip_action_mix (K : A → A → ℂ) (u v : A → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    ip (polarMix u v c) (action K (polarMix u v c)) =
      (ip u (action K u) + ip v (action K v) + c * ip u (action K v) +
        conj c * ip v (action K u)) / 2 := by
  have h : action K (polarMix u v c) = polarMix (action K u) (action K v) c :=
    action_polar K u v _ _
  rw [h, ip_polarMix _ _ _ _ hc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.hermPart_cross
    (h₀ : RayBound P (hermPart K 0) ε) (h₁ : RayBound P (hermPart K 1) ε)
    (hu : action P u = u) (hv : action P v = v) (huu : ip u u = 1) (hvv : ip v v = 1)
    (huv : ip u v = 0) : ‖ip u (action K v)‖ ≤ ε := by
  have hh (c : ℂ) (hc : ‖c‖ = 1) :
      ‖c * ip u (action K v) + conj c * ip v (action K u)‖ ≤ ε := by
    have hc' : ‖-c‖ = 1 := by rwa [norm_neg]
    have hm := hermPart_diag h₀ h₁ (polarMix_fixed hu hv c) (polarMix_fixed hu hv (-c))
      (polarMix_unit huu hvv huv hc) (polarMix_unit huu hvv huv hc')
    rw [ip_action_mix _ _ _ hc, ip_action_mix _ _ _ hc', map_neg] at hm
    convert hm using 2
    ring
  have hs := hh 1 norm_one
  have hd := hh _ Complex.norm_I
  simp only [map_one, one_mul] at hs
  rw [Complex.conj_I, neg_mul, ← sub_eq_add_neg, ← mul_sub, norm_mul, Complex.norm_I, one_mul] at hd
  have h := (norm_add_le _ _).trans (add_le_add hs hd)
  rw [add_add_sub_cancel, ← two_mul, norm_mul, Complex.norm_two] at h
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.hermPart_polarization
    (h : ∀ j : ℕ, RayBound P (hermPart K j) ε)
    (hu : action P u = u) (hv : action P v = v) (huu : ip u u = 1) (hvv : ip v v = 1)
    (huv : ip u v = 0) :
    ‖ip u (action K v)‖ ≤ 4 * ε ∧ ‖ip u (action K u) - ip v (action K v)‖ ≤ 4 * ε := by
  have hd := hermPart_diag (h 0) (h 1) hu hv huu hvv
  have he : 0 ≤ ε := (norm_nonneg _).trans hd
  have h4 : ε ≤ 4 * ε := by linarith
  exact ⟨(hermPart_cross (h 0) (h 1) hu hv huu hvv huv).trans h4, hd.trans h4⟩
end
end

             
section
open Filter Finset Topology E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {G : ℕ → Type} [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
  {w : E396Window} {d : ℕ} {K : Ker G}

omit [∀ X, AddCommGroup (G X)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.spectral_gap {C l u : ℝ} (hl : 0 < l) (hu : l < u)
    (a : ∀ X, G X → ℝ) (mass : ∀ X, ∑ i, (a X i)^2 ≤ C^2) (w : E396Window) :
    ∃ r δ : ℝ, l < r ∧ r < u ∧ 0 < δ ∧
      ∀ᶠ X in w.base, ∀ i, δ ≤ |a X i - r| := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (C^2/l^2)
  have hc : C^2 < N*l^2 := (div_lt_iff₀ (by positivity)).mp hN
  let δ : ℝ := (u-l)/(3*(N+1:ℝ))
  have hd : 0 < δ := div_pos (by linarith) (by positivity)
  have he : δ * (3*(N+1:ℝ)) = u-l := div_mul_cancel₀ _ (by positivity)
  let r (i : Fin N) := l + (3*i.val+2:ℝ)*δ
  have hr (i : Fin N) : 0 < r i ∧ l < r i ∧ r i < u := by
    have hi : (i.val:ℝ) < N := by exact_mod_cast i.isLt
    dsimp [r]
    constructor
    · positivity
    constructor <;> nlinarith
  by_contra hn
  have hb (i : Fin N) : ∀ᶠ X in w.base, ∃ j, |a X j - r i| < δ := by
    have h : ¬ ∀ᶠ X in w.base, ∀ j, δ ≤ |a X j - r i| :=
      fun h => hn ⟨r i,δ,(hr i).2.1,(hr i).2.2,hd,h⟩
    simpa only [not_forall,not_le] using Ultrafilter.eventually_not.mpr h
  obtain ⟨X,hX⟩ := (eventually_all.mpr hb).exists
  choose v hv using hX
  have hlt (i j : Fin N) (h : i < j) : a X (v i) < a X (v j) := by
    have hij : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    have hi := abs_lt.mp (hv i)
    have hj := abs_lt.mp (hv j)
    dsimp [r] at hi hj
    nlinarith
  have hinj : Function.Injective v := by
    intro i j h
    rcases lt_trichotomy i j with hij|hij|hij
    · exact False.elim ((hlt i j hij).ne (by rw [h]))
    · exact hij
    · exact False.elim ((hlt j i hij).ne (by rw [h]))
  have hsum : ∑ i : Fin N, (a X (v i))^2 ≤ C^2 := by
    rw [← sum_image (f:=fun i => (a X i)^2) hinj.injOn]
    exact (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (mass X)
  apply hc.not_ge
  refine le_trans ?_ hsum
  rw [show (N:ℝ)*l^2 = ∑ _i : Fin N, l^2 by simp]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ hl.le ?_ _
  have hi := abs_lt.mp (hv i)
  dsimp [r] at hi
  nlinarith

variable [∀ X, DecidableEq (G X)] {C : ℝ}
  (S : ∀ X, Spec (K X) C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.good_spec_pow (c : Closed w d G) (hk : Good w d K) (n : ℕ) :
    Good w d (fun X => (S X).diag fun i => (((S X).a i : ℂ) ^ (n+1))) := by
  induction n with
  | zero =>
    have he (X : ℕ) := (S X).eq_diag
    simp only [zero_add,pow_one, ← he]
    exact hk
  | succ n ih =>
    have hh := ih.prod hk c
    have he : (fun X => comp ((S X).diag fun i => (((S X).a i : ℂ) ^ (n+1))) (K X)) =
        fun X => (S X).diag fun i => (((S X).a i : ℂ) ^ (n+1+1)) := by
      funext X
      exact ((congrArg (comp _) (S X).eq_diag).trans ((S X).comp_diag _ _)).trans
        (by simp only [pow_succ _ (n+1)])
    rw [← he]
    exact hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.good_spec_poly (c : Closed w d G) (hk : Good w d K) (p : Polynomial ℝ) :
    Good w d (fun X => (S X).diag fun i =>
      (Complex.ofReal (p.eval ((S X).a i)) * ((S X).a i:ℂ)^2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have H := hp.add hq
    unfold Spec.diag
    simpa only [Polynomial.eval_add, Complex.ofReal_add, add_mul, Spec.diag, sum_add_distrib] using H
  | monomial n a =>
    have H := (good_spec_pow S c hk (n+1)).smul a
    have he (x : ℂ) : x ^ (n+1+1) = x^n * x^2 := by rw [← pow_add]
    unfold Spec.diag
    simpa only [Spec.diag, Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow,
      he, Finset.mul_sum, mul_assoc] using H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.diag_bound {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {K : A → A → ℂ} (R : Spec K C) {b : A → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ i, ‖b i‖ ≤ B * (R.a i)^2) (x y : A) :
    ‖R.diag b x y‖ ≤ B*C^2 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, B * ((‖(R.a i:ℂ)*R.e i x‖^2 + ‖(R.a i:ℂ)*R.e i y‖^2)/2) := by
      refine sum_le_sum fun i _ => ?_
      simp only [norm_mul, RCLike.norm_conj]
      calc
        _ ≤ B * (R.a i)^2 * ‖R.e i x‖ * ‖R.e i y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _))
            (norm_nonneg _)
        _ = B * ((‖(R.a i:ℂ)‖ * ‖R.e i x‖) * (‖(R.a i:ℂ)‖ * ‖R.e i y‖)) := by
          simp only [Complex.norm_real,Real.norm_eq_abs]
          rw [show (R.a i)^2 = |R.a i|^2 from (sq_abs _).symm]
          ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hb
          nlinarith [sq_nonneg (‖(R.a i:ℂ)‖ * ‖R.e i x‖ - ‖(R.a i:ℂ)‖ * ‖R.e i y‖)]
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (by linarith [R.row x,R.row y]) hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Spec.diag_cut_bound {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {K : A → A → ℂ} (R : Spec K C) {r : ℝ} (hr : 0 < r) (x y : A) :
    ‖R.diag (fun i => if r < R.a i then 1 else 0) x y‖ ≤ (1/r^2)*C^2 := by
  refine R.diag_bound (by positivity) (fun i => ?_) x y
  split
  · rename_i h
    rw [norm_one,one_div, ← div_eq_inv_mul]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hr.le h.le _)
  · rw [norm_zero]; positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.good_spec_cut (c : Closed w d G) (hk : Good w d K)
    {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    (hg : ∀ᶠ X in w.base, ∀ i, δ ≤ |(S X).a i - r|) :
    Good w d (fun X => (S X).diag fun i => if r < (S X).a i then 1 else 0) := by
  refine Good.uniform ⟨_, fun X x y => (S X).diag_cut_bound hr x y⟩ ?_
  intro ε he
  let f : ℝ → ℝ := fun x => (min 1 (max 0 ((x-r)/δ))) / (max x r)^2
  have hf : Continuous f := by
    have hn : Continuous (fun x : ℝ => min 1 (max 0 ((x-r)/δ))) :=
      continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const δ))
    have hden : Continuous (fun x : ℝ => (max x r)^2) :=
      (continuous_id.max continuous_const).pow 2
    exact hn.div hden (fun x => pow_ne_zero 2 (hr.trans_le (le_max_right x r)).ne')
  let B := ε/(1+C^2)
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-C) C f hf.continuousOn B hb
  refine ⟨_,good_spec_poly S c hk p,?_⟩
  filter_upwards [hg] with X hX x y
  let R := S X
  let b (i : G X) := (if r < R.a i then (1:ℂ) else 0) -
    Complex.ofReal (p.eval (R.a i)) * (R.a i:ℂ)^2
  have H (i : G X) : ‖b i‖ ≤ B * (R.a i)^2 := by
    have hc : 0 ≤ C := (norm_nonneg _).trans (R.entry x y)
    have ha : |R.a i| ≤ C := le_of_sq_le_sq (by
      rw [sq_abs]
      exact (single_le_sum (f:=fun i => (R.a i)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans R.mass) hc
    have hfi : (if r < R.a i then (1:ℂ) else 0) = Complex.ofReal (f (R.a i)) * (R.a i:ℂ)^2 := by
      have hgap := hX i
      change δ ≤ |R.a i - r| at hgap
      unfold f
      split
      · rename_i h
        rw [abs_of_pos (sub_pos.mpr h)] at hgap
        have h1 := (one_le_div hd).mpr hgap
        rw [max_eq_left h.le,max_eq_right (by linarith : 0 ≤ (R.a i-r)/δ),min_eq_left h1]
        have hne : (R.a i:ℂ) ≠ 0 := by exact_mod_cast (hr.trans h).ne'
        push_cast
        field_simp
      · rename_i h
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) hd.le)]
        simp
    unfold b
    rw [hfi, ← sub_mul, ← Complex.ofReal_sub,norm_mul, norm_pow,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs,sq_abs,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hp _ (abs_le.mp ha)).le (sq_nonneg _)
  have eq : ‖(S X).diag (fun i => if r < (S X).a i then 1 else 0) x y -
      (S X).diag (fun i => Complex.ofReal (p.eval ((S X).a i)) * ((S X).a i:ℂ)^2) x y‖ =
      ‖R.diag b x y‖ := by simp only [R,b,Spec.diag,sub_mul,sum_sub_distrib]
  rw [eq]
  refine (R.diag_bound hb.le H x y).trans ?_
  have : B*(1+C^2) = ε := div_mul_cancel₀ _ (by positivity)
  linarith
end
end

                 
section
open Filter Finset Topology E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {G : ℕ → Type} [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
  {w : E396Window} {d : ℕ} {K P Q : Ker G} {f : Arr G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.closed (w : E396Window) (d : ℕ) (G : ℕ → Type)
    [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] :
    Closed w d G :=
  ⟨fun h k => h.mul k,fun h => h.shift,fun h => h.star⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Detect (w : E396Window) (d : ℕ) (f : Arr G) (P : Ker G) : Prop :=
  Good w d P ∧ (∀ᶠ X in w.base, Proj (P X)) ∧
  ¬ Tendsto (fun X => ip (f X) (action (P X) (f X))) w.base (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.MinProj (w : E396Window) (d : ℕ) (f : Arr G) (P : Ker G) : Prop :=
  Detect w d f P ∧ ∀ Q : Ker G, Good w d Q → (∀ᶠ X in w.base, Proj (Q X)) →
    (∀ᶠ X in w.base, comp (P X) (Q X) = Q X) →
      (∀ᶠ X in w.base, Q X = 0) ∨ ∀ᶠ X in w.base, P X = Q X

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Detect.ne (hL : Detect w d f P) : ∀ᶠ X in w.base, P X ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  intro h0
  apply hL.2.2
  refine (tendsto_const_nhds (x:=(0:ℂ))).congr' ?_
  filter_upwards [h0] with X hX
  simp [hX,ip,action]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.minimal_exists (h : Detect w d f P) : ∃ Q, MinProj w d f Q := by
  classical
  let R (n : ℕ) := ∃ Q : Ker G, Detect w d f Q ∧ ∀ᶠ X in w.base, tr (Q X) ≤ n
  have hex : ∃ n, R n := by
    obtain ⟨C,hC⟩ := h.1.1
    obtain ⟨n,hn⟩ := exists_nat_gt C
    refine ⟨n,P,h,Eventually.of_forall fun X => ?_⟩
    exact (Complex.re_le_norm _).trans (((RCLike.norm_expect_le (K:=ℂ)).trans
      (expect_le univ_nonempty fun x _ => hC X x x)).trans hn.le)
  let n := Nat.find hex
  obtain ⟨M,hm,htr⟩ := Nat.find_spec hex
  have larger (L : Ker G) (hL : Detect w d f L) :
      ¬ ∀ᶠ X in w.base, tr (L X) + 1 ≤ n := by
    intro ht
    have hpos : 0 < n := by
      obtain ⟨X,h1,h2,h3⟩ := (hL.2.1.and (hL.ne.and ht)).exists
      have hx := h1.tr_one h2
      exact_mod_cast (show (0:ℝ) < n by linarith)
    have hsmall : R (n-1) := by
      refine ⟨L,hL,?_⟩
      filter_upwards [ht] with X hX
      rw [Nat.cast_sub hpos, Nat.cast_one]
      linarith
    have := Nat.find_min' hex hsmall
    change n ≤ n - 1 at this
    omega
  refine ⟨M,hm,fun Q hQ hp hsub => ?_⟩
  by_contra hn
  obtain ⟨nq,nm⟩ := not_or.mp hn
  have hc : ∀ᶠ X in w.base, Proj (M X - Q X) ∧ tr (Q X)+1 ≤ n ∧ tr (M X-Q X)+1 ≤ n := by
    filter_upwards [hm.2.1,hp,hsub,htr,Ultrafilter.eventually_not.mpr nq,
      Ultrafilter.eventually_not.mpr nm] with X a b c e j k
    have hs := a.diff b c
    have h1 := hs.tr_one (sub_ne_zero.mpr k)
    have h2 := b.tr_one j
    rw [a.diff_tr] at h1
    rw [a.diff_tr]
    exact ⟨hs, by linarith, by linarith⟩
  have hq : Tendsto (fun X => ip (f X) (action (Q X) (f X))) w.base (𝓝 0) :=
    Classical.byContradiction fun t => larger Q ⟨hQ,hp,t⟩ (hc.mono fun _ h => h.2.1)
  have hr : Tendsto (fun X => ip (f X) (action ((M-Q) X) (f X))) w.base (𝓝 0) :=
    Classical.byContradiction fun t => larger (M-Q) ⟨hm.1.sub hQ,hc.mono fun _ h => h.1,t⟩
      (hc.mono fun _ h => h.2.2)
  apply hm.2.2
  have htot := hr.add hq
  simpa only [Pi.sub_apply,ip,action,sub_mul,expect_sub_distrib,mul_sub,sub_add_cancel,zero_add] using htot

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Good.herm (h : Good w d K) (j : ℕ) :
    Good w d (fun X => hermPart (K X) j) := by
  let v := h.smul (Complex.I ^ j)
  exact v.add (v.dag (closed _ _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.posRay (h : Good w d K) (hf : Bdd f)
    (hn : ¬Tendsto (fun X => ip (f X) (action (K X) (f X))) w.base (𝓝 0)) :
    ∃ H : Ker G, Good w d H ∧ (∀ X x y, H X x y = conj (H X y x)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X in w.base, δ < (ip (f X) (action (H X) (f X))).re := by
  let z X := ip (f X) (action (K X) (f X))
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := h.1
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 0 0)
  have hz : ∀ᶠ X in w.base, z X ∈ Metric.closedBall 0 (B*(C*B)) := by
    refine Eventually.of_forall fun X => ?_
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun x _ => ?_)
    rw [norm_mul,RCLike.norm_conj]
    refine mul_le_mul (hB X x) ?_ (norm_nonneg _) hb
    refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun y _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hC X x y) (hB X y) (norm_nonneg _) hc
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0:ℂ) (B*(C*B))).ultrafilter_le_nhds
    (w.u.map z) (le_principal_iff.mpr hz)
  have ht : Tendsto z w.base (𝓝 a) := ha
  have hnz : a ≠ 0 := by intro hh; subst a; exact hn ht
  have hp : 0 < (conj a * a).re := by
    rw [mul_comm,Complex.mul_conj']
    rw [← Complex.ofReal_pow,Complex.ofReal_re]; exact pow_pos (norm_pos_iff.mpr hnz) 2
  refine ⟨_,(h.smul (conj a)).herm 0, fun X => hermPart_herm _ _,
    _,hp,?_⟩
  have hl := (Complex.continuous_re.tendsto _).comp (ht.const_mul (conj a))
  filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hp))] with X hX
  rw [hermPart_re,pow_zero,one_mul]
  have he : ip (f X) (action (fun x y => conj a * K X x y) (f X)) = conj a * z X := by
    simp only [ip,action,z,mul_expect]
    apply expect_congr rfl
    intro x _
    apply expect_congr rfl
    intro y _
    ring
  rw [he]
  change (conj a*a).re/2 < (conj a*z X).re at hX
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.detect_of_good (h : Good w d K) (hf : Bdd f)
    (hn : ¬Tendsto (fun X => ip (f X) (action (K X) (f X))) w.base (𝓝 0)) :
    ∃ P, MinProj w d f P := by
  classical
  obtain ⟨H,hg,hH,δ,hδ,ht⟩ := posRay h hf hn
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg.1
  let S (X : ℕ) := spectral (H X) C (hH X) (hC X)
  let t := δ / (1+B^2)
  have hpos : 0 < t := by unfold t; positivity
  obtain ⟨r,ρ,hr,hr',hp,gap⟩ := spectral_gap (half_pos hpos) (half_lt_self hpos)
    (fun X => (S X).a) (fun X => (S X).mass) w
  have hpr := (half_pos hpos).trans hr
  let P : Ker G := fun X => (S X).diag (fun i => if r < (S X).a i then 1 else 0)
  refine minimal_exists (P:=P) ⟨good_spec_cut S (closed _ _ _) hg hpr hp gap,
    Eventually.of_forall fun X => (S X).proj r,?_⟩
  intro hz
  have hh : r*(1+B^2) < δ := (lt_div_iff₀ (by positivity)).mp hr'
  have htend := ((Complex.continuous_re.tendsto _).comp hz).const_mul C
  have he : C * (0 : ℂ).re < δ-r*B^2 := by simp; nlinarith
  obtain ⟨X,hx,hx'⟩ := (ht.and (htend.eventually (gt_mem_nhds he))).exists
  change C * (ip (f X) (action (P X) (f X))).re < _ at hx'
  have hhigh := (S X).high r hpr (f X)
  change _ ≤ _ + C * (ip (f X) (action (P X) (f X))).re at hhigh
  have hf' : (ip (f X) (f X)).re ≤ B^2 := by
    rw [spectral_ip_self,Complex.ofReal_re]
    exact expect_le univ_nonempty fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hB _ _) _
  nlinarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.unit_ray {A : Type} [Fintype A] [Nonempty A] {v : A→ℂ}
    {H : A→A→ℂ} {C : ℝ} (hC : ∀ x y, ‖H x y‖ ≤ C) (hv : ip v v = 1) :
    |(ip v (action H v)).re| ≤ C := by
  obtain ⟨z⟩ := ‹Nonempty A›
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC z z)
  have he : (𝔼 x, ‖v x‖^2) = 1 := by
    rw [spectral_ip_self] at hv
    exact_mod_cast hv
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [ip,action,mul_expect]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  calc
    _ ≤ 𝔼 x, 𝔼 y, C / 2 * (‖v x‖^2+‖v y‖^2) := by
      refine expect_le_expect fun x _ => (RCLike.norm_expect_le (K:=ℂ)).trans
        (expect_le_expect fun y _ => ?_)
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      calc
        _ ≤ ‖v x‖ * (C * ‖v y‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC x y)
            (norm_nonneg _)) (norm_nonneg _)
        _ ≤ _ := by nlinarith [mul_nonneg hc (sq_nonneg (‖v x‖-‖v y‖))]
    _ = _ := by simp_rw [← mul_expect,expect_add_distrib,he,Fintype.expect_const]; rw [he]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Good.herm_fix (h : Good w d K)
    (hh : ∀ᶠ X in w.base, ∀ x y, K X x y = conj (K X y x)) :
    ∃ H, Good w d H ∧ (∀ X x y, H X x y = conj (H X y x)) ∧ ∀ᶠ X in w.base, H X = K X := by
  let H X x y := ((2:ℂ)⁻¹) * hermPart (K X) 0 x y
  refine ⟨H,(h.herm 0).smul _,fun X x y => ?_,?_⟩
  · simp only [H,map_mul,map_inv₀,map_ofNat,← hermPart_herm]
  · filter_upwards [hh] with X hX
    funext x y
    simp only [H,hermPart,pow_zero,one_mul,← hX]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.MinProj.ray (hP : MinProj w d f P)
    (hK : Good w d K) (hh : ∀ X x y, K X x y = conj (K X y x))
    (hs : ∀ᶠ X in w.base, comp (P X) (K X) = K X)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ X in w.base, RayBound (P X) (K X) ε := by
  classical
  by_contra hn
  let z X (v : G X → ℂ) := (ip v (action (K X) v)).re
  have hb : ∀ᶠ X in w.base, ∃ u v : G X → ℂ, action (P X) u=u ∧ action (P X) v=v ∧
      ip u u=1 ∧ ip v v=1 ∧ z X v + ε < z X u := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with X hX
    unfold RayBound at hX
    push Not at hX
    obtain ⟨u,v,hu,hv,huu,hvv,h⟩ := hX
    change ε < |z X u-z X v| at h
    rcases lt_abs.mp h with h | h
    · exact ⟨u,v,hu,hv,huu,hvv,by linarith⟩
    · exact ⟨v,u,hv,hu,hvv,huu,by linarith⟩
  obtain ⟨u,v,ht⟩ : ∃ u v : Arr G, ∀ᶠ X in w.base, action (P X) (u X)=u X ∧
      action (P X) (v X)=v X ∧ ip (u X) (u X)=1 ∧ ip (v X) (v X)=1 ∧
      z X (v X) + ε < z X (u X) := by
    let b X := ∃ u v : G X → ℂ, action (P X) u=u ∧ action (P X) v=v ∧
      ip u u=1 ∧ ip v v=1 ∧ z X v + ε < z X u
    choose! u v hv using show ∀ X, b X → ∃ u v : G X → ℂ, action (P X) u=u ∧
        action (P X) v=v ∧ ip u u=1 ∧ ip v v=1 ∧ z X v + ε < z X u from fun _ h => h
    exact ⟨u,v,hb.mono hv⟩
  obtain ⟨C,hC⟩ := hK.1
  have hbv : ∀ᶠ X in w.base, z X (v X) ∈ Set.Icc (-C) C := by
    filter_upwards [ht] with X hX
    exact abs_le.mp (unit_ray (hC X) hX.2.2.2.1)
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
    (w.u.map (fun X => z X (v X))) (le_principal_iff.mpr hbv)
  have hc : Tendsto (fun X => z X (v X)) w.base (𝓝 a) := ha
  have hc' : ∀ᶠ X in w.base, a-ε/4 < z X (v X) ∧ z X (v X) < a+ε/4 :=
    (hc.eventually (lt_mem_nhds (by linarith : a-ε/4 < a))).and
      (hc.eventually (gt_mem_nhds (by linarith : a < a+ε/4)))
  let M : Ker G := fun X x y => K X x y - a * P X x y
  have hm : Good w d M := hK.sub (hP.1.1.smul a)
  obtain ⟨H,hg,hH,heq⟩ := hm.herm_fix (by
    filter_upwards [hP.1.2.1] with X hX x y
    simp only [M,map_sub,map_mul,Complex.conj_ofReal,← hX.herm,← hh])
  obtain ⟨B,hB⟩ := hg.1
  let S (X : ℕ) := spectral (H X) B (hH X) (hB X)
  obtain ⟨r,ρ,hr,hr',hp,gap⟩ := spectral_gap (by linarith : 0 < ε/4)
    (by linarith : ε/4 < ε/2) (fun X => (S X).a) (fun X => (S X).mass) w
  have hpr : 0 < r := by linarith
  let Q : Ker G := fun X => (S X).diag (fun i => if r < (S X).a i then 1 else 0)
  have sub : ∀ᶠ X in w.base, comp (P X) (Q X) = Q X := by
    filter_upwards [hP.1.2.1,heq,hs] with X p e s
    apply (S X).subproj r hpr (P X)
    rw [e]
    funext x y
    have hs' := congrFun (congrFun s x) y
    have hp' := congrFun (congrFun p.sq x) y
    simp only [comp,M,mul_sub,expect_sub_distrib] at *
    rw [hs',← hp',mul_expect]
    congr 1
    exact expect_congr rfl fun _ _ => mul_left_comm _ _ _
  have hev := hP.2 Q (good_spec_cut S (closed _ _ _) hg hpr hp gap)
    (Eventually.of_forall fun X => (S X).proj r) sub
  have hval {X} (e : H X=M X) (b : G X → ℂ) (hb : action (P X) b = b)
      (hb' : ip b b=1) : (ip b (action (H X) b)).re = z X b-a := by
    have h : ip b (action (M X) b) = ip b (action (K X) b) - a * ip b (action (P X) b) := by
      simp only [M,ip,action,mul_expect,sub_mul,mul_sub,expect_sub_distrib]
      congr 1
      refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
      ring
    rw [e,h,hb,hb',mul_one,Complex.sub_re,Complex.ofReal_re]
  rcases hev with h0|h1
  · obtain ⟨X,eq,e,⟨hu,_,huu,_,hv⟩,ha'⟩ := (h0.and (heq.and (ht.and hc'))).exists
    have Hhi := (S X).high r hpr (u X)
    change _ ≤ _ + B*(ip (u X) (action (Q X) (u X))).re at Hhi
    rw [hval e _ hu huu,huu,eq] at Hhi
    simp [ip,action] at Hhi
    linarith
  · obtain ⟨X,eq,e,⟨_,hv,_,hvv,_⟩,ha'⟩ := (h1.and (heq.and (ht.and hc'))).exists
    rw [eq] at hv
    have Hlo := (S X).low r (v X) hv
    rw [← eq] at hv
    rw [hval e _ hv hvv,hvv,Complex.one_re] at Hlo
    linarith
end
end

                 
section
open Finset E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {A : Type} [Fintype A] {K P : A → A → ℂ} {u v : A → ℂ} {C : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Proj.basis [Nonempty A] (hP : Proj P) (hC : ∀ x y, ‖P x y‖ ≤ C)
    (hn : P ≠ 0) :
    ∃ u : A → ℂ, action P u = u ∧ ip u u = 1 ∧ (∀ x, ‖u x‖ ≤ C) ∧
      (P = (fun x y => u x * conj (u y)) ∨
        ∃ v : A → ℂ, action P v = v ∧ ip v v = 1 ∧ (∀ x, ‖v x‖ ≤ C) ∧ ip u v = 0) := by
  classical
  let S := spectral P C hP.herm hC
  have he : ∃ i, S.a i = 1 := by
    by_contra! hh
    have hz (i : A) : S.a i = 0 := (S.eigen_proj hP i).resolve_right (hh i)
    apply hn
    funext x y
    rw [S.expand]
    simp [hz]
  have hfix (i : A) (hi : S.a i = 1) : action P (S.e i) = S.e i := by
    funext x
    rw [S.eigen, hi, Complex.ofReal_one, one_mul]
  have hu (i : A) : ip (S.e i) (S.e i) = 1 := by simp [S.orth]
  have hbd (i : A) (hi : S.a i = 1) (x : A) : ‖S.e i x‖ ≤ C := by
    simpa only [hi, Complex.ofReal_one, one_mul] using S.bound i x
  obtain ⟨i, hi⟩ := he
  refine ⟨S.e i, hfix i hi, hu i, hbd i hi, ?_⟩
  by_cases hj : ∃ j, i ≠ j ∧ S.a j = 1
  · obtain ⟨j, hij, hj⟩ := hj
    exact Or.inr ⟨S.e j, hfix j hj, hu j, hbd j hj, by simp [S.orth, hij]⟩
  · left
    funext x y
    rw [S.expand, sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      have hz := (S.eigen_proj hP j).resolve_right (fun h => hj ⟨j, Ne.symm hji, h⟩)
      simp [hz]
    · simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.finite_comp_assoc (P K Q : A → A → ℂ) :
    comp (comp P K) Q = comp P (comp K Q) := by
  funext x z
  simp only [comp, Finset.mul_expect, Finset.expect_mul, mul_assoc]
  rw [expect_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.finite_comp_action (P K : A → A → ℂ) (v : A → ℂ) :
    action (comp P K) v = action P (action K v) := by
  funext x
  simp only [comp, action, Finset.mul_expect, Finset.expect_mul, mul_assoc]
  rw [expect_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Proj.ip_move (hP : Proj P) (u v : A → ℂ) :
    ip u (action P v) = ip (action P u) v := by
  unfold action ip
  simp only [Finset.mul_expect]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast,
    map_mul, ← hP.herm, div_mul_eq_mul_div, sum_mul]
  congr 1
  apply sum_congr rfl
  intro y _
  ring

variable [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Proj.sandwich_comp (hP : Proj P) (g : A → ℂ) (t : A) :
    let K := comp P (fun x y => g x * P (x + t) y)
    comp P K = K ∧ comp K P = K := by
  dsimp only
  constructor
  · rw [← finite_comp_assoc, hP.sq]
  · rw [finite_comp_assoc]
    congr 1
    funext x z
    calc
      _ = g x * comp P P (x + t) z := by
        simp only [comp, Finset.mul_expect, mul_assoc]
      _ = _ := by rw [hP.sq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Proj.sandwich_ip (hP : Proj P) (g : A → ℂ) (t : A)
    (hu : action P u = u) (hv : action P v = v) :
    ip u (action (comp P (fun x y => g x * P (x + t) y)) v) =
      𝔼 x, conj (u x) * v (x + t) * g x := by
  rw [finite_comp_action, hP.ip_move, hu, ip]
  apply expect_congr rfl
  intro x _
  have hh : action (fun x y => g x * P (x + t) y) v x = g x * v (x + t) := by
    conv_rhs => rhs; rw [← hv]
    simp only [action, Finset.mul_expect, mul_assoc]
  rw [hh]
  ring
end
end

              
section
open Filter Finset Topology E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {G : ℕ → Type} [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
  {w : E396Window} {d : ℕ} {P : Ker G} {f u v : Arr G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.gowK {A : Type} [Fintype A] [AddCommGroup A] (d : ℕ) (g : A → ℂ) (x y : A) :=
  Dual d (fun S z => E396Rank.sign S.card (conj (g z) * g (z+(y-x)))) x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.gowK_ip {A : Type} [Fintype A] [AddCommGroup A] (d : ℕ) (g : A → ℂ) :
    ip g (action (gowK d g) g) = gowers (d+1) g := by
  rw [gowers_succ]
  simp_rw [cs_gowers_dual]
  rw [expect_comm]
  unfold ip
  apply expect_congr rfl
  intro x _
  rw [action,mul_expect]
  apply Eq.symm
  apply Fintype.expect_equiv (Equiv.addLeft x)
  intro t
  simp only [Equiv.coe_addLeft,gowK,add_sub_cancel_left]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.good_gowK (d : ℕ) (hf : Bdd f) :
    Good w d (fun X => gowK d (f X)) := by
  constructor
  · obtain ⟨C,hC⟩ := hf
    let T := univ.erase (∅ : Finset (Fin d))
    have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
    refine ⟨∏ _S ∈ T, C*C,fun X x y => ?_⟩
    unfold gowK Dual
    refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun t _ => ?_)
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
    intro S _
    rw [cs_sign_norm,norm_mul,Complex.norm_conj]
    exact mul_le_mul (hC X _) (hC X _) (norm_nonneg _) hc
  · intro t
    have H := Lower.dual (w:=w) (d:=d)
      (fun S X x => E396Rank.sign S.card (conj (f X x) * f X (x+t X)))
      (fun S => cs_bdd_sign (cs_bdd_mul (cs_bdd_conj hf) (cs_bdd_shift hf t)) _)
    simpa only [gowK, add_sub_cancel_left] using! H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.MinProj.pair (hP : MinProj w d f P)
    (huv : ∀ᶠ X in w.base, action (P X) (u X)=u X ∧ action (P X) (v X)=v X ∧
      ip (u X) (u X)=1 ∧ ip (v X) (v X)=1 ∧ ip (u X) (v X)=0)
    {g : Arr G} (hg : Lower w d g) (t : ∀ X, G X) :
    Tendsto (fun X => 𝔼 x, conj (u X x) * v X (x+t X) * g X x) w.base (𝓝 0) ∧
    Tendsto (fun X => 𝔼 x, (conj (u X x)*u X (x+t X)-conj (v X x)*v X (x+t X)) * g X x)
      w.base (𝓝 0) := by
  let K : Ker G := fun X => comp (P X) (fun x y => g X x * P X (x+t X) y)
  have hk : Good w d K := hP.1.1.sandwich hP.1.1 (closed _ _ _) hg t
  have hr (j : ℕ) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ X in w.base, RayBound (P X) (hermPart (K X) j) ε := by
    refine hP.ray (hk.herm j) (fun X => hermPart_herm _ _) ?_ he
    filter_upwards [hP.1.2.1] with X p
    have h := p.sandwich_comp (g X) (t X)
    exact p.comp_hermPart h.1 h.2 j
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hP.1.2.1,huv,hr 0 (half_pos he),hr 1 (half_pos he)] with X p a h0 h1
    obtain ⟨hu,hv,huu,hvv,huv⟩ := a
    rw [dist_zero_right,← p.sandwich_ip _ _ hu hv]
    exact (hermPart_cross h0 h1 hu hv huu hvv huv).trans_lt (half_lt_self he)
  · rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hP.1.2.1,huv,hr 0 (half_pos he),hr 1 (half_pos he)] with X p a h0 h1
    obtain ⟨hu,hv,huu,hvv,_⟩ := a
    simp only [dist_zero_right,sub_mul,expect_sub_distrib]
    rw [← p.sandwich_ip _ _ hu hu,← p.sandwich_ip _ _ hv hv]
    exact (hermPart_diag h0 h1 hu hv huu hvv).trans_lt (half_lt_self he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.MinProj.noPair (hP : MinProj w d f P) (hd : 1 ≤ d)
    (hu : Bdd u) (hv : Bdd v)
    (huv : ∀ᶠ X in w.base, action (P X) (u X)=u X ∧ action (P X) (v X)=v X ∧
      ip (u X) (u X)=1 ∧ ip (v X) (v X)=1 ∧ ip (u X) (v X)=0) : False := by
  apply positive_of_good hd hu hP.1.1 (huv.mono fun _ h => ⟨h.1,h.2.2.1⟩)
  apply gowers_cross hd hu hv
  · intro t
    apply cs_null_of_dual (cs_bdd_mul (cs_bdd_conj hu) (cs_bdd_shift hv t))
    intro g hg
    exact (hP.pair huv (Lower.dual g hg) t).1
  · intro t
    have hu' := cs_bdd_mul (cs_bdd_conj hu) (cs_bdd_shift hu t)
    have hv' := cs_bdd_mul (cs_bdd_conj hv) (cs_bdd_shift hv t)
    obtain ⟨C,hC⟩ := hu'
    obtain ⟨B,hB⟩ := hv'
    refine cs_null_of_dual ⟨C+B,fun X x => (norm_sub_le _ _).trans
      (add_le_add (hC X x) (hB X x))⟩ ?_
    intro g hg
    exact (hP.pair huv (Lower.dual g hg) t).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.MinProj.rank_one (hP : MinProj w d f P) (hd : 1 ≤ d) :
    ∃ u : Arr G, Bdd u ∧ ∀ᶠ X in w.base, P X = fun x y => u X x * conj (u X y) := by
  classical
  obtain ⟨C,hC⟩ := hP.1.1.1
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 0 0)
  have ex (X : ℕ) : ∃ u v : G X → ℂ, (∀ x, ‖u x‖ ≤ C) ∧ (∀ x, ‖v x‖ ≤ C) ∧
      (Proj (P X) → P X ≠ 0 → P X = (fun x y => u x * conj (u y)) ∨
        (action (P X) u=u ∧ action (P X) v=v ∧ ip u u=1 ∧ ip v v=1 ∧ ip u v=0)) := by
    by_cases h : Proj (P X) ∧ P X ≠ 0
    · obtain ⟨u,hu,hu',hb,hh|⟨v,hv,hv',hb',he⟩⟩ := h.1.basis (hC X) h.2
      · exact ⟨u,u,hb,hb,fun _ _ => Or.inl hh⟩
      · exact ⟨u,v,hb,hb',fun _ _ => Or.inr ⟨hu,hv,hu',hv',he⟩⟩
    · exact ⟨0,0,fun _ => by simpa using hc,fun _ => by simpa using hc,
        fun hp hn => (h ⟨hp,hn⟩).elim⟩
  choose u v hu hv hh using ex
  have h := (hP.1.2.1.and hP.1.ne).mono fun X h => hh X h.1 h.2
  exact ⟨u,⟨_,hu⟩,(Ultrafilter.eventually_or.mp h).resolve_right
    (hP.noPair hd ⟨_,hu⟩ ⟨_,hv⟩)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.weak_extraction (hd : 1 ≤ d) (hf : Bdd f)
    (hn : ¬Tendsto (fun X => gowers (d+1) (f X)) w.base (𝓝 0)) :
    ∃ u : Arr G, Bdd u ∧ (¬Tendsto (fun X => ip (u X) (f X)) w.base (𝓝 0)) ∧
      Good w d (fun X x y => u X x * conj (u X y)) := by
  obtain ⟨P,hP⟩ := detect_of_good (w:=w) (good_gowK d hf) hf
    (by simpa only [gowK_ip] using hn)
  obtain ⟨u,hu,hu'⟩ := hP.rank_one hd
  refine ⟨u,hu,?_,?_⟩
  · intro hn'
    apply hP.1.2.2
    have hl := (cs_conj_zero hn').mul hn'
    rw [zero_mul] at hl
    apply hl.congr'
    filter_upwards [hu'] with X hX
    rw [hX, ← spectral_ip_symm]
    simp only [ip,action,expect_mul,mul_expect]
    rw [expect_comm]
    apply expect_congr rfl
    intro x _
    apply expect_congr rfl
    intro y _
    ring
  · obtain ⟨C,hC⟩ := hu
    have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
    refine Good.uniform ⟨C*C,fun X x y => by
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul (hC X x) (hC X y) (norm_nonneg _) hc⟩ ?_
    intro ε he
    refine ⟨P,hP.1.1,?_⟩
    filter_upwards [hu'] with X hX x y
    simpa [hX] using he.le
end
end

                
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.deficit (z : ℂ) := 1 - ‖z‖^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.grow (z w : ℂ) :=
  z + (((1:ℂ)/4) * (1 - z * conj z)) * (z+w)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.deficit_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ deficit z := by
  unfold deficit
  nlinarith [norm_nonneg z]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.grow_eq (z w : ℂ) :
    grow z w = z + (↑(deficit z / 4) : ℂ) * (z+w) := by
  simp only [grow, deficit, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.grow_move {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖grow z w - z‖ ≤ deficit z / 2 := by
  have hd := deficit_nonneg hz
  rw [grow_eq, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ deficit z / 4)]
  have h := (norm_add_le z w).trans (add_le_add hz hw)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ deficit z / 4)).trans (by linarith)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.grow_norm {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖grow z w‖ ≤ 1 := by
  have h := (norm_sub_norm_le (grow z w) z).trans (grow_move hz hw)
  unfold deficit at h
  nlinarith [sq_nonneg (1 - ‖z‖)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.grow_avg {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (deficit (grow z w) + deficit (grow z (-w))) / 2 ≤
      deficit z * (1 - ‖w‖^2 / 16) := by
  let r := deficit z / 4
  have hr : 0 ≤ r := div_nonneg (deficit_nonneg hz) (by norm_num)
  let a := (↑(1+r) : ℂ)*z
  let b := (↑r : ℂ)*w
  have e₁ : grow z w = a+b := by rw [grow_eq]; simp [a,b,r]; ring
  have e₂ : grow z (-w) = a+(-b) := by rw [grow_eq]; simp [a,b,r]; ring
  have hp : ‖a+b‖^2 + ‖a+(-b)‖^2 = 2 * (‖a‖^2 + ‖b‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_neg,
      map_neg, mul_neg, Complex.neg_re]
    ring
  have ea : ‖a‖ = (1+r)*‖z‖ := by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 1+r by positivity)]
  have eb : ‖b‖ = r*‖w‖ := by
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [e₁,e₂]
  rw [ea,eb] at hp
  have h : ‖z‖^2 + deficit z * ‖w‖^2 / 16 ≤ ((1+r)*‖z‖)^2 + (r*‖w‖)^2 := by
    have e : ((1+r)*‖z‖)^2 + (r*‖w‖)^2 - (‖z‖^2 + deficit z * ‖w‖^2 / 16) =
        (8 - ‖w‖^2) * r * ‖z‖^2 / 4 + r^2 * ‖z‖^2 := by
      unfold r deficit
      ring
    have h₀ : 0 ≤ 8 - ‖w‖^2 := by nlinarith [norm_nonneg w]
    rw [← sub_nonneg, e]
    positivity
  unfold deficit at h ⊢
  linarith

variable {A : Type} [Fintype A] [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.grow_step (z u : A → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ∃ (t : A) (a : ℂ), ‖a‖ = 1 ∧ (𝔼 x, deficit (grow (z x) (a * u (x+t)))) ≤
      (𝔼 x, deficit (z x)) * (1 - (𝔼 x, ‖u x‖^2) / 16) := by
  let p (x t : A) := deficit (grow (z x) (u (x+t)))
  let q (x t : A) := deficit (grow (z x) (-u (x+t)))
  let b := (𝔼 x, deficit (z x)) * (1 - (𝔼 x, ‖u x‖^2) / 16)
  have he (x : A) : (𝔼 t, ‖u (x+t)‖^2) = 𝔼 t, ‖u t‖^2 :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  have h : (𝔼 t, 𝔼 x, (p x t + q x t) / 2) ≤ b := by
    rw [expect_comm]
    unfold b
    rw [expect_mul]
    apply expect_le_expect
    intro x _
    refine (expect_le_expect (fun t _ => grow_avg (hz x) (hu (x+t)))).trans ?_
    rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, ← expect_div, he]
  obtain ⟨t,_,ht⟩ := exists_le_of_expect_le univ_nonempty h
  rw [← expect_div,expect_add_distrib] at ht
  by_cases ha : (𝔼 x, p x t) ≤ b
  · exact ⟨t,1,norm_one,by simpa only [one_mul] using ha⟩
  · have hb : (𝔼 x, q x t) ≤ b := by linarith
    exact ⟨t,-1,by simp,by simpa only [neg_one_mul] using hb⟩
end
end

                
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {w : E396Window} {d : ℕ} {G : ℕ → Type}
  [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] {f g h u z : Arr G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.add (hf : Lower w d f) (hg : Lower w d g) :
    Lower w d (G:=G) (fun X x => f X x + g X x) := by
  obtain ⟨C,hC⟩ := hf.1
  obtain ⟨D,hD⟩ := hg.1
  refine ⟨⟨C+D, fun X x => (norm_add_le _ _).trans (add_le_add (hC X x) (hD X x))⟩,?_⟩
  intro a ha ha'
  simpa only [ip, mul_add, expect_add_distrib, add_zero] using
    (hf.2 a ha ha').add (hg.2 a ha ha')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.sub (hf : Lower w d f) (hg : Lower w d g) :
    Lower w d (G:=G) (fun X x => f X x - g X x) := by
  obtain ⟨C,hC⟩ := hf.1
  obtain ⟨D,hD⟩ := hg.1
  refine ⟨⟨C+D, fun X x => (norm_sub_le _ _).trans (add_le_add (hC X x) (hD X x))⟩,?_⟩
  intro a ha ha'
  simpa only [ip, mul_sub, expect_sub_distrib, sub_zero] using
    (hf.2 a ha ha').sub (hg.2 a ha ha')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.cseq (w : E396Window) (d : ℕ) {C : ℝ} (a : ℕ → ℂ) (ha : ∀ X, ‖a X‖ ≤ C) :
    Lower w d (G:=G) (fun X _ => a X) := by
  refine ⟨⟨C, fun X _ => ha X⟩,?_⟩
  intro g hg hg'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have H := (((Lower.one w d).2 g hg hg').norm.mul_const C)
  simp only [ip, mul_one, norm_zero, zero_mul] at H
  refine squeeze_zero (fun _ => norm_nonneg _) (fun X => ?_) H
  rw [ip, ← expect_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (ha X) (norm_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.const (w : E396Window) (d : ℕ) (a : ℂ) :
    Lower w d (G:=G) (fun _ _ => a) :=
  Lower.cseq w d (C:=‖a‖) (fun _ => a) (fun _ => le_rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.smul (hf : Lower w d f) (a : ℂ) :
    Lower w d (G:=G) (fun X x => a * f X x) :=
  (Lower.const w d a).mul hf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.mean_close (hf : Bdd f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : Arr G, Lower w d g ∧
      ∀ᶠ X in w.base, (𝔼 x, ‖f X x - g X x‖) ≤ ε) : Lower w d f := by
  refine ⟨hf, ?_⟩
  intro a ha ha'
  obtain ⟨C,hC⟩ := ha
  have hc : 0 < C+1 := by linarith [norm_nonneg (a 0 0), hC 0 0]
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨g,hg,hnear⟩ := h (ε/2/(C+1)) (by positivity)
  have hl := Metric.tendsto_nhds.mp (hg.2 a ⟨C,hC⟩ ha') _ (half_pos he)
  filter_upwards [hnear, hl] with X hn hx
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ hx).trans_eq (add_halves ε))
  rw [dist_eq_norm, ip, ip, ← expect_sub_distrib]
  refine (cs_norm_expect _).trans ?_
  calc
    _ ≤ (𝔼 x, ‖f X x - g X x‖) * (C+1) := by
      rw [expect_mul]
      apply expect_le_expect
      intro x _
      rw [← mul_sub, norm_mul, Complex.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_left ((hC X x).trans (by linarith)) (norm_nonneg _)
    _ ≤ _ := (le_div_iff₀ hc).mp hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Compat (w : E396Window) (d : ℕ) (f g : Arr G) : Prop :=
  ∀ t : ∀ X, G X, Lower w d (G:=G) (fun X x => f X x * conj (g X (x+t X)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Compat.symm (h : Compat w d f g) : Compat w d g f := by
  intro t
  simpa only [add_neg_cancel_right, map_mul, starRingEnd_self_apply, mul_comm] using
    ((h (fun X => -t X)).shift t).star

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Compat.shift (h : Compat w d f g) (r : ∀ X, G X) :
    Compat w d (G:=G) (fun X x => f X (x+r X)) g := by
  intro t
  simpa only [add_assoc,add_sub_cancel] using (h (fun X => t X - r X)).shift r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Compat.add (hf : Compat w d f h) (hg : Compat w d g h) :
    Compat w d (G:=G) (fun X x => f X x + g X x) h := by
  intro t
  simpa only [add_mul] using (hf t).add (hg t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Compat.scale (hf : Compat w d f h) (hg : Lower w d g) :
    Compat w d (G:=G) (fun X x => g X x * f X x) h := by
  intro t
  simpa only [Pi.mul_apply,mul_assoc] using! hg.mul (hf t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Compat.diag (hf : Compat w d f g) :
    Lower w d (G:=G) (fun X x => f X x * conj (g X x)) := by
  simpa only [add_zero] using hf (fun _ => 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Compat.grow (hz : Compat w d z h) (hg : Compat w d g h)
    (hzz : Compat w d z z) :
    Compat w d (G:=G) (fun X x => E396Rank.grow (z X x) (g X x)) h :=
  hz.add ((hz.add hg).scale (((Lower.one w d).sub hzz.diag).smul (1/4)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Rank.Seed (w : E396Window) (d : ℕ) (u z : Arr G) : Prop where
  bound : ∀ X x, ‖z X x‖ ≤ 1
  self : Compat w d z z
  cross : Compat w d z u

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Seed.step (hz : Seed w d u z) (hu : Seed w d u u) :
    ∃ z' : Arr G, Seed w d u z' ∧
      (∀ X x, ‖z' X x - z X x‖ ≤ deficit (z X x) / 2) ∧
      ∀ X, (𝔼 x, deficit (z' X x)) ≤
        (𝔼 x, deficit (z X x)) * (1 - (𝔼 x, ‖u X x‖^2) / 16) := by
  choose t a ha hstep using fun X => grow_step (z X) (u X) (hz.bound X) (hu.bound X)
  let v : Arr G := fun X x => a X * u X (x+t X)
  let y : Arr G := fun X x => grow (z X x) (v X x)
  have hv : ∀ X x, ‖v X x‖ ≤ 1 := by
    intro X x
    simp only [v, norm_mul, ha, one_mul]
    exact hu.bound X _
  have hscale : Lower w d (G:=G) (fun X _ => a X) :=
    Lower.cseq w d (C:=1) a (fun X => (ha X).le)
  have hvu : Compat w d v u := (hu.self.shift t).scale hscale
  have hvz : Compat w d v z := (hz.cross.symm.shift t).scale hscale
  have hvv : Compat w d v v := (hvu.symm.shift t).scale hscale
  have hyz : Compat w d y z := hz.self.grow hvz hz.self
  have hyv : Compat w d y v := hvz.symm.grow hvv hz.self
  exact ⟨y, ⟨fun X x => grow_norm (hz.bound X x) (hv X x), hyz.symm.grow hyv.symm hz.self,
    hz.cross.grow hvu hz.self⟩, fun X x => grow_move (hz.bound X x) (hv X x), hstep⟩
end
end

              
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.unit_close (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ p : ℂ, ‖p‖ = 1 ∧ ‖p - z‖ ≤ deficit z := by
  by_cases he : z = 0
  · exact ⟨1, norm_one, by simp [he,deficit]⟩
  let p := z / (↑‖z‖ : ℂ)
  have hn := norm_pos_iff.mpr he
  have hp : ‖p‖ = 1 := by
    rw [show p = z / (↑‖z‖ : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hn, div_self hn.ne']
  have he' : p - z = p * (↑(1-‖z‖) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one]
    rw [show p * (↑‖z‖ : ℂ) = z from div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
  refine ⟨p,hp,?_⟩
  rw [he', norm_mul, hp, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hz)]
  unfold deficit
  nlinarith

section
variable {w : E396Window} {d : ℕ} {G : ℕ → Type}
  [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] {u : Arr G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Seed.tower (hu : Seed w d u u) :
    ∃ z : ℕ → Arr G, (∀ n, Seed w d u (z n)) ∧
      (∀ n X x, ‖z (n+1) X x - z n X x‖ ≤ deficit (z n X x) / 2) ∧
      ∀ n X, (𝔼 x, deficit (z (n+1) X x)) ≤
        (𝔼 x, deficit (z n X x)) * (1 - (𝔼 x, ‖u X x‖^2) / 16) := by
  let S := {v : Arr G // Seed w d u v}
  let next (v : S) : S := ⟨(v.property.step hu).choose, (v.property.step hu).choose_spec.1⟩
  let z : ℕ → S := Nat.rec (motive:=fun _ => S) ⟨u,hu⟩ (fun _ v => next v)
  exact ⟨fun n => (z n).val, fun n => (z n).property,
    fun n => ((z n).property.step hu).choose_spec.2.1,
    fun n => ((z n).property.step hu).choose_spec.2.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Seed.phase_limit {p : Arr G} (hp : Phase p) (hu : ∀ X x, ‖u X x‖ ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : Arr G, Seed w d u z ∧
      ∀ᶠ X in w.base, (𝔼 x, ‖p X x - z X x‖) ≤ ε) : Seed w d u p := by
  have h₀ : ∀ X x, ‖p X x‖ ≤ 1 := fun X x => (hp X x).le
  unfold Phase at hp
  refine ⟨h₀, ?_, ?_⟩
  · intro t
    apply Lower.mean_close
    · exact ⟨1,fun X x => by simp [hp]⟩
    intro ε he
    obtain ⟨z,hz,hnear⟩ := h (ε/2) (half_pos he)
    refine ⟨_, hz.self t, ?_⟩
    filter_upwards [hnear] with X hn
    have e : (𝔼 x, ‖p X (x+t X) - z X (x+t X)‖) = 𝔼 x, ‖p X x - z X x‖ :=
      Fintype.expect_equiv (Equiv.addRight (t X)) _ _ (fun _ => rfl)
    calc
      _ ≤ 𝔼 x, (‖p X x - z X x‖ + ‖p X (x+t X) - z X (x+t X)‖) := by
        apply expect_le_expect
        intro x _
        have eq : p X x * conj (p X (x+t X)) - z X x * conj (z X (x+t X)) =
            (p X x - z X x) * conj (p X (x+t X)) +
            z X x * conj (p X (x+t X) - z X (x+t X)) := by rw [map_sub]; ring
        rw [eq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hp, mul_one]
        exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (hz.bound X x))
      _ ≤ ε := by rw [expect_add_distrib, e]; linarith
  · intro t
    apply Lower.mean_close
    · refine ⟨1,fun X x => ?_⟩
      rw [norm_mul, Complex.norm_conj, hp, one_mul]
      exact hu X _
    intro ε he
    obtain ⟨z,hz,hnear⟩ := h ε he
    refine ⟨_, hz.cross t, ?_⟩
    filter_upwards [hnear] with X hn
    refine le_trans ?_ hn
    apply expect_le_expect
    intro x _
    rw [← sub_mul,norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu X _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Seed.phase (hu : Seed w d u u) {c : ℝ} (hc : 0 < c)
    (hlarge : ∀ᶠ X in w.base, c ≤ 𝔼 x, ‖u X x‖^2) :
    ∃ p : Arr G, Phase p ∧ Seed w d u p := by
  obtain ⟨z,hz,hm,hs⟩ := hu.tower
  choose p hp hnear using fun X x => unit_close (z X X x) ((hz X).bound X x)
  refine ⟨p,hp,Seed.phase_limit hp hu.bound ?_⟩
  let r := 1 - c / 16
  have hc' : c ≤ 1 := by
    obtain ⟨X,hX⟩ := hlarge.exists
    exact hX.trans (expect_le univ_nonempty (fun x _ => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hu.bound X x) 2))
  have hr : 0 ≤ r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  intro ε he
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually
    (gt_mem_nhds (mul_pos he (sub_pos.mpr hr')))).exists
  refine ⟨z n,hz n,?_⟩
  filter_upwards [hlarge, w.cofinal (eventually_ge_atTop n)] with X hX hnX
  let D (j : ℕ) := 𝔼 x, deficit (z j X x)
  have hd : ∀ j, 0 ≤ D j :=
    fun j => expect_nonneg (fun x _ => deficit_nonneg ((hz j).bound X x))
  have hd' : ∀ j, D (j+1) ≤ D j * r := by
    intro j
    exact (hs j X).trans (mul_le_mul_of_nonneg_left (by unfold r; linarith) (hd j))
  have hpow : ∀ j, D j ≤ r^j := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero]
      exact expect_le univ_nonempty (fun x _ => sub_le_self _ (sq_nonneg _))
    | succ j ih =>
      rw [pow_succ]
      exact (hd' j).trans (mul_le_mul_of_nonneg_right ih hr)
  have htail : ∀ j, n ≤ j →
      (𝔼 x, ‖z j X x - z n X x‖) * (1-r) + D j ≤ D n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have em : (𝔼 x, ‖z (j+1) X x - z n X x‖) ≤
          D j + 𝔼 x, ‖z j X x - z n X x‖ := by
        unfold D
        rw [← expect_add_distrib]
        apply expect_le_expect
        intro x _
        refine (norm_sub_le_norm_sub_add_norm_sub _ (z j X x) _).trans (add_le_add ?_ le_rfl)
        exact (hm j X x).trans (half_le_self (deficit_nonneg ((hz j).bound X x)))
      have et := mul_le_mul_of_nonneg_right em (sub_nonneg.mpr hr'.le)
      linarith [hd' j]
  have en : (𝔼 x, ‖p X x - z n X x‖) ≤ D X + 𝔼 x, ‖z X X x - z n X x‖ := by
    unfold D
    rw [← expect_add_distrib]
    apply expect_le_expect
    intro x _
    exact (norm_sub_le_norm_sub_add_norm_sub _ (z X X x) _).trans (add_le_add (hnear X x) le_rfl)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hr')
  have et := mul_le_mul_of_nonneg_right en (sub_nonneg.mpr hr'.le)
  linarith [htail X hnX, mul_nonneg (hd X) hr, hpow n]
end
end
end

                
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {w : E396Window} {d : ℕ} {G : ℕ → Type}
  [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] {f g h u v p : Arr G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.realPart (hf : Lower w d f) :
    Lower w d (G:=G) (fun X x => ((f X x).re : ℂ)) := by
  have H := (hf.add hf.star).smul (1/2)
  have e : ∀ z : ℂ, 1/2 * (z + conj z) = (z.re : ℂ) := by
    intro z
    rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  simpa only [e] using H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.imagPart (hf : Lower w d f) :
    Lower w d (G:=G) (fun X x => ((f X x).im : ℂ)) := by
  have H := (hf.smul (-Complex.I)).realPart
  simpa using H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.powNat (hf : Lower w d f) (n : ℕ) :
    Lower w d (G:=G) (fun X x => f X x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Lower.one w d
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.polynomial {a : ∀ X, G X → ℝ}
    (ha : Lower w d (G:=G) (fun X x => (a X x : ℂ))) (p : Polynomial ℝ) :
    Lower w d (G:=G) (fun X x => Complex.ofReal (p.eval (a X x))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,Complex.ofReal_add]
    exact hp.add hq
  | monomial n r =>
    simp only [Polynomial.eval_monomial,Complex.ofReal_mul,Complex.ofReal_pow]
    exact (ha.powNat n).smul r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.completeReal {a : ∀ X, G X → ℝ}
    (ha : Lower w d (G:=G) (fun X x => (a X x : ℂ))) (hb : ∀ X x, |a X x| ≤ 1) :
    Lower w d (G:=G) (fun X x => (Real.sqrt (1 - a X x ^ 2) : ℂ)) := by
  apply Lower.mean_close
  · refine ⟨1,fun X x => ?_⟩
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  intro ε he
  let k := fun t : ℝ => Real.sqrt (1 - t^2)
  have hk : Continuous k := by unfold k; fun_prop
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 k hk.continuousOn ε he
  refine ⟨_,ha.polynomial q,Eventually.of_forall fun X => expect_le univ_nonempty ?_⟩
  intro x _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact (hq _ (abs_le.mp (hb X x))).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Hidden (w : E396Window) (f g : Arr G) : Prop :=
  Tendsto (fun X => ip (g X) (f X)) w.base (𝓝 0)

omit [∀ X, AddCommGroup (G X)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Hidden.add (hg : Hidden w f g) (hh : Hidden w f h) :
    Hidden w f (fun X x => g X x + h X x) := by
  unfold Hidden at *
  simpa only [ip,map_add,add_mul,expect_add_distrib,zero_add] using hg.add hh

omit [∀ X, AddCommGroup (G X)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Hidden.smul (hg : Hidden w f g) (c : ℂ) :
    Hidden w f (fun X x => c * g X x) := by
  unfold Hidden at *
  simpa only [ip, map_mul, mul_assoc, mul_expect, mul_zero] using hg.const_mul (conj c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.hidden_phase (hn : ¬ Extraction w d f) (hp : Phase p) (hpc : Compat w d p p)
    (hv : Phase v) (hvl : Lower w d v) : Hidden w f (fun X x => v X x * p X x) := by
  by_contra ht
  exact hn ⟨_,fun X x => by rw [norm_mul, hv X x, hp X x, one_mul], ht,
    (hpc.scale hvl).symm.scale hvl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.hidden_real (hn : ¬ Extraction w d f) (hp : Phase p) (hpc : Compat w d p p)
    {a : ∀ X, G X → ℝ} (ha : Lower w d (G:=G) (fun X x => (a X x : ℂ)))
    (hb : ∀ X x, |a X x| ≤ 1) :
    Hidden w f (fun X x => (a X x : ℂ) * p X x) := by
  let v : Arr G := fun X x => (a X x : ℂ) + Complex.I * (Real.sqrt (1 - a X x ^ 2) : ℂ)
  have hv : Phase v := by
    intro X x
    have e : 0 ≤ 1 - a X x ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hb X x) 2
      rw [sq_abs] at this
      linarith
    rw [Complex.norm_def,Complex.normSq_apply]
    have he : (v X x).re = a X x := by simp [v]
    have hi : (v X x).im = Real.sqrt (1-a X x^2) := by simp [v]
    rw [he,hi, ← sq, ← sq, Real.sq_sqrt e, add_sub_cancel, Real.sqrt_one]
  have hvl : Lower w d v := ha.add ((ha.completeReal hb).smul Complex.I)
  have hv' : Phase (G:=G) (fun X x => conj (v X x)) :=
    fun X x => by rw [Complex.norm_conj,hv X x]
  have H := ((hidden_phase hn hp hpc hv hvl).add
    (hidden_phase hn hp hpc hv' hvl.star)).smul (1/2)
  have e : ∀ X x, 1/2 * (v X x * p X x + conj (v X x) * p X x) = (a X x : ℂ)* p X x := by
    intro X x
    rw [← add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,
      show (v X x).re = a X x by simp [v]]
    ring
  simpa only [e] using H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.hidden_lower (hn : ¬ Extraction w d f) (hp : Phase p) (hpc : Compat w d p p)
    (hv : Lower w d v) (hb : ∀ X x, ‖v X x‖ ≤ 1) :
    Hidden w f (fun X x => v X x * p X x) := by
  have h₁ := hidden_real hn hp hpc hv.realPart (fun X x => (Complex.abs_re_le_norm _).trans (hb X x))
  have h₂ := hidden_real hn hp hpc hv.imagPart (fun X x => (Complex.abs_im_le_norm _).trans (hb X x))
  have H := h₁.add (h₂.smul Complex.I)
  have e : ∀ z y : ℂ, (z.re : ℂ) * y + Complex.I * ((z.im : ℂ) * y) = z*y := by
    intro z y
    rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im]
  simpa only [e] using H
end
end

               
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {w : E396Window} {d : ℕ} {G : ℕ → Type}
  [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)] {f u : Arr G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.energy_large (hf : Bdd f) (hip : ¬ Hidden w f u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in w.base, c ≤ 𝔼 x, ‖u X x‖^2 := by
  obtain ⟨C,hC⟩ := hf
  have hc : 0 < C+1 := by linarith [norm_nonneg (f 0 0),hC 0 0]
  rw [Hidden,Metric.tendsto_nhds] at hip
  obtain ⟨ε,he⟩ := not_forall.mp hip
  obtain ⟨he,h⟩ := Classical.not_imp.mp he
  refine ⟨ε^2/(C+1)^2, by positivity, ?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr h] with X hX
  rw [dist_zero_right,not_lt] at hX
  rw [div_le_iff₀ (by positivity)]
  have hs := cs_square (fun x => conj (u X x)) (f X)
  rw [← cs_norm_sq] at hs
  simp only [Complex.norm_conj] at hs
  refine (pow_le_pow_left₀ he.le hX 2).trans (hs.trans ?_)
  exact mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((hC X x).trans (by linarith : C ≤ C+1)) 2)
    (expect_nonneg fun _ _ => sq_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.phase_of_seed (hf : Bdd f) (hip : ¬ Hidden w f u)
    (hu : Seed w d u u) : Extraction w d f := by
  obtain ⟨c,hc,hm⟩ := energy_large hf hip
  obtain ⟨p,hp,hpu⟩ := hu.phase hc hm
  by_contra hn
  have hb : ∀ X x, ‖u X x * conj (p X x)‖ ≤ 1 := by
    intro X x
    rw [norm_mul, Complex.norm_conj,hp X x,mul_one]
    exact hu.bound X x
  have H := hidden_lower hn hp hpu.self hpu.cross.symm.diag hb
  apply hip
  unfold Phase at hp
  simpa only [mul_assoc,Complex.conj_mul',hp,Complex.ofReal_one,one_pow,mul_one] using H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.phase_of_rank_one (hf : Bdd f) (hu : Bdd u)
    (hip : ¬ Tendsto (fun X => ip (u X) (f X)) w.base (𝓝 0))
    (hr : Good w d (G:=G) (fun X x y => u X x * conj (u X y))) :
    Extraction w d f := by
  obtain ⟨C,hC⟩ := hu
  have hc : 0 < C+1 := by linarith [norm_nonneg (u 0 0),hC 0 0]
  let a := (↑(C+1) : ℂ)
  have ha : a ≠ 0 := by unfold a; exact_mod_cast hc.ne'
  let v : Arr G := fun X x => a⁻¹ * u X x
  have hv : ∀ X x, ‖v X x‖ ≤ 1 := by
    intro X x
    simp only [v,a,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact (inv_mul_le_iff₀ hc).mpr (by linarith [hC X x])
  have huv : Compat w d u u := hr.2
  have hvv : Compat w d v v :=
    ((huv.scale (Lower.const w d a⁻¹)).symm.scale (Lower.const w d a⁻¹))
  refine phase_of_seed hf ?_ (show Seed w d v v from ⟨hv,hvv,hvv⟩)
  intro h
  apply hip
  have H := h.smul a
  simpa only [Hidden,v,← mul_assoc,mul_inv_cancel₀ ha,one_mul] using H
end
end

                 
section
open Filter Finset Topology E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {G : ℕ → Type} [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
  {w : E396Window} {d : ℕ} {f : Arr G}

                                                                             
                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.extract (hd : 1 ≤ d) (hf : Bdd f)
    (hn : ¬Tendsto (fun X => gowers (d+1) (f X)) w.base (𝓝 0)) :
    Extraction w d f := by
  obtain ⟨u,hu,hip,hr⟩ := weak_extraction hd hf hn
  exact phase_of_rank_one hf hu hip hr
end
end

                
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {A : Type} [AddCommGroup A] {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.absSign (n : ℕ) (u : ℂ) : ‖E396Rank.sign n u‖ = ‖u‖ := by
  unfold E396Rank.sign
  split <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.addSign (n : ℕ) (u : ℂ) :
    E396Rank.sign (n+1) u = conj (E396Rank.sign n u) := by
  unfold E396Rank.sign
  simp only [Nat.even_add_one]
  by_cases hn : Even n <;> simp [hn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.mulSign (n : ℕ) (u v : ℂ) :
    E396Rank.sign n (u * v) = E396Rank.sign n u * E396Rank.sign n v := by
  unfold E396Rank.sign
  split <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.conjSign (n : ℕ) (u : ℂ) :
    E396Rank.sign n (conj u) = conj (E396Rank.sign n u) := by
  unfold E396Rank.sign
  split <;> rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.unitCancel {u : ℂ} (hu : ‖u‖ = 1) :
    conj u * u = 1 := by rw [Complex.conj_mul',hu]; simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.phaseProd {ι : Type} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i, ‖f i‖ = 1) : ‖∏ i ∈ s, f i‖ = 1 := by
  rw [norm_prod]
  simp [hf]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.absCube {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (x : A) (h : Fin k → A) : ‖cube k f x h‖ = 1 := by
  exact E396Anchor.phaseProd _ _ (fun S => by rw [E396Anchor.absSign, hf])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.face (f : A → ℂ) (z : A) (h : Fin k → A) (i : Fin k) :=
  ∏ S : Finset (Fin k) with i ∉ S, E396Rank.sign S.card (f (corner z h S))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.absFace {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (x : A) (h : Fin k → A) (i : Fin k) : ‖E396Anchor.face f x h i‖ = 1 := by
  exact E396Anchor.phaseProd _ _ (fun S => by rw [E396Anchor.absSign, hf])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.faceUpdate (f : A → ℂ) (z : A) (h : Fin k → A)
    (i : Fin k) (v : A) :
    E396Anchor.face f z (update h i v) i = E396Anchor.face f z h i := by
  refine prod_congr rfl fun S hS => ?_
  simp only [corner, sum_update_of_notMem (mem_filter.mp hS).2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.cut (f : A → ℂ) (z : A) (h : Fin k → A) (i : Fin k) :
    cube k f z h = E396Anchor.face f z h i * conj (E396Anchor.face f (z+h i) h i) := by
  unfold cube E396Anchor.face
  rw [← prod_filter_mul_prod_filter_not univ (fun S : Finset (Fin k) => i ∉ S)]
  simp only [not_not, map_prod]
  congr 1
  symm
  refine prod_bij' (fun S _ => insert i S) (fun S _ => S.erase i)
    (fun S _ => by simp) (fun S _ => by simp) ?_ ?_ ?_
  · intro S hS
    exact erase_insert (mem_filter.mp hS).2
  · intro S hS
    exact insert_erase (mem_filter.mp hS).2
  · intro S hS
    have hi := (mem_filter.mp hS).2
    rw [card_insert_of_notMem hi, E396Anchor.addSign]
    simp only [corner, sum_insert hi, add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.glue {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (z : A) (h : Fin k → A) (i : Fin k) (v : A) :
    cube k f z (update h i v) =
      cube k f z h * cube k f (z+h i) (update h i (v-h i)) := by
  rw [E396Anchor.cut _ _ _ i, E396Anchor.cut f z h i,
    E396Anchor.cut _ (z+h i) _ i]
  simp only [update_self, E396Anchor.faceUpdate, add_assoc, add_sub_cancel]
  rw [mul_assoc, ← mul_assoc (conj _), E396Anchor.unitCancel (E396Anchor.absFace hf _ _ _),
    one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.split {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (z : A) (h : Fin k → A) (i : Fin k) (v : A) :
    cube k f z h =
      cube k f z (update h i v) * conj (cube k f (z+h i) (update h i (v-h i))) := by
  rw [E396Anchor.glue hf, mul_assoc, mul_comm _ (conj _),
    E396Anchor.unitCancel (E396Anchor.absCube hf _ _), mul_one]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.prodBound {ι : Type} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hf i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.prodError {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    rw [show (f a * ∏ i ∈ s, f i) - (g a * ∏ i ∈ s, g i) =
      (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (E396Anchor.prodBound _ _ hf)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg a)).trans ih
end
end

                
section
open Filter Finset Topology E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.mean_norm_add {I : Type} [Fintype I] [Nonempty I]
    (u : I → ℂ) (z : ℂ) (h : 𝔼 i, u i = 0) :
    (𝔼 i, ‖z + u i‖^2) = ‖z‖^2 + 𝔼 i, ‖u i‖^2 := by
  have he (v : ℂ) : ‖z+v‖^2 = ‖z‖^2+‖v‖^2+2*(z.re*v.re + z.im*v.im) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have hr : 𝔼 i, (u i).re = 0 := by
    calc
      _ = (𝔼 i, u i).re := by
        simp only [Fintype.expect_eq_sum_div_card,Complex.re_sum,Complex.div_natCast_re]
      _ = 0 := by rw [h]; rfl
  have hi : 𝔼 i, (u i).im = 0 := by
    calc
      _ = (𝔼 i, u i).im := by
        simp only [Fintype.expect_eq_sum_div_card,Complex.im_sum,Complex.div_natCast_im]
      _ = 0 := by rw [h]; rfl
  simp only [he,expect_add_distrib,← mul_expect, Fintype.expect_const,hr,hi,mul_zero,add_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.sample_mean_zero {I A : Type} [Fintype I] [Nonempty I]
    [Fintype A] [Nonempty A] (u : I → A → ℂ) (h : ∀ x, 𝔼 i, u i x = 0)
    (hb : ∀ i x, ‖u i x‖ ≤ 2) (m : ℕ) :
    ∃ b : Fin m → I, (𝔼 x, ‖∑ i, u (b i) x‖^2) ≤ 4*m := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0,by simp⟩
  | succ m ih =>
    obtain ⟨b,hb'⟩ := ih
    let z x := ∑ i, u (b i) x
    have H : (𝔼 i, 𝔼 x, ‖z x + u i x‖^2) ≤ 4*((m+1:ℕ):ℝ) := by
      rw [expect_comm]
      calc
        _ ≤ 𝔼 x, (‖z x‖^2 + 4) := by
          apply expect_le_expect
          intro x _
          rw [mean_norm_add (fun i => u i x) (z x) (h x)]
          refine add_le_add le_rfl (expect_le univ_nonempty fun i _ => ?_)
          exact (pow_le_pow_left₀ (norm_nonneg _) (hb i x) 2).trans (by norm_num)
        _ ≤ _ := by
          rw [expect_add_distrib,Fintype.expect_const]
          dsimp [z]
          push_cast
          linarith
    obtain ⟨i,_,hi⟩ := exists_le_of_expect_le univ_nonempty H
    refine ⟨Fin.cons i b,?_⟩
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_comm, z] using hi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.sample_mean {I A : Type} [Fintype I] [Nonempty I]
    [Fintype A] [Nonempty A] (u : I → A → ℂ) (v : A → ℂ) (h : ∀ x, 𝔼 i, u i x = v x)
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (m : ℕ) (hm : 0 < m) :
    ∃ b : Fin m → I, (𝔼 x, ‖(𝔼 i, u (b i) x) - v x‖^2) ≤ 4/m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨b,hs⟩ := sample_mean_zero (fun i x => u i x - v x) (by
    intro x; rw [expect_sub_distrib,h,Fintype.expect_const,sub_self]) (by
      intro i x
      have hv : ‖v x‖ ≤ 1 := by
        rw [← h]
        exact (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun j _ => hb j x)
      exact (norm_sub_le _ _).trans (by linarith [hb i x])) m
  refine ⟨b,?_⟩
  have he (x : A) : ‖(𝔼 i, u (b i) x) - v x‖^2 =
      ‖∑ i, (u (b i) x - v x)‖^2/(m:ℝ)^2 := by
    have e : (𝔼 _i : Fin m, v x) = v x := Fintype.expect_const _
    conv_lhs => rw [← e]
    rw [← expect_sub_distrib,Fintype.expect_eq_sum_div_card,Fintype.card_fin,norm_div,
      Complex.norm_natCast,div_pow]
  simp_rw [he]
  rw [← Finset.expect_div]
  refine (div_le_div_of_nonneg_right hs (sq_nonneg _)).trans ?_
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  field_simp
  exact le_rfl
section
variable {A : Type} [Fintype A] [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.vertex (k : ℕ) (g : A → ℂ) (b : A × (Fin k → A)) (S : Finset (Fin k)) (x : A) :=
  E396Rank.sign S.card (g x * conj (g (x+corner b.1 b.2 S)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.vertex_mean (k : ℕ) (g : A → ℂ) (x : A) (h : Fin k → A) :
    (𝔼 b : A × (Fin k → A), ∏ S, vertex k g b S (corner x h S)) =
      cube k g x h * conj (gowers k g) := by
  have he (b : A × (Fin k → A)) :
      (∏ S, vertex k g b S (corner x h S)) =
      cube k g x h * conj (cube k g (x+b.1) (h+b.2)) := by
    have hc (S) : corner x h S + corner b.1 b.2 S = corner (x+b.1) (h+b.2) S := by
      simp only [corner,Pi.add_apply,sum_add_distrib]
      abel
    simp only [vertex,E396Anchor.mulSign,hc,E396Anchor.conjSign,prod_mul_distrib,cube,map_prod]
  simp only [he, ← mul_expect, ← cs_conj_expect]
  congr 2
  rw [← Finset.univ_product_univ,Finset.expect_product]
  have hx (a : A) : (𝔼 b, cube k g (x+a) (h+b)) = 𝔼 b, cube k g (x+a) b :=
    Fintype.expect_equiv (Equiv.addLeft h) _ _ fun _ => rfl
  simp_rw [hx]
  exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.vertex_sample (k : ℕ) {g : A → ℂ} (hg : ∀ x, ‖g x‖=1) (m : ℕ) (hm : 0 < m) :
    ∃ b : Fin m → A × (Fin k → A),
      (𝔼 x, 𝔼 h, ‖(𝔼 j, ∏ S, vertex k g (b j) S (corner x h S)) -
        cube k g x h * conj (gowers k g)‖^2) ≤ 4/m := by
  obtain ⟨b,hb⟩ := sample_mean
    (fun b (p : A × (Fin k → A)) => ∏ S, vertex k g b S (corner p.1 p.2 S))
    (fun p => cube k g p.1 p.2 * conj (gowers k g)) (fun p => vertex_mean k g _ _) (by
      intro b p
      refine (E396Anchor.phaseProd _ _ ?_).le
      intro S
      simp only [vertex,E396Anchor.absSign,norm_mul,Complex.norm_conj,hg,mul_one]) m hm
  rw [← Finset.univ_product_univ, Finset.expect_product] at hb
  exact ⟨b,hb⟩
end

variable {G : ℕ → Type} [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
  {w : E396Window} {d : ℕ} {φ : Arr G}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.positive_phase (hd : 1 ≤ d) (hp : Phase φ)
    (h : ∀ t : ∀ X, G X, Lower w d (fun X x => φ X x * conj (φ X (x+t X)))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X in w.base, δ ≤ ‖gowers (d+1) (φ X)‖ := by
  let P : Ker G := fun X x y => φ X x * conj (φ X y)
  have hg : Good w d P := ⟨⟨1,fun X x y => by simp [P,hp X]⟩,h⟩
  have hn := positive_of_good hd (u:=φ) ⟨1,fun X x => (hp X x).le⟩ hg (Eventually.of_forall
    (fun X => by
      have hh (x : G X) := E396Anchor.unitCancel (hp X x)
      constructor
      · funext x
        simp only [action,P,mul_assoc,hh,mul_one,Fintype.expect_const]
      · simp only [ip,hh,Fintype.expect_const]))
  rw [Metric.tendsto_nhds] at hn
  obtain ⟨δ,ht⟩ := not_forall.mp hn
  obtain ⟨hδ,ht⟩ := not_imp.mp ht
  refine ⟨δ,hδ,?_⟩
  simpa only [dist_zero_right,not_lt] using Ultrafilter.eventually_not.mpr ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.vertex_approx (hd : 1 ≤ d) (hp : Phase φ)
    (h : ∀ t : ∀ X, G X, Lower w d (fun X x => φ X x * conj (φ X (x+t X)))) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ → ℂ, (∀ X, ‖c X‖ ≤ C) ∧
      ∀ m : ℕ, 0 < m → ∃ u : Fin m → Finset (Fin (d+1)) → Arr G,
        (∀ j S, Phase (u j S) ∧ Lower w d (u j S)) ∧
        ∀ᶠ X in w.base, (𝔼 x, 𝔼 t, ‖cube (d+1) (φ X) x t -
          c X * (𝔼 j, ∏ S, u j S X (corner x t S))‖^2) ≤ C^2 * (4/m) := by
  obtain ⟨δ,hδ,ht⟩ := positive_phase hd hp h
  let z X := conj (gowers (d+1) (φ X))
  let c X := if δ ≤ ‖z X‖ then (z X)⁻¹ else 0
  have hC : 0 < δ⁻¹ := by positivity
  have hc : ∀ X, ‖c X‖ ≤ δ⁻¹ := by
    intro X
    unfold c
    split
    · rename_i h'
      rw [norm_inv]
      exact (inv_le_inv₀ (hδ.trans_le h') hδ).mpr h'
    · simpa using hC.le
  refine ⟨δ⁻¹,hC,c,hc,fun m hm => ?_⟩
  choose b hb using fun X => vertex_sample (d+1) (hp X) m hm
  let u : Fin m → Finset (Fin (d+1)) → Arr G := fun j S X x =>
    vertex (d+1) (φ X) (b X j) S x
  refine ⟨u,fun j S => ⟨?_,?_⟩,?_⟩
  · intro X x
    simp only [u,vertex,cs_sign_norm,norm_mul,Complex.norm_conj,hp X,mul_one]
  · have H := h fun X => corner (b X j).1 (b X j).2 S
    by_cases hS : Even S.card
    · simpa only [u,vertex,E396Rank.sign,hS,↓reduceIte] using H
    · simpa only [u,vertex,E396Rank.sign,hS,↓reduceIte] using H.star
  filter_upwards [ht] with X hX
  have hz : δ ≤ ‖z X‖ := by simpa [z] using hX
  have he (v b : ℂ) : ‖v-c X*b‖^2 ≤ δ⁻¹^2 * ‖b-v*z X‖^2 := by
    have hz' := norm_pos_iff.mp (hδ.trans_le hz)
    have h' : v-c X*b = c X * (v*z X-b) := by
      rw [show c X = (z X)⁻¹ by simp [c,hz]]
      field_simp
    rw [h',norm_mul,mul_pow,norm_sub_rev (v*z X)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc X) _) (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb X) (sq_nonneg _))
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  rw [mul_expect]
  apply expect_le_expect
  intro t _
  exact he _ _
end
end

                
section
open Filter Finset Topology E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {G : ℕ → Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.unitClip (z : ℂ) : ℂ := z / (max 1 ‖z‖ : ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.unitClip_cont : Continuous unitClip := by
  unfold unitClip
  have hn : Continuous (fun z : ℂ => max 1 ‖z‖) := continuous_const.max continuous_norm
  have hd : Continuous (fun z : ℂ => Complex.ofReal (max 1 ‖z‖)) :=
    Complex.continuous_ofReal.comp hn
  have hz : ∀ x : ℂ, Complex.ofReal (max 1 ‖x‖) ≠ 0 := by
    intro x
    have h : (0:ℝ) < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact_mod_cast h.ne'
  exact Continuous.div (f:=fun z : ℂ => z) (g:=fun z : ℂ => Complex.ofReal (max 1 ‖z‖))
    continuous_id hd hz

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.unitClip_bdd (z : ℂ) : ‖unitClip z‖ ≤ 1 := by
  have h : (0:ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [unitClip,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  exact div_le_one_of_le₀ (le_max_right _ _) h.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.unitClip_bound (v z : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖v-unitClip z‖^2 ≤ ‖v-z‖^2 := by
  unfold unitClip
  by_cases h : ‖z‖ ≤ 1
  · rw [max_eq_left h]; simp
  rw [max_eq_right (not_le.mp h).le]
  have h1 := not_le.mp h
  have hz : 0 < ‖z‖ := zero_lt_one.trans h1
  have he : ‖z‖ * ‖v-z/↑‖z‖‖^2 = ‖v-z‖^2 + (‖z‖-1)*(‖v‖^2-‖z‖) := by
    have hh : z.re*z.re+z.im*z.im = ‖z‖^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have he (w : ℂ) : ‖w‖^2 = w.re*w.re+w.im*w.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [he (_-_),he (v-z),he v]
    simp only [Complex.sub_re,Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im]
    field_simp
    linear_combination (1-‖z‖)*hh
  have hb : (‖z‖-1)*(‖v‖^2-‖z‖) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith [norm_nonneg v])
  nlinarith [mul_le_mul_of_nonneg_right h1.le (sq_nonneg ‖v-z/↑‖z‖‖)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Rank.TestClass (T : Arr G → Prop) : Prop where
  zero : T 0
  bdd : ∀ {u}, T u → ∀ X x, ‖u X x‖ ≤ 1
  mid : ∀ {u v}, T u → T v → T (fun X x => (u X x + v X x)/2)
  step : ∀ {u v}, T u → T v → ∀ a : ℂ, T (fun X x => unitClip (u X x + a*v X x))

variable [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
  {w : E396Window} {d : ℕ} {u v f : Arr G} {T : Arr G → Prop}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.Inverse (w : E396Window) (d : ℕ) (T : Arr G → Prop) : Prop :=
  ∀ g : Arr G, Bdd g →
    (¬Tendsto (fun X => gowers d (g X)) w.base (𝓝 0)) →
    ∃ v, T v ∧ ¬ Tendsto (fun X => ip (g X) (v X)) w.base (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.err {A : Type} [Fintype A] (u v : A → ℂ) : ℝ :=
  𝔼 x, ‖u x-v x‖^2
section
variable {A : Type} [Fintype A] [Nonempty A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.err_mid (f u v : A→ℂ) :
    err u v + 4*err f (fun x => (u x + v x)/2) = 2*err f u + 2*err f v := by
  simp only [err,mul_expect, ← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.err_step (f u v : A → ℂ) (a : ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1) :
    err f (fun x => unitClip (u x+a*v x)) + 2*(a*ip (f-u) v).re ≤ err f u + ‖a‖^2 := by
  have hr (z : A→ℂ) : (𝔼 x, z x).re = 𝔼 x, (z x).re := by
    simp only [Fintype.expect_eq_sum_div_card,Complex.re_sum,Complex.div_natCast_re]
  have hc : (𝔼 _x : A, ‖a‖^2) = ‖a‖^2 := Fintype.expect_const _
  simp only [err,ip,mul_expect,hr]
  rw [← hc,← expect_add_distrib,← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  refine le_trans (add_le_add (unitClip_bound _ _ (hf x)) le_rfl) ?_
  have he : ‖a*v x‖^2 ≤ ‖a‖^2 := by
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (norm_nonneg _) (hv x)) _
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Pi.sub_apply] at he ⊢
  linarith
end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.TestClass.minimum (t : TestClass T) (w : E396Window)
    (hf : ∀ X x, ‖f X x‖ ≤ 1) :
    ∃ r : ℝ, (∀ ε : ℝ, 0 < ε → ∃ u, T u ∧ ∀ᶠ X in w.base, err (f X) (u X) < r+ε) ∧
      ∀ u, T u → ∀ ε : ℝ, 0 < ε → ∀ᶠ X in w.base, r-ε ≤ err (f X) (u X) := by
  let S := {r : ℝ | ∃ u, T u ∧ ∀ᶠ X in w.base, err (f X) (u X) < r}
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro r ⟨u,_,h⟩
    obtain ⟨X,hX⟩ := h.exists
    exact (expect_nonneg fun _ _ => sq_nonneg _).trans hX.le
  have hn : S.Nonempty := by
    refine ⟨2,0,t.zero,Eventually.of_forall fun X => ?_⟩
    refine lt_of_le_of_lt (b:=(1:ℝ)^2) (expect_le univ_nonempty fun x _ => ?_) (by norm_num)
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hf X x) 2
  refine ⟨sInf S,fun ε he => ?_,fun u hu ε he => ?_⟩
  · obtain ⟨r,⟨u,tu,h⟩,hr⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) he)
    exact ⟨u,tu,h.mono fun _ h' => h'.trans hr⟩
  · by_contra h
    have hh : sInf S - ε ∈ S := ⟨u,hu,by simpa only [not_le] using Ultrafilter.eventually_not.mpr h⟩
    linarith [csInf_le hb hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.TestClass.project (t : TestClass T) (w : E396Window)
    (hf : ∀ X x, ‖f X x‖ ≤ 1) :
    ∃ z : Arr G, (∀ X x, ‖z X x‖ ≤ 1) ∧ ∃ r : ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ u, T u ∧ ∀ᶠ X in w.base,
        err (f X) (u X) < r+ε ∧ err (z X) (u X) ≤ 8*ε) ∧
      ∀ u, T u → ∀ ε : ℝ, 0 < ε → ∀ᶠ X in w.base, r-ε ≤ err (f X) (u X) := by
  obtain ⟨r,hhi,hlo⟩ := t.minimum w hf
  let e (i : ℕ) := 1/((i:ℝ)+1)
  have he (i : ℕ) : 0 < e i := by unfold e; positivity
  have hend : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hz hh using fun i => hhi (e i) (he i)
  have hp (i j : ℕ) : ∀ᶠ X in w.base, err (z i X) (z j X) ≤ 6*e i + 2*e j := by
    filter_upwards [hh i,hh j,hlo _ (t.mid (hz i) (hz j)) (e i) (he i)] with X hi hj h
    linarith [err_mid (f X) (z i X) (z j X)]
  let R (i X : ℕ) := ∀ j ∈ Finset.range (i+1), err (z i X) (z j X) ≤ 6*e i + 2*e j
  obtain ⟨k,hk,hkR⟩ := w.diagonal R (fun i => (eventually_all_finset _).mpr fun j _ => hp i j)
  refine ⟨fun X => z (k X) X,fun X => t.bdd (hz _) X,r,fun ε he' => ?_,hlo⟩
  obtain ⟨j,hj⟩ := (hend.eventually (gt_mem_nhds he')).exists
  refine ⟨z j,hz j,?_⟩
  filter_upwards [hh j,hkR,hk.eventually (eventually_ge_atTop j),
    (hend.comp hk).eventually (gt_mem_nhds he')] with X hx hR hj' heX
  change e (k X) < ε at heX
  exact ⟨by linarith,(hR j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj'))).trans (by linarith)⟩

section
variable {A : Type} [Fintype A] [Nonempty A] {u v z f : A→ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.err_ip (hv : ∀ x, ‖v x‖ ≤ 1) : ‖ip (u-z) v‖^2 ≤ err u z := by
  have H := cs_square (fun x => conj ((u-z) x)) v
  rw [← cs_norm_sq] at H
  simp only [Complex.norm_conj,Pi.sub_apply] at H
  refine H.trans (mul_le_of_le_one_right (expect_nonneg fun _ _ => sq_nonneg _) ?_)
  exact expect_le univ_nonempty fun x _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hv x) 2

omit [Nonempty A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.err_ip_sub (u v z : A→ℂ) : ip (u-z) v = ip u v-ip z v := by
  simp only [ip,Pi.sub_apply,map_sub,sub_mul,expect_sub_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.err_corr {α : ℝ} (ha : 0 < α) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hv : ∀ x, ‖v x‖ ≤ 1)
    (hs : ∀ a : ℂ, ‖a‖=α → err f (fun x => unitClip (u x+a*v x)) ≥ err f u - α^2) :
    ‖ip (f-u) v‖ ≤ α := by
  let z := ip (f-u) v
  by_cases hz : z=0
  · change ‖z‖ ≤ _
    simpa [hz] using ha.le
  let a := (α:ℂ) * (‖z‖:ℂ) / z
  have he : ‖a‖ = α := by
    rw [show a = _ from rfl,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,abs_of_nonneg (norm_nonneg _)]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)
  have h := err_step f u v a hf hv
  have h' := hs a he
  have hh : a * ip (f-u) v = (α:ℂ) * ‖z‖ := div_mul_cancel₀ _ hz
  rw [he,hh,← Complex.ofReal_mul,Complex.ofReal_re] at h
  change ‖z‖ ≤ _
  nlinarith
end
end
end

             
section
open Filter Finset E396Nil E396Rank
open scoped BigOperators ComplexConjugate

section

                                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Test (d : ℕ) (P : ℕ → ℕ) (v : Arr fun X => ZMod (P X)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : E396Nil ι), (∀ i, G.w i < d) ∧
    ∃ F : G.Space → ℂ, Continuous F ∧ (∀ x, ‖F x‖ ≤ 1) ∧
      ∃ g : ℕ → ℝ → ι → ℝ, (∀ X, G.Seq (g X)) ∧
        ∀ X x, v X x = F (G.proj (g X x.val))

variable {d : ℕ} {P : ℕ → ℕ} {v u : Arr fun X => ZMod (P X)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Test.unit (h : Test d P v) (X : ℕ) (x : ZMod (P X)) : ‖v X x‖ ≤ 1 := by
  obtain ⟨_,_,G,_,F,_,hF,g,_,he⟩ := h
  rw [he]
  exact hF _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Test.const (d : ℕ) (P : ℕ → ℕ) (a : ℂ) (ha : ‖a‖ ≤ 1) :
    Test d P (fun _ _ => a) :=
  ⟨Empty,inferInstance,E396Nil.empty,fun i => i.elim,fun _ => a,continuous_const,
    fun _ => ha,fun _ _ => 0,fun _ => E396Nil.empty.seq_const 0,fun _ _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Test.merge (hv : Test d P v) (hu : Test d P u)
    (φ : ℂ → ℂ → ℂ) (hc : Continuous fun z : ℂ × ℂ => φ z.1 z.2)
    (hb : ∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖φ a b‖ ≤ 1) :
    Test d P (fun X x => φ (v X x) (u X x)) := by
  obtain ⟨ι,fi,G,hw,F,hF,hbF,g,hg,he⟩ := hv
  obtain ⟨κ,fk,H,ht,L,hL,hbL,l,hl,hr⟩ := hu
  let ψ := fun x => φ (F (G.prodFst H x)) (L (G.prodSnd H x))
  refine ⟨ι ⊕ κ,inferInstance,G.prod H,prod_weight hw ht,ψ,?_,?_,
    fun X t => Sum.elim (g X t) (l X t),fun X => (hg X).prod (hl X),?_⟩
  · exact hc.comp ((hF.comp (G.continuous_prodFst H)).prodMk
      (hL.comp (G.continuous_prodSnd H)))
  · intro x
    exact hb _ _ (hbF _) (hbL _)
  · intro X x
    dsimp only
    rw [he,hr]
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Test.testClass (d : ℕ) (P : ℕ → ℕ) :
    TestClass (Test d P) where
  zero := Test.const d P 0 (by simp)
  bdd h := h.unit
  mid hv hu := hv.merge hu (fun a b => (a+b)/2) (by fun_prop) (by
    intro a b ha hb
    rw [norm_div,Complex.norm_ofNat]
    exact div_le_one_of_le₀ ((norm_add_le a b).trans (by linarith)) (by norm_num))
  step hv hu a := hv.merge hu (fun x y => unitClip (x+a*y))
    (unitClip_cont.comp (continuous_fst.add (continuous_const.mul continuous_snd)))
    (fun _ _ _ _ => unitClip_bdd _)

end
end
