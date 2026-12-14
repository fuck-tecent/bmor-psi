import Mathlib

noncomputable section
namespace Rotation
open Filter Finset
open scoped Classical

private def width (N D : ℕ) := ⌊(N:ℝ)^(1/(D:ℝ))⌋₊
private def side {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (D : ℕ) : ℕ :=
  16 + 2 * ∑ i, ∑ a ∈ Finset.Icc 0 D, ((P i).coeff a).natAbs
private def atXY {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (x y : ℕ) (l : Fin (k+1)) : ℤ :=
  (x:ℤ) + (P l).eval (y:ℤ)
private def fine {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (x y : ℕ) := ∀ l, 1 ≤ atXY P x y l
private def valid {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (N M : ℕ) :=
  ((Icc 1 N) ×ˢ Icc 1 M).filter fun z => fine P z.1 z.2
private def vec {k : ℕ} (i j : Fin (k+1)) (X : ℕ) (t : ℝ) (l : Fin (k+1)) (n : ℤ) : ℂ :=
  if 1 ≤ n ∧ n ≤ (X:ℤ) then
    if l = i then Complex.exp (((t*Real.log (n:ℝ):ℝ):ℂ)*Complex.I)
    else if l = j then Complex.exp (((-t*Real.log (n:ℝ):ℝ):ℂ)*Complex.I)
    else 1
  else 0
private def term {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (i j : Fin (k+1))
    (X : ℕ) (t : ℝ) (x y : ℕ) :=
  ∏ l, vec i j X t l (atXY P x y l)
private def indicator {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (x y : ℕ) : ℂ :=
  if fine P x y then 1 else 0

private def volMass (Q : Polynomial ℤ) : ℕ :=
  ∑ u ∈ Finset.range (Q.natDegree+1), (Q.coeff u).natAbs

private lemma volMassBound (Q : Polynomial ℤ) (d m : ℕ) (hd : Q.natDegree ≤ d) (hm : 1 ≤ m) :
    (Q.eval (m:ℤ)).natAbs ≤ volMass Q * m ^ d := by
  have habs (u : ℕ) (f : ℕ → ℤ) :
      (∑ v ∈ Finset.range u, f v).natAbs ≤ ∑ v ∈ Finset.range u, (f v).natAbs := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right ih _)
  rw [Polynomial.eval_eq_sum_range, volMass, Finset.sum_mul]
  apply (habs _ _).trans
  refine Finset.sum_le_sum fun v hv => ?_
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm
    (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) hd))

private lemma volSize (N M C : ℕ) (hC : 4 ≤ C) (hM : 2*C ≤ M) :
    N*M ≤ 8*C*((Finset.Ioc (3*N/4) N) ×ˢ (Finset.Icc 1 (M/C))).card := by
  have hc : 0 < C := by omega
  have ha : N ≤ 4 * (N-3*N/4) := by omega
  have hm : 2 ≤ M/C := (Nat.le_div_iff_mul_le hc).mpr hM
  have hb : M ≤ 2*C*(M/C) := by
    have hm' := Nat.le_mul_of_pos_right C (show 0 < M/C by omega)
    have hmod := Nat.mod_lt M hc
    have he := Nat.mod_add_div M C
    rw [mul_assoc]
    omega
  simp only [Finset.card_product, Nat.card_Icc, Nat.card_Ioc, Nat.add_sub_cancel]
  calc
    _ ≤ (4 * (N-3*N/4))*(2*C*(M/C)) := Nat.mul_le_mul ha hb
    _ = _ := by ring

private lemma volume {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (D : ℕ)
    (hd : 2 ≤ D) (hdeg : ∀ l, (P l).natDegree ≤ D) :
    ∃ C : ℕ, 4 ≤ C ∧ ∀ N M : ℕ, M^D ≤ N → 2*C ≤ M →
        N*M ≤ 8*C*(valid P N M).card := by
  let C := max 4 (Finset.univ.sup fun l => 4 * volMass (P l))
  have hC : 4 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro N M hN hM
  have hc : 0 < C := by omega
  refine (volSize N M C hC hM).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  rintro ⟨x,y⟩ hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
  obtain ⟨hx0,hx1⟩ := Finset.mem_Ioc.mp hx
  obtain ⟨hy0,hy1⟩ := Finset.mem_Icc.mp hy
  have hyC : y*C ≤ M := (Nat.le_div_iff_mul_le hc).mp hy1
  have hyM := (Nat.le_mul_of_pos_right y hc).trans hyC
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega,hx1⟩, Finset.mem_Icc.mpr ⟨hy0,hyM⟩⟩, ?_⟩
  intro l
  have hl : 4 * volMass (P l) ≤ C := le_trans
    (Finset.le_sup (f := fun a => 4 * volMass (P a)) (Finset.mem_univ l)) (le_max_right _ _)
  have hs : 4 * ((P l).eval (y:ℤ)).natAbs ≤ N := by
    calc
      _ ≤ 4 * (volMass (P l) * y ^ D) :=
        Nat.mul_le_mul_left _ (volMassBound (P l) D y (hdeg l) hy0)
      _ = y ^ D * (4 * volMass (P l)) := by ring
      _ ≤ y ^ D * C ^ D := Nat.mul_le_mul_left _ (hl.trans (Nat.le_self_pow (by omega) C))
      _ = (y*C)^D := (mul_pow _ _ _).symm
      _ ≤ M^D := Nat.pow_le_pow_left hyC _
      _ ≤ N := hN
  simp only [atXY]
  omega

private lemma scales (D d : ℕ) (_hd : d < D) (hD : 2 ≤ D) (T : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let M := width N D
      let κ : ℝ := (1 - (d:ℝ)/D)/2
      let B := (N:ℝ)^(-κ)
      1 ≤ N ∧ 1 ≤ M ∧ T ≤ M ∧ M^D ≤ N ∧ 0 < B ∧ (M:ℝ)^d ≤ N*B^2 := by
  have hdpos : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hw : Tendsto (fun N : ℕ => (N:ℝ)^(1/(D:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1/(D:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hw.eventually (eventually_ge_atTop (↑(max 1 T):ℝ))]
    with N hN hM
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hMlo : max 1 T ≤ width N D := Nat.le_floor hM
  have hMhi : (width N D : ℝ) ≤ (N:ℝ)^(1/(D:ℝ)) :=
    Nat.floor_le (Real.rpow_nonneg hpos.le _)
  refine ⟨hN, (le_max_left _ _).trans hMlo, (le_max_right _ _).trans hMlo, ?_,
    Real.rpow_pos_of_pos hpos _, ?_⟩
  · have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hMhi D
    rw [one_div, Real.rpow_inv_natCast_pow hpos.le (by omega : D ≠ 0)] at hpow
    exact_mod_cast hpow
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hMhi d).trans_eq ?_
    rw [← Real.rpow_mul_natCast hpos.le, ← Real.rpow_mul_natCast hpos.le]
    have he : 1/(D:ℝ) * (d:ℝ) = 1 + (-((1 - (d:ℝ)/D)/2)) * ((2:ℕ):ℝ) := by
      push_cast
      ring
    rw [he, Real.rpow_add hpos, Real.rpow_one]

private lemma singleStrip {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (i : Fin (k+1))
    (N y : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    (∑ x ∈ Icc 1 N, (if 1 ≤ atXY P x y i ∧ (atXY P x y i : ℝ) ≤ A
      then (2:ℝ) else 0)) ≤ 2*A := by
  let S := (Icc 1 N).filter fun x => 1 ≤ atXY P x y i ∧ (atXY P x y i : ℝ) ≤ A
  have hcard : S.card ≤ (Icc 1 ⌊A⌋₊).card := by
    apply card_le_card_of_injOn (fun x => (atXY P x y i).toNat)
    · intro x hx
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
      refine mem_Icc.mpr ⟨by change 1 ≤ (atXY P x y i).toNat; omega, Nat.le_floor ?_⟩
      have he : ((atXY P x y i).toNat : ℤ) = atXY P x y i := by omega
      rw [← he] at h₂
      simpa only [Int.cast_natCast] using h₂
    · intro x hx z hz h
      have hx' := (mem_filter.mp hx).2.1
      have hz' := (mem_filter.mp hz).2.1
      change (atXY P x y i).toNat = (atXY P z y i).toNat at h
      unfold atXY at hx' hz' h
      omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hreal : (S.card : ℝ) ≤ A := le_trans (by exact_mod_cast hcard) (Nat.floor_le ha)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (S.card : ℝ) * 2 ≤ 2*A
  linarith

private lemma stripSum {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (i j : Fin (k+1))
    (N y : ℕ) (A T : ℝ) (F : ℕ → ℂ) (ha : 0 ≤ A)
    (hf : ∀ x ∈ Icc 1 N, ‖F x‖ ≤
      T + (if 1 ≤ atXY P x y i ∧ (atXY P x y i : ℝ) ≤ A then 2 else 0) +
          (if 1 ≤ atXY P x y j ∧ (atXY P x y j : ℝ) ≤ A then 2 else 0)) :
    (∑ x ∈ Icc 1 N, ‖F x‖) ≤ N*T + 4*A := by
  refine (sum_le_sum hf).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  linarith only [singleStrip P i N y A ha, singleStrip P j N y A ha]

private lemma polyRange {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (i j : Fin (k+1))
    (D N M x y : ℕ) (hdeg : ∀ l, (P l).natDegree ≤ D) (hM : M^D ≤ N)
    (hx : x ∈ Icc 1 N) (hy : y ∈ Icc 1 M) :
    (∀ l, atXY P x y l ≤ ((side P D * N : ℕ) : ℤ)) ∧
    |(atXY P x y i : ℝ) - (atXY P x y j : ℝ)| ≤
      (volMass (P i-P j) : ℝ) * (M : ℝ)^((P i-P j).natDegree) := by
  obtain ⟨hy1, hyM⟩ := mem_Icc.mp hy
  have hxN := (mem_Icc.mp hx).2
  constructor
  · intro l
    let w := fun t => ∑ a ∈ Icc 0 D, ((P t).coeff a).natAbs
    have hm : volMass (P l) ≤ w l := by
      apply sum_le_sum_of_subset
      intro u hu
      exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_of_lt_succ (mem_range.mp hu)).trans (hdeg l)⟩
    have ht : w l ≤ ∑ t, w t := single_le_sum (fun t _ => Nat.zero_le (w t)) (mem_univ l)
    have hs : volMass (P l) + 1 ≤ side P D := by
      change volMass (P l) + 1 ≤ 16 + 2 * ∑ t, w t
      omega
    have hb : ((P l).eval (y : ℤ)).natAbs ≤ volMass (P l) * N :=
      (volMassBound (P l) D y (hdeg l) hy1).trans
        (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hyM D).trans hM))
    have he := Nat.mul_le_mul_right N hs
    rw [Nat.add_mul, one_mul] at he
    unfold atXY
    omega
  · let Q := P i - P j
    have hb : (Q.eval (y:ℤ)).natAbs ≤ volMass Q * M^Q.natDegree :=
      (volMassBound Q Q.natDegree y le_rfl hy1).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hyM _))
    rw [← Int.cast_sub, atXY, atXY, add_sub_add_left_eq_sub, ← Polynomial.eval_sub,
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hb

private lemma pairedLog {u v A H : ℝ} (ha : 0 < A) (hh : 0 ≤ H)
    (hu : A < u) (hv : A < v) (hd : u - v ≤ A*H) : Real.log u - Real.log v ≤ H := by
  have hp := ha.trans hv
  calc
    _ = Real.log (u/v) := (Real.log_div (ha.trans hu).ne' hp.ne').symm
    _ ≤ u/v - 1 := Real.log_le_sub_one_of_pos (div_pos (ha.trans hu) hp)
    _ ≤ H := by
      rw [sub_le_iff_le_add, div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_right hv.le hh]

private lemma termBound {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (i j : Fin (k+1))
    (X x y : ℕ) (t A H : ℝ) (hij : i ≠ j) (ht : 0 ≤ t) (ha : 0 < A)
    (hh : 0 ≤ H) (hx : ∀ l, atXY P x y l ≤ (X:ℤ))
    (hd : |(atXY P x y i : ℝ) - (atXY P x y j : ℝ)| ≤ A*H) :
    ‖term P i j X t x y - indicator P x y‖ ≤ t*H +
      (if 1 ≤ atXY P x y i ∧ (atXY P x y i : ℝ) ≤ A then 2 else 0) +
      (if 1 ≤ atXY P x y j ∧ (atXY P x y j : ℝ) ≤ A then 2 else 0) := by
  by_cases hv : fine P x y
  · let u := (atXY P x y i : ℝ)
    let v := (atXY P x y j : ℝ)
    let θ := t * (Real.log u - Real.log v)
    have hpair : term P i j X t x y = Complex.exp (Complex.I * θ) := by
      unfold term
      have hrest (l : Fin (k+1)) (_ : l ∈ (univ : Finset (Fin (k+1))))
          (hn : l ∉ ({i,j} : Finset (Fin (k+1)))) : vec i j X t l (atXY P x y l) = 1 := by
        simp only [mem_insert, mem_singleton, not_or] at hn
        simp [vec, hv l, hx l, hn.1, hn.2]
      rw [← prod_subset (subset_univ {i,j}) hrest, prod_pair hij]
      simp only [vec, hv i, hx i, hv j, hx j, and_self, ite_true, ite_eq_right hij.symm]
      rw [← Complex.exp_add]
      congr 1
      unfold θ u v
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg]
      ring
    have htwo : ‖Complex.exp (Complex.I * θ) - 1‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [Complex.norm_exp_I_mul_ofReal, norm_one]
      norm_num
    rw [hpair, indicator, ite_eq_left hv]
    simp only [hv i, hv j, true_and]
    change ‖Complex.exp (Complex.I * θ) - 1‖ ≤ t*H +
      (if u ≤ A then 2 else 0) + (if v ≤ A then 2 else 0)
    by_cases hu : u ≤ A
    · rw [ite_eq_left hu]
      split <;> linarith [mul_nonneg ht hh]
    rw [ite_eq_right hu]
    by_cases hw : v ≤ A
    · rw [ite_eq_left hw]
      linarith [mul_nonneg ht hh]
    rw [ite_eq_right hw, add_zero, add_zero]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    rw [Real.norm_eq_abs, (show θ = t * (Real.log u - Real.log v) from rfl),
      abs_mul, abs_of_nonneg ht]
    apply mul_le_mul_of_nonneg_left _ ht
    have h1 := pairedLog ha hh (lt_of_not_ge hu) (lt_of_not_ge hw) (abs_le.mp hd).2
    have h2 := pairedLog ha hh (lt_of_not_ge hw) (lt_of_not_ge hu)
      (show v-u ≤ A*H by rw [← neg_sub]; exact neg_le.mp (abs_le.mp hd).1)
    exact abs_sub_le_iff.mpr ⟨h1,h2⟩
  · have hz : term P i j X t x y = 0 := by
      unfold fine at hv
      obtain ⟨l, hl⟩ := not_forall.mp hv
      exact prod_eq_zero (mem_univ l) (by simp [vec, hl])
    rw [hz, indicator, ite_eq_right hv, sub_zero, norm_zero]
    split_ifs <;> positivity

private lemma normalized {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (N M : ℕ) (F : ℕ → ℕ → ℂ)
    (T : ℝ) (hn : 1 ≤ N) (hm : 1 ≤ M)
    (hs : ∀ y ∈ Icc 1 M, (∑ x ∈ Icc 1 N, ‖F x y - indicator P x y‖) ≤ N*T) :
    ‖(1/((((N*M:ℕ):ℝ):ℂ))) * (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 M, F x y) -
      Complex.ofReal (((valid P N M).card:ℝ)/((N*M:ℕ):ℝ))‖ ≤ T := by
  have hcard : (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 M, indicator P x y) =
      (((valid P N M).card:ℝ):ℂ) := by
    rw [← Finset.sum_product']
    simp [indicator, valid]
  have hD : 0 < ((N*M:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos hn hm
  rw [Complex.ofReal_div, ← hcard, one_div, ← div_eq_inv_mul, ← sub_div, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _y ∈ Icc 1 M, (N:ℝ)*T :=
      Finset.sum_le_sum fun y hy => (norm_sum_le _ _).trans (hs y hy)
    _ = T * ((N*M:ℕ):ℝ) := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        Nat.cast_mul]
      ring

end Rotation
end

open Rotation Filter

theorem Conjectures.Goldbach.Ms07ShortDifferenceArchimedeanRotationTrap : (
letI := Classical.propDecidable;
∀ (k : ℕ) (P : Fin (k + 1) → Polynomial ℤ) (i0 j0 : Fin (k + 1)),
  1 ≤ k → i0 ≠ j0 →
  Function.Injective P →
  P 0 = 0 →
  (∀ i : Fin (k + 1), (P i).coeff 0 = 0) →
  let D : ℕ := (Finset.univ : Finset (Fin (k + 1))).sup (fun i => (P i).natDegree)
  2 ≤ D → (P i0 - P j0).natDegree < D →
  let C0 : ℕ :=
    16 + 2 * ((Finset.univ : Finset (Fin (k + 1))).sum (fun i =>
      (Finset.Icc 0 D).sum (fun a => ((P i).coeff a).natAbs)))
  let kappa : ℝ := (1 - ((P i0 - P j0).natDegree : ℝ) / (D : ℝ)) / 2
  let M_of : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊
  let V_dom : ℕ → Finset (ℕ × ℕ) := fun N =>
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 (M_of N))).filter (fun xy =>
      ∀ l : Fin (k + 1), 1 ≤ (xy.1 : ℤ) + (P l).eval (xy.2 : ℤ))
  let nu : ℕ → ℝ := fun N => ((V_dom N).card : ℝ) / (((N * M_of N : ℕ) : ℝ))
  (∃ nu0 : ℝ, 0 < nu0 ∧ Filter.Eventually (fun N : ℕ => nu0 ≤ nu N) Filter.atTop) ∧
  (∃ C_err : ℝ, 0 < C_err ∧
    Filter.Eventually (fun N : ℕ =>
      let X : ℕ := C0 * N
      let t : ℝ := (Real.log (X : ℝ)) ^ 2
      let v_rot : Fin (k + 1) → ℤ → ℂ := fun l n =>
        if 1 ≤ n ∧ n ≤ (X : ℤ) then
          if l = i0 then
            Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
          else if l = j0 then
            Complex.exp (((- t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
          else 1
        else 0
      ‖(1 / ((((N * M_of N : ℕ) : ℝ) : ℂ))) *
          ((Finset.Icc 1 N).sum (fun x =>
            (Finset.Icc 1 (M_of N)).sum (fun y =>
              (Finset.univ : Finset (Fin (k + 1))).prod
                (fun l => v_rot l ((x : ℤ) + (P l).eval (y : ℤ)))))) -
        ((nu N : ℝ) : ℂ)‖ ≤
        C_err * (1 + t) * ((N : ℝ) ^ (- kappa)))
      Filter.atTop)
) := by
  classical
  intro k P i j _hk hij _hinj _h0 _hc D hD hd C₀ κ M_of V_dom nu
  have hdeg : ∀ l, (P l).natDegree ≤ D := fun l =>
    Finset.le_sup (f := fun a => (P a).natDegree) (Finset.mem_univ l)
  obtain ⟨C,hC,hvol⟩ := volume P D hD hdeg
  let d := (P i - P j).natDegree
  have hsc := scales D d hd hD (2*C)
  constructor
  · have hc : 0 < (C:ℝ) := by exact_mod_cast (show 0 < C by omega)
    refine ⟨1/(8 * (C:ℝ)), by positivity, ?_⟩
    filter_upwards [hsc] with N hn
    obtain ⟨hnn,hm,hcm,hpow,_hb,_ht⟩ := hn
    let M := width N D
    have hm' : 0 < M := hm
    change 1/(8 * (C:ℝ)) ≤ ((valid P N M).card:ℝ)/((N*M:ℕ):ℝ)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ (8 * (C:ℝ))]
    exact_mod_cast hvol N M hpow hcm
  · let K : ℝ := volMass (P i-P j)
    have hk : 0 ≤ K := Nat.cast_nonneg _
    refine ⟨K + 4, by positivity, ?_⟩
    filter_upwards [hsc] with N hn
    obtain ⟨hnn,hm,_hcm,hpow,hb,hdp⟩ := hn
    let M := width N D
    let B := (N:ℝ)^(-κ)
    let X := side P D * N
    let t := Real.log (X:ℝ)^2
    have ht : 0 ≤ t := sq_nonneg _
    have hb' : 0 < B := hb
    have hn' : 0 < (N:ℝ) := by exact_mod_cast hnn
    have ha : 0 < (N:ℝ)*B := mul_pos hn' hb'
    intro X' t' vrot
    have hvrot : vrot = vec i j X' t' := by
      funext l n
      unfold vrot vec
      split_ifs <;> rfl
    have hnuv : nu N = ((valid P N M).card:ℝ)/((N*M:ℕ):ℝ) := rfl
    have hww : M_of N = M := rfl
    rw [hvrot, hnuv, hww]
    change ‖(1/((((N*M:ℕ):ℝ):ℂ))) * (∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 M, term P i j X t x y) -
      Complex.ofReal (((valid P N M).card:ℝ)/((N*M:ℕ):ℝ))‖ ≤ (K+4)*(1+t)*B
    refine normalized P N M (term P i j X t) ((K+4)*(1+t)*B) hnn hm ?_
    intro y hy
    have h := stripSum P i j N y ((N:ℝ)*B) (t*(K*B))
      (fun x => term P i j X t x y - indicator P x y) ha.le (by
        intro x hx
        obtain ⟨hup,hgap⟩ := polyRange P i j D N M x y hdeg hpow hx hy
        refine termBound P i j X x y t ((N:ℝ)*B) (K*B) hij ht ha (by positivity) hup ?_
        apply hgap.trans
        calc
          _ ≤ K*((N:ℝ)*B^2) := mul_le_mul_of_nonneg_left hdp hk
          _ = _ := by ring)
    exact h.trans (by
      have hx : 0 ≤ (N:ℝ) * B * (K+4*t) := by positivity
      linarith only [hx])
