import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Leading
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.ExactX
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BandOp

namespace FullMoment.Affine.HVar.TBlock
open Filter Topology Finset Polynomial
open scoped Classical
noncomputable section

variable {I : Type} {D : Polynomial K} (hd : Mono D) {b : I → ℝ} {ρ L : ℝ}
    {f g : UVCore I D → K}

open FullMoment.Kummer FullMoment.Forms FullMoment.Germ

def vec (r : Fin D.natDegree) : Fin D.natDegree → K := Pi.single r 1

lemma companion_vec (r : Fin D.natDegree) (h : r.val+1 < D.natDegree) :
    companion hd (vec r) = vec ⟨r.val+1,h⟩ := by
  have hr : lastR hd ≠ r := by rw [Ne,Fin.ext_iff];simp only [lastR];omega
  funext s
  rw [companion,vec,vec,Pi.single_eq_of_ne hr,mul_zero,sub_zero]
  split
  · rename_i hs
    rw [Pi.single_eq_of_ne]
    rw [Ne,Fin.ext_iff]
    simp only
    omega
  · rename_i hs
    by_cases he : s.val = r.val+1
    · have hu : predR s = r := Fin.ext (by simp only [predR];omega)
      have hu' : s = (⟨r.val+1,h⟩ : Fin D.natDegree) := Fin.ext he
      rw [hu,Pi.single_eq_same,hu',Pi.single_eq_same]
    rw [Pi.single_eq_of_ne (show predR s ≠ r by rw [Ne,Fin.ext_iff];simp only [predR];omega),
      Pi.single_eq_of_ne (show s ≠ (⟨r.val+1,h⟩ : Fin D.natDegree) by exact mt (congrArg Fin.val) he)]

lemma companion_vec_iter (n : ℕ) (hn : n < D.natDegree) :
    (companion hd)^[n] (vec (firstFin hd)) = vec ⟨n,hn⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact companion_vec hd _ hn

lemma companion_vec_top (r : Fin D.natDegree) :
    (companion hd)^[D.natDegree] (vec (firstFin hd)) r = -D.coeff r.val := by
  have hx : D.natDegree = (D.natDegree-1)+1 := by have := hd.pos;omega
  have hh : (companion hd)^[D.natDegree] (vec (firstFin hd)) =
      companion hd (vec (lastR hd)) := by
    have ht := Function.iterate_succ_apply' (companion hd) (D.natDegree-1) (vec (firstFin hd))
    rw [Nat.succ_eq_add_one,← hx,companion_vec_iter hd (D.natDegree-1) (by have := hd.pos;omega)] at ht
    exact ht
  rw [hh,companion,vec,Pi.single_eq_same,mul_one]
  have hn : predR r ≠ lastR hd ∨ r.val = 0 := by
    rw [Ne,Fin.ext_iff]
    simp only [predR,lastR]
    omega
  have hu : (if r.val = 0 then (0:K) else (Pi.single (lastR hd) (1:K) : Fin D.natDegree → K) (predR r)) = 0 := by
    rcases hn with hm | hm
    · simp [Pi.single_eq_of_ne hm]
    · simp [hm]
  rw [hu,zero_sub]

lemma matrix_first : matrix hd D (vec (firstFin hd)) = 0 := by
  rw [matrix_eval,sum_range_succ,hd.monic.coeff_natDegree,one_smul,
    ← Fin.sum_univ_eq_sum_range (fun i => D.coeff i • (companion hd)^[i] (vec (firstFin hd)))]
  funext r
  rw [Pi.add_apply,Finset.sum_apply,companion_vec_top]
  simp only [Pi.smul_apply,smul_eq_mul,companion_vec_iter hd _ (Fin.isLt _)]
  simp [vec,Pi.single_apply]

lemma matrix_vec (r : Fin D.natDegree) : matrix hd D (vec r) = 0 := by
  have he : matrix hd (X^r.val) (vec (firstFin hd)) = vec r := by
    rw [matrix,map_pow,aeval_X,pow_apply_eq_iterate]
    exact companion_vec_iter hd _ r.isLt
  rw [← he,matrix,matrix,← mul_apply_eq_comp,← map_mul,mul_comm,map_mul,mul_apply_eq_comp,
    show aeval (companionMap hd) D (vec (firstFin hd)) = 0 from matrix_first hd,map_zero]

lemma matrix_vanish : matrix hd D = 0 := by
  apply LinearMap.ext
  intro f
  have he : f = ∑ r, f r • vec r := by
    funext i
    rw [Finset.sum_apply]
    simp [vec,Pi.single_apply]
  rw [he,map_sum]
  simp [map_smul,matrix_vec]

lemma matrix_strict {P : Polynomial K} (hp : Bound P (1/3))
    {x : Fin D.natDegree → K} (hL : 0 ≤ L) (hx : ∀ r, ‖x r‖ ≤ L) (r : Fin D.natDegree) :
    ‖matrix hd P x r‖ ≤ (1/3)*L := by
  rw [matrix_eval,Finset.sum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k _
  rw [Pi.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul (hp _) (companion_iter_bound hd hL hx k r) (norm_nonneg _) (by norm_num)

lemma matrix_inverse_bound {A B : Polynomial K} (hb : Bound B 1)
    (he : Bound (A*D+B*derivative D-1) (1/3)) (x : Fin D.natDegree → K)
    (hL : 0 ≤ L) (hx : ∀ r, ‖matrix hd (derivative D) x r‖ ≤ L) :
    ∀ r, ‖x r‖ ≤ L := by
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image univ (fun r => ‖x r‖)
    ⟨firstFin hd,mem_univ _⟩
  have h1 := matrix_strict hd he (norm_nonneg (x r)) (fun i => hr i (mem_univ _)) r
  have h2 := matrix_bound hd hb hL hx r
  have h3 : matrix hd (A*D+B*derivative D-1) x =
      matrix hd B (matrix hd (derivative D) x) - x := by
    unfold matrix
    rw [map_sub,map_add,map_mul,map_mul,map_one,
      show aeval (companionMap hd) D = 0 from matrix_vanish hd,
      mul_zero,zero_add,LinearMap.sub_apply,mul_apply_eq_comp]
    rfl
  rw [h3,Pi.sub_apply] at h1
  have hl : ‖x r‖ ≤ L := by
    have ht := IsUltrametricDist.norm_add_le_max
      (matrix hd B (matrix hd (derivative D) x) r)
      (-(matrix hd B (matrix hd (derivative D) x) r - x r))
    rw [norm_neg,neg_sub,add_sub_cancel] at ht
    exact (le_max_iff.mp ht).elim (fun h => h.trans h2) (by intro h;linarith)
  exact fun i => (hr i (mem_univ _)).trans hl

lemma squarefree_bezout {P : Poly} (hp : Squarefree P) :
    ∃ A B : Polynomial K, Bound B 1 ∧
      Bound (A * liftUni P + B * derivative (liftUni P) - 1) (1/3) := by
  obtain ⟨a,b,h⟩ := (PerfectField.separable_iff_squarefree.mpr hp : P.Separable)
  let Q := intRepresentative a * intRepresentative P +
    intRepresentative b * derivative (intRepresentative P) - 1
  have hq : Q.map (Int.castRingHom (ZMod 3)) = 0 := by
    unfold Q
    rw [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      ← derivative_map,Polynomial.map_one,intRepresentative_mod,intRepresentative_mod,
      intRepresentative_mod,h,sub_self]
  refine ⟨liftUni a,liftUni b,liftUni_norm _,?_⟩
  have hh := FullMoment.Connection.one_third_bound Q hq
  unfold Q at hh
  rw [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    ← derivative_map,Polynomial.map_one] at hh
  exact hh

lemma primary_exists {A B : Polynomial K} (hb : Bound B 1)
    (he : Bound (A*D+B*derivative D-1) (1/3))
    {c m : K} (hc : ‖c‖ = 1) (hm : ‖m‖ = 1) :
    ∃ a : Primary D.natDegree, a.c = c ∧ ∀ x, a.A x = m • matrix hd (derivative D) x := by
  let F := m • matrix hd (derivative D)
  have normF (x : Fin D.natDegree → K) r :
      ‖F x r‖ = ‖matrix hd (derivative D) x r‖ := by
    rw [show F x r = m * matrix hd (derivative D) x r from rfl,norm_mul,hm,one_mul]
  have inj : Function.Injective F := by
    intro x y h
    apply sub_eq_zero.mp
    funext r
    apply norm_le_zero_iff.mp
    apply matrix_inverse_bound hd hb he _ le_rfl _ r
    intro i
    rw [← normF,map_sub,h,sub_self,Pi.zero_apply,norm_zero]
  let E := LinearEquiv.ofBijective F ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨⟨c,hc,E,?_,?_⟩,rfl,fun x => rfl⟩
  · intro x L hx r
    change ‖F x r‖ ≤ L
    rw [normF]
    exact matrix_bound hd (deriv_norm hd.norm) ((norm_nonneg _).trans (hx r)) hx r
  · intro x L hx r
    apply matrix_inverse_bound hd hb he _ ((norm_nonneg _).trans (hx r)) _ r
    intro i
    rw [← normF,show F (E.symm x) = x from E.apply_symm_apply x]
    exact hx i

lemma unit_plus_two {M : ℕ} (h : 3 ∣ M+1) : ‖((M:K)+2)‖ = 1 := by
  rw [← Nat.cast_ofNat (n:=2),← Nat.cast_add,norm_nat_three]
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by change ¬ 3 ∣ M+2;omega))

lemma unit_neg {M : ℕ} (h : 3 ∣ M+1) : ‖(-(M:K))‖ = 1 := by
  rw [norm_neg,norm_nat_three]
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega))

theorem primary_of_squarefree {P : Poly} (hd : Mono (liftUni P)) (hp : Squarefree P)
    {M : ℕ} (hm : 3 ∣ M+1) :
    ∃ a : Primary (liftUni P).natDegree, a.c = (M:K)+2 ∧
      ∀ x, a.A x = (-(M:K)) • matrix hd (derivative (liftUni P)) x := by
  obtain ⟨A,B,hb,he⟩ := squarefree_bezout hp
  exact primary_exists hd hb he (unit_plus_two hm) (unit_neg hm)


end
end FullMoment.Affine.HVar.TBlock

namespace FullMoment.Affine.HVar.TBlock
open Filter Topology Finset Polynomial
open scoped Classical
noncomputable section

variable {I : Type} {D : Polynomial K} (hd : Mono D) {b : I → ℝ} {ρ L : ℝ}
    {f g : UVCore I D → K}

open FullMoment.Forms

def gradient (M : ℕ) (f : UVCore I D → K) : UVCore I D → K :=
  ((M:K)+2) • plainPoly hd (X^(M+1)) f +
    (-(M:K)) • (plainUnshift D)^[M+1] (plainPoly hd (derivative D) f)

lemma x_pow (N : ℕ) (f : UVCore I D → K) :
    plainPoly hd (X^N) f = (plainMulT hd)^[N] f := by
  rw [plainPoly,natDegree_X_pow,sum_eq_single_of_mem N (by simp),coeff_X_pow_self,one_smul]
  intro k _ hk
  simp [coeff_X_pow,hk]

lemma main_decomp {M l : ℕ} (hl : 0 < l) (hN : M+1 = D.natDegree*l)
    {a : Primary D.natDegree} (hc : a.c = (M:K)+2)
    (ha : ∀ x, a.A x = (-(M:K)) • matrix hd (derivative D) x) (f : UVCore I D → K) :
    main a l f = ((M:K)+2) • positive D.natDegree l f +
      (-(M:K)) • negative hd (derivative D) (M+1) f := by
  funext u
  simp only [main,hc,ha,Pi.smul_apply,Pi.add_apply,positive,negative,smul_eq_mul,hN]
  split_ifs <;> first | ring1 | omega

theorem gradient_estimate {M l : ℕ} (hl : 0 < l) (hm : 3 ∣ M+1)
    (hN : M+1 = D.natDegree*l) {a : Primary D.natDegree} (hc : a.c = (M:K)+2)
    (ha : ∀ x, a.A x = (-(M:K)) • matrix hd (derivative D) x)
    (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) :
    Op (wt b ρ D.natDegree) (wt b ρ D.natDegree) (ρ^M)
      (fun x => gradient hd M x - main a l x) := by
  have hw := wt_pos (d := D.natDegree) hb (zero_lt_one.trans_le hρ)
  have hlt : (derivative D).natDegree < M+1 := by
    rw [hN]
    exact lt_of_lt_of_le (natDegree_derivative_lt hd.pos.ne')
      (Nat.le_mul_of_pos_right _ hl)
  have h1 := (positive_error hd hb hρ hl).scale ((M:K)+2)
  rw [unit_plus_two hm,one_mul,← hN,Nat.add_sub_cancel] at h1
  have h2 := (negative_error hd (deriv_norm hd.norm) hb hρ hlt).scale (-(M:K))
  rw [unit_neg hm,one_mul,Nat.add_sub_cancel] at h2
  have h := h1.plus h2 hw
  rw [max_self] at h
  apply h.congr hw
  intro x _
  rw [gradient,x_pow,← shifted_iter,main_decomp hd hl hN hc ha,smul_sub,smul_sub]
  abel

theorem gradient_error {M l : ℕ} {P : Poly} (hd : Mono (liftUni P)) (hp : Squarefree P)
    (hl : 0 < l) (hm : 3 ∣ M+1) (hN : M+1 = (liftUni P).natDegree*l) :
    ∃ a : Primary (liftUni P).natDegree, ∀ {I : Type} {b : I → ℝ} {ρ : ℝ},
      (∀ i, 0 < b i) → 1 ≤ ρ →
      Op (wt b ρ (liftUni P).natDegree) (wt b ρ (liftUni P).natDegree) (ρ^M)
        (fun x => gradient hd M x - main a l x) := by
  obtain ⟨a,hc,ha⟩ := primary_of_squarefree hd hp hm
  exact ⟨a,fun hb hρ => gradient_estimate hd hl hm hN hc ha hb hρ⟩


end
end FullMoment.Affine.HVar.TBlock
