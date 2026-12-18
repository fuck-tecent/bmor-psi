import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Enlarge
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor

namespace FullMoment.Kummer
open Polynomial Finset Dwork FullMoment.Germ
open scoped Classical
noncomputable section

variable {p q U : Polynomial K} {L B : ℝ} {n j : ℕ}

def Bound (p : Polynomial K) (L : ℝ) := ∀ i : ℕ, ‖p.coeff i‖ ≤ L

def Jet (p : Polynomial K) (n : ℕ) (L : ℝ) := ∀ i : ℕ, i < n → ‖p.coeff i‖ ≤ L

lemma Bound.nonneg (hp : Bound p L) : 0 ≤ L := (norm_nonneg _).trans (hp 0)

lemma Bound.jet (hp : Bound p L) (n : ℕ) : Jet p n L := fun i _ => hp i

lemma Bound.mono (hp : Bound p L) (h : L ≤ B) : Bound p B := fun i => (hp i).trans h

lemma Bound.add (hp : Bound p L) (hq : Bound q L) : Bound (p+q) L := by
  intro i
  rw [coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hp i) (hq i))

lemma Bound.neg (hp : Bound p L) : Bound (-p) L := by
  intro i
  rw [coeff_neg, norm_neg]
  exact hp i

lemma Bound.sub (hp : Bound p L) (hq : Bound q L) : Bound (p-q) L := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

lemma Bound.deriv (hp : Bound p L) : Bound (derivative p) L := by
  intro i
  rw [coeff_derivative, norm_mul]
  have hi : ‖(i:K)+1‖ ≤ 1 := by
    rw [← Nat.cast_succ]
    exact IsUltrametricDist.norm_natCast_le_one K _
  exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans (hp _)

lemma Bound.pow (hp : Bound p 1) (n : ℕ) : Bound (p^n) 1 := Affine.mono_pow hp n

lemma Bound.one : Bound (1 : Polynomial K) 1 := by
  intro i
  rw [coeff_one]
  split <;> simp

lemma Bound.const {c : K} (hc : ‖c‖ ≤ L) : Bound (C c) L := by
  intro i
  rw [coeff_C]
  split
  · exact hc
  rw [norm_zero]
  exact (norm_nonneg _).trans hc

lemma Bound.var : Bound (X : Polynomial K) 1 := by
  intro i
  rw [coeff_X]
  split <;> simp

lemma Jet.mul_left (hp : Bound p 1) (hq : Jet q n L) : Jet (p*q) n L := by
  intro i hi
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hq _ hi))
  intro z hz
  have he := mem_antidiagonal.mp hz
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hp _)).trans (hq _ (by omega))

lemma Bound.mul_left (hp : Bound p 1) (hq : Bound q L) : Bound (p*q) L :=
  fun i => Jet.mul_left hp (hq.jet (i+1)) i (Nat.lt_succ_self _)

lemma Bound.prod {ι : Type} (s : Finset ι) (f : ι → Polynomial K)
    (h : ∀ i ∈ s, Bound (f i) 1) : Bound (∏ i ∈ s, f i) 1 := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Bound.one
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact Bound.mul_left (h _ (mem_insert_self _ _)) (ih (fun l hl => h _ (mem_insert_of_mem hl)))

lemma jet_unit_step (hU : Bound U 1) (hu : ‖U.coeff 0‖ = 1)
    (hne : 0 ≤ L) (hq : Jet q n L) (h : ‖(U*q).coeff n‖ ≤ L) : ‖q.coeff n‖ ≤ L := by
  let A := (Finset.HasAntidiagonal.antidiagonal n).erase (0,n)
  have he : ‖∑ z ∈ A, U.coeff z.1 * q.coeff z.2‖ ≤ L := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hne
    intro z hz
    have hn := mem_antidiagonal.mp (mem_erase.mp hz).2
    have hne := (mem_erase.mp hz).1
    have hlt : z.2 < n := by
      by_contra h'
      exact hne (Prod.ext (by simp; omega) (by simp; omega))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hU _)).trans (hq _ hlt)
  rw [coeff_mul, ← add_sum_erase _ _ (show (0,n) ∈ Finset.HasAntidiagonal.antidiagonal n
    by simp)] at h
  rw [← one_mul ‖q.coeff n‖, ← hu, ← norm_mul]
  let z := ∑ t ∈ A, U.coeff t.1 * q.coeff t.2
  rw [show U.coeff 0 * q.coeff n = (U.coeff 0 * q.coeff n + z) + -z by abel]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rw [norm_neg]; exact he))

lemma Jet.cancel_unit (hU : Bound U 1) (hu : ‖U.coeff 0‖ = 1) (h : Jet (U*q) n L) :
    Jet q n L := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    exact jet_unit_step hU hu ((norm_nonneg _).trans (h i hi))
      (fun j hj => ih j hj (hj.trans hi)) (h i hi)

def euler (ν : K) (f : Polynomial K) := X * derivative f + C ν * f

def logOp (U : Polynomial K) (ν μ : K) (f : Polynomial K) :=
  U * euler ν f + C μ * X * derivative U * f

lemma euler_coeff (ν : K) (f : Polynomial K) (n : ℕ) :
    (euler ν f).coeff n = ((n:K) + ν) * f.coeff n := by
  rw [euler, coeff_add, coeff_C_mul]
  cases n with
  | zero => rw [coeff_X_mul_zero, Nat.cast_zero, zero_add, zero_add]
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring

lemma log_transform (U q : Polynomial K) (ν μ : K) (N : ℕ) :
    euler ν (U^(N+1)*q) =
      U^N * logOp U ν μ q + C ((N:K)+1-μ) * (X * (U^N * derivative U * q)) := by
  rw [logOp, euler, euler, derivative_mul, derivative_pow_succ, map_sub, pow_succ]
  ring

lemma log_jet (hU : Bound U 1) (hu : ‖U.coeff 0‖ = 1) {ν μ : K}
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hinv : ∀ i : ℕ, i < n → (i:K)+ν ≠ 0 ∧ ‖((i:K)+ν)⁻¹‖ ≤ B)
    (N : ℕ) (hN : ‖(N:K)+1-μ‖ * B ≤ 1)
    (hp : Jet (logOp U ν μ q) n L) : Jet q n (B*L) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hq : Jet q i (B*L) := fun j hj => ih j hj (hj.trans hi)
    have hv : ‖(U^(N+1)).coeff 0‖ = 1 := by
      change ‖constantCoeff (U^(N+1))‖ = 1
      rw [map_pow, norm_pow, show ‖constantCoeff U‖ = 1 from hu, one_pow]
    refine jet_unit_step (hU.pow (N+1)) hv (mul_nonneg hB hL) hq ?_
    obtain ⟨hne,hin⟩ := hinv i hi
    have hh : ‖(euler ν (U^(N+1)*q)).coeff i‖ ≤ L := by
      rw [log_transform U q ν μ N, coeff_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (Jet.mul_left (hU.pow N) hp i hi) ?_)
      rw [coeff_C_mul, norm_mul]
      have hq' := Jet.mul_left (Bound.mul_left (hU.pow N) hU.deriv) hq
      have hd : ‖(X * (U^N * derivative U * q)).coeff i‖ ≤ B * L := by
        cases i with
        | zero => rw [coeff_X_mul_zero,norm_zero]; exact mul_nonneg hB hL
        | succ j => rw [coeff_X_mul]; exact hq' j (Nat.lt_succ_self _)
      calc
        _ ≤ ‖(N:K)+1-μ‖ * (B*L) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ ≤ L := by rw [← mul_assoc]; exact mul_le_of_le_one_left hL hN
    have hx := mul_le_mul hin hh (norm_nonneg _) hB
    rw [← norm_mul, euler_coeff, inv_mul_cancel_left₀ hne] at hx
    exact hx

lemma norm_two_K : ‖(2:K)‖ = 1 := by
  rw [← Nat.cast_ofNat (n:=2), Affine.norm_nat_three]
  exact Padic.norm_natCast_eq_one_iff.mpr (by decide)

lemma half_near (a : ℕ) (B : ℝ) :
    ∃ N : ℕ, ‖(N:K)+1-(1/2-(a:K))‖ * B ≤ 1 := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max B (2*a+1)) (by norm_num : (1:ℝ) < 3)
  obtain ⟨k,hk⟩ := (show Odd (3^m) from Odd.pow (by decide : Odd (3:ℕ)))
  have ha : 2*a+1 < 3^m := by
    exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hm)
  have he : ((k-a:ℕ):K)+1-(1/2-(a:K)) = 3^m / 2 := by
    have he' : (3:K)^m = 2*k+1 := by exact_mod_cast hk
    rw [Nat.cast_sub (show a ≤ k by omega), he']
    ring
  refine ⟨k-a,?_⟩
  rw [he,norm_div,norm_pow,norm_two_K,div_one,show ‖(3:K)‖ = (3:ℝ)⁻¹ by
    simpa using (norm_p_padicComplex (p := 3)), inv_pow]
  exact (inv_mul_le_iff₀ (by positivity : 0 < (3:ℝ)^m)).mpr
    (by rw [mul_one]; exact (le_max_left _ _).trans hm.le)

lemma half_bound {z : K} {l : ℕ} (hl : 0 < l) (he : 2*z = -(l:K)) :
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ (l:ℝ) := by
  have hn : ((l:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have h : ‖z‖ = ‖(l:K)‖ := by
    rw [← one_mul ‖z‖, ← norm_two_K, ← norm_mul, he, norm_neg]
  refine ⟨fun hz => hn ?_,?_⟩
  · rw [hz,mul_zero,eq_comm,neg_eq_zero] at he
    exact he
  · rw [norm_inv, h, ← norm_inv]
    exact Affine.norm_nat_inv l

lemma finite_inverse (a i : ℕ) (hi : i < a) :
    (i:K)+(1/2-(a:K)) ≠ 0 ∧ ‖((i:K)+(1/2-(a:K)))⁻¹‖ ≤ 2*(a:ℝ)+1 := by
  have he : 2*((i:K)+(1/2-(a:K))) = -((2*a-(2*i+1):ℕ):K) := by
    rw [Nat.cast_sub (by omega : 2*i+1 ≤ 2*a)]
    push_cast
    ring
  obtain ⟨hn,hb⟩ := half_bound (by omega : 0 < 2*a-(2*i+1)) he
  exact ⟨hn,hb.trans (by exact_mod_cast (show 2*a-(2*i+1) ≤ 2*a+1 by omega))⟩

lemma infinite_inverse (n e i : ℕ) (he : 0 < e) (hi : i < n+1) :
    (i:K) + -((n:K)+(e:K)/2) ≠ 0 ∧
      ‖((i:K) + -((n:K)+(e:K)/2))⁻¹‖ ≤ 2*(n:ℝ)+e+1 := by
  have hh : 2*((i:K) + -((n:K)+(e:K)/2)) = -((2*n+e-2*i:ℕ):K) := by
    rw [Nat.cast_sub (by omega : 2*i ≤ 2*n+e)]
    push_cast
    ring
  obtain ⟨hn,hb⟩ := half_bound (by omega : 0 < 2*n+e-2*i) hh
  exact ⟨hn,hb.trans (by exact_mod_cast (show 2*n+e-2*i ≤ 2*n+e+1 by omega))⟩


end
end FullMoment.Kummer

namespace FullMoment.Kummer
open Polynomial Finset Dwork FullMoment.Germ
open scoped Classical
noncomputable section

variable {ι : Type} {p q U : Polynomial K} {L B : ℝ} {n a : ℕ}

lemma Bound.translate {c : K} (hc : ‖c‖ ≤ 1) (hp : Bound p L) : Bound (taylor c p) L := by
  intro i
  have hs (f : ℕ → Polynomial K) : (∑ j ∈ p.support, f j).coeff i = ∑ j ∈ p.support, (f j).coeff i :=
    map_sum (lcoeff K i) f _
  rw [p.as_sum_support, map_sum, hs]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp.nonneg
  intro k _
  rw [taylor_monomial, mul_comm]
  exact Bound.mul_left ((Bound.var.add (Bound.const hc)).pow _) (Bound.const (hp k)) _

lemma Jet.sub (hp : Jet p n L) (hq : Jet q n L) : Jet (p-q) n L := by
  intro i hi
  rw [sub_eq_add_neg, coeff_add, coeff_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hp i hi) (by rw [norm_neg]; exact hq i hi))

lemma Jet.remainder (hL : 0 ≤ L) (hp : Jet p n L) : Bound (modByMonic p (X^n)) L := by
  intro i
  by_cases hi : i < n
  · rw [modByMonic_eq_sub_mul_div, coeff_sub, coeff_X_pow_mul', ite_eq_right (not_le.mpr hi),
      sub_zero]
    exact hp i hi
  · have hd := degree_modByMonic_lt p (monic_X_pow n)
    rw [degree_X_pow] at hd
    rw [coeff_eq_zero_of_degree_lt (hd.trans_le (by exact_mod_cast le_of_not_gt hi)), norm_zero]
    exact hL

lemma divide_at {c : K} (hc : ‖c‖ ≤ 1) (hL : 0 ≤ L) (hp : Jet (taylor (-c) p) n L) :
    ∃ f r : Polynomial K, p = (X + C c)^n*f + r ∧ Bound r L ∧ f.natDegree ≤ p.natDegree := by
  let q := taylor (-c) p
  let f := q /ₘ X^n
  let r := modByMonic q (X^n)
  refine ⟨taylor c f, taylor c r, ?_, Bound.translate hc (hp.remainder hL), ?_⟩
  · rw [← taylor_X_pow, ← taylor_mul, ← map_add, add_comm]
    have he : r + X^n*f = q := modByMonic_add_div q _
    rw [he, show q = taylor (-c) p from rfl, taylor_taylor, add_neg_cancel, taylor_zero]
  · rw [natDegree_taylor, show f = q /ₘ X^n from rfl, natDegree_divByMonic _ (monic_X_pow _),
      show q = taylor (-c) p from rfl, natDegree_taylor]
    exact Nat.sub_le _ _

lemma divide_jets (s : Finset ι) (b : ι → K) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hsep : ∀ i l, i ≠ l → ‖b i - b l‖ = 1) (hL : 0 ≤ L)
    (hq : ∀ i ∈ s, Jet (taylor (-b i) q) a L) :
    ∃ f r : Polynomial K, q = (∏ i ∈ s, (X + C (b i)))^a * f + r ∧
      Bound r L ∧ f.natDegree ≤ q.natDegree := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    refine ⟨q,0,by simp,?_,le_rfl⟩
    intro i
    rw [coeff_zero,norm_zero]
    exact hL
  | insert i s hi ih =>
    obtain ⟨q',r,he,hr,hq'⟩ := divide_at (hb i) hL (hq i (mem_insert_self _ _))
    have hq'' (l : ι) (hl : l ∈ s) : Jet (taylor (-b l) q') a L := by
      have hf := (hq l (mem_insert_of_mem hl)).sub ((hr.translate
        (show ‖-b l‖ ≤ 1 by rw [norm_neg]; exact hb _)).jet a)
      rw [he, map_add, add_sub_cancel_right, taylor_mul, taylor_pow, map_add, taylor_X,
        taylor_C, add_assoc, ← map_add, add_comm (-b l), ← sub_eq_add_neg] at hf
      have hu := hsep i l (fun h => hi (h.symm ▸ hl))
      refine Jet.cancel_unit ((Bound.var.add (Bound.const hu.le)).pow a) ?_ hf
      change ‖constantCoeff ((X + C (b i - b l))^a)‖ = 1
      rw [map_pow,norm_pow]
      simp [hu]
    obtain ⟨f,r',he',hr',hf⟩ := ih hq''
    refine ⟨f,(X + C (b i))^a * r' + r, ?_,
      (Bound.mul_left ((Bound.var.add (Bound.const (hb i))).pow a) hr').add hr, hf.trans hq'⟩
    rw [he,he',prod_insert hi,mul_pow,mul_add,mul_assoc,add_assoc]

def formOp (G : Polynomial K) (a : ℕ) (q : Polynomial K) :=
  G * derivative q + C (1/2 - (a:K)) * derivative G * q

lemma formOp_taylor (G q : Polynomial K) (a : ℕ) (c : K) :
    taylor c (formOp G a q) = formOp (taylor c G) a (taylor c q) := by
  simp only [formOp, map_add, taylor_mul, taylor_C, taylor_derivative]

lemma formOp_factor (U q : Polynomial K) (a : ℕ) :
    formOp (X*U) a q = logOp U (1/2 - (a:K)) (1/2 - (a:K)) q := by
  rw [formOp, logOp, euler, derivative_mul, derivative_X]
  ring

lemma formOp_jet {G v : Polynomial K} {c : K} (hc : ‖c‖ ≤ 1)
    (he : taylor (-c) G = X * U) (hU : Bound U 1) (hu : ‖U.coeff 0‖ = 1)
    (hp : Bound (formOp G a q + G^a * v) L) :
    Jet (taylor (-c) q) a ((2*(a:ℝ)+1)*L) := by
  obtain ⟨N,hN⟩ := half_near a (2*(a:ℝ)+1)
  refine log_jet hU hu (by positivity) hp.nonneg (finite_inverse a) N hN ?_
  have hh := hp.translate (show ‖-c‖ ≤ 1 by rw [norm_neg]; exact hc)
  rw [map_add, formOp_taylor, taylor_mul, taylor_pow, he, formOp_factor,
    mul_pow, mul_assoc] at hh
  intro i hi
  have hi' := hh i
  rw [coeff_add, coeff_X_pow_mul', ite_eq_right (not_le.mpr hi), add_zero] at hi'
  exact hi'

def rootProd [Fintype ι] (b : ι → K) : Polynomial K := ∏ i, (X + C (b i))

lemma rootProd_monic [Fintype ι] (b : ι → K) : (rootProd b).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

lemma rootProd_degree [Fintype ι] (b : ι → K) : (rootProd b).natDegree = Fintype.card ι := by
  rw [rootProd, natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
  simp

lemma rootProd_bound [Fintype ι] {b : ι → K} (hb : ∀ i, ‖b i‖ ≤ 1) :
    Bound (rootProd b) 1 :=
  Bound.prod univ _ (fun i _ => Bound.var.add (Bound.const (hb i)))

lemma local_rootProd [Fintype ι] (b : ι → K) (i : ι)
    (hsep : ∀ i l, i ≠ l → ‖b i - b l‖ = 1) :
    ∃ U : Polynomial K, taylor (-b i) (rootProd b) = X * U ∧
      Bound U 1 ∧ ‖U.coeff 0‖ = 1 := by
  let U := ∏ l ∈ univ.erase i, (X + C (b l - b i))
  refine ⟨U,?_,?_,?_⟩
  · rw [rootProd, ← mul_prod_erase univ (fun l => X + C (b l)) (mem_univ i),
      taylor_mul, map_add, taylor_X, taylor_C, add_assoc, ← map_add,
      neg_add_cancel, map_zero, add_zero]
    congr 1
    change taylorAlgHom (-b i) _ = U
    rw [map_prod]
    refine prod_congr rfl fun l _ => ?_
    change taylor (-b i) (X + C (b l)) = _
    rw [map_add,taylor_X,taylor_C,add_assoc,← map_add, add_comm (-b i),
      ← sub_eq_add_neg]
  · exact Bound.prod _ _ (fun l hl =>
      Bound.var.add (Bound.const (hsep l i (mem_erase.mp hl).1).le))
  · change ‖constantCoeff U‖ = 1
    rw [show U = ∏ l ∈ univ.erase i, (X + C (b l - b i)) from rfl,map_prod,norm_prod]
    refine prod_eq_one fun l hl => ?_
    simp [hsep l i (mem_erase.mp hl).1]

lemma finite_part [Fintype ι] {b : ι → K} {v : Polynomial K} (hb : ∀ i, ‖b i‖ ≤ 1)
    (hsep : ∀ i l, i ≠ l → ‖b i - b l‖ = 1)
    (hp : Bound (formOp (rootProd b) a q + (rootProd b)^a * v) L) :
    ∃ f r : Polynomial K, q = (rootProd b)^a * f + r ∧
      Bound r ((2*(a:ℝ)+1)*L) ∧ f.natDegree ≤ q.natDegree := by
  refine divide_jets univ b hb hsep (mul_nonneg (by positivity) hp.nonneg) (fun i _ => ?_)
  obtain ⟨U,he,hU,hu⟩ := local_rootProd b i hsep
  exact formOp_jet (hb i) he hU hu hp

end
end FullMoment.Kummer

namespace FullMoment.Kummer
open Polynomial Finset Dwork FullMoment.Germ
open scoped Classical
noncomputable section

variable {G p q v : Polynomial K} {L : ℝ} {e n : ℕ}

lemma Bound.reflect (hp : Bound p L) (n : ℕ) : Bound (Polynomial.reflect n p) L := by
  intro i
  rw [coeff_reflect]
  exact hp _

lemma Bound.cancel_monic (hG : Bound G 1) (hm : G.Monic) (hp : Bound (G*p) L) :
    Bound p L := by
  have hr := hp.reflect (G.natDegree+p.natDegree)
  rw [reflect_mul _ _ le_rfl le_rfl] at hr
  have h0 : ‖(Polynomial.reflect G.natDegree G).coeff 0‖ = 1 := by
    rw [coeff_reflect, revAt_zero, hm.coeff_natDegree, norm_one]
  have hf : Bound (Polynomial.reflect p.natDegree p) L := fun i =>
    (hr.jet (i+1)).cancel_unit (hG.reflect _) h0 i (Nat.lt_succ_self i)
  simpa only [reflect_reflect] using hf.reflect p.natDegree

lemma theta_coeff (q : Polynomial K) (i : ℕ) :
    (X * derivative q).coeff i = (i:K) * q.coeff i := by
  simpa [euler] using euler_coeff 0 q i

lemma theta_degree (hq : q.natDegree ≤ n) : (X * derivative q).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [theta_coeff, coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi), mul_zero]

lemma theta_reflect (hq : q.natDegree ≤ n) :
    reflect n (X * derivative q) = C (n:K) * reflect n q - X * derivative (reflect n q) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [coeff_reflect, theta_coeff, coeff_sub, coeff_C_mul, theta_coeff, coeff_reflect]
  by_cases hi : i ≤ n
  · rw [revAt_le hi, Nat.cast_sub hi, sub_mul]
  · rw [revAt_eq_self_of_lt (lt_of_not_ge hi),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt (lt_of_not_ge hi)), mul_zero, mul_zero, sub_zero]

lemma formOp_reflect (hG : G.natDegree ≤ e) (hq : q.natDegree ≤ n) :
    reflect (e+n) (X * formOp G 0 q) =
      -logOp (reflect e G) (-((n:K)+(e:K)/2)) (1/2) (reflect n q) := by
  have he : X * formOp G 0 q =
      G * (X * derivative q) + C (1/2 : K) * ((X * derivative G) * q) := by
    rw [formOp, Nat.cast_zero, sub_zero]
    ring
  rw [he, reflect_add, reflect_C_mul, reflect_mul _ _ hG (theta_degree hq),
    reflect_mul _ _ (theta_degree hG) hq, theta_reflect hq, theta_reflect hG,
    logOp, euler, map_neg, map_add, show C ((e:K)/2) = C (1/2:K) * C (e:K) by
      rw [← map_mul]; congr 1; ring]
  ring

lemma jet_reflect (hq : q.natDegree ≤ n) (hL : 0 ≤ L) (hp : Jet (reflect n q) (n+1) L) :
    Bound q L := by
  intro i
  by_cases hi : i ≤ n
  · have h := hp (revAt n i) (by rw [revAt_le hi]; omega)
    rwa [coeff_reflect, revAt_invol] at h
  rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt (lt_of_not_ge hi)), norm_zero]
  exact hL

lemma infinite_part (hG : Bound G 1) (hm : G.Monic) (hdeg : G.natDegree = e) (he : 0 < e)
    (hq : q.natDegree ≤ n) (hv : v.degree < ((e-1:ℕ) : WithBot ℕ))
    (hp : Bound (formOp G 0 q + v) L) : Bound q ((2*(n:ℝ)+e+1)*L) := by
  have hu : ‖(reflect e G).coeff 0‖ = 1 := by
    rw [coeff_reflect, revAt_zero, ← hdeg, hm.coeff_natDegree, norm_one]
  obtain ⟨N,hN⟩ := half_near 0 (2*(n:ℝ)+e+1)
  rw [Nat.cast_zero, sub_zero] at hN
  refine jet_reflect hq (mul_nonneg (by positivity) hp.nonneg)
    (log_jet (hG.reflect e) hu (by positivity) hp.nonneg (infinite_inverse n e · he) N hN ?_)
  have ht := (Bound.mul_left Bound.var hp).reflect (e+n)
  rw [mul_add, reflect_add, formOp_reflect hdeg.le hq] at ht
  intro i hi
  have ha := ht i
  have hz : (X * v).coeff (revAt (e+n) i) = 0 := by
    rw [revAt_le (by omega : i ≤ e+n)]
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show e+n-i ≠ 0 by omega)
    rw [hl, coeff_X_mul]
    exact coeff_eq_zero_of_degree_lt (hv.trans_le
      (by exact_mod_cast (show e - 1 ≤ l by omega)))
  rw [coeff_add, coeff_reflect, hz, add_zero, coeff_neg, norm_neg] at ha
  exact ha

lemma formOp_add (G q r : Polynomial K) (a : ℕ) :
    formOp G a (q+r) = formOp G a q + formOp G a r := by
  rw [formOp, formOp, formOp, map_add]
  ring

lemma formOp_denom (G f : Polynomial K) (a : ℕ) :
    formOp G a (G^a*f) = G^a * formOp G 0 f := by
  cases a with
  | zero => rw [pow_zero, one_mul, one_mul]
  | succ a =>
    rw [formOp, formOp, derivative_mul, derivative_pow_succ, Nat.cast_zero, sub_zero,
      Nat.cast_add, Nat.cast_one, map_sub, pow_succ]
    ring

lemma Bound.formOp_bound (hG : Bound G 1) (hq : Bound q L) (a : ℕ) :
    Bound (formOp G a q) L := by
  have hμ : ‖1/2 - (a:K)‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_div,norm_one,norm_two_K,div_one]
    · rw [norm_neg]
      exact IsUltrametricDist.norm_natCast_le_one K _
  exact (Bound.mul_left hG hq.deriv).add
    (Bound.mul_left (Bound.mul_left (Bound.const hμ) hG.deriv) hq)

lemma two_stage_bound {ι : Type} [Fintype ι] {b : ι → K} {a : ℕ}
    (hb : ∀ i, ‖b i‖ ≤ 1) (hsep : ∀ i l, i ≠ l → ‖b i - b l‖ = 1)
    (hdeg : Fintype.card ι = e) (he : 0 < e) (hq : q.natDegree ≤ n)
    (hv : v.degree < ((e-1 : ℕ) : WithBot ℕ))
    (hp : Bound (formOp (rootProd b) a q + (rootProd b)^a * v) L) :
    Bound q ((2*(n:ℝ)+e+1)*((2*(a:ℝ)+1)*L)) ∧
    Bound v ((2*(n:ℝ)+e+1)*((2*(a:ℝ)+1)*L)) := by
  have hG := rootProd_bound hb
  have hm := rootProd_monic b
  obtain ⟨f,r,hfr,hr,hf⟩ := finite_part hb hsep hp
  have h₁ : L ≤ (2*(a:ℝ)+1)*L := le_mul_of_one_le_left hp.nonneg (by simp)
  have h₂ : (2*(a:ℝ)+1)*L ≤ (2*(n:ℝ)+e+1)*((2*(a:ℝ)+1)*L) :=
    le_mul_of_one_le_left hr.nonneg (by simp; positivity)
  have ha := (hp.mono h₁).sub (hG.formOp_bound hr a)
  rw [hfr,formOp_add,formOp_denom,add_right_comm,add_sub_cancel_right,← mul_add] at ha
  have hc := Bound.cancel_monic (hG.pow a) (hm.pow a) ha
  have hf' := infinite_part hG hm ((rootProd_degree b).trans hdeg) he (hf.trans hq) hv hc
  refine ⟨?_,?_⟩
  · rw [hfr]
    exact (Bound.mul_left (hG.pow a) hf').add (hr.mono h₂)
  · have hh := (hc.mono h₂).sub (hG.formOp_bound hf' 0)
    rw [add_sub_cancel_left] at hh
    exact hh

def jetLoss (e a b : ℕ) : ℝ := (2*(a:ℝ)+1)*(2*(e:ℝ)*(a+b+1)+1)

theorem coefficient_bound {ι : Type} [Fintype ι] {u : ι → K} {a b : ℕ}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hsep : ∀ i l, i ≠ l → ‖u i - u l‖ = 1)
    (hcard : Fintype.card ι = e) (he : 0 < e)
    (hG : G = ∏ i, (X + C (u i)))
    (hq : q.degree < ((e*(a+b):ℕ) : WithBot ℕ)) (hv : v.degree < ((e-1:ℕ) : WithBot ℕ))
    (heq : p = G * derivative q + C (1/2 - (a:K)) * derivative G * q + G^a * v)
    (hp : ∀ i, ‖p.coeff i‖ ≤ L) :
    (∀ i, ‖q.coeff i‖ ≤ jetLoss e a b * L) ∧
    (∀ i, ‖v.coeff i‖ ≤ jetLoss e a b * L) := by
  have hd : q.natDegree ≤ e*(a+b) := by
    by_cases hz : q = 0
    · simp [hz]
    exact ((natDegree_lt_iff_degree_lt hz).mpr hq).le
  rw [heq,hG] at hp
  obtain ⟨hm,hn⟩ := two_stage_bound hu hsep hcard he hd hv hp
  have hL : 0 ≤ L := (norm_nonneg _).trans (hp 0)
  have hl : (2*↑(e*(a+b):ℕ)+(e:ℝ)+1)*((2*(a:ℝ)+1)*L) ≤ jetLoss e a b * L := by
    rw [jetLoss, mul_assoc, mul_left_comm]
    push_cast
    gcongr
    linarith
  exact ⟨hm.mono hl,hn.mono hl⟩

lemma jetLoss_le (e a b : ℕ) :
    jetLoss e a b ≤ 2*(2*(e:ℝ)+1)*(a+b+1)^2 := by
  have h₁ : (2*(a:ℝ)+1) ≤ 2*(a+b+1) := by linarith [Nat.cast_nonneg (α:=ℝ) b]
  have h₂ : 2*(e:ℝ)*(a+b+1)+1 ≤ (2*(e:ℝ)+1)*(a+b+1) := by
    linarith [Nat.cast_nonneg (α:=ℝ) a, Nat.cast_nonneg (α:=ℝ) b]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans (le_of_eq (by ring))

theorem coefficient_bound_nat {ι : Type} [Fintype ι] {u : ι → K} {a : ℕ}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hsep : ∀ i l, i ≠ l → ‖u i - u l‖ = 1)
    (hcard : Fintype.card ι = e) (he : 0 < e)
    (hG : G = ∏ i, (X + C (u i)))
    (hq : q.natDegree ≤ n) (hv : v.natDegree+1 < e)
    (heq : p = G * derivative q + (1/2 - (a:K)) • (derivative G * q) + G^a * v)
    (hp : ∀ i, ‖p.coeff i‖ ≤ L) :
    (∀ i, ‖q.coeff i‖ ≤ (2*(n:ℝ)+e+1)*((2*(a:ℝ)+1)*L)) ∧
    (∀ i, ‖v.coeff i‖ ≤ (2*(n:ℝ)+e+1)*((2*(a:ℝ)+1)*L)) := by
  rw [heq,hG,smul_eq_C_mul,← mul_assoc] at hp
  exact two_stage_bound hu hsep hcard he hq
    (degree_le_natDegree.trans_lt (by exact_mod_cast (show v.natDegree < e-1 by omega))) hp


end
end FullMoment.Kummer
