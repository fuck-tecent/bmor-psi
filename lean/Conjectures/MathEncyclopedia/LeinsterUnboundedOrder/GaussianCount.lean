import Mathlib

namespace LeinsterLattice

noncomputable section

set_option maxHeartbeats 0 in
abbrev BinarySpace (j : ℕ) := Fin j → ZMod 2

set_option maxHeartbeats 0 in
abbrev DimSubspace (j i : ℕ) :=
  {U : Submodule (ZMod 2) (BinarySpace j) // Module.finrank (ZMod 2) U=i}

set_option maxHeartbeats 0 in
abbrev IndependentTuple (j i : ℕ) :=
  {s : Fin i → BinarySpace j // LinearIndependent (ZMod 2) s}

set_option maxHeartbeats 0 in
def Gaussian (j i : ℕ) : ℕ :=
  Nat.card (DimSubspace j i)

set_option maxHeartbeats 0 in
def phi (j t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j+1), Gaussian j i*t^i

set_option maxHeartbeats 0 in
noncomputable def affinePolynomial (j : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (j+1),
    Polynomial.C ((Gaussian j i : ℚ)*2^(j-i))*Polynomial.X^(i+1)

set_option maxHeartbeats 0 in
theorem binary_finrank (j : ℕ) : Module.finrank (ZMod 2) (BinarySpace j)=j := by
  simp [BinarySpace]

set_option maxHeartbeats 0 in
theorem Gaussian_zero (j : ℕ) : Gaussian j 0=1 := by
  classical
  have hzero (U : Submodule (ZMod 2) (BinarySpace j)) :
      Module.finrank (ZMod 2) U=0 ↔ U=⊥ := by
    exact Submodule.finrank_eq_zero
  have he : {U : Submodule (ZMod 2) (BinarySpace j) // Module.finrank (ZMod 2) U=0} ≃
      {U : Submodule (ZMod 2) (BinarySpace j) // U=⊥} :=
    Equiv.subtypeEquivRight hzero
  haveI : Unique {U : Submodule (ZMod 2) (BinarySpace j) // U=⊥} :=
    ⟨⟨⟨⊥,rfl⟩⟩,fun U => Subtype.ext U.2⟩
  rw [Gaussian,Nat.card_congr he]
  simp

set_option maxHeartbeats 0 in
def tupleSpan {j i : ℕ} (s : IndependentTuple j i) : DimSubspace j i :=
  ⟨Submodule.span (ZMod 2) (Set.range s.1),by simpa using finrank_span_eq_card s.2⟩

set_option maxHeartbeats 0 in
theorem span_full_tuple {j i : ℕ} (U : DimSubspace j i)
    (s : {t : Fin i → U.1 // LinearIndependent (ZMod 2) t}) :
    Submodule.span (ZMod 2) (Set.range (fun k => (s.1 k : BinarySpace j)))=U.1 := by
  have hli : LinearIndependent (ZMod 2) (fun k => (s.1 k : BinarySpace j)) :=
    s.2.map' U.1.subtype (LinearMap.ker_eq_bot.mpr U.1.subtype_injective)
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact (s.1 k).2
  · rw [show Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range (fun k => (s.1 k : BinarySpace j))))=i by
      simpa using finrank_span_eq_card hli]
    exact U.2.symm

set_option maxHeartbeats 0 in
def tupleSpanFiberEquiv {j i : ℕ} (U : DimSubspace j i) :
    {s : IndependentTuple j i // tupleSpan s=U} ≃
      {t : Fin i → U.1 // LinearIndependent (ZMod 2) t} where
  toFun s := by
    have hU : Submodule.span (ZMod 2) (Set.range s.1.1)=U.1 := congrArg Subtype.val s.2
    have hm : ∀ k, s.1.1 k∈U.1 := by
      intro k
      rw [← hU]
      exact Submodule.subset_span ⟨k,rfl⟩
    exact ⟨Set.codRestrict s.1.1 U.1 hm,s.1.2.codRestrict U.1 hm⟩
  invFun t := by
    let s : IndependentTuple j i :=
      ⟨fun k => (t.1 k : BinarySpace j),
        t.2.map' U.1.subtype (LinearMap.ker_eq_bot.mpr U.1.subtype_injective)⟩
    refine ⟨s,?_⟩
    exact Subtype.ext (span_full_tuple U t)
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    rfl
  right_inv t := by
    apply Subtype.ext
    funext k
    apply Subtype.ext
    rfl

set_option maxHeartbeats 0 in
theorem Gaussian_mul_ordered_bases (j i : ℕ) (hi : i≤j) :
    Gaussian j i*(∏ k : Fin i, (2^i-2^(k : ℕ)))=
      ∏ k : Fin i, (2^j-2^(k : ℕ)) := by
  classical
  letI : Fintype (DimSubspace j i) := Fintype.ofFinite _
  have hcard : Nat.card (IndependentTuple j i)=
      ∑ U : DimSubspace j i, Nat.card {t : Fin i → U.1 // LinearIndependent (ZMod 2) t} := by
    rw [← Nat.card_sigma]
    apply Nat.card_congr
    exact (Equiv.sigmaFiberEquiv (@tupleSpan j i)).symm.trans
      (Equiv.sigmaCongrRight tupleSpanFiberEquiv)
  have hfiber (U : DimSubspace j i) :
      Nat.card {t : Fin i → U.1 // LinearIndependent (ZMod 2) t}=
        ∏ k : Fin i, (2^i-2^(k : ℕ)) := by
    simpa only [U.2,ZMod.card] using
      (card_linearIndependent (K := ZMod 2) (V := U.1) (k := i) (by rw [U.2]))
  have hamb : Nat.card (IndependentTuple j i)=∏ k : Fin i, (2^j-2^(k : ℕ)) := by
    simpa only [binary_finrank,ZMod.card] using
      (card_linearIndependent (K := ZMod 2) (V := BinarySpace j) (k := i) (by rw [binary_finrank]; exact hi))
  rw [hamb] at hcard
  simp_rw [hfiber] at hcard
  simpa [Gaussian,Nat.card_eq_fintype_card] using hcard.symm


set_option maxHeartbeats 0 in
def qFactorial (n : ℕ) : ℕ := ∏ k : Fin n, (2^((k : ℕ)+1)-1)

set_option maxHeartbeats 0 in
def qFalling (j i : ℕ) : ℕ := ∏ k : Fin i, (2^(j-(k : ℕ))-1)

@[simp] theorem qFactorial_zero : qFactorial 0=1 := by simp [qFactorial]

set_option maxHeartbeats 0 in
theorem qFactorial_succ (n : ℕ) : qFactorial (n+1)=(2^(n+1)-1)*qFactorial n := by
  simp [qFactorial,Fin.prod_univ_castSucc,mul_comm]

set_option maxHeartbeats 0 in
theorem qFactorial_pos (n : ℕ) : 0<qFactorial n := by
  apply Finset.prod_pos
  intro k _
  exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1<(2 : ℕ)) (by omega))

set_option maxHeartbeats 0 in
theorem qFalling_succ (j i : ℕ) :
    qFalling (j+1) (i+1)=(2^(j+1)-1)*qFalling j i := by
  simp only [qFalling,Fin.prod_univ_succ,Fin.val_zero,Nat.sub_zero,Fin.val_succ,
    Nat.add_sub_add_right]

set_option maxHeartbeats 0 in
theorem qFalling_mul_factorial (j i : ℕ) (hi : i≤j) :
    qFalling j i*qFactorial (j-i)=qFactorial j := by
  induction j generalizing i with
  | zero =>
    have hi0 : i=0 := by omega
    subst i
    simp [qFalling]
  | succ j ih =>
    cases i with
    | zero => simp [qFalling]
    | succ i =>
      have hi' : i≤j := by omega
      rw [show j+1-(i+1)=j-i by omega,qFalling_succ,qFactorial_succ]
      rw [mul_assoc,ih i hi']

set_option maxHeartbeats 0 in
theorem qFalling_self (i : ℕ) : qFalling i i=qFactorial i := by
  simpa using qFalling_mul_factorial i i (le_refl i)

set_option maxHeartbeats 0 in
theorem ordered_bases_factorization (j i : ℕ) (hi : i≤j) :
    (∏ k : Fin i, (2^j-2^(k : ℕ)))=
      (∏ k : Fin i, 2^(k : ℕ))*qFalling j i := by
  rw [qFalling,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  have hk : (k : ℕ)≤j := by omega
  rw [Nat.mul_sub_left_distrib,← pow_add,show (k : ℕ)+(j-(k : ℕ))=j by omega,mul_one]

set_option maxHeartbeats 0 in
theorem Gaussian_mul_qFactorial (j i : ℕ) (hi : i≤j) :
    Gaussian j i*qFactorial i=qFalling j i := by
  have h := Gaussian_mul_ordered_bases j i hi
  rw [ordered_bases_factorization j i hi,ordered_bases_factorization i i (le_refl i),qFalling_self] at h
  have hp : 0<∏ k : Fin i, (2 : ℕ)^(k : ℕ) := by positivity
  apply Nat.eq_of_mul_eq_mul_left hp
  nlinarith only [h]

set_option maxHeartbeats 0 in
theorem Gaussian_factorial_identity (j i : ℕ) (hi : i≤j) :
    Gaussian j i*qFactorial i*qFactorial (j-i)=qFactorial j := by
  rw [Gaussian_mul_qFactorial j i hi]
  exact qFalling_mul_factorial j i hi

set_option maxHeartbeats 0 in
theorem Gaussian_symmetry (j i : ℕ) (hi : i≤j) : Gaussian j i=Gaussian j (j-i) := by
  have h1 := Gaussian_factorial_identity j i hi
  have h2 := Gaussian_factorial_identity j (j-i) (by omega)
  rw [show j-(j-i)=i by omega] at h2
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (qFactorial_pos i) (qFactorial_pos (j-i)))
  nlinarith only [h1,h2]

set_option maxHeartbeats 0 in
theorem Gaussian_self (j : ℕ) : Gaussian j j=1 := by
  rw [Gaussian_symmetry j j (le_refl j)]
  simp [Gaussian_zero]

set_option maxHeartbeats 0 in
theorem Gaussian_positive (j i : ℕ) (hi : i≤j) : 0<Gaussian j i := by
  have h := Gaussian_factorial_identity j i hi
  have hp := qFactorial_pos j
  by_contra hn
  have hz : Gaussian j i=0 := by omega
  rw [hz] at h
  simp at h
  omega


@[simp] theorem phi_zero (t : ℕ) : phi 0 t=1 := by simp [phi,Gaussian_zero]

set_option maxHeartbeats 0 in
@[simp] theorem phi_one (t : ℕ) : phi 1 t=1+t := by
  simp [phi,Finset.sum_range_succ,Gaussian_zero,Gaussian_self]

set_option maxHeartbeats 0 in
theorem phi_odd (j t : ℕ) (ht : Even t) : Odd (phi j t) := by
  have htz : (t : ZMod 2)=0 := ht.natCast_zmod_two
  have hz : (phi j t : ZMod 2)=1 := by
    simp only [phi,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
    rw [htz,Finset.sum_eq_single 0]
    · simp [Gaussian_zero]
    · intro i hi hi0
      rw [zero_pow hi0,mul_zero]
    · intro h0
      exact (h0 (Finset.mem_range.mpr (by omega))).elim
  apply Nat.odd_iff.mpr
  have hv := congrArg ZMod.val hz
  simpa [show (1 : ZMod 2).val=1 by decide] using hv


set_option maxHeartbeats 0 in
theorem affine_eval_reciprocal_mul (j q : ℕ) (hq : 0<q) :
    (affinePolynomial j).eval (1/(q : ℚ))*(q : ℚ)^(j+1)=(phi j (2*q) : ℚ) := by
  have hqQ : (q : ℚ)≠0 := by exact_mod_cast (show q≠0 by omega)
  simp only [affinePolynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Finset.sum_mul]
  have ht (i : ℕ) (hi : i∈Finset.range (j+1)) :
      (Gaussian j i : ℚ)*2^(j-i)*(1/(q : ℚ))^(i+1)*(q : ℚ)^(j+1)=
        (Gaussian j i : ℚ)*((2*q : ℕ) : ℚ)^(j-i) := by
    have hij : i≤j := by simp only [Finset.mem_range] at hi; omega
    have hp : (q : ℚ)^(j+1)=(q : ℚ)^(i+1)*(q : ℚ)^(j-i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp,one_div_pow]
    push_cast
    rw [mul_pow]
    field_simp [hqQ] <;> ring
  calc
    _ = ∑ i ∈ Finset.range (j+1), (Gaussian j i : ℚ)*((2*q : ℕ) : ℚ)^(j-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact ht i hi
    _ = ∑ i ∈ Finset.range (j+1), (Gaussian j (j-i) : ℚ)*((2*q : ℕ) : ℚ)^(j-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Gaussian_symmetry j i (by simp only [Finset.mem_range] at hi; omega)]
    _ = ∑ i ∈ Finset.range (j+1), (Gaussian j i : ℚ)*((2*q : ℕ) : ℚ)^i := by
      simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect
        (fun i => (Gaussian j i : ℚ)*((2*q : ℕ) : ℚ)^i) (j+1)
    _ = _ := by simp only [phi,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

set_option maxHeartbeats 0 in
theorem affine_eval_one (j : ℕ) : (affinePolynomial j).eval 1=(phi j 2 : ℚ) := by
  simpa using affine_eval_reciprocal_mul j 1 (by omega)

set_option maxHeartbeats 0 in
theorem affine_eval_half (j : ℕ) :
    (affinePolynomial j).eval (1/2)=(phi j 4 : ℚ)/2^(j+1) := by
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℚ)≠0))).mpr
  simpa using affine_eval_reciprocal_mul j 2 (by omega)

set_option maxHeartbeats 0 in
def evalVector (j : ℕ) : ℚ × ℚ :=
  ((phi j 4 : ℚ)/2^(j+1),(phi j 2 : ℚ))

@[simp] theorem evalVector_zero : evalVector 0=(1/2,1) := by simp [evalVector]
@[simp] theorem evalVector_one : evalVector 1=(5/4,3) := by norm_num [evalVector]


set_option maxHeartbeats 0 in
def binaryProduct (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (1-(1/2 : ℝ)^(k+1))

set_option maxHeartbeats 0 in
def normalizedFalling (j i : ℕ) : ℝ :=
  ∏ k : Fin i, (1-(1/2 : ℝ)^(j-(k : ℕ)))

set_option maxHeartbeats 0 in
theorem binaryProduct_succ (n : ℕ) :
    binaryProduct (n+1)=binaryProduct n*(1-(1/2 : ℝ)^(n+1)) := by
  exact Finset.prod_range_succ _ n

set_option maxHeartbeats 0 in
theorem half_power_le_one (n : ℕ) : (1/2 : ℝ)^n≤1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

set_option maxHeartbeats 0 in
theorem binaryProduct_lower_aux (n : ℕ) :
    1/4+(1/2 : ℝ)^(n+2)≤binaryProduct (n+1) := by
  induction n with
  | zero => norm_num [binaryProduct]
  | succ n ih =>
    have hp : 0≤(1/2 : ℝ)^(n+2) := by positivity
    have hle : (1/2 : ℝ)^(n+2)≤1/4 := by
      have h := half_power_le_one n
      rw [pow_add]
      norm_num
      nlinarith only [h]
    have hm := mul_le_mul_of_nonneg_right ih (show 0≤1-(1/2 : ℝ)^(n+2) by linarith)
    rw [show n+1+1=n+2 by omega,binaryProduct_succ]
    rw [show n+1+2=(n+2)+1 by omega,pow_succ]
    nlinarith only [hm,hp,hle,mul_nonneg hp (sub_nonneg.mpr hle)]

set_option maxHeartbeats 0 in
theorem binaryProduct_bounds (n : ℕ) : 1/4≤binaryProduct n ∧ binaryProduct n≤1 := by
  constructor
  · cases n with
    | zero => norm_num [binaryProduct]
    | succ n =>
      have h := binaryProduct_lower_aux n
      have hp : 0≤(1/2 : ℝ)^(n+2) := by positivity
      linarith
  · apply Finset.prod_le_one₀
    · intro k _; linarith [half_power_le_one (k+1)]
    · intro k _; linarith [show 0≤(1/2 : ℝ)^(k+1) by positivity]

set_option maxHeartbeats 0 in
theorem normalizedFalling_self (i : ℕ) : normalizedFalling i i=binaryProduct i := by
  change (∏ k : Fin i, (fun n : ℕ => 1-(1/2 : ℝ)^(i-n)) (k : ℕ))=binaryProduct i
  rw [Fin.prod_univ_eq_prod_range (fun n : ℕ => 1-(1/2 : ℝ)^(i-n)) i]
  change (∏ k ∈ Finset.range i, (1-(1/2 : ℝ)^(i-k)))=binaryProduct i
  calc
    _ = (∏ k ∈ Finset.range i, (1-(1/2 : ℝ)^((i-1-k)+1))) := by
      apply Finset.prod_congr rfl
      intro k hk
      have hk' : k < i := Finset.mem_range.mp hk
      rw [show i-k=(i-1-k)+1 by omega]
    _ = _ := Finset.prod_range_reflect (fun k => 1-(1/2 : ℝ)^(k+1)) i

set_option maxHeartbeats 0 in
theorem normalizedFalling_bounds (j i : ℕ) (hi : i≤j) :
    1/4≤normalizedFalling j i ∧ normalizedFalling j i≤1 := by
  have hself : normalizedFalling i i≤normalizedFalling j i := by
    apply Finset.prod_le_prod₀
    · intro k _; linarith [half_power_le_one (i-(k : ℕ))]
    · intro k _
      have he : i-(k : ℕ)≤j-(k : ℕ) := by omega
      have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ)≤1/2)
        (by norm_num : (1/2 : ℝ)≤1) he
      linarith
  constructor
  · rw [normalizedFalling_self] at hself
    exact le_trans (binaryProduct_bounds i).1 hself
  · apply Finset.prod_le_one₀
    · intro k _; linarith [half_power_le_one (j-(k : ℕ))]
    · intro k _; linarith [show 0≤(1/2 : ℝ)^(j-(k : ℕ)) by positivity]

set_option maxHeartbeats 0 in
theorem ordered_bases_normalized (j i : ℕ) (hi : i≤j) :
    ((∏ k : Fin i, (2^j-2^(k : ℕ)) : ℕ) : ℝ)=
      (2 : ℝ)^(j*i)*normalizedFalling j i := by
  have ht (k : Fin i) : ((2^j-2^(k : ℕ) : ℕ) : ℝ)=
      (2 : ℝ)^j*(1-(1/2 : ℝ)^(j-(k : ℕ))) := by
    have hk : (k : ℕ)≤j := by omega
    have hpow : (2 : ℕ)^(k : ℕ)≤2^j := Nat.pow_le_pow_right (by decide) hk
    rw [Nat.cast_sub hpow]
    push_cast
    rw [one_div_pow]
    have hp : (2 : ℝ)^j=(2 : ℝ)^(k : ℕ)*2^(j-(k : ℕ)) := by
      rw [← pow_add,show (k : ℕ)+(j-(k : ℕ))=j by omega]
    rw [hp]
    field_simp <;> ring
  push_cast
  simp_rw [ht]
  rw [Finset.prod_mul_distrib,normalizedFalling]
  simp [← pow_mul]

set_option maxHeartbeats 0 in
theorem Gaussian_normalized_identity (j i : ℕ) (hi : i≤j) :
    (Gaussian j i : ℝ)*normalizedFalling i i=
      (2 : ℝ)^(i*(j-i))*normalizedFalling j i := by
  have h := Gaussian_mul_ordered_bases j i hi
  have hR : (Gaussian j i : ℝ)*((∏ k : Fin i, (2^i-2^(k : ℕ)) : ℕ) : ℝ)=
      ((∏ k : Fin i, (2^j-2^(k : ℕ)) : ℕ) : ℝ) := by exact_mod_cast h
  rw [ordered_bases_normalized i i (le_refl i),ordered_bases_normalized j i hi] at hR
  have he : (2 : ℝ)^(j*i)=(2 : ℝ)^(i*i)*2^(i*(j-i)) := by
    rw [← pow_add]
    congr 1
    nlinarith [Nat.sub_add_cancel hi]
  rw [he] at hR
  apply mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ)≠0))
  nlinarith only [hR]

 
set_option maxHeartbeats 0 in
theorem Gaussian_bounds (j i : ℕ) (hi : i≤j) :
    (1/4 : ℝ)*2^(i*(j-i))≤(Gaussian j i : ℝ) ∧
      (Gaussian j i : ℝ)≤4*(2 : ℝ)^(i*(j-i)) := by
  have he := Gaussian_normalized_identity j i hi
  have h1 := normalizedFalling_bounds i i (le_refl i)
  have h2 := normalizedFalling_bounds j i hi
  have hG : (0 : ℝ)≤Gaussian j i := by positivity
  have hP : (0 : ℝ)≤(2 : ℝ)^(i*(j-i)) := by positivity
  have hm1 := mul_le_mul_of_nonneg_left h1.2 hG
  have hm2 := mul_le_mul_of_nonneg_left h2.1 hP
  have hm3 := mul_le_mul_of_nonneg_left h1.1 hG
  have hm4 := mul_le_mul_of_nonneg_left h2.2 hP
  constructor <;> nlinarith only [he,hm1,hm2,hm3,hm4]


set_option maxHeartbeats 0 in
def center (j a : ℕ) : ℕ := (j+a)/2
set_option maxHeartbeats 0 in
def peak (j a : ℕ) : ℕ := center j a*(j-center j a)+a*center j a

set_option maxHeartbeats 0 in
theorem center_le (j a : ℕ) (ha : a≤j) : center j a≤j := by dsimp [center]; omega

set_option maxHeartbeats 0 in
theorem exponent_gap (j a i : ℕ) (ha : a≤j) (hi : i≤j) :
    i*(j-i)+a*i+Nat.dist i (center j a)≤peak j a+1 := by
  let c := center j a
  have hc : c≤j := center_le j a ha
  have hS0 : 2*c≤j+a := by dsimp [c,center]; omega
  have hS1 : j+a≤2*c+1 := by dsimp [c,center]; omega
  have hEi : ((i*(j-i)+a*i : ℕ) : ℤ)=(i : ℤ)*((j : ℤ)+(a : ℤ)-(i : ℤ)) := by
    push_cast
    rw [Nat.cast_sub hi]
    ring
  have hP : (peak j a : ℤ)=(c : ℤ)*((j : ℤ)+(a : ℤ)-(c : ℤ)) := by
    change ((c*(j-c)+a*c : ℕ) : ℤ)=_
    push_cast
    rw [Nat.cast_sub hc]
    ring
  have ht : ((i*(j-i)+a*i : ℕ) : ℤ)+(Nat.dist i c : ℤ)≤(peak j a : ℤ)+1 := by
    by_cases hic : i≤c
    · have hd : (Nat.dist i c : ℤ)=(c : ℤ)-(i : ℤ) := by
        rw [Nat.dist_eq_sub_of_le hic,Nat.cast_sub hic]
      have hgap : (peak j a : ℤ)-((i*(j-i)+a*i : ℕ) : ℤ)=
          ((c : ℤ)-(i : ℤ))*((j : ℤ)+(a : ℤ)-(c : ℤ)-(i : ℤ)) := by rw [hP,hEi]; ring
      by_cases he : i=c
      · rw [he,Nat.dist_self]
        dsimp [peak,c]
        norm_cast
        omega
      · have hf : (1 : ℤ)≤(j : ℤ)+(a : ℤ)-(c : ℤ)-(i : ℤ) := by omega
        have hm := mul_le_mul_of_nonneg_left hf (show (0 : ℤ)≤(c : ℤ)-(i : ℤ) by omega)
        rw [hd]
        nlinarith only [hgap,hm]
    · have hci : c ≤ i := by omega
      have hd : (Nat.dist i c : ℤ)=(i : ℤ)-(c : ℤ) := by
        rw [Nat.dist_eq_sub_of_le_right hci,Nat.cast_sub hci]
      have hgap : (peak j a : ℤ)-((i*(j-i)+a*i : ℕ) : ℤ)=
          ((i : ℤ)-(c : ℤ))*((i : ℤ)+(c : ℤ)-(j : ℤ)-(a : ℤ)) := by rw [hP,hEi]; ring
      have hf : (i : ℤ)-(c : ℤ)-1≤(i : ℤ)+(c : ℤ)-(j : ℤ)-(a : ℤ) := by omega
      have hm := mul_le_mul_of_nonneg_left hf (show (0 : ℤ)≤(i : ℤ)-(c : ℤ) by omega)
      have hp := sq_nonneg ((i : ℤ)-(c : ℤ)-1)
      rw [hd]
      nlinarith only [hgap,hm,hp]
  change i*(j-i)+a*i+Nat.dist i c≤peak j a+1
  exact_mod_cast ht

set_option maxHeartbeats 0 in
theorem half_geometric_sum (n : ℕ) : (∑ i ∈ Finset.range n, (1/2 : ℝ)^i)≤2 := by
  have he : (∑ i ∈ Finset.range n, (1/2 : ℝ)^i)=2*(1-(1/2 : ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [he]
  nlinarith [show (0 : ℝ)≤(1/2 : ℝ)^n by positivity]

set_option maxHeartbeats 0 in
theorem half_distance_sum (j c : ℕ) (hc : c≤j) :
    (∑ i ∈ Finset.range (j+1), (1/2 : ℝ)^(Nat.dist i c))≤4 := by
  have hfirst : (∑ i ∈ Finset.range (c+1), (1/2 : ℝ)^(Nat.dist i c))=
      ∑ i ∈ Finset.range (c+1), (1/2 : ℝ)^i := by
    calc
      _ = ∑ i ∈ Finset.range (c+1), (1/2 : ℝ)^(c-i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Nat.dist_eq_sub_of_le (by simp only [Finset.mem_range] at hi; omega)]
      _ = _ := by simpa only [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun i => (1/2 : ℝ)^i) (c+1)
  have hsecond : (∑ i ∈ Finset.range (j-c), (1/2 : ℝ)^(Nat.dist (c+1+i) c))≤
      ∑ i ∈ Finset.range (j-c), (1/2 : ℝ)^i := by
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.dist_eq_sub_of_le_right (by omega),show c+1+i-c=i+1 by omega,pow_succ]
    nlinarith [show (0 : ℝ)≤(1/2 : ℝ)^i by positivity]
  rw [show j+1=(c+1)+(j-c) by omega,Finset.sum_range_add,hfirst]
  linarith [half_geometric_sum (c+1),half_geometric_sum (j-c)]

set_option maxHeartbeats 0 in
theorem exponent_power_bound (j a i : ℕ) (ha : a≤j) (hi : i≤j) :
    (2 : ℝ)^(i*(j-i)+a*i)≤(2 : ℝ)^(peak j a+1)*(1/2 : ℝ)^(Nat.dist i (center j a)) := by
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2) (exponent_gap j a i ha hi)
  rw [pow_add] at h
  rw [one_div_pow,mul_one_div]
  apply (le_div_iff₀ (show (0 : ℝ)<(2 : ℝ)^(Nat.dist i (center j a)) by positivity)).mpr
  exact h

 
set_option maxHeartbeats 0 in
theorem phi_growth_peak (j a : ℕ) (ha : a≤j) :
    (1/4 : ℝ)*2^(peak j a)≤(phi j (2^a) : ℝ) ∧
      (phi j (2^a) : ℝ)≤32*(2 : ℝ)^(peak j a) := by
  have hphi : (phi j (2^a) : ℝ)=
      ∑ i ∈ Finset.range (j+1), (Gaussian j i : ℝ)*(2 : ℝ)^(a*i) := by
    simp only [phi,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  have hc : center j a≤j := center_le j a ha
  constructor
  · have hG := (Gaussian_bounds j (center j a) hc).1
    have hm := mul_le_mul_of_nonneg_right hG
      (show (0 : ℝ)≤(2 : ℝ)^(a*center j a) by positivity)
    have hterm : (Gaussian j (center j a) : ℝ)*(2 : ℝ)^(a*center j a)≤
        ∑ i ∈ Finset.range (j+1), (Gaussian j i : ℝ)*(2 : ℝ)^(a*i) := by
      exact Finset.single_le_sum (s := Finset.range (j+1))
        (f := fun i : ℕ => (Gaussian j i : ℝ)*(2 : ℝ)^(a*i)) (fun i _ => by positivity)
        (Finset.mem_range.mpr (show center j a<j+1 by omega))
    rw [hphi]
    have hp : (2 : ℝ)^(peak j a)=
        (2 : ℝ)^(center j a*(j-center j a))*(2 : ℝ)^(a*center j a) := by rw [← pow_add]; rfl
    rw [hp]
    nlinarith only [hm,hterm]
  · have ht (i : ℕ) (hi : i∈Finset.range (j+1)) :
        (Gaussian j i : ℝ)*(2 : ℝ)^(a*i)≤
          (4*(2 : ℝ)^(peak j a+1))*(1/2 : ℝ)^(Nat.dist i (center j a)) := by
      have hij : i≤j := by simp only [Finset.mem_range] at hi; omega
      have hG := (Gaussian_bounds j i hij).2
      calc
        _ ≤ (4*(2 : ℝ)^(i*(j-i)))*(2 : ℝ)^(a*i) :=
          mul_le_mul_of_nonneg_right hG (by positivity)
        _ = 4*(2 : ℝ)^(i*(j-i)+a*i) := by rw [pow_add]; ring
        _ ≤ 4*((2 : ℝ)^(peak j a+1)*(1/2 : ℝ)^(Nat.dist i (center j a))) :=
          mul_le_mul_of_nonneg_left (exponent_power_bound j a i ha hij) (by norm_num)
        _ = _ := by ring
    have hs := Finset.sum_le_sum ht
    rw [← Finset.mul_sum] at hs
    have hd := half_distance_sum j (center j a) hc
    have hm := mul_le_mul_of_nonneg_left hd (show (0 : ℝ)≤4*(2 : ℝ)^(peak j a+1) by positivity)
    rw [hphi]
    rw [pow_succ] at hm hs
    nlinarith only [hs,hm]


set_option maxHeartbeats 0 in
theorem peak_eq_square_div (j a : ℕ) (ha : a≤j) : peak j a=(j+a)^2/4 := by
  let c := center j a
  let r := (j+a) % 2
  have hc : c≤j := center_le j a ha
  have hS : j+a=2*c+r := by dsimp [c,r,center]; omega
  have hr : r=0 ∨ r=1 := by dsimp [r]; omega
  have hP : peak j a=c*(j+a-c) := by
    change c*(j-c)+a*c=c*(j+a-c)
    rw [show j+a-c=(j-c)+a by omega]
    ring
  have hI : 4*peak j a+r^2=(j+a)^2 := by
    rw [hP,show j+a-c=c+r by omega,hS]
    ring
  have hb : 4*peak j a≤(j+a)^2 ∧ (j+a)^2<4*(peak j a+1) := by
    rcases hr with h0|h1
    · rw [h0] at hI
      norm_num at hI
      constructor <;> omega
    · rw [h1] at hI
      norm_num at hI
      constructor <;> omega
  omega

set_option maxHeartbeats 0 in
theorem phi_growth_square (j a : ℕ) (ha : a≤j) :
    (1/4 : ℝ)*2^((j+a)^2/4)≤(phi j (2^a) : ℝ) ∧
      (phi j (2^a) : ℝ)≤32*(2 : ℝ)^((j+a)^2/4) := by
  simpa only [peak_eq_square_div j a ha] using phi_growth_peak j a ha

set_option maxHeartbeats 0 in
def degreeX (j : ℕ) : ℕ := j^2/4
set_option maxHeartbeats 0 in
def degreeY (j : ℕ) : ℕ := (j+1)^2/4
set_option maxHeartbeats 0 in
def degreeRatio (j : ℕ) : ℕ := (j+1)/2

set_option maxHeartbeats 0 in
def Xcoord (j : ℕ) : ℝ := ((evalVector j).1 : ℝ)
set_option maxHeartbeats 0 in
def Ycoord (j : ℕ) : ℝ := ((evalVector j).2 : ℝ)

set_option maxHeartbeats 0 in
theorem Xcoord_formula (j : ℕ) : Xcoord j=(phi j 4 : ℝ)/(2 : ℝ)^(j+1) := by
  dsimp [Xcoord,evalVector]
  push_cast
  rfl

set_option maxHeartbeats 0 in
theorem Ycoord_formula (j : ℕ) : Ycoord j=(phi j 2 : ℝ) := by
  dsimp [Ycoord,evalVector]
  push_cast
  rfl

set_option maxHeartbeats 0 in
theorem shifted_square_degree (j : ℕ) : (j+2)^2/4=degreeX j+j+1 := by
  have h : (j+2)^2=j^2+4*(j+1) := by ring
  dsimp [degreeX]
  omega

set_option maxHeartbeats 0 in
theorem Xcoord_bounds (j : ℕ) :
    (1/4 : ℝ)*2^(degreeX j)≤Xcoord j ∧ Xcoord j≤32*(2 : ℝ)^(degreeX j) := by
  by_cases hj : 2≤j
  · have h := phi_growth_square j 2 hj
    norm_num only [Nat.reducePow] at h
    rw [shifted_square_degree] at h
    have hp : (2 : ℝ)^(degreeX j+j+1)=(2 : ℝ)^(degreeX j)*(2 : ℝ)^(j+1) := by
      rw [← pow_add]
      congr 1
    rw [hp] at h
    rw [Xcoord_formula]
    constructor
    · apply (le_div_iff₀ (show (0 : ℝ)<(2 : ℝ)^(j+1) by positivity)).mpr
      nlinarith only [h.1]
    · apply (div_le_iff₀ (show (0 : ℝ)<(2 : ℝ)^(j+1) by positivity)).mpr
      nlinarith only [h.2]
  · interval_cases j <;> norm_num [Xcoord,evalVector,degreeX]

set_option maxHeartbeats 0 in
theorem Ycoord_bounds (j : ℕ) :
    (1/4 : ℝ)*2^(degreeY j)≤Ycoord j ∧ Ycoord j≤32*(2 : ℝ)^(degreeY j) := by
  cases j with
  | zero => norm_num [Ycoord,evalVector,degreeY]
  | succ j =>
    have h := phi_growth_square (j+1) 1 (by omega)
    norm_num only [Nat.reducePow] at h
    simpa only [Ycoord_formula,degreeY] using h

set_option maxHeartbeats 0 in
theorem Xcoord_pos (j : ℕ) : 0<Xcoord j :=
  lt_of_lt_of_le (by positivity) (Xcoord_bounds j).1

set_option maxHeartbeats 0 in
theorem Ycoord_pos (j : ℕ) : 0<Ycoord j :=
  lt_of_lt_of_le (by positivity) (Ycoord_bounds j).1

set_option maxHeartbeats 0 in
theorem degreeY_eq (j : ℕ) : degreeY j=degreeX j+degreeRatio j := by
  let k := j/2
  have hj : j=2*k ∨ j=2*k+1 := by dsimp [k]; omega
  rcases hj with hj|hj
  · rw [hj]
    dsimp [degreeY,degreeX,degreeRatio]
    rw [show (2*k+1)^2=4*(k^2+k)+1 by ring,show (2*k)^2=4*k^2 by ring]
    omega
  · rw [hj]
    dsimp [degreeY,degreeX,degreeRatio]
    rw [show (2*k+1+1)^2=4*(k^2+2*k+1) by ring,show (2*k+1)^2=4*(k^2+k)+1 by ring]
    omega

set_option maxHeartbeats 0 in
theorem degreeRatio_add_thirty (j : ℕ) : degreeRatio (j+30)=degreeRatio j+15 := by
  dsimp [degreeRatio]
  omega

set_option maxHeartbeats 0 in
theorem coordinate_ratio_bounds (j : ℕ) :
    (1/128 : ℝ)/2^(degreeRatio j)≤Xcoord j/Ycoord j ∧
      Xcoord j/Ycoord j≤128/(2 : ℝ)^(degreeRatio j) := by
  have hx := Xcoord_bounds j
  have hy := Ycoord_bounds j
  rw [degreeY_eq,pow_add] at hy
  have hp : (0 : ℝ)<(2 : ℝ)^(degreeRatio j) := by positivity
  have hxp : (0 : ℝ)<(2 : ℝ)^(degreeX j) := by positivity
  constructor
  · apply (le_div_iff₀ (Ycoord_pos j)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hx.1 (le_of_lt hp),hy.2]
  · apply (div_le_iff₀ (Ycoord_pos j)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hx.2 (le_of_lt hp),hy.1]

set_option maxHeartbeats 0 in
theorem coordinate_ratio_halves (j : ℕ) :
    Xcoord (j+30)/Ycoord (j+30)≤Xcoord j/(2*Ycoord j) := by
  have hj := (coordinate_ratio_bounds j).1
  have hk := (coordinate_ratio_bounds (j+30)).2
  rw [degreeRatio_add_thirty,pow_add] at hk
  norm_num at hk
  calc
    _ ≤ 128/((2 : ℝ)^degreeRatio j*32768) := hk
    _ = ((1/128 : ℝ)/2^(degreeRatio j))/2 := by field_simp; ring
    _ ≤ (Xcoord j/Ycoord j)/2 := div_le_div_of_nonneg_right hj (by norm_num)
    _ = Xcoord j/(2*Ycoord j) := by ring


end

end LeinsterLattice
