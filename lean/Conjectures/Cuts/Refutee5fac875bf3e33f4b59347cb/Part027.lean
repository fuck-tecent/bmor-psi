import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part026

section
open Matrix Finset

section
variable {ι J : Type*} [Fintype ι] [Fintype J]


theorem SqTwSchur {A : Matrix J ι ℤ} {D E : ℝ} (hd : 0 ≤ D)
    (hr : ∀ i, ∑ j, |(A i j : ℝ)| ≤ D) (hc : ∀ j, ∑ i, |(A i j : ℝ)| ≤ E) :
    SqAnOperator A (D*E) := by
  intro x
  have he (i : J) :
      SqAnDot (A i) x ^ 2 ≤ D * ∑ j, |(A i j : ℝ)| * (x j)^2 := by
    rw [SqAnDot_apply]
    have hn (j : ι) (_ : j ∈ univ) : 0 ≤ |(A i j : ℝ)| * (x j)^2 := by positivity
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun j _ => abs_nonneg (A i j : ℝ)) hn ?_)
      (mul_le_mul_of_nonneg_right (hr i) (sum_nonneg hn))
    intro j _
    rw [mul_pow, ← mul_assoc, ← pow_two, sq_abs]
  refine (sum_le_sum (s := univ) fun i _ => he i).trans ?_
  rw [← mul_sum, sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

theorem SqTwOperator_zero :
    SqAnOperator (0 : Matrix J ι ℤ) 0 := by
  intro x
  simp [SqAnDot]

theorem SqTwCarries_op (n : ℕ) {K : Matrix J ι ℤ} {U : ℝ} (h : SqAnOperator K U) :
    SqAnOperator (SqTwCarries n K) U := by
  intro x
  rw [Fintype.sum_prod_type_right]
  simpa [SqAnDot_apply, SqTwCarries, Fin.sum_univ_succ, Finset.sum_neg_distrib]
    using h x

theorem SqTwSelect_op [DecidableEq ι] (f : J ↪ ι) :
    SqAnOperator (SqTwSelect f) 1 := by
  intro x
  have he (j : J) : SqAnDot (SqTwSelect f j) x = x (f j) := by
    simp [SqAnDot_apply, SqTwSelect, Pi.single_apply, ite_mul]
  simp only [he, one_mul]
  exact SqAnDiagonal_sum f (fun i => (x i)^2) (fun i => sq_nonneg _)

theorem SqTwCarry_bound [DecidableEq ι] [DecidableEq J] {A : Matrix ι ι ℤ}
    {U V Y : ℝ} (ha : SqTwBound A U V) (f : J ↪ ι)
    {p y : J → ℕ} {n : ℕ} (hY : 1 ≤ Y)
    (hy : ∀ i, 0 < y i) (hp : ∀ i, 0 < p i)
    (hb : ∀ i, p i < y i ^ (n+1)) (he : ∀ i, y i ^ (n+1) ≤ 2 ^ (n+1) * p i)
    (hu : ∀ i, (y i:ℝ) ≤ Y) :
    SqTwBound (SqTwAdjoin A (SqTwCarries n (SqTwSelect f)) (SqTwChains p y n))
      (U + 2 * (1 + (((n:ℝ)+1)*Y)^2)) (V * (1 + 4*(SqTwDigitConst n:ℝ)^2)) := by
  have h := SqTwBound_adjoin ha (SqTwChains_bound hY hy hp hb he hu)
    (SqTwCarries_op n (SqTwSelect_op f)) zero_le_one
  exact SqTwBound_mono h le_rfl (le_of_eq (by ring))


def SqTwPad (J : Type*) [DecidableEq J] (A : Matrix ι ι ℤ) :=
  SqTwAdjoin A (0 : Matrix J ι ℤ) 1

theorem SqTwPad_local [DecidableEq ι] [DecidableEq J] {A : Matrix ι ι ℤ}
    {m L : ℕ} {v : ι → ℤ} (ha : SqTwLocal A m L v) :
    SqTwLocal (SqTwPad J A) m L (SqTwPut J v) := by
  simpa only [SqTwPad, SqTwPut_apply, neg_zero, zero_mulVec] using
    SqTwLocal_graph ha (0 : Matrix J ι ℤ)

theorem SqTwPad_bound [DecidableEq J] {A : Matrix ι ι ℤ} {U V : ℝ} (ha : SqTwBound A U V) :
    SqTwBound (SqTwPad J A) U V := by
  have he (x : ι ⊕ J → ℝ) :
      SqPrSq (SqTwAction (SqTwPad J A) x) =
        SqPrSq (SqTwAction A (x ∘ Sum.inl)) + SqPrSq (x ∘ Sum.inr) := by
    have hz : SqTwAction (0 : Matrix J ι ℤ) (x ∘ Sum.inl) = 0 := by
      ext i
      simp [SqTwAction, SqAnDot]
    rw [SqTwPad, SqTwAction_adjoin, SqTwSq_pair, hz, zero_add, SqTwAction_id]
  refine ⟨ha.up_one, ha.inv_one, ?_, ?_⟩
  · intro x
    change SqPrSq (SqTwAction (SqTwPad J A) x) ≤ U * SqPrSq x
    rw [he, SqTwSq_split x, mul_add]
    exact add_le_add (ha.upper _) (le_mul_of_one_le_left (SqPrSq_nonneg _) ha.up_one)
  · intro x
    rw [he, SqTwSq_split x, mul_add]
    exact add_le_add (ha.lower _) (le_mul_of_one_le_left (SqPrSq_nonneg _) ha.inv_one)

end
end


section
open Finset

open Matrix
open scoped Classical BigOperators

variable {ι κ : Type*}

noncomputable def SqAnMat (A : κ → ι → ℤ) : Matrix κ ι ℝ := Matrix.of fun j i => (A j i:ℝ)

variable [Fintype κ] [Fintype ι] {A : κ → ι → ℤ} {U : ℝ}

noncomputable def SqAnNormal (A : κ → ι → ℤ) : Matrix ι ι ℝ := (SqAnMat A)ᵀ * SqAnMat A

omit [Fintype κ] in
theorem SqAnMat_apply (A : κ → ι → ℤ) (x : ι → ℝ) (j : κ) :
    (SqAnMat A *ᵥ x) j = SqAnDot (A j) x := by rw [SqAnDot_apply]; rfl

theorem SqAnMat_op (h : SqAnOperator A U) (x : ι → ℝ) :
    SqPrSq (SqAnMat A *ᵥ x) ≤ U * SqPrSq x := by
  simpa only [SqPrSq,SqAnMat_apply] using h x

omit [Fintype ι] in
theorem SqAnNormal_symm (A : κ → ι → ℤ) : (SqAnNormal A).IsSymm := by
  rw [SqAnNormal,IsSymm,transpose_mul,transpose_transpose]

theorem SqAnNormal_sq (A : κ → ι → ℤ) (x : ι → ℝ) :
    SqPrSq (SqAnMat A *ᵥ x) = SqPrDot x (SqAnNormal A *ᵥ x) := by
  rw [← SqPrDot_self,SqAnNormal,← mulVec_mulVec]
  exact (dotProduct_transpose_mulVec (SqAnMat A) x _).symm

theorem SqAnNormal_op (h : SqAnOperator A U) (hu : 0 ≤ U) (x : ι → ℝ) :
    SqPrSq (SqAnNormal A *ᵥ x) ≤ U^2 * SqPrSq x := by
  rw [SqAnNormal,← mulVec_mulVec,pow_two,mul_assoc]
  exact (SqAnMat_op (SqAnOperator_transpose h hu) (SqAnMat A *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (SqAnMat_op h x) hu)

theorem SqAnNormal_growth {x : ι → ℝ} (hu : 0 ≤ U)
    (hx : U * SqPrSq x < SqPrSq (SqAnMat A *ᵥ x)) :
    U^2 * SqPrSq x ≤ SqPrSq (SqAnNormal A *ᵥ x) ∧
    U * SqPrSq (SqAnNormal A *ᵥ x) < SqPrSq (SqAnMat A *ᵥ SqAnNormal A *ᵥ x) := by
  let y := SqAnMat A *ᵥ x
  let z := SqAnNormal A *ᵥ x
  have hy : 0 < SqPrSq y := lt_of_le_of_lt (mul_nonneg hu (SqPrSq_nonneg x)) hx
  have hcs : SqPrSq y ^ 2 ≤ SqPrSq x * SqPrSq z := by
    unfold y z
    rw [SqAnNormal_sq]
    exact SqPrDot_cs _ _
  have hz : U*SqPrSq y < SqPrSq z := by
    by_contra! h
    linarith [mul_lt_mul_of_pos_right hx hy,
      mul_le_mul_of_nonneg_left h (SqPrSq_nonneg x)]
  refine ⟨?_,?_⟩
  · rw [pow_two,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hx.le hu).trans hz.le
  have hz' : 0 < SqPrSq z := lt_of_le_of_lt (mul_nonneg hu hy.le) hz
  have he : SqPrSq z = SqPrDot y (SqAnMat A *ᵥ z) := by
    rw [← SqPrDot_self]
    change z ⬝ᵥ z = y ⬝ᵥ SqAnMat A *ᵥ z
    rw [← dotProduct_transpose_mulVec (SqAnMat A) z y]
    unfold y
    rw [mulVec_mulVec]
    rfl
  have hcs' := SqPrDot_cs y (SqAnMat A *ᵥ z)
  rw [← he] at hcs'
  change U * SqPrSq z < SqPrSq (SqAnMat A *ᵥ z)
  apply lt_of_mul_lt_mul_left _ hy.le
  linarith [mul_lt_mul_of_pos_right hz hz']

variable [DecidableEq ι]

theorem SqAnNormal_lower {x : ι → ℝ} (hu : 0 ≤ U)
    (hx : U * SqPrSq x < SqPrSq (SqAnMat A *ᵥ x)) (l : ℕ) :
    U^(2*l) * SqPrSq x ≤ SqPrSq ((SqAnNormal A)^l *ᵥ x) := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    obtain ⟨hl,hr⟩ := SqAnNormal_growth hu hx
    rw [pow_succ (SqAnNormal A),← mulVec_mulVec,Nat.mul_succ,pow_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (ih hr)

theorem SqAnNormal_upper (h : SqAnOperator A U) (hu : 0 ≤ U)
    (x : ι → ℝ) (l : ℕ) :
    SqPrSq ((SqAnNormal A)^l *ᵥ x) ≤ U^(2*l) * SqPrSq x := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [pow_succ (SqAnNormal A),← mulVec_mulVec,Nat.mul_succ,pow_add,mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (SqAnNormal_op h hu x) (by positivity))

noncomputable def SqAnTrace (A : κ → ι → ℤ) (k : ℕ) : ℝ :=
  Matrix.trace ((SqAnNormal A)^k)

theorem SqAnTrace_eq (A : κ → ι → ℤ) (l : ℕ) :
    SqAnTrace A (2*l) = ∑ i, SqPrSq (((SqAnNormal A)^l).col i) := by
  rw [SqAnTrace,two_mul,pow_add,Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [Matrix.col_apply,pow_two,((SqAnNormal_symm A).pow l).apply]

theorem SqAnTrace_nonneg (A : κ → ι → ℤ) (l : ℕ) : 0 ≤ SqAnTrace A (2*l) := by
  rw [SqAnTrace_eq]
  exact sum_nonneg fun _ _ => SqPrSq_nonneg _



omit [DecidableEq ι] in
theorem SqAnFrobenius (B : Matrix κ ι ℝ) (x : ι → ℝ) :
    SqPrSq (B *ᵥ x) ≤ (∑ i, SqPrSq (B.col i)) * SqPrSq x := by
  have he : ∑ i, SqPrSq (B.col i) = ∑ j, SqPrSq (B.row j) := by
    simp only [SqPrSq,Matrix.row_apply,Matrix.col_apply]
    rw [sum_comm]
  rw [he,sum_mul]
  exact sum_le_sum (fun j _ => SqPrDot_cs (B.row j) x)

theorem SqAnTrace_lower (hu : 0 ≤ U) (h : ¬ SqAnOperator A U) (l : ℕ) :
    U^(2*l) ≤ SqAnTrace A (2*l) := by
  unfold SqAnOperator at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  have he : U * SqPrSq x < SqPrSq (SqAnMat A *ᵥ x) := by
    simpa only [SqPrSq,SqAnMat_apply] using hx
  have hp : 0 < SqPrSq x := by
    by_contra! h
    have hz : x = 0 := by
      ext i
      change x i = 0
      nlinarith [SqPrSq_coord x i]
    simp [hz,SqPrSq] at he
  rw [SqAnTrace_eq]
  exact le_of_mul_le_mul_right ((SqAnNormal_lower hu he l).trans (SqAnFrobenius _ _)) hp

theorem SqAnTrace_upper (hu : 0 ≤ U) (h : SqAnOperator A U) (l : ℕ) :
    SqAnTrace A (2*l) ≤ Fintype.card ι * U^(2*l) := by
  rw [SqAnTrace_eq]
  have hi (i : ι) : SqPrSq (((SqAnNormal A)^l).col i) ≤ U^(2*l) := by
    have he : SqPrSq (Pi.single i (1:ℝ)) = 1 := by
      simp [SqPrSq,Pi.single_apply,ite_pow]
    simpa only [Matrix.mulVec_single_one,he,mul_one] using
      SqAnNormal_upper h hu (Pi.single i 1) l
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => hi i)

end


section
open Finset

open Matrix
open scoped Classical BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Finset (ι → ℝ)} {F : Finset (κ → ℝ)}
    {A : κ → ι → ℤ} {b : ℝ}

theorem SqAnUnitNet_bound (he : SqAnUnitNet E) (x : ι → ℝ)
    (hu : ∀ y ∈ E, SqPrDot x y ≤ b) : SqPrSq x ≤ 4*b^2 := by
  rcases (SqPrSq_nonneg x).eq_or_lt with hz|hz
  · rw [← hz]; positivity
  obtain ⟨y,hy,hx⟩ := SqAnUnitNet_dot he x hz
  have hh : Real.sqrt (SqPrSq x) ≤ 2*b := by linarith [hu y hy]
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt hz.le] at h
  linarith

noncomputable def SqAnBilinear (A : κ → ι → ℤ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  SqPrDot (SqAnMat A *ᵥ x) y

theorem SqAnBilinear_eq (A : κ → ι → ℤ) (x : ι → ℝ) (y : κ → ℝ) :
    SqAnBilinear A x y = ∑ j, ∑ i, (x i * y j) * (A j i:ℝ) := by
  simp only [SqAnBilinear,SqPrDot,SqAnMat_apply,SqAnDot_apply,sum_mul]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem SqAnBilinear_transpose (A : κ → ι → ℤ) (x : ι → ℝ) (y : κ → ℝ) :
    SqAnBilinear A x y = SqPrDot ((SqAnMat A)ᵀ *ᵥ y) x := by
  rw [SqAnBilinear,SqPrDot_comm,SqPrDot_comm ((SqAnMat A)ᵀ *ᵥ y)]
  exact (dotProduct_transpose_mulVec _ _ _).symm

theorem SqAnBilinear_op (he : SqAnUnitNet E) (hf : SqAnUnitNet F) (hb : 0 ≤ b)
    (hu : ∀ x ∈ E, ∀ y ∈ F, SqAnBilinear A x y ≤ b) : SqAnOperator A (16*b^2) := by
  intro x
  have hp (y : κ → ℝ) (hy : y ∈ F) :
      SqPrSq ((SqAnMat A)ᵀ *ᵥ y) ≤ 4*b^2 := by
    refine SqAnUnitNet_bound he _ ?_
    intro z hz
    rw [← SqAnBilinear_transpose]
    exact hu _ hz _ hy
  have hu' (y : κ → ℝ) (hy : y ∈ F) :
      SqPrDot (SqAnMat A *ᵥ x) y ≤ 2*b*Real.sqrt (SqPrSq x) := by
    change SqAnBilinear A x y ≤ _
    rw [SqAnBilinear_transpose]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (SqPrSq_nonneg _)]
    refine (SqPrDot_cs _ _).trans (mul_le_mul_of_nonneg_right ?_ (SqPrSq_nonneg _))
    exact (hp y hy).trans (le_of_eq (by ring))
  have hh := SqAnUnitNet_bound hf _ hu'
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (SqPrSq_nonneg _)] at hh
  have h' : SqPrSq (SqAnMat A *ᵥ x) ≤ 16*b^2 * SqPrSq x := by linarith
  simpa only [SqPrSq,SqAnMat_apply] using h'

theorem SqAnBilinear_max (he : SqAnUnitNet E) (hf : SqAnUnitNet F) (hb : 0 ≤ b)
    (hbad : ¬ SqAnOperator A (16*b^2)) :
    ∃ p ∈ E ×ˢ F, b < SqAnBilinear A p.1 p.2 ∧
      SqAnOperator A (16*(SqAnBilinear A p.1 p.2)^2) := by
  have hx : ¬ ∀ x ∈ E, ∀ y ∈ F, SqAnBilinear A x y ≤ b :=
    fun hu => hbad (SqAnBilinear_op he hf hb hu)
  have aux (S : Finset (ι → ℝ)) (T : Finset (κ → ℝ)) (g : (ι → ℝ) → (κ → ℝ) → ℝ)
      (hn : ¬ ∀ x ∈ S, ∀ y ∈ T, g x y ≤ b) :
      ∃ p ∈ S ×ˢ T, b < g p.1 p.2 ∧ ∀ x ∈ S, ∀ y ∈ T, g x y ≤ g p.1 p.2 := by
    push Not at hn
    obtain ⟨x,hx,y,hy,hu⟩ := hn
    have hm : (x,y) ∈ S ×ˢ T := mem_product.mpr ⟨hx,hy⟩
    obtain ⟨p,hp,hmax⟩ := (S ×ˢ T).exists_max_image (fun p => g p.1 p.2) ⟨_,hm⟩
    exact ⟨p,hp,hu.trans_le (hmax _ hm),fun z hz w hw => hmax (z,w) (mem_product.mpr ⟨hz,hw⟩)⟩
  obtain ⟨p,hp,hl,hm⟩ := aux E F (SqAnBilinear A) hx
  exact ⟨p,hp,hl,SqAnBilinear_op he hf (hb.trans hl.le) hm⟩


end


section
open Finset

open scoped Classical BigOperators

theorem SqAnPower_exp {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    r^k ≤ Real.exp (k*(r-1)) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hr (by linarith [Real.add_one_le_exp (r-1)]) k

theorem SqAnTrace_penalty {k : ℕ} {d u b z : ℝ} (hu : 0 < u)
    (hu' : u^2 = d) (hk : (k:ℝ) ≤ d) (hb : b = 100*u) (hz : b < z) :
    (16*z^2)^k ≤ (16*b^2)^k * Real.exp (u*z-50*d) := by
  have hb' : 0 < b := by rw [hb]; positivity
  let r := z/b
  have hr : 1 ≤ r := (one_le_div hb').mpr hz.le
  have he : b*r = z := mul_div_cancel₀ _ hb'.ne'
  have hu'' : u*z = 100*d*r := by rw [← he,hb,← hu']; ring
  have h₀ : 0 ≤ d := hu' ▸ sq_nonneg u
  have ha : ((2*k:ℕ):ℝ)*(r-1) ≤ u*z-50*d := by
    rw [hu'',Nat.cast_mul,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hr), mul_le_mul_of_nonneg_left hr h₀]
  have hq : 16*z^2 = 16*b^2*r^2 := by rw [← he]; ring
  rw [hq,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left
    ((SqAnPower_exp (by linarith : 0 ≤ r) _).trans (Real.exp_le_exp.mpr ha)) (by positivity)

variable {n l : ℕ} {E : Finset (Fin n → ℝ)}

noncomputable def SqAnNetSum (E : Finset (Fin n → ℝ)) (A : Fin n → Fin n → ℤ) : ℝ :=
  ∑ p ∈ E ×ˢ E, Real.exp (Real.sqrt n*SqAnBilinear A p.1 p.2)

noncomputable def SqAnTraceScale (n : ℕ) : ℝ := 16*(100*Real.sqrt n)^2

theorem SqAnTraceScale_eq (n : ℕ) : SqAnTraceScale n = 160000 * (n:ℝ) := by
  rw [SqAnTraceScale, mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem SqAnTrace_net_large {b u z v : ℝ} (hu : 0 < u) (hu' : u^2 = (n:ℝ))
    (hl : 2*l ≤ n) (hb : b = 100*u) (hz : b < z) (hs : Real.exp (u*z) ≤ v) :
    (n:ℝ) * (16*z^2)^(2*l) ≤ (n:ℝ) * (16*b^2)^(2*l) *
      (1 + Real.exp (-(50*n))*v) := by
  have hq := SqAnTrace_penalty (b:=b) hu hu' (Nat.cast_le.mpr hl) hb hz
  have hr : Real.exp (u*z-50*n) ≤ 1 + Real.exp (-(50*n))*v := by
    rw [sub_eq_add_neg,add_comm (u*z),Real.exp_add]
    exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans (le_add_of_nonneg_left zero_le_one)
  rw [mul_assoc (n:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact hq.trans (mul_le_mul_of_nonneg_left hr (by positivity))

theorem SqAnNetSum_single (A : Fin n → Fin n → ℤ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) (hp : p ∈ E ×ˢ E) :
    Real.exp (Real.sqrt n*SqAnBilinear A p.1 p.2) ≤ SqAnNetSum E A := by
  let f (z : (Fin n → ℝ) × (Fin n → ℝ)) := Real.exp (Real.sqrt n*SqAnBilinear A z.1 z.2)
  have hf (z : (Fin n → ℝ) × (Fin n → ℝ)) (_ : z ∈ E ×ˢ E) : 0 ≤ f z :=
    (Real.exp_pos (Real.sqrt n*SqAnBilinear A z.1 z.2)).le
  exact single_le_sum (f:=f) hf hp

theorem SqAnTrace_net_exists {b : ℝ} (hb : 0 ≤ b) (he : SqAnUnitNet E)
    {A : Fin n → Fin n → ℤ} (ho : ¬ SqAnOperator A (16*b^2)) :
    ∃ z, b < z ∧ SqAnOperator A (16*z^2) ∧
      Real.exp (Real.sqrt n*z) ≤ SqAnNetSum E A := by
  obtain ⟨p,hp,hz,hp'⟩ := SqAnBilinear_max (A:=A) he he hb ho
  exact ⟨SqAnBilinear A p.1 p.2,hz,hp',SqAnNetSum_single A p hp⟩

theorem SqAnTrace_net_small (l : ℕ) {A : Fin n → Fin n → ℤ}
    (ho : SqAnOperator A (SqAnTraceScale n)) :
    SqAnTrace A (2*l) ≤ (n:ℝ) * (SqAnTraceScale n)^(2*l) *
      (1 + Real.exp (-(50*(n:ℝ)))*SqAnNetSum E A) := by
  have hs : 0 ≤ SqAnNetSum E A := sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hn' : 0 ≤ SqAnTraceScale n := by unfold SqAnTraceScale; positivity
  have hh := SqAnTrace_upper hn' ho l
  rw [Fintype.card_fin] at hh
  exact hh.trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity)))

theorem SqAnTrace_net (hn : 0 < n) (hl : 2*l ≤ n) (he : SqAnUnitNet E)
    (A : Fin n → Fin n → ℤ) :
    SqAnTrace A (2*l) ≤ (n:ℝ) * (SqAnTraceScale n)^(2*l) *
      (1 + Real.exp (-(50*(n:ℝ)))*SqAnNetSum E A) := by
  by_cases ho : SqAnOperator A (SqAnTraceScale n)
  · exact SqAnTrace_net_small l ho
  unfold SqAnTraceScale at ho
  obtain ⟨z,hz,hp,hs⟩ := SqAnTrace_net_exists (b:=100*Real.sqrt n) (by positivity) he ho
  have hh := SqAnTrace_upper (by positivity) hp l
  rw [Fintype.card_fin] at hh
  rw [SqAnTraceScale]
  exact hh.trans (SqAnTrace_net_large (b:=100*Real.sqrt n)
    (by positivity) (Real.sq_sqrt (Nat.cast_nonneg _)) hl rfl hz hs)

end


section
open Finset

open Matrix
open scoped Classical BigOperators

variable {ι κ : Type*} {k : ℕ}

abbrev SqAnWalk (ι κ : Type*) (k : ℕ) := (Fin (k+1) → ι) × (Fin k → κ)

def SqAnWalkStep (ι κ : Type*) (k : ℕ) :
    (ι × κ × SqAnWalk ι κ k) ≃ SqAnWalk ι κ (k+1) where
  toFun p := (Fin.cons p.1 p.2.2.1,Fin.cons p.2.1 p.2.2.2)
  invFun w := (w.1 0,w.2 0,Fin.tail w.1,Fin.tail w.2)
  left_inv p := by simp
  right_inv w := by simp [Fin.cons_self_tail]

def SqAnEdge (w : SqAnWalk ι κ k) (t : Fin k × Bool) : κ × ι :=
  (w.2 t.1, w.1 (if t.2 then t.1.succ else t.1.castSucc))

def SqAnClosed (w : SqAnWalk ι κ k) : Prop := w.1 0 = w.1 (Fin.last k)

noncomputable def SqAnMonomial (A : κ → ι → ℤ) (w : SqAnWalk ι κ k) : ℝ :=
  ∏ t, (A (SqAnEdge w t).1 (SqAnEdge w t).2 : ℝ)

theorem SqAnMonomial_eq (A : κ → ι → ℤ) (w : SqAnWalk ι κ k) :
    SqAnMonomial A w = ∏ t : Fin k,
      ((A (w.2 t) (w.1 t.castSucc):ℝ) * (A (w.2 t) (w.1 t.succ):ℝ)) := by
  rw [SqAnMonomial,Fintype.prod_prod_type]
  exact prod_congr rfl fun t _ => by simp [SqAnEdge,mul_comm]

theorem SqAnMonomial_step (A : κ → ι → ℤ) (i : ι) (j : κ) (w : SqAnWalk ι κ k) :
    SqAnMonomial A (SqAnWalkStep ι κ k (i,j,w)) =
      (A j i:ℝ) * (A j (w.1 0):ℝ) * SqAnMonomial A w := by
  rw [SqAnMonomial_eq,SqAnMonomial_eq,Fin.prod_univ_succ]
  simp [SqAnWalkStep]

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem SqAnWalk_sum (A : κ → ι → ℤ) (k : ℕ) (f : ι → ι → ℝ) :
    (∑ w : SqAnWalk ι κ k, f (w.1 0) (w.1 (Fin.last k)) * SqAnMonomial A w) =
      ∑ i, ∑ l, f i l * ((SqAnNormal A)^k) i l := by
  induction k generalizing f with
  | zero =>
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 => ι))]
    simp [Fintype.sum_prod_type,Fin.consEquiv,SqAnMonomial_eq,Matrix.one_apply,mul_ite]
  | succ k ih =>
    rw [← Equiv.sum_comp (SqAnWalkStep ι κ k),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    have he (j : κ) (w : SqAnWalk ι κ k) :
        f ((SqAnWalkStep ι κ k (i,j,w)).1 0)
          ((SqAnWalkStep ι κ k (i,j,w)).1 (Fin.last (k+1))) *
          SqAnMonomial A (SqAnWalkStep ι κ k (i,j,w)) =
        ((A j i:ℝ) * (A j (w.1 0):ℝ) * f i (w.1 (Fin.last k))) * SqAnMonomial A w := by
      rw [SqAnMonomial_step]
      have hlast : Fin.last (k+1) = (Fin.last k).succ := rfl
      simp only [SqAnWalkStep,Equiv.coe_fn_mk,Fin.cons_zero,hlast,Fin.cons_succ]
      ring
    have ih' (j : κ) := ih (fun l z => (A j i:ℝ) * (A j l:ℝ) * f i z)
    simp_rw [he,ih']
    rw [pow_succ']
    simp only [Matrix.mul_apply,mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro x _
    simp only [SqAnNormal, Matrix.mul_apply,Matrix.transpose_apply,SqAnMat,Matrix.of_apply,
      sum_mul,mul_sum]
    exact sum_congr rfl fun j _ => by ring

noncomputable def SqAnWalkTerm (A : κ → ι → ℤ) (w : SqAnWalk ι κ k) : ℝ :=
  SqAnInd (SqAnClosed w) * SqAnMonomial A w

theorem SqAnTrace_walk (A : κ → ι → ℤ) (k : ℕ) :
    SqAnTrace A k = ∑ w : SqAnWalk ι κ k, SqAnWalkTerm A w := by
  unfold SqAnWalkTerm SqAnClosed
  rw [SqAnWalk_sum A k (fun i j => SqAnInd (i = j))]
  rw [SqAnTrace,Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [SqAnInd_true rfl,one_mul,Matrix.diag_apply]
  · intro j _ hj
    rw [SqAnInd_false (Ne.symm hj),zero_mul]
  simp


end


section
open Finset

open scoped Classical BigOperators

variable {ι κ J : Type*} {k : ℕ}

noncomputable def SqAnSeen [Fintype J] (p : J → ι) : Finset ι := univ.image p

theorem SqAnSeen_mem [Fintype J] (p : J → ι) (j : J) : p j ∈ SqAnSeen p :=
  mem_image_of_mem p (mem_univ j)

theorem SqAnSeen_iff [Fintype J] {p : J → ι} {i : ι} :
    i ∈ SqAnSeen p ↔ ∃ j, p j = i := by simp [SqAnSeen]

theorem SqAnSeen_card [Fintype J] (p : J → ι) :
    (SqAnSeen p).card ≤ Fintype.card J := card_image_le.trans (card_le_univ _)

theorem SqAnSeen_cons (i : ι) (p : Fin k → ι) :
    SqAnSeen (Fin.cons i p) = insert i (SqAnSeen p) := by
  ext a
  rw [SqAnSeen_iff,mem_insert,SqAnSeen_iff,Fin.exists_fin_succ]
  simp [eq_comm]

theorem SqAnEdge_step (i : ι) (j : κ) (w : SqAnWalk ι κ k) :
    SqAnSeen (SqAnEdge (SqAnWalkStep ι κ k (i,j,w))) =
      insert (j,i) (insert (j,w.1 0) (SqAnSeen (SqAnEdge w))) := by
  ext a
  rw [SqAnSeen_iff,mem_insert,mem_insert,SqAnSeen_iff]
  simp only [Prod.exists,Fin.exists_fin_succ,Bool.exists_bool,SqAnEdge,SqAnWalkStep,
    Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,Fin.castSucc_succ,
    Bool.false_eq_true,ite_true,ite_false]
  rw [show (j,i) = a ↔ a = (j,i) from eq_comm,
    show (j,w.1 0) = a ↔ a = (j,w.1 0) from eq_comm,or_assoc]

theorem SqAnInsert_count {I J : Type*} [DecidableEq I] [DecidableEq J] (i : I) (j : J) (S : Finset I) (T : Finset J)
    (h : j ∈ T → i ∈ S) :
    (insert i S).card + T.card ≤ S.card + (insert j T).card := by
  by_cases hj : j ∈ T
  · rw [insert_eq_of_mem (h hj),insert_eq_of_mem hj]
  rw [card_insert_of_notMem hj]
  have hi := card_insert_le i S
  omega

theorem SqAnWalk_size (w : SqAnWalk ι κ k) :
    (SqAnSeen w.1).card + (SqAnSeen w.2).card ≤ (SqAnSeen (SqAnEdge w)).card + 1 := by
  induction k with
  | zero =>
    have h₁ := SqAnSeen_card w.1
    have h₂ := SqAnSeen_card w.2
    rw [Fintype.card_fin] at h₁ h₂
    omega
  | succ k ih =>
    obtain ⟨⟨i,j,v⟩,rfl⟩ := (SqAnWalkStep ι κ k).surjective w
    have h₁ := SqAnInsert_count j (j,v.1 0) (SqAnSeen v.2) (SqAnSeen (SqAnEdge v)) (by
      intro h
      obtain ⟨t,he⟩ := SqAnSeen_iff.mp h
      exact SqAnSeen_iff.mpr ⟨t.1,congrArg Prod.fst he⟩)
    have h₂ := SqAnInsert_count i (j,i) (SqAnSeen v.1)
      (insert (j,v.1 0) (SqAnSeen (SqAnEdge v))) (by
        intro h
        rcases mem_insert.mp h with he|he
        · exact SqAnSeen_iff.mpr ⟨0,(congrArg Prod.snd he).symm⟩
        obtain ⟨t,he⟩ := SqAnSeen_iff.mp he
        exact SqAnSeen_iff.mpr ⟨_,congrArg Prod.snd he⟩)
    rw [SqAnEdge_step]
    change (SqAnSeen (Fin.cons i v.1)).card + (SqAnSeen (Fin.cons j v.2)).card ≤ _
    rw [SqAnSeen_cons,SqAnSeen_cons]
    have hv := ih v
    omega


end


section
open Finset

open scoped Classical BigOperators

variable {ι κ : Type*} {R : κ → ι → ℤ} {S T : Finset ι}
    {a : ι → UnitAddCircle} {i : ι} {j : κ} {U L : ℝ}

def SqAnClean (R : κ → ι → ℤ) (S : Finset ι) (i : ι) (j : κ) : Prop :=
  (R j i = 1 ∨ R j i = -1) ∧ ∀ l ∈ S, l ≠ i → R j l = 0

theorem SqAnClean_unique (hi : SqAnClean R S i j) {l : ι} (hl : SqAnClean R S l j)
    (hs : l ∈ S) : l = i := by
  by_contra hn
  have he := hi.2 l hs hn
  rcases hl.1 with h|h <;> omega

noncomputable def SqAnOff (S : Finset ι) (a : ι → UnitAddCircle) (i : ι) : ℝ :=
  if i ∈ S then 0 else SqAnCenter (a i)

variable [Fintype ι]

theorem SqAnOff_sq (S : Finset ι) (a : ι → UnitAddCircle) :
    ∑ i, (SqAnOff S a i)^2 = ∑ i ∈ Sᶜ, ‖a i‖^2 := by
  have he (i : ι) : SqAnOff S a i ^ 2 = if i ∈ Sᶜ then ‖a i‖^2 else 0 := by
    by_cases h : i ∈ S
    · simp [SqAnOff,h]
    · simp only [SqAnOff,ite_eq_right h,mem_compl,ite_eq_left h]
      rw [← sq_abs,SqAnCenter_abs]
  simp_rw [he]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem SqAnClean_norm (ha : SqAnDot (R j) a = 0) (hi : i ∈ S)
    (hj : SqAnClean R S i j) :
    ‖a i‖ ≤ |SqAnDot (R j) (SqAnOff S a)| := by
  have he : SqAnDot (R j) (a - SqAnMod ∘ SqAnOff S a) = R j i • a i := by
    rw [SqAnDot,sum_eq_single i]
    · simp [SqAnOff,hi]
    · intro l _ hl
      by_cases hs : l ∈ S
      · rw [hj.2 l hs hl,zero_smul]
      simp [SqAnOff,hs,SqAnCenter_mod]
    · simp
  rw [SqAnDot_sub,ha,zero_sub,← SqAnDot_mod] at he
  have hu := congrArg (fun z : UnitAddCircle => ‖z‖) he
  have hv : ‖SqAnMod (SqAnDot (R j) (SqAnOff S a))‖ = ‖a i‖ := by
    rcases hj.1 with hh|hh <;> simpa [hh] using hu
  exact hv.ge.trans (SqAnMod_norm _)

theorem SqAnClean_row (ha : SqAnDot (R j) a = 0) (ht : T ⊆ S) :
    ∑ i ∈ T, (if SqAnClean R S i j then ‖a i‖^2 else 0) ≤
      SqAnDot (R j) (SqAnOff S a)^2 := by
  by_cases h : ∃ i ∈ T, SqAnClean R S i j
  · obtain ⟨i,hi,hj⟩ := h
    rw [sum_eq_single_of_mem i hi,ite_eq_left hj]
    · exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact SqAnClean_norm ha (ht hi) hj)
    exact fun l hl hn => ite_eq_right (fun he => hn (SqAnClean_unique hj he (ht hl)))
  rw [sum_eq_zero (fun i hi => ite_eq_right (fun he => h ⟨i,hi,he⟩))]
  exact sq_nonneg _

variable [Fintype κ]

noncomputable def SqAnCleanRows (R : κ → ι → ℤ) (S : Finset ι) (i : ι) : Finset κ :=
  univ.filter (SqAnClean R S i)

theorem SqAnClean_sum (hr : SqAnOperator R U) (ha : ∀ j, SqAnDot (R j) a = 0)
    (ht : T ⊆ S) (hl : ∀ i ∈ T, L ≤ (SqAnCleanRows R S i).card) :
    L * ∑ i ∈ T, ‖a i‖^2 ≤ U * ∑ i ∈ Sᶜ, ‖a i‖^2 := by
  rw [mul_sum,← SqAnOff_sq]
  refine le_trans ?_ (hr (SqAnOff S a))
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun j _ => SqAnClean_row (ha j) ht))
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hl i hi) (sq_nonneg _)


end


section
open Finset

open scoped Classical BigOperators

variable {ι κ : Type*} [Fintype κ] {R : κ → ι → ℤ}
    {U L β : ℝ} {S : Finset ι} {Z m : ℕ}

noncomputable def SqAnBadCols (R : κ → ι → ℤ) (L : ℝ) (S : Finset ι) : Finset ι :=
  S.filter (fun i => ((SqAnCleanRows R S i).card:ℝ) < L)


def SqAnPeeling (R : κ → ι → ℤ) (Z : ℕ) (L β : ℝ) : Prop :=
  ∀ S : Finset ι, S.card ≤ Z → ((SqAnBadCols R L S).card:ℝ) ≤ β*S.card

variable [Fintype ι] {a : ι → UnitAddCircle}

theorem SqAnPeel_once (hr : SqAnOperator R U) (ha : ∀ j, SqAnDot (R j) a = 0)
    (hl : 0 < L) (S : Finset ι) :
    ∑ i ∈ (SqAnBadCols R L S)ᶜ, ‖a i‖^2 ≤
      (1+U/L) * ∑ i ∈ Sᶜ, ‖a i‖^2 := by
  let T := SqAnBadCols R L S
  have ht : T ⊆ S := filter_subset _ _
  have hx : ∀ i ∈ S \ T, L ≤ (SqAnCleanRows R S i).card := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
  have he := SqAnClean_sum hr ha sdiff_subset hx
  have hdiv : ∑ i ∈ S \ T, ‖a i‖^2 ≤ U/L * ∑ i ∈ Sᶜ, ‖a i‖^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hl]
    exact he
  have hs := sum_sdiff ht (f:=fun i => ‖a i‖^2)
  have hc := sum_add_sum_compl S (fun i => ‖a i‖^2)
  have hc' := sum_add_sum_compl T (fun i => ‖a i‖^2)
  change ∑ i ∈ Tᶜ, ‖a i‖^2 ≤ _
  linarith

theorem SqAnPeel_iter (hr : SqAnOperator R U) (ha : ∀ j, SqAnDot (R j) a = 0)
    (hp : SqAnPeeling R Z L β) (hu : 0 ≤ U) (hl : 0 < L) (hb : 0 ≤ β)
    (hs : S.card ≤ Z) (hm : β^m * S.card < (1:ℝ)) :
    SqAnMass a ≤ (1+U/L)^m * ∑ i ∈ Sᶜ, ‖a i‖^2 := by
  induction m generalizing S with
  | zero =>
    rw [pow_zero,one_mul] at hm
    have hz : S.card < 1 := by exact_mod_cast hm
    have he := card_eq_zero.mp (show S.card = 0 by omega)
    simp [he,SqAnMass]
  | succ m ih =>
    let T := SqAnBadCols R L S
    have ht : T.card ≤ S.card := card_le_card (filter_subset _ _)
    have hT : β^m * T.card < (1:ℝ) := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hp S hs) (by positivity)) ?_
      rw [← mul_assoc,← pow_succ]
      exact hm
    refine (ih (ht.trans hs) hT).trans ?_
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (SqAnPeel_once hr ha hl S) (by positivity)

theorem SqAnPeeling_robust (hr : SqAnOperator R U)
    (hp : SqAnPeeling R Z L β) (hu : 0 ≤ U) (hl : 0 < L) (hb : 0 ≤ β)
    (hm : β^m * Z < (1:ℝ)) : SqAnRobust R Z ((1+U/L)^m) := by
  intro a ha S hs
  exact SqAnPeel_iter hr ha hp hu hl hb hs
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by positivity)) hm)


end


section
open Finset

open scoped Classical BigOperators

variable {ι κ : Type*} {A : κ → ι → ℤ} {S : Finset ι}
    {f : κ ↪ ι} {Y : ℤ} {Δ K : ℝ} {Z : ℕ}

noncomputable def SqAnRowHits (v : ι → ℤ) (S : Finset ι) : ℕ :=
  (S.filter (fun i => v i ≠ 0)).card

noncomputable def SqAnLost (v : ι → ℤ) (S : Finset ι) : ℕ :=
  if 2 ≤ SqAnRowHits v S then SqAnRowHits v S else 0

def SqAnTernary (A : κ → ι → ℤ) : Prop :=
  ∀ j i, A j i = 0 ∨ A j i = 1 ∨ A j i = -1

theorem SqAnSingleton_clean (ha : SqAnTernary A) {j : κ} {i : ι}
    (hi : i ∈ S) (he : A j i ≠ 0)
    (hh : SqAnRowHits (A j) S < 2) (hf : f j ∉ S) :
    SqAnClean (SqAnShift f Y A) S i j := by
  have hd (l : ι) (hl : l ∈ S) : SqAnShift f Y A j l = A j l := by
    have hu : f j ≠ l := fun e => hf (e ▸ hl)
    simp [SqAnShift,SqAnDiagonal,hu]
  refine ⟨?_,fun l hl hn => ?_⟩
  · rw [hd i hi]
    exact (ha j i).resolve_left he
  rw [hd l hl]
  by_contra hl'
  have hu : (S.filter (fun a => A j a ≠ 0)).card ≤ 1 := Nat.le_of_lt_succ hh
  exact hn (card_le_one.mp hu l (mem_filter.mpr ⟨hl,hl'⟩) i (mem_filter.mpr ⟨hi,he⟩))

theorem SqAnLost_row (ha : SqAnTernary A) (f : κ ↪ ι) (Y : ℤ) (j : κ) (S : Finset ι) :
    ∑ i ∈ S, SqAnInd (A j i ≠ 0 ∧ ¬ SqAnClean (SqAnShift f Y A) S i j) ≤
      (SqAnLost (A j) S : ℝ) + SqAnInd (f j ∈ S) := by
  have hu : ∑ i ∈ S, SqAnInd (A j i ≠ 0 ∧ ¬ SqAnClean (SqAnShift f Y A) S i j) ≤
      (SqAnRowHits (A j) S:ℝ) := by
    rw [SqAnSum_ind]
    exact Nat.cast_le.mpr (card_le_card (fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩))
  by_cases hh : 2 ≤ SqAnRowHits (A j) S
  · rw [SqAnLost,ite_eq_left hh]
    exact hu.trans (le_add_of_nonneg_right (SqAnInd_nonneg _))
  rw [SqAnLost,ite_eq_right hh,Nat.cast_zero,zero_add]
  by_cases hf : f j ∈ S
  · rw [SqAnInd_true hf]
    exact hu.trans (by exact_mod_cast (show SqAnRowHits (A j) S ≤ 1 by omega))
  rw [SqAnInd_false hf]
  exact le_of_eq (sum_eq_zero (fun i hi => SqAnInd_false
    (fun hb => hb.2 (SqAnSingleton_clean ha hi hb.1 (lt_of_not_ge hh) hf))))

variable [Fintype κ]

def SqAnExpansion (A : κ → ι → ℤ) (Z : ℕ) (Δ K : ℝ) : Prop :=
  SqAnTernary A ∧ (∀ i, Δ/2 ≤ ∑ j, SqAnInd (A j i ≠ 0)) ∧
  ∀ S : Finset ι, S.card ≤ Z → (∑ j, (SqAnLost (A j) S:ℝ)) ≤ K*S.card

theorem SqAnLost_column {R : κ → ι → ℤ} {i : ι}
    (hi : i ∈ SqAnBadCols R (Δ/4) S)
    (hdeg : Δ/2 ≤ ∑ j, SqAnInd (A j i ≠ 0)) :
    Δ/4 ≤ ∑ j, SqAnInd (A j i ≠ 0 ∧ ¬ SqAnClean R S i j) := by
  have hc : ∑ j, SqAnInd (SqAnClean R S i j) < Δ/4 := by
    rw [SqAnSum_ind]
    exact (mem_filter.mp hi).2
  have hu (j : κ) : SqAnInd (A j i ≠ 0) ≤
      SqAnInd (A j i ≠ 0 ∧ ¬ SqAnClean R S i j) + SqAnInd (SqAnClean R S i j) := by
    refine le_trans (SqAnInd_mono ?_) (SqAnInd_or _ _)
    intro he
    by_cases h : SqAnClean R S i j
    · exact Or.inr h
    exact Or.inl ⟨he,h⟩
  have ht := hdeg.trans (sum_le_sum (s:=univ) (fun j _ => hu j))
  rw [sum_add_distrib] at ht
  linarith

variable [Fintype ι]

theorem SqAnExpansion_peeling (ha : SqAnExpansion A Z Δ K) (hd : 0 < Δ)
    (f : κ ↪ ι) (Y : ℤ) :
    SqAnPeeling (SqAnShift f Y A) Z (Δ/4) (4*(K+1)/Δ) := by
  intro S hs
  let T := SqAnBadCols (SqAnShift f Y A) (Δ/4) S
  have ht : T ⊆ S := filter_subset _ _
  let b (i : ι) (j : κ) := SqAnInd (A j i ≠ 0 ∧ ¬ SqAnClean (SqAnShift f Y A) S i j)
  have hl : (T.card : ℝ)*(Δ/4) ≤ ∑ i ∈ S, ∑ j, b i j := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (s:=T) (fun i hi => SqAnLost_column hi (ha.2.1 i))).trans
      (sum_le_sum_of_subset_of_nonneg ht
        (fun _ _ _ => sum_nonneg (fun _ _ => SqAnInd_nonneg _)))
  rw [sum_comm] at hl
  have hu := hl.trans (sum_le_sum (fun j _ => SqAnLost_row ha.1 f Y j S))
  rw [sum_add_distrib] at hu
  have hf := SqAnDiagonal_sum f (fun i => SqAnInd (i ∈ S)) (fun _ => SqAnInd_nonneg _)
  rw [SqAnSum_ind univ (fun i => i ∈ S),filter_mem_eq_inter,univ_inter] at hf
  have he := hu.trans (add_le_add (ha.2.2 _ hs) hf)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  change (T.card:ℝ)*Δ ≤ _
  linarith


end


section
open Finset

open scoped Classical BigOperators

variable {Ω ι κ : Type*} [Fintype Ω] {ξ : Ω → ℤ} {δ : ℝ}



theorem SqAnSparse_real (hs : SqMdSparse ξ δ) (f : ℤ → ℝ) :
    (𝔼 b, f (ξ b)) = (1-δ)*f 0 + δ*(f 1 + f (-1))/2 := by
  apply Complex.ofReal_injective
  simpa [Fintype.expect_eq_sum_div_card] using hs.2.2 (fun n => (f n:ℂ))

theorem SqAnSparse_sign (hs : SqMdSparse ξ δ) (b : Ω) :
    ξ b = 0 ∨ ξ b = 1 ∨ ξ b = -1 := by
  let f (z : ℤ) := SqAnInd (¬(z = 0 ∨ z = 1 ∨ z = -1))
  have he : (𝔼 b, f (ξ b)) = 0 := by
    rw [SqAnSparse_real hs]
    norm_num [f,SqAnInd]
  have h : (∑ b, f (ξ b)) = 0 := by
    have : Nonempty Ω := ⟨b⟩
    rw [Fintype.expect_eq_sum_div_card,div_eq_zero_iff] at he
    exact he.resolve_right (by positivity)
  have hl := single_le_sum (f:=fun a => f (ξ a))
    (fun _ _ => SqAnInd_nonneg _) (mem_univ b)
  by_contra hb
  unfold f at hl h
  rw [h,SqAnInd_true hb] at hl
  norm_num at hl

theorem SqAnSparse_hit (hs : SqMdSparse ξ δ) :
    (𝔼 b, SqAnInd (ξ b ≠ 0)) = δ := by
  rw [SqAnSparse_real hs (fun z => SqAnInd (z ≠ 0))]
  norm_num [SqAnInd]

theorem SqAnSparse_mgf (hs : SqMdSparse ξ δ) (a : ℝ) :
    (𝔼 b, Real.exp (a*SqAnInd (ξ b ≠ 0))) = 1 + δ*(Real.exp a - 1) := by
  rw [SqAnSparse_real hs (fun z => Real.exp (a*SqAnInd (z ≠ 0)))]
  norm_num [SqAnInd]
  ring

theorem SqAnSparse_moment (hs : SqMdSparse ξ δ) (k : ℕ) :
    (𝔼 b, (ξ b:ℝ)^k) = if k = 0 then 1 else if Even k then δ else 0 := by
  rw [SqAnSparse_real hs (fun z => (z:ℝ)^k)]
  by_cases hk : k = 0
  · simp [hk]; ring
  simp only [Int.cast_zero,Int.cast_one,Int.cast_neg,zero_pow hk,one_pow,ite_eq_right hk]
  rcases Nat.even_or_odd k with he|ho
  · rw [ite_eq_left he,he.neg_one_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho),ho.neg_one_pow]; ring

def SqAnSparseMatrix (ξ : Ω → ℤ) (g : κ → ι → Ω) (j : κ) (i : ι) : ℤ := ξ (g j i)

theorem SqAnSparse_ternary (hs : SqMdSparse ξ δ) (g : κ → ι → Ω) :
    SqAnTernary (SqAnSparseMatrix ξ g) := fun j i => SqAnSparse_sign hs (g j i)

variable [Fintype ι] [DecidableEq ι] [Nonempty Ω]

omit [Fintype ι] [DecidableEq ι] in
theorem SqAnRowHits_eq (v : ι → ℤ) (S : Finset ι) :
    (SqAnRowHits v S:ℝ) = ∑ i ∈ S, SqAnInd (v i ≠ 0) := by rw [SqAnSum_ind]; rfl

theorem SqAnSparse_hits (hs : SqMdSparse ξ δ) (S : Finset ι) :
    (𝔼 g : ι → Ω, (SqAnRowHits (ξ ∘ g) S:ℝ)) = S.card * δ := by
  simp_rw [SqAnRowHits_eq]
  rw [expect_sum_comm]
  have he (i : ι) : (𝔼 g : ι → Ω, SqAnInd ((ξ ∘ g) i ≠ 0)) = δ :=
    (SqPrExpect_at i (fun b => SqAnInd (ξ b ≠ 0))).trans (SqAnSparse_hit hs)
  simp_rw [he,sum_const,nsmul_eq_mul]

theorem SqAnSparse_hits_mgf (hs : SqMdSparse ξ δ) (S : Finset ι) (a : ℝ) :
    (𝔼 g : ι → Ω, Real.exp (a*(SqAnRowHits (ξ ∘ g) S:ℝ))) ≤
      Real.exp (S.card * δ * (Real.exp a-1)) := by
  let f (b : Ω) := Real.exp (a*SqAnInd (ξ b ≠ 0))
  have he (g : ι → Ω) : Real.exp (a*(SqAnRowHits (ξ ∘ g) S:ℝ)) =
      ∏ i ∈ S, f (g i) := by rw [SqAnRowHits_eq,mul_sum,Real.exp_sum]; rfl
  simp_rw [he]
  rw [SqPrExpect_pi_pow S f,mul_assoc,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (expect_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [SqAnSparse_mgf hs,add_comm]
  exact Real.add_one_le_exp _


end


section
open Finset

open scoped Classical BigOperators

variable {ι κ J I Ω : Type*} [Fintype Ω] {ξ : Ω → ℤ} {δ : ℝ} {k : ℕ}

def SqAnEntryMoments (ξ : Ω → ℤ) (δ : ℝ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → (𝔼 b, (ξ b:ℝ)^n) = if Even n then δ else 0

theorem SqAnEntryMoments_sparse (hs : SqMdSparse ξ δ) : SqAnEntryMoments ξ δ :=
  fun k hk => (SqAnSparse_moment hs k).trans (ite_eq_right hk)

def SqAnDense (b : Bool) : ℤ := if b then 1 else -1

theorem SqAnEntryMoments_dense : SqAnEntryMoments SqAnDense 1 := by
  intro n _
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  rcases Nat.even_or_odd n with he|ho
  · norm_num [SqAnDense,he.neg_one_pow,he]
  · norm_num [SqAnDense,ho.neg_one_pow,Nat.not_even_iff_odd.mpr ho]

variable [Fintype J]

noncomputable def SqAnCount (e : J → I) (i : I) := (univ.filter (fun t => e t = i)).card

def SqAnEven (e : J → I) : Prop := ∀ j, Even (SqAnCount e (e j))

theorem SqAnCount_ne {e : J → I} {i : I} (hi : i ∈ SqAnSeen e) :
    SqAnCount e i ≠ 0 := by
  obtain ⟨j,rfl⟩ := SqAnSeen_iff.mp hi
  exact card_ne_zero.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem SqAnEven_transport {T : Type*} {e : J → I} {f : J → T}
    (h : ∀ i j, e i = e j ↔ f i = f j) (he : SqAnEven e) : SqAnEven f := by
  intro j
  have hh : univ.filter (fun i => f i = f j) = univ.filter (fun i => e i = e j) := by
    ext i
    simp [h]
  rw [SqAnCount,hh]
  exact he j

variable [Nonempty Ω]

theorem SqAnProduct_moment [Fintype I] [DecidableEq I] (hm : SqAnEntryMoments ξ δ)
    (e : J → I) :
    (𝔼 g : I → Ω, ∏ j, (ξ (g (e j)):ℝ)) =
      if SqAnEven e then δ^(SqAnSeen e).card else 0 := by
  have hh (g : I → Ω) : ∏ j, (ξ (g (e j)):ℝ) =
      ∏ i ∈ SqAnSeen e, (ξ (g i):ℝ)^(SqAnCount e i) := by
    rw [← prod_fiberwise_of_maps_to' (s:=univ) (t:=SqAnSeen e)
      (g:=e) (fun j _ => SqAnSeen_mem e j) (fun i => (ξ (g i):ℝ))]
    apply prod_congr rfl
    intro i _
    rw [prod_const]
    congr 2
    ext j
    simp
  simp_rw [hh]
  rw [SqPrExpect_pi_sub (SqAnSeen e) (fun i b => (ξ b:ℝ)^(SqAnCount e i))]
  by_cases he : SqAnEven e
  · rw [ite_eq_left he,← prod_const]
    apply prod_congr rfl
    intro i hi
    rw [hm _ (SqAnCount_ne hi)]
    obtain ⟨j,rfl⟩ := SqAnSeen_iff.mp hi
    exact ite_eq_left (he j)
  rw [ite_eq_right he]
  unfold SqAnEven at he
  obtain ⟨j,hj⟩ := not_forall.mp he
  exact prod_eq_zero (SqAnSeen_mem e j)
    ((hm _ (SqAnCount_ne (SqAnSeen_mem e j))).trans (ite_eq_right hj))

def SqAnPaired (w : SqAnWalk ι κ k) : Prop := SqAnClosed w ∧ SqAnEven (SqAnEdge w)

noncomputable def SqAnPatternWeight (δ : ℝ) (w : SqAnWalk ι κ k) : ℝ :=
  if SqAnPaired w then δ^(SqAnSeen (SqAnEdge w)).card else 0

theorem SqAnPatternWeight_nonneg (hd : 0 ≤ δ) (w : SqAnWalk ι κ k) :
    0 ≤ SqAnPatternWeight δ w := by unfold SqAnPatternWeight; split <;> positivity

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem SqAnWalk_expect (hm : SqAnEntryMoments ξ δ) (w : SqAnWalk ι κ k) :
    (𝔼 g : κ → ι → Ω, SqAnWalkTerm (SqAnSparseMatrix ξ g) w) =
      SqAnPatternWeight δ w := by
  have he : (𝔼 g : κ → ι → Ω, SqAnMonomial (SqAnSparseMatrix ξ g) w) =
      𝔼 g : κ × ι → Ω, ∏ j, (ξ (g (SqAnEdge w j)):ℝ) :=
    Fintype.expect_equiv (Equiv.curry κ ι Ω).symm _ _ (fun _ => rfl)
  unfold SqAnWalkTerm
  rw [← mul_expect,he,SqAnProduct_moment hm]
  by_cases hc : SqAnClosed w <;> simp [SqAnPatternWeight,SqAnPaired,SqAnInd,hc]

theorem SqAnTrace_expect (hm : SqAnEntryMoments ξ δ) (k : ℕ) :
    (𝔼 g : κ → ι → Ω, SqAnTrace (SqAnSparseMatrix ξ g) k) =
      ∑ w : SqAnWalk ι κ k, SqAnPatternWeight δ w := by
  simp_rw [SqAnTrace_walk]
  rw [expect_sum_comm]
  exact sum_congr rfl fun w _ => SqAnWalk_expect hm w


end


section
open Finset

open scoped Classical BigOperators

theorem SqAnDense_mgf : SqAnSubgaussian (fun b => (SqAnDense b:ℝ)) := by
  let e : Bool ≃ Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩
  refine SqAnSubgaussian_symm ?_ e ?_
  · intro b
    cases b <;> norm_num [SqAnDense]
  intro b
  cases b <;> norm_num [SqAnDense,e]

variable {n : ℕ} {x y : Fin n → ℝ}

theorem SqAnDense_variance (hx : SqPrSq x ≤ 1) (hy : SqPrSq y ≤ 1) :
    ∑ j, ∑ i, (Real.sqrt n * (x i*y j))^2 / 2 ≤ (n:ℝ)/2 := by
  have he (j i : Fin n) : (Real.sqrt n * (x i*y j))^2 / 2 =
      (n:ℝ)/2 * (y j)^2 * (x i)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  simp_rw [he,← mul_sum,← sum_mul,← mul_sum]
  exact (mul_le_of_le_one_right (by positivity) hx).trans
    (mul_le_of_le_one_right (by positivity) hy)

theorem SqAnDense_bilinear (hx : SqPrSq x ≤ 1) (hy : SqPrSq y ≤ 1) :
    (𝔼 g : Fin n → Fin n → Bool,
      Real.exp (Real.sqrt n * SqAnBilinear (SqAnSparseMatrix SqAnDense g) x y)) ≤
      Real.exp (n/2) := by
  have he (g : Fin n → Fin n → Bool) :
      Real.sqrt n * SqAnBilinear (SqAnSparseMatrix SqAnDense g) x y =
      ∑ j, ∑ i, Real.sqrt n * (x i*y j) * (SqAnDense (g j i):ℝ) := by
    rw [SqAnBilinear_eq]
    simp only [SqAnSparseMatrix,mul_sum,mul_assoc]
  simp_rw [he]
  exact (SqAnSubgaussian_array SqAnDense_mgf univ (fun j i => Real.sqrt n * (x i*y j))).trans
    (Real.exp_le_exp.mpr (SqAnDense_variance hx hy))


end


section
open Finset

open scoped Classical BigOperators

variable {n l : ℕ} {E : Finset (Fin n → ℝ)}

theorem SqAnNetSum_mgf (he : SqAnUnitNet E) :
    (𝔼 g : Fin n → Fin n → Bool, SqAnNetSum E (SqAnSparseMatrix SqAnDense g)) ≤
      Real.exp (50*(n:ℝ)) := by
  unfold SqAnNetSum
  rw [expect_sum_comm]
  have h (p : (Fin n → ℝ) × (Fin n → ℝ)) (hp : p ∈ E ×ˢ E) :=
    SqAnDense_bilinear (he.2.1 p.1 (mem_product.mp hp).1) (he.2.1 p.2 (mem_product.mp hp).2)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
  have hc := he.1
  rw [Fintype.card_fin] at hc
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hc (Nat.cast_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem SqAnDense_moment (hn : 0 < n) (hl : 2*l ≤ n) :
    (𝔼 g : Fin n → Fin n → Bool, SqAnTrace (SqAnSparseMatrix SqAnDense g) (2*l)) ≤
      (n:ℝ) * (SqAnTraceScale n)^(2*l) * 2 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨E,he⟩ := SqAnUnitNet_exists (Fin n)
  refine (expect_le_expect (s:=univ) (fun g _ => SqAnTrace_net hn hl he
    (SqAnSparseMatrix SqAnDense g))).trans ?_
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const,← mul_expect]
  have hu : 0 ≤ SqAnTraceScale n := by unfold SqAnTraceScale; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := mul_le_mul_of_nonneg_left (SqAnNetSum_mgf he)
    (Real.exp_pos (-(50*(n:ℝ)))).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  linarith


end


section
open Finset

open scoped Classical BigOperators

variable {ι κ J I K : Type*} {k : ℕ}

def SqAnKernel (p : J → ι) (i j : J) : Prop := p i = p j

theorem SqAnKernel_iff {p : J → ι} {q : J → I} :
    SqAnKernel p = SqAnKernel q ↔ ∀ i j, p i = p j ↔ q i = q j := by
  constructor
  · intro h i j
    exact iff_of_eq (congrFun (congrFun h i) j)
  exact fun h => funext fun i => funext fun j => propext (h i j)

abbrev SqAnShape (k : ℕ) :=
  (Fin (k+1) → Fin (k+1) → Prop) × (Fin k → Fin k → Prop)

def SqAnWalkShape (w : SqAnWalk ι κ k) : SqAnShape k := (SqAnKernel w.1,SqAnKernel w.2)

theorem SqAnPaired_shape {v : SqAnWalk ι κ k} {w : SqAnWalk I K k}
    (h : SqAnWalkShape v = SqAnWalkShape w) (hv : SqAnPaired v) : SqAnPaired w := by
  obtain ⟨hp,hq⟩ := Prod.mk.inj h
  have hp' := SqAnKernel_iff.mp hp
  have hq' := SqAnKernel_iff.mp hq
  refine ⟨(hp' _ _).mp hv.1,SqAnEven_transport ?_ hv.2⟩
  intro i j
  simp only [SqAnEdge,Prod.mk.injEq,hp',hq']

variable [Fintype J]

noncomputable def SqAnLabel (p : J → ι) (j : J) : SqAnSeen p := ⟨p j,SqAnSeen_mem p j⟩

noncomputable def SqAnRep (p : J → ι) (a : SqAnSeen p) : J :=
  (SqAnSeen_iff.mp a.property).choose

theorem SqAnRep_spec (p : J → ι) (a : SqAnSeen p) : p (SqAnRep p a) = a.val :=
  (SqAnSeen_iff.mp a.property).choose_spec

noncomputable def SqAnRelabel (p : J → ι) (I : Type*) :
    (SqAnSeen p ↪ I) ≃ {q : J → I // SqAnKernel q = SqAnKernel p} where
  toFun e := ⟨fun j => e (SqAnLabel p j), SqAnKernel_iff.mpr (fun i j => by
    rw [e.injective.eq_iff,Subtype.mk.injEq]; rfl)⟩
  invFun q := {
    toFun := fun a => q.val (SqAnRep p a)
    inj' := fun a b he => by
      have hh := (SqAnKernel_iff.mp q.property _ _).mp he
      rw [SqAnRep_spec p a,SqAnRep_spec p b] at hh
      exact Subtype.ext hh
  }
  left_inv e := by
    ext a
    change e (SqAnLabel p (SqAnRep p a)) = e a
    exact congrArg e (Subtype.ext (SqAnRep_spec p a))
  right_inv q := by
    apply Subtype.ext
    funext j
    exact (SqAnKernel_iff.mp q.property _ _).mpr (SqAnRep_spec p (SqAnLabel p j))

theorem SqAnRelabel_card (p : J → ι) (I : Type*) [Fintype I] [DecidableEq J] :
    (univ.filter (fun q : J → I => SqAnKernel q = SqAnKernel p)).card =
      (Fintype.card I).descFactorial (SqAnSeen p).card := by
  rw [← Fintype.card_subtype,← Fintype.card_congr (SqAnRelabel p I),
    Fintype.card_embedding_eq,Fintype.card_coe]

noncomputable def SqAnFiber (I K : Type*) [Fintype I] [Fintype K] (s : SqAnShape k) :
    Finset (SqAnWalk I K k) := univ.filter (fun w => SqAnWalkShape w = s)

theorem SqAnFiber_mem [Fintype I] [Fintype K] {w : SqAnWalk I K k} {s : SqAnShape k} :
    w ∈ SqAnFiber I K s ↔ SqAnWalkShape w = s := by simp [SqAnFiber]

theorem SqAnFiber_card (p : SqAnWalk ι κ k) (I K : Type*) [Fintype I] [Fintype K] :
    (SqAnFiber I K (SqAnWalkShape p)).card =
      (Fintype.card I).descFactorial (SqAnSeen p.1).card *
      (Fintype.card K).descFactorial (SqAnSeen p.2).card := by
  rw [← SqAnRelabel_card,← SqAnRelabel_card,← card_product]
  congr 1
  ext w
  simp [SqAnFiber,SqAnWalkShape]


end


section
open Finset

open scoped Classical BigOperators

variable {ι κ : Type*} {k d m n : ℕ} {δ : ℝ}

theorem SqAnCompare_number {v e : ℕ} (hv : 1 ≤ v) (he : v ≤ e+1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hm : 0 < m) (hr : d*δ ≤ m) :
    (d:ℝ)^v * δ^e ≤ (d:ℝ)/m * m^v := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
  have he' : s ≤ e := by omega
  calc
    _ ≤ (d:ℝ)^(s+1) * δ^s := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hd hd' he') (by positivity)
    _ = d * ((d:ℝ)*δ)^s := by rw [pow_succ,mul_pow]; ring
    _ ≤ d * (m:ℝ)^s := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hr _) (Nat.cast_nonneg _)
    _ = (d:ℝ)/m * m^(s+1) := by rw [pow_succ]; field_simp

noncomputable def SqAnVertices (w : SqAnWalk ι κ k) : ℕ :=
  (SqAnSeen w.1).card + (SqAnSeen w.2).card

theorem SqAnVertices_pos (w : SqAnWalk ι κ k) : 1 ≤ SqAnVertices w := by
  have hp := card_pos.mpr (show (SqAnSeen w.1).Nonempty from ⟨_,SqAnSeen_mem w.1 0⟩)
  unfold SqAnVertices
  omega

theorem SqAnFiber_lower (w : SqAnWalk ι κ k) (hm : m+k ≤ n) :
    m^(SqAnVertices w) ≤ (SqAnFiber (Fin n) (Fin n) (SqAnWalkShape w)).card := by
  rw [SqAnFiber_card,Fintype.card_fin,SqAnVertices,pow_add]
  have hi := SqAnSeen_card w.1
  have hj := SqAnSeen_card w.2
  rw [Fintype.card_fin] at hi hj
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left (by omega : m ≤ n + 1 - (SqAnSeen w.1).card) _).trans
      (Nat.pow_sub_le_descFactorial _ _)
  exact (Nat.pow_le_pow_left (by omega : m ≤ n + 1 - (SqAnSeen w.2).card) _).trans
    (Nat.pow_sub_le_descFactorial _ _)

variable [Fintype ι] [Fintype κ]

theorem SqAnFiber_upper (w : SqAnWalk ι κ k)
    (hi : Fintype.card ι ≤ d) (hj : Fintype.card κ ≤ d) :
    (SqAnFiber ι κ (SqAnWalkShape w)).card ≤ d^(SqAnVertices w) := by
  rw [SqAnFiber_card,SqAnVertices,pow_add]
  exact Nat.mul_le_mul
    ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hi _))
    ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hj _))

theorem SqAnFiber_compare (s : SqAnShape k)
    (hi : Fintype.card ι ≤ d) (hj : Fintype.card κ ≤ d)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hm : 0 < m) (hr : d*δ ≤ m) (hn : m+k ≤ n) :
    ∑ w ∈ SqAnFiber ι κ s, SqAnPatternWeight δ w ≤
      (d:ℝ)/m * ∑ w ∈ SqAnFiber (Fin n) (Fin n) s, SqAnPatternWeight 1 w := by
  let S := SqAnFiber ι κ s
  have hp : 0 ≤ (d:ℝ)/m * ∑ w ∈ SqAnFiber (Fin n) (Fin n) s, SqAnPatternWeight 1 w :=
    mul_nonneg (by positivity) (sum_nonneg (fun _ _ => SqAnPatternWeight_nonneg (by norm_num) _))
  by_cases hs : S.Nonempty
  · obtain ⟨w,hw,hmax⟩ := S.exists_max_image (SqAnPatternWeight δ) hs
    have hs' : SqAnWalkShape w = s := SqAnFiber_mem.mp hw
    refine le_trans (sum_le_sum hmax) ?_
    rw [sum_const,nsmul_eq_mul]
    by_cases hw' : SqAnPaired w
    · have h1 (v : SqAnWalk (Fin n) (Fin n) k) (hv : v ∈ SqAnFiber (Fin n) (Fin n) s) :
          SqAnPatternWeight 1 v = 1 := by
        have h := SqAnPaired_shape (hs'.trans (SqAnFiber_mem.mp hv).symm) hw'
        simp [SqAnPatternWeight,h]
      rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one,SqAnPatternWeight,ite_eq_left hw']
      have hu := SqAnFiber_upper w hi hj
      have hl := SqAnFiber_lower w hn
      rw [hs'] at hu hl
      have hu' : (S.card:ℝ) ≤ (d:ℝ)^SqAnVertices w := by exact_mod_cast hu
      have hl' : (m:ℝ)^SqAnVertices w ≤ (SqAnFiber (Fin n) (Fin n) s).card :=
        by exact_mod_cast hl
      exact (mul_le_mul_of_nonneg_right hu' (by positivity)).trans
        ((SqAnCompare_number (SqAnVertices_pos w) (SqAnWalk_size w) hd hd' hm hr).trans
          (mul_le_mul_of_nonneg_left hl' (by positivity)))
    rw [SqAnPatternWeight,ite_eq_right hw',mul_zero]
    exact hp
  change (∑ w ∈ S, SqAnPatternWeight δ w) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  exact hp

theorem SqAnWalk_compare (hi : Fintype.card ι ≤ d) (hj : Fintype.card κ ≤ d)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hm : 0 < m) (hr : d*δ ≤ m) (hn : m+k ≤ n) :
    (∑ w : SqAnWalk ι κ k, SqAnPatternWeight δ w) ≤
      (d:ℝ)/m * ∑ w : SqAnWalk (Fin n) (Fin n) k, SqAnPatternWeight 1 w := by
  let S := SqAnSeen (SqAnWalkShape (ι:=ι) (κ:=κ) (k:=k)) ∪
    SqAnSeen (SqAnWalkShape (ι:=Fin n) (κ:=Fin n) (k:=k))
  have hs : ∀ w ∈ (univ : Finset (SqAnWalk ι κ k)), SqAnWalkShape w ∈ S :=
    fun w _ => mem_union_left _ (SqAnSeen_mem _ w)
  have ht : ∀ w ∈ (univ : Finset (SqAnWalk (Fin n) (Fin n) k)), SqAnWalkShape w ∈ S :=
    fun w _ => mem_union_right _ (SqAnSeen_mem _ w)
  rw [← sum_fiberwise_of_maps_to hs,← sum_fiberwise_of_maps_to ht,mul_sum]
  exact sum_le_sum (fun s _ => SqAnFiber_compare s hi hj hd hd' hm hr hn)


end


section
open Finset

open scoped Classical BigOperators

variable {ι κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [Nonempty Ω] {ξ : Ω → ℤ} {δ : ℝ} {d m l : ℕ}

theorem SqAnSparse_trace (hs : SqMdSparse ξ δ)
    (hi : Fintype.card ι ≤ d) (hj : Fintype.card κ ≤ d)
    (hm : 0 < m) (hr : d*δ ≤ m) (hl : 2*l ≤ m) :
    (𝔼 g : κ → ι → Ω, SqAnTrace (SqAnSparseMatrix ξ g) (2*l)) ≤
      4*d * (SqAnTraceScale (2*m))^(2*l) := by
  rw [SqAnTrace_expect (SqAnEntryMoments_sparse hs)]
  have hn : m+2*l ≤ 2*m := by omega
  refine (SqAnWalk_compare hi hj hs.1 (by linarith [hs.2.1]) hm hr hn).trans ?_
  rw [← SqAnTrace_expect SqAnEntryMoments_dense]
  have h := SqAnDense_moment (show 0 < 2*m by omega) (show 2*l ≤ 2*m by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d:ℝ)/m)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by field_simp; ring)

noncomputable def SqAnSparseCost (m : ℕ) : ℝ := SqAnTraceScale (2*m) * Real.exp 1

theorem SqAnSparseCost_eq (m : ℕ) : SqAnSparseCost m = 320000 * (m:ℝ) * Real.exp 1 := by
  rw [SqAnSparseCost,SqAnTraceScale_eq,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem SqAnSparseCost_pos (hm : 0 < m) : 0 < SqAnSparseCost m := by
  rw [SqAnSparseCost_eq]
  positivity

theorem SqAnSparseCost_power (d m l : ℕ) :
    (4*d * Real.exp (-(2*(l:ℝ)))) * SqAnSparseCost m ^ (2*l) =
      4*d * SqAnTraceScale (2*m) ^ (2*l) := by
  rw [SqAnSparseCost,mul_pow,← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one]
  rw [mul_mul_mul_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]



theorem SqAnOperator_probability (hs : SqMdSparse ξ δ)
    (hi : Fintype.card ι ≤ d) (hj : Fintype.card κ ≤ d)
    (hm : 0 < m) (hr : d*δ ≤ m) (hl : 2*l ≤ m) :
    SqAnProb (fun g : κ → ι → Ω =>
      ¬ SqAnOperator (SqAnSparseMatrix ξ g) (SqAnSparseCost m)) ≤
      4*d * Real.exp (-(2*(l:ℝ))) := by
  have hp := SqAnSparseCost_pos hm
  have hh := SqPrProb_markov (P:=fun g : κ → ι → Ω =>
    ¬ SqAnOperator (SqAnSparseMatrix ξ g) (SqAnSparseCost m))
    (fun g => SqAnTrace (SqAnSparseMatrix ξ g) (2*l))
    (fun g => SqAnTrace_nonneg _ l) (fun _ h => SqAnTrace_lower hp.le h l)
  apply le_of_mul_le_mul_right _ (pow_pos hp (2*l))
  rw [SqAnSparseCost_power]
  exact hh.trans (SqAnSparse_trace hs hi hj hm hr hl)


end


section
open Finset

open scoped Classical BigOperators

theorem SqAnPower_linear {r : ℝ} (hr : 3 ≤ r) {n : ℕ} (hn : 2 ≤ n) :
    1 + 2*n*(r-1) ≤ r^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; nlinarith
  | succ n hn ih =>
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ,Nat.cast_succ]
    have h1 : 2 ≤ r^n := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ r-1 by linarith)]

variable {ι W Ω : Type*} {a : ℝ}

theorem SqAnLost_exp (v : ι → ℤ) (S : Finset ι) (ha : 3 ≤ Real.exp a) :
    Real.exp (a * SqAnLost v S) ≤ 1 + 2 * (Real.exp (a * SqAnRowHits v S) - 1 -
      (SqAnRowHits v S:ℝ) * (Real.exp a - 1)) := by
  by_cases hh : 2 ≤ SqAnRowHits v S
  · rw [SqAnLost,ite_eq_left hh,mul_comm a,Real.exp_nat_mul]
    linarith [SqAnPower_linear ha hh]
  rw [SqAnLost,ite_eq_right hh]
  rcases (show SqAnRowHits v S = 0 ∨ SqAnRowHits v S = 1 by omega) with h|h <;> simp [h]

theorem SqAnLoss_mgf_real {v δ : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (ha : 3 ≤ Real.exp a) (hm : v*δ*Real.exp a ≤ 1) :
    1 + 2*(Real.exp (v*δ*(Real.exp a-1))-1-v*δ*(Real.exp a-1)) ≤
      Real.exp (2*(v*δ*Real.exp a)^2) := by
  have hp : 0 ≤ v*δ*(Real.exp a-1) := mul_nonneg (by positivity) (by linarith)
  have he : v*δ*(Real.exp a-1) ≤ v*δ*Real.exp a :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
    ((abs_of_nonneg hp).trans_le (he.trans hm)))
  linarith [Real.add_one_le_exp (2*(v*δ*Real.exp a)^2),pow_le_pow_left₀ hp he 2]

variable [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι] {ξ : Ω → ℤ} {δ : ℝ}

theorem SqAnSparse_lost_mgf (hs : SqMdSparse ξ δ) (S : Finset ι) (ha : 3 ≤ Real.exp a)
    (hm : S.card*δ*Real.exp a ≤ 1) :
    (𝔼 g : ι → Ω, Real.exp (a*SqAnLost (ξ ∘ g) S)) ≤
      Real.exp (2*(S.card*δ*Real.exp a)^2) := by
  refine (expect_le_expect (s:=univ) (fun g _ => SqAnLost_exp (ξ ∘ g) S ha)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect,
    expect_sub_distrib,expect_sub_distrib,Fintype.expect_const,← expect_mul,SqAnSparse_hits hs S]
  refine le_trans ?_ (SqAnLoss_mgf_real (Nat.cast_nonneg _) hs.1 ha hm)
  linarith [SqAnSparse_hits_mgf hs S a]

variable [Fintype W] [DecidableEq W] {K : ℝ}

theorem SqAnSparse_lost_bound (hs : SqMdSparse ξ δ) (S : Finset ι) (ha : 3 ≤ Real.exp a)
    (ha' : 0 ≤ a) (hm : S.card*δ*Real.exp a ≤ 1)
    (hz : Fintype.card W * (S.card*δ*Real.exp a)^2 ≤ (S.card:ℝ)) :
    SqPrProb (fun g : W → ι → Ω =>
      K*S.card < ∑ j, (SqAnLost (SqAnSparseMatrix ξ g j) S:ℝ)) ≤
      Real.exp (-(S.card*(a*K-2))) := by
  let f (g : W → ι → Ω) := a * ∑ j, (SqAnLost (SqAnSparseMatrix ξ g j) S:ℝ)
  let F (v : ι → Ω) := Real.exp (a*SqAnLost (ξ ∘ v) S)
  have he (g : W → ι → Ω) : Real.exp (f g) = ∏ j, F (g j) := by
    unfold f
    rw [mul_sum,Real.exp_sum]
    rfl
  have he' : (𝔼 g, Real.exp (f g)) ≤ Real.exp (2*S.card) := by
    simp_rw [he]
    rw [SqPrExpect_pi_pow univ F,card_univ]
    refine (pow_le_pow_left₀ (expect_nonneg fun _ _ => (Real.exp_pos _).le)
      (SqAnSparse_lost_mgf hs S ha hm) _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith
  apply SqPrProb_exp f he'
  intro g hg
  unfold f
  linarith [mul_le_mul_of_nonneg_left hg.le ha']


end


section
open Finset

open scoped Classical BigOperators

variable {ι W Ω : Type*} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [Nonempty Ω] {ξ : Ω → ℤ} {δ Δ a K h : ℝ} {Z n : ℕ}

theorem SqAnSparse_degree (hs : SqMdSparse ξ δ)
    (hd : Δ = Fintype.card W * δ) (i : ι) :
    SqPrProb (fun g : W → ι → Ω =>
      (∑ j, SqAnInd (SqAnSparseMatrix ξ g j i ≠ 0)) < Δ/2) ≤
      Real.exp (-(Δ/10)) := by
  let F (v : ι → Ω) := Real.exp (-1*SqAnInd (ξ (v i) ≠ 0))
  let f (g : W → ι → Ω) := -1 * ∑ j, SqAnInd (SqAnSparseMatrix ξ g j i ≠ 0)
  have he (g : W → ι → Ω) : Real.exp (f g) = ∏ j, F (g j) := by
    unfold f
    rw [mul_sum,Real.exp_sum]
    rfl
  have he' : (𝔼 v, F v) ≤ Real.exp (-(3*δ/5)) := by
    unfold F
    rw [SqPrExpect_at i (fun b => Real.exp (-1 * SqAnInd (ξ b ≠ 0))),SqAnSparse_mgf hs]
    have he₁ : Real.exp (-1) ≤ 2/5 := by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith [Real.exp_one_gt_d9]
    linarith [Real.add_one_le_exp (-(3*δ/5)),mul_le_mul_of_nonneg_left he₁ hs.1]
  have hm : (𝔼 g, Real.exp (f g)) ≤ Real.exp (-(3*Δ/5)) := by
    simp_rw [he]
    rw [SqPrExpect_pi_pow univ F,card_univ]
    refine (pow_le_pow_left₀ (expect_nonneg fun _ _ => (Real.exp_pos _).le) he' _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,hd]
    linarith
  apply SqPrProb_exp f hm
  intro g hg
  unfold f
  linarith

theorem SqAnSparse_lost_n (hs : SqMdSparse ξ δ)
    (ha : 3 ≤ Real.exp a) (ha' : 0 ≤ a)
    (hh : 0 ≤ h) (hN : (Fintype.card ι:ℝ) ≤ Real.exp h) (hk : 2+6*h ≤ a*K)
    (hm : Z*δ*Real.exp a ≤ 1) (hz : Fintype.card W * Z * (δ*Real.exp a)^2 ≤ (1:ℝ))
    (hn : 1 ≤ n) (hn' : n ≤ Z) :
    SqPrProb (fun g : W → ι → Ω => ∃ S : Finset ι, S.card = n ∧
      K*S.card < ∑ j, (SqAnLost (SqAnSparseMatrix ξ g j) S:ℝ)) ≤
      Real.exp (-(5*h)) := by
  let P (S : Finset ι) (g : W → ι → Ω) :=
    K*S.card < ∑ j, (SqAnLost (SqAnSparseMatrix ξ g j) S:ℝ)
  refine (SqPrProb_union_le (powersetCard n univ) P
    (r:=Real.exp (-(n*(a*K-2)))) ?_ ?_).trans ?_
  · rintro g ⟨S,hS,hb⟩
    exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hS⟩,hb⟩
  · intro S hS
    have hSn : S.card = n := (mem_powersetCard.mp hS).2
    have hSz : (S.card:ℝ) ≤ Z := by exact_mod_cast hSn.le.trans hn'
    rw [← hSn]
    apply SqAnSparse_lost_bound hs S ha ha'
    · exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hSz hs.1) (Real.exp_pos _).le) hm
    · have hq : (Fintype.card W:ℝ)*S.card*(δ*Real.exp a)^2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSz (Nat.cast_nonneg _))
          (sq_nonneg _)).trans hz
      linarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) S.card)]
  rw [card_powersetCard,card_univ]
  refine (mul_le_mul_of_nonneg_right (SqAnChoose hN) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hn'' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right hn'' hh]

theorem SqAnExpansion_probability (hs : SqMdSparse ξ δ)
    (hd : Δ = Fintype.card W * δ) (hD : 50*h ≤ Δ)
    (ha : 3 ≤ Real.exp a) (ha' : 0 ≤ a)
    (hh : 0 ≤ h) (hN : (Fintype.card ι:ℝ) ≤ Real.exp h) (hk : 2+6*h ≤ a*K)
    (hm : Z*δ*Real.exp a ≤ 1) (hz : Fintype.card W * Z * (δ*Real.exp a)^2 ≤ (1:ℝ))
    (hZ : (Z:ℝ) ≤ Real.exp h) :
    SqAnProb (fun g : W → ι → Ω => ¬ SqAnExpansion (SqAnSparseMatrix ξ g) Z Δ K) ≤
      2 * Real.exp (-(4*h)) := by
  let P (i : ι) (g : W → ι → Ω) :=
    (∑ j, SqAnInd (SqAnSparseMatrix ξ g j i ≠ 0)) < Δ/2
  let Q (n : ℕ) (g : W → ι → Ω) := ∃ S : Finset ι, S.card = n ∧
    K*S.card < ∑ j, (SqAnLost (SqAnSparseMatrix ξ g j) S:ℝ)
  have hp : SqPrProb (fun g => ∃ i, P i g) ≤ Real.exp (-(4*h)) := by
    refine (SqAnProb_union_le P (fun i => SqAnSparse_degree hs hd i)).trans ?_
    refine (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have hq : SqPrProb (fun g => ∃ n ∈ Icc 1 Z, Q n g) ≤ Real.exp (-(4*h)) := by
    refine (SqPrProb_union_le (Icc 1 Z) Q (fun _ => id)
      (fun _ hn => SqAnSparse_lost_n hs ha ha' hh hN hk hm hz (mem_Icc.mp hn).1
        (mem_Icc.mp hn).2)).trans ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    refine (mul_le_mul_of_nonneg_right hZ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  rw [two_mul]
  refine le_trans ?_ ((SqPrProb_or _ _).trans (add_le_add hp hq))
  apply SqAnProb_mono
  intro g hg
  by_contra hb
  push Not at hb
  refine hg ⟨SqAnSparse_ternary hs g,fun i => le_of_not_gt (hb.1 i),?_⟩
  intro S hS
  by_cases he : S = ∅
  · simp [he,SqAnLost,SqAnRowHits]
  exact le_of_not_gt fun hu => hb.2 S.card (mem_Icc.mpr
    ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr he),hS⟩) ⟨S,rfl,hu⟩


end


section
open Finset

open scoped Classical BigOperators

variable {ι κ Ω : Type*} [Fintype κ] [Fintype ι] {A : κ → ι → ℤ}
    {δ Δ K U a h : ℝ} {d m Z l r : ℕ}

noncomputable def SqAnShiftCost (Y : ℤ) (U : ℝ) : ℝ := 2*((Y:ℝ)^2+U)

noncomputable def SqAnDeletionCost (Y : ℤ) (U Δ : ℝ) (r : ℕ) : ℝ :=
  (1 + SqAnShiftCost Y U / (Δ/4))^r

def SqAnBlock (f : κ ↪ ι) (Y : ℤ) (A : κ → ι → ℤ) (Z : ℕ) (U Δ : ℝ) (r : ℕ) : Prop :=
  SqAnOperator A U ∧ SqAnOperator (SqAnShift f Y A) (SqAnShiftCost Y U) ∧
  SqAnRobust (SqAnShift f Y A) Z (SqAnDeletionCost Y U Δ r)

theorem SqAnBlock_of_expansion (ho : SqAnOperator A U) (hu : 0 ≤ U)
    (he : SqAnExpansion A Z Δ K) (hk : 0 ≤ K) (hD : 0 < Δ)
    (hr : (4*(K+1)/Δ)^r * Z < (1:ℝ)) (f : κ ↪ ι) (Y : ℤ) :
    SqAnBlock f Y A Z U Δ r := by
  have hh := SqAnShift_op f Y ho
  exact ⟨ho,hh,SqAnPeeling_robust (U:=2*((Y:ℝ)^2+U)) hh (SqAnExpansion_peeling he hD f Y)
    (by positivity) (by positivity) (by positivity) hr⟩

theorem SqAnBlock_hyp (f : κ ↪ ι) (Y : ℤ) (hb : SqAnBlock f Y A Z U Δ r)
    (hu : 0 ≤ U) :
    SqAnRealRobust (SqAnShift f Y A) Z (SqAnDeletionCost Y U Δ r) ∧
    ∀ j, SqAnLength (SqAnShift f Y A j) ≤ SqAnShiftCost Y U :=
  ⟨SqAnRobust_real hb.2.2,SqAnOperator_length hb.2.1 (by unfold SqAnShiftCost; positivity)⟩

variable [DecidableEq ι] [DecidableEq κ] [Fintype Ω] [Nonempty Ω] {ξ : Ω → ℤ}



theorem SqAnBlock_probability (hs : SqMdSparse ξ δ)
    (hd : Δ = Fintype.card κ * δ) (hD : 50*h ≤ Δ)
    (ha : 3 ≤ Real.exp a) (ha' : 0 ≤ a)
    (hh : 0 < h) (hN : (d:ℝ) ≤ Real.exp h) (hk : 2+6*h ≤ a*K) (hk' : 0 ≤ K)
    (hm : Z*δ*Real.exp a ≤ 1) (hz : Fintype.card κ * Z * (δ*Real.exp a)^2 ≤ (1:ℝ))
    (hZ : Z ≤ d) (hi : Fintype.card ι ≤ d) (hj : Fintype.card κ ≤ d)
    (hm' : 0 < m) (hr : d*δ ≤ m) (hl : 2*l ≤ m) (hl' : 5*h ≤ 2*(l:ℝ))
    (hr' : (4*(K+1)/Δ)^r * Z < (1:ℝ)) :
    SqAnProb (fun g : κ → ι → Ω => ¬ ∀ (f : κ ↪ ι) (Y : ℤ),
      SqAnBlock f Y (SqAnSparseMatrix ξ g) Z (SqAnSparseCost m) Δ r) ≤
      6 * Real.exp (-(4*h)) := by
  have hp := SqAnOperator_probability hs hi hj hm' hr hl
  have he := SqAnExpansion_probability hs hd hD ha ha' hh.le
    ((Nat.cast_le.mpr hi).trans hN) hk hm hz ((Nat.cast_le.mpr hZ).trans hN)
  have hc : 4*d * Real.exp (-(2*(l:ℝ))) ≤ 4 * Real.exp (-(4*h)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]; linarith
  have hv : 0 < Δ := by linarith
  rw [show (6:ℝ) = 4+2 by norm_num,add_mul]
  refine le_trans ?_ ((SqPrProb_or _ _).trans (add_le_add (hp.trans hc) he))
  apply SqAnProb_mono
  intro g hbad
  by_contra ht
  push Not at ht
  exact hbad (SqAnBlock_of_expansion ht.1 (SqAnSparseCost_pos hm').le ht.2 hk' hv hr')


end





section
open Matrix Finset

def SqTwRight (B I : Type*) : I ↪ B ⊕ I := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩



structure SqTwStable {B I : Type*} [Fintype B] [Fintype I]
    (R : I → B ⊕ I → ℤ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  upper : SqAnOperator R H
  solve : ∀ x, SqPrSq (x ∘ Sum.inr) ≤
    SqPrSq (x ∘ Sum.inl) + SqPrSq (SqTwAction (Matrix.of R) x)

section
variable {B I : Type*} [Fintype B] [Fintype I] {U Y H : ℝ}

theorem SqTwShift_calc {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : 0 ≤ U) (hy : 4 * U + 2 ≤ Y^2)
    (h : Y^2 * b ≤ 2 * (U * (a + b) + d)) : b ≤ a + d := by
  by_contra! hbad
  have h₁ := mul_le_mul_of_nonneg_right hy hb
  have h₂ := mul_le_mul_of_nonneg_left (show a ≤ b by linarith) hu
  linarith

theorem SqTwStable_shift {A : I → B ⊕ I → ℤ} {y : ℤ}
    (ho : SqAnOperator A U) (hu : 0 ≤ U) (hy : 4 * U + 2 ≤ (y:ℝ)^2) :
    SqTwStable (SqAnShift (SqTwRight B I) y A) (SqAnShiftCost y U) := by
  let f := SqTwRight B I
  refine ⟨by unfold SqAnShiftCost; positivity, SqAnShift_op f y ho, ?_⟩
  intro x
  let g := SqTwAction (Matrix.of A) x
  let z := SqTwAction (Matrix.of (SqAnShift f y A)) x
  have he : z - g = fun i => (y:ℝ) * (x ∘ Sum.inr) i := by
    funext i
    change SqAnDot (SqAnShift f y A i) x - SqAnDot (A i) x = _
    have hs : SqAnDot (SqAnShift f y A i) x =
        SqAnDot (SqAnDiagonal f y i) x + SqAnDot (A i) x := by
      simp only [SqAnDot, SqAnShift, add_smul, sum_add_distrib]
    rw [hs, add_sub_cancel_right, SqAnDiagonal_dot]
    rfl
  have hz := SqTwSq_sub z g
  rw [he, SqPrSq_scale, add_comm (SqPrSq z)] at hz
  have hg : SqPrSq g ≤ U * SqPrSq x := ho x
  rw [SqTwSq_split x] at hg
  exact SqTwShift_calc (SqPrSq_nonneg _) (SqPrSq_nonneg _) (SqPrSq_nonneg z)
    hu hy (hz.trans (mul_le_mul_of_nonneg_left (add_le_add hg le_rfl) (by norm_num)))

theorem SqTwStable_block {A : I → B ⊕ I → ℤ} {y : ℤ} {Z r : ℕ} {Δ : ℝ}
    (ho : SqAnBlock (SqTwRight B I) y A Z U Δ r) (hu : 0 ≤ U)
    (hy : 4 * U + 2 ≤ (y:ℝ)^2) :
    SqTwStable (SqAnShift (SqTwRight B I) y A) (SqAnShiftCost y U) :=
  SqTwStable_shift ho.1 hu hy

theorem SqTwStable_mono {R : I → B ⊕ I → ℤ} {H' : ℝ} (h : SqTwStable R H)
    (hh : H ≤ H') : SqTwStable R H' :=
  ⟨h.nonneg.trans hh, SqAnOperator_mono h.upper hh, h.solve⟩



theorem SqTwStable_adjoin {T : Matrix B B ℤ} {R : I → B ⊕ I → ℤ}
    {V : ℝ} (ha : SqTwBound T U V) (hs : SqTwStable R H) :
    SqTwBound (SqTwAdjoin T (SqMdLeft R) (SqMdRight R)) (U + H) (2 * V) := by
  let A := SqTwAdjoin T (SqMdLeft R) (SqMdRight R)
  have he (x : B ⊕ I → ℝ) :
      SqPrSq (SqTwAction A x) =
        SqPrSq (SqTwAction T (x ∘ Sum.inl)) + SqPrSq (SqTwAction (Matrix.of R) x) := by
    rw [SqTwSq_split (SqTwAction _ _)]
    have hl : SqTwAction A x ∘ Sum.inl = SqTwAction T (x ∘ Sum.inl) := by
      rw [show A = _ from rfl, SqTwAction_adjoin, Sum.elim_comp_inl]
    have hr : SqTwAction A x ∘ Sum.inr = SqTwAction (Matrix.of R) x := by
      have hh (i : I) : A (Sum.inr i) = R i := by funext j; cases j <;> rfl
      funext i
      exact congrArg (fun w => SqAnDot w x) (hh i)
    rw [hl, hr]
  have hu := ha.up_one
  have hv := ha.inv_one
  refine ⟨le_add_of_le_of_nonneg hu hs.nonneg, by linarith, ?_, ?_⟩
  · intro x
    change SqPrSq (SqTwAction A x) ≤ (U + H) * SqPrSq x
    rw [he, add_mul]
    refine add_le_add ((SqTwBound_upper ha _).trans ?_) (hs.upper x)
    exact mul_le_mul_of_nonneg_left (by
      rw [SqTwSq_split x]
      exact le_add_of_nonneg_right (SqPrSq_nonneg _)) (by linarith)
  · intro x
    change SqPrSq x ≤ (2 * V) * SqPrSq (SqTwAction A x)
    rw [he, SqTwSq_split x, mul_add]
    have hh := hs.solve x
    have hh' := ha.lower (x ∘ Sum.inl)
    have h₀ := SqPrSq_nonneg (SqTwAction (Matrix.of R) x)
    linarith [le_mul_of_one_le_left h₀ (show 1 ≤ 2*V by linarith)]

end



def SqTwTailRows (B : Type*) {K : Type*} (U V : Matrix K K ℤ) :
    K → (B ⊕ K) ⊕ K → ℤ :=
  fun i => Sum.elim (Sum.elim (0 : B → ℤ) (U i)) (V i)

theorem SqTwTail_action {B K : Type*} [Fintype B] [Fintype K]
    (U V : Matrix K K ℤ) (x : (B ⊕ K) ⊕ K → ℝ) :
    SqTwAction (Matrix.of (SqTwTailRows B U V)) x =
      SqTwAction (U.fromCols V) (Sum.elim ((x ∘ Sum.inl) ∘ Sum.inr) (x ∘ Sum.inr)) := by
  funext i
  simp [SqTwAction, SqTwTailRows, SqAnDot_apply, Fintype.sum_sum_type]

theorem SqTwStable_tail (B : Type*) [Fintype B] {K : Type*} [Fintype K]
    {U V : Matrix K K ℤ} {H : ℝ} (h : SqTwStable (U.fromCols V) H) :
    SqTwStable (SqTwTailRows B U V) H := by
  refine ⟨h.nonneg, ?_, ?_⟩
  · intro x
    change SqPrSq (SqTwAction (Matrix.of (SqTwTailRows B U V)) x) ≤ H * SqPrSq x
    rw [SqTwTail_action]
    refine (h.upper _).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
    change SqPrSq _ ≤ SqPrSq x
    rw [SqTwSq_pair, SqTwSq_split x, SqTwSq_split (x ∘ Sum.inl)]
    exact add_le_add (le_add_of_nonneg_left (SqPrSq_nonneg _)) le_rfl
  · intro x
    have he := h.solve (Sum.elim ((x ∘ Sum.inl) ∘ Sum.inr) (x ∘ Sum.inr))
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr] at he
    rw [SqTwTail_action, SqTwSq_split (x ∘ Sum.inl)]
    exact he.trans (add_le_add (le_add_of_nonneg_left (SqPrSq_nonneg _)) le_rfl)

section
variable {B I K : Type*} [Fintype B] [Fintype I] [Fintype K] [DecidableEq K]
  {T : Matrix B B ℤ} {R : I → B ⊕ I → ℤ}
  {C : Matrix K (B ⊕ I) ℤ} {U V : Matrix K K ℤ} {a b d e f : ℝ}

theorem SqTwMixed_bound (ha : SqTwBound T a b) (hr : SqTwStable R d)
    (hc : SqAnOperator C e) (he : 0 ≤ e) (hu : SqTwStable (U.fromCols V) f) :
    SqTwBound (SqMdTowerMatrix T R C U V)
      (a + d + 2*(e + 1) + f) (4*b*(1+2*(1+e))) := by
  have hb := SqTwStable_adjoin ha hr
  have hg := SqTwBound_adjoin hb SqTwBound_id (SqTwOperator_neg hc) he
  have hs := SqTwStable_adjoin hg (SqTwStable_tail (B ⊕ I) hu)
  have hL : SqMdLeft (SqTwTailRows (B ⊕ I) U V) =
      Matrix.of (fun i => Sum.elim (fun _ => 0) (U i)) := by
    ext i j
    cases j <;> rfl
  have hR : SqMdRight (SqTwTailRows (B ⊕ I) U V) = V := by ext; rfl
  rw [hL, hR] at hs
  unfold SqMdTowerMatrix
  exact SqTwBound_mono hs le_rfl (le_of_eq (by ring))

end
end




section
open Matrix Finset

section
variable {ι J : Type*} [Fintype ι] [Fintype J]

theorem SqTwTranspose_pair (A : Matrix J ι ℤ) (x : ι → ℝ) (v : J → ℝ) :
    SqPrDot (SqTwAction Aᵀ v) x = SqPrDot v (SqTwAction A x) := by
  simp only [SqPrDot, SqTwAction, SqAnDot_apply, transpose_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem SqTwSq_eq_zero {x : ι → ℝ} (h : SqPrSq x ≤ 0) : x = 0 := by
  ext i
  exact eq_zero_of_pow_eq_zero (le_antisymm ((SqPrSq_coord x i).trans h) (sq_nonneg _))

omit [Fintype J] in
theorem SqTwAction_sub (A : Matrix J ι ℤ) (x y : ι → ℝ) :
    SqTwAction A (x-y) = SqTwAction A x - SqTwAction A y :=
  funext fun _ => SqAnDot_sub _ _ _

theorem SqTwLower_injective {A : Matrix J ι ℤ} {V : ℝ} (h : SqTwLower A V) :
    Function.Injective (SqTwAction A) := by
  intro x y he
  apply sub_eq_zero.mp
  apply SqTwSq_eq_zero
  have hh := h (x-y)
  rw [SqTwAction_sub, he, sub_self] at hh
  simpa [SqPrSq] using hh

end

section
variable {B I K : Type*}

def SqTwFill (b : B ⊕ K → ℝ) (e : I ⊕ K → ℝ) : SqTwSlots B I K → ℝ
  | .inl (.inl (.inl j)) => b (.inl j)
  | .inl (.inl (.inr i)) => e (.inl i)
  | .inl (.inr k) => b (.inr k)
  | .inr k => e (.inr k)

theorem SqTwFill_short (b : B ⊕ K → ℝ) (e : I ⊕ K → ℝ) (i : B ⊕ K) :
    SqTwFill b e (SqTwB i) = b i := by cases i <;> rfl

theorem SqTwFill_robust (b : B ⊕ K → ℝ) (e : I ⊕ K → ℝ) (i : I ⊕ K) :
    SqTwFill b e (SqTwE i) = e i := by cases i <;> rfl

variable [Fintype B] [Fintype I] [Fintype K]
  {A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ} {U V : ℝ}

theorem SqTwSplit_energy (A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ)
    (x : SqTwSlots B I K → ℝ) :
    SqPrSq (SqTwAction A x) =
    SqPrSq (SqTwAction (SqTwR A) x) + SqPrSq (SqTwAction (SqTwShort A) x) :=
  SqTwSplit_sum (fun i => (SqTwAction A x i)^2)

theorem SqTwShort_upper (h : SqTwBound A U V) : SqAnOperator (SqTwShort A) U := by
  intro x
  have hh := SqTwBound_upper h x
  rw [SqTwSplit_energy] at hh
  exact (le_add_of_nonneg_left (SqPrSq_nonneg _)).trans hh

theorem SqTwShort_lower (h : SqTwBound A U V) (x : SqTwSlots B I K → ℝ)
    (hx : SqTwAction (SqTwR A) x = 0) :
    SqPrSq x ≤ V * SqPrSq (SqTwAction (SqTwShort A) x) := by
  have he := h.lower x
  rw [SqTwSplit_energy, hx, show SqPrSq (0 : I ⊕ K → ℝ) = 0 by simp [SqPrSq],
    zero_add] at he
  exact he

theorem SqTwShort_transpose_upper (h : SqTwBound A U V) (v : B ⊕ K → ℝ) :
    SqPrSq (SqTwAction (SqTwShort A)ᵀ v) ≤ U * SqPrSq v :=
  SqAnOperator_transpose (SqTwShort_upper h) (zero_le_one.trans h.up_one) v

variable [DecidableEq B] [DecidableEq I] [DecidableEq K]



theorem SqTwShort_solve (h : SqTwBound A U V) (hd : A.det ≠ 0) (v : B ⊕ K → ℝ) :
    ∃! x, SqTwAction (SqTwR A) x = 0 ∧ SqTwAction (SqTwShort A) x = v ∧
      SqPrSq x ≤ V * SqPrSq v := by
  obtain ⟨x, hx⟩ := SqTwAction_solve hd (SqTwFill v 0)
  have he : SqTwAction (SqTwR A) x = 0 := by
    funext j
    exact (congrFun hx (SqTwE j)).trans (SqTwFill_robust _ _ j)
  have hb : SqTwAction (SqTwShort A) x = v := by
    funext j
    exact (congrFun hx (SqTwB j)).trans (SqTwFill_short _ _ j)
  refine ⟨x, ⟨he, hb, by rw [← hb]; exact SqTwShort_lower h x he⟩, ?_⟩
  rintro y ⟨he',hb',_⟩
  apply SqTwLower_injective h.lower
  funext j
  exact SqTwSplit id (fun i => SqTwAction A y i = SqTwAction A x i)
    (fun i => congrFun (he'.trans he.symm) i)
    (fun i => congrFun (hb'.trans hb.symm) i) j



theorem SqTwShort_primal (h : SqTwBound A U V) (hd : A.det ≠ 0)
    (v : B ⊕ K → ℝ) (z : I ⊕ K → ℝ) :
    SqPrSq v ≤ V * SqPrSq
      (SqTwAction (SqTwShort A)ᵀ v + SqTwAction (SqTwR A)ᵀ z) := by
  obtain ⟨x, ⟨he,hb,hx⟩, _⟩ := SqTwShort_solve h hd v
  let w := SqTwAction (SqTwShort A)ᵀ v + SqTwAction (SqTwR A)ᵀ z
  have hw : SqPrDot w x = SqPrSq v := by
    have hh (a b : SqTwSlots B I K → ℝ) :
        SqPrDot (a+b) x = SqPrDot a x + SqPrDot b x := by
      simp only [SqPrDot, Pi.add_apply, add_mul, sum_add_distrib]
    rw [show w = _ + _ from rfl, hh, SqTwTranspose_pair, SqTwTranspose_pair, he, hb,
      SqPrDot_self, show SqPrDot z 0 = 0 by simp [SqPrDot], add_zero]
  have hs := (SqPrDot_cs w x).trans (mul_le_mul_of_nonneg_left hx (SqPrSq_nonneg w))
  rw [hw, pow_two, ← mul_assoc, mul_comm (SqPrSq w) V] at hs
  rcases (SqPrSq_nonneg v).eq_or_lt with h0|h0
  · exact h0.ge.trans (mul_nonneg (zero_le_one.trans h.inv_one) (SqPrSq_nonneg _))
  exact le_of_mul_le_mul_right hs h0

end
end





section
open Matrix Finset
open scoped Classical

section
variable {B I K : Type*}

def SqTwBaseEmbed : B ⊕ I ↪ SqTwSlots B I K where
  toFun i := .inl (.inl i)
  inj' := fun _ _ h => Sum.inl.inj (Sum.inl.inj h)

def SqTwMixEmbed : K ⊕ K ↪ SqTwSlots B I K where
  toFun := Sum.elim (fun i => .inl (.inr i)) Sum.inr
  inj' := by
    rintro (i|i) (j|j) <;> simp

variable [Fintype B] [Fintype I] [Fintype K]

theorem SqTwParts_sum {G : Type*} [AddCommMonoid G] (f : SqTwSlots B I K → G) :
    ∑ i, f i = (∑ i, f (SqTwBaseEmbed i)) + ∑ i, f (SqTwMixEmbed i) := by
  simp only [SqTwSlots, Fintype.sum_sum_type, SqTwBaseEmbed, SqTwMixEmbed]
  ac_rfl

theorem SqTwParts_sq (x : SqTwSlots B I K → ℝ) :
    SqPrSq x = SqPrSq (x ∘ SqTwBaseEmbed) + SqPrSq (x ∘ SqTwMixEmbed) :=
  SqTwParts_sum (fun i => (x i)^2)

variable [DecidableEq K] (T : Matrix B B ℤ) (R : I → B ⊕ I → ℤ)
    (C : Matrix K (B ⊕ I) ℤ) (U V : Matrix K K ℤ)

theorem SqTwR_base_dot {G : Type*} [AddCommGroup G]
    (x : SqTwSlots B I K → G) (i : I) :
    SqAnDot (SqTwR (SqMdTowerMatrix T R C U V) (Sum.inl i)) x =
      SqAnDot (R i) (x ∘ SqTwBaseEmbed) := by
  rw [SqTwMixed_Rbase]
  simp [SqAnDot, SqTwPut_apply, Fintype.sum_sum_type, SqTwBaseEmbed]
  rfl

theorem SqTwR_mix_dot {G : Type*} [AddCommGroup G]
    (x : SqTwSlots B I K → G) (k : K) :
    SqAnDot (SqTwR (SqMdTowerMatrix T R C U V) (Sum.inr k)) x =
      SqAnDot ((U.fromCols V) k) (x ∘ SqTwMixEmbed) := by
  rw [SqTwMixed_Rmix]
  simp [SqAnDot, Fintype.sum_sum_type, SqTwMixEmbed]
  rfl

theorem SqTwR_operator {H : ℝ} (hb : SqAnOperator R H) (hm : SqAnOperator (U.fromCols V) H) :
    SqAnOperator (SqTwR (SqMdTowerMatrix T R C U V)) H := by
  intro x
  rw [Fintype.sum_sum_type]
  simp only [SqTwR_base_dot, SqTwR_mix_dot]
  change _ ≤ H * SqPrSq x
  rw [SqTwParts_sq, mul_add]
  exact add_le_add (hb _) (hm _)

end

section
variable {ι J : Type*} [Fintype ι] [Fintype J]

noncomputable def SqTwPullSet (s : Finset J) (e : ι ↪ J) : Finset ι :=
  univ.filter fun i => e i ∈ s

omit [Fintype J] in
theorem SqTwPullSet_card (s : Finset J) (e : ι ↪ J) :
    (SqTwPullSet s e).card ≤ s.card := by
  exact card_le_card_of_injOn e (fun _ h => (mem_filter.mp h).2) e.injective.injOn

noncomputable def SqTwErase (s : Finset J) (x : J → UnitAddCircle) : J → ℝ :=
  fun i => if i ∉ s then ‖x i‖^2 else 0

theorem SqTwErase_compl (s : Finset J) (x : J → UnitAddCircle) :
    ∑ i ∈ sᶜ, ‖x i‖^2 = ∑ i, SqTwErase s x i := by
  unfold SqTwErase
  rw [← sum_filter]
  congr 1
  ext i
  simp

omit [Fintype J] in
theorem SqTwRobust_pull {D : ℝ} {Z : ℕ} {ν : Type*} {R : ν → ι → ℤ}
    (h : SqAnRobust R Z D) (s : Finset J) (hs : s.card ≤ Z) (x : J → UnitAddCircle)
    (e : ι ↪ J) (hx : ∀ j, SqAnDot (R j) (x ∘ e) = 0) :
    SqAnMass (x ∘ e) ≤ D * ∑ i, SqTwErase s x (e i) := by
  have hh := h (x ∘ e) hx (SqTwPullSet s e) ((SqTwPullSet_card _ _).trans hs)
  rw [SqTwErase_compl] at hh
  simpa [SqTwErase, SqTwPullSet] using hh

end

section
variable {B I K : Type*} [Fintype B] [Fintype I] [Fintype K] [DecidableEq K]
  (T : Matrix B B ℤ) (R : I → B ⊕ I → ℤ)
  (C : Matrix K (B ⊕ I) ℤ) (U V : Matrix K K ℤ)

theorem SqTwR_robust {Z : ℕ} {D : ℝ} (hb : SqAnRobust R Z D)
    (hm : SqAnRobust (U.fromCols V) Z D) :
    SqAnRobust (SqTwR (SqMdTowerMatrix T R C U V)) Z D := by
  intro x hx s hs
  have ha := SqTwRobust_pull hb s hs x SqTwBaseEmbed (fun i =>
    (SqTwR_base_dot T R C U V x i).symm.trans (hx _))
  have hc := SqTwRobust_pull hm s hs x SqTwMixEmbed (fun i =>
    (SqTwR_mix_dot T R C U V x i).symm.trans (hx _))
  rw [SqAnMass, SqTwParts_sum, SqTwErase_compl, SqTwParts_sum (SqTwErase s x), mul_add]
  exact add_le_add ha hc

end
end






section
open Matrix


abbrev SqTwHalf (b : ℕ) := Fin b → Fin b ⊕ Fin b → ℤ

abbrev SqTwGraph (b k : ℕ) := Matrix (Fin k) (Fin b ⊕ Fin b) ℤ

abbrev SqTwAlphabet (b k : ℕ) := SqTwSlots (Fin b) (Fin b) (Fin k)

abbrev SqTwProperty (b k : ℕ) :=
  Matrix (Fin b) (Fin b) ℤ → (Fin b → ℤ) → SqTwHalf b → SqTwGraph b k → SqTwHalf k → Prop


structure SqTwRightOK {b : ℕ} (L : ℕ) (H : ℝ) (R : SqTwHalf b) : Prop where
  det : (SqMdRight R).det ≠ 0
  rough : SqTwRough L (SqMdRight R).det.natAbs
  stable : SqTwStable R H


structure SqTwPair {b k : ℕ} (L : ℕ) (H F : ℝ)
    (R : SqTwHalf b) (C : SqTwGraph b k) (S : SqTwHalf k) : Prop where
  base : SqTwRightOK L H R
  graph : SqAnOperator C F
  mix : SqTwRightOK L H S



def SqTwSupply (b k m L : ℕ) (Z H F : ℝ) (P : SqTwProperty b k) : Prop :=
  ∀ (T : Matrix (Fin b) (Fin b) ℤ) (v : Fin b → ℤ),
    SqTwLocal T m L v → SqAnOperator T Z →
      ∃ (R : SqTwHalf b) (C : SqTwGraph b k) (S : SqTwHalf k),
        SqTwPair L H F R C S ∧ P T v R C S


abbrev SqTwMatrix {b k : ℕ} (T : Matrix (Fin b) (Fin b) ℤ)
    (R : SqTwHalf b) (C : SqTwGraph b k) (S : SqTwHalf k) :=
  SqMdTowerMatrix T R C (SqMdLeft S) (SqMdRight S)

theorem SqTwFromCols {B I : Type*} (R : I → B ⊕ I → ℤ) :
    (SqMdLeft R).fromCols (SqMdRight R) = Matrix.of R := by
  ext i j
  cases j <;> rfl

theorem SqTwPair_bound {b k L : ℕ} {a d H F : ℝ}
    {T : Matrix (Fin b) (Fin b) ℤ} {R : SqTwHalf b} {C : SqTwGraph b k} {S : SqTwHalf k}
    (ht : SqTwBound T a d) (hp : SqTwPair L H F R C S) (hf : 0 ≤ F) :
    SqTwBound (SqTwMatrix T R C S)
      (a + H + 2*(F+1) + H) (4*d*(1+2*(1+F))) := by
  apply SqTwMixed_bound ht hp.base.stable hp.graph hf
  rw [SqTwFromCols]
  exact hp.mix.stable

end




section
open Matrix
section
variable {ι J : Type*} [Fintype ι] [Fintype J] {A : Matrix ι ι ℤ}
  {m L : ℕ} {u : ι → ℤ} {U V : ℝ}

theorem SqTwSq_equiv (e : ι ≃ J) (x : J → ℝ) :
    SqPrSq (x ∘ e) = SqPrSq x := e.sum_comp (fun j => (x j)^2)

theorem SqTwAction_reindex (e : ι ≃ J) (x : J → ℝ) :
    SqTwAction (reindex e e A) x = SqTwAction A (x ∘ e) ∘ e.symm := by
  rw [SqTwAction_cast, SqTwAction_cast]
  exact submatrix_mulVec_equiv (A.map (Int.castRingHom ℝ)) x e.symm e.symm

theorem SqTwBound_reindex (e : ι ≃ J) (h : SqTwBound A U V) :
    SqTwBound (reindex e e A) U V := by
  refine ⟨h.up_one, h.inv_one, ?_, ?_⟩
  · intro x
    change SqPrSq (SqTwAction (reindex e e A) x) ≤ U * SqPrSq x
    rw [SqTwAction_reindex, SqTwSq_equiv]
    simpa only [SqTwSq_equiv] using SqTwBound_upper h (x ∘ e)
  intro x
  rw [SqTwAction_reindex, SqTwSq_equiv]
  simpa only [SqTwSq_equiv] using h.lower (x ∘ e)

theorem SqTwLocal_reindex [DecidableEq ι] [DecidableEq J] (e : ι ≃ J)
    (h : SqTwLocal A m L u) : SqTwLocal (reindex e e A) m L (u ∘ e.symm) := by
  refine ⟨h.pos, by rw [det_reindex_self]; exact h.det_ne, ?_, ?_, ?_⟩
  · intro j
    rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id]
    exact h.kills _
  · intro p hp hd
    obtain ⟨i,hi⟩ := h.primitive p hp hd
    exact ⟨e i, by simpa using hi⟩
  rw [det_reindex_self]
  exact h.order

theorem SqTwExtension_reindex (e : ι ≃ J) :
    SqTwExtension 1 A u (reindex e e A) (u ∘ e.symm) e.toEmbedding := by
  refine ⟨fun i => by simp, fun i => ?_, fun x => ?_⟩
  · rw [SqTwPush_equiv]
    ext j
    simp
  rw [SqTwPush_equiv, SqTwRows_mem, SqTwRows_mem, reindex_apply]
  constructor
  · rintro ⟨z,hz⟩
    rw [submatrix_vecMul_equiv, Equiv.symm_symm] at hz
    exact ⟨z ∘ e, funext fun i => by simpa using congrFun hz (e i)⟩
  rintro ⟨z,rfl⟩
  refine ⟨z ∘ e.symm, ?_⟩
  rw [submatrix_vecMul_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id]

theorem SqTwExtension_pad [DecidableEq J] :
    SqTwExtension 1 A u (SqTwPad J A) (SqTwPut J u) (SqTwLeft J) := by
  exact SqTwExtension_adjoin _ (by simp) _ (fun i => by simp [SqTwPut_apply])


theorem SqTwRepack [DecidableEq ι] {b : ℕ} (h : SqTwLocal A m L u)
    (g : SqTwBound A U V) (hb : Fintype.card ι ≤ b) :
    ∃ (T : Matrix (Fin b) (Fin b) ℤ) (v : Fin b → ℤ) (f : ι ↪ Fin b),
      SqTwLocal T m L v ∧ SqTwBound T U V ∧ T.det = A.det ∧ SqTwExtension 1 A u T v f := by
  let K := Fin (b - Fintype.card ι)
  let e : (ι ⊕ K) ≃ Fin b := Fintype.equivOfCardEq (by
    simp only [K, Fintype.card_sum, Fintype.card_fin]
    omega)
  refine ⟨_, _, (SqTwLeft K).trans e.toEmbedding, SqTwLocal_reindex e (SqTwPad_local h),
    SqTwBound_reindex e (SqTwPad_bound g), ?_, ?_⟩
  · rw [det_reindex_self, SqTwPad, SqTwAdjoin_det, det_one, mul_one]
  simpa only [one_mul] using SqTwExtension_mul
    (SqTwExtension_pad (A := A) (u := u) (J := K)) (SqTwExtension_reindex e)

end
end
