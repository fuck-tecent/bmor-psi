import Mathlib
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Cartier
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Specialization
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Valuations

-- StableProjection
section
/-! Ordered relative and absolute projections on rescaled jets. -/
noncomputable section
namespace EightStableRing

variable {H I J K U F : Type} [Field H] [CharZero H] [Algebra ℚ H]
  [Field F] [CharZero F] [Algebra F H] {z : J → H} {b : U → H}
  {D : K → Derivation ℚ H H} {a : H} {A : Subring H}

/-- The highest possible number of derivations is recorded in the scalar in front
of a full normalized jet.  Derivations of that scalar never occur. -/
def Cost (A : Subring H) (D : K → Derivation ℚ H H) (a : H)
    (m : ℕ) (x y : H) : Prop :=
  Jet.C (a ^ m / y) * Jet.J D a x ∈ Jet.overRing A

namespace Cost
variable {x y r s : H} {m n : ℕ}

omit [CharZero H] in
theorem base (hx : Jet.C y⁻¹ * Jet.J D a x ∈ Jet.overRing A) :
    Cost A D a 0 x y := by
  simpa only [Cost,pow_zero,one_div] using hx

omit [CharZero H] in
theorem value (hx : Cost A D a m x y) : a^m*x/y ∈ A := by
  have h := hx []
  rw [Jet.C_mul_at, Jet.J_nil,div_mul_eq_mul_div] at h
  exact h

omit [CharZero H] in
theorem mono (hx : Cost A D a m x y) (ha : a ∈ A) (h : m ≤ n) :
    Cost A D a n x y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Cost
  rw [add_comm,pow_add,mul_div_assoc,map_mul,mul_assoc]
  apply (Jet.overRing _).mul_mem _ hx
  intro w
  cases w with
  | nil => exact A.pow_mem ha _
  | cons i w => exact A.zero_mem

omit [CharZero H] in
theorem sub (hx : Cost A D a m x y) (hr : Cost A D a m r y) :
    Cost A D a m (x-r) y := by
  unfold Cost
  rw [map_sub,mul_sub]
  exact (Jet.overRing _).sub_mem hx hr

omit [CharZero H] in
theorem mul (hx : Cost A D a m x y) (hr : Cost A D a n r s) :
    Cost A D a (m+n) (x*r) (y*s) := by
  unfold Cost
  rw [pow_add, ← div_mul_div_comm, map_mul, map_mul, mul_mul_mul_comm]
  exact (Jet.overRing _).mul_mem hx hr

omit [CharZero H] in
theorem pow (hx : Cost A D a m x y) (q : ℕ) :
    Cost A D a (m*q) (x^q) (y^q) := by
  unfold Cost
  rw [pow_mul, ← div_pow, map_pow, map_pow, ← mul_pow]
  exact (Jet.overRing _).pow_mem hx q

theorem one : Cost A D a 0 1 1 := by
  simp [Cost]

theorem shift [Fintype I] (t : I → H) (i : ℕ → I → ℕ) (k : ℕ)
    (ht : ∀ j, Cost A D a 0 (t j) (t j)) :
    Cost A D a 0 (CE.shift t i k) (CE.shift t i k) := by
  classical
  unfold CE.shift
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one (A := A) (D := D) (a := a))
  | @insert j T hj ih =>
    rw [Finset.prod_insert hj]
    simpa only [zero_mul,add_zero] using ((ht j).pow (i k j)).mul ih

omit [CharZero H] in
theorem deriv (hx : Cost A D a m x y) (j : K) :
    Cost A D a (m+1) (D j x) y := by
  have e : Jet.shift j (Jet.C (a ^ m / y) * Jet.J D a x) =
      Jet.C (a^(m+1)/y) * Jet.J D a (D j x) := by
    have h0 : Jet.shift j (Jet.C (a ^ m / y)) = (0 : Jet K H) := rfl
    rw [Jet.shift_mul,h0,zero_mul,zero_add,Jet.J_shift,← mul_assoc,
      ← map_mul, div_mul_eq_mul_div,pow_succ]
  unfold Cost
  rw [← e]
  exact fun w => hx (j::w)

omit [CharZero H] in
theorem iter (hx : Cost A D a m x y) (j : K) (q : ℕ) :
    Cost A D a (m+q) ((D j)^[q] x) y := by
  induction q with
  | zero => exact hx
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv j

omit [CharZero H] in
theorem ordered (hx : Cost A D a m x y) (ha : a ∈ A) (g : I → H → H)
    (hg : ∀ j, ∃ k, g j = ⇑(D k)) (p : ℕ) (L : List I) :
    Cost A D a (m + L.length*p) (Cartier.project p g L x) y := by
  induction L with
  | nil => simpa using hx
  | cons j L ih =>
    obtain ⟨k,hk⟩ := hg j
    rw [Cartier.project_cons, Cartier.one, hk, List.length_cons, Nat.succ_mul]
    exact (ih.mono ha (by omega)).sub ((ih.iter k (p-1)).mono ha (by omega))

end Cost

def pairDer (hz : IsTranscendenceBasis F z) (ha : IsTranscendenceBasis ℚ b) :
    J ⊕ U → Derivation ℚ H H :=
  Sum.elim (fun j => (Cartier.euler hz j).restrictScalars ℚ) (Cartier.euler ha)

theorem twice_cost [Fintype I] (hz : IsTranscendenceBasis F z)
    (hb : IsTranscendenceBasis ℚ b) (L : List J) (N : List U)
    (P : ℕ → ℕ) (t : I → H) (i : ℕ → I → ℕ) (q : ℕ) (r s : H)
    (ha : a ∈ A)
    (ht : ∀ j, Cost A (pairDer hz hb) a 0 (t j) (t j))
    (hr : Cost A (pairDer hz hb) a 0 r r)
    (hs : Cost A (pairDer hz hb) a 0 s s) (n : ℕ) :
    a^((N.length+L.length*q)*P n) * CE.twice hz hb L N P (CE.shift t i) q r s n /
      (CE.shift t i n * r^q * s) ∈ A := by
  have hr' := hr.ordered ha (fun j => ⇑(Cartier.euler hz j))
    (fun j => ⟨Sum.inl j,rfl⟩) (P n) L
  have h1 := (Cost.shift t i n ht).mul ((hr'.pow q).mul hs)
  have h2 := h1.ordered ha (fun j => ⇑(Cartier.euler hb j))
    (fun j => ⟨Sum.inr j,rfl⟩) (P n) N
  have he : 0 + ((0 + L.length * P n) * q + 0) + N.length * P n =
      (N.length + L.length*q)*P n := by ring
  rw [he,← mul_assoc (CE.shift t i n) (r^q) s] at h2
  exact h2.value

variable {v : AbsoluteValue H ℝ}

def JetBound (v : AbsoluteValue H ℝ) (D : K → Derivation ℚ H H) (a : H) :=
  ∀ S : Finset H, (∀ x ∈ S, x ≠ 0) →
    ∃ A : Subalgebra ℤ H, A.FG ∧ (∀ x ∈ A, v x ≤ 1) ∧ a ∈ A ∧
      ∀ x ∈ S, Cost A.toSubring D a 0 x x

theorem discrete_jets [Fintype K] [Algebra.EssFiniteType ℚ H]
    (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (hn : ∃ s, 0 < v s ∧ v s < 1)
    (gap : ∃ τ : ℝ, 0 < τ ∧ ∀ x, Real.log (v x) ≤ 0 ∨ τ ≤ Real.log (v x))
    {R : Type} [Fintype R] {u : R → H} (hu : IsTranscendenceBasis ℚ u)
    (hd : ∀ i y, v y ≤ 1 → v (BLRowDeriv.partialD hu i y) ≤ 1)
    (hD : ∀ i x, v (D i x) ≤ v x) :
    JetBound v D 1 := by
  classical
  intro S hS
  let T := Finset.univ.image (fun z : K × ↥S => D z.1 z.2 / z.2.val)
  have hT : ∀ t ∈ T, v t ≤ 1 := by
    intro t ht
    obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp ht
    rw [map_div₀]
    exact (div_le_one (v.pos (hS x x.property))).mpr (hD i x)
  obtain ⟨A,hA,hAv,hAt,hAD⟩ := discrete hv hQ hn gap hu hd D
    (fun i x hx => (hD i x).trans hx) T hT
  refine ⟨A,hA,hAv,A.one_mem,?_⟩
  intro x hx
  have h0 := hS x hx
  apply Cost.base
  intro w
  rw [Jet.C_mul_at]
  change x⁻¹ * ((1:H)^w.length * Jet.word D x w) ∈ A
  rw [one_pow,one_mul,←div_eq_inv_mul]
  induction w using List.reverseRecOn with
  | nil => change x/x ∈ A; rw [div_self h0]; exact A.one_mem
  | append_singleton w i ih =>
    let y := Jet.word D x w
    have hxi : D i x / x ∈ A := hAt _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i,(⟨x,hx⟩ : ↥S))))
    have he : Jet.word D x (w ++ [i]) = D i y := by simp [y,Jet.word,List.foldl_append]
    have he' : D i y / x = D i (y/x) + (y/x) * (D i x / x) := by
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [he,he']
    exact A.add_mem (hAD i _ ih) (A.mul_mem ih hxi)

theorem dense_jets [Fintype K] (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    {c c₀ : ℝ} (hc : 1 ≤ c) (hc₀ : 0 ≤ c₀)
    (hD : ∀ i x, v (D i x) ≤ c * v x) (ha₀ : a ≠ 0) (ha : v a * c < 1)
    (hsep : v a * c * c₀ ≤ 1)
    {R : Type} [Fintype R] {u : R → H} (hu : IsTranscendenceBasis ℚ u)
    (he : ∀ j x, v (u j * BLRowDeriv.partialD hu j x) ≤ c₀ * v x) :
    JetBound v D a := by
  intro S hS
  obtain ⟨A,hA,hAv,hAa,hAx⟩ := normalized hv hQ D hc hc₀ hD ha₀ ha hsep hu he S
    id hS (fun _ _ => le_rfl)
  exact ⟨A,hA,hAv,hAa,fun x hx => Cost.base (hAx x hx)⟩

theorem twice [Fintype I]
    (hz : IsTranscendenceBasis F z) (hb : IsTranscendenceBasis ℚ b)
    (hj : JetBound v (pairDer hz hb) a)
    (L : List J) (N : List U) (P : ℕ → ℕ) (t : I → H)
    (i : ℕ → I → ℕ) (q : ℕ) (r s : H)
    (ht : ∀ j, t j ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    ∃ A : Subalgebra ℤ H, A.FG ∧ (∀ x ∈ A, v x ≤ 1) ∧
      ∀ n, a^((N.length+L.length*q)*P n) * CE.twice hz hb L N P (CE.shift t i) q r s n /
        (CE.shift t i n * r^q * s) ∈ A := by
  classical
  let S := insert r (insert s (Finset.univ.image t))
  have hS : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hx
    rcases hx with rfl | rfl | ⟨j,rfl⟩
    · exact hr
    · exact hs
    · exact ht j
  obtain ⟨A,hA,hAv,hAa,hAx⟩ := hj S hS
  refine ⟨A,hA,hAv,twice_cost (A := A.toSubring) hz hb L N P t i q r s hAa ?_ ?_ ?_⟩
  · exact fun j => hAx _ (by simp [S])
  · exact hAx _ (by simp [S])
  · exact hAx _ (by simp [S])

theorem twice_dense [Fintype I] [Fintype J] [Fintype U]
    (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (hz : IsTranscendenceBasis F z) (hb : IsTranscendenceBasis ℚ b)
    {c : ℝ} (hc : 1 ≤ c)
    (hz' : ∀ j x, v (Cartier.euler hz j x) ≤ c * v x)
    (hb' : ∀ j x, v (Cartier.euler hb j x) ≤ c * v x)
    (ha₀ : a ≠ 0) (ha : v a * c < 1) (hsep : v a * c * c ≤ 1)
    (L : List J) (N : List U) (P : ℕ → ℕ) (t : I → H)
    (i : ℕ → I → ℕ) (q : ℕ) (r s : H)
    (ht : ∀ j, t j ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    ∃ A : Subalgebra ℤ H, A.FG ∧ (∀ x ∈ A, v x ≤ 1) ∧
      ∀ n, a^((N.length+L.length*q)*P n) * CE.twice hz hb L N P (CE.shift t i) q r s n /
        (CE.shift t i n * r^q * s) ∈ A := by
  refine twice hz hb (dense_jets hv hQ hc (zero_le_one.trans hc) ?_ ha₀ ha hsep hb hb')
    L N P t i q r s ht hr hs
  rintro (j|j)
  · exact hz' j
  · exact hb' j

theorem twice_discrete [Fintype I] [Fintype J] [Fintype U] [Algebra.EssFiniteType ℚ H]
    (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (hn : ∃ s, 0 < v s ∧ v s < 1)
    (gap : ∃ τ : ℝ, 0 < τ ∧ ∀ x, Real.log (v x) ≤ 0 ∨ τ ≤ Real.log (v x))
    {R : Type} [Fintype R] {u : R → H} (hu : IsTranscendenceBasis ℚ u)
    (hd : ∀ i y, v y ≤ 1 → v (BLRowDeriv.partialD hu i y) ≤ 1)
    (hz : IsTranscendenceBasis F z) (hb : IsTranscendenceBasis ℚ b)
    (hz' : ∀ j x, v (Cartier.euler hz j x) ≤ v x)
    (hb' : ∀ j x, v (Cartier.euler hb j x) ≤ v x)
    (L : List J) (N : List U) (P : ℕ → ℕ) (t : I → H)
    (i : ℕ → I → ℕ) (q : ℕ) (r s : H)
    (ht : ∀ j, t j ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    ∃ A : Subalgebra ℤ H, A.FG ∧ (∀ x ∈ A, v x ≤ 1) ∧
      ∀ n, CE.twice hz hb L N P (CE.shift t i) q r s n /
        (CE.shift t i n * r^q * s) ∈ A := by
  have hD : ∀ i x, v (pairDer hz hb i x) ≤ v x := by
    rintro (j|j)
    · exact hz' j
    · exact hb' j
  simpa only [one_pow,one_mul] using
    twice hz hb (discrete_jets hv hQ hn gap hu hd hD) L N P t i q r s ht hr hs

end EightStableRing
end

end

-- StableSmall
section
/-! Passage from the two normalized projections to a single finite integral model. -/
noncomputable section
namespace EightStableRing
open Filter
open scoped Classical

variable {H I J U F : Type} [Field H] [CharZero H] [Algebra ℚ H]
  [Field F] [CharZero F] [Algebra F H] {z : J → H} {b : U → H}
  {v : AbsoluteValue H ℝ} {a d : H}

def big (v : AbsoluteValue H ℝ) (x : H) : H :=
  if v x ≤ 1 then 1 else x

def adjusted (v : AbsoluteValue H ℝ) (x : H) : H :=
  if v x ≤ 1 then x else x⁻¹

omit [CharZero H] [Algebra ℚ H] in
theorem big_value (x : H) : v (big v x) = max 1 (v x) := by
  unfold big
  split
  · next h => rw [map_one, max_eq_left h]
  · next h => rw [max_eq_right (le_of_not_ge h)]

omit [CharZero H] [Algebra ℚ H] in
theorem adjusted_integral (x : H) : v (adjusted v x) ≤ 1 := by
  unfold adjusted
  split
  · assumption
  · next h => rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)

omit [CharZero H] [Algebra ℚ H] in
theorem adjusted_mem {A : Subalgebra ℤ H} {x : H} (h : adjusted v x ∈ A)
    {p i : ℕ} (hi : i ≤ p) : x^i / (big v x)^p ∈ A := by
  unfold adjusted at h
  unfold big
  by_cases e : v x ≤ 1
  · simp only [e, ↓reduceIte] at h ⊢
    simpa using A.pow_mem h i
  · simp only [e, ↓reduceIte] at h ⊢
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    have h0 : x ≠ 0 := by intro he; simp [he] at e
    rw [pow_add,div_mul_eq_div_div,div_self (pow_ne_zero _ h0),one_div,← inv_pow]
    exact A.pow_mem h k

variable [Fintype I]

omit [CharZero H] [Algebra ℚ H] in
theorem shift_mem {A : Subalgebra ℤ H} (t : I → H)
    (h : ∀ j, adjusted v (t j) ∈ A) (i : ℕ → I → ℕ) (n p : ℕ)
    (hi : ∀ j, i n j ≤ p) :
    CE.shift t i n / (∏ j, big v (t j)) ^ p ∈ A := by
  unfold CE.shift
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  exact A.prod_mem fun j _ => adjusted_mem (h j) (hi j)

omit [CharZero H] [Algebra ℚ H] in
theorem big_bound (t : I → H) :
    v (∏ j, big v (t j)) ≤ ∏ j, (max 1 (v (t j)))^2 := by
  simp_rw [map_prod,big_value]
  rw [Finset.prod_pow,pow_two]
  have h : 1 ≤ ∏ j, max 1 (v (t j)) := by
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      rw [Finset.prod_insert hj]
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ih
  exact le_mul_of_one_le_right (zero_le_one.trans h) h

omit [CharZero H] in
theorem small_of_bound
    (hv : IsNonarchimedean v) (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (K : ℕ) (P : ℕ → ℕ) (hp : Tendsto P atTop atTop)
    (t : I → H) (i : ℕ → I → ℕ) (x : ℕ → H) (q : ℕ) (r s : H)
    (ht : ∀ j, t j ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hi : ∀ n j, i n j < P n)
    (hbound : ∃ A : Subalgebra ℤ H, A.FG ∧ (∀ y ∈ A, v y ≤ 1) ∧
      ∀ n, a^(K*P n) * x n / (CE.shift t i n * r^q * s) ∈ A)
    (hcost : v d * (∏ j, (max 1 (v (t j)))^2) < v a ^ K) :
    CE.Small P v (fun n => d ^ P n * x n) := by
  let β := ∏ j, big v (t j)
  let w := d * β / a^K
  have hβ : 0 < v β := by
    unfold β
    rw [map_prod]
    exact Finset.prod_pos (fun j _ => by rw [big_value]; exact lt_max_of_lt_left zero_lt_one)
  have hβ0 : β ≠ 0 := by intro h; simp [h] at hβ
  have hcost' := (mul_le_mul_of_nonneg_left (big_bound (v := v) t) (v.nonneg d)).trans_lt hcost
  have hpow : 0 < v a ^ K := (mul_nonneg (v.nonneg d) hβ.le).trans_lt hcost'
  have hpow0 : a^K ≠ 0 := by
    rw [← map_pow] at hpow
    exact fun h => by simp [h] at hpow
  have hw : v w < 1 := by
    unfold w
    rw [map_div₀, map_mul, map_pow]
    exact (div_lt_one hpow).mpr hcost'
  let R := r^q*s
  have hr0 : R ≠ 0 := mul_ne_zero (pow_ne_zero q hr) hs
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (v.pos hr0)) hw
  have hsmall : v (w^m * R) < 1 := by
    rw [map_mul,map_pow]
    exact (lt_div_iff₀ (v.pos hr0)).mp hm
  obtain ⟨A,hA,hAv,hAn⟩ := hbound
  let T := insert w (insert (w^m * R) (Finset.univ.image fun j => adjusted v (t j)))
  let B := A ⊔ Algebra.adjoin ℤ (T : Set H)
  have hAB : A ≤ B := le_sup_left
  have hTB : ∀ y ∈ T, y ∈ B := fun y hy =>
    (show Algebra.adjoin ℤ (T : Set H) ≤ B from le_sup_right) (Algebra.subset_adjoin hy)
  have hB : B.FG := hA.sup (Subalgebra.fg_adjoin_finset _)
  have hBv : ∀ y ∈ B, v y ≤ 1 := by
    obtain ⟨O,hO,_⟩ := CE.residue hv hQ
    have hle : B ≤ O.restrictScalars ℤ := by
      apply sup_le (fun x hx => (hO x).mpr (hAv x hx))
      apply Algebra.adjoin_le
      intro y hy
      apply (hO y).mpr
      simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hy
      rcases hy with rfl | rfl | ⟨j,rfl⟩
      · exact hw.le
      · exact hsmall.le
      · exact adjusted_integral _
    exact fun y hy => (hO y).mp (hle hy)
  refine ⟨B,_,hB,hBv,?_,CE.Cong.refl P _⟩
  filter_upwards [hp.eventually (eventually_ge_atTop m)] with n hn
  have h1 : CE.shift t i n / β ^ P n ∈ B :=
    shift_mem t (fun j => hTB _ (by simp [T])) i n (P n) (fun j => (hi n j).le)
  have h2 := B.mul_mem (B.pow_mem (hTB w (by simp [T])) (P n - m))
    (B.mul_mem h1 (hAB (hAn n)))
  have h3 := hTB (w^m*R) (by simp [T])
  have hT0 : CE.shift t i n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ht j)
  have eq : d ^ P n * x n =
      w^m * R * (w^(P n - m) * (CE.shift t i n / β ^ P n *
        (a^(K*P n) * x n / (CE.shift t i n * r^q * s)))) := by
    rw [mul_assoc (w^m),mul_left_comm R,←mul_assoc (w^m),←pow_add,Nat.add_sub_of_le hn]
    unfold w R
    rw [div_pow,mul_pow,pow_mul]
    field_simp
  rw [eq]
  refine ⟨B.mul_mem h3 h2,?_⟩
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) (hBv _ h2)).trans_lt hsmall

theorem small_dense [Fintype J] [Fintype U]
    (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (hz : IsTranscendenceBasis F z) (hb : IsTranscendenceBasis ℚ b)
    {c : ℝ} (hc : 1 ≤ c)
    (hz' : ∀ j x, v (Cartier.euler hz j x) ≤ c * v x)
    (hb' : ∀ j x, v (Cartier.euler hb j x) ≤ c * v x)
    (ha₀ : a ≠ 0) (ha : v a * c < 1) (hsep : v a * c * c ≤ 1)
    (L : List J) (N : List U) (P : ℕ → ℕ) (hp : Tendsto P atTop atTop)
    (t : I → H) (i : ℕ → I → ℕ) (q : ℕ) (r s : H)
    (ht : ∀ j, t j ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (hi : ∀ n j, i n j < P n)
    (hcost : v d * (∏ j, (max 1 (v (t j)))^2) < v a ^ (N.length + L.length*q)) :
    CE.Small P v (fun n =>
      d ^ P n * CE.twice hz hb L N P (CE.shift t i) q r s n) :=
  small_of_bound hv hQ _ P hp t i _ q r s ht hr hs hi
    (twice_dense hv hQ hz hb hc hz' hb' ha₀ ha hsep L N P t i q r s ht hr hs) hcost

theorem small_discrete [Fintype J] [Fintype U] [Algebra.EssFiniteType ℚ H]
    (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (hn : ∃ s, 0 < v s ∧ v s < 1)
    (gap : ∃ τ : ℝ, 0 < τ ∧ ∀ x, Real.log (v x) ≤ 0 ∨ τ ≤ Real.log (v x))
    {R : Type} [Fintype R] {u : R → H} (hu : IsTranscendenceBasis ℚ u)
    (hd : ∀ i y, v y ≤ 1 → v (BLRowDeriv.partialD hu i y) ≤ 1)
    (hz : IsTranscendenceBasis F z) (hb : IsTranscendenceBasis ℚ b)
    (hz' : ∀ j x, v (Cartier.euler hz j x) ≤ v x)
    (hb' : ∀ j x, v (Cartier.euler hb j x) ≤ v x)
    (L : List J) (N : List U) (P : ℕ → ℕ) (hp : Tendsto P atTop atTop)
    (t : I → H) (i : ℕ → I → ℕ) (q : ℕ) (r s : H)
    (ht : ∀ j, t j ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (hi : ∀ n j, i n j < P n)
    (hcost : v d * (∏ j, (max 1 (v (t j)))^2) < 1) :
    CE.Small P v (fun n =>
      d ^ P n * CE.twice hz hb L N P (CE.shift t i) q r s n) := by
  apply small_of_bound (a := 1) hv hQ (N.length + L.length * q) P hp t i _ q r s ht hr hs hi
  · simpa only [one_pow,one_mul] using
      twice_discrete hv hQ hn gap hu hd hz hb hz' hb' L N P t i q r s ht hr hs
  · simpa using hcost

end EightStableRing
end

end

-- EightUnit
section
/-! Integral logarithmic tests for the two projections. All denominators
of the shifted powers use the same product of the large base coordinates. -/
noncomputable section
namespace EightUnit
open Filter

variable {I J U F H : Type} [Fintype I] [Fintype J] [Fintype U]
    [Field F] [Field H] [Algebra F H] {v : AbsoluteValue H ℝ}

def large (v : AbsoluteValue H ℝ) (t : I → F) : F :=
  ∏ j, if v (algebraMap F H (t j)) ≤ 1 then 1 else t j

def invLarge (v : AbsoluteValue H ℝ) (t : I → F) : H :=
  (algebraMap F H (large v t))⁻¹

def good (v : AbsoluteValue H ℝ) (t : I → F) (j : I) : H :=
  if v (algebraMap F H (t j)) ≤ 1 then algebraMap F H (t j) else (algebraMap F H (t j))⁻¹

theorem large_value (v : AbsoluteValue H ℝ) (t : I → F) :
    v (algebraMap F H (large v t)) = ∏ j, max 1 (v (algebraMap F H (t j))) := by
  rw [large,map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  split
  next h => rw [map_one,map_one,max_eq_left h]
  next h => rw [max_eq_right (le_of_not_ge h)]

omit [Fintype I] in
theorem prod_ge {f : I → ℝ} (hf : ∀ i, 1 ≤ f i) (s : Finset I) : 1 ≤ ∏ i∈s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a).trans (le_mul_of_one_le_right (zero_le_one.trans (hf a)) ih)

theorem large_ge (v : AbsoluteValue H ℝ) (t : I → F) (j : I) :
    v (algebraMap F H (t j)) ≤ v (algebraMap F H (large v t)) := by
  rw [large_value]
  apply le_trans (le_max_right (1:ℝ) _)
  classical
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..)) (prod_ge (fun _ => le_max_left ..) _)

theorem large_one (v : AbsoluteValue H ℝ) (t : I → F) :
    1 ≤ v (algebraMap F H (large v t)) := by
  rw [large_value]
  exact prod_ge (fun _ => le_max_left ..) _

theorem invLarge_le (v : AbsoluteValue H ℝ) (t : I → F) :
    v (invLarge v t) ≤ 1 := by
  rw [invLarge,map_inv₀]
  exact inv_le_one_of_one_le₀ (large_one v t)

omit [Fintype I] in
theorem good_le (v : AbsoluteValue H ℝ) (t : I → F) (j : I) :
    v (good v t j) ≤ 1 := by
  unfold good
  split
  next h => exact h
  next h => rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)

theorem clear (v : AbsoluteValue H ℝ) (t : I → F) (r s : H)
    (hrs : (∀ j, v (algebraMap F H (t j)) ≤ 1) → v r ≤ 1 ∧ v s ≤ 1) :
    ∃ m : ℕ, v (invLarge v t ^ m * r) ≤ 1 ∧ v (invLarge v t ^ m * s) ≤ 1 := by
  rcases (large_one v t).eq_or_lt with h|h
  · refine ⟨0,?_⟩
    rw [pow_zero,one_mul,one_mul]
    exact hrs (fun j => (large_ge v t j).trans h.ge)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max (v r) (v s)) h
  refine ⟨m,?_⟩
  rw [map_mul,map_mul,map_pow,invLarge,map_inv₀,inv_pow]
  have hp := pow_pos (one_pos.trans h) m
  rw [inv_mul_le_iff₀ hp,inv_mul_le_iff₀ hp,mul_one]
  exact max_le_iff.mp hm.le

theorem shift_mem (v : AbsoluteValue H ℝ) (t : I → F) (B : Subalgebra ℤ H)
    (hB : ∀ j, good v t j ∈ B)
    (i : ℕ → I → ℕ) {n p : ℕ} (hi : ∀ j, i n j < p) :
    invLarge v t ^ p * CE.shift (algebraMap F H ∘ t) i n ∈ B := by
  unfold invLarge large CE.shift
  rw [map_prod,←Finset.prod_inv_distrib,←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply B.prod_mem
  intro j _
  have hb := hB j
  unfold good at hb
  split at hb
  next h =>
    simp only [ite_eq_left h,map_one,inv_one,one_pow,one_mul,Function.comp_apply]
    exact B.pow_mem hb _
  next h =>
    simp only [ite_eq_right h,Function.comp_apply]
    have hn : algebraMap F H (t j) ≠ 0 := v.ne_zero_iff.mp
      (one_pos.trans (lt_of_not_ge h)).ne'
    have he : (algebraMap F H (t j))⁻¹ ^ p * algebraMap F H (t j) ^ i n j =
        (algebraMap F H (t j))⁻¹ ^ (p - i n j) := by
      conv_lhs => lhs; rhs; rw [←Nat.sub_add_cancel (hi j).le]
      rw [pow_add,mul_assoc,inv_pow (algebraMap F H (t j)) (i n j),inv_mul_cancel₀ (pow_ne_zero _ hn),mul_one]
    rw [he]
    exact B.pow_mem hb _

variable [CharZero H] [Algebra ℚ F] [Algebra ℚ H] [IsScalarTower ℚ F H]
  {u : J → H} {l : U → H}

omit [Fintype J] [Algebra ℚ F] [Algebra ℚ H] [IsScalarTower ℚ F H] in
theorem inner (hu : IsTranscendenceBasis F u)
    (B : Subalgebra ℤ H) (hB : ∀ j, Cartier.Stable B (Cartier.euler hu j))
    (L : List J) (P : ℕ → ℕ) (n m q : ℕ) (hm : m*(q+1) ≤ P n)
    (t : I → F) (r s : H) (hb : invLarge v t ∈ B)
    (hr : invLarge v t ^ m * r ∈ B) (hs : invLarge v t ^ m * s ∈ B) :
    invLarge v t ^ P n * (Cartier.proj hu L P (fun _ => r) n ^ q * s) ∈ B := by
  have h := congrFun (Cartier.mul_ground hu L P (fun _ => r) (fun _ => ((large v t)⁻¹)^m)) n
  simp only [map_pow,map_inv₀] at h
  have hrp : invLarge v t ^m * Cartier.proj hu L P (fun _ => r) n ∈ B := by
    rw [invLarge,←h]
    exact Cartier.run_mem hB L (P n) hr
  have e : invLarge v t ^ P n = invLarge v t ^ (P n - m*(q+1)) *
      ((invLarge v t ^ m)^q * invLarge v t^m) := by
    rw [←pow_succ,←pow_mul,←pow_add,Nat.sub_add_cancel hm]
  rw [e, mul_assoc, mul_mul_mul_comm ((invLarge v t ^ m)^q), ← mul_pow]
  exact B.mul_mem (B.pow_mem hb _) (B.mul_mem (B.pow_mem hrp _) hs)

theorem outer (hl : IsTranscendenceBasis ℚ l) (N : List U)
    (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime)
    (f : ℕ → H) (hf : CE.Bounded f) (β d : H) (hβ : β ≠ 0)
    (hd : v (d * β^2) < 1)
    (B : Subalgebra ℤ H) (hfg : B.FG) (hint : ∀ x ∈ B, v x ≤ 1)
    (hdB : d * β^2 ∈ B) (hB : ∀ j, Cartier.Stable B (Cartier.euler hl j))
    (h : ∀ᶠ n in atTop, (β⁻¹ ^ 2) ^ P n * f n ∈ B) :
    CE.Small P v (fun n => d ^ P n * Cartier.proj hl N P f n) := by
  let w := Cartier.proj hl N P (fun n => (β⁻¹ ^ 2) ^ P n * f n)
  refine ⟨B, fun n => (d * β^2)^P n * w n, hfg, hint, ?_, ?_⟩
  · filter_upwards [h] with n hn
    have hw : w n ∈ B := Cartier.run_mem hB N (P n) hn
    refine ⟨B.mul_mem (B.pow_mem hdB _) hw, ?_⟩
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (v.nonneg _) _) (hint _ hw)).trans_lt
      (pow_lt_one₀ (v.nonneg _) hd (hp n).ne_zero)
  · have hcong := (Cartier.mul_pow_ce hl N P f (fun _ => β⁻¹ ^ 2) hf (.const _)).symm
    have ht := CE.Vanish.mul hcong ((CE.Bounded.const (d * β^2)).pow P)
    have can : (d * β^2) * (β⁻¹ ^ 2) = d := by simp [inv_pow,hβ]
    unfold CE.Cong
    convert ht using 1
    funext n
    dsimp only
    rw [sub_mul, mul_comm _ ((d * β^2)^P n), ←mul_assoc, ←mul_pow,can,
      mul_comm _ ((d * β^2)^P n)]

/-- A discrete unit test, allowing nonintegral parameters in the ground field.
The two powers of each parameter pay for the shifted monomial and for all
fixed denominators in the two rational inputs, respectively. -/
theorem small [Algebra.EssFiniteType ℚ H]
    (hv : IsNonarchimedean v) (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    (hn : ∃ s, 0 < v s ∧ v s < 1)
    (gap : ∃ τ : ℝ, 0 < τ ∧ ∀ x : H, Real.log (v x) ≤ 0 ∨ τ ≤ Real.log (v x))
    (hu : IsTranscendenceBasis F u) (hl : IsTranscendenceBasis ℚ l)
    (hlv : ∀ j, v (l j) = 1)
    (hdu : ∀ j x, v x ≤ 1 → v (Cartier.euler hu j x) ≤ 1)
    (hdl : ∀ j x, v x ≤ 1 → v (Cartier.euler hl j x) ≤ 1)
    (t : I → F) (L : List J) (N : List U)
    (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (q : ℕ) (i : ℕ → I → ℕ) (hi : ∀ n j, i n j < P n)
    (r s : H)
    (hrs : (∀ j, v (algebraMap F H (t j)) ≤ 1) → v r ≤ 1 ∧ v s ≤ 1)
    (d : H)
    (hd : v d * (∏ j, max 1 (v (algebraMap F H (t j))) ^ 2) < 1) :
    CE.Small P v (fun n => d ^ P n * CE.twice hu hl L N P
      (CE.shift (algebraMap F H ∘ t) i) q r s n) := by
  classical
  have hdpart (j) (x : H) (hx : v x ≤ 1) : v (BLRowDeriv.partialD hl j x) ≤ 1 := by
    have e := hdl j x hx
    change v (l j * BLRowDeriv.partialD hl j x) ≤ 1 at e
    rwa [map_mul,hlv,one_mul] at e
  let β := algebraMap F H (large v t)
  let b := invLarge v t
  have hβ : β ≠ 0 := v.ne_zero_iff.mp (one_pos.trans_le (large_one v t)).ne'
  have hd' : v (d * β ^ 2) < 1 := by
    rw [map_mul,map_pow,show v β = _ from large_value v t,←Finset.prod_pow]
    exact hd
  obtain ⟨m,hr,hs⟩ := clear v t r s hrs
  let D : J ⊕ U → Derivation ℚ H H :=
    Sum.elim (fun j => (Cartier.euler hu j).restrictScalars ℚ) (Cartier.euler hl)
  have hD : ∀ j x, v x ≤ 1 → v (D j x) ≤ 1 := by
    rintro (j|j)
    · exact hdu j
    · exact hdl j
  let S : Finset H := insert (d*β^2) (insert b
    (insert (b^m*r) (insert (b^m*s) (Finset.univ.image (good v t)))))
  have hS : ∀ x ∈ S, v x ≤ 1 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl|rfl|rfl|rfl|⟨j,_,rfl⟩
    · exact hd'.le
    · exact invLarge_le v t
    · exact hr
    · exact hs
    · exact good_le v t j
  obtain ⟨B,fg,hint,mem,hstable⟩ := EightStableRing.discrete hv hQ hn gap hl hdpart D hD S hS
  have huB : ∀ j, Cartier.Stable B (Cartier.euler hu j) := fun j => hstable (.inl j)
  have hlB : ∀ j, Cartier.Stable B (Cartier.euler hl j) := fun j => hstable (.inr j)
  have hdB : d * β^2 ∈ B := mem _ (by simp [S])
  have hb : b ∈ B := mem _ (by simp [S])
  have hrB : b^m*r ∈ B := mem _ (by simp [S])
  have hsB : b^m*s ∈ B := mem _ (by simp [S])
  have hg : ∀ j, good v t j ∈ B := fun j => mem _ (by simp [S])
  have hf := (CE.bounded_shift (algebraMap F H ∘ t) i).mul
    (((Cartier.bounded_proj hu L P (fun _ => r) (.const _)).pow (fun _ => q)).mul (.const s))
  refine outer hl N P hp _ hf β d hβ hd' B fg hint hdB hlB ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (m*(q+1)))] with n hmn
  rw [sq, mul_pow, mul_mul_mul_comm]
  exact B.mul_mem (shift_mem v t B hg i (hi n)) (inner hu B huB L P n m q hmn t r s hb hrB hsB)

end EightUnit
end

end
