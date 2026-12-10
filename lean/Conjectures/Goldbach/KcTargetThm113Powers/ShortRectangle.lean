import Mathlib
import Conjectures.Cuts.Taskaff37cc2582121318628cf4b

namespace GoldbachRectangle

open Finset Matrix

/-- The thirty columns from Karalis--Cleveland C.5, indexed by the presence of `y`
and by the degree of `n`. -/
abbrev Col := Bool × Fin 15

def monomials (n y : Col → ℤ) : Matrix Col Col ℤ := fun i j =>
  n i ^ (j.2.val) * (if j.1 then y i else 1)

private def weight (j : Col) : ℕ := 2*j.2.val + (if j.1 then 435 else 0)

private lemma det_column_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℤ) (w : κ → ℝ) (h : ∀ i j, |(A i j : ℝ)| ≤ w j) :
    |(A.det : ℝ)| ≤ (Nat.factorial (Fintype.card κ) : ℝ) * ∏ j, w j := by
  classical
  rw [Matrix.det_apply']; push_cast
  calc _ ≤ ∑ σ : Equiv.Perm κ,
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, (A (σ j) j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm κ, ∏ j, w j := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul, ← Int.cast_abs,Equiv.Perm.sign_abs, Int.cast_one,one_mul,Finset.abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => h _ j)
    _ = _ := by simp [Fintype.card_perm]

private lemma weight_bounds (n y : Col → ℤ) {Q : ℝ} (hQ : 0 < Q)
    (hn : ∀ i, |(n i : ℝ)| ≤ Q ^ (1/250 : ℝ))
    (hy : ∀ i, |(y i : ℝ)| ≤ Q ^ (87/100 : ℝ)) :
    (∀ i j, |(monomials n y i j : ℝ)| ≤ Q^((weight j : ℝ)/500)) ∧
    (∏ j, Q^((weight j : ℝ)/500)) = Q^(1389/100 : ℝ) := by
  let w (j : Col) := Q ^ ((weight j : ℝ) / 500)
  have hentry (i j : Col) : |(monomials n y i j : ℝ)| ≤ w j := by
    obtain ⟨b,k⟩ := j
    cases b
    · simp only [monomials,Bool.false_eq_true,ite_false,mul_one,Int.cast_pow,abs_pow]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hn i) k.val
      refine h.trans_eq ?_
      dsimp [w,weight]; rw [←Real.rpow_mul_natCast hQ.le]; congr 1; push_cast; ring
    · simp only [monomials,ite_true,Int.cast_mul,Int.cast_pow,abs_mul,abs_pow]
      apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hn i) k.val) (hy i) (abs_nonneg _) (by positivity)).trans_eq
      dsimp [w,weight]; rw [←Real.rpow_mul_natCast hQ.le,←Real.rpow_add hQ]; congr 1; push_cast; ring
  have hsum : ∑ j : Col, weight j = 6945 := by decide +kernel
  have hprod : ∏ j, w j = Q ^ (1389/100 : ℝ) := by
    simp only [w, ←Real.rpow_sum_of_pos hQ,←Finset.sum_div,←Nat.cast_sum,hsum]
    norm_num
  exact ⟨hentry,hprod⟩

/-- The Archimedean half of the short-rectangle determinant method. Its exponent
is strictly below 14; this is the saving used with the modular divisibility. -/
theorem short_determinant (n y : Col → ℤ) {Q : ℝ} (hQ : 0 < Q)
    (hn : ∀ i, |(n i : ℝ)| ≤ Q ^ (1/250 : ℝ))
    (hy : ∀ i, |(y i : ℝ)| ≤ Q ^ (87/100 : ℝ)) :
    |((monomials n y).det : ℝ)| ≤ (Nat.factorial 30 : ℝ) * Q ^ (1389/100 : ℝ) := by
  obtain ⟨hb,hprod⟩ := weight_bounds n y hQ hn hy
  simpa [Col,hprod] using det_column_bound (monomials n y) _ hb

/-- Integral column elimination used in the non-Archimedean half of C.5. Each
monic column relation modulo `p` contributes a factor of `p` to the determinant.
The order ensures earlier relations survive division of a later column. -/
theorem det_divisibility {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : ℤ) (level : κ → ℕ) (I : Finset κ) (A : Matrix κ κ ℤ)
    (hrel : ∀ j ∈ I, ∃ c : κ → ℤ, c j = 1 ∧
      (∀ k, k ≠ j → level j ≤ level k → c k = 0) ∧ ∀ r, p ∣ ∑ i, c i * A r i) :
    p ^ I.card ∣ A.det := by
  classical
  induction I using Finset.strongInductionOn generalizing A with
  | _ I ih =>
    by_cases hI : I.Nonempty
    · obtain ⟨j,hj,hmax⟩ := I.exists_max_image level hI
      obtain ⟨c,hcj,_,hc⟩ := hrel j hj
      choose v hv using hc
      let B := A.updateCol j v
      have heq : A.det = p*B.det := by
        have hh := A.det_updateCol_sum j c
        have hx : (fun r => ∑ i, c i • A r i) = p • v := by
          funext r; simpa using hv r
        rw [hx,hcj,one_smul,Matrix.det_updateCol_smul] at hh
        exact hh.symm
      have hnext : p ^ (I.erase j).card ∣ B.det := by
        apply ih (I.erase j) (erase_ssubset hj)
        intro i hi
        obtain ⟨hij,hiI⟩ := mem_erase.mp hi
        obtain ⟨f,hfi,hf,hcon⟩ := hrel i hiI
        refine ⟨f,hfi,hf,fun r => ?_⟩
        have hg : ∑ t, f t * B r t = ∑ t, f t * A r t := by
          apply sum_congr rfl
          intro t _
          by_cases ht : t=j
          · rw [ht,hf j hij.symm (hmax i hiI),zero_mul,zero_mul]
          · simp [B,Matrix.updateCol_ne ht]
        rw [hg]; exact hcon r
      obtain ⟨k,hk⟩ := hnext
      refine ⟨k,?_⟩
      rw [heq,hk,←Finset.card_erase_add_one hj,pow_succ]; ring
    · simp [not_nonempty_iff_eq_empty.mp hI]

abbrev Seed := Bool × Fin 2

private def level {n : ℕ} (j : Bool × Fin n) : ℕ := (if j.1 then 15 else 0) + j.2.val

private def shift (h : Fin 14) (a : Seed) : Col :=
  (a.1, ⟨h.val+a.2.val, by omega⟩)

private lemma shift_inj (h : Fin 14) : Function.Injective (shift h) := by
  intro s t hst
  have hfst := congrArg (fun q : Col => q.1) hst
  apply Prod.ext (show s.1 = t.1 from hfst)
  apply Fin.ext
  have hh := congrArg (fun z : Col => z.2.val) hst
  simp only [shift] at hh; omega

private lemma shift_level (h : Fin 14) (a : Seed) : level (shift h a) = h.val + level a := by
  rcases a with ⟨b,a⟩; cases b <;> simp [level,shift]
  omega

def seedTerm (n y : ℤ) (a : Seed) : ℤ := n ^ a.2.val * (if a.1 then y else 1)

/-- Multiplication of a monic modular bilinear relation by `1,n,...,n^13`
provides fourteen pivot columns in the actual monomial matrix from C.5. -/
theorem monic_bilinear_divisibility (n y : Col → ℤ) (p : ℤ) (f : Seed → ℤ) (a : Seed)
    (hf : f a = 1) (hmax : ∀ s, s ≠ a → level a ≤ level s → f s = 0)
    (hrel : ∀ r, p ∣ ∑ s, f s * seedTerm (n r) (y r) s) :
    p ^ 14 ∣ (monomials n y).det := by
  classical
  let I := univ.image (fun h : Fin 14 => shift h a)
  have hi : I.card = 14 := by
    have hin : Function.Injective (fun h : Fin 14 => shift h a) := by
      intro u v huv; apply Fin.ext
      have hh := congrArg (fun z : Col => z.2.val) huv
      simp only [shift] at hh; omega
    simp [I,card_image_of_injective _ hin]
  rw [←hi]
  apply det_divisibility p (level (n := 15))
  intro j hj
  obtain ⟨h,_,rfl⟩ := mem_image.mp hj
  let g (k : Col) := ∑ s : Seed, if shift h s = k then f s else 0
  refine ⟨g,?_,?_,?_⟩
  · simp [g,(shift_inj h).eq_iff,hf]
  · intro k hk hlev
    apply sum_eq_zero
    intro s _; split_ifs with hsk
    · subst k; apply hmax s
      · intro heq; exact hk (heq ▸ rfl)
      · simpa [shift_level] using hlev
    · rfl
  · intro r
    have hg : ∑ i, g i * monomials n y r i =
        ∑ s : Seed, f s * monomials n y r (shift h s) := by
      simp only [g,Finset.sum_mul,ite_mul,zero_mul]
      rw [sum_comm]; simp
    have heval s : monomials n y r (shift h s) = n r^h.val * seedTerm (n r) (y r) s := by
      rcases s with ⟨t,s⟩; cases t <;> simp [monomials,seedTerm,shift,pow_add,mul_assoc]
    have he : ∑ s, f s * monomials n y r (shift h s) = n r^h.val * ∑ s, f s * seedTerm (n r) (y r) s := by
      rw [mul_sum]; apply sum_congr rfl; intro s _; rw [heval]; ring
    rw [hg,he]; exact dvd_mul_of_dvd_right (hrel r) _

def BilinearRelation (n y : Col → ℤ) (p : ℕ) : Prop :=
  ∃ f : Seed → ZMod p, (∃ s, f s ≠ 0) ∧
    ∀ r, ∑ s, f s * (seedTerm (n r) (y r) s : ℤ) = 0

private lemma prime_fourteen (n y : Col → ℤ) (p : ℕ) (hp : p.Prime)
    (h : BilinearRelation n y p) : (p : ℤ) ^ 14 ∣ (monomials n y).det := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,⟨s,hs⟩,hrel⟩ := h
  let S := univ.filter (fun s => f s ≠ 0)
  have hS : S.Nonempty := ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image level hS
  have hfa : f a ≠ 0 := (mem_filter.mp ha).2
  let g (s : Seed) : ℤ := ((f a)⁻¹ * f s).val
  have hl : Function.Injective (level (n := 2)) := by decide +kernel
  apply monic_bilinear_divisibility n y (p : ℤ) g a
  · change (((f a)⁻¹ * f a).val : ℤ) = 1
    rw [inv_mul_cancel₀ hfa, ZMod.val_one]; rfl
  · intro t hta hle
    have ht : f t = 0 := by
      by_contra hf
      exact hta (hl (le_antisymm (hmax t (mem_filter.mpr ⟨mem_univ _,hf⟩)) hle))
    simp [g,ht]
  · intro r
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simp only [g,Int.cast_natCast,ZMod.natCast_zmod_val,mul_assoc,←mul_sum,hrel,mul_zero]

/-- Squarefreeness combines the primewise fourteenfold determinant divisibilities. -/
theorem squarefree_fourteen (n y : Col → ℤ) (Q : ℕ) (hQ : Squarefree Q)
    (h : ∀ p ∈ Q.primeFactors, BilinearRelation n y p) :
    (Q : ℤ) ^ 14 ∣ (monomials n y).det := by
  have hprod : (∏ p ∈ Q.primeFactors, (p : ℤ)^14) ∣ (monomials n y).det := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hne
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hc : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hpp hqp).mpr hne)
      exact hc.pow_left.pow_right
    · intro p hp; exact prime_fourteen _ _ _ (Nat.prime_of_mem_primeFactors hp) (h p hp)
  have hcast : (∏ p ∈ Q.primeFactors, (p : ℤ)) = Q := by
    have hh := congrArg (fun k : ℕ => (k : ℤ)) (Nat.prod_primeFactors_of_squarefree hQ)
    push_cast at hh; exact hh
  rwa [Finset.prod_pow,hcast] at hprod

/-- For any thirty points in the translated rectangle of C.5, its interpolation
minor vanishes. The numerical hypothesis spells out the paper's sufficiently-large
condition. The first-coordinate distinctness and nondegeneracy at one prime enter
in the subsequent curve-counting argument and are unnecessary for this step. -/
theorem interpolation_minor_zero (n y : Col → ℤ) (Q : ℕ) (hQ : Squarefree Q) (hpos : 0<Q)
    (hscale : (Nat.factorial 30 : ℝ) < (Q : ℝ) ^ (11/100 : ℝ))
    (hn : ∀ i, |(n i : ℝ)| ≤ (Q : ℝ) ^ (1/250 : ℝ))
    (hy : ∀ i, |(y i : ℝ)| ≤ (Q : ℝ) ^ (87/100 : ℝ))
    (h : ∀ p ∈ Q.primeFactors, BilinearRelation n y p) :
    (monomials n y).det = 0 := by
  have hR : 0 < (Q : ℝ) := by exact_mod_cast hpos
  have hu := short_determinant n y hR hn hy
  obtain ⟨k,hk⟩ := squarefree_fourteen n y Q hQ h
  by_contra hnz
  have hkn : k ≠ 0 := by rintro rfl; simp [hk] at hnz
  have hka : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (Int.one_le_abs hkn)
  have he : (Q : ℝ) ^ (11/100 : ℝ) * (Q : ℝ) ^ (1389/100 : ℝ) = (Q : ℝ)^14 := by
    rw [←Real.rpow_add hR]; norm_num
  have hlt := (mul_lt_mul_of_pos_right hscale (Real.rpow_pos_of_pos hR (1389/100))).trans_eq he
  rw [hk] at hu; push_cast at hu; rw [abs_mul,abs_of_pos (pow_pos hR _)] at hu
  linarith only [hu,hlt,le_mul_of_one_le_right (show 0 ≤ (Q:ℝ)^14 by positivity) hka]

/-- Extract a bounded integer annihilator from vanishing maximal minors. Choose
an invertible matrix containing as few coordinate rows as possible. Replacing
any one of its coordinate rows by a data row makes its determinant vanish.
The cofactors of that coordinate row are the required common annihilator. -/
theorem bounded_relation {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : ι → κ → ℤ) (w : κ → ℝ) (hw : ∀ j, 1 ≤ w j)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ w j)
    (hdet : ∀ F : κ → ι, (Matrix.of (fun i j => A (F i) j)).det = 0) :
    ∃ c : κ → ℤ, (∃ j, c j ≠ 0) ∧
      (∀ j, |(c j : ℝ)| ≤ (Nat.factorial (Fintype.card κ) : ℝ)*∏ k, w k) ∧
      ∀ i, ∑ j, c j * A i j = 0 := by
  classical
  let basis (k : κ) : κ → ℤ := Pi.single k 1
  let row (s : ι ⊕ κ) := Sum.elim A basis s
  let mat (F : κ → ι ⊕ κ) : Matrix κ κ ℤ := fun r => row (F r)
  let units (F : κ → ι ⊕ κ) := univ.filter (fun r => (F r).isRight)
  let P (t : ℕ) := ∃ F : κ → ι ⊕ κ, (units F).card = t ∧ (mat F).det ≠ 0
  have hex : ∃ t, P t := by
    let E : κ → ι ⊕ κ := Sum.inr
    have hId : mat E = 1 := by ext i j; by_cases h : i = j <;> simp [mat,E,row,basis,Matrix.one_apply,h,eq_comm]
    exact ⟨_,E,rfl,by simp [hId]⟩
  obtain ⟨F,hminimal,hn⟩ := Nat.find_spec hex
  have has_basis_row : ∃ i k, F i = Sum.inr k := by
    by_contra! hh
    have hh' (r : κ) : ∃ i, F r = Sum.inl i := by
      cases hF : F r with
      | inl i => exact ⟨i,rfl⟩
      | inr k => exact (hh r k hF).elim
    choose f hf using hh'
    apply hn
    have he : mat F = Matrix.of (fun i j => A (f i) j) := by ext i j; simp [mat,hf,row]
    rw [he]; exact hdet f
  obtain ⟨r,k,hr⟩ := has_basis_row
  let c (t : κ) := ((mat F).updateRow r (basis t)).det
  have hupdate (v : ι ⊕ κ) : mat (Function.update F r v) = (mat F).updateRow r (row v) := by
    ext i j; rw [Matrix.updateRow_apply]; by_cases hi : i = r <;> simp [mat,Function.update,hi]
  have hdata (i : ι) : ((mat F).updateRow r (A i)).det = 0 := by
    let G := Function.update F r (Sum.inl i)
    have he : units G = (units F).erase r := by
      ext t; by_cases ht : t=r <;> simp [units,G,Function.update,ht]
    have hr_mem : r ∈ units F := by simp [units,hr]
    have hlt : (units G).card < Nat.find hex := by rw [←hminimal,he]; exact card_erase_lt_of_mem hr_mem
    have hnG : ¬ P (units G).card := Nat.find_min hex hlt
    by_contra hn_det; apply hnG
    refine ⟨G,rfl,?_⟩; simpa only [G,hupdate,row,Sum.elim_inl] using hn_det
  refine ⟨c,⟨k,?_⟩,?_,?_⟩
  · have hrow : (mat F) r = basis k := by simp [mat,row,hr]
    simpa [c,←hrow] using hn
  · intro t
    apply det_column_bound _ w
    intro i j
    have hbase (k : κ) : |(basis k j : ℝ)| ≤ w j := by
      by_cases hk : k=j <;> simp [basis,hk] <;> linarith [hw j]
    by_cases hir : i=r
    · subst i; simpa using hbase t
    · rw [Matrix.updateRow_ne hir]
      change |(row (F i) j : ℝ)| ≤ w j
      cases F i with
      | inl a => exact hA a j
      | inr a => exact hbase a
  · intro i
    let L := (mat F).transpose.cramer
    have hsplit : A i = ∑ j, (A i j) • basis j := by
      ext t; simp [Finset.sum_apply,basis,Pi.single_apply,mul_ite]
    have hmap := congrArg (fun v => (L v) r) hsplit
    rw [map_sum] at hmap
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hmap
    have hL (v : κ → ℤ) : (L v) r = ((mat F).updateRow r v).det := Matrix.cramer_transpose_apply ..
    simp only [hL,hdata] at hmap
    simpa only [c,mul_comm] using hmap.symm

/-- The integer relation (C.28), in the monomial basis. Its two degree-fourteen
coefficient lists are the slices indexed by `false` and `true`. -/
theorem short_rectangle_relation {ι : Type*} (n y : ι → ℤ) (Q : ℕ) (hQ : Squarefree Q) (hpos : 0<Q)
    (hscale : (Nat.factorial 30 : ℝ) < (Q : ℝ) ^ (11/100 : ℝ))
    (hn : ∀ i, |(n i : ℝ)| ≤ (Q : ℝ) ^ (1/250 : ℝ))
    (hy : ∀ i, |(y i : ℝ)| ≤ (Q : ℝ) ^ (87/100 : ℝ))
    (h : ∀ p ∈ Q.primeFactors, ∃ f : Seed → ZMod p, (∃ s, f s ≠ 0) ∧
      ∀ r, ∑ s, f s * (seedTerm (n r) (y r) s : ℤ) = 0) :
    ∃ c : Col → ℤ, (∃ j, c j ≠ 0) ∧ (∀ j, |(c j : ℝ)| ≤ (Q : ℝ)^14) ∧
      ∀ i, ∑ j : Col, c j * (n i ^ j.2.val * (if j.1 then y i else 1)) = 0 := by
  let A (i : ι) (j : Col) : ℤ := n i ^ j.2.val * (if j.1 then y i else 1)
  let w (j : Col) := (Q : ℝ) ^ ((weight j : ℝ)/500)
  have hposR : 0 < (Q : ℝ) := by exact_mod_cast hpos
  have hw j : 1 ≤ w j := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Q)) (by positivity)
  have hentry (i : ι) (j : Col) : |(A i j : ℝ)| ≤ w j :=
    (weight_bounds (fun _ => n i) (fun _ => y i) hposR (fun _ => hn i) (fun _ => hy i)).1 j j
  have hminor (F : Col → ι) : (Matrix.of (fun i j => A (F i) j)).det = 0 := by
    apply interpolation_minor_zero (fun i => n (F i)) (fun i => y (F i)) Q hQ hpos hscale
      (fun i => hn (F i)) (fun i => hy (F i))
    intro p hp; obtain ⟨f,hf,ht⟩ := h p hp; exact ⟨f,hf,fun i => ht (F i)⟩
  obtain ⟨c,hc,hbound,hrelation⟩ := bounded_relation A w hw hentry hminor
  refine ⟨c,hc,fun j => ?_,hrelation⟩
  have hprod := (weight_bounds (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ)) hposR (by intro i; simp; positivity) (by intro i; simp; positivity)).2
  have hb : |(c j : ℝ)| ≤ (Nat.factorial 30 : ℝ) * (Q : ℝ)^(1389/100 : ℝ) := by simpa [Col,w,hprod] using hbound j
  refine hb.trans ((mul_le_mul_of_nonneg_right hscale.le (Real.rpow_nonneg hposR.le _)).trans_eq ?_)
  rw [←Real.rpow_add hposR]; norm_num

/-- The nonconstant-denominator branch of C.5. The first coordinates are distinct,
so the zero-count for each possible divisor is bounded by the polynomial degree. -/
theorem curve_divisor_count (f g : Polynomial ℤ) (S : Finset ℤ) (hf : 0 < f.natDegree)
    (hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    (hy : ∀ n ∈ S, f.eval n ∣ g.eval n) :
    S.card ≤ 2 * f.natDegree * (f.resultant g).natAbs.divisors.card := by
  classical
  let D := f.resultant g
  have hD : D ≠ 0 := by
    intro hz
    have hz' : (f.map (Int.castRingHom ℚ)).resultant (g.map (Int.castRingHom ℚ)) = 0 := by
      have hin : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
      simpa only [D,Polynomial.natDegree_map_eq_of_injective hin,
        Polynomial.resultant_map_map,map_zero] using congrArg (Int.castRingHom ℚ) hz
    exact (Polynomial.resultant_eq_zero_iff.mp hz').2 hcop
  obtain ⟨a,b,_,_,hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hf.ne')
  have hdvd (n) (hn : n∈S) : f.eval n ∣ D := by
    have hh := congrArg (Polynomial.eval n) hab
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hh
    change f.eval n ∣ f.resultant g
    rw [←hh]; exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_left (hy n hn) _)
  let T := D.natAbs.divisors.image (fun d : ℕ => (d : ℤ))
  let B := T ∪ T.image Neg.neg
  have hmaps : ∀ n ∈ S, f.eval n ∈ B := by
    intro n hn
    have habs : (↑(f.eval n).natAbs : ℤ) ∈ T := mem_image.mpr ⟨_,Nat.mem_divisors.mpr
      ⟨Int.natAbs_dvd_natAbs.mpr (hdvd n hn),Int.natAbs_ne_zero.mpr hD⟩,rfl⟩
    rw [Int.natCast_natAbs] at habs
    rcases le_or_gt 0 (f.eval n) with hpos | hneg
    · exact mem_union_left _ (by simpa [abs_of_nonneg hpos] using habs)
    · apply mem_union_right _; apply mem_image.mpr
      exact ⟨_,habs,by simp [abs_of_neg hneg]⟩
  have hB : B.card ≤ 2*D.natAbs.divisors.card := by
    calc B.card ≤ T.card+(T.image Neg.neg).card := card_union_le ..
         _ ≤ T.card+T.card := Nat.add_le_add_left card_image_le _
         _ ≤ _ := by have hT : T.card ≤ D.natAbs.divisors.card := card_image_le; omega
  have hfib (z : ℤ) : (S.filter (fun n => f.eval n = z)).card ≤ f.natDegree := by
    have hpoly : f - Polynomial.C z ≠ 0 := by
      intro hh; have he := sub_eq_zero.mp hh; rw [he,Polynomial.natDegree_C] at hf; omega
    rw [←Polynomial.natDegree_sub_C (p:=f) (a:=z)]
    apply Polynomial.card_le_degree_of_subset_roots
    intro n hn
    have he := (mem_filter.mp (show n∈S.filter _ from hn)).2
    apply (Polynomial.mem_roots hpoly).mpr
    simpa [Polynomial.IsRoot] using sub_eq_zero.mpr he
  calc S.card = ∑ z ∈ B, (S.filter (fun n => f.eval n = z)).card := card_eq_sum_card_fiberwise hmaps
       _ ≤ ∑ _z ∈ B, f.natDegree := sum_le_sum fun z _ => hfib z
       _ = B.card * f.natDegree := by simp
       _ ≤ _ := by simpa [D,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right f.natDegree hB

/-- The constant-denominator branch of C.5. A prime with a genuine pole rules
out an identically vanishing reduction; the remaining polynomial has degree ≤15. -/
theorem pole_count {p : ℕ} [Fact p.Prime] (S : Finset ℤ) (L U P : Polynomial (ZMod p))
    (c z : ZMod p) (y : ℤ → ZMod p)
    (hL : L.natDegree = 1) (hU : U.natDegree ≤ 1) (hP : P.natDegree ≤ 14)
    (hz : L.eval z = 0) (hoz : U.eval z ≠ 0) (hprim : c = 0 → P ≠ 0)
    (hin : Set.InjOn (fun a : ℤ => (a : ZMod p)) (S : Set ℤ))
    (hcurve : ∀ n ∈ S, c*y n = -P.eval (n : ZMod p))
    (hline : ∀ n ∈ S, L.eval (n : ZMod p)*y n = U.eval (n : ZMod p)) : S.card ≤ 15 := by
  classical
  let R := L*P + Polynomial.C c * U
  have hRn : R ≠ 0 := by
    intro hzero
    by_cases hc : c=0
    · have hLn : L ≠ 0 := by rintro rfl; simp at hL
      have hPP := hprim hc
      simp [R,hc,hLn,hPP] at hzero
    · have hz' := congrArg (Polynomial.eval z) hzero
      simp [R,hz,hc,hoz] at hz'
  have hdeg : R.natDegree ≤ 15 := by
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · exact (Polynomial.natDegree_mul_le ..).trans (by omega)
    · exact (Polynomial.natDegree_C_mul_le ..).trans (by omega)
  let B := S.image (fun a : ℤ => (a : ZMod p))
  have hcard : B.card = S.card := card_image_of_injOn hin
  rw [← hcard]
  apply le_trans (b := R.natDegree) _ hdeg
  apply Polynomial.card_le_degree_of_subset_roots
  intro r hr
  obtain ⟨n,hn,rfl⟩ := mem_image.mp (show r ∈ B from hr)
  apply (Polynomial.mem_roots hRn).mpr
  change R.eval (n : ZMod p) = 0
  simp only [R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  rw [←hline n hn]; linear_combination L.eval (n : ZMod p) * hcurve n hn

open scoped nonZeroDivisors

private theorem map_coprime (f g : Polynomial ℤ) (hf : f ≠ 0) (h : IsRelPrime f g) :
    IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
  apply IsRelPrime.isCoprime
  intro t htf htg
  have ht : t ≠ 0 := by
    rintro rfl
    have hh := zero_dvd_iff.mp htf
    exact hf ((Polynomial.map_eq_zero_iff (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)).mp hh)
  let T := IsLocalization.integerNormalization ℤ⁰ t
  let R := T.primPart
  obtain ⟨d,hd,hmap⟩ := IsLocalization.integerNormalization_spec ℤ⁰ t
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have htm : T.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ)*t := by
    simpa [T,Algebra.smul_def,Polynomial.algebraMap_apply] using hmap
  have hr : R.map (Int.castRingHom ℚ) ∣ t := by
    have hdvd := Polynomial.map_dvd (Int.castRingHom ℚ) T.primPart_dvd
    rw [htm] at hdvd
    exact (IsUnit.dvd_mul_left (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd')) :
      R.map (Int.castRingHom ℚ) ∣ Polynomial.C (d : ℚ)*t ↔ R.map (Int.castRingHom ℚ) ∣ t).mp hdvd
  have hrunit := h ((Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast R f T.isPrimitive_primPart).mpr (hr.trans htf))
    ((Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast R g T.isPrimitive_primPart).mpr (hr.trans htg))
  exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart ht hrunit

/-- Removing the common integer polynomial factor gives the coprimality required
by the resultant argument. Integer relative primality also records the content
condition at the exceptional prime in the constant-denominator argument. -/
theorem reduce_pair (f g : Polynomial ℤ) (hf : f ≠ 0) :
    ∃ d a b : Polynomial ℤ, d ≠ 0 ∧ a ≠ 0 ∧ f=d*a ∧ g=d*b ∧ IsRelPrime a b ∧
      IsCoprime (a.map (Int.castRingHom ℚ)) (b.map (Int.castRingHom ℚ)) := by
  classical
  let d := gcd f g
  obtain ⟨a,ha⟩ := gcd_dvd_left f g
  obtain ⟨b,hb⟩ := gcd_dvd_right f g
  change f=d*a at ha
  change g=d*b at hb
  have hd : d ≠ 0 := by rintro hz; simp [hz] at ha; contradiction
  have han : a ≠ 0 := by rintro rfl; simp at ha; contradiction
  have hrel : IsRelPrime a b := by
    intro x hxa hxb
    have h : d*x ∣ d := by
      apply GCDMonoid.dvd_gcd
      · rw [ha]; exact mul_dvd_mul_left _ hxa
      · rw [hb]; exact mul_dvd_mul_left _ hxb
    have h' : d*x ∣ d*1 := by simpa using h
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hd).mp h')
  exact ⟨d,a,b,hd,han,ha,hb,hrel,map_coprime _ _ han hrel⟩

/-- A degree-fourteen integral factor inherits a height bound from a bounded
polynomial. The factor `15` uses an ℓ¹ bound in place of Landau's ℓ² bound. -/
theorem factor_height (d a : Polynomial ℤ) (hd : d ≠ 0) {H : ℝ} (hH : 0 ≤ H)
    (hdeg : (d*a).natDegree ≤ 14) (hcoeff : ∀ k, ‖(d*a).coeff k‖ ≤ H) :
    ∀ k, ‖a.coeff k‖ ≤ 2^14 * 15 * H := by
  intro k
  by_cases han : a = 0
  · subst a; simp; positivity
  have ha : a.natDegree ≤ 14 := by rw [Polynomial.natDegree_mul hd han] at hdeg; omega
  let v := Int.castRingHom ℂ
  have hv : Isometry v := Complex.isometry_intCast
  have hlc : 1 ≤ ‖d.leadingCoeff‖ := by
    rw [Int.norm_eq_abs,←Int.cast_abs]; exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hd)
  have hdM : 1 ≤ d.mapMahlerMeasure v := hlc.trans (d.leadingCoeff_le_mapMahlerMeasure v hv)
  have hm : a.mapMahlerMeasure v ≤ (d*a).mapMahlerMeasure v := by
    rw [Polynomial.mapMahlerMeasure_mul]
    exact le_mul_of_one_le_left (Polynomial.mapMahlerMeasure_nonneg ..) hdM
  have hsup : (d*a).support ⊆ range 15 := by
    intro i hi
    have hle := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    exact mem_range.mpr (by omega)
  have hsum : (d*a).mapMahlerMeasure v ≤ 15*H := by
    apply ((d*a).mapMahlerMeasure_le_sum_norm_coeff v hv).trans
    simp only [Polynomial.sum_def]
    calc ∑ j ∈ (d*a).support, ‖(d*a).coeff j‖ ≤ ∑ _j ∈ (d*a).support, H := sum_le_sum fun _ _ => hcoeff _
         _ ≤ ∑ _j ∈ range 15, H := sum_le_sum_of_subset_of_nonneg hsup (fun _ _ _ => hH)
         _ = _ := by simp
  have hbin : (a.natDegree.choose k : ℝ) ≤ 2^14 := by
    exact_mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide : 0<2) ha)
  exact (Polynomial.norm_coeff_le_choose_mul_mapMahlerMeasure v hv k a).trans
    ((mul_le_mul hbin (hm.trans hsum) (Polynomial.mapMahlerMeasure_nonneg ..) (by norm_num)).trans_eq (by ring))

/-- Leibniz bound on the Sylvester matrix, used to replace its divisor count
by a power-saving estimate uniform over the choice of the points. -/
theorem resultant_height (f g : Polynomial ℤ) {H : ℝ} (hH : 1≤H)
    (hf : f.natDegree ≤ 14) (hg : g.natDegree ≤ 14)
    (hfH : ∀ k, ‖f.coeff k‖ ≤ H) (hgH : ∀ k, ‖g.coeff k‖ ≤ H) :
    |(f.resultant g : ℝ)| ≤ (Nat.factorial 28 : ℝ) * H^28 := by
  let n := f.natDegree + g.natDegree
  have hn : n ≤ 28 := by dsimp [n]; omega
  let M := Polynomial.sylvester f g f.natDegree g.natDegree
  have hm (i j : Fin n) : |(M i j : ℝ)| ≤ H := by
    induction j using Fin.addCases with
    | left j =>
      simp only [M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]; split_ifs
      · simpa only [←Int.norm_eq_abs] using hgH _
      · simpa using (show 0 ≤ H by linarith)
    | right j =>
      simp only [M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]; split_ifs
      · simpa only [←Int.norm_eq_abs] using hfH _
      · simpa using (show 0 ≤ H by linarith)
  have hb := det_column_bound M (fun _ => H) hm
  simp only [Fintype.card_fin,prod_const,card_univ] at hb
  exact hb.trans (mul_le_mul (by exact_mod_cast Nat.factorial_le hn) (pow_le_pow_right₀ hH hn) (by positivity) (by positivity))

private theorem polynomials_from_columns {ι : Type*} (n y : ι → ℤ) {H : ℝ} (hH : 0 ≤ H)
    (c : Col → ℤ) (hc : ∃ j, c j ≠ 0) (hbound : ∀ j, |(c j : ℝ)| ≤ H)
    (hrel : ∀ i, ∑ j : Col, c j * (n i ^ j.2.val * (if j.1 then y i else 1)) = 0) :
    ∃ f g : Polynomial ℤ, (f ≠ 0 ∨ g ≠ 0) ∧ f.natDegree ≤ 14 ∧ g.natDegree ≤ 14 ∧
      (∀ k, ‖f.coeff k‖ ≤ H) ∧ (∀ k, ‖g.coeff k‖ ≤ H) ∧
      ∀ i, f.eval (n i)*y i + g.eval (n i) = 0 := by
  let P (b : Bool) := Polynomial.ofFn 15 (fun i => c (b,i))
  have hd b : (P b).natDegree ≤ 14 := by
    have ht : (P b).natDegree < 15 := Polynomial.ofFn_natDegree_lt (by decide : 1≤15) _
    omega
  have hB b k : ‖(P b).coeff k‖ ≤ H := by
    by_cases hk : k < 15
    · simpa [P,hk,Int.norm_eq_abs] using hbound (b,⟨k,hk⟩)
    · simpa [P,Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hk)] using hH
  refine ⟨P true,P false,?_,hd _,hd _,hB _,hB _,?_⟩
  · by_contra! hz
    obtain ⟨⟨b,k⟩,h⟩ := hc
    have hz' : P b = 0 := by cases b <;> tauto
    have hh := congrArg (fun q : Polynomial ℤ => q.coeff k) hz'
    exact h (by simpa [P,k.isLt] using hh)
  · intro i
    have heval b : (P b).eval (n i) = ∑ j : Fin 15, c (b,j)*n i ^ j.val := by
      simp [P,Polynomial.ofFn_eq_sum_monomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
    have hh := hrel i
    simpa [Fintype.sum_prod_type,Fintype.sum_bool,heval,Finset.sum_mul,mul_assoc,add_comm] using hh

private theorem reduction_primitive {p : ℕ} [Fact p.Prime] (c : ℤ) (b : Polynomial ℤ)
    (hrel : IsRelPrime (Polynomial.C c) b) (hc : (c : ZMod p)=0) :
    b.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro hz
  have hp : (p : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc
  have hbp : Polynomial.C (p : ℤ) ∣ b := by
    apply (Polynomial.C_dvd_iff_dvd_coeff ..).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa [Polynomial.coeff_map] using congrArg (fun q : Polynomial (ZMod p) => q.coeff i) hz
  have hunit := Polynomial.isUnit_C.mp (hrel (map_dvd Polynomial.C hp) hbp)
  exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isUnit hunit

private theorem curve_roots (f : Polynomial ℤ) (hf : f≠0) (S : Finset ℤ)
    (h : ∀ n∈S, f.eval n=0) : S.card ≤ f.natDegree := by
  apply Polynomial.card_le_degree_of_subset_roots
  intro n hn
  exact (Polynomial.mem_roots hf).mpr (h _ hn)

private theorem small_resultant_count {Q : ℕ} {ε C : ℝ} (hε : 0<ε) (hC : 0<C)
    (hτ : ∀ t : ℕ, t ≠ 0 → (t.divisors.card : ℝ) ≤ C*(t : ℝ)^(ε/421))
    (hQ : 1 ≤ (Q : ℝ)) (hQ₁ : (Nat.factorial 28 : ℝ) ≤ Q)
    (hQ₂ : (2 : ℝ)^14 * 15 ≤ Q) (d a b : Polynomial ℤ) (hd : d≠0)
    (ha : 0 < a.natDegree) (hdeg₁ : (d*a).natDegree ≤ 14) (hdeg₂ : (d*b).natDegree ≤ 14)
    (hH₁ : ∀ k, ‖(d*a).coeff k‖ ≤ (Q : ℝ)^14) (hH₂ : ∀ k, ‖(d*b).coeff k‖ ≤ (Q : ℝ)^14)
    (hcop : IsCoprime (a.map (Int.castRingHom ℚ)) (b.map (Int.castRingHom ℚ))) (S : Finset ℤ)
    (hy : ∀ n∈S, a.eval n ∣ b.eval n) : (S.card : ℝ) ≤ 28*C*(Q : ℝ)^ε := by
  have hdg (x : Polynomial ℤ) (h : (d*x).natDegree ≤ 14) : x.natDegree ≤ 14 := by
    by_cases hx : x=0
    · simp [hx]
    · rw [Polynomial.natDegree_mul hd hx] at h; omega
  have hpow : (2 : ℝ)^14 * 15 * (Q : ℝ)^14 ≤ (Q : ℝ)^15 := by
    simpa [pow_succ,mul_comm] using mul_le_mul_of_nonneg_right hQ₂ (by positivity : 0≤(Q:ℝ)^14)
  have hb := resultant_height a b (one_le_pow₀ hQ : 1 ≤ (Q:ℝ)^15) (hdg a hdeg₁) (hdg b hdeg₂)
    (fun k => (factor_height d a hd (by positivity) hdeg₁ hH₁ k).trans hpow)
    (fun k => (factor_height d b hd (by positivity) hdeg₂ hH₂ k).trans hpow)
  let D := (a.resultant b).natAbs
  have hD : (D : ℝ) ≤ (Q : ℝ)^421 := by
    have habs : (D : ℝ) = |(a.resultant b : ℝ)| := by
      rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    rw [habs]
    refine hb.trans ((mul_le_mul_of_nonneg_right hQ₁ (by positivity)).trans_eq ?_)
    ring
  have hcard := curve_divisor_count a b S ha hcop hy
  have hτD : (D.divisors.card : ℝ) ≤ C*(Q : ℝ)^ε := by
    by_cases hz : D=0
    · simp [hz]; positivity
    · have hpow' := Real.rpow_le_rpow (Nat.cast_nonneg D) hD (by positivity : 0 ≤ ε/421)
      have hQ0 := zero_le_one.trans hQ
      rw [←Real.rpow_natCast_mul hQ0] at hpow'
      have he : ((421 : ℕ) : ℝ)*(ε/421)=ε := by push_cast; ring
      rw [he] at hpow'
      exact (hτ D hz).trans (mul_le_mul_of_nonneg_left hpow' hC.le)
  have hA := hdg a hdeg₁
  have hcard' : (S.card : ℝ) ≤ 28*D.divisors.card := by
    exact_mod_cast hcard.trans (Nat.mul_le_mul_right D.divisors.card (by omega : 2*a.natDegree ≤ 28))
  calc (S.card : ℝ) ≤ 28*D.divisors.card := hcard'
       _ ≤ 28*(C*(Q:ℝ)^ε) := by gcongr
       _ = _ := by ring

private theorem short_rectangle_count_from_divisors {Q : ℕ} (hQ : Squarefree Q) (hpos : 0<Q)
    {ε C : ℝ} (hε : 0<ε) (hC : 0<C)
    (hτ : ∀ t : ℕ, t≠0 → (t.divisors.card : ℝ) ≤ C*(t : ℝ)^(ε/421))
    (hscale : (Nat.factorial 30 : ℝ)<(Q : ℝ)^(11/100 : ℝ))
    (hQ₁ : (Nat.factorial 28 : ℝ) ≤ Q) (hQ₂ : (2 : ℝ)^14*15 ≤ Q)
    (S : Finset ℤ) (y : ℤ → ℤ)
    (hn : ∀ n∈S, |(n : ℝ)| ≤ (Q : ℝ)^(1/250 : ℝ))
    (hy : ∀ n∈S, |(y n : ℝ)| ≤ (Q : ℝ)^(87/100 : ℝ))
    (h : ∀ l∈Q.primeFactors, ∃ f : Seed → ZMod l, (∃ s, f s ≠ 0) ∧
      ∀ n∈S, ∑ s, f s * (seedTerm n (y n) s : ℤ)=0)
    {p : ℕ} [Fact p.Prime] (hp : 2*(Q : ℝ)^(1/250 : ℝ) < p)
    (L U : Polynomial (ZMod p)) (z : ZMod p)
    (hL : L.natDegree=1) (hU : U.natDegree≤1) (hz : L.eval z=0) (hoz : U.eval z ≠ 0)
    (hline : ∀ n∈S, L.eval (n : ZMod p)*(y n : ℤ)=U.eval (n : ZMod p)) :
    (S.card : ℝ) ≤ (29+28*C)*(Q : ℝ)^ε := by
  classical
  have hQ' : 1≤(Q:ℝ) := by exact_mod_cast hpos
  have hpow : 1≤(Q:ℝ)^ε := Real.one_le_rpow hQ' hε.le
  have hsmall : (29 : ℝ) ≤ (29+28*C)*(Q:ℝ)^ε :=
    (show (29:ℝ)≤29+28*C by linarith).trans (le_mul_of_one_le_right (by positivity) hpow)
  obtain ⟨c,hc,hB,hr⟩ := short_rectangle_relation (fun i : S => i.val) (fun i => y i.val) Q hQ hpos
    hscale (fun i => hn _ i.prop) (fun i => hy _ i.prop) (by
      intro l hl; obtain ⟨f,hf,hh⟩:= h l hl; exact ⟨f,hf,fun i => hh i.val i.prop⟩)
  obtain ⟨f,g,hfg,hd₁,hd₂,hH₁,hH₂,he⟩ := polynomials_from_columns _ _ (by positivity) c hc hB hr
  have heq n (hnS : n∈S) : f.eval n*y n+g.eval n=0 := he ⟨n,hnS⟩
  by_cases hf : f=0
  · have hh := curve_roots g (hfg.resolve_left (not_ne_iff.mpr hf)) S (by
      intro n hnS; simpa [hf] using heq n hnS)
    exact (show (S.card : ℝ) ≤ 29 by exact_mod_cast (by omega : S.card≤29)).trans hsmall
  obtain ⟨d,a,b,hd,ha,he₁,he₂,hrel,hcop⟩ := reduce_pair f g hf
  rw [he₁] at hd₁ hH₁
  rw [he₂] at hd₂ hH₂
  let T := S.filter fun n => d.eval n ≠ 0
  let E := S.filter fun n => d.eval n = 0
  have hsplit : E.card + T.card = S.card := card_filter_add_card_filter_not ..
  have hE : E.card ≤ 14 := by
    have hh := curve_roots d hd E (fun n hE => (mem_filter.mp hE).2)
    rw [Polynomial.natDegree_mul hd ha] at hd₁
    omega
  have hTeq (n : ℤ) (hnT : n∈T) : a.eval n*y n = -b.eval n := by
    obtain ⟨hnS,hnd⟩ := mem_filter.mp hnT
    have hh := heq n hnS
    rw [he₁,he₂,Polynomial.eval_mul,Polynomial.eval_mul,mul_assoc,←mul_add] at hh
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hh).resolve_left hnd)
  by_cases hdeg : 0<a.natDegree
  · have hb := small_resultant_count hε hC hτ hQ' hQ₁ hQ₂ d a b hd hdeg hd₁ hd₂ hH₁ hH₂
      hcop T (by intro n hnt; exact ⟨-y n,by linarith [hTeq n hnt]⟩)
    have hecast : (E.card : ℝ) ≤ 14 := by exact_mod_cast hE
    have hsp : (E.card : ℝ)+T.card=S.card := by exact_mod_cast hsplit
    linarith only [hsp,hecast,hb,hpow]
  · have hcst := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hdeg)
    let c₁ := a.coeff 0
    have hcst' : a=Polynomial.C c₁ := hcst
    have hin : Set.InjOn (fun n : ℤ => (n : ZMod p)) (T : Set ℤ) := by
      intro i hit j hjt hh
      have hi := hn i (mem_filter.mp (show i∈T from hit)).1
      have hj := hn j (mem_filter.mp (show j∈T from hjt)).1
      have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub i j p).mp hh
      have hdist : |(j : ℝ)-(i : ℝ)| < (p : ℝ) := (abs_sub ..).trans_lt (by linarith)
      have hj0 := Int.eq_zero_of_abs_lt_dvd hdvd (by exact_mod_cast hdist)
      omega
    have hbdeg : b.natDegree≤14 := by
      by_cases hh : b=0
      · simp [hh]
      · rw [Polynomial.natDegree_mul hd hh] at hd₂; omega
    let φ := Int.castRingHom (ZMod p)
    have hcprim : (c₁ : ZMod p)=0 → b.map φ ≠ 0 := by
      apply reduction_primitive
      rwa [←hcst']
    have hb := pole_count T L U (b.map φ) (c₁ : ZMod p) z (fun i => (y i : ZMod p)) hL hU
      (Polynomial.natDegree_map_le.trans hbdeg) hz hoz hcprim hin (by
        intro n hnt
        have hh := hTeq n hnt
        rw [hcst',Polynomial.eval_C] at hh
        change φ c₁ * φ (y n) = - (b.map φ).eval (φ n)
        rw [Polynomial.eval_map_apply,←map_mul,←map_neg,hh])
      (fun n hnt => hline n (mem_filter.mp hnt).1)
    exact (show (S.card : ℝ) ≤ 29 by exact_mod_cast (by omega : S.card≤29)).trans hsmall

private theorem seeds_of_line {l : ℕ} (L U : Polynomial (ZMod l))
    (hL : L.natDegree≤1) (hU : U.natDegree≤1) (hpair : L≠0 ∨ U≠0) :
    ∃ f : Seed → ZMod l, (∃ s, f s≠0) ∧ ∀ n y : ℤ,
      L.eval (n : ZMod l)*(y : ℤ)=U.eval (n : ZMod l) →
      ∑ s, f s * (seedTerm n y s : ℤ)=0 := by
  let f (s : Seed) := if s.1 then L.coeff s.2.val else -U.coeff s.2.val
  refine ⟨f,?_,?_⟩
  · by_contra! hz
    have hL₀ := hz (true,0)
    have hL₁ := hz (true,1)
    have hU₀ := hz (false,0)
    have hU₁ := hz (false,1)
    simp [f] at hL₀ hL₁ hU₀ hU₁
    have hL' : L=0 := by simpa [hL₀,hL₁] using Polynomial.eq_X_add_C_of_natDegree_le_one hL
    have hU' : U=0 := by simpa [hU₀,hU₁] using Polynomial.eq_X_add_C_of_natDegree_le_one hU
    tauto
  · intro n y hxy
    have heval (P : Polynomial (ZMod l)) (hP : P.natDegree ≤ 1) :
        P.eval (n : ZMod l) = P.coeff 1*n+P.coeff 0 := by
      simpa using congrArg (Polynomial.eval (n : ZMod l)) (Polynomial.eq_X_add_C_of_natDegree_le_one hP)
    rw [heval L hL,heval U hU] at hxy
    simp [Fintype.sum_prod_type,Fin.sum_univ_two,f,seedTerm]
    linear_combination hxy

set_option maxHeartbeats 600000 in
/-- Karalis--Cleveland, appendix C, Lemma C.5. A graph of integers in a short
rectangle is sparse if each prime divisor of the squarefree modulus supplies
a bilinear congruence and at least one of the congruences has a genuine pole.
The two diameter bounds allow arbitrary translations of the original rectangle. -/
theorem short_rectangle_count (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∃ Q₀ : ℕ, ∀ Q≥Q₀, Squarefree Q → ∀ (S : Finset ℤ) (y : ℤ → ℤ),
    (∀ i∈S, ∀ j∈S, |(i : ℝ)-j| ≤ (Q : ℝ)^(1/250 : ℝ)) →
    (∀ i∈S, ∀ j∈S, |(y i : ℝ)-y j| ≤ (Q : ℝ)^(87/100 : ℝ)) →
    ∀ L U : (l : ℕ) → Polynomial (ZMod l),
    (∀ l∈Q.primeFactors, (L l).natDegree≤1 ∧ (U l).natDegree≤1 ∧
      (L l≠0 ∨ U l≠0) ∧ ∀ n∈S, (L l).eval (n : ZMod l)*(y n : ℤ)=(U l).eval (n : ZMod l)) →
    (∃ p∈Q.primeFactors, 2*(Q : ℝ)^(1/250 : ℝ) < p ∧ (L p).natDegree=1 ∧
      ∃ z : ZMod p, (L p).eval z=0 ∧ (U p).eval z≠0) →
    (S.card : ℝ) ≤ C*(Q : ℝ)^ε := by
  classical
  obtain ⟨C,hC,hτ⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (show 0<ε/421 by positivity)
  let K : ℝ := (Nat.factorial 30 : ℝ)^((11/100 : ℝ)⁻¹)
  refine ⟨29+28*C,by positivity,max (⌈K⌉₊+1) (max (Nat.factorial 28) (2^14*15)),?_⟩
  intro Q hQ hsq S y hdiam hdiam' L U hlines hpole
  have hK : ⌈K⌉₊+1 ≤ Q := (le_max_left ..).trans hQ
  have hQ₁ : Nat.factorial 28 ≤ Q := (le_max_left ..).trans ((le_max_right ..).trans hQ)
  have hQ₂ : 2^14*15 ≤ Q := (le_max_right ..).trans ((le_max_right ..).trans hQ)
  have hs : K < Q := (Nat.le_ceil K).trans_lt (by exact_mod_cast (by omega : ⌈K⌉₊ < Q))
  have hscale := (Real.rpow_inv_lt_iff_of_pos (by positivity) (Nat.cast_nonneg Q) (by norm_num : 0<(11/100:ℝ))).mp hs
  obtain ⟨p,hp,hps,hLp,z,hz,huz⟩ := hpole
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  by_cases hS : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hS]; positivity
  obtain ⟨a,ha⟩ := hS
  let T := S.image (fun n => n-a)
  let v (n : ℤ) := y (n+a)-y a
  have hT n : n∈T ↔ n+a∈S := by
    change n∈S.image _ ↔ _
    constructor
    · rintro hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      simpa using hi
    · exact fun hn => mem_image.mpr ⟨n+a,hn,by abel⟩
  let Lt (l : ℕ) := Polynomial.taylor (a : ZMod l) (L l)
  let Ut (l : ℕ) := Polynomial.taylor (a : ZMod l) (U l) - Polynomial.C (y a : ZMod l)*Lt l
  have hdeg l (hl : l∈Q.primeFactors) : (Ut l).natDegree ≤ 1 := by
    obtain ⟨hl₁,hu₁,_⟩ := hlines l hl
    dsimp only [Ut]
    apply Polynomial.natDegree_sub_le_of_le (n:=1) (m:=1)
    · rwa [Polynomial.natDegree_taylor]
    · apply (Polynomial.natDegree_C_mul_le ..).trans
      simpa [Lt] using hl₁
  have heq l (hl : l∈Q.primeFactors) n (hnt : n∈T) :
      (Lt l).eval (n : ZMod l)*(v n : ℤ)=(Ut l).eval (n : ZMod l) := by
    have hh := (hlines l hl).2.2.2 (n+a) ((hT _).mp hnt)
    simp only [Lt,Ut,v,Polynomial.taylor_eval,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
      Int.cast_sub,←Int.cast_add]
    linear_combination hh
  have hTcard : T.card=S.card := card_image_of_injective _ (fun x₁ x₂ hh => by simpa using hh)
  rw [←hTcard]
  apply short_rectangle_count_from_divisors hsq (by omega) hε hC hτ hscale (by exact_mod_cast hQ₁)
    (by exact_mod_cast hQ₂) T v _ _ _ hps (Lt p) (Ut p) (z-a) (by simpa [Lt] using hLp)
    (hdeg p hp) (by simpa [Lt,Polynomial.taylor_eval] using hz)
    (by simpa [Ut,Lt,Polynomial.taylor_eval,hz] using huz) (heq p hp)
  · intro n hn
    have hh := hdiam (n+a) ((hT n).mp hn) a ha
    simpa using hh
  · intro n hn
    simpa [v] using hdiam' (n+a) ((hT n).mp hn) a ha
  · intro l hl
    obtain ⟨hl₁,hu₁,hpair,_⟩ := hlines l hl
    have hpair' : Lt l ≠0 ∨ Ut l ≠0 := by
      by_contra! hzero
      obtain ⟨hLt,hUt⟩ := hzero
      have hL0 : L l=0 := (Polynomial.taylor_eq_zero ..).mp hLt
      have hU0 : U l=0 := (Polynomial.taylor_eq_zero (a : ZMod l) (U l)).mp (by simpa [Ut,hLt] using hUt)
      tauto
    obtain ⟨f,hf,h⟩ := seeds_of_line (Lt l) (Ut l) (by simpa [Lt] using hl₁) (hdeg l hl) hpair'
    exact ⟨f,hf,fun n hn => h n (v n) (heq l hl n hn)⟩

/-- Data of a fixed slice from C.7. The first coordinate parametrises the
solutions of q x − c s e' = ξ − c b. Its two directions are q/κ and cs/κ. -/
structure Slice where
  e : ℕ
  (b b' q c s ξ κ dq ds E₀ X₀ : ℤ)
  hq : q = κ*dq
  hcs : c*s = κ*ds
  hbase : q*X₀-c*s*E₀ = ξ-c*b

namespace Slice

private theorem farey_neighbour (q c : ℤ) (hq : 0<q) (hc : IsCoprime q c) :
    ∃ q' c' : ℤ, q≤q' ∧ q'<2*q ∧ q*c'-q'*c=1 ∧ IsCoprime q' c' := by
  obtain ⟨a,b,hab⟩ := hc
  let t := 1-(-b)/q
  let q' := -b+t*q
  let c' := a+t*c
  have hrepr : q'=(-b) % q+q := by
    dsimp [q',t]
    linear_combination -(Int.emod_add_mul_ediv (-b) q)
  have hdet : q*c'-q'*c=1 := by dsimp [q',c']; linear_combination hab
  have h₀ := Int.emod_nonneg (-b) hq.ne'
  have h₁ := Int.emod_lt_of_pos (-b) hq
  exact ⟨q',c',by omega,by omega,hdet,-c,q,by linear_combination hdet⟩

/-- The rational approximation in (C.30), with denominator in
(Y^0.49,2Y^0.51] and error at most 2Y^(-0.49) for all large Y. Dirichlet's
theorem and one Farey neighbour suffice to avoid the forbidden prime. -/
theorem rational_approximation : ∃ Y₀ : ℝ, ∀ Y≥Y₀, ∀ α : ℝ, ∀ p : ℕ, p.Prime →
    (∀ t k : ℤ, 0<t → (t : ℝ)≤Y^(49/100:ℝ) → Y^(-(51/100):ℝ) < |(t:ℝ)*α-k|) →
    ∃ q c : ℤ, 0<q ∧ IsCoprime q c ∧ ¬(p:ℤ)∣c ∧
      Y^(49/100:ℝ)<(q:ℝ) ∧ (q:ℝ)≤2*Y^(51/100:ℝ) ∧ |(q:ℝ)*α-c|≤2*Y^(-(49/100):ℝ) := by
  obtain ⟨A,hA⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : 0<(1/50:ℝ)))) 2
  refine ⟨max A 1,?_⟩
  intro Y hY α p hp hg
  have hA' := hA Y ((le_max_left ..).trans hY)
  have h1 : 1≤Y := (le_max_right ..).trans hY
  have hYp : 0<Y := by linarith
  let B := Y^(51/100:ℝ)
  let L := Y^(49/100:ℝ)
  have hB : 1≤B := Real.one_le_rpow h1 (by norm_num)
  have hBp : 0<B := zero_lt_one.trans_le hB
  have hLp : 0<L := Real.rpow_pos_of_pos hYp _
  have hsep : 2*L ≤ B := by
    calc 2*L ≤ Y^(1/50:ℝ)*L := mul_le_mul_of_nonneg_right hA' hLp.le
         _ = B := by dsimp [L,B]; rw [←Real.rpow_add hYp]; norm_num
  let N := ⌊B⌋₊
  have hN : 0<N := Nat.le_floor hB
  obtain ⟨x,hx,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  let q : ℤ := x.den
  let c := x.num
  have hq : 0<q := by dsimp [q]; exact_mod_cast x.pos
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hcop : IsCoprime q c := x.isCoprime_num_den.symm
  have hqB : (q:ℝ)≤B := (show (q:ℝ)≤(N:ℝ) by dsimp [q]; exact_mod_cast hden).trans (Nat.floor_le hBp.le)
  have herr : |(q:ℝ)*α-c| ≤ B⁻¹ := by
    have hform : (q:ℝ)*α-c = (q:ℝ)*(α-(x:ℝ)) := by
      simp only [Rat.cast_def,q,c,Int.cast_natCast]
      field_simp
    rw [hform,abs_mul,abs_of_pos hqR]
    calc (q:ℝ)*|α-(x:ℝ)| ≤ (q:ℝ)*(1/(((N:ℝ)+1)*x.den)) := mul_le_mul_of_nonneg_left hx hqR.le
         _ = 1/((N:ℝ)+1) := by simp only [q,Int.cast_natCast]; field_simp
         _ ≤ B⁻¹ := by rw [←one_div]; exact one_div_le_one_div_of_le hBp (Nat.lt_floor_add_one B).le
  have hLB : L<(q:ℝ) := by
    by_contra! h
    have hah := hg q c hq h
    rw [Real.rpow_neg hYp.le] at hah
    exact (not_lt_of_ge herr) hah
  have hsingle : B⁻¹ ≤ 2*L⁻¹ := by
    have hbL : L≤B := by linarith
    have hh := one_div_le_one_div_of_le hLp hbL
    simp only [one_div] at hh
    linarith [inv_pos.mpr hLp]
  by_cases hpc : (p:ℤ)∣c
  swap
  · exact ⟨q,c,hq,hcop,hpc,hLB,by linarith,by simpa [L,Real.rpow_neg hYp.le] using herr.trans hsingle⟩
  obtain ⟨r,s,hqr,hrq,hdet,hcop'⟩ := farey_neighbour q c hq hcop
  have hps : ¬(p:ℤ)∣s := by
    intro hps
    have hdvd : (p:ℤ)∣1 := hdet ▸ dvd_sub (dvd_mul_of_dvd_right hps q) (dvd_mul_of_dvd_right hpc r)
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one hdvd)
  have hqrR : (q:ℝ)≤r := by exact_mod_cast hqr
  have hrqR : (r:ℝ)<2*q := by exact_mod_cast hrq
  have hrp := hqR.trans_le hqrR
  refine ⟨r,s,hq.trans_le hqr,hcop',hps,hLB.trans_le hqrR,by linarith,?_⟩
  rw [Real.rpow_neg hYp.le]
  change |(r:ℝ)*α-s|≤2*L⁻¹
  have heq : (q:ℝ)*((r:ℝ)*α-s)=(r:ℝ)*((q:ℝ)*α-c)-1 := by
    have hd : (q:ℝ)*s-(r:ℝ)*c=1 := by exact_mod_cast hdet
    linear_combination -hd
  have hh := congrArg abs heq
  rw [abs_mul,abs_of_pos hqR] at hh
  have htri := (abs_sub ((r:ℝ)*((q:ℝ)*α-c)) 1)
  rw [abs_mul,abs_of_pos hrp,abs_one] at htri
  have hratio : 2/B ≤ 1/L := (div_le_div_iff₀ hBp hLp).mpr (by linarith)
  have hrat : (r:ℝ)*|(q:ℝ)*α-c| ≤ (q:ℝ)/L := by
    calc (r:ℝ)*|(q:ℝ)*α-c| ≤ (2*q:ℝ)*B⁻¹ := mul_le_mul hrqR.le herr (abs_nonneg _) (by positivity)
         _ = (q:ℝ)*(2/B) := by ring
         _ ≤ (q:ℝ)*(1/L) := mul_le_mul_of_nonneg_left hratio hqR.le
         _ = _ := by ring
  have hqL : 1≤(q:ℝ)/L := (one_le_div hLp).mpr hLB.le
  apply (le_of_mul_le_mul_left (a:=(q:ℝ)) _ hqR)
  rw [hh]
  calc _ ≤ (r:ℝ)*|(q:ℝ)*α-c|+1 := htri
       _ ≤ (q:ℝ)/L+(q:ℝ)/L := add_le_add hrat hqL
       _ = _ := by ring

def E (D : Slice) (n : ℤ) := D.E₀+D.dq*n
def X (D : Slice) (n : ℤ) := D.X₀+D.ds*n
def V (D : Slice) (j u : ℤ) := D.q*D.e*j+D.c*u

private lemma slice_eq (D : Slice) (n : ℤ) : D.q*D.X n+D.c*(D.b-D.E n*D.s)=D.ξ := by
  dsimp [X,E]
  linear_combination D.hbase + D.ds*n*D.hq - D.dq*n*D.hcs

/-- Applying (C.30) to the two coordinates of (C.31). The errors below
use exactly |b−e's|≤3Y and |u|≤144eY from (C.22). -/
theorem integer_heights (D : Slice) (n j u : ℤ) (Y α τv τz : ℝ) (hY : 0<Y) (hq : 0<D.q)
    (hqB : (D.q:ℝ)≤2*Y^(51/100:ℝ)) (herr : |(D.q:ℝ)*α-D.c|≤2*Y^(-(49/100):ℝ))
    (hτv : |τv|≤16) (hτz : |τz|≤16) (hdiff : |(D.b:ℝ)-D.E n*D.s|≤3*Y)
    (hu : |(u:ℝ)|≤144*D.e*Y)
    (hv : τv=(D.X n:ℝ)+(D.b-D.E n*D.s)*α) (hz : D.e*τz=(D.e:ℝ)*j+u*α) :
    |(D.ξ:ℝ)|≤44*Y^(51/100:ℝ) ∧ |(D.V j u:ℝ)|≤370*D.e*Y^(51/100:ℝ) := by
  have hqR : 0<(D.q:ℝ) := by exact_mod_cast hq
  have hξ := congrArg (Int.castRingHom ℝ) (D.slice_eq n)
  simp at hξ
  have hrepr : (D.ξ:ℝ)=(D.q:ℝ)*τv-((D.q:ℝ)*α-D.c)*(D.b-D.E n*D.s) := by
    linear_combination -hξ-D.q*hv
  have hrepr' : (D.V j u:ℝ)=(D.q:ℝ)*((D.e:ℝ)*τz)-((D.q:ℝ)*α-D.c)*u := by
    simp only [V,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    linear_combination -D.q*hz
  have hsave : Y^(-(49/100):ℝ)*Y = Y^(51/100:ℝ) := by rw [←Real.rpow_add_one hY.ne']; norm_num
  constructor
  · rw [hrepr]
    calc _ ≤ |(D.q:ℝ)*τv|+|((D.q:ℝ)*α-D.c)*(D.b-D.E n*D.s)| := abs_sub .. 
         _ ≤ (2*Y^(51/100:ℝ))*16 + (2*Y^(-(49/100):ℝ))*(3*Y) := by
           rw [abs_mul,abs_mul,abs_of_pos hqR]; gcongr
         _ ≤ _ := by nlinarith [Real.rpow_pos_of_pos hY (51/100:ℝ)]
  · rw [hrepr']
    calc _ ≤ |(D.q:ℝ)*((D.e:ℝ)*τz)|+|((D.q:ℝ)*α-D.c)*u| := abs_sub ..
         _ ≤ (2*Y^(51/100:ℝ))*((D.e:ℝ)*16) + (2*Y^(-(49/100):ℝ))*(144*D.e*Y) := by
           simp only [abs_mul,abs_of_pos hqR,abs_of_nonneg (Nat.cast_nonneg D.e : 0≤(D.e:ℝ))]; gcongr
         _ = 320*(D.e:ℝ)*Y^(51/100:ℝ) := by
           linear_combination 288*(D.e:ℝ)*hsave
         _ ≤ _ := by gcongr; norm_num

/-- Equation (C.34). Each interval parameter maps injectively to (s,e',x).
For fixed s,e' we record the ceiling of x+(b−e's)α, an integer in [1,16]. -/
theorem total_lengths (T : Finset (ℤ×ℤ)) (D : (ℤ×ℤ) → Slice)
    (a : (ℤ×ℤ) → ℤ) (N : (ℤ×ℤ) → ℕ) (Y α : ℝ) (e : ℕ) (b q c : ℤ)
    (hY : 0<Y) (he : 0<e) (hq : q≠0)
    (hfixed : ∀ t∈T, (D t).s=t.1 ∧ (D t).ξ=t.2 ∧ (D t).b=b ∧ (D t).q=q ∧ (D t).c=c)
    (hs : ∀ t∈T, 1≤t.1 ∧ (t.1:ℝ)≤4*Y/e)
    (hI : ∀ t∈T, ∀ n∈Ico (a t) (a t+N t), 1≤(D t).E n ∧ (D t).E n≤2*(e:ℤ) ∧
      (1/16 : ℝ)≤(D t).X n+((b:ℝ)-(D t).E n*t.1)*α ∧
      (D t).X n+((b:ℝ)-(D t).E n*t.1)*α≤16) :
    (∑ t∈T, (N t:ℝ))≤128*Y := by
  classical
  let Z := T.sigma fun t => Ico (a t) (a t+N t)
  let H := ⌊4*Y/(e:ℝ)⌋
  let A := Icc (1:ℤ) H ×ˢ (Icc (1:ℤ) (2*e) ×ˢ Icc (1:ℤ) 16)
  let f (p : (t : ℤ×ℤ) × ℤ) : ℤ×ℤ×ℤ :=
    (p.1.1,(D p.1).E p.2,(D p.1).X p.2+⌈((b:ℝ)-(D p.1).E p.2*p.1.1)*α⌉)
  have hm : Set.MapsTo f (Z : Set _) (A : Set _) := by
    rintro ⟨t,n⟩ htn
    obtain ⟨ht,hn⟩ := mem_sigma.mp (show Sigma.mk t n ∈ Z from htn)
    obtain ⟨hs₁,hs₂⟩ := hs t ht
    obtain ⟨hE₁,hE₂,hv₁,hv₂⟩ := hI t ht n hn
    have hceil : 1≤⌈(D t).X n+((b:ℝ)-(D t).E n*t.1)*α⌉ := by
      have hp : 0<⌈(D t).X n+((b:ℝ)-(D t).E n*t.1)*α⌉ := Int.ceil_pos.mpr (by linarith)
      omega
    have hceil' : ⌈(D t).X n+((b:ℝ)-(D t).E n*t.1)*α⌉≤16 := Int.ceil_le.mpr (by simpa using hv₂)
    rw [Int.ceil_intCast_add] at hceil hceil'
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hs₁,Int.le_floor.mpr hs₂⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨hE₁,hE₂⟩,mem_Icc.mpr ⟨hceil,hceil'⟩⟩⟩
  have hin : Set.InjOn f (Z : Set _) := by
    rintro ⟨t,n⟩ htn ⟨r,m⟩ hrm hh
    obtain ⟨ht,_⟩ := mem_sigma.mp (show Sigma.mk t n ∈ Z from htn)
    obtain ⟨hr,_⟩ := mem_sigma.mp (show Sigma.mk r m ∈ Z from hrm)
    obtain ⟨hs',hE',hv'⟩ := Prod.mk.inj hh |>.imp_right Prod.mk.inj
    change t.1=r.1 at hs'
    change (D t).E n=(D r).E m at hE'
    change (D t).X n+⌈((b:ℝ)-(D t).E n*t.1)*α⌉=(D r).X m+⌈((b:ℝ)-(D r).E m*r.1)*α⌉ at hv'
    rw [hs',hE'] at hv'
    have hX' := add_right_cancel hv'
    have hx (t) (ht : t∈T) (n) : q*(D t).X n+c*(b-(D t).E n*t.1)=t.2 := by
      obtain ⟨hs,hξ,hb,hq,hc⟩ := hfixed t ht
      simpa [hs,hξ,hb,hq,hc] using (D t).slice_eq n
    have htr : t=r := Prod.ext hs' (by
      have hh := hx t ht n
      rw [hX',hE',hs',hx r hr m] at hh
      exact hh.symm)
    subst r
    have hdq : (D t).dq≠0 := by
      intro hh
      exact hq (by simpa [hh,(hfixed t ht).2.2.2.1] using (D t).hq)
    have hnm : n=m := by simpa [E,hdq] using hE'
    subst m; rfl
  have hc := card_le_card_of_injOn f hm hin
  have hleft : Z.card=∑ t∈T, N t := by simp [Z,Int.card_Ico]
  have hright : A.card=H.toNat*(2*e*16) := by
    have ht : (2*(e:ℤ)).toNat=2*e := by omega
    simp [A,Int.card_Icc,ht]
  rw [hleft,hright] at hc
  have heR : (0:ℝ)<e := by exact_mod_cast he
  have hH : (H.toNat:ℝ)≤4*Y/e := by
    have hh : 0≤H := Int.floor_nonneg.mpr (by positivity)
    have hcast := Int.toNat_of_nonneg hh
    exact (show (H.toNat:ℝ)=(H:ℝ) by exact_mod_cast hcast).le.trans (Int.floor_le _)
  calc (∑ t∈T, (N t:ℝ)) ≤ (H.toNat:ℝ)*(2*e*16) := by exact_mod_cast hc
       _ ≤ (4*Y/e)*(2*e*16) := by gcongr
       _ = _ := by field_simp; ring

/-- Bounding the number of slice labels by their two integer ranges. -/
theorem slice_labels (T : Finset (ℤ×ℤ)) (Y : ℝ) (hY : 1≤Y)
    (hs : ∀ t∈T, 1≤t.1 ∧ (t.1:ℝ)≤4*Y^(1/4:ℝ))
    (hx : ∀ t∈T, |(t.2:ℝ)|≤44*Y^(51/100:ℝ)) : (T.card:ℝ)≤512*Y^(76/100:ℝ) := by
  have hYp := zero_lt_one.trans_le hY
  let a := ⌊4*Y^(1/4:ℝ)⌋
  let b := ⌊44*Y^(51/100:ℝ)⌋
  have ha : 0≤a := Int.floor_nonneg.mpr (by positivity)
  have hb : 0≤b := Int.floor_nonneg.mpr (by positivity)
  have hin : T⊆Icc (1:ℤ) a ×ˢ Icc (-b) b := by
    intro t ht
    obtain ⟨h₀,h₁⟩ := hs t ht
    have hξ := hx t ht
    rw [←Int.cast_abs] at hξ
    have hr := abs_le.mp (Int.le_floor.mpr hξ)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₀,Int.le_floor.mpr h₁⟩,mem_Icc.mpr hr⟩
  have hh := card_le_card hin
  rw [card_product,Int.card_Icc,Int.card_Icc] at hh
  have hcast : (T.card:ℝ)≤(a:ℝ)*(2*b+1) := by
    have hA : ((a+1-1).toNat:ℤ)=a := by omega
    have hB : ((b+1- -b).toNat:ℤ)=2*b+1 := by omega
    have hh' := (show (T.card:ℤ) ≤ ((a+1-1).toNat:ℤ)*((b+1- -b).toNat:ℤ) by exact_mod_cast hh)
    rw [hA,hB] at hh'; exact_mod_cast hh'
  have hsb : 1≤Y^(51/100:ℝ) := Real.one_le_rpow hY (by norm_num)
  have h₁ : (a:ℝ)≤4*Y^(1/4:ℝ) := Int.floor_le _
  have h₂ : 2*(b:ℝ)+1≤89*Y^(51/100:ℝ) := by linarith [Int.floor_le (44*Y^(51/100:ℝ))]
  calc (T.card:ℝ) ≤ (4*Y^(1/4:ℝ))*(89*Y^(51/100:ℝ)) := hcast.trans (mul_le_mul h₁ h₂ (by positivity) (by positivity))
       _ = 356*Y^(76/100:ℝ) := by
         rw [show (4*Y^(1/4:ℝ))*(89*Y^(51/100:ℝ))=356*(Y^(1/4:ℝ)*Y^(51/100:ℝ)) by ring,←Real.rpow_add hYp]; norm_num
       _ ≤ _ := by gcongr; norm_num

/-- From the affine parameter step q/κ, the length of a single admissible
integer interval is at most 1+8Y/q, as in (C.33). -/
theorem interval_length (D : Slice) (a : ℤ) (N : ℕ) (Y : ℝ)
    (hY : 0≤Y) (he : 0<D.e) (hq : 0<D.q) (hk : 0<D.κ) (hks : D.κ≤D.s)
    (hs : (D.s:ℝ)≤4*Y/D.e)
    (hE : ∀ n∈Ico a (a+N), 1≤D.E n ∧ D.E n≤2*(D.e:ℤ)) :
    (N:ℝ)≤1+8*Y/D.q := by
  have hqR : (0:ℝ)<D.q := by exact_mod_cast hq
  have heR : (0:ℝ)<D.e := by exact_mod_cast he
  by_cases hn : N=0
  · subst N; simp; positivity
  have ha := (hE a (mem_Ico.mpr ⟨le_rfl,by omega⟩)).1
  have hb := (hE (a+N-1) (mem_Ico.mpr ⟨by omega,by omega⟩)).2
  have hw : D.dq*((N:ℤ)-1)≤2*D.e := by dsimp [E] at ha hb; linarith
  have hκ' := mul_le_mul_of_nonneg_left hw hk.le
  have hq' : D.q*((N:ℤ)-1)≤2*(D.e:ℤ)*D.s := by
    rw [D.hq]; nlinarith [mul_le_mul_of_nonneg_left hks (show 0≤2*(D.e:ℤ) by positivity)]
  have hreal : (D.q:ℝ)*((N:ℝ)-1)≤2*D.e*D.s := by exact_mod_cast hq'
  apply (sub_le_iff_le_add'.mp ?_ : (N:ℝ)≤1+8*Y/D.q)
  apply (le_div_iff₀ hqR).mpr
  nlinarith [(le_div_iff₀ heR).mp hs]

/-- Estimate (C.38). For each s there is at most one ξ from each exceptional
residue class, because its diameter is less than both moduli. -/
theorem exceptional_count (T : Finset (ℤ×ℤ)) (Y : ℝ) (hY : 1≤Y) (pe p' : ℕ) (cb q : ℤ)
    (N : (ℤ×ℤ) → ℕ) (hq : Y^(49/100:ℝ)≤q)
    (hp : 88*Y^(51/100:ℝ)<pe) (hp' : 88*Y^(51/100:ℝ)<p')
    (hs : ∀ t∈T, 1≤t.1 ∧ (t.1:ℝ)≤4*Y^(1/4:ℝ))
    (hx : ∀ t∈T, |(t.2:ℝ)|≤44*Y^(51/100:ℝ))
    (hexc : ∀ t∈T, (pe:ℤ)∣t.2-cb ∨ (p':ℤ)∣t.2)
    (hN : ∀ t∈T, (N t:ℝ)≤1+8*Y/q) : (∑ t∈T, (N t:ℝ))≤72*Y^(76/100:ℝ) := by
  classical
  let a := ⌊4*Y^(1/4:ℝ)⌋
  let flag (t : ℤ×ℤ) := decide ((pe:ℤ)∣t.2-cb)
  let f (t : ℤ×ℤ) := (t.1,flag t)
  let K := Icc (1:ℤ) a ×ˢ (univ : Finset Bool)
  have hYp := zero_lt_one.trans_le hY
  have hm : Set.MapsTo f (T : Set _) (K : Set _) := fun t ht =>
    mem_product.mpr ⟨mem_Icc.mpr ⟨(hs t ht).1,Int.le_floor.mpr (hs t ht).2⟩,mem_univ _⟩
  have hin : Set.InjOn f (T : Set _) := by
    intro t ht r hr heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    have hdiam : |(t.2:ℝ)-r.2|≤88*Y^(51/100:ℝ) := (abs_sub ..).trans (by linarith [hx t ht,hx r hr])
    have hsame (p : ℕ) (hp₀ : 88*Y^(51/100:ℝ)<p) (hdvd : (p:ℤ)∣t.2-r.2) : t.2=r.2 := by
      exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd (by exact_mod_cast hdiam.trans_lt hp₀))
    apply Prod.ext h₁
    by_cases hex : (pe:ℤ)∣t.2-cb
    · have hr' : (pe:ℤ)∣r.2-cb := by simpa [flag,hex] using h₂.symm
      apply hsame pe hp
      simpa using dvd_sub hex hr'
    · have hr' : ¬(pe:ℤ)∣r.2-cb := by simpa [flag,hex] using h₂.symm
      exact hsame p' hp' (dvd_sub ((hexc t ht).resolve_left hex) ((hexc r hr).resolve_left hr'))
  have hcard : (T.card:ℝ)≤8*Y^(1/4:ℝ) := by
    have hh := card_le_card_of_injOn f hm hin
    have ha : 0≤a := Int.floor_nonneg.mpr (by positivity)
    have heq : K.card=a.toNat*2 := by simp [K,Int.card_Icc]
    rw [heq] at hh
    calc (T.card:ℝ) ≤ (a.toNat:ℝ)*2 := by exact_mod_cast hh
         _ = (a:ℝ)*2 := by rw [show (a.toNat:ℝ)=(a:ℝ) by exact_mod_cast Int.toNat_of_nonneg ha]
         _ ≤ 8*Y^(1/4:ℝ) := by linarith [Int.floor_le (4*Y^(1/4:ℝ))]
  have hqR := (Real.rpow_pos_of_pos hYp _).trans_le hq
  have hpows : Y^(51/100:ℝ)*Y^(49/100:ℝ)=Y := by rw [←Real.rpow_add hYp]; norm_num
  have hrat : 8*Y/q≤8*Y^(51/100:ℝ) := by
    apply (div_le_iff₀ hqR).mpr
    calc 8*Y = (8*Y^(51/100:ℝ))*Y^(49/100:ℝ) := by linear_combination -8*hpows
         _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  have hwidth : 1+8*Y/q≤9*Y^(51/100:ℝ) := by linarith [Real.one_le_rpow hY (by norm_num : 0≤(51/100:ℝ))]
  calc (∑ t∈T, (N t:ℝ)) ≤ ∑ _t∈T, (9*Y^(51/100:ℝ)) := sum_le_sum fun t ht => (hN t ht).trans hwidth
       _ = (T.card:ℝ)*(9*Y^(51/100:ℝ)) := by simp
       _ ≤ (8*Y^(1/4:ℝ))*(9*Y^(51/100:ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
       _ = 72*Y^(76/100:ℝ) := by
         rw [show (8*Y^(1/4:ℝ))*(9*Y^(51/100:ℝ))=72*(Y^(1/4:ℝ)*Y^(51/100:ℝ)) by ring,←Real.rpow_add hYp]
         norm_num

private noncomputable def line (l : ℕ) (m a : ℤ) : Polynomial (ZMod l) :=
  Polynomial.C (m : ZMod l)*Polynomial.X+Polynomial.C (a : ZMod l)

private lemma line_eval (l : ℕ) (m a n : ℤ) :
    (line l m a).eval (n : ZMod l)=((m*n+a : ℤ) : ZMod l) := by simp [line]

private noncomputable def L (D : Slice) (p' : ℕ) (γ₁ γ₃ : ℤ) (l : ℕ) :=
  if l=p' then line l (-γ₃*D.s*D.dq) (γ₁*D.ξ+γ₃*(D.b-D.s*D.E₀))
  else line l D.ds D.X₀

private noncomputable def U (D : Slice) (p' : ℕ) (γ₃ : ℤ) (l : ℕ) :=
  if l=p' then line l (-γ₃*D.q*D.e*D.s*D.dq) (-γ₃*D.q*D.e*D.s*D.E₀)
  else line l (-D.c*D.b'*D.dq) (-D.c*D.b'*D.E₀)

private theorem factor_line (D : Slice) {l p' : ℕ} (hl : l≠p') (hle : l∣D.e)
    (γ₁ γ₃ n j u : ℤ)
    (hdet : j*D.e*(D.b-D.E n*D.s)-u*D.X n=D.E n*(D.b'-D.e*D.s)) :
    (D.L p' γ₁ γ₃ l).eval (n : ZMod l)*(D.V j u : ℤ)=(D.U p' γ₃ l).eval (n : ZMod l) := by
  have he : (D.e : ZMod l)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hle
  have hd := congrArg (Int.castRingHom (ZMod l)) hdet
  simp [he] at hd
  simp only [L,U,hl,ite_false,line_eval]
  push_cast
  simp [V,he]
  simp [E,X] at hd
  linear_combination - (D.c : ZMod l)*hd

private theorem memory_line (D : Slice) (p' : ℕ) (γ₁ γ₂ n j u : ℤ)
    (hb : (D.b' : ZMod p')=0)
    (hmem : (γ₁ : ZMod p')*(j : ℤ)+(γ₂ : ZMod p')*(u : ℤ)=0)
    (hdet : j*D.e*(D.b-D.E n*D.s)-u*D.X n=D.E n*(D.b'-D.e*D.s)) :
    let γ₃ := D.q*D.e*γ₂-D.c*γ₁
    (D.L p' γ₁ γ₃ p').eval (n : ZMod p')*(D.V j u : ℤ)=(D.U p' γ₃ p').eval (n : ZMod p') := by
  dsimp only
  let γ₃ := D.q*D.e*γ₂-D.c*γ₁
  have h32 : D.V j u*(D.b-D.E n*D.s)-D.ξ*u=D.q*D.E n*(D.b'-D.e*D.s) := by
    dsimp [V]
    linear_combination D.q*hdet + u*D.slice_eq n
  have h32' := congrArg (Int.castRingHom (ZMod p')) h32
  simp [hb,E] at h32'
  have hm : (γ₁ : ZMod p')*(D.V j u : ℤ)+(γ₃ : ZMod p')*(u : ℤ)=0 := by
    simp only [γ₃,V,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    linear_combination (D.q : ZMod p')*(D.e : ZMod p')*hmem
  change (D.L p' γ₁ γ₃ p').eval _*_=(D.U p' γ₃ p').eval _
  simp only [L,U,ite_true,eq_self,line_eval]
  push_cast
  linear_combination (γ₃ : ZMod p')*h32' + (D.ξ : ZMod p')*hm

private lemma line_degree_le (l : ℕ) (m a : ℤ) : (line l m a).natDegree≤1 :=
  Polynomial.natDegree_linear_le

private theorem true_pole (D : Slice) {pe p' : ℕ} [Fact pe.Prime] (hpp : pe≠p') (γ₁ γ₃ : ℤ)
    (hcs : (D.c*D.s : ZMod pe)≠0) (hcb : (D.c*D.b' : ZMod pe)≠0)
    (hξ : (D.ξ-D.c*D.b : ZMod pe)≠0) :
    (D.L p' γ₁ γ₃ pe).natDegree=1 ∧
      ∃ z : ZMod pe, (D.L p' γ₁ γ₃ pe).eval z=0 ∧ (D.U p' γ₃ pe).eval z≠0 := by
  have hcs' := congrArg (Int.castRingHom (ZMod pe)) D.hcs
  simp at hcs'
  have hds : (D.ds : ZMod pe)≠0 := by intro hz; rw [hz,mul_zero] at hcs'; exact hcs hcs'
  have hdet : (D.κ : ZMod pe)*(D.dq*D.X₀-D.ds*D.E₀)=D.ξ-D.c*D.b := by
    have hh : D.κ*(D.dq*D.X₀-D.ds*D.E₀)=D.ξ-D.c*D.b := by
      linear_combination D.hbase-D.X₀*D.hq+D.E₀*D.hcs
    exact_mod_cast congrArg (Int.castRingHom (ZMod pe)) hh
  simp only [L,U,hpp,ite_false,line]
  refine ⟨Polynomial.natDegree_linear hds,-(D.X₀ : ZMod pe)/D.ds,?_,?_⟩
  · simp; field_simp; ring
  · intro hz
    simp at hz
    have hlin : (D.ds : ZMod pe)*(-(D.X₀ : ZMod pe)/D.ds)+D.X₀=0 := by field_simp; ring
    have hE : (D.dq : ZMod pe)*(-(D.X₀ : ZMod pe)/D.ds)+D.E₀=0 := by
      apply (mul_eq_zero.mp (show (D.c*D.b' : ZMod pe)*_ = 0 by linear_combination -hz)).resolve_left hcb
    apply hξ
    linear_combination -hdet + (D.κ : ZMod pe)*(D.dq : ZMod pe)*hlin - (D.κ : ZMod pe)*(D.ds : ZMod pe)*hE

private theorem memory_nonzero (D : Slice) {p' : ℕ} [Fact p'.Prime] (γ₁ γ₂ : ℤ)
    (hγ : (γ₁ : ZMod p')≠0 ∨ (γ₂ : ZMod p')≠0)
    (hprod : (D.q*D.e*D.s : ZMod p')≠0) (hξ : (D.ξ : ZMod p')≠0) :
    let γ₃ := D.q*D.e*γ₂-D.c*γ₁
    D.L p' γ₁ γ₃ p'≠0 ∨ D.U p' γ₃ p'≠0 := by
  intro γ₃
  have hq : (D.q : ZMod p')≠0 := by intro hh; simp [hh] at hprod
  have hqe : (D.q*D.e : ZMod p')≠0 := fun hh => hprod (by rw [hh,zero_mul])
  have hdq : (D.dq : ZMod p')≠0 := by
    intro hh
    have heq := congrArg (Int.castRingHom (ZMod p')) D.hq
    simp [hh] at heq; exact hq heq
  by_cases h₃ : (γ₃ : ZMod p')=0
  · left
    have h₁ : (γ₁ : ZMod p')≠0 := by
      intro hh
      have h₂ := hγ.resolve_left (not_ne_iff.mpr hh)
      apply (mul_ne_zero hqe h₂)
      simpa [γ₃,hh] using h₃
    intro hz
    have hval := congrArg (Polynomial.eval (0 : ZMod p')) hz
    simp [L,line,h₃,h₁,hξ] at hval
  · right
    have hlead : ((-γ₃*D.q*D.e*D.s*D.dq : ℤ) : ZMod p')≠0 := by
      push_cast
      convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h₃ hprod) hdq) using 1; ring
    have hdeg : (D.U p' γ₃ p').natDegree=1 := by
      simpa [U,line] using Polynomial.natDegree_linear (b:=((-γ₃*D.q*D.e*D.s*D.E₀ : ℤ) : ZMod p')) hlead
    intro hz
    simp [hz] at hdeg

/-- The nonexceptional slices in C.7. The memory-line relation at p' and the
integer determinant identity (C.19) give the entire system of modular curves
in Lemma C.5. The two exclusions on ξ are exactly those from (C.36)–(C.38). -/
theorem good_slice_rectangle (ε : ℝ) (hε : 0<ε) : ∃ C : ℝ, 0<C ∧ ∃ Q₀ : ℕ,
    ∀ (D : Slice) (pe p' : ℕ) [Fact pe.Prime] [Fact p'.Prime],
    ∀ (γ₁ γ₂ : ℤ) (S : Finset ℤ) (j u : ℤ → ℤ),
    0<D.e → Squarefree D.e → pe∣D.e → ¬p'∣D.e → Q₀≤D.e*p' →
    2*((D.e*p' : ℕ) : ℝ)^(1/250 : ℝ) < pe →
    (D.c*D.s : ZMod pe)≠0 → (D.c*D.b' : ZMod pe)≠0 → (D.ξ-D.c*D.b : ZMod pe)≠0 →
    (D.q*D.e*D.s : ZMod p')≠0 → (D.ξ : ZMod p')≠0 → (D.b' : ZMod p')=0 →
    ((γ₁ : ZMod p')≠0 ∨ (γ₂ : ZMod p')≠0) →
    (∀ n∈S, (γ₁ : ZMod p')*(j n : ℤ)+(γ₂ : ZMod p')*(u n : ℤ)=0) →
    (∀ n∈S, IsCoprime (D.X n) (D.e : ℤ)) →
    (∀ n∈S, j n*D.e*(D.b-D.E n*D.s)-u n*D.X n=D.E n*(D.b'-D.e*D.s)) →
    (∀ n∈S, ∀ m∈S, |(n : ℝ)-m| ≤ ((D.e*p' : ℕ) : ℝ)^(1/250 : ℝ)) →
    (∀ n∈S, ∀ m∈S, |(D.V (j n) (u n) : ℝ)-D.V (j m) (u m)| ≤ ((D.e*p' : ℕ) : ℝ)^(87/100 : ℝ)) →
    (S.card : ℝ) ≤ C*((D.e*p' : ℕ) : ℝ)^ε := by
  classical
  obtain ⟨C,hC,Q₀,hcount⟩ := short_rectangle_count ε hε
  refine ⟨C,hC,Q₀,?_⟩
  intro D pe p' _ _ γ₁ γ₂ S j u he hsq hpe he' hQ hsize hcs hcb hξ hprod hξ' hb hγ hmem hprim hdet hn hy
  have hp' : p'.Prime := Fact.out
  have hpe' : pe.Prime := Fact.out
  have hQnz : D.e*p' ≠ 0 := mul_ne_zero he.ne' hp'.ne_zero
  have hQsq : Squarefree (D.e*p') := (Nat.squarefree_mul (hp'.coprime_iff_not_dvd.mpr he').symm).mpr
    ⟨hsq,hp'.squarefree⟩
  let γ₃ := D.q*D.e*γ₂-D.c*γ₁
  by_cases hS : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hS]; positivity
  obtain ⟨n₀,hn₀⟩ := hS
  have hpp : pe≠p' := by rintro rfl; contradiction
  have hpep : pe∈(D.e*p').primeFactors := Nat.mem_primeFactors.mpr ⟨hpe',dvd_mul_of_dvd_left hpe _,hQnz⟩
  have hpo := D.true_pole hpp γ₁ γ₃ hcs hcb hξ
  apply hcount _ hQ hQsq S (fun n => D.V (j n) (u n)) hn hy (D.L p' γ₁ γ₃) (D.U p' γ₃) _
    ⟨pe,hpep,hsize,hpo⟩
  intro l hl
  let _ : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
  by_cases hl' : l=p'
  · subst l
    refine ⟨by simp [L,line_degree_le], by simp [U,line_degree_le],
      D.memory_nonzero γ₁ γ₂ hγ hprod hξ',?_⟩
    exact fun n hnt => D.memory_line p' γ₁ γ₂ n _ _ hb (hmem n hnt) (hdet n hnt)
  · have hld : l∣D.e := by
      obtain h | h := (Nat.prime_of_mem_primeFactors hl).dvd_mul.mp (Nat.dvd_of_mem_primeFactors hl)
      · exact h
      · exact (hl' ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hl) hp').mp h)).elim
    have hX : (D.X n₀ : ZMod l)≠0 := by
      intro hz
      have he0 := (ZMod.natCast_eq_zero_iff ..).mpr hld
      obtain ⟨t,t',ht⟩ := hprim n₀ hn₀
      have hh := congrArg (Int.castRingHom (ZMod l)) ht
      simp [hz,he0] at hh
    refine ⟨by simp [L,hl',line_degree_le],by simp [U,hl',line_degree_le],Or.inl ?_,
      fun n hnt => D.factor_line hl' hld γ₁ γ₃ n _ _ (hdet n hnt)⟩
    intro hz
    have hh := congrArg (Polynomial.eval (n₀ : ZMod l)) hz
    apply hX
    simpa [L,hl',line_eval,X,add_comm] using hh

/-- Summing the short rectangles in one interval in C.7. The block width is
the first integer strictly greater than the permitted real diameter. -/
private theorem interval_cover (S : Finset ℤ) (a : ℤ) (N : ℕ) {R H : ℝ} (hR : 0<R)
    (hH : 0≤H) (hI : ∀ n∈S, a≤n ∧ n<a+N)
    (hbox : ∀ T⊆S, (∀ n∈T, ∀ m∈T, |(n : ℝ)-m| ≤ R) → (T.card : ℝ)≤H) :
    (S.card : ℝ) ≤ H*(1+(N : ℝ)/R) := by
  classical
  let B := ⌊R⌋₊+1
  let t (n : ℤ) := (n-a).toNat
  let block (n : ℤ) := t n / B
  have hB : 0<B := Nat.succ_pos _
  have hB' : R ≤ (B : ℝ) := by simpa [B] using (Nat.lt_floor_add_one R).le
  have ht n (hn : n∈S) : (t n : ℤ)=n-a := Int.toNat_of_nonneg (by have := (hI n hn).1; omega)
  have hmaps : ∀ n∈S, block n ∈ range (N/B+1) := by
    intro n hn
    have ht' : t n ≤ N := by have := ht n hn; have hh := (hI n hn).2; omega
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht'))
  have hblocks k : ((S.filter fun n => block n=k).card : ℝ)≤H := by
    apply hbox _ (filter_subset ..)
    intro n hn m hm
    obtain ⟨hnS,hnk⟩:=mem_filter.mp hn
    obtain ⟨hmS,hmk⟩:=mem_filter.mp hm
    have htn := ht n hnS
    have htm := ht m hmS
    have hnm := Nat.mod_add_div (t n) B
    have hmm := Nat.mod_add_div (t m) B
    change t n / B=k at hnk
    change t m / B=k at hmk
    rw [hnk] at hnm
    rw [hmk] at hmm
    have hrn := Nat.mod_lt (t n) hB
    have hrm := Nat.mod_lt (t m) hB
    have hdist : |n-m| ≤ (⌊R⌋₊ : ℤ) := by rw [abs_le]; dsimp [B] at *; omega
    apply le_trans _ (Nat.floor_le hR.le)
    exact_mod_cast hdist
  have hN : (↑(N/B) : ℝ) ≤ (N : ℝ)/R := by
    apply (le_div_iff₀ hR).mpr
    exact (mul_le_mul_of_nonneg_left hB' (Nat.cast_nonneg _)).trans (by exact_mod_cast Nat.div_mul_le_self N B)
  have hc := card_eq_sum_card_fiberwise hmaps
  calc (S.card : ℝ) = ∑ k ∈ range (N/B+1), ((S.filter fun n => block n=k).card : ℝ) := by exact_mod_cast hc
       _ ≤ ∑ _k ∈ range (N/B+1), H := sum_le_sum fun k _ => hblocks k
       _ = H*(1+(↑(N/B) : ℝ)) := by simp; ring
       _ ≤ H*(1+(N : ℝ)/R) := by gcongr

/-- Geometry and arithmetic of one pair (s, ξ), prior to subdivision in C.7.
The height field is exactly the second inequality of (C.31).
Indexing the triples by n records the injectivity following (C.33). -/
structure PositionedSlice (e pe p' : ℕ) (Y : ℝ) where
  D : Slice
  he : D.e=e
  (γ₁ γ₂ : ℤ)
  (S : Finset ℤ)
  (j u : ℤ → ℤ)
  (a : ℤ)
  (N : ℕ)
  in_interval : ∀ n∈S, a≤n ∧ n<a+N
  hcs : (D.c*D.s : ZMod pe)≠0
  hcb : (D.c*D.b' : ZMod pe)≠0
  hprod : (D.q*D.e*D.s : ZMod p')≠0
  hb : (D.b' : ZMod p')=0
  hgamma : (γ₁ : ZMod p')≠0 ∨ (γ₂ : ZMod p')≠0
  hline : ∀ n∈S, (γ₁ : ZMod p')*(j n : ℤ)+(γ₂ : ZMod p')*(u n : ℤ)=0
  hprim : ∀ n∈S, IsCoprime (D.X n) (D.e : ℤ)
  hdet : ∀ n∈S, j n*D.e*(D.b-D.E n*D.s)-u n*D.X n = D.E n*(D.b'-D.e*D.s)
  hheight : ∀ n∈S, |(D.V (j n) (u n) : ℝ)| ≤ 370*e*Y^(51/100 : ℝ)

/-- In a regular slice the two exceptional residue classes are absent. -/
structure RegularSlice (e pe p' : ℕ) (Y : ℝ) extends PositionedSlice e pe p' Y where
  hxip : (D.ξ-D.c*D.b : ZMod pe)≠0
  hxi : (D.ξ : ZMod p')≠0

/-- Explicit modulus and height conditions for the C.7 application. -/
private theorem slice_scales (Q₀ : ℕ) : ∃ Y₀ : ℝ, ∀ Y≥Y₀, 1≤Y ∧
    ∀ e pe p' : ℕ, Y^(3/4 : ℝ)≤e → Y^(3/4 : ℝ)≤pe → Y^(3/4 : ℝ)≤p' →
      (e : ℝ)≤4*Y → (p' : ℝ)≤4*Y →
      Q₀≤e*p' ∧ 2*((e*p' : ℕ) : ℝ)^(1/250 : ℝ)<pe ∧
      740*e*Y^(51/100 : ℝ)≤((e*p' : ℕ) : ℝ)^(87/100 : ℝ) ∧
      Y^(3/2 : ℝ)≤((e*p' : ℕ) : ℝ) ∧ ((e*p' : ℕ) : ℝ)≤16*Y^2 := by
  have hA := (Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : 0<(1/80:ℝ))))
    (740*(4:ℝ)^(13/100:ℝ))
  have hB := (Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : 0<(371/500:ℝ))))
    (1+2*(16:ℝ)^(1/250:ℝ))
  obtain ⟨A,hA⟩ := hA
  obtain ⟨B,hB⟩ := hB
  refine ⟨max (max A B) (max 1 Q₀),fun Y hY => ?_⟩
  have h1 : 1≤Y := (le_max_left ..).trans ((le_max_right ..).trans hY)
  have hQ₀ : (Q₀ : ℝ)≤Y := (le_max_right ..).trans ((le_max_right ..).trans hY)
  have hA' := hA Y ((le_max_left ..).trans ((le_max_left ..).trans hY))
  have hB' := hB Y ((le_max_right ..).trans ((le_max_left ..).trans hY))
  have hYpos : 0<Y := by linarith
  refine ⟨h1,fun e pe p' he hp hp' heu hp'u => ?_⟩
  let Q := e*p'
  have hlow : Y^(3/2 : ℝ)≤(Q : ℝ) := by
    calc Y^(3/2 : ℝ) = Y^(3/4 : ℝ)*Y^(3/4 : ℝ) := by rw [←Real.rpow_add hYpos]; norm_num
         _ ≤ (e:ℝ)*p' := mul_le_mul he hp' (by positivity) (by positivity)
         _ = _ := by simp [Q]
  have hupp : (Q : ℝ)≤16*Y^2 := by
    calc (Q : ℝ) = (e:ℝ)*p' := by simp [Q]
         _ ≤ (4*Y)*(4*Y) := mul_le_mul heu hp'u (by positivity) (by positivity)
         _ = _ := by ring
  have hyQ : Y≤(Q : ℝ) := by
    calc Y = Y^(1 : ℝ) := (Real.rpow_one _).symm
         _ ≤ Y^(3/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
         _ ≤ _ := hlow
  refine ⟨by exact_mod_cast hQ₀.trans hyQ,?_,?_,hlow,hupp⟩
  · have hQr := Real.rpow_le_rpow (Nat.cast_nonneg Q) hupp (by norm_num : 0≤(1/250:ℝ))
    rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul hYpos.le] at hQr
    have hB'' : 2*(16:ℝ)^(1/250:ℝ)< Y^(371/500:ℝ) := by linarith
    calc 2*(Q:ℝ)^(1/250:ℝ) ≤ 2*(16^(1/250:ℝ)*Y^((2:ℕ)*(1/250:ℝ))) := by gcongr
         _ < Y^(371/500:ℝ)*Y^((2:ℕ)*(1/250:ℝ)) := by
           rw [←mul_assoc]; exact mul_lt_mul_of_pos_right hB'' (by positivity)
         _ = Y^(3/4:ℝ) := by rw [←Real.rpow_add hYpos]; norm_num
         _ ≤ _ := hp
  · have hEpos : 0<(e:ℝ) := (Real.rpow_pos_of_pos hYpos _).trans_le he
    have he13 := Real.rpow_le_rpow hEpos.le heu (by norm_num : 0≤(13/100:ℝ))
    rw [Real.mul_rpow (by norm_num) hYpos.le] at he13
    have hp87 := Real.rpow_le_rpow (by positivity) hp' (by norm_num : 0≤(87/100:ℝ))
    rw [←Real.rpow_mul hYpos.le] at hp87
    have hsave : 740*(e:ℝ)^(13/100:ℝ)*Y^(51/100:ℝ) ≤ (p':ℝ)^(87/100:ℝ) := by
      calc 740*(e:ℝ)^(13/100:ℝ)*Y^(51/100:ℝ) ≤ 740*(4^(13/100:ℝ)*Y^(13/100:ℝ))*Y^(51/100:ℝ) := by gcongr
           _ = (740*(4:ℝ)^(13/100:ℝ))*(Y^(13/100:ℝ)*Y^(51/100:ℝ)) := by ring
           _ ≤ Y^(1/80:ℝ)*(Y^(13/100:ℝ)*Y^(51/100:ℝ)) := by gcongr
           _ = Y^((3/4:ℝ)*(87/100:ℝ)) := by rw [←Real.rpow_add hYpos,←Real.rpow_add hYpos]; norm_num
           _ ≤ _ := hp87
    calc 740*(e:ℝ)*Y^(51/100:ℝ) =
          (e:ℝ)^(87/100:ℝ)*(740*(e:ℝ)^(13/100:ℝ)*Y^(51/100:ℝ)) := by
            rw [show (e:ℝ)^(87/100:ℝ)*(740*(e:ℝ)^(13/100:ℝ)*Y^(51/100:ℝ)) =
                740*((e:ℝ)^(87/100:ℝ)*(e:ℝ)^(13/100:ℝ))*Y^(51/100:ℝ) by ring,←Real.rpow_add hEpos]
            norm_num
         _ ≤ (e:ℝ)^(87/100:ℝ)*(p':ℝ)^(87/100:ℝ) := by gcongr
         _ = _ := by rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

/-- The nonexceptional contribution to C.4 in the case where the largest
interval changes. Summing the actual modular rectangles costs at most
O(Y^(1−1/200)) points, using the slice-number and total-length estimates (C.34). -/
theorem regular_slices_count {ι : Type*} : ∃ K : ℝ, 0<K ∧ ∃ Y₀ : ℝ, ∀ Y≥Y₀,
    ∀ (e pe p' : ℕ) [Fact pe.Prime] [Fact p'.Prime], 0<e → Squarefree e → pe∣e → ¬p'∣e →
    Y^(3/4 : ℝ)≤e → Y^(3/4 : ℝ)≤pe → Y^(3/4 : ℝ)≤p' → (e : ℝ)≤4*Y → (p' : ℝ)≤4*Y →
    ∀ (T : Finset ι) (F : ι → RegularSlice e pe p' Y),
      (T.card : ℝ)≤512*Y^(76/100 : ℝ) → (∑ i∈T, ((F i).N : ℝ))≤128*Y →
      (∑ i∈T, ((F i).S.card : ℝ))≤K*Y^(1-1/200 : ℝ) := by
  classical
  obtain ⟨C,hC,Q₀,hrect⟩ := good_slice_rectangle (1/4000) (by norm_num)
  obtain ⟨Y₀,hsc⟩ := slice_scales Q₀
  refine ⟨1280*C,by positivity,Y₀,?_⟩
  intro Y hY e pe p' _ _ he hsq hpe he' heL hpL hp'L heu hp'u T F hT hN
  obtain ⟨h1,hsc⟩ := hsc Y hY
  have hYp : 0<Y := by linarith
  obtain ⟨hQ,hpR,hheight,hlow,hupp⟩ := hsc e pe p' heL hpL hp'L heu hp'u
  let Q := e*p'
  let H := C*(Q:ℝ)^(1/4000:ℝ)
  let R := (Q:ℝ)^(1/250:ℝ)
  have hQp : 0<(Q:ℝ) := (Real.rpow_pos_of_pos hYp _).trans_le hlow
  have hR : 0<R := Real.rpow_pos_of_pos hQp _
  have hH : 0≤H := mul_nonneg hC.le (Real.rpow_nonneg hQp.le _)
  have hslice i : ((F i).S.card : ℝ)≤H*(1+((F i).N:ℝ)/R) := by
    let f := F i
    apply interval_cover f.S f.a f.N hR hH f.in_interval
    intro S hS hn
    have h := hrect f.D pe p' f.γ₁ f.γ₂ S f.j f.u (f.he.symm ▸ he) (f.he.symm ▸ hsq)
      (f.he.symm ▸ hpe) (f.he.symm ▸ he') (f.he.symm ▸ hQ) (f.he.symm ▸ hpR)
      f.hcs f.hcb f.hxip f.hprod f.hxi f.hb f.hgamma (fun n hn => f.hline _ (hS hn))
      (fun n hn => f.hprim _ (hS hn)) (fun n hn => f.hdet _ (hS hn)) (f.he.symm ▸ hn)
    rw [f.he] at h
    apply h
    intro n hn m hm
    have ha := f.hheight n (hS hn)
    have hb := f.hheight m (hS hm)
    exact (abs_sub ..).trans ((add_le_add ha hb).trans ((by ring : 370*(e:ℝ)*Y^(51/100:ℝ)+370*e*Y^(51/100:ℝ)
      =740*e*Y^(51/100:ℝ)) ▸ hheight))
  have hsum : (∑ i∈T, ((F i).S.card : ℝ))≤H*((T.card:ℝ)+(∑ i∈T, ((F i).N:ℝ))/R) := by
    refine (sum_le_sum fun i _ => hslice i).trans_eq ?_
    simp [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_div]
  have h16 : (16 : ℝ)^(1/4000:ℝ) ≤ 2 := by
    rw [show (16 : ℝ)=(2:ℝ)^4 by norm_num,←Real.rpow_natCast_mul (by norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : ((4:ℕ):ℝ)*(1/4000)≤1)).trans_eq (by simp)
  have hH' : H≤2*C*Y^(1/2000:ℝ) := by
    have hr := Real.rpow_le_rpow hQp.le hupp (by norm_num : 0≤(1/4000:ℝ))
    rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul hYp.le] at hr
    have heq : ((2:ℕ):ℝ)*(1/4000)=1/2000 := by norm_num
    rw [heq] at hr
    calc H ≤ C*((16:ℝ)^(1/4000:ℝ)*Y^(1/2000:ℝ)) := mul_le_mul_of_nonneg_left hr hC.le
         _ ≤ C*(2*Y^(1/2000:ℝ)) := by gcongr
         _ = _ := by ring
  have hR' : Y^(3/500:ℝ)≤R := by
    have hr := Real.rpow_le_rpow (by positivity) hlow (by norm_num : 0≤(1/250:ℝ))
    rwa [←Real.rpow_mul hYp.le,show (3/2:ℝ)*(1/250)=3/500 by norm_num] at hr
  have hN' : (∑ i∈T, ((F i).N:ℝ))/R ≤ (128*Y)/Y^(3/500:ℝ) :=
    div_le_div₀ (by positivity) hN (by positivity) hR'
  have hsum' := hsum.trans (mul_le_mul hH' (add_le_add hT hN') (by positivity) (by positivity))
  have hpow₁ : Y^(1/2000:ℝ)*Y^(76/100:ℝ)≤Y^(1-1/200:ℝ) := by
    rw [←Real.rpow_add hYp]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hpow₂ : (Y^(1/2000:ℝ)*Y)/Y^(3/500:ℝ)≤Y^(1-1/200:ℝ) := by
    rw [←Real.rpow_add_one hYp.ne',←Real.rpow_sub hYp]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  calc (∑ i∈T, ((F i).S.card : ℝ)) ≤ (2*C*Y^(1/2000:ℝ))*(512*Y^(76/100:ℝ)+128*Y/Y^(3/500:ℝ)) := hsum'
       _ = 1024*C*(Y^(1/2000:ℝ)*Y^(76/100:ℝ))+256*C*((Y^(1/2000:ℝ)*Y)/Y^(3/500:ℝ)) := by ring
       _ ≤ 1024*C*Y^(1-1/200:ℝ)+256*C*Y^(1-1/200:ℝ) := by gcongr
       _ = _ := by ring

/-- The changed-largest-interval branch of C.4 in the integer coordinates of
C.7. This combines both residue classes and the regular rectangles, proving
the full power saving for the triples before the multiplicity (C.23). -/
theorem changed_interval_triples : ∃ K : ℝ, 0<K ∧ ∃ Y₀ : ℝ, ∀ Y≥Y₀,
    ∀ (e pe p' : ℕ) [Fact pe.Prime] [Fact p'.Prime], 0<e → Squarefree e → pe∣e → ¬p'∣e →
    Y^(3/4:ℝ)≤e → Y^(3/4:ℝ)≤pe → Y^(3/4:ℝ)≤p' → (e:ℝ)≤4*Y → (p':ℝ)≤4*Y →
    ∀ (T : Finset (ℤ×ℤ)) (F : (ℤ×ℤ) → PositionedSlice e pe p' Y) (α : ℝ) (b q c : ℤ),
      Y^(49/100:ℝ)≤q →
      (∀ t∈T, (F t).D.s=t.1 ∧ (F t).D.ξ=t.2 ∧ (F t).D.b=b ∧ (F t).D.q=q ∧ (F t).D.c=c) →
      (∀ t∈T, 1≤t.1 ∧ (t.1:ℝ)≤4*Y/e ∧ |(t.2:ℝ)|≤44*Y^(51/100:ℝ) ∧ 0<(F t).D.κ ∧ (F t).D.κ≤t.1) →
      (∀ t∈T, ∀ n∈Ico (F t).a ((F t).a+(F t).N), 1≤(F t).D.E n ∧ (F t).D.E n≤2*(e:ℤ) ∧
        (1/16:ℝ)≤(F t).D.X n+((b:ℝ)-(F t).D.E n*t.1)*α ∧ (F t).D.X n+((b:ℝ)-(F t).D.E n*t.1)*α≤16) →
      (∑ t∈T, ((F t).S.card : ℝ)) ≤ K*Y^(1-1/200:ℝ) := by
  classical
  obtain ⟨K,hK,Y₀,hreg⟩ := regular_slices_count (ι:=ℤ×ℤ)
  obtain ⟨B,hB⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : 0<(24/100:ℝ))) 89
  refine ⟨K+72,by positivity,max Y₀ (max B 1),?_⟩
  intro Y hY e pe p' _ _ he hsq hpe he' heL hpL hp'L heu hp'u T F α b q c hq hfixed hparam hI
  have h1 : 1≤Y := (le_max_right ..).trans ((le_max_right ..).trans hY)
  have hYp := zero_lt_one.trans_le h1
  have hqR := (Real.rpow_pos_of_pos hYp _).trans_le hq
  have hqZ : 0<q := by exact_mod_cast hqR
  have heR : (0:ℝ)<e := by exact_mod_cast he
  have hsave : 88*Y^(51/100:ℝ)<Y^(3/4:ℝ) := by
    have hlarge := hB Y ((le_max_left ..).trans ((le_max_right ..).trans hY))
    calc 88*Y^(51/100:ℝ) < Y^(24/100:ℝ)*Y^(51/100:ℝ) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
         _ = _ := by rw [←Real.rpow_add hYp]; norm_num
  have hs₂ : 4*Y/e≤4*Y^(1/4:ℝ) := by
    apply (div_le_iff₀ heR).mpr
    calc 4*Y = 4*(Y^(1/4:ℝ)*Y^(3/4:ℝ)) := by rw [←Real.rpow_add hYp]; norm_num
         _ ≤ 4*(Y^(1/4:ℝ)*e) := by gcongr
         _ = _ := by ring
  let exc (t : ℤ×ℤ) := (pe:ℤ)∣t.2-c*b ∨ (p':ℤ)∣t.2
  let G := T.filter fun t => ¬exc t
  let A := T.filter exc
  have hsbound t (ht : t∈T) : 1≤t.1 ∧ (t.1:ℝ)≤4*Y^(1/4:ℝ) := ⟨(hparam t ht).1,(hparam t ht).2.1.trans hs₂⟩
  have hxbound t (ht : t∈T) := (hparam t ht).2.2.1
  have hA : (∑ t∈A, ((F t).S.card:ℝ)) ≤ 72*Y^(76/100:ℝ) := by
    apply exceptional_count A Y h1 pe p' (c*b) q _ hq (hsave.trans_le hpL) (hsave.trans_le hp'L)
      (fun t ht => hsbound _ (mem_filter.mp ht).1) (fun t ht => hxbound _ (mem_filter.mp ht).1)
      (fun t ht => (mem_filter.mp ht).2)
    intro t ht
    have ht' := (mem_filter.mp ht).1
    obtain ⟨hs,_,_,hqd,_⟩ := hfixed t ht'
    have hκ := (hparam t ht').2.2.2
    let f := F t
    have hc : (f.S.card:ℝ)≤f.N := by
      have hsub : f.S ⊆ Ico f.a (f.a+f.N) := fun n hn => mem_Ico.mpr (f.in_interval n hn)
      exact_mod_cast (show f.S.card≤f.N by simpa [Int.card_Ico] using card_le_card hsub)
    apply hc.trans
    have hl := interval_length f.D f.a f.N Y hYp.le (f.he.symm ▸ he) (hqd ▸ hqZ) hκ.1
      (hs ▸ hκ.2) (by rw [f.he,hs]; exact (hparam t ht').2.1)
      (fun n hn => ⟨(hI t ht' n hn).1,(by rw [f.he]; exact (hI t ht' n hn).2.1)⟩)
    simpa only [f,hqd] using hl
  have hG : (∑ t∈G, ((F t).S.card:ℝ)) ≤ K*Y^(1-1/200:ℝ) := by
    by_cases hg : G.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hg]; positivity
    obtain ⟨t₀,ht₀⟩ := hg
    have liftSlice t (ht : t∈G) : ∃ f : RegularSlice e pe p' Y, f.toPositionedSlice=F t := by
      obtain ⟨ht,hn⟩ := mem_filter.mp ht
      obtain ⟨_,hξ,hb,_,hc⟩ := hfixed t ht
      obtain ⟨hne,hne'⟩ := not_or.mp hn
      refine ⟨⟨F t,?_,?_⟩,rfl⟩
      · rw [hξ,hc,hb,←Int.cast_mul,←Int.cast_sub]
        exact fun hz => hne ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz)
      · rw [hξ]; exact fun hz => hne' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz)
    let R t := if h : t∈G then (liftSlice t h).choose else (liftSlice t₀ ht₀).choose
    have hRF t (ht : t∈G) : (R t).toPositionedSlice=F t := by simpa [R,ht] using (liftSlice t ht).choose_spec
    have hs := hreg Y ((le_max_left ..).trans hY) e pe p' he hsq hpe he' heL hpL hp'L heu hp'u G R
    have hcount := slice_labels G Y h1 (fun t ht => hsbound _ (mem_filter.mp ht).1) (fun t ht => hxbound _ (mem_filter.mp ht).1)
    have hlen := total_lengths G (fun t => (F t).D) (fun t => (F t).a) (fun t => (F t).N) Y α e b q c hYp he hqZ.ne'
      (fun t ht => hfixed t (mem_filter.mp ht).1)
      (fun t ht => ⟨(hparam t (mem_filter.mp ht).1).1,(hparam t (mem_filter.mp ht).1).2.1⟩)
      (fun t ht => hI t (mem_filter.mp ht).1)
    have hlen' : (∑ t∈G, ((R t).N:ℝ))≤128*Y := by
      exact (sum_congr rfl fun t ht => congrArg (fun f : PositionedSlice e pe p' Y => (f.N:ℝ)) (hRF t ht)).le.trans hlen
    have hdone := hs hcount hlen'
    apply le_trans _ hdone
    exact (sum_congr rfl fun t ht => congrArg (fun f : PositionedSlice e pe p' Y => (f.S.card:ℝ)) (hRF t ht).symm).le
  have hsum : (∑ t∈A,((F t).S.card:ℝ))+(∑ t∈G,((F t).S.card:ℝ))=∑ t∈T, ((F t).S.card:ℝ) :=
    sum_filter_add_sum_filter_not ..
  have hpow := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (76/100:ℝ)≤1-1/200)
  rw [←hsum]; linarith

end Slice
end GoldbachRectangle
