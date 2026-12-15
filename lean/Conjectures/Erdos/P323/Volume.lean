import Mathlib
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
-- Sat
section
open Module Matrix
open scoped Classical
noncomputable section

namespace JSP269.Vertical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def minor {R : Type} [CommRing R] (M : Matrix I J R) (e : I → J) : R :=
  (M.submatrix id e).det

theorem full_minor {L : Type} [Field L] (M : Matrix I J L)
    (h : ∀ c : I → L, c ᵥ* M = 0 → c = 0) :
    ∃ e : I → J, minor M e ≠ 0 := by
  have hinj : Function.Injective ⇑M.vecMulLinear :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  have hs : Submodule.span L (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← M.rank_eq_finrank_span_cols, ← M.rank_transpose, Matrix.rank,
       Matrix.mulVecLin_transpose]
    exact LinearMap.finrank_range_of_inj hinj
  obtain ⟨κ,t,ht,he,hl⟩ := exists_linearIndependent' L M.col
  let : Finite κ := Finite.of_injective t ht
  let : Fintype κ := Fintype.ofFinite _
  let b := Basis.mk hl (he.trans hs).ge
  let i : I ≃ κ := Fintype.equivOfCardEq (by
    simpa using (Module.finrank_eq_card_basis b))
  refine ⟨t ∘ i, ?_⟩
  change (M.submatrix id (t ∘ i)).det ≠ 0
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact hl.comp i i.injective

omit [Fintype J] in
theorem minor_int_map (L : Type) [CommRing L] (V : Matrix I J ℤ) (e : I → J) :
    ((minor V e : ℤ) : L) = minor (V.map (Int.castRingHom L)) e :=
  (Int.castRingHom L).map_det (V.submatrix id e)

omit [Fintype J] in
theorem minor_mul {R : Type} [CommRing R] (A : Matrix I I R) (V : Matrix I J R)
    (e : I → J) : minor (A * V) e = A.det * minor V e := by
  unfold minor
  rw [Matrix.submatrix_mul A V id id e Function.bijective_id,
    Matrix.submatrix_id_id,Matrix.det_mul]

omit [Fintype J] in
theorem minor_replace (V : Matrix I J ℤ) (e : I → J) (i : I) (c : I → ℤ)
    (v : J → ℤ) (p : ℕ) (hv : c ᵥ* V = (p : ℤ) • v) :
    (p : ℤ) * minor (V.updateRow i v) e = c i * minor V e := by
  have he (w : J → ℤ) : (V.updateRow i w).submatrix id e =
      (V.submatrix id e).updateRow i (w ∘ e) := by
    ext; simp [Matrix.updateRow_apply]
  have h : ((p : ℤ) • v) ∘ e = ∑ k, c k • V.submatrix id e k := by
    rw [← hv,Matrix.vecMul_eq_sum]
    funext j; simp [Finset.sum_apply]
  unfold minor
  rw [he,← Matrix.det_updateRow_smul]
  rw [show (p : ℤ) • (v ∘ e) = _ from h,Matrix.det_updateRow_sum,smul_eq_mul]

def Spanned (M : Matrix I J ℚ) (V : Matrix I J ℤ) : Prop :=
  ∀ i, ∃ c : I → ℚ, ∀ j, (V i j : ℚ) = ∑ k, c k * M k j

omit [DecidableEq I] [Fintype J] in
lemma Spanned.matrix {M : Matrix I J ℚ} {V : Matrix I J ℤ}
    (h : Spanned M V) : ∃ A : Matrix I I ℚ, V.map (Int.castRingHom ℚ) = A * M := by
  choose c hc using h
  exact ⟨Matrix.of c, Matrix.ext fun i j => hc i j⟩

omit [Fintype J] in
lemma Spanned.replace {M : Matrix I J ℚ} {V : Matrix I J ℤ} (h : Spanned M V)
    (i : I) (c : I → ℤ) (v : J → ℤ) (p : ℕ) (hp : 0 < p)
    (hv : c ᵥ* V = (p : ℤ) • v) :
    Spanned M (V.updateRow i v) := by
  intro l
  by_cases hl : l = i
  · subst l
    rw [Matrix.updateRow_self]
    obtain ⟨A,hA⟩ := h.matrix
    let u : I → ℚ := fun j => c j
    refine ⟨(p : ℚ)⁻¹ • (u ᵥ* A),fun j => ?_⟩
    change (v j : ℚ) = (((p : ℚ)⁻¹ • (u ᵥ* A)) ᵥ* M) j
    rw [Matrix.smul_vecMul,Matrix.vecMul_vecMul,← hA]
    have hq : u ᵥ* V.map (Int.castRingHom ℚ) = (p : ℚ) • (fun j => (v j : ℚ)) := by
      ext a
      have ht := congrArg (Int.cast : ℤ → ℚ) (congrFun hv a)
      simpa [u,Matrix.vecMul,dotProduct] using ht
    rw [hq,inv_smul_smul₀ (show (p:ℚ) ≠ 0 by positivity)]
  · rw [Matrix.updateRow_ne hl]; exact h l

lemma exists_integral (M : Matrix I J ℚ) (e : I → J) (he : minor M e ≠ 0) :
    ∃ V : Matrix I J ℤ, Spanned M V ∧ minor V e ≠ 0 := by
  let d := ∏ ij : I × J, (M ij.1 ij.2).den
  have hd : 0 < d := Finset.prod_pos fun _ _ => Rat.den_pos _
  have hs (i : I) (j : J) : ∃ v : ℤ, (v:ℚ) = (d:ℚ) * M i j := by
    have hx : (M i j).den ∣ d :=
      Finset.dvd_prod_of_mem (f := fun ij : I × J => (M ij.1 ij.2).den)
        (Finset.mem_univ (i,j))
    obtain ⟨n,hn⟩ := hx
    refine ⟨(M i j).num * (n:ℤ), ?_⟩
    rw [hn,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Rat.mul_den_eq_num]; ring
  choose v hv using hs
  let V : Matrix I J ℤ := Matrix.of v
  have h : V.map (Int.castRingHom ℚ) = (d : ℚ) • M := Matrix.ext fun i j => hv i j
  refine ⟨V,?_,?_⟩
  · intro i
    refine ⟨fun k => if i = k then (d:ℚ) else 0, fun j => ?_⟩
    simpa [V,ite_mul] using hv i j
  · intro hz
    have ht := minor_int_map ℚ V e
    rw [hz,Int.cast_zero,h] at ht
    change (0:ℚ) = ((d:ℚ) • M.submatrix id e).det at ht
    rw [Matrix.det_smul] at ht
    exact (mul_ne_zero (pow_ne_zero _ (by positivity : (d:ℚ) ≠ 0)) he) ht.symm

theorem saturated (M : Matrix I J ℚ) (e : I → J) (he : minor M e ≠ 0) :
    ∃ (V : Matrix I J ℤ) (u : ℚ), u ≠ 0 ∧ Spanned M V ∧
    (∀ g : I → J, ((minor V g : ℤ) : ℚ) = u * minor M g) ∧
    ∀ p : ℕ, Nat.Prime p → ∃ g : I → J, ¬ (p:ℤ) ∣ minor V g := by
  let P (n : ℕ) := ∃ V : Matrix I J ℤ, Spanned M V ∧ minor V e ≠ 0 ∧
    (minor V e).natAbs = n
  have hP : ∃ n, P n := by
    obtain ⟨V,hV,h⟩ := exists_integral M e he
    exact ⟨_,V,hV,h,rfl⟩
  obtain ⟨V,hV,hD,hmin⟩ := Nat.find_spec hP
  obtain ⟨A,hA⟩ := hV.matrix
  have hA' (g : I → J) : ((minor V g : ℤ) : ℚ) = A.det * minor M g := by
    rw [minor_int_map,hA,minor_mul]
  refine ⟨V,A.det,?_,hV,hA',?_⟩
  · intro h
    exact hD (Int.cast_injective (α := ℚ) (by rw [hA',h,zero_mul,Int.cast_zero]))
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let W := V.map (Int.castRingHom (ZMod p))
  suffices ∀ b : I → ZMod p, b ᵥ* W = 0 → b = 0 by
    obtain ⟨f,hf⟩ := full_minor W this
    use f
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,minor_int_map]
    exact hf
  intro b hb
  by_contra hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let c : I → ℤ := fun j => (b j).val
  have hci : 0 < (c i).natAbs := by
    rw [show c i = ((b i).val : ℤ) from rfl,Int.natAbs_natCast]
    simpa using (show b i ≠ 0 from hi)
  have hci' : (c i).natAbs < p := by
    rw [show c i = ((b i).val : ℤ) from rfl,Int.natAbs_natCast]
    exact (b i).val_lt
  have hex (j : J) : (p:ℤ) ∣ (c ᵥ* V) j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [Matrix.vecMul,dotProduct,W,c] using congrFun hb j
  choose v hv using hex
  have hv' : c ᵥ* V = (p:ℤ) • v := funext hv
  have hd := minor_replace V e i c v p hv'
  have hn : minor (V.updateRow i v) e ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hd
    exact (mul_ne_zero (Int.natAbs_pos.mp hci) hD) hd.symm
  have hle : (minor V e).natAbs ≤ (minor (V.updateRow i v) e).natAbs := by
    rw [hmin]
    exact Nat.find_min' hP ⟨_,hV.replace i c v p hp.pos hv',hn,rfl⟩
  have heq := congrArg Int.natAbs hd
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at heq
  exact ((Nat.mul_lt_mul_of_pos_right hci' (Int.natAbs_pos.mpr hD)).trans_le
    (Nat.mul_le_mul_left p hle)).ne heq.symm

end JSP269.Vertical
end
end

-- Volume
section
open Module Matrix Finset
open scoped Classical
noncomputable section

namespace JSP269.Vertical
variable {I J : Type} [Fintype I] [DecidableEq I]

lemma cube_le_det (A : Matrix I I ℤ) (hn : A.det ≠ 0) (R : I → ℝ)
    (hR : ∀ i, 0 < R i)
    (hs : ∀ v : I → ℤ, (∀ i, |((v ᵥ* A) i : ℝ)| ≤ R i) → v ᵥ* A = 0) :
    (∏ i, R i) ≤ |(A.det : ℝ)| := by
  let F := Matrix.toLin' Aᵀ
  have hf : Function.Injective F :=
    Matrix.mulVec_injective_of_det_ne_zero (by rw [Matrix.det_transpose]; exact hn)
  have hcard : A.det.natAbs = Nat.card ((I → ℤ) ⧸ F.range) := by
    have h := Submodule.natAbs_det_equiv F.range (LinearEquiv.ofInjective F hf)
    change (LinearMap.det (Matrix.toLin' Aᵀ)).natAbs = _ at h
    rwa [LinearMap.det_toLin',Matrix.det_transpose] at h
  have : Finite ((I → ℤ) ⧸ F.range) :=
    Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Int.natAbs_ne_zero.mpr hn)
  let d : I → ℕ := fun i => ⌊R i⌋₊ + 1
  let f : ((i : I) → Fin (d i)) → I → ℤ := fun v i => ((v i).val : ℤ)
  have hx (v : (i : I) → Fin (d i)) (i : I) :
      0 ≤ (f v i : ℝ) ∧ (f v i : ℝ) ≤ R i := by
    simp only [f,Int.cast_natCast]
    exact ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr
      (Nat.le_of_lt_succ (v i).isLt)).trans (Nat.floor_le (hR i).le)⟩
  have hu : Function.Injective (F.range.mkQ ∘ f) := by
    intro v w he
    obtain ⟨z,hz⟩ := (Submodule.Quotient.eq F.range).mp he
    change (Aᵀ *ᵥ z) = f v - f w at hz
    rw [Matrix.mulVec_transpose] at hz
    have h := hs z (by
      intro i
      rw [hz,Pi.sub_apply,Int.cast_sub,abs_le]
      exact ⟨by linarith [(hx v i).1,(hx w i).2],by linarith [(hx v i).2,(hx w i).1]⟩)
    rw [hz] at h
    have he' := sub_eq_zero.mp h
    funext i
    exact Fin.ext (Int.ofNat_injective (congrFun he' i))
  have hc := Nat.card_le_card_of_injective _ hu
  rw [← hcard,Nat.card_eq_fintype_card,Fintype.card_pi] at hc
  simp only [Fintype.card_fin] at hc
  have h' : (∏ i, R i) ≤ ∏ i, (d i : ℝ) := by
    apply Finset.prod_le_prod₀ (fun i _ => (hR i).le)
    intro i _
    simpa [d] using (Nat.lt_floor_add_one (R i)).le
  rw [← Nat.cast_prod] at h'
  exact h'.trans ((Nat.cast_le.mpr hc).trans_eq (by rw [Nat.cast_natAbs,Int.cast_abs]))

lemma swap_minor (V : Matrix I J ℤ) (e : I → J) (v : I → ℤ) (j : J) :
    minor V e * (v ᵥ* V) j =
      ∑ i, (v ᵥ* V) (e i) * minor V (Function.update e i j) := by
  let A := V.submatrix id e
  let b := V.col j
  have h := Matrix.dotProduct_mulVec v A (Matrix.cramer A b)
  rw [Matrix.mulVec_cramer,dotProduct_smul,smul_eq_mul] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have ha : A.updateCol i b = V.submatrix id (Function.update e i j) := by
    ext k l
    by_cases hl : l = i <;> simp [hl,A,b,Matrix.col]
  rw [Matrix.cramer_apply,ha]
  rfl

lemma max_to_swap (B : J → ℝ) (hB : ∀ j, 0 < B j)
    (V : Matrix I J ℤ) (e : I → J)
    (hm : ∀ e' : I → J, |((minor V e' : ℤ) : ℝ)| / (∏ i, B (e' i)) ≤
      |((minor V e : ℤ) : ℝ)| / (∏ i, B (e i))) (i : I) (j : J) :
    |((minor V (Function.update e i j) : ℤ) : ℝ)| * B (e i) ≤
      |((minor V e : ℤ) : ℝ)| * B j := by
  have h := (div_le_div_iff₀
    (prod_pos (s := univ) (fun l _ => hB (Function.update e i j l)))
    (prod_pos (s := univ) (fun l _ => hB (e l)))).mp (hm (Function.update e i j))
  rw [← Finset.mul_prod_erase _ (fun l => B (e l)) (mem_univ i),
      ← Finset.mul_prod_erase _ (fun l => B (Function.update e i j l)) (mem_univ i)] at h
  have he : (∏ l ∈ univ.erase i, B (Function.update e i j l)) =
      (∏ l ∈ univ.erase i, B (e l)) := prod_congr rfl
        fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [he,Function.update_self,← mul_assoc,← mul_assoc] at h
  exact le_of_mul_le_mul_right h (prod_pos (fun l _ => hB (e l)))

variable [Fintype J]
theorem volume (B : J → ℝ) (hB : ∀ j, 0 < B j)
    (V : Matrix I J ℤ) (hn : ∃ e : I → J, minor V e ≠ 0)
    (C : ℝ) (hC : 0 < C)
    (hs : ∀ v : I → ℤ, (∀ j, |((v ᵥ* V) j : ℝ)| ≤
      B j * ((Fintype.card I : ℝ) * C)) → v ᵥ* V = 0) :
    ∃ e : I → J, C ^ Fintype.card I * (∏ i, B (e i)) ≤
      |((minor V e : ℤ) : ℝ)| := by
  obtain ⟨e₀,h₀⟩ := hn
  let f := fun e : I → J => |((minor V e : ℤ) : ℝ)| / (∏ i, B (e i))
  obtain ⟨e,_,hm⟩ := exists_max_image univ f ⟨e₀,mem_univ _⟩
  have he : minor V e ≠ 0 := by
    have hp : 0 < f e₀ := div_pos
      (abs_pos.mpr (Int.cast_ne_zero.mpr h₀)) (prod_pos (fun _ _ => hB _))
    have h := hp.trans_le (hm e₀ (mem_univ _))
    intro hz
    simp [f,hz] at h
  refine ⟨e, ?_⟩
  have h := cube_le_det (V.submatrix id e) he (fun i => C * B (e i))
    (fun i => mul_pos hC (hB _)) (by
      intro v hv
      have h := hs v (by
        intro j
        have hn : 0 < |((minor V e : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr he)
        apply le_of_mul_le_mul_left _ hn
        rw [← abs_mul,← Int.cast_mul,swap_minor,Int.cast_sum]
        apply (abs_sum_le_sum_abs _ _).trans
        apply le_trans (b := ∑ _i : I, C * (|((minor V e : ℤ) : ℝ)| * B j))
        · refine sum_le_sum fun i _ => ?_
          rw [Int.cast_mul,abs_mul]
          have h' := max_to_swap B hB V e (fun g => hm g (mem_univ _)) i j
          exact (mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)).trans (by
            rw [mul_assoc,mul_comm (B (e i))]
            exact mul_le_mul_of_nonneg_left h' hC.le)
        · simp only [sum_const,card_univ,nsmul_eq_mul]
          exact le_of_eq (by ring))
      exact funext fun i => congrFun h (e i))
  rw [prod_mul_distrib,prod_const,card_univ] at h
  exact h

end JSP269.Vertical
end
end

