import Mathlib

namespace MrAlg
open Module Polynomial
noncomputable section

variable {A : Type*} [AddCommGroup A]

/-- Polarizing without denominators gives a symmetric form with diagonal four times B. -/
lemma bilinear (T : A →+ A) (B : A → ℤ) (q : ℕ)
    (hpos : ∀ x, x ≠ 0 → 0 < B x) (heven : ∀ x, B (-x) = B x)
    (hpar : ∀ x y, B (x+y) + B (x-y) = 2*B x + 2*B y)
    (hT : ∀ x, B (T x) = (q:ℤ) * B x) :
    ∃ b : LinearMap.BilinForm ℤ A,
      (∀ x, x ≠ 0 → 0 < b x x) ∧ (∀ x y, b x y = b y x) ∧
      ∀ x y, b (T x) (T y) = (q:ℤ) * b x y := by
  let D := fun x y => B (x+y) - B (x-y)
  have sym (x y) : D x y = D y x := by
    unfold D
    rw [add_comm x y, ← heven (x-y), neg_sub]
  have step (x y z) : D (x+y) z + D (x-y) z = 2 * D x z := by
    have hp := hpar (x+z) y
    have hm := hpar (x-z) y
    rw [show x+z+y = x+y+z by abel, show x+z-y = x-y+z by abel] at hp
    rw [show x-z+y = x+y-z by abel, show x-z-y = x-y-z by abel] at hm
    unfold D
    linarith
  have add (x y z) : D (x+y) z = D x z + D y z := by
    have h := step y x z
    rw [add_comm y x, show D (y-x) z = -D (x-y) z by
      unfold D
      rw [show y-x+z = - (x-y-z) by abel, show y-x-z = - (x-y+z) by abel,
          heven, heven]
      ring] at h
    linarith [step x y z]
  have add' (x y z) : D x (y+z) = D x y + D x z := by
    rw [sym x (y+z), add, sym x y, sym x z]
  let r (x : A) : A →+ ℤ :=
    { toFun := D x
      map_zero' := by simp [D]
      map_add' := add' x }
  let l : A →+ (A →ₗ[ℤ] ℤ) :=
    { toFun := fun x => (r x).toIntLinearMap
      map_zero' := by
        ext y
        change D 0 y = 0
        simp [D, heven]
      map_add' := fun x y => by
        ext z
        exact add x y z }
  refine ⟨l.toIntLinearMap, ?_, sym, ?_⟩
  · intro x hx
    change 0 < B (x+x) - B (x-x)
    have hz := hpar 0 0
    simp only [zero_add, sub_self] at hz
    have ht := hpar x x
    rw [sub_self] at ht ⊢
    linarith [hpos x hx]
  · intro x y
    change B (T x + T y) - B (T x - T y) = _ * (B (x+y) - B (x-y))
    rw [← map_add, ← map_sub, hT, hT, mul_sub]

/-- The initial iterates span a stable lattice. Pairing with the generators
embeds this span into a finite free module over the integers. -/
lemma orbit (T : A →+ A) (v : A) (b : LinearMap.BilinForm ℤ A)
    (hb : ∀ x, x ≠ 0 → 0 < b x x)
    (P : Polynomial ℤ) (hm : P.Monic)
    (hp : (∑ i ∈ P.support, P.coeff i • (T^[i] v)) = 0) :
    ∃ L : Submodule ℤ A, v ∈ L ∧ (∀ x ∈ L, T x ∈ L) ∧
      ∃ r : ℕ, Nonempty (Basis (Fin r) ℤ L) := by
  classical
  let d := P.natDegree
  let g : Fin d → A := fun i => T^[i.val] v
  let L := Submodule.span ℤ (Set.range g)
  have first (i : ℕ) (hi : i < d) : T^[i] v ∈ L :=
    Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hd : d ∈ P.support := Polynomial.mem_support_iff.mpr (by
    change P.coeff P.natDegree ≠ 0
    rw [hm.coeff_natDegree]
    exact one_ne_zero)
  have last : T^[d] v ∈ L := by
    rw [← Finset.add_sum_erase P.support (fun i => P.coeff i • (T^[i] v)) hd] at hp
    have hc : P.coeff d = 1 := hm.coeff_natDegree
    rw [hc, one_smul] at hp
    rw [eq_neg_of_add_eq_zero_left hp]
    apply L.neg_mem
    refine L.sum_mem fun i hi => L.smul_mem _ (first _ ?_)
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne
      (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hmem)) hne
  refine ⟨L, ?_, ?_, ?_⟩
  · by_cases h : 0 < d
    · exact first 0 h
    · have hd0 : d = 0 := by omega
      rw [hd0] at last
      exact last
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      change T (T^[i.val] v) ∈ L
      rw [← Function.iterate_succ_apply' (T : A → A) i.val v]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hi|hi
      · exact first _ hi
      · rw [hi]
        exact last
    | zero => simpa only [map_zero] using L.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | smul c x _ hx => rw [map_zsmul]; exact L.smul_mem c hx
  · let φ : L →ₗ[ℤ] Fin d → ℤ := LinearMap.pi fun i => (b (g i)).comp L.subtype
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra h
      have h' : (x:A) ≠ 0 := fun he => h (Subtype.ext he)
      have hx0 : ∀ y ∈ L, b y x = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y h =>
          obtain ⟨i, rfl⟩ := h
          exact congrFun hx i
        | zero => simp
        | add y z _ _ hy hz => simp [map_add, hy, hz]
        | smul c y _ hy => simp [hy]
      exact (hb x h').ne' (hx0 x x.property)
    obtain ⟨r,⟨b₀⟩⟩ := (LinearMap.range φ).nonempty_basis_of_pid (Pi.basisFun ℤ (Fin d))
    exact ⟨r,⟨b₀.map (LinearEquiv.ofInjective φ hφ).symm⟩⟩

end
end MrAlg


namespace MrAlg
open Matrix Module
noncomputable section

variable {A : Type*} [AddCommGroup A]

lemma pair_bound (b : LinearMap.BilinForm ℤ A)
    (hn : ∀ x, 0 ≤ b x x) (hs : ∀ x y, b x y = b y x)
    (x y w : A) (r : ℤ) (hr : 0 < r)
    (hw : b w w = r^2 * b y y) :
    |b x w| ≤ r * (b x x + b y y) := by
  have hp := hn (r • x + w)
  have hm := hn (r • x - w)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hw, hs w x] at hp hm
  have hnn := mul_nonneg (show 0 ≤ r^2 by positivity) (add_nonneg (hn x) (hn y))
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ hr).mp <;> linarith

/-- Even powers have integral scale on lengths, so both Gram matrix identities
and coefficient bounds can be proved over the integers. -/
lemma gram {r : ℕ} (e : Basis (Fin r) ℤ A) (b : LinearMap.BilinForm ℤ A)
    (T : Module.End ℤ A) (q : ℕ) (hq : 0 < q)
    (hb : ∀ x, x ≠ 0 → 0 < b x x) (hs : ∀ x y, b x y = b y x)
    (ht : ∀ x y, b (T x) (T y) = (q:ℤ) * b x y) :
    let G := LinearMap.BilinForm.toMatrix e b
    let M := LinearMap.toMatrix e e T
    G.det ≠ 0 ∧ Gᵀ = G ∧
    ∀ n : ℕ, (M^(2*n))ᵀ * G * M^(2*n) = (q:ℤ)^(2*n) • G ∧
      ∀ i j, |(G * M^(2*n)) i j| ≤ (q:ℤ)^n * (G i i + G j j) := by
  intro G M
  have hn (x : A) : 0 ≤ b x x := by
    by_cases h : x = 0
    · simp [h]
    exact (hb x h).le
  have hp (k : ℕ) (x y : A) : b ((T^k) x) ((T^k) y) = (q:ℤ)^k * b x y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ht, ih, pow_succ', mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    obtain ⟨v,hv,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hne : e.equivFun.symm v ≠ 0 := (map_ne_zero_iff _ e.equivFun.symm.injective).mpr hv
    have hu := hb _ hne
    rw [← LinearMap.BilinForm.dotProduct_toMatrix_mulVec e b v v] at hu
    change 0 < v ⬝ᵥ (G *ᵥ v) at hu
    rw [h0, dotProduct_zero] at hu
    exact (lt_irrefl _ hu)
  · ext i j
    simp only [G, Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply]
    exact hs (e j) (e i)
  · intro n
    dsimp only [G,M]
    rw [LinearMap.toMatrix_pow]
    constructor
    · rw [← LinearMap.BilinForm.toMatrix_comp, ← map_smul]
      congr 1
      ext x y
      exact hp _ _ _
    · intro i j
      rw [← LinearMap.BilinForm.toMatrix_compRight]
      simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.compRight_apply]
      apply pair_bound b hn hs (e i) (e j) ((T^(2*n)) (e j)) ((q:ℤ)^n) (by positivity)
      rw [hp, mul_comm 2 n, pow_mul]

end
end MrAlg


namespace MrAlg
open Matrix
noncomputable section

lemma pow_cmp {x y b C : ℝ} (hb : 0 < b) (hy : 0 ≤ y)
    (h : ∀ n : ℕ, x^n * b ≤ y^n * C) : x ≤ y := by
  rcases hy.eq_or_lt with hz|hy'
  · have h1 := h 1
    rw [← hz, pow_one, pow_one, zero_mul] at h1
    rw [← hz]
    exact nonpos_of_mul_nonpos_left h1 hb
  by_contra! hs
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/b) ((one_lt_div hy').mpr hs)
  rw [div_pow, div_lt_div_iff₀ hb (pow_pos hy' n)] at hn
  linarith [h n]

lemma row_bound {r : ℕ} (C : Fin r → ℝ) (D : Matrix (Fin r) (Fin r) ℂ)
    (v : Fin r → ℂ) (i : Fin r) (t : ℝ) (h : ∀ j, ‖D i j‖ ≤ t * C j) :
    ‖(D *ᵥ v) i‖ ≤ t * (∑ j, C j * ‖v j‖) := by
  change ‖∑ j, D i j * v j‖ ≤ _
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)

/-- Apply the same row estimate to D and its transpose, where D is the Gram
matrix times an even power. On eigenvectors these give both bounds for
the absolute value of the eigenvalue. -/
lemma root {r : ℕ} (G M : Matrix (Fin r) (Fin r) ℤ) (q : ℕ) (hq : 0 < q)
    (hG : G.det ≠ 0) (hs : Gᵀ = G)
    (hp : ∀ n : ℕ, (M^(2*n))ᵀ * G * M^(2*n) = (q:ℤ)^(2*n) • G ∧
      ∀ i j, |(G * M^(2*n)) i j| ≤ (q:ℤ)^n * (G i i + G j j))
    (z : ℂ) (hz : Polynomial.aeval z M.charpoly = 0) : ‖z‖ = Real.sqrt (q:ℝ) := by
  let ι := algebraMap ℤ ℂ
  let H := G.map ι
  let U := M.map ι
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly] at hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec] at he
  have hepow (m : ℕ) : U^m *ᵥ v = z^m • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        show U *ᵥ v = z • v from he.symm, smul_smul, pow_succ]
  have hdet : H.det ≠ 0 := by
    change (ι.mapMatrix G).det ≠ 0
    rw [← RingHom.map_det]
    change (G.det : ℂ) ≠ 0
    exact_mod_cast hG
  have hv' : H *ᵥ v ≠ 0 := fun h =>
    hv (Matrix.mulVec_injective_of_det_ne_zero hdet (h.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv'
  let b := ‖(H *ᵥ v) i‖
  have hb : 0 < b := norm_pos_iff.mpr hi
  let C := fun j => (G i i : ℝ) + (G j j : ℝ)
  let K := ∑ j, C j * ‖v j‖
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hc (n : ℕ) : (‖z‖^2)^n * b ≤ (q:ℝ)^n * K ∧
      (q:ℝ)^n * b ≤ (‖z‖^2)^n * K := by
    let D := H * U^(2*n)
    have hD : D = (G * M^(2*n)).map ι := by
      simp only [D,H,U,Matrix.map_mul,Matrix.map_pow]
    have hentry (a j : Fin r) : ‖D a j‖ ≤ (q:ℝ)^n * ((G a a:ℝ) + (G j j:ℝ)) := by
      rw [hD, Matrix.map_apply]
      change ‖((G * M^(2*n)) a j : ℂ)‖ ≤ _
      rw [Complex.norm_intCast]
      exact_mod_cast (hp n).2 a j
    constructor
    · have hu := row_bound C D v i ((q:ℝ)^n) (hentry i)
      rw [show D = H * U^(2*n) from rfl, ← Matrix.mulVec_mulVec, hepow, Matrix.mulVec_smul,
        Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, pow_mul] at hu
      exact hu
    · have htrans := row_bound C Dᵀ v i ((q:ℝ)^n) (fun j => by
        rw [Matrix.transpose_apply]
        simpa only [C, add_comm (G j j:ℝ)] using hentry j i)
      have hprod : Dᵀ * U^(2*n) = (q:ℂ)^(2*n) • H := by
        have hm : (G * M^(2*n))ᵀ * M^(2*n) = (q:ℤ)^(2*n) • G := by
          rw [Matrix.transpose_mul, hs, (hp n).1]
        rw [hD, show U^(2*n) = (M^(2*n)).map ι from (Matrix.map_pow _ _ _).symm]
        change ((G * M^(2*n))ᵀ.map ι) * _ = _
        rw [← Matrix.map_mul, hm]
        ext a j
        simp only [H, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
        simp [ι]
      have hrel : z^(2*n) • (Dᵀ *ᵥ v) = (q:ℂ)^(2*n) • (H *ᵥ v) := by
        rw [← Matrix.mulVec_smul, ← hepow, Matrix.mulVec_mulVec, hprod, Matrix.smul_mulVec]
      have hh := congrArg (fun w : Fin r → ℂ => ‖w i‖) hrel
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_natCast] at hh
      apply (mul_le_mul_iff_right₀ (pow_pos hqp n)).mp
      calc
        _ = (q:ℝ)^(2*n) * b := by rw [two_mul, pow_add, mul_assoc]
        _ = ‖z‖^(2*n) * ‖(Dᵀ *ᵥ v) i‖ := hh.symm
        _ ≤ ‖z‖^(2*n) * ((q:ℝ)^n * K) := mul_le_mul_of_nonneg_left htrans (by positivity)
        _ = _ := by rw [pow_mul, mul_left_comm]
  have heq : ‖z‖^2 = (q:ℝ) := le_antisymm
    (pow_cmp hb hqp.le fun n => (hc n).1) (pow_cmp hb (sq_nonneg _) fun n => (hc n).2)
  rw [← heq, Real.sqrt_sq (norm_nonneg _)]

end
end MrAlg


namespace MrAlg
open Module Polynomial

/-- Cayley–Hamilton on the lattice generated by the orbit of a vector. -/
theorem annihilator {A : Type*} [AddCommGroup A] (T : A →+ A) (v : A)
    (B : A → ℤ) (q : ℕ) (hq : 0 < q) (hpos : ∀ x, x ≠ 0 → 0 < B x)
    (heven : ∀ x, B (-x) = B x)
    (hpar : ∀ x y, B (x+y) + B (x-y) = 2*B x + 2*B y)
    (hT : ∀ x, B (T x) = (q:ℤ) * B x)
    (P : Polynomial ℤ) (hm : P.Monic)
    (hp : (∑ i ∈ P.support, P.coeff i • (T^[i] v)) = 0) :
    ∃ Q : Polynomial ℤ, Q.Monic ∧
      (∑ i ∈ Q.support, Q.coeff i • (T^[i] v)) = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z Q = 0 → ‖z‖ = Real.sqrt (q:ℝ) := by
  obtain ⟨b,hb,hs,ht⟩ := bilinear T B q hpos heven hpar hT
  obtain ⟨L,hv,hL,r,⟨e⟩⟩ := orbit T v b hb P hm hp
  let := Module.Finite.of_basis e
  let := Module.Free.of_basis e
  let U : Module.End ℤ L := T.toIntLinearMap.restrict hL
  let b' := b.comp L.subtype L.subtype
  obtain ⟨hg, hg', hpow⟩ := gram e b' U q hq
    (fun x hx => hb x (fun h => hx (Subtype.ext h))) (fun x y => hs x y) (fun x y => ht x y)
  refine ⟨U.charpoly,U.charpoly_monic,?_,?_⟩
  · let w : L := ⟨v,hv⟩
    have hu (i : ℕ) : L.subtype ((U^i) w) = T^[i] v := by
      induction i with
      | zero => rw [pow_zero]; rfl
      | succ i ih =>
        rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply']
        change T (L.subtype ((U^i) w)) = _
        rw [ih]
    have h0 := U.aeval_self_charpoly
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h0
    have h1 := congrArg (fun f : Module.End ℤ L => L.subtype (f w)) h0
    simp only [LinearMap.sum_apply, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, map_sum, map_zsmul, hu,
      LinearMap.zero_apply, map_zero] at h1
    exact h1
  · rw [← U.charpoly_toMatrix e]
    exact root _ _ q hq hg hg' hpow

end MrAlg
