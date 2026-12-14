import Mathlib

namespace Zarhin194

abbrev Idx := Fin 4 ⊕ Fin 4

private def red (n : ℕ) (z : Idx → ℤ) : Idx → ZMod n := fun i => (z i : ZMod n)

private def Lat (n : ℕ) (S : Set (Idx → ZMod n)) : Set (Idx → ℚ) :=
  {x | ∃ z : Idx → ℤ, red n z ∈ S ∧ ∀ i, x i = (z i : ℚ) / n}

private def slice (n : ℕ) (W U V : Set (Idx → ZMod n)) :=
    fun (r : ℕ) (E : (Fin r → ℚ) → (Fin r → ℚ) → ℚ)
        (e : Fin r → ℤ) (M : Submodule ℤ (Fin r → ℤ)) =>
      let lift := fun x : Fin r → ℤ => fun i => (x i : ℚ)
      let tensor := fun (x : Fin r → ℤ) (z : Idx → ℚ) => fun i => z i • lift x
      let prod := fun (X : Set (Fin r → ℤ)) (Y : Set (Idx → ℚ)) =>
        Submodule.span ℤ {w | ∃ x ∈ X, ∃ z ∈ Y, tensor x z = w}
      let C := {x | ∃ j : ℤ, j • e = x}
      let H := prod Set.univ (Lat n U) ⊔ prod {x | ∃ j : ℤ, E (lift e) (lift x) = ((n : ℚ) * j)} (Lat n W) ⊔
        prod C (Lat n V)
      let S := Submodule.span ℚ (lift '' (M : Set (Fin r → ℤ)))
      ((H : Set (Idx → Fin r → ℚ)) ∩ {w | ∀ i, w i ∈ S}, (prod M (Lat n W) : Set (Idx → Fin r → ℚ)))


set_option maxHeartbeats 750000 in
private theorem gramB (m : ℕ) (a b c d : ℤ) (_hm : 1 ≤ m)
    (he : a^2 + b^2 + c^2 + d^2 = (m : ℤ) - 1) :
  let B : Matrix (Fin 4) (Fin 4) ℤ := !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]
  let D : Matrix (Fin 4) (Fin 4) ℤ := (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)
  B.transpose * B = D - 1 ∧ B * B.transpose = D - 1 := by
  clear _hm
  intro B D
  have hD (i j : Fin 4) : D i j = (m : ℤ) * (1 : Matrix (Fin 4) (Fin 4) ℤ) i j := by
    unfold D
    rw [Matrix.smul_apply, zsmul_eq_mul, Int.cast_natCast]
  constructor <;> ext i j <;> rw [Matrix.sub_apply, hD] <;> fin_cases i <;> fin_cases j <;>
    norm_num [B, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    first | ring1 | linear_combination he

set_option maxHeartbeats 600000 in
private theorem gramPart :
(∀ (m : ℕ) (a b c d : ℤ), 1 ≤ m → a^2 + b^2 + c^2 + d^2 = (m : ℤ) - 1 →
  let B : Matrix (Fin 4) (Fin 4) ℤ := !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]
  let D : Matrix (Fin 4) (Fin 4) ℤ := (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)
  let Q := Matrix.fromBlocks 1 B B.transpose D
  let N := Matrix.fromBlocks D (-B) (-B.transpose) 1
  B.transpose * B = D - 1 ∧ B * B.transpose = D - 1 ∧
  Q * N = 1 ∧ N * Q = 1 ∧ Q.det = 1 ∧
  ∀ x y : Fin 4 → ℝ,
    let v := Sum.elim x y
    let q := dotProduct v ((Q.map (Int.cast : ℤ → ℝ)).mulVec v)
    let w := (B.map (Int.cast : ℤ → ℝ)).mulVec y
    q = (∑ i, (x i + w i)^2) + ∑ i, (y i)^2 ∧
    0 ≤ q ∧ ((x, y) ≠ (0, 0) → 0 < q)) := by
  intro m a b c d hm he B D Q N
  have hbt : B.transpose * B = D - 1 := (gramB m a b c d hm he).1
  have hb : B * B.transpose = D - 1 := (gramB m a b c d hm he).2
  have hd (M : Matrix (Fin 4) (Fin 4) ℤ) : M * D = D * M := by
    rw [show D = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) by rfl,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  have hi : D + -(D-1) = 1 := by abel
  have hi' : -(D-1) + D = 1 := by abel
  let U := Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℤ) B
    (0 : Matrix (Fin 4) (Fin 4) ℤ) (1 : Matrix (Fin 4) (Fin 4) ℤ)
  have hU : Q = U.transpose * U := by
    simp [U, Q, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hbt]
  refine ⟨hbt, hb, ?_, ?_, ?_, ?_⟩
  · simp only [Q, N, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      mul_neg, hb, hbt, hd B.transpose, hi, hi', neg_add_cancel, add_neg_cancel,
      Matrix.fromBlocks_one]
  · simp only [Q, N, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      neg_mul, hb, hbt, hd B, hi, hi', neg_add_cancel, add_neg_cancel,
      Matrix.fromBlocks_one]
  · rw [hU, Matrix.det_mul, Matrix.det_transpose]
    simp [U]
  intro x y v q w
  let R := U.map (Int.castRingHom ℝ)
  have hr : Q.map (Int.cast : ℤ → ℝ) = R.transpose * R := by
    rw [hU]
    exact Matrix.map_mul (f := Int.castRingHom ℝ)
  have hv : R.mulVec v = Sum.elim (x + w) y := by
    have hl : v ∘ Sum.inl = x := rfl
    have hh : v ∘ Sum.inr = y := rfl
    unfold R U
    rw [Matrix.fromBlocks_map, Matrix.map_one _ (by simp) (by simp),
      Matrix.map_zero _ (by simp), Matrix.fromBlocks_mulVec, hl, hh, Matrix.one_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]
    rfl
  have hq : q = dotProduct (x+w) (x+w) + dotProduct y y := by
    unfold q
    rw [hr, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, hv,
      sumElim_dotProduct_sumElim]
  have hx : 0 ≤ dotProduct (x+w) (x+w) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hy : 0 ≤ dotProduct y y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [hq]
  refine ⟨by simp only [dotProduct, Pi.add_apply, sq], add_nonneg hx hy, ?_⟩
  intro hne
  apply lt_of_le_of_ne (add_nonneg hx hy)
  intro heq
  obtain ⟨hx', hy'⟩ := (add_eq_zero_iff_of_nonneg hx hy).mp heq.symm
  have hyy := dotProduct_self_eq_zero.mp hy'
  have hxx := dotProduct_self_eq_zero.mp hx'
  have ht : w = 0 := by unfold w; rw [hyy, Matrix.mulVec_zero]
  rw [ht, add_zero] at hxx
  exact hne (Prod.ext hxx hyy)

private theorem integralPart :
(∀ (g : ℕ) (E : LinearMap.BilinForm ℤ (Fin (2*g) → ℤ))
    (v : Fin (2*g) → ℤ) (δ : ℤ), 2 ≤ g → E.IsAlt → E.Nondegenerate →
  (∃ f : (Fin (2*g) → ℤ) →ₗ[ℤ] ℤ, f v = 1) → 0 < δ →
  (∀ z : ℤ, (∃ w, E v w = z) ↔ δ ∣ z) →
  let integral := fun r : ℚ => ∃ z : ℤ, r = z
  ∀ x y : Fin 4 → ℚ,
    ((∀ i k, integral (x i * v k)) ∧ (∀ i w, integral (y i * E v w))) ↔
    (∃ u w : Fin 4 → ℤ, (∀ i, x i = u i) ∧ (∀ i, y i = (w i : ℚ) / δ))) := by
  intro g E v δ _ _ _ hf hδ hE integral x y
  obtain ⟨f, hf⟩ := hf
  have hδ' : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  constructor
  · rintro ⟨hx, hy⟩
    let e (i : Fin (2*g)) : Fin (2*g) → ℤ := Pi.single i 1
    have hv : ∑ k, v k • e k = v := by
      funext i
      simp [e, Finset.sum_apply, Pi.single_apply]
    have hsum : ∑ k, v k * f (e k) = 1 := by
      have ht := congrArg f hv
      simpa only [map_sum, map_smul, smul_eq_mul, hf] using ht
    have hi (i : Fin 4) : integral (x i) := by
      have hn : ∀ k, ∃ z : ℤ, x i * v k = (z : ℚ) := hx i
      choose z hz using hn
      refine ⟨∑ k, z k * f (e k), ?_⟩
      have ht : (∑ k, (v k : ℚ) * (f (e k) : ℚ)) = 1 := by exact_mod_cast hsum
      push_cast
      simp_rw [← hz, mul_assoc]
      rw [← Finset.mul_sum, ht, mul_one]
    obtain ⟨z, hz⟩ := (hE δ).mpr dvd_rfl
    have hj (i : Fin 4) : ∃ t : ℤ, y i = (t : ℚ) / δ := by
      obtain ⟨t, ht⟩ := hy i z
      refine ⟨t, (eq_div_iff hδ').mpr ?_⟩
      rwa [hz] at ht
    unfold integral at hi
    choose u hu using hi
    choose w hw using hj
    exact ⟨u, w, hu, hw⟩
  · rintro ⟨u, w, hu, hw⟩
    constructor
    · intro i k
      exact ⟨u i * v k, by rw [hu, Int.cast_mul]⟩
    · intro i z
      obtain ⟨t, ht⟩ := (hE (E v z)).mp ⟨z, rfl⟩
      refine ⟨w i * t, ?_⟩
      rw [hw, ht, Int.cast_mul, Int.cast_mul]
      field_simp

private theorem generalPart (n : ℕ) (_hn : 2 ≤ n) (W U V : Set ((Fin 4 ⊕ Fin 4) → ZMod n))
    (hu : U ⊆ W) :
    ∀ (r : ℕ) (E : LinearMap.BilinForm ℚ (Fin r → ℚ)) (e : Fin r → ℤ)
        (M : Submodule ℤ (Fin r → ℤ)), E.IsAlt → E.Nondegenerate →
      let lift := fun x : Fin r → ℤ => fun i => (x i : ℚ)
      (∀ x y, ∃ z : ℤ, E (lift x) (lift y) = z) →
      (∀ x ∈ M, E (lift e) (lift x) = 0) →
      (∃ P : (Fin r → ℤ) →ₗ[ℤ] (ℤ × M), P e = (1, 0) ∧ ∀ x : M, P x = (0, x)) →
      let pair := slice n W U V r (fun x y => E x y) e M
      pair.1 = pair.2 := by
  clear _hn
  intro r E e M _ _ lift _ horth hsplit pair
  obtain ⟨P, he, hP⟩ := hsplit
  let L : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    M.subtype.comp ((LinearMap.snd ℤ ℤ M).comp P)
  have hLM (x : Fin r → ℤ) : L x ∈ M := (P x).2.property
  have hLe : L e = 0 := congrArg (fun a : ℤ × M => a.2.val) he
  have hLfix (x : Fin r → ℤ) (hx : x ∈ M) : L x = x :=
    congrArg (fun a : ℤ × M => a.2.val) (hP ⟨x, hx⟩)
  let d : Fin r → Fin r → ℤ := fun j => Pi.single j 1
  let A : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => (L (d j) i : ℚ)
  let R := A.mulVecLin
  have hR (x : Fin r → ℤ) : R (lift x) = lift (L x) := by
    have hsum : (∑ j, x j • d j) = x := by
      funext i
      simp [Finset.sum_apply, d, Pi.single_apply, mul_ite]
    have hLx : L x = ∑ j, x j • L (d j) := by
      simpa only [map_sum, map_smul] using (congrArg L hsum).symm
    funext i
    change (∑ j : Fin r, (L (d j) i : ℚ) * (x j : ℚ)) = (L x i : ℚ)
    rw [hLx, Finset.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.smul_apply, mul_comm]
  let S := Submodule.span ℚ (lift '' (M : Set (Fin r → ℤ)))
  have hfix (y : Fin r → ℚ) (hy : y ∈ S) : R y = y := by
    unfold S at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,hv,rfl⟩ := hx
      rw [hR, hLfix v hv]
    | zero => exact map_zero R
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, hx]
  let tensor := fun (x : Fin r → ℤ) (z : Idx → ℚ) => fun i => z i • lift x
  let prod := fun (X : Set (Fin r → ℤ)) (Y : Set (Idx → ℚ)) =>
    Submodule.span ℤ {w | ∃ x ∈ X, ∃ z ∈ Y, tensor x z = w}
  let C := {x | ∃ j : ℤ, j • e = x}
  let B := {x | ∃ j : ℤ, E (lift e) (lift x) = ((n : ℚ) * j)}
  let H := prod Set.univ (Lat n U) ⊔ prod B (Lat n W) ⊔ prod C (Lat n V)
  let T := prod M (Lat n W)
  let J := (R.restrictScalars ℤ).compLeft Idx
  have hJ (x : Fin r → ℤ) (z : Idx → ℚ) : J (tensor x z) = tensor (L x) z := by
    funext i
    change R (z i • lift x) = z i • lift (L x)
    rw [map_smul, hR]
  have hten {X : Set (Fin r → ℤ)} {Y : Set (Idx → ℚ)} {x : Fin r → ℤ} {z : Idx → ℚ}
      (hx : x ∈ X) (hz : z ∈ Y) : tensor x z ∈ prod X Y :=
    Submodule.subset_span ⟨x, hx, z, hz, rfl⟩
  have hprod (X : Set (Fin r → ℤ)) (Y : Set (Idx → ℚ)) (hy : Y ⊆ Lat n W) :
      prod X Y ≤ T.comap J := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, _, z, hz, rfl⟩
    change J (tensor x z) ∈ T
    rw [hJ]
    exact hten (hLM x) (hy hz)
  have hproj : H ≤ T.comap J := by
    have hsub : Lat n U ⊆ Lat n W := by
      rintro _ ⟨z, hz, hx⟩
      exact ⟨z, hu hz, hx⟩
    refine sup_le (sup_le (hprod _ _ hsub) (hprod _ _ (Set.Subset.refl _))) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, ⟨j, rfl⟩, z, _, rfl⟩
    change J (tensor (j • e) z) ∈ T
    have hz : tensor 0 z = 0 := by
      funext i k
      simp [tensor, lift, Pi.smul_apply]
    rw [hJ, map_smul, hLe, smul_zero, hz]
    exact T.zero_mem
  change ((H : Set (Idx → Fin r → ℚ)) ∩ {w | ∀ i, w i ∈ S}) = (T : Set (Idx → Fin r → ℚ))
  apply Set.Subset.antisymm
  · rintro w ⟨hw, hs⟩
    have hJw : J w = w := funext fun i => hfix (w i) (hs i)
    have hmem : J w ∈ T := hproj hw
    exact hJw ▸ hmem
  · intro w hw
    constructor
    · have hle : T ≤ H := by
        refine le_sup_of_le_left (le_sup_of_le_right ?_)
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, z, hz, rfl⟩
        have hb : x ∈ B := ⟨0, by rw [horth x hx, Int.cast_zero, mul_zero]⟩
        exact hten hb hz
      exact hle hw
    · intro i
      let ev : (Idx → Fin r → ℚ) →ₗ[ℤ] (Fin r → ℚ) := LinearMap.proj i
      have hle : T ≤ (S.restrictScalars ℤ).comap ev := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, z, _, rfl⟩
        change z i • lift x ∈ S
        exact S.smul_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      exact hle hw


set_option maxHeartbeats 750000 in
private theorem specialPart (n : ℕ) (hn : 2 ≤ n) (W U V : Set (Idx → ZMod n))
    (h : Idx → ZMod n) (hv : h ∈ V) (hw : h ∉ W) (hu : (0 : Idx → ZMod n) ∈ U)
    (hs : ∀ x ∈ W, ∀ y ∈ W, x+y ∈ W) (hz : ∀ (c : ℤ) x, x ∈ W → c • x ∈ W)
    (h0 : (0 : Idx → ZMod n) ∈ W) :
    Nat.Prime n →
      let E := fun x y : Fin 4 → ℚ => x 0*y 2 - x 2*y 0 + x 1*y 3 - x 3*y 1
      let e : Fin 4 → ℤ := ![1, 0, 0, 0]
      let v : Fin 4 → ℤ := ![1, n, 0, 0]
      let M := Submodule.span ℤ {v}
      let pair := slice n W U V 4 E e M
      let lift := fun x : Fin 4 → ℤ => fun i => (x i : ℚ)
      let extra := fun i : Idx => (((h i).val : ℚ) / n) • lift v
      extra ∈ pair.1 ∧ extra ∉ pair.2 ∧ h ∈ V ∧ h ∉ W ∧
      E (lift e) (lift v) = 0 ∧ e 0 = 1 ∧ v 0 = 1 ∧
      (¬ ∃ P : (Fin 4 → ℤ) →ₗ[ℤ] (ℤ × M), P e = (1, 0) ∧ ∀ x : M, P x = (0, x)) ∧
      pair.2 ⊂ pair.1 := by
  intro hp E e v M pair lift extra
  let : Fact (Nat.Prime n) := ⟨hp⟩
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let u : Fin 4 → ℤ := ![0, 1, 0, 0]
  let z := fun i : Idx => ((h i).val : ℚ) / n
  let a := fun i : Idx => ((h i).val : ℚ)
  let ten := fun (x : Fin 4 → ℤ) (b : Idx → ℚ) => fun i => b i • lift x
  let prod := fun (X : Set (Fin 4 → ℤ)) (Y : Set (Idx → ℚ)) =>
    Submodule.span ℤ {w | ∃ x ∈ X, ∃ b ∈ Y, ten x b = w}
  let C := {x | ∃ j : ℤ, j • e = x}
  let H := prod Set.univ (Lat n U) ⊔
    prod {x | ∃ j : ℤ, E (lift e) (lift x) = (n : ℚ) * j} (Lat n W) ⊔ prod C (Lat n V)
  let S := Submodule.span ℚ (lift '' (M : Set (Fin 4 → ℤ)))
  let gen := {w | ∃ x ∈ M, ∃ b ∈ Lat n W, ten x b = w}
  have hvm : v ∈ M := Submodule.mem_span_singleton_self _
  have hem (x : Fin 4 → ℤ) (hx : x ∈ M) : E (lift e) (lift x) = 0 := by
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [E, lift, v, e]
  have hred : red n (fun i => ((h i).val : ℤ)) = h := by
    funext i
    simp [red]
  have hlz : z ∈ Lat n V := by
    refine ⟨fun i => ((h i).val : ℤ), by rw [hred]; exact hv, ?_⟩
    intro i
    simp [z]
  have hla : a ∈ Lat n U := by
    refine ⟨fun i => (n : ℤ) * (h i).val, ?_, ?_⟩
    · have ha : red n (fun i => (n : ℤ) * (h i).val) = 0 := by
        funext i
        simp [red]
      rwa [ha]
    · intro i
      simp only [a, Int.cast_mul, Int.cast_natCast]
      exact (mul_div_cancel_left₀ _ hn0).symm
  have hin : extra ∈ pair.1 := by
    change extra ∈ H ∧ ∀ i, extra i ∈ S
    constructor
    · have hsplit : extra = ten u a + ten e z := by
        funext i j
        fin_cases j <;> simp [extra, ten, u, a, e, z, lift, v, Pi.smul_apply, hn0]
      rw [hsplit]
      apply H.add_mem
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.subset_span ⟨u, Set.mem_univ _, a, hla, rfl⟩))
      · exact Submodule.mem_sup_right
          (Submodule.subset_span ⟨e, ⟨1, one_smul ℤ e⟩, z, hlz, rfl⟩)
    · intro i
      exact S.smul_mem (z i) (Submodule.subset_span ⟨v, hvm, rfl⟩)
  have hscale (k : ℤ) (b : Idx → ℚ) (hb : b ∈ Lat n W) : k • b ∈ Lat n W := by
    obtain ⟨d, hd, he⟩ := hb
    refine ⟨k • d, ?_, ?_⟩
    · have heq : red n (k • d) = k • red n d := by
        funext i
        simp [red, zsmul_eq_mul]
      rw [heq]
      exact hz k _ hd
    · intro i
      simp [zsmul_eq_mul, he, mul_div_assoc]
  have hout : extra ∉ pair.2 := by
    intro hmem
    change extra ∈ Submodule.span ℤ gen at hmem
    have hpr : (fun i => extra i 0) ∈ Lat n W := by
      refine Submodule.span_induction (p := fun w _ => (fun i => w i 0) ∈ Lat n W)
        ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨x, _, b, hb, rfl⟩
        have heq : (fun i => ten x b i 0) = (x 0) • b := by
          funext i
          simp [ten, lift, zsmul_eq_mul, mul_comm]
        rw [heq]
        exact hscale _ _ hb
      · refine ⟨0, ?_, ?_⟩
        · have heq : red n 0 = 0 := by ext; simp [red]
          rwa [heq]
        · intro i
          simp
      · intro w w' _ _ hw1 hw2
        obtain ⟨d, hd, he⟩ := hw1
        obtain ⟨d', hd', he'⟩ := hw2
        refine ⟨d + d', ?_, ?_⟩
        · have heq : red n (d + d') = red n d + red n d' := by ext; simp [red]
          rw [heq]
          exact hs _ hd _ hd'
        · intro i
          simp only [Pi.add_apply, Int.cast_add, add_div, he, he']
      · intro k w _ hw'
        exact hscale k _ hw'
    obtain ⟨d, hd, he⟩ := hpr
    have hd' : d = fun i => ((h i).val : ℤ) := by
      funext i
      have hi : ((h i).val : ℚ) / n = (d i : ℚ) / n := by
        simpa [extra, lift, v] using he i
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_natCast]
      exact ((div_left_inj₀ hn0).mp hi).symm
    rw [hd', hred] at hd
    exact hw hd
  have hsub : pair.2 ⊆ pair.1 := by
    intro w hw'
    change w ∈ Submodule.span ℤ gen at hw'
    change w ∈ H ∧ ∀ i, w i ∈ S
    refine Submodule.span_induction (p := fun w _ => w ∈ H ∧ ∀ i, w i ∈ S)
      ?_ ?_ ?_ ?_ hw'
    · rintro _ ⟨x, hx, b, hb, rfl⟩
      refine ⟨Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨x, ⟨0, by rw [hem x hx]; simp⟩, b, hb, rfl⟩)), ?_⟩
      intro i
      exact S.smul_mem (b i) (Submodule.subset_span ⟨x, hx, rfl⟩)
    · exact ⟨H.zero_mem, fun _ => S.zero_mem⟩
    · intro x y _ _ hx hy
      exact ⟨H.add_mem hx.1 hy.1, fun i => S.add_mem (hx.2 i) (hy.2 i)⟩
    · intro k x _ hx
      exact ⟨H.smul_mem k hx.1, fun i => S.smul_of_tower_mem k (hx.2 i)⟩
  refine ⟨hin, hout, hv, hw, hem v hvm, rfl, rfl, ?_,
    (Set.ssubset_iff_of_subset hsub).mpr ⟨extra, hin, hout⟩⟩
  rintro ⟨P, hPe, hPM⟩
  have heq : v = e + (n : ℤ) • u := by
    funext i
    fin_cases i <;> simp [v, e, u]
  have hv0 : (P v).1 = 0 := congrArg Prod.fst (hPM ⟨v, hvm⟩)
  have he : (1 : ℤ) + (n : ℤ) * (P u).1 = 0 := by
    rw [heq, map_add, map_smul, hPe] at hv0
    exact hv0
  have hh := congrArg (fun k : ℤ => (k : ZMod n)) he
  simp at hh


private theorem graphPart {R : Type} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R)
    (hl : B.transpose * B = -1) (hr : B * B.transpose = -1) :
  let G := fun x : Fin 4 → R => Sum.elim x (B.mulVec x)
  let W := Set.range G
  let A := fun t : R => ![-t, 0, 0, 1]
  let U := fun t : R => {z | ∃ x, dotProduct (A t) x = 0 ∧ G x = z}
  let perp := fun S : Set (Idx → R) => {z | ∀ w ∈ S, dotProduct z w = 0}
  perp W = W ∧ (∀ t u, U t = U u ↔ t = u) ∧
  ∀ t : R,
    let h := Sum.elim (A t) (0 : Fin 4 → R)
    let f := fun x : Fin 3 → R => G ![x 0, x 1, x 2, t * x 0]
    let k := fun z : (Fin 4 → R) × R => G z.1 + z.2 • h
    Function.Injective f ∧ Set.range f = U t ∧
    Function.Injective k ∧ Set.range k = perp (U t) ∧
    U t ⊆ W ∧ h ∈ perp (U t) ∧ (Nontrivial R → h ∉ W) ∧
    (0 : Idx → R) ∈ U t ∧ (∀ x ∈ W, ∀ y ∈ W, x+y ∈ W) ∧
    (∀ (c : ℤ) x, x ∈ W → c • x ∈ W) ∧ (0 : Idx → R) ∈ W := by
  intro G W A U perp
  let L := fun z : Idx → R => fun i : Fin 4 => z (Sum.inl i)
  let H := fun z : Idx → R => fun i : Fin 4 => z (Sum.inr i)
  let D := fun z : Idx → R => L z + B.transpose.mulVec (H z)
  have hg : Function.Injective G := fun _ _ he => congrArg L he
  have hdot (z : Idx → R) (x : Fin 4 → R) : dotProduct z (G x) = dotProduct (D z) x := by
    have he : Sum.elim (L z) (H z) = z := by funext i; cases i <;> rfl
    conv => lhs; rw [← he]
    simp only [G, D, sumElim_dotProduct_sumElim, add_dotProduct,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hzero (x : Fin 4 → R) : D (G x) = 0 := by
    change x + B.transpose.mulVec (B.mulVec x) = 0
    rw [Matrix.mulVec_mulVec, hl, Matrix.neg_mulVec, Matrix.one_mulVec, add_neg_cancel]
  have hW (z : Idx → R) : z ∈ W ↔ D z = 0 := by
    constructor
    · rintro ⟨x,rfl⟩
      exact hzero x
    · intro hz
      refine ⟨L z,?_⟩
      have he : L z = -B.transpose.mulVec (H z) := eq_neg_of_add_eq_zero_left hz
      have hx : B.mulVec (L z) = H z := by
        rw [he, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hr, Matrix.neg_mulVec,
          Matrix.one_mulVec, neg_neg]
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact congrFun hx i
  have ha (t : R) (x : Fin 4 → R) :
      dotProduct (A t) x = 0 ↔ x 3 = t * x 0 := by
    simp [A,dotProduct,Fin.sum_univ_succ, neg_mul, neg_add_eq_zero]
    exact eq_comm
  have hperp : perp W = W := by
    ext z
    rw [hW, ← dotProduct_eq_zero_iff]
    constructor
    · exact fun hz x => (hdot z x).symm.trans (hz _ ⟨x,rfl⟩)
    · rintro hz _ ⟨x,rfl⟩
      exact (hdot z x).trans (hz x)
  refine ⟨hperp,?_,?_⟩
  · intro t u
    refine ⟨?_,fun h => by rw [h]⟩
    intro e
    let x := ![(1 : R),0,0,t]
    have h : G x ∈ U t := ⟨x,(ha _ _).mpr (by simp [x]),rfl⟩
    rw [e] at h
    obtain ⟨y,hy,he⟩ := h
    have hxy := hg he
    subst y
    simpa [x] using (ha u x).mp hy
  intro t h f k
  have hu : U t ⊆ W := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have hh (x : Fin 4 → R) : dotProduct h (G x) = dotProduct (A t) x := by
    simp only [h,G,sumElim_dotProduct_sumElim,zero_dotProduct,add_zero]
  have hv : h ∈ perp (U t) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hh x).trans hx
  have hhead (z : (Fin 4 → R) × R) : D (k z) = z.2 • A t := by
    have he : H (k z) = H (G z.1) := by funext i; simp [H,k,h]
    have he' : L (k z) = L (G z.1) + z.2 • A t := rfl
    unfold D
    rw [he, he', add_right_comm]
    exact (congrArg (· + z.2 • A t) (hzero z.1)).trans (zero_add _)
  have z0 : G 0 = 0 := by
    funext i
    cases i <;> simp [G]
  refine ⟨?_,?_,?_,?_,hu,hv,?_,⟨0,dotProduct_zero _,z0⟩,?_,?_,⟨0,z0⟩⟩
  · intro x y he
    have hw := hg he
    funext i
    fin_cases i
    · exact congrFun hw 0
    · exact congrFun hw 1
    · exact congrFun hw 2
  · ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(ha t ![x 0,x 1,x 2,t*x 0]).mpr rfl,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨![x 0,x 1,x 2],congrArg G ?_⟩
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact ((ha t x).mp hx).symm
  · intro x y he
    have hxy : x.2 = y.2 := by
      have eq := congrArg D he
      rw [hhead,hhead] at eq
      simpa [A] using congrFun eq 3
    refine Prod.ext ?_ hxy
    unfold k at he
    rw [hxy] at he
    exact hg (add_right_cancel he)
  · ext z
    constructor
    · rintro ⟨x,rfl⟩ w hw
      have hp : G x.1 ∈ perp W := hperp.symm ▸ (show G x.1 ∈ W from ⟨_,rfl⟩)
      rw [show k x = G x.1 + x.2 • h from rfl, add_dotProduct, smul_dotProduct,
        hp w (hu hw),hv w hw,smul_zero,zero_add]
    · intro hz
      let r := D z 3
      have ht (x : Fin 4 → R) (he : x 3 = t * x 0) : dotProduct (D z) x = 0 :=
        (hdot z x).symm.trans (hz _ ⟨x,(ha _ _).mpr he,rfl⟩)
      have e₀ := ht ![1,0,0,t] (by simp)
      have e₁ := ht ![0,1,0,0] (by simp)
      have e₂ := ht ![0,0,1,0] (by simp)
      simp [dotProduct,Fin.sum_univ_succ] at e₀ e₁ e₂
      have he : D z = r • A t := by
        funext i
        fin_cases i <;> simp [r,A,e₁,e₂]
        linear_combination e₀
      have hh' : D (z - r • h) = 0 := by
        have heL : L (z - r • h) = L z - r • A t := rfl
        have heH : H (z - r • h) = H z := by funext i; simp [H,h]
        unfold D
        rw [heL,heH,sub_add_eq_add_sub,← he]
        exact sub_self _
      obtain ⟨x,hx⟩ := (hW _).mpr hh'
      exact ⟨(x,r),show G x + r • h = z by rw [hx, sub_add_cancel]⟩
  · intro hn hw
    have hh' := (hW _).mp hw
    have he : D h = A t := by
      change A t + B.transpose.mulVec 0 = A t
      rw [Matrix.mulVec_zero,add_zero]
    rw [he] at hh'
    simpa [A] using congrFun hh' 3
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨x+y,by funext i; cases i <;> simp [G,Matrix.mulVec_add]⟩
  · rintro c _ ⟨x,rfl⟩
    refine ⟨c • x,?_⟩
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (Matrix.mulVec_smul B c x) i

set_option maxHeartbeats 650000 in
private theorem latticePart :
(∀ (n : ℕ) (a b c d : ℤ), 2 ≤ n → a^2 + b^2 + c^2 + d^2 = (n : ℤ) - 1 →
  let R := ZMod n
  let I := Fin 4 ⊕ Fin 4
  let B := (!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a] : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → R)
  let G := fun x : Fin 4 → R => Sum.elim x (B.mulVec x)
  let W := Set.range G
  let A := fun t : R => ![-t, 0, 0, 1]
  let U := fun t : R => {z | ∃ x, dotProduct (A t) x = 0 ∧ G x = z}
  let perp := fun S : Set (I → R) => {z | ∀ w ∈ S, dotProduct z w = 0}
  perp W = W ∧ (∀ t u, U t = U u ↔ t = u) ∧
  ∀ t : R,
    let h := Sum.elim (A t) (0 : Fin 4 → R)
    let f := fun x : Fin 3 → R => G ![x 0, x 1, x 2, t * x 0]
    let k := fun z : (Fin 4 → R) × R => G z.1 + z.2 • h
    Function.Injective f ∧ Set.range f = U t ∧
    Function.Injective k ∧ Set.range k = perp (U t) ∧
    let red := fun z : I → ℤ => fun i => (z i : R)
    let Λ := fun S : Set (I → R) => {x : I → ℚ | ∃ z : I → ℤ, red z ∈ S ∧ ∀ i, x i = (z i : ℚ) / n}
    let slice := fun (r : ℕ) (E : (Fin r → ℚ) → (Fin r → ℚ) → ℚ)
        (e : Fin r → ℤ) (M : Submodule ℤ (Fin r → ℤ)) =>
      let lift := fun x : Fin r → ℤ => fun i => (x i : ℚ)
      let tensor := fun (x : Fin r → ℤ) (z : I → ℚ) => fun i => z i • lift x
      let prod := fun (X : Set (Fin r → ℤ)) (Y : Set (I → ℚ)) =>
        Submodule.span ℤ {w | ∃ x ∈ X, ∃ z ∈ Y, tensor x z = w}
      let C := {x | ∃ j : ℤ, j • e = x}
      let H := prod Set.univ (Λ (U t)) ⊔ prod {x | ∃ j : ℤ, E (lift e) (lift x) = ((n : ℚ) * j)} (Λ W) ⊔
        prod C (Λ (perp (U t)))
      let S := Submodule.span ℚ (lift '' (M : Set (Fin r → ℤ)))
      ((H : Set (I → Fin r → ℚ)) ∩ {w | ∀ i, w i ∈ S}, (prod M (Λ W) : Set (I → Fin r → ℚ)))
    (∀ (r : ℕ) (E : LinearMap.BilinForm ℚ (Fin r → ℚ)) (e : Fin r → ℤ)
        (M : Submodule ℤ (Fin r → ℤ)), E.IsAlt → E.Nondegenerate →
      let lift := fun x : Fin r → ℤ => fun i => (x i : ℚ)
      (∀ x y, ∃ z : ℤ, E (lift x) (lift y) = z) →
      (∀ x ∈ M, E (lift e) (lift x) = 0) →
      (∃ P : (Fin r → ℤ) →ₗ[ℤ] (ℤ × M), P e = (1, 0) ∧ ∀ x : M, P x = (0, x)) →
      let pair := slice r (fun x y => E x y) e M
      pair.1 = pair.2) ∧
    (Nat.Prime n →
      let E := fun x y : Fin 4 → ℚ => x 0*y 2 - x 2*y 0 + x 1*y 3 - x 3*y 1
      let e : Fin 4 → ℤ := ![1, 0, 0, 0]
      let v : Fin 4 → ℤ := ![1, n, 0, 0]
      let M := Submodule.span ℤ {v}
      let pair := slice 4 E e M
      let lift := fun x : Fin 4 → ℤ => fun i => (x i : ℚ)
      let extra := fun i : I => (((h i).val : ℚ) / n) • lift v
      extra ∈ pair.1 ∧ extra ∉ pair.2 ∧ h ∈ perp (U t) ∧ h ∉ W ∧
      E (lift e) (lift v) = 0 ∧ e 0 = 1 ∧ v 0 = 1 ∧
      (¬ ∃ P : (Fin 4 → ℤ) →ₗ[ℤ] (ℤ × M), P e = (1, 0) ∧ ∀ x : M, P x = (0, x)) ∧
      pair.2 ⊂ pair.1)) := by
  intro n a b c d hn he R I B G W A U perp
  let Z : Matrix (Fin 4) (Fin 4) ℤ := !![a,-b,-c,-d; b,a,-d,c; c,d,a,-b; d,-c,b,a]
  let φ : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) R :=
    (Int.castRingHom (ZMod n)).mapMatrix
  have hgram : Z.transpose * Z = (n : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) - 1 ∧
      Z * Z.transpose = (n : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) - 1 :=
    gramB n a b c d (by omega) he
  have heq : φ ((n : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) - 1) = -1 := by
    rw [map_sub, map_zsmul, map_one]
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, zsmul_eq_mul]
    change ((n : ℤ) : ZMod n) * _ - _ = _
    rw [Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_sub]
  have hl : B.transpose * B = -1 := by
    change φ Z.transpose * φ Z = -1
    rw [← map_mul, hgram.1, heq]
  have hr : B * B.transpose = -1 := by
    change φ Z * φ Z.transpose = -1
    rw [← map_mul, hgram.2, heq]
  obtain ⟨hp,hu,ht⟩ := graphPart B hl hr
  refine ⟨hp,hu,?_⟩
  intro t h f k
  obtain ⟨hf,hf',hk,hk',huW,hv,hw,huz,hs,hc,hwz⟩ := ht t
  refine ⟨hf,hf',hk,hk',?_⟩
  intro red₀ Λ slice₀
  let _ : Fact (1 < n) := ⟨hn⟩
  exact ⟨generalPart n hn W (U t) (perp (U t)) huW,
    specialPart n hn W (U t) (perp (U t)) h hv (hw (inferInstance : Nontrivial (ZMod n))) huz hs hc hwz⟩

end Zarhin194

open Zarhin194 in
theorem Conjectures.Erdos.Merel2dZarhinSliceLatticeIdentity : (
(∀ (m : ℕ) (a b c d : ℤ), 1 ≤ m → a^2 + b^2 + c^2 + d^2 = (m : ℤ) - 1 →
  let B : Matrix (Fin 4) (Fin 4) ℤ := !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]
  let D : Matrix (Fin 4) (Fin 4) ℤ := (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)
  let Q := Matrix.fromBlocks 1 B B.transpose D
  let N := Matrix.fromBlocks D (-B) (-B.transpose) 1
  B.transpose * B = D - 1 ∧ B * B.transpose = D - 1 ∧
  Q * N = 1 ∧ N * Q = 1 ∧ Q.det = 1 ∧
  ∀ x y : Fin 4 → ℝ,
    let v := Sum.elim x y
    let q := dotProduct v ((Q.map (Int.cast : ℤ → ℝ)).mulVec v)
    let w := (B.map (Int.cast : ℤ → ℝ)).mulVec y
    q = (∑ i, (x i + w i)^2) + ∑ i, (y i)^2 ∧
    0 ≤ q ∧ ((x, y) ≠ (0, 0) → 0 < q)) ∧
(∀ (g : ℕ) (E : LinearMap.BilinForm ℤ (Fin (2*g) → ℤ))
    (v : Fin (2*g) → ℤ) (δ : ℤ), 2 ≤ g → E.IsAlt → E.Nondegenerate →
  (∃ f : (Fin (2*g) → ℤ) →ₗ[ℤ] ℤ, f v = 1) → 0 < δ →
  (∀ z : ℤ, (∃ w, E v w = z) ↔ δ ∣ z) →
  let integral := fun r : ℚ => ∃ z : ℤ, r = z
  ∀ x y : Fin 4 → ℚ,
    ((∀ i k, integral (x i * v k)) ∧ (∀ i w, integral (y i * E v w))) ↔
    (∃ u w : Fin 4 → ℤ, (∀ i, x i = u i) ∧ (∀ i, y i = (w i : ℚ) / δ))) ∧
(∀ (n : ℕ) (a b c d : ℤ), 2 ≤ n → a^2 + b^2 + c^2 + d^2 = (n : ℤ) - 1 →
  let R := ZMod n
  let I := Fin 4 ⊕ Fin 4
  let B := (!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a] : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → R)
  let G := fun x : Fin 4 → R => Sum.elim x (B.mulVec x)
  let W := Set.range G
  let A := fun t : R => ![-t, 0, 0, 1]
  let U := fun t : R => {z | ∃ x, dotProduct (A t) x = 0 ∧ G x = z}
  let perp := fun S : Set (I → R) => {z | ∀ w ∈ S, dotProduct z w = 0}
  perp W = W ∧ (∀ t u, U t = U u ↔ t = u) ∧
  ∀ t : R,
    let h := Sum.elim (A t) (0 : Fin 4 → R)
    let f := fun x : Fin 3 → R => G ![x 0, x 1, x 2, t * x 0]
    let k := fun z : (Fin 4 → R) × R => G z.1 + z.2 • h
    Function.Injective f ∧ Set.range f = U t ∧
    Function.Injective k ∧ Set.range k = perp (U t) ∧
    let red := fun z : I → ℤ => fun i => (z i : R)
    let Λ := fun S : Set (I → R) => {x : I → ℚ | ∃ z : I → ℤ, red z ∈ S ∧ ∀ i, x i = (z i : ℚ) / n}
    let slice := fun (r : ℕ) (E : (Fin r → ℚ) → (Fin r → ℚ) → ℚ)
        (e : Fin r → ℤ) (M : Submodule ℤ (Fin r → ℤ)) =>
      let lift := fun x : Fin r → ℤ => fun i => (x i : ℚ)
      let tensor := fun (x : Fin r → ℤ) (z : I → ℚ) => fun i => z i • lift x
      let prod := fun (X : Set (Fin r → ℤ)) (Y : Set (I → ℚ)) =>
        Submodule.span ℤ {w | ∃ x ∈ X, ∃ z ∈ Y, tensor x z = w}
      let C := {x | ∃ j : ℤ, j • e = x}
      let H := prod Set.univ (Λ (U t)) ⊔ prod {x | ∃ j : ℤ, E (lift e) (lift x) = ((n : ℚ) * j)} (Λ W) ⊔
        prod C (Λ (perp (U t)))
      let S := Submodule.span ℚ (lift '' (M : Set (Fin r → ℤ)))
      ((H : Set (I → Fin r → ℚ)) ∩ {w | ∀ i, w i ∈ S}, (prod M (Λ W) : Set (I → Fin r → ℚ)))
    (∀ (r : ℕ) (E : LinearMap.BilinForm ℚ (Fin r → ℚ)) (e : Fin r → ℤ)
        (M : Submodule ℤ (Fin r → ℤ)), E.IsAlt → E.Nondegenerate →
      let lift := fun x : Fin r → ℤ => fun i => (x i : ℚ)
      (∀ x y, ∃ z : ℤ, E (lift x) (lift y) = z) →
      (∀ x ∈ M, E (lift e) (lift x) = 0) →
      (∃ P : (Fin r → ℤ) →ₗ[ℤ] (ℤ × M), P e = (1, 0) ∧ ∀ x : M, P x = (0, x)) →
      let pair := slice r (fun x y => E x y) e M
      pair.1 = pair.2) ∧
    (Nat.Prime n →
      let E := fun x y : Fin 4 → ℚ => x 0*y 2 - x 2*y 0 + x 1*y 3 - x 3*y 1
      let e : Fin 4 → ℤ := ![1, 0, 0, 0]
      let v : Fin 4 → ℤ := ![1, n, 0, 0]
      let M := Submodule.span ℤ {v}
      let pair := slice 4 E e M
      let lift := fun x : Fin 4 → ℤ => fun i => (x i : ℚ)
      let extra := fun i : I => (((h i).val : ℚ) / n) • lift v
      extra ∈ pair.1 ∧ extra ∉ pair.2 ∧ h ∈ perp (U t) ∧ h ∉ W ∧
      E (lift e) (lift v) = 0 ∧ e 0 = 1 ∧ v 0 = 1 ∧
      (¬ ∃ P : (Fin 4 → ℤ) →ₗ[ℤ] (ℤ × M), P e = (1, 0) ∧ ∀ x : M, P x = (0, x)) ∧
      pair.2 ⊂ pair.1))) := by
  exact ⟨gramPart, integralPart, latticePart⟩
