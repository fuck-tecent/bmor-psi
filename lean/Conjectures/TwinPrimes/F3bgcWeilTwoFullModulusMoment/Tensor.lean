import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Entries
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Split

namespace FullMoment.Germ
open Dwork Finset TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] {k : ℕ} {r s : Radius}

lemma pi_total (f : Fin k → A → K)
    (h : Summable (fun j : Fin k → A => ∏ i, f i (j i))) :
    (∑' j : Fin k → A, ∏ i, f i (j i)) = ∏ i, ∑' x, f i x := by
  induction k with
  | zero => rw [tsum_fintype]; simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
    have he : Summable (fun j : A × (Fin k → A) =>
        f 0 j.1 * ∏ i : Fin k, f i.succ (j.2 i)) := by
      refine (e.summable_iff.mpr h).congr ?_
      rintro ⟨x,y⟩
      simp only [e,Function.comp_apply,Fin.prod_univ_succ,Fin.consEquiv_apply,
        Fin.cons_zero,Fin.cons_succ]
    rw [← e.tsum_eq, Fin.prod_univ_succ]
    refine Eq.trans ?_ (he.tsum_prod.trans ?_)
    · refine tsum_congr ?_
      rintro ⟨x,y⟩
      simp only [e,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    · by_cases h0 : ∀ x, f 0 x = 0
      · simp [h0]
      obtain ⟨x,hx⟩ := not_forall.mp h0
      have ht : Summable (fun j : Fin k → A => ∏ i : Fin k, f i.succ (j i)) := by
        refine ((he.prod_factor x).mul_left (f 0 x)⁻¹).congr ?_
        exact fun j => inv_mul_cancel_left₀ hx _
      simp_rw [tsum_mul_left, tsum_mul_right, ih (fun i => f i.succ) ht]

abbrev Dual (I : Type) [Fintype I] (r : Radius) := TSeries 3 I r →L[K] K

lemma dual_expand (l : Dual I r) (x : TSeries 3 I r) :
    HasSum (fun u => x u * l (basic 3 r u)) (l x) := by
  have he (u) : WeightedC0.single (w := rad 3 r) u (x u) = x u • basic 3 r u := by
    simpa only [basic,mul_one] using (WeightedC0.single_smul (w := rad 3 r) u (x u) 1)
  have hs := l.hasSum (WeightedC0.hasSum_single x)
  simp only [he, map_smul, smul_eq_mul] at hs
  exact hs

lemma dual_ext {l f : Dual I r} (h : ∀ u, l (basic 3 r u) = f (basic 3 r u)) :
    l = f := by
  ext x
  have hs := dual_expand l x
  simp only [h] at hs
  exact hs.unique (dual_expand f x)

lemma dual_exists (a : Index I → K) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ u, ‖a u‖ ≤ C * (rad 3 r u).1) :
    ∃ l : Dual I r, ∀ u, l (basic 3 r u) = a u := by
  let T (u : Index I) : TSeries 3 I r := WeightedC0.single 0 (a u)
  have h (u) : ‖T u‖ ≤ C * (rad 3 r u).1 := by
    rw [show T u = _ from rfl, WeightedC0.norm_single]
    simpa [rad,total] using ha u
  refine ⟨(WeightedC0.coordCLM 0).comp (WeightedC0.mkCLM T C hC h),fun u => ?_⟩
  simp [basic,T]

def faceIndex (j : Fin k → Index I) : Index (Option (Fin k × I)) :=
  fun i => i.elim 0 (fun l => j l.1 l.2)

omit [Fintype I] in
lemma faceIndex_inj : Function.Injective (faceIndex (I := I) (k := k)) :=
  fun _ _ h => funext fun i => funext fun l => congrFun h (some (i,l))

omit [Fintype I] in
lemma faceIndex_range (u : Index (Option (Fin k × I))) (hu : u none = 0) :
    u ∈ Set.range (faceIndex (I := I) (k := k)) := by
  refine ⟨rowOf (rest u),?_⟩
  funext i
  cases i with
  | none => exact hu.symm
  | some p => rfl

lemma rad_blocks (s : Radius) (u : Index (Option (Fin k × I))) (hu : u none = 0) :
    (rad 3 s u).1 = ∏ i, (rad 3 s (rowOf (rest u) i)).1 := by
  simp only [rad, total, Fintype.sum_option,hu,zero_add,Fintype.sum_prod_type,
    rowOf,rest,mul_sum, prod_pow_eq_pow_sum]

def faceValue (k : ℕ) (l : Dual I r) (u : Index (Option (Fin k × I))) : K :=
  if u none = 0 then ∏ i, l (basic 3 r (rowOf (rest u) i)) else 0

lemma faceDual_exists (k : ℕ) (l : Dual I r) :
    ∃ L : Dual (Option (Fin k × I)) r, ∀ u, L (basic 3 r u) = faceValue k l u := by
  refine dual_exists _ (‖l‖^k) (by positivity) ?_
  intro u
  unfold faceValue
  split
  next h =>
    rw [norm_prod,rad_blocks r u h]
    have hl := prod_le_prod₀ (s := (univ : Finset (Fin k))) (fun _ _ => norm_nonneg _)
      (fun i _ => l.le_opNorm (basic 3 r (rowOf (rest u) i)))
    simpa only [norm_basic,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using hl
  next =>
    rw [norm_zero]
    exact mul_nonneg (by positivity) (rad 3 r u).2.le

end
end FullMoment.Germ

namespace FullMoment.Germ
open Dwork Finset TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {k : ℕ} {r : Radius}
    {l : Dual I r} {L : Dual (Option (Fin k × I)) r}

lemma faceColumn (h : ∀ u, L (basic 3 r u) = faceValue k l u)
    (x : TSeries 3 (Option (Fin k × I)) r) :
    HasSum (fun j : Fin k → Index I =>
      x (faceIndex j) * ∏ i, l (basic 3 r (j i))) (L x) := by
  have hs := dual_expand L x
  have hz (u : Index (Option (Fin k × I)))
      (hu : u ∉ Set.range (faceIndex (I := I) (k := k))) : x u * L (basic 3 r u) = 0 := by
    rw [h, faceValue, ite_eq_right (fun he => hu (faceIndex_range u he)),mul_zero]
  have ht := (faceIndex_inj.hasSum_iff hz).mpr hs
  simp only [h,faceValue] at ht
  exact ht

lemma faceTensor (h : ∀ u, L (basic 3 r u) = faceValue k l u)
    (x : TSeries 3 (Option (Fin k × I)) r)
    (a : Fin k → TSeries 3 I r)
    (hx : ∀ j : Fin k → Index I, x (faceIndex j) = ∏ i, a i (j i)) :
    L x = ∏ i, l (a i) := by
  let f (i : Fin k) (j : Index I) := a i j * l (basic 3 r j)
  have hh : HasSum (fun j : Fin k → Index I => ∏ i, f i (j i)) (L x) := by
    simp only [f, prod_mul_distrib]
    simpa only [hx] using faceColumn h x
  rw [← hh.tsum_eq, pi_total f hh.summable]
  exact prod_congr rfl fun i _ => (dual_expand l (a i)).tsum_eq

lemma faceZero (h : ∀ u, L (basic 3 r u) = faceValue k l u)
    (x : TSeries 3 (Option (Fin k × I)) r)
    (hx : ∀ j : Fin k → Index I, x (faceIndex j) = 0) : L x = 0 := by
  rw [← (faceColumn h x).tsum_eq]
  simp [hx]

lemma faceNonzero (h : ∀ u, L (basic 3 r u) = faceValue k l u) (hl : l ≠ 0) :
    L ≠ 0 := by
  have hn : ∃ u, l (basic 3 r u) ≠ 0 := by
    by_contra! he
    exact hl (dual_ext fun u => he u)
  obtain ⟨u,hu⟩ := hn
  have he : L (basic 3 r (faceIndex (fun _ : Fin k => u))) = (l (basic 3 r u))^k := by
    rw [h,faceValue,ite_eq_left (by rfl)]
    change (∏ _ : Fin k, l (basic 3 r u)) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  intro hz
  rw [hz,zero_apply] at he
  exact pow_ne_zero k hu he.symm

lemma leftPower (F : Op 3 I r) (z : K) (h : ∀ x, z * l (F x) = l x)
    (d : ℕ) (x : TSeries 3 I r) : z^d * l ((F^d) x) = l x := by
  induction d with
  | zero => rw [pow_zero,pow_zero,one_mul]; rfl
  | succ d ih =>
    rw [pow_succ,pow_succ',mul_assoc]
    exact (congrArg (z^d * ·) (h ((F^d) x))).trans ih

theorem faceEigen (h : ∀ u, L (basic 3 r u) = faceValue k l u)
    (F : Op 3 I r) (G : Op 3 (Option (Fin k × I)) r) (d : ℕ) (z : K)
    (hf : ∀ x, z * l (F x) = l x)
    (hg : ∀ (u v : Index (Option (Fin k × I))), v none = 0 →
      matrixEntry G v u = if u none = 0 then
        ∏ i, matrixEntry (F^d) (rowOf (rest v) i) (rowOf (rest u) i) else 0) :
    ∀ x, (z^k)^d * L (G x) = L x := by
  suffices H : (z^k)^d • (L.comp G) = L by
    exact fun x => DFunLike.congr_fun H x
  apply dual_ext
  intro u
  change (z^k)^d * L (G (basic 3 r u)) = _
  rw [h,faceValue]
  split
  next hu =>
    let a (i : Fin k) := (F^d) (basic 3 r (rowOf (rest u) i))
    have ha (j : Fin k → Index I) : G (basic 3 r u) (faceIndex j) = ∏ i, a i (j i) := by
      change matrixEntry G (faceIndex j) u = _
      rw [hg _ _ rfl,ite_eq_left hu]
      rfl
    have hz : (z^k)^d = ∏ _i : Fin k, z^d := by
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul,mul_comm k d]
    rw [faceTensor h _ a ha,hz,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => leftPower F z hf d _
  next hu =>
    have ha (j : Fin k → Index I) : G (basic 3 r u) (faceIndex j) = 0 :=
      (hg u (faceIndex j) rfl).trans (ite_eq_right hu)
    rw [faceZero h _ ha, mul_zero]

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

theorem Model.mult_unique {v : ℕ → ℤ} (M N : Model v) {z : K} (hz : z ≠ 0) :
    M.mult z = N.mult z := by
  have h := (N.diff.poles N.g0 N.h0 N.entG N.entH z hz).sub
    (M.diff.poles M.g0 M.h0 M.entG M.entH z hz)
  apply sub_eq_zero.mp
  apply atom_pole hz
  convert h using 1
  simp only [Model.mult, scale_atom z (_-_ : ℤ), scale_atom z (weight _ _ _),
    Int.cast_sub, map_sub, sub_mul]
  abel

variable {r : Radius} {I J : Type} [Fintype I] [Fintype J]
    {a : J → FF 3 1 1} {W : J → Index I}

lemma period_operator (R : Realization (by decide : 0 < 1) a W r) {d : ℕ} (hd : 0 < d) :
    ∃ f : Expansion 3 I r, f.realizes d (fun j => lift 3 1 1 (a j)) W ∧
      ∀ T, f.operator hd T univ = (R.op T univ)^d := by
  obtain ⟨f,hf,h⟩ := R.realizes.iterate (by decide : Odd 3)
    (fun j n hn => fixed_base (by decide : 0 < 1) hn _) (by decide) hd
  rw [one_mul] at hf
  refine ⟨f,hf,fun T => ?_⟩
  have he := h T univ
  simp only [Realization.op, Reduction.L, card_univ, Nat.sub_self, mul_zero, pow_zero, one_smul]
  simpa only [one_mul] using he

lemma top_block_entries {A : Type} [Fintype A] {k d : ℕ} {hd : 0 < d} {s : Radius}
    {y : A → FF 3 d 1} {V : A → Index (Option (Fin k × I))}
    (R : Realization (by decide : 0 < 1) a W r) (Z : Realization hd y V s)
    (T : Finset I) (H : Finset (Option (Fin k × I)))
    (he : ∀ x : Fin k × I → K, ClosedPoint x → Z.e.eval (extension0 x) =
      ∏ i : Fin k, ∏ j, Expansion.split 3 d (lift 3 1 1 (a j) *
        mon (W j) (fun l => x (i,l))))
    (hB : digit (3^d) H (univ.erase none) none = 0)
    (hb : ∀ i, rowOf (rest (digit (3^d) H (univ.erase none))) i = digit (3^d) T univ)
    (u v : Index (Option (Fin k × I))) (hv : v none = 0) :
    matrixEntry (Z.logOp H none univ) v u = if u none = 0 then
      ∏ i, matrixEntry ((R.op T univ)^d) (rowOf (rest v) i) (rowOf (rest u) i)
    else 0 := by
  obtain ⟨f,hf,hop⟩ := period_operator R hd
  have hg (x : Fin k × I → K) (hx : ClosedPoint x) :
      Z.e.eval (extension0 x) = ∏ i : Fin k, f.eval (fun l => x (i,l)) := by
    rw [he x hx]
    refine prod_congr rfl fun i _ => ?_
    exact (hf.2 (fun l => x (i,l)) (fun l => hx (i,l))).symm
  have ht : Z.logOp H none univ = Z.e.operator hd H (univ.erase none) := by
    rw [Realization.logOp,Reduction.logL,card_univ,Nat.sub_self,mul_zero,pow_zero,one_smul]
    apply congrArg (Z.e.operator hd H)
    ext i
    simp
  rw [ht]
  have h := factored_entry f Z.e (p_le 3 hd) hf.1 Z.realizes.1 hg _ _ u v hB hb hv
  refine h.trans ?_
  change (if u none = 0 then ∏ i,
    matrixEntry (f.operator hd T univ) (rowOf (rest v) i) (rowOf (rest u) i) else 0) = _
  rw [hop T]

end
end FullMoment.Germ

namespace FullMoment
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment.Germ
open scoped Classical
noncomputable section
variable {d r k M : ℕ} {b : Fin (2*r) → Poly} {Δ : Poly}
    {c : FF 3 d 1} {hd : 0 < d} {ρ σ : Radius}

theorem split_top_entry (R : SixReal b Δ ρ) (Z : SplitReal b Δ k M c hd σ)
    (u v : Index (Option (ChainBlock k))) (hv : v none = 0) :
    matrixEntry (Z.logOp (chainPlusMask k) none univ) v u =
      if u none = 0 then
        ∏ i, matrixEntry ((R.op sixMask univ)^d) (rowOf (rest v) i) (rowOf (rest u) i)
      else 0 := by
  refine top_block_entries R Z sixMask (chainPlusMask k) (splitReal_zero Z) ?_ ?_ u v hv
  · simp [digit,chainPlusMask]
  · intro i
    funext l
    simp [rowOf,rest,digit,chainPlusMask,chainBodyMask]

end
end FullMoment
