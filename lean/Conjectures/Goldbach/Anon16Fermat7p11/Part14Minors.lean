import Conjectures.Goldbach.Anon16Fermat7p11.Part13HeightFrame

noncomputable section
namespace F711.HeightData.Pair
open Polynomial Filter Valuative Matrix

namespace Complement
variable {d m : ℕ}

def cut (k m : ℕ) (i : ℕ) : ℕ := if i < k then i else m + i

def shuffle (k : ℕ) (hk : k ≤ d) :
    Fin d ⊕ Fin m ≃ Fin (d + m) :=
  let f : Fin d ⊕ Fin m → Fin (d+m) := Sum.elim
    (fun i => ⟨cut k m i, by unfold cut; split <;> omega⟩)
    (fun i => ⟨k + i, by omega⟩)
  Equiv.ofBijective f (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    rintro (i|i) (j|j) h <;> have e := congrArg Fin.val h <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, cut] at e <;>
      (try split_ifs at e) <;> first | omega | congr 1; exact Fin.ext (by omega))

def toe (u : K[X]) (k m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => (X ^ i.val * u).coeff (k+j.val)

def remMat (u : K[X]) (s : Fin d → ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => ((X ^ s i) %ₘ u).coeff j.val

def blocks (u : K[X]) (s : Fin d → ℕ) (m : ℕ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) K :=
  Matrix.of fun i j => (Sum.elim (fun i => X ^ s i)
    (fun i : Fin m => X ^ i.val * u) i).coeff (finSumFinEquiv j).val

def changeMat (u : K[X]) (d m : ℕ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) K :=
  Matrix.of fun i j => Sum.elim
    (fun j : Fin d => ((X ^ (finSumFinEquiv i).val) %ₘ u).coeff j.val)
    (fun j : Fin m => if i = Sum.inr j then 1 else 0) j

theorem change_det {u : K[X]} (hu : u.Monic) (hd : u.natDegree = d) :
    (changeMat u d m).det = 1 := by
  let B : Matrix (Fin m) (Fin d) K :=
    Matrix.of fun i j => ((X ^ (d+i.val)) %ₘ u).coeff j.val
  have h : changeMat u d m = fromBlocks 1 0 B 1 := by
    ext (i|i) (j|j)
    · have hm : (X ^ i.val : K[X]) %ₘ u = X ^ i.val := by
        apply (modByMonic_eq_self_iff hu).mpr
        rw [degree_X_pow, degree_eq_natDegree hu.ne_zero, hd]
        exact_mod_cast i.isLt
      simp [changeMat, hm, coeff_X_pow, Matrix.one_apply, Fin.ext_iff, eq_comm]
    · simp [changeMat]
    · simp [changeMat,B]
    · simp [changeMat,Matrix.one_apply]
  rw [h,det_fromBlocks_zero₁₂,det_one,det_one,mul_one]

theorem rem_expansion (u w : K[X]) (hw : w.natDegree < d + m) (j : ℕ) :
    (∑ i : Fin d ⊕ Fin m, w.coeff (finSumFinEquiv i).val *
      ((X ^ (finSumFinEquiv i).val) %ₘ u).coeff j) = (w %ₘ u).coeff j := by
  have eq : (∑ i : Fin d ⊕ Fin m, w.coeff (finSumFinEquiv i).val •
      (X ^ (finSumFinEquiv i).val : K[X])) = w := by
    ext l
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_smul, smul_eq_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hl : l < d + m
    · obtain ⟨i,hi⟩ := (finSumFinEquiv (m := d) (n := m)).surjective ⟨l,hl⟩
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro t _ ht
        exact if_neg fun e => ht (finSumFinEquiv.injective (Fin.ext
          (by rw [hi]; exact e.symm)))
      · simp
    rw [coeff_eq_zero_of_natDegree_lt (by omega : w.natDegree < l)]
    exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have hh := congrArg ((lcoeff K j).comp (modByMonicHom u)) eq
  simp only [map_sum, map_smul, LinearMap.comp_apply, lcoeff_apply, modByMonicHom_apply,
    smul_eq_mul] at hh
  exact hh

theorem toe_det {u : K[X]} (hu : u.Monic) (hd : u.natDegree = d) :
    (toe u d m).det = 1 := by
  have hl : (toe u d m).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    rw [toe,of_apply,coeff_X_pow_mul',if_pos (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [det_of_isLowerTriangular _ hl]
  exact Finset.prod_eq_one fun i _ => by
    rw [toe, of_apply, coeff_X_pow_mul, ← hd]
    exact hu.coeff_natDegree

theorem blocks_det {u : K[X]} (hu : u.Monic) (hd : u.natDegree = d)
    (s : Fin d → ℕ) (hs : ∀ i, s i < d + m) :
    (blocks u s m).det = (remMat u s).det := by
  let B : Matrix (Fin d) (Fin m) K := Matrix.of fun i j =>
    (X ^ s i : K[X]).coeff (d + j.val)
  have he : blocks u s m * changeMat u d m = fromBlocks (remMat u s) B 0 (toe u d m) := by
    ext (i|i) (j|j)
    · simp only [Matrix.mul_apply, blocks, changeMat, of_apply, Sum.elim_inl,
        fromBlocks_apply₁₁, remMat]
      apply rem_expansion
      simpa using hs i
    · simp [Matrix.mul_apply,blocks,changeMat,B]; rfl
    · simp only [Matrix.mul_apply, blocks, changeMat, of_apply, Sum.elim_inl, Sum.elim_inr,
        fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [rem_expansion _ _ (by
        rw [natDegree_mul (by simp) hu.ne_zero,natDegree_X_pow,hd]; omega),
        (modByMonic_eq_zero_iff_dvd hu).mpr (dvd_mul_left _ _), coeff_zero]
    · simp [Matrix.mul_apply,blocks,changeMat,toe]
  have hh := congrArg Matrix.det he
  rw [det_mul,change_det hu hd,mul_one,det_fromBlocks_zero₂₁,toe_det hu hd,mul_one] at hh
  exact hh

theorem complement {u : K[X]} (hu : u.Monic) (hd : u.natDegree = d)
    (k : ℕ) (hk : k ≤ d) (m : ℕ) :
    (remMat u (fun i : Fin d => cut k m i)).det ^ 2 = (toe u k m).det ^ 2 := by
  let e := shuffle (m := m) k hk
  let σ := e.trans finSumFinEquiv.symm
  let s : Fin d → ℕ := fun i => cut k m i
  let B : Matrix (Fin m) (Fin d) K := Matrix.of fun i j => (X ^ i.val * u).coeff (s j)
  have he (j) : (finSumFinEquiv (σ j)).val = (e j).val := by simp [σ]
  have eq : (blocks u s m).submatrix id σ = fromBlocks 1 0 B (toe u k m) := by
    ext (i|i) (j|j) <;> simp only [Matrix.submatrix_apply,blocks,Matrix.of_apply,id_eq,he,
      Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂]
    · rw [coeff_X_pow,Matrix.one_apply]
      have h : (e (.inl j)).val = s i ↔ i = j := by
        change (e (.inl j)).val = (e (.inl i)).val ↔ _
        simp [← Fin.ext_iff,eq_comm]
      simp only [h]
    · rw [coeff_X_pow,Matrix.zero_apply]
      apply if_neg
      intro h
      exact Sum.inr_ne_inl (e.injective (Fin.ext h) : Sum.inr j = Sum.inl i)
    · rfl
    · rfl
  have hh := congrArg Matrix.det eq
  have hs : ∀ i, s i < d + m := fun i => (e (.inl i)).isLt
  rw [det_permute',blocks_det hu hd s hs,det_fromBlocks_zero₁₂,det_one,one_mul] at hh
  rw [← hh,mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,s]


theorem perm_drop {σ : Equiv.Perm (Fin m)} (h : σ ≠ 1) :
    ∃ i, σ i < i := by
  by_contra! hn
  apply h
  apply Equiv.ext
  intro i
  apply le_antisymm _ (hn i)
  by_contra! hi
  have hh : ∑ i : Fin m, i.val < ∑ i : Fin m, (σ i).val :=
    Finset.sum_lt_sum (fun j _ => hn j) ⟨i,Finset.mem_univ _,hi⟩
  exact (Equiv.sum_comp σ Fin.val).not_gt hh

theorem det_size {F Γ : Type} [Field F] [LinearOrderedCommMonoidWithZero Γ] [Nontrivial Γ]
    (v : Valuation F Γ) (M : Matrix (Fin m) (Fin m) F) (x : Γ) (hx : 0 < x)
    (hd : ∀ i, v (M i i) = x) (hb : ∀ i j, v (M i j) ≤ x)
    (hs : ∀ i j, i < j → v (M i j) < x) :
    v M.det = x ^ m := by
  have hv : ∀ u : ℤˣ, v ((u.val : ℤ) : F) = 1 := by
    intro u
    rcases Int.units_eq_one_or u with h|h <;> simp [h]
  rw [Matrix.det_apply',v.map_sum_eq_of_lt (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
  · rw [map_mul,hv,one_mul,map_prod]
    simp [hd]
  intro σ hσ
  rw [map_mul,hv,one_mul,map_prod,map_mul,hv,one_mul,map_prod]
  simp only [Equiv.Perm.one_apply,hd]
  by_cases h : ∃ i, v (M (σ i) i) = 0
  · obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (f := fun i => v (M (σ i) i)) (Finset.mem_univ i) hi]
    exact Finset.prod_pos fun _ _ => hx
  obtain ⟨i,hi⟩ := perm_drop (show σ ≠ 1 by simpa using hσ)
  exact Finset.prod_lt_prod₀ (fun j _ => pos_of_ne_zero (fun h' => h ⟨j,h'⟩))
    (fun j _ => hb _ _) ⟨i,Finset.mem_univ _,hs _ _ hi⟩

abbrev r : (ℕ → K) →+* Valuative.U K := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
def c (u : ℕ → K[X]) (k : ℕ) := r (fun n => (u n).coeff k)

theorem toe_size (V : ValuationSubring (Valuative.U K)) (u : ℕ → K[X]) (k m : ℕ)
    (hk : 0 < V.valuation (c u k))
    (hb : ∀ j, V.valuation (c u j) ≤ V.valuation (c u k))
    (hs : ∀ j, k < j → V.valuation (c u j) < V.valuation (c u k)) :
    V.valuation (r (fun n => (toe (u n) k m).det)) = V.valuation (c u k) ^ m := by
  let M : Matrix (Fin m) (Fin m) (ℕ → K) := Matrix.of fun i j n => toe (u n) k m i j
  have hm : (fun n => (toe (u n) k m).det) = M.det := by
    funext n
    let ev : (ℕ → K) →+* K := Pi.evalRingHom _ n
    change _ = ev M.det
    rw [ev.map_det]
    rfl
  rw [hm,r.map_det]
  have he (i j : Fin m) : r.mapMatrix M i j =
      if i.val ≤ k + j.val then c u (k + j.val - i.val) else 0 := by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    split_ifs with h
    · simp [M,toe,coeff_X_pow_mul',h,c]
    · simp [M,toe,coeff_X_pow_mul',h]; rfl
  apply det_size _ _ _ hk
  · intro i
    rw [he,if_pos (by omega),Nat.add_sub_cancel]
  · intro i j
    rw [he]
    split
    · exact hb _
    · simp
  · intro i j hij
    rw [he,if_pos (by omega)]
    exact hs _ (by omega)


variable {p : K[X]}

def select (k m : ℕ) (i : Fin 5) : Fin 11 ⊕ Fin 5 :=
  Sum.inl ⟨min (cut k m i.val) 10,by omega⟩

theorem select_sq (a : Pair p) (hd : a.u.natDegree = d) (k : ℕ) (hk : k ≤ d) :
    a.minors (.inr (select k (11-d))) ^ 2 = (toe a.u k (11-d)).det ^ 2 := by
  subst d
  rw [← complement a.monic rfl k hk]
  congr 2
  change Matrix.det (Matrix.of fun i j : Fin a.u.natDegree =>
    (a.row (select k (11-a.u.natDegree) (Fin.castLE a.small i))).coeff j.val) = _
  congr 1
  ext i j
  have ha := a.small
  have hh : cut k (11-a.u.natDegree) i.val ≤ 10 := by unfold cut; split <;> omega
  simp [select,row,remMat,min_eq_left hh]

theorem peak (V : ValuationSubring (Valuative.U K)) (a : ℕ → Pair p)
    (hd : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (a n).u.natDegree = d) :
    ∃ k, k ≤ d ∧ 1 ≤ V.valuation (c (Pair.u ∘ a) k) ∧
      (∀ j, V.valuation (c (Pair.u ∘ a) j) ≤ V.valuation (c (Pair.u ∘ a) k)) ∧
      (∀ j, k < j → V.valuation (c (Pair.u ∘ a) j) < V.valuation (c (Pair.u ∘ a) k)) := by
  let f := fun j => V.valuation (c (Pair.u ∘ a) j)
  have h1 : f d = 1 := by
    have h : c (Pair.u ∘ a) d = 1 := by
      apply Germ.coe_eq.mpr
      filter_upwards [hd] with n hn
      change (a n).u.coeff d = 1
      rw [← hn]
      exact (a n).monic.coeff_natDegree
    simp [f,h]
  have h0 : ∀ j, d < j → f j = 0 := by
    intro j hj
    have h : c (Pair.u ∘ a) j = 0 := by
      apply Germ.coe_eq.mpr
      filter_upwards [hd] with n hn
      exact coeff_eq_zero_of_natDegree_lt (hn ▸ hj : (a n).u.natDegree < j)
    simp [f,h]
  let s := Finset.range (d+1)
  obtain ⟨l,hl,hf⟩ := Finset.exists_max_image s f ⟨d,Finset.mem_range.mpr (by omega)⟩
  let t := s.filter fun j => f j = f l
  have ht : t.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,rfl⟩⟩
  let k := t.max' ht
  obtain ⟨hk,he⟩ := Finset.mem_filter.mp (t.max'_mem ht)
  have hp' : 1 ≤ f k := by rw [he,← h1]; exact hf d (Finset.mem_range.mpr (by omega))
  have hb : ∀ j, f j ≤ f k := by
    intro j
    by_cases hj : d < j
    · rw [h0 j hj]; exact zero_le
    rw [he]
    exact hf j (Finset.mem_range.mpr (by omega))
  refine ⟨k,Nat.le_of_lt_succ (Finset.mem_range.mp hk),hp',hb,fun j hj => ?_⟩
  apply lt_of_le_of_ne (hb j)
  intro heq
  by_cases hj' : d < j
  · rw [← heq,h0 j hj'] at hp'
    exact not_le_of_gt zero_lt_one hp'
  exact hj.not_ge (Finset.le_max' t j (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),heq.trans he⟩))


theorem coe_dom (V : ValuationSubring (Valuative.U K)) (a : ℕ → Pair p)
    (hd : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (a n).u.natDegree = d) :
    ∃ s : Fin 5 → Fin 11 ⊕ Fin 5, ∀ i : Fin 7,
      V.valuation (Valuative.seq (Pair.minors ∘ a) (.inl i)) ≤
        V.valuation (Valuative.seq (Pair.minors ∘ a) (.inr s)) := by
  obtain ⟨k,hk,h1,hb,hs⟩ := peak V a hd
  let s := select k (11-d)
  let y := r (fun n => (toe (a n).u k (11-d)).det)
  have he : Valuative.seq (Pair.minors ∘ a) (.inr s) ^ 2 = y ^ 2 := by
    apply Germ.coe_eq.mpr
    filter_upwards [hd] with n hn
    exact select_sq (a n) hn k hk
  have hv : V.valuation (Valuative.seq (Pair.minors ∘ a) (.inr s)) = V.valuation y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · rw [h]
    rw [h,V.valuation.map_neg]
  have hy : V.valuation y = V.valuation (c (Pair.u ∘ a) k) ^ (11-d) :=
    toe_size V (Pair.u ∘ a) k _ (zero_lt_one.trans_le h1) hb hs
  refine ⟨s,fun i => ?_⟩
  let b := r (fun n => HeightData.coeffs (a n).u i)
  have hi : Valuative.seq (Pair.minors ∘ a) (.inl i) = b ^ (11-d) := by
    apply Germ.coe_eq.mpr
    filter_upwards [hd] with n hn
    change HeightData.coeffs (a n).u i ^ (11 - (a n).u.natDegree) =
      HeightData.coeffs (a n).u i ^ (11 - d)
    rw [hn]
  rw [hi,hv,hy,map_pow]
  apply pow_le_pow_left₀ zero_le
  rcases Fin.eq_zero_or_eq_succ i with hi|⟨j,hi⟩
  · have he1 : b = 1 := by
      apply Germ.coe_eq.mpr
      filter_upwards with n
      simp [hi,HeightData.coeffs]
    rwa [he1,map_one]
  have he2 : b = c (Pair.u ∘ a) j.val := by
    apply Germ.coe_eq.mpr
    filter_upwards with n
    change HeightData.coeffs (a n).u i = (a n).u.coeff j.val
    simp [hi,HeightData.coeffs]
  rw [he2]
  exact hb _

end Complement

/-- The extra coefficient powers never affect the largest evaluated minor. -/
theorem minors_dominated {p : K[X]} (a : ℕ → Pair p)
    (V : ValuationSubring (Valuative.U K)) (i : Idx) :
    ∃ s : Fin 5 → Fin 11 ⊕ Fin 5,
      V.valuation (Valuative.seq (Pair.minors ∘ a) i) ≤
        V.valuation (Valuative.seq (Pair.minors ∘ a) (.inr s)) := by
  rcases i with i|s
  · have hd : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ d : Fin 6, (a n).u.natDegree = d.val :=
      Eventually.of_forall fun n => ⟨⟨(a n).u.natDegree,Nat.lt_succ_of_le (a n).small⟩,rfl⟩
    obtain ⟨d,hd'⟩ := Ultrafilter.eventually_exists_iff.mp hd
    obtain ⟨s,hs⟩ := Complement.coe_dom V a hd'
    exact ⟨s,hs i⟩
  exact ⟨s,le_rfl⟩


/-- A valuation on an arbitrary extension gives the same redundancy by restriction. -/
theorem minors_dominated_map {p : K[X]} (a : ℕ → Pair p)
    {E : Type} [Field E] (f : Valuative.U K →+* E)
    (W : ValuationSubring E) (i : Idx) :
    ∃ s : Fin 5 → Fin 11 ⊕ Fin 5,
      W.valuation (f (Valuative.seq (Pair.minors ∘ a) i)) ≤
        W.valuation (f (Valuative.seq (Pair.minors ∘ a) (.inr s))) := by
  let v := W.valuation.comap f
  obtain ⟨s,hs⟩ := minors_dominated a v.valuationSubring i
  exact ⟨s,(v.isEquiv_valuation_valuationSubring _ _).mpr hs⟩

end F711.HeightData.Pair
end
