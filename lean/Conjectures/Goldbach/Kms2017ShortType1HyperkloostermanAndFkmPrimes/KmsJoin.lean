import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsFaceBound

/- Couple several copies of the support. Auxiliary exponents may depend on
the number of copies, but the threshold for excluded primes must depend
only on the original support. Relational witnesses ensure this uniformity. -/

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
open Function
variable {I R : Type} [Fintype I]

def recip (D : I → ℕ) : (I → ℚ) →ₗ[ℚ] ℚ where
  toFun b := ∑ i, b i / D i
  map_add' x y := by simp only [Pi.add_apply, add_div, sum_add_distrib]
  map_smul' x y := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    mul_sum, mul_div_assoc]

lemma recip_eq (D : I → ℕ) (b : I → ℚ) : recip D b = ∑ i, b i / D i := rfl

lemma recip_vary [DecidableEq I] (D : I → ℕ) (b : I → ℚ) (i : I) (d : ℕ) :
    recip (update D i d) b = b i / d + ∑ j ∈ univ.erase i, b j / D j := by
  rw [recip_eq, ← add_sum_erase _ _ (mem_univ i), update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

lemma bad_finite [DecidableEq I] (D : I → ℕ) (f : ℚ × (I → ℚ)) (i : I)
    (h : f.2 i = 0 → f.1 + recip D f.2 ≠ 0) :
    {d : ℕ | f.1 + recip (update D i d) f.2 = 0}.Finite := by
  apply Set.Subsingleton.finite
  intro a ha b hb
  change f.1 + recip (update D i a) f.2 = 0 at ha
  change f.1 + recip (update D i b) f.2 = 0 at hb
  have hi : f.2 i ≠ 0 := by
    intro hi
    apply h hi
    rw [← update_eq_self i D, recip_vary, hi, zero_div, zero_add]
    rwa [recip_vary, hi, zero_div, zero_add] at ha
  rw [recip_vary] at ha hb
  have hz := add_right_cancel (add_left_cancel (ha.trans hb.symm))
  rw [div_eq_mul_inv, div_eq_mul_inv] at hz
  exact_mod_cast (inv_injective (mul_left_cancel₀ hi hz))

theorem escape (S : I → Set ℕ) (hs : ∀ i, (S i).Infinite)
    (F : Finset (ℚ × (I → ℚ))) :
    ∃ D : I → ℕ, (∀ i, D i ∈ S i) ∧
      ∀ f ∈ F, f.2 ≠ 0 → f.1 + recip D f.2 ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    choose D hD using fun i => (hs i).nonempty
    exact ⟨D,hD,by simp⟩
  | @insert f F hf ih =>
    obtain ⟨D,hD,hg⟩ := ih
    by_cases hu : f.2 = 0
    · exact ⟨D,hD,by simpa only [forall_mem_insert,hu,ne_eq,not_true_eq_false,
        false_implies, true_and] using hg⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    let G := (insert f F).filter (fun g => g.2 ≠ 0)
    let B := fun g : ℚ × (I → ℚ) => {d : ℕ | g.1 + recip (update D i d) g.2 = 0}
    have hB (g) (hg' : g ∈ G) : (B g).Finite := by
      obtain ⟨hy,hz⟩ := mem_filter.mp hg'
      apply bad_finite
      intro hgi
      rcases mem_insert.mp hy with rfl|hy
      · exact (hi hgi).elim
      exact hg g hy hz
    obtain ⟨d,hd,hn⟩ := (hs i).exists_notMem_finite (G.finite_toSet.biUnion hB)
    refine ⟨update D i d,fun j => ?_,fun g hmg hne he => ?_⟩
    · by_cases hj : j = i
      · subst j; simpa using hd
      rw [update_of_ne hj]; exact hD j
    · exact hn (Set.mem_biUnion (mem_filter.mpr ⟨hmg,hne⟩ : g ∈ G) he)

lemma escape_mod {p : ℕ} (hp : 0 < p) (δ : I → ℕ) (F : Finset (ℚ × (I → ℚ))) :
    ∃ D : I → ℕ, (∀ i, 3 ≤ D i) ∧ (∀ i, ∃ m, D i = δ i + p*m) ∧
      ∀ f ∈ F, f.2 ≠ 0 → f.1 + recip D f.2 ≠ 0 := by
  let S := fun i => Set.range fun m : ℕ => δ i + p*(m+3)
  have hs (i : I) : (S i).Infinite := by
    apply Set.infinite_range_of_injective
    intro a b h
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h))
  obtain ⟨D,hD,h⟩ := escape S hs F
  refine ⟨D,fun i => ?_,fun i => ?_,h⟩
  · obtain ⟨m,he⟩ := hD i
    change δ i + p*(m+3) = D i at he
    have := Nat.le_mul_of_pos_left (m+3) hp
    omega
  · obtain ⟨m,he⟩ := hD i
    exact ⟨m+3,he.symm⟩
end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J : Type} [Fintype I] [Fintype J]

lemma clear_rat (x : I → ℚ) : ∃ (d : ℕ) (a : I → ℤ), 0 < d ∧ ∀ i, (a i : ℚ) = d * x i := by
  classical
  let d := ∏ i, (x i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (x i).den_pos
  have hdv (i : I) : (x i).den ∣ d := dvd_prod_of_mem _ (mem_univ i)
  choose b hb using hdv
  refine ⟨d,fun i => (b i:ℤ) * (x i).num,hd,fun i => ?_⟩
  rw [hb i, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
  ring

lemma row_dichotomy [DecidableEq J] (e : J → Lat I) (j : J) :
    (∃ x : J → ℚ, x j ≠ 0 ∧ ∀ i, ∑ k, x k * e k i = 0) ∨
    (∃ (d : ℕ) (a : I → ℤ), 0 < d ∧ ∀ k,
      ∑ i, a i * e k i = if k = j then (d:ℤ) else 0) := by
  classical
  let v : I → J → ℚ := fun i k => (e k i : ℚ)
  let u : J → ℚ := Pi.single j 1
  by_cases h : u ∈ Submodule.span ℚ (Set.range v)
  · right
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
    obtain ⟨d,a,hd,ha⟩ := clear_rat c
    refine ⟨d,a,hd,fun k => ?_⟩
    apply Int.cast_injective (α:=ℚ)
    have hk := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, u, Pi.single_apply] at hk
    simp only [Int.cast_sum, Int.cast_mul, ha, mul_assoc, ← mul_sum, hk, apply_ite Int.cast,
      Int.cast_natCast, Int.cast_zero]
    split <;> simp
  left
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  let B := Pi.basisFun ℚ J
  refine ⟨fun k => f (B k),by simpa [B,Pi.basisFun_apply] using hf,fun i => ?_⟩
  have he : f (v i) = 0 := by
    rw [← Submodule.mem_bot ℚ]
    exact hf' ▸ (Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self i)))
  have ht := congrArg f (B.sum_repr (v i))
  rw [map_sum, he] at ht
  simpa only [map_smul, smul_eq_mul, B, Pi.basisFun_repr, v, mul_comm] using ht


def Relates {K : Type} [Field K] (e : J → Lat I) (x : J → K) :=
  ∀ i, ∑ j, x j * (e j i : K) = 0

omit [Fintype I] in
lemma relates_erase {K : Type} [Field K] {x : J → K} (s : Finset J)
    (e : J → Lat I) (hx : Relates e x) (hs : ∀ j ∉ s, x j = 0) [DecidableEq J] :
    Relates (fun j => if j ∈ s then e j else 0) x := by
  intro i
  rw [← hx i]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s
  · simp [hj]
  rw [hs j hj, zero_mul, zero_mul]

lemma small_certificate (e : J → Lat I) (s : Finset J) (j : J) :
    ∃ (N : ℕ) (z : J → ℚ), ∀ (p : ℕ), N < p → ∀ (K : Type) [Field K] [CharP K p]
      (x : J → K), Relates e x → (∀ k, x k ≠ 0 ↔ k ∈ s) → x j ≠ 0 →
        Relates e z ∧ z j ≠ 0 ∧ ∀ k, x k = 0 → z k = 0 := by
  classical
  let f : J → Lat I := fun k => if k ∈ s then e k else 0
  rcases row_dichotomy f j with ⟨z,hz,he⟩|⟨d,a,hd,ha⟩
  · refine ⟨0,fun k => if k ∈ s then z k else 0,?_⟩
    intro p hp K _ _ x hx hs hj
    refine ⟨fun i => ?_,by simpa [(hs j).mp hj] using hz,fun k hk => ?_⟩
    · refine Eq.trans ?_ (he i)
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k ∈ s <;> simp [f,h]
    · exact ite_eq_right fun h => ((hs k).mpr h) hk
  refine ⟨d,0,?_⟩
  intro p hp K _ _ x hx hs hj
  have hf : Relates f x := relates_erase s e hx (fun k hk => by
    by_contra h; exact hk ((hs k).mp h))
  have he : (∑ i, (a i:K) * ∑ k, x k * f k i) = 0 := by simp [hf _]
  simp only [mul_sum] at he
  rw [sum_comm] at he
  have hh (k : J) : (∑ i, (a i:K) * (x k * f k i)) =
      x k * (if k = j then (d:K) else 0) := by
    have ht := congrArg (Int.cast (R:=K)) (ha k)
    simp only [Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_natCast, Int.cast_zero] at ht
    rw [← ht, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [hh, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at he
  have hdn : (d : K) ≠ 0 := fun h => Nat.not_dvd_of_pos_of_lt hd hp
    ((CharP.cast_eq_zero_iff K p d).mp h)
  exact (mul_ne_zero hj hdn he).elim

theorem rational_table (e : J → Lat I) :
    ∃ (N : ℕ) (W : Finset (J → ℚ)), ∀ (p : ℕ), N < p → ∀ (K : Type) [Field K] [CharP K p]
      (x : J → K), Relates e x → ∀ j, x j ≠ 0 →
        ∃ z ∈ W, Relates e z ∧ z j ≠ 0 ∧ ∀ k, x k = 0 → z k = 0 := by
  classical
  choose n f h using fun a : Finset J × J => small_certificate e a.1 a.2
  refine ⟨univ.sup n, univ.image f,?_⟩
  intro p hp K _ _ x hx j hj
  let s := univ.filter fun k => x k ≠ 0
  have hs (k : J) : x k ≠ 0 ↔ k ∈ s := by simp [s]
  exact ⟨f (s,j),mem_image_of_mem f (mem_univ _),
    h (s,j) p (lt_of_le_of_lt (le_sup (mem_univ _)) hp) K x hx hs hj⟩
end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J K : Type} [Fintype I] [Fintype J] [Field K]

abbrev Witness (J : Type) := (J → ℚ) × (J → ℚ)

def Compatible (e : J → Lat I) (u v : J → K) (w : Witness J) : Prop :=
  Relates e (w.1 + w.2) ∧ w.2 ≠ 0 ∧
    (∀ j, u j = 0 → w.1 j = 0) ∧ (∀ j, v j = 0 → w.2 j = 0)

def twoRows (e : J → Lat I) (δ : J → ℕ) (k : ℤ) : J ⊕ J → Lat (Option I) :=
  Sum.elim (fun j => tower 0 (e j)) (fun j => tower k (δ j • e j))

omit [Fintype I] in
lemma relates_two (e : J → Lat I) (δ : J → ℕ) (k : ℤ) (u v : J → K) :
    Relates (twoRows e δ k) (Sum.elim u v) ↔
      Relates e (fun j => u j + v j * δ j) ∧ (∑ j, v j) * (k:K) = 0 := by
  have he (i : I) : (∑ j, Sum.elim u v j * (twoRows e δ k j (some i) : K)) =
      ∑ j, (u j + v j * δ j) * (e j i : K) := by
    simp only [Fintype.sum_sum_type, twoRows, Sum.elim_inl, Sum.elim_inr, tower,
      Option.elim_some, Pi.smul_apply, nsmul_eq_mul (α:=ℤ), Int.cast_mul, Int.cast_natCast, add_mul,
      sum_add_distrib, mul_assoc]
  have h0 : (∑ j, Sum.elim u v j * (twoRows e δ k j none : K)) = (∑ j, v j) * (k:K) := by
    simp [Fintype.sum_sum_type, twoRows, tower, sum_mul]
  constructor
  · intro h
    exact ⟨fun i => (he i).symm.trans (h _),h0.symm.trans (h _)⟩
  · rintro ⟨h,hh⟩ (_|i)
    · exact h0.trans hh
    exact (he i).trans (h i)

def twoWitness (δ : J → ℕ) (z : J ⊕ J → ℚ) : Witness J :=
  (fun j => z (.inl j), fun j => z (.inr j) * δ j)

theorem two_table (e : J → Lat I) (δ : J → ℕ) (hδ : ∀ j, 0 < δ j) (k : ℤ) :
    ∃ (N : ℕ) (W : Finset (Witness J)),
      ∀ (p : ℕ), N < p → ∀ (K : Type) [Field K] [CharP K p]
        (u v : J → K), Relates e (fun j => u j + v j * δ j) → (∑ j, v j) * (k:K) = 0 →
        v ≠ 0 → ∃ w ∈ W, Compatible e u v w ∧ recip δ w.2 * (k:ℚ) = 0 := by
  classical
  obtain ⟨N,S,hS⟩ := rational_table (twoRows e δ k)
  refine ⟨N,S.image (twoWitness δ),?_⟩
  intro p hp K _ _ u v he hk hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨z,hz,hr,hn,hs⟩ := hS p hp K _ ((relates_two e δ k u v).mpr ⟨he,hk⟩) (.inr j) hj
  have heq : Sum.elim (fun a => z (.inl a)) (fun a => z (.inr a)) = z := by
    funext x; cases x <;> rfl
  obtain ⟨hx,hy⟩ := (relates_two e δ k _ _).mp (heq.symm ▸ hr)
  refine ⟨twoWitness δ z,mem_image_of_mem _ hz,⟨hx,?_,?_,?_⟩,?_⟩
  · exact fun h => mul_ne_zero hn (Nat.cast_ne_zero.mpr (hδ j).ne') (congrFun h j)
  · exact fun i hi => hs (.inl i) hi
  · intro i hi
    change z (.inr i) * (δ i:ℚ) = _
    rw [hs (.inr i) hi, zero_mul]
  · have hh : recip δ (twoWitness δ z).2 = ∑ i, z (.inr i) := by
      refine sum_congr rfl fun i _ => ?_
      exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (hδ i).ne')
    rwa [hh]

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] {p : ℕ}

def Modifies (p : ℕ) (δ D : J → ℕ) := ∀ i, ∃ m, D i = δ i + p*m

omit [Fintype J] in
lemma Modifies.cast [CharP K p] {δ D : J → ℕ} (h : Modifies p δ D) (i : J) :
    (D i : K) = δ i := by
  obtain ⟨m,hm⟩ := h i
  rw [hm, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul, add_zero]

structure Supply (p : ℕ) (e : J → Lat I) where
  δ : J → ℕ
  pool : Finset (Witness J)
  first : ∀ (K : Type) [Field K] [CharP K p] (D : J → ℕ) (u v : J → K),
    Modifies p δ D → Relates e (fun j => u j + v j * D j) → v ≠ 0 →
    ∃ w ∈ pool, Compatible e u v w ∧ recip δ w.2 ≠ 0
  second : ∀ (K : Type) [Field K] [CharP K p] (D : J → ℕ) (u v : J → K),
    Modifies p δ D → Relates e (fun j => u j + v j * D j) → v ≠ 0 → ∑ j, v j = 0 →
    ∃ w ∈ pool, Compatible e u v w ∧ recip δ w.2 = 0

theorem supply_exists (e : J → Lat I) :
    ∃ N : ℕ, ∀ p : ℕ, N < p → Nonempty (Supply p e) := by
  classical
  obtain ⟨n,W,hW⟩ := two_table e (fun _ => 1) (fun _ => one_pos) 0
  obtain ⟨δ,hδ,_,hd⟩ := escape_mod one_pos (fun _ : J => 1)
    (W.image (fun w => ((0:ℚ),w.2)))
  have hpos (j : J) : 0 < δ j := lt_of_lt_of_le (by decide) (hδ j)
  obtain ⟨m,V,hV⟩ := two_table e δ hpos 1
  refine ⟨max (max n m) (univ.sup δ),fun p hp => ?_⟩
  have hl := max_lt_iff.mp hp
  have hh := max_lt_iff.mp hl.1
  refine ⟨⟨δ,W ∪ V,?_,?_⟩⟩
  · intro K _ _ D u v hD he hv
    let y : J → K := fun j => v j * D j
    have hy : y ≠ 0 := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
      have hj' : (D j:K) ≠ 0 := by
        rw [hD.cast (K:=K) j, ne_eq, CharP.cast_eq_zero_iff K p]
        exact Nat.not_dvd_of_pos_of_lt (hpos j) ((le_sup (mem_univ j)).trans_lt hl.2)
      exact fun h => mul_ne_zero hj hj' (congrFun h j)
    obtain ⟨w,hw,⟨ha,hb,hc,hv'⟩,_⟩ := hW p hh.1 K u y
      (by simpa only [Nat.cast_one,mul_one] using he)
      (by simp) hy
    refine ⟨w,mem_union_left _ hw,⟨ha,hb,hc,fun j hj => hv' j (by simp [y,hj])⟩,?_⟩
    have ht := hd (0,w.2) (mem_image_of_mem (fun w : Witness J => ((0:ℚ),w.2)) hw) hb
    simpa using ht
  · intro K _ _ D u v hD he hv h0
    have hh' : Relates e (fun j => u j + v j * δ j) := by
      simpa only [hD.cast (K:=K)] using he
    obtain ⟨w,hw,ha,hb⟩ := hV p hh.2 K u v hh' (by rw [h0,zero_mul]) hv
    exact ⟨w,mem_union_right _ hw,ha,by simpa using hb⟩

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] {p : ℕ}

def anchor (w : Witness J) : ℚ := ∑ j, w.1 j

def inBlock (r : R) (b : J → ℚ) (x : R × J) : ℚ := if x.1 = r then b x.2 else 0

lemma recip_block (D : R → J → ℕ) (r : R) (b : J → ℚ) :
    recip (Function.uncurry D) (inBlock r b) = recip (D r) b := by
  rw [recip_eq, Fintype.sum_prod_type, sum_eq_single_of_mem r (mem_univ r)]
  · simp [inBlock,recip_eq]
  exact fun i _ hi => by simp [inBlock,hi]

omit [Fintype R] [Fintype J] in
lemma block_eq (r s : R) (a b : J → ℚ) (ha : a ≠ 0) (c d : ℚ) (hc : c ≠ 0)
    (he : c • inBlock r a - d • inBlock s b = 0) :
    r = s ∧ c • a = d • b := by
  have hr : r = s := by
    by_contra hn
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
    have hv := congrFun (sub_eq_zero.mp he) (r,j)
    simp [inBlock,hn,hc] at hv
    exact hj hv
  subst s
  exact ⟨rfl,funext fun j => by simpa [inBlock] using congrFun (sub_eq_zero.mp he) (r,j)⟩

structure Chosen (p : ℕ) (δ : J → ℕ) (W : Finset (Witness J)) (D : R → J → ℕ) : Prop where
  large : ∀ r j, 3 ≤ D r j
  reduces : ∀ r, Modifies p δ (D r)
  first : ∀ r, ∀ w ∈ W, w.2 ≠ 0 → recip (D r) w.2 ≠ 0
  gap : ∀ r, ∀ w ∈ W, w.2 ≠ 0 → 2 * anchor w + recip (D r) w.2 ≠ 0
  separate : ∀ r s, ∀ w ∈ W, ∀ z ∈ W, w.2 ≠ 0 → anchor z ≠ 0 →
    anchor z * recip (D r) w.2 - anchor w * recip (D s) z.2 = 0 →
    r = s ∧ anchor z • w.2 = anchor w • z.2

lemma chosen_exists (R : Type) [Fintype R] [DecidableEq R] (hp : 0 < p) (δ : J → ℕ)
    (W : Finset (Witness J)) : ∃ D : R → J → ℕ, Chosen p δ W D := by
  classical
  let U := (univ : Finset R) ×ˢ W
  let f (x : R × Witness J) := ((0:ℚ),inBlock x.1 x.2.2)
  let g (x : R × Witness J) := (2 * anchor x.2,inBlock x.1 x.2.2)
  let b (x : (R × Witness J) × (R × Witness J)) :=
    ((0:ℚ),anchor x.2.2 • inBlock x.1.1 x.1.2.2 - anchor x.1.2 • inBlock x.2.1 x.2.2.2)
  let F := (U.image f ∪ U.image g) ∪ (U ×ˢ U).image b
  obtain ⟨d,hd,hm,hh⟩ := escape_mod hp (fun i : R × J => δ i.2) F
  let D := Function.curry d
  have he : d = Function.uncurry D := rfl
  have hu {w : Witness J} (hw : w ∈ W) (r : R) : (r,w) ∈ U :=
    mem_product.mpr ⟨mem_univ _,hw⟩
  have hi (r : R) {w : Witness J} (hw : w.2 ≠ 0) : inBlock r w.2 ≠ 0 := by
    intro h
    exact hw (funext fun j => by simpa [inBlock] using congrFun h (r,j))
  refine ⟨D,fun r j => hd (r,j),fun r j => hm (r,j),?_,?_,?_⟩
  · intro r w hw hn
    have ht := hh (f (r,w)) (mem_union_left _ (mem_union_left _
      (mem_image_of_mem f (hu hw r)))) (hi r hn)
    simpa only [f,he,zero_add,recip_block] using ht
  · intro r w hw hn
    have ht := hh (g (r,w)) (mem_union_left _ (mem_union_right _
      (mem_image_of_mem g (hu hw r)))) (hi r hn)
    simpa only [g,he,recip_block] using ht
  · intro r s w hw z hz hn ha h0
    apply block_eq r s _ _ hn _ _ ha
    by_contra hne
    have ht := hh (b ((r,w),(s,z))) (mem_union_right _ (mem_image_of_mem b
      (mem_product.mpr ⟨hu hw r,hu hz s⟩))) hne
    apply ht
    simpa only [b,he,zero_add,map_sub,map_smul,smul_eq_mul,recip_block] using h0

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J R K : Type} [Fintype J] [Fintype R] [Field K]
  {p : ℕ} {e : J → Lat I} {D : R → J → ℕ}

def Obstruction (e : J → Lat I) (D : R → J → ℕ) (u v : R → J → K) (c : K) : Prop :=
  ∃ P : Submodule ℚ (ℚ × ℚ),
    (∀ r w, Compatible e (u r) (v r) w → (anchor w,recip (D r) w.2) ∈ P) ∧
    ∀ a b : ℚ, (a,b) ∈ P → (b ≤ 0 ∨ c ≠ 0) → 0 ≤ 2*a+b

lemma avoid_zero (P : Submodule ℚ (ℚ × ℚ)) (c : K)
    (h : ∀ a b : ℚ, (a,b) ∈ P → (b ≤ 0 ∨ c ≠ 0) → 0 ≤ 2*a+b)
    (b : ℚ) (hb : ((0:ℚ),b) ∈ P) : b = 0 := by
  rcases le_total b 0 with he|he
  · have := h 0 b hb (.inl he)
    linarith
  have := h 0 (-b) (by simpa using P.neg_mem hb) (.inl (neg_nonpos.mpr he))
  linarith

lemma ratio_eq (P : Submodule ℚ (ℚ × ℚ)) (c : K)
    (h : ∀ a b : ℚ, (a,b) ∈ P → (b ≤ 0 ∨ c ≠ 0) → 0 ≤ 2*a+b)
    {a b x y : ℚ} (ha : (a,b) ∈ P) (hx : (x,y) ∈ P) : x*b - a*y = 0 := by
  apply avoid_zero P c h
  have hu := P.sub_mem (P.smul_mem x ha) (P.smul_mem a hx)
  have he : x • (a,b) - a • (x,y) = ((0:ℚ),x*b-a*y) := Prod.ext (by
    change x*a - a*x = 0; ring) rfl
  rwa [he] at hu

lemma all_vanish [Fintype I] [CharP K p] (hp : 2 < p)
    (s : Supply p e) (hD : Chosen p s.δ s.pool D) (u v : R → J → K) (c : K)
    (hx : ∀ r, Relates e (fun j => u r j + v r j * D r j))
    (hh : 2 * c + ∑ r, ∑ j, v r j = 0) (ho : Obstruction e D u v c) :
    v = 0 ∧ c = 0 := by
  classical
  obtain ⟨P,hP,h⟩ := ho
  have hv : v = 0 := by
    by_contra hn
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
    obtain ⟨w,hw,he,hd⟩ := s.first K _ _ _ (hD.reduces r) (hx r) hr
    have hm := hP r w he
    have ha : anchor w ≠ 0 := by
      intro ht
      rw [ht] at hm
      exact hD.first r w hw he.2.1 (avoid_zero _ _ h _ hm)
    have hc : c = 0 := by
      by_contra hc
      apply hD.gap r w hw he.2.1
      have h1 := h _ _ hm (.inr hc)
      have h2 := h (-anchor w) (-recip (D r) w.2) (P.neg_mem hm) (.inr hc)
      linarith
    have hy (a) (h' : a ≠ r) : v a = 0 := by
      by_contra ha'
      obtain ⟨z,hz,hz',_⟩ := s.first K _ _ _ (hD.reduces a) (hx a) ha'
      exact h' (hD.separate a r z hz w hw hz'.2.1 ha (ratio_eq P c h (hP a z hz') hm)).1
    have h0 : ∑ j, v r j = 0 := by
      rw [hc, mul_zero, zero_add,sum_eq_single_of_mem r (mem_univ _)] at hh
      · exact hh
      exact fun a _ h' => by simp [hy a h']
    obtain ⟨z,hz,hz',h0'⟩ := s.second K _ _ _ (hD.reduces r) (hx r) hr h0
    have hm' := hP r z hz'
    have ha' : anchor z ≠ 0 := by
      intro ht
      rw [ht] at hm'
      exact hD.first r z hz hz'.2.1 (avoid_zero _ _ h _ hm')
    have he' := (hD.separate r r w hw z hz he.2.1 ha' (ratio_eq P c h hm hm')).2
    have ht := congrArg (recip s.δ) he'
    rw [map_smul,map_smul,h0',smul_zero,smul_eq_mul] at ht
    exact mul_ne_zero ha' hd ht
  refine ⟨hv,?_⟩
  have ht : (2:K) ≠ 0 := by
    have : ((2:ℕ):K) ≠ 0 := fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp
      ((CharP.cast_eq_zero_iff K p 2).mp h)
    simpa using this
  simp [hv,ht] at hh
  exact hh

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J K L U V : Type} [Fintype J] [Fintype V] [Field K] [Field L]
  {e : J → Lat I} {g : V → Lat U}

structure PointAt (e : J → Lat I) (K : Type) [Field K] where
  atMon : sat (cols e) → K
  zero : atMon 0 = 1
  add : ∀ a b, atMon (a+b) = atMon a * atMon b
  border : atMon (atom (cols e) none) = 0

def PointAt.value (P : PointAt e K) (j : J) : K := P.atMon (atom (cols e) (some j))

def Smooth (e : J → Lat I) (c : J → K) :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (σ : K →+* L) (P : PointAt e L),
    Relates e (fun j => σ (c j) * P.value j) → ∀ j, P.value j = 0

lemma Smooth.non_degenerate {F : Type} [Field F] {c : J → K}
    (h : Smooth e c) (f : K →+* F) : Nondeg e (f ∘ c) := by
  intro L _ _ φ hφ
  let P : PointAt e L :=
    { atMon := fun x => φ (term F x)
      zero := by rw [show term F (0 : sat (cols e)) = 1 from rfl, map_one]
      add := fun a b => by rw [term_add,map_mul]
      border := hφ none }
  let ψ := φ.comp (algebraMap F (ConeRing F (cols e)))
  have he (i : I) : ∑ j, ψ (f (c j)) * P.value j * (e j i : L) = 0 := by
    have ht := hφ (some i)
    rw [param_some, map_sum] at ht
    refine Eq.trans (sum_congr rfl fun j _ => ?_) ht
    rw [Algebra.smul_def,map_mul]
    change ψ (f (c j)) * P.value j * _ = ψ ((e j i : F)*f (c j)) * P.value j
    rw [map_mul,map_intCast]
    ring
  intro j
  cases j with
  | none => exact P.border
  | some j => exact h L (ψ.comp f) P he j

def highMap (f : Lat I →+ Lat U) : Lat (Option I) →+ Lat (Option U) where
  toFun x := tower (x none) (f (x ∘ some))
  map_zero' := by
    change tower 0 (f 0) = _
    rw [map_zero]
    funext i; cases i <;> rfl
  map_add' x y := by
    change tower (x none + y none) (f ((x ∘ some) + (y ∘ some))) = _
    rw [map_add,tower_add]

omit [Fintype J] [Fintype V] in
lemma highMap_cols (f : Lat I →+ Lat U) (b : J → V) (he : ∀ j, f (e j) = g (b j))
    (j : Option J) : highMap f (cols e j) = cols g (j.map b) := by
  cases j with
  | none => exact congrArg (tower 1) (map_zero f)
  | some j => exact congrArg (tower 1) (he j)

def raised (f : Lat I →+ Lat U) (b : J → V) (he : ∀ j, f (e j) = g (b j)) :
    sat (cols e) →+ sat (cols g) where
  toFun x := ⟨_, image_sat (highMap f) (fun j => by
    rw [highMap_cols f b he]; exact gen_mem _ _) x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def PointAt.pull (P : PointAt g K) (f : Lat I →+ Lat U) (b : J → V)
    (he : ∀ j, f (e j) = g (b j)) : PointAt e K where
  atMon x := P.atMon (raised f b he x)
  zero := by rw [map_zero,P.zero]
  add _ _ := by rw [map_add,P.add]
  border := by
    have hn : raised f b he (atom (cols e) none) = atom (cols g) none :=
      Subtype.ext (highMap_cols f b he none)
    rw [hn,P.border]

lemma PointAt.pull_value (P : PointAt g K) (f : Lat I →+ Lat U) (b : J → V)
    (he : ∀ j, f (e j) = g (b j)) (j : J) : (P.pull f b he).value j = P.value (b j) :=
  congrArg P.atMon (show raised f b he (atom (cols e) (some j)) = atom (cols g) (some (b j))
    from Subtype.ext (highMap_cols f b he (some j)))

lemma PointAt.at_zero (P : PointAt e K) (j : J) (hj : e j = 0) : P.value j = 0 := by
  have he : atom (cols e) (some j) = atom (cols e) none := Subtype.ext (congrArg (tower 1) hj)
  rw [value, he, P.border]

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J H K : Type} [Fintype J] [Fintype H] [Field K]
  {e : J → Lat I}

namespace PointAt
variable (P : PointAt e K)

lemma scale (x : sat (cols e)) (m : ℕ) : P.atMon (m • x) = P.atMon x ^ m := by
  induction m with
  | zero => rw [zero_smul,zero,pow_zero]
  | succ m ih => rw [succ_nsmul,add,ih,pow_succ]

omit [Fintype H] in
lemma product (x : H → sat (cols e)) (s : Finset H) :
    P.atMon (∑ i ∈ s, x i) = ∏ i ∈ s, P.atMon (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,zero,prod_empty]
  | @insert i s hi ih => rw [sum_insert hi,add,prod_insert hi,ih]

def packet (e : J → Lat I) (f : H → J) (a : H → ℕ) : sat (cols e) :=
  ∑ i, a i • atom (cols e) (some (f i))

lemma packet_val (f : H → J) (a : H → ℕ) :
    (packet e f a).val = tower (∑ i, (a i:ℤ)) (lin (e ∘ f) a) := by
  change (sat (cols e)).subtype (∑ i, a i • atom (cols e) (some (f i))) = _
  simp only [map_sum,map_nsmul]
  funext i
  rw [Finset.sum_apply]
  cases i with
  | none =>
    change (∑ i, a i • (1:ℤ)) = ∑ i, (a i:ℤ)
    simp
  | some i =>
    change (∑ j, a j • e (f j) i) = lin _ _ i
    simp [lin_apply]

lemma packet_value (f : H → J) (a : H → ℕ) :
    P.atMon (packet e f a) = ∏ i, (P.value (f i)) ^ (a i) := by
  rw [packet,P.product]
  simp only [P.scale,value]

lemma lower (f : H → J) (a b : H → ℕ) (he : lin (e ∘ f) a = lin (e ∘ f) b)
    (hn : (∑ i, (a i:ℤ)) < ∑ i, (b i:ℤ)) : ∏ i, P.value (f i) ^ b i = 0 := by
  let m := (∑ i, (b i:ℤ)) - ∑ i, (a i:ℤ)
  have hm : 0 < m := sub_pos.mpr hn
  have hu : packet e f b = packet e f a + m.toNat • atom (cols e) none := by
    apply Subtype.ext
    rw [AddSubmonoid.coe_add, packet_val, packet_val, he]
    funext i
    cases i with
    | none =>
      change (∑ j, (b j:ℤ)) = (∑ j, (a j:ℤ)) + m.toNat • (1:ℤ)
      rw [nsmul_eq_mul,mul_one,Int.toNat_of_nonneg hm.le]
      unfold m
      omega
    | some i =>
      change lin _ _ i = lin _ _ i + m.toNat • (0:ℤ)
      rw [smul_zero,add_zero]
  rw [← P.packet_value,hu,P.add,P.scale,P.border,zero_pow (by omega),mul_zero]

lemma slope_int (f : H → J) (z : H → ℤ)
    (he : ∀ i, ∑ k, z k * e (f k) i = 0)
    (hs : ∀ k, z k < 0 → P.value (f k) ≠ 0) : 0 ≤ ∑ k, z k := by
  let a := fun k => (z k).toNat
  let b := fun k => (-z k).toNat
  have hz (k : H) : z k = (a k:ℤ) - b k := by unfold a b; omega
  by_contra! hn
  have hu : lin (e ∘ f) a = lin (e ∘ f) b := by
    funext i
    rw [lin_apply,lin_apply,← sub_eq_zero,← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl fun k _ => ?_) (he i)
    rw [← sub_mul, ← hz]
    rfl
  have hh : (∑ k, (a k:ℤ)) < ∑ k, (b k:ℤ) := by
    rw [← sub_neg, ← sum_sub_distrib]
    exact (sum_congr rfl (fun k _ => (hz k).symm)).trans_lt hn
  apply (Finset.prod_ne_zero_iff.mpr _ (P.lower f a b hu hh)).elim
  intro k _
  by_cases hk : z k < 0
  · exact pow_ne_zero _ (hs k hk)
  rw [show b k = 0 from by unfold b; omega,pow_zero]
  exact one_ne_zero

lemma slope (f : H → J) (z : H → ℚ) (he : Relates (e ∘ f) z)
    (hs : ∀ k, z k < 0 → P.value (f k) ≠ 0) : 0 ≤ ∑ k, z k := by
  obtain ⟨d,a,hd,ha⟩ := clear_rat z
  have hp : (0:ℚ) < d := by positivity
  have ht (i : I) : ∑ k, a k * e (f k) i = 0 := by
    apply Int.cast_injective (α:=ℚ)
    simp only [Int.cast_sum, Int.cast_mul, ha, mul_assoc, ← mul_sum, Int.cast_zero]
    exact (congrArg ((d:ℚ) * ·) (he i)).trans (mul_zero _)
  have hu := P.slope_int f a ht (fun k hk => hs k (by
    have hh : (a k:ℚ) < 0 := by exact_mod_cast hk
    rw [ha] at hh
    exact neg_of_mul_neg_right hh hp.le))
  have hq : (0:ℚ) ≤ ↑(∑ k, a k) := by exact_mod_cast hu
  simp only [Int.cast_sum,ha,← mul_sum] at hq
  exact nonneg_of_mul_nonneg_right hq hp

end PointAt

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J R E F K : Type} [DecidableEq R] [Fintype J] [Fintype R]
  [Fintype E] [Field K]

abbrev Labels (R J E : Type) := Option ((R × J) ⊕ (R × J) ⊕ E)

namespace Label
def low (x : R × J) : Labels R J E := some (.inl x)
def high (x : R × J) : Labels R J E := some (.inr (.inl x))
def edge (x : E) : Labels R J E := some (.inr (.inr x))

def family (c : F) (u v : R → J → F) (w : E → F) : Labels R J E → F :=
  fun j => j.elim c (Sum.elim (Function.uncurry u)
    (Sum.elim (Function.uncurry v) w))

omit [DecidableEq R] in
lemma sum_family [AddCommMonoid F] (y : Labels R J E → F) :
    ∑ j, y j = y none + ((∑ r, ∑ j, y (low (r,j))) +
      ((∑ r, ∑ j, y (high (r,j))) + ∑ k, y (edge k))) := by
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

def block (r : R) : Lat I →+ Lat (R × I) where
  toFun x y := if y.1 = r then x y.2 else 0
  map_zero' := by funext i; simp
  map_add' := by intro x y; funext i; by_cases h : i.1 = r <;> simp [h]

def plain (e : J → Lat I) : Labels R J E → Lat (R × I) :=
  family 0 (fun r j => block r (e j)) 0 0

def joined (e : J → Lat I) (D : R → J → ℕ) (a b : E → R × J) :
    Labels R J E → Lat (Option (R × I)) :=
  family (tower 2 0) (fun r j => tower 0 (block r (e j)))
    (fun r j => tower 1 (D r j • block r (e j)))
    (fun k => tower 1 (block (a k).1 (e (a k).2) + block (b k).1 (e (b k).2)))

def lows [Zero F] (c : J → F) : Labels R J E → F := family 0 (fun _ => c) 0 0

def highs [One F] (c : J → F) : Labels R J E → F := family 1 (fun _ => c) 1 1

variable (e : J → Lat I) (D : R → J → ℕ) (a b : E → R × J)

omit [Fintype J] [Fintype R] [Fintype E] in
lemma joined_face : Face (plain e) (joined e D a b) := by
  rintro (_|(_|(_|_)))
  · exact .inr ⟨(by decide : (0:ℤ) < 2),rfl⟩
  · exact .inl rfl
  · exact .inr ⟨zero_lt_one,rfl⟩
  exact .inr ⟨zero_lt_one,rfl⟩

omit [Fintype J] [Fintype R] [Fintype E] in
lemma joined_coeff [Zero F] [One F] (c : J → F) :
    OnFace (joined e D a b) (lows c) (highs c) := by
  rintro (_|(_|(_|_))) <;> rfl

lemma joined_sum (y : Labels R J E → K) (hw : ∀ k, y (edge k) = 0) :
    Relates (joined e D a b) y ↔
      (2 * y none + ∑ r, ∑ j, y (high (r,j)) = 0) ∧
      ∀ r, Relates e (fun j => y (low (r,j)) + y (high (r,j)) * D r j) := by
  have h0 : (∑ j, y j * (joined e D a b j none : K)) =
      2 * y none + ∑ r, ∑ j, y (high (r,j)) := by
    rw [sum_family]
    simp only [hw, zero_mul, sum_const_zero, add_zero]
    change y none * ((2:ℤ):K) + ((∑ r, ∑ j, y (low (r,j)) * ((0:ℤ):K)) +
      ∑ r, ∑ j, y (high (r,j)) * ((1:ℤ):K)) = _
    simp [mul_comm]
  have hi (r : R) (i : I) : (∑ j, y j * (joined e D a b j (some (r,i)) : K)) =
      ∑ j, (y (low (r,j)) + y (high (r,j)) * D r j) * (e j i : K) := by
    rw [sum_family]
    simp only [hw,zero_mul,sum_const_zero,add_zero]
    change y none * ((0:ℤ):K) + ((∑ s, ∑ j, y (low (s,j)) * (block s (e j) (r,i) : K)) +
      ∑ s, ∑ j, y (high (s,j)) * (((D s j • block s (e j)) (r,i) : ℤ) : K)) = _
    rw [Int.cast_zero,mul_zero,zero_add,sum_eq_single_of_mem r (mem_univ r),
      sum_eq_single_of_mem r (mem_univ r),← sum_add_distrib]
    · refine sum_congr rfl fun j _ => ?_
      simp [block,add_mul,mul_assoc]
    · intro s _ hs; simp [block,Ne.symm hs]
    · intro s _ hs; simp [block,Ne.symm hs]
  constructor
  · intro h
    exact ⟨h0.symm.trans (h _),fun r i => (hi r i).symm.trans (h _)⟩
  rintro ⟨ha,hb⟩ (_|⟨r,i⟩)
  · exact h0.trans ha
  exact (hi r i).trans (hb r i)

end Label

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

namespace Label
variable {I J R E K : Type} [DecidableEq R] [Fintype J] [Fintype R]
  [Fintype E] [Field K] {e : J → Lat I} {D : R → J → ℕ} {a b : E → R × J}

lemma edge_zero (hD : ∀ r j, 3 ≤ D r j) (P : PointAt (joined e D a b) K) (k : E) :
    P.value (edge k) = 0 := by
  by_contra hn
  let A : ℚ := D (a k).1 (a k).2
  let B : ℚ := D (b k).1 (b k).2
  have ha : 3 ≤ A := by unfold A; exact_mod_cast hD (a k).1 (a k).2
  have hb : 3 ≤ B := by unfold B; exact_mod_cast hD (b k).1 (b k).2
  have ha' : 0 < A := by linarith
  have hb' : 0 < B := by linarith
  have hu : 0 < (1 - 1/A - 1/B)/2 := by
    have h1 : 1/A ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) ha
    have h2 : 1/B ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hb
    linarith
  let f : Fin 4 → Labels R J E := ![edge k,high (a k),high (b k),none]
  let z : Fin 4 → ℚ := ![-1,1/A,1/B,(1 - 1/A - 1/B)/2]
  have he : Relates (joined e D a b ∘ f) z := by
    intro i
    simp only [Fin.sum_univ_succ,z,f,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Function.comp_apply,Finset.univ_eq_empty,sum_empty,add_zero]
    cases i with
    | none =>
      change -1 * ((1:ℤ):ℚ) + (1/A * ((1:ℤ):ℚ) +
        (1/B * ((1:ℤ):ℚ) + (1 - 1/A - 1/B)/2 * ((2:ℤ):ℚ))) = 0
      norm_num
    | some i =>
      let x := block (a k).1 (e (a k).2) i
      let y := block (b k).1 (e (b k).2) i
      change -1 * ((x + y:ℤ):ℚ) + (1/A * ((D (a k).1 (a k).2 • x:ℤ):ℚ) +
        (1/B * ((D (b k).1 (b k).2 • y:ℤ):ℚ) + (1 - 1/A - 1/B)/2 * ((0:ℤ):ℚ))) = 0
      simp only [nsmul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_zero,
        mul_zero,add_zero]
      change -1 * ((x:ℚ)+y) + (1/A * (A * x) + 1/B * (B * y)) = 0
      rw [one_div,one_div,inv_mul_cancel_left₀ ha'.ne',inv_mul_cancel_left₀ hb'.ne']
      ring
  have hs : ∀ i, z i < 0 → P.value (f i) ≠ 0 := by
    intro i hi
    fin_cases i
    · exact hn
    · exact ((one_div_pos.mpr ha').not_gt hi).elim
    · exact ((one_div_pos.mpr hb').not_gt hi).elim
    · exact (hu.not_gt hi).elim
  have ht := P.slope f z he hs
  simp [z, Fin.sum_univ_succ] at ht
  simp only [one_div] at hu
  linarith

end Label

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

namespace Label
variable {I J R E K : Type} [DecidableEq R] [Fintype J] [Fintype R]
  [Fintype E] [Field K] {e : J → Lat I} {D : R → J → ℕ} {a b : E → R × J}

variable (P : PointAt (joined e D a b) K)

def active : Submodule ℚ (ℚ × ℚ) := by
  refine ⟨⟨⟨{q | ∃ z : Labels R J E → ℚ, Relates (joined e D a b) z ∧
    (∀ k, z (edge k) = 0) ∧ (∀ j, j ≠ none → P.value j = 0 → z j = 0) ∧
    (∑ r, ∑ j, z (low (r,j))) = q.1 ∧ (∑ r, ∑ j, z (high (r,j))) = q.2}, ?_⟩,
    ⟨0,by simp [Relates],by simp,by simp,by simp,by simp⟩⟩, ?_⟩
  · rintro x y ⟨z,hz,he,hs,hu,hv⟩ ⟨w,hw,he',hs',hu',hv'⟩
    refine ⟨z+w,?_,fun k => by simp [he,he'],fun j hj hp => ?_,?_,?_⟩
    · intro i
      simp only [Pi.add_apply,add_mul,sum_add_distrib,hz i,hw i,zero_add]
    · rw [Pi.add_apply,hs j hj hp,hs' j hj hp,zero_add]
    · simp only [Pi.add_apply,sum_add_distrib,hu,hu',Prod.fst_add]
    · simp only [Pi.add_apply,sum_add_distrib,hv,hv',Prod.snd_add]
  · rintro c x ⟨z,hz,he,hs,hu,hv⟩
    refine ⟨c • z,?_,fun k => by simp [he],fun j hj hp => ?_,?_,?_⟩
    · intro i
      simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hz i,mul_zero]
    · rw [Pi.smul_apply,hs j hj hp,smul_zero]
    · simp only [Pi.smul_apply,← Finset.smul_sum,hu,Prod.smul_fst]
    · simp only [Pi.smul_apply,← Finset.smul_sum,hv,Prod.smul_snd]

lemma active_nonneg (x y : ℚ) (hm : (x,y) ∈ active P) (hh : y ≤ 0 ∨ P.value none ≠ 0) :
    0 ≤ 2*x + y := by
  obtain ⟨z,hz,he,hs,hu,hv⟩ := hm
  change _ = x at hu
  change _ = y at hv
  have ht := ((joined_sum e D a b z he).mp hz).1
  rw [hv] at ht
  have hl : ∀ j, z j < 0 → P.value j ≠ 0 := by
    intro j hj hp
    by_cases h : j = none
    · subst j
      rcases hh with hy|hy
      · linarith
      exact hy hp
    exact hj.ne (hs j h hp)
  have hq := P.slope id z hz hl
  rw [sum_family,hu,hv,sum_eq_zero (fun i _ => he i)] at hq
  linarith

lemma active_witness (c : J → K) (r : R) (w : Witness J)
    (hw : Compatible e (fun j => c j * P.value (low (r,j)))
      (fun j => P.value (high (r,j))) w) (hD : ∀ r j, 3 ≤ D r j) :
    (anchor w,recip (D r) w.2) ∈ active P := by
  let u : R → J → ℚ := fun s j => if s = r then w.1 j else 0
  let v : R → J → ℚ := fun s j => if s = r then w.2 j / D r j else 0
  let z : Labels R J E → ℚ := family (-recip (D r) w.2/2) u v 0
  have he (k : E) : z (edge k) = 0 := rfl
  have hu : (∑ s, ∑ j, z (low (s,j))) = anchor w := by
    change (∑ s, ∑ j, u s j) = _
    rw [sum_eq_single_of_mem r (mem_univ r)]
    · simp [u,anchor]
    · exact fun s _ hs => by simp [u,hs]
  have hv : (∑ s, ∑ j, z (high (s,j))) = recip (D r) w.2 := by
    change (∑ s, ∑ j, v s j) = _
    rw [sum_eq_single_of_mem r (mem_univ r)]
    · simp [v,recip_eq]
    · exact fun s _ hs => by simp [v,hs]
  refine ⟨z,(joined_sum e D a b z he).mpr ⟨?_,?_⟩,he,?_,hu,hv⟩
  · rw [hv]
    change 2 * (-recip (D r) w.2/2) + recip (D r) w.2 = 0
    ring
  · intro s
    change Relates e (fun j => u s j + v s j * D s j)
    by_cases h : s = r
    · subst s
      have hd (j : J) : (D r j : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := hD r j; omega)
      have hu' : (fun j => u r j + v r j * D r j) = w.1 + w.2 := by
        funext j
        simp [u,v,div_mul_cancel₀ _ (hd j)]
      rw [hu']
      exact hw.1
    simp [Relates,u,v,h]
  · rintro (_|(⟨s,j⟩|⟨s,j⟩|k)) hn hp
    · exact (hn rfl).elim
    · change u s j = 0
      by_cases h : s = r
      · subst s; simp [u, hw.2.2.1 j (mul_eq_zero_of_right _ hp)]
      simp [u,h]
    · change v s j = 0
      by_cases h : s = r
      · subst s; simp [v, hw.2.2.2 j hp]
      simp [v,h]
    exact he k

end Label

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

namespace Label
variable {I J R E K : Type} [DecidableEq R] [Fintype J] [Fintype R]
  [Fintype E] [Field K] {e : J → Lat I} {D : R → J → ℕ} {a b : E → R × J}

def headless (r : R) : Lat I →+ Lat (Option (R × I)) := (insertZero _).comp (block r)

lemma plain_smooth (R E : Type) [Fintype R] [DecidableEq R] [Fintype E]
    {c : J → K} (h : Smooth e c) : Smooth (plain (R:=R) (E:=E) e) (lows c) := by
  intro L _ _ σ P hp
  have hu (r : R) (j : J) : P.value (low (r,j)) = 0 := by
    let f : J → Labels R J E := fun i => low (r,i)
    have he (i : J) : block r (e i) = plain e (f i) := rfl
    rw [show low (E:=E) (r,j) = f j from rfl, ← P.pull_value (block r) f he]
    apply h L σ
    intro i
    have ht := hp (r,i)
    rw [sum_family] at ht
    have hz (j) (hj : (lows c : Labels R J E → K) j = 0) :
        σ (lows c j) * P.value j * (plain e j (r,i) : L) = 0 := by
      rw [hj,map_zero,zero_mul,zero_mul]
    simp only [hz none rfl, fun x => hz (high x) rfl, fun x => hz (edge x) rfl,
      sum_const_zero, zero_add, add_zero] at ht
    rw [sum_eq_single_of_mem r (mem_univ r)] at ht
    · refine Eq.trans (sum_congr rfl fun j _ => ?_) ht
      simp only [P.pull_value]
      change _ = σ (c j) * P.value (f j) * (block r (e j) (r,i) : L)
      simp [block]
    · intro s _ hs
      refine sum_eq_zero fun j _ => ?_
      have hb : plain e (low (E:=E) (s,j)) (r,i) = 0 := by
        change block s (e j) (r,i) = 0
        simp [block, Ne.symm hs]
      rw [hb,Int.cast_zero,mul_zero]
  rintro (_|(⟨r,j⟩|_|_))
  · exact P.at_zero _ rfl
  · exact hu r j
  · exact P.at_zero _ rfl
  exact P.at_zero _ rfl

lemma joined_smooth [Fintype I] {p : ℕ} [CharP K p] (hp : 2 < p) {c : J → K}
    (h : Smooth e c) (s : Supply p e) (hD : Chosen p s.δ s.pool D) (a b : E → R × J) :
    Smooth (joined e D a b) (highs c) := by
  intro L _ _ σ P hp'
  have : CharP L p := CharP.of_ringHom_of_ne_zero σ p (by omega)
  let y := fun j => σ (highs c j) * P.value j
  let u := fun r j => σ (c j) * P.value (low (r,j))
  let v := fun r j => P.value (high (r,j))
  have hw (k : E) : y (edge k) = 0 := by dsimp [y]; rw [edge_zero hD.large, mul_zero]
  have hy (j : Labels R J E) (hj : highs c j = 1) : y j = P.value j := by
    simp [y,hj]
  obtain ⟨hh,hx⟩ := (joined_sum e D a b y hw).mp hp'
  simp only [hy none rfl, fun x => hy (high x) rfl] at hh hx
  have ho : Obstruction e D u v (P.value none) :=
    ⟨active P,fun r w hw => active_witness P (σ ∘ c) r w hw hD.large,active_nonneg P⟩
  obtain ⟨hv,hz⟩ := all_vanish hp s hD u v (P.value none) hx hh ho
  have hu (r : R) (j : J) : P.value (low (r,j)) = 0 := by
    let f : J → Labels R J E := fun i => low (r,i)
    have he (i : J) : headless r (e i) = joined e D a b (f i) := rfl
    rw [show low (E:=E) (r,j) = f j from rfl, ← P.pull_value (headless r) f he]
    apply h L σ
    have hx' : Relates e (fun j => u r j + v r j * D r j) := hx r
    simp only [hv,Pi.zero_apply,zero_mul,add_zero] at hx'
    simp only [P.pull_value]
    exact hx'
  rintro (_|(⟨r,j⟩|⟨r,j⟩|k))
  · exact hz
  · exact hu r j
  · exact congrFun (congrFun hv r) j
  exact edge_zero hD.large P k

end Label

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

namespace Label
variable {I J R E K : Type} [DecidableEq R] [Fintype J] [Fintype R]
  [Fintype E] [Field K] {e : J → Lat I} {D : R → J → ℕ} {a b : E → R × J}

variable [Fintype I]

omit [Fintype E] [Fintype J] in
lemma block_lin (e : J → Lat I) (d : I → J) (x : R × I → ℕ) (r : R) (i : I) :
    lin (fun u : R × I => block u.1 (e (d u.2))) x (r,i) =
      lin (e ∘ d) (fun j => x (r,j)) i := by
  rw [lin_apply,lin_apply,Fintype.sum_prod_type,sum_eq_single_of_mem r (mem_univ _)]
  · simp [block]
  exact fun s _ hs => by simp [block,Ne.symm hs]

omit [Fintype J] in
lemma plain_full (R E : Type) [Fintype R] [DecidableEq R]
    (he : FullRank e) : FullRank (plain (R:=R) (E:=E) e) := by
  obtain ⟨d,hd⟩ := he
  refine ⟨fun u => low (u.1,d u.2),?_⟩
  intro x y h
  funext ⟨r,i⟩
  suffices h' : (fun j => x (r,j)) = (fun j => y (r,j)) from congrFun h' i
  apply hd
  funext j
  rw [← block_lin e d x r j, ← block_lin e d y r j]
  exact congrFun h (r,j)

omit [Fintype E] [Fintype R] [DecidableEq R] [Fintype J] in
lemma with_cap (F : J → Lat (Option I)) (u : J) (d : I → J) (v : I → Lat I)
    (hu : F u = tower 2 0) (hd : ∀ i, F (d i) = tower 0 (v i))
    (hv : Function.Injective (lin v)) : FullRank F := by
  let b : Option I → J := fun i => i.elim u d
  refine ⟨b,?_⟩
  have ht (x : Option I → ℕ) : lin (F ∘ b) x none = (x none : ℤ) * 2 := by
    rw [lin_apply,Fintype.sum_option]
    simp [b,hu,hd,tower]
  have hi (x : Option I → ℕ) (i : I) :
      lin (F ∘ b) x (some i) = lin v (x ∘ some) i := by
    rw [lin_apply,Fintype.sum_option,lin_apply]
    simp [b,hu,hd,tower]
  intro x y he
  have hl : x ∘ some = y ∘ some := by
    apply hv
    funext i; rw [← hi,← hi,he]
  funext i
  cases i with
  | none =>
    have hh := congrFun he none
    rw [ht,ht] at hh
    omega
  | some i => exact congrFun hl i

omit [Fintype J] [Fintype E] in
lemma joined_full (D : R → J → ℕ) (a b : E → R × J) (he : FullRank e) :
    FullRank (joined e D a b) := by
  obtain ⟨d,hd⟩ := he
  refine with_cap _ none (fun u : R × I => low (u.1,d u.2))
    (fun u => block u.1 (e (d u.2))) rfl (fun _ => rfl) ?_
  intro x y h
  funext ⟨r,i⟩
  suffices h' : (fun j => x (r,j)) = (fun j => y (r,j)) from congrFun h' i
  apply hd
  funext j
  rw [← block_lin e d x r j, ← block_lin e d y r j,h]

end Label

end KmsFkm.Toric

end
end
