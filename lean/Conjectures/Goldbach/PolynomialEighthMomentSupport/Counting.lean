import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions

-- EightThin
section
/-! A four-slot tuple whose ordered pairs all lie on a nonzero plane
curve has only O_D(N) possibilities.  An identically zero specialization
in the last two variables is handled by a second application of this fact. -/
namespace EightComb
open Finset Polynomial
open scoped Classical
noncomputable section

abbrev Quad := MvPolynomial (Fin 4) ℚ
abbrev Row (α : Type) := Fin 4 → α

def atFour (G : Quad) (a b c d : ℚ) : ℚ :=
  MvPolynomial.eval ![a,b,c,d] G

private theorem line_degree (G : Quad) (v : Row ℚ[X]) (hv : ∀ i, (v i).natDegree ≤ 1) :
    (MvPolynomial.eval₂Hom C v G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro t ht
  rw [MvPolynomial.eval₂Hom_monomial]
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add, Finsupp.prod]
  apply (natDegree_prod_le _ _).trans
  apply le_trans _ (MvPolynomial.le_totalDegree ht)
  rw [Finsupp.sum]
  apply sum_le_sum
  intro i _
  rw [natDegree_pow]
  exact (Nat.mul_le_mul_left _ (hv i)).trans (Nat.mul_one _).le

private theorem line_value (G : Quad) (v : Row ℚ[X]) (a : ℚ) :
    Polynomial.eval a (MvPolynomial.eval₂Hom C v G) =
      MvPolynomial.eval (fun i => Polynomial.eval a (v i)) G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add g h hg hh => rw [map_add, eval_add, hg, hh, map_add]
  | mul_X g i hg => rw [map_mul, eval_mul, hg, map_mul]; simp

variable {α : Type} [Fintype α]

private theorem line (G : Quad) (v : Row ℚ[X]) (hv : ∀ i, (v i).natDegree ≤ 1)
    (u : ℚ → ℚ) (h : ∀ t, MvPolynomial.eval (fun i => Polynomial.eval t (v i)) G = u t)
    (t : ℚ) (ht : u t ≠ 0) (f : α → ℚ) (hf : Function.Injective f) :
    (univ.filter fun a => u (f a) = 0).card ≤ G.totalDegree := by
  let p := MvPolynomial.eval₂Hom C v G
  have he (a) : p.eval a = u a := (line_value G v a).trans (h a)
  have hn : p ≠ 0 := by
    intro hp
    exact ht ((he t).symm.trans (by rw [hp,eval_zero]))
  refine le_trans ?_ ((Multiset.toFinset_card_le p.roots).trans
    ((card_roots' p).trans (line_degree G v hv)))
  apply card_le_card_of_injOn f _ hf.injOn
  intro a ha
  exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((he _).trans (mem_filter.mp ha).2))

/-- Counting four-tuples by one nonexceptional first argument.  If all
entries are exceptional, even the first entry gives a suitable label. -/
private theorem sparse_rows (D : ℕ) (r : α → α → Prop) [DecidableRel r]
    (E : Finset α) (he : E.card ≤ D)
    (hr : ∀ a, a ∉ E → (univ.filter (r a)).card ≤ D) :
    (univ.filter (fun x : Row α => ∀ i j, i ≠ j → r (x i) (x j))).card ≤
      Fintype.card α * (D+1)^4 := by
  classical
  let T (a : α) := if a ∈ E then E else insert a (univ.filter (r a))
  let F (a : α) := Fintype.piFinset (fun _ : Fin 4 => T a)
  have hF (a : α) (_ : a ∈ univ) : (F a).card ≤ (D+1)^4 := by
    have ht : (T a).card ≤ D+1 := by
      by_cases h : a ∈ E
      · rw [show T a = E from ite_eq_left h]; omega
      · rw [show T a = _ from ite_eq_right h]
        exact (card_insert_le ..).trans (Nat.succ_le_succ (hr a h))
    unfold F
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left ht _
  rw [← card_univ]
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul univ F _ hF)
  intro x hx
  rw [mem_biUnion]
  by_cases h : ∀ i, x i ∈ E
  · refine ⟨x 0, mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    rw [show T (x 0) = E from ite_eq_left (h 0)]
    exact h j
  · push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨x i, mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    rw [show T (x i) = _ from ite_eq_right hi]
    by_cases h' : i = j
    · exact mem_insert.mpr (Or.inl (congrArg x h'.symm))
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2 i j h'⟩))

def live (G : Quad) (a b : ℚ) : Prop := ∃ c d, atFour G a b c d ≠ 0

def deadRows (G : Quad) (f : α → ℚ) : Finset (Row α) :=
  univ.filter (fun x => ∀ i j, i ≠ j → ¬ live G (f (x i)) (f (x j)))

def zeroRows (G : Quad) (f : α → ℚ) (a b : ℚ) : Finset (Row α) :=
  univ.filter (fun x => ∀ i j, i ≠ j → atFour G a b (f (x i)) (f (x j)) = 0)

theorem deadRows_le (G : Quad) (hg : G ≠ 0) (f : α → ℚ) (hf : Function.Injective f) :
    (deadRows G f).card ≤ Fintype.card α * (G.totalDegree+1)^4 := by
  have h : ∃ x, MvPolynomial.eval x G ≠ 0 := by
    by_contra! h
    exact hg (MvPolynomial.funext fun x => by rw [h, map_zero])
  obtain ⟨x,hx⟩ := h
  have hn : atFour G (x 0) (x 1) (x 2) (x 3) ≠ 0 := by
    have he : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
    unfold atFour
    rwa [he]
  let E := univ.filter (fun a => atFour G (f a) (x 1) (x 2) (x 3) = 0)
  have he : E.card ≤ G.totalDegree := by
    apply line G ![X,C (x 1),C (x 2),C (x 3)] _ (fun t => atFour G t (x 1) (x 2) (x 3))
      _ (x 0) hn f hf
    · intro i; fin_cases i <;> simp
    · intro t; unfold atFour; apply congrArg (fun w : Row ℚ => MvPolynomial.eval w G); funext i; fin_cases i <;> simp
  unfold deadRows
  apply sparse_rows _ (fun a b => ¬live G (f a) (f b)) E he
  intro a ha
  have hne : atFour G (f a) (x 1) (x 2) (x 3) ≠ 0 :=
    fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hh := line G ![C (f a),X,C (x 2),C (x 3)] (by intro i; fin_cases i <;> simp)
    (fun t => atFour G (f a) t (x 2) (x 3))
    (by intro t; unfold atFour; apply congrArg (fun w : Row ℚ => MvPolynomial.eval w G); funext i; fin_cases i <;> simp) (x 1) hne f hf
  refine (card_le_card ?_).trans hh
  intro b hb
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact not_ne_iff.mp (fun h => (mem_filter.mp hb).2 ⟨x 2,x 3,h⟩)

theorem zeroRows_le (G : Quad) (f : α → ℚ) (hf : Function.Injective f)
    (a b : ℚ) (hl : live G a b) :
    (zeroRows G f a b).card ≤ Fintype.card α * (G.totalDegree+1)^4 := by
  obtain ⟨c,d,hn⟩ := hl
  let E := univ.filter (fun x => atFour G a b (f x) d = 0)
  have he : E.card ≤ G.totalDegree := by
    apply line G ![C a,C b,X,C d] _ (fun t => atFour G a b t d) _ c hn f hf
    · intro i; fin_cases i <;> simp
    · intro t; unfold atFour; apply congrArg (fun w : Row ℚ => MvPolynomial.eval w G); funext i; fin_cases i <;> simp
  unfold zeroRows
  apply sparse_rows _ (fun x y => atFour G a b (f x) (f y) = 0) E he
  intro x hx
  have hne : atFour G a b (f x) d ≠ 0 :=
    fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hh := line G ![C a,C b,C (f x),X] (by intro i; fin_cases i <;> simp)
    (fun t => atFour G a b (f x) t)
    (by intro t; unfold atFour; apply congrArg (fun w : Row ℚ => MvPolynomial.eval w G); funext i; fin_cases i <;> simp) d hne f hf
  refine (card_le_card ?_).trans hh
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩

end
end EightComb

end

-- EightComb
section
/-! Counting collisions by one mixed layer, followed by the two cases
where every mixed selection is exceptional. Indices are permuted rather
than values, so no distinctness of entries is needed. -/
namespace EightComb
open Finset Polynomial
open scoped Classical
noncomputable section

def mixed (P : Polynomial ℤ) (A : Finset ℕ) (G : MvPolynomial (Fin 4) ℚ)
    (n : ℤ) : Finset (Fin 4 → ↥A) :=
  univ.filter fun x => MvPolynomial.eval (fun i => ((x i : ℕ) : ℚ)) G ≠ 0 ∧
    P.eval ((x 0 : ℕ) : ℤ) + P.eval ((x 1 : ℕ) : ℤ) -
    P.eval ((x 2 : ℕ) : ℤ) - P.eval ((x 3 : ℕ) : ℤ) = n

private abbrev Pair (A : Finset ℕ) := Row ↥A × Row ↥A
private abbrev Perm := Equiv.Perm (Fin 4)
private abbrev valP (P : Polynomial ℤ) {A : Finset ℕ} (a : ↥A) := P.eval ((a : ℕ) : ℤ)
private abbrev rat (A : Finset ℕ) (a : ↥A) := ((a : ℕ) : ℚ)
private theorem rat_inj (A : Finset ℕ) : Function.Injective (rat A) :=
  fun _ _ h => Subtype.ext (Nat.cast_injective (R := ℚ) h)
private def equal (P : Polynomial ℤ) {A : Finset ℕ} (x : Pair A) : Prop :=
  (∑ i, valP P (x.1 i)) = ∑ i, valP P (x.2 i)
private abbrev eval4 (G : Quad) {A : Finset ℕ} (x : Pair A) :=
  atFour G (rat A (x.1 0)) (rat A (x.1 1)) (rat A (x.2 0)) (rat A (x.2 1))

private def good (P : Polynomial ℤ) (A : Finset ℕ) (G : Quad) : Finset (Pair A) :=
  univ.filter fun x => equal P x ∧ eval4 G x ≠ 0

private def active (P : Polynomial ℤ) (A : Finset ℕ) (G : Quad) : Finset (Pair A) :=
  univ.filter fun x => equal P x ∧ live G (rat A (x.1 0)) (rat A (x.1 1)) ∧
    x.2 ∈ zeroRows G (rat A) (rat A (x.1 0)) (rat A (x.1 1))

private def dead (P : Polynomial ℤ) (A : Finset ℕ) (G : Quad) : Finset (Pair A) :=
  univ.filter fun x => equal P x ∧ x.1 ∈ deadRows G (rat A)

private theorem fibers {α β : Type} [DecidableEq β] (S : Finset α)
    (f : α → β) (T : Finset β) (hm : ∀ x ∈ S, f x ∈ T) (B : ℕ)
    (hb : ∀ b ∈ T, (S.filter fun x => f x = b).card ≤ B) : S.card ≤ T.card * B := by
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=T) (f:=f) (fun _ h => hm _ h)]
  exact (sum_le_sum hb).trans_eq (by rw [sum_const,smul_eq_mul])

variable {A : Finset ℕ}

private theorem last (P : Polynomial ℤ) (hp : 0 < P.natDegree)
    (S : Finset (Pair A)) (f : Pair A → ↥A) (hfi : Set.InjOn f ↑S) (c : ℤ)
    (he : ∀ x ∈ S, valP P (f x) = c) : S.card ≤ P.natDegree := by
  have hn : 0 < P.degree := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hp)]
    exact_mod_cast hp
  refine le_trans ?_ ((Multiset.toFinset_card_le (P - C c).roots).trans
    (card_roots_sub_C' hn))
  apply card_le_card_of_injOn (fun x => ((f x : ℕ) : ℤ))
  · intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots_sub_C hn).mpr (he x hx))
  · intro x hx y hy h
    exact hfi hx hy (Subtype.ext (Nat.cast_injective (R := ℤ) h))

private def first (x : Row ↥A) : Fin 3 → ↥A := ![x 0, x 1, x 2]

private theorem row_ext {x y : Row ↥A} (h : first x = first y)
    (e : x 3 = y 3) : x = y := by
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact e

private theorem drop_first (P : Polynomial ℤ) (u : Fin 3 → ↥A) (x : Row ↥A)
    (h : first x = u) : (∑ i, valP P (x i)) =
      (valP P (u 0) + valP P (u 1) + valP P (u 2)) + valP P (x 3) := by
  subst u
  rw [Fin.sum_univ_four]
  rfl

private theorem dead_le (P : Polynomial ℤ) (hp : 0 < P.natDegree) (A : Finset ℕ)
    (G : Quad) (hg : G ≠ 0) :
    (dead P A G).card ≤ (G.totalDegree+1)^4 * P.natDegree * A.card^4 := by
  let tag (x : Pair A) := (x.1, first x.2)
  let T := deadRows G (rat A) ×ˢ (univ : Finset (Fin 3 → ↥A))
  have hm : ∀ x ∈ dead P A G, tag x ∈ T := by
    intro x hx
    exact mem_product.mpr ⟨(mem_filter.mp hx).2.2, mem_univ _⟩
  refine le_trans (fibers _ tag T hm P.natDegree ?_) ?_
  · rintro ⟨y,u⟩ _
    let S := (dead P A G).filter (fun x => tag x = (y,u))
    have aux (x) (hx : x ∈ S) : equal P x ∧ x.1 = y ∧ first x.2 = u := by
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      exact ⟨(mem_filter.mp hx).2.1, Prod.mk.inj e⟩
    refine last P hp S (fun x => x.2 3) ?_
      ((∑ i, valP P (y i)) - (valP P (u 0) + valP P (u 1) + valP P (u 2))) ?_
    · intro x hx z hz h
      obtain ⟨_,hx,hx'⟩ := aux x hx
      obtain ⟨_,hz,hz'⟩ := aux z hz
      exact Prod.ext (hx.trans hz.symm) (row_ext (hx'.trans hz'.symm) h)
    · intro x hx
      obtain ⟨e,h₁,h₂⟩ := aux x hx
      unfold equal at e
      rw [h₁, drop_first P u x.2 h₂] at e
      omega
  · unfold T
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have h := deadRows_le G hg (rat A) (rat_inj A)
    rw [Fintype.card_coe] at h
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans_eq (by ring)

private theorem active_le (P : Polynomial ℤ) (hp : 0 < P.natDegree) (A : Finset ℕ)
    (G : Quad) :
    (active P A G).card ≤ (G.totalDegree+1)^4 * P.natDegree * A.card^4 := by
  let tag (x : Pair A) := first x.1
  refine le_trans (fibers (active P A G) tag univ (fun _ _ => mem_univ _)
    (A.card * (G.totalDegree+1)^4 * P.natDegree) ?_) ?_
  · intro u _
    let S := (active P A G).filter (fun x => tag x = u)
    let T := zeroRows G (rat A) (rat A (u 0)) (rat A (u 1))
    have aux (x) (hx : x ∈ S) :
        equal P x ∧ first x.1 = u ∧ live G (rat A (u 0)) (rat A (u 1)) ∧ x.2 ∈ T := by
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      refine ⟨(mem_filter.mp hx).2.1,e,?_⟩
      unfold T
      rw [← e]
      exact (mem_filter.mp hx).2.2
    by_cases hn : S.Nonempty
    · obtain ⟨w,hw⟩ := hn
      have hT := zeroRows_le G (rat A) (rat_inj A) _ _ (aux w hw).2.2.1
      rw [Fintype.card_coe] at hT
      refine le_trans (fibers S Prod.snd T (fun x hx => (aux x hx).2.2.2)
        P.natDegree ?_) (Nat.mul_le_mul_right _ hT)
      intro y _
      refine last P hp _ (fun x => x.1 3) ?_
        ((∑ i, valP P (y i)) - (valP P (u 0) + valP P (u 1) + valP P (u 2))) ?_
      · intro x hx z hz h
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        obtain ⟨hz,hz'⟩ := mem_filter.mp hz
        exact Prod.ext (row_ext ((aux x hx).2.1.trans (aux z hz).2.1.symm) h)
          (hx'.trans hz'.symm)
      · intro x hx
        obtain ⟨hx,hy⟩ := mem_filter.mp hx
        obtain ⟨e,h₁,_⟩ := aux x hx
        unfold equal at e
        rw [hy, drop_first P u x.1 h₁] at e
        omega
    · exact le_trans (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).le (Nat.zero_le _)
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact le_of_eq (by ring)

private def free (x : Pair A) : Row ↥A := ![x.1 2,x.1 3,x.2 2,x.2 3]
private def fixed (x : Pair A) : Row ↥A := ![x.1 0,x.1 1,x.2 0,x.2 1]

private theorem pair_ext {x y : Pair A} (ha : free x = free y)
    (hb : fixed x = fixed y) : x = y := by
  apply Prod.ext
  · funext i
    fin_cases i
    · exact congrFun hb 0
    · exact congrFun hb 1
    · exact congrFun ha 0
    · exact congrFun ha 1
  · funext i
    fin_cases i
    · exact congrFun hb 2
    · exact congrFun hb 3
    · exact congrFun ha 2
    · exact congrFun ha 3

private theorem good_le (P : Polynomial ℤ) (A : Finset ℕ) (G : Quad) (B : ℕ)
    (hb : ∀ n, (mixed P A G n).card ≤ B) :
    (good P A G).card ≤ B * A.card^4 := by
  refine le_trans (fibers (good P A G) free univ (fun _ _ => mem_univ _) B ?_) ?_
  · intro t _
    let n := valP P (t 2) + valP P (t 3) - valP P (t 0) - valP P (t 1)
    apply le_trans _ (hb n)
    apply card_le_card_of_injOn fixed
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      obtain ⟨he,hg⟩ := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · have e : (fun i => ((fixed x i : ℕ) : ℚ)) =
            ![rat A (x.1 0),rat A (x.1 1),rat A (x.2 0),rat A (x.2 1)] := by
          funext i; fin_cases i <;> rfl
        rw [e]
        exact hg
      · unfold n
        rw [← h]
        change valP P (x.1 0) + valP P (x.1 1) - valP P (x.2 0) - valP P (x.2 1) =
          valP P (x.2 2) + valP P (x.2 3) - valP P (x.1 2) - valP P (x.1 3)
        unfold equal at he
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at he
        omega
    · intro x hx y hy h
      exact pair_ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, mul_comm]

private theorem move_pair (i j : Fin 4) (h : i ≠ j) : ∃ p : Perm, p 0 = i ∧ p 1 = j := by
  let e : Perm := Equiv.swap 0 i
  have h₀ : e 0 = i := Equiv.swap_apply_left _ _
  have h₁ : i ≠ e 1 := h₀ ▸ e.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  refine ⟨e.trans (Equiv.swap (e 1) j), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (e 1) j (e 0) = i
  rw [h₀,Equiv.swap_apply_of_ne_of_ne h₁ h]

private def act (p q : Perm) (x : Pair A) : Pair A := (x.1 ∘ p, x.2 ∘ q)

private theorem act_inj (p q : Perm) : Function.Injective (act (A:=A) p q) := by
  intro x y h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  apply Prod.ext
  · funext i
    obtain ⟨j,rfl⟩ := p.surjective i
    exact congrFun h₁ j
  · funext i
    obtain ⟨j,rfl⟩ := q.surjective i
    exact congrFun h₂ j

private theorem equal_act (P : Polynomial ℤ) (p q : Perm) {x : Pair A} (he : equal P x) :
    equal P (act p q x) := by
  exact (Equiv.sum_comp p (fun i => valP P (x.1 i))).trans
    (he.trans (Equiv.sum_comp q (fun i => valP P (x.2 i))).symm)

variable {ι : Type} [Fintype ι]

private def moved (S : Finset (Pair A)) (f : ι → Pair A → Pair A) : Finset (Pair A) :=
  univ.biUnion fun i => univ.filter fun x => f i x ∈ S

private theorem mem_moved {x : Pair A} {S : Finset (Pair A)}
    {f : ι → Pair A → Pair A} (i : ι) (h : f i x ∈ S) : x ∈ moved S f :=
  mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _,h⟩⟩

private theorem moved_le (S : Finset (Pair A)) (f : ι → Pair A → Pair A)
    (hf : ∀ i, Function.Injective (f i)) : (moved S f).card ≤ Fintype.card ι * S.card := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro i _
  exact card_le_card_of_injOn (f i) (fun _ h => (mem_filter.mp h).2) (hf i).injOn

private def both (A : Finset ℕ) (pq : Perm × Perm) := act (A:=A) pq.1 pq.2
private def left (A : Finset ℕ) (p : Perm) := act (A:=A) p (Equiv.refl _)

private theorem cover (P : Polynomial ℤ) (A : Finset ℕ) (G : Quad) :
    JointMomentShapes.pairs P A 4 ⊆
      moved (good P A G) (both A) ∪ (moved (active P A G) (left A) ∪ dead P A G) := by
  intro x hx
  have he : equal P x := (mem_filter.mp hx).2
  by_cases hl : ∃ p : Perm, live G (rat A (x.1 (p 0))) (rat A (x.1 (p 1)))
  · obtain ⟨p,hp⟩ := hl
    by_cases h : ∃ q : Perm, eval4 G (act p q x) ≠ 0
    · obtain ⟨q,hq⟩ := h
      apply mem_union.mpr
      left
      apply mem_moved (p,q)
      exact mem_filter.mpr ⟨mem_univ _, equal_act P p q he,hq⟩
    · push Not at h
      apply mem_union.mpr
      right
      apply mem_union.mpr
      left
      apply mem_moved p
      refine mem_filter.mpr ⟨mem_univ _, equal_act P p (Equiv.refl _) he,hp,?_⟩
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i j hij
      obtain ⟨q,rfl,rfl⟩ := move_pair i j hij
      exact h q
  · apply mem_union.mpr
    right
    apply mem_union.mpr
    right
    refine mem_filter.mpr ⟨mem_univ _,he, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i j hij
    obtain ⟨p,rfl,rfl⟩ := move_pair i j hij
    exact fun e => hl ⟨p,e⟩

/-- A uniform bound for the mixed layer away from G = 0 gives the full
ordered eighth collision bound, including all coincidences of inputs. -/
theorem bound (P : Polynomial ℤ) (hp : 0 < P.natDegree) (A : Finset ℕ)
    (G : MvPolynomial (Fin 4) ℚ) (hg : G ≠ 0) (B : ℕ)
    (hb : ∀ n, (mixed P A G n).card ≤ B) :
    (JointMomentShapes.pairs P A 4).card ≤
      (24^2 * B + 25 * (G.totalDegree+1)^4 * P.natDegree) * A.card^4 := by
  have h₁ := moved_le (good P A G) (both A) (fun pq => act_inj pq.1 pq.2)
  have h₂ := moved_le (active P A G) (left A) (fun p => act_inj p (Equiv.refl _))
  have hc : Fintype.card Perm = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [Fintype.card_prod,hc] at h₁
  rw [hc] at h₂
  have hg' := h₁.trans (Nat.mul_le_mul_left _ (good_le P A G B hb))
  have ha := h₂.trans (Nat.mul_le_mul_left _ (active_le P hp A G))
  have hd := dead_le P hp A G hg
  exact (card_le_card (cover P A G)).trans ((card_union_le ..).trans
    ((add_le_add hg' ((card_union_le ..).trans (add_le_add ha hd))).trans_eq (by ring)))

end
end EightComb

end

-- EightMoment
section
/- The collision theorem for the same polynomial supplies the sixth moment.
   Its source notes credit the arithmetic estimates from OpenAI math
   and distinguish earlier work of Davidson and Wooley on power systems.
   This reduction uses the bound with the given positive exponent.
   Orthogonality identifies the sixth moment with the ordered collision count.
   Bound the remaining square pointwise by the squared support size. -/

-- EightMomentBridge
section
open MeasureTheory
open scoped BigOperators

namespace EightMomentBridge

noncomputable def phase (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ))

theorem norm_phase (k : ℤ) (t : ℝ) : ‖phase k t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem sum_bound (A : Finset ℕ) (f : ℕ → ℤ) (t : ℝ) :
    ‖∑ a ∈ A, phase (f a) t‖ ≤ (A.card : ℝ) := by
  calc
    _ ≤ ∑ a ∈ A, ‖phase (f a) t‖ := norm_sum_le _ _
    _ = _ := by simp [norm_phase]

theorem eighth_le_sixth (A : Finset ℕ) (f : ℕ → ℤ) :
    (∫ t : ℝ in 0..1, ‖∑ a ∈ A, phase (f a) t‖ ^ 8) ≤
      (A.card : ℝ) ^ 2 * ∫ t : ℝ in 0..1, ‖∑ a ∈ A, phase (f a) t‖ ^ 6 := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable
    unfold phase
    fun_prop
  · apply Continuous.intervalIntegrable
    unfold phase
    fun_prop
  · intro t _
    rw [show (8 : ℕ) = 2 + 6 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (sum_bound A f t) 2) (by positivity)

open scoped ComplexConjugate

theorem integral_phase (k : ℤ) :
    (∫ t : ℝ in 0..1, phase k t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [phase]
  · let c : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast hk)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he (t : ℝ) : phase k t = Complex.exp (c * t) := by
      unfold phase c
      congr 1
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    simp [c, hk, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_pair (k l : ℤ) (t : ℝ) :
    phase k t * conj (phase l t) = phase (k-l) t := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  ring

private theorem tuple_expansion {α : Type*} (A : Finset α) (f : α → ℤ) (n : ℕ) (t : ℝ) :
    (∑ a ∈ A, phase (f a) t)^n =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n => A), phase (∑ i, f (p i)) t := by
  rw [Finset.sum_pow']
  apply Finset.sum_congr rfl
  intro p _
  unfold phase
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem even_moment_eq_collisions {α : Type*} [DecidableEq α]
    (A : Finset α) (f : α → ℤ) (n : ℕ) :
    let T := Fintype.piFinset (fun _ : Fin n => A)
    (∫ t : ℝ in 0..1, ‖∑ a ∈ A, phase (f a) t‖ ^ (n * 2)) =
      (((T ×ˢ T).filter (fun p => (∑ i, f (p.1 i)) = ∑ i, f (p.2 i))).card : ℝ) := by
  classical
  intro T
  let freq (p : Fin n → α) : ℤ := ∑ i, f (p i)
  have he (t : ℝ) : ((‖∑ a ∈ A, phase (f a) t‖ ^ (n*2) : ℝ) : ℂ) =
      ∑ p ∈ T ×ˢ T, phase (freq p.1 - freq p.2) t := by
    rw [pow_mul, ← norm_pow, Complex.sq_norm, ← Complex.mul_conj, tuple_expansion]
    change (∑ p ∈ T, phase (freq p) t) * conj (∑ p ∈ T, phase (freq p) t) = _
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_product, phase_pair]
    rw [Finset.sum_comm]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun p _ => by
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop)]
  simp only [integral_phase, sub_eq_zero, Finset.sum_boole, Complex.ofReal_natCast, freq]

theorem sixth_eq_triple_count (A : Finset ℕ) (f : ℕ → ℤ) :
    (∫ t : ℝ in 0..1, ‖∑ a ∈ A, phase (f a) t‖ ^ 6) =
      (((Finset.univ : Finset ((Fin 3 → A) × (Fin 3 → A))).filter
        (fun p => (∑ i, f (p.1 i)) = ∑ i, f (p.2 i))).card : ℝ) := by
  classical
  have h := even_moment_eq_collisions (Finset.univ : Finset A) (fun a => f a) 3
  have hsum (t : ℝ) : (∑ a : A, phase (f a) t) = ∑ a ∈ A, phase (f a) t :=
    Finset.sum_attach A (fun a => phase (f a) t)
  simpa only [Fintype.piFinset_univ, Finset.univ_product_univ, hsum] using h

theorem eighth_of_triples (A : Finset ℕ) (f : ℕ → ℤ) (B : ℝ)
    (h : (((Finset.univ : Finset ((Fin 3 → A) × (Fin 3 → A))).filter
      (fun p => (∑ i, f (p.1 i)) = ∑ i, f (p.2 i))).card : ℝ) ≤ B * (A.card : ℝ)^3) :
    (∫ t : ℝ in 0..1, ‖∑ a ∈ A, phase (f a) t‖ ^ 8) ≤ B * (A.card : ℝ)^5 := by
  have h₆ := (sixth_eq_triple_count A f).le.trans h
  calc
    _ ≤ _ := eighth_le_sixth A f
    _ ≤ (A.card : ℝ)^2 * (B * (A.card : ℝ)^3) :=
      mul_le_mul_of_nonneg_left h₆ (sq_nonneg _)
    _ = _ := by ring

end EightMomentBridge
end

/-! Reduction of the frozen eighth moment to subpower mixed layers.
The threshold and the exceptional polynomial may depend on the input
polynomial and the exponent t. The cubic case uses the sixth moment. -/
namespace EightMoment
open Finset Polynomial EightComb
open EightMomentBridge
open scoped Classical

private theorem real_size {M t H : ℕ} (hm : 2 ≤ M) (ht : 0 < t) {ε : ℝ}
    (he : 1 ≤ ε * (t : ℝ)) (h : H ^ t < M) :
    (H : ℝ) ≤ (M : ℝ)^ε := by
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  apply le_of_pow_le_pow_left₀ ht.ne' (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  exact (show (H : ℝ)^t ≤ M by exact_mod_cast h.le).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM he)

private theorem small (P : Polynomial ℤ) (A : Finset ℕ) (b : ℕ) (ha : A.card ≤ b) :
    (JointMomentShapes.pairs P A 4).card ≤ b^4 * A.card^4 := by
  unfold JointMomentShapes.pairs
  apply (card_filter_le ..).trans
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)

/-- The combinatorial bound only uses the degree bound on G. In this
lemma G can vary with M and A, whereas the mixed level n is chosen last. -/
theorem estimate (P : Polynomial ℤ) (hp : 0 < P.natDegree)
    (ε : ℝ) (he : 0 < ε) (t : ℕ) (ht : 0 < t) (htε : 1 ≤ ε * (t : ℝ))
    (b D : ℕ)
    (h : ∀ M : ℕ, 2 ≤ M → b < M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      ∃ G : MvPolynomial (Fin 4) ℚ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
        ∀ n : ℤ, (mixed P A G n).card ^ t < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      ((JointMomentShapes.pairs P A 4).card : ℝ) ≤ C * (M : ℝ)^ε * (A.card : ℝ)^4 := by
  let L := 25 * (D + 1)^4 * P.natDegree
  let C := (24 : ℝ)^2 + (L : ℝ) + (b : ℝ)^4
  refine ⟨C,by unfold C; positivity,?_⟩
  intro M hm A ha
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hR : 1 ≤ (M : ℝ)^ε := Real.one_le_rpow hM he.le
  by_cases hm' : b < M
  · obtain ⟨G,hg,hD,hcap⟩ := h M hm hm' A ha
    let B := ⌊(M : ℝ)^ε⌋₊
    have hb (n : ℤ) : (mixed P A G n).card ≤ B :=
      Nat.le_floor (real_size hm ht htε (hcap n))
    have hB : (B : ℝ) ≤ (M : ℝ)^ε := Nat.floor_le (by positivity)
    have hL : 25 * (G.totalDegree+1)^4 * P.natDegree ≤ L := by
      unfold L
      gcongr
    have hc : (JointMomentShapes.pairs P A 4).card ≤ (24^2*B + L) * A.card^4 :=
      (bound P hp A G hg B hb).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hL _))
    have hc' : ((JointMomentShapes.pairs P A 4).card : ℝ) ≤
        ((24 : ℝ)^2 * B + L) * (A.card : ℝ)^4 := by exact_mod_cast hc
    apply hc'.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold C
    rw [add_mul,add_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hB (by positivity))
      (le_mul_of_one_le_right (by positivity) hR)).trans
        (le_add_of_nonneg_right (by positivity))
  · have hA : A.card ≤ b := by
      have ha' : A.card ≤ M := by
        simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card ha
      omega
    refine le_trans (show ((JointMomentShapes.pairs P A 4).card : ℝ) ≤
        (b : ℝ)^4 * (A.card : ℝ)^4 by exact_mod_cast small P A b hA) ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hc : (b : ℝ)^4 ≤ C := le_add_of_nonneg_left (by positivity)
    exact hc.trans (le_mul_of_one_le_right (by unfold C; positivity) hR)

theorem count (P : Polynomial ℤ) (hp : 4 ≤ P.natDegree)
    (h : ∀ t : ℕ, 0 < t → ∃ (b : ℕ) (G : MvPolynomial (Fin 4) ℚ), G ≠ 0 ∧
      ∀ M : ℕ, 2 ≤ M → b < M → ∀ A : Finset ℕ, A ⊆ Icc 1 M → ∀ n : ℤ,
        (mixed P A G n).card ^ t < M)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      ((JointMomentShapes.pairs P A 4).card : ℝ) ≤ C * (M : ℝ)^ε * (A.card : ℝ)^4 := by
  obtain ⟨u,hu⟩ := exists_nat_one_div_lt he
  have ht : 1 ≤ ε * ((u+1 : ℕ) : ℝ) := by
    rw [Nat.cast_add_one]
    exact ((div_lt_iff₀ (by positivity : 0 < (u : ℝ)+1)).mp hu).le
  obtain ⟨b,G,hg,hcap⟩ := h (u+1) (Nat.succ_pos _)
  exact estimate P (by omega) ε he (u+1) (Nat.succ_pos _) ht b G.totalDegree
    (fun M hm hm' A ha => ⟨G,hg,le_rfl,hcap M hm hm' A ha⟩)

/-- Forget the proof of membership in A when passing from ordered
collisions on a subtype to the unweighted orthogonality formula. -/
theorem integral_le (P : Polynomial ℤ) (A : Finset ℕ) :
    (∫ t : ℝ in (0:ℝ)..1, ‖∑ n ∈ A, phase (P.eval (n : ℤ)) t‖ ^ 8) ≤
      ((JointMomentShapes.pairs P A 4).card : ℝ) := by
  apply (even_moment_eq_collisions A (fun n => P.eval (n : ℤ)) 4).trans_le
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn (fun p : (Fin 4 → ↥A) × (Fin 4 → ↥A) =>
    ((fun i => (p.1 i).val), (fun i => (p.2 i).val)))
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  let x₁ (i : Fin 4) : ↥A := ⟨x.1 i,Fintype.mem_piFinset.mp h₁ i⟩
  let x₂ (i : Fin 4) : ↥A := ⟨x.2 i,Fintype.mem_piFinset.mp h₂ i⟩
  exact ⟨(x₁,x₂),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

theorem conditional
    (h : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ t : ℕ, 0 < t →
      ∃ (b : ℕ) (G : MvPolynomial (Fin 4) ℚ), G ≠ 0 ∧
        ∀ M : ℕ, 2 ≤ M → b < M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
          ∀ n : ℤ, (EightComb.mixed P A G n).card ^ t < M) : (by
  classical
  exact ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
    let K := fun t : ℝ => ∑ n ∈ A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))
    intervalIntegral (fun t : ℝ => ‖K t‖^8) 0 1 MeasureTheory.volume ≤ C * (M : ℝ)^ε * (A.card : ℝ)^(if P.natDegree = 3 then (5 : ℕ) else 4)) := by
  intro P hp ε he
  by_cases hc : P.natDegree = 3
  · obtain ⟨C,hC,hb⟩ := Conjectures.Goldbach.PolynomialTripleCollisions P hp ε he
    refine ⟨C,hC,?_⟩
    intro M hm A ha K
    rw [ite_eq_left hc]
    exact eighth_of_triples A (fun n => P.eval (n : ℤ)) (C * (M : ℝ)^ε) (hb M hm A ha)
  · have hd : 4 ≤ P.natDegree := by omega
    obtain ⟨C,hC,hb⟩ := count P hd (h P hd) ε he
    refine ⟨C,hC,?_⟩
    intro M hm A ha K
    rw [ite_eq_right hc]
    exact (integral_le P A).trans (hb M hm A ha)

end EightMoment

end
