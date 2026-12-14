import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CollisionDefs

/-! A maximal set of coordinates with no short linear relation parametrizes
the tuple, up to a bounded choice of equations for the remaining coordinates. -/

noncomputable section
namespace ShortAP.Collision

open Finset
open scoped BigOperators

abbrev Row (d : ℕ) := Fin d → ℤ

variable {q d : ℕ}

def value (v : Row d) (x : Fin d → ZMod q) : ZMod q :=
  ∑ i, (v i : ZMod q) * x i

def On (I : Finset (Fin d)) (v : Row d) : Prop :=
  ∀ i, i ∉ I → v i = 0

def Free (I : Finset (Fin d)) (x : Fin d → ZMod q) : Prop :=
  ∀ v : Row d, (∀ i, -8 ≤ v i ∧ v i ≤ 8) → On I v → value v x = 0 → v = 0

private abbrev Codes (d : ℕ) := Fin d → Fin d → Set.Icc (-8:ℤ) 8

private def Fits (I : Finset (Fin d)) (M : Codes d) (x : Fin d → ZMod q) : Prop :=
  ∀ i ∉ I, (M i i).val ≠ 0 ∧ On (insert i I) (fun j => (M i j).val) ∧
    value (fun j => (M i j).val) x = 0

private theorem cover (x : Fin d → ZMod q) :
    ∃ I : Finset (Fin d), Free I x ∧ ∃ M : Codes d, Fits I M x := by
  classical
  have h0 : Free ∅ x := by
    intro v _ hv _
    exact funext fun i => hv i (notMem_empty _)
  let S := (univ : Finset (Finset (Fin d))).filter (fun I => Free I x)
  obtain ⟨I,hI,hmax⟩ := S.exists_max_image Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  have hi := (mem_filter.mp hI).2
  refine ⟨I, hi, ?_⟩
  have one (i : Fin d) : ∃ c : Fin d → Set.Icc (-8:ℤ) 8, i ∉ I →
      (c i).val ≠ 0 ∧ On (insert i I) (fun j => (c j).val) ∧
      value (fun j => (c j).val) x = 0 := by
    by_cases h : i ∈ I
    · exact ⟨fun _ => ⟨0, by norm_num⟩, fun h' => (h' h).elim⟩
    have hnot : ¬ Free (insert i I) x := by
      intro he
      have hh := hmax (insert i I) (mem_filter.mpr ⟨mem_univ _,he⟩)
      rw [card_insert_of_notMem h] at hh
      omega
    unfold Free at hnot
    push Not at hnot
    obtain ⟨v,hv,hs,he,hn⟩ := hnot
    refine ⟨fun j => ⟨v j,hv j⟩, fun _ => ⟨?_,hs,he⟩⟩
    intro hz
    refine hn (hi v hv ?_ he)
    intro j hj
    by_cases h' : j = i
    · subst j; exact hz
    · exact hs j (by simp [h', hj])
  choose M hM using one
  exact ⟨M,hM⟩

private theorem small_ne {v : ℤ} (hq : 8 < q) (hv : -8 ≤ v ∧ v ≤ 8) (hn : v ≠ 0) :
    (v : ZMod q) ≠ 0 := by
  intro he
  have h := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp he)
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h
  omega

private theorem inj [Fact q.Prime] (hq : 8 < q) {I : Finset (Fin d)} {M : Codes d}
    {x y : Fin d → ZMod q} (hx : Fits I M x) (hy : Fits I M y)
    (h : (fun i : I => x i) = (fun i : I => y i)) : x = y := by
  have ha (i : Fin d) (hi : i ∈ I) : x i = y i := congrFun h ⟨i,hi⟩
  ext i
  by_cases hi : i ∈ I
  · exact ha i hi
  obtain ⟨hne,hs,hv⟩ := hx i hi
  have hw := (hy i hi).2.2
  let v : Row d := fun j => (M i j).val
  have hd : value v x - value v y = (v i : ZMod q) * x i - (v i : ZMod q) * y i := by
    rw [value, value, ← sum_sub_distrib]
    refine sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => ?_)
    by_cases hj' : j ∈ I
    · rw [ha j hj', sub_self]
    · have hz : v j = 0 := hs j (by simp [hj,hj'])
      simp [hz]
  have hvi : (v i : ZMod q) ≠ 0 := small_ne hq (M i i).property hne
  exact mul_left_cancel₀ hvi (sub_eq_zero.mp (hd.symm.trans (by rw [show value v x = 0 from hv,
    show value v y = 0 from hw, sub_zero])))

def countConst (d : ℕ) : ℕ := Fintype.card (Finset (Fin d) × Codes d)

private theorem size_bound [Fact q.Prime] (hq : 8 < q)
    (E : Finset (Fin d → ZMod q)) (r : ℕ)
    (h : ∀ x ∈ E, ∀ I : Finset (Fin d), Free I x → I.card + r ≤ d) :
    E.card * q^r ≤ countConst d * q^d := by
  classical
  let B (u : Finset (Fin d) × Codes d) := E.filter fun x => Free u.1 x ∧ Fits u.1 u.2 x
  have hc : E ⊆ univ.biUnion B := by
    intro x hx
    obtain ⟨I,hi,M,hm⟩ := cover x
    exact mem_biUnion.mpr ⟨(I,M),mem_univ _,mem_filter.mpr ⟨hx,hi,hm⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card hc).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _u : Finset (Fin d) × Codes d, q^d := by
      refine sum_le_sum fun u _ => ?_
      rcases (B u).eq_empty_or_nonempty with he|⟨x,hx⟩
      · simp [he]
      have hsize : (B u).card ≤ (univ : Finset (u.1 → ZMod q)).card := by
        refine card_le_card_of_injOn (fun y i => y i) (fun _ _ => mem_univ _) ?_
        exact fun _ hy _ hz => inj hq (mem_filter.mp hy).2.2 (mem_filter.mp hz).2.2
      rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe] at hsize
      refine (Nat.mul_le_mul_right _ hsize).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (h x (mem_filter.mp hx).1 u.1 (mem_filter.mp hx).2.1)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; rfl

theorem estimate [NeZero q] (hp : q.Prime) (hq : 8 < q)
    (E : (Fin d → ZMod q) → Prop) [DecidablePred E] (r : ℕ)
    (h : ∀ x, E x → ∀ I : Finset (Fin d), Free I x → I.card + r ≤ d) :
    (𝔼 x, if E x then (1:ℝ) else 0) ≤ (countConst d : ℝ) / (q:ℝ)^r := by
  let : Fact q.Prime := ⟨hp⟩
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  rw [expect_eq_sum_div_card, sum_boole, card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast size_bound hq (univ.filter E) r (fun x hx => h x (mem_filter.mp hx).2)

end ShortAP.Collision
