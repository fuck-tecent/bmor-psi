import Conjectures.Goldbach.Ogp14FirstUnion13.Part5Cartan

open Finset Matrix
open scoped Classical
noncomputable section
namespace FirstUnion.Geometry.Dickson

variable {q : ℕ} [Fact q.Prime] {G : Subgroup (L q)}

lemma reindex {α : Type} [Fintype α] (e : Equiv.Perm α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q (e x)) :
    (univ.filter P).card = (univ.filter Q).card := by
  rw [card_filter,card_filter]
  exact Fintype.sum_equiv e _ _ fun x => by simp only [h x]

omit [Fact q.Prime] in
lemma act_mul (a b y : G) : act (a*b) y = act a (act b y) := by
  simp only [act,MulAut.conj_apply]; group

-- A tube consists of the nonscalars commuting with a conjugate of x.
-- Every nonempty fibre on the tube has the same size by commutativity
-- of centralizers. Its size is one or two copies of the centralizer.
def fibre (x y : G) := univ.filter fun g => Commute x (act g y)

lemma col {x y : G} (hx : ¬ central (mat G x)) (hy : y ∈ tube x) :
    (fibre x x).card = (fibre x y).card := by
  obtain ⟨hc,g,hg⟩ := tube_mem.mp hy
  refine reindex (Equiv.mulRight g) _ _ fun h => ?_
  change Commute x (act h x) ↔ Commute x (act (h*g) y)
  rw [act_mul]
  have hk : Commute (act h x) (act h (act g y)) := hg.map (MulAut.conj h)
  exact ⟨fun h' => comm_trans (mt (central_act h x).mp hx) h' hk,
    fun h' => comm_trans (mt (central_act h _).mp (mt (central_act g y).mp hc)) h' hk.symm⟩

lemma counting {x : G} (hx : ¬ central (mat G x)) :
    (tube x).card * (fibre x x).card = Fintype.card G * ((cent x).card - (scal G).card) := by
  let P (y g : G) := ¬ central (mat G y) ∧ Commute x (act g y)
  have row (g : G) : (univ.filter fun y => P y g).card =
      (cent x).card - (scal G).card := by
    rw [← card_sdiff_of_subset (scal_sub x)]
    have he : cent x \ scal G = univ.filter fun y =>
        ¬ central (mat G y) ∧ Commute x y := by
      ext y
      simp [cent,scal,and_comm]
    rw [he]
    refine reindex (MulAut.conj g).toEquiv _ _ fun y => ?_
    change P y g ↔ ¬ central (mat G (act g y)) ∧ _
    rw [central_act]; rfl
  have column (y : G) : (univ.filter (P y)).card =
      if y ∈ tube x then (fibre x x).card else 0 := by
    split
    · rename_i h
      rw [col hx h]
      unfold fibre; congr 1; ext g; simp only [mem_filter, P, (tube_mem.mp h).1,not_false_eq_true, true_and]
    · rename_i h
      simp only [card_eq_zero,filter_eq_empty_iff]
      exact fun g _ hg => h (tube_mem.mpr ⟨hg.1,g,hg.2⟩)
  calc
    _ = ∑ y, (univ.filter (P y)).card := by
      simp only [column,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
    _ = ∑ g, (univ.filter fun y => P y g).card := by
      simp only [card_filter]; rw [sum_comm]
    _ = _ := by simp [row]

omit [Fact q.Prime] in
lemma fixed (x g : G) : act g x = x ↔ Commute x g := by
  rw [act,MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  exact eq_comm

lemma coset (x a : G) :
    (univ.filter (fun g => act g x = act a x)).card = (cent x).card := by
  symm
  refine reindex (Equiv.mulLeft a) _ _ fun g => ?_
  change Commute x g ↔ act (a*g) x = act a x
  rw [act_mul,← fixed]
  exact (MulAut.conj a).injective.eq_iff.symm

lemma dichotomy (hq : 11 < q) (hn : ¬ q ∣ Nat.card G) {x : G} (hx : ¬ central (mat G x)) :
    (fibre x x).card = (cent x).card ∨ (fibre x x).card = 2 * (cent x).card := by
  have ht : (2:ZMod q) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ) : ZMod q) ≠ 0 from fun e =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q)
        ((CharP.cast_eq_zero_iff _ q 2).mp e))
  have choose (g : G) (h : Commute x (act g x)) (he : act g x ≠ x) :
      mat G (act g x) = (mat G x).trace • (1 : M q) - mat G x :=
    (two_choices ht (regular_disc hq hn hx) hx (h.map (mat G))
      (disc_act _ _) (trace_act _ _)).resolve_left (fun e => he (mat_inj e))
  by_cases hs : ∃ a, Commute x (act a x) ∧ act a x ≠ x
  · obtain ⟨a,ha,hne⟩ := hs
    right
    let s := univ.filter fun g => act g x = act a x
    have hd : Disjoint (cent x) s := by
      refine disjoint_left.mpr fun g hg hk => hne ?_
      exact (mem_filter.mp hk).2.symm.trans ((fixed x g).mpr (cent_mem.mp hg))
    have he : fibre x x = cent x ∪ s := by
      ext g
      simp only [fibre,s,mem_filter,mem_univ,true_and,mem_union,cent_mem,← fixed x g]
      constructor
      · intro h
        by_cases h' : act g x = x
        · exact Or.inl h'
        exact Or.inr (mat_inj ((choose g h h').trans (choose a ha hne).symm))
      · rintro (h|h) <;> rw [h]
        · exact ha
    rw [he,card_union_of_disjoint hd,show s.card = (cent x).card from coset _ _,two_mul]
  · left
    congr 1
    ext g
    simp only [fibre,mem_filter,mem_univ,true_and,cent_mem,← fixed x g]
    exact ⟨fun h => Classical.byContradiction fun h' => hs ⟨g,h,h'⟩, fun h => by rw [h]⟩

lemma scal_one : 0 < (scal G).card := by
  exact card_pos.mpr ⟨1,scal_mem.mpr ⟨1,by rw [map_one,one_smul]⟩⟩

lemma cent_lb (x : G) (n : ℕ) (hn : ∀ i : ℕ, 0 < i → i < n → ¬central (mat G (x^i))) :
    n * (scal G).card ≤ (cent x).card := by
  let f : ℕ × G → G := fun u => x^u.1 * u.2
  have aux (i j : ℕ) (a b : G) (ha : a ∈ scal G) (hb : b ∈ scal G)
      (hj : j < n) (he : x^i * a = x^j * b) : j ≤ i := by
    by_contra! hlt
    have eq : a = x^(j-i) * b := by
      apply mul_left_cancel (a := x^i)
      rwa [← mul_assoc,← pow_add, Nat.add_sub_of_le hlt.le]
    apply hn (j-i) (by omega) (by omega)
    obtain ⟨c,hc⟩ := scal_mem.mp ha
    obtain ⟨d,hd⟩ := scal_mem.mp hb
    have hne : d ≠ 0 := by
      intro hz
      have h1 := congrArg (mat G) (mul_inv_cancel b)
      rw [map_mul,map_one,hd,hz,zero_smul,zero_mul] at h1
      exact zero_ne_one h1
    rw [eq,map_mul,hd,Matrix.mul_smul,mul_one] at hc
    refine ⟨d⁻¹ * c,?_⟩
    rw [mul_smul,← hc,inv_smul_smul₀ hne]
  rw [← card_range n,← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨i,a⟩ h
    exact cent_mem.mpr (((Commute.refl x).pow_right i).mul_right
      (cent_mem.mp (scal_sub x (mem_product.mp h).2)))
  · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
    obtain ⟨hi,ha⟩ := mem_product.mp hi
    obtain ⟨hj,hb⟩ := mem_product.mp hj
    change x^i * a = x^j * b at he
    have eq := le_antisymm (aux j i b a hb ha (mem_range.mp hi) he.symm)
      (aux i j a b ha hb (mem_range.mp hj) he)
    subst j
    exact Prod.ext rfl (mul_left_cancel he)

lemma arithmetic {n c z t : ℕ} (hz : 0 < z) (hc : 2*z ≤ c)
    (eq : t*c = n*(c-z) ∨ t*(2*c) = n*(c-z)) :
    n ≤ 4*t ∧ (6*z ≤ c → 5*n ≤ 12*t ∧ (c < n → 10*n ≤ 12*t ∨ 2*t < n-z)) := by
  have hp : 0 < c := by omega
  have e : t*c + n*z = n*c ∨ t*(2*c) + n*z = n*c := by
    have hm := congrArg (fun a => n * a) (Nat.sub_add_cancel (show z ≤ c by omega))
    simp only [mul_add] at hm
    rcases eq with eq|eq <;> omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    rcases e with e|e <;> nlinarith
  intro hs
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    rcases e with e|e <;> nlinarith
  intro hcn
  rcases e with e|e
  · left
    apply Nat.le_of_mul_le_mul_right _ hp
    nlinarith
  · right
    rw [Nat.lt_sub_iff_add_lt]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le c)
    nlinarith

lemma estimate (hq : 11 < q) (hn : ¬ q ∣ Nat.card G) {x : G} (hx : ¬ central (mat G x)) :
    Fintype.card G ≤ 4*(tube x).card ∧
    (6*(scal G).card ≤ (cent x).card → 5*Fintype.card G ≤ 12*(tube x).card ∧
      ((cent x).card < Fintype.card G → 10*Fintype.card G ≤ 12*(tube x).card ∨
        2*(tube x).card < Fintype.card G - (scal G).card)) := by
  apply arithmetic scal_one
  · apply cent_lb
    intro i h1 h2
    rwa [show i = 1 by omega, pow_one]
  · have h := counting hx
    rcases dichotomy hq hn hx with he|he <;> rw [he] at h
    · exact Or.inl h
    · exact Or.inr h

lemma proper_cent {x y : G} (h : ¬ Commute x y) : (cent x).card < Fintype.card G := by
  rw [← card_univ]
  apply card_lt_card
  exact ⟨subset_univ _,fun hu => h (cent_mem.mp (hu (mem_univ y)))⟩

lemma tube_scal (x : G) : Disjoint (tube x) (scal G) :=
  disjoint_left.mpr fun _ h k => (tube_mem.mp h).1 (scal_mem.mp k)

lemma high (hq : 11 < q) (hn : ¬ q ∣ Nat.card G) (x y : G) (hne : ¬ Commute x y)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ 5 → ∀ c : ZMod q, (x.val.val)^n ≠ c • (1 : M q)) :
    ¬ central (mat G x) ∧ 5 * Fintype.card G ≤ 12 * (tube x).card ∧
      (10 * Fintype.card G ≤ 12 * (tube x).card ∨
        2 * (tube x).card < Fintype.card G - (scal G).card) := by
  have hpow (n : ℕ) (h1 : 0 < n) (h2 : n < 6) : ¬ central (mat G (x^n)) := by
    rw [map_pow]
    exact fun ⟨c,hc⟩ => h n h1 (by omega) c hc
  have hx : ¬ central (mat G x) := by simpa using hpow 1 (by decide) (by decide)
  obtain ⟨hl,hu⟩ := (estimate hq hn hx).2 (cent_lb x 6 hpow)
  exact ⟨hx,hl,hu (proper_cent hne)⟩
end FirstUnion.Geometry.Dickson

namespace FirstUnion.Geometry
open Dickson

-- The split and nonsplit elements have disjoint tubes. Each occupies at
-- least 5/12 of the group if the order is prime to q. No third tube
-- fits, and two tubes of this size cannot cover all nonscalars.
lemma dickson {q : ℕ} [Fact q.Prime] (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod q)))
    (A B : G) (ha : IsSquare ((A.val.val.trace)^2 - 4 * A.val.val.det))
    (hb : ¬ IsSquare ((B.val.val.trace)^2 - 4 * B.val.val.det))
    (hA : ∀ n : ℕ, 1 ≤ n → n ≤ 5 → ∀ c : ZMod q, (A.val.val)^n ≠ c • (1 : M q))
    (hB : ∀ n : ℕ, 1 ≤ n → n ≤ 5 → ∀ c : ZMod q, (B.val.val)^n ≠ c • (1 : M q))
    (hq : 11 < q) : q ∣ Nat.card G := by
  by_contra hn
  have hAc : ¬ central (mat G A) := fun ⟨c,hc⟩ => hA 1 (by decide) (by decide) c (by rw [pow_one]; exact hc)
  have hdis (g : G) : ¬ Commute A (act g B) := by
    intro hh
    have hs := comm_disc hAc (hh.map (mat G)) ha
    rw [disc_act] at hs
    exact hb hs
  have hne : ¬ Commute A B := by simpa [act] using hdis 1
  obtain ⟨_,hal,hau⟩ := high hq hn A B hne hA
  obtain ⟨hBc,hbl,hbu⟩ := high hq hn B A (fun e => hne e.symm) hB
  have hd := tube_disj hBc (x := A) fun h => by
    obtain ⟨g,hg⟩ := (tube_mem.mp h).2
    exact hdis g hg
  have hsum := card_le_univ (tube A ∪ tube B)
  rw [card_union_of_disjoint hd] at hsum
  have hg : 0 < (tube A).card := card_pos.mpr ⟨A,tube_mem.mpr ⟨hAc,1,by simp [act, Commute.refl]⟩⟩
  have he : tube A ∪ tube B ∪ scal G = univ := by
    apply eq_univ_of_forall
    intro x
    by_contra hx
    simp only [mem_union,not_or] at hx
    have hc := mt scal_mem.mpr hx.2
    have hl := (estimate hq hn hc).1
    have ht := card_le_univ (tube A ∪ tube B ∪ tube x)
    rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨tube_disj hc hx.1.1,tube_disj hc hx.1.2⟩),card_union_of_disjoint hd] at ht
    omega
  have ht := congrArg Finset.card he
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨tube_scal A,tube_scal B⟩),
    card_union_of_disjoint hd,card_univ] at ht
  omega
end FirstUnion.Geometry
end
