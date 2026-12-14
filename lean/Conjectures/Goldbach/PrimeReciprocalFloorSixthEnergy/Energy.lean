import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.SuccPred
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Int.Interval

/-! # Five-term rigidity and counting the collision pairs with a repeated prime -/

namespace ReciprocalFloor
open Finset
open scoped Classical
noncomputable section

abbrev Six (α : Type) := Fin 6 → α

def weight (X : ℕ) {P : Finset ℕ} (r : ↥P) : ℕ := 2 * (X/(r:ℕ))

def total {α : Type} (w : α → ℕ) (x : Six α) : ℕ := ∑ i, w (x i)

def FiveRigid {α : Type} (w : α → ℕ) : Prop :=
  ∀ (x y : Six α) (i j : Fin 6),
    (∑ k ∈ univ.erase i, w (x k)) = (∑ k ∈ univ.erase j, w (y k)) →
      ∀ k, k ≠ i → ∃ l, x k = y l

def denom (R : Finset ℕ) : ℕ := ∏ r ∈ R, r

lemma scaled_eq {L r : ℕ} (X : ℕ) (hd : r ∣ L) :
    X * (L/r) = L * (X/r) + X % r * (L/r) := by
  calc
    _ = (r*(X/r) + X % r) * (L/r) := by rw [Nat.div_add_mod]
    _ = r*(L/r) * (X/r) + X % r * (L/r) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hd]

lemma scaled_sum {s : Finset (Fin 6)} (u : Fin 6 → ℕ) (X L : ℕ)
    (hd : ∀ i ∈ s, u i ∣ L) (hp : ∀ i ∈ s, 0 < u i) :
    L * (∑ i ∈ s, X/u i) ≤ X * (∑ i ∈ s, L/u i) ∧
    X * (∑ i ∈ s, L/u i) ≤ L * (∑ i ∈ s, X/u i) + s.card * L := by
  have he : X * (∑ i ∈ s, L/u i) =
      L * (∑ i ∈ s, X/u i) + (∑ i ∈ s, X % (u i) * (L/u i)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i hi => scaled_eq X (hd i hi)
  rw [he]
  refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left ?_ _⟩
  rw [← sum_const_nat (s := s) (f := fun _ => L) (fun _ _ => rfl)]
  exact sum_le_sum fun i hi => (Nat.mul_le_mul_right _ (Nat.mod_lt X (hp i hi)).le).trans_eq
    (Nat.mul_div_cancel' (hd i hi))

lemma equal_scaled {s t : Finset (Fin 6)} (u v : Fin 6 → ℕ) (X L : ℕ)
    (hu : ∀ i ∈ s, u i ∣ L ∧ 0 < u i) (hv : ∀ i ∈ t, v i ∣ L ∧ 0 < v i)
    (hx : 6*L < X) (he : (∑ i ∈ s, X/u i) = (∑ i ∈ t, X/v i)) :
    (∑ i ∈ s, L/u i) = (∑ i ∈ t, L/v i) := by
  obtain ⟨hu₁,hu₂⟩ := scaled_sum (s := s) u X L (fun i hi => (hu i hi).1)
    (fun i hi => (hu i hi).2)
  obtain ⟨hv₁,hv₂⟩ := scaled_sum (s := t) v X L (fun i hi => (hv i hi).1)
    (fun i hi => (hv i hi).2)
  have hs : s.card ≤ 6 := by simpa using card_le_univ s
  have ht : t.card ≤ 6 := by simpa using card_le_univ t
  have hsl := (Nat.mul_le_mul_right L hs).trans_lt hx
  have htl := (Nat.mul_le_mul_right L ht).trans_lt hx
  rw [he] at hu₁ hu₂
  rcases lt_trichotomy (∑ i ∈ s, L/u i) (∑ i ∈ t, L/v i) with h | h | h
  · have h' := Nat.mul_le_mul_left X (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h'
    omega
  · exact h
  · have h' := Nat.mul_le_mul_left X (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h'
    omega

lemma denom_div {R : Finset ℕ} {p : ℕ} (hp : p ∈ R) (hpos : 0 < p) :
    denom R / p = ∏ q ∈ R.erase p, q := by
  unfold denom
  rw [← mul_prod_erase R (fun z => z) hp]
  exact Nat.mul_div_cancel_left _ hpos

lemma prime_quotient {R : Finset ℕ} (hpr : ∀ p ∈ R, p.Prime)
    {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) :
    p ∣ denom R / q ↔ p ≠ q := by
  rw [denom_div hq (hpr _ hq).pos]
  constructor
  · intro h
    obtain ⟨r,hr,hd⟩ := ((Nat.prime_iff.mp (hpr _ hp)).dvd_finsetProd_iff id).mp h
    have he := (Nat.prime_dvd_prime_iff_eq (hpr _ hp) (hpr _ (mem_erase.mp hr).2)).mp hd
    exact he.symm ▸ (mem_erase.mp hr).1
  · intro h
    exact dvd_prod_of_mem id (mem_erase.mpr ⟨h,hp⟩)

lemma scaled_support {R : Finset ℕ} (hpr : ∀ p ∈ R, p.Prime ∧ 6 < p)
    {s t : Finset (Fin 6)} (u v : Fin 6 → ℕ)
    (hu : ∀ i ∈ s, u i ∈ R) (hv : ∀ i ∈ t, v i ∈ R)
    (he : (∑ i ∈ s, denom R/u i) = (∑ i ∈ t, denom R/v i)) :
    ∀ i ∈ s, ∃ j ∈ t, u i = v j := by
  intro i hi
  let p := u i
  have hp : p ∈ R := hu i hi
  have hprime := fun x hx => (hpr x hx).1
  by_contra! h
  have hd : p ∣ (∑ k ∈ s, denom R/u k) := by
    rw [he]
    exact dvd_sum fun j hj => (prime_quotient hprime hp (hv _ hj)).mpr (h j hj)
  have hd' : p ∣ (∑ k ∈ s.filter (fun k => ¬p = u k), denom R/u k) := by
    refine dvd_sum fun k hk => ?_
    obtain ⟨hks,hk⟩ := mem_filter.mp hk
    exact (prime_quotient hprime hp (hu _ hks)).mpr hk
  rw [← sum_filter_add_sum_filter_not s (fun k => p = u k),Nat.dvd_add_left hd'] at hd
  let I := s.filter (fun k => p = u k)
  have hconst : (∑ k ∈ I, denom R/u k) = I.card * (denom R/p) := by
    exact sum_const_nat fun k hk => by rw [(mem_filter.mp hk).2]
  rw [hconst] at hd
  have hpc : p ∣ I.card := ((hpr _ hp).1.dvd_mul.mp hd).resolve_right
    (fun hh => ((prime_quotient hprime hp hp).mp hh) rfl)
  have hIc : 0 < I.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hI : I.card ≤ 6 := by simpa using card_le_univ I
  exact (hpr _ hp).2.not_ge ((Nat.le_of_dvd hIc hpc).trans hI)

lemma prime_five_rigid {K X : ℕ} {P : Finset ℕ} (hK : 7 ≤ K) (hX : 65536*K^10 ≤ X)
    (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K) : FiveRigid (weight X (P := P)) := by
  intro x y i j h k hk
  let s : Finset (Fin 6) := univ.erase i
  let t : Finset (Fin 6) := univ.erase j
  let u : Fin 6 → ℕ := fun a => x a
  let v : Fin 6 → ℕ := fun a => y a
  let R := s.image u ∪ t.image v
  have hR : ∀ p ∈ R, p.Prime ∧ K < p ∧ p ≤ 2*K := by
    intro p hp
    apply hP
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hp
      exact (x a).property
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hp
      exact (y a).property
  have hr : R.card ≤ 10 := by
    have hs : s.card = 5 := by simp [s]
    have ht : t.card = 5 := by simp [t]
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))
  have hb : denom R ≤ (2*K)^10 := by
    exact (prod_le_pow_card R id (2*K) (fun p hp => (hR p hp).2.2)).trans
      (Nat.pow_le_pow_right (by omega) hr)
  have hx : 6 * denom R < X := by
    rw [mul_pow] at hb
    have hpow : 0 < K^10 := by positivity
    omega
  have hu : ∀ a ∈ s, u a ∈ R := fun a ha => mem_union_left _ (mem_image_of_mem u ha)
  have hv : ∀ a ∈ t, v a ∈ R := fun a ha => mem_union_right _ (mem_image_of_mem v ha)
  have hprop : ∀ p ∈ R, p ∣ denom R ∧ 0 < p :=
    fun p hp => ⟨dvd_prod_of_mem id hp,(hR _ hp).1.pos⟩
  have he : (∑ a ∈ s, X/u a) = (∑ a ∈ t, X/v a) := by
    unfold weight at h
    rw [← mul_sum,← mul_sum] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hsum := equal_scaled (s := s) (t := t) u v X (denom R)
    (fun a ha => hprop _ (hu a ha)) (fun a ha => hprop _ (hv a ha)) hx he
  have hpr : ∀ p ∈ R, p.Prime ∧ 6 < p :=
    fun p hp => ⟨(hR _ hp).1,lt_trans (by omega : 6 < K) (hR _ hp).2.1⟩
  obtain ⟨l,_,hl⟩ := scaled_support hpr u v hu hv hsum k (mem_erase.mpr ⟨hk,mem_univ _⟩)
  exact ⟨l,Subtype.ext hl⟩

section Counting
variable {α : Type} [Fintype α]

def pairs (w : α → ℕ) : Finset (Six α × Six α) :=
  univ.filter (fun z => total w z.1 = total w z.2)

def Fresh (x y : Six α) : Prop :=
  Function.Injective x ∧ Function.Injective y ∧ ∀ i j, x i ≠ y j

def exceptional (w : α → ℕ) : Finset (Six α × Six α) :=
  (pairs w).filter (fun z => Fresh z.1 z.2)

def dependent (α : Type) [Fintype α] : Finset (Six α × Six α) :=
  (univ : Finset (Six α × Six (Fin 6))).image (fun z => (z.1,z.1 ∘ z.2))

def repeated (α : Type) [Fintype α] : Finset (Six α) :=
  (univ : Finset ((Fin 5 → α) × Six (Fin 5))).image (fun z => z.1 ∘ z.2)

def bucket (w : α → ℕ) (k : Six α × α) : Finset (Six α × Six α) :=
  (pairs w).filter (fun z => z.1 = k.1 ∧ z.2 0 = k.2)

def repPairs (w : α → ℕ) : Finset (Six α × Six α) :=
  (repeated α ×ˢ (univ : Finset α)).biUnion (bucket w)

def budget : ℕ := 6^6 + 2 * 5^6 * 6^6

omit [Fintype α] in
lemma overlap_factors {w : α → ℕ} (h5 : FiveRigid w) {x y : Six α}
    (hxy : total w x = total w y) {i j : Fin 6} (hij : x i = y j) :
    ∃ f : Six (Fin 6), y = x ∘ f := by
  have he : (∑ k ∈ univ.erase j, w (y k)) = (∑ k ∈ univ.erase i, w (x k)) := by
    unfold total at hxy
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ j), hij] at hxy
    exact (Nat.add_right_cancel hxy).symm
  have hsub : ∀ k, ∃ l, y k = x l := by
    intro k
    by_cases h : k = j
    · exact ⟨i,by rw [h,hij]⟩
    · exact h5 y x j i he k h
  choose f hf using hsub
  exact ⟨f,funext hf⟩

lemma mem_repeated_of_noninj {x : Six α} (h : ¬Function.Injective x) : x ∈ repeated α := by
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp h
  let y : Fin 5 → α := x ∘ i.succAbove
  have hsub : ∀ k, ∃ l, x k = y l := by
    intro k
    by_cases hk : k = i
    · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hne.symm
      exact ⟨l,by rw [hk,hij]; simp only [y,Function.comp_apply,hl]⟩
    · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hk
      exact ⟨l,by simp only [y,Function.comp_apply,hl]⟩
  choose f hf using hsub
  exact mem_image.mpr ⟨(y,f),mem_univ _,(funext hf).symm⟩

lemma dependent_card (α : Type) [Fintype α] :
    (dependent α).card ≤ Fintype.card α ^ 6 * 6^6 := by
  unfold dependent
  refine card_image_le.trans ?_
  simp [Six]

lemma repeated_card (α : Type) [Fintype α] :
    (repeated α).card ≤ Fintype.card α ^ 5 * 5^6 := by
  unfold repeated
  refine card_image_le.trans ?_
  simp [Six]

lemma bucket_card {w : α → ℕ} (h5 : FiveRigid w) (k : Six α × α) :
    (bucket w k).card ≤ 6^6 := by
  by_cases h : (bucket w k).Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨hz₁,hz₂,hz₃⟩ := mem_filter.mp hz
    let I := (univ : Finset (Six (Fin 6))).image (fun f => (k.1,z.2 ∘ f))
    have hsub : bucket w k ⊆ I := by
      intro u hu
      obtain ⟨hu₁,hu₂,hu₃⟩ := mem_filter.mp hu
      have hs : total w z.2 = total w u.2 := by
        rw [← (mem_filter.mp hz₁).2,← (mem_filter.mp hu₁).2,hz₂,hu₂]
      obtain ⟨f,hf⟩ := overlap_factors h5 hs (hz₃.trans hu₃.symm)
      exact mem_image.mpr ⟨f,mem_univ _,Prod.ext hu₂.symm hf.symm⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    simp [Six]
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma repPairs_card {w : α → ℕ} (h5 : FiveRigid w) :
    (repPairs w).card ≤ Fintype.card α ^ 6 * (5^6 * 6^6) := by
  unfold repPairs
  refine (card_biUnion_le_card_mul _ _ _ (fun k _ => bucket_card h5 k)).trans ?_
  rw [card_product,card_univ]
  calc
    _ ≤ ((Fintype.card α ^ 5 * 5^6) * Fintype.card α) * 6^6 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (repeated_card α))
    _ = _ := by ring

lemma mem_repPairs {w : α → ℕ} {x y : Six α}
    (hxy : total w x = total w y) (hx : ¬Function.Injective x) :
    (x,y) ∈ repPairs w := by
  refine mem_biUnion.mpr ⟨(x,y 0),mem_product.mpr ⟨mem_repeated_of_noninj hx,mem_univ _⟩,?_⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxy⟩,rfl,rfl⟩

lemma pairs_card {w : α → ℕ} (h5 : FiveRigid w) :
    (pairs w).card ≤ (exceptional w).card + budget * Fintype.card α ^ 6 := by
  have hsub : pairs w ⊆ exceptional w ∪
      (dependent α ∪ (repPairs w ∪ (repPairs w).image Prod.swap)) := by
    rintro ⟨x,y⟩ h
    have hxy : total w x = total w y := (mem_filter.mp h).2
    by_cases hx : Function.Injective x
    · by_cases hy : Function.Injective y
      · by_cases hd : ∀ i j, x i ≠ y j
        · exact mem_union_left _ (mem_filter.mpr ⟨h,hx,hy,hd⟩)
        · push Not at hd
          obtain ⟨i,j,hij⟩ := hd
          obtain ⟨f,hf⟩ := overlap_factors h5 hxy hij
          exact mem_union_right _ (mem_union_left _
            (mem_image.mpr ⟨(x,f),mem_univ _,Prod.ext rfl hf.symm⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _
          (mem_image.mpr ⟨(y,x),mem_repPairs hxy.symm hy,rfl⟩)))
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_repPairs hxy hx)))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_union_le _ _).trans ((Nat.add_le_add (dependent_card α)
    ((card_union_le _ _).trans (Nat.add_le_add (repPairs_card h5)
      (card_image_le.trans (repPairs_card h5))))).trans ?_)
  unfold budget
  exact le_of_eq (by ring)

end Counting
def floorImage (X : ℕ) (P : Finset ℕ) : Finset ℕ :=
  P.image (fun r => 2*(X/r))

def energy (X : ℕ) (P : Finset ℕ) : ℕ :=
  let B := floorImage X P
  let T := (univ : Finset (Six (↥B)))
  ((T.product T).filter (fun z =>
    (∑ i : Fin 6, (z.1 i : ℕ)) = ∑ i : Fin 6, (z.2 i : ℕ))).card

lemma energy_le_pairs (X : ℕ) (P : Finset ℕ) :
    energy X P ≤ (pairs (weight X (P := P))).card := by
  let B := floorImage X P
  let f : ↥P → ↥B := fun p =>
    ⟨weight X p,mem_image.mpr ⟨p.val,p.property,rfl⟩⟩
  have hf : ∀ b : ↥B, ∃ p : ↥P, f p = b := by
    intro b
    obtain ⟨r,hr,he⟩ := mem_image.mp b.property
    exact ⟨⟨r,hr⟩,Subtype.ext he⟩
  choose g hg using hf
  let F : Six (↥P) × Six (↥P) → Six (↥B) × Six (↥B) :=
    fun z => (f ∘ z.1,f ∘ z.2)
  let S := (pairs (weight X (P := P))).image F
  have hs : S.card ≤ (pairs (weight X (P := P))).card := card_image_le
  refine le_trans ?_ hs
  unfold energy
  dsimp only
  apply card_le_card
  rintro ⟨x,y⟩ hxy
  have hx : f ∘ (g ∘ x) = x := funext fun i => hg (x i)
  have hy : f ∘ (g ∘ y) = y := funext fun i => hg (y i)
  refine mem_image.mpr ⟨(g ∘ x,g ∘ y),?_,Prod.ext hx hy⟩
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change (∑ i, ((f ∘ (g ∘ x)) i : ℕ)) = (∑ i, ((f ∘ (g ∘ y)) i : ℕ))
  rw [hx,hy]
  exact (mem_filter.mp hxy).2

lemma energy_le_exceptional {K X : ℕ} {P : Finset ℕ} (hK : 7 ≤ K) (hX : 65536*K^10 ≤ X)
    (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K) :
    energy X P ≤ (exceptional (weight X (P := P))).card + budget * P.card ^ 6 := by
  simpa using (energy_le_pairs X P).trans (pairs_card (prime_five_rigid hK hX hP))

def DistinctBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (K X : ℕ) (P : Finset ℕ), 7 ≤ K → 65536*K^10 ≤ X →
      (∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K) →
      ((exceptional (weight X (P := P))).card : ℝ) ≤ C*(K:ℝ)^ε*(P.card:ℝ)^6

theorem frozen_of_distinct (h : DistinctBound) : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (K X : ℕ) (P : Finset ℕ), 7 ≤ K → 65536 * K^10 ≤ X →
        (∀ r ∈ P, Nat.Prime r ∧ K < r ∧ r ≤ 2*K) →
        let B := P.image (fun r => 2*(X/r))
        let T := (Finset.univ : Finset (Fin 6 → ↥B))
        (((T.product T).filter (fun uv =>
          (∑ i : Fin 6, (uv.1 i : ℕ)) = ∑ i : Fin 6, (uv.2 i : ℕ))).card : ℝ)
             ≤ C*(K:ℝ)^ε*(P.card:ℝ)^6) := by
  intro ε hε
  obtain ⟨C,hC,hE⟩ := h ε hε
  refine ⟨C + (budget:ℝ),by positivity,?_⟩
  intro K X P hK hX hP
  change (energy X P : ℝ) ≤ _
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from by omega)
  have he := Real.one_le_rpow hK' hε.le
  calc
    _ ≤ ((exceptional (weight X (P := P))).card:ℝ) + (budget:ℝ)*(P.card:ℝ)^6 := by
      exact_mod_cast energy_le_exceptional hK hX hP
    _ ≤ C*(K:ℝ)^ε*(P.card:ℝ)^6 + (budget:ℝ)*(K:ℝ)^ε*(P.card:ℝ)^6 := by
      refine add_le_add (hE K X P hK hX hP) (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact le_mul_of_one_le_right (by positivity) he
    _ = _ := by ring

lemma scaled_strict (u : Six ℕ) (X L : ℕ) (hL : 0 < L)
    (hd : ∀ i, u i ∣ L) (hp : ∀ i, 0 < u i) :
    X * (∑ i, L/u i) < L * (∑ i, X/u i) + 6 * L := by
  have he : X * (∑ i, L/u i) =
      L * (∑ i, X/u i) + (∑ i, X % (u i) * (L/u i)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => scaled_eq X (hd i)
  rw [he]
  refine Nat.add_lt_add_left ?_ _
  have hs : (∑ i : Fin 6, L) = 6 * L := by simp
  rw [← hs]
  exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt X (hp i))
      (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (hd i)) hL)).trans_eq (Nat.mul_div_cancel' (hd i))

section Products
variable {P : Finset ℕ}

def base (x : Six (↥P)) : ℕ := ∏ i, (x i : ℕ)

def num (x : Six (↥P)) : ℕ := ∑ i, base x/(x i : ℕ)

def defect (x y : Six (↥P)) : ℤ := ↑(num x * base y) - ↑(num y * base x)

lemma base_pos {K : ℕ} (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K) (x : Six (↥P)) :
    0 < base x := prod_pos fun i _ => (hP _ (x i).property).1.pos

lemma base_range {K : ℕ} (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K) (x : Six (↥P)) :
    K^6 ≤ base x ∧ base x ≤ 64*K^6 := by
  unfold base
  constructor
  · have h := pow_card_le_prod (univ : Finset (Fin 6)) (fun i => (x i : ℕ)) K
      (fun i _ => (hP _ (x i).property).2.1.le)
    simpa using h
  · have h := prod_le_pow_card (univ : Finset (Fin 6)) (fun i => (x i : ℕ)) (2*K)
      (fun i _ => (hP _ (x i).property).2.2)
    simpa [mul_pow] using h

lemma base_dvd (x : Six (↥P)) (i : Fin 6) : (x i : ℕ) ∣ base x :=
  dvd_prod_of_mem (fun j => (x j : ℕ)) (mem_univ i)

lemma base_div {K : ℕ} (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K)
    (x : Six (↥P)) (i : Fin 6) :
    base x / (x i : ℕ) = ∏ j ∈ univ.erase i, (x j : ℕ) := by
  unfold base
  rw [← mul_prod_erase univ (fun j => (x j : ℕ)) (mem_univ i)]
  exact Nat.mul_div_cancel_left _ (hP _ (x i).property).1.pos

lemma num_unit {K : ℕ} (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K)
    {x : Six (↥P)} (hinj : Function.Injective x) :
    (base x).Coprime (num x) := by
  apply Nat.coprime_of_dvd
  intro p hp hd hn
  obtain ⟨i,_,hi⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun j => (x j : ℕ))).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (hP _ (x i).property).1).mp hi
  have hother : p ∣ ∑ j ∈ univ.erase i, base x / (x j : ℕ) := by
    refine dvd_sum fun j hj => ?_
    rw [base_div hP]
    exact dvd_trans hi (dvd_prod_of_mem (fun j => (x j : ℕ))
      (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ _⟩))
  unfold num at hn
  rw [← sum_erase_add _ _ (mem_univ i),Nat.dvd_add_right hother,base_div hP] at hn
  obtain ⟨j,hj,hdj⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun j => (x j : ℕ))).mp hn
  have hej := (Nat.prime_dvd_prime_iff_eq hp (hP _ (x j).property).1).mp hdj
  exact (mem_erase.mp hj).1 (hinj (Subtype.ext (hej.symm.trans he)))

lemma same_base_factor {K : ℕ} (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K)
    {y z : Six (↥P)} (he : base y = base z) : ∃ f : Six (Fin 6), y = z ∘ f := by
  have hsub : ∀ i, ∃ j, y i = z j := by
    intro i
    have hd := base_dvd y i
    rw [he] at hd
    have hp := (hP _ (y i).property).1
    obtain ⟨j,_,hj⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun j => (z j : ℕ))).mp hd
    exact ⟨j,Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp (hP _ (z j).property).1).mp hj)⟩
  choose f hf using hsub
  exact ⟨f,funext hf⟩
end Products

section DefectBound
variable {P : Finset ℕ} {K X : ℕ}

def size (K X : ℕ) : ℕ := 24576*K^12/X

lemma defect_sub_le (hX : 0 < X) (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K)
    {x y : Six (↥P)} (he : total (weight X) x = total (weight X) y) :
    num x * base y - num y * base x ≤ size K X := by
  have hsum : (∑ i, X/(x i : ℕ)) = (∑ i, X/(y i : ℕ)) := by
    unfold total weight at he
    rw [← mul_sum,← mul_sum] at he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  have ha : X*num x ≤ base x*(∑ i, X/(x i : ℕ)) + 6 * base x := by
    exact (scaled_strict (fun i => (x i : ℕ)) X (base x) (base_pos hP x) (base_dvd x)
      (fun i => (hP _ (x i).property).1.pos)).le
  have hb : base y*(∑ i, X/(y i : ℕ)) ≤ X*num y :=
    (scaled_sum (s := univ) (fun i => (y i : ℕ)) X (base y) (fun i _ => base_dvd y i)
      (fun i _ => (hP _ (y i).property).1.pos)).1
  have hmul : num x * base y * X ≤ num y * base x * X + 24576*K^12 := by
    calc
      _ = X*num x*base y := by ring
      _ ≤ (base x * (∑ i, X/(x i : ℕ)) + 6*base x)*base y := Nat.mul_le_mul_right _ ha
      _ = (base y * (∑ i, X/(y i : ℕ))) * base x + 6 * (base x * base y) := by rw [hsum];ring
      _ ≤ X*num y * base x + 6*((64*K^6)*(64*K^6)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul_left _
          (Nat.mul_le_mul (base_range hP x).2 (base_range hP y).2))
      _ = _ := by ring
  exact (Nat.le_div_iff_mul_le hX).mpr (by rw [Nat.sub_mul];omega)

lemma defect_range (hX : 0 < X) (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K)
    {x y : Six (↥P)} (he : total (weight X) x = total (weight X) y) :
    defect x y ∈ Icc (-(size K X:ℤ)) (size K X:ℤ) := by
  have h₁ := defect_sub_le hX hP he
  have h₂ := defect_sub_le hX hP he.symm
  rw [mem_Icc,defect]
  omega

end DefectBound

end
end ReciprocalFloor
