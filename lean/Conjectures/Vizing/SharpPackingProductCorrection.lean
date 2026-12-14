import Mathlib
import Conjectures.Vizing.PackingPairingCompletion
import Conjectures.Vizing.MinimumDominationBlockReplacement
import Conjectures.Vizing.CleanRowPackingSelection
import Conjectures.Vizing.ReservationAndExactDensitySlice

section

namespace PackingCorrection

open scoped Classical

noncomputable section

variable {V W : Type}

def cov (G : SimpleGraph V) (S T : Finset V) : Prop :=
  ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x

def minCov (G : SimpleGraph V) (T : Finset V) (k : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ cov G S T} k

def dom (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)) : Prop :=
  ∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x

def flipD (D : Finset (V × W)) : Finset (W × V) :=
  D.image Prod.swap

def rect (D : Finset (V × W)) (S : Finset V) (T : Finset W) : ℝ :=
  ((D.filter fun z => z.1 ∈ S ∧ z.2 ∈ T).card : ℝ)

variable [Fintype V] [Fintype W]

def nb (G : SimpleGraph V) (x : V) : Finset V :=
  Finset.univ.filter fun y => y = x ∨ G.Adj y x

def pack (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (nb G g) (nb G x)

def maxPack (G : SimpleGraph V) (u : ℕ) : Prop :=
  IsGreatest {m : ℕ | ∃ P : Finset V, P.card = m ∧ pack G P} u

def rest (G : SimpleGraph V) (P : Finset V) : Finset V :=
  Finset.univ \ P.biUnion (nb G)

def col (D : Finset (V × W)) (h : W) : Finset V :=
  Finset.univ.filter fun g => (g,h) ∈ D

def row (D : Finset (V × W)) (g : V) : Finset W :=
  Finset.univ.filter fun h => (g,h) ∈ D

def proj (H : SimpleGraph W) (D : Finset (V × W)) (h : W) : Finset V :=
  (nb H h).biUnion (col D)

def charge (G : SimpleGraph V) (D : Finset (V × W)) (Q I : Finset W)
    (π : W → Finset W) (g : V) : ℝ :=
  ((row D g).card : ℝ) - ((row D g ∩ Q).card : ℝ) -
    ((I.filter fun i => g ∈ rest G ((π i).biUnion (col D))).card : ℝ)

def freq (Q : Finset W) (R : W → Finset V) (g : V) : ℝ :=
  ((Q.filter fun h => g ∈ R h).card : ℝ)

def budget (H : SimpleGraph W) (D : Finset (V × W)) (Q : Finset W)
    (k u : ℕ) : ℝ :=
  ∑ h ∈ Q, (((col D h).card : ℝ) + ((proj H D h).card : ℝ) - 2 * k + u)

end

end PackingCorrection
end

section
namespace PackingCorrection

open scoped Classical

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
variable {k l u v : ℕ}

section
variable [Nonempty V]

theorem param_bounds (hk : minCov G Finset.univ k) (hu : maxPack G u) :
    0 < u ∧ u ≤ k := by
  constructor
  · obtain ⟨a⟩ := (inferInstance : Nonempty V)
    change 1 ≤ u
    refine hu.2 ⟨{a}, Finset.card_singleton a, ?_⟩
    intro x hx y hy hxy
    exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  · obtain ⟨S, hSk, hS⟩ := hk.1
    obtain ⟨P, hPu, hP⟩ := hu.1
    have hit (x : V) : ∃ y ∈ S, y ∈ nb G x := by
      obtain ⟨y, hy, hyx⟩ := hS x (Finset.mem_univ x)
      exact ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx⟩⟩
    choose f hf hnb using hit
    rw [← hPu, ← hSk]
    refine Finset.card_le_card_of_injOn f (fun x _ => hf x) ?_
    intro x hx y hy he
    by_contra hxy
    exact Finset.disjoint_left.mp (hP x hx y hy hxy) (hnb x) (he.symm ▸ hnb y)

end

private theorem br_rescale {a b c d m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : c / a + d / b - c / a * (d / b) ≤ m / (a * b)) :
    c * b + a * d - c * d ≤ m := by
  have ht := (le_div_iff₀ (mul_pos ha hb)).mp h
  rw [sub_mul, add_mul, ← mul_assoc (c / a) a b, div_mul_cancel₀ _ ha.ne',
    mul_left_comm (d / b) a b, div_mul_cancel₀ _ hb.ne', div_mul_div_comm,
    div_mul_cancel₀ _ (mul_pos ha hb).ne'] at ht
  exact ht

private theorem br_blocks (hl : minCov H Finset.univ l) (Q : Finset W) :
    ∃ (I : Finset W) (π : W → Finset W),
      minCov H (rest H Q) I.card ∧
      I.biUnion π = rest H Q ∧
      (∀ i ∈ I, π i ⊆ nb H i) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j)) ∧
      l ≤ Q.card + I.card ∧ I.card ≤ l := by
  obtain ⟨S, hSl, hS⟩ := hl.1
  have hs : cov H S (rest H Q) := fun x _ => hS x (Finset.mem_univ x)
  have ex : ∃ n : ℕ, ∃ J : Finset W, J.card = n ∧ cov H J (rest H Q) :=
    ⟨l, S, hSl, hs⟩
  have hmin : minCov H (rest H Q) (Nat.find ex) := Nat.isLeast_find ex
  obtain ⟨I, hcard, hI⟩ := hmin.1
  have hm : minCov H (rest H Q) I.card := by
    rw [hcard]
    exact hmin
  obtain ⟨π, hπ, hc, hdis⟩ :=
    (Conjectures.Vizing.MinimumDominationBlockReplacement W H (rest H Q) I hI hm).1
  refine ⟨I, π, hm, hπ, ?_, hdis, ?_, hm.2 ⟨S, hSl, hs⟩⟩
  · intro i hi x hx
    obtain ⟨y, hy, hyx⟩ := hc i hi x hx
    have he : y = i := Finset.mem_singleton.mp hy
    subst y
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hyx.imp Eq.symm SimpleGraph.Adj.symm⟩
  · have hall : cov H (Q ∪ I) Finset.univ := by
      intro x hx
      by_cases h : x ∈ Q.biUnion (nb H)
      · obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp h
        have hnear : x = y ∨ H.Adj x y := (Finset.mem_filter.mp hxy).2
        exact ⟨y, Finset.mem_union.mpr (.inl hy), hnear.imp Eq.symm SimpleGraph.Adj.symm⟩
      · obtain ⟨y, hy, hyx⟩ := hI x (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact ⟨y, Finset.mem_union.mpr (.inr hy), hyx⟩
    exact le_trans (hl.2 ⟨Q ∪ I, rfl, hall⟩) (Finset.card_union_le Q I)

private theorem br_budget {a p n k u r : ℝ}
    (h : u - r + (n - p) ≤ n - k + a - k + u) :
    u - r ≤ a + p - 2 * k + u := by
  linarith only [h]

variable [Nonempty V] [Nonempty W]

theorem reserve_bound (hd : dom G H D)
    (hk : minCov G Finset.univ k) (hl : minCov H Finset.univ l)
    (hu : maxPack G u) (hv : maxPack H v) :
    (u : ℝ) * l + (k : ℝ) * v - (u : ℝ) * v ≤ D.card := by
  obtain ⟨hu0, huk⟩ := param_bounds hk hu
  obtain ⟨hv0, hvl⟩ := param_bounds hl hv
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hu0 huk)
  have hl0 : 0 < (l : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hv0 hvl)
  exact br_rescale hk0 hl0
    (Conjectures.Vizing.ReservationAndExactDensitySlice V W G H D hd k l u v hk hl hu hv).1

theorem choose_rows (hd : dom G H D)
    (hk : minCov G Finset.univ k) (hl : minCov H Finset.univ l)
    (hu : maxPack G u) (hv : maxPack H v)
    (Q : Finset W) (hQ : pack H Q) (qv : Q.card = v) :
    ∃ (I : Finset W) (π : W → Finset W) (R : W → Finset V),
      I.biUnion π = rest H Q ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j)) ∧
      (l : ℝ) ≤ (v : ℝ) + I.card ∧ (I.card : ℝ) ≤ l ∧
      (∀ h ∈ Q, R h ⊆ rest G (col D h) ∧ pack G (R h) ∧
        (u : ℝ) - (R h).card ≤
          ((col D h).card : ℝ) + (proj H D h).card - 2 * k + u) ∧
      (∀ g : V, 0 ≤ charge G D Q I π g ∧
        freq Q R g - charge G D Q I π g ≤ (v : ℝ) + I.card - l) := by
  obtain ⟨I, π, hm, hπ, hsub, hdis, hlo, hhi⟩ := br_blocks hl Q
  obtain ⟨R, hR, hg⟩ :=
    Conjectures.Vizing.CleanRowPackingSelection V W G H D hd k l u v hk hl hu hv
      Q I π hm hπ hsub hdis hQ
  refine ⟨I, π, R, hπ, hdis, ?_, Nat.cast_le.mpr hhi, ?_, ?_⟩
  · rw [← qv, ← Nat.cast_add]
    exact Nat.cast_le.mpr hlo
  · intro h hh
    have hr := hR h hh
    refine ⟨hr.1, hr.2.1, ?_⟩
    exact br_budget (n := ∑ j ∈ nb H h, ((col D j).card : ℝ)) hr.2.2.2.1
  · intro g
    have hmax : max 0 (freq Q R g - ((Q.card : ℝ) + I.card - l)) ≤ charge G D Q I π g :=
      (hg g).1
    rw [qv] at hmax
    obtain ⟨h0, hf⟩ := max_le_iff.mp hmax
    exact ⟨h0, sub_le_comm.mp hf⟩

end

end PackingCorrection
end

section
namespace PackingCorrection

open scoped Classical

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {k u : ℕ}

private theorem bl_pack_iff (P : Finset V) :
    pack G P ↔ ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      ¬ ∃ x, (x = a ∨ G.Adj x a) ∧ (x = b ∨ G.Adj x b) := by
  constructor
  · rintro hp a ha b hb hab ⟨x, hxa, hxb⟩
    exact Finset.disjoint_left.mp (hp a ha b hb hab)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxa⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxb⟩)
  · intro hp a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hp a ha b hb hab ⟨x, (Finset.mem_filter.mp hxa).2, (Finset.mem_filter.mp hxb).2⟩

private theorem bl_pair (hk : minCov G Finset.univ k) (hu : maxPack G u)
    (Z B : Finset V) (hc : ∀ x, (∃ z ∈ Z, z = x ∨ G.Adj z x) ∨ x ∈ B) :
    2 * k ≤ 2 * Z.card + B.card + u := by
  refine (Conjectures.Vizing.PackingPairingCompletion V G).2 Z B k u hk ?_ hc
  constructor
  · obtain ⟨P, hP, hp⟩ := hu.1
    exact ⟨P, Finset.subset_univ P, hP, (bl_pack_iff (G := G) P).mp hp⟩
  · rintro m ⟨P, _, hP, hp⟩
    exact hu.2 ⟨P, hP, (bl_pack_iff (G := G) P).mpr hp⟩

private theorem bl_cover_or_rest (G : SimpleGraph V) (S : Finset V) (x : V) :
    (∃ z ∈ S, z = x ∨ G.Adj z x) ∨ x ∈ rest G S := by
  by_cases hx : x ∈ S.biUnion (nb G)
  · obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
    have h : x = z ∨ G.Adj x z := (Finset.mem_filter.mp hxz).2
    exact Or.inl ⟨z, hz, h.imp Eq.symm (fun e => e.symm)⟩
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)

private theorem bl_one (hk : minCov G Finset.univ k) (hu : maxPack G u)
    (R X : Finset V) :
    (k : ℝ) - R.card ≤ ((X \ R).card : ℝ) + (rest G R ∩ rest G X).card ∧
    2 * (k : ℝ) - 2 * R.card - u ≤
      2 * ((X \ R).card : ℝ) + (rest G R ∩ rest G X).card := by
  let B := rest G R ∩ rest G X
  have hc : ∀ x, (∃ z ∈ X ∪ R, z = x ∨ G.Adj z x) ∨ x ∈ B := by
    intro x
    rcases bl_cover_or_rest G X x with ⟨z, hz, h⟩ | hx
    · exact Or.inl ⟨z, Finset.mem_union.mpr (Or.inl hz), h⟩
    rcases bl_cover_or_rest G R x with ⟨z, hz, h⟩ | hr
    · exact Or.inl ⟨z, Finset.mem_union.mpr (Or.inr hz), h⟩
    · exact Or.inr (Finset.mem_inter.mpr ⟨hr, hx⟩)
  have hcov : cov G ((X ∪ R) ∪ B) Finset.univ := by
    intro x _
    rcases hc x with ⟨z, hz, h⟩ | hx
    · exact ⟨z, Finset.mem_union.mpr (Or.inl hz), h⟩
    · exact ⟨x, Finset.mem_union.mpr (Or.inr hx), Or.inl rfl⟩
  have hmin : k ≤ ((X ∪ R) ∪ B).card := hk.2 ⟨(X ∪ R) ∪ B, rfl, hcov⟩
  have h₁ := hmin.trans (Finset.card_union_le (X ∪ R) B)
  have h₂ := bl_pair hk hu (X ∪ R) B hc
  rw [← Finset.card_sdiff_add_card X R] at h₁ h₂
  have ha : (k : ℝ) ≤ ((X \ R).card : ℝ) + R.card + B.card := by exact_mod_cast h₁
  have hb : 2 * (k : ℝ) ≤ 2 * (((X \ R).card : ℝ) + R.card) + B.card + u := by
    exact_mod_cast h₂
  dsimp only [B] at ha hb
  constructor
  · linarith only [ha]
  · linarith only [hb]

private theorem bl_sum_X (D : Finset (V × W)) (H : SimpleGraph W)
    (Q I : Finset W) (π : W → Finset W)
    (hI : I.biUnion π = rest H Q)
    (hπ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j)) (R : Finset V) :
    (∑ i ∈ I, ((((π i).biUnion (col D)) \ R).card : ℝ)) ≤
      rect D (Finset.univ \ R) (rest H Q) := by
  let E := fun i => D.filter fun z => z.1 ∈ Finset.univ \ R ∧ z.2 ∈ π i
  have hd : (I : Set W).PairwiseDisjoint E := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    exact Finset.disjoint_left.mp (hπ i hi j hj hij)
      (Finset.mem_filter.mp hzi).2.2 (Finset.mem_filter.mp hzj).2.2
  have hs : I.biUnion E ⊆ D.filter (fun z => z.1 ∈ Finset.univ \ R ∧ z.2 ∈ rest H Q) := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hzD, hzR, hzπ⟩ := Finset.mem_filter.mp hzi
    rw [← hI]
    exact Finset.mem_filter.mpr ⟨hzD, hzR, Finset.mem_biUnion.mpr ⟨i, hi, hzπ⟩⟩
  unfold rect
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  calc
    _ ≤ ∑ i ∈ I, (E i).card := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine Finset.card_le_card_of_surjOn Prod.fst ?_
      intro g hg
      obtain ⟨hx, hr⟩ := Finset.mem_sdiff.mp hg
      obtain ⟨h, hh, hgh⟩ := Finset.mem_biUnion.mp hx
      refine ⟨(g, h), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgh).2,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hr⟩, hh⟩
    _ = (I.biUnion E).card := (Finset.card_biUnion hd).symm
    _ ≤ _ := Finset.card_le_card hs

private theorem bl_rows (G : SimpleGraph V) (D : Finset (V × W))
    (Q : Finset W) (R : Finset V) :
    rect D (rest G R) (Finset.univ \ Q) =
      ∑ g ∈ rest G R, (((row D g) \ Q).card : ℝ) := by
  let E := D.filter fun z => z.1 ∈ rest G R ∧ z.2 ∈ Finset.univ \ Q
  have hf : Set.MapsTo Prod.fst (E : Set (V × W)) (rest G R : Set V) := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2.1
  change (E.card : ℝ) = _
  rw [Finset.card_eq_sum_card_fiberwise hf, Nat.cast_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  apply congrArg (fun n : ℕ => (n : ℝ))
  refine Finset.card_bij' (fun z _ => z.2) (fun h _ => (g, h)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hzE, hzg⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzD, _, hzQ⟩ := Finset.mem_filter.mp hzE
    rw [← hzg]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzD⟩,
      (Finset.mem_sdiff.mp hzQ).2⟩
  · intro h hh
    obtain ⟨hr, hq⟩ := Finset.mem_sdiff.mp hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2,
      hg, Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hq⟩⟩, rfl⟩
  · intro z hz
    exact Prod.ext (Finset.mem_filter.mp hz).2.symm rfl
  · intro h _
    rfl

private theorem bl_incidence {α β : Type} (I : Finset α) (S : Finset β) (F : α → Finset β) :
    (∑ i ∈ I, ((S ∩ F i).card : ℝ)) =
      ∑ g ∈ S, ((I.filter fun i => g ∈ F i).card : ℝ) := by
  simp only [← Finset.filter_mem_eq_inter, Finset.natCast_card_filter]
  exact Finset.sum_comm

private theorem bl_sum_Y (G : SimpleGraph V) (D : Finset (V × W))
    (Q I : Finset W) (π : W → Finset W) (R : Finset V) :
    (∑ i ∈ I, ((rest G R ∩ rest G ((π i).biUnion (col D))).card : ℝ)) +
      (∑ g ∈ rest G R, charge G D Q I π g) = rect D (rest G R) (Finset.univ \ Q) := by
  rw [bl_incidence I (rest G R) (fun i => rest G ((π i).biUnion (col D))),
    bl_rows, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hrow : (((row D g) \ Q).card : ℝ) + (row D g ∩ Q).card = (row D g).card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter (row D g) Q
  unfold charge
  linarith only [hrow]

theorem block_bounds (hk : minCov G Finset.univ k) (hu : maxPack G u)
    (D : Finset (V × W)) (H : SimpleGraph W) (Q I : Finset W) (π : W → Finset W)
    (hI : I.biUnion π = rest H Q)
    (hπ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j))
    (hK : ∀ g : V, 0 ≤ charge G D Q I π g) (R : Finset V) :
    ((k : ℝ) - R.card) * I.card + (∑ g ∈ rest G R, charge G D Q I π g) ≤
      rect D (Finset.univ \ R) (rest H Q) + rect D (rest G R) (Finset.univ \ Q) ∧
    (2 * (k : ℝ) - 2 * R.card - u) * I.card ≤
      2 * rect D (Finset.univ \ R) (rest H Q) + rect D (rest G R) (Finset.univ \ Q) := by
  let X := fun i => (π i).biUnion (col D)
  let a := fun i => ((X i \ R).card : ℝ)
  let b := fun i => ((rest G R ∩ rest G (X i)).card : ℝ)
  have h₁ : (∑ _ ∈ I, ((k : ℝ) - R.card)) ≤ ∑ i ∈ I, (a i + b i) :=
    Finset.sum_le_sum fun i _ => (bl_one hk hu R (X i)).1
  have h₂ : (∑ _ ∈ I, (2 * (k : ℝ) - 2 * R.card - u)) ≤ ∑ i ∈ I, (2 * a i + b i) :=
    Finset.sum_le_sum fun i _ => (bl_one hk hu R (X i)).2
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.sum_add_distrib] at h₁
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.sum_add_distrib, ← Finset.mul_sum] at h₂
  have hX : (∑ i ∈ I, a i) ≤ rect D (Finset.univ \ R) (rest H Q) :=
    bl_sum_X D H Q I π hI hπ R
  have hY : (∑ i ∈ I, b i) + (∑ g ∈ rest G R, charge G D Q I π g) =
      rect D (rest G R) (Finset.univ \ Q) := bl_sum_Y G D Q I π R
  rw [← hY]
  constructor
  · rw [← add_assoc]
    exact add_le_add (h₁.trans (add_le_add hX le_rfl)) le_rfl
  · have hsum : 0 ≤ ∑ g ∈ rest G R, charge G D Q I π g :=
      Finset.sum_nonneg fun g _ => hK g
    exact h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num))
      (le_add_of_nonneg_right hsum))

end

end PackingCorrection
end

section
namespace PackingCorrection

open scoped Classical

noncomputable section

variable {V W : Type}

section

variable {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}

theorem flip_dom (hd : dom G H D) : dom H G (flipD D) := by
  intro x
  obtain ⟨y, hy, h⟩ := hd x.swap
  refine ⟨y.swap, Finset.mem_image_of_mem Prod.swap hy, ?_⟩
  rcases h with he | ha
  · exact Or.inl ((congrArg Prod.swap he).trans (Prod.swap_swap x))
  · exact Or.inr (SimpleGraph.boxProd_adj.mpr (or_comm.mp (SimpleGraph.boxProd_adj.mp ha)))

end

theorem flip_card (D : Finset (V × W)) : (flipD D).card = D.card :=
  Finset.card_image_of_injective D Prod.swap_injective

lemma pr_mem_flip (D : Finset (V × W)) (g : V) (h : W) :
    (h, g) ∈ flipD D ↔ (g, h) ∈ D := by
  constructor
  · intro hm
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hm
    have ez : z = (g, h) := Prod.swap_injective (show z.swap = (g, h).swap from he)
    exact ez ▸ hz
  · exact fun hm => Finset.mem_image.mpr ⟨(g, h), hm, rfl⟩

theorem flip_rect (D : Finset (V × W)) (S : Finset W) (T : Finset V) :
    rect (flipD D) S T = rect D T S := by
  have he : ((flipD D).filter fun z => z.1 ∈ S ∧ z.2 ∈ T) =
      flipD (D.filter fun z => z.1 ∈ T ∧ z.2 ∈ S) := by
    ext ⟨h, g⟩
    rw [Finset.mem_filter, pr_mem_flip, pr_mem_flip, Finset.mem_filter]
    exact and_congr_right fun _ => and_comm
  unfold rect
  rw [he, flip_card]

section

variable [Fintype W]

theorem flip_col (D : Finset (V × W)) (g : V) : col (flipD D) g = row D g := by
  ext h
  rw [col, row, Finset.mem_filter, Finset.mem_filter, pr_mem_flip]

end

section

variable [Fintype V]

theorem flip_row (D : Finset (V × W)) (h : W) : row (flipD D) h = col D h := by
  ext g
  rw [row, col, Finset.mem_filter, Finset.mem_filter, pr_mem_flip]

end

lemma pr_rows_le [Fintype W] (D : Finset (V × W)) (R : Finset V) :
    (∑ g ∈ R, (row D g).card) ≤ (D.filter fun z => z.1 ∈ R).card := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter D R Prod.fst]
  refine Finset.sum_le_sum fun g _ => ?_
  have hi : Function.Injective (fun y : W => (g, y)) := by
    intro y z he
    exact congrArg Prod.snd he
  rw [← Finset.card_image_of_injective (row D g) hi]
  apply Finset.card_le_card
  refine Finset.image_subset_iff.mpr ?_
  intro y hy
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩

section

variable [Fintype W] {H : SimpleGraph W} {l v : ℕ}

lemma pr_mem_nb {x y : W} : x ∈ nb H y ↔ x = y ∨ H.Adj x y := by
  simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and]

lemma pr_disjoint (a b : W) :
    Disjoint (nb H a) (nb H b) ↔
      ¬ ∃ x, (x = a ∨ H.Adj x a) ∧ (x = b ∨ H.Adj x b) := by
  constructor
  · rintro hd ⟨x, ha, hb⟩
    exact Finset.disjoint_left.mp hd (pr_mem_nb.mpr ha) (pr_mem_nb.mpr hb)
  · intro hn
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact hn ⟨x, pr_mem_nb.mp ha, pr_mem_nb.mp hb⟩

lemma pr_row_size (hl : minCov H Finset.univ l) (hv : maxPack H v) (Z : Finset W) :
    2 * (l : ℝ) - v ≤ 2 * (Z.card : ℝ) + (rest H Z).card := by
  have hn : 2 * l ≤ 2 * Z.card + (rest H Z).card + v := by
    refine (Conjectures.Vizing.PackingPairingCompletion W H).2 Z (rest H Z) l v hl ?_ ?_
    · constructor
      · obtain ⟨P, hc, hp⟩ := hv.1
        refine ⟨P, Finset.subset_univ P, hc, ?_⟩
        intro a ha b hb hab
        exact (pr_disjoint (H := H) a b).mp (hp a ha b hb hab)
      · rintro m ⟨P, _, hc, hp⟩
        refine hv.2 ⟨P, hc, ?_⟩
        intro a ha b hb hab
        exact (pr_disjoint (H := H) a b).mpr (hp a ha b hb hab)
    · intro x
      by_cases hx : x ∈ Z.biUnion (nb H)
      · obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
        refine Or.inl ⟨z, hz, ?_⟩
        rcases pr_mem_nb.mp hxz with he | ha
        · exact Or.inl he.symm
        · exact Or.inr ha.symm
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
  apply sub_le_iff_le_add.mpr
  exact_mod_cast hn

end

variable [Fintype V] [Fintype W]

lemma pr_projs_le (H : SimpleGraph W) (D : Finset (V × W))
    (Q : Finset W) (hQ : pack H Q) (R : Finset V) :
    (∑ h ∈ Q, ((proj H D h) \ R).card) ≤
      ((D.filter fun z => z.1 ∉ R).filter fun z => z.2 ∉ rest H Q).card := by
  let B := D.filter fun z => z.1 ∉ R
  let F := fun h => B.filter fun z => z.2 ∈ nb H h
  have hd : (Q : Set W).PairwiseDisjoint F := by
    intro h hh j hj hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp (hQ h hh j hj hne)
      (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz').2
  calc
    _ ≤ ∑ h ∈ Q, (F h).card := by
      refine Finset.sum_le_sum fun h _ => ?_
      refine le_trans (b := ((F h).image Prod.fst).card) ?_ Finset.card_image_le
      apply Finset.card_le_card
      intro g hg
      obtain ⟨hp, hgR⟩ := Finset.mem_sdiff.mp hg
      obtain ⟨y, hy, hgy⟩ := Finset.mem_biUnion.mp hp
      have hb : (g, y) ∈ B := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgy).2, hgR⟩
      have hf : (g, y) ∈ F h := Finset.mem_filter.mpr ⟨hb, hy⟩
      exact Finset.mem_image.mpr ⟨(g, y), hf, rfl⟩
    _ = (Q.biUnion F).card := (Finset.card_biUnion hd).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨h, hh, hzh⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hzh
      refine Finset.mem_filter.mpr ⟨hb, fun hr => ?_⟩
      exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_biUnion.mpr ⟨h, hh, hn⟩)

theorem strip_bound (H : SimpleGraph W) (D : Finset (V × W))
    (Q : Finset W) (hQ : pack H Q) (R : Finset V) :
    (∑ g ∈ R, ((row D g).card : ℝ)) +
      (∑ h ∈ Q, (((proj H D h) \ R).card : ℝ)) ≤
      (D.card : ℝ) - rect D (Finset.univ \ R) (rest H Q) := by
  let B := D.filter fun z => z.1 ∉ R
  have he : (D.filter fun z => z.1 ∈ Finset.univ \ R ∧ z.2 ∈ rest H Q) =
      B.filter fun z => z.2 ∈ rest H Q := by
    ext z
    simp only [B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, and_assoc]
  have hs : (∑ h ∈ Q, ((proj H D h) \ R).card) +
      (B.filter fun z => z.2 ∈ rest H Q).card ≤ B.card := by
    rw [add_comm]
    exact (Nat.add_le_add_left (pr_projs_le H D Q hQ R) _).trans_eq
      (Finset.card_filter_add_card_filter_not (s := B) fun z => z.2 ∈ rest H Q)
  have ht := (Nat.add_le_add (pr_rows_le D R) hs).trans_eq
    (Finset.card_filter_add_card_filter_not (s := D) fun z => z.1 ∈ R)
  apply le_sub_iff_add_le.mpr
  unfold rect
  rw [he, add_assoc]
  simpa only [Nat.cast_add, Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr ht

variable {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
variable {k l v : ℕ}

lemma pr_col_subset (H : SimpleGraph W) (D : Finset (V × W)) (h : W) :
    col D h ⊆ proj H D h := by
  intro g hg
  exact Finset.mem_biUnion.mpr ⟨h, pr_mem_nb.mpr (Or.inl rfl), hg⟩

lemma pr_dom_cases (hd : dom G H D) (g : V) (h : W) :
    g ∈ proj H D h ∨ ∃ x ∈ col D h, G.Adj x g := by
  obtain ⟨z, hz, he | ha⟩ := hd (g, h)
  · subst z
    exact Or.inl (pr_col_subset H D h (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hz⟩))
  · rcases z with ⟨x, y⟩
    change (G.Adj x g ∧ y = h) ∨ (H.Adj y h ∧ x = g) at ha
    rcases ha with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · subst y
      exact Or.inr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hz⟩, hx⟩
    · subst x
      exact Or.inl (Finset.mem_biUnion.mpr
        ⟨y, pr_mem_nb.mpr (Or.inr hy), Finset.mem_filter.mpr ⟨Finset.mem_univ g, hz⟩⟩)

theorem proj_bound (hd : dom G H D) (hk : minCov G Finset.univ k) (h : W) :
    k ≤ (proj H D h).card := by
  refine hk.2 ⟨proj H D h, rfl, ?_⟩
  intro g _
  rcases pr_dom_cases hd g h with hg | ⟨x, hx, ha⟩
  · exact ⟨g, hg, Or.inl rfl⟩
  · exact ⟨x, pr_col_subset H D h hx, Or.inr ha⟩

theorem row_bound (hd : dom G H D) (hl : minCov H Finset.univ l)
    (hv : maxPack H v) (g : V) :
    2 * (l : ℝ) - v ≤ 2 * ((row D g).card : ℝ) + (rest H (row D g)).card ∧
    row D g ∪ rest H (row D g) ⊆ proj G (flipD D) g := by
  refine ⟨pr_row_size hl hv (row D g), ?_⟩
  intro h hh
  rcases Finset.mem_union.mp hh with ht | hr
  · apply pr_col_subset G (flipD D) g
    rw [flip_col]
    exact ht
  · rcases pr_dom_cases (flip_dom hd) h g with hp | ⟨y, hy, ha⟩
    · exact hp
    · rw [flip_col] at hy
      exact False.elim ((Finset.mem_sdiff.mp hr).2
        (Finset.mem_biUnion.mpr ⟨y, hy, pr_mem_nb.mpr (Or.inr ha.symm)⟩))

end

end PackingCorrection
end

section

noncomputable section
open Finset
namespace PackingCorrection

set_option maxHeartbeats 800000 in
theorem finish (k l u v m zH zG : ℝ) (hk : 0 < k) (hl : 0 < l) (hu : 0 < u) (hv : 0 < v)
    (huk : u ≤ k) (hvl : v ≤ l) (hzH : 0 ≤ zH) (hzG : 0 ≤ zG) (hr : u*l+k*v-u*v ≤ m)
    (hH : v*(k*l-2*m+u*l+k*v-2*u*v) ≤ (l-2*v)*zH)
    (hG : u*(k*l-2*m+u*l+k*v-2*u*v) ≤ (k-2*u)*zG)
    (hs : 3*(zH+zG) ≤ 6*m-4*k*l-(u*l+k*v)+6*u*v) : 2*k*l+u*v ≤ 3*m := by
  by_contra! hf
  let a := k*l
  let x := u*l
  let y := k*v
  let w := u*v
  let d := k*l-2*m+u*l+k*v-2*u*v
  have ha : 0 < a := mul_pos hk hl
  have hx : 0 < x := mul_pos hu hl
  have hy : 0 < y := mul_pos hk hv
  have hxy := add_pos hx hy
  have hz := add_nonneg hzH hzG
  have hsq : 4*a*w ≤ (x+y)^2 := by
    dsimp only [a, w, x, y]
    linarith only [sq_nonneg (u*l-k*v)]
  have hgap : 0 < a-(x+y) := by
    have h₁ : 0 < 2*a-3*(x+y)+4*w := by
      dsimp only [a, x, y, w]
      linarith only [hf, hr]
    have h₂ : 0 < (a-(x+y))*(2*a-(x+y)) := by
      linarith only [mul_pos ha h₁, hsq]
    have hxa : x ≤ a := mul_le_mul_of_nonneg_right huk hl.le
    have hya : y ≤ a := mul_le_mul_of_nonneg_left hvl hk.le
    exact pos_of_mul_pos_left h₂ (by linarith only [hxa, hya])
  have hstrict : (a-(x+y))*(zH+zG) < (x+y)*d := by
    have h₁ : 3*(x+y)-a-8*w < 3*d := by
      dsimp only [a, x, y, w, d]
      linarith only [hf]
    have h₂ : 3*(zH+zG) < 8*w-(x+y) := by
      dsimp only [x, y, w]
      linarith only [hs, hf]
    linarith only [mul_lt_mul_of_pos_left h₁ hxy, mul_lt_mul_of_pos_left h₂ hgap, hsq]
  have hd : 0 < d :=
    pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg hgap.le hz) hstrict) hxy.le
  have hX : x*d ≤ (a-2*x)*zG := by
    dsimp only [x, d, a]
    linarith only [mul_le_mul_of_nonneg_right hG hl.le]
  have hY : y*d ≤ (a-2*y)*zH := by
    dsimp only [y, d, a]
    linarith only [mul_le_mul_of_nonneg_left hH hk.le]
  have hax := pos_of_mul_pos_left ((mul_pos hx hd).trans_le hX) hzG
  have hay := pos_of_mul_pos_left ((mul_pos hy hd).trans_le hY) hzH
  linarith only [mul_le_mul_of_nonneg_left hX hay.le, mul_le_mul_of_nonneg_left hY hax.le,
    mul_lt_mul_of_pos_left hstrict hgap, mul_nonneg (sq_nonneg (x-y)) (add_nonneg hd.le hz)]

end PackingCorrection
end
end

section
namespace PackingCorrection

open scoped Classical

noncomputable section

variable {V W : Type}

theorem pc_split (S T : Finset V) :
    ((S \ T).card : ℝ) + ((S ∩ T).card : ℝ) = (S.card : ℝ) := by
  exact_mod_cast Finset.card_sdiff_add_card_inter S T

theorem pc_meets (R : Finset V) (Q : Finset W) (L : W → Finset V) :
    (∑ g ∈ R, freq Q L g) = ∑ h ∈ Q, (((L h) ∩ R).card : ℝ) := by
  calc
    _ = ∑ g ∈ R, ∑ h ∈ Q, if g ∈ L h then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun g _ => Finset.natCast_card_filter (fun h => g ∈ L h) Q
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro h _
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]

theorem pc_weight [Fintype V] (Q : Finset W) (L : W → Finset V) (f : V → ℝ) :
    (∑ h ∈ Q, ∑ g ∈ L h, f g) = ∑ g : V, freq Q L g * f g := by
  have he (S : Finset V) :
      (∑ g ∈ S, f g) = ∑ g : V, if g ∈ S then f g else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    _ = ∑ h ∈ Q, ∑ g : V, if g ∈ L h then f g else 0 :=
      Finset.sum_congr rfl fun h _ => he (L h)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro g _
      unfold freq
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

variable [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
variable {k l u v : ℕ}

theorem pc_symm_rest {A R : Finset V} (h : R ⊆ rest G A) : A ⊆ rest G R := by
  intro g hg
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro bad
  obtain ⟨x,hx,hgx⟩ := Finset.mem_biUnion.mp bad
  apply (Finset.mem_sdiff.mp (h hx)).2
  refine Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rcases (Finset.mem_filter.mp hgx).2 with e | e
  · exact Or.inl e.symm
  · exact Or.inr e.symm

theorem pc_exchange (D : Finset (V × W)) (Q : Finset W) (R : W → Finset V) :
    (∑ h ∈ Q, ∑ g ∈ R h, ((row D g ∩ Q).card : ℝ)) =
    ∑ h ∈ Q, ∑ g ∈ col D h, freq Q R g := by
  rw [pc_weight, pc_weight]
  refine Finset.sum_congr rfl ?_
  intro g _
  have he : Q.filter (fun h => g ∈ col D h) = row D g ∩ Q := by
    ext h
    simp [col, row, and_comm]
  unfold freq
  rw [he, mul_comm]

theorem pc_cancel (G : SimpleGraph V) (D : Finset (V × W)) (Q : Finset W)
    (R : W → Finset V) (K : V → ℝ) (δ : ℝ)
    (hs : ∀ h ∈ Q, R h ⊆ rest G (col D h))
    (hk : ∀ g, 0 ≤ K g ∧ freq Q R g - K g ≤ δ) :
    (∑ h ∈ Q, ((∑ g ∈ R h, ((row D g ∩ Q).card : ℝ)) -
      ∑ g ∈ rest G (R h), K g)) ≤ δ * ∑ h ∈ Q, ((col D h).card : ℝ) := by
  rw [Finset.sum_sub_distrib, pc_exchange, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro h hh
  have hsub : (∑ g ∈ col D h, K g) ≤ ∑ g ∈ rest G (R h), K g :=
    Finset.sum_le_sum_of_subset_of_nonneg (pc_symm_rest (hs h hh)) (fun g _ _ => (hk g).1)
  calc
    _ ≤ (∑ g ∈ col D h, freq Q R g) - ∑ g ∈ col D h, K g :=
      sub_le_sub_left hsub _
    _ = ∑ g ∈ col D h, (freq Q R g - K g) := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ _g ∈ col D h, δ := Finset.sum_le_sum fun g _ => (hk g).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem pc_balance (H : SimpleGraph W) (D : Finset (V × W)) (Q : Finset W)
    (R : Finset V) (k u : ℕ) :
    (∑ h ∈ Q, ((col D h).card : ℝ)) +
      (∑ h ∈ Q, (((proj H D h) \ R).card : ℝ)) +
      (∑ g ∈ R, freq Q (proj H D) g) =
    budget H D Q k u + (Q.card : ℝ) * (2 * (k : ℝ) - u) := by
  have eq : (∑ h ∈ Q, (((proj H D h) \ R).card : ℝ)) +
      (∑ h ∈ Q, (((proj H D h) ∩ R).card : ℝ)) =
        ∑ h ∈ Q, ((proj H D h).card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => pc_split (proj H D h) R
  rw [pc_meets, add_assoc, eq]
  unfold budget
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem pc_hit (H : SimpleGraph W) (D : Finset (V × W)) (Q : Finset W) (g : V) :
    freq Q (proj H D) g + ((rest H (row D g) ∩ Q).card : ℝ) = (Q.card : ℝ) := by
  have he : Q.filter (fun h => g ∈ proj H D h) = Q \ rest H (row D g) := by
    ext h
    simp only [Finset.mem_filter, proj, Finset.mem_biUnion, nb, col, Finset.mem_univ,
      true_and, rest, Finset.mem_sdiff, row, not_not]
    constructor
    · rintro ⟨hh, y, hy, hgy⟩
      exact ⟨hh, y, hgy, hy.imp Eq.symm SimpleGraph.Adj.symm⟩
    · rintro ⟨hh, y, hgy, hy⟩
      exact ⟨hh, y, hy.imp Eq.symm SimpleGraph.Adj.symm, hgy⟩
  unfold freq
  rw [he, Finset.inter_comm]
  exact pc_split Q (rest H (row D g))

theorem pc_restrict (H : SimpleGraph W) (T Q S : Finset W)
    (hs : T ∪ rest H T ⊆ S) :
    ((T \ Q).card : ℝ) + ((rest H T \ Q).card : ℝ) ≤ ((S \ Q).card : ℝ) := by
  have hd : Disjoint (T \ Q) (rest H T \ Q) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hz
    apply (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2
    exact Finset.mem_biUnion.mpr ⟨y,(Finset.mem_sdiff.mp hy).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩⟩
  have sub : (T \ Q) ∪ (rest H T \ Q) ⊆ S \ Q := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨hs (Finset.mem_union.mpr (Or.inl ha)),hb⟩
    · obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨hs (Finset.mem_union.mpr (Or.inr ha)),hb⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hd] at h
  exact_mod_cast h

theorem pc_strip_sum [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W))
    (R : Finset V) (Q : Finset W) (hR : pack G R) (hQ : pack H Q) :
    (∑ h ∈ Q, ((col D h).card : ℝ)) +
      (∑ h ∈ Q, (((proj H D h) \ R).card : ℝ)) +
      ((∑ g ∈ R, ((row D g).card : ℝ)) +
       (∑ g ∈ R, (((proj G (flipD D) g) \ Q).card : ℝ))) ≤
      2 * (D.card : ℝ) -
        (rect D (Finset.univ \ R) (rest H Q) + rect D (rest G R) (Finset.univ \ Q)) := by
  have h₁ := strip_bound H D Q hQ R
  have h₂ := strip_bound G (flipD D) R hR Q
  simp only [flip_row, flip_card, flip_rect] at h₂
  linarith only [h₁, h₂]

theorem pc_row_sum [Nonempty V] [Nonempty W] (hd : dom G H D)
    (hl : minCov H Finset.univ l) (hv : maxPack H v) (Q : Finset W) (qv : Q.card = v)
    (R : Finset V) :
    (R.card : ℝ) * (2 * (l : ℝ) - 2 * (v : ℝ)) +
      (∑ g ∈ R, freq Q (proj H D) g) - (∑ g ∈ R, ((row D g ∩ Q).card : ℝ)) ≤
      (∑ g ∈ R, ((row D g).card : ℝ)) +
      (∑ g ∈ R, (((proj G (flipD D) g) \ Q).card : ℝ)) := by
  have hs : ∀ g ∈ R, 2 * (l : ℝ) - 2 * (v : ℝ) + freq Q (proj H D) g -
      ((row D g ∩ Q).card : ℝ) ≤
      ((row D g).card : ℝ) + (((proj G (flipD D) g) \ Q).card : ℝ) := by
    intro g _
    obtain ⟨h₁,h₂⟩ := row_bound hd hl hv g
    have h₃ := pc_restrict H (row D g) Q (proj G (flipD D) g) h₂
    have h₄ := pc_hit H D Q g
    rw [qv] at h₄
    linarith only [h₁, h₃, h₄, pc_split (row D g) Q, pc_split (rest H (row D g)) Q]
  have h := Finset.sum_le_sum hs
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_add_distrib] at h
  exact h

set_option maxHeartbeats 800000 in
theorem pc_general [Nonempty V] [Nonempty W] (hd : dom G H D)
    (hk : minCov G Finset.univ k) (hl : minCov H Finset.univ l)
    (hu : maxPack G u) (hv : maxPack H v)
    (Q : Finset W) (hQ : pack H Q) (qv : Q.card = v)
    (I : Finset W) (π : W → Finset W)
    (hI : I.biUnion π = rest H Q)
    (hπ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j))
    (hK : ∀ g : V, 0 ≤ charge G D Q I π g) (R : Finset V) (hR : pack G R) :
    let δ := (v : ℝ) + I.card - l
    (k : ℝ) * l - 2 * (D.card : ℝ) + (u : ℝ) * l + (k : ℝ) * v - 2 * (u : ℝ) * v +
      ((k : ℝ) - u) * δ + budget H D Q k u -
      ((l : ℝ) - v - δ) * ((u : ℝ) - R.card) ≤
      (∑ g ∈ R, ((row D g ∩ Q).card : ℝ)) - ∑ g ∈ rest G R, charge G D Q I π g := by
  dsimp only
  have ha := pc_balance H D Q R k u
  rw [qv] at ha
  have hb := pc_row_sum hd hl hv Q qv R
  have hc := pc_strip_sum G H D R Q hR hQ
  have he := (block_bounds hk hu D H Q I π hI hπ hK R).1
  linarith only [ha, hb, hc, he]

theorem pc_bound_A [Nonempty V] [Nonempty W] (hd : dom G H D)
    (hk : minCov G Finset.univ k) (Q : Finset W) (qv : Q.card = v) (u : ℕ) :
    (∑ h ∈ Q, ((col D h).card : ℝ)) ≤
      (v : ℝ) * ((k : ℝ) - u) + budget H D Q k u := by
  have hx : ∀ h ∈ Q, ((col D h).card : ℝ) ≤ ((k : ℝ) - u) +
      (((col D h).card : ℝ) + (proj H D h).card - 2 * (k : ℝ) + u) := by
    intro h _
    have hphi : (k : ℝ) ≤ ((proj H D h).card : ℝ) := by
      exact_mod_cast proj_bound hd hk h
    linarith only [hphi]
  have h := Finset.sum_le_sum hx
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, qv] at h
  exact h

theorem pc_budget_le (H : SimpleGraph W) (D : Finset (V × W))
    (Q : Finset W) (R : Finset V) (k u : ℕ) :
    budget H D Q k u + (Q.card : ℝ) * (2 * (k : ℝ) - u - R.card) ≤
      (∑ h ∈ Q, ((col D h).card : ℝ)) +
        (∑ h ∈ Q, (((proj H D h) \ R).card : ℝ)) := by
  have he : (∑ g ∈ R, freq Q (proj H D) g) ≤ ∑ _g ∈ R, (Q.card : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro g _
    unfold freq
    exact_mod_cast Finset.card_filter_le Q (fun h => g ∈ proj H D h)
  rw [Finset.sum_const, nsmul_eq_mul] at he
  linarith only [he, pc_balance H D Q R k u]

theorem pc_complement [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W))
    (P : Finset V) (Q : Finset W) (hP : pack G P) (hQ : pack H Q)
    (pu : P.card = u) (qv : Q.card = v) (k l : ℕ) :
    budget H D Q k u + budget G (flipD D) P l v +
      2 * ((u : ℝ) * l + (k : ℝ) * v) - 4 * (u : ℝ) * v ≤
      2 * (D.card : ℝ) -
        (rect D (Finset.univ \ P) (rest H Q) + rect D (rest G P) (Finset.univ \ Q)) := by
  have h₁ := pc_budget_le H D Q P k u
  have h₂ := pc_budget_le G (flipD D) P Q l v
  rw [pu, qv] at h₁ h₂
  simp only [flip_col] at h₂
  linarith only [h₁, h₂, pc_strip_sum G H D P Q hP hQ]

theorem pc_discharge (v l δ Z B M A : ℝ) (hdv : δ ≤ v)
    (hZ : Z ≤ B)
    (h : v * (M + A * δ + B) - (l - v - δ) * Z ≤ δ * (v * A + B)) :
    v * M ≤ (l - 2 * v) * Z := by
  linarith only [h, mul_nonneg (sub_nonneg.mpr hdv) (sub_nonneg.mpr hZ)]

theorem pc_z_range {Q : Finset W} {R : W → Finset V}
    (hu : maxPack G u) (H : SimpleGraph W) (D : Finset (V × W)) (k : ℕ)
    (hr : ∀ h ∈ Q, R h ⊆ rest G (col D h) ∧ pack G (R h) ∧
        (u : ℝ) - (R h).card ≤
          ((col D h).card : ℝ) + (proj H D h).card - 2 * k + u) :
    0 ≤ (∑ h ∈ Q, ((u : ℝ) - (R h).card)) ∧
      (∑ h ∈ Q, ((u : ℝ) - (R h).card)) ≤ budget H D Q k u := by
  constructor
  · refine Finset.sum_nonneg ?_
    intro h hh
    have he : (R h).card ≤ u := hu.2 ⟨R h, rfl, (hr h hh).2.1⟩
    exact sub_nonneg.mpr (by exact_mod_cast he)
  · exact Finset.sum_le_sum fun h hh => (hr h hh).2.2

theorem pc_sign (k l u v s X Y : ℝ) (hls : l ≤ v + s) (hn : 0 ≤ l - v)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (h : (2*k-2*u-u)*s ≤ 2*X+Y) :
    (2*k-3*u)*(l-v) ≤ 2*X+Y := by
  rcases le_total 0 (2*k-3*u) with hpos | hneg
  · have hsub : l - v ≤ s := by linarith only [hls]
    linarith only [h, mul_le_mul_of_nonneg_left hsub hpos]
  · linarith only [hx, hy, mul_nonpos_of_nonpos_of_nonneg hneg hn]

set_option maxHeartbeats 1200000 in
theorem pc_direction [Nonempty V] [Nonempty W] (hd : dom G H D)
    (hk : minCov G Finset.univ k) (hl : minCov H Finset.univ l)
    (hu : maxPack G u) (hv : maxPack H v)
    (P : Finset V) (Q : Finset W) (pu : P.card = u) (hQ : pack H Q) (qv : Q.card = v) :
    ∃ Z : ℝ, 0 ≤ Z ∧ Z ≤ budget H D Q k u ∧
      (v : ℝ) * ((k : ℝ) * l - 2 * (D.card : ℝ) + (u : ℝ) * l + (k : ℝ) * v -
          2 * (u : ℝ) * v) ≤ ((l : ℝ) - 2 * (v : ℝ)) * Z ∧
      (2 * (k : ℝ) - 3 * (u : ℝ)) * ((l : ℝ) - v) ≤
        2 * rect D (Finset.univ \ P) (rest H Q) + rect D (rest G P) (Finset.univ \ Q) := by
  obtain ⟨I,π,R,hI,hπ,hls,his,hr,hK⟩ := choose_rows hd hk hl hu hv Q hQ qv
  obtain ⟨hZn,hZb⟩ := pc_z_range hu H D k hr
  refine ⟨_,hZn,hZb,?_,?_⟩
  · let δ := (v : ℝ) + I.card - l
    have hδ : 0 ≤ δ := sub_nonneg.mpr hls
    have hδv : δ ≤ (v : ℝ) := by
      dsimp only [δ]
      linarith only [his]
    have hgen := fun h (hh : h ∈ Q) =>
      pc_general hd hk hl hu hv Q hQ qv I π hI hπ (fun g => (hK g).1) (R h) (hr h hh).2.1
    have hsum := Finset.sum_le_sum hgen
    have hcan := pc_cancel G D Q R (charge G D Q I π) δ (fun h hh => (hr h hh).1) hK
    have ha := mul_le_mul_of_nonneg_left (pc_bound_A hd hk Q qv u) hδ
    have htot := hsum.trans (hcan.trans ha)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, qv,
      ← Finset.mul_sum] at htot
    exact pc_discharge _ _ δ _ _ _ _ hδv hZb htot
  · have hb := (block_bounds hk hu D H Q I π hI hπ (fun g => (hK g).1) P).2
    rw [pu] at hb
    have hvl : (v : ℝ) ≤ l := by exact_mod_cast (param_bounds hl hv).2
    refine pc_sign _ _ _ _ _ _ _ hls (sub_nonneg.mpr hvl) ?_ ?_ hb
    · unfold rect
      positivity
    · unfold rect
      positivity

end

set_option maxHeartbeats 1200000 in
theorem corrected (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)) (hd : dom G H D)
    (k l u v : ℕ) (hk : minCov G Finset.univ k) (hl : minCov H Finset.univ l)
    (hu : maxPack G u) (hv : maxPack H v) :
    2 * k * l + u * v ≤ 3 * D.card := by
  obtain ⟨P,pu,hP⟩ := hu.1
  obtain ⟨Q,qv,hQ⟩ := hv.1
  obtain ⟨zH,hzH,hbH,hH,hrH⟩ := pc_direction hd hk hl hu hv P Q pu hQ qv
  obtain ⟨zG,hzG,hbG,hG,hrG⟩ := pc_direction (flip_dom hd) hl hk hv hu Q P qv hP pu
  rw [flip_card] at hG
  simp only [flip_rect] at hrG
  have hc := pc_complement G H D P Q hP hQ pu qv k l
  have hs : 3 * (zH + zG) ≤ 6 * (D.card : ℝ) - 4 * (k : ℝ) * l -
      ((u : ℝ) * l + (k : ℝ) * v) + 6 * (u : ℝ) * v := by
    linarith only [hbH, hbG, hrH, hrG, hc]
  obtain ⟨hu0,huk⟩ := param_bounds hk hu
  obtain ⟨hv0,hvl⟩ := param_bounds hl hv
  have uk : (u : ℝ) ≤ k := by exact_mod_cast huk
  have vl : (v : ℝ) ≤ l := by exact_mod_cast hvl
  have up : 0 < (u : ℝ) := by exact_mod_cast hu0
  have vp : 0 < (v : ℝ) := by exact_mod_cast hv0
  have hr := reserve_bound hd hk hl hu hv
  have hm : 2 * (k : ℝ) * l + (u : ℝ) * v ≤ 3 * (D.card : ℝ) := by
    apply @finish (k : ℝ) (l : ℝ) (u : ℝ) (v : ℝ) (D.card : ℝ) zH zG
    · exact lt_of_lt_of_le up uk
    · exact lt_of_lt_of_le vp vl
    · exact up
    · exact vp
    · exact uk
    · exact vl
    · exact hzH
    · exact hzG
    · linarith only [hr]
    · linarith only [hH]
    · linarith only [hG]
    · linarith only [hs]
  exact_mod_cast hm

end PackingCorrection
end

theorem Conjectures.Vizing.SharpPackingProductCorrection : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
    let NG := fun g : V => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let NH := fun h : W => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
    let covG := fun (S T : Finset V) => ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
    let covH := fun (S T : Finset W) => ∀ y ∈ T, ∃ h ∈ S, h = y ∨ H.Adj h y
    let packG := fun P : Finset V => ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (NG g) (NG x)
    let packH := fun Q : Finset W => ∀ h ∈ Q, ∀ y ∈ Q, h ≠ y → Disjoint (NH h) (NH y)
    ∀ (k l u v : ℕ),
    IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S Finset.univ} k →
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Finset.univ} l →
    IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ packG S} u →
    IsGreatest {m : ℕ | ∃ S : Finset W, S.card = m ∧ packH S} v →
    2*k*l + u*v ≤ 3*D.card) := by
  classical
  exact @PackingCorrection.corrected
