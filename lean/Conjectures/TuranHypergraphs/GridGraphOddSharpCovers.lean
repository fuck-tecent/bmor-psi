import Conjectures.TuranHypergraphs.GoodmanOddOrderAndKnsBridge
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

open Finset
open scoped Classical

namespace GridOdd
private def Next5 (i j : Fin 5) := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

private def Grid {N : ℕ} (R C : Fin N → Fin 3) (H : Fin N → Fin N → Prop) (x y : Fin N) :=
  x ≠ y ∧ (if R x = R y ∧ C x = C y then H x y else R x = R y ∨ C x = C y)

set_option maxHeartbeats 1500000 in
private theorem noCycle {N : ℕ} (R C : Fin N → Fin 3) (H : Fin N → Fin N → Prop)
    (hH : ∀ f : Fin 5 → Fin N, Function.Injective f →
      (∀ i, R (f i) = R (f 0) ∧ C (f i) = C (f 0)) →
      ¬ ∀ i j, H (f i) (f j) ↔ Next5 i j) (hi : ∀ x, ¬ H x x) :
    ¬ ∃ f : Fin 5 → Fin N, Function.Injective f ∧
      ∀ i j, Grid R C H (f i) (f j) ↔ Next5 i j := by
  rintro ⟨f, hf, cyc⟩
  let r := R ∘ f
  let c := C ∘ f
  have line (i j) (h : Next5 i j) : r i = r j ∨ c i = c j := by
    have he := ((cyc i j).mpr h).2
    split at he
    · exact .inl (by assumption : R (f i) = R (f j) ∧ C (f i) = C (f j)).1
    · exact he
  have skip (i j) (h : ¬ Next5 i j) (he : r i = r j ∨ c i = c j) :
      r i = r j ∧ c i = c j := by
    by_contra hn
    exact h ((cyc i j).mp ⟨fun e => hn ⟨congrArg R e, congrArg C e⟩, by split <;> first | exact he | exact False.elim (hn (by assumption))⟩)
  have extend (i j k) (a : Next5 i k) (b : ¬ Next5 j k)
      (h : r i = r j ∧ c i = c j) : r j = r k ∧ c j = c k := by
    apply skip j k b
    rw [← h.1, ← h.2]
    exact line i k a
  have same : ∀ i, r i = r 0 ∧ c i = c 0 := by
    have p01 := line 0 1 (by unfold Next5; decide)
    have q012 := extend 1 0 2 (by unfold Next5; decide) (by unfold Next5; decide)
    have q014 := extend 0 1 4 (by unfold Next5; decide) (by unfold Next5; decide)
    have p02 := skip 0 2 (by unfold Next5; decide)
    have q023 := extend 2 0 3 (by unfold Next5; decide) (by unfold Next5; decide)
    have q024 := extend 0 2 4 (by unfold Next5; decide) (by unfold Next5; decide)
    have p03 := skip 0 3 (by unfold Next5; decide)
    have q031 := extend 0 3 1 (by unfold Next5; decide) (by unfold Next5; decide)
    have q032 := extend 3 0 2 (by unfold Next5; decide) (by unfold Next5; decide)
    have p04 := line 0 4 (by unfold Next5; decide)
    have q041 := extend 0 4 1 (by unfold Next5; decide) (by unfold Next5; decide)
    have q043 := extend 4 0 3 (by unfold Next5; decide) (by unfold Next5; decide)
    have p12 := line 1 2 (by unfold Next5; decide)
    have q120 := extend 1 2 0 (by unfold Next5; decide) (by unfold Next5; decide)
    have q123 := extend 2 1 3 (by unfold Next5; decide) (by unfold Next5; decide)
    have p13 := skip 1 3 (by unfold Next5; decide)
    have q130 := extend 1 3 0 (by unfold Next5; decide) (by unfold Next5; decide)
    have q134 := extend 3 1 4 (by unfold Next5; decide) (by unfold Next5; decide)
    have p14 := skip 1 4 (by unfold Next5; decide)
    have q142 := extend 1 4 2 (by unfold Next5; decide) (by unfold Next5; decide)
    have q143 := extend 4 1 3 (by unfold Next5; decide) (by unfold Next5; decide)
    have p23 := line 2 3 (by unfold Next5; decide)
    have q231 := extend 2 3 1 (by unfold Next5; decide) (by unfold Next5; decide)
    have q234 := extend 3 2 4 (by unfold Next5; decide) (by unfold Next5; decide)
    have p24 := skip 2 4 (by unfold Next5; decide)
    have q240 := extend 4 2 0 (by unfold Next5; decide) (by unfold Next5; decide)
    have q241 := extend 2 4 1 (by unfold Next5; decide) (by unfold Next5; decide)
    have p34 := line 3 4 (by unfold Next5; decide)
    have q340 := extend 4 3 0 (by unfold Next5; decide) (by unfold Next5; decide)
    have q342 := extend 3 4 2 (by unfold Next5; decide) (by unfold Next5; decide)
    have allEq : (r 1 = r 0 ∧ c 1 = c 0) ∧ (r 2 = r 0 ∧ c 2 = c 0) ∧
        (r 3 = r 0 ∧ c 3 = c 0) ∧ (r 4 = r 0 ∧ c 4 = c 0) := by
      grind only
    intro i
    fin_cases i
    · exact ⟨rfl,rfl⟩
    · exact allEq.1
    · exact allEq.2.1
    · exact allEq.2.2.1
    · exact allEq.2.2.2
  apply hH f hf same
  intro i j
  rw [← cyc, Grid, ite_eq_left (show R (f i) = R (f j) ∧ C (f i) = C (f j) from
    ⟨(same i).1.trans (same j).1.symm, (same i).2.trans (same j).2.symm⟩)]
  exact ⟨fun h => ⟨fun e => hi _ (e ▸ h), h⟩, And.right⟩

-- Five-vertex dichotomy adapted from GraphDerivedCoverElimination.
private def GraphCov_T (a b c d e f g h k l : Bool) (i j : Fin 5) : Bool :=
  match i.val, j.val with
  | 0, 1 => a | 1, 0 => a
  | 0, 2 => b | 2, 0 => b
  | 0, 3 => c | 3, 0 => c
  | 0, 4 => d | 4, 0 => d
  | 1, 2 => e | 2, 1 => e
  | 1, 3 => f | 3, 1 => f
  | 1, 4 => g | 4, 1 => g
  | 2, 3 => h | 3, 2 => h
  | 2, 4 => k | 4, 2 => k
  | 3, 4 => l | 4, 3 => l
  | _, _ => false

private def GraphCov_sel (p0 p1 p2 p3 p4 : Fin 5) (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4

private def GraphCov_P (b : Fin 5 → Fin 5 → Bool) : Prop :=
  (∃ i j k : Fin 5, i < j ∧ j < k ∧
    ((b i j = true ∧ b i k = true ∧ b j k = true) ∨
     (b i j = false ∧ b i k = false ∧ b j k = false))) ∨
  (∃ p0 p1 p2 p3 p4 : Fin 5,
    (∀ i j : Fin 5, GraphCov_sel p0 p1 p2 p3 p4 i = GraphCov_sel p0 p1 p2 p3 p4 j → i = j) ∧
    ∀ i j : Fin 5, b (GraphCov_sel p0 p1 p2 p3 p4 i) (GraphCov_sel p0 p1 p2 p3 p4 j)
      = decide ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val))

private instance GraphCov_dec (b : Fin 5 → Fin 5 → Bool) : Decidable (GraphCov_P b) := by
  unfold GraphCov_P; infer_instance

set_option maxHeartbeats 5000000 in
private theorem GraphCov_all : ∀ a b c d e f g h k l : Bool,
    GraphCov_P (GraphCov_T a b c d e f g h k l) := by
  decide +kernel

private theorem GraphCov_fin (b : Fin 5 → Fin 5 → Bool) (h0 : ∀ i, b i i = false)
    (hs : ∀ i j, b i j = b j i) : GraphCov_P b := by
  have : b = GraphCov_T (b 0 1) (b 0 2) (b 0 3) (b 0 4) (b 1 2) (b 1 3) (b 1 4) (b 2 3) (b 2 4) (b 3 4) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [GraphCov_T, h0] <;> exact hs _ _
  rw [this]; exact GraphCov_all _ _ _ _ _ _ _ _ _ _


private noncomputable def mono {N : ℕ} (G : Fin N → Fin N → Prop) :=
  (univ.powersetCard 3).filter (fun e =>
    (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))

private theorem covers {N : ℕ} (G : Fin N → Fin N → Prop)
    (hirr : ∀ x, ¬ G x x) (hsymm : ∀ x y, G x y → G y x)
    (hno : ¬ ∃ f : Fin 5 → Fin N, Function.Injective f ∧ ∀ i j, G (f i) (f j) ↔ Next5 i j) :
    ∀ S ∈ (univ : Finset (Fin N)).powersetCard 5, ∃ e ∈ mono G, e ⊆ S := by
    intro S hS
    have hcard : S.card = 5 := (Finset.mem_powersetCard.mp hS).2
    set g : Fin 5 → Fin N := fun i => S.orderEmbOfFin hcard i with hg
    have ginj : Function.Injective g := fun i j h => (S.orderEmbOfFin hcard).injective h
    have gmem : ∀ i, g i ∈ S := fun i => Finset.orderEmbOfFin_mem S hcard i
    have hsy : ∀ x y, G x y ↔ G y x := fun x y => ⟨hsymm x y, hsymm y x⟩
    have hP := GraphCov_fin (fun i j => decide (G (g i) (g j)))
      (fun i => by simpa using hirr (g i))
      (fun i j => by simp only [decide_eq_decide]; exact hsy _ _)
    rcases hP with ⟨i, j, k, hij, hjk, hm⟩ | ⟨p0, p1, p2, p3, p4, pinj, hp⟩
    · have nij : g i ≠ g j := fun h => (ne_of_lt hij) (ginj h)
      have njk : g j ≠ g k := fun h => (ne_of_lt hjk) (ginj h)
      have nik : g i ≠ g k := fun h => (ne_of_lt (hij.trans hjk)) (ginj h)
      refine ⟨{g i, g j, g k}, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [nij, nik]),
            Finset.card_insert_of_notMem (by simp [njk]), Finset.card_singleton]
        · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hm
          rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · left
            intro u hu v hv huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
              first
              | exact absurd rfl huv
              | assumption
              | (apply hsymm; assumption)
          · right
            intro u hu v hv huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
              first
              | exact absurd rfl huv
              | assumption
              | (intro hc; have := hsymm _ _ hc; contradiction)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact gmem _
    · exfalso
      apply hno
      refine ⟨fun i => g (GraphCov_sel p0 p1 p2 p3 p4 i), fun i j h => pinj i j (ginj h), ?_⟩
      intro i j
      have := hp i j
      simp only [decide_eq_decide] at this
      exact this
private theorem six (m : ℕ) : 6*m.choose 3 = m*(m-1)*(m-2) := by
  have h := (Nat.descFactorial_eq_factorial_mul_choose m 3).symm
  change 6*m.choose 3 = m.descFactorial 3 at h
  rw [h]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero]
  ring

-- Mark which of the two mixed vertices is the centre.
private theorem identify {N : ℕ} (G : Fin N → Fin N → Prop)
    (hi : ∀ x, ¬ G x x) (s : ∀ x y, G x y → G y x)
    (x a b y d e : Fin N)
    (bne : b ≠ x) (ene : e ≠ y) (xa : G x a) (xb : ¬ G x b) (yd : G y d) (ye : ¬ G y e)
    (h : ({x,a,b} : Finset (Fin N)) = {y,d,e})
    (hc : (x < (if G a b then b else a)) ↔ (y < (if G d e then e else d))) :
    x = y ∧ a = d ∧ b = e := by
  have mem (z : Fin N) : (z = x ∨ z = a ∨ z = b) ↔ (z = y ∨ z = d ∨ z = e) := by
    simpa only [mem_insert, mem_singleton] using (show z ∈ ({x,a,b} : Finset (Fin N)) ↔
      z ∈ ({y,d,e} : Finset (Fin N)) by rw [h])
  have ax := s _ _ xa
  have bx := mt (s b x) xb
  have dy := s _ _ yd
  have ey := mt (s e y) ye
  have p := (mem x).mp (.inl rfl)
  have q := (mem a).mp (.inr (.inl rfl))
  have t := (mem b).mp (.inr (.inr rfl))
  have u := (mem y).mpr (.inl rfl)
  have v := (mem d).mpr (.inr (.inl rfl))
  have w := (mem e).mpr (.inr (.inr rfl))
  have n := hi x
  have n2 := hi y
  grind only

private theorem regular {N m : ℕ} (hn : N = 2*m+1) (hm : 2 ≤ m)
    (G : Fin N → Fin N → Prop) (hi : ∀ x, ¬ G x x)
    (hs : ∀ x y, G x y → G y x)
    (hd : ∀ x, (univ.filter (G x)).card = m) :
    6 * (mono G).card ≤ N*m*(m-2) := by
  let A := fun x => univ.filter (G x)
  let B := fun x => univ.filter (fun y => y ≠ x ∧ ¬ G x y)
  have hb (x) : (B x).card = m := by
    have hu : A x ∪ B x = univ.erase x := by
      ext y
      by_cases hy : y = x
      · subst y; simp [A,B,hi]
      · simp [A,B,hy]; exact Classical.em _
    have dis : Disjoint (A x) (B x) := by
      rw [disjoint_left]
      exact fun y h k => (mem_filter.mp k).2.2 (mem_filter.mp h).2
    have h := card_union_of_disjoint dis
    rw [hu,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,show (A x).card = m from hd x] at h
    omega
  let T := (univ : Finset (Fin N)).sigma fun x => A x ×ˢ B x
  let M := (univ : Finset (Fin N)).powersetCard 3 \ mono G
  have hM : M.card + (mono G).card = N.choose 3 := by
    unfold M mono
    rw [card_sdiff_add_card_eq_card (filter_subset _ _),
        card_powersetCard,card_univ,Fintype.card_fin]
  have ht : T.card = N*(m*m) := by
    simp [T, card_sigma, card_product, hb, A, hd]
  have bound : T.card ≤ (M ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun p =>
      ({p.1,p.2.1,p.2.2}, decide (p.1 < if G p.2.1 p.2.2 then p.2.2 else p.2.1)))
    · rintro ⟨x,a,b⟩ hx
      simp only [T,A,B,mem_coe,mem_sigma,mem_product,mem_filter,mem_univ,true_and] at hx
      obtain ⟨ha,hbx,hb'⟩ := hx
      have hxa : x ≠ a := by rintro rfl; exact hi _ ha
      have hab : a ≠ b := by rintro rfl; exact hb' ha
      refine mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, mem_univ _⟩
      · exact card_eq_three.mpr ⟨x,a,b,hxa,hbx.symm,hab,rfl⟩
      · intro h
        rcases (mem_filter.mp h).2 with h|h
        · exact hb' (h x (by simp) b (by simp) hbx.symm)
        · exact h x (by simp) a (by simp) hxa ha
    · rintro ⟨x,a,b⟩ hx ⟨y,d,e⟩ hy he
      simp only [T,A,B,mem_coe,mem_sigma,mem_product,mem_filter,mem_univ,true_and] at hx hy
      simp only [Prod.mk.injEq,decide_eq_decide] at he
      obtain ⟨rfl,rfl,rfl⟩ := identify G hi hs x a b y d e hx.2.1 hy.2.1 hx.1 hx.2.2 hy.1 hy.2.2 he.1 he.2
      rfl
  rw [ht,card_product,card_univ,Fintype.card_bool] at bound
  have poly : 6*N.choose 3 = N*m*(m-2) + 3*(N*(m*m)) := by
    rw [six,hn]
    zify [hm, show 1 ≤ 2*m+1 by omega, show 2 ≤ 2*m+1 by omega]
    ring
  omega
private abbrev Points (r : ℕ) := Option (Fin 8 × Fin r)
private def slot {r : ℕ} (x : Points r) : Fin 9 := match x with
  | none => 0
  | some (i,_) => i.succ

private def row (i : Fin 9) : Fin 3 := ⟨i.val / 3, by omega⟩
private def col (i : Fin 9) : Fin 3 := ⟨i.val % 3, by omega⟩
private def arm (i : Fin 9) := row i = 0 ∨ col i = 0
private def link (i j : Fin 9) :=
  if row i = row j ∧ col i = col j then arm i else row i = row j ∨ col i = col j

private theorem rawDegree (r : ℕ) (i : Fin 9) :
    (∑ y : Points r, if link i (slot y) then 1 else 0 : ℕ) =
      4*r + if arm i then 1 else 0 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [slot, Fin.sum_univ_succ,
    Finset.univ_eq_empty, sum_empty]
  fin_cases i <;> norm_num [link, arm, row, col, Fin.ext_iff] <;> omega

private theorem degree {r N : ℕ} (E : Fin N ≃ Points r) (x : Fin N) :
    (univ.filter (fun y => x ≠ y ∧ link (slot (E x)) (slot (E y)))).card = 4*r := by
  let i := slot (E x)
  let A := univ.filter (fun y => link i (slot (E y)))
  have h : A.card = 4*r + if arm i then 1 else 0 := by
    have hv := E.sum_comp (fun y => if link i (slot y) then 1 else 0 : Points r → ℕ)
    rw [rawDegree] at hv
    simpa [A] using hv
  have he : univ.filter (fun y => x ≠ y ∧ link (slot (E x)) (slot (E y))) = A.erase x := by
    ext y; simp [A,i,ne_comm]
  rw [he]
  by_cases ha : arm i
  · have hx : x ∈ A := mem_filter.mpr ⟨mem_univ _,by change link i i; simp [link,ha]⟩
    rw [card_erase_of_mem hx,h,ite_eq_left ha]
    omega
  · have hx : x ∉ A := by
      intro k
      have t : link i i := (mem_filter.mp k).2
      simp [link,ha] at t
    rw [erase_eq_of_notMem hx,h,ite_eq_right ha,add_zero]

private theorem lower {N m : ℕ} (hn : N = 2*m+1) (hm : 2 ≤ m) (he : m % 2 = 0)
    (G : Fin N → Fin N → Prop) (hi : ∀ x, ¬ G x x)
    (hs : ∀ x y, G x y → G y x) :
    N*m*(m-2) ≤ 6 * (mono G).card := by
  subst N
  have h := Conjectures.TuranHypergraphs.GoodmanOddOrderAndKnsBridge.1 m hm G hi hs
  simpa only [he, ite_true, mono] using h

end GridOdd
open GridOdd

theorem Conjectures.TuranHypergraphs.GridGraphOddSharpCovers : (by
  classical
  exact
    (∀ (N : ℕ) (row col : Fin N → Fin 3) (H : Fin N → Fin N → Prop),
      (∀ x, ¬ H x x) →
      (∀ x y, H x y → H y x) →
      (∀ f : Fin 5 → Fin N, Function.Injective f →
        (∀ a : Fin 5, row (f a) = row (f 0) ∧ col (f a) = col (f 0)) →
        ¬ ∀ a b : Fin 5, (H (f a) (f b) ↔ ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val))) →
      let G : Fin N → Fin N → Prop := fun u v =>
        u ≠ v ∧ (if row u = row v ∧ col u = col v then H u v else row u = row v ∨ col u = col v)
      ¬ ∃ f : Fin 5 → Fin N, Function.Injective f ∧
        ∀ a b : Fin 5, (G (f a) (f b) ↔ ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val))) ∧
    (∀ r : ℕ, 1 ≤ r →
      ∃ C : Finset (Finset (Fin (8 * r + 1))),
        C ⊆ (Finset.univ : Finset (Fin (8 * r + 1))).powersetCard 3 ∧
        (∀ S ∈ (Finset.univ : Finset (Fin (8 * r + 1))).powersetCard 5, ∃ e ∈ C, e ⊆ S) ∧
        6 * C.card = (8 * r + 1) * (4 * r) * (4 * r - 2) ∧
        C.card < (4 * r + 1).choose 3 + (4 * r).choose 3 ∧
        (∀ G : Fin (8 * r + 1) → Fin (8 * r + 1) → Prop,
          (∀ x, ¬ G x x) →
          (∀ x y, G x y → G y x) →
          C.card ≤ (((Finset.univ : Finset (Fin (8 * r + 1))).powersetCard 3).filter (fun e =>
            (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))).card))) := by
  classical
  constructor
  · intro N R C H hi _ h
    exact noCycle R C H h hi
  intro r hr
  let N := 8*r+1
  let m := 4*r
  have hn : N = 2*m+1 := by unfold N m; omega
  have hm : 2 ≤ m := by unfold m; omega
  have he : m % 2 = 0 := by unfold m; omega
  let E : Fin N ≃ Points r := Fintype.equivOfCardEq (by simp [Points,N])
  let t := fun x => slot (E x)
  let R := row ∘ t
  let C := col ∘ t
  let H := fun x y => x ≠ y ∧ arm (t x)
  let G := Grid R C H
  have hi : ∀ x, ¬ G x x := fun x h => h.1 rfl
  have hs : ∀ x y, G x y → G y x := by
    intro x y h
    have ha : arm (t x) ↔ R x = 0 ∨ C x = 0 := Iff.rfl
    have hb : arm (t y) ↔ R y = 0 ∨ C y = 0 := Iff.rfl
    unfold G Grid H at *
    grind only
  have hno : ¬ ∃ f : Fin 5 → Fin N, Function.Injective f ∧ ∀ i j, G (f i) (f j) ↔ Next5 i j := by
    apply noCycle R C H _ (fun x h => h.1 rfl)
    intro f hf _ cyc
    have h := (cyc 0 1).mpr (by unfold Next5; decide)
    exact (show ¬ Next5 0 2 by unfold Next5; decide)
      ((cyc 0 2).mp ⟨hf.ne (by decide),h.2⟩)
  have hd : ∀ x, (univ.filter (G x)).card = m := by
    intro x
    have hh : G x = fun y => x ≠ y ∧ link (t x) (t y) := by
      funext y
      simp only [G,Grid,R,C,Function.comp_apply,H,link]
      split <;> simp
    rw [hh]
    refine Eq.trans ?_ (degree E x)
    apply congrArg Finset.card
    ext y
    simp [t]
  have hcount := (regular hn hm G hi hs hd).antisymm (lower hn hm he G hi hs)
  refine ⟨mono G,filter_subset _ _,covers G hi hs hno,hcount,?_,?_⟩
  · change (mono G).card < (m+1).choose 3 + m.choose 3
    have cmp : N*m*(m-2) < 6*((m+1).choose 3 + m.choose 3) := by
      rw [mul_add, six, six, hn]
      zify [hm,show 1 ≤ m by omega,show 2 ≤ m+1 by omega,show 1 ≤ m+1 by omega]
      nlinarith
    omega
  · intro F fi fs
    have h := lower hn hm he F fi fs
    change (mono G).card ≤ (mono F).card
    omega
