import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped Classical
private noncomputable def gqN {V : Type} [Fintype V] (G : SimpleGraph V) (g : V) :=
  Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)

-- Cover the residual set after removing the closed neighbourhood of P.
set_option maxHeartbeats 1800000 in
private theorem grPack {V : Type} [Fintype V] (G : SimpleGraph V) (P X : Finset V) (s u : ℕ)
    (hk : ∀ S : Finset V, (∀ x ∈ Finset.univ \ P.biUnion (gqN G),
      ∃ g ∈ S, g = x ∨ G.Adj g x) → s ≤ S.card)
    (hu : ∀ P : Finset V, (∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (gqN G g) (gqN G x)) →
      P.card ≤ u) :
    let Z := Finset.univ \ P.biUnion (gqN G)
    let U := (Finset.univ \ X.biUnion (gqN G)) ∩ Z
    let R := X ∩ (Finset.univ \ P)
    (s:ℝ) ≤ (R.card:ℝ) + U.card ∧ 2*(s:ℝ) - u ≤ 2*(R.card:ℝ) + U.card := by
  classical
  intro Z U R
  have fill (S : Finset V) : ∃ T : Finset V, 2*T.card ≤ S.card + u ∧
      ∀ y ∈ S, ∃ g ∈ T, g = y ∨ G.Adj g y := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ z ∈ gqN G a, z ∈ gqN G b
      · obtain ⟨a, ha, b, hb, ne, z, hza, hzb⟩ := h
        have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨ne.symm, hb⟩
        have ht : (S.erase a).erase b ⊂ S :=
          ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
            fun hh => (Finset.notMem_erase _ _) (hh hb)⟩
        obtain ⟨T, hc, hT⟩ := ih _ ht
        refine ⟨insert z T, ?_, ?_⟩
        · have h₁ := Finset.card_erase_add_one ha
          have h₂ := Finset.card_erase_add_one hb'
          have h₃ := Finset.card_insert_le z T
          omega
        intro y hy
        by_cases ya : y = a
        · subst y
          exact ⟨z, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hza).2⟩
        by_cases yb : y = b
        · subst y
          exact ⟨z, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hzb).2⟩
        obtain ⟨g, hg, hon⟩ := hT y (Finset.mem_erase.mpr
          ⟨yb, Finset.mem_erase.mpr ⟨ya, hy⟩⟩)
        exact ⟨g, Finset.mem_insert_of_mem hg, hon⟩
      · have hS := hu S (fun a ha b hb ne => Finset.disjoint_left.mpr
          fun z hza hzb => h ⟨a, ha, b, hb, ne, z, hza, hzb⟩)
        exact ⟨S, by omega, fun y hy => ⟨y, hy, Or.inl rfl⟩⟩
  have useCover (T : Finset V) (ht : ∀ y ∈ U, ∃ g ∈ T, g = y ∨ G.Adj g y) :
      s ≤ R.card + T.card := by
    refine (hk (R ∪ T) ?_).trans (Finset.card_union_le _ _)
    intro y hy
    by_cases h : y ∈ X.biUnion (gqN G)
    · obtain ⟨g, hg, hy'⟩ := Finset.mem_biUnion.mp h
      have hgp : g ∉ P := fun hgp => (Finset.mem_sdiff.mp hy).2
        (Finset.mem_biUnion.mpr ⟨g,hgp,hy'⟩)
      exact ⟨g, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hg,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgp⟩⟩),
        (Finset.mem_filter.mp hy').2.imp Eq.symm (fun ha => ha.symm)⟩
    · obtain ⟨g, hg, hon⟩ := ht y (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩, hy⟩)
      exact ⟨g, Finset.mem_union_right _ hg, hon⟩
  obtain ⟨T, hc, ht⟩ := fill U
  have h := useCover T ht
  have h1 := useCover U (fun y hy => ⟨y, hy, Or.inl rfl⟩)
  have h2 : 2*s ≤ 2*R.card + U.card + u := by omega
  constructor
  · exact_mod_cast h1
  · rw [sub_le_iff_le_add]
    exact_mod_cast h2


private theorem grCount {V W : Type} [Fintype V] (P : Finset V) (I : Finset W)
    (X : W → Finset V) :
    (∑ g ∈ P, ((I.filter (fun i => g ∈ X i)).card : ℝ)) =
      ∑ i ∈ I, ((X i ∩ P).card : ℝ) := by
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : P.filter (fun g => g ∈ X i) = X i ∩ P := by
    ext g
    simp [and_comm]
  rw [Finset.sum_boole, e]

private theorem grSplit {V : Type} [Fintype V] (G : SimpleGraph V) (T Q : Finset V) :
    ((T ∩ Q).card : ℝ) + ((T ∩ (Q.biUnion (gqN G) \ Q)).card : ℝ) +
      ((T ∩ (Finset.univ \ Q.biUnion (gqN G))).card : ℝ) = (T.card : ℝ) := by
  let B := Q.biUnion (gqN G)
  have sub : Q ⊆ B := fun g hg =>
    Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
  have e1 : T ∩ Q = T ∩ B ∩ Q := by
    ext g
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨⟨h.1, sub h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have e2 : T ∩ (B \ Q) = (T ∩ B) \ Q := by
    ext g
    simp [and_assoc]
  have e3 : T ∩ (Finset.univ \ B) = T \ B := by
    ext g
    simp
  rw [← Nat.cast_add, ← Nat.cast_add, e1, e2, e3,
    Finset.card_inter_add_card_sdiff, Finset.card_inter_add_card_sdiff]


private theorem grBase {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (P : Finset V) (k s : ℕ)
    (hk : IsLeast {m : ℕ | ∃ T : Finset V, T.card = m ∧ ∀ x ∈ (Finset.univ : Finset V),
      ∃ g ∈ T, g = x ∨ G.Adj g x} k)
    (hs : IsLeast {m : ℕ | ∃ T : Finset V, T.card = m ∧ ∀ x ∈ (Finset.univ \ P.biUnion (gqN G)),
      ∃ g ∈ T, g = x ∨ G.Adj g x} s) :
    0 < (k:ℝ) ∧ (k:ℝ) ≤ P.card + (s:ℝ) := by
  classical
  constructor
  · obtain ⟨T, he, ht⟩ := hk.1
    obtain ⟨x⟩ := ‹Nonempty V›
    obtain ⟨g, hg, _⟩ := ht x (Finset.mem_univ _)
    have hn : 0 < k := he ▸ Finset.card_pos.mpr ⟨g, hg⟩
    exact_mod_cast hn
  · obtain ⟨T, he, ht⟩ := hs.1
    have hk' : k ≤ (P ∪ T).card := by
      refine hk.2 ⟨P ∪ T, rfl, ?_⟩
      intro x hx
      by_cases h : x ∈ P.biUnion (gqN G)
      · obtain ⟨g, hg, hgc⟩ := Finset.mem_biUnion.mp h
        exact ⟨g, Finset.mem_union_left _ hg,
          (Finset.mem_filter.mp hgc).2.imp Eq.symm (fun ha => ha.symm)⟩
      · obtain ⟨g, hg, hgc⟩ := ht x (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact ⟨g, Finset.mem_union_right _ hg, hgc⟩
    have he' : k ≤ P.card + s := he ▸ hk'.trans (Finset.card_union_le P T)
    exact_mod_cast he'

set_option maxHeartbeats 1800000 in
private theorem grNorm (k l u v s i x f A C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hs : k ≤ u + s) (hi : l ≤ v + i) (h1 : i * s ≤ x + f) (h2 : i * (2*s-u) ≤ 2*x + f)
    (h : (A = 1 ∧ C = 1-u/k) ∨ (A = 2 ∧ C = 2-3*(u/k))) :
    (1-v/l)*C + C*((v+i-l)/l) + A*(1-v/l)*((u+s-k)/k) ≤ A*(x/(k*l))+f/(k*l) := by
  have hprod := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hs)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · field_simp
    linarith only [hprod, h1]
  · field_simp
    linarith only [hprod, h2]

set_option maxHeartbeats 1800000 in
theorem Conjectures.Vizing.TwoResidualRectangleCharges : (by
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
    let n := (k : ℝ) * (l : ℝ)
    let M := (D.card : ℝ)
    let d := M / n
    let p := (u : ℝ) / (k : ℝ)
    let q := (v : ℝ) / (l : ℝ)
    let t := 3 * d - 2
    let A := fun h : W => Finset.univ.filter (fun g : V => (g,h) ∈ D)
    let T := fun g : V => Finset.univ.filter (fun h : W => (g,h) ∈ D)
    let x := fun h : W => ((A h).card : ℝ)
    let y := fun g : V => ((T g).card : ℝ)
    let U := fun h : W => Finset.univ \ (A h).biUnion NG
    let E := fun h : W => (∑ j ∈ NH h, x j) - (k : ℝ)
    let J := fun h : W => E h + x h - (k : ℝ) + (u : ℝ)
    let Est := fun g : V => (∑ i ∈ NG g, y i) - (l : ℝ)
    let Sst := fun g : V => 2 * Est g + y g - (l : ℝ) + (v : ℝ)
    ∀ Q : Finset W,
    let B := Q.biUnion NH \ Q
    let Z := Finset.univ \ Q.biUnion NH
    ∀ (I : Finset W) (π : W → Finset W),
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Z} I.card →
    I.biUnion π = Z → (∀ i ∈ I, π i ⊆ NH i) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j)) →
    let Δ := (Q.card : ℝ) + (I.card : ℝ) - (l : ℝ)
    let X := fun i : W => (π i).biUnion A
    let F := fun i : W => Finset.univ \ (X i).biUnion NG
    let m := fun g : V => ((I.filter (fun i => g ∈ F i)).card : ℝ)
    let c := fun g : V => ((I.filter (fun i => g ∈ X i)).card : ℝ)
    let a := fun g : V => ((T g ∩ Q).card : ℝ)
    let b := fun g : V => ((T g ∩ B).card : ℝ)
    let z := fun g : V => ((T g ∩ Z).card : ℝ)
    let K := fun g : V => y g - a g - m g
    let L := fun g : V => z g - c g
    packH Q → Q.card = v →
    ∀ P : Finset V, packG P → P.card = u →
    let B' := P.biUnion NG \ P
    let Z' := Finset.univ \ P.biUnion NG
    ∀ s : ℕ, IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S Z'} s →
    let η := Δ / (l : ℝ)
    let η' := ((u : ℝ) + (s : ℝ) - (k : ℝ)) / (k : ℝ)
    let X₀ := (∑ g ∈ (Finset.univ \ P), (z g - L g)) / n
    let F₀ := (∑ g ∈ Z', (b g + z g - K g)) / n
    ∀ A C : ℝ, ((A = 1 ∧ C = 1-p) ∨ (A = 2 ∧ C = 2-3*p)) →
      (1-q)*C + C*η + A*(1-q)*η' ≤ A*X₀+F₀) := by
  classical
  intro V W _ _ _ _ G H D hd NG NH covG covH packG packH k l u v hk hl hu hv
    n M d p q t A T x y U E J Est Sst Q B Z I π hI hZ hπ hj Δ X F m c a b z K L
    hQ hq P hP hp B' Z' s hs η η' X₀ F₀ A₁ C hAC
  obtain ⟨hk0, hks⟩ := grBase G P k s hk hs
  obtain ⟨hl0, hli⟩ := grBase H Q l I.card hl hI
  rw [hp] at hks
  rw [hq] at hli
  have cov (S : Finset V) (h : ∀ x ∈ Z', ∃ g ∈ S, g = x ∨ G.Adj g x) : s ≤ S.card :=
    hs.2 ⟨S,rfl,h⟩
  have cap (S : Finset V) (h : ∀ g ∈ S, ∀ x ∈ S, g ≠ x → Disjoint (gqN G g) (gqN G x)) :
      S.card ≤ u := hu.2 ⟨S,rfl,h⟩
  let R := Finset.univ \ P
  let f := fun i => ((F i ∩ Z').card : ℝ)
  let r := fun i => ((X i ∩ R).card : ℝ)
  have charge (i : W) : (s:ℝ) ≤ r i + f i ∧ 2*(s:ℝ) - u ≤ 2*r i + f i :=
    grPack G P (X i) s u cov cap
  have one : (I.card:ℝ) * s ≤ (∑ i ∈ I, r i) + ∑ i ∈ I, f i := by
    have e := Finset.sum_le_sum (s := I) fun i _ => (charge i).1
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] using e
  have two : (I.card:ℝ) * (2*(s:ℝ)-u) ≤ 2 * (∑ i ∈ I, r i) + ∑ i ∈ I, f i := by
    have e := Finset.sum_le_sum (s := I) fun i _ => (charge i).2
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum] using e
  have xr : X₀ = (∑ i ∈ I, r i) / n := by
    have e : (∑ g ∈ R, (z g - L g)) = ∑ g ∈ R, c g := by
      exact Finset.sum_congr rfl fun g _ => sub_sub_cancel _ _
    exact congrArg (fun w : ℝ => w / n) (e.trans (grCount R I X))
  have fr : F₀ = (∑ i ∈ I, f i) / n := by
    have e : (∑ g ∈ Z', (b g + z g - K g)) = ∑ g ∈ Z', m g := by
      refine Finset.sum_congr rfl fun g _ => ?_
      have hx : a g + b g + z g = y g := grSplit H (T g) Q
      dsimp only [K]
      linarith only [hx]
    exact congrArg (fun w : ℝ => w / n) (e.trans (grCount Z' I F))
  rw [xr, fr]
  dsimp only [η, Δ]
  rw [hq]
  exact grNorm k l u v s I.card _ _ A₁ C hk0 hl0 hks hli one two hAC
