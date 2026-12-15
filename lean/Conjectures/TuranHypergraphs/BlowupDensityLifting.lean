import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TuranAuxBlowup
open Finset
open scoped BigOperators Classical

private def proj (N t : ℕ) (z : Fin (N*t)) : Fin N :=
  (finProdFinEquiv.symm z).1

private def liftMap {N t : ℕ} {e : Finset (Fin N)} (f : e → Fin t) :
    e ↪ Fin (N*t) :=
  ⟨fun x => finProdFinEquiv (x.val, f x), fun _ _ h =>
    Subtype.ext (congrArg Prod.fst (finProdFinEquiv.injective h))⟩

private def liftEdge {N t : ℕ} {e : Finset (Fin N)} (f : e → Fin t) :
    Finset (Fin (N*t)) :=
  univ.map (liftMap f)

private theorem proj_lift {N t : ℕ} {e : Finset (Fin N)} (f : e → Fin t) (x : e) :
    proj N t (liftMap f x) = x.val := by
  change (finProdFinEquiv.symm (finProdFinEquiv (x.val,f x))).1 = x.val
  rw [Equiv.symm_apply_apply]

private theorem card_liftEdge {N t : ℕ} {e : Finset (Fin N)} (f : e → Fin t) :
    (liftEdge f).card = e.card := by simp [liftEdge]

private theorem image_liftEdge {N t : ℕ} {e : Finset (Fin N)} (f : e → Fin t) :
    (liftEdge f).image (proj N t) = e := by
  ext x
  simp only [liftEdge, mem_image, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨z,⟨y,rfl⟩,hz⟩
    rw [proj_lift] at hz
    exact hz ▸ y.2
  · intro hx
    exact ⟨liftMap f ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,proj_lift f _⟩

private theorem liftEdge_inj {N t : ℕ} (e : Finset (Fin N)) :
    Function.Injective (liftEdge (N:=N) (t:=t) (e:=e)) := by
  intro f g h
  funext x
  have hx : liftMap f x ∈ liftEdge f := mem_map.mpr ⟨x,mem_univ _,rfl⟩
  rw [h] at hx
  obtain ⟨y,_,hy⟩ := mem_map.mp hx
  have hxy := finProdFinEquiv.injective hy
  have h' : y=x := Subtype.ext (congrArg Prod.fst hxy)
  subst y
  exact (congrArg Prod.snd hxy).symm

private noncomputable def lifts (t : ℕ) {N : ℕ} (e : Finset (Fin N)) :
    Finset (Finset (Fin (N*t))) :=
  univ.image (liftEdge (e:=e))

private theorem card_lifts (t : ℕ) {N : ℕ} (e : Finset (Fin N)) :
    (lifts t e).card = t^e.card := by
  rw [lifts, card_image_of_injective _ (liftEdge_inj e), card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

private theorem lifts_disjoint {N t : ℕ} {e f : Finset (Fin N)} (h : e≠f) :
    Disjoint (lifts t e) (lifts t f) := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨j,_,hj⟩ := mem_image.mp hz'
  exact h (by rw [← image_liftEdge i, ← image_liftEdge j, hj])

theorem blow (r N t : ℕ) (hr : 4 ≤ r) (_ht : 1 ≤ t)
    (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card=3)
    (hfree : ∀ S : Finset (Fin N), S.card=r → ¬ S.powersetCard 3 ⊆ F) :
    ∃ G : Finset (Finset (Fin (N*t))),
      (∀ e ∈ G, e.card=3) ∧
      (∀ S : Finset (Fin (N*t)), S.card=r → ¬ S.powersetCard 3 ⊆ G) ∧
      G.card=t^3*F.card := by
  classical
  let G := F.biUnion (lifts t)
  have hG : ∀ z ∈ G, z.card=3 ∧ z.image (proj N t) ∈ F := by
    intro z hz
    obtain ⟨e,he,hz'⟩ := mem_biUnion.mp hz
    obtain ⟨f,_,rfl⟩ := mem_image.mp hz'
    rw [card_liftEdge,image_liftEdge]
    exact ⟨hF _ he,he⟩
  refine ⟨G,fun z hz => (hG z hz).1,?_,?_⟩
  · intro S hS hall
    have hinj : Set.InjOn (proj N t) S := by
      intro x hx y hy hp
      by_contra hxy
      have hcard : ({x,y} : Finset (Fin (N*t))).card < S.card := by
        rw [card_insert_of_notMem (by simp [hxy]),card_singleton,hS]
        omega
      obtain ⟨z,hz,hzne⟩ := exists_mem_notMem_of_card_lt_card hcard
      have hzx : z≠x := by intro e; apply hzne; simp [e]
      have hzy : z≠y := by intro e; apply hzne; simp [e]
      let T : Finset (Fin (N*t)) := {z,x,y}
      have hT : T ∈ S.powersetCard 3 := by
        refine mem_powersetCard.mpr ⟨?_,?_⟩
        · simpa [T,insert_subset_iff] using (show z ∈ S ∧ x ∈ S ∧ y ∈ S from ⟨hz,hx,hy⟩)
        · dsimp only [T]
          rw [card_insert_of_notMem (by simp [hzx,hzy]),
            card_insert_of_notMem (by simp [hxy]),card_singleton]
      have ht := hG T (hall hT)
      have hti : Set.InjOn (proj N t) T :=
        injOn_of_card_image_eq ((hF _ ht.2).trans ht.1.symm)
      exact hxy (hti (by simp [T]) (by simp [T]) hp)
    apply hfree (S.image (proj N t)) (by rw [card_image_of_injOn hinj,hS])
    intro e he
    obtain ⟨heS,he3⟩ := mem_powersetCard.mp he
    let g := S.filter (fun x => proj N t x ∈ e)
    have hge : g.image (proj N t) = e := by
      ext y
      simp only [g, mem_image, mem_filter]
      constructor
      · rintro ⟨x,⟨_,hx⟩,rfl⟩; exact hx
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (heS hy)
        exact ⟨x,⟨hx,hy⟩,rfl⟩
    have hgc : g.card = 3 := by
      rw [← card_image_of_injOn (hinj.mono (filter_subset _ _)), hge, he3]
    have hg : g ∈ S.powersetCard 3 := mem_powersetCard.mpr ⟨filter_subset _ _,hgc⟩
    rw [← hge]
    exact (hG g (hall hg)).2
  · rw [show G = F.biUnion (lifts t) from rfl, card_biUnion]
    · simp only [card_lifts]
      rw [sum_congr rfl (fun e he => congrArg (fun k => t^k) (hF e he)),sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    · exact fun _ _ _ _ h => lifts_disjoint h

theorem density (r p q N0 : ℕ) (hr : 4 ≤ r) (_hq : 0 < q)
    (hevent : ∀ (M : ℕ), N0 ≤ M →
      ∀ H : Finset (Finset (Fin M)),
        (∀ e ∈ H, e.card=3) →
        (∀ S : Finset (Fin M), S.card=r → ¬ S.powersetCard 3 ⊆ H) →
        q*H.card ≤ p*M.choose 3)
    (N : ℕ) (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card=3)
    (hfree : ∀ S : Finset (Fin N), S.card=r → ¬ S.powersetCard 3 ⊆ F) :
    6*q*F.card ≤ p*N^3 := by
  by_cases hN : N=0
  · subst N
    have hz : F = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hle : e.card ≤ 0 := by simpa using card_le_univ e
      have he3 := hF e he
      omega
    simp [hz]
  · let t := max N0 1
    have ht : 1≤t := le_max_right _ _
    have hNt : N0≤N*t := (le_max_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hN))
    obtain ⟨G,hG,hGfree,hcard⟩ := blow r N t hr ht F hF hfree
    have hmain := hevent (N*t) hNt G hG hGfree
    rw [hcard] at hmain
    have hch : 6*(N*t).choose 3 ≤ (N*t)^3 := by
      have hh := (Nat.descFactorial_eq_factorial_mul_choose (N*t) 3).symm
      change 6*(N*t).choose 3 = (N*t).descFactorial 3 at hh
      rw [hh]
      exact Nat.descFactorial_le_pow _ _
    have hp :
        t^3 * (6*q*F.card) ≤ t^3 * (p*N^3) := calc
      _ = 6*(q*(t^3*F.card)) := by ring
      _ ≤ 6*(p*(N*t).choose 3) := Nat.mul_le_mul_left 6 hmain
      _ = p*(6*(N*t).choose 3) := by ring
      _ ≤ p*(N*t)^3 := Nat.mul_le_mul_left p hch
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hp (Nat.pow_pos (by omega))

end TuranAuxBlowup

theorem Conjectures.TuranHypergraphs.BlowupDensityLifting : (by
  classical
  exact
    (∀ (r N t : ℕ), 4 ≤ r → 1 ≤ t →
      ∀ F : Finset (Finset (Fin N)),
        (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin N), S.card = r → ¬ S.powersetCard 3 ⊆ F) →
        ∃ G : Finset (Finset (Fin (N * t))),
          (∀ e ∈ G, e.card = 3) ∧
          (∀ S : Finset (Fin (N * t)), S.card = r → ¬ S.powersetCard 3 ⊆ G) ∧
          G.card = t ^ 3 * F.card) ∧
    (∀ (r p q N0 : ℕ), 4 ≤ r → 0 < q →
      (∀ (M : ℕ), N0 ≤ M →
        ∀ H : Finset (Finset (Fin M)),
          (∀ e ∈ H, e.card = 3) →
          (∀ S : Finset (Fin M), S.card = r → ¬ S.powersetCard 3 ⊆ H) →
          q * H.card ≤ p * M.choose 3) →
      ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
        (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin N), S.card = r → ¬ S.powersetCard 3 ⊆ F) →
        6 * q * F.card ≤ p * N ^ 3)) := by
  exact ⟨TuranAuxBlowup.blow,TuranAuxBlowup.density⟩
