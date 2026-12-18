import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseClosure
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Elementary

/- Sparse05 -/
/- The sparse large- and small-modulus collision bounds for Task05.
   Uses Chowla02.shortCollisions, countFiber and divUniform. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

namespace Sparse
variable {m n d K N : ℕ} {A F B G D M w z a b R c u v : R3}

/-- D is one of the moving squarefree divisors. -/
structure Hit (A F D w : R3) : Prop where
  sq : Squarefree D
  cop : IsCoprime D A
  dvd : D ∣ F + A * w^3

structure Hits (A F B G D M w : R3) (d : ℕ) : Prop where
  left : Hit A F D w
  right : Hit B G M w
  cop : IsCoprime D M
  deg : (D*M).natDegree = d

def Admissible (A F B G : R3) (d : ℕ) (w a : R3) : Prop :=
  ∃ D M, Hits A F B G D M w d ∧ D*M ∣ a

theorem Hit.diff (h : Hit A F D w) (h' : Hit A F D z) : D ∣ w-z := by
  have hd := dvd_sub h.dvd h'.dvd
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← show (w-z)^3 = w^3-z^3 from
    map_sub (frobenius R3 3) w z] at hd
  exact (h.sq.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp (h.cop.dvd_of_dvd_mul_left hd)

theorem Hits.diff (h : Hits A F B G D M w d) (h' : Hits A F B G D M z d) : D*M ∣ w-z :=
  h.cop.mul_dvd (h.left.diff h'.left) (h.right.diff h'.right)

theorem Hits.nz (h : Hits A F B G D M w d) : D*M ≠ 0 :=
  mul_ne_zero h.left.sq.ne_zero h.right.sq.ne_zero

/-- Elimination of the base point. -/
noncomputable def elimPoly (A F v u : R3) := F*v^3 - A*u^3

theorem Hit.elim (h : Hit A F D w) (hu : D ∣ u+v*w) : D ∣ elimPoly A F v u := by
  have h₁ : (u+v*w)^3 = u^3+(v*w)^3 := map_add (frobenius R3 3) _ _
  rw [show elimPoly A F v u = (F+A*w^3)*v^3 - A*(u+v*w)^3 by
    rw [h₁, elimPoly]; ring]
  exact dvd_sub (h.dvd.mul_right _) ((dvd_pow hu (by decide : 3 ≠ 0)).mul_left _)

theorem elimPoly_ne (h : W A F ≠ 0) (hv : v ≠ 0 ∨ u ≠ 0) : elimPoly A F v u ≠ 0 := by
  intro he
  have hd (x : R3) : derivative (x^3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero (ZMod 3) 3, map_zero, zero_mul, zero_mul]
  have h₀ : A ≠ 0 := by
    rintro rfl
    simp [W] at h
  have h₁ := sub_eq_zero.mp he
  by_cases h₂ : v = 0
  · have h₃ := hv.resolve_left (not_not.mpr h₂)
    simp [h₂, h₀, h₃] at h₁
  have h₃ := congrArg derivative h₁
  simp only [derivative_mul, hd, mul_zero, add_zero] at h₃
  apply mul_ne_zero h (pow_ne_zero 3 h₂)
  rw [W, hasseDeriv_one, sub_mul, mul_assoc, h₃, mul_assoc, h₁]
  ring

theorem card_via {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β) (f : α → β) (k : ℕ)
    (h : ∀ x ∈ S, f x ∈ T)
    (hc : ∀ y ∈ T, (S.filter fun x => f x = y).card ≤ k) :
    S.card ≤ T.card * k := by
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul T
    (fun y => S.filter fun x => f x = y) k hc)
  exact fun x hx => mem_biUnion.mpr ⟨f x,h x hx,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem card_cover {α β : Type} (S : Finset α) (T : Finset β) (P : α → β → Prop) [∀ x y, Decidable (P x y)] (k : ℕ)
    (h : ∀ x ∈ S, ∃ y ∈ T, P x y)
    (hc : ∀ y ∈ T, (S.filter fun x => P x y).card ≤ k) :
    S.card ≤ T.card * k := by
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul T
    (fun y => S.filter fun x => P x y) k hc)
  intro x hx
  obtain ⟨y,hy,he⟩ := h x hx
  exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,he⟩⟩

theorem card_same_residue {S : Finset R3} (hR : R ≠ 0)
    (hs : ∀ x ∈ S, x ∈ basisBox m)
    (h : ∀ x ∈ S, ∀ y ∈ S, R ∣ x-y) : S.card ≤ 3^(m-R.natDegree) := by
  rcases S.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  exact (card_le_card (fun x hx => mem_filter.mpr ⟨hs x hx,h x hx z hz⟩)).trans
    (countFiber hR m z)

/-- A divisor bound applicable to all degrees in the elimination. -/
def DivCap (N K : ℕ) : Prop :=
  ∀ U : R3, U ≠ 0 → U.natDegree ≤ N → ∀ l, (shortDivs l U).card ≤ K

theorem divCap_of_threshold {C k : ℕ} (hC : 0 < C) (hk : 0 < k) (hn : divThreshold C k ≤ m) :
    DivCap (C*m) (3^(m/k)) :=
  fun _ hU hd _ => divUniform hC hk hn hU hd (fun _ hb => (mem_filter.mp hb).2)

theorem shortDivs_mem {U : R3} (hU : U ≠ 0) (hd : U.natDegree ≤ N) (hD : D ∣ U) :
    D ∈ shortDivs (N+1) U := by
  have h := natDegree_le_of_dvd hD hU
  refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr ?_,hD⟩
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show D.natDegree < N+1 by omega))

theorem card_hits {S : Finset R3} (hR : R ≠ 0)
    (hS : ∀ w ∈ S, w ∈ basisBox m) (hres : ∀ x ∈ S, ∀ y ∈ S, R ∣ x-y)
    (h : ∀ w ∈ S, Hits A F B G D M w d ∧ IsCoprime (D*M) R) :
    S.card ≤ 3^(m-(d+R.natDegree)) := by
  rcases S.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  obtain ⟨hh,hc⟩ := h z hz
  rw [← hh.deg, ← natDegree_mul hh.nz hR]
  exact card_same_residue (mul_ne_zero hh.nz hR) hS
    fun x hx y hy => hc.mul_dvd
      ((h x hx).1.diff (h y hy).1) (hres _ hx _ hy)

end Sparse
end Chowla05

/- SparseSmall -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d K N : ℕ} {A F B G D M w z a b R c u v : R3}
  {T : Finset (R3 × R3)}

structure Supported (A F B G : R3) (d m n : ℕ) (T : Finset (R3 × R3)) : Prop where
  box : ∀ p ∈ T, p.1 ∈ basisBox m ∧ p.2 ∈ basisBox n
  nz : ∀ p ∈ T, p.2 ≠ 0
  div : ∀ p ∈ T, Admissible A F B G d p.1 p.2

theorem box_bound (h : w ∈ basisBox m) : w.natDegree ≤ m := by
  by_cases hn : w = 0
  · simp [hn]
  exact ((natDegree_lt_iff_degree_lt hn).mpr ((basisBox_mem _ _).mp h)).le

theorem card_roots {S : Finset R3} (hR : R ≠ 0)
    (ha : a ≠ 0) (hN : a.natDegree ≤ N) (hK : DivCap N K)
    (hS : ∀ w ∈ S, w ∈ basisBox m) (hres : ∀ x ∈ S, ∀ y ∈ S, R ∣ x-y)
    (hc : IsCoprime a R) (h : ∀ w ∈ S, Admissible A F B G d w a) :
    S.card ≤ K^2 * 3^(m-(d+R.natDegree)) := by
  let U := shortDivs (N+1) a
  have hu : U.card ≤ K := hK _ ha hN _
  have hU : (U ×ˢ U).card ≤ K^2 := by
    rw [card_product,sq]
    exact Nat.mul_le_mul hu hu
  refine le_trans (card_cover S (U ×ˢ U)
    (fun w t => Hits A F B G t.1 t.2 w d ∧ IsCoprime (t.1*t.2) R) _ ?_ ?_)
    (Nat.mul_le_mul_right _ hU)
  · intro w hw
    obtain ⟨D,M,h₁,h₂⟩ := h w hw
    refine ⟨(D,M),mem_product.mpr ⟨shortDivs_mem ha hN
      ((dvd_mul_right D M).trans h₂),shortDivs_mem ha hN
      ((dvd_mul_left M D).trans h₂)⟩,h₁,?_⟩
    exact hc.of_isCoprime_of_dvd_left h₂
  · intro t _
    exact card_hits hR (fun _ hw => hS _ (mem_filter.mp hw).1)
      (fun _ hx _ hy => hres _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1)
      (fun _ hw => (mem_filter.mp hw).2)

/-- Count points with the same first-coordinate residue by fixing the
    multiplier before the pair of moving divisors. -/
theorem card_points (hT : Supported A F B G d m n T)
    (hR : R ≠ 0) (hc : ∀ p ∈ T, IsCoprime p.2 R) (hn : n ≤ N) (hK : DivCap N K)
    (hres : ∀ p ∈ T, ∀ q ∈ T, p.2 = q.2 → R ∣ p.1-q.1) :
    T.card ≤ 3^n * (K^2 * 3^(m-(d+R.natDegree))) := by
  rw [← basisBox_card n]
  refine card_via T (basisBox n) Prod.snd _ (fun p hp => (hT.box p hp).2) ?_
  intro a ha
  let S := T.filter fun p => p.2 = a
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  obtain ⟨hp',he⟩ := mem_filter.mp hp
  have h₁ : a ≠ 0 := he ▸ hT.nz p hp'
  have h₂ : IsCoprime a R := he ▸ hc p hp'
  have hi : Set.InjOn Prod.fst (↑S : Set (R3 × R3)) := by
    intro x hx y hy h
    exact Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  change S.card ≤ _
  rw [← card_image_of_injOn hi]
  refine card_roots (A := A) (F := F) (B := B) (G := G) hR h₁
    ((box_bound ha).trans hn) hK ?_ ?_ h₂ ?_
  · intro w hw
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
    exact (hT.box _ (mem_filter.mp hq).1).1
  · intro x hx y hy
    obtain ⟨p₁,h₃,rfl⟩ := mem_image.mp hx
    obtain ⟨p₂,h₄,rfl⟩ := mem_image.mp hy
    obtain ⟨h₅,h₆⟩ := mem_filter.mp h₃
    obtain ⟨h₇,h₈⟩ := mem_filter.mp h₄
    exact hres _ h₅ _ h₇ (h₆.trans h₈.symm)
  · intro w hw
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hq
    exact h₄ ▸ hT.div q h₃

theorem Supported.card (hT : Supported A F B G d m n T)
    (hn : n ≤ N) (hK : DivCap N K) : T.card ≤ 3^n * (K^2 * 3^(m-d)) := by
  simpa only [natDegree_one,add_zero] using card_points hT one_ne_zero
    (fun _ _ => isCoprime_one_right) hn hK (fun _ _ _ _ _ => one_dvd _)

/-- Unlike discarding the sparse support after differencing, this retains
    the density gain 3^(-d) for each member of the collision pair. -/
theorem collision_small (hT : Supported A F B G d m n T)
    (hR : R ≠ 0) (hc : ∀ p ∈ T, IsCoprime p.2 R) (hn : n ≤ N) (hK : DivCap N K)
    (c : R3) :
    (shortCollisions R c T).card ≤ T.card * (3^n * (K^2 * 3^(m-(d+R.natDegree)))) := by
  refine card_via _ T Prod.snd _ (fun t ht => (mem_product.mp (mem_filter.mp ht).1).2) ?_
  intro q hq
  let S := (shortCollisions R c T).filter fun t => t.2 = q
  have hi : Set.InjOn Prod.fst (↑S : Set ((R3 × R3) × (R3 × R3))) := by
    intro x hx y hy h
    exact Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  change S.card ≤ _
  rw [← card_image_of_injOn hi]
  have H (p : R3 × R3) (hp : p ∈ S.image Prod.fst) :
      p ∈ T ∧ R ∣ p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨ht',he⟩ := mem_filter.mp ht
    obtain ⟨ht'',hv⟩ := mem_filter.mp ht'
    exact ⟨(mem_product.mp ht'').1,he ▸ hv⟩
  have hu : Supported A F B G d m n (S.image Prod.fst) :=
    ⟨fun p hp => hT.box p (H p hp).1,fun p hp => hT.nz p (H p hp).1,
     fun p hp => hT.div p (H p hp).1⟩
  refine card_points hu hR (fun p hp => hc _ (H p hp).1) hn hK ?_
  intro x hx y hy he
  have hd := dvd_sub (H y hy).2 (H x hx).2
  apply (hc q hq).symm.dvd_of_dvd_mul_left
  convert hd using 1
  rw [he]
  ring

end Chowla05.Sparse

/- SparseFiber -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d K N : ℕ} {A F B G D M w z a b R c u v : R3}
  {T : Finset (R3 × R3)}

theorem card_fixed_nonzero
    (hT : ∀ p ∈ T, p.1 ∈ basisBox m ∧ Hits A F B G D M p.1 d ∧
      p.2 ∣ u+v*p.1 ∧ u+v*p.1 ≠ 0)
    (hu : u.natDegree ≤ N) (hv : v.natDegree+m ≤ N) (hK : DivCap N K) :
    T.card ≤ 3^(m-d) * K := by
  let S := T.image Prod.fst
  have hS (w : R3) (hw : w ∈ S) : w ∈ basisBox m ∧ Hits A F B G D M w d ∧ u+v*w ≠ 0 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨h₁,h₂,_,h₃⟩ := hT p hp
    exact ⟨h₁,h₂,h₃⟩
  have hs : S.card ≤ 3^(m-d) := by
    simpa only [natDegree_one, add_zero] using card_hits (R := (1:R3)) one_ne_zero
      (fun w hw => (hS w hw).1) (fun _ _ _ _ => one_dvd _)
      (fun w hw => ⟨(hS w hw).2.1,isCoprime_one_right⟩)
  refine le_trans (card_via T S Prod.fst K (fun p hp => mem_image_of_mem _ hp) ?_)
    (Nat.mul_le_mul_right _ hs)
  intro w hw
  obtain ⟨h₁,_,h₂⟩ := hS w hw
  have h₃ : (u+v*w).natDegree ≤ N := (natDegree_add_le _ _).trans
    (max_le hu (natDegree_mul_le.trans (by have := box_bound h₁; omega)))
  refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) (hK _ h₂ h₃ (N+1))
  · intro p hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    exact shortDivs_mem h₂ h₃ (he ▸ (hT p hp').2.2.1)
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

theorem card_fixed_zero
    (hT : ∀ p ∈ T, p.2 ∈ basisBox n ∧ Hits A F B G D M p.1 d ∧
      D*M ∣ p.2 ∧ u+v*p.1 = 0)
    (hne : v ≠ 0 ∨ u ≠ 0) : T.card ≤ 3^(n-d) := by
  rcases T.eq_empty_or_nonempty with he|⟨p,hp⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  obtain ⟨_,hh,_,hz⟩ := hT p hp
  have hv : v ≠ 0 := by
    intro he
    simp [he] at hz
    exact hne.elim (fun h => h he) (fun h => h hz)
  rw [← hh.deg]
  refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) (countFiber hh.nz n 0)
  · intro q hq
    obtain ⟨hm,_,hd,_⟩ := hT q hq
    exact mem_filter.mpr ⟨hm,by rwa [sub_zero]⟩
  · intro x hx y hy he
    exact Prod.ext (mul_left_cancel₀ hv (add_left_cancel
      ((hT x hx).2.2.2.trans (hT y hy).2.2.2.symm))) he

theorem card_fixed
    (hT : ∀ p ∈ T, p.1 ∈ basisBox m ∧ p.2 ∈ basisBox n ∧ Hits A F B G D M p.1 d ∧
      D*M ∣ p.2 ∧ p.2 ∣ u+v*p.1)
    (hne : v ≠ 0 ∨ u ≠ 0)
    (hu : u.natDegree ≤ N) (hv : v.natDegree+m ≤ N) (hK : DivCap N K) :
    T.card ≤ 3^(n-d) + 3^(m-d)*K := by
  rw [← card_filter_add_card_filter_not (s := T) (fun p => u+v*p.1 = 0)]
  refine Nat.add_le_add
    (card_fixed_zero (A := A) (F := F) (B := B) (G := G) (D := D) (M := M) ?_ hne)
    (card_fixed_nonzero (A := A) (F := F) (B := B) (G := G) (D := D) (M := M)
      ?_ hu hv hK)
  · intro p hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨_,hb,hh,hd,_⟩ := hT p hp'
    exact ⟨hb,hh,hd,he⟩
  · intro p hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨hw,_,hh,_,hd⟩ := hT p hp'
    exact ⟨hw,hh,hd,he⟩

theorem card_eliminated (hT : Supported A F B G d m n T)
    (hdiv : ∀ p ∈ T, p.2 ∣ u+v*p.1)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0) (hne : v ≠ 0 ∨ u ≠ 0)
    (h₃ : (elimPoly A F v u).natDegree ≤ N) (h₄ : (elimPoly B G v u).natDegree ≤ N)
    (hu : u.natDegree ≤ N) (hv : v.natDegree+m ≤ N) (hK : DivCap N K) :
    T.card ≤ K^2 * (3^(n-d) + 3^(m-d)*K) := by
  let U := shortDivs (N+1) (elimPoly A F v u)
  let V := shortDivs (N+1) (elimPoly B G v u)
  have hu' := elimPoly_ne h₁ hne
  have hv' := elimPoly_ne h₂ hne
  have hU : (U ×ˢ V).card ≤ K^2 := by
    rw [card_product,sq]
    exact Nat.mul_le_mul (hK _ hu' h₃ _) (hK _ hv' h₄ _)
  refine le_trans (card_cover T (U ×ˢ V)
    (fun p t => Hits A F B G t.1 t.2 p.1 d ∧ t.1*t.2 ∣ p.2) _ ?_ ?_)
    (Nat.mul_le_mul_right _ hU)
  · intro p hp
    obtain ⟨D,M,hh,h₅⟩ := hT.div p hp
    have h₆ := h₅.trans (hdiv p hp)
    exact ⟨(D,M),mem_product.mpr
      ⟨shortDivs_mem hu' h₃ (hh.left.elim ((dvd_mul_right D M).trans h₆)),
        shortDivs_mem hv' h₄ (hh.right.elim ((dvd_mul_left M D).trans h₆))⟩,hh,h₅⟩
  · intro t _
    refine card_fixed (A := A) (F := F) (B := B) (G := G)
      (D := t.1) (M := t.2) ?_ hne hu hv hK
    intro p hp
    obtain ⟨hp',hh,hd⟩ := mem_filter.mp hp
    exact ⟨(hT.box p hp').1,(hT.box p hp').2,hh,hd,hdiv p hp'⟩

end Chowla05.Sparse

/- SparseLarge -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d K N : ℕ} {A F B G D M w z a b R c u v : R3}
  {T : Finset (R3 × R3)}

noncomputable def code (x : (R3 × R3) × (R3 × R3)) : R3 × R3 :=
  (x.2.2-x.1.2,x.1.2*x.2.1-x.2.2*x.1.1)

noncomputable def reps (R c : R3) (m n : ℕ) :=
  (basisBox n ×ˢ basisBox (m+n)).filter fun x => R ∣ x.2-x.1*c

theorem reps_card (hR : R ≠ 0) (c : R3) (m n : ℕ) :
    (reps R c m n).card ≤ 3^n * 3^(m+n-R.natDegree) := by
  rw [← basisBox_card n]
  refine card_via _ _ Prod.fst _
    (fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1) ?_
  intro v _
  refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) (countFiber hR (m+n) (v*c))
  · intro p hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp'
    exact mem_filter.mpr ⟨(mem_product.mp hm).2,he ▸ hd⟩
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

theorem box_sub (hw : w ∈ basisBox m) (hz : z ∈ basisBox m) :
    w-z ∈ basisBox m :=
  (basisBox_mem _ _).mpr (mem_degreeLT.mp ((V3 m).sub_mem
    (mem_degreeLT.mpr ((basisBox_mem _ _).mp hw))
    (mem_degreeLT.mpr ((basisBox_mem _ _).mp hz))))

theorem box_mul (hw : w ∈ basisBox m) (ha : a ∈ basisBox n) :
    a*w ∈ basisBox (m+n) := by
  apply (basisBox_mem _ _).mpr
  by_cases he : a*w = 0
  · simp [he]
  have h₁ := (natDegree_lt_iff_degree_lt (left_ne_zero_of_mul he)).mpr
    ((basisBox_mem _ _).mp ha)
  have h₂ := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul he)).mpr
    ((basisBox_mem _ _).mp hw)
  exact (natDegree_lt_iff_degree_lt he).mp (natDegree_mul_le.trans_lt (by omega))

theorem code_mem (hT : Supported A F B G d m n T)
    (x : (R3 × R3) × (R3 × R3)) (hx : x ∈ shortCollisions R c T) :
    code x ∈ reps R c m n := by
  obtain ⟨hp,hd⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  obtain ⟨hw,ha⟩ := hT.box _ h₁
  obtain ⟨hz,hb⟩ := hT.box _ h₂
  refine mem_filter.mpr ⟨mem_product.mpr ⟨box_sub hb ha,
    box_sub (box_mul hz ha) (box_mul hw hb)⟩,?_⟩
  convert hd using 1
  simp only [code]
  ring

theorem elimPoly_degree (ha : A.natDegree+3*(m+n) ≤ N)
    (hf : F.natDegree+3*n ≤ N) (hv : v ∈ basisBox n) (hu : u ∈ basisBox (m+n)) :
    (elimPoly A F v u).natDegree ≤ N := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
    (natDegree_mul_le.trans ?_))
  · exact (Nat.add_le_add_left (natDegree_pow_le.trans
      (Nat.mul_le_mul_left 3 (box_bound hv))) _).trans hf
  · exact (Nat.add_le_add_left (natDegree_pow_le.trans
      (Nat.mul_le_mul_left 3 (box_bound hu))) _).trans ha

theorem recover {p q q' : R3 × R3} (hp : p.2 ≠ 0)
    (h : code (p,q) = code (p,q')) : q = q' := by
  simp only [code,Prod.mk.injEq] at h
  have he := sub_left_inj.mp h.1
  rw [he] at h
  exact Prod.ext (mul_left_cancel₀ hp (sub_left_inj.mp h.2)) he

theorem code_ne {p q : R3 × R3} (hp : p.2 ≠ 0) (h : p ≠ q) :
    (code (p,q)).1 ≠ 0 ∨ (code (p,q)).2 ≠ 0 := by
  by_contra! hn
  apply h
  apply recover (p := p) hp
  have h₀ : code (p,q) = ((0:R3), (0:R3)) := Prod.ext hn.1 hn.2
  rw [h₀]
  simp [code]

/-- Control a complete fiber of the multiplier difference and cross product.
    In particular this includes equal multipliers and equal base points. -/
theorem code_fiber (hT : Supported A F B G d m n T)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (ha : A.natDegree+3*(m+n) ≤ N) (hf : F.natDegree+3*n ≤ N)
    (hb : B.natDegree+3*(m+n) ≤ N) (hg : G.natDegree+3*n ≤ N)
    (hK : DivCap N K) (i : R3 × R3) (hi : i ∈ reps R c m n)
    (S : Finset ((R3 × R3) × (R3 × R3)))
    (hS : ∀ x ∈ S, x.1 ∈ T ∧ x.1 ≠ x.2 ∧ code x = i) :
    S.card ≤ K^2 * (3^(n-d)+3^(m-d)*K) := by
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  obtain ⟨ht,hn,he⟩ := hS x hx
  have hne : i.1 ≠ 0 ∨ i.2 ≠ 0 := he ▸ code_ne (hT.nz _ ht) hn
  have hinj : Set.InjOn Prod.fst (↑S : Set ((R3 × R3) × (R3 × R3))) := by
    rintro ⟨p,q⟩ hp ⟨p',q'⟩ hp' h
    change p = p' at h
    subst p'
    exact Prod.ext rfl (recover (hT.nz _ (hS _ hp).1)
      ((hS _ hp).2.2.trans (hS _ hp').2.2.symm))
  have hsub : S.image Prod.fst ⊆ T := by
    intro p hp
    obtain ⟨x',hx',rfl⟩ := mem_image.mp hp
    exact (hS _ hx').1
  have hT' : Supported A F B G d m n (S.image Prod.fst) :=
    ⟨fun p hp => hT.box p (hsub hp),fun p hp => hT.nz p (hsub hp),
     fun p hp => hT.div p (hsub hp)⟩
  obtain ⟨hv,hu⟩ := mem_product.mp (mem_filter.mp hi).1
  rw [← card_image_of_injOn hinj]
  refine card_eliminated hT' ?_ h₁ h₂ hne (elimPoly_degree ha hf hv hu)
    (elimPoly_degree hb hg hv hu) ((box_bound hu).trans (by omega))
    (by have := box_bound hv; omega) hK
  intro p hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  rw [← (hS _ hy).2.2]
  exact ⟨y.2.1-y.1.1,by simp only [code]; ring⟩

/-- Sparse collision bound, useful even before the degree of R reaches m+n.
    The case R = 1 is included. -/
theorem collision_large (hT : Supported A F B G d m n T)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (ha : A.natDegree+3*(m+n) ≤ N) (hf : F.natDegree+3*n ≤ N)
    (hb : B.natDegree+3*(m+n) ≤ N) (hg : G.natDegree+3*n ≤ N)
    (hK : DivCap N K) (hR : R ≠ 0) (c : R3) :
    (shortCollisions R c T).card ≤ T.card +
      3^n * 3^(m+n-R.natDegree) * (K^2 * (3^(n-d)+3^(m-d)*K)) := by
  rw [← card_filter_add_card_filter_not (s := shortCollisions R c T)
    (fun x => x.1 = x.2)]
  refine Nat.add_le_add (card_le_card_of_injOn Prod.fst ?_ ?_) ?_
  · exact fun x hx => (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  · intro x hx y hy h
    exact Prod.ext h (((mem_filter.mp hx).2.symm.trans h).trans (mem_filter.mp hy).2)
  · refine le_trans (card_via _ (reps R c m n) code _
      (fun x hx => code_mem hT x (mem_filter.mp hx).1) ?_)
      (Nat.mul_le_mul_right _ (reps_card hR c m n))
    intro i hi
    refine code_fiber hT h₁ h₂ ha hf hb hg hK i hi _ ?_
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    obtain ⟨hx'',hn⟩ := mem_filter.mp hx'
    exact ⟨(mem_product.mp (mem_filter.mp hx'').1).1,hn,he⟩

end Chowla05.Sparse

/- SparseBudget -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d K N L W₀ : ℕ} {A F B G R : R3} {T : Finset (R3 × R3)}

/-- h = n + (m-d) is the natural logarithmic mass, where n is the
    length of the total multiplier and d the total moving divisor degree. -/
def level (m n d : ℕ) := n + (m-d)

def cost (K : ℕ) := K^4 + K^2*(2+K)

theorem small_budget (hd : d ≤ m) (hl : W₀ ≤ L) (hs : L ≤ m-d) :
    3^n * (K^2 * 3^(m-d)) * (3^n * (K^2 * 3^(m-(d+L)))) * 3^((L+1)/2+W₀/4) ≤
      cost K * 3^(2*level m n d) := by
  calc
    _ = K^4 * 3^(n+(m-d)+n+(m-(d+L))+((L+1)/2+W₀/4)) := by
      simp only [pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right (by decide) (by unfold level; omega))

theorem large_budget (hn : n ≤ m) (hd : d ≤ n) (hs : 3*d+W₀ ≤ m)
    (hl : m-d ≤ L) (hu : L+W₀ ≤ 2*level m n d) :
    (3^n * (K^2 * 3^(m-d)) + 3^n*3^(m+n-L)*(K^2*(3^(n-d)+3^(m-d)*K))) *
      3^((L+1)/2+W₀/4) ≤ cost K * 3^(2*level m n d) := by
  have h₁ : 3^(n-d) ≤ (3:ℕ)^(m-d) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (3^n * (K^2 * 3^(m-d)) + 3^n*3^(m+n-L)*(K^2*(3^(m-d)+3^(m-d)*K))) *
      3^((L+1)/2+W₀/4) := by gcongr
    _ ≤ (3^n * (K^2 * 3^(m-d))*3^(m+n-L) + 3^n*3^(m+n-L)*(K^2*(3^(m-d)+3^(m-d)*K))) *
      3^((L+1)/2+W₀/4) := by
      apply Nat.mul_le_mul_right
      apply Nat.add_le_add_right
      exact Nat.le_mul_of_pos_right _ (by positivity)
    _ = K^2*(2+K)*3^(level m n d+(m+n-L)+((L+1)/2+W₀/4)) := by
      unfold level
      simp only [pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (by decide) (by unfold level at *; omega))

theorem collisions (hT : Supported A F B G d m n T)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (ha : A.natDegree+3*(m+n) ≤ N) (hf : F.natDegree+3*n ≤ N)
    (hb : B.natDegree+3*(m+n) ≤ N) (hg : G.natDegree+3*n ≤ N)
    (hK : DivCap N K) (hR : R ≠ 0) (hc : ∀ p ∈ T, IsCoprime p.2 R)
    (hn : n ≤ m) (hd : d ≤ n) (hs : 3*d+W₀ ≤ m)
    (hl : W₀ ≤ R.natDegree) (hu : R.natDegree+W₀ ≤ 2*level m n d) (c : R3) :
    (shortCollisions R c T).card * 3^((R.natDegree+1)/2+W₀/4) ≤
      cost K * 3^(2*level m n d) := by
  have ht := hT.card (by omega : n ≤ N) hK
  rcases le_total R.natDegree (m-d) with h|h
  · exact (Nat.mul_le_mul_right _ ((collision_small hT hR hc (by omega) hK c).trans
      (Nat.mul_le_mul_right _ ht))).trans (small_budget (by omega) hl h)
  · exact (Nat.mul_le_mul_right _ ((collision_large hT h₁ h₂ ha hf hb hg hK hR c).trans
      (Nat.add_le_add_right ht _))).trans (large_budget hn hd hs h hu)

end Chowla05.Sparse

/- SparseMoment -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d K N L W₀ r : ℕ} {A F B G R : R3} {T : Finset (R3 × R3)}

noncomputable def mass (K h : ℕ) := ((K:ℝ)+1)^2 * 3^h

theorem mass_pos (K h : ℕ) : 0 < mass K h := by unfold mass; positivity

theorem mass_bound (hT : Supported A F B G d m n T)
    (hn : n ≤ N) (hK : DivCap N K) : (T.card:ℝ) ≤ mass K (level m n d) := by
  have ht : (T.card:ℝ) ≤ 3^n * ((K:ℝ)^2 * 3^(m-d)) := by
    exact_mod_cast hT.card hn hK
  unfold mass level
  rw [pow_add,mul_left_comm]
  exact ht.trans (by gcongr; linarith)

theorem cost_le (K : ℕ) : (cost K:ℝ) ≤ ((K:ℝ)+1)^4 := by
  unfold cost
  push_cast
  nlinarith [show 0 ≤ (K:ℝ)^3 by positivity]

theorem moment_cost {H : ℕ} {C M : ℝ} (_hr : 0 < r)
    (hC : 0 ≤ C) (hc : C * 3^((L+1)/2+W₀/4) ≤ (cost K:ℝ) * 3^(2*H))
    (hm : M ≤ 3^(W₀/8)) :
    ((3:ℝ)^(W₀/(16*r)))^(2*r) * (C / mass K H * (M * Real.sqrt (3^L))) ≤
      mass K H := by
  have hz : ((3:ℝ)^(W₀/(16*r)))^(2*r) ≤ 3^(W₀/8) := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    rw [Nat.mul_assoc, show 2*r*8 = 16*r by ring]
    exact Nat.div_mul_le_self _ _
  have hz' : ((3:ℝ)^(W₀/(16*r)))^(2*r)*M ≤ 3^(W₀/4) := by
    calc
      _ ≤ ((3:ℝ)^(W₀/(16*r)))^(2*r)*3^(W₀/8) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ 3^(W₀/8)*3^(W₀/8) := mul_le_mul_of_nonneg_right hz (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp := mass_pos K H
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hp]
  calc
    _ = ((3:ℝ)^(W₀/(16*r)))^(2*r)*M * (C*Real.sqrt (3^L)) := by ring
    _ ≤ 3^(W₀/4) * (C * 3^((L+1)/2)) :=
      mul_le_mul hz' (mul_le_mul_of_nonneg_left (shortSqrt (by omega)) hC)
        (by positivity) (by positivity)
    _ = C * 3^((L+1)/2+W₀/4) := by rw [pow_add]; ring
    _ ≤ _ := hc.trans ((mul_le_mul_of_nonneg_right (cost_le K) (by positivity)).trans_eq
      (by unfold mass; rw [mul_comm 2 H, pow_mul]; ring))

theorem normalize_sparse {X U ρ E C M : ℝ}
    (hX : 0 ≤ X) (hx : X ≤ mass K N) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hr : 0 < r) (hc : C * 3^((L+1)/2+W₀/4) ≤ (cost K:ℝ) * 3^(2*N))
    (hm : M ≤ 3^(W₀/8)) (he : ρ*3^(W₀/(8*r)) ≤ E)
    (h : (max 0 (U-ρ*X))^(2*r) ≤ X^(2*r-2)*C*(M*Real.sqrt (3^L))) :
    U*3^(W₀/(16*r)) ≤ (E+1)*mass K N := by
  have hp := mass_pos K N
  refine diffNormalize hp (by positivity) hρ hC (by positivity) hX hx
    (by omega) (div_nonneg hC hp.le) ?_ (moment_cost hr hC hc hm) ?_ h
  · exact (mul_div_cancel₀ C hp.ne').symm.le
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (Nat.div_le_div_left (by omega : 8*r ≤ 16*r) (by omega))) hρ).trans he

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {t : ℕ} [Fintype (V3 t)] (S : Finset R3)
  [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

/-- Apply the Task02 shifted complete moment to a sparse set of multiplier
    pairs. n is the multiplier box length and d is the sum of moving degrees. -/
theorem inner_bound (hT : Supported A F B G d m n T)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (ha : A.natDegree+3*(m+n) ≤ N) (hf : F.natDegree+3*n ≤ N)
    (hb : B.natDegree+3*(m+n) ≤ N) (hg : G.natDegree+3*n ≤ N)
    (hK : DivCap N K) (hu' : ∀ z ∈ T, ∀ P ∈ S, ¬P ∣ z.2)
    (hn : n ≤ m) (hd : d ≤ n) (hs : 3*d+W₀ ≤ m)
    (hl : W₀ ≤ (∏ P ∈ S,P).natDegree)
    (hu : (∏ P ∈ S,P).natDegree+W₀ ≤ 2*level m n d)
    (Q : J → R3) (hQ : ∀ j, (Q j).natDegree+W₀ ≤ t)
    (g : J → R3 → ℂ) (hG : ∀ j x, ‖g j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → g j x = g j y)
    (χ : (R3 × R3) → AddChar (V3 t) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W₀ ≤ t) (hWP : ∀ P ∈ S, W₀ ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W₀)
    (hc : (S.card:ℝ)*((r:ℝ)*3^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card ≤
      3^(W₀/8)) :
    (∑ z ∈ T, diffInner S t c g χ z) * 3^(W₀/(16*r)/2^Fintype.card J) ≤
      (S.card*4^Fintype.card J+1:ℝ) * mass K (level m n d) := by
  let _ := boxFintype W₀
  have hup : (∏ P ∈ S,P).natDegree ≤ 2*r*W₀ := by
    rw [mul_assoc]
    unfold level at hu
    omega
  have hcop (p : R3 × R3) (hp' : p ∈ T) : IsCoprime p.2 (∏ P ∈ S,P) :=
    (IsCoprime.prod_left fun P hP => (hS P hP).2.coprime_iff_not_dvd.mpr
      (hu' p hp' P hP)).symm
  have hR : (∏ P ∈ S,P) ≠ 0 := prod_ne_zero_iff.mpr fun P hP => (hS P hP).1.ne_zero
  have h := diffPhysical S T Q hQ g hG hp χ c r hr hS hu' hWt hWP hup
  have hE := diffBad_ratio S Q (fun P hP => (hS P hP).2) hq hWP r
  have ht := mass_bound hT (by omega : n ≤ N) hK
  refine diffRoot T (diffInner S t c g χ) (fun _ _ => norm_nonneg _) (by positivity)
    (le_add_of_nonneg_left (by positivity)) ht ?_
  refine normalize_sparse (by positivity) ht (by positivity) (by positivity)
    (by positivity) hr ?_ hc hE h
  exact_mod_cast collisions hT h₁ h₂ ha hf hb hg hK hR hcop hn hd hs hl hu c

end Chowla05.Sparse

/- SparseShift -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical

structure Family (A B : R3) (d : ℕ) (P : Finset (R3 × R3)) : Prop where
  valid : ∀ z ∈ P, Squarefree z.1 ∧ Squarefree z.2 ∧ IsCoprime z.1 z.2 ∧
    IsCoprime z.1 A ∧ IsCoprime z.2 B ∧ (z.1*z.2).natDegree=d

noncomputable def weight (A F B G : R3) (P : Finset (R3 × R3))
    (L : R3 × R3 → ℂ) (w : R3) : ℂ :=
  ∑ z ∈ P.filter (fun z => z.1 ∣ F+A*w^3 ∧ z.2 ∣ G+B*w^3), L z

variable {m n d t K N W₀ : ℕ} {A F B G D M a w b : R3}
  {P : Finset (R3 × R3)} {S I : Finset R3}

theorem Family.nz (h : Family A B d P) {z : R3 × R3} (hz : z ∈ P) : z.1*z.2 ≠ 0 :=
  mul_ne_zero (h.valid z hz).1.ne_zero (h.valid z hz).2.1.ne_zero

theorem Family.hits (h : Family A B d P) {z : R3 × R3} (hz : z ∈ P)
    (hw : z.1 ∣ F+A*w^3 ∧ z.2 ∣ G+B*w^3) : Hits A F B G z.1 z.2 w d :=
  let ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.valid z hz
  ⟨⟨h₁,h₄,hw.1⟩,⟨h₂,h₅,hw.2⟩,h₃,h₆⟩

theorem dvd_shift (h : D ∣ a) : D ∣ F + A*(w+a)^3 ↔ D ∣ F + A*w^3 := by
  rw [show (w+a)^3 = w^3+a^3 from map_add (frobenius R3 3) w a, mul_add, ← add_assoc]
  have h' := (dvd_pow h (by decide : 3 ≠ 0)).mul_left A
  exact dvd_add_left h'

noncomputable def mult (n : ℕ) (z : R3 × R3) (b : R3) : V3 n :=
  if h : z.1*z.2*b ∈ V3 n then ⟨_,h⟩ else 0

theorem mult_val {z : R3 × R3} (hd : (z.1*z.2).natDegree = d)
    (hb : b ∈ basisBox (n-d)) : (mult n z b).val = z.1*z.2*b := by
  have hh : z.1*z.2*b ∈ V3 n := by
    apply mem_degreeLT.mpr
    by_cases h : z.1*z.2*b = 0
    · simp [h]
    have ht := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul h)).mpr
      ((basisBox_mem _ _).mp hb)
    exact (natDegree_lt_iff_degree_lt h).mp (natDegree_mul_le.trans_lt (by omega))
  rw [mult,dite_eq_left hh]

/-- A single unit-multiplier set for all moving pairs. -/
noncomputable def good (k : ℕ) (S : Finset R3) :=
  (basisBox k).filter fun b => ∀ p ∈ S, ¬p ∣ b

theorem good_size (hS : ∀ p ∈ S, p ≠ 0 ∧ W₀ ≤ p.natDegree) (hw : W₀ ≤ n)
    (hs : 2*S.card ≤ 3^W₀) : 3^n ≤ 2*(good n S).card := by
  let U := (basisBox n).filter fun b => ¬∀ p ∈ S, ¬p ∣ b
  have hb : U.card ≤ S.card * 3^(n-W₀) := by
    refine card_cover U S (fun b p => p ∣ b) _ ?_ ?_
    · intro b hb
      have h := (mem_filter.mp hb).2
      push Not at h
      exact h
    · intro p hp
      obtain ⟨h₁,h₂⟩ := hS p hp
      refine le_trans (card_le_card ?_) ((countFiber h₁ n 0).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
      intro b hb
      obtain ⟨hb',hd⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb').1,by rwa [sub_zero]⟩
  have hh : 2*U.card ≤ 3^n := by
    refine (Nat.mul_le_mul_left 2 hb).trans ?_
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ hs).trans_eq
      (by rw [← pow_add,Nat.add_sub_of_le hw])
  have he : (good n S).card+U.card = 3^n :=
    (card_filter_add_card_filter_not (s := basisBox n) (fun b => ∀ p ∈ S, ¬p ∣ b)).trans (basisBox_card n)
  omega

variable [Fintype (V3 m)]

noncomputable def labels (m : ℕ) [Fintype (V3 m)] (A F B G : R3)
    (P : Finset (R3 × R3)) (I : Finset R3) :=
  (P ×ˢ ((univ : Finset (V3 m)) ×ˢ I)).filter fun s =>
    s.1.1 ∣ F+A*s.2.1.val^3 ∧ s.1.2 ∣ G+B*s.2.1.val^3

noncomputable def project (s : (R3 × R3) × V3 m × R3) : R3 × R3 :=
  (s.2.1.val,s.1.1*s.1.2*s.2.2)

theorem weighted_labels (L : R3 × R3 → ℂ) (f : V3 m → ℂ)
    (P : Finset (R3 × R3)) (I : Finset R3) :
    ∑ s ∈ labels m A F B G P I, L s.1 * f s.2.1 =
      I.card * ∑ w : V3 m, weight A F B G P L w.val * f w := by
  rw [labels,sum_filter,sum_product]
  simp only [sum_product, sum_const, nsmul_eq_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [weight, sum_filter, sum_mul, mul_sum]
  exact sum_congr rfl fun z _ => by split <;> simp

theorem label_translate (hP : Family A B d P)
    (hb : ∀ b ∈ I, b ∈ basisBox (m-t-d)) (L : R3 × R3 → ℂ)
    (f : V3 m → ℂ) (a : V3 t) :
    ∑ s ∈ labels m A F B G P I,
      L s.1 * f (s.2.1 + shortMul m t a (mult (m-t) s.1 s.2.2)) =
      I.card * ∑ w : V3 m, weight A F B G P L w.val * f w := by
  rw [← weighted_labels,labels,sum_filter,sum_filter,sum_product,sum_product]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_product,sum_product,sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b hb' => ?_
  let y := shortMul m t a (mult (m-t) z b)
  have hv : y.val = a.val*(z.1*z.2*b) := by
    exact congrArg (a.val * ·) (mult_val (hP.valid z hz).2.2.2.2.2 (hb b hb'))
  have hd : z.1*z.2 ∣ y.val := by rw [hv]; exact (dvd_mul_right _ _).mul_left _
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ (fun w => ?_)
  simp only [Equiv.coe_addRight,Submodule.coe_add,dvd_shift ((dvd_mul_right _ _).trans hd),
    dvd_shift ((dvd_mul_left _ _).trans hd)]
  rfl

end Chowla05.Sparse

/- SparseLabels -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d t K N W₀ : ℕ} {A F B G D M a w b : R3}
  {P : Finset (R3 × R3)} {S I : Finset R3} [Fintype (V3 m)]

noncomputable def points (m : ℕ) [Fintype (V3 m)] (A F B G : R3)
    (P : Finset (R3 × R3)) (I : Finset R3) :=
  (labels m A F B G P I).image project

theorem Family.support (hP : Family A B d P) (hS : S.Nonempty) :
    Supported A F B G d m n (points m A F B G P (good (n-d) S)) := by
  constructor
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,_⟩ := mem_filter.mp hs
    obtain ⟨hz,hw⟩ := mem_product.mp ht
    have hb := (mem_filter.mp (mem_product.mp hw).2).1
    have h := mult_val (n := n) (hP.valid s.1 hz).2.2.2.2.2 hb
    refine ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp s.2.1.property),?_⟩
    change s.1.1*s.1.2*s.2.2 ∈ basisBox n
    rw [← h]
    exact (basisBox_mem _ _).mpr (mem_degreeLT.mp (mult n s.1 s.2.2).property)
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,_⟩ := mem_filter.mp hs
    obtain ⟨hz,hw⟩ := mem_product.mp ht
    have hb := (mem_filter.mp (mem_product.mp hw).2).2
    obtain ⟨q,hq⟩ := hS
    exact mul_ne_zero (hP.nz hz) fun he => hb q hq (by rw [he]; exact dvd_zero _)
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hd⟩ := mem_filter.mp hs
    exact ⟨s.1.1,s.1.2,hP.hits (mem_product.mp ht).1 hd,dvd_mul_right _ _⟩

theorem Family.primes (hc : ∀ z ∈ P, IsCoprime (z.1*z.2) (∏ p ∈ S,p))
    (_hS : ∀ p ∈ S, Irreducible p) (z : R3 × R3)
    (hz : z ∈ points m A F B G P (good n S)) :
    ∀ p ∈ S, ¬p ∣ z.2 := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
  obtain ⟨ht,_⟩ := mem_filter.mp hs
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  have hb := (mem_filter.mp (mem_product.mp h₂).2).2
  intro p hp hd
  have hcop := (hc _ h₁).symm.of_isCoprime_of_dvd_left (dvd_prod_of_mem (fun x => x) hp)
  exact hb p hp (hcop.dvd_of_dvd_mul_left hd)

theorem label_card {q : R3 × R3} (hq : q.2 ≠ 0) (hn : q.2.natDegree ≤ N) (hk : DivCap N K)
    (P : Finset (R3 × R3)) (I : Finset R3) :
    ((labels m A F B G P I).filter fun s => project s = q).card ≤ K^2 := by
  let U := shortDivs (N+1) q.2
  have hu : U.card ≤ K := hk _ hq hn _
  have hv : (U ×ˢ U).card ≤ K^2 := by rw [card_product,sq]; exact Nat.mul_le_mul hu hu
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) hv
  · intro s hs
    have he : s.1.1*s.1.2*s.2.2 = q.2 := congrArg Prod.snd (mem_filter.mp hs).2
    have hd : s.1.1*s.1.2 ∣ q.2 := ⟨s.2.2,he.symm⟩
    exact mem_product.mpr ⟨shortDivs_mem hq hn ((dvd_mul_right _ _).trans hd),
      shortDivs_mem hq hn ((dvd_mul_left _ _).trans hd)⟩
  · rintro ⟨z,x,b⟩ hs ⟨z',x',b'⟩ ht he
    change z = z' at he
    subst z'
    have heq := (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
    have hnz : z.1*z.2*b ≠ 0 := by
      have h : z.1*z.2*b = q.2 := congrArg Prod.snd (mem_filter.mp hs).2
      exact ne_of_eq_of_ne h hq
    simp only [project,Prod.mk.injEq] at heq
    exact Prod.ext rfl (Prod.ext (Subtype.ext heq.1)
      (mul_left_cancel₀ (left_ne_zero_of_mul hnz) heq.2))

theorem sum_project (hP : Family A B d P) (hS : S.Nonempty) (hn : n ≤ N)
    (hk : DivCap N K) (f : R3 × R3 → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ s ∈ labels m A F B G P (good (n-d) S), f (project s) ≤
      (K:ℝ)^2 * ∑ q ∈ points m A F B G P (good (n-d) S), f q := by
  have ht := hP.support (m := m) (n := n) (F := F) (G := G) hS
  have hm : ∀ s ∈ labels m A F B G P (good (n-d) S),
      project s ∈ points m A F B G P (good (n-d) S) := fun _ hs => mem_image_of_mem _ hs
  rw [← sum_fiberwise_of_maps_to' hm f,mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf q)
  exact_mod_cast label_card (m := m) (A := A) (F := F) (B := B) (G := G) (ht.nz q hq)
    ((box_bound (ht.box q hq).2).trans hn) hk P (good (n-d) S)

end Chowla05.Sparse

/- SparseOuter -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d t K N W₀ : ℕ} {A F B G D M a w b : R3}
  {P : Finset (R3 × R3)} {S I : Finset R3} [Fintype (V3 m)] [Fintype (V3 t)]

theorem translate_norm (hP : Family A B d P)
    (hb : ∀ b ∈ I, b ∈ basisBox (m-t-d)) (L : R3 × R3 → ℂ)
    (hL : ∀ z ∈ P, ‖L z‖ ≤ 1) (f : V3 m → ℂ)
    (U : R3 × R3 → ℝ)
    (hu : ∀ s ∈ labels m A F B G P I,
      ‖∑ a : V3 t, f (s.2.1 + shortMul m t a (mult (m-t) s.1 s.2.2))‖ =
        (3:ℝ)^t * U (project s)) :
    (I.card:ℝ) * ‖∑ w : V3 m, weight A F B G P L w.val * f w‖ ≤
      ∑ s ∈ labels m A F B G P I, U (project s) := by
  let T := labels m A F B G P I
  have he : ∑ s ∈ T, L s.1 * (∑ a : V3 t, f (s.2.1 + shortMul m t a (mult (m-t) s.1 s.2.2))) =
      (3:ℂ)^t * (I.card * ∑ w : V3 m, weight A F B G P L w.val * f w) := by
    simp only [mul_sum]
    rw [sum_comm]
    have hx : ∀ a : V3 t, ∑ s ∈ T, L s.1 * f (s.2.1 + shortMul m t a (mult (m-t) s.1 s.2.2)) =
        I.card * ∑ w : V3 m, weight A F B G P L w.val * f w :=
      label_translate hP hb L f
    simp only [hx, sum_const, card_univ, degreeLT_card_three,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat,mul_sum]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 3^t by positivity)).mp
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_mul,norm_pow,Complex.norm_ofNat,norm_mul,Complex.norm_natCast] at hn
  rw [← hn,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  rw [norm_mul,← hu s hs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hL s.1 (mem_product.mp (mem_filter.mp hs).1).1)

variable {J : Type} [Fintype J]
  [∀ p : S, Fact (Irreducible p.val)] [∀ p : S, Fintype (AdjoinRoot p.val)]
  [∀ p : S, DecidableEq (AdjoinRoot p.val)]

theorem translated (hP : Family A B d P) (hS : ∀ p ∈ S, Irreducible p) (hne : S.Nonempty)
    (hc : ∀ z ∈ P, IsCoprime (z.1*z.2) (∏ p ∈ S,p)) (hn : m-t ≤ N)
    (hk : DivCap N K) (L : R3 × R3 → ℂ) (hL : ∀ z ∈ P, ‖L z‖ ≤ 1)
    (g : J → R3 → ℂ) (χ : AddChar (V3 m) ℂ) (c : R3) :
    ((good (m-t-d) S).card:ℝ) * ‖∑ w : V3 m, weight A F B G P L w.val *
      diffWeighted S c g χ w‖ ≤
      (K:ℝ)^2 * ∑ q ∈ points m A F B G P (good (m-t-d) S),
        diffInner S t c g (diffTwist t χ) q := by
  refine le_trans (translate_norm (t := t) hP (fun _ hb => (mem_filter.mp hb).1) L hL
    (diffWeighted S c g χ) _ ?_)
    (sum_project hP hne hn hk (diffInner S t c g (diffTwist t χ)) (fun _ => norm_nonneg _))
  intro s hs
  have hp := Family.primes hc hS _ (show project s ∈ points m A F B G P (good (m-t-d) S)
    from mem_image_of_mem _ hs)
  obtain ⟨hz,hw⟩ := mem_product.mp (mem_filter.mp hs).1
  have hb := (mem_filter.mp (mem_product.mp hw).2).1
  have he := mult_val (n := m-t) (hP.valid s.1 hz).2.2.2.2.2 hb
  refine (diffWeighted_shift S c g χ s.2.1 (mult (m-t) s.1 s.2.2) ?_).trans ?_
  · rwa [he]
  · rw [he]; rfl

end Chowla05.Sparse

/- SparseBound -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d t K N W₀ r : ℕ} {A F B G : R3} {P : Finset (R3 × R3)}
  {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  (S : Finset R3) [∀ p : S, Fact (Irreducible p.val)]
  [∀ p : S, Fintype (AdjoinRoot p.val)] [∀ p : S, DecidableEq (AdjoinRoot p.val)]
  [Fintype (V3 m)]

omit [Fintype (V3 m)] in
theorem outer_cost {C D V Y Z : ℝ} (hd : d ≤ n) (hn : n ≤ m) (hV : 0 ≤ V) (hZ : 0 ≤ Z)
    (hc : 3^(n-d) ≤ 2*C) (hv : C*V ≤ (K:ℝ)^2 * Y)
    (hy : Y*Z ≤ D * mass K (level m n d)) :
    V*Z ≤ 2*(K:ℝ)^2*D*(K+1)^2*3^m := by
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 3^(n-d) by positivity)).mp
  calc
    _ ≤ 2*C*(V*Z) := mul_le_mul_of_nonneg_right hc (mul_nonneg hV hZ)
    _ = 2*(C*V)*Z := by ring
    _ ≤ 2*((K:ℝ)^2 * Y)*Z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by norm_num)) hZ
    _ = 2*(K:ℝ)^2*(Y*Z) := by ring
    _ ≤ 2*(K:ℝ)^2*(D * mass K (level m n d)) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    _ = _ := by
      unfold mass level
      rw [show n+(m-d) = n-d+m by omega,pow_add]
      ring

theorem shift_bound (hP : Family A B d P)
    (hcop : ∀ z ∈ P, IsCoprime (z.1*z.2) (∏ p ∈ S,p))
    (L : R3 × R3 → ℂ) (hL : ∀ z ∈ P, ‖L z‖ ≤ 1)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (ha : A.natDegree+3*(m+(m-t)) ≤ N) (hf : F.natDegree+3*(m-t) ≤ N)
    (hb : B.natDegree+3*(m+(m-t)) ≤ N) (hg : G.natDegree+3*(m-t) ≤ N)
    (hK : DivCap N K)
    (hd : d+W₀ ≤ m-t) (hs : 3*d+W₀ ≤ m)
    (hl : W₀ ≤ (∏ p ∈ S,p).natDegree)
    (hu : (∏ p ∈ S,p).natDegree+W₀ ≤ 2*level m (m-t) d)
    (Q : J → R3) (hQ : ∀ j, (Q j).natDegree+W₀ ≤ t)
    (g : J → R3 → ℂ) (hG : ∀ j x, ‖g j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → g j x = g j y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) (hne : S.Nonempty)
    (hq : ∀ p ∈ S, ∀ j, IsCoprime p (Q j))
    (hWt : W₀ ≤ t) (hWP : ∀ p ∈ S, W₀ ≤ p.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W₀)
    (hsize : 2*S.card ≤ 3^W₀)
    (hc : (S.card:ℝ)*((r:ℝ)*3^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card ≤
      3^(W₀/8)) :
    ‖∑ w : V3 m, weight A F B G P L w.val * diffWeighted S c g χ w‖ *
        3^(W₀/(16*r)/2^Fintype.card J) ≤
      2*(K:ℝ)^2*(S.card*4^Fintype.card J+1)*(K+1)^2*3^m := by
  let _ := boxFintype t
  have hS' (p) (h : p ∈ S) := (hS p h).2
  have hv := translated (A := A) (F := F) (B := B) (G := G) (t := t) hP hS' hne
    hcop (by omega : m-t ≤ N) hK L hL g χ c
  have hy := inner_bound S (hP.support (m := m) (n := m-t) (F := F) (G := G) hne)
    h₁ h₂ ha hf hb hg hK (Family.primes hcop hS') (by omega) (by omega) hs hl hu
    Q hQ g hG hp (diffTwist t χ) c hS hq hWt hWP hr hm hc
  refine outer_cost (by omega : d ≤ m-t) (by omega) (norm_nonneg _) (by positivity) ?_ hv hy
  exact_mod_cast good_size (fun p hp' => ⟨(hS p hp').1.ne_zero,hWP p hp'⟩)
    (by omega : W₀ ≤ m-t-d) hsize

end Chowla05.Sparse

/- SparseFixed -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d t K N W₀ r j s k : ℕ} {A F B G : R3} {P : Finset (R3 × R3)}

def fixedDen (r j : ℕ) := 16*r*r*2^j

def fixedLimit (r j : ℕ) :=
  divThreshold 12 (8*fixedDen r j) + r*(8*diffLimit r j + 4*r+1)

noncomputable def fixedConstant (r j : ℕ) : ℝ :=
  8*(2*(r:ℝ)*4^j+1)+3^(3*fixedLimit r j + 2)

theorem fixedConstant_pos (r j : ℕ) : 0 < fixedConstant r j := by
  unfold fixedConstant
  positivity

theorem fixedDen_pos (hr : 0 < r) (j : ℕ) : 0 < fixedDen r j := by
  unfold fixedDen
  positivity

theorem Family.card (hP : Family A B d P) : P.card ≤ 3^(2*(d+1)) := by
  have he : P ⊆ basisBox (d+1) ×ˢ basisBox (d+1) := by
    intro z hz
    have hd := (hP.valid z hz).2.2.2.2.2
    rw [natDegree_mul (left_ne_zero_of_mul (hP.nz hz))
      (right_ne_zero_of_mul (hP.nz hz))] at hd
    exact mem_product.mpr ⟨(basisBox_mem _ _).mpr
      (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show z.1.natDegree < d+1 by omega))),
      (basisBox_mem _ _).mpr
      (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show z.2.natDegree < d+1 by omega)))⟩
  exact (card_le_card he).trans_eq (by rw [card_product, basisBox_card, ← pow_add,two_mul])

theorem weight_le {P : Finset (R3 × R3)} (L : R3 × R3 → ℂ) (hL : ∀ z ∈ P, ‖L z‖ ≤ 1)
    (w : R3) : ‖weight A F B G P L w‖ ≤ P.card := by
  unfold weight
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1:ℝ) fun z hz => hL z (mem_filter.mp hz).1).trans ?_
  rw [nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem fixed_small [Fintype (V3 m)] (hP : Family A B d P)
    (L : R3 × R3 → ℂ) (hL : ∀ z ∈ P, ‖L z‖ ≤ 1)
    (f : V3 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1)
    (hd : d ≤ m) (hm : m ≤ fixedLimit r j) :
    ‖∑ w : V3 m, weight A F B G P L w.val * f w‖ * 3^(m/fixedDen r j) ≤
      fixedConstant r j * 3^m := by
  have h : ‖∑ w : V3 m, weight A F B G P L w.val * f w‖ ≤ (3:ℝ)^m * 3^(2*(d+1)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (P.card:ℝ) fun w _ => ?_).trans ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hf w)).trans (weight_le L hL _)
    rw [card_univ,degreeLT_card_three,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hP.card) (by positivity)
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_assoc, ← pow_add,mul_comm (fixedConstant r j)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
    (by have := Nat.div_le_self m (fixedDen r j); omega :
      2*(d+1)+m/fixedDen r j ≤ 3*fixedLimit r j + 2)).trans
    (le_add_of_nonneg_left (by positivity))

theorem fixed_exp (hr : 0 < r) (hm : 2*m ≤ r*W₀) (hk : k ≤ j) :
    m/fixedDen r j + 4*(m/(8*fixedDen r j)) ≤ W₀/(16*r)/2^k := by
  have hp := fixedDen_pos hr j
  have ht : 4*(m/(8*fixedDen r j)) ≤ m/fixedDen r j := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm 4 _,mul_assoc]
    exact (Nat.mul_le_mul_left _ (show 4*fixedDen r j ≤ 8*fixedDen r j by omega)).trans
      (Nat.div_mul_le_self _ _)
  refine (Nat.add_le_add_left ht _).trans ?_
  rw [← two_mul]
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).mpr
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 16*r)).mpr
  apply (Nat.mul_le_mul_right_iff hr).mp
  calc
    _ ≤ 2*(m/fixedDen r j)*2^j*(16*r)*r := by gcongr
    _ = 2*(m/fixedDen r j*fixedDen r j) := by unfold fixedDen; ring
    _ ≤ 2*m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ W₀*r := hm.trans_eq (Nat.mul_comm _ _)

theorem fixed_large_cost {X : ℝ} (hx : 0 ≤ X)
    (hr : 0 < r) (hm : 2*m ≤ r*W₀) (hk : k ≤ j) (hs : s ≤ 2*r)
    (hb : X*3^(W₀/(16*r)/2^k) ≤
      2*((3:ℝ)^(m/(8*fixedDen r j)))^2*(s*4^k+1)*(3^(m/(8*fixedDen r j))+1)^2*3^m) :
    X*3^(m/fixedDen r j) ≤ fixedConstant r j * 3^m := by
  let a := m/(8*fixedDen r j)
  have he := fixed_exp hr hm hk
  have hp : 0 < (3:ℝ)^(4*a) := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mul_assoc,← pow_add]
  have hZ : (3:ℝ)^a+1 ≤ 2*3^a := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := a)]
  have hs' : (s:ℝ) ≤ 2*r := by exact_mod_cast hs
  calc
    _ ≤ X*3^(W₀/(16*r)/2^k) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) he) hx
    _ ≤ _ := hb
    _ ≤ 2*((3:ℝ)^a)^2*(2*r*4^j+1)*(2*3^a)^2*3^m := by
      change 2*((3:ℝ)^a)^2*(s*4^k+1)*(3^a+1)^2*3^m ≤ _
      gcongr
      norm_num
    _ = 8*(2*(r:ℝ)*4^j+1)*3^m * 3^(4*a) := by rw [mul_comm 4 a,pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)) hp.le

theorem fixed_ready (hr : 0 < r) (hm : 2*m ≤ r*W₀) (h : fixedLimit r j < m) :
    DivCap (12*m) (3^(m/(8*fixedDen r j))) ∧ diffLimit r j ≤ W₀/8 ∧
      4*r ≤ 3^W₀ ∧ 0 < W₀ := by
  unfold fixedLimit at h
  have h₀ : 8*diffLimit r j+4*r+1 ≤ W₀ := by
    apply (Nat.mul_le_mul_left_iff hr).mp
    omega
  have hp := fixedDen_pos hr j
  refine ⟨divCap_of_threshold (by decide) (by omega) (by omega),by omega,?_,by omega⟩
  exact (show 4*r ≤ W₀ by omega).trans (Nat.lt_pow_self (by decide : 1 < 3)).le

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  (S : Finset R3) [∀ p : S, Fact (Irreducible p.val)]
  [∀ p : S, Fintype (AdjoinRoot p.val)] [∀ p : S, DecidableEq (AdjoinRoot p.val)]
  [Fintype (V3 m)]

/-- Shifted short sum with moving divisors and arbitrary bounded joint weights.
    The estimate holds on every nondegenerate fiber, including small degrees. -/
theorem fixed_bound (hP : Family A B d P)
    (hcop : ∀ z ∈ P, IsCoprime (z.1*z.2) (∏ p ∈ S,p))
    (L : R3 × R3 → ℂ) (hL : ∀ z ∈ P, ‖L z‖ ≤ 1)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (ha : A.natDegree ≤ 6*m) (hf : F.natDegree ≤ 6*m)
    (hb : B.natDegree ≤ 6*m) (hg : G.natDegree ≤ 6*m)
    (hd : d+W₀ ≤ m-t) (hs : 3*d+W₀ ≤ m)
    (hl : W₀ ≤ (∏ p ∈ S,p).natDegree)
    (hu : (∏ p ∈ S,p).natDegree+2*t+2*d+W₀ ≤ 4*m)
    (hj : Fintype.card J ≤ j) (Q : J → R3) (hQ : ∀ j, (Q j).natDegree+W₀ ≤ t)
    (g : J → R3 → ℂ) (hG : ∀ j x, ‖g j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → g j x = g j y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) (hne : S.Nonempty)
    (hq : ∀ p ∈ S, ∀ j, IsCoprime p (Q j))
    (hWt : W₀ ≤ t) (hWP : ∀ p ∈ S, W₀ ≤ p.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W₀) :
    ‖∑ w : V3 m, weight A F B G P L w.val * diffWeighted S c g χ w‖ *
      3^(m/fixedDen r j) ≤ fixedConstant r j * 3^m := by
  rcases le_or_gt m (fixedLimit r j) with h|h
  · exact fixed_small hP L hL _ (diffWeighted_unit S c g χ hG) (by omega) h
  obtain ⟨hK,hcost,hrw,hpos⟩ := fixed_ready hr hm h
  have hsize : S.card ≤ 2*r := by
    apply (Nat.mul_le_mul_right_iff hpos).mp
    calc
      _ = ∑ _p ∈ S, W₀ := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ S, p.natDegree := sum_le_sum fun p hP' => hWP p hP'
      _ = (∏ p ∈ S,p).natDegree :=
        (natDegree_prod S (fun p => p) (fun p hP' => (hS p hP').1.ne_zero)).symm
      _ ≤ 2*(r*W₀) := by omega
      _ = 2*r*W₀ := by ring
  refine fixed_large_cost (norm_nonneg _) hr hm hj hsize ?_
  have h₃ := shift_bound S hP hcop L hL h₁ h₂ (by omega) (by omega) (by omega) (by omega)
    hK hd hs hl (by unfold level; omega) Q hQ g hG hp χ c hS hne hq hWt hWP hr hm
    (by omega) ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (by positivity))).trans (diffLimit_cost hr hj hsize hcost))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h₃

end Chowla05.Sparse

/- Rough05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {m j N K : ℕ} {A F B G : R3}

noncomputable def hitBox (m : ℕ) [Fintype (V3 m)] (A F P : R3) :=
  univ.filter fun w : V3 m => P ∣ F + A*w.val^3

theorem hitBox_card [Fintype (V3 m)] (hc : IsCoprime F A) {P : R3}
    (hi : Irreducible P) : (hitBox m A F P).card ≤ 3^(m-P.natDegree) := by
  rcases (hitBox m A F P).eq_empty_or_nonempty with he | ⟨y,hy⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  have hy' := (mem_filter.mp hy).2
  have hP : IsCoprime P A := by
    refine hi.coprime_iff_not_dvd.mpr ?_
    intro ha
    have hd := (dvd_add_left (ha.mul_right (y.val^3))).mp hy'
    exact hi.not_isUnit (hc.isUnit_of_dvd' hd ha)
  refine (card_le_card ?_).trans (moment_box_fiber_card m hi (AdjoinRoot.mk P y.val))
  intro z hz
  have hd := dvd_sub (mem_filter.mp hz).2 hy'
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← show (z.val-y.val)^3 = z.val^3-y.val^3 from
    map_sub (frobenius R3 3) z.val y.val] at hd
  exact mem_filter.mpr ⟨mem_univ _, AdjoinRoot.mk_eq_mk.mpr
    (hi.prime.dvd_of_dvd_pow (hP.dvd_of_dvd_mul_left hd))⟩

theorem drop_on [Fintype (V3 m)] (E : Finset (V3 m)) {R : ℝ} (_hr : 0 ≤ R)
    (f g : V3 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ R) (hg : ∀ w, ‖g w‖ ≤ R)
    (he : ∀ w, w ∉ E → f w = g w) :
    ‖∑ w, f w‖ ≤ ‖∑ w, g w‖ + (E.card:ℝ)*(2*R) := by
  refine (norm_le_norm_add_norm_sub' _ (∑ w, g w)).trans (add_le_add le_rfl ?_)
  have hd : (∑ w, (f w - g w)) = ∑ w ∈ E, (f w - g w) :=
    (sum_subset (subset_univ E) (fun w _ h => sub_eq_zero.mpr (he w h))).symm
  rw [← sum_sub_distrib,hd,← nsmul_eq_mul]
  refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ ?_)
  intro w _
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf w) (hg w))

theorem drop_hits [Fintype (V3 m)] (S : Finset R3) (_hm : j ≤ m)
    (hS : ∀ P ∈ S, Irreducible P ∧ j ≤ P.natDegree)
    (ha : IsCoprime F A) (hb : IsCoprime G B)
    {R : ℝ} (hr : 0 ≤ R)
    (f g : V3 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ R) (hg : ∀ w, ‖g w‖ ≤ R)
    (he : ∀ w : V3 m, (∀ P ∈ S, ¬ P ∣ F + A*w.val^3 ∧ ¬ P ∣ G + B*w.val^3) → f w = g w) :
    ‖∑ w, f w‖ ≤ ‖∑ w, g w‖ + 4*S.card*R*(3:ℝ)^(m-j) := by
  let E := S.biUnion fun P => hitBox m A F P ∪ hitBox m B G P
  have hcard : E.card ≤ S.card * (3^(m-j) + 3^(m-j)) := by
    refine card_biUnion_le_card_mul _ _ _ fun P hp => ?_
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le_sub_left (hS P hp).2 m)
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((hitBox_card ha (hS P hp).1).trans h) ((hitBox_card hb (hS P hp).1).trans h))
  refine (drop_on E hr f g hf hg ?_).trans (add_le_add le_rfl ?_)
  · intro w hw
    refine he w fun P hp => ⟨fun h => hw ?_,fun h => hw ?_⟩
    · exact mem_biUnion.mpr ⟨P,hp,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
    · exact mem_biUnion.mpr ⟨P,hp,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
      (by positivity : 0 ≤ 2*R)).trans_eq ?_
    push_cast
    ring

end Chowla05

/- Cop05 -/
/- Coprimality in a signed sum is imposed by Fourier expansion, prime by prime.
   The absolute value is taken only after the cancellations within each twisted sum.
   Uses the monic residue map and short polynomial boxes of Chowla02. -/
namespace Chowla05
open Chowla02 Finset Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical

/-- Complement of the divisibility indicator at a single polynomial modulus. -/
noncomputable def copLocal (P g : R3) : ℂ := 1 - if P ∣ g then 1 else 0

/-- Exact Fourier decomposition at a single monic modulus. -/
theorem copLocal_eq {P : R3} (hP : P.Monic) [Finite (V3 P.natDegree)] (g : R3) :
    copLocal P g =
      1 - 𝔼 χ : AddChar (V3 P.natDegree) ℂ, χ (residue3 hP g) := by
  simp only [AddChar.expect_apply_eq_ite, residue3_zero, copLocal]

/-- This expansion uses every distinct monic irreducible divisor exactly once,
even for a nonmonic shift or a shift with repeated factors. -/
theorem copInd_prod {h : R3} (hh : h ≠ 0) (copInd : R3 → ℂ)
    (hc : ∀ f, (IsCoprime f h → copInd f = 1) ∧ (¬ IsCoprime f h → copInd f = 0))
    (g : R3) :
    copInd g = ∏ P ∈ (normalizedFactors h).toFinset, copLocal P g := by
  by_cases hg : IsCoprime g h
  · rw [(hc g).1 hg]
    symm
    refine prod_eq_one fun P hP => ?_
    obtain ⟨hp, _, hd⟩ := (Polynomial.mem_normalizedFactors_iff hh).mp
      (Multiset.mem_toFinset.mp hP)
    have hng : ¬ P ∣ g := fun hpg => hp.not_isUnit (hg.isUnit_of_dvd' hpg hd)
    rw [copLocal, ite_eq_right hng, sub_zero]
  rw [(hc g).2 hg]
  symm
  have hp : ∃ P ∈ (normalizedFactors h).toFinset, P ∣ g := by
    by_contra! hnone
    refine hg (isCoprime_of_irreducible_dvd (fun hz => hh hz.2) ?_)
    intro Q hQ hQg hQh
    obtain ⟨P, hm, hi, hd⟩ := exists_monic_irreducible_factor Q hQ.not_isUnit
    exact hnone P (Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hh).mpr
      ⟨hi, hm, hd.trans hQh⟩)) (hd.trans hQg)
  obtain ⟨P, hP, hpg⟩ := hp
  exact prod_eq_zero hP (by rw [copLocal, ite_eq_left hpg, sub_self])

variable {ι : Type*}

/-- Exact subtraction of the entire average of twisted sums at one prime. -/
theorem copLocal_sum (s : Finset ι) (f : ι → R3) (F : ι → ℂ)
    {P : R3} (hP : P.Monic) [Finite (V3 P.natDegree)] :
    ∑ i ∈ s, F i * copLocal P (f i) =
      (∑ i ∈ s, F i) - 𝔼 χ : AddChar (V3 P.natDegree) ℂ,
        ∑ i ∈ s, F i * χ (residue3 hP (f i)) := by
  simp_rw [copLocal_eq hP, mul_sub, mul_one, mul_expect]
  rw [sum_sub_distrib, expect_sum_comm]

/-- Every new local factor doubles the budget at most. No absolute value
is taken inside a sum over the original index set. -/
theorem copLocal_bound (s : Finset ι) (f : ι → R3) (S : Finset R3)
    (hS : ∀ P ∈ S, P.Monic) (F : ι → ℂ) {B : ℝ}
    (hB : ∀ ψ : R3 → ℂ, ψ 0 = 1 → (∀ u v, ψ (u+v) = ψ u * ψ v) →
      (∀ u, ‖ψ u‖ = 1) → ‖∑ i ∈ s, F i * ψ (f i)‖ ≤ B) :
    ‖∑ i ∈ s, F i * ∏ P ∈ S, copLocal P (f i)‖ ≤ (2 : ℝ)^S.card * B := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    simpa only [prod_empty, card_empty, pow_zero, one_mul] using
      hB (fun _ => 1) rfl (fun _ _ => (one_mul _).symm) (fun _ => norm_one)
  | @insert P S hPS ih =>
    have hP := hS P (mem_insert_self _ _)
    have hT : ∀ Q ∈ S, Q.Monic := fun Q hQ => hS Q (mem_insert_of_mem hQ)
    let : Finite (V3 P.natDegree) :=
      Finite.of_injective _ (degreeLTEquiv (ZMod 3) P.natDegree).injective
    let G (i : ι) := F i * ∏ Q ∈ S, copLocal Q (f i)
    have he : ∑ i ∈ s, F i * ∏ Q ∈ insert P S, copLocal Q (f i) =
        ∑ i ∈ s, G i * copLocal P (f i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [prod_insert hPS, mul_comm (copLocal P (f i)), ← mul_assoc]
    rw [he, copLocal_sum s f G hP, card_insert_of_notMem hPS, pow_succ', mul_assoc,
      two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (ih hT F hB) ?_)
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun χ _ => ?_)
    let χ' (g : R3) := χ (residue3 hP g)
    have he' : ∑ i ∈ s, G i * χ (residue3 hP (f i)) =
        ∑ i ∈ s, (F i * χ' (f i)) * ∏ Q ∈ S, copLocal Q (f i) := by
      refine sum_congr rfl fun i _ => ?_
      exact mul_right_comm _ _ _
    rw [he']
    refine ih hT (fun i => F i * χ' (f i)) ?_
    intro ψ h0 hadd hnorm
    simp_rw [mul_assoc]
    refine hB (fun g => χ' g * ψ g) ?_ ?_ ?_
    · rw [h0, mul_one]
      unfold χ'
      rw [map_zero, χ.map_zero_eq_one]
    · intro u v
      unfold χ'
      rw [map_add, χ.map_add_eq_mul, hadd, mul_mul_mul_comm]
    · intro u
      unfold χ'
      rw [norm_mul, χ.norm_apply, hnorm, one_mul]

theorem copInd_bound (s : Finset ι) (f : ι → R3) (F : ι → ℂ)
    {h : R3} (hh : h ≠ 0) (copInd : R3 → ℂ)
    (hc : ∀ g, (IsCoprime g h → copInd g = 1) ∧ (¬ IsCoprime g h → copInd g = 0))
    {B : ℝ}
    (hB : ∀ ψ : R3 → ℂ, ψ 0 = 1 → (∀ u v, ψ (u+v) = ψ u * ψ v) →
      (∀ u, ‖ψ u‖ = 1) → ‖∑ i ∈ s, F i * ψ (f i)‖ ≤ B) :
    ‖∑ i ∈ s, F i * copInd (f i)‖ ≤ (2 : ℝ)^(normalizedFactors h).toFinset.card * B := by
  simp_rw [copInd_prod hh copInd hc]
  refine copLocal_bound s f _ ?_ F hB
  intro P hP
  exact ((Polynomial.mem_normalizedFactors_iff hh).mp (Multiset.mem_toFinset.mp hP)).2.1

end Chowla05
namespace Chowla05
open Chowla02 Finset Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical

/-- Split *distinct* factors into the short box and the long tail.
Degree one and repeated factors require no exceptional treatment. -/
theorem copInd_card {h : R3} (hh : h ≠ 0) (r : ℕ) (hr : 0 < r) :
    (normalizedFactors h).toFinset.card ≤ 3^r + h.natDegree/r := by
  let L := normalizedFactors h
  rw [← card_filter_add_card_filter_not (s := L.toFinset) (fun P => P ∈ basisBox r)]
  apply Nat.add_le_add
  · rw [← basisBox_card]
    exact card_le_card fun P hP => (mem_filter.mp hP).2
  · rw [← Multiset.toFinset_filter]
    exact (Multiset.toFinset_card_le _).trans (divDegree hh r hr).2

theorem copInd_card_uniform {h : R3} (hh : h ≠ 0) {k n : ℕ} (hk : 0 < k)
    (hn : divThreshold 1 k ≤ n) (hd : h.natDegree ≤ n) :
    (normalizedFactors h).toFinset.card ≤ n/k := by
  let j := 3^(2*k)
  let L := (2*k)*(j+1)
  have hn' : (3*(1+1)^j+2*L)*L ≤ n := by
    simpa only [divThreshold, mul_one, L, j] using hn
  have hj : j ≤ n/(2*k) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*k)).mpr
    calc
      j * (2*k) ≤ L := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ _ := (Nat.le_mul_of_pos_left L (by positivity : 0 < 3*(1+1)^j+2*L)).trans hn'
  refine (copInd_card hh (2*k) (by omega)).trans ?_
  refine (Nat.add_le_add hj (Nat.div_le_div_right hd)).trans ?_
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [← two_mul, mul_right_comm, mul_comm (2*k)]
  exact Nat.div_mul_le_self n (2*k)

theorem copInd_bound_uniform {ι : Type*} (s : Finset ι) (f : ι → R3) (F : ι → ℂ)
    {h : R3} (hh : h ≠ 0) (copInd : R3 → ℂ)
    (hc : ∀ g, (IsCoprime g h → copInd g = 1) ∧ (¬ IsCoprime g h → copInd g = 0))
    {B : ℝ}
    (hB : ∀ ψ : R3 → ℂ, ψ 0 = 1 → (∀ u v, ψ (u+v) = ψ u * ψ v) →
      (∀ u, ‖ψ u‖ = 1) → ‖∑ i ∈ s, F i * ψ (f i)‖ ≤ B)
    {k n : ℕ} (hk : 0 < k) (hn : divThreshold 1 k ≤ n) (hd : h.natDegree ≤ n) :
    ‖∑ i ∈ s, F i * copInd (f i)‖ ≤ (3 : ℝ)^(n/k) * B := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans
    (hB (fun _ => 1) rfl (fun _ _ => (one_mul _).symm) (fun _ => norm_one))
  refine (copInd_bound s f F hh copInd hc hB).trans (mul_le_mul_of_nonneg_right ?_ hB₀)
  refine (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3) _).trans ?_
  exact pow_le_pow_right₀ (by norm_num) (copInd_card_uniform hh hk hn hd)

end Chowla05


namespace Chowla05
open Chowla02 Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

/-- The normalized affine progression, in the form obtained by CRT.
Each new character on f = D(Mx+a) contributes a unit scalar at x = X^N,
and its linear part becomes one of the twists allowed by Task02. -/
theorem copInd_affine_bound (MA : Finset R3) (D M a b : R3)
    (lam : ZMod 3) (N : ℕ) (mu : R3 → ℤ)
    {h : R3} (hh : h ≠ 0) (copInd : R3 → ℂ)
    (hc : ∀ g, (IsCoprime g h → copInd g = 1) ∧ (¬ IsCoprime g h → copInd g = 0))
    (ψ : R3 → ℂ) (h0 : ψ 0 = 1) (hadd : ∀ u v, ψ (u+v) = ψ u * ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    {B : ℝ}
    (hB : ∀ χ : R3 → ℂ, χ 0 = 1 → (∀ u v, χ (u+v) = χ u * χ v) →
      (∀ u, ‖χ u‖ = 1) → ‖((3 : ℂ)^N)⁻¹ *
        ∑ x ∈ MA, χ (x - X^N) * (mu (M*x+a) : ℂ) * (mu (C lam*D*x+b) : ℂ)‖ ≤ B) :
    ‖((3 : ℂ)^N)⁻¹ * ∑ x ∈ MA, ψ (D*M*(x-X^N)) * copInd (D*(M*x+a)) *
      (mu (M*x+a) : ℂ) * (mu (C lam*D*x+b) : ℂ)‖ ≤
      (2 : ℝ)^(normalizedFactors h).toFinset.card * B := by
  let f (x : R3) := D*(M*x+a)
  let F (x : R3) := ((3 : ℂ)^N)⁻¹ * ψ (D*M*(x-X^N)) * (mu (M*x+a) : ℂ) *
    (mu (C lam*D*x+b) : ℂ)
  have he : ((3 : ℂ)^N)⁻¹ * ∑ x ∈ MA, ψ (D*M*(x-X^N)) * copInd (D*(M*x+a)) *
      (mu (M*x+a) : ℂ) * (mu (C lam*D*x+b) : ℂ) = ∑ x ∈ MA, F x * copInd (f x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold f F
    ac_rfl
  rw [he]
  refine copInd_bound MA f F hh copInd hc ?_
  intro ξ hξ₀ hξ hξu
  let χ (u : R3) := ψ (D*M*u) * ξ (D*M*u)
  have hχ₀ : χ 0 = 1 := by simp only [χ, mul_zero, h0, hξ₀, mul_one]
  have hχ (u v : R3) : χ (u+v) = χ u * χ v := by
    unfold χ
    rw [mul_add, hadd, hξ, mul_mul_mul_comm]
  have hχu (u : R3) : ‖χ u‖ = 1 := by simp only [χ, norm_mul, hu, hξu, mul_one]
  have he' : ∑ x ∈ MA, F x * ξ (f x) = ξ (f (X^N)) * (((3 : ℂ)^N)⁻¹ *
      ∑ x ∈ MA, χ (x - X^N) * (mu (M*x+a) : ℂ) * (mu (C lam*D*x+b) : ℂ)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hx : f x = f (X^N) + D*M*(x-X^N) := by unfold f; ring
    rw [hx, hξ]
    unfold F χ
    ac_rfl
  rw [he', norm_mul, hξu, one_mul]
  exact hB χ hχ₀ hχ hχu

end Chowla05

namespace Chowla05
open Chowla02 Polynomial UniqueFactorizationMonoid

/-- Uniform absorption at all degrees, without imposing a lower threshold on n.
The entire short box is charged to the constant, the long tail to half the rate. -/
theorem copInd_absorb {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, ∀ h : R3, h ≠ 0 → h.natDegree ≤ n →
      (2 : ℝ)^(normalizedFactors h).toFinset.card * (C * (3 : ℝ)^(-(c * (n:ℝ)))) ≤
        C' * (3 : ℝ)^(-((c/2)*(n:ℝ))) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2/c)
  have hk₀ : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have hk' : 1 ≤ c/2*k := by linarith [(div_lt_iff₀ hc).mp hk]
  refine ⟨(2 : ℝ)^(3^k : ℕ) * C, by positivity, ?_⟩
  intro n h hh hd
  have hq : ((h.natDegree / k : ℕ) : ℝ) ≤ c/2*n := by
    apply (mul_le_mul_iff_left₀ hk₀).mp
    calc
      ((h.natDegree / k : ℕ) : ℝ) * k ≤ n := by
        exact_mod_cast (Nat.div_mul_le_self h.natDegree k).trans hd
      _ ≤ c/2*n*k := by
        rw [mul_right_comm]
        exact le_mul_of_one_le_left (by positivity) hk'
  have hp : (2 : ℝ)^(normalizedFactors h).toFinset.card ≤
      (2 : ℝ)^(3^k : ℕ) * 3^(c/2*(n:ℝ)) := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (copInd_card hh k (Nat.cast_pos.mp hk₀))).trans ?_
    rw [pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) _).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq
  refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ C * (3:ℝ)^(-(c*(n:ℝ))))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  congr 2
  ring

end Chowla05

/- Expand05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

def Box (s : Finset R3) (n : ℕ) := ∀ x, x ∈ s ↔ x.Monic ∧ x.natDegree = n
def Indicator (h : R3) (J : R3 → ℂ) :=
  ∀ f, (IsCoprime f h → J f = 1) ∧ (¬ IsCoprime f h → J f = 0)
def Character (ψ : R3 → ℂ) :=
  ψ 0 = 1 ∧ (∀ u v, ψ (u + v) = ψ u * ψ v) ∧ ∀ u, ‖ψ u‖ = 1

def bilinear (n : ℕ) (Mn Md Me : Finset R3) (mu : R3 → ℤ)
    (lam : ZMod 3) (h : R3) (J ψ : R3 → ℂ) : ℂ :=
  ((3 : ℂ)^n)⁻¹ * ∑ f ∈ Mn,
    ψ (f - X^n) * J f *
      (((Md.filter (fun D => f %ₘ D = 0)).sum (fun D => mu (f /ₘ D)) : ℤ) : ℂ) *
      (((Me.filter (fun M => (C lam * f + h) %ₘ M = 0)).sum
        (fun M => mu ((C lam * f + h) /ₘ M)) : ℤ) : ℂ)

def fiber (n : ℕ) (Mn : Finset R3) (mu : R3 → ℤ)
    (lam : ZMod 3) (h : R3) (J ψ : R3 → ℂ) (D M : R3) : ℂ :=
  ((3 : ℂ)^n)⁻¹ * ∑ f ∈ Mn.filter (fun f => f %ₘ D = 0 ∧ (C lam * f + h) %ₘ M = 0),
    ψ (f - X^n) * J f * (mu (f /ₘ D) : ℂ) * (mu ((C lam * f + h) /ₘ M) : ℂ)

theorem expand (n : ℕ) (Mn Md Me : Finset R3) (mu : R3 → ℤ)
    (lam : ZMod 3) (h : R3) (J ψ : R3 → ℂ) :
    bilinear n Mn Md Me mu lam h J ψ =
      ∑ D ∈ Md, ∑ M ∈ Me, fiber n Mn mu lam h J ψ D M := by
  unfold bilinear fiber
  simp only [Int.cast_sum, sum_filter, mul_sum, sum_mul]
  conv_lhs => enter [2, f]; rw [sum_comm]
  rw [sum_comm (s := Mn) (t := Md)]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm (s := Mn) (t := Me)]
  refine sum_congr rfl fun M _ => sum_congr rfl fun f _ => ?_
  by_cases hd : f %ₘ D = 0 <;> by_cases he : (C lam * f + h) %ₘ M = 0 <;> simp [hd, he]

theorem coprime_support {f h D M : R3} {lam : ZMod 3}
    (hl : lam = 1 ∨ lam = -1) (hf : IsCoprime f h)
    (hd : D ∣ f) (he : M ∣ C lam * f + h) :
    IsCoprime D M ∧ IsCoprime (D * M) h := by
  have h₁ : IsCoprime f (C lam * f + h) := by
    obtain ⟨u,v,hu⟩ := hf
    exact ⟨u-v*C lam,v, Eq.trans (by ring) hu⟩
  have hl' : lam ≠ 0 := by rcases hl with rfl|rfl <;> decide
  have h₂ : IsCoprime (C lam * f) h :=
    (isCoprime_mul_unit_left_left ((isUnit_iff_ne_zero.mpr hl').map C) f h).mpr hf
  have h₃ : IsCoprime (C lam * f + h) h := by
    obtain ⟨u,v,hu⟩ := h₂
    exact ⟨u,v-u, Eq.trans (by ring) hu⟩
  exact ⟨IsCoprime.mono hd he h₁,
    (hf.of_isCoprime_of_dvd_left hd).mul_left (h₃.of_isCoprime_of_dvd_left he)⟩

theorem fiber_zero {n : ℕ} {Mn : Finset R3} {mu : R3 → ℤ}
    {lam : ZMod 3} {h D M : R3} {J ψ : R3 → ℂ}
    (hl : lam = 1 ∨ lam = -1) (hc : Indicator h J) (hD : D.Monic) (hM : M.Monic)
    (bad : ¬ (IsCoprime D M ∧ IsCoprime (D*M) h)) :
    fiber n Mn mu lam h J ψ D M = 0 := by
  unfold fiber
  rw [sum_eq_zero, mul_zero]
  intro f hf
  obtain ⟨_,hf₁,hf₂⟩ := mem_filter.mp hf
  have hz := (hc f).2 fun hp => bad (coprime_support hl hp
    ((modByMonic_eq_zero_iff_dvd hD).mp hf₁) ((modByMonic_eq_zero_iff_dvd hM).mp hf₂))
  rw [hz, mul_zero, zero_mul, zero_mul]

theorem expand_coprime {n d e : ℕ} (Mn : Finset R3) {Md Me : Finset R3}
    (hMd : Box Md d) (hMe : Box Me e) (mu : R3 → ℤ)
    {lam : ZMod 3} {h : R3} {J : R3 → ℂ} (ψ : R3 → ℂ)
    (hl : lam = 1 ∨ lam = -1) (hc : Indicator h J) :
    bilinear n Mn Md Me mu lam h J ψ =
      ∑ D ∈ Md, ∑ M ∈ Me.filter (fun M => IsCoprime D M ∧ IsCoprime (D*M) h),
        fiber n Mn mu lam h J ψ D M := by
  rw [expand]
  refine sum_congr rfl fun D hd => ?_
  symm
  apply sum_subset (filter_subset _ _)
  intro M hm hn
  exact fiber_zero hl hc ((hMd D).mp hd).1 ((hMe M).mp hm).1
    (fun hp => hn (mem_filter.mpr ⟨hm,hp⟩))

end
end Chowla05

/- CopRows05 -/
namespace Chowla05
open Chowla02 Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

/-- A single common budget for all additive twists. The index set need not
equal the progression box and can still carry moving divisor variables. -/
def copTwists {ι : Type*} (s : Finset ι) (x : ι → R3) (W : ι → ℂ) (K : ℝ) : Prop :=
  ∀ ψ : R3 → ℂ, Character ψ → ‖∑ i ∈ s, W i * ψ (x i)‖ ≤ K

/-- Inserting one coprimality screen along an affine function of the
twisting coordinate preserves a uniform twisted bound. -/
theorem copTwists.affine {ι : Type*} {s : Finset ι} {x : ι → R3}
    {W : ι → ℂ} {K : ℝ} (hK : copTwists s x W K)
    {H : R3} {J : R3 → ℂ} (hn : H ≠ 0) (hJ : Indicator H J)
    (g : ι → R3) (a b : R3) (hg : ∀ i, g i = a*x i+b) :
    copTwists s x (fun i => W i * J (g i)) ((2:ℝ)^(normalizedFactors H).toFinset.card * K) := by
  intro ψ hp
  have he : ∑ i ∈ s, W i * J (g i) * ψ (x i) = ∑ i ∈ s, W i * ψ (x i) * J (g i) :=
    sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [he]
  refine copInd_bound s g (fun i => W i * ψ (x i)) hn J hJ ?_
  intro ξ h0 hadd hu
  let χ (z : R3) := ψ z * ξ (a*z)
  have hχ : Character χ := by
    refine ⟨by simp only [χ, hp.1, mul_zero, h0, one_mul], ?_, ?_⟩
    · intro u v
      unfold χ
      rw [mul_add, hp.2.1, hadd, mul_mul_mul_comm]
    · intro u
      unfold χ
      rw [norm_mul, hp.2.2, hu, one_mul]
  have he' : ∑ i ∈ s, W i * ψ (x i) * ξ (g i) = (∑ i ∈ s, W i * χ (x i)) * ξ b := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [χ, hg, hadd, mul_assoc]
  rw [he', norm_mul, hu, mul_one]
  exact hK χ hχ

/-- After fixing the repeated parts A,B, insert all three screens without
dropping cancellation. The two complementary rows are Bx+a and λAx+b.
The arbitrary weight W can include the normalization as well as both
Möbius functions and the remaining signed sums over divisors. -/
theorem copTwists.rows {s : Finset R3} {N : ℕ} {W : R3 → ℂ} {K : ℝ}
    (hK : copTwists s (fun x => x-X^N) W K)
    {A B h : R3} {I J H : R3 → ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hh : h ≠ 0)
    (hI : Indicator A I) (hJ : Indicator B J) (hH : Indicator h H)
    (a b : R3) (lam : ZMod 3) :
    copTwists s (fun x => x-X^N)
      (fun x => W x * I (B*x+a) * J (C lam*A*x+b) * H (A*(B*x+a)))
      ((2:ℝ)^(normalizedFactors h).toFinset.card *
        (2^(normalizedFactors B).toFinset.card * (2^(normalizedFactors A).toFinset.card * K))) := by
  have h₁ := hK.affine hA hI (fun x => B*x+a) B (B*X^N+a) (by intro x; ring)
  have h₂ := h₁.affine hB hJ (fun x => C lam*A*x+b) (C lam*A) (C lam*A*X^N+b) (by intro x; ring)
  exact h₂.affine hh hH (fun x => A*(B*x+a)) (A*B) (A*(B*X^N+a)) (by intro x; ring)

/-- Uniformly absorb all three costs into the original exponential bound. -/
theorem copInd_absorb_three {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, ∀ A B h : R3, A ≠ 0 → B ≠ 0 → h ≠ 0 →
      A.natDegree ≤ n → B.natDegree ≤ n → h.natDegree ≤ n →
      (2:ℝ)^(normalizedFactors h).toFinset.card *
        (2^(normalizedFactors B).toFinset.card *
          (2^(normalizedFactors A).toFinset.card * (C * (3:ℝ)^(-(c*(n:ℝ)))))) ≤
      C' * (3:ℝ)^(-((c/8)*(n:ℝ))) := by
  obtain ⟨C₁,h₁,hu⟩ := copInd_absorb hC hc
  obtain ⟨C₂,h₂,hv⟩ := copInd_absorb h₁ (by positivity : 0 < c/2)
  obtain ⟨C₃,h₃,hw⟩ := copInd_absorb h₂ (by positivity : 0 < c/2/2)
  refine ⟨C₃,h₃,?_⟩
  intro n A B h hA hB hh hd he hg
  rw [show c/8 = c/2/2/2 by ring]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hw n h hh hg)
  exact le_trans (mul_le_mul_of_nonneg_left (hu n A hA hd) (by positivity)) (hv n B hB he)

end Chowla05

namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

/-- Conditions on the two moving divisors that can be fixed *before*
removing the coprimality screens and introducing cubic shifts. -/
def MovingPair05 (A B h D M : R3) : Prop :=
  Squarefree D ∧ Squarefree M ∧ IsCoprime D M ∧ IsCoprime (D*M) (A*B*h)

theorem movingPair05_of_dvd {A B F G h D M : R3} {lam : ZMod 3}
    (hl : lam = 1 ∨ lam = -1) (heq : C lam*(A*F)+h = B*G)
    (hh : IsCoprime (A*F) h) (ha : IsCoprime F A) (hb : IsCoprime G B)
    (hf : Squarefree F) (hg : Squarefree G) (hd : D ∣ F) (hm : M ∣ G) :
    MovingPair05 A B h D M := by
  have h₀ := coprime_support hl hh (dvd_refl (A*F)) (show B*G ∣ C lam*(A*F)+h by rw [heq])
  have hd' : D ∣ A*F := hd.trans (dvd_mul_left F A)
  have hm' : M ∣ B*G := hm.trans (dvd_mul_left G B)
  have hda := ha.of_isCoprime_of_dvd_left hd
  have hmb := hb.of_isCoprime_of_dvd_left hm
  have hdb := IsCoprime.mono hd' (dvd_mul_right B G) h₀.1
  have hma := IsCoprime.mono hm' (dvd_mul_right A F) h₀.1.symm
  exact ⟨hf.squarefree_of_dvd hd, hg.squarefree_of_dvd hm, IsCoprime.mono hd' hm' h₀.1,
    ((hda.mul_right hdb).mul_left (hma.mul_right hmb)).mul_right
      (h₀.2.of_isCoprime_of_dvd_left (mul_dvd_mul hd' hm'))⟩

noncomputable def movingPairs05 (Sd Se : Finset R3) (A B h : R3) : Finset (R3 × R3) :=
  (Sd ×ˢ Se).filter fun z => MovingPair05 A B h z.1 z.2

/-- Exact equality even after extending the complementary rows to all inputs.
On non-squarefree rows the Möbius factor vanishes. On non-coprime rows
one of the three indicators vanishes. Thus the support restriction may be
carried through the subsequent additive expansion without alteration. -/
theorem movingPairs05_sum (Sd Se : Finset R3) {A B F G h : R3} {lam : ZMod 3}
    {mu : R3 → ℤ} (hmu : IsMobius3 mu)
    {I J H : R3 → ℂ} (hI : Indicator A I) (hJ : Indicator B J) (hH : Indicator h H)
    (hl : lam = 1 ∨ lam = -1) (heq : C lam*(A*F)+h = B*G) :
    let W := I F * J G * H (A*F) * (mu F : ℂ) * (mu G : ℂ)
    W * (∑ D ∈ Sd.filter (fun D => D ∣ F), (mu D : ℂ)) *
      (∑ M ∈ Se.filter (fun M => M ∣ G), (mu M : ℂ)) =
    W * ∑ z ∈ (movingPairs05 Sd Se A B h).filter (fun z => z.1 ∣ F ∧ z.2 ∣ G),
      (mu z.1 : ℂ) * (mu z.2 : ℂ) := by
  intro W
  have hz (U : R3) (ht : ¬Squarefree U) : (mu U : ℂ) = 0 := by
    rcases eq_or_ne U 0 with hu|hu
    · rw [(hmu U).1 hu, Int.cast_zero]
    · rw [((hmu U).2 hu).2 ht, Int.cast_zero]
  by_cases ha : IsCoprime F A
  · by_cases hb : IsCoprime G B
    · by_cases hh : IsCoprime (A*F) h
      · by_cases hf : Squarefree F
        · by_cases hg : Squarefree G
          · have hs : (movingPairs05 Sd Se A B h).filter (fun z => z.1 ∣ F ∧ z.2 ∣ G) =
                Sd.filter (fun D => D ∣ F) ×ˢ Se.filter (fun M => M ∣ G) := by
              ext ⟨D,M⟩
              simp only [movingPairs05, mem_filter, mem_product]
              constructor
              · rintro ⟨⟨⟨hd,hm⟩,_⟩,hd',hm'⟩
                exact ⟨⟨hd,hd'⟩,hm,hm'⟩
              · rintro ⟨⟨hd,hd'⟩,hm,hm'⟩
                exact ⟨⟨⟨hd,hm⟩,movingPair05_of_dvd hl heq hh ha hb hf hg hd' hm'⟩,hd',hm'⟩
            rw [hs, mul_assoc, sum_product, sum_mul]
            simp_rw [mul_sum]
          · simp only [W, hz G hg, mul_zero, zero_mul]
        · simp only [W, hz F hf, mul_zero, zero_mul]
      · simp only [W, (hH _).2 hh, mul_zero, zero_mul]
    · simp only [W, (hJ _).2 hb, mul_zero, zero_mul]
  · simp only [W, (hI _).2 ha, zero_mul]

end Chowla05

/- CopDecomp05 -/
/- Exact separation of divisors for a coprime squarefree part. -/
namespace Chowla05
open Chowla02 Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {a F D U V U' V' : R3} {mu : R3 → ℤ}

/-- The set of monic divisors, used only for nonzero polynomials. -/
noncomputable def monicDivisors05 (a : R3) : Finset R3 :=
  (basisBox (a.natDegree + 1)).filter fun U => U.Monic ∧ U ∣ a

theorem mem_monicDivisors05 (ha : a ≠ 0) :
    U ∈ monicDivisors05 a ↔ U.Monic ∧ U ∣ a := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  exact (basisBox_mem _ _).mpr ((natDegree_lt_iff_degree_lt h.1.ne_zero).mp
    (Nat.lt_succ_of_le (natDegree_le_of_dvd h.2 ha)))

theorem monic_split_exists (ha : a.Monic) (hf : F.Monic) (hD : D.Monic)
    (hd : D ∣ a*F) :
    ∃ U V : R3, U.Monic ∧ U ∣ a ∧ V.Monic ∧ V ∣ F ∧ D = U*V := by
  obtain ⟨u, v, hu, hv, he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  refine ⟨normalize u, normalize v, monic_normalize (ne_zero_of_dvd_ne_zero ha.ne_zero hu),
    normalize_dvd_iff.mpr hu, monic_normalize (ne_zero_of_dvd_ne_zero hf.ne_zero hv),
    normalize_dvd_iff.mpr hv, ?_⟩
  rw [← normalize_mul, ← he, hD.normalize_eq_self]

theorem monic_split_unique (hc : IsCoprime a F)
    (hu : U.Monic) (hua : U ∣ a) (hvf : V ∣ F)
    (hu' : U'.Monic) (hua' : U' ∣ a) (hvf' : V' ∣ F) (he : U*V = U'*V') :
    U = U' ∧ V = V' := by
  have h₁ : U ∣ U' := (IsCoprime.mono hua hvf' hc).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right U V)
  have h₂ : U' ∣ U := (IsCoprime.mono hua' hvf hc).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right U' V')
  have hx := eq_of_dvd_of_natDegree_le_of_leadingCoeff h₁ (natDegree_le_of_dvd h₂ hu.ne_zero)
    (hu.leadingCoeff.trans hu'.leadingCoeff.symm)
  subst U'
  exact ⟨rfl, mul_left_cancel₀ hu.ne_zero he⟩

theorem monic_split (ha : a.Monic) (hf : F.Monic) (hc : IsCoprime a F)
    (hD : D.Monic) (hd : D ∣ a*F) :
    ∃! z : R3 × R3, z.1.Monic ∧ z.1 ∣ a ∧ z.2.Monic ∧ z.2 ∣ F ∧ D = z.1*z.2 := by
  obtain ⟨u, v, hu, hua, hv, hvf, he⟩ := monic_split_exists ha hf hD hd
  refine ⟨(u,v), ⟨hu,hua,hv,hvf,he⟩, ?_⟩
  rintro ⟨u',v'⟩ ⟨hu',hua',_,hvf',he'⟩
  obtain ⟨h₁,h₂⟩ := monic_split_unique hc hu' hua' hvf' hu hua hvf (he'.symm.trans he)
  exact Prod.ext h₁ h₂

/-- Multiplicativity of the precise Möbius function in the problem. -/
theorem mu05_mul (hmu : IsMobius3 mu) (hc : IsCoprime U V) :
    mu (U*V) = mu U * mu V := by
  by_cases hu : U = 0
  · rw [hu, zero_mul, (hmu 0).1 rfl, zero_mul]
  by_cases hv : V = 0
  · rw [hv, mul_zero, (hmu 0).1 rfl, mul_zero]
  have hp := (hmu (U*V)).2 (mul_ne_zero hu hv)
  by_cases hs : Squarefree U
  · by_cases ht : Squarefree V
    · rw [hp.1 (squarefree_mul_iff.mpr ⟨hc.isRelPrime, hs, ht⟩), ((hmu U).2 hu).1 hs,
        ((hmu V).2 hv).1 ht, normalizedFactors_mul hu hv, Multiset.card_add, pow_add]
    · rw [hp.2 (fun h => ht h.of_mul_right), ((hmu V).2 hv).2 ht, mul_zero]
  · rw [hp.2 (fun h => hs h.of_mul_left), ((hmu U).2 hu).2 hs, zero_mul]

theorem mu05_sq (hmu : IsMobius3 mu) (hs : Squarefree V) : mu V ^ 2 = 1 := by
  rw [((hmu V).2 hs.ne_zero).1 hs, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- For the squarefree part, the complementary Möbius factor retains the
moving divisor V itself as a sign. -/
theorem mu05_split (hmu : IsMobius3 mu) (hc : IsCoprime a F) (hs : Squarefree F)
    (hu : U.Monic) (hua : U ∣ a) (hv : V.Monic) (hvf : V ∣ F) :
    mu ((a*F) /ₘ (U*V)) = mu (a /ₘ U) * mu V * mu F := by
  obtain ⟨x, rfl⟩ := hua
  obtain ⟨y, rfl⟩ := hvf
  have hxy : IsCoprime x y := hc.of_mul_left_right.of_mul_right_right
  have hvy : IsCoprime V y := (IsRelPrime.of_squarefree_mul hs).isCoprime
  rw [mul_mul_mul_comm U x V y, mul_divByMonic_cancel_left _ (hu.mul hv),
    mul_divByMonic_cancel_left _ hu, mu05_mul hmu hxy, mu05_mul hmu hvy]
  calc
    mu x * mu y = mu x * (mu V ^ 2) * mu y := by rw [mu05_sq hmu hs.of_mul_left, mul_one]
    _ = _ := by ring

/-- Exact degree-d decomposition before taking norms. -/
theorem mu05_sum_pairs (hmu : IsMobius3 mu) (ha : a.Monic) (hf : F.Monic)
    (hc : IsCoprime a F) (hs : Squarefree F) {d : ℕ} {Md : Finset R3}
    (hMd : ∀ D, D ∈ Md ↔ D.Monic ∧ D.natDegree = d) :
    (∑ D ∈ Md.filter (fun D => (a*F) %ₘ D = 0), mu ((a*F) /ₘ D)) =
      ∑ z ∈ (monicDivisors05 a ×ˢ monicDivisors05 F).filter
        (fun z => z.1.natDegree + z.2.natDegree = d),
        mu (a /ₘ z.1) * mu z.2 * mu F := by
  have hpair (z : R3 × R3) : z ∈ monicDivisors05 a ×ˢ monicDivisors05 F ↔
      (z.1.Monic ∧ z.1 ∣ a) ∧ (z.2.Monic ∧ z.2 ∣ F) := by
    rw [mem_product, mem_monicDivisors05 ha.ne_zero, mem_monicDivisors05 hf.ne_zero]
  symm
  refine sum_bij (fun z _ => z.1*z.2) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hm,hd⟩ := mem_filter.mp hz
    obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩ := (hpair z).mp hm
    exact mem_filter.mpr ⟨(hMd _).mpr ⟨hu.mul hv, (hu.natDegree_mul hv).trans hd⟩,
      (modByMonic_eq_zero_iff_dvd (hu.mul hv)).mpr (mul_dvd_mul hu' hv')⟩
  · intro z hz w hw he
    obtain ⟨⟨hu,hu'⟩,_,hv'⟩ := (hpair z).mp (mem_filter.mp hz).1
    obtain ⟨⟨hj,hj'⟩,_,hk'⟩ := (hpair w).mp (mem_filter.mp hw).1
    obtain ⟨h₁,h₂⟩ := monic_split_unique hc hu hu' hv' hj hj' hk' he
    exact Prod.ext h₁ h₂
  · intro D hd
    obtain ⟨hm,hd'⟩ := mem_filter.mp hd
    obtain ⟨hD,hD'⟩ := (hMd D).mp hm
    obtain ⟨u,v,hu,hu',hv,hv',rfl⟩ := monic_split_exists ha hf hD
      ((modByMonic_eq_zero_iff_dvd hD).mp hd')
    exact ⟨(u,v), mem_filter.mpr ⟨(hpair _).mpr ⟨⟨hu,hu'⟩,hv,hv'⟩,
      (hu.natDegree_mul hv).symm.trans hD'⟩, rfl⟩
  · intro z hz
    obtain ⟨⟨hu,hu'⟩,hv,hv'⟩ := (hpair z).mp (mem_filter.mp hz).1
    exact (mu05_split hmu hc hs hu hu' hv hv').symm

/-- For a fixed U, the inner sum is over the still-variable squarefree divisors V.
The equality of the degree sum avoids truncating subtraction when deg U > d. -/
theorem mu05_sum (hmu : IsMobius3 mu) (ha : a.Monic) (hf : F.Monic)
    (hc : IsCoprime a F) (hs : Squarefree F) {d : ℕ} {Md : Finset R3}
    (hMd : ∀ D, D ∈ Md ↔ D.Monic ∧ D.natDegree = d) :
    (∑ D ∈ Md.filter (fun D => (a*F) %ₘ D = 0), mu ((a*F) /ₘ D)) =
      (∑ U ∈ monicDivisors05 a, mu (a /ₘ U) *
        ∑ V ∈ (monicDivisors05 F).filter (fun V => U.natDegree + V.natDegree = d),
          mu V) * mu F := by
  rw [mu05_sum_pairs hmu ha hf hc hs hMd, sum_filter, sum_product, sum_mul]
  refine sum_congr rfl fun U _ => ?_
  rw [mul_sum, sum_mul, sum_filter]

end Chowla05

namespace Chowla05
open Chowla02 Finset Polynomial
open scoped Classical

/-- Separate the fixed divisor U from the moving divisor V, retaining V in a
prescribed monic box. Filtering U first avoids introducing a spurious V = 1
when the fixed part already has degree greater than d. -/
theorem mu05_sum_box {a F : R3} {mu : R3 → ℤ} (hmu : IsMobius3 mu)
    (ha : a.Monic) (hf : F.Monic) (hc : IsCoprime a F) (hs : Squarefree F)
    {d : ℕ} {Md : Finset R3} (hMd : ∀ D, D ∈ Md ↔ D.Monic ∧ D.natDegree = d)
    (T : ℕ → Finset R3) (hT : ∀ k V, V ∈ T k ↔ V.Monic ∧ V.natDegree = k) :
    (∑ D ∈ Md.filter (fun D => (a*F) %ₘ D = 0), mu ((a*F) /ₘ D)) =
      (∑ U ∈ (monicDivisors05 a).filter (fun U => U.natDegree ≤ d), mu (a /ₘ U) *
        ∑ V ∈ (T (d-U.natDegree)).filter (fun V => V ∣ F), mu V) * mu F := by
  rw [mu05_sum hmu ha hf hc hs hMd, sum_filter (p := fun U : R3 => U.natDegree ≤ d)]
  congr 1
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : U.natDegree ≤ d
  · rw [ite_eq_left hu]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext V
    rw [mem_filter, mem_monicDivisors05 hf.ne_zero, mem_filter, hT]
    constructor
    · rintro ⟨⟨hm,hv⟩,hd⟩
      exact ⟨⟨hm, by omega⟩, hv⟩
    · rintro ⟨⟨hm,hd⟩,hv⟩
      exact ⟨⟨hm,hv⟩, by omega⟩
  · rw [ite_eq_right hu]
    have hempty : (monicDivisors05 F).filter (fun V => U.natDegree + V.natDegree = d) = ∅ := by
      refine filter_eq_empty_iff.mpr fun V _ => ?_
      omega
    rw [hempty, sum_empty, mul_zero]

end Chowla05

/- Affine05 -/
/-! Exact affine parametrization of the two divisor conditions in Task05.
    The reindexing is valid for every complex weight, including the coprimality indicator.
    See OurGoldbachProofs (2026), fq-char3-exp-two-point-chowla, MIT, LICENSE.upstream. -/
namespace Chowla05
open Chowla02 Polynomial Finset

theorem affine05_box (N : ℕ) :
    ∃ MA : Finset R3, ∀ x, x ∈ MA ↔ x.Monic ∧ x.natDegree = N := by
  let _ := boxFintype N
  let _ : Fintype {x : R3 // x.Monic ∧ x.natDegree = N} :=
    Fintype.ofEquiv _ (monicEquivDegreeLT N).symm
  refine ⟨univ.image (fun x : {x : R3 // x.Monic ∧ x.natDegree = N} => x.val), ?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨u, _, rfl⟩ := mem_image.mp h
    exact u.property
  · intro hx
    exact mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩

variable {n d e : ℕ} {Mn MA : Finset R3} {D M a b h : R3} {lam : ZMod 3}

theorem affine05_coprime (hDM : IsCoprime D M) (hl : lam = 1 ∨ lam = -1) :
    IsCoprime M (C lam * D) := by
  have hl' : lam ≠ 0 := by rcases hl with rfl | rfl <;> decide
  exact (isCoprime_mul_unit_left_right ((isUnit_iff_ne_zero.mpr hl').map C) M D).mpr hDM.symm

/-- Reduce the first intercept modulo the monic second modulus. This may
be the constant polynomial 1, in which case the remainder is zero. -/
theorem affine05_offsets (hM : M.Monic) (hDM : IsCoprime D M) (hl : lam = 1 ∨ lam = -1)
    (h : R3) : ∃ a b : R3, a.degree < M.degree ∧ M * b = C lam * D * a + h := by
  obtain ⟨v, u, huv⟩ := affine05_coprime hDM hl
  let p := -u * h
  have hdvd : M ∣ C lam * D * (p %ₘ M) + h := by
    have heq : C lam * D * (p %ₘ M) + h =
        C lam * D * (p %ₘ M - p) + (v * M + u * (C lam * D)) * h - u * (C lam * D) * h := by
      rw [huv]
      unfold p
      ring
    rw [heq, add_sub_assoc, add_mul, add_sub_cancel_right]
    exact dvd_add ((dvd_modByMonic_sub p M).mul_left _) ((dvd_mul_left M v).mul_right h)
  obtain ⟨b, hb⟩ := hdvd
  exact ⟨p %ₘ M, b, degree_modByMonic_lt p hM, hb.symm⟩

theorem affine05_shift (hab : M * b = C lam * D * a + h) (x : R3) :
    C lam * (D * (M * x + a)) + h = M * (C lam * D * x + b) := by
  rw [mul_add M _ b, hab]
  ring

theorem affine05_box_iff (hde : d + e ≤ n)
    (hMn : ∀ f, f ∈ Mn ↔ f.Monic ∧ f.natDegree = n)
    (hMA : ∀ x, x ∈ MA ↔ x.Monic ∧ x.natDegree = n - d - e)
    (hD : D.Monic) (hd : D.natDegree = d) (hM : M.Monic) (he : M.natDegree = e)
    (ha : a.degree < M.degree) (x : R3) : D * (M * x + a) ∈ Mn ↔ x ∈ MA := by
  rw [hMn, hMA]
  have ha' : a.degree < (↑(n - d) : WithBot ℕ) := by
    rw [degree_eq_natDegree hM.ne_zero, he] at ha
    have he' : e ≤ n - d := by omega
    exact ha.trans_le (WithBot.coe_le_coe.mpr he')
  constructor
  · rintro ⟨hf, hf'⟩
    have hu := hD.of_mul_monic_left hf
    rw [hD.natDegree_mul hu, hd] at hf'
    have hu' : (M * x + a).natDegree = n - d := by omega
    have hl : a.degree < (M * x + a).degree := by
      rw [degree_eq_natDegree hu.ne_zero, hu']
      exact ha'
    have ht := hu.sub_of_left hl
    have ht' : (M * x + a - a).natDegree = n - d := by
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt, hu']
      rwa [degree_neg]
    rw [add_sub_cancel_right] at ht ht'
    have hx := hM.of_mul_monic_left ht
    rw [hM.natDegree_mul hx, he] at ht'
    exact ⟨hx, by omega⟩
  · rintro ⟨hx,hx'⟩
    have ht := hM.mul hx
    have ht' : (M * x).natDegree = n - d := by
      rw [hM.natDegree_mul hx, he, hx']
      omega
    have hl : a.degree < (M * x).degree := by
      rw [degree_eq_natDegree ht.ne_zero, ht']
      exact ha'
    refine ⟨hD.mul (ht.add_of_left hl), ?_⟩
    rw [hD.natDegree_mul (ht.add_of_left hl), hd, natDegree_add_eq_left_of_degree_lt hl, ht']
    omega


theorem affine05_rows (hde : d + e ≤ n)
    (hMn : ∀ f, f ∈ Mn ↔ f.Monic ∧ f.natDegree = n)
    (hMA : ∀ x, x ∈ MA ↔ x.Monic ∧ x.natDegree = n - d - e)
    (hD : D.Monic) (hd : D.natDegree = d) (hM : M.Monic) (he : M.natDegree = e)
    (ha : a.degree < M.degree) (hab : M * b = C lam * D * a + h)
    (hshift : ∀ f ∈ Mn, C lam * f + h ∈ Mn) :
    ∀ x ∈ MA, (M * x + a).Monic ∧ (M * x + a).natDegree = n - d ∧
      (C lam * D * x + b).Monic ∧ (C lam * D * x + b).natDegree = n - e := by
  intro x hx
  have hf := (affine05_box_iff hde hMn hMA hD hd hM he ha x).mpr hx
  have hg := hshift _ hf
  rw [affine05_shift hab] at hg
  obtain ⟨hu, hu'⟩ := (hMn _).mp hf
  obtain ⟨hv, hv'⟩ := (hMn _).mp hg
  have hu₀ := hD.of_mul_monic_left hu
  have hv₀ := hM.of_mul_monic_left hv
  rw [hD.natDegree_mul hu₀, hd] at hu'
  rw [hM.natDegree_mul hv₀, he] at hv'
  exact ⟨hu₀, by omega, hv₀, by omega⟩

/-- Reindex the exact double-divisibility fiber without taking absolute values. -/
theorem affine05_reindex (hde : d + e ≤ n)
    (hMn : ∀ f, f ∈ Mn ↔ f.Monic ∧ f.natDegree = n)
    (hMA : ∀ x, x ∈ MA ↔ x.Monic ∧ x.natDegree = n - d - e)
    (hD : D.Monic) (hd : D.natDegree = d) (hM : M.Monic) (he : M.natDegree = e)
    (hDM : IsCoprime D M) (hl : lam = 1 ∨ lam = -1)
    (ha : a.degree < M.degree) (hab : M * b = C lam * D * a + h)
    (W : R3 → R3 → R3 → ℂ) :
    ∑ f ∈ Mn.filter (fun f => f %ₘ D = 0 ∧ (C lam * f + h) %ₘ M = 0),
      W f (f /ₘ D) ((C lam * f + h) /ₘ M) =
    ∑ x ∈ MA, W (D * (M * x + a)) (M * x + a) (C lam * D * x + b) := by
  have hm := affine05_box_iff hde hMn hMA hD hd hM he ha
  symm
  refine sum_bij (fun x _ => D * (M * x + a)) ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨(hm x).mpr hx, ?_, ?_⟩
    · exact (modByMonic_eq_zero_iff_dvd hD).mpr (dvd_mul_right _ _)
    · rw [affine05_shift hab]
      exact (modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right _ _)
  · intro x _ y _ hxy
    exact mul_left_cancel₀ hM.ne_zero (add_right_cancel (mul_left_cancel₀ hD.ne_zero hxy))
  · intro f hf
    obtain ⟨hf', h₁, h₂⟩ := mem_filter.mp hf
    obtain ⟨u, rfl⟩ := (modByMonic_eq_zero_iff_dvd hD).mp h₁
    have hv : M ∣ C lam * D * (u - a) := by
      rw [mul_sub, mul_assoc (C lam) D u, ← add_sub_add_right_eq_sub _ _ h]
      exact dvd_sub ((modByMonic_eq_zero_iff_dvd hM).mp h₂) ⟨b, hab.symm⟩
    obtain ⟨x, hx⟩ := (affine05_coprime hDM hl).dvd_of_dvd_mul_left hv
    have heq : D * (M * x + a) = D * u := by rw [← hx, sub_add_cancel]
    exact ⟨x, (hm x).mp (by rwa [heq]), heq⟩
  · intro x _
    rw [affine05_shift hab, mul_divByMonic_cancel_left _ hD, mul_divByMonic_cancel_left _ hM]


/-- The character after the linear substitution is still an arbitrary unitary
additive character as far as the hypotheses of Task02 are concerned. -/
theorem affine05_character (D M : R3) (ψ : R3 → ℂ) (hψ₀ : ψ 0 = 1)
    (hψ : ∀ u v, ψ (u + v) = ψ u * ψ v) (hu : ∀ u, ‖ψ u‖ = 1) :
    let χ := fun x => ψ (D * M * x)
    χ 0 = 1 ∧ (∀ u v, χ (u + v) = χ u * χ v) ∧ ∀ u, ‖χ u‖ = 1 := by
  exact ⟨by simpa only [mul_zero] using hψ₀, fun u v => by
    dsimp
    rw [mul_add, hψ], fun _ => hu _⟩

theorem affine05_normalize (hde : d + e ≤ n) (z : ℂ) (S : ℂ) :
    ((3 : ℂ) ^ n)⁻¹ * (z * S) =
      ((3 : ℂ) ^ (d + e))⁻¹ * (z * (((3 : ℂ) ^ (n - d - e))⁻¹ * S)) := by
  have hp : (3 : ℂ) ^ n = (3 : ℂ) ^ (d + e) * (3 : ℂ) ^ (n - d - e) := by
    rw [← pow_add, show d + e + (n - d - e) = n by omega]
  rw [hp, mul_inv_rev]
  ring

/-- Exact normalized affine sum. The two powers in the right hand side
account for the density of the divisor pair and the size of the progression.
The indicator is retained as a complex weight at the original polynomial. -/
theorem affine05_sum (hde : d + e ≤ n)
    (hMn : ∀ f, f ∈ Mn ↔ f.Monic ∧ f.natDegree = n)
    (hMA : ∀ x, x ∈ MA ↔ x.Monic ∧ x.natDegree = n - d - e)
    (hD : D.Monic) (hd : D.natDegree = d) (hM : M.Monic) (he : M.natDegree = e)
    (hDM : IsCoprime D M) (hl : lam = 1 ∨ lam = -1)
    (hshift : ∀ f ∈ Mn, C lam * f + h ∈ Mn)
    (mu : R3 → ℤ) (copInd ψ : R3 → ℂ) (hψ : ∀ u v, ψ (u + v) = ψ u * ψ v) :
    ∃ a b f₀ : R3, M * b = C lam * D * a + h ∧
      (∀ x ∈ MA, (M * x + a).Monic ∧ (M * x + a).natDegree = n - d ∧
        (C lam * D * x + b).Monic ∧ (C lam * D * x + b).natDegree = n - e) ∧
      ((3 : ℂ) ^ n)⁻¹ *
        (∑ f ∈ Mn.filter (fun f => f %ₘ D = 0 ∧ (C lam * f + h) %ₘ M = 0),
          ψ (f - X ^ n) * copInd f * (mu (f /ₘ D) : ℂ) * (mu ((C lam * f + h) /ₘ M) : ℂ)) =
      ((3 : ℂ) ^ (d + e))⁻¹ * (ψ (f₀ - X ^ n) *
        (((3 : ℂ) ^ (n - d - e))⁻¹ *
          ∑ x ∈ MA, ψ (D * M * (x - X ^ (n - d - e))) * copInd (D * (M * x + a)) *
            (mu (M * x + a) : ℂ) * (mu (C lam * D * x + b) : ℂ))) := by
  obtain ⟨a, b, ha, hab⟩ := affine05_offsets hM hDM hl h
  let f₀ := D * (M * X ^ (n - d - e) + a)
  refine ⟨a, b, f₀, hab, affine05_rows hde hMn hMA hD hd hM he ha hab hshift, ?_⟩
  have hs := affine05_reindex hde hMn hMA hD hd hM he hDM hl ha hab
    (fun f u v => ψ (f - X ^ n) * copInd f * (mu u : ℂ) * (mu v : ℂ))
  rw [hs, ← affine05_normalize hde]
  apply congrArg (fun z : ℂ => ((3 : ℂ) ^ n)⁻¹ * z)
  rw [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro x _
  have hx : D * (M * x + a) - X ^ n =
      (f₀ - X ^ n) + D * M * (x - X ^ (n - d - e)) := by unfold f₀; ring
  rw [hx, hψ]
  ring

end Chowla05
