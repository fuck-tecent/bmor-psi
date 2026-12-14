import Mathlib
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Framework

/-
Choose a surviving controller, promote failed offers and keep deep requests away from exceptional slices.
-/

section

open Finset

namespace E611

private lemma controller_count {C : Type} [Fintype C] [Nonempty C] {N : ℕ}
    (h : Fintype.card C ≤ N) :
    N ≤ Fintype.card (C × Fin (N / Fintype.card C + 1)) ∧
      Fintype.card (C × Fin (N / Fintype.card C + 1)) ≤ 2 * N := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_add, Nat.mul_one]
  have := Nat.div_add_mod N (Fintype.card C)
  have := Nat.mod_lt N (Fintype.card_pos (α := C))
  omega

private lemma controller_outside {U : Type} [Fintype U] {N R : ℕ}
    (hn : 0 < N) (hu : N ≤ Fintype.card U) (f : U → ℕ)
    (hs : 4 * R * (∑ k, f k) ≤ N * Fintype.card U)
    (Y : Finset U) (hy : 4 * Y.card ≤ N) :
    ∃ k : U, k ∉ Y ∧ R * f k ≤ N := by
  classical
  by_contra! h
  have hc : Fintype.card U < 4 * (univ \ Y).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  have hl : (univ \ Y).card * N ≤ R * (∑ k, f k) := by
    calc
      _ = ∑ _k ∈ univ \ Y, N := by simp
      _ ≤ ∑ k ∈ univ \ Y, R * f k :=
        sum_le_sum fun k hk => (h k (mem_sdiff.mp hk).2).le
      _ ≤ ∑ k, R * f k := sum_le_sum_of_subset (subset_univ _)
      _ = _ := (mul_sum _ _ _).symm
  apply (Nat.mul_lt_mul_of_pos_right hc hn).not_ge
  calc
    _ = 4 * ((univ \ Y).card * N) := Nat.mul_assoc _ _ _
    _ ≤ 4 * (R * (∑ k, f k)) := Nat.mul_le_mul_left 4 hl
    _ ≤ _ := by rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card U)]; exact hs

private lemma controller_sum {C : Type} [Fintype C] {N R : ℕ}
    (f : C → ℕ) (hs : 4 * R * (∑ c, f c) ≤ N * Fintype.card C) (t : ℕ) :
    4 * R * (∑ k : C × Fin t, f k.1) ≤ N * Fintype.card (C × Fin t) := by
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  calc
    _ = t * (4 * R * ∑ c, f c) := by ring
    _ ≤ t * (N * Fintype.card C) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

section
variable {J m d M : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]
  {D : Device J m d L} (P : Catalog D M) (X : Finset (Token (height J m) d M))

private lemma controller_excluded (e : Dir d) (b : Bool) :
    (Catalog.excluded X e b).card ≤ X.card := by
  apply card_le_card_of_injOn (fun i => (shade e b, Sum.inr i))
  · intro i hi
    exact (mem_filter.mp hi).2
  intro i _ j _ h
  simpa using h

-- A covered row and context arise from at least one lost path on that sheet.
private lemma controller_patch :
    (∑ c, (P.patch X c).card) ≤ ∑ e, (visits (P.missing X e)).card := by
  classical
  let g : (Σ _ : Dir d, Path J L) → (Σ _ : Ctx L, Row (height J m)) :=
    fun p => ⟨p.2.2, p.1.1, p.2.1⟩
  let A := univ.sigma fun e => visits (P.missing X e)
  have h : univ.sigma (P.patch X) ⊆ A.image g := by
    rintro ⟨c,r⟩ hr
    obtain ⟨i,hi⟩ := (mem_filter.mp (mem_sigma.mp hr).2).2
    exact mem_image.mpr ⟨⟨(r.1,i),(r.2,c)⟩, mem_sigma.mpr ⟨mem_univ _,hi⟩,rfl⟩
  rw [← card_sigma, ← card_sigma]
  exact (card_le_card h).trans card_image_le

variable [∀ i, Nonempty (L i)]

private lemma controller_budget {R : ℕ} {β : ℝ} (hb : 4 * 32 * (d : ℝ) * R * β ≤ 1)
    (hrel : P.reliable β) (hx : X.card ≤ 2^height J m) :
    4 * R * (∑ c, (P.patch X c).card) ≤ 2^height J m * Fintype.card (Ctx L) := by
  let N : ℕ := 2^height J m
  have hc : Fintype.card (Path J L) = N * Fintype.card (Ctx L) := by
    simp [Path, Bits, N]
  have hpos : 0 < (Fintype.card (Path J L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have he (e : Dir d) :
      ((visits (P.missing X e)).card : ℝ) ≤ β * (Fintype.card (Path J L) : ℝ) := by
    apply le_of_lt
    apply (div_lt_iff₀ hpos).mp
    exact hrel e (Catalog.excluded X e) (fun b => (controller_excluded X e b).trans hx)
  have hs : ((∑ c, (P.patch X c).card : ℕ) : ℝ) ≤
      32 * (d : ℝ) * (β * ((N : ℝ) * Fintype.card (Ctx L))) := by
    calc
      _ ≤ ((∑ e, (visits (P.missing X e)).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr (controller_patch P X)
      _ ≤ ∑ _e : Dir d, β * (Fintype.card (Path J L) : ℝ) := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun e _ => he e
      _ = _ := by rw [hc]; simp [Dir, Sheet]
  have h : (4 : ℝ) * R * ((∑ c, (P.patch X c).card : ℕ) : ℝ) ≤
      (N : ℝ) * Fintype.card (Ctx L) := by
    calc
      _ ≤ 4 * R * (32 * (d : ℝ) * (β * ((N : ℝ) * Fintype.card (Ctx L)))) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (4 * 32 * (d : ℝ) * R * β) * ((N : ℝ) * Fintype.card (Ctx L)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hb
  exact_mod_cast h

end

theorem hasControl : HasControl := by
  intro J m d M L _ _ D P hc R β _ _ hb hrel
  let t := 2^height J m / Fintype.card (Ctx L) + 1
  let U := Ctx L × Fin t
  obtain ⟨hu,hu'⟩ := controller_count hc
  refine ⟨U, inferInstance, Prod.fst, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact hu'
  intro X hx Y hy
  have hs := controller_sum (fun c => (P.patch X c).card) (controller_budget P X hb hrel hx) t
  exact controller_outside (by positivity) hu (fun k : U => (P.patch X k.1).card) hs Y hy

end E611

end

section

open Finset

namespace E611

variable {J m d M : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]
  {D : Device J m d L} {P : Catalog D M}
  {X : Finset (Token (height J m) d M)} {c : Ctx L} {x : Node (height J m)}

private theorem holes_size (X : Finset (Token (height J m) d M)) :
    (Catalog.holes X).card ≤ X.card := by
  let rowOf : Token (height J m) d M → Row (height J m) :=
    fun z => (z.1.1, Sum.elim id (fun _ => fun _ => false) z.2)
  have h : Catalog.holes X ⊆ X.image rowOf := by
    intro r hr
    unfold Catalog.holes at hr
    obtain ⟨i,b,hb⟩ := (mem_filter.mp hr).2
    exact mem_image.mpr ⟨_, hb, rfl⟩
  exact (card_le_card h).trans card_image_le

private theorem tip_access (P : Catalog D M) (c : Ctx L) (i : Fin d)
    (ht : Tip x) (hd : Disjoint (rows x) (Catalog.holes X)) :
    P.available X c x i := by
  obtain ⟨u, hu⟩ := ht
  have hr : (x.1,u) ∈ rows x := mem_rows.mpr ⟨rfl, by rw [hu]; exact mem_singleton_self _⟩
  have free (b : Bool) : (shade (x.1,i) b, Sum.inl u) ∉ X := by
    intro h
    apply disjoint_left.mp hd hr
    unfold Catalog.holes
    exact mem_filter.mpr ⟨mem_univ _, i, b, h⟩
  exact ⟨Sum.inl u, Sum.inl u, rfl, free false, free true, hu, hu⟩

private theorem surviving_pair {e : Dir d} {z : Cell J L} (hz : z ∉ P.missing X e) :
    ∃ v w, P.link e z v w ∧
      (shade e false, Sum.inr v) ∉ X ∧ (shade e true, Sum.inr w) ∉ X := by
  have h : ∃ v w, P.link e z v w ∧
      v ∉ Catalog.excluded X e false ∧ w ∉ Catalog.excluded X e true := by
    classical
    by_contra hn
    apply hz
    unfold Catalog.missing lost
    exact mem_filter.mpr ⟨mem_univ _, hn⟩
  obtain ⟨v, w, hlink, hv, hw⟩ := h
  unfold Catalog.excluded at hv hw
  exact ⟨v, w, hlink, fun h' => hv (mem_filter.mpr ⟨mem_univ _, h'⟩),
    fun h' => hw (mem_filter.mpr ⟨mem_univ _, h'⟩)⟩

/- The cell fixes the depth, and any one path gives both the key
   and a representative of the cylinder at that depth. -/
private theorem show_offer {t : Kind d} {v : Fin M} {z : Cell J L}
    {u : Bits (height J m)} {B : Finset (Bits (height J m))}
    (ho : z ∈ offers D t (P.draw t v)) (hv : (u,c) ∈ z.via)
    (he : B = cyl (dep J z.ind.1 z.ind.2) u) :
    P.showAt c (t, Sum.inr v) B := by
  obtain ⟨s, rfl⟩ := mem_offers.mp ho
  obtain ⟨ht, hk⟩ := own_mem.mp hv
  exact ⟨s, hk, he.trans (cyl_eq ht).symm⟩

private theorem mid_access (i : Fin d) (hm : Mid (unitSize J 0) x)
    (hn : ¬ rows x ⊆ P.patch X c) : P.available X c x i := by
  obtain ⟨r, hr, hfree⟩ := not_subset.mp hn
  obtain ⟨hs, hu⟩ := mem_rows.mp hr
  obtain ⟨h, ha, hb, u, he⟩ := hm
  obtain ⟨k, a, hd⟩ := dep_complete ha hb
  let z := here k a (r.2,c)
  have hv : (r.2,c) ∈ z.via := mem_box.mpr (Same.refl k a (r.2,c))
  have hc : x.2 = cyl (dep J z.ind.1 z.ind.2) r.2 := by
    change x.2 = cyl (dep J k a) r.2
    rw [hd, he]
    rw [he] at hu
    exact cyl_eq hu
  have hz : z ∉ P.missing X (x.1,i) := by
    classical
    intro hmiss
    apply hfree
    unfold Catalog.patch
    refine mem_filter.mpr ⟨mem_univ _, i, ?_⟩
    rw [hs]
    exact mem_visits.mpr ⟨z, hmiss, hv⟩
  obtain ⟨v, w, hl, hv', hw'⟩ := surviving_pair hz
  obtain ⟨ho, ho'⟩ := (P.legal (x.1,i)).1 z v w hl
  exact ⟨Sum.inr v, Sum.inr w, ⟨z, hl, r.2, hv⟩, hv', hw',
    show_offer (P := P) ho hv hc, show_offer (P := P) ho' hv hc⟩

theorem hasAccess : HasAccess := by
  intro J m d M L _ D P X
  refine ⟨holes_size X, ?_⟩
  intro c x i h
  rcases h with ⟨ht, hd⟩ | ⟨hm, hn⟩
  · exact tip_access P c i ht hd
  · exact mid_access i hm hn

end E611

end

section

open Finset

namespace E611
namespace Ban

variable {H d r : ℕ} {p : Fin d → Equiv.Perm (Bits H)} {E : Finset (Bits H)}

def forbidden (p : Fin d → Equiv.Perm (Bits H)) (E : Finset (Bits H)) : Finset (Bits H) :=
  E ∪ ((univ : Finset (Fin d × Fin d)) ×ˢ E).image
    (fun z => (p z.1.1).symm (p z.1.2 z.2))

theorem card_forbidden (p : Fin d → Equiv.Perm (Bits H)) (E : Finset (Bits H)) :
    (forbidden p E).card ≤ (1 + d*d) * E.card := by
  unfold forbidden
  refine (card_union_le _ _).trans ?_
  rw [Nat.add_mul, one_mul]
  apply Nat.add_le_add_left
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin]

theorem mem_forbidden {x : Bits H} :
    x ∈ forbidden p E ↔ x ∈ E ∨ ∃ i j, (p j).symm (p i x) ∈ E := by
  rw [forbidden, mem_union, mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨⟨⟨i,j⟩,y⟩, hy, rfl⟩
    refine ⟨i, j, ?_⟩
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact (mem_product.mp hy).2
  · rintro ⟨i, j, hy⟩
    refine ⟨((i,j), (p j).symm (p i x)), mem_product.mpr ⟨mem_univ _, hy⟩, ?_⟩
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem whole (hp : ∀ i, Preserves (p i))
    (hE : ∀ x ∈ E, ∀ y, Agree r x y → y ∈ E)
    (x : Bits H) (hx : x ∈ forbidden p E) : cyl r x ⊆ forbidden p E := by
  intro y hy
  have ha := mem_cyl.mp hy
  rw [mem_forbidden] at hx ⊢
  rcases hx with h | ⟨i,j,h⟩
  · exact Or.inl (hE x h y ha)
  exact Or.inr ⟨i, j, hE _ h _ (((hp j).symm r _ _).mp ((hp i r x y).mp ha))⟩

theorem away {x : Node H} (hx : Disjoint x.2 (forbidden p E)) : Away p E x := by
  have hd := disjoint_left.mp hx
  constructor
  · exact disjoint_left.mpr fun _ ha hb => hd ha (mem_forbidden.mpr (Or.inl hb))
  intro i j
  apply disjoint_left.mpr
  intro z hz he
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  obtain ⟨b, hb, h⟩ := mem_image.mp he
  apply hd ha
  refine mem_forbidden.mpr (Or.inr ⟨i,j,?_⟩)
  rwa [← h, Equiv.symm_apply_apply]

theorem exclude {A h : ℕ} {x : Node H} {a : Bits H} (hr : A ≤ r) (hrA : r + A ≤ H)
    (hlt : r < h) (hh : h ≤ H) (hx : x.2 = cyl h a)
    (hE : ∀ z ∈ E, cyl r z ⊆ E)
    (hmax : ∀ y, Mid A y → rows y ⊆ (univ : Finset Sheet) ×ˢ E →
      rows x ⊆ rows y → (rows y).card ≤ (rows x).card) :
    Disjoint x.2 E := by
  apply disjoint_left.mpr
  intro z hz he
  let y : Node H := (x.1, cyl r z)
  have hy : Mid A y := ⟨r, hr, hrA, z, rfl⟩
  have hyE : rows y ⊆ (univ : Finset Sheet) ×ˢ E := by
    intro w hw
    exact mem_product.mpr ⟨mem_univ _, hE z he (mem_rows.mp hw).2⟩
  have hsub : x.2 ⊆ cyl r z := by
    rw [hx] at hz ⊢
    rw [cyl_eq hz]
    exact cyl_sub hlt.le (mem_cyl_self _ _)
  have hxy : rows x ⊆ rows y := by
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := mem_rows.mp hw
    exact mem_rows.mpr ⟨hw₁, hsub hw₂⟩
  have hsize := hmax y hy hyE hxy
  rw [rows_card, rows_card, hx] at hsize
  change (cyl r z).card ≤ (cyl h a).card at hsize
  rw [cyl_card (hlt.le.trans hh) z, cyl_card hh a] at hsize
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show H - h < H - r by omega)).not_ge hsize

end Ban

open Ban in
theorem hasBan : HasBan := by
  intro J m d L D c hm p hp
  let r := unitSize J m - 1
  have hlow : unitSize J 0 ≤ r := by
    have := unit_strict J hm
    unfold r
    omega
  have hhigh : r + unitSize J 0 ≤ height J m := by
    unfold r height
    omega
  have hwhole : ∀ x ∈ marked D c, ∀ y, Agree r x y → y ∈ marked D c := by
    intro x hx y hxy
    obtain ⟨i, hi, hs⟩ := mem_biUnion.mp hx
    have hi' : unitSize J i.val ≤ r := by
      have := unit_strict J i.isLt
      unfold r
      omega
    exact mem_biUnion.mpr ⟨i, hi, D.slice_whole i (c i) x y hs (hxy.mono hi')⟩
  refine ⟨(univ : Finset Sheet) ×ˢ forbidden p (marked D c), ?_, ?_⟩
  · rw [card_product, card_univ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 32 (card_forbidden p (marked D c))
  intro x hmax h a hx hh hdeep
  have hlt : r < h := by
    have := unit_pos J m
    unfold r
    omega
  exact away (exclude hlow hhigh hlt hh hx (whole hp hwhole) hmax)

end E611

end
