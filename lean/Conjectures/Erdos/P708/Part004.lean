import Conjectures.Erdos.P708.Part003

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- ClassifiedRows.lean
section
namespace Erdos708.ClassifiedRows
open Finset Erdos708.RowPlan Erdos708.TwoReservedRows Erdos708.OccupiedSeedCapRepair
private theorem listify (S : Finset ℕ) (m : ℕ → Finset ℤ) :
    ∃ l : List (Finset ℤ), ∃ e : ↥S ≃ Fin l.length,
      l.length = S.card ∧ ∀ i : ↥S, l.get (e i) = m i := by
  let u := Fintype.equivFin ↥S
  let f := fun j ↦ m (u.symm j)
  let l := List.ofFn f
  have he : Fintype.card ↥S = l.length := (List.length_ofFn).symm
  refine ⟨l, u.trans (finCongr he), he.symm.trans (Fintype.card_coe _), ?_⟩
  intro i
  change (List.ofFn f).get _ = _
  rw [List.get_ofFn]
  change m (u.symm (u i)) = m i
  rw [Equiv.symm_apply_apply]
structure Split (rows H : Finset ℕ) (K W : ℕ) where
  d : ℕ → ℕ
  e : ℕ → ℕ
  r : ℕ → ℕ
  product : ∀ x ∈ rows, d x * e x * r x = x
  hard : ∀ x ∈ H, x ∈ rows ∧ d x ≠ 1
  easy : ∀ x ∈ rows, d x ≠ 1 → x ∉ H → d x * K ≤ W
  dual : ∀ x ∈ rows, e x ≠ 1 → d x ≠ 1 ∧ x ∉ H ∧ r x = 1 ∧ e x * (2*K-2) ≤ W
  low : ∀ x ∈ rows, d x = 1 → (r x).primeFactors.card ≤ 2
  single : ∀ x ∈ rows, d x ≠ 1 → (r x).primeFactors.card ≤ 1
namespace Split
variable {rows H : Finset ℕ} {K W : ℕ} (s : Split rows H K W)
def paid := rows.filter (fun x ↦ s.d x ≠ 1)
def first := s.paid \ H
def second := rows.filter (fun x ↦ s.e x ≠ 1)
def factors (u : ℕ × Bool) := if u.2 then s.e u.1 else s.d u.1
theorem cost (x : ℕ) (hx : x ∈ rows) :
    ((univ : Finset Bool).filter (fun i ↦ s.factors (x,i) ≠ 1)).card +
      (s.r x).primeFactors.card ≤ 2 := by
  have hu : (univ : Finset Bool) = {false,true} := by decide
  rw [hu]
  by_cases he : s.e x = 1
  · by_cases hd : s.d x = 1
    · simpa [factors, hd, he] using s.low x hx hd
    · have hl := s.single x hx hd
      simp [Finset.filter_insert, Finset.filter_singleton, factors, hd, he]
      omega
  · obtain ⟨hd,_,hr,_⟩ := s.dual x hx he
    simp [Finset.filter_insert, Finset.filter_singleton, factors, hd, he, hr]
theorem second_first : s.second ⊆ s.first := by
  intro x hx
  obtain ⟨hrow,he⟩ := mem_filter.mp hx
  obtain ⟨hd,hn,_,_⟩ := s.dual x hrow he
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hrow,hd⟩,hn⟩
theorem paid_card : H.card + s.first.card = s.paid.card := by
  have hsub : H ⊆ s.paid := fun x hx ↦ mem_filter.mpr (s.hard x hx)
  rw [first, card_sdiff_of_subset hsub]
  have := card_le_card hsub
  omega
def addr : ↥H ⊕ (↥s.first ⊕ ↥s.second) → ℕ × Bool :=
  Sum.elim (fun i ↦ (i.val,false))
    (Sum.elim (fun i ↦ (i.val,false)) (fun i ↦ (i.val,true)))
theorem addr_injective : Function.Injective s.addr := by
  rintro (i|i|i) (j|j|j) he
  all_goals simp only [addr, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at he
  · exact congrArg Sum.inl (Subtype.ext he.1)
  · exact False.elim ((mem_sdiff.mp j.property).2 (he.1 ▸ i.property))
  · cases he.2
  · exact False.elim ((mem_sdiff.mp i.property).2 (he.1.symm ▸ j.property))
  · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext he.1))
  · cases he.2
  · cases he.2
  · cases he.2
  · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext he.1))
theorem addr_mem (i : ↥H ⊕ (↥s.first ⊕ ↥s.second)) :
    s.addr i ∈ active rows s.factors := by
  rw [mem_active]
  rcases i with i|i|i
  · exact s.hard _ i.property
  · exact mem_filter.mp (mem_sdiff.mp i.property).1
  · exact mem_filter.mp i.property
noncomputable def booking : (↥H ⊕ (↥s.first ⊕ ↥s.second)) ≃ ↥(active rows s.factors) :=
  Equiv.ofBijective (fun i ↦ ⟨s.addr i,s.addr_mem i⟩) (by
    constructor
    · intro i j he
      exact s.addr_injective (congrArg Subtype.val he)
    · rintro ⟨⟨x,j⟩,hx⟩
      obtain ⟨hrow,hne⟩ := mem_active.mp hx
      cases j
      · by_cases h : x ∈ H
        · exact ⟨Sum.inl ⟨x,h⟩,rfl⟩
        · exact ⟨Sum.inr (Sum.inl ⟨x,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hrow,hne⟩,h⟩⟩),rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨x,mem_filter.mpr ⟨hrow,hne⟩⟩),rfl⟩)
end Split
private theorem list_bounds {S : Finset ℕ} {L : ℤ} {W n : ℕ} {d : ℕ → ℕ}
    {l : List (Finset ℤ)} (e : ↥S ≃ Fin l.length)
    (he : ∀ i : ↥S, l.get (e i) = menu L W (d i))
    (hb : ∀ x ∈ S, 0 < d x ∧ d x * n ≤ W) :
    ∀ B ∈ l, B ⊆ signedSites L W ∧ n ≤ B.card := by
  intro B hB
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hB
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [he]
  obtain ⟨hd,hw⟩ := hb _ i.property
  exact ⟨filter_subset _ _, menu_card_ge_of_mul_le L W _ n hd hw⟩
theorem cover {D : Type} [DecidableEq D] (A H : Finset ℕ) (L : ℤ) (W K a b : ℕ)
    (hK : 2 ≤ K) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ W)
    (s : Split (A \ {a,b}) H K W) (hcount : s.paid.card ≤ K-2)
    (typeOf : ↥H → D) (modulus mult : D → ℕ)
    (hmod : ∀ i, modulus (typeOf i) = s.d i)
    (hcnt : ∀ d, ((univ : Finset ↥H).filter (fun i ↦ typeOf i = d)).card ≤ mult d)
    (hHall : ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ d ∈ S, mult d) ≤
        (S.biUnion (fun d ↦ menu L W (modulus d))).card) :
    ∃ X ⊆ signedSites L W, X.card ≤ 2*A.card-2 ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨l,u,hlen,hu⟩ := listify s.first (fun x ↦ menu L W (s.d x))
  obtain ⟨m,v,hmn,hv⟩ := listify s.second (fun x ↦ menu L W (s.e x))
  let bank := fun d ↦ menu L W (modulus d)
  have hn : ∀ x ∈ A \ ({a,b} : Finset ℕ), 0 < s.d x ∧ 0 < s.e x := by
    intro x hx
    have hp := (hA x (mem_sdiff.mp hx).1).1
    rw [← s.product x hx] at hp
    constructor
    · by_contra! h; rw [Nat.eq_zero_of_le_zero h,zero_mul,zero_mul] at hp; omega
    · by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_mul] at hp; omega
  have hF : ∀ B ∈ l, B ⊆ signedSites L W ∧ K ≤ B.card := by
    apply list_bounds (d := s.d) u hu
    intro x hx
    obtain ⟨hd,hnot⟩ := mem_sdiff.mp hx
    obtain ⟨hr,hd⟩ := mem_filter.mp hd
    exact ⟨(hn x hr).1, s.easy x hr hd hnot⟩
  have hS : ∀ B ∈ m, B ⊆ signedSites L W ∧ 2*K-2 ≤ B.card := by
    apply list_bounds (d := s.e) v hv
    intro x hx
    obtain ⟨hr,he⟩ := mem_filter.mp hx
    exact ⟨(hn x hr).2, (s.dual x hr he).2.2.2⟩
  let slots := (Equiv.refl ↥H).sumCongr (u.sumCongr v)
  let order := s.booking.symm.trans slots
  have pays : ∀ f : ↥(active (A \ {a,b}) s.factors), ∀ y ∈ menus typeOf bank l m (order f),
      (s.factors f : ℤ) ∣ y := by
    intro f y hy
    obtain ⟨i,rfl⟩ := s.booking.surjective f
    change y ∈ menus typeOf bank l m (slots (s.booking.symm (s.booking i))) at hy
    rw [Equiv.symm_apply_apply] at hy
    rcases i with i|i|i
    · change y ∈ menu L W (modulus (typeOf i)) at hy
      rw [hmod] at hy
      exact (mem_filter.mp hy).2
    · change y ∈ l.get (u i) at hy
      rw [hu] at hy
      exact (mem_filter.mp hy).2
    · change y ∈ m.get (v i) at hy
      rw [hv] at hy
      exact (mem_filter.mp hy).2
  have hcap : Fintype.card ↥H + l.length ≤ K-2 := by
    rwa [Fintype.card_coe, hlen, s.paid_card]
  have hparts : m.length ≤ l.length := by
    rw [hmn, hlen]
    exact card_le_card s.second_first
  exact RowPlan.cover A L W W K a b typeOf bank mult l m hK ha hb hab le_rfl hA hcap
    hparts (fun _ ↦ filter_subset _ _) hcnt hHall hF hS
    ⟨s.factors,s.r,s.product,order,pays,s.cost⟩
end Erdos708.ClassifiedRows
end

-- IntegerTangent.lean
section
namespace Erdos708.IntegerTangent
open Finset
theorem tangent (k d : ℕ) : 2*k*d + d ≤ d*d + k*(k+1) := by
  rw [Nat.mul_assoc, two_mul]
  by_cases h : d ≤ k
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm u d]
    omega
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ d by omega)
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm u k]
    omega
variable {D X : Type} [DecidableEq D] [DecidableEq X]
def bit (b : D → Finset X) (i : D) (x : X) : ℕ := if x ∈ b i then 1 else 0
def degree (S : Finset D) (b : D → Finset X) (x : X) : ℕ := ∑ i ∈ S, bit b i x
def pairs (S : Finset D) (b : D → Finset X) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (b i ∩ b j).card
omit [DecidableEq D] in
private theorem first (S : Finset D) (b : D → Finset X) :
    ∑ x ∈ S.biUnion b, degree S b x = ∑ i ∈ S, (b i).card := by
  unfold degree
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he : (S.biUnion b).filter (fun x ↦ x ∈ b i) = b i := by
    ext x
    exact ⟨fun hx ↦ (mem_filter.mp hx).2,
      fun hx ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hx⟩,hx⟩⟩
  simp only [bit, sum_boole, he, Nat.cast_id]
omit [DecidableEq D] in
private theorem cross (S : Finset D) (b : D → Finset X) (i j : D) (hi : i ∈ S) :
    ∑ x ∈ S.biUnion b, bit b i x * bit b j x = (b i ∩ b j).card := by
  have he : (S.biUnion b).filter (fun x ↦ x ∈ b i ∩ b j) = b i ∩ b j := by
    ext x
    exact ⟨fun hx ↦ (mem_filter.mp hx).2,
      fun hx ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hx).1⟩,hx⟩⟩
  have hb : ∀ x, bit b i x * bit b j x = if x ∈ b i ∩ b j then 1 else 0 := by
    intro x
    by_cases h : x ∈ b i <;> simp [bit,h]
  simp only [hb,sum_boole,he,Nat.cast_id]
private theorem second (S : Finset D) (b : D → Finset X) :
    ∑ x ∈ S.biUnion b, degree S b x * degree S b x =
      pairs S b + ∑ i ∈ S, (b i).card := by
  simp only [degree,sum_mul,mul_sum]
  rw [sum_comm, pairs, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have ho := sum_erase_add S (fun j ↦ (b i ∩ b j).card) hi
  rw [inter_self] at ho
  rw [ho]
  exact sum_congr rfl (fun j _ ↦ by simpa only [Nat.mul_comm] using cross S b i j hi)
theorem bound (S : Finset D) (b : D → Finset X) (k : ℕ) :
    2*k*(∑ i ∈ S, (b i).card) ≤ pairs S b + (S.biUnion b).card*(k*(k+1)) := by
  have h := sum_le_sum (s := S.biUnion b) (fun x _ ↦ tangent k (degree S b x))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum, first, second,
    sum_const_nat (m := k*(k+1)) (fun _ _ ↦ rfl)] at h
  omega
theorem screen (S : Finset D) (b : D → Finset X) (k T B need : ℕ)
    (hT : T ≤ ∑ i ∈ S, (b i).card) (hB : pairs S b ≤ B)
    (h : B + (need-1)*(k*(k+1)) < 2*k*T) :
    need ≤ (S.biUnion b).card := by
  by_contra! hn
  have hu := Nat.mul_le_mul_right (k*(k+1)) (show (S.biUnion b).card ≤ need-1 by omega)
  exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hT).trans
    ((bound S b k).trans (Nat.add_le_add hB hu)))) h
end Erdos708.IntegerTangent
end

-- HallFrontier.lean
section
namespace Erdos708.HallFrontier
open Finset Erdos708.TwoReservedRows Erdos708.OccupiedSeedCapRepair
theorem grid_upper (L : ℤ) (W d : ℕ) (hd : 0 < d) :
    (menu L W d).card ≤ (W + d - 1) / d := by
  rcases (menu L W d).eq_empty_or_nonempty with h|h
  · simp [h]
  let z := (menu L W d).min' h
  obtain ⟨hz,hzd⟩ := mem_filter.mp (show z ∈ menu L W d from min'_mem _ h)
  have hzlo := (mem_Ico.mp hz).1
  have least : ∀ y ∈ menu L W d, z ≤ y := fun y hy ↦ min'_le _ y hy
  have hdv : ∀ y ∈ menu L W d, d ∣ (y-z).toNat := by
    intro y hy
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (least y hy))]
    exact dvd_sub (mem_filter.mp hy).2 hzd
  have hc : W ≤ ((W+d-1)/d)*d := by
    have hm := Nat.mod_lt (W+d-1) hd
    have he := Nat.mod_add_div (W+d-1) d
    rw [Nat.mul_comm d] at he
    omega
  rw [← card_range ((W+d-1)/d)]
  refine card_le_card_of_injOn (fun y : ℤ ↦ (y-z).toNat/d) ?_ ?_
  · intro y hy
    have hh := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hy)).1).2
    have hz := least y hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))
  · intro x hx y hy hxy
    have he := congrArg (fun n : ℕ ↦ n*d) hxy
    change (x-z).toNat/d*d = (y-z).toNat/d*d at he
    rw [Nat.div_mul_cancel (hdv x hx), Nat.div_mul_cancel (hdv y hy)] at he
    have h1 := least x hx
    have h2 := least y hy
    omega
theorem pair_upper (L : ℤ) (W d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (menu L W d ∩ menu L W e).card ≤ (W + d.lcm e - 1) / d.lcm e := by
  apply le_trans _ (grid_upper L W _ (Nat.lcm_pos hd he))
  apply card_le_card
  intro y hy
  obtain ⟨hu,hv⟩ := mem_inter.mp hy
  obtain ⟨hs,hdu⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hs,Int.natCast_dvd.mpr (Nat.lcm_dvd_iff.mpr
    ⟨Int.natCast_dvd.mp hdu,Int.natCast_dvd.mp (mem_filter.mp hv).2⟩)⟩
variable {D : Type} [DecidableEq D]
def incidences (m : D → ℕ) (w : ℕ) (S : Finset D) : ℕ := ∑ i ∈ S, w / m i
def overlaps (m : D → ℕ) (w : ℕ) (S : Finset D) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (w + (m i).lcm (m j) - 1) / (m i).lcm (m j)
theorem tangent_screen (m : D → ℕ) (hm : ∀ i, 0 < m i) (S : Finset D)
    (w W : ℕ) (L : ℤ) (hw : w ≤ W) (k need : ℕ)
    (h : overlaps m w S + (need-1)*(k*(k+1)) < 2*k*incidences m w S) :
    need ≤ (S.biUnion (fun i ↦ menu L W (m i))).card := by
  have hsub : S.biUnion (fun i ↦ menu L w (m i)) ⊆ S.biUnion (fun i ↦ menu L W (m i)) := by
    apply biUnion_mono
    intro i _ x hx
    obtain ⟨hsite,hd⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hsite
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,hd⟩
  refine le_trans (IntegerTangent.screen _ _ k _ _ _ ?_ ?_ h) (card_le_card hsub)
  · exact sum_le_sum (fun i _ ↦ menu_card_ge_of_mul_le L w _ _ (hm i) (Nat.mul_div_le _ _))
  · exact sum_le_sum (fun i _ ↦ sum_le_sum (fun j _ ↦ pair_upper L w _ _ (hm i) (hm j)))
variable [Fintype D]
def upward (m : D → ℕ) (G : Finset D) : Finset D :=
  univ.filter (fun i ↦ ∃ g ∈ G, m g ∣ m i)
def anti (m : D → ℕ) (G : Finset D) : Prop :=
  ∀ i ∈ G, ∀ j ∈ G, m i ∣ m j → i = j
omit [Fintype D] [DecidableEq D] in
theorem generators (m : D → ℕ) (hm : ∀ i, 0 < m i) (hinj : Function.Injective m)
    (S : Finset D) (hs : S.Nonempty) :
    ∃ G ⊆ S, G.Nonempty ∧ anti m G ∧ ∀ i ∈ S, ∃ g ∈ G, m g ∣ m i := by
  let G := S.filter (fun i ↦ ∀ j ∈ S, m j ∣ m i → m i ≤ m j)
  have hgen : ∀ i ∈ S, ∃ g ∈ G, m g ∣ m i := by
    intro i hi
    let B := S.filter (fun j ↦ m j ∣ m i)
    obtain ⟨g,hg,hmin⟩ := exists_min_image B m ⟨i,mem_filter.mpr ⟨hi,dvd_refl _⟩⟩
    obtain ⟨hgs,hgd⟩ := mem_filter.mp hg
    exact ⟨g,mem_filter.mpr ⟨hgs,fun j hj hd ↦
      hmin j (mem_filter.mpr ⟨hj,hd.trans hgd⟩)⟩,hgd⟩
  obtain ⟨x,hx⟩ := hs
  obtain ⟨g,hg,_⟩ := hgen x hx
  refine ⟨G,filter_subset _ _,⟨g,hg⟩,?_,hgen⟩
  intro i hi j hj hd
  exact hinj ((Nat.le_of_dvd (hm j) hd).antisymm
    ((mem_filter.mp hj).2 i (mem_filter.mp hi).1 hd))
omit [DecidableEq D] in
theorem compressed (m mult : D → ℕ) (hm : ∀ i, 0 < m i) (hinj : Function.Injective m)
    (L : ℤ) (W K : ℕ)
    (h : ∀ G : Finset D, G.Nonempty → anti m G →
      2 + min (K-2) (∑ i ∈ upward m G, mult i) ≤
        (G.biUnion (fun i ↦ menu L W (m i))).card) :
    ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ i ∈ S, mult i) ≤ (S.biUnion (fun i ↦ menu L W (m i))).card := by
  intro S hs
  obtain ⟨G,hGS,hg,ha,hgen⟩ := generators m hm hinj S hs
  have hsub : S ⊆ upward m G := fun i hi ↦ mem_filter.mpr ⟨mem_univ _,hgen i hi⟩
  have hle : (∑ i ∈ S, mult i) ≤ ∑ i ∈ upward m G, mult i := sum_le_sum_of_subset hsub
  have hbank : G.biUnion (fun i ↦ menu L W (m i)) ⊆ S.biUnion (fun i ↦ menu L W (m i)) := by
    intro y hy
    obtain ⟨i,hi,hiy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨i,hGS hi,hiy⟩
  exact (Nat.add_le_add_left (min_le_min le_rfl hle) _).trans
    ((h G hg ha).trans (card_le_card hbank))
theorem numerical (m mult : D → ℕ) (hm : ∀ i, 0 < m i) (hinj : Function.Injective m)
    (L : ℤ) (w W K : ℕ) (hw : w ≤ W)
    (h : ∀ G : Finset D, G.Nonempty → anti m G → ∃ k : ℕ,
      overlaps m w G + (2 + min (K-2) (∑ i ∈ upward m G, mult i) - 1)*(k*(k+1)) <
        2*k*incidences m w G) :
    ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ i ∈ S, mult i) ≤ (S.biUnion (fun i ↦ menu L W (m i))).card := by
  apply compressed m mult hm hinj L W K
  intro G hg ha
  obtain ⟨k,hk⟩ := h G hg ha
  exact tangent_screen m hm G w W L hw k _ hk
end Erdos708.HallFrontier
end

-- ShortBlock.lean
section
namespace Erdos708.ShortBlock
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
def layers (A : Finset ℕ) (p : ℕ) := Finset.Icc 1 (sourceDepth A p)
def demand (A : Finset ℕ) (q : ℕ) := (A.filter (fun x ↦ q ∣ x)).card
def danger (A : Finset ℕ) (z : ℤ) (M L k p : ℕ) :=
  (layers A p).filter (fun j ↦
    (menu z M (p^j)).card - demand A (p^j) ≤ min (k-1) (L / p^j))
def safe (A : Finset ℕ) (z : ℤ) (M L k : ℕ) : Finset ℤ := by
  classical
  exact (signedSites z M).filter (fun y ↦ ∀ p ∈ (∏ x ∈ A, x).primeFactors,
    ∀ h : (danger A z M L k p).Nonempty, ¬ ((p^(danger A z M L k p).min' h : ℕ) : ℤ) ∣ y)
theorem safe_subset (A : Finset ℕ) (z : ℤ) (M L k : ℕ) :
    safe A z M L k ⊆ signedSites z M := filter_subset _ _
theorem avoid {A : Finset ℕ} {z : ℤ} {M L k p j : ℕ} {y : ℤ}
    (hy : y ∈ safe A z M L k) (hp : p ∈ (∏ x ∈ A, x).primeFactors)
    (hj : j ∈ danger A z M L k p) : ¬ ((p^j : ℕ) : ℤ) ∣ y := by
  intro hd
  have hn : (danger A z M L k p).Nonempty := ⟨j,hj⟩
  exact (mem_filter.mp hy).2 p hp hn
    ((Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (min'_le _ j hj))).trans hd)
theorem losses {T : Finset ℤ} {u : ℤ} {L k q : ℕ}
    (hT : T ⊆ signedSites u (L+1)) (hc : T.card = k) (hq : 0 < q) :
    (T.filter (fun y ↦ (q : ℤ) ∣ y)).card ≤ min k (L/q+1) := by
  apply le_min
  · exact (card_filter_le _ _).trans hc.le
  · have hsub : T.filter (fun y ↦ (q : ℤ) ∣ y) ⊆ menu u (L+1) q := by
      intro y hy
      exact mem_filter.mpr ⟨hT (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    have hu := HallFrontier.grid_upper u (L+1) q hq
    rw [show L+1+q-1 = L+q by omega,Nat.add_div_right _ hq] at hu
    exact (card_le_card hsub).trans hu
theorem survives (A : Finset ℕ) (z u : ℤ) (M L k : ℕ) (T : Finset ℤ)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hs : T ⊆ safe A z M L k) (hT : T ⊆ signedSites u (L+1)) (hc : T.card = k)
    (p : ℕ) (hp : p ∈ (∏ x ∈ A, x).primeFactors) (j : ℕ) (hj : j ∈ layers A p) :
    demand A (p^j) ≤ ((signedSites z M \ T).filter (fun y ↦ ((p^j : ℕ) : ℤ) ∣ y)).card := by
  let q := p^j
  have hq : 0 < q := pow_pos (Nat.prime_of_mem_primeFactors hp).pos j
  let F := T.filter (fun y ↦ (q : ℤ) ∣ y)
  have hf : F ⊆ menu z M q := by
    intro y hy
    obtain ⟨hyt,hd⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨safe_subset _ _ _ _ _ (hs hyt),hd⟩
  have he : (signedSites z M \ T).filter (fun y ↦ ((p^j : ℕ) : ℤ) ∣ y) = menu z M q \ F := by
    ext y
    simp only [menu,F,q,mem_filter,mem_sdiff]
    tauto
  rw [he,card_sdiff_of_subset hf]
  have hb : demand A q ≤ (menu z M q).card :=
    signed_multiples_dominate A M M q z hA le_rfl hq
  by_cases hd : j ∈ danger A z M L k p
  · have hz : F = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyt,hyq⟩ := mem_filter.mp hy
      exact avoid (hs hyt) hp hd hyq
    rwa [hz,card_empty,Nat.sub_zero]
  · have hl : ¬ (menu z M q).card - demand A q ≤ min (k-1) (L/q) :=
      fun h ↦ hd (mem_filter.mpr ⟨hj,h⟩)
    have hlim : F.card ≤ min k (L/q+1) := losses hT hc hq
    change demand A q ≤ _
    omega
theorem extract (S : Finset ℤ) (z : ℤ) (M L k : ℕ)
    (hS : S ⊆ signedSites z M)
    (hsize : (k-1)*((M+L)/(L+1)) < S.card) :
    ∃ u : ℤ, ∃ T ⊆ S, T ⊆ signedSites u (L+1) ∧ T.card = k := by
  let C := (M+L)/(L+1)
  let f := fun y : ℤ ↦ (y-z).toNat/(L+1)
  have hC : M ≤ C*(L+1) := by
    have hrem := Nat.mod_lt (M+L) (show 0 < L+1 by omega)
    have hd := Nat.mod_add_div (M+L) (L+1)
    rw [Nat.mul_comm (L+1)] at hd
    unfold C
    omega
  have all : S.filter (fun y ↦ f y ∈ range C) = S := by
    apply filter_true_of_mem
    intro y hy
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hS hy)
    have hlt : (y-z).toNat < C*(L+1) := by omega
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (show 0 < L+1 by omega)).mpr hlt)
  have hsum := sum_card_fiberwise_eq_card_filter S (range C) f
  rw [all] at hsum
  have hex : ∃ i ∈ range C, k ≤ (S.filter (fun y ↦ f y = i)).card := by
    by_contra! h
    have hle := sum_le_sum (s := range C)
      (fun i hi ↦ Nat.le_sub_one_of_lt (h i hi))
    rw [hsum,sum_const_nat (m := k-1) (fun _ _ ↦ rfl),card_range,Nat.mul_comm] at hle
    exact (not_lt_of_ge hle) hsize
  obtain ⟨i,_,hbig⟩ := hex
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hbig
  refine ⟨z+↑(i*(L+1)), T, hT.trans (filter_subset _ _), ?_, hcard⟩
  intro y hy
  obtain ⟨hs,hi⟩ := mem_filter.mp (hT hy)
  have hl := (mem_Ico.mp (hS hs)).1
  have hlow := Nat.div_mul_le_self (y-z).toNat (L+1)
  have hhigh := Nat.lt_mul_div_succ (y-z).toNat (show 0 < L+1 by omega)
  unfold f at hi
  rw [hi] at hlow hhigh
  rw [Nat.mul_comm (L+1),Nat.add_mul,one_mul] at hhigh
  exact mem_Ico.mpr ⟨by omega,by omega⟩
theorem product (A : Finset ℕ) (z u : ℤ) (M L k : ℕ) (T : Finset ℤ)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hs : T ⊆ safe A z M L k) (hT : T ⊆ signedSites u (L+1)) (hc : T.card = k) :
    ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ signedSites z M \ T, y := by
  let V := signedSites z M \ T
  have hh : ∀ p ∈ (∏ x ∈ A, x).primeFactors, ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) V t + 0*t := by
    intro p hp t ht
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hl : ∀ j : ℕ, 0 < j → j ≤ sourceDepth A p →
        (A.filter (fun x ↦ j ≤ x.factorization p)).card ≤
        (V.filter (fun y ↦ j ≤ signedHeight p (sourceDepth A p) y)).card := by
      intro j hj hdepth
      have ha : A.filter (fun x ↦ j ≤ x.factorization p) =
          A.filter (fun x ↦ p^j ∣ x) := by
        ext x
        simp only [mem_filter]
        exact and_congr_right fun hx ↦ (hpr.pow_dvd_iff_le_factorization (hA x hx).1.ne').symm
      rw [ha]
      simp only [signedHeight_layer_iff p (sourceDepth A p) j _ hpr hdepth]
      exact survives A z u M L k T hA hs hT hc p hp j (mem_Icc.mpr ⟨hj,hdepth⟩)
    have hcap := cap_tail_of_layer_counts (signedHeight p (sourceDepth A p)) V
      (fun x ↦ x.factorization p) A (sourceDepth A p) hl 0 t (Nat.zero_le _) ht
    simpa [cap] using hcap
  obtain ⟨B,_,hb,hdiv⟩ := PendingProduct.exists_signed_product_of_pending
    A V z M M (fun _ ↦ 0) le_rfl hA sdiff_subset hh
  have hb0 : B = ∅ := card_eq_zero.mp (by simpa using hb)
  simpa [hb0,V] using hdiv
theorem cover (A : Finset ℕ) (z : ℤ) (M L k : ℕ)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hsize : (k-1)*((M+L)/(L+1)) < (safe A z M L k).card) :
    ∃ X ⊆ signedSites z M, X.card = M-k ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨u,T,hs,hT,hc⟩ := extract _ z M L k (safe_subset A z M L k) hsize
  refine ⟨signedSites z M \ T,sdiff_subset,?_,product A z u M L k T hA hs hT hc⟩
  rw [card_sdiff_of_subset (hs.trans (safe_subset A z M L k)),hc]
  simp [signedSites,Int.card_Ico]
end Erdos708.ShortBlock
end

-- DensityLoss.lean
section
namespace Erdos708.Density
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.ShortBlock
def primes (A : Finset ℕ) := (∏ x ∈ A, x).primeFactors
def hits (V : Finset ℤ) (q : ℕ) := V.filter (fun y ↦ (q:ℤ) ∣ y)
def loss (A : Finset ℕ) (V : Finset ℤ) (p : ℕ) :=
  (layers A p).sup (fun j ↦ demand A (p^j) - (hits V (p^j)).card)
def Paid (A : Finset ℕ) (V : Finset ℤ) (p : ℕ) :=
  ∀ j ∈ layers A p, demand A (p^j) ≤ (hits V (p^j)).card
theorem loss_le (A : Finset ℕ) (V : Finset ℤ) (p k : ℕ) :
    loss A V p ≤ k ↔
    ∀ j ∈ layers A p, demand A (p^j) ≤ (hits V (p^j)).card + k := by
  simp only [loss,Finset.sup_le_iff,Nat.sub_le_iff_le_add']
theorem mono {V U : Finset ℤ} (h : V ⊆ U) (q : ℕ) : hits V q ⊆ hits U q :=
  filter_subset_filter _ h
theorem deepest (w : ℤ → ℕ) (F : Finset ℤ) (k : ℕ) (hk : k ≤ F.card) :
    ∃ T ⊆ F, T.card = k ∧ ∀ x ∈ T, ∀ y ∈ F \ T, w y ≤ w x := by
  induction k generalizing F with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,hmax⟩ := exists_max_image F w (card_pos.mp (by omega))
    obtain ⟨B,hB,hc,ht⟩ := ih (F.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hnot : x ∉ B := fun h ↦ notMem_erase _ _ (hB h)
    refine ⟨insert x B,insert_subset hx (hB.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem hnot,hc]
    · intro a ha y hy
      obtain ⟨hyF,hn⟩ := mem_sdiff.mp hy
      rcases mem_insert.mp ha with rfl|ha
      · exact hmax y hyF
      · exact ht a ha y (mem_sdiff.mpr ⟨mem_erase.mpr
          ⟨fun he ↦ hn (mem_insert.mpr (Or.inl he)),hyF⟩,fun hb ↦ hn (mem_insert_of_mem hb)⟩)
theorem exact_loss (A : Finset ℕ) (V : Finset ℤ) (z : ℤ) (W p k : ℕ)
    (hp : Nat.Prime p) (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W)
    :
    (∃ T ⊆ signedSites z W \ V, T.card ≤ k ∧ Paid A (V ∪ T) p) ↔ loss A V p ≤ k := by
  rw [loss_le]
  constructor
  · rintro ⟨T,_,ht,hpay⟩ j hj
    have hsub : hits (V ∪ T) (p^j) ⊆ hits V (p^j) ∪ T := by
      intro x hx
      obtain ⟨h,hd⟩ := mem_filter.mp hx
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨h,hd⟩)
      · exact mem_union_right _ h
    exact (hpay j hj).trans ((card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left ht _)))
  intro h
  let F := signedSites z W \ V
  let w := signedHeight p (sourceDepth A p)
  obtain ⟨T,ht,hc,htop⟩ := deepest w F (min k F.card) (min_le_right _ _)
  refine ⟨T,ht,hc.le.trans (min_le_left _ _),?_⟩
  intro j hj
  have hd := (mem_Icc.mp hj).2
  have hall : demand A (p^j) ≤ (hits (signedSites z W) (p^j)).card :=
    signed_multiples_dominate A W W _ z hA le_rfl (pow_pos hp.pos _)
  by_cases hfull : hits (signedSites z W) (p^j) ⊆ hits (V ∪ T) (p^j)
  · exact hall.trans (card_le_card hfull)
  obtain ⟨y,hy,hout⟩ := not_subset.mp hfull
  obtain ⟨hys,hydiv⟩ := mem_filter.mp hy
  have hnot : y ∉ V ∪ T := fun h ↦ hout (mem_filter.mpr ⟨h,hydiv⟩)
  have hyf : y ∈ F \ T := mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨hys,fun h ↦ hnot (mem_union_left _ h)⟩,fun h ↦ hnot (mem_union_right _ h)⟩
  have hlt : T.card < F.card := card_lt_card (ssubset_iff_of_subset ht |>.mpr
    ⟨y,(mem_sdiff.mp hyf).1,(mem_sdiff.mp hyf).2⟩)
  have hsub : hits V (p^j) ∪ T ⊆ hits (V ∪ T) (p^j) := by
    apply union_subset (mono subset_union_left _)
    intro x hx
    have hyw := (signedHeight_layer_iff p _ _ y hp hd).mpr hydiv
    exact mem_filter.mpr ⟨mem_union_right _ hx,
      (signedHeight_layer_iff p _ _ x hp hd).mp (hyw.trans (htop x hx y hyf))⟩
  have hdis : Disjoint (hits V (p^j)) T := disjoint_left.mpr
    (fun _ hx hxt ↦ (mem_sdiff.mp (ht hxt)).2 (mem_filter.mp hx).1)
  apply le_trans _ (card_le_card hsub)
  rw [card_union_of_disjoint hdis,show T.card = k by omega]
  exact h j hj
end Erdos708.Density
end

-- DensityJoint.lean
section
namespace Erdos708.Density
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.ShortBlock
def cost (A : Finset ℕ) (V : Finset ℤ) := V.card + ∑ p ∈ primes A, loss A V p
theorem product (A : Finset ℕ) (V : Finset ℤ) (z : ℤ) (W : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) (hv : V ⊆ signedSites z W)
    (h : ∀ p ∈ primes A, Paid A V p) :
    ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ V, y := by
  have hh : ∀ p ∈ primes A, ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) V t + 0*t := by
    intro p hp t ht
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hl : ∀ j : ℕ, 0 < j → j ≤ sourceDepth A p →
        (A.filter (fun x ↦ j ≤ x.factorization p)).card ≤
        (V.filter (fun y ↦ j ≤ signedHeight p (sourceDepth A p) y)).card := by
      intro j hj hdepth
      have ha : A.filter (fun x ↦ j ≤ x.factorization p) =
          A.filter (fun x ↦ p^j ∣ x) := by
        ext x
        simp only [mem_filter]
        exact and_congr_right fun hx ↦ (hpr.pow_dvd_iff_le_factorization (hA x hx).1.ne').symm
      rw [ha]
      simp only [signedHeight_layer_iff p (sourceDepth A p) j _ hpr hdepth]
      exact h p hp j (mem_Icc.mpr ⟨hj,hdepth⟩)
    have hcap := cap_tail_of_layer_counts (signedHeight p (sourceDepth A p)) V
      (fun x ↦ x.factorization p) A (sourceDepth A p) hl 0 t (Nat.zero_le _) ht
    simpa [cap] using hcap
  obtain ⟨B,_,hb,hdiv⟩ := PendingProduct.exists_signed_product_of_pending
    A V z W W (fun _ ↦ 0) le_rfl hA hv hh
  have hb0 : B = ∅ := card_eq_zero.mp (by simpa using hb)
  simpa [hb0] using hdiv
theorem joint (A : Finset ℕ) (V : Finset ℤ) (z : ℤ) (W : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) (hv : V ⊆ signedSites z W) :
    ∃ X ⊆ signedSites z W, V ⊆ X ∧ X.card ≤ cost A V ∧
      (∀ p ∈ primes A, Paid A X p) ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  have ex : ∀ p, ∃ T, p ∈ primes A →
      T ⊆ signedSites z W \ V ∧ T.card ≤ loss A V p ∧ Paid A (V ∪ T) p := by
    intro p
    by_cases hp : p ∈ primes A
    · obtain ⟨T,hT⟩ := (exact_loss A V z W p _ (Nat.prime_of_mem_primeFactors hp) hA).mpr
        (le_rfl : loss A V p ≤ loss A V p)
      exact ⟨T,fun _ ↦ hT⟩
    · exact ⟨∅,fun h ↦ False.elim (hp h)⟩
  choose T hT using ex
  let X := V ∪ (primes A).biUnion T
  have hx : X ⊆ signedSites z W :=
    union_subset hv (biUnion_subset.mpr (fun p hp ↦ (hT p hp).1.trans sdiff_subset))
  have hpay : ∀ p ∈ primes A, Paid A X p := by
    intro p hp j hj
    have hsub : V ∪ T p ⊆ X := union_subset_union Subset.rfl (subset_biUnion_of_mem T hp)
    exact ((hT p hp).2.2 j hj).trans (card_le_card (mono hsub _))
  refine ⟨X,hx,subset_union_left,?_,hpay,product A X z W hA hx hpay⟩
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum (fun p hp ↦ (hT p hp).2.1))) _)
end Erdos708.Density
end

-- OwnerAugment.lean
section
namespace Erdos708.Owner
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock
theorem augment {ι α : Type*} (I : Finset ι) (backup preferred : ι → α)
    (ok : ι → Prop) (h : Set.InjOn backup I) :
    ∃ g : ι → α, Set.InjOn g I ∧
      (∀ i ∈ I, g i = backup i ∨ ok i ∧ g i = preferred i) ∧
      ∀ i ∈ I, ok i → ∃ j ∈ I, g j = preferred i := by
  classical
  let f := fun (S : Finset ι) i ↦ if i ∈ S then preferred i else backup i
  let choices := I.powerset.filter (fun S ↦ (∀ i ∈ S, ok i) ∧ Set.InjOn (f S) I)
  have hn : choices.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp,?_⟩⟩
    simpa [f] using h
  obtain ⟨S,hs,hmax⟩ := exists_max_image choices Finset.card hn
  obtain ⟨hsub,ho,hi⟩ := mem_filter.mp hs
  refine ⟨f S,hi,?_,?_⟩
  · intro i _
    by_cases he : i ∈ S
    · exact Or.inr ⟨ho i he,by simp [f,he]⟩
    exact Or.inl (by simp [f,he])
  intro i hI hok
  by_contra hbad
  have hnot : i ∉ S := fun h ↦ hbad ⟨i,hI,by simp [f,h]⟩
  have he : ∀ j, j ≠ i → f (insert i S) j = f S j :=
    fun j hj ↦ by simp [f,hj]
  have hnew : insert i S ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hI (mem_powerset.mp hsub)),?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hok
      exact ho j hj
    · intro j hj k hk heq
      by_cases hj' : j = i
      · subst j
        by_cases hk' : k = i
        · exact hk'.symm
        rw [he k hk',show f (insert i S) i = preferred i by simp [f]] at heq
        exact False.elim (hbad ⟨k,hk,heq.symm⟩)
      by_cases hk' : k = i
      · subst k
        rw [he j hj',show f (insert i S) i = preferred i by simp [f]] at heq
        exact False.elim (hbad ⟨j,hj,heq⟩)
      rw [he j hj',he k hk'] at heq
      exact hi hj hk heq
  have := hmax _ hnew
  rw [card_insert_of_notMem hnot] at this
  omega
end Erdos708.Owner
end

-- OwnerLayout.lean
section
namespace Erdos708.Owner
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock
structure Layout (ι : Type*) where
  I : Finset ι
  color : ι → Bool
  baseColor : ℕ → Bool
  owner : ι → ℕ
  height : ι → ℕ
  layer : ι → ℕ → ℕ
  site : ι → ℤ
  backup : ι → ℤ
namespace Layout
variable {ι : Type*} (L : Layout ι)
def cross (i : ι) := L.color i ≠ L.baseColor (L.owner i)
def safe (i : ι) := ∀ j ∈ L.I, L.site j = L.site i → L.layer i (L.owner j) = 0
def risk (i : ι) := ∃ j ∈ L.I, L.backup j = L.site i ∧ 0 < L.layer j (L.owner i)
def guarded := (∀ i ∈ L.I, ∃ j ∈ L.I, L.site j = L.site i ∧ L.safe j) ∧
  (∀ i ∈ L.I, L.risk i → ∃ j ∈ L.I, L.site j = L.site i ∧ L.safe j ∧
    L.color j ≠ L.baseColor (L.owner i)) ∧
  (∀ i ∈ L.I, ∀ j ∈ L.I, L.site i = L.site j → L.risk i → L.risk j → i = j)
def SingleCross :=
  (∀ i ∈ L.I, L.risk i → L.cross i) ∧
  (∀ i ∈ L.I, ∀ j ∈ L.I, L.site i = L.site j → L.cross i → L.cross j → i = j)
def powHit (x : ℤ) (p j : ℕ) := (↑(p^j : ℕ) : ℤ) ∣ x
structure Ready (U : Finset ℤ) : Prop where
  site_in : ∀ i ∈ L.I, L.site i ∈ U
  backup_in : ∀ i ∈ L.I, L.backup i ∈ U
  owner_inj : Set.InjOn (fun i ↦ (L.site i,L.owner i)) L.I
  backup_inj : Set.InjOn (fun i ↦ (L.backup i,L.color i)) L.I
  owner_paid : ∀ i ∈ L.I, powHit (L.site i) (L.owner i) (L.height i)
  charge : ∀ i ∈ L.I, ∀ p, 0 < L.layer i p →
    L.baseColor p = L.color i ∧ p < L.owner i ∧
    powHit (L.site i) p (L.layer i p) ∧ powHit (L.backup i) p (L.layer i p)
variable {L} {U : Finset ℤ}
theorem SingleCross.guards (h : L.SingleCross) (v : L.Ready U) : L.guarded := by
  classical
  refine ⟨?_,?_,fun i hi j hj he hri hrj ↦ h.2 i hi j hj he (h.1 i hi hri) (h.1 j hj hrj)⟩
  · intro i hi
    let S := L.I.filter (fun j ↦ L.site j = L.site i)
    obtain ⟨j,hj,hmin⟩ := exists_min_image S L.owner ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    obtain ⟨hj',he⟩ := mem_filter.mp hj
    refine ⟨j,hj',he,?_⟩
    intro k hk hx
    by_contra hn
    have hl := (v.charge j hj' _ (Nat.pos_of_ne_zero hn)).2.1
    exact not_lt.mpr (hmin k (mem_filter.mpr ⟨hk,hx.trans he⟩)) hl
  intro i hi hr
  let S := L.I.filter (fun j ↦ L.site j = L.site i ∧ L.color j = L.color i)
  obtain ⟨j,hj,hmin⟩ := exists_min_image S L.owner ⟨i,mem_filter.mpr ⟨hi,rfl,rfl⟩⟩
  obtain ⟨hj',he,hc⟩ := mem_filter.mp hj
  have hcross := h.1 i hi hr
  refine ⟨j,hj',he,?_,by rw [hc]; exact hcross⟩
  intro k hk hx
  by_contra hn
  obtain ⟨hcol,hlt,_⟩ := v.charge j hj' _ (Nat.pos_of_ne_zero hn)
  have hki := hx.trans he
  have hkc : L.color k = L.color i := by
    by_contra hne
    have hc' : L.cross k := fun h' ↦ hne (h'.trans (hcol.trans hc))
    exact hne (congrArg L.color (h.2 k hk i hi hki hc' hcross))
  exact not_lt.mpr (hmin k (mem_filter.mpr ⟨hk,hki,hkc⟩)) hlt
end Layout
end Erdos708.Owner
end

-- OwnerRoute.lean
section
namespace Erdos708.Owner
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock
namespace Layout
variable {ι : Type*} {L : Layout ι} {U : Finset ℤ} {g : ι → ℤ}
structure Chosen (L : Layout ι) (g : ι → ℤ) : Prop where
  inj : Set.InjOn (fun i ↦ (g i,L.color i)) L.I
  route : ∀ i ∈ L.I, g i = L.backup i ∨ L.safe i ∧ g i = L.site i
  keep : ∀ i ∈ L.I, L.safe i → ∃ j ∈ L.I, g j = L.site i ∧ L.color j = L.color i
theorem Ready.choose (v : L.Ready U) : ∃ g, L.Chosen g := by
  obtain ⟨f,hf,hb,hk⟩ := augment L.I _ (fun i ↦ (L.site i,L.color i)) L.safe v.backup_inj
  have hc : ∀ i ∈ L.I, (f i).2 = L.color i := by
    intro i hi
    rcases hb _ hi with h|⟨_,h⟩ <;> rw [h]
  refine ⟨fun i ↦ (f i).1,⟨?_,?_,?_⟩⟩
  · intro i hi j hj he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    exact hf hi hj (Prod.ext h1 ((hc i hi).trans (h2.trans (hc j hj).symm)))
  · intro i hi
    rcases hb _ hi with h|⟨hs,h⟩
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr ⟨hs,congrArg Prod.fst h⟩
  · intro i hi hs
    obtain ⟨j,hj,he⟩ := hk i hi hs
    exact ⟨j,hj,congrArg Prod.fst he,(hc j hj).symm.trans (congrArg Prod.snd he)⟩
def clash (L : Layout ι) (g : ι → ℤ) :=
  L.I.filter (fun i ↦ ∃ j ∈ L.I, g j = L.site i ∧ 0 < L.layer j (L.owner i))
theorem Chosen.risk (c : L.Chosen g) {i : ι} (hi : i ∈ L.clash g) : L.risk i := by
  obtain ⟨hi',j,hj,he,hd⟩ := mem_filter.mp hi
  rcases c.route j hj with h|⟨hs,h⟩
  · exact ⟨j,hj,h.symm.trans he,hd⟩
  have := hs i hi' (he.symm.trans h)
  omega
theorem Chosen.locations (c : L.Chosen g) (h : L.guarded) (v : L.Ready U) :
    L.I.image L.site ⊆ L.I.image g ∧ L.I.image g ⊆ U := by
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,he,hs⟩ := h.1 _ hi
    obtain ⟨k,hk,hg,_⟩ := c.keep _ hj hs
    exact mem_image.mpr ⟨k,hk,hg.trans he⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rcases c.route i hi with h|⟨_,h⟩
  · rw [h]
    exact v.backup_in _ hi
  rw [h]
  exact v.site_in _ hi
theorem Chosen.refund (c : L.Chosen g) (h : L.guarded) (v : L.Ready U) :
    (L.I.image g).card + (L.clash g).card ≤ L.I.card := by
  classical
  let S := (L.I.image g).filter (fun x ↦ 2 ≤ (L.I.filter (fun i ↦ g i = x)).card)
  have hl : (L.clash g).card ≤ S.card := by
    apply card_le_card_of_injOn L.site
    · intro i hi
      obtain ⟨hi',j,hj,he,hd⟩ := mem_filter.mp (mem_coe.mp hi)
      obtain ⟨u,hu,hux,hs,hne⟩ := h.2.1 _ hi' (c.risk hi)
      obtain ⟨k,hk,hkx,hkc⟩ := c.keep _ hu hs
      refine mem_filter.mpr ⟨mem_image.mpr ⟨j,hj,he⟩,?_⟩
      have hne' : j ≠ k := by
        intro h
        subst k
        exact hne (hkc.symm.trans (v.charge j hj _ hd).1.symm)
      exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨hj,he⟩,k,
        mem_filter.mpr ⟨hk,hkx.trans hux⟩,hne'⟩
    · intro i hi j hj he
      exact h.2.2 _ (mem_filter.mp (mem_coe.mp hi)).1 _ (mem_filter.mp (mem_coe.mp hj)).1
        he (c.risk hi) (c.risk hj)
  suffices (L.I.image g).card + S.card ≤ L.I.card by omega
  conv_rhs => rw [card_eq_sum_card_image g L.I]
  unfold S
  rw [card_eq_sum_ones (L.I.image g),card_eq_sum_ones,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hpos : 0 < (L.I.filter (fun j ↦ g j = g i)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  split <;> omega
end Layout
end Erdos708.Owner
end

-- OwnerPayment.lean
section
namespace Erdos708.Owner
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock
namespace Layout
variable {ι : Type*} {L : Layout ι} {U : Finset ℤ} {g : ι → ℤ}
def tops (L : Layout ι) (p j : ℕ) :=
  L.I.filter (fun i ↦ L.owner i = p ∧ j ≤ L.height i)
def lower (L : Layout ι) (p j : ℕ) :=
  L.I.filter (fun i ↦ j ≤ L.layer i p)
def balance (L : Layout ι) (A : Finset ℕ) (b : ℕ → ℕ) :=
  ∀ p ∈ primes A, ∀ j ∈ layers A p, demand A (p^j) ≤
    (L.tops p j).card + (L.lower p j).card + b p
theorem Chosen.layer_count (c : L.Chosen g) (v : L.Ready U) (h : L.guarded)
    (p j : ℕ) (hj : 0 < j) :
    (L.tops p j).card + (L.lower p j).card ≤ (hits (L.I.image g) (p^j)).card +
      ((L.clash g).filter (fun i ↦ L.owner i = p)).card := by
  let R := L.tops p j
  let B := L.lower p j
  have hl : Set.InjOn L.site R := by
    intro a ha b hb he
    obtain ⟨ha,hap,_⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hb,hbp,_⟩ := mem_filter.mp (mem_coe.mp hb)
    exact v.owner_inj ha hb (Prod.ext he (hap.trans hbp.symm))
  have hr : Set.InjOn g B := by
    intro a ha b hb he
    obtain ⟨ha,hap⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hb,hbp⟩ := mem_filter.mp (mem_coe.mp hb)
    have hca := (v.charge a ha p (hj.trans_le hap)).1
    have hcb := (v.charge b hb p (hj.trans_le hbp)).1
    exact c.inj ha hb (Prod.ext he (hca.symm.trans hcb))
  have hu : R.image L.site ∪ B.image g ⊆ hits (L.I.image g) (p^j) := by
    apply union_subset
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,he,hij⟩ := mem_filter.mp hi
      have hd := v.owner_paid i hi
      rw [he] at hd
      exact mem_filter.mpr ⟨(c.locations h v).1 (mem_image_of_mem _ hi),
        (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hij)).trans hd⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hij⟩ := mem_filter.mp hi
    obtain ⟨_,_,ha,hb⟩ := v.charge _ hi p (hj.trans_le hij)
    refine mem_filter.mpr ⟨mem_image_of_mem _ hi,
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hij)).trans ?_⟩
    rcases c.route i hi with he|⟨_,he⟩
    · rw [he]
      exact hb
    rw [he]
    exact ha
  have he : R.image L.site ∩ B.image g ⊆
      ((L.clash g).filter (fun i ↦ L.owner i = p)).image L.site := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hi,hp,_⟩ := mem_filter.mp hi
    obtain ⟨k,hk,he⟩ := mem_image.mp hb
    obtain ⟨hk,hkj⟩ := mem_filter.mp hk
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr
      ⟨hi,k,hk,he,by rw [hp]; exact hj.trans_le hkj⟩,hp⟩,rfl⟩
  change R.card + B.card ≤ _
  rw [← card_image_of_injOn hl,← card_image_of_injOn hr,← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card hu) ((card_le_card he).trans card_image_le)
theorem Chosen.cost_bound (c : L.Chosen g) (v : L.Ready U) (h : L.guarded)
    {A : Finset ℕ} {b : ℕ → ℕ} (hb : L.balance A b) :
    cost A (L.I.image g) ≤ L.I.card + ∑ p ∈ primes A, b p := by
  have hl : ∀ p ∈ primes A, loss A (L.I.image g) p ≤
      ((L.clash g).filter (fun i ↦ L.owner i = p)).card + b p := by
    intro p hp
    rw [loss_le]
    intro j hj
    have := c.layer_count v h p j (mem_Icc.mp hj).1
    have := hb p hp j hj
    omega
  have hs := sum_le_sum hl
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter] at hs
  have := card_filter_le (L.clash g) (fun i ↦ L.owner i ∈ primes A)
  have := c.refund h v
  unfold cost
  omega
end Layout
end Erdos708.Owner
end

-- OwnerAssembly.lean
section
namespace Erdos708.Owner
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock
namespace Layout
variable {ι : Type*} {L : Layout ι} {U : Finset ℤ} {g : ι → ℤ}
theorem cover {A : Finset ℕ} {z : ℤ} {W k : ℕ} {b : ℕ → ℕ}
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) (v : L.Ready (signedSites z W))
    (h : L.guarded) (hb : L.balance A b)
    (hk : L.I.card + (∑ p ∈ primes A, b p) ≤ k) :
    ∃ X ⊆ signedSites z W, L.I.image L.site ⊆ X ∧ X.card ≤ k ∧
      (∀ p ∈ primes A, Paid A X p) ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨g,c⟩ := v.choose
  obtain ⟨hs,hu⟩ := c.locations h v
  obtain ⟨X,hX,hS,hc,hpay,hd⟩ := Density.joint _ _ z W hA hu
  exact ⟨X,hX,hs.trans hS,hc.trans ((c.cost_bound v h hb).trans hk),hpay,hd⟩
theorem SingleCross.cover {A : Finset ℕ} {z : ℤ} {W : ℕ} {b : ℕ → ℕ}
    (h : L.SingleCross) (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W)
    (v : L.Ready (signedSites z W)) (hb : L.balance A b)
    (hk : L.I.card + (∑ p ∈ primes A, b p) ≤ 2*A.card) :
    ∃ X ⊆ signedSites z W, L.I.image L.site ⊆ X ∧ X.card ≤ 2*A.card ∧
      (∀ p ∈ primes A, Paid A X p) ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ y ∈ X, y :=
  Layout.cover hA v (h.guards v) hb hk
theorem no_risk (v : L.Ready U) (h : ∀ i ∈ L.I, ¬ L.risk i) : L.guarded := by
  classical
  refine ⟨?_,fun _ hi hr ↦ False.elim (h _ hi hr),
    fun _ hi _ _ _ hr ↦ False.elim (h _ hi hr)⟩
  intro i hi
  let S := L.I.filter (fun j ↦ L.site j = L.site i)
  obtain ⟨j,hj,hmin⟩ := exists_min_image S L.owner ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hj',he⟩ := mem_filter.mp hj
  refine ⟨j,hj',he,?_⟩
  intro k hk hx
  by_contra hn
  have hl := (v.charge j hj' _ (Nat.pos_of_ne_zero hn)).2.1
  exact not_lt.mpr (hmin k (mem_filter.mpr ⟨hk,hx.trans he⟩)) hl
end Layout
end Erdos708.Owner
end

-- DoubleAlign.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
theorem align {α β γ : Type*} (J : Finset α) (ty : α → β) (red blue : α → γ)
    (hr : Set.InjOn red J) (hb : Set.InjOn blue J)
    (ht : ∀ i ∈ J, ∀ j ∈ J, blue i = red j → ty i = ty j) :
    ∃ f : α → α, Set.InjOn f J ∧ Set.MapsTo f J J ∧
      (∀ i ∈ J, ty (f i) = ty i) ∧ ∀ i ∈ J, ∀ j ∈ J, blue i = red j → f i = j := by
  classical
  suffices aux : ∀ S ⊆ J,
      ∃ f : α → α, Set.InjOn f J ∧ Set.MapsTo f J J ∧
        (∀ i ∈ J, ty (f i) = ty i) ∧ ∀ i ∈ S, ∀ j ∈ J, blue i = red j → f i = j from
    aux J Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨id,fun _ _ _ _ h ↦ h,fun _ h ↦ h,fun _ _ ↦ rfl,by simp⟩
  | @insert i S hn ih =>
    intro hsub
    obtain ⟨hi,hs⟩ := insert_subset_iff.mp hsub
    obtain ⟨f,hf,hm,hft,he⟩ := ih hs
    by_cases ha : ∃ j ∈ J, blue i = red j
    swap
    · refine ⟨f,hf,hm,hft,?_⟩
      intro k hk j hj hx
      rcases mem_insert.mp hk with rfl|hk
      · exact False.elim (ha ⟨j,hj,hx⟩)
      exact he k hk j hj hx
    obtain ⟨j,hj,hij⟩ := ha
    let g := Equiv.swap (f i) j
    refine ⟨g ∘ f,fun _ ha _ hb h ↦ hf ha hb (g.injective h),?_,?_,?_⟩
    · intro k hk
      change g (f k) ∈ J
      by_cases h : f k = f i
      · simpa [g,h] using hj
      by_cases h' : f k = j
      · simpa [g,h'] using (mem_coe.mp (hm hi))
      rw [show g (f k) = f k from Equiv.swap_apply_of_ne_of_ne h h']
      exact hm hk
    · intro k hk
      have ht' : ty (f i) = ty j := (hft _ hi).trans (ht i hi j hj hij)
      change ty (g (f k)) = _
      rw [← hft k hk]
      by_cases h : f k = f i
      · simpa [g,h] using ht'.symm
      by_cases h' : f k = j
      · simpa [g,h'] using ht'
      rw [show g (f k) = f k from Equiv.swap_apply_of_ne_of_ne h h']
    intro k hk l hl hkl
    rcases mem_insert.mp hk with rfl|hk
    · have hjl := hr hj hl (hij.symm.trans hkl)
      simp [g,hjl]
    have hki : k ≠ i := fun h ↦ hn (h ▸ hk)
    have h1 : f k ≠ f i := fun h ↦ hki (hf (hs hk) hi h)
    have h2 : f k ≠ j := fun h ↦ hki (hb (hs hk) hi
      (hkl.trans ((congrArg red ((he k hk l hl hkl).symm.trans h)).trans hij.symm)))
    exact (Equiv.swap_apply_of_ne_of_ne h1 h2).trans (he k hk l hl hkl)
end Erdos708.Double
end

-- DoubleGroups.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
variable {α : Type*}
def twin (R : Finset α) := R ×ˢ (univ : Finset Bool)
theorem mem_twin {R : Finset α} {i : α × Bool} : i ∈ twin R ↔ i.1 ∈ R := by
  simp [twin]
theorem twin_card (R : Finset α) : (twin R).card = R.card * 2 := by
  simp [twin]
theorem assign [DecidableEq α] (R : Finset α) (g : Bool → α × Bool → α × Bool)
    (hm : ∀ c, Set.MapsTo (g c) (twin R) (twin R))
    (hi : ∀ c, Set.InjOn (g c) (twin R)) :
    ∃ f : α × Bool → α × Bool, Set.InjOn f (twin R) ∧
      (twin R).image f = twin R ∧
      ∀ i ∈ twin R, ∃ b : Bool, f i = g i.2 (i.1,b) := by
  classical
  let I := twin R
  let M := fun i : ↥I ↦ (univ : Finset Bool).image (fun b ↦ g i.val.2 (i.val.1,b))
  have hall : ∀ U : Finset ↥I, U.card ≤ (U.biUnion M).card := by
    intro U
    let D := fun c ↦ U.filter (fun i ↦ i.val.2 = c)
    have hd : ∀ c, (D c).card * 2 ≤ (U.biUnion M).card := by
      intro c
      rw [← twin_card]
      let f := fun j : ↥I × Bool ↦ g c (j.1.val.1,j.2)
      have ht : ∀ i ∈ twin (D c), (i.1.val.1,i.2) ∈ twin R :=
        fun i _ ↦ mem_twin.mpr ((mem_twin (i := i.1.val)).mp i.1.property)
      apply card_le_card_of_injOn f
      · intro i h
        obtain ⟨hu,he⟩ := mem_filter.mp (mem_twin.mp (mem_coe.mp h))
        exact mem_biUnion.mpr ⟨i.1,hu,mem_image.mpr ⟨i.2,mem_univ _,by simp [f,he]⟩⟩
      · intro i h j h' he
        obtain ⟨h1,h2⟩ := Prod.mk.inj (hi c (ht _ h) (ht _ h') he)
        have h3 := (mem_filter.mp (mem_twin.mp (mem_coe.mp h))).2
        have h4 := (mem_filter.mp (mem_twin.mp (mem_coe.mp h'))).2
        exact Prod.ext (Subtype.ext (Prod.ext h1 (h3.trans h4.symm))) h2
    have hh : (D true).card + (D false).card = U.card := by
      simpa [D] using card_filter_add_card_filter_not (s := U) (fun i ↦ i.val.2 = true)
    have := hd true
    have := hd false
    omega
  obtain ⟨a,ha,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  let f := fun i ↦ if h : i ∈ I then a ⟨i,h⟩ else i
  have hf : Set.InjOn f I := by
    intro i h j h' he
    simp only [f,dite_eq_left (mem_coe.mp h),dite_eq_left (mem_coe.mp h')] at he
    exact congrArg Subtype.val (ha he)
  have hopt : ∀ i ∈ I, ∃ b : Bool, f i = g i.2 (i.1,b) := by
    intro i h
    obtain ⟨b,_,he⟩ := mem_image.mp (hmem ⟨i,h⟩)
    exact ⟨b,by simp only [f,dite_eq_left h]; exact he.symm⟩
  refine ⟨f,hf,?_,hopt⟩
  apply eq_of_subset_of_card_le _ (card_image_of_injOn hf).ge
  intro j hj
  obtain ⟨i,h,rfl⟩ := mem_image.mp hj
  obtain ⟨b,he⟩ := hopt i h
  rw [he]
  exact hm _ (mem_twin.mpr ((mem_twin (i := i)).mp h))
end Erdos708.Double
end

-- DoubleTransport.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
variable {α β γ : Type*} [DecidableEq α]
theorem transport (R : Finset α) (ty : α × Bool → β)
    (slot : Bool → α × Bool → γ)
    (hi : ∀ c, Set.InjOn (slot c) (twin R))
    (ht : ∀ i ∈ twin R, ∀ j ∈ twin R, slot true i = slot false j → ty i = ty j) :
    ∃ f : α × Bool → α × Bool, ∃ b : α × Bool → Bool,
      Set.InjOn f (twin R) ∧ (twin R).image f = twin R ∧
      (∀ i ∈ twin R, ty (f i) = ty (i.1,b i)) ∧
      Set.InjOn (fun i ↦ slot i.2 (i.1,b i)) (twin R) := by
  classical
  obtain ⟨π,hπ,hm,hty,hslot⟩ := align _ ty _ _ (hi false) (hi true) ht
  let g := fun c : Bool ↦ if c then π else id
  have hm' : ∀ c, Set.MapsTo (g c) (twin R) (twin R) := by
    rintro (_|_)
    · exact fun _ h ↦ h
    exact hm
  have hi' : ∀ c, Set.InjOn (g c) (twin R) := by
    rintro (_|_)
    · exact fun _ _ _ _ h ↦ h
    exact hπ
  obtain ⟨f,hf,he,hopt⟩ := assign R g hm' hi'
  have hb : ∀ i : α × Bool, ∃ b : Bool, i ∈ twin R → f i = g i.2 (i.1,b) := by
    intro i
    by_cases h : i ∈ twin R
    · obtain ⟨b,hb⟩ := hopt _ h
      exact ⟨b,fun _ ↦ hb⟩
    exact ⟨false,fun hi ↦ False.elim (h hi)⟩
  choose b hb using hb
  have hh : ∀ i ∈ twin R, (i.1,b i) ∈ twin R :=
    fun i h ↦ mem_twin.mpr ((mem_twin (i := i)).mp h)
  have halign : ∀ c d, ∀ i ∈ twin R, ∀ j ∈ twin R,
      slot c i = slot d j → g c i = g d j := by
    rintro (_|_) (_|_) i hi' j hj he
    · exact congrArg _ (hi false hi' hj he)
    · exact (hslot j hj i hi' he.symm).symm
    · exact hslot i hi' j hj he
    · exact congrArg _ (hi true hi' hj he)
  refine ⟨f,b,hf,he,?_,?_⟩
  · intro i h
    rw [hb i h]
    unfold g
    split
    · exact hty _ (hh i h)
    rfl
  intro i hi j hj he
  exact hf hi hj ((hb i hi).trans ((halign _ _ _ (hh i hi) _ (hh j hj) he).trans (hb j hj).symm))
end Erdos708.Double
end

-- DoubleCells.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
theorem cells {ι κ σ : Type*} (I : Finset ι) (obs : ι → Set κ)
    (M : ι → Finset σ) (D : ι → ι → Prop)
    (chain : ∀ i ∈ I, ∀ j ∈ I, obs i ⊆ obs j ∨ obs j ⊆ obs i)
    (touch : ∀ i ∈ I, ∀ j ∈ I, obs i ⊆ obs j → ∀ x ∈ M i, x ∈ M j → D i j)
    (refl : ∀ i ∈ I, D i i)
    (cap : ∀ i ∈ I, (I.filter (D i)).card ≤ (M i).card)
    [Nonempty σ] :
    ∃ f : ι → σ, Set.InjOn f I ∧ ∀ i ∈ I, f i ∈ M i := by
  classical
  have hh : ∀ U ⊆ I, U.card ≤ (U.biUnion M).card := by
    intro U
    induction U using Finset.strongInductionOn
    rename_i U ih
    intro hu
    rcases U.eq_empty_or_nonempty with rfl|hn
    · simp
    let smaller := fun i ↦ U.filter (fun j ↦ obs j ⊆ obs i)
    obtain ⟨i,hi,hmin⟩ := exists_min_image U (fun i ↦ (smaller i).card) hn
    have hle : ∀ j ∈ U, obs i ⊆ obs j := by
      intro j hj
      rcases chain i (hu hi) j (hu hj) with h|h
      · exact h
      have hs : smaller j ⊆ smaller i := by
        intro k hk
        obtain ⟨hk,hkj⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hk,hkj.trans h⟩
      have he := eq_of_subset_of_card_le hs (hmin j hj)
      have him : i ∈ smaller j := he.symm ▸ (show i ∈ smaller i from mem_filter.mpr ⟨hi,Set.Subset.rfl⟩)
      exact (mem_filter.mp him).2
    let B := U.filter (fun j ↦ ¬ D i j)
    have hbi : i ∉ B := by
      exact fun h ↦ (mem_filter.mp h).2 (refl _ (hu hi))
    have hs : B ⊆ U := filter_subset _ _
    have hlt : B ⊂ U := (ssubset_iff_of_subset hs).mpr ⟨i,hi,hbi⟩
    have hb := ih B hlt (hs.trans hu)
    have hd : Disjoint (M i) (B.biUnion M) := by
      apply disjoint_left.mpr
      intro x hx hb
      obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp hj).2 (touch i (hu hi) j (hu (hs hj)) (hle j (hs hj)) x hx hy)
    have hcard := ((card_le_card (filter_subset_filter (D i) hu)).trans (cap i (hu hi)))
    have hh := Nat.add_le_add hcard hb
    rw [← card_union_of_disjoint hd] at hh
    have he : (U.filter (D i)).card + B.card = U.card := card_filter_add_card_filter_not _
    rw [he] at hh
    exact hh.trans (card_le_card (union_subset (subset_biUnion_of_mem M hi) (biUnion_subset.mpr (fun _ h ↦ subset_biUnion_of_mem M (hs h)))))
  let menu := fun i : ↥I ↦ M i.val
  have hHall : ∀ U : Finset ↥I, U.card ≤ (U.biUnion menu).card := by
    intro U
    have hs : U.image Subtype.val ⊆ I := by
      intro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact a.property
    have h := hh _ hs
    rw [card_image_of_injective _ Subtype.val_injective] at h
    apply h.trans
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨a,ha,hm⟩
  obtain ⟨g,hg,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' menu).mp hHall
  let f := fun i ↦ if h : i ∈ I then g ⟨i,h⟩ else Classical.ofNonempty
  refine ⟨f,?_,?_⟩
  · intro i hi j hj he
    simp only [f,dite_eq_left (mem_coe.mp hi),dite_eq_left (mem_coe.mp hj)] at he
    exact congrArg Subtype.val (hg he)
  · intro i hi
    rw [show f i = g ⟨i,hi⟩ by simp [f,hi]]
    exact hm _
end Erdos708.Double
end

-- DoubleProfiles.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
structure Problem where
  R : Finset ℕ
  own : ℕ × Bool → ℕ
  clr : ℕ → Bool
  pos : ∀ a ∈ R, 0 < a
  member : ∀ i ∈ twin R, own i ∈ i.1.primeFactors
  diff : ∀ a ∈ R, own (a,false) ≠ own (a,true)
  small : ∀ i ∈ twin R, ∀ p ∈ i.1.primeFactors \ {own (i.1,false),own (i.1,true)}, p < own i
namespace Problem
variable (P : Problem)
def left (a : ℕ) := a.primeFactors \ {P.own (a,false),P.own (a,true)}
def ty (i : ℕ × Bool) := (P.own i,i.1.factorization (P.own i))
def layer (i : ℕ × Bool) (p : ℕ) :=
  if p ∈ P.left i.1 ∧ P.clr p = i.2 then i.1.factorization p else 0
def full (a : ℕ) : Set (ℕ × ℕ) :=
  {u | u.1.Prime ∧ ∃ s ∈ P.left a, u.1 ≤ s}
def mono (c : Bool) (a : ℕ) : Set (ℕ × ℕ) :=
  {u | u.1.Prime ∧ P.clr u.1 = c ∧ ∃ s ∈ P.left a, P.clr s = c ∧
    (u.1 < s ∨ (u.1 = s ∧ u.2 ≤ a.factorization s))}
def agrees (S : Set (ℕ × ℕ)) (a : ℕ) (x : ℤ) :=
  ∀ p j, (p,j) ∈ S → (Layout.powHit x p j ↔ p^j ∣ a)
def desc (S : ℕ → Set (ℕ × ℕ)) (a b : ℕ) :=
  S a ⊆ S b ∧ agrees (S a) a b
theorem self_agrees (S : Set (ℕ × ℕ)) (a : ℕ) : agrees S a a :=
  fun _ _ _ ↦ Int.natCast_dvd_natCast
theorem touch {S T : Set (ℕ × ℕ)} {a b : ℕ} {x : ℤ}
    (h : S ⊆ T) (ha : agrees S a x) (hb : agrees T b x) :
    agrees S a b :=
  fun p j hj ↦ (self_agrees S b p j hj).trans ((hb p j (h hj)).symm.trans (ha p j hj))
theorem full_chain (a b : ℕ) : P.full a ⊆ P.full b ∨ P.full b ⊆ P.full a := by
  by_cases h : P.full a ⊆ P.full b
  · exact Or.inl h
  obtain ⟨u,hu,hb⟩ := Set.not_subset.mp h
  obtain ⟨hp,s,hs,hq⟩ := hu
  right
  rintro v ⟨hv,t,ht,hl⟩
  have : t < u.1 := lt_of_not_ge (fun he ↦ hb ⟨hp,t,ht,he⟩)
  exact ⟨hv,s,hs,hl.trans (this.le.trans hq)⟩
theorem mono_chain (c : Bool) (a b : ℕ) :
    P.mono c a ⊆ P.mono c b ∨ P.mono c b ⊆ P.mono c a := by
  by_cases h : P.mono c a ⊆ P.mono c b
  · exact Or.inl h
  obtain ⟨u,hu,hb⟩ := Set.not_subset.mp h
  obtain ⟨hp,hc,s,hs,hcs,hq⟩ := hu
  right
  rintro v ⟨hv,hcv,t,ht,hct,hl⟩
  have hn : ¬ (u.1 < t ∨ (u.1 = t ∧ u.2 ≤ b.factorization t)) :=
    fun he ↦ hb ⟨hp,hc,t,ht,hct,he⟩
  refine ⟨hv,hcv,s,hs,hcs,?_⟩
  omega
theorem base_prime {a p : ℕ} (hp : p ∈ P.left a) : p.Prime :=
  (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1
theorem own_prime {i : ℕ × Bool} (hi : i ∈ twin P.R) : (P.own i).Prime :=
  (Nat.mem_primeFactors.mp (P.member i hi)).1
end Problem
end Erdos708.Double
end

-- DoubleQuota.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
variable (P : Problem)
def depth (t : ℕ × ℕ) (x : ℤ) :=
  Layout.powHit x t.1 t.2 ∧ ¬ Layout.powHit x t.1 (t.2+1)
theorem depth_eq {t t' : ℕ × ℕ} {x : ℤ}
    (h : depth t x) (h' : depth t' x) (he : t.1 = t'.1) : t = t' := by
  apply Prod.ext he
  rcases lt_trichotomy t.2 t'.2 with hl|hl|hl
  · exact False.elim (h.2 ((Int.natCast_dvd_natCast.mpr
      (pow_dvd_pow t.1 hl)).trans (by rw [he]; exact h'.1)))
  · exact hl
  · exact False.elim (h'.2 ((Int.natCast_dvd_natCast.mpr
      (pow_dvd_pow t'.1 hl)).trans (by rw [← he]; exact h.1)))
noncomputable def reserve (U : Finset ℤ) (a : ℕ) :=
  U.filter (agrees (P.full a) a)
noncomputable def raw (U : Finset ℤ) (c : Bool) (i : ℕ × Bool) :=
  U.filter (fun x ↦ depth (P.ty i) x ∧ agrees (P.mono c i.1) i.1 x)
def genuine (c : Bool) (i j : ℕ × Bool) :=
  P.ty i = P.ty j ∧ desc (P.mono c) i.1 j.1
def blocker (c : Bool) (i : ℕ × Bool) (a : ℕ) :=
  P.own i ∈ P.left a ∧ depth (P.ty i) a ∧ agrees (P.mono c i.1) i.1 a
def FullQuota (U : Finset ℤ) :=
  ∀ a ∈ P.R, (P.R.filter (desc P.full a)).card ≤ (P.reserve U a).card
def OwnerQuota (U : Finset ℤ) :=
  ∀ c i, i ∈ twin P.R →
    ((twin P.R).filter (P.genuine c i)).card + (P.R.filter (P.blocker c i)).card ≤
      (P.raw U c i).card
def Reserved (U : Finset ℤ) (f : ℕ → ℤ) :=
  Set.InjOn f P.R ∧ ∀ a ∈ P.R, f a ∈ P.reserve U a
variable {P} {U : Finset ℤ} {f : ℕ → ℤ}
theorem FullQuota.realize (h : P.FullQuota U) : ∃ f, P.Reserved U f := by
  refine cells P.R P.full (P.reserve U) (desc P.full)
    (fun i _ j _ ↦ P.full_chain i j) ?_ (fun i _ ↦ ⟨Set.Subset.rfl,self_agrees _ i⟩) h
  intro i _ j _ he x hx hy
  exact ⟨he,touch he (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
theorem Reserved.lift (h : P.Reserved U f) {i : ℕ × Bool} (hi : i ∈ twin P.R)
    {a : ℕ} (ha : a ∈ P.R) (hp : P.own i ∈ P.left a) {c : Bool}
    (hx : f a ∈ P.raw U c i) : P.blocker c i a := by
  have hf : agrees (P.full a) a (f a) := (mem_filter.mp (h.2 _ ha)).2
  have he : ∀ j, Layout.powHit (a:ℤ) (P.own i) j ↔ Layout.powHit (f a) (P.own i) j :=
    fun j ↦ Int.natCast_dvd_natCast.trans
      (hf _ j ⟨P.own_prime hi,_,hp,le_rfl⟩).symm
  obtain ⟨_,⟨hg,hn⟩,hm⟩ := mem_filter.mp hx
  refine ⟨hp,⟨(he _).mpr hg,fun hhit ↦ hn ((he _).mp hhit)⟩,touch ?_ hm hf⟩
  rintro u ⟨hq,_,s,hs,_,hl⟩
  have := P.small _ hi s hs
  exact ⟨hq,_,hp,by omega⟩
end Problem
end Erdos708.Double
end

-- RoughBase.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
noncomputable def blocks (a : ℕ) (T : ℕ → Prop) : ℕ :=
  (a.factorization.filter T).prod (· ^ ·)
variable {a b d p q : ℕ} {T : ℕ → Prop}
theorem blocks_le (a : ℕ) (T : ℕ → Prop) :
    a.factorization.filter T ≤ a.factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split <;> simp
theorem blocks_eval (a : ℕ) (T : ℕ → Prop) (p : ℕ) :
    (blocks a T).factorization p = if T p then a.factorization p else 0 := by
  unfold blocks
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (blocks_le a T),
    Finsupp.filter_apply]
theorem blocks_pos (ha : 0 < a) (T : ℕ → Prop) : 0 < blocks a T :=
  Nat.pos_of_dvd_of_pos (Nat.prod_pow_dvd_of_le_factorization (blocks_le a T)) ha
theorem blocks_dvd (ha : 0 < a) (hb : 0 < b) (T : ℕ → Prop)
    (hd : ∀ p : ℕ, p.Prime → T p → p ^ (a.factorization p) ∣ b) :
    blocks a T ∣ b := by
  apply (Nat.factorization_prime_le_iff_dvd (blocks_pos ha T).ne' hb.ne').mp
  intro p hp
  rw [blocks_eval]
  split
  · rename_i ht
    exact (hp.pow_dvd_iff_le_factorization hb.ne').mp (hd p hp ht)
  · exact Nat.zero_le _
theorem quotient_rough (hb : 0 < b) (hd : d ∣ b) (hp : p.Prime)
    (he : ∀ j : ℕ, p^j ∣ b → p^j ∣ d) : ¬p ∣ b / d := by
  intro hq
  have hpos := Nat.pos_of_dvd_of_pos hd hb
  have hle := (hp.pow_dvd_iff_le_factorization hpos.ne').mp
    (he _ ((hp.pow_dvd_iff_le_factorization hb.ne').mpr le_rfl))
  have hf := hp.factorization_pos_of_dvd
    (Nat.div_pos (Nat.le_of_dvd hb hd) hpos).ne' hq
  rw [Nat.factorization_div hd, Finsupp.tsub_apply] at hf
  omega
theorem quotient_keeps (hd : d ∣ b) (hp : p.Prime)
    (h0 : d.factorization p = 0) (hb : p ∣ b) (hb' : 0 < b) :
    p ∣ b / d := by
  have hpos := Nat.pos_of_dvd_of_pos hd hb'
  apply (hp.dvd_iff_one_le_factorization
    (Nat.div_pos (Nat.le_of_dvd hb' hd) hpos).ne').mpr
  rw [Nat.factorization_div hd, Finsupp.tsub_apply, h0, Nat.sub_zero]
  exact hp.factorization_pos_of_dvd hb'.ne' hb
theorem quotient_lift {x : ℤ} (hd : 0 < d) (hp : p.Prime)
    (hx : ¬(p : ℤ) ∣ x) (j : ℕ) :
    Layout.powHit (x * d) p j ↔ p^j ∣ d := by
  have hn : x.natAbs ≠ 0 := fun h ↦ hx (Int.natCast_dvd.mpr (h.symm ▸ dvd_zero _))
  have h0 := Nat.factorization_eq_zero_of_not_dvd (n := x.natAbs)
    (p := p) (fun h ↦ hx (Int.natCast_dvd.mpr h))
  unfold Layout.powHit
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast,
    hp.pow_dvd_iff_le_factorization (mul_ne_zero hn hd.ne'),
    hp.pow_dvd_iff_le_factorization hd.ne', Nat.factorization_mul hn hd.ne',
    Finsupp.add_apply, h0, zero_add]
theorem quotient_inj {x y : ℕ} (hx : d ∣ x) (hy : d ∣ y)
    (he : x / d = y / d) : x = y :=
  (Nat.div_mul_cancel hx).symm.trans ((congrArg (· * d) he).trans (Nat.div_mul_cancel hy))
theorem quotient_spine (z : ℤ) (W d : ℕ) (hd : 0 < d) :
    ∃ t : ℤ, ∀ x ∈ signedSites t (W/d), x * d ∈ signedSites z W := by
  have hd' : (0:ℤ) < d := by omega
  let t := (z-1)/(d:ℤ)
  have hlo : z-1 < (t+1)*d := Int.lt_ediv_add_one_mul_self _ hd'
  have hhi : t*d ≤ z-1 := Int.ediv_mul_le _ hd'.ne'
  have hw : ((W/d:ℕ):ℤ)*d ≤ W := by
    rw [← Nat.cast_mul]; exact Int.ofNat_le.mpr (Nat.div_mul_le_self W d)
  refine ⟨t+1,fun x hx ↦ ?_⟩
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have hl' := Int.mul_le_mul_of_nonneg_right hl hd'.le
  have hu' := Int.mul_le_mul_of_nonneg_right (show x ≤ t+(W/d:ℕ) by omega) hd'.le
  rw [add_mul] at hu'
  exact mem_Ico.mpr ⟨by omega, by omega⟩
end Problem
end Erdos708.Double
end
